#!/usr/bin/env python3
"""Build the project's Lean sources from scratch and replay the proof.

No network, package manager, inherited Lean search path, or prebuilt project
objects are used. The supplied dependency port is trusted. For a fresh build,
prepare the port first with dependency-port/prepare_mathlib.py. See README.md.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN_RELEASE = "4.37.0"
LEAN_COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
PORT_INPUTS_SHA = "a742c30512308e777f27828f974f6c3b805460e0ed0b6169d53ef55dfabc6b15"
PORT_PATCH_SHA = "00a9ae90a0981a6b2b27dd2d13f31248bf17f1989964e3f891f48556d9b00f61"
SOURCE_LIST_SHA = "04456d519e487ad4049b506ce57e0d088d7d4e40ab401014cee4f32f9514a2c2"
TARGET_LIST_SHA = "28f483961155aecbeef7e1bbb4d8b4900cdb1f45f867a37f3684bea235c07552"
DEFAULT_TARGETS = (
    "PPT.EndToEnd.ConcreteExample.trace_one",
    "PPT.EndToEnd.ppt_schmidt_le_pred",
    "EndToEndIndependentAudit.exact_published_spec",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {"Init", "Lean", "Std", "Mathlib", "Aesop", "Batteries", "Cli", "ImportGraph",
            "LeanSearchClient", "Plausible", "ProofWidgets", "Qq"}
MODPATH = re.compile(r'PPT(?:/[A-Za-z_][A-Za-z0-9_\']*)*\.lean')
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\b([^\n]*)", re.MULTILINE)
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
AXIOMS = re.compile(
    r"'(?P<name>[^']+)' (?:depends on axioms: \[(?P<axioms>[^\]]*)\]|does not depend on any axioms)",
    re.MULTILINE,
)


class VerificationError(Exception):
    """Public diagnostic using only fixed text, counts and pinned identifiers."""


class Parser(argparse.ArgumentParser):
    def error(self, message):
        # argparse can include an entire command line in an error.
        self.exit(2, "Invalid verification arguments. See verify.py --help.\n")


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_regular(path: Path):
    require(path.is_file() and not path.is_symlink(), "Missing or non-regular input file")
    return path.read_bytes()


def locked_sources():
    manifest = {}
    rows = read_regular(ROOT / "LEAN-SOURCES.sha256")
    require(sha(rows) == SOURCE_LIST_SHA, "Source manifest checksum mismatch")
    for row in rows.decode("ascii").splitlines():
        digest, raw_path = row.split("  ", 1)
        p = PurePosixPath(raw_path)
        require(re.fullmatch(r"[a-f0-9]{64}", digest) and not p.is_absolute()
                and ".." not in p.parts and raw_path == str(p), "Malformed source manifest")
        require(MODPATH.fullmatch(raw_path) or raw_path == "VerifySpec.lean",
                "Unrecognized project source filename")
        require(raw_path not in manifest, "Repeated project source")
        manifest[raw_path] = digest
    on_disk = {"PPT.lean", "VerifySpec.lean"}
    on_disk |= {p.relative_to(ROOT).as_posix() for p in (ROOT / "PPT").rglob("*.lean")}
    require(on_disk == manifest.keys(), "Source manifest is not exhaustive")
    contents = {}
    for name, digest in manifest.items():
        p = ROOT / name
        require(p.resolve() == ROOT / name, "Project sources must not use symlinks")
        data = read_regular(p)
        require(sha(data) == digest, f"Source checksum mismatch: {name}")
        contents[name] = data
    return contents


def import_list(data: bytes):
    for line in IMPORT.findall(data.decode("utf-8")):
        for dep in line.split("--", 1)[0].split():
            require(MODULE.fullmatch(dep), "Invalid import token")
            yield dep


def build_order(files):
    mods = {name[:-5].replace("/", "."): name for name in files}
    finished, active, outside, order = set(), set(), set(), []

    def visit(mod):
        if mod in finished:
            return
        require(mod not in active, "Circular project imports")
        active.add(mod)
        if mod in mods:
            name = mods[mod]
            for dep in import_list(files[name]):
                visit(dep)
            order.append(name)
        else:
            require(mod.partition(".")[0] in EXTERNAL, f"Unrecognized external import: {mod}")
            outside.add(mod)
        active.remove(mod)
        finished.add(mod)

    visit("PPT")
    visit("VerifySpec")
    require(set(order) == files.keys(), "A source is unreachable from the verified project")
    return order, outside


def executable(name, toolchain):
    if toolchain is not None:
        filename = name + ".exe" if os.name == "nt" else name
        candidate = toolchain.resolve() / filename
        require(candidate.is_file() and os.access(candidate, os.X_OK),
                f"Missing executable in --lean-bin: {name}")
        return candidate
    resolved = shutil.which(name)
    require(resolved is not None, f"Cannot locate {name}; pass --lean-bin")
    return Path(resolved).absolute()


def run(command, cwd, env, stage):
    command = [str(x) for x in command]
    # Keep both channels in the audit input. Unexpected diagnostics must fail
    # the audit, but can include private paths and must never be echoed.
    try:
        done = subprocess.run(command, cwd=cwd, env=env, encoding="utf-8",
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
    except (OSError, UnicodeError):
        raise VerificationError(f"{stage}: invocation or decoding failed") from None
    require(done.returncode == 0, f"{stage}: exit status {done.returncode}")
    return done.stdout


def compile_modules(order, source, cmd, work, lib, env, jobs):
    names = {path[:-5].replace("/", "."): path for path in order}
    local_imports = {path: {names[d] for d in import_list(source[path]) if d in names}
                     for path in order}
    done, pending = set(), {}
    active = set()

    def build_one(name, index):
        o = lib / Path(name).with_suffix(".olean")
        o.parent.mkdir(parents=True, exist_ok=True)
        print(f"[{index}/{len(order)}] {name}", flush=True)
        run([*cmd, "-o", o, name], work, env, f"Compiling {name}")
        require(o.is_file(), f"The compiler produced no object file for {name}")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) < len(order):
            for i, path in enumerate(order, 1):
                if len(pending) >= jobs:
                    break
                if path in active or path in done or not local_imports[path] <= done:
                    continue
                pending[pool.submit(build_one, path, i)] = path
                active.add(path)
            require(pending, "No buildable module remains")
            finished, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()
                path = pending.pop(future)
                active.remove(path)
                done.add(path)

def check_axioms(output, expected):
    reports, end = {}, 0
    for m in AXIOMS.finditer(output):
        require(not output[end:m.start()].strip(), "Unexpected output during proof audit")
        name, raw = m["name"], m["axioms"] or ""
        require(name not in reports, "Repeated declaration audit")
        reports[name] = {ax.strip() for ax in raw.split(",")} if raw else set()
        end = m.end()
    require(not output[end:].strip() and tuple(reports) == tuple(expected),
            "Wrong declarations in theorem audit")
    for name in expected:
        require(reports[name] <= ALLOWED_AXIOMS, f"Unexpected kernel axiom used by {name}")
    for name in expected:
        # Names come from the pinned list. Only approved axioms reach stdout.
        print(f"{name}: {', '.join(sorted(reports[name])) or 'no axioms'}", flush=True)


def main():
    parser = Parser(prog="verify.py", description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory of installed Lean 4.37.0 binaries")
    parser.add_argument("--mathlib-port", required=True, type=Path,
                        help="local output directory produced by dependency-port/prepare_mathlib.py")
    parser.add_argument("--mem-mib", type=int, default=4600, help="Lean memory limit in MiB per process")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent source compilers (default: 1)")
    args = parser.parse_args()
    require(args.mem_mib > 0 and args.jobs > 0, "Memory and job limits must be positive")
    port_root = args.mathlib_port.resolve()
    port = port_root / ".lake/build/lib/lean"
    require(sha(read_regular(ROOT / "dependency-port/inputs.json")) == PORT_INPUTS_SHA,
            "Dependency lockfile mismatch")
    require(sha(read_regular(ROOT / "dependency-port/compat.patch")) == PORT_PATCH_SHA,
            "Dependency patch mismatch")
    port_record = json.loads(read_regular(ROOT / "dependency-port/inputs.json"))
    for entry in port_record["changed"]:
        require(sha(read_regular(port_root / entry["file"])) == entry["new_sha256"],
                "Unexpected offline port source: " + entry["file"])
    require(port.is_dir() and not any(x.name.startswith("PPT") or x.name.startswith("VerifySpec")
                                     for x in port.iterdir()),
            "Expected standalone dependency build with no project .olean files")
    source = locked_sources()
    order, outside = build_order(source)
    for dep in outside:
        if dep.partition(".")[0] not in {"Lean", "Std", "Init"}:
            require((port / (dep.replace(".", "/")+".olean")).is_file(),
                    "Missing local compiled dependency: " + dep)
    target_data = read_regular(ROOT / "AUDIT-TARGETS.json")
    require(sha(target_data) == TARGET_LIST_SHA, "Audit target checksum mismatch")
    targets = json.loads(target_data)
    require(isinstance(targets, list) and all(isinstance(t, str) and MODULE.fullmatch(t) for t in targets)
            and len(targets) == len(set(targets)) and all(t in targets for t in DEFAULT_TARGETS),
            "Missing required declaration or malformed audit targets")

    lean = executable("lean", args.lean_bin)
    checker = executable("leanchecker", args.lean_bin)
    require(lean.parent == checker.parent, "Lean and leanchecker must come from the same toolchain")
    with tempfile.TemporaryDirectory(prefix="ppt-schmidt-verify-") as directory:
        work = Path(directory)
        lib = work / "lib"
        lib.mkdir()
        env = os.environ.copy()
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
            env.pop(key, None)
        env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
        env["LEAN_PATH"] = os.pathsep.join(map(str, (lib, port)))
        env["LEAN_NUM_THREADS"] = "1"
        v = run([lean, "--version"], work, env, "Lean version check")
        require(f"version {LEAN_RELEASE}," in v and f"commit {LEAN_COMMIT}," in v,
                "This release needs the exact Lean 4.37.0 toolchain")
        for name, data in source.items():
            dest = work / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        cmd = [lean, "-j1", "-M", args.mem_mib, "-DwarningAsError=true"]
        print(f"Compiling {len(order)} checked sources from scratch.", flush=True)
        compile_modules(order, source, cmd, work, lib, env, args.jobs)
        audit = work / "AxiomAudit.lean"
        audit.write_text("import PPT\nimport VerifySpec\nset_option format.width 240\n" +
                         "".join(f"#print axioms {t}\n" for t in targets), encoding="utf-8")
        check_axioms(run([*cmd, "-o", lib / "AxiomAudit.olean", audit.name],
                         work, env, "Axiom audit"), targets)
        print("Fresh kernel replay of the exact theorem and its complete public project.", flush=True)
        run([checker, "--fresh", "AxiomAudit"], work, env, "Kernel replay")
        for name, data in source.items():
            require(read_regular(work / name) == data, "Source mutated while checking: " + name)
    print("Verified the exact theorem and all listed proof modules.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as error:
        sys.exit(f"Verification failed. {error}")
    except KeyboardInterrupt:
        sys.exit("Verification interrupted.")
    except Exception:
        sys.exit("Verification failed. Check input files, permissions and temporary space.")
