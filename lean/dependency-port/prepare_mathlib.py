#!/usr/bin/env python3
"""Prepare the exact offline Mathlib compatibility port for Lean 4.37.0.

The script reads local Git objects and runs Lake on the prepared source tree
without requesting dependency downloads. Supply the following inputs locally:
the pinned Git sources, the pinned built widget assets, and the Lean toolchain.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

LOCKFILES = Path(__file__).resolve().parent
LEAN_RELEASE = "4.37.0"
LEAN_COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
LOCK_SHA = "a742c30512308e777f27828f974f6c3b805460e0ed0b6169d53ef55dfabc6b15"
PATCH_SHA = "00a9ae90a0981a6b2b27dd2d13f31248bf17f1989964e3f891f48556d9b00f61"
DEPENDENCIES = {
    "Mathlib": None,
    "Aesop": "aesop",
    "Batteries": "batteries",
    "Cli": "Cli",
    "ImportGraph": "importGraph",
    "LeanSearchClient": "LeanSearchClient",
    "Plausible": "plausible",
    "ProofWidgets": "proofwidgets",
    "Qq": "Qq",
}


class PreparationError(Exception):
    """Public diagnostic using only fixed text and pinned identifiers."""


class Parser(argparse.ArgumentParser):
    def error(self, message):
        self.exit(2, "Invalid preparation arguments. See prepare_mathlib.py --help.\n")


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def check_bytes(path, expected):
    data = path.read_bytes()
    if sha256(data) != expected:
        raise PreparationError(f"SHA-256 mismatch: {path.name}")
    return data


def pinned_sources(checkout, revision, namespace, destination, env):
    """Extract *.lean only from immutable Git objects, not a working tree."""
    command = ["git", "-C", str(checkout), "-c", "core.autocrlf=false", "archive", "--format=tar",
               revision, namespace, namespace + ".lean"]
    with subprocess.Popen(command, env=env, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as process:
        if process.stdout is None:
            raise PreparationError("Missing Git archive stream")
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for entry in archive:
                path = PurePosixPath(entry.name)
                if (not entry.isfile() or path.suffix != ".lean" or
                        path.is_absolute() or ".." in path.parts or
                        path.parts[0] not in {namespace, namespace + ".lean"}):
                    continue
                stream = archive.extractfile(entry)
                if stream is None:
                    raise PreparationError(f"Missing archived source in {namespace}")
                filename = destination.joinpath(*path.parts)
                filename.parent.mkdir(parents=True, exist_ok=True)
                with filename.open("xb") as target:
                    shutil.copyfileobj(stream, target)
        # Drain the tar padding before waiting, even on a small pipe buffer.
        while process.stdout.read(65536):
            pass
        if process.wait():
            raise PreparationError(f"Git archive failed for {namespace}")
    if not (destination / (namespace + ".lean")).is_file():
        raise PreparationError(f"Missing namespace root: {namespace}")


def apply_pinned_patch(dest, data, changes):
    """Apply this release's pinned unified diff with exact context and no offsets."""
    lines = iter(data.splitlines(keepends=True))
    expected = {item["file"] for item in changes}
    seen = set()
    current = None
    for header in lines:
        if header.startswith(b"--- a/"):
            name = header[6:].rstrip(b"\n").decode("ascii")
            if name not in expected or name in seen or next(lines) != b"+++ b/" + header[6:]:
                raise PreparationError("Unexpected patch target")
            seen.add(name)
            current = dest / name
            source = current.read_bytes().splitlines(keepends=True)
            offset = 0
            last_end = 0
            continue
        hunk = re.fullmatch(rb"@@ -(\d+),(\d+) \+(\d+),(\d+) @@\n", header)
        if current is None or hunk is None:
            raise PreparationError("Unexpected patch header")
        start, before, new_start, after = map(int, hunk.groups())
        pos = start - 1 + offset
        if pos < last_end or pos != new_start - 1:
            raise PreparationError("Unexpected patch position")
        old, new = [], []
        while len(old) < before or len(new) < after:
            line = next(lines)
            if line[:1] not in (b" ", b"-", b"+"):
                raise PreparationError("Invalid patch line")
            if line[:1] != b"+":
                old.append(line[1:])
            if line[:1] != b"-":
                new.append(line[1:])
        if len(new) != after or source[pos:pos + before] != old:
            raise PreparationError("Exact patch context mismatch")
        source[pos:pos + before] = new
        offset += after - before
        last_end = pos + after
        current.write_bytes(b"".join(source))
    if seen != expected:
        raise PreparationError("Incomplete patch")


def prepare(source, packages, widgets, dest, lock):
    git_env = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1",
                   GIT_ALLOW_PROTOCOL="", GIT_TERMINAL_PROMPT="0")
    for ns, package in DEPENDENCIES.items():
        print(f"Checking pinned sources for {ns}.", flush=True)
        path = source if package is None else packages / package
        metadata = lock["upstream"][ns]
        check_bytes(path / "lake-manifest.json", metadata["manifest_sha"])
        revision = metadata["commit"]
        current = subprocess.check_output(
            ["git", "-C", str(path), "rev-parse", "HEAD"], env=git_env,
            stdin=subprocess.DEVNULL, stderr=subprocess.DEVNULL, text=True).strip()
        if current != revision:
            raise PreparationError(f"Incorrect dependency revision: {ns}")
        pinned_sources(path, revision, ns, dest, git_env)

    print("Checking ProofWidgets assets and port configuration.", flush=True)
    for asset in lock["widgets"]:
        name = PurePosixPath(asset["file"]).name
        payload = check_bytes(widgets / name, asset["sha256"])
        target = dest / "widget" / "js" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(payload)

    for filename, spec in lock["config"].items():
        data = spec["content"].encode("utf-8")
        if sha256(data) != spec["sha256"]:
            raise PreparationError(f"Invalid lock checksum: {filename}")
        (dest / filename).write_bytes(data)

    for change in lock["changed"]:
        check_bytes(dest / change["file"], change["old_sha256"])
    patch = check_bytes(LOCKFILES / "compat.patch", PATCH_SHA)
    print("Applying the pinned compatibility patch.", flush=True)
    apply_pinned_patch(dest, patch, lock["changed"])
    for change in lock["changed"]:
        check_bytes(dest / change["file"], change["new_sha256"])


def mathlib_imports(project):
    """Collect actual Mathlib imports from the Lean sources of the package."""
    declaration = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\b([^\n]*)",
                             re.MULTILINE)
    token = re.compile(r"\bMathlib(?:\.[A-Za-z0-9_']+)+\b")
    result = set()
    for path in sorted(project.rglob("*.lean")):
        if any(part.startswith(".") for part in path.relative_to(project).parts):
            continue
        data = path.read_text(encoding="utf-8")
        for group in declaration.findall(data):
            result.update(token.findall(group.split("--", 1)[0]))
    return sorted(result)


def main():
    parser = Parser(prog="prepare_mathlib.py", description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True,
                        help="local clone at the commit in inputs.json")
    parser.add_argument("--packages", type=Path,
                        help="directory of dependency Git clones (default: MATHLIB/.lake/packages)")
    parser.add_argument("--widgets", type=Path,
                        help="directory of prebuilt JS assets (default: PACKAGES/proofwidgets/widget/js)")
    parser.add_argument("--output", type=Path, required=True,
                        help="new directory for the offline Lean dependency workspace")
    parser.add_argument("--project", type=Path,
                        help="repository Lean source directory; supply to compile its Mathlib imports")
    parser.add_argument("--lean-bin", type=Path,
                        help="bin directory for the exact Lean 4.37.0 distribution")
    args = parser.parse_args()
    src = args.mathlib.resolve(strict=True)
    packages = (args.packages or (src / ".lake/packages")).resolve(strict=True)
    widgets = (args.widgets or (packages / "proofwidgets/widget/js")).resolve(strict=True)
    out = args.output.resolve()
    if out.exists():
        raise PreparationError("--output must not already exist")
    if args.project and not args.lean_bin:
        raise PreparationError("--project requires --lean-bin")
    lock = json.loads(check_bytes(LOCKFILES / "inputs.json", LOCK_SHA))
    project = args.project.resolve(strict=True) if args.project else None
    mathlib_targets = mathlib_imports(project) if project else []
    if project and not mathlib_targets:
        raise PreparationError("No Mathlib imports found in --project")
    if args.lean_bin:
        lean_bin = args.lean_bin.resolve(strict=True)
        env = os.environ.copy()
        env["PATH"] = str(lean_bin) + os.pathsep + env.get("PATH", "")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
            env.pop(key, None)
        print("Checking the Lean toolchain.", flush=True)
        version = subprocess.check_output([str(lean_bin / "lean"), "--version"],
                                          env=env, text=True, stdin=subprocess.DEVNULL,
                                          stderr=subprocess.DEVNULL)
        if f"version {LEAN_RELEASE}," not in version or f"commit {LEAN_COMMIT}," not in version:
            raise PreparationError("Lean distribution does not match the pinned official release")
    with tempfile.TemporaryDirectory(prefix="mathlib-offline-", dir=out.parent) as temp:
        dest = Path(temp) / "prepared"
        dest.mkdir()
        prepare(src, packages, widgets, dest, lock)
        dest.rename(out)
    print("Prepared the pinned dependency sources.", flush=True)
    if project:
        print(f"Building {len(mathlib_targets)} Mathlib targets and their imports.", flush=True)
        subprocess.run([str(lean_bin / "lake"), "--no-cache", "--fail-fast",
                        "build", *mathlib_targets], cwd=out, env=env, check=True,
                       stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        print("Dependency build completed.")


if __name__ == "__main__":
    try:
        main()
    except PreparationError as error:
        sys.exit(f"Preparation failed. {error}")
    except subprocess.CalledProcessError as error:
        sys.exit(f"Preparation failed. External command returned status {error.returncode}.")
    except KeyboardInterrupt:
        sys.exit("Preparation interrupted.")
    except Exception:
        sys.exit("Preparation failed. Check input files, installed tools, permissions and disk space.")

