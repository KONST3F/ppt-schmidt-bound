# Check the Lean proof

The [main theorem](PPT/EndToEnd/Main.lean) treats every integer dimension at
least two. [VerifySpec.lean](VerifySpec.lean) states the conclusion directly
in terms of a finite sum, ordinary matrix rank and the entries of the
partial transpose. For the relation to the analytic proofs and the scope of
the formalization, see the [paper-to-Lean map](../paper/LEAN-CORRESPONDENCE.md).

## Tools and pinned inputs

Use Python 3.9 or later, Git and the **Lean 4.37.0** distribution
with commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. Set `LEAN_BIN` to
the directory containing that distribution's `lean`, `lake` and `leanchecker`
executables. Use the actual binaries to avoid automatic toolchain downloads.
The POSIX shell examples below start in this `lean/` directory. On Windows,
use Git Bash, a short working path and native Python. Replace `python3` with
`python` if needed. Set `LEAN_BIN` to a Windows drive path with forward
slashes and use the exact distribution's `.exe` files.

Mathlib at the [pinned commit](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
targets Lean 4.36.0. This project uses a local compatibility port for 4.37.0.
The [patch](dependency-port/compat.patch) changes **two Batteries files**
(linter and private-declaration lookup) and **three Mathlib files**
(ordering, sigma types and tensor products). The
[input lock](dependency-port/inputs.json) records the source revisions,
manifest hashes, hashes before and after each edit, workspace configuration
and 23 ProofWidgets files. See the [third-party notices](../NOTICE.md).

### Obtain the source repositories once

These inputs are external to this package. The following optional **online**
step creates nine fresh, detached checkouts alongside the package. Existing
local clones at the same revisions work too. Use complete Git clones with
the specified commits available locally. Source ZIPs lack the Git objects
needed by the preparation script.

```sh
(
  set -eu
  mkdir ../../ppt-inputs
  cd ../../ppt-inputs
  mkdir packages
  checkout_input() {
    if ! git clone --config core.autocrlf=false --no-checkout \
         "https://github.com/$1.git" "$2" >/dev/null 2>&1 ||
       ! git -C "$2" checkout --detach "$3" >/dev/null 2>&1
    then
      printf 'Could not prepare %s\n' "$2" >&2
      exit 1
    fi
  }
  checkout_input leanprover-community/mathlib4 mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  checkout_input leanprover-community/aesop packages/aesop 66ff77cf0c4c898799e4b94d14db55f7a02d0c5a
  checkout_input leanprover-community/batteries packages/batteries b4b25a3886a16daacaf6615c2eea7170a6e8f458
  checkout_input leanprover/lean4-cli packages/Cli 50810f72af7618bee62fe9800dc26e806c188703
  checkout_input leanprover-community/import-graph packages/importGraph 8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0
  checkout_input leanprover-community/LeanSearchClient packages/LeanSearchClient 4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9
  checkout_input leanprover-community/plausible packages/plausible 054b228ce0ac61d767c6e71ba73a24728f191b72
  checkout_input leanprover-community/ProofWidgets4 packages/proofwidgets 2f0f3520daeac2d9310ff25b7a877a0e5cdaa203
  checkout_input leanprover-community/quote4 packages/Qq ff055a2fcc835935e0ae607339b455a5f5896b4b
)
```

The pinned [ProofWidgets checkout](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203/widget/js)
already tracks all 23 JavaScript files under `widget/js/`. Use those files
directly. No npm build or separate widget download is needed. The preparation
script checks each file against the lock. Preserve exact bytes, including
LF line endings, in every checked-out `lake-manifest.json`, the JavaScript
assets and the project files. If Git converted line endings, make a clean
checkout with `core.autocrlf=false` before proceeding. Keep the hashes intact.

## Fresh offline build and audit

Use trusted tools in an isolated workspace with no network access. The output
directory must be new and its parent must exist. With the layout above,
run both commands in order and require a successful exit from each.

```sh
python3 -I -B dependency-port/prepare_mathlib.py \
  --mathlib ../../ppt-inputs/mathlib \
  --packages ../../ppt-inputs/packages \
  --widgets ../../ppt-inputs/packages/proofwidgets/widget/js \
  --output ../../ppt-port --project . --lean-bin "${LEAN_BIN:?set LEAN_BIN first}" &&
python3 -I -B verify.py --mathlib-port ../../ppt-port --lean-bin "$LEAN_BIN"
```

1. [Preparation](dependency-port/prepare_mathlib.py) checks the nine Git
   revisions and manifests, extracts Lean source trees using `git archive`,
   checks the assets and configuration, applies the patch in Python and
   verifies the edited files. With `--project .` it builds the required Mathlib imports
   using `lake --no-cache --fail-fast build`. Omitting `--project` only
   prepares sources. A failed build can leave an incomplete output directory.
   Choose a new one for the next fresh run.
2. [Verification](verify.py) checks the [source manifest](LEAN-SOURCES.sha256)
   and [audit list](AUDIT-TARGETS.json) against their pinned hashes. It
   checks the 486 project sources, their reachability from `PPT` and
   `VerifySpec`, and their hashes. It then compiles those sources in a new
   temporary directory with warnings treated as errors.
3. A generated module imports both roots and runs `#print axioms` on all
   20 declarations, including the independent statement and
   [the trace-one example](PPT/EndToEnd/ConcreteExample.lean). The verifier
   rejects missing, duplicate, reordered or unexpected reports and axioms
   outside `propext`, `Classical.choice` and `Quot.sound`. It prints the
   validated lists before requesting kernel replay with
   `leanchecker --fresh AxiomAudit`. Wait for the final success message and
   zero exit status. The axiom report alone does not establish replay success.

For repeated checks, the second command can reuse **a trusted dependency
build**. It checks the port lock, patch and five edited files, and checks for
required external object files. It does **not** authenticate every dependency
source or compiled object. To reproduce the dependency build, run both steps
with a new port. Project proof objects are always rebuilt.

The verifier uses one compiler by default. `--jobs 2` allows two independent
modules to compile concurrently. `--mem-mib` applies to each compiler
separately and defaults to 4600 MiB. The scripts report stages and approved
identifiers while keeping subprocess output and local paths out of their
diagnostics. Keep any separate troubleshooting logs private.
