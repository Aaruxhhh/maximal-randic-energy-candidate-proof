# Reproducing v2.1.0

The included [transcript](verification/full-build.log) comes from a local Windows run. The [JSON report](verification/build.json) gives the exact environment, dependency revisions, module digests, wall times, per-process memory samples and each axiom set. The [workflow](.github/workflows/verify.yml) defines separate Windows and Linux jobs. Check the [run history](https://github.com/Aaruxhhh/maximal-randic-energy-candidate-proof/actions/workflows/verify.yml) for the commit you are reviewing.

## Check an extracted download

Run `python -I verification/recheck.py` to compare all listed SHA-256 digests, Lean sources, recorded inputs and axiom sets against the build evidence. This offline check does not recompile the proof.

## Clean verification

Install Python 3.10 or newer, Git and Lean 4.19.0 with Lake. The pinned mathlib commit is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The following commands assume a shell with Git, elan and Python on PATH. On Windows use Git Bash or substitute the absolute paths in PowerShell.

```sh
elan toolchain install leanprover/lean4:v4.19.0
git -c core.autocrlf=false clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git .lake/mathlib
(cd .lake/mathlib && lake exe cache get)
python -I verification/test_checker.py
python -I check.py --mathlib .lake/mathlib --lean "$(elan which lean)" --jobs 4 --report local-result.json
```

Use the actual Lean binary for `--lean`. The elan proxy is sensitive to the current directory. The default paths on the original Windows machine use the local WilsonLean419 installation. If memory is limited, use fewer jobs. Installing psutil in the Python interpreter's environment enables optional RSS sampling. These samples estimate peak resident memory for each Lean process, not the whole machine.

The last line must be

```text
Verified Randic.maximal_randic : Randic.MaximalRandic
```

Check the exit status as well. The report is written only on success. Give each run a fresh output path. The `--preflight` option checks inputs and the toolchain without compiling proofs.

## What the verifier checks

1. [The input manifest](verification/inputs.json) covers every Lean module, all three certificate inputs, the expected claim list, the toolchain file and both Lake configuration files. Preserve file bytes, including line endings.
2. The launcher checks Lean's version and commit prefix, the mathlib Git revision and its eight dependencies against mathlib's manifest. It rejects tracked changes and untracked files visible to Git. Ignored caches and compiled dependency objects are trusted. Use a fresh checkout and build dependencies locally if you wish to avoid binary caches.
3. The launcher copies only the pinned inputs into a new directory and builds the 95 project modules in dependency order. Each Lean invocation uses two worker threads. Warnings are fatal. The verifier checks each invocation and requires its object file.
4. [RandicCheck](Proof/RandicCheck.lean) type-checks the final term at the exact original proposition and prints the theorem type and axiom reports. The launcher compares their names and order with [121 fixed entries](verification/claims.txt) and rejects unlisted axioms. The [test suite](verification/test_checker.py) exercises missing modules, changed bytes, forged types, missing or duplicated reports and unexpected axioms.
5. The main Gram checker verifies signs, integer syntax and vector dimensions before evaluating signed sums. [Seven negative controls](Proof/RandicGramTests.lean) exercise sign changes, malformed data, missing records and surplus input. The separate [root-bracket tests](Proof/RandicTests.lean) exercise the older certificate route.

## Working in Lake

From the repository root, `lake exe cache get` followed by `lake build` uses the pinned project manifest. The Lean files live in `Proof/` and refer to the neighboring `certificates/` directory. Keep that layout. Lake is convenient for editing. The release check is the Python launcher above, which also audits expected hashes and reports. A local change to a frozen input should fail this audit until a maintainer reviews the change and explicitly revises the manifest.

## Evidence and limitations

The final axiom report contains `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. The global deficit and local charge bounds use only standard logical axioms. The finite computations depend on native evaluation, including the compiler and runtime. This version does not remove that dependency. There are no project-specific axioms or placeholders in the formal proof.

Python orchestrates the build. Mathematical acceptance of the finite witnesses is checked by Lean. The supplementary generators are outside the proof. Digests detect changes relative to the supplied manifests. They do not authenticate a modified copy of the entire package.

Read the [statement audit](docs/STATEMENT-AUDIT.md) and [proof map](docs/PROOF-MAP.md) alongside the paper. The [archived v2.0.0](https://doi.org/10.5281/zenodo.25520523) predates the new modules. Independent mathematical review remains pending.

## Supplementary checks

From the repository root, run any of the following.

```sh
python -I supplementary/audit.py
python -I supplementary/verify.py
python -I supplementary/regressions.py
python -I supplementary/full_sturm_all461.py
```

The generator writes `supplementary/generated-cases.csv` without overwriting the certificate. Compare its bytes with `certificates/cases.csv`. On Windows, run `./supplementary/Verify-Randic.ps1` for the C# route and add `--csharp` to the regression command to check the small benchmark bounds. See [supplementary checks](verification/SUPPLEMENTARY.md).
