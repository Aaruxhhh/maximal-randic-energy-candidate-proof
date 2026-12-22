# Maximal Randić energy in Lean 4.19.0

Lean accepts `Randic.maximal_randic : Randic.MaximalRandic` in [RandicComplete.lean](RandicComplete.lean). [RandicTarget.lean](RandicTarget.lean) is byte-for-byte identical to the target in v1.1.0. The comment about an open proposition in that file describes the earlier state of the project. The proof is in a separate module.

## Statement

For a finite connected simple graph, the Randić matrix has entry `1 / √(deg i · deg j)` on an edge and zero otherwise. Its energy is the sum of absolute eigenvalues, counted with multiplicity. See [RandicSpectral.lean](RandicSpectral.lean).

* At order `2p + 1`, the energy is bounded by that of the sun with p two-edge arms. Equality requires an isomorphism to this sun, with one additional possibility at order three, the complete graph.
* At order `2p + 2q + 2`, where p and q differ by at most one, the energy is bounded by that of the double sun with p and q two-edge arms. Equality requires an isomorphism to this double sun.

There are no restrictions on cycles or on the number of arms. The target uses finite vertex types in Lean's `Type`. It includes both the upper bounds and the equality implications. [RandicCheck.lean](RandicCheck.lean) checks a proof term at that exact type and reports the dependencies of the final theorem and selected intermediate results.

## Reproduction

The tested environment uses Lean 4.19.0 and mathlib v4.19.0, commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Use Python 3.10 or later and a matching compiled mathlib checkout. To prepare mathlib, run `lake exe cache get` in that checkout with the matching Lean toolchain.

In the extracted project directory, run

```
python -I check.py --mathlib PATH_TO_MATHLIB --lean PATH_TO_LEAN --jobs 4
```

Use the path to the actual Lean executable. On the original Windows installation the paths default to the local WilsonLean419 environment, so `python -I check.py --jobs 4` suffices. Reduce the job count on memory-constrained systems. Preserve file bytes when copying the project. The launcher verifies SHA-256 digests of the original target and all three data files, creates an empty temporary directory, and compiles the Lean sources in dependency order with warnings treated as errors. It then audits the reports emitted by Lean. It requires no Python numerical libraries.

The expected final line is `Verified Randic.maximal_randic : Randic.MaximalRandic`. See [the build transcript](full-build.log), [the final theorem output](RandicComplete.log), and [the proof map](STATUS.md).

## Trust and provenance

The final axiom report contains `propext`, `Classical.choice`, `Lean.ofReduceBool`, and `Quot.sound`. The finite computations use `native_decide`, so verification also trusts Lean's compiler and runtime. The analytic cost theorem and the global deficit theorem use only the three standard logical axioms. The proof uses no placeholders or project-specific axioms.

Python launches Lean and checks the transcript. Integer witness vectors and relabeling hints are inputs to Lean checkers. Their generators are outside the proof and are unnecessary for reproduction.

The [v2.0.0 formalization](https://doi.org/10.5281/zenodo.25520523) builds on the candidate manuscript and the [original project archive](https://zenodo.org/records/25460175). It makes no claim of independent review or priority. See [LICENSE](LICENSE) for the original terms.
