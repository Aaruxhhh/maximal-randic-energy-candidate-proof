# v2.1.0 · Equality cases, tree corollaries and stronger verification

**Zenodo DOI** [10.5281/zenodo.25531839](https://doi.org/10.5281/zenodo.25531839)

The DOI-stamped PDF and ZIP include citation updates made after archiving. The proof sources and certificates are identical to those in the original tag.

This version adds formal proofs of the full equality classification and the tree corollaries. The original conjecture statement and energy definition are unchanged from [v2.0.0](https://doi.org/10.5281/zenodo.25520523).

## Mathematics

- The original target and energy definition are unchanged. The new module proves both directions of equality for each parity and proves that suns and double suns are trees.
- It derives the sharp tree bound with uniqueness and proves that every connected maximizer at order at least four is a tree. The triangle and three-vertex path tie at order three.
- The integrated statement audit verifies benchmark orders, connectivity, the parity formulations and the triangle tie.

## Verification

- Check the Lean version and commit, mathlib revision and eight dependency checkouts. Verify all 95 Lean source hashes, three certificate inputs, project configuration and a separate list of 121 reports.
- Check signs, integer syntax and matrix dimensions before accepting Gram witnesses. Replay seven corruptions against the Gram checker. Keep the root-bracket checks as supplementary evidence.
- Supply a portable Lake project, a Windows and Linux workflow, a fresh local build log and a JSON report with timings and axiom sets.
- Keep native evaluation explicit. The proof depends on Lean.ofReduceBool and trusts the compiler and runtime. Independent review remains pending.

## Reading

The paper adds an abstract, prior-work comparison, the Das–Sun and Gao references, a byline and a personal note. The five-page guide explains the compression, analytic estimate, finite certificates and trust assumptions. The repository now separates formal sources, certificates, verification evidence, supplementary computations and documentation.
