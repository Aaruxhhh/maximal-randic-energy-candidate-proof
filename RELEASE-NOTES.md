# v2.1.0 · Local release candidate

Combines the proposed maintenance and mathematical updates in a single revision. No separate v2.0.1 was published. No new DOI has been assigned.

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
