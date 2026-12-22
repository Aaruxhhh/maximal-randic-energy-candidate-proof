# Audit of the maximal Randić energy statement

**Verdict.** The checked theorem implies Conjecture 2 on page 516 of [Allem, Molina and Pastine, MATCH 82 (2019)](https://match.pmf.kg.ac.rs/electronic_versions/Match82/n2/match82n2_515-528.pdf#page=2). Section 2 defines the benchmarks. The authors attribute the problem to [Gutman, Furtula and Bozkurt (2014)](https://doi.org/10.1016/j.laa.2013.06.010). I could verify the original abstract and definitions, but could not retrieve the conjecture paragraph from the 2014 full text. A [second published restatement](https://match.pmf.kg.ac.rs/electronic_versions/Match87/n3/match87n3_729-744.pdf#page=2) agrees on the extremizers and order ranges. Exact wording and intent about uniqueness in 2014 remain unconfirmed.

| Attack | Result |
|---|---|
| Wrong matrix or energy | RandicSpectral uses the reciprocal square root of the product of the two degrees on edges, zero elsewhere, and sums absolute Hermitian eigenvalues indexed by the whole vertex type. There is no extra scaling in the conclusion. |
| Missing graph classes | RandicTarget quantifies over every finite connected simple graph in Type. Finite labels suffice up to isomorphism. No tree, degree, core, parity-specific size cutoff or competitor assumption is imposed on the input. |
| Vacuous benchmark sizes | RandicStatementAudit.odd and .even directly derive the inequality given just connectedness and parity. The canonical parameters are floor(n/2) for odd n, and floor(n/4), floor((n-2)/4) for even n. RandicStatementAudit.orders proves order and balance for every positive n. |
| Wrong sun | In RandicTarget, none is a center, false marks the inner arm vertex and true its tip. Equal arm indices and opposite bits give the sole internal edge per arm. The double construction takes a disjoint sum and adds exactly the center edge. RandicStatementAudit.sun_ok and .pair_ok prove connectivity. |
| Overstated uniqueness | The upper bounds in the 2019 formulation hold. The equality classification is an additional result. At n = 3 the triangle also attains 2, proved by RandicStatementAudit.triangle_tie. An assertion that every maximizer is a tree at every order would be false. |
| Hidden premise | The checked term has type Randic.MaximalRandic. The original counting-law route is bypassed by signed Gram certificates. The final axiom report lists propext, Classical.choice, Lean.ofReduceBool and Quot.sound. Native decision procedures trust the compiler and runtime. |

## What changed in v2.1.0

The [audit module](../Proof/RandicStatementAudit.lean) is a required part of the default check. The [corollaries](../Proof/RandicCorollaries.lean) use energy invariance under graph isomorphism to prove the converse equality implications. Counting parent edges and using connectivity proves tree membership. A tree on three vertices has two edges, so it cannot be the triangle. The final theorem on maximizers quantifies over competing graphs on any finite vertex type of the same order.

The [fresh report](../verification/build.json) records 95 source hashes and all 121 requested axiom sets. The target and spectral files have the same contents as in v2.0.0. The [older logs](../verification/previous/) document earlier checks and use the old filenames.

[Small-graph enumeration](../supplementary/replay_small_graphs.py) independently constructs labeled graphs of orders 1 through 6. It compares floating-point energies and all labelings of the predicted maximizers with tolerance 1e-10, including the triangle at three. All 27,476 connected graphs passed. Run `python supplementary/replay_small_graphs.py` from the repository root with NumPy installed. This is a diagnostic. The proof for unbounded order comes from Lean.

The audit was conducted with AI within this project. It does not constitute external review or an independent implementation of the Lean kernel.
