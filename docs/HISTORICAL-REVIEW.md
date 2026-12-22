# Historical audit of v1.0.1

This report predates the v1.1.0 Lean work. See [verification status](PROOF-MAP.md) for the subsequent build.

**Verdict.** I found a reproducible error in the supplementary C# verification, two overbroad statements in the manuscript, and several problems with how the scope of the checks was described. I found no counterexample to the theorem or unresolved gap in the all-graphs reduction during this review. This is an AI audit. External mathematical review remains outstanding.

## Which version was examined?

The [Zenodo v1.0.1 archive](https://zenodo.org/records/25460175) has MD5 cf7c2889432a2e1ba0f1ee881324279f, matching the record. All 17 files were compared. The local download fills in the DOI placeholders in README.md and CITATION.cff. The other 15 files match exactly, including the PDF, TeX source, certificate and verifier sources. The generator, cases.csv and challenge.py are unchanged from the earlier workspace audit. The newer Python audit adds explicit concavity and tied-minimum checks.

## Findings in the released version

### 1. A C# interval error is real, but the small cases survive

In VerifyRandic.cs, BenchmarkBounds near line 158 is also called from VerifyConstants at line 266 with L = 4. It forms the lower endpoint using (L − 6) times the lower approximation of 1/√2. The factor is −2, so this term needs the upper approximation instead. The reverse change is necessary for the upper endpoint. The C# success message alone did not catch this.

I compiled the released implementation and invoked the actual routine. I compared each returned rational interval with a much tighter enclosure at denominator 10^65 using integer square roots. For n = 2d, h = d − 1, v = 1/((1 + floor(h/2))(1 + ceil(h/2))), the reference expression is 2 − √2 + √(4 − 2hv + 4√v).

| Order | Released C# interval | Revised C# interval |
|---|---|---|
| 6 | Lower endpoint exceeds the true value. Endpoints are reversed. | Encloses reference |
| 8 | Upper endpoint falls below the true value. | Encloses reference |
| 10 | Lower endpoint exceeds the true value. | Encloses reference |

The corrected comparisons all pass. The Python audit already sorted these endpoints. All 461 tree nodes use L ≥ 6 and were unaffected. The comparison margins for the three separate cases are much larger than the rounding errors. This revision adds a regression test and detects reversed bounds.

### 2. Clarify two quantifiers in the proof

* **Section 3, original PDF page 6.** The real-part identity holds for every distinct pair, but the lower bound by 2x² requires a common neighbor. Adjacent vertices of a chordless four-cycle have none. The forest only uses pairs with a common neighbor. The revised proof fixes an edge of that forest first.
* **Section 5, original PDF page 8.** The condition d ≥ 4 alone fails to exclude the listed exception (k,m,u) = (1,2,1). A branch has k ≥ 3, which excludes all three exceptions directly. The conclusion and enumeration stand.

### 3. Scope of the verification

* The original README's blanket coverage statement overstates the checks. All 461 nodes had C# inertia tests, while the C# polynomial comparison used 83 nodes and 1,896 endpoints. The revised version checks all 461 and all 10,632. These are overlapping methods with shared assumptions.
* The Sturm program's original header claimed a fresh tree comparison. Its code checks spectral brackets. Coverage is checked separately in audit.py and C#. The revised header reflects that scope. Both assertion-dependent supplementary Python scripts now refuse optimized mode, which otherwise disables their assertions.
* The 34 selected Lean statements include 19 theorem declarations and one selected lemma in the first module, plus 14 theorems in the second. For example, the sign-flip result checks entries of a five-by-five example, the inner-product result is a ring identity, and the core-size results assume the numerical constraints. The sources do not derive the full graph theorem. I inspected their statements without running Lean or changing those files.

## Analytic review

* **Reduction and equality.** Checked the disjoint-arm exceptions P3 and P4, one-time deletion using original degrees, disconnected artificial pairs and the zero-arm double sun. The ±√2 eigenvalues survive because every removed pair has eigenvalues ±1 in scaled units. The derivative in the balancing argument can vanish at an endpoint only. Strict comparison of all other cases preserves uniqueness except for K3 at order three.
* **Source check.** The [v1 preprint, page 4](https://arxiv.org/pdf/1811.08776v1#page=4) gives √5 at n = 6 in the equal-arm display. The random-walk spectrum of P6 gives 2 + √5, in agreement with equation (1). The revision states this separately from the [graph conjecture on page 2](https://arxiv.org/pdf/1811.08776v1#page=2).
* **Determinant and forest.** The Schur step uses transpose, while row norms and projections use conjugation. I replaced the long endpoint argument with a pointwise log inequality. Integrating only its outer expressions suffices. A child's preceding span contains its original parent row. Repeated common neighbors contribute with the same real sign.
* **Local costs and core size.** Rechecked the negative-root cubic, strict branch bound, direct-leaf cases, both component counts and the four shapes. The maximum-degree statement for the common-neighbor graph now says “at most two.” Triangles and repeated two-step destinations do not increase the degree bound. The one-branch proof uses the remaining budget after the branch cost.
* **Infinite boxes.** The earlier separate-even-convexity argument is valid. The revision gives a direct average of diagonal sign conjugates to make simultaneous domination explicit. The infinite intervals have upper arm factor 1. The fixed finite subdivision tree proves coverage without a limiting argument.

## Test record

The original certificate passed before and after regeneration. Its SHA-256 digest remained unchanged. The revised C# verifier and both supplementary spectral calculations passed. Twelve corrupted CSV copies were rejected, including a false label, duplicate index, altered target, wrong eigenvalue bracket and invalid intervals.

| Supplementary test | Result |
|---|---|
| Broader finite calculation | 5,516 starts, 17,802 tested boxes, 6,143 splits, 11,652 universal passes and 7 exact singleton comparisons |
| Small full matrices | All connected atlas graphs at orders 2–7, plus 108,331 extensions at order 8, with isomorphic repeats |
| Trees | 13,140 nonisomorphic trees at orders 9–15, including seven benchmark trees |
| Targeted stress cases | 1,032 decorated graphs, 348 added-edge cases and 27 unbalanced double suns |
| Shape checks | At orders 8 and 9, 23 and 47 trees, and 38 and 80 unicyclic graphs of maximum degree at most three |

The order-eight extensions cover every connected isomorphism type. Delete a leaf of a spanning tree, then restore it with its original nonempty neighborhood. The only extra equality in the small graph tests was the triangle.

In the broad test NumPy proposes a rank-one expansion. Integer arithmetic bounds its trace norm by the sum of the rank-one norms, the sum of absolute residual entries and the entrywise rounding allowance. The singleton lower test uses an integer dual matrix divided by an upper bound on its operator norm from absolute row sums of its Gram matrix. These tests give additional ways to catch mistakes. They still depend on the analytic framework and cannot certify its validity by themselves.
