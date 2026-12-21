# Lean verification status

**The full conjecture remains unproved in Lean.** The exact statement is the definition Randic.MaximalRandic. It quantifies over finite connected simple graphs, compares energies to actual sun and balanced double sun graphs, and includes the order-three exception. The file does not assume this proposition or introduce a placeholder proving it.

## What the compiled declarations say

| Subject | Declarations | Meaning |
|---|---|---|
| Original submission | 20 selected statements in RandicAnalytic and 14 in RandicAnalyticExtended | The two unmodified sources were checked. The selection includes one declaration written with the lemma keyword in the first module. |
| Graph definitions | hermitianR, sun_order, double_order, balanced_exists | The Randić matrix is Hermitian. The defined benchmark graphs have their stated orders, and balanced sizes exist for every positive even order. |
| Spectral mass | diagonal_bound, rotated_bound, orbit_bound, sign_contraction, contracts | The sum of absolute eigenvalues of a real symmetric matrix cannot increase under a finite convex mixture of orthogonal conjugates, or under the entry factors arising from a list of sign cuts. |
| Determinant integral | scalar_integral, determinant_integral, graph_integral, complex_shift, complex_integral | For a real symmetric A, the integral from 1/r to r of log of the squared modulus of det(I + ixA), divided by x², tends to π times the sum of absolute eigenvalues as r tends to infinity. |
| Forest estimate | gram_log_bound, projected_diag, forest_log_gain | For invertible complex matrices with unit rows, subtracting each parent's projection gives a valid logarithmic determinant penalty. The parent must have an earlier index, except for zero coefficients. |
| Common-neighbor graph | two_classes, common_components, two_step_degree, branch_degree, no_branch_degree, at_most_one_cycle | A connected graph has at most two common-neighbor components. The degree estimates and edge budget follow under the stated restrictions on branch vertices. |
| Core bound | core_count_bound, max_core_degree | Given the aggregate costs and forest counts, the numerical consequences include at most nine vertices and maximum degree three. |
| Infinite intervals | divide_covers, replay_covers, starting_boxes_covered | Every assignment in a generated starting box is contained in a passing box with the same core. This works with unbounded intervals. |
| Rounding | root_lower, outer_lower, threshold_lower, enclosed_bound | The actual program's accepted square-root inequalities imply the conservative real lower threshold. Proposed half-open intervals imply the upper bound on the sum of absolute values. |
| Matrix comparison | locate, numerical_limit, matrix_limit, all_boxes_limit | Sorted spectra satisfying CountLaw are enclosed. Combined with a sign-cut representation the resulting matrix satisfies a strict energy bound. The hypotheses matter. |

## What remains to prove

1. **Spectral interpretation of the checker.** CountLaw in RandicBridge.lean requires that for each integer x, the shifted sign variation count equals the number of scaled eigenvalues strictly above x. The proof needs the directed-to-symmetric similarity, the Newton recurrence and scaling for the implemented arrays, and the real-rooted sign-variation argument with zeros and repeated roots. The arithmetic tests alone cannot establish that interpretation.
2. **Arm reduction and benchmarks.** Construct the core and attached vertices of a general connected graph, handle exceptional paths, prove the orthogonal decomposition and its effect on spectral mass and zero modes. Derive the exact spectra and deficits of the benchmark graphs, including zero-arm cases.
3. **Local determinant to global cost.** Instantiate block elimination on arbitrary pendant sets, normalize the resulting rows, and obtain their correlations. Apply the forest lemma, integrate its gain, and identify local costs with the cubic and leaf estimates. The determinant integral, abstract forest estimate and many scalar inequalities are available separately.
4. **Graph enumeration.** Prove the remaining deletion and spanning-forest estimates and the classification up to isomorphism. Derive the cost-table pruning formally. Show every surviving decorated core occurs in the generated list of boxes. The replay theorem starts at that list.
5. **Final comparison.** Construct the sign cuts and ratios for every actual compressed graph. Identify the real limit in RandicBounds with the appropriate benchmark deficit, then combine the analytic exceptions, strict comparisons and isomorphism arguments.

These are substantive mathematical obligations. None is silently installed as an axiom. In particular, all_boxes_limit accepts a point in the generated list and a count law. It cannot by itself be applied to an arbitrary connected graph.

## Alternative proof of the forest penalty

For a normalized matrix A let G = AA* and assign a parent p(i) earlier in the order, or a zero coefficient at a root. Let cᵢ = Gᵢₚ₍ᵢ₎ at a child, zero at a root. Form T by subtracting cᵢ times the original parent row from row i. T is unit lower triangular, so B = TA has det B = det A. The i-th diagonal entry of BB* is 1 − |cᵢ|². Apply log u ≤ u − 1 to the positive eigenvalues of BB* and sum. This gives

    log |det A|² ≤ trace(BB*) − n = − Σᵢ |cᵢ|².

The Lean proof in RandicForest.lean uses this argument for arbitrary finite square complex matrices. It directly yields the logarithmic penalty used in the manuscript, without needing a bound on a logarithm for each separate edge.

## Certificate statistics

| Shape | Roots | Split nodes | Terminal boxes | All nodes |
|---|---:|---:|---:|---:|
| Path | 65 | 162 | 227 | 389 |
| Cycle | 21 | 10 | 31 | 41 |
| Three arms | 6 | 7 | 13 | 20 |
| Cycle with tail | 3 | 4 | 7 | 11 |
| Total | 95 | 183 | 278 | 461 |

The algorithm uses T = 2²⁸. The negative controls perturb the first numerical root bound, omit a child, substitute a duplicate row, alter a target endpoint and relabel a split as a pass. The report in run.log lists the precise axiom dependencies for each selected result. The native compiler is trusted for the concrete finite computations.
