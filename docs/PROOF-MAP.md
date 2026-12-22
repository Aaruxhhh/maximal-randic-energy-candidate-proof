# Proof map and verification status

**Lean has accepted the full target.** The proof declaration is [Randic.maximal_randic](../Proof/RandicComplete.lean). There are no open mathematical obligations in its formal proof. The earlier list of open tasks in v1.1.0 is superseded.

The [statement audit](../Proof/RandicStatementAudit.lean) and [corollaries](../Proof/RandicCorollaries.lean) derive the canonical parameter choices, equality equivalences and tree results from the original theorem. The [axiom list](../verification/claims.txt) includes these results.

## How the pieces fit

| Step | Main source files | Result |
|---|---|---|
| Target and extremizers | RandicTarget, RandicSpectral, RandicResolved, RandicExtremal | Defines the graph energy and both benchmarks. Proves transfer across isomorphisms and optimal balance within double suns. |
| Decomposition | RandicSmall, RandicChain, RandicPendant, RandicPieces, RandicOrnament, RandicMarkedDegrees | Handles orders one through three and adjacent arms. Produces the connected core, direct leaves, two-edge arms, graph isomorphism and degree restrictions. |
| Global inequality | RandicEquationThree, RandicGraphDeficit, RandicGlobalDeficit | Bounds the deficit by the sum of local costs plus one sixteenth per edge of an arbitrary light common-neighbor forest. Provides the component-color form used in the reduction. |
| Local charges | RandicQuadratic, RandicBare, RandicCorrection, RandicDirect, RandicLeaf, RandicCharge | Derives the numerical cost table from the local spectral matrices, including all arm counts. |
| Structural bound | RandicActualBill, RandicBill, RandicSparse, RandicGrow | Deduces the payment inequality, then bounds the core of a competitive graph by nine vertices with maximum degree three and at most one branch. Extends a partial labeling one vertex at a time to obtain a certified shape. |
| Finite comparisons | RandicWitness, RandicGram, RandicCertMass, RandicCoverage, RandicLift | Checks 461 proof records, proves interval coverage and converts strict spectral bounds into inequalities for graph energies. |
| Exceptions and assembly | RandicNoLeaves, RandicTinyDuo, RandicOne, RandicMany, RandicComplete | Handles the one-vertex and two-vertex exceptions and combines the remaining cases to prove the original statement. |

### The local estimates

For no direct leaves the formal proof uses a determinant comparison with a linear factor in x² and a quadratic expression. The two nonnegative parameters with sum s and product v exist when s² ≥ 4v. Factoring the quadratic gives its integral from the scalar kernel integral. This yields the required bound at the cubic threshold without an eigenvalue interlacing argument. The direct-leaf correction uses the arctangent integral and the already checked forest-gain integral. The original scalar enclosure lemmas supply the numerical cutoffs.

### Certificate coverage

The 95 starting boxes include unbounded intervals of arm multiplicities. Splitting them produces 183 subdivision records and 278 terminal certificates. The total of 461 counts nodes in this subdivision forest. Each terminal certificate bounds a family of graphs.

The decisive comparison uses signed sums of outer products from `gram.txt`. Lean checks integer inequalities for the approximation residual and the strict mass budget. The spectral estimate charges the full residual allowance, so the exact origin of the proposed integers is immaterial. `extensions.txt` supplies candidate relabelings. Lean checks the mappings, adjacency and relevant degree conditions. The graph classifier applies these finite checks to an arbitrary competitive graph.

The older `cases.csv` root-bracket replay and corruption tests remain reproducible. The separate theorem in RandicBridge about locating eigenvalues assumes an abstract counting law. The final theorem never uses that route. The Gram certificate supplies the strict bounds.

### Trust boundary

The reports for `Randic.Global.graph_deficit`, `Randic.Global.Site.charge_bound`, `Randic.Pendant.actual_bill` and `Randic.Pendant.one` list only `propext`, `Classical.choice` and `Quot.sound`. The final theorem also lists `Lean.ofReduceBool` because the finite proof uses native evaluation. A fully kernel-reduced version without this compiler dependency has not been provided. No placeholder, custom axiom or unverified spectral counting hypothesis appears in the theorem's dependencies.

Review of whether the mathematical statement captures the intended conjecture remains a human task. The original graph definitions and quantifiers are available directly in RandicSpectral.lean and RandicTarget.lean. No external review or historical priority claim follows from the build.
