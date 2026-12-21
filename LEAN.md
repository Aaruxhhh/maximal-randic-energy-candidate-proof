# Maximal Randić energy in Lean 4.19

**Partial formalization.** The graph theorem and the uniqueness clause remain open in this package. The definition Randic.MaximalRandic in RandicTarget.lean gives the exact goal. A successful run proves the declarations listed in RandicCheck.lean. The command #check applied to the goal checks its type only.

The original two modules and cases.csv come from [the v1.0.1 archive](https://zenodo.org/records/25460175). Their contents are unchanged. See LICENSE for the original terms.

## Reproduction

The tested configuration uses Lean 4.19.0 and Mathlib v4.19.0. The supplied lean-toolchain records the compiler version. The launcher uses only the Python standard library, invokes Lean directly, and has no role in generating boxes, constructing matrices or deciding comparisons.

On the original Windows machine, run the following from this directory.

```
python -I check.py
```

Elsewhere, prepare a Mathlib checkout at v4.19.0 with its matching dependencies and compiled modules. The following command from that checkout can fetch the needed official cache.

```
lake exe cache get Mathlib.LinearAlgebra.Matrix.Spectrum Mathlib.LinearAlgebra.Matrix.PosDef Mathlib.LinearAlgebra.Matrix.Block Mathlib.Combinatorics.SimpleGraph.Path Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Analysis.SpecialFunctions.Integrals Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Algebra.Order.Field.Rat
```

Then run the following from the directory holding LEAN.md, substituting the absolute paths to Mathlib and Lean. Use the actual 4.19.0 executable. The optional --jobs 1 setting lowers peak memory.

```
python -I check.py --mathlib PATH_TO_MATHLIB --lean PATH_TO_LEAN --jobs 1
```

The launcher checks the SHA-256 of cases.csv, copies sources into a new temporary directory, compiles in dependency order with warnings treated as errors, imports the modules together and audits the reported axioms. It does not reuse local project object files. The Mathlib build and Lean installation are trusted inputs. The captured output is in run.log.

## How the certificate is checked

1. RandicBoxes.lean generates paths, cycles, three-arm cores and cycles with a tail at sizes 2 to 9. It applies the cost table and counts the spanning-forest edges by component merging. The 95 initial boxes are generated in Lean. The theorem divide_covers handles arbitrary natural arm counts with no cutoff.
2. RandicArithmetic.lean constructs the rational directed matrix from a box, clears denominators, uses traces of integer powers to compute Newton coefficients and checks all proposed eigenvalue brackets by shifted sign variations. It checks square-root brackets by integer inequalities. Only the list of proposed root endpoints is extracted as numerical input. The full canonical row, including the shape, intervals, answer, bounds and root list, must agree with the supplied text.
3. RandicReplay.lean checks the partition tree and proves that successful replay covers every assignment in every starting box. RandicCertificate.lean reads the CSV at compile time. The header and whitespace around rows are ignored by the Lean parser. The launcher also checks the exact bytes.
4. RandicTests.lean counts the 10,632 distinct endpoint queries summed over rows, checks the per-shape counts and tests five corruptions. Repeated queries can occur where eigenvalues have multiplicity.
5. RandicBounds.lean proves that the computed lower threshold is conservative in real arithmetic, including the nested radical. RandicBridge.lean proves how exact root counts would locate sorted real eigenvalues with multiplicity. Its CountLaw is a mathematical hypothesis. The code has no proof that the matrix polynomial and its shifted sign variations have the required spectral meaning.

## Trust and limitations

The replay and tests use native_decide. Their proof dependencies include Lean.ofReduceBool, so they trust the compiler. The symbolic proofs such as replay_covers, matrix_limit and graph_integral have separate axiom reports. The supplied 34 selected statements use only standard axioms. No result depends on sorryAx.

The arithmetic check covers all 461 rows, including the 183 subdivisions. The 278 terminal boxes include 149 with at least one infinite interval. A split is a refinement operation. A terminal box has passed a strict comparison. Validation of all rows still leaves the mathematical steps in STATUS.md.
