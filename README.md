# Maximal Randić energy of connected graphs

Which connected graph on a fixed number of vertices maximizes Randić energy? This candidate computer-assisted proof addresses [Conjecture 2 of Allem, Molina and Pastine](https://arxiv.org/abs/1811.08776), attributed to Gutman, Furtula and Bozkurt. It proposes the sun at odd orders and the balanced double sun at even orders, with the triangle also attaining equality at order three.

[Read the manuscript](randic-proof.pdf) · [Lean verification status](STATUS.md) · [Build log](run.log) · [Zenodo v1.1.0](https://doi.org/10.5281/zenodo.25476689) | [Zenodo version history](https://doi.org/10.5281/zenodo.25460174)

## Version 1.1.0

The manuscript reduces the problem to a finite collection of interval comparisons. The certificate contains 95 starting boxes, 183 subdivisions and 278 terminal boxes. Of the terminal boxes, 149 cover unbounded intervals.

- Lean 4 replays all 461 nodes and checks 10,632 distinct endpoint queries counted across the rows. The concrete computation uses `native_decide` and trusts Lean's compiler.
- The formalization includes the determinant integral, the forest inequality for normalized rows and several graph and matrix estimates. The [axiom report](run.log) covers 93 selected declarations, including the 34 previously supplied.
- The [v1.0.1 audit](REVIEW.md) explains the corrected C# rounding at orders 6, 8 and 10. The additional C# polynomial check now covers all 461 nodes.

**Review status.** This is an unrefereed research draft. The Lean formalization is partial. The graph reduction, spectral interpretation of the root counts and final theorem still require formal proof. Aarush Rawal curated the AI-generated argument and code.

## Lean 4

See [setup and reproduction](LEAN.md) and [the open theorem statement](RandicTarget.lean). The build treats warnings as errors. Its Python launcher compiles the Lean sources in a fresh directory.

## Reproduce the main check

Use Python 3.10+ in this directory. These commands require only the standard library. The generator rewrites cases.csv, so use a working copy for regeneration.

```
python -I audit.py
python -I verify.py
python -I audit.py
python -I full_sturm_all461.py
python -I regressions.py
```

The certificate has 95 initial boxes, 183 splits and 278 terminal boxes, including 149 unbounded ones. The minimum scaled margin is 3988 at nodes 40 and 81. The SHA-256 digest is C408D4A5924D7400B5699A5AFCB7C2A8EAB67AD43ADBF2BA694F6BA0728FB024.

| File | Scope |
|---|---|
| verify.py | Generates the boxes, subdivisions and comparisons by Newton identities and Descartes' rule. |
| audit.py | Reconstructs the starting boxes, proves coverage of each split, checks scalar bounds, and verifies all spectral brackets, thresholds and margins via inertia and rational enclosures. |
| full_sturm_all461.py | Verifies all 10,632 endpoint counts with Sturm chains and a second inertia calculation using block pivots. Shares its matrix construction between the two counts. |
| VerifyRandic.cs | Rechecks coverage and comparisons with exact inertia. This revision also compares the polynomial counts at all 10,632 endpoints. |
| regressions.py | Tries 12 certificate corruptions. With --csharp it also tests three C# intervals against tighter rational enclosures. |

On Windows with the .NET Framework C# compiler, use PowerShell in this directory.

```powershell
.\Verify-Randic.ps1
python -I regressions.py --csharp
```

The regression test also accepts an explicit path to a trusted earlier VerifyRandic.cs instead of --csharp. The v1.0.1 file should fail this test. The Python audit is sufficient to reproduce the certificate without compiling C#.

## Additional tests

With NumPy and NetworkX installed, run the following without Python optimization flags.

```
python enum_s89.py
python challenge.py all
```

The broad test skips the fine cost table and forest pruning in the finite stage. It still uses the structural bounds from the manuscript. The atlas and stress checks use full graph matrices. See REVIEW.md for details.

To rebuild the manuscript, run `tectonic randic-proof.tex`.

## License

The code and certificate use the MIT license. The manuscript and documentation use CC BY 4.0. See [LICENSE](LICENSE).
