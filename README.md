# Maximal Randić energy of connected graphs

**v2.0.0 · Lean 4.19.0**  
[Read the paper](randic-proof.pdf) · [Final theorem](RandicComplete.lean) · [Reproduce the build](LEAN.md) · [Verification transcript](full-build.log)

Among finite connected simple graphs of a given order, a sun maximizes Randić energy at odd order and a balanced double sun does so at even order. The maximizer is unique up to isomorphism except at order three, where the triangle ties the three-vertex path.

This is the sun and balanced double sun conjecture attributed to [Gutman, Furtula and Bozkurt](https://doi.org/10.1016/j.laa.2013.06.010), stated as [Conjecture 2 by Allem, Molina and Pastine](https://match.pmf.kg.ac.rs/electronic_versions/Match82/n2/match82n2_515-528.pdf#page=2).

## What Lean verified

```lean
Randic.maximal_randic : Randic.MaximalRandic
```

The [target](RandicTarget.lean) and [energy definition](RandicSpectral.lean) match v1.1.0 byte for byte. A clean build compiled 92 modules and checked 106 axiom reports. The argument handles graphs with cycles and has no upper limit on graph order.

The finite certificate covers 95 starting boxes with 183 subdivisions and 278 terminal records. Lean proves that the subdivisions cover every admissible assignment. Signed Gram certificates establish the strict spectral bounds for the terminal boxes. [Follow the proof](STATUS.md).

## Reproduce

With Python 3.10 or newer, Lean 4.19.0 and a compiled mathlib v4.19.0 checkout, run

```sh
python -I check.py --mathlib PATH_TO_MATHLIB --lean PATH_TO_LEAN --jobs 4
```

The verifier builds in an empty directory. The expected last line is `Verified Randic.maximal_randic : Randic.MaximalRandic`. See [setup instructions](LEAN.md) for details.

## Trust and review

The [final dependency report](RandicComplete.log) lists `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. The finite computations use `native_decide` and trust Lean’s compiler and runtime. There are no project-specific axioms or proof placeholders.

[Additional audit](HOSTILE-AUDIT.md) · [Axiom reports](RandicCheck.log) · [Changes](CHANGELOG.md)

[Aarush Rawal](https://orcid.org/0009-0006-0951-9644) curated the AI-generated argument, formalization and code. Independent review is pending. No priority claim is made. Section 12 of the manuscript discusses overlapping work.

## Citation and licensing

Aarush Rawal (2026). *Maximal Randić Energy of Connected Graphs* (v2.0.0). Zenodo. [10.5281/zenodo.25520523](https://doi.org/10.5281/zenodo.25520523)

[Zenodo DOI for all versions](https://doi.org/10.5281/zenodo.25460174) · [Citation metadata](CITATION.cff) · [License](LICENSE)

The manuscript is available under CC BY 4.0 and the code under MIT. Cite the specific archived version you used.
