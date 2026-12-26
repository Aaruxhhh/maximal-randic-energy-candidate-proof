# Maximal Randić energy of connected graphs

**v2.1.0 · preprint · Lean 4.19.0**

[Five-page reader’s guide](docs/readers-guide.pdf) · [Paper](randic-proof.pdf) · [Reproduction](LEAN.md) · [Build report](verification/build.json)

Which connected graph on a fixed number of vertices has the most Randić energy? For odd order, take a center and attach two-edge arms. For even order, join two centers and split the arms as evenly as possible. These graphs are called a **sun** and a **balanced double sun**.

The maximizer is unique up to relabeling except at order three. The three-vertex path and the triangle both have energy 2. Among trees, the maximizer is unique at every positive order. Every connected maximizer on at least four vertices is a tree.

The upper bounds are [Conjecture 2, page 516, Allem, Molina and Pastine (2019)](https://match.pmf.kg.ac.rs/electronic_versions/Match82/n2/match82n2_515-528.pdf#page=2), attributed there to [Gutman, Furtula and Bozkurt (2014)](https://doi.org/10.1016/j.laa.2013.06.010). The equality classification is an additional result. See the [statement audit](docs/STATEMENT-AUDIT.md) for the scope and limits of that attribution.

## How the proof works

```mermaid
flowchart TD
  A["Finite connected simple graph"] --> B["Remove pendant pieces and compress repeated arms"]
  B --> C["Bound the energy deficit using local costs and a forest"]
  C --> D["A competitive core has at most nine vertices"]
  D --> E["Handle benchmark shapes and small cases directly"]
  D --> F["95 starting boxes for the remaining possibilities"]
  F --> G["183 splits give 278 terminal boxes"]
  G --> H["Check signed Gram bounds with integer arithmetic"]
  H --> I["Sharp upper bounds and equality cases"]
  E --> I
```

The 461 records describe a subdivision with 183 internal nodes and 278 leaves. Intervals can be unbounded. The theorem has no upper limit on graph order.

## What to inspect

| Question | Where to look |
|---|---|
| What is being measured? | [Matrix and energy](Proof/RandicSpectral.lean) |
| What did Lean prove? | [Original target](Proof/RandicTarget.lean) and [final theorem](Proof/RandicComplete.lean) |
| Are the benchmarks admissible? | [Statement audit](Proof/RandicStatementAudit.lean) |
| When does equality hold? | [Equality and tree proofs](Proof/RandicCorollaries.lean) |
| How do the finite checks work? | [Witness checker](Proof/RandicWitness.lean), [coverage](Proof/RandicCoverage.lean) and [corruption tests](Proof/RandicGramTests.lean) |
| How do the lemmas fit together? | [Proof map](docs/PROOF-MAP.md) |

## Reproduce

With Python 3.10+, Git, Lean 4.19.0 and the pinned compiled mathlib checkout, run

```sh
python -I check.py --mathlib PATH_TO_MATHLIB --lean PATH_TO_LEAN --jobs 4 --report local-result.json
```

The verifier builds 95 modules in an empty directory, checks the type of the final proof and compares 121 axiom reports with a [fixed list](verification/claims.txt). See [setup](LEAN.md), the [transcript](verification/full-build.log) and the [Windows and Linux workflow](.github/workflows/verify.yml). The included build evidence comes from Windows. [GitHub Actions](https://github.com/Aaruxhhh/maximal-randic-energy-candidate-proof/actions/workflows/verify.yml) lists hosted runs separately.

The finite proof uses native evaluation. The final theorem depends on `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. Verification relies on the compiler, runtime and imported libraries. Independent mathematical review is pending. No claim of priority is made.

## A note from Aarush

I started this because I was curious how far I could get with a maths problem that people had already spent years on. At first, getting an answer sounded like the hard part. Then I had an answer and no idea how to tell if it was right.

That’s what got me interested in Lean. I kept asking what could go wrong, especially with the cases that were too big to check by hand. If you spot a mistake or get stuck trying to run the proof, I’d really like to hear about it.

[Aarush Rawal](https://orcid.org/0009-0006-0951-9644) directed the investigation and curated the materials. Generative AI produced the argument, manuscript, formalization and code. [Questions and corrections](https://github.com/Aaruxhhh/maximal-randic-energy-candidate-proof/issues) are welcome.

[Aarush Rawal’s personal website](https://aaruxhhh.github.io/) includes an interactive illustration of the sun and balanced double sun.

## Citation and license

Aarush Rawal. *Maximal Randić Energy of Connected Graphs — A Computer-Assisted Proof and Lean 4 Formalization of the Gutman–Furtula–Bozkurt Conjecture*. Preprint, v2.1.0. Zenodo, 22 December 2026. [10.5281/zenodo.25531839](https://doi.org/10.5281/zenodo.25531839).

[Zenodo archive for all versions](https://doi.org/10.5281/zenodo.25460174) · [Previous release, v2.0.0](https://doi.org/10.5281/zenodo.25520523)

[Citation metadata](CITATION.cff) · [Changes](CHANGELOG.md) · [Manuscript and guide CC BY 4.0, code MIT](LICENSE)
