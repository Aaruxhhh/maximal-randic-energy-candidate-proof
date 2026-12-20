# Candidate Proof: Maximal Randić Energy of Connected Graphs

> **Status & Disclosure:** This is an **AI-generated candidate computer-assisted proof**, **not** an externally peer-reviewed or fully formalized proof. It was produced via prompted AI workflows and audited across five independent exact-arithmetic verification routes plus 34 partial Lean 4 lemmas. The curator (`Aarush Rawal`, ORCID: `0009-0006-0951-9644`) is not a mathematician and releases this repository openly so specialists can verify, formalize, or refute it.
>
> **DOI:** [10.5281/zenodo.25460175](https://doi.org/10.5281/zenodo.25460175)

## Target Conjecture

Conjecture 2 of Allem, Molina, and Pastine, [*Short note on Randić energy*](https://arxiv.org/abs/1811.08776) (*MATCH Commun. Math. Comput. Chem.* **82** (2019), 515–528), attributed to Gutman, Furtula, and Bozkurt (*Linear Algebra Appl.* **442** (2014), 50–57):

For every finite simple connected graph $G$ on $n \ge 1$ vertices, let $R$ be its Randić matrix ($R_{vw} = 1/\sqrt{d_v d_w}$ on edges, $0$ otherwise; $R=(0)$ for $n=1$) and $\mathcal{E}(G) = \lVert R\rVert_* = \sum_j |\lambda_j(R)|$:
- If $n = 2p + 1$ (odd): $\mathcal{E}(G) \le \mathcal{E}(S_p)$ (the sun graph).
- If $n = 2p + 2q + 2$ with $|p - q| \le 1$ (even): $\mathcal{E}(G) \le \mathcal{E}(D_{p,q})$ (the balanced double sun).
- Equality holds only for those graphs up to isomorphism, except at $n = 3$, where $K_3$ ties $S_1 = P_3$.

## Files

| File | Role | Dependencies |
|---|---|---|
| `randic-proof.tex` | Full editable LaTeX source of the candidate proof (compile on Overleaf or with `tectonic randic-proof.tex` to produce `randic-proof.pdf`). | TeX / Overleaf |
| `cases.csv` | 461-node certified proof tree (`95` starting boxes, `183` splits, `278` terminal boxes, `149` unbounded; tied min gap `3988 / 268435456` at Nodes `40` and `81`). SHA-256: `C408D4A5924D7400B5699A5AFCB7C2A8EAB67AD43ADBF2BA694F6BA0728FB024`. | Data |
| `verify.py` | Regenerates `cases.csv` using rational diagonal similarity, Newton identities, Descartes' rule, bisection at $T = 2^{28}$, and `isqrt`. | Python 3.10+ (stdlib) |
| `audit.py` | Hardened independent verifier: CSV schema validation, exact target rounding, rational enclosures ($P = 10^{15}$), `g''(c_max) < 0`, starting-box coverage + `a <= cut` partitions, Node `40`/`81` tie check, and `10,632` exact Sylvester inertia checks. | Python 3.10+ (stdlib) |
| `full_sturm_all461.py` | Independent verification of all `461` nodes / `10,632` endpoint queries via square-free integer Sturm chains and `2x2`-block congruence. | Python 3.10+ (stdlib) |
| `VerifyRandic.cs` / `Verify-Randic.ps1` | From-scratch portable C# 5 verifier (`BigInteger`): scalar inequalities at $10^{-30}$, schema/coverage, `10,632` exact Sylvester inertia checks, and `1,896` Faddeev–LeVerrier + Descartes cross-checks across `83` nodes. | Windows .NET Framework `csc.exe` |
| `RandicAnalytic.lean` | 20 Lean 4.19.0 theorems covering scalar bounds, double-sun monotonicity & balance, common-neighbor gains, cubic concavity, all 27 `(d, k, m)` pairs for `u=1`, one-vertex core, `k >= 4` exclusion, `s <= 9`, even-convex monotonicity, and rational similarity edge identities. | Lean 4.19.0 + Mathlib v4.19.0 |
| `RandicAnalyticExtended.lean` | 14 additional Lean 4.19.0 theorems (balance uniqueness, `d`/`u` monotonicity, `f_i = 0` similarity, `2x2` Schur & `4x4` `W_i`, imaginary cross-term cancellation, `D_x`/`D_y` sign flips, handshaking, parity, Descartes gap lemma). | Lean 4.19.0 + Mathlib v4.19.0 |
| `enum_s89.py` | Exhaustive check of `s = 8, 9` trees and `Delta <= 3` unicyclic graphs against the 4 core shapes and common-neighbor bounds. | Python 3.10+, `networkx` |
| `challenge.py` | Adversarial check using exact integer Weyl/dual witness bounds (`broad`, `atlas` for `n <= 8`, and `stress` families including trees `n = 9..15`). | Python 3.10+, `numpy`, `networkx` |

## Reproduction

### 1. Core exact-arithmetic checks (Python stdlib only)
```bash
python -I audit.py
python -I verify.py
python -I audit.py
python -I full_sturm_all461.py
```

### 2. Independent C# exact-arithmetic check (Windows, no Python needed)
```powershell
powershell -ExecutionPolicy Bypass -File Verify-Randic.ps1
```

### 3. Optional adversarial graph checks
```bash
pip install numpy networkx
python enum_s89.py
python challenge.py all
```

### 4. Partial Lean 4.19.0 check
Requires Lean 4.19.0 and Mathlib v4.19.0 (the local script expects `%LOCALAPPDATA%\WilsonLean419`; adjust paths if using a different Lean setup):
```powershell
powershell -ExecutionPolicy Bypass -File Verify-RandicLean.ps1
```

### 5. Build the PDF
Upload `randic-proof.tex` to [Overleaf](https://www.overleaf.com/) and compile, or run locally:
```bash
tectonic randic-proof.tex
```

## What Is Verified vs. What Still Needs Review

- **Independently checked across 5 exact algorithms (all 461 nodes, 10,632 endpoints):** Newton + Descartes (`verify.py`), Sylvester Schur-complement inertia (`audit.py`, `VerifyRandic.cs`), Faddeev–LeVerrier + Descartes (`VerifyRandic.cs`, 83 nodes), square-free integer Sturm chains (`full_sturm_all461.py`), and `2x2`-hyperbolic block congruence (`full_sturm_all461.py`).
- **Formally verified in Lean 4 (34 theorems, zero `sorry`, standard axioms only):** algebraic, scalar, concavity, monotonicity, Schur-block, sign-flip, and parity lemmas from Sections 1 and 3–7.
- **NOT yet in Lean / still needs human refereeing:** Section 2 (determinant-integral formula, complex-symmetric Schur complement, Hadamard's inequality, Gram–Schmidt along a forest, integrability as $x \to \infty$), the `SimpleGraph` arm-stripping / 4-shape reduction, matrix-level convexity of trace norm, and the full 461-node finite certificate connected to the spectral theorem.

## License

Dual-licensed: **MIT License** for all code (`.py`, `.cs`, `.ps1`, `.lean`) and **CC BY 4.0** for the manuscript (`randic-proof.tex` / compiled `randic-proof.pdf`). See `LICENSE`.
