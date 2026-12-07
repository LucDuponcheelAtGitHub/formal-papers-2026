# High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order Stochastic Gradient Descent (`arXiv:2605.26547v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Haishan Ye, *"High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order Stochastic Gradient Descent"*, `arXiv:2605.26547v2` (2026), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order Stochastic Gradient Descent*
- **Author(s)**: Haishan Ye
- **Copyright**: Copyright © 2026 Haishan Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26547 (`arXiv:2605.26547v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All statements in the active `arXiv:2605.26547v2` source (`zo_hp_stochastic_subgaussian_arxiv.tex`) were audited and formalized in Lean 4:

- Every numbered algorithm, assumption, proposition, theorem, corollary, and lemma in `zo_hp_stochastic_subgaussian_arxiv.tex` (Algorithm 1, Assumptions 1–3, Propositions 1–2, Theorem 1, Corollaries 2–3, and Lemmas 1–23) is proved unconditionally on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Note on the one-step descent inequality (Eq. (4.1) of Lemma 1, Section 4): the contraction factor is written as `1 - (μ * η_t / 2) * (⟪u_t, ∇f(x_t)⟫^2 / ‖∇f(x_t)‖^2)`, which algebraically equals `1 - (μ * η_t * ‖u_t‖^2 / 2) * ζ_t` and reduces to `1 - (2d / T_t) * ζ_t` under Algorithm 1's norm-normalized stepsize `η_t = 4d / (μ T_t ‖u_t‖^2)`; both the unnormalized and norm-normalized forms are proved in `StochasticAlgorithm.lean`.
- Explicit numerical constants (such as `zoSgConst = 8`, `zoScanConst = 2500`, `zoTimeScanConst = 15000`, `zoVarConst = 4`, `zoChiConst = 2`, `zoEnvConst = 512`, and `zoAbsConst`) instantiate the paper's universal constants so every statement—including the non-degenerate `d = 64` joint witness in `JointWitness.lean`—is constructively verified.

## Module Map

| Module | Contents | Paper Reference |
|:--- |:--- |:--- |
| `Assumptions.lean` | `HasLipschitzGradient`, strong/plain convexity bridges, `solutionSet`, `optVal`, `optGap` | Assumption 1, Eqs. (2.3)–(2.4) |
| `Concentration.lean` | Weighted/unweighted chi-square Laurent–Massart bounds and minimum `χ²(k)` bound | Lemmas 15–16 |
| `BetaProjection.lean` | Exact `Beta(1/2, (d-1)/2)` law and raw/centered moments for normalized Gaussian projections | Lemmas 20–21 |
| `MartingaleBounds.lean` | Ville's maximal inequality on `0 ≤ n ≤ N` | Lemma 17 |
| `HarmonicSums.lean` | Harmonic/inverse-square tail sums, §3 scales, and `ρ_K`, `ρ_{K,k}` bounds | Lemmas 13, 19 |
| `MaximalBernstein.lean` | Maximal Bernstein inequality for martingale differences with per-step variance bounds | — |
| `Defs.lean` | Two-point stochastic estimator, Algorithm 1, oracle assumptions, filtrations (`ℱ_t^-`, `ℱ_t^u`, `ℱ_t^+`) | Algorithm 1, Eqs. (2.1)–(2.2), Assumptions 2–3, Lemma 18 |
| `StochasticAlgorithm.lean` | Nonvanishing gradients, conditional sub-Gaussian noise transfer, one-step descent | Propositions 1–2, Lemma 1 |
| `SubGaussianNoise.lean` | Conditional sub-Gaussian projection and random-direction quadratic concentration | Lemmas 4–5 |
| `ProjectionSums.lean` | Conditional Beta projection moments and shifted projection-deficit martingales | — |
| `WeightedScan.lean` | Uniform weighted lower scan and prefix upper-tail bounds | Lemma 23 |
| `StitchedProductMartingale.lean` | Stitched sub-Gaussian product-martingale time-uniform boundary | Lemma 22 |
| `FutureAngles.lean` | Conditional Beta product law of future angle innovations and enlarged-filtration invariance | Lemma 6 |
| `TrajectoryEvents.lean` | Scan events, unrolled recursion, `E_u`, variance proxy, quadratic noise, and bias events | Lemmas 2–3, 8–12 |
| `ProductLinear.lean` | Time-uniform signed product-linear bound and joint `1 - δ` control event | Lemmas 7, 14 |
| `MainTheorem.lean` | Last-iterate high-probability rate, simplified rate, and admissible-horizon complexity | Theorem 1, Corollaries 2–3 |
| `JointWitness.lean` | Non-degenerate `d = 64` stochastic quadratic instantiation of all main theorems | — |

## Verification

- Root umbrella: `Papers/arxiv_2605_26547.lean` (namespace `Papers.arxiv_2605_26547`).
- Axiom footprint: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s.
