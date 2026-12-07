# Giaquinta's Example Revisited: Liouville Property in Low Dimensions (`arXiv:2610.11369`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Bildhauer and Martin Fuchs, *Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic equations in low dimensions* (`arXiv:2610.11369`, compiled source `Giaquinta.tex`).

## Source & Attribution

- **Title**: *Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic equations in low dimensions*
- **Author(s)**: Michael Bildhauer, Martin Fuchs
- **Copyright**: Copyright © 2026 Michael Bildhauer, Martin Fuchs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11369v1 (`arXiv:2610.11369v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Specifically, every compiled definition, lemma, and theorem proved in `Giaquinta.tex` is formalized in full inside `namespace Papers.arxiv_2610_11369`:
- **Structural conditions & equations `(1.1)–(1.8)`** (`Giaquinta.tex:41-91`): separated-variable densities, degenerate anisotropic $p_i$-ellipticity, entire divergence-form solutions, dimensional condition $n \le 2 + p_{\min}$, critical asymptotic growth condition, and Giaquinta's functional.
- **Theorem 1.1** (`Giaquinta.tex:65-75`): Liouville property for bounded entire $C^2(\mathbb{R}^n)$ solutions when $n \le 2 + p_{\min}$.
- **Remark 1.2** (`Giaquinta.tex:50-51, 77-81`): verification that Giaquinta's example with $p_1 = \dots = p_{n-1} = 2$ and $p_n = 4$ satisfies the ellipticity hypotheses and enjoys the Liouville property for $2 \le n \le 4$ (the paper notes that $n = 5$ remains open).
- **Remark 1.3** (`Giaquinta.tex:83-100`): affine rigidity of entire $C^2(\mathbb{R}^n)$ solutions satisfying $\limsup_{|x|\to\infty} |u(x)| / |x|^\beta < \infty$ with $\beta = (p_{\min} + 2 - n) / p_{\min}$, and its specialization $\beta = 1$ in dimension $n = 2$.
- **Remark 1.4** (`Giaquinta.tex:102-108`): formalization of the nondegenerate condition $\lambda_i (1 + t^2)^{(p_i - 2)/2} \le f_i''(t) \le \Lambda_i (1 + t^2)^{(p_i - 2)/2}$, proof that for $p > 2$ it is incompatible with degenerate anisotropic ellipticity, and proof that the nondegenerate critical exponent $\frac{1}{2}(4 - n)$ is nonnegative iff $n \le 4$. (As noted in `Giaquinta.tex:107`, the Liouville theorem in that nondegenerate setting is deferred to a separate forthcoming paper `[BF_forth]` and is not proved in `Giaquinta.tex`.)
- **Section 2 proof chain `(2.1)–(2.11)`** (`Giaquinta.tex:112-282`): explicit $C^1$ modifier $\Phi$, Caccioppoli-type inequalities (Lemma 2.1), Young-type pointwise and annular energy bounds, global $L^1(\mathbb{R}^n)$ integrability and pointwise vanishing of the weighted Hessian energy, almost-everywhere level-set derivative vanishing (Gilbarg–Trudinger Lemma 7.7), coordinate-permutation reduction, and inductive dimension reduction down to $n = 1$.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2610_11369.Defs` | Coordinate partial derivatives, `separableDensity`, `IsAnisotropicElliptic`, `IsNondegenerateElliptic1D`, `IsEntireSeparableSolution`, `IsEntireConvexDivSolution`, `pMin`, `criticalGrowthExp`, `HasGrowthAtInfty`, `IsAffineOnEuclidean`, `giaquintaExponent`, `giaquintaComponent` |
| `Papers.arxiv_2610_11369.CutoffPhi` | `IsCutoffPowPhi`, explicit `C¹` profile `cutoffPowPhi`, `exists_ball_cutoff`, `exists_annulus_cutoff`, `hasGrowthBound_cocompact_iff` |
| `Papers.arxiv_2610_11369.Caccioppoli` | Integration by parts, `bilinHessian`, diagonal formula `bilinHessian_separableDensity`, weak differentiated equation, Lemma 2.1 (`caccioppoli_ineq_sqrt`, `caccioppoli_ineq`) |
| `Papers.arxiv_2610_11369.EnergyEstimates` | 1D growth/coercivity bounds, weighted Young inequalities, pointwise bound `ak_pointwise_bound`, annular gradient estimate `annular_gradient_rpow_bound`, `annular_energy_growth_bound` |
| `Papers.arxiv_2610_11369.LevelSetVanishing` | Level-set derivative lemma `ae_partialDeriv_eq_zero_of_eq_zero`, `partialDeriv_last_gradient_eq_zero_of_energy_zero`, 1D rigidity `isAffine_of_dim_one`, coordinate permutation invariance |
| `Papers.arxiv_2610_11369.EnergyVanishing` | Global integrability `weightedHessianEnergy_integrable_of_monotone` and pointwise vanishing `weightedHessianEnergy_eq_zero_of_monotone` |
| `Papers.arxiv_2610_11369.Liouville` | `isAffine_of_criticalGrowth`, `isAffine_of_dim_two_linearGrowth`, `liouville_of_le_two_add_pMin`, `giaquinta_liouville_of_le_four`, Remark 1.4 lemmas, and non-vacuity checks |
| `Papers.arxiv_2610_11369` | Umbrella re-export module |

## Main Source-to-Lean Correspondence

| Source Reference (`Giaquinta.tex`) | Lean Declaration(s) in `Papers.arxiv_2610_11369` |
| :--- | :--- |
| Eq. `(1.1)` (`Giaquinta.tex:42`) | `giaquintaComponent` |
| Eqs. `(1.2)–(1.4)` (`Giaquinta.tex:53-62`) | `separableDensity`, `IsAnisotropicElliptic1D`, `IsAnisotropicElliptic` |
| Eq. `(1.5)` (`Giaquinta.tex:68`) | `IsEntireSeparableSolution`, `isEntireSeparableSolution_iff_second_deriv` |
| Theorem 1.1 & Eq. `(1.6)` (`Giaquinta.tex:65-75`) | `liouville_of_le_two_add_pMin`, `liouville_of_le_two_add_pMin_abs` |
| Remark 1.2 (`Giaquinta.tex:50-51, 77-81`) | `giaquintaComponent_isAnisotropicElliptic`, `giaquintaExponent_pMin`, `giaquinta_threshold_iff`, `giaquinta_liouville_of_le_four` |
| Remark 1.3 & Eqs. `(1.7)–(1.8)` (`Giaquinta.tex:83-100`) | `pMin`, `criticalGrowthExp`, `HasGrowthAtInfty`, `isAffine_of_criticalGrowth`, `criticalGrowthExp_dim_two`, `isAffine_of_dim_two_linearGrowth` |
| Remark 1.4 (`Giaquinta.tex:102-108`) | `IsNondegenerateElliptic1D`, `not_isAnisotropicElliptic1D_of_isNondegenerateElliptic1D`, `nondegenerateCriticalExp_eq` |
| Eq. `(2.1)` (`Giaquinta.tex:112-119`) | `IsCutoffPowPhi`, `cutoffPowPhi`, `isCutoffPowPhi_cutoffPowPhi`, `exists_isCutoffPowPhi` |
| Lemma 2.1, Eqs. `(2.2)–(2.3)` (`Giaquinta.tex:121-151`) | `integral_bilinHessian_test_eq_zero`, `caccioppoli_ineq_sqrt`, `caccioppoli_ineq` |
| Eqs. `(2.4)–(2.9)` (`Giaquinta.tex:154-232`) | `exists_perm_monotone`, `ak_pointwise_bound`, `annular_gradient_rpow_bound`, `annular_energy_growth_bound` |
| Eqs. `(2.10)–(2.11)` (`Giaquinta.tex:241-250`) | `weightedHessianEnergy_integrable_of_monotone`, `weightedHessianEnergy_eq_zero_of_monotone` |
| Level-set & dimension reduction (`Giaquinta.tex:251-282`) | `ae_partialDeriv_eq_zero_of_eq_zero`, `partialDeriv_last_gradient_eq_zero_of_energy_zero`, `isAffine_of_dim_one`, `isAffine_of_criticalGrowth` |
| Joint non-vacuity checks | `nonvacuity_remark13_giaquinta2`, `nonvacuity_thm11_giaquinta4`, `nonvacuity_nondegenerateElliptic1D` |

## Formalization Notes

All compiled definitions, intermediate estimates, lemmas, remarks, and theorems in Michael Bildhauer and Martin Fuchs, *Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic equations in low dimensions* (`arXiv:2610.11369`, `Giaquinta.tex`), hold mathematically as stated and are formalized faithfully without statement repairs under standard Lean axioms.
