# Formalization of `arXiv:2607.21658v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, lemma, proposition, theorem, corollary, and concrete example in Mohammad F. Marashdeh, *"A phase transition in the directional growth of lamplighter groups"* (`arXiv:2607.21658v1`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external `megatheorem` axioms and zero `sorry`s, strictly inside `namespace Papers.arxiv_2607_21658`. Minor Case-1 statement discrepancies in the source preprint are repaired with explicit counterexamples and documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A phase transition in the directional growth of lamplighter groups*
- **Author(s)**: Mohammad F. Marashdeh
- **Copyright**: Copyright © 2026 Mohammad F. Marashdeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21658 (`arXiv:2607.21658v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Upstream Carriers Reused

- Wreath product & lamplighter ambient group: `StandardRestrictedWreathProduct F (Multiplicative ℤ)` (`PaperLib.GroupTheory.Geometric.WreathProduct.Basic`)
- Word metric, word balls, spheres & growth rate: `Group.wordLength`, `Group.IsSymmetricGeneratingSet`, `Group.wordBall`, `Group.wordGrowth`, `Group.growthRate`, `Group.wordSphereFinset`, `Group.sphericalGrowth`, `Group.sphericalGrowthSeries`, `Group.ballGrowthSeries`, `Group.HasExponentialGrowth` (`PaperLib.GroupTheory.{GeometricGroupTheory.WordMetric,Amenable.Growth,Growth.Basic}`)
- Amenability & co-amenability: `Subgroup.IsCoamenable`, `Group.IsElementaryAmenable`, `TauCeti.HasFoelnerSets`, `TauCeti.Amenable` (`PaperLib.GroupTheory.Amenable.{Coamenable,Elementary}`)
- Entropy & binomial bounds: `Real.binEntropy`, `Real.qaryEntropy` (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`), `Real.choose_le_exp_mul_binEntropy`, `Real.exp_mul_binEntropy_div_le_choose` (`PaperLib.Combinatorics.Enumerative.BinomialAsymptotics`)
- Convex duality & complex analysis: `TauCeti.fenchelConjugate` (`TauCeti.Analysis.Convex.Conjugate`), `PowerSeries`, `LaurentPolynomial`, `MeromorphicOn`, `AnalyticAt` (`Mathlib`)
- Large deviations & uniform measures: `TauCeti.Probability.HasLDP`, `TauCeti.Probability.IsGoodRateFunction` (`TauCeti.Probability.LargeDeviations.Basic`), `MeasureTheory.Measure.uniformOfFinset`, `ProbabilityTheory.uniformOn` (`Mathlib`)
- Number theory (`r = 1`): `Real.goldenRatio` (`Mathlib.NumberTheory.Real.GoldenRatio`), `TauCeti.IsPisot` (`TauCeti.NumberTheory.Pisot.Basic`)

## Module Map

Root entry point: [Papers/arxiv_2607_21658.lean](Papers/arxiv_2607_21658/).

| Module | Scope |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2607_21658/Defs.lean) | Directional fiber/sphere counts, `HasDirectionalGrowthSpectrum`, `Lamplighter`, generators, cursor homomorphism, base subgroup, hull decomposition, `flipAut` |
| [Constants.lean](Papers/arxiv_2607_21658/Constants.lean) | Weighted lamp entropy `lampEntropy`, `rho`, `omega`, `uCrit`, `uBar`, `betaStar`, `betaBar`, `spectrum`, `rateFunction`, `rateFunctionENN`, variational setup |
| [LengthFormula.lean](Papers/arxiv_2607_21658/LengthFormula.lean) | Exact word-length identity `\|x\| = m + 2L - \|j\|` and forced-endpoint vs. interior decomposition |
| [Variational.lean](Papers/arxiv_2607_21658/Variational.lean) | Compactness of `Δ_β`, 1D reduction `ψ_r`, unique maximizer `optPoint`, variational gap `deltaEps` |
| [PhaseTransition.lean](Papers/arxiv_2607_21658/PhaseTransition.lean) | One-sided `C¹` / real-analytic regularity off `{-β*, 0, β*}`, second-order jump, peak at `±β̄`, Taylor lower bound, and `β = 0` corner disproofs |
| [ClassicalExample.lean](Papers/arxiv_2607_21658/ClassicalExample.lean) | Exact identities and intervals for `r = 1`, `minpoly ℤ (rho 1)`, `TauCeti.IsPisot (rho 1)`, and Siegel's theorem |
| [Tropical.lean](Papers/arxiv_2607_21658/Tropical.lean) | Uniform large-`r` tropical limit `O(1 / log r)` and unbounded deficiency `(1 / 6) log r + o(1)` |
| [ExactCount.lean](Papers/arxiv_2607_21658/ExactCount.lean) | Closed-form fiber and filtered-ball counts, `S_j(n) ≥ 1` for `n ≥ 3` (`S_0(2) = 0`), binomial-entropy sandwich (`\eqref{eq:entropy}`) |
| [BivariateSeries.lean](Papers/arxiv_2607_21658/BivariateSeries.lean) | Formal series in `ℤ[y, y⁻¹][[s]]`, `∉ ℤ[[s]][y, y⁻¹]` disproof, rational factorization, `y = 1` specialization, relative growth series |
| [Spectrum.lean](Papers/arxiv_2607_21658/Spectrum.lean) | Repaired `thm:spectrum` (`|j_n| ≤ n`), `|β| = 1` boundary disproofs, `Group.growthRate = omega r`, localization at `±β̄` |
| [BivariateSeriesAnalytic.lean](Papers/arxiv_2607_21658/BivariateSeriesAnalytic.lean) | Meromorphic continuation, `s = ±1` removable singularities, polar locus, `TauCeti.fenchelConjugate` duality, co-amenability, relative growth `rho r < omega r`, `ZMod (k + 2)` family |
| [LimitShape.lean](Papers/arxiv_2607_21658/LimitShape.lean) | Uniform-ball limit shape, exponential convergence in probability, `TauCeti.Probability.HasLDP`, Gaussian concentration |
| [SubballisticRigidity.lean](Papers/arxiv_2607_21658/SubballisticRigidity.lean) | Fiber-conditioned probability `fiberProb`, exact `δ_ε(β)/2` exponential localization, subballistic and ballistic fiber rigidity |

## Source Correspondence

References point to `Directional_growth_of_lamplighter_groups.tex` in `arXiv:2607.21658v1`.

| Source item | Primary Lean declarations |
| :--- | :--- |
| Definition `\label{def:spectrum}` & line-59 remark | `fiberCount`, `sphereFiberCount`, `HasDirectionalGrowthSpectrum`, `hasDirectionalGrowthSpectrum_lamplighter`, `log_growthRate_stdGenFinset_eq_sSup_spectrum` |
| Theorem `\label{thm:spectrum}` | `tendsto_log_fiberCount_div`, `tendsto_rpow_inv_fiberCount`, `tendsto_log_sphereFiberCount_div`, `tendsto_rpow_inv_sphereFiberCount`, `*_of_abs_lt_one`, `not_tendsto_rpow_inv_*_add_one` (errata note) |
| Theorem `\label{thm:transition}` | `spectrum_affine_subballistic_{pos,neg}`, `contDiffOn_one_spectrum_Ioo_{pos,neg}`, `analyticAt_spectrum`, `tendsto_deriv2_spectrum_nhdsWithin_{Iio,Ioi}_betaStar`, `strictConcaveOn_spectrum_Icc_*`, `concaveOn_spectrum_Icc_*`, `spectrum_eq_log_omega_iff`, `betaStar_lt_betaBar`, `not_*_spectrum_*` (errata note) |
| Theorem `\label{thm:shape}` | `exists_ballProb_shape_tail_le`, `tendsto_ballProb_{cursor_abs_betaBar,hullLength_betaBar,lampCount_one_sub_betaBar,backtracking_zero}`, `isGoodRateFunction_rateFunctionENN`, `hasLDP_cursorLaw`, `rateFunction_affine_subballistic_{pos,neg}` |
| Corollary `\label{cor:concentration}` | `deriv2_rateFunction_betaBar`, `deriv2_rateFunction_betaBar_one`, `concentration_cursor_betaBar`, `concentration_cursor_betaBar_add_one` |
| Theorem `\label{thm:series}` | `bivariateSeries`, `bivariateSeries_{eq_sum_geom,eq_mul_inv,mul_denom_eq}`, `hasSum_{bivariateRat,spherical_bivariateRat}`, `meromorphicOn_bivariateRat`, `analyticAt_bivariateRat_{one,neg_one}`, `meromorphicOrderAt_bivariateRat_lt_zero_iff`, `fenchelConjugate_domLogRate{Pos,Neg}_eq_neg_spectrum`, `not_exists_laurentPolynomial_powerSeries_eq_bivariateSeries` (errata note) |
| Corollary `\label{cor:gap}` | `relSphericalGrowthSeries_baseSubgroup`, `relBallGrowthSeries_baseSubgroup`, `isCoamenable_baseSubgroup`, `isElementaryAmenable_lamplighter`, `tendsto_rel{Ball,Spherical}Growth_baseSubgroup_rpow_inv`, `rho_lt_omega_lamplighter`, `tendsto_log_omega_sub_log_rho_atTop`, `growthGap_zmod_tendsto_atTop` |
| Corollary `\label{cor:growth}` | `growthRate_stdGenFinset`, `tendsto_wordGrowth_rpow_inv_lamplighter`, `tendsto_sphericalGrowth_rpow_inv_lamplighter`, `hasExponentialGrowth_lamplighter`, `tendsto_rpow_inv_fiberCount_eq_omega_iff_abs`, `tendsto_abs_div_betaBar_of_max_fiberCount` |
| Example `\label{ex:classical}` | `omega_one_eq_goldenRatio`, `betaBar_one_eq`, `one_sub_betaBar_div_betaBar_one`, `gaussian_const_one`, `isPisot_rho_one`, `rho_one_le_of_isPisot` |
| Proposition `\label{prop:tropical}` | `tropicalProfile`, `betaStar_tendsto_half`, `betaBar_tendsto_half`, `sup_spectrum_div_log_sub_tropicalProfile_isBigO` |
| Lemma `\label{lem:length}` | `wordLength_lamplighter_eq`, `wordLength_lamplighter_eq_add_ext` |
| Lemma `\label{lem:count}` & `\eqref{eq:entropy}` | `fiberCount_lamplighter_eq`, `sphereFiberCount_lamplighter_eq`, `choose_mul_pow_le_exp_lampEntropy`, `exp_lampEntropy_div_le_choose_mul_pow` |
| Proposition `\label{prop:variational}` | `variationalMax_eq_spectrum`, `optPoint_mem_variationalPolytope`, `variationalFunctional_lt_spectrum_of_ne` |
| Theorem `\label{thm:rigidity}` | `fiberProb_dist_optPoint_le`, `tendsto_fiberProb_{hullLength,lampDensity,backtracking}_subballistic`, `subballisticRigidity_exp_bound`, `tendsto_fiberProb_{hullLength,lampDensity,backtracking}_ballistic` |

### Formalization Notes

- Section 6 of the paper poses four open research questions, which are non-assertive research prompts rather than theorem claims.
- For spheres, `one_le_sphereFiberCount_lamplighter` holds for all `n ≥ 3` and `|j| ≤ n` when `F` is nontrivial, while at `n = 2, j = 0` one has `S_0(2) = 0` (`sphereFiberCount_zero_two_lamplighter`).
- In Corollary `\label{cor:concentration}`, the `n^3` prefactor form (`concentration_cursor_betaBar`) applies for `n ≥ 1` (while `concentration_cursor_betaBar_add_one` uses `(n + 1)^3` for all `n : ℕ`).
- `bivariateRat (r : ℂ) s y` is formulated for arbitrary `r > 0` in `BivariateSeriesAnalytic.lean`; besides the integer lamp parameters `r = |F| - 1 ≥ 1`, there is an isolated removable discontinuity at the non-integer value `r = 1/2`, `y ∈ {-2, -1/2}` (`not_analyticAt_bivariateRat_neg_one_half`, still satisfying `0 ≤ meromorphicOrderAt`).

## Formalization Notes

The items below record minor Case-1 statement discrepancies in the compiled source `Directional_growth_of_lamplighter_groups.tex` (`arXiv:2607.21658v1`). Each literal discrepancy is refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine canonical carriers, paired with the sharp repaired Lean statements used throughout the formalization.

### 1. Corner at `β = 0`

- **Compiled source**: `Directional_growth_of_lamplighter_groups.tex:77` asserts that `I` is concave; lines `89` and `300` assert that `I` is continuously differentiable on `(-1, 1)`, real-analytic off `{±β*}`, and affine on `[-β*, β*]`; lines `103` and `384` assert that the rate function `J = log ω - I` is affine on `[-β*, β*]`.
- **Discrepancy**: On `[-β*, β*]`, the spectrum is `I_r(β) = (1 + |β|) log ρ_r` with `log ρ_r > 0` for every `r > 0`. Consequently, `I_r` has a downward corner at `β = 0` with one-sided derivatives `-log ρ_r < +log ρ_r`, so `I_r` fails concavity on `[-1, 1]`, fails differentiability/`C¹` regularity/analyticity at `0`, and neither `I_r` nor `J_r` is affine across `0` on `[-β*, β*]`.
- **Disproof theorems** (in `PhaseTransition.lean`):
  - `Papers.arxiv_2607_21658.not_concaveOn_spectrum_Icc_neg_one_one` (and `..._one` for `r = 1`)
  - `Papers.arxiv_2607_21658.not_differentiableAt_spectrum_zero` (and `..._one` for `r = 1`)
  - `Papers.arxiv_2607_21658.not_contDiffOn_one_spectrum_Ioo`
  - `Papers.arxiv_2607_21658.not_analyticAt_spectrum_zero`
  - `Papers.arxiv_2607_21658.not_affine_spectrum_Icc_neg_betaStar` (and `..._one`)
  - `Papers.arxiv_2607_21658.not_affine_rateFunction_Icc_neg_betaStar` (and `..._one`)
- **Repaired theorems**: `spectrum r` and `rateFunction r` are separately affine on `[-betaStar r, 0]` and `[0, betaStar r]` (`spectrum_affine_subballistic_{neg,pos}`, `rateFunction_affine_subballistic_{neg,pos}` in `PhaseTransition.lean` / `LimitShape.lean`), concave on `[-1, 0]` and `[0, 1]` (`concaveOn_spectrum_Icc_{neg_one_zero,zero_one}`), `C¹` on `(-1, 0)` and `(0, 1)` (`contDiffOn_one_spectrum_Ioo_{neg,pos}`), and real-analytic off `{-betaStar r, 0, betaStar r}` (`analyticAt_spectrum`).

### 2. Boundary Condition `|β| = 1` in Theorem `\label{thm:spectrum}`

- **Compiled source**: `Directional_growth_of_lamplighter_groups.tex:76-77` (and `:283-286`) states that `lim_n (1 / n) log N_{j_n}(n) = I(β)` (and similarly for sphere counts `S_{j_n}(n)`) for every `β ∈ [-1, 1]` and every integer sequence `j_n` with `j_n / n → β`.
- **Discrepancy**: For `β = 1` (resp. `β = -1`), the sequence `j_n = n + 1` (resp. `j_n = -(n + 1)`) satisfies `j_n / n → ±1`, yet `|j_n| > n` forces `N_{j_n}(n) = S_{j_n}(n) = 0` for all `n`, so `N_{j_n}(n)^{1/n} → 0 ≠ 1 = exp(I_r(±1))`.
- **Disproof theorems** (in `Spectrum.lean`):
  - `Papers.arxiv_2607_21658.fiberCount_add_one_eq_zero`, `Papers.arxiv_2607_21658.fiberCount_neg_add_one_eq_zero`
  - `Papers.arxiv_2607_21658.not_tendsto_rpow_inv_fiberCount_add_one`, `Papers.arxiv_2607_21658.not_tendsto_rpow_inv_sphereFiberCount_add_one`
  - `Papers.arxiv_2607_21658.not_tendsto_rpow_inv_fiberCount_neg_add_one`, `Papers.arxiv_2607_21658.not_tendsto_rpow_inv_sphereFiberCount_neg_add_one`
- **Repaired theorems**: Requiring `∀ᶠ n in atTop, |j n| ≤ (n : ℤ)` suffices for all `β ∈ [-1, 1]` (`tendsto_log_fiberCount_div`, `tendsto_rpow_inv_fiberCount`, `tendsto_log_sphereFiberCount_div`, `tendsto_rpow_inv_sphereFiberCount` in `Spectrum.lean`), holds automatically whenever `|β| < 1` (`eventually_abs_le_of_tendsto_abs_lt_one`, giving unconditional `*_of_abs_lt_one`), and holds unconditionally for `j_n = ⌊β n⌋` (`abs_floor_mul_le`, `hasDirectionalGrowthSpectrum_lamplighter`).

### 3. Bivariate Formal Ring Order and Removable Singularities at `s = ±1`

- **Compiled source**: `Directional_growth_of_lamplighter_groups.tex:117` places the formal bivariate growth series `W(s, y)` in `ℤ[[s]][y, y⁻¹]`; lines `124` and `348-349` assert that the polar set of the rational continuation consists of all zeros of `1 - s^2(1 + r s)` and `1 - s(1 + r s)y^{±1}`.
- **Discrepancies**:
  1. Elements of `ℤ[[s]][y, y⁻¹]` (`LaurentPolynomial (PowerSeries ℤ)`) have finitely supported `y`-exponents, whereas `S_j(|j|) ≥ 1` for every `j ∈ ℤ`. Thus `W(s, y)` lies in `ℤ[y, y⁻¹][[s]]` (`PowerSeries (LaurentPolynomial ℤ)`) and not in `ℤ[[s]][y, y⁻¹]`.
  2. The numerator factor `(1 - s^2)^2` in `P(s)^2` vanishes to order `2` at `s = ±1`, cancelling simple zeros of `1 - s(1 + r s)y^{±1}` at `s = 1` (for `y = 1 + r` or `(1 + r)⁻¹`) and at `s = -1` for integer `r ≥ 2` (for `y = r - 1` or `(r - 1)⁻¹`, including `r = 2, y = 1` where both moving factors vanish and `1 - M(s)^2` supplies an extra `(1 + s)` factor). Hence `s = ±1` are removable singularities (analytic for all integer `r ≥ 1` and `y > 0`), never poles.
- **Disproof theorems** (in `BivariateSeries.lean` and `BivariateSeriesAnalytic.lean`):
  - `Papers.arxiv_2607_21658.sphereFiberCount_natAbs_ge_one`
  - `Papers.arxiv_2607_21658.not_exists_laurentPolynomial_powerSeries_eq_bivariateSeries`
  - `Papers.arxiv_2607_21658.analyticAt_bivariateRat_one` (rules out poles at `s = 1` even when `y = 1 + r` or `(1 + r)⁻¹`)
  - `Papers.arxiv_2607_21658.analyticAt_bivariateRat_neg_one_of_ne_half` (rules out poles at `s = -1` for every integer `r ≥ 1`, including `r = 2, y = 1`)
  - `Papers.arxiv_2607_21658.meromorphicOrderAt_bivariateRat_nonneg_neg_one`
- **Repaired theorems**: `bivariateSeries F : PowerSeries (LaurentPolynomial ℤ)` satisfies the exact factorization (`bivariateSeries_eq_sum_geom`, `bivariateSeries_eq_mul_inv`, `bivariateSeries_mul_denom_eq` in `BivariateSeries.lean`), and the exact polar locus of `bivariateRat (r : ℂ) · y` on `ℂ` is characterized by `s₀ ≠ 1 ∧ s₀ ≠ -1 ∧ (frozenDenomC r s₀ = 0 ∨ 1 - movingArgC r s₀ * y = 0 ∨ 1 - movingArgC r s₀ * y⁻¹ = 0)` (`meromorphicOrderAt_bivariateRat_lt_zero_iff` in `BivariateSeriesAnalytic.lean`).
