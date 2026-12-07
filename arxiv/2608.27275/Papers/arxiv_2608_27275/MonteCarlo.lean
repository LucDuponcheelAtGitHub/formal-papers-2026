module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rubén Aylwin and José Pinto,
"A Multilevel Interacting Particle System Method for the estimation of Failure Probabilities",
arXiv:2608.27275 (v1), https://arxiv.org/abs/2608.27275.
Original paper copyright (c) 2026 Rubén Aylwin and José Pinto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2608_27275.ParametricQoI

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Single-Level and Multilevel Monte Carlo Rates for Failure Probability Estimation

This module formalizes the single-level Monte Carlo (MC) and Multilevel Monte Carlo (MLMC)
estimators, $L^2$ root-mean-squared error decompositions, threshold-regularity bias and level
difference bounds, and asymptotic sample-complexity rates from Rubén Aylwin and José Pinto,
*A Multilevel Interacting Particle System Method for the estimation of Failure Probabilities*
(`arXiv:2608.27275v1`, Section 3):

1. **Single-level Monte Carlo sampling and work**: the vector-valued $N$-sample Monte Carlo
   approximation `hilbertMonteCarloApprox` on the i.i.d. product space
   `(Fin N → P, Measure.pi (fun _ ↦ μ))` with bridges to `TauCeti.finiteMean` and
   `ProbabilityTheory.mcSampleMean`, Bochner unbiasedness, the single-level computational work
   functional `mcWork`, the $N^{-1/2} \|f\|_{L^2}$ root-mean-squared error bound
   (`rmse_hilbertMonteCarloApprox_real_le`,
   `rmse_hilbertMonteCarloApprox_real_le_eLpNorm`), and failure-indicator
   triangle and bias--standard-deviation bounds
   (`rmse_failureIndicator_mc_le_add`,
   `rmse_failureIndicator_mc_le_bias_add_std`).
2. **Single-level failure-indicator error and complexity rates**: geometric decay of the failure
   probability bias $O(\alpha^{q \ell})$ and $L^2$ indicator approximation error
   $O(\alpha^{(q/2) \ell})$ (`exists_failureIndicator_bias_and_l2_bound`), and
   single-level MC sample allocation achieving $O(\alpha^{q \ell})$ root-mean-squared error with
   $O(\alpha^{-(2q + r)\ell})$ computational work (`exists_mc_sample_rate`).
3. **Multilevel Monte Carlo sampling, variance, and complexity rates**: the independent multilevel
   sample space `MLMCSampleSpace` equipped with
   `mlmcSampleMeasure`, the multilevel estimator `mlmcApprox`
   built from `ProbabilityTheory.mlmcLevelDiff`, the coupled multilevel work functional
   `mlmcWork`, exact variance additivity and $L^2$ level-difference bounds
   (`integral_sq_mlmcApprox_sub_eq_sum`,
   `integral_sq_mlmcApprox_sub_le_sum`), geometric $L^2$ decay of consecutive
   failure-indicator differences (`exists_failureIndicator_levelDiff_l2_bound`,
   `exists_mlmcLevelDiff_failureIndicator_l2_bound`), and the three-regime MLMC
   complexity bounds (`exists_mlmc_sample_rate_of_one_le`,
   `exists_mlmc_sample_rate_uniform`) together with the $L = 0$ critical-regime
   counterexample (`not_exists_mlmc_paperWorkEnvelope_at_zero_of_eq`,
   `symmetricUnitInterval_mlmc_zero_counterexample`).

## Main declarations

- `hilbertMonteCarloApprox`,
  `hilbertMonteCarloApprox_eq_finiteMean`,
  `hilbertMonteCarloApprox_real_eq_mcSampleMean`,
  `integral_hilbertMonteCarloApprox`,
  `mcWork`
- `integral_sq_hilbertMonteCarloApprox_sub_eq`,
  `integral_sq_hilbertMonteCarloApprox_sub_le`,
  `rmse_hilbertMonteCarloApprox_real_le`,
  `rmse_hilbertMonteCarloApprox_real_le_eLpNorm`,
  `rmse_failureIndicator_mc_le_add`,
  `rmse_failureIndicator_mc_le_bias_add_std`
- `exists_failureIndicator_bias_and_l2_bound`,
  `exists_mc_sample_rate`
- `MLMCSampleSpace`, `mlmcSampleMeasure`,
  `instIsProbabilityMeasureMlmcSampleMeasure`,
  `mlmcApprox`, `mlmcApprox_eq_mlmcEstimator`,
  `mlmcWork`, `mlmcWork_le_two_mul_sum`,
  `integral_sq_mlmcApprox_sub_eq_sum`,
  `integral_sq_mlmcApprox_sub_le_sum`
- `exists_failureIndicator_levelDiff_l2_bound`,
  `exists_mlmcLevelDiff_failureIndicator_l2_bound`
- `mlmcPaperWorkEnvelope`, `mlmcUniformWorkEnvelope`,
  `exists_mlmc_sample_rate_uniform`,
  `exists_mlmc_sample_rate_of_one_le`,
  `not_exists_mlmc_paperWorkEnvelope_at_zero_of_eq`,
  `symmetricUnitIntervalMeasure`,
  `symmetricUnitInterval_mlmc_zero_counterexample`

## Source correspondence

- `article_arx.tex` (`arXiv:2608.27275v1`, Section 3):
  - Definition 4 (lines 296--304): `hilbertMonteCarloApprox`,
    `hilbertMonteCarloApprox_eq_finiteMean`,
    `hilbertMonteCarloApprox_real_eq_mcSampleMean`,
    `integral_hilbertMonteCarloApprox`, `mcWork`.
  - Eq. (16) and Section 3.1 error decompositions (lines 307--319, 381):
    `integral_sq_hilbertMonteCarloApprox_sub_eq`,
    `integral_sq_hilbertMonteCarloApprox_sub_le`,
    `rmse_hilbertMonteCarloApprox_real_le`,
    `rmse_hilbertMonteCarloApprox_real_le_eLpNorm`,
    `rmse_failureIndicator_mc_le_add`,
    `rmse_failureIndicator_mc_le_bias_add_std`.
  - Lemma 7 (lines 340--364):
    `exists_failureIndicator_bias_and_l2_bound`.
  - Proposition 8 (lines 365--397):
    `exists_mc_sample_rate`.
  - Definition 9 (lines 402--414) and variance inequality (lines 416--419):
    `MLMCSampleSpace`, `mlmcSampleMeasure`,
    `mlmcApprox`, `mlmcWork`,
    `mlmcWork_le_two_mul_sum`,
    `integral_sq_mlmcApprox_sub_eq_sum`,
    `integral_sq_mlmcApprox_sub_le_sum`.
  - Lemma 10 (lines 422--431):
    `exists_failureIndicator_levelDiff_l2_bound`,
    `exists_mlmcLevelDiff_failureIndicator_l2_bound`.
  - Proposition 11 (lines 437--451):
    `mlmcPaperWorkEnvelope`, `mlmcUniformWorkEnvelope`,
    `exists_mlmc_sample_rate_of_one_le`,
    `exists_mlmc_sample_rate_uniform`,
    `not_exists_mlmc_paperWorkEnvelope_at_zero_of_eq`,
    `symmetricUnitInterval_mlmc_zero_counterexample`.

## Formalization Notes

- **Statement discrepancy at $L = 0$ in Proposition 11 when $q = r$**: Proposition 11
  quantifies over all $L \in \mathbb{N}_0 = \{0, 1, 2, \dots\}$ and states the critical-regime
  ($q = r$) work bound as $\mathrm{Wk}(\mathrm{MLMC}_{\mathcal{N}_L}(\mathbb{H}_{\mathcal{G}}))
  \lesssim L^2 \alpha^{-2 q L}$ with a constant independent of $L$. At $L = 0$, the right-hand side
  evaluates to $0^2 \alpha^0 = 0$, whereas the coarse-level work $N_{0, 0} \mathcal{W}_0$ is
  strictly positive whenever $N_{0, 0} \ge 1$ and $\mathcal{W}_0 > 0$
  (`not_exists_mlmc_paperWorkEnvelope_at_zero_of_eq`, instantiated on $[-1, 1]$
  with normalized Lebesgue measure in
  `symmetricUnitInterval_mlmc_zero_counterexample`). Restricting the literal
  work factor $L^2 \alpha^{-2 q L}$ to $L \ge 1$
  (`exists_mlmc_sample_rate_of_one_le`) or replacing $L^2$ by $(L + 1)^2$ across
  all $L \in \mathbb{N}_0$ (`exists_mlmc_sample_rate_uniform`) yields a valid
  uniform bound.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2608_27275

open ProbabilityTheory

/-! ### Single-level Monte Carlo approximation and computational work -/

section SingleLevelDefs

/-- The $N$-sample Monte Carlo approximation $N^{-1} \sum_{i \in \mathrm{Fin}\,N} f(\omega_i)$ of a
vector-valued random variable $f : \mathcal{P} \to \mathcal{X}$ evaluated on an $N$-tuple of samples
$\omega : \mathrm{Fin}\,N \to \mathcal{P}$. -/
noncomputable def hilbertMonteCarloApprox {P X : Type*} [AddCommMonoid X] [Module ℝ X]
    (N : ℕ) (f : P → X) (ω : Fin N → P) : X :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, f (ω i)

lemma hilbertMonteCarloApprox_def {P X : Type*} [AddCommMonoid X] [Module ℝ X]
    (N : ℕ) (f : P → X) :
    hilbertMonteCarloApprox N f = fun ω : Fin N → P ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, f (ω i) := by
  rfl

@[simp, grind =]
lemma hilbertMonteCarloApprox_apply {P X : Type*} [AddCommMonoid X] [Module ℝ X]
    (N : ℕ) (f : P → X) (ω : Fin N → P) :
    hilbertMonteCarloApprox N f ω = (N : ℝ)⁻¹ • ∑ i : Fin N, f (ω i) := by
  rfl

lemma hilbertMonteCarloApprox_zero {P X : Type*} [AddCommMonoid X] [Module ℝ X]
    (f : P → X) (ω : Fin 0 → P) :
    hilbertMonteCarloApprox 0 f ω = 0 := by
  simp [hilbertMonteCarloApprox_apply]

lemma hilbertMonteCarloApprox_add {P X : Type*} [AddCommMonoid X] [Module ℝ X]
    (N : ℕ) (f g : P → X) (ω : Fin N → P) :
    hilbertMonteCarloApprox N (fun y ↦ f y + g y) ω =
      hilbertMonteCarloApprox N f ω + hilbertMonteCarloApprox N g ω := by
  simp [hilbertMonteCarloApprox_apply, sum_add_distrib, smul_add]

lemma hilbertMonteCarloApprox_sub {P X : Type*} [AddCommGroup X] [Module ℝ X]
    (N : ℕ) (f g : P → X) (ω : Fin N → P) :
    hilbertMonteCarloApprox N (fun y ↦ f y - g y) ω =
      hilbertMonteCarloApprox N f ω - hilbertMonteCarloApprox N g ω := by
  simp [hilbertMonteCarloApprox_apply, sum_sub_distrib, smul_sub]

lemma hilbertMonteCarloApprox_const {P X : Type*} [AddCommMonoid X] [Module ℝ X]
    {N : ℕ} (hN : 0 < N) (c : X) (ω : Fin N → P) :
    hilbertMonteCarloApprox N (fun _ ↦ c) ω = c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [hilbertMonteCarloApprox_apply, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN0, one_smul]

/-- Bridge from `hilbertMonteCarloApprox` to `TauCeti.finiteMean` on `Fin N`. -/
theorem hilbertMonteCarloApprox_eq_finiteMean {P X : Type*} [AddCommGroup X] [Module ℝ X]
    (N : ℕ) (f : P → X) (ω : Fin N → P) :
    hilbertMonteCarloApprox N f ω = TauCeti.finiteMean ℝ (fun i : Fin N ↦ f (ω i)) := by
  rw [hilbertMonteCarloApprox_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]

/-- Bridge from real-valued `hilbertMonteCarloApprox` to
`ProbabilityTheory.mcSampleMean`. -/
theorem hilbertMonteCarloApprox_real_eq_mcSampleMean {P : Type*} (N : ℕ) (f : P → ℝ)
    (ω : Fin N → P) :
    hilbertMonteCarloApprox N f ω =
      mcSampleMean N (fun n ↦ if h : n < N then f (ω ⟨n, h⟩) else 0) := by
  rw [hilbertMonteCarloApprox_eq_finiteMean, mcSampleMean_eq_finiteMean]
  congr 1
  ext ⟨n, hn⟩
  simp [hn]

/-- Total computational work $N \cdot W_\ell$ of an $N$-sample single-level Monte Carlo estimator
whose per-sample evaluation cost is $W_\ell$. -/
noncomputable def mcWork (N : ℕ) (Wℓ : ℝ) : ℝ :=
  (N : ℝ) * Wℓ

lemma mcWork_def (N : ℕ) (Wℓ : ℝ) : mcWork N Wℓ = (N : ℝ) * Wℓ := by
  rfl

@[simp, grind =]
lemma mcWork_apply (N : ℕ) (Wℓ : ℝ) : mcWork N Wℓ = (N : ℝ) * Wℓ := by
  rfl

lemma mcWork_zero_left (Wℓ : ℝ) : mcWork 0 Wℓ = 0 := by
  simp [mcWork_apply]

lemma mcWork_nonneg (N : ℕ) {Wℓ : ℝ} (hW : 0 ≤ Wℓ) : 0 ≤ mcWork N Wℓ :=
  mul_nonneg (Nat.cast_nonneg N) hW

lemma mcWork_pos {N : ℕ} (hN : 0 < N) {Wℓ : ℝ} (hW : 0 < Wℓ) : 0 < mcWork N Wℓ :=
  mul_pos (Nat.cast_pos.mpr hN) hW

end SingleLevelDefs

/-! ### Single-level Monte Carlo unbiasedness and $L^2$ error bounds -/

section SingleLevelError

private lemma integral_eval_pi {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (i : ι) {g : Ω i → X}
    (hg : AEStronglyMeasurable g (μ i)) :
    ∫ ω, g (ω i) ∂Measure.pi μ = ∫ y, g y ∂μ i := by
  have hmp := measurePreserving_eval μ i
  have hg_map : AEStronglyMeasurable g (Measure.map (fun ω : ∀ j, Ω j ↦ ω i) (Measure.pi μ)) := by
    rwa [hmp.map_eq]
  rw [← integral_map hmp.measurable.aemeasurable hg_map, hmp.map_eq]

/-- $L^p$ closure of `hilbertMonteCarloApprox` on the $N$-fold product probability
space. -/
lemma memLp_hilbertMonteCarloApprox {P X : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : ℕ) {f : P → X} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (hilbertMonteCarloApprox N f) p (Measure.pi (fun _ : Fin N ↦ μ)) := by
  have h_eq : hilbertMonteCarloApprox N f =
      (N : ℝ)⁻¹ • ∑ i : Fin N, fun ω : Fin N → P ↦ f (ω i) := by
    ext ω
    simp [hilbertMonteCarloApprox_apply, Finset.sum_apply]
  rw [h_eq]
  refine (memLp_finsetSum' univ fun i _ ↦ ?_).const_smul (N : ℝ)⁻¹
  exact hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ μ) i)

/-- Bochner integrability of `hilbertMonteCarloApprox` on the $N$-fold product
probability space. -/
lemma integrable_hilbertMonteCarloApprox {P X : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : ℕ) {f : P → X} (hf : Integrable f μ) :
    Integrable (hilbertMonteCarloApprox N f) (Measure.pi (fun _ : Fin N ↦ μ)) :=
  memLp_one_iff_integrable.mp (memLp_hilbertMonteCarloApprox N (memLp_one_iff_integrable.mpr hf))

/-- Bochner unbiasedness of `hilbertMonteCarloApprox` for $N \ge 1$ i.i.d. samples
valued in a normed space $\mathcal{X}$. -/
theorem integral_hilbertMonteCarloApprox {P X : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} (hN : 0 < N) {f : P → X} (hf : Integrable f μ) :
    ∫ ω, hilbertMonteCarloApprox N f ω ∂Measure.pi (fun _ : Fin N ↦ μ) = ∫ y, f y ∂μ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [hilbertMonteCarloApprox_apply]
  rw [integral_smul, integral_finsetSum]
  · have hsum : (∑ i : Fin N, ∫ ω, f (ω i) ∂Measure.pi (fun _ : Fin N ↦ μ)) =
        ∑ _i : Fin N, ∫ y, f y ∂μ :=
      sum_congr rfl fun i _ ↦ integral_eval_pi i hf.aestronglyMeasurable
    rw [hsum, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hN0, one_smul]
  · intro i _
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin N ↦ μ) i))

private lemma lpNorm_two_real_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g ν) :
    lpNorm g 2 ν = (∫ ω, |g ω| ^ 2 ∂ν) ^ ((1 : ℝ) / 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, Real.rpow_two]

/-- Exact mean-squared error identity for `hilbertMonteCarloApprox`: for $N \ge 1$
and $f \in L^2(\mu)$, the mean squared error on the $N$-fold product space equals
$N^{-1} \mathrm{Var}_\mu(f)$. -/
theorem integral_sq_hilbertMonteCarloApprox_sub_eq {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {f : P → ℝ}
    (hf : MemLp f 2 μ) :
    ∫ ω, |(∫ y, f y ∂μ) - hilbertMonteCarloApprox N f ω| ^ 2
      ∂Measure.pi (fun _ : Fin N ↦ μ) = (N : ℝ)⁻¹ * variance f μ := by
  let ν : Measure (Fin N → P) := Measure.pi (fun _ : Fin N ↦ μ)
  have hM_L2 : MemLp (hilbertMonteCarloApprox N f) 2 ν := memLp_hilbertMonteCarloApprox N hf
  have hM_mean : ∫ ω, hilbertMonteCarloApprox N f ω ∂ν = ∫ y, f y ∂μ :=
    integral_hilbertMonteCarloApprox hN (hf.integrable one_le_two)
  have h_integrand :
      (fun ω ↦ |(∫ y, f y ∂μ) - hilbertMonteCarloApprox N f ω| ^ 2) =
        fun ω ↦ (hilbertMonteCarloApprox N f ω - ∫ ω', hilbertMonteCarloApprox N f ω' ∂ν) ^ 2 := by
    ext ω
    rw [hM_mean, sq_abs]
    ring
  have hM_sum : hilbertMonteCarloApprox N f =
      (N : ℝ)⁻¹ • ∑ i : Fin N, fun ω : Fin N → P ↦ f (ω i) := by
    ext ω
    simp [hilbertMonteCarloApprox_apply, Finset.sum_apply]
  rw [h_integrand, ← variance_eq_integral hM_L2.aemeasurable, hM_sum, variance_smul,
    variance_sum_pi (fun _ : Fin N ↦ hf), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- Mean-squared error upper bound for `hilbertMonteCarloApprox`: for $N \ge 1$
and $f \in L^2(\mu)$,
$\int |(\int f\,\mathrm{d}\mu) - \mathrm{MC}_N(f)|^2 \le N^{-1} \int |f|^2\,\mathrm{d}\mu$. -/
theorem integral_sq_hilbertMonteCarloApprox_sub_le {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {f : P → ℝ}
    (hf : MemLp f 2 μ) :
    ∫ ω, |(∫ y, f y ∂μ) - hilbertMonteCarloApprox N f ω| ^ 2
      ∂Measure.pi (fun _ : Fin N ↦ μ) ≤ (N : ℝ)⁻¹ * ∫ y, |f y| ^ 2 ∂μ := by
  rw [integral_sq_hilbertMonteCarloApprox_sub_eq hN hf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hvar := variance_le_expectation_sq hf.aestronglyMeasurable
  simpa only [Pi.pow_apply, sq_abs] using hvar

/-- Root-mean-squared error bound for $N$-sample Monte Carlo integration on a probability space:
for $N \ge 1$ and $f \in L^2(\mu)$,
$(\int |(\int f\,\mathrm{d}\mu) - \mathrm{MC}_N(f)|^2)^{1/2} \le
N^{-1/2} (\int |f|^2\,\mathrm{d}\mu)^{1/2}$. -/
theorem rmse_hilbertMonteCarloApprox_real_le {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {f : P → ℝ}
    (hf : MemLp f 2 μ) :
    (∫ ω, |(∫ y, f y ∂μ) - hilbertMonteCarloApprox N f ω| ^ 2
      ∂Measure.pi (fun _ : Fin N ↦ μ)) ^ ((1 : ℝ) / 2) ≤
      (N : ℝ) ^ (-(1 : ℝ) / 2) * (∫ y, |f y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
  have h_lhs_nonneg :
      0 ≤ ∫ ω, |(∫ y, f y ∂μ) - hilbertMonteCarloApprox N f ω| ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ μ) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h_f_nonneg : 0 ≤ ∫ y, |f y| ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc
    (∫ ω, |(∫ y, f y ∂μ) - hilbertMonteCarloApprox N f ω| ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ μ)) ^ ((1 : ℝ) / 2)
      ≤ ((N : ℝ)⁻¹ * ∫ y, |f y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow h_lhs_nonneg (integral_sq_hilbertMonteCarloApprox_sub_le hN hf)
          (by positivity)
    _ = (N : ℝ) ^ (-(1 : ℝ) / 2) * (∫ y, |f y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hN_nonneg) h_f_nonneg, ← Real.rpow_neg_one (N : ℝ),
          ← Real.rpow_mul hN_nonneg]
        ring_nf

/-- `eLpNorm` form of the $N$-sample Monte Carlo root-mean-squared error bound: for $N \ge 1$ and
$f \in L^2(\mu)$,
$(\int |(\int f\,\mathrm{d}\mu) - \mathrm{MC}_N(f)|^2)^{1/2} \le N^{-1/2} \|f\|_{L^2(\mu)}$. -/
theorem rmse_hilbertMonteCarloApprox_real_le_eLpNorm {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {f : P → ℝ}
    (hf : MemLp f 2 μ) :
    (∫ ω, |(∫ y, f y ∂μ) - hilbertMonteCarloApprox N f ω| ^ 2
      ∂Measure.pi (fun _ : Fin N ↦ μ)) ^ ((1 : ℝ) / 2) ≤
      (N : ℝ) ^ (-(1 : ℝ) / 2) * (eLpNorm f 2 μ).toReal := by
  rw [toReal_eLpNorm, lpNorm_two_real_eq hf.aestronglyMeasurable]
  exact rmse_hilbertMonteCarloApprox_real_le hN hf

private lemma lpNorm_two_hilbertMonteCarloApprox_le {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {g : P → ℝ}
    (hg : MemLp g 2 μ) :
    lpNorm (hilbertMonteCarloApprox N g) 2 (Measure.pi (fun _ : Fin N ↦ μ)) ≤ lpNorm g 2 μ := by
  let ν : Measure (Fin N → P) := Measure.pi (fun _ : Fin N ↦ μ)
  have h_sum : hilbertMonteCarloApprox N g =
      (N : ℝ)⁻¹ • ∑ i : Fin N, fun ω : Fin N → P ↦ g (ω i) := by
    ext ω
    simp [hilbertMonteCarloApprox_apply, Finset.sum_apply]
  have hi_mem : ∀ i ∈ (univ : Finset (Fin N)), MemLp (fun ω : Fin N → P ↦ g (ω i)) 2 ν :=
    fun i _ ↦ hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ μ) i)
  have hi_eq : ∀ i : Fin N, lpNorm (fun ω : Fin N → P ↦ g (ω i)) 2 ν = lpNorm g 2 μ := by
    intro i
    rw [lpNorm_two_real_eq (hi_mem i (mem_univ i)).aestronglyMeasurable,
      lpNorm_two_real_eq hg.aestronglyMeasurable]
    congr 1
    have hg_sq : AEStronglyMeasurable (fun y : P ↦ |g y| ^ 2) μ := by
      simpa only [Real.norm_eq_abs] using (hg.norm.integrable_sq).aestronglyMeasurable
    exact integral_eval_pi (μ := fun _ : Fin N ↦ μ) i hg_sq
  have hnorm_inv : (‖(N : ℝ)⁻¹‖₊ : ℝ) = (N : ℝ)⁻¹ := by
    rw [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [h_sum, lpNorm_const_smul, hnorm_inv]
  calc
    (N : ℝ)⁻¹ * lpNorm (∑ i : Fin N, fun ω : Fin N → P ↦ g (ω i)) 2 ν
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, lpNorm (fun ω : Fin N → P ↦ g (ω i)) 2 ν :=
        mul_le_mul_of_nonneg_left (lpNorm_sum_le hi_mem one_le_two) (by positivity)
    _ = (N : ℝ)⁻¹ * ((N : ℝ) * lpNorm g 2 μ) := by
        rw [sum_congr rfl fun i _ ↦ hi_eq i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = lpNorm g 2 μ := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne') _

/-- Triangle-inequality root-mean-squared error decomposition for the $N$-sample Monte Carlo
approximation of an approximate failure indicator $\mathbb{H}_{G_\ell}$ relative to
$\int \mathbb{H}_G\,\mathrm{d}\mu$: bounded by
$N^{-1/2} \|\mathbb{H}_G\|_{L^2(\mu)} + \|\mathbb{H}_G - \mathbb{H}_{G_\ell}\|_{L^2(\mu)}$. -/
theorem rmse_failureIndicator_mc_le_add {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {G : P → ℝ} (hG : Measurable G) {GApprox : ℕ → P → ℝ} {ℓ : ℕ}
    (hGApprox : Measurable (GApprox ℓ)) :
    (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
        hilbertMonteCarloApprox N (failureIndicator (GApprox ℓ)) ω| ^ 2
      ∂Measure.pi (fun _ : Fin N ↦ μ)) ^ ((1 : ℝ) / 2) ≤
      (N : ℝ) ^ (-(1 : ℝ) / 2) * (∫ y, |failureIndicator G y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2) +
        (∫ y, |failureIndicator G y - failureIndicator (GApprox ℓ) y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
  let ν : Measure (Fin N → P) := Measure.pi (fun _ : Fin N ↦ μ)
  have hHG : MemLp (failureIndicator G) 2 μ := memLp_failureIndicator hG 2
  have hHGℓ : MemLp (failureIndicator (GApprox ℓ)) 2 μ := memLp_failureIndicator hGApprox 2
  have hdiff : MemLp (fun y ↦ failureIndicator G y - failureIndicator (GApprox ℓ) y) 2 μ :=
    hHG.sub hHGℓ
  let u : (Fin N → P) → ℝ :=
    fun ω ↦ (∫ y, failureIndicator G y ∂μ) - hilbertMonteCarloApprox N (failureIndicator G) ω
  let v : (Fin N → P) → ℝ :=
    hilbertMonteCarloApprox N (fun y ↦ failureIndicator G y - failureIndicator (GApprox ℓ) y)
  have hu : MemLp u 2 ν := (memLp_const _).sub (memLp_hilbertMonteCarloApprox N hHG)
  have hv : MemLp v 2 ν := memLp_hilbertMonteCarloApprox N hdiff
  have h_decomp : (fun ω : Fin N → P ↦ (∫ y, failureIndicator G y ∂μ) -
      hilbertMonteCarloApprox N (failureIndicator (GApprox ℓ)) ω) = u + v := by
    ext ω
    simp only [u, v, Pi.add_apply, hilbertMonteCarloApprox_sub]
    ring
  rw [← lpNorm_two_real_eq (h_decomp ▸ (hu.add hv).aestronglyMeasurable), h_decomp]
  calc
    lpNorm (u + v) 2 ν
      ≤ lpNorm u 2 ν + lpNorm v 2 ν := lpNorm_add_le hu one_le_two
    _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) * (∫ y, |failureIndicator G y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2) +
          (∫ y, |failureIndicator G y - failureIndicator (GApprox ℓ) y| ^ 2 ∂μ) ^
            ((1 : ℝ) / 2) := by
        rw [lpNorm_two_real_eq hu.aestronglyMeasurable,
          ← lpNorm_two_real_eq hdiff.aestronglyMeasurable]
        exact add_le_add (rmse_hilbertMonteCarloApprox_real_le hN hHG)
          (lpNorm_two_hilbertMonteCarloApprox_le hN hdiff)

/-- Bias--standard-deviation root-mean-squared error bound for the $N$-sample Monte Carlo
approximation of $\mathbb{H}_{G_\ell}$ relative to $\int \mathbb{H}_G\,\mathrm{d}\mu$: bounded by
$|\int \mathbb{H}_G\,\mathrm{d}\mu - \int \mathbb{H}_{G_\ell}\,\mathrm{d}\mu| + N^{-1/2}$. -/
theorem rmse_failureIndicator_mc_le_bias_add_std {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {G : P → ℝ} {GApprox : ℕ → P → ℝ} {ℓ : ℕ} (hGApprox : Measurable (GApprox ℓ)) :
    (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
        hilbertMonteCarloApprox N (failureIndicator (GApprox ℓ)) ω| ^ 2
      ∂Measure.pi (fun _ : Fin N ↦ μ)) ^ ((1 : ℝ) / 2) ≤
      |(∫ y, failureIndicator G y ∂μ) - ∫ y, failureIndicator (GApprox ℓ) y ∂μ| +
        (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  let ν : Measure (Fin N → P) := Measure.pi (fun _ : Fin N ↦ μ)
  have hHGℓ : MemLp (failureIndicator (GApprox ℓ)) 2 μ := memLp_failureIndicator hGApprox 2
  let u : (Fin N → P) → ℝ :=
    fun _ ↦ (∫ y, failureIndicator G y ∂μ) - ∫ y, failureIndicator (GApprox ℓ) y ∂μ
  let v : (Fin N → P) → ℝ :=
    fun ω ↦ (∫ y, failureIndicator (GApprox ℓ) y ∂μ) -
      hilbertMonteCarloApprox N (failureIndicator (GApprox ℓ)) ω
  have hu : MemLp u 2 ν := memLp_const _
  have hv : MemLp v 2 ν := (memLp_const _).sub (memLp_hilbertMonteCarloApprox N hHGℓ)
  have h_decomp : (fun ω : Fin N → P ↦ (∫ y, failureIndicator G y ∂μ) -
      hilbertMonteCarloApprox N (failureIndicator (GApprox ℓ)) ω) = u + v := by
    ext ω
    simp only [u, v, Pi.add_apply]
    ring
  have hu_norm : lpNorm u 2 ν =
      |(∫ y, failureIndicator G y ∂μ) - ∫ y, failureIndicator (GApprox ℓ) y ∂μ| := by
    rw [lpNorm_two_real_eq hu.aestronglyMeasurable]
    simp only [u, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _)]
  have hv_norm : lpNorm v 2 ν ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [lpNorm_two_real_eq hv.aestronglyMeasurable]
    refine (rmse_hilbertMonteCarloApprox_real_le hN hHGℓ).trans ?_
    have h_ind_sq : ∫ y, |failureIndicator (GApprox ℓ) y| ^ 2 ∂μ ≤ 1 := by
      have hint : Integrable (fun y ↦ |failureIndicator (GApprox ℓ) y| ^ 2) μ := by
        simpa only [Real.norm_eq_abs] using hHGℓ.norm.integrable_sq
      refine (integral_mono hint (integrable_const 1) fun y ↦ ?_).trans_eq (by simp)
      dsimp only
      rw [sq_abs, sq_failureIndicator]
      exact failureIndicator_le_one (GApprox ℓ) y
    have hpow_le : (∫ y, |failureIndicator (GApprox ℓ) y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤ 1 :=
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) h_ind_sq
        (by positivity)).trans_eq (Real.one_rpow _)
    exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg N) _) hpow_le
  rw [← lpNorm_two_real_eq (h_decomp ▸ (hu.add hv).aestronglyMeasurable), h_decomp]
  exact (lpNorm_add_le hu one_le_two).trans (by rw [hu_norm]; exact add_le_add le_rfl hv_norm)

end SingleLevelError

/-! ### Failure-indicator bias, $L^2$ error, and single-level Monte Carlo rate -/

section SingleLevelRates

/-- Under geometric QoI approximation `HasQoIApproxRate G GApprox CG α q` and linear threshold
probability decay `HasThresholdRegularity μ G ε₀ CG` on a probability space, the failure-indicator
bias decays as $O(\alpha^{q \ell})$ and the $L^2(\mu)$ indicator error decays as
$O(\alpha^{(q/2) \ell})$ uniformly across all levels $\ell \in \mathbb{N}$. -/
theorem exists_failureIndicator_bias_and_l2_bound {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G)
    {GApprox : ℕ → P → ℝ} (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ))
    {CG α q ε₀ : ℝ} (happrox : HasQoIApproxRate G GApprox CG α q)
    (hreg : HasThresholdRegularity μ G ε₀ CG) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ ℓ : ℕ,
      |(∫ y, failureIndicator G y ∂μ) - ∫ y, failureIndicator (GApprox ℓ) y ∂μ| ≤
        C₁ * α ^ (q * (ℓ : ℝ)) ∧
      (∫ y, |failureIndicator G y - failureIndicator (GApprox ℓ) y| ^ 2 ∂μ) ^
        ((1 : ℝ) / 2) ≤ C₂ * α ^ ((q / 2) * (ℓ : ℝ)) := by
  obtain ⟨hCG, hα0, hα1, hq, hG_bound⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨C₁, hC₁_pos, hband⟩ :=
    measureReal_abs_le_of_hasThresholdRegularity μ hCG hα0 hα1 hq hreg
  refine ⟨C₁, hC₁_pos, C₁ ^ ((1 : ℝ) / 2), Real.rpow_pos_of_pos hC₁_pos _, fun ℓ ↦ ?_⟩
  let B : ℝ := CG * α ^ (q * (ℓ : ℝ))
  let S : Set P := {y : P | |G y| ≤ B}
  have hS_meas : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp hG)
    measurable_const
  have hint_diff : Integrable (fun y ↦ failureIndicator G y - failureIndicator (GApprox ℓ) y) μ :=
    (integrable_failureIndicator hG).sub (integrable_failureIndicator (hGApprox ℓ))
  have hpt_le : ∀ y : P,
      |failureIndicator G y - failureIndicator (GApprox ℓ) y| ≤ S.indicator 1 y := by
    intro y
    by_cases hne : failureIndicator G y = failureIndicator (GApprox ℓ) y
    · rw [hne, sub_self, abs_zero]
      by_cases hy : y ∈ S <;> simp [hy]
    · have hyS : y ∈ S := abs_le_of_failureIndicator_ne (hG_bound ℓ y) hne
      rw [Set.indicator_of_mem hyS, Pi.one_apply]
      exact abs_failureIndicator_sub_le_one G (GApprox ℓ) y
  have hL1_le : ∫ y, |failureIndicator G y - failureIndicator (GApprox ℓ) y| ∂μ ≤
      C₁ * α ^ (q * (ℓ : ℝ)) := by
    calc
      ∫ y, |failureIndicator G y - failureIndicator (GApprox ℓ) y| ∂μ
        ≤ ∫ y, S.indicator (1 : P → ℝ) y ∂μ :=
          integral_mono hint_diff.norm ((integrable_const 1).indicator hS_meas) hpt_le
      _ = μ.real S := integral_indicator_one hS_meas
      _ ≤ C₁ * α ^ (q * (ℓ : ℝ)) := hband ℓ
  have hbias :
      |(∫ y, failureIndicator G y ∂μ) - ∫ y, failureIndicator (GApprox ℓ) y ∂μ| ≤
        C₁ * α ^ (q * (ℓ : ℝ)) := by
    rw [← integral_sub (integrable_failureIndicator hG) (integrable_failureIndicator (hGApprox ℓ))]
    exact abs_integral_le_integral_abs.trans hL1_le
  have hsq_eq :
      ∫ y, |failureIndicator G y - failureIndicator (GApprox ℓ) y| ^ 2 ∂μ =
        ∫ y, |failureIndicator G y - failureIndicator (GApprox ℓ) y| ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [sq_abs, sq_failureIndicator_sub_eq_abs]
  have hL2 :
      (∫ y, |failureIndicator G y - failureIndicator (GApprox ℓ) y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        C₁ ^ ((1 : ℝ) / 2) * α ^ ((q / 2) * (ℓ : ℝ)) := by
    rw [hsq_eq]
    calc
      (∫ y, |failureIndicator G y - failureIndicator (GApprox ℓ) y| ∂μ) ^ ((1 : ℝ) / 2)
        ≤ (C₁ * α ^ (q * (ℓ : ℝ))) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hL1_le (by positivity)
      _ = C₁ ^ ((1 : ℝ) / 2) * α ^ ((q / 2) * (ℓ : ℝ)) := by
          rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hα0.le _), ← Real.rpow_mul hα0.le]
          ring_nf
  exact ⟨hbias, hL2⟩

/-- Single-level Monte Carlo sample-complexity rate for failure probabilities: under
`HasMultilevelApproxAndWork G GApprox W CG α q r` and `HasThresholdRegularity μ G ε₀ CG`, choosing
$N_\ell = \lceil \alpha^{-2 q \ell} \rceil_+$ achieves $O(\alpha^{q \ell})$ root-mean-squared error
with $O(\alpha^{-(2 q + r) \ell})$ computational work across all levels $\ell \in \mathbb{N}$. -/
theorem exists_mc_sample_rate {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G)
    {GApprox : ℕ → P → ℝ} (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ))
    {W : ℕ → ℝ} {CG α q r ε₀ : ℝ}
    (hmw : HasMultilevelApproxAndWork G GApprox W CG α q r)
    (hreg : HasThresholdRegularity μ G ε₀ CG) :
    ∃ (N : ℕ → ℕ) (Cerr Cwk : ℝ),
      (∀ ℓ : ℕ, 0 < N ℓ) ∧ 0 < Cerr ∧ 0 < Cwk ∧
      ∀ ℓ : ℕ,
        (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
            hilbertMonteCarloApprox (N ℓ) (failureIndicator (GApprox ℓ)) ω| ^ 2
          ∂Measure.pi (fun _ : Fin (N ℓ) ↦ μ)) ^ ((1 : ℝ) / 2) ≤
          Cerr * α ^ (q * (ℓ : ℝ)) ∧
        mcWork (N ℓ) (W ℓ) ≤ Cwk * α ^ (-(2 * q + r) * (ℓ : ℝ)) := by
  obtain ⟨happrox, hwork⟩ := hasMultilevelApproxAndWork_iff.mp hmw
  obtain ⟨_, hα0, hα1, hq, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨hW_pos, _, _, CW, hCW_pos, hW_bound⟩ := hasLevelWorkBound_iff.mp hwork
  obtain ⟨C₁, hC₁_pos, _, _, hbias_l2⟩ :=
    exists_failureIndicator_bias_and_l2_bound hG hGApprox happrox hreg
  let N : ℕ → ℕ := fun ℓ ↦ ⌈α ^ (-2 * q * (ℓ : ℝ))⌉₊
  have h_one_le : ∀ ℓ : ℕ, 1 ≤ α ^ (-2 * q * (ℓ : ℝ)) := fun ℓ ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1.le
      (by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ])
  have hN_pos : ∀ ℓ : ℕ, 0 < N ℓ := fun ℓ ↦
    Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (h_one_le ℓ))
  refine ⟨N, C₁ + 1, 2 * CW, hN_pos, by linarith, by positivity, fun ℓ ↦ ?_⟩
  have hN_ge : α ^ (-2 * q * (ℓ : ℝ)) ≤ (N ℓ : ℝ) := Nat.le_ceil _
  have hN_le : (N ℓ : ℝ) ≤ 2 * α ^ (-2 * q * (ℓ : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (le_trans zero_le_one (h_one_le ℓ))
    linarith [h_one_le ℓ]
  have hstd_le : (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) ≤ α ^ (q * (ℓ : ℝ)) := by
    calc
      (N ℓ : ℝ) ^ (-(1 : ℝ) / 2)
        ≤ (α ^ (-2 * q * (ℓ : ℝ))) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hα0 _) hN_ge (by norm_num)
      _ = α ^ (q * (ℓ : ℝ)) := by
          rw [← Real.rpow_mul hα0.le]
          ring_nf
  have herr :
      (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
          hilbertMonteCarloApprox (N ℓ) (failureIndicator (GApprox ℓ)) ω| ^ 2
        ∂Measure.pi (fun _ : Fin (N ℓ) ↦ μ)) ^ ((1 : ℝ) / 2) ≤
        (C₁ + 1) * α ^ (q * (ℓ : ℝ)) := by
    calc
      (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
          hilbertMonteCarloApprox (N ℓ) (failureIndicator (GApprox ℓ)) ω| ^ 2
        ∂Measure.pi (fun _ : Fin (N ℓ) ↦ μ)) ^ ((1 : ℝ) / 2)
        ≤ |(∫ y, failureIndicator G y ∂μ) - ∫ y, failureIndicator (GApprox ℓ) y ∂μ| +
            (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) :=
          rmse_failureIndicator_mc_le_bias_add_std (hN_pos ℓ) (hGApprox ℓ)
      _ ≤ C₁ * α ^ (q * (ℓ : ℝ)) + α ^ (q * (ℓ : ℝ)) := add_le_add (hbias_l2 ℓ).1 hstd_le
      _ = (C₁ + 1) * α ^ (q * (ℓ : ℝ)) := by ring
  have hwk : mcWork (N ℓ) (W ℓ) ≤ 2 * CW * α ^ (-(2 * q + r) * (ℓ : ℝ)) := by
    rw [mcWork_apply]
    calc
      (N ℓ : ℝ) * W ℓ
        ≤ (2 * α ^ (-2 * q * (ℓ : ℝ))) * (CW * α ^ (-r * (ℓ : ℝ))) :=
          mul_le_mul hN_le (hW_bound ℓ) (hW_pos ℓ).le (by positivity)
      _ = 2 * CW * (α ^ (-2 * q * (ℓ : ℝ)) * α ^ (-r * (ℓ : ℝ))) := by ring
      _ = 2 * CW * α ^ (-(2 * q + r) * (ℓ : ℝ)) := by
          rw [← Real.rpow_add hα0]
          ring_nf
  exact ⟨herr, hwk⟩

end SingleLevelRates

/-! ### Multilevel Monte Carlo sample space, estimator, work, and variance -/

section MultilevelEstimatorAndVariance

/-- Independent multilevel sample space $\prod_{\ell = 0}^L \mathcal{P}^{N_\ell}$ up to finest level
$L \in \mathbb{N}$ with level sample sizes $N : \mathbb{N} \to \mathbb{N}$. -/
abbrev MLMCSampleSpace (P : Type*) (L : ℕ) (N : ℕ → ℕ) : Type _ :=
  ∀ ℓ : Fin (L + 1), Fin (N ℓ) → P

/-- Product probability measure on `MLMCSampleSpace` modeling independent i.i.d.
draws of size $N_\ell$ from $\mu$ across levels $\ell \in \{0, \dots, L\}$. -/
noncomputable def mlmcSampleMeasure {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (L : ℕ) (N : ℕ → ℕ) : Measure (MLMCSampleSpace P L N) :=
  Measure.pi (fun ℓ : Fin (L + 1) ↦ Measure.pi (fun _ : Fin (N ℓ) ↦ μ))

lemma mlmcSampleMeasure_def {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (L : ℕ) (N : ℕ → ℕ) :
    mlmcSampleMeasure μ L N =
      Measure.pi (fun ℓ : Fin (L + 1) ↦ Measure.pi (fun _ : Fin (N ℓ) ↦ μ)) := by
  rfl

/-- `mlmcSampleMeasure` is a probability measure whenever $\mu$ is a probability
measure. -/
instance instIsProbabilityMeasureMlmcSampleMeasure {P : Type*} [MeasurableSpace P]
    (μ : Measure P) [IsProbabilityMeasure μ] (L : ℕ) (N : ℕ → ℕ) :
    IsProbabilityMeasure (mlmcSampleMeasure μ L N) := by
  rw [mlmcSampleMeasure_def]
  infer_instance

/-- Multilevel Monte Carlo estimator $\sum_{\ell = 0}^L \mathrm{MC}_{N_\ell}(f_\ell - f_{\ell - 1})$
(with $f_{-1} = 0$ via `ProbabilityTheory.mlmcLevelDiff`) at finest level $L$ on
`MLMCSampleSpace`. -/
noncomputable def mlmcApprox {P : Type*} (fApprox : ℕ → P → ℝ) (L : ℕ) (N : ℕ → ℕ)
    (ω : MLMCSampleSpace P L N) : ℝ :=
  ∑ ℓ : Fin (L + 1), hilbertMonteCarloApprox (N ℓ) (mlmcLevelDiff fApprox ℓ) (ω ℓ)

lemma mlmcApprox_def {P : Type*} (fApprox : ℕ → P → ℝ) (L : ℕ) (N : ℕ → ℕ) :
    mlmcApprox fApprox L N = fun ω : MLMCSampleSpace P L N ↦
      ∑ ℓ : Fin (L + 1), hilbertMonteCarloApprox (N ℓ) (mlmcLevelDiff fApprox ℓ) (ω ℓ) := by
  rfl

@[simp, grind =]
lemma mlmcApprox_apply {P : Type*} (fApprox : ℕ → P → ℝ) (L : ℕ) (N : ℕ → ℕ)
    (ω : MLMCSampleSpace P L N) :
    mlmcApprox fApprox L N ω =
      ∑ ℓ : Fin (L + 1), hilbertMonteCarloApprox (N ℓ) (mlmcLevelDiff fApprox ℓ) (ω ℓ) := by
  rfl

lemma mlmcApprox_zero {P : Type*} (fApprox : ℕ → P → ℝ) (N : ℕ → ℕ)
    (ω : MLMCSampleSpace P 0 N) :
    mlmcApprox fApprox 0 N ω = hilbertMonteCarloApprox (N 0) (fApprox 0) (ω 0) := by
  simp [mlmcApprox_apply]

/-- Bridge from `mlmcApprox` to `ProbabilityTheory.mlmcEstimator` at $L + 1$
levels. -/
theorem mlmcApprox_eq_mlmcEstimator {P : Type*} (fApprox : ℕ → P → ℝ) (L : ℕ) (N : ℕ → ℕ)
    (ω : MLMCSampleSpace P L N) :
    mlmcApprox fApprox L N ω =
      mlmcEstimator (L + 1) N (fun ℓ n ↦
        if hℓ : ℓ < L + 1 then
          if hn : n < N ℓ then mlmcLevelDiff fApprox ℓ (ω ⟨ℓ, hℓ⟩ ⟨n, hn⟩) else 0
        else 0) := by
  rw [mlmcApprox_apply, mlmcEstimator_def, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun ⟨ℓ, hℓ⟩ _ ↦ ?_
  rw [hilbertMonteCarloApprox_real_eq_mcSampleMean]
  simp [hℓ]

/-- Coupled computational work $N_0 W_0 + \sum_{\ell = 1}^L N_\ell (W_\ell + W_{\ell - 1})$ of an
$L$-level Multilevel Monte Carlo estimator, accounting for evaluating both $f_\ell$ and
$f_{\ell - 1}$ on each of the $N_\ell$ samples at levels $\ell \ge 1$. -/
noncomputable def mlmcWork (L : ℕ) (N : ℕ → ℕ) (W : ℕ → ℝ) : ℝ :=
  (N 0 : ℝ) * W 0 + ∑ ℓ ∈ Ico 1 (L + 1), (N ℓ : ℝ) * (W ℓ + W (ℓ - 1))

lemma mlmcWork_def (L : ℕ) (N : ℕ → ℕ) (W : ℕ → ℝ) :
    mlmcWork L N W = (N 0 : ℝ) * W 0 + ∑ ℓ ∈ Ico 1 (L + 1), (N ℓ : ℝ) * (W ℓ + W (ℓ - 1)) := by
  rfl

@[simp, grind =]
lemma mlmcWork_apply (L : ℕ) (N : ℕ → ℕ) (W : ℕ → ℝ) :
    mlmcWork L N W = (N 0 : ℝ) * W 0 + ∑ ℓ ∈ Ico 1 (L + 1), (N ℓ : ℝ) * (W ℓ + W (ℓ - 1)) := by
  rfl

lemma mlmcWork_zero (N : ℕ → ℕ) (W : ℕ → ℝ) :
    mlmcWork 0 N W = (N 0 : ℝ) * W 0 := by
  simp [mlmcWork_apply]

/-- Strict positivity of `mlmcWork` when $N_0 \ge 1$, $W_0 > 0$, and per-sample
costs are nonnegative up to level $L$. -/
theorem mlmcWork_pos {L : ℕ} {N : ℕ → ℕ} {W : ℕ → ℝ}
    (hN0 : 0 < N 0) (hW0 : 0 < W 0) (hW : ∀ ℓ ≤ L, 0 ≤ W ℓ) :
    0 < mlmcWork L N W := by
  rw [mlmcWork_apply]
  refine add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hN0) hW0) (sum_nonneg fun ℓ hℓ ↦ ?_)
  rw [mem_Ico] at hℓ
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hW ℓ (by omega)) (hW (ℓ - 1) (by omega)))

/-- Strict positivity of `mlmcWork` when $N_0 \ge 1$, $W_0 > 0$, and $W$ is
monotone. -/
theorem mlmcWork_pos_of_monotone {L : ℕ} {N : ℕ → ℕ} {W : ℕ → ℝ}
    (hN0 : 0 < N 0) (hW0 : 0 < W 0) (hmono : Monotone W) :
    0 < mlmcWork L N W :=
  mlmcWork_pos hN0 hW0 fun ℓ _ ↦ hW0.le.trans (hmono (Nat.zero_le ℓ))

/-- Under $W_0 \ge 0$ and monotonicity of per-sample costs $W$, coupled multilevel work is bounded
above by $2 \sum_{\ell = 0}^L N_\ell W_\ell$. -/
theorem mlmcWork_le_two_mul_sum (L : ℕ) (N : ℕ → ℕ) {W : ℕ → ℝ}
    (hW0 : 0 ≤ W 0) (hmono : Monotone W) :
    mlmcWork L N W ≤ 2 * ∑ ℓ ∈ range (L + 1), (N ℓ : ℝ) * W ℓ := by
  rw [mlmcWork_apply, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos L), mul_add, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun ℓ hℓ ↦ ?_)
  · nlinarith [Nat.cast_nonneg (α := ℝ) (N 0)]
  · have hle : W (ℓ - 1) ≤ W ℓ := hmono (Nat.sub_le ℓ 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (N ℓ)]

private lemma memLp_mlmcLevelDiff {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {fApprox : ℕ → P → ℝ} {L ℓ : ℕ} (hf : ∀ k ≤ L, MemLp (fApprox k) 2 μ) (hℓ : ℓ ≤ L) :
    MemLp (mlmcLevelDiff fApprox ℓ) 2 μ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · have h0 : mlmcLevelDiff fApprox 0 = fApprox 0 := funext (mlmcLevelDiff_zero fApprox)
    rw [h0]
    exact hf 0 hℓ
  · have h_eq : mlmcLevelDiff fApprox ℓ = fun y ↦ fApprox ℓ y - fApprox (ℓ - 1) y := by
      ext y
      exact mlmcLevelDiff_of_pos fApprox (Nat.pos_of_ne_zero hℓ0) y
    rw [h_eq]
    exact (hf ℓ hℓ).sub (hf (ℓ - 1) (by omega))

/-- $L^2$ closure of `mlmcApprox` on `mlmcSampleMeasure`. -/
lemma memLp_mlmcApprox {P : Type*} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
    {fApprox : ℕ → P → ℝ} {L : ℕ} (N : ℕ → ℕ) (hf : ∀ ℓ ≤ L, MemLp (fApprox ℓ) 2 μ) :
    MemLp (mlmcApprox fApprox L N) 2 (mlmcSampleMeasure μ L N) := by
  rw [mlmcSampleMeasure_def]
  have h_sum : mlmcApprox fApprox L N = ∑ ℓ : Fin (L + 1), fun ω : MLMCSampleSpace P L N ↦
      hilbertMonteCarloApprox (N ℓ) (mlmcLevelDiff fApprox ℓ) (ω ℓ) := by
    ext ω
    simp [mlmcApprox_apply, Finset.sum_apply]
  rw [h_sum]
  refine memLp_finsetSum' univ fun ℓ _ ↦ ?_
  have hℓ_L2 : MemLp (hilbertMonteCarloApprox (N ℓ) (mlmcLevelDiff fApprox ℓ)) 2
      (Measure.pi (fun _ : Fin (N ℓ) ↦ μ)) :=
    memLp_hilbertMonteCarloApprox (N ℓ) (memLp_mlmcLevelDiff hf (Nat.lt_succ_iff.mp ℓ.isLt))
  exact hℓ_L2.comp_measurePreserving
    (measurePreserving_eval (fun k : Fin (L + 1) ↦ Measure.pi (fun _ : Fin (N k) ↦ μ)) ℓ)

/-- Telescoping expectation of `mlmcApprox`: when $N_\ell \ge 1$ and $f_\ell$ is
integrable for all $0 \le \ell \le L$, the expectation of the $L$-level MLMC estimator equals
$\int f_L\,\mathrm{d}\mu$. -/
theorem integral_mlmcApprox {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] {fApprox : ℕ → P → ℝ} {L : ℕ} {N : ℕ → ℕ}
    (hN : ∀ ℓ ≤ L, 0 < N ℓ) (hf : ∀ ℓ ≤ L, Integrable (fApprox ℓ) μ) :
    ∫ ω, mlmcApprox fApprox L N ω ∂mlmcSampleMeasure μ L N = ∫ y, fApprox L y ∂μ := by
  let μℓ : ∀ ℓ : Fin (L + 1), Measure (Fin (N ℓ) → P) :=
    fun ℓ ↦ Measure.pi (fun _ : Fin (N ℓ) ↦ μ)
  have hint_diff : ∀ ℓ : Fin (L + 1), Integrable (mlmcLevelDiff fApprox ℓ) μ :=
    fun ℓ ↦ integrable_mlmcLevelDiff (L := L + 1) (fun k hk ↦ hf k (Nat.lt_succ_iff.mp hk)) ℓ.isLt
  rw [mlmcSampleMeasure_def]
  simp only [mlmcApprox_apply]
  rw [integral_finsetSum]
  · have h_each : (∑ ℓ : Fin (L + 1), ∫ ω,
        hilbertMonteCarloApprox (N ℓ) (mlmcLevelDiff fApprox ℓ) (ω ℓ) ∂Measure.pi μℓ) =
        ∑ ℓ : Fin (L + 1), ∫ y, mlmcLevelDiff fApprox ℓ y ∂μ := by
      refine sum_congr rfl fun ℓ _ ↦ ?_
      have hM_int : Integrable (hilbertMonteCarloApprox (N ℓ) (mlmcLevelDiff fApprox ℓ)) (μℓ ℓ) :=
        integrable_hilbertMonteCarloApprox (N ℓ) (hint_diff ℓ)
      rw [integral_eval_pi (μ := μℓ) ℓ hM_int.aestronglyMeasurable,
        integral_hilbertMonteCarloApprox (hN ℓ (Nat.lt_succ_iff.mp ℓ.isLt)) (hint_diff ℓ)]
    rw [h_each,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∫ y, mlmcLevelDiff fApprox k y ∂μ) (L + 1),
      ← integral_sum_mlmcLevelDiff_eq (L := L + 1) (Nat.succ_pos L)
        (fun k hk ↦ hf k (Nat.lt_succ_iff.mp hk)),
      Nat.add_sub_cancel]
  · intro ℓ _
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr
        (integrable_hilbertMonteCarloApprox (N ℓ) (hint_diff ℓ))).comp_measurePreserving
        (measurePreserving_eval μℓ ℓ))

/-- Exact variance additivity of `mlmcApprox` across independent level samples:
for $N_\ell \ge 1$ and $f_\ell \in L^2(\mu)$ ($0 \le \ell \le L$),
$\int |(\int f_L\,\mathrm{d}\mu) - \mathrm{MLMC}(f)|^2 = \sum_{\ell = 0}^L
\int |(\int \Delta_\ell f\,\mathrm{d}\mu) - \mathrm{MC}_{N_\ell}(\Delta_\ell f)|^2$. -/
theorem integral_sq_mlmcApprox_sub_eq_sum {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {fApprox : ℕ → P → ℝ} {L : ℕ} {N : ℕ → ℕ}
    (hN : ∀ ℓ ≤ L, 0 < N ℓ) (hf : ∀ ℓ ≤ L, MemLp (fApprox ℓ) 2 μ) :
    ∫ ω, |(∫ y, fApprox L y ∂μ) - mlmcApprox fApprox L N ω| ^ 2
      ∂mlmcSampleMeasure μ L N =
      ∑ ℓ ∈ range (L + 1),
        ∫ ωℓ, |(∫ y, mlmcLevelDiff fApprox ℓ y ∂μ) -
            hilbertMonteCarloApprox (N ℓ) (mlmcLevelDiff fApprox ℓ) ωℓ| ^ 2
          ∂Measure.pi (fun _ : Fin (N ℓ) ↦ μ) := by
  let μℓ : ∀ ℓ : Fin (L + 1), Measure (Fin (N ℓ) → P) :=
    fun ℓ ↦ Measure.pi (fun _ : Fin (N ℓ) ↦ μ)
  let Xℓ : ∀ ℓ : Fin (L + 1), (Fin (N ℓ) → P) → ℝ :=
    fun ℓ ↦ hilbertMonteCarloApprox (N ℓ) (mlmcLevelDiff fApprox ℓ)
  have hXℓ_L2 : ∀ ℓ : Fin (L + 1), MemLp (Xℓ ℓ) 2 (μℓ ℓ) :=
    fun ℓ ↦ memLp_hilbertMonteCarloApprox (N ℓ)
      (memLp_mlmcLevelDiff hf (Nat.lt_succ_iff.mp ℓ.isLt))
  have hML_L2 : MemLp (mlmcApprox fApprox L N) 2 (mlmcSampleMeasure μ L N) :=
    memLp_mlmcApprox N hf
  have hML_mean : ∫ ω, mlmcApprox fApprox L N ω ∂mlmcSampleMeasure μ L N = ∫ y, fApprox L y ∂μ :=
    integral_mlmcApprox hN fun ℓ hℓ ↦ (hf ℓ hℓ).integrable one_le_two
  have h_integrand :
      (fun ω ↦ |(∫ y, fApprox L y ∂μ) - mlmcApprox fApprox L N ω| ^ 2) =
        fun ω ↦ (mlmcApprox fApprox L N ω -
          ∫ ω', mlmcApprox fApprox L N ω' ∂mlmcSampleMeasure μ L N) ^ 2 := by
    ext ω
    rw [hML_mean, sq_abs]
    ring
  have h_sum_pi : mlmcApprox fApprox L N = ∑ ℓ : Fin (L + 1), fun ω ↦ Xℓ ℓ (ω ℓ) := by
    ext ω
    simp [mlmcApprox_apply, Xℓ, Finset.sum_apply]
  rw [h_integrand, ← variance_eq_integral hML_L2.aemeasurable, mlmcSampleMeasure_def, h_sum_pi,
    variance_sum_pi hXℓ_L2, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  have hℓ_le : (ℓ : ℕ) ≤ L := Nat.lt_succ_iff.mp ℓ.isLt
  have hXℓ_mean : ∫ ωℓ, Xℓ ℓ ωℓ ∂μℓ ℓ = ∫ y, mlmcLevelDiff fApprox ℓ y ∂μ :=
    integral_hilbertMonteCarloApprox (hN ℓ hℓ_le)
      ((memLp_mlmcLevelDiff hf hℓ_le).integrable one_le_two)
  rw [variance_eq_integral (hXℓ_L2 ℓ).aemeasurable, hXℓ_mean]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ωℓ ↦ ?_)
  dsimp only [Xℓ]
  rw [sq_abs]
  ring

/-- Multilevel Monte Carlo variance upper bound in terms of $L^2(\mu)$ level-difference norms:
$\int |(\int f_L\,\mathrm{d}\mu) - \mathrm{MLMC}(f)|^2 \le
\sum_{\ell = 0}^L N_\ell^{-1} \int |\Delta_\ell f|^2\,\mathrm{d}\mu$. -/
theorem integral_sq_mlmcApprox_sub_le_sum {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {fApprox : ℕ → P → ℝ} {L : ℕ} {N : ℕ → ℕ}
    (hN : ∀ ℓ ≤ L, 0 < N ℓ) (hf : ∀ ℓ ≤ L, MemLp (fApprox ℓ) 2 μ) :
    ∫ ω, |(∫ y, fApprox L y ∂μ) - mlmcApprox fApprox L N ω| ^ 2
      ∂mlmcSampleMeasure μ L N ≤
      ∑ ℓ ∈ range (L + 1), ((N ℓ : ℝ)⁻¹ * ∫ y, |mlmcLevelDiff fApprox ℓ y| ^ 2 ∂μ) := by
  rw [integral_sq_mlmcApprox_sub_eq_sum hN hf]
  refine sum_le_sum fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
  exact integral_sq_hilbertMonteCarloApprox_sub_le (hN ℓ hℓ_le) (memLp_mlmcLevelDiff hf hℓ_le)

end MultilevelEstimatorAndVariance

/-! ### Multilevel failure-indicator $L^2$ difference decay and complexity rates -/

section MultilevelRates

/-- Geometric $L^2(\mu)$ decay of consecutive approximate failure indicators: under
`HasQoIApproxRate G GApprox CG α q` and `HasThresholdRegularity μ G ε₀ CG`, there exists $C > 0$
such that $\|\mathbb{H}_{G_\ell} - \mathbb{H}_{G_{\ell - 1}}\|_{L^2(\mu)} \le
C \alpha^{(q / 2) \ell}$ for every level $\ell \ge 1$. -/
theorem exists_failureIndicator_levelDiff_l2_bound {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G)
    {GApprox : ℕ → P → ℝ} (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ))
    {CG α q ε₀ : ℝ} (happrox : HasQoIApproxRate G GApprox CG α q)
    (hreg : HasThresholdRegularity μ G ε₀ CG) :
    ∃ C > 0, ∀ ℓ : ℕ, 1 ≤ ℓ →
      (∫ y, |failureIndicator (GApprox ℓ) y - failureIndicator (GApprox (ℓ - 1)) y| ^ 2
        ∂μ) ^ ((1 : ℝ) / 2) ≤ C * α ^ ((q / 2) * (ℓ : ℝ)) := by
  obtain ⟨_, hα0, _, _, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨_, _, C₂, hC₂_pos, h_l2⟩ :=
    exists_failureIndicator_bias_and_l2_bound hG hGApprox happrox hreg
  have hshift_pos : 0 < α ^ (-(q / 2)) := Real.rpow_pos_of_pos hα0 _
  refine ⟨C₂ * (1 + α ^ (-(q / 2))), mul_pos hC₂_pos (by linarith), fun ℓ hℓ ↦ ?_⟩
  have hHG : MemLp (failureIndicator G) 2 μ := memLp_failureIndicator hG 2
  have hHGℓ : MemLp (failureIndicator (GApprox ℓ)) 2 μ := memLp_failureIndicator (hGApprox ℓ) 2
  have hHG_prev : MemLp (failureIndicator (GApprox (ℓ - 1))) 2 μ :=
    memLp_failureIndicator (hGApprox (ℓ - 1)) 2
  have htri := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hHGℓ hHG
    (h := failureIndicator (GApprox (ℓ - 1))) one_le_two
  have h_lhs : lpNorm (failureIndicator (GApprox ℓ) - failureIndicator (GApprox (ℓ - 1))) 2 μ =
      (∫ y, |failureIndicator (GApprox ℓ) y - failureIndicator (GApprox (ℓ - 1)) y| ^ 2 ∂μ) ^
        ((1 : ℝ) / 2) :=
    lpNorm_two_real_eq (hHGℓ.sub hHG_prev).aestronglyMeasurable
  have h_first : lpNorm (failureIndicator (GApprox ℓ) - failureIndicator G) 2 μ ≤
      C₂ * α ^ ((q / 2) * (ℓ : ℝ)) := by
    rw [lpNorm_sub_comm, lpNorm_two_real_eq (hHG.sub hHGℓ).aestronglyMeasurable]
    exact (h_l2 ℓ).2
  have h_second : lpNorm (failureIndicator G - failureIndicator (GApprox (ℓ - 1))) 2 μ ≤
      C₂ * α ^ (-(q / 2)) * α ^ ((q / 2) * (ℓ : ℝ)) := by
    rw [lpNorm_two_real_eq (hHG.sub hHG_prev).aestronglyMeasurable]
    refine ((h_l2 (ℓ - 1)).2).trans_eq ?_
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hℓ
    rw [hcast, mul_assoc, ← Real.rpow_add hα0]
    ring_nf
  rw [← h_lhs]
  calc
    lpNorm (failureIndicator (GApprox ℓ) - failureIndicator (GApprox (ℓ - 1))) 2 μ
      ≤ lpNorm (failureIndicator (GApprox ℓ) - failureIndicator G) 2 μ +
          lpNorm (failureIndicator G - failureIndicator (GApprox (ℓ - 1))) 2 μ := htri
    _ ≤ C₂ * α ^ ((q / 2) * (ℓ : ℝ)) + C₂ * α ^ (-(q / 2)) * α ^ ((q / 2) * (ℓ : ℝ)) :=
        add_le_add h_first h_second
    _ = C₂ * (1 + α ^ (-(q / 2))) * α ^ ((q / 2) * (ℓ : ℝ)) := by ring

/-- All-levels $L^2(\mu)$ decay bound for `ProbabilityTheory.mlmcLevelDiff` applied to approximate
failure indicators, covering $\ell = 0$ alongside $\ell \ge 1$. -/
theorem exists_mlmcLevelDiff_failureIndicator_l2_bound {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G)
    {GApprox : ℕ → P → ℝ} (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ))
    {CG α q ε₀ : ℝ} (happrox : HasQoIApproxRate G GApprox CG α q)
    (hreg : HasThresholdRegularity μ G ε₀ CG) :
    ∃ C > 0, ∀ ℓ : ℕ,
      (∫ y, |mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ y| ^ 2 ∂μ) ^
        ((1 : ℝ) / 2) ≤ C * α ^ ((q / 2) * (ℓ : ℝ)) := by
  obtain ⟨C, hC_pos, hdiff⟩ :=
    exists_failureIndicator_levelDiff_l2_bound hG hGApprox happrox hreg
  refine ⟨C + 1, by linarith, fun ℓ ↦ ?_⟩
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp only [mlmcLevelDiff_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    have hHG0 : MemLp (failureIndicator (GApprox 0)) 2 μ := memLp_failureIndicator (hGApprox 0) 2
    have h_int_le : ∫ y, |failureIndicator (GApprox 0) y| ^ 2 ∂μ ≤ 1 := by
      have hint : Integrable (fun y ↦ |failureIndicator (GApprox 0) y| ^ 2) μ := by
        simpa only [Real.norm_eq_abs] using hHG0.norm.integrable_sq
      refine (integral_mono hint (integrable_const 1) fun y ↦ ?_).trans_eq (by simp)
      dsimp only
      rw [sq_abs, sq_failureIndicator]
      exact failureIndicator_le_one (GApprox 0) y
    have h_rpow_le : (∫ y, |failureIndicator (GApprox 0) y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤ 1 :=
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) h_int_le
        (by positivity)).trans_eq (Real.one_rpow _)
    linarith
  · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
    have h_eq :
        (fun y ↦ |mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ y| ^ 2) =
          fun y ↦ |failureIndicator (GApprox ℓ) y - failureIndicator (GApprox (ℓ - 1)) y| ^ 2 := by
      ext y
      rw [mlmcLevelDiff_of_pos _ (Nat.pos_of_ne_zero hℓ0)]
    rw [h_eq]
    have hpos : 0 ≤ α ^ ((q / 2) * (ℓ : ℝ)) :=
      Real.rpow_nonneg (hasQoIApproxRate_iff.mp happrox).2.1.le _
    exact (hdiff ℓ hℓ1).trans (by nlinarith)

/-- Literal three-regime Multilevel Monte Carlo work-rate envelope from the source statement:
$\alpha^{-2 q L}$ when $r < q$, $L^2 \alpha^{-2 q L}$ when $q = r$, and $\alpha^{-(q + r) L}$ when
$q < r$. -/
noncomputable def mlmcPaperWorkEnvelope (α q r : ℝ) (L : ℕ) : ℝ :=
  if r < q then α ^ (-2 * q * (L : ℝ))
  else if q = r then (L : ℝ) ^ 2 * α ^ (-2 * q * (L : ℝ))
  else α ^ (-(q + r) * (L : ℝ))

lemma mlmcPaperWorkEnvelope_def (α q r : ℝ) (L : ℕ) :
    mlmcPaperWorkEnvelope α q r L =
      if r < q then α ^ (-2 * q * (L : ℝ))
      else if q = r then (L : ℝ) ^ 2 * α ^ (-2 * q * (L : ℝ))
      else α ^ (-(q + r) * (L : ℝ)) := by
  rfl

lemma mlmcPaperWorkEnvelope_of_gt (α : ℝ) {q r : ℝ} (h : r < q) (L : ℕ) :
    mlmcPaperWorkEnvelope α q r L = α ^ (-2 * q * (L : ℝ)) := by
  simp [mlmcPaperWorkEnvelope_def, h]

lemma mlmcPaperWorkEnvelope_of_eq (α : ℝ) {q r : ℝ} (h : q = r) (L : ℕ) :
    mlmcPaperWorkEnvelope α q r L = (L : ℝ) ^ 2 * α ^ (-2 * q * (L : ℝ)) := by
  subst h
  simp [mlmcPaperWorkEnvelope_def]

lemma mlmcPaperWorkEnvelope_of_lt (α : ℝ) {q r : ℝ} (h : q < r) (L : ℕ) :
    mlmcPaperWorkEnvelope α q r L = α ^ (-(q + r) * (L : ℝ)) := by
  have h1 : ¬ r < q := not_lt_of_gt h
  have h2 : q ≠ r := h.ne
  simp [mlmcPaperWorkEnvelope_def, h1, h2]

@[simp]
lemma mlmcPaperWorkEnvelope_zero_of_eq (α : ℝ) {q r : ℝ} (h : q = r) :
    mlmcPaperWorkEnvelope α q r 0 = 0 := by
  rw [mlmcPaperWorkEnvelope_of_eq α h 0]
  simp

/-- Uniform all-$L \in \mathbb{N}$ three-regime Multilevel Monte Carlo work-rate envelope:
$\alpha^{-2 q L}$ when $r < q$, $(L + 1)^2 \alpha^{-2 q L}$ when $q = r$, and
$\alpha^{-(q + r) L}$ when $q < r$. -/
noncomputable def mlmcUniformWorkEnvelope (α q r : ℝ) (L : ℕ) : ℝ :=
  if r < q then α ^ (-2 * q * (L : ℝ))
  else if q = r then ((L : ℝ) + 1) ^ 2 * α ^ (-2 * q * (L : ℝ))
  else α ^ (-(q + r) * (L : ℝ))

lemma mlmcUniformWorkEnvelope_def (α q r : ℝ) (L : ℕ) :
    mlmcUniformWorkEnvelope α q r L =
      if r < q then α ^ (-2 * q * (L : ℝ))
      else if q = r then ((L : ℝ) + 1) ^ 2 * α ^ (-2 * q * (L : ℝ))
      else α ^ (-(q + r) * (L : ℝ)) := by
  rfl

lemma mlmcUniformWorkEnvelope_of_gt (α : ℝ) {q r : ℝ} (h : r < q) (L : ℕ) :
    mlmcUniformWorkEnvelope α q r L = α ^ (-2 * q * (L : ℝ)) := by
  simp [mlmcUniformWorkEnvelope_def, h]

lemma mlmcUniformWorkEnvelope_of_eq (α : ℝ) {q r : ℝ} (h : q = r) (L : ℕ) :
    mlmcUniformWorkEnvelope α q r L = ((L : ℝ) + 1) ^ 2 * α ^ (-2 * q * (L : ℝ)) := by
  subst h
  simp [mlmcUniformWorkEnvelope_def]

lemma mlmcUniformWorkEnvelope_of_lt (α : ℝ) {q r : ℝ} (h : q < r) (L : ℕ) :
    mlmcUniformWorkEnvelope α q r L = α ^ (-(q + r) * (L : ℝ)) := by
  have h1 : ¬ r < q := not_lt_of_gt h
  have h2 : q ≠ r := h.ne
  simp [mlmcUniformWorkEnvelope_def, h1, h2]

/-- For every finest level $L \ge 1$ and $\alpha > 0$, `mlmcUniformWorkEnvelope`
is at most four times `mlmcPaperWorkEnvelope`. -/
theorem mlmcUniformWorkEnvelope_le_four_mul_paperWorkEnvelope {α : ℝ} (hα : 0 < α)
    (q r : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    mlmcUniformWorkEnvelope α q r L ≤ 4 * mlmcPaperWorkEnvelope α q r L := by
  rcases lt_trichotomy r q with hrq | rfl | hqr
  · rw [mlmcUniformWorkEnvelope_of_gt α hrq, mlmcPaperWorkEnvelope_of_gt α hrq]
    have hpos := Real.rpow_pos_of_pos hα (-2 * q * (L : ℝ))
    linarith
  · rw [mlmcUniformWorkEnvelope_of_eq α rfl, mlmcPaperWorkEnvelope_of_eq α rfl]
    have hpos := Real.rpow_pos_of_pos hα (-2 * r * (L : ℝ))
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hsq : ((L : ℝ) + 1) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by nlinarith
    calc
      ((L : ℝ) + 1) ^ 2 * α ^ (-2 * r * (L : ℝ))
        ≤ (4 * (L : ℝ) ^ 2) * α ^ (-2 * r * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq hpos.le
      _ = 4 * ((L : ℝ) ^ 2 * α ^ (-2 * r * (L : ℝ))) := by ring
  · rw [mlmcUniformWorkEnvelope_of_lt α hqr, mlmcPaperWorkEnvelope_of_lt α hqr]
    have hpos := Real.rpow_pos_of_pos hα (-(q + r) * (L : ℝ))
    linarith

private lemma mul_sum_range_pow (β : ℝ) (n : ℕ) :
    (β - 1) * ∑ k ∈ range n, β ^ k = β ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

private lemma exists_giles_sum_sq_le_uniformEnvelope {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (q r : ℝ) :
    ∃ Cg > 0, ∀ L : ℕ,
      α ^ (-2 * q * (L : ℝ)) * (∑ k ∈ range (L + 1), α ^ (((q - r) / 2) * (k : ℝ))) ^ 2 ≤
        Cg * mlmcUniformWorkEnvelope α q r L := by
  let β : ℝ := α ^ ((q - r) / 2)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hα0 _
  have hterm_eq : ∀ k : ℕ, α ^ (((q - r) / 2) * (k : ℝ)) = β ^ k := fun k ↦ by
    rw [Real.rpow_mul hα0.le, Real.rpow_natCast]
  rcases lt_trichotomy r q with hrq | rfl | hqr
  · have hβ_lt : β < 1 := Real.rpow_lt_one hα0.le hα1 (by linarith)
    have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt
    refine ⟨(1 / (1 - β)) ^ 2, by positivity, fun L ↦ ?_⟩
    rw [mlmcUniformWorkEnvelope_of_gt α hrq, sum_congr rfl fun k _ ↦ hterm_eq k]
    have hS_nonneg : 0 ≤ ∑ k ∈ range (L + 1), β ^ k := sum_nonneg fun _ _ ↦ pow_nonneg hβ_pos.le _
    have hS_le : ∑ k ∈ range (L + 1), β ^ k ≤ 1 / (1 - β) := by
      rw [le_div_iff₀ h1β]
      have hgeom := mul_sum_range_pow β (L + 1)
      have hpow_nonneg : 0 ≤ β ^ (L + 1) := pow_nonneg hβ_pos.le _
      nlinarith
    have hsq_le : (∑ k ∈ range (L + 1), β ^ k) ^ 2 ≤ (1 / (1 - β)) ^ 2 :=
      pow_le_pow_left₀ hS_nonneg hS_le 2
    have hbase_pos : 0 ≤ α ^ (-2 * q * (L : ℝ)) := Real.rpow_nonneg hα0.le _
    calc
      α ^ (-2 * q * (L : ℝ)) * (∑ k ∈ range (L + 1), β ^ k) ^ 2
        ≤ α ^ (-2 * q * (L : ℝ)) * (1 / (1 - β)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hbase_pos
      _ = (1 / (1 - β)) ^ 2 * α ^ (-2 * q * (L : ℝ)) := mul_comm _ _
  · refine ⟨1, zero_lt_one, fun L ↦ ?_⟩
    rw [mlmcUniformWorkEnvelope_of_eq α rfl, one_mul]
    have h_sum_eq : ∑ k ∈ range (L + 1), α ^ (((r - r) / 2) * (k : ℝ)) = (L : ℝ) + 1 := by
      simp [sum_const, card_range]
    rw [h_sum_eq, mul_comm]
  · have hβ_gt : 1 < β := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hα0 hα1 (by linarith)
    have hβ1 : 0 < β - 1 := sub_pos.mpr hβ_gt
    refine ⟨(β / (β - 1)) ^ 2, by positivity, fun L ↦ ?_⟩
    rw [mlmcUniformWorkEnvelope_of_lt α hqr, sum_congr rfl fun k _ ↦ hterm_eq k]
    have hS_nonneg : 0 ≤ ∑ k ∈ range (L + 1), β ^ k := sum_nonneg fun _ _ ↦ pow_nonneg hβ_pos.le _
    have hS_le : ∑ k ∈ range (L + 1), β ^ k ≤ (β / (β - 1)) * β ^ L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ1]
      have hgeom := mul_sum_range_pow β (L + 1)
      have hpow : β ^ (L + 1) = β * β ^ L := pow_succ' β L
      nlinarith
    have hsq_le : (∑ k ∈ range (L + 1), β ^ k) ^ 2 ≤ (β / (β - 1)) ^ 2 * (β ^ L) ^ 2 := by
      calc
        (∑ k ∈ range (L + 1), β ^ k) ^ 2
          ≤ ((β / (β - 1)) * β ^ L) ^ 2 := pow_le_pow_left₀ hS_nonneg hS_le 2
        _ = (β / (β - 1)) ^ 2 * (β ^ L) ^ 2 := mul_pow _ _ 2
    have hbase_pos : 0 ≤ α ^ (-2 * q * (L : ℝ)) := Real.rpow_nonneg hα0.le _
    have hβL_sq : α ^ (-2 * q * (L : ℝ)) * (β ^ L) ^ 2 = α ^ (-(q + r) * (L : ℝ)) := by
      have hpow2 : (β ^ L) ^ 2 = α ^ ((q - r) * (L : ℝ)) := by
        dsimp [β]
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
        push_cast
        ring_nf
      rw [hpow2, ← Real.rpow_add hα0]
      ring_nf
    calc
      α ^ (-2 * q * (L : ℝ)) * (∑ k ∈ range (L + 1), β ^ k) ^ 2
        ≤ α ^ (-2 * q * (L : ℝ)) * ((β / (β - 1)) ^ 2 * (β ^ L) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le hbase_pos
      _ = (β / (β - 1)) ^ 2 * (α ^ (-2 * q * (L : ℝ)) * (β ^ L) ^ 2) := by ring
      _ = (β / (β - 1)) ^ 2 * α ^ (-(q + r) * (L : ℝ)) := by rw [hβL_sq]

private noncomputable def gilesSampleReal (α q r : ℝ) (L ℓ : ℕ) : ℝ :=
  α ^ (-2 * q * (L : ℝ)) * α ^ (((q + r) / 2) * (ℓ : ℝ)) *
    ∑ k ∈ range (L + 1), α ^ (((q - r) / 2) * (k : ℝ))

private noncomputable def gilesSampleNat (α q r : ℝ) (L ℓ : ℕ) : ℕ :=
  if ℓ ≤ L then ⌈gilesSampleReal α q r L ℓ⌉₊ else 1

private lemma one_le_gilesSampleReal {α q r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q)
    {L ℓ : ℕ} (hℓ : ℓ ≤ L) :
    1 ≤ gilesSampleReal α q r L ℓ := by
  have hmem : ℓ ∈ range (L + 1) := mem_range.mpr (Nat.lt_succ_of_le hℓ)
  have hterm_le :
      α ^ (((q - r) / 2) * (ℓ : ℝ)) ≤ ∑ k ∈ range (L + 1), α ^ (((q - r) / 2) * (k : ℝ)) :=
    single_le_sum (f := fun k : ℕ ↦ α ^ (((q - r) / 2) * (k : ℝ)))
      (fun _ _ ↦ Real.rpow_nonneg hα0.le _) hmem
  have hprod_ge : α ^ (-q * (2 * (L : ℝ) - (ℓ : ℝ))) ≤ gilesSampleReal α q r L ℓ := by
    dsimp [gilesSampleReal]
    have hpos1 : 0 ≤ α ^ (-2 * q * (L : ℝ)) * α ^ (((q + r) / 2) * (ℓ : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hα0.le _) (Real.rpow_nonneg hα0.le _)
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hterm_le hpos1)
    rw [← Real.rpow_add hα0, ← Real.rpow_add hα0]
    ring_nf
  have hexp_nonpos : -q * (2 * (L : ℝ) - (ℓ : ℝ)) ≤ 0 := by
    have hℓL : (ℓ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hℓ
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  exact (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1.le hexp_nonpos).trans hprod_ge

private lemma gilesSampleNat_pos {α q r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q)
    (L ℓ : ℕ) :
    0 < gilesSampleNat α q r L ℓ := by
  dsimp [gilesSampleNat]
  split_ifs with hℓ
  · exact Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_gilesSampleReal hα0 hα1 hq hℓ))
  · exact zero_lt_one

private lemma sum_inv_gilesSampleNat_mul_le {α q r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q)
    (L : ℕ) :
    ∑ ℓ ∈ range (L + 1), (gilesSampleNat α q r L ℓ : ℝ)⁻¹ * α ^ (q * (ℓ : ℝ)) ≤
      α ^ (2 * q * (L : ℝ)) := by
  let S : ℝ := ∑ k ∈ range (L + 1), α ^ (((q - r) / 2) * (k : ℝ))
  have hS_pos : 0 < S :=
    sum_pos (fun _ _ ↦ Real.rpow_pos_of_pos hα0 _) (nonempty_range_iff.mpr (Nat.succ_ne_zero L))
  calc
    ∑ ℓ ∈ range (L + 1), (gilesSampleNat α q r L ℓ : ℝ)⁻¹ * α ^ (q * (ℓ : ℝ))
      ≤ ∑ ℓ ∈ range (L + 1), (gilesSampleReal α q r L ℓ)⁻¹ * α ^ (q * (ℓ : ℝ)) := by
        refine sum_le_sum fun ℓ hℓ ↦ ?_
        have hℓ_le : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
        have hN_ge : gilesSampleReal α q r L ℓ ≤ (gilesSampleNat α q r L ℓ : ℝ) := by
          simp only [gilesSampleNat, hℓ_le, ↓reduceIte]
          exact Nat.le_ceil _
        have hn_pos : 0 < gilesSampleReal α q r L ℓ :=
          lt_of_lt_of_le zero_lt_one (one_le_gilesSampleReal hα0 hα1 hq hℓ_le)
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hn_pos hN_ge) (Real.rpow_nonneg hα0.le _)
    _ = α ^ (2 * q * (L : ℝ)) * (S⁻¹ * S) := by
        have hterm : ∀ ℓ ∈ range (L + 1),
            (gilesSampleReal α q r L ℓ)⁻¹ * α ^ (q * (ℓ : ℝ)) =
              α ^ (2 * q * (L : ℝ)) * S⁻¹ * α ^ (((q - r) / 2) * (ℓ : ℝ)) := by
          intro ℓ _
          change (α ^ (-2 * q * (L : ℝ)) * α ^ (((q + r) / 2) * (ℓ : ℝ)) * S)⁻¹ *
              α ^ (q * (ℓ : ℝ)) = _
          rw [mul_inv, mul_inv, ← Real.rpow_neg hα0.le, ← Real.rpow_neg hα0.le]
          have h_exp1 : -(-2 * q * (L : ℝ)) = 2 * q * (L : ℝ) := by ring
          have h_exp2 : α ^ (-(((q + r) / 2) * (ℓ : ℝ))) * α ^ (q * (ℓ : ℝ)) =
              α ^ (((q - r) / 2) * (ℓ : ℝ)) := by
            rw [← Real.rpow_add hα0]
            ring_nf
          rw [h_exp1]
          calc
            α ^ (2 * q * (L : ℝ)) * α ^ (-(((q + r) / 2) * (ℓ : ℝ))) * S⁻¹ * α ^ (q * (ℓ : ℝ))
              = α ^ (2 * q * (L : ℝ)) * S⁻¹ *
                  (α ^ (-(((q + r) / 2) * (ℓ : ℝ))) * α ^ (q * (ℓ : ℝ))) := by ring
            _ = α ^ (2 * q * (L : ℝ)) * S⁻¹ * α ^ (((q - r) / 2) * (ℓ : ℝ)) := by rw [h_exp2]
        rw [sum_congr rfl hterm, ← mul_sum]
        dsimp [S]
        ring
    _ = α ^ (2 * q * (L : ℝ)) := by rw [inv_mul_cancel₀ hS_pos.ne', mul_one]

/-- Uniform Multilevel Monte Carlo sample-complexity rate across all finest levels
$L \in \mathbb{N}$: under `HasMultilevelApproxAndWork G GApprox W CG α q r` and
`HasThresholdRegularity μ G ε₀ CG`, there exists a positive sample-count family
$N : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ achieving $O(\alpha^{q L})$ root-mean-squared error
with computational work bounded by `mlmcUniformWorkEnvelope` for every
$L \in \mathbb{N}$. -/
theorem exists_mlmc_sample_rate_uniform {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G)
    {GApprox : ℕ → P → ℝ} (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ))
    {W : ℕ → ℝ} {CG α q r ε₀ : ℝ}
    (hmw : HasMultilevelApproxAndWork G GApprox W CG α q r)
    (hreg : HasThresholdRegularity μ G ε₀ CG) :
    ∃ (N : ℕ → ℕ → ℕ) (Cerr Cwk : ℝ),
      (∀ L ℓ : ℕ, 0 < N L ℓ) ∧ 0 < Cerr ∧ 0 < Cwk ∧
      (∀ L : ℕ,
        (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
            mlmcApprox (fun ℓ ↦ failureIndicator (GApprox ℓ)) L (N L) ω| ^ 2
          ∂mlmcSampleMeasure μ L (N L)) ^ ((1 : ℝ) / 2) ≤ Cerr * α ^ (q * (L : ℝ))) ∧
      (∀ L : ℕ, mlmcWork L (N L) W ≤ Cwk * mlmcUniformWorkEnvelope α q r L) := by
  obtain ⟨happrox, hwork⟩ := hasMultilevelApproxAndWork_iff.mp hmw
  obtain ⟨_, hα0, hα1, hq, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨hW_pos, hW_mono, _, CW, hCW_pos, hW_bound⟩ := hasLevelWorkBound_iff.mp hwork
  obtain ⟨C₁, hC₁_pos, _, _, hbias_l2⟩ :=
    exists_failureIndicator_bias_and_l2_bound hG hGApprox happrox hreg
  obtain ⟨Cd, hCd_pos, hdiff⟩ :=
    exists_mlmcLevelDiff_failureIndicator_l2_bound hG hGApprox happrox hreg
  obtain ⟨Cg, hCg_pos, hCg_bound⟩ := exists_giles_sum_sq_le_uniformEnvelope hα0 hα1 q r
  let N : ℕ → ℕ → ℕ := gilesSampleNat α q r
  have hN_pos : ∀ L ℓ : ℕ, 0 < N L ℓ := gilesSampleNat_pos hα0 hα1 hq
  refine ⟨N, C₁ + Cd, 4 * CW * Cg, hN_pos, by linarith, by positivity, fun L ↦ ?_, fun L ↦ ?_⟩
  · let fA : ℕ → P → ℝ := fun ℓ ↦ failureIndicator (GApprox ℓ)
    let νL : Measure (MLMCSampleSpace P L (N L)) := mlmcSampleMeasure μ L (N L)
    have hfA_L2 : ∀ ℓ ≤ L, MemLp (fA ℓ) 2 μ := fun ℓ _ ↦ memLp_failureIndicator (hGApprox ℓ) 2
    let u : MLMCSampleSpace P L (N L) → ℝ :=
      fun _ ↦ (∫ y, failureIndicator G y ∂μ) - ∫ y, fA L y ∂μ
    let v : MLMCSampleSpace P L (N L) → ℝ :=
      fun ω ↦ (∫ y, fA L y ∂μ) - mlmcApprox fA L (N L) ω
    have hu : MemLp u 2 νL := memLp_const _
    have hv : MemLp v 2 νL := (memLp_const _).sub (memLp_mlmcApprox (N L) hfA_L2)
    have h_decomp : (fun ω ↦ (∫ y, failureIndicator G y ∂μ) - mlmcApprox fA L (N L) ω) = u + v := by
      ext ω; simp only [u, v, Pi.add_apply]; ring
    have hu_norm : lpNorm u 2 νL ≤ C₁ * α ^ (q * (L : ℝ)) := by
      rw [lpNorm_two_real_eq hu.aestronglyMeasurable]
      simp only [u, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _)]
      exact (hbias_l2 L).1
    have hdiff_sq : ∀ ℓ : ℕ, ∫ y, |mlmcLevelDiff fA ℓ y| ^ 2 ∂μ ≤ Cd ^ 2 * α ^ (q * (ℓ : ℝ)) := by
      intro ℓ
      have h_nonneg : 0 ≤ ∫ y, |mlmcLevelDiff fA ℓ y| ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have h_pow2 : ((∫ y, |mlmcLevelDiff fA ℓ y| ^ 2 ∂μ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) ≤
          (Cd * α ^ ((q / 2) * (ℓ : ℝ))) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg h_nonneg _) (hdiff ℓ) (by norm_num)
      rw [← Real.rpow_mul h_nonneg, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one,
        Real.mul_rpow hCd_pos.le (Real.rpow_nonneg hα0.le _), Real.rpow_two,
        ← Real.rpow_mul hα0.le] at h_pow2
      convert h_pow2 using 3; ring
    have hv_sq : ∫ ω, |v ω| ^ 2 ∂νL ≤ Cd ^ 2 * α ^ (2 * q * (L : ℝ)) := by
      calc
        ∫ ω, |v ω| ^ 2 ∂νL
          ≤ ∑ ℓ ∈ range (L + 1), ((N L ℓ : ℝ)⁻¹ * ∫ y, |mlmcLevelDiff fA ℓ y| ^ 2 ∂μ) :=
            integral_sq_mlmcApprox_sub_le_sum (fun ℓ _ ↦ hN_pos L ℓ) hfA_L2
        _ ≤ ∑ ℓ ∈ range (L + 1), ((N L ℓ : ℝ)⁻¹ * (Cd ^ 2 * α ^ (q * (ℓ : ℝ)))) :=
            sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hdiff_sq ℓ) (by positivity)
        _ = Cd ^ 2 * ∑ ℓ ∈ range (L + 1), (N L ℓ : ℝ)⁻¹ * α ^ (q * (ℓ : ℝ)) := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
        _ ≤ Cd ^ 2 * α ^ (2 * q * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_gilesSampleNat_mul_le hα0 hα1 hq L) (sq_nonneg Cd)
    have hv_norm : lpNorm v 2 νL ≤ Cd * α ^ (q * (L : ℝ)) := by
      rw [lpNorm_two_real_eq hv.aestronglyMeasurable]
      calc
        (∫ ω, |v ω| ^ 2 ∂νL) ^ ((1 : ℝ) / 2)
          ≤ (Cd ^ 2 * α ^ (2 * q * (L : ℝ))) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hv_sq (by positivity)
        _ = Cd * α ^ (q * (L : ℝ)) := by
            rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hα0.le _), ← Real.sqrt_eq_rpow,
              Real.sqrt_sq hCd_pos.le, ← Real.rpow_mul hα0.le]
            ring_nf
    rw [← lpNorm_two_real_eq (h_decomp ▸ (hu.add hv).aestronglyMeasurable), h_decomp]
    calc
      lpNorm (u + v) 2 νL
        ≤ lpNorm u 2 νL + lpNorm v 2 νL := lpNorm_add_le hu one_le_two
      _ ≤ C₁ * α ^ (q * (L : ℝ)) + Cd * α ^ (q * (L : ℝ)) := add_le_add hu_norm hv_norm
      _ = (C₁ + Cd) * α ^ (q * (L : ℝ)) := by ring
  · let S : ℝ := ∑ k ∈ range (L + 1), α ^ (((q - r) / 2) * (k : ℝ))
    calc
      mlmcWork L (N L) W
        ≤ 2 * ∑ ℓ ∈ range (L + 1), (N L ℓ : ℝ) * W ℓ :=
          mlmcWork_le_two_mul_sum L (N L) (hW_pos 0).le hW_mono
      _ ≤ 2 * ∑ ℓ ∈ range (L + 1), (2 * gilesSampleReal α q r L ℓ) * (CW * α ^ (-r * (ℓ : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun ℓ hℓ ↦ ?_) zero_le_two
          have hℓ_le : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
          have h1 := one_le_gilesSampleReal (r := r) hα0 hα1 hq hℓ_le
          have hN_le : (N L ℓ : ℝ) ≤ 2 * gilesSampleReal α q r L ℓ := by
            simp only [N, gilesSampleNat, hℓ_le, ↓reduceIte]
            have hlt := Nat.ceil_lt_add_one (le_trans zero_le_one h1)
            linarith
          exact mul_le_mul hN_le (hW_bound ℓ) (hW_pos ℓ).le (by linarith)
      _ = 4 * CW * (α ^ (-2 * q * (L : ℝ)) * S ^ 2) := by
          have hterm : ∀ ℓ ∈ range (L + 1),
              (2 * gilesSampleReal α q r L ℓ) * (CW * α ^ (-r * (ℓ : ℝ))) =
                2 * CW * α ^ (-2 * q * (L : ℝ)) * S * α ^ (((q - r) / 2) * (ℓ : ℝ)) := by
            intro ℓ _
            change (2 * (α ^ (-2 * q * (L : ℝ)) * α ^ (((q + r) / 2) * (ℓ : ℝ)) * S)) *
                (CW * α ^ (-r * (ℓ : ℝ))) = _
            have hexp : α ^ (((q + r) / 2) * (ℓ : ℝ)) * α ^ (-r * (ℓ : ℝ)) =
                α ^ (((q - r) / 2) * (ℓ : ℝ)) := by
              rw [← Real.rpow_add hα0]; ring_nf
            calc
              (2 * (α ^ (-2 * q * (L : ℝ)) * α ^ (((q + r) / 2) * (ℓ : ℝ)) * S)) *
                  (CW * α ^ (-r * (ℓ : ℝ)))
                = 2 * CW * α ^ (-2 * q * (L : ℝ)) * S *
                    (α ^ (((q + r) / 2) * (ℓ : ℝ)) * α ^ (-r * (ℓ : ℝ))) := by ring
              _ = 2 * CW * α ^ (-2 * q * (L : ℝ)) * S *
                    α ^ (((q - r) / 2) * (ℓ : ℝ)) := by rw [hexp]
          rw [sum_congr rfl hterm, ← mul_sum]
          dsimp [S]; ring
      _ ≤ 4 * CW * (Cg * mlmcUniformWorkEnvelope α q r L) :=
          mul_le_mul_of_nonneg_left (hCg_bound L) (by positivity)
      _ = 4 * CW * Cg * mlmcUniformWorkEnvelope α q r L := by ring

/-- Multilevel Monte Carlo sample-complexity rate with the literal work envelope for $L \ge 1$:
under `HasMultilevelApproxAndWork G GApprox W CG α q r` and `HasThresholdRegularity μ G ε₀ CG`,
there exists a positive sample-count family achieving $O(\alpha^{q L})$ root-mean-squared error for
every $L \in \mathbb{N}$ and `mlmcPaperWorkEnvelope` work scaling for every
$L \ge 1$. -/
theorem exists_mlmc_sample_rate_of_one_le {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G)
    {GApprox : ℕ → P → ℝ} (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ))
    {W : ℕ → ℝ} {CG α q r ε₀ : ℝ}
    (hmw : HasMultilevelApproxAndWork G GApprox W CG α q r)
    (hreg : HasThresholdRegularity μ G ε₀ CG) :
    ∃ (N : ℕ → ℕ → ℕ) (Cerr Cwk : ℝ),
      (∀ L ℓ : ℕ, 0 < N L ℓ) ∧ 0 < Cerr ∧ 0 < Cwk ∧
      (∀ L : ℕ,
        (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
            mlmcApprox (fun ℓ ↦ failureIndicator (GApprox ℓ)) L (N L) ω| ^ 2
          ∂mlmcSampleMeasure μ L (N L)) ^ ((1 : ℝ) / 2) ≤ Cerr * α ^ (q * (L : ℝ))) ∧
      (∀ L : ℕ, 1 ≤ L → mlmcWork L (N L) W ≤ Cwk * mlmcPaperWorkEnvelope α q r L) := by
  obtain ⟨N, Cerr, Cwk, hN, hCerr, hCwk, herr, hwk⟩ :=
    exists_mlmc_sample_rate_uniform hG hGApprox hmw hreg
  have hα0 : 0 < α := (hasQoIApproxRate_iff.mp (hasMultilevelApproxAndWork_iff.mp hmw).1).2.1
  refine ⟨N, Cerr, 4 * Cwk, hN, hCerr, by positivity, herr, fun L hL ↦ ?_⟩
  calc
    mlmcWork L (N L) W
      ≤ Cwk * mlmcUniformWorkEnvelope α q r L := hwk L
    _ ≤ Cwk * (4 * mlmcPaperWorkEnvelope α q r L) :=
        mul_le_mul_of_nonneg_left
          (mlmcUniformWorkEnvelope_le_four_mul_paperWorkEnvelope hα0 q r hL) hCwk.le
    _ = 4 * Cwk * mlmcPaperWorkEnvelope α q r L := by ring

/-! ### Critical-regime ($q = r$) $L = 0$ counterexample -/

/-- When $q = r$, $W_0 > 0$, and $N_{0, 0} \ge 1$, no real constant $C_{\mathrm{wk}}$ satisfies
$\mathrm{mlmcWork}(0, N_0, W) \le C_{\mathrm{wk}} \cdot
\mathrm{mlmcPaperWorkEnvelope}(\alpha, q, r, 0)$ because the literal critical-regime envelope
$L^2 \alpha^{-2 q L}$ vanishes at $L = 0$. -/
theorem not_exists_mlmc_paperWorkEnvelope_at_zero_of_eq (α : ℝ) {q r : ℝ} (hq_eq_r : q = r)
    {W : ℕ → ℝ} (hW0 : 0 < W 0) {N : ℕ → ℕ → ℕ} (hN0 : 0 < N 0 0) :
    ¬ ∃ Cwk : ℝ, mlmcWork 0 (N 0) W ≤ Cwk * mlmcPaperWorkEnvelope α q r 0 := by
  rintro ⟨Cwk, hle⟩
  rw [mlmcWork_zero, mlmcPaperWorkEnvelope_zero_of_eq α hq_eq_r, mul_zero] at hle
  have hpos : 0 < (N 0 0 : ℝ) * W 0 := mul_pos (Nat.cast_pos.mpr hN0) hW0
  linarith

/-- Normalized Lebesgue probability measure $\frac{1}{2} \lambda|_{[-1, 1]}$ on the compact interval
`Set.Icc (-1 : ℝ) 1`. -/
noncomputable def symmetricUnitIntervalMeasure : Measure (Set.Icc (-1 : ℝ) 1) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.comap Subtype.val (volume.restrict (Set.Icc (-1 : ℝ) 1))

lemma symmetricUnitIntervalMeasure_def :
    symmetricUnitIntervalMeasure =
      (2 : ℝ≥0∞)⁻¹ • Measure.comap Subtype.val (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  rfl

/-- `symmetricUnitIntervalMeasure` is a probability measure on
`Set.Icc (-1 : ℝ) 1`. -/
instance instIsProbabilityMeasureSymmetricUnitIntervalMeasure :
    IsProbabilityMeasure symmetricUnitIntervalMeasure := by
  constructor
  rw [symmetricUnitIntervalMeasure_def, smul_apply, smul_eq_mul]
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    Measure.restrict_apply_self, Real.volume_Icc]
  norm_num [ENNReal.inv_mul_cancel]

/-- Concrete self-contained instance on `Set.Icc (-1 : ℝ) 1` equipped with
`symmetricUnitIntervalMeasure` ($G(y) = y$, $G_\ell(y) = y$, $W_\ell = 2^\ell$,
$\alpha = 1/2$, $q = r = 1$, $C_G = 1/8$, $\varepsilon_0 = 1$) satisfying all multilevel QoI, work,
and threshold-regularity hypotheses while refuting the unrestricted $L \in \mathbb{N}$ literal
critical-regime work bound at $L = 0$. -/
theorem symmetricUnitInterval_mlmc_zero_counterexample :
    let G : Set.Icc (-1 : ℝ) 1 → ℝ := Subtype.val
    let GApprox : ℕ → Set.Icc (-1 : ℝ) 1 → ℝ := fun _ y ↦ y.1
    let W : ℕ → ℝ := fun ℓ ↦ (2 : ℝ) ^ ℓ
    Measurable G ∧
      (∀ ℓ : ℕ, Measurable (GApprox ℓ)) ∧
      HasMultilevelApproxAndWork G GApprox W (1 / 8) (1 / 2) 1 1 ∧
      HasThresholdRegularity symmetricUnitIntervalMeasure G 1 (1 / 8) ∧
      ¬ ∃ (N : ℕ → ℕ → ℕ) (Cwk : ℝ),
          (∀ L ℓ : ℕ, 0 < N L ℓ) ∧
          ∀ L : ℕ, mlmcWork L (N L) W ≤ Cwk * mlmcPaperWorkEnvelope (1 / 2) 1 1 L := by
  dsimp only
  refine ⟨measurable_subtype_coe, fun _ ↦ measurable_subtype_coe, ?_, ?_, ?_⟩
  · rw [hasMultilevelApproxAndWork_iff, hasQoIApproxRate_iff, hasLevelWorkBound_iff]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, fun ℓ y ↦ ?_⟩,
      ⟨fun ℓ ↦ by positivity, pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2), by norm_num,
        1, zero_lt_one, fun ℓ ↦ ?_⟩⟩
    · simp only [sub_self, abs_zero]
      positivity
    · rw [one_mul]
      have hpow : ((1 / 2 : ℝ) ^ (-1 * (ℓ : ℝ))) = (2 : ℝ) ^ ℓ := by
        have h2 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        rw [h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : (-1 : ℝ) * (-1 * (ℓ : ℝ)) = (ℓ : ℝ) := by ring
        rw [hexp, Real.rpow_natCast]
      rw [hpow]
  · rw [hasThresholdRegularity_iff]
    refine ⟨zero_lt_one, by norm_num, 1, zero_lt_one, fun ε hε0 hε1 ↦ ?_⟩
    rw [one_mul, Measure.real, symmetricUnitIntervalMeasure_def, smul_apply, smul_eq_mul]
    have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [hemb.comap_apply]
    have himg : (Subtype.val '' {y : Set.Icc (-1 : ℝ) 1 | y.1 ∈ Set.Ioo (-ε) ε}) =
        Set.Ioo (-ε) ε := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · rintro ⟨hx1, hx2⟩
        exact ⟨⟨x, by linarith, by linarith⟩, ⟨hx1, hx2⟩, rfl⟩
    have hsub : Set.Ioo (-ε) ε ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [himg, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub,
      Real.volume_Ioo]
    have h2ε : ε - -ε = 2 * ε := by ring
    rw [h2ε, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num), ENNReal.toReal_ofReal hε0.le]
  · rintro ⟨N, Cwk, hN, hwk⟩
    exact not_exists_mlmc_paperWorkEnvelope_at_zero_of_eq (1 / 2) rfl
      (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 0) (hN 0 0) ⟨Cwk, hwk 0⟩

end MultilevelRates

end Papers.arxiv_2608_27275
