module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.GradientSamplerSecondMoment

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples for Truncation-Set Clipping and Gradient-Sampler Errata

Genuine-carrier counterexamples demonstrating the remaining compiled statement and proof
discrepancies in `arXiv:2602.12534v2` (`main.tex`), satisfying all standing assumptions:

1. `counterexample_inner_wStar_mean_sub_obsMean_gt`: refutes the intermediate step
   $|\langle w^\star, \hat{\mu} - \mu \rangle| \le \Lambda / \alpha$ at `main.tex` L2001--2002
   (missing $\|w^\star\|_2$).
2. `counterexample_obsFeatureMeasure_moment_bound`: refutes the direct invocations of
   `asmp:moments` under $\mathcal{D}_{\mathrm{obs}}$ rather than $\mathcal{D}$ at `main.tex`
   L4372, L4737, and L4944.
3. `counterexample_survivalProbabilityLowerBound_small_lambda`: refutes
   `lem:survivalProbabilityLowerBound` (`main.tex` L2452--2467) in the small-$\Lambda = \rho$
   regime for every universal constant.
4. `counterexample_gradientSamplerRuntime_missing_hwStar`: refutes
   `cor:gradientSamplerRuntime` (`main.tex` L2470) when the omitted hypothesis $w^\star \in
   \mathcal{P}$ is absent.
5. `counterexample_gradientSecondMomentBound_small_lambda_M`: refutes
   `lem:gradientSecondMomentBound` (`main.tex` L2505--2527) in the small-$(\Lambda, M)$ regime for
   every universal constant and polylogarithmic exponent.

## Main declarations

- `Papers.«arxiv-2602.12534».counterexample_inner_wStar_mean_sub_obsMean_gt`
- `Papers.«arxiv-2602.12534».counterexample_obsFeatureMeasure_moment_bound`
- `Papers.«arxiv-2602.12534».counterexample_survivalProbabilityLowerBound_small_lambda`
- `Papers.«arxiv-2602.12534».counterexample_gradientSamplerRuntime_missing_hwStar`
- `Papers.«arxiv-2602.12534».counterexample_gradientSecondMomentBound_small_lambda_M`

## Source correspondence

- `thm:setLearningGuarantee` proof (`main.tex` L2001--2002):
  `counterexample_inner_wStar_mean_sub_obsMean_gt`.
- `lem:survivalProbabilityLowerBound` (`main.tex` L2452--2467, L4372),
  `cor:gradientSamplerRuntime` (`main.tex` L2470), `lem:gradientSamplerBiasBound` (`main.tex`
  L4737), `lem:secondMomentBoundAux` (`main.tex` L4944), and `lem:gradientSecondMomentBound`
  (`main.tex` L2505--2527).

## Formalization notes

See the five counterexamples listed above and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc1 := EuclideanSpace ℝ (Fin 1)

section SamplingErrataHelpers

private def e0 : Euc1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0

private lemma inner_e0_sq (v : Euc1) : ⟪e0, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  have h : ‖v‖ ^ 2 = ⟪e0, v⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e0, EuclideanSpace.inner_single_left, sq_abs]
  exact h.symm

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith only [h1, Real.exp_one_lt_d9, Real.exp_nonneg (1 / 2 : ℝ)]

private lemma gaussianReal_Icc_neg_one_one_ge_one_third :
    (1 / 3 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) := by
  rw [gaussianReal_real_eq_integral_indicator 0 measurableSet_Icc]
  have hsqrt_le : Real.sqrt (2 * π) ≤ 3 := by
    refine (Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four] : 2 * π ≤ 9)).trans_eq ?_
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * π))⁻¹ :=
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le).trans_eq (one_div _)
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) exp_half_le_two
  have hpt : ∀ z : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 6 : ℝ)) z ≤
      (Set.Icc (-1 : ℝ) 1).indicator (gaussianPDFReal 0 1) z := fun z ↦ by
    by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hexp_z : (1 / 2 : ℝ) ≤ Real.exp (-(z ^ 2 / 2)) :=
        hexp_half.trans (Real.exp_le_exp.mpr <| by
          have hsq : z ^ 2 ≤ 1 := by nlinarith only [hz.1, hz.2]
          linarith only [hsq])
      calc (1 / 6 : ℝ) = (1 / 3 : ℝ) * (1 / 2 : ℝ) := by norm_num
        _ ≤ (Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
            mul_le_mul hinv_ge hexp_z (by norm_num) (by positivity)
        _ = (Real.sqrt (2 * π))⁻¹ * Real.exp (-z ^ 2 / 2) := by ring_nf
    · simp [hz]
  have hint_l : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 6 : ℝ))) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hmono := integral_mono hint_l ((integrable_gaussianPDFReal 0 1).indicator measurableSet_Icc)
    hpt
  have hvol : ∫ z : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 6 : ℝ)) z = 1 / 3 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  linarith only [hmono, hvol]

private lemma gaussianReal_real_Icc_neg_one_one_pos (μ : ℝ) :
    0 < (gaussianReal μ 1).real (Set.Icc (-1 : ℝ) 1) := by
  rw [gaussianReal_real_eq_integral_indicator μ measurableSet_Icc]
  let c : ℝ := (Real.sqrt (2 * π))⁻¹ * Real.exp (-((1 + |μ|) ^ 2 / 2))
  have hc_pos : 0 < c := by positivity
  have hint_l : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ c)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hmono := integral_mono hint_l ((integrable_gaussianPDFReal μ 1).indicator measurableSet_Icc)
    fun z ↦ by
      by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one]
        have habs_z : |z| ≤ 1 := abs_le.mpr hz
        have hdist : |z - μ| ≤ 1 + |μ| := (abs_sub z μ).trans (by linarith only [habs_z])
        have hsq : (z - μ) ^ 2 ≤ (1 + |μ|) ^ 2 := by
          rw [← sq_abs (z - μ)]
          exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hsq]))
          (by positivity)
      · simp [hz]
  have hvol : ∫ z : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ c) z = 2 * c := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    ring
  linarith only [hmono, hvol, hc_pos]

private lemma gaussianReal_Icc_neg_one_one_le_exp {μ : ℝ} (hμ : 2 ≤ |μ|) :
    (gaussianReal μ 1).real (Set.Icc (-1 : ℝ) 1) ≤ Real.exp (-((|μ| - 1) ^ 2 / 2)) := by
  rw [gaussianReal_real_eq_integral_indicator μ measurableSet_Icc]
  have hsqrt_ge : 2 ≤ Real.sqrt (2 * π) :=
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ ≤ Real.sqrt (2 * π) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
  have hinv_le : (Real.sqrt (2 * π))⁻¹ ≤ 1 / 2 :=
    (inv_anti₀ zero_lt_two hsqrt_ge).trans_eq (by norm_num)
  have hint_r : Integrable ((Set.Icc (-1 : ℝ) 1).indicator
      (fun _ ↦ (1 / 2 : ℝ) * Real.exp (-((|μ| - 1) ^ 2 / 2)))) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hmono := integral_mono ((integrable_gaussianPDFReal μ 1).indicator measurableSet_Icc)
    hint_r fun z ↦ by
      by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one]
        have habs_z : |z| ≤ 1 := abs_le.mpr hz
        have hdist : |μ| - 1 ≤ |z - μ| := by
          have := abs_sub_abs_le_abs_sub μ z
          rw [abs_sub_comm] at this; linarith only [this, habs_z]
        have hsq : (|μ| - 1) ^ 2 ≤ (z - μ) ^ 2 := by
          rw [← sq_abs (z - μ)]
          exact pow_le_pow_left₀ (by linarith only [hμ]) hdist 2
        exact mul_le_mul hinv_le (Real.exp_le_exp.mpr (by linarith only [hsq]))
          (Real.exp_nonneg _) (by positivity)
      · simp [hz]
  have hvol : ∫ z : ℝ, (Set.Icc (-1 : ℝ) 1).indicator
      (fun _ ↦ (1 / 2 : ℝ) * Real.exp (-((|μ| - 1) ^ 2 / 2))) z =
      Real.exp (-((|μ| - 1) ^ 2 / 2)) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    ring
  linarith only [hmono, hvol]

private lemma gaussianReal_Icc_shift_eq (c μ : ℝ) :
    (gaussianReal μ 1).real (Set.Icc (c - 1) (c + 1)) =
      (gaussianReal (μ - c) 1).real (Set.Icc (-1 : ℝ) 1) := by
  rw [gaussianReal_real_eq_integral_indicator μ measurableSet_Icc,
    gaussianReal_real_eq_integral_indicator (μ - c) measurableSet_Icc,
    ← integral_add_right_eq_self
      (fun z : ℝ ↦ (Set.Icc (c - 1) (c + 1)).indicator (gaussianPDFReal μ 1) z) c]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
  · have hzc : z + c ∈ Set.Icc (c - 1) (c + 1) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    dsimp only
    rw [Set.indicator_of_mem hzc, Set.indicator_of_mem hz, gaussianPDFReal_def,
      gaussianPDFReal_def]
    ring
  · have hzc : z + c ∉ Set.Icc (c - 1) (c + 1) := fun h ↦ hz ⟨by linarith [h.1], by linarith [h.2]⟩
    dsimp only
    rw [Set.indicator_of_notMem hzc, Set.indicator_of_notMem hz]

private lemma exp_neg_forty_lt : Real.exp (-40 : ℝ) < 1 / 10000 := by
  have h2 : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
    rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le 40
  rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) h2).trans_lt (by norm_num)

private lemma dirac_obsFeatureMeasure_eq (x₀ wStar : Euc1) {SStar : Set ℝ}
    (hSStar : MeasurableSet SStar) (hp : 0 < survivalProb x₀ wStar SStar) :
    obsFeatureMeasure (Measure.dirac x₀) wStar SStar = Measure.dirac x₀ := by
  have hZ_eq :
      expectedSurvivalProb (Measure.dirac x₀) wStar SStar = survivalProb x₀ wStar SStar := by
    rw [expectedSurvivalProb_def, integral_dirac]
  ext s hs
  rw [obsFeatureMeasure_def, withDensity_apply' _ s, hZ_eq, ← lintegral_indicator hs,
    lintegral_dirac' _
      (((measurable_survivalProb wStar hSStar).div_const _).ennreal_ofReal.indicator hs)]
  by_cases hx : x₀ ∈ s
  · rw [Set.indicator_of_mem hx, div_self hp.ne', ENNReal.ofReal_one,
      Measure.dirac_apply' _ hs, Set.indicator_of_mem hx, Pi.one_apply]
  · rw [Set.indicator_of_notMem hx, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]

private lemma dirac_compProd_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (x₀ : α) (κ : Kernel α β) [IsFiniteKernel κ] :
    (Measure.dirac x₀) ⊗ₘ κ = (Measure.dirac x₀).prod (κ x₀) := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs,
    lintegral_dirac' _ ((κ.measurable_coe ht).indicator hs), Measure.prod_prod,
    Measure.dirac_apply' _ hs]
  by_cases hx : x₀ ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

private lemma dirac_scaled_standing_assumptions (r : ℝ) (hr : 0 < r) :
    let x₀ : Euc1 := r • e0
    let D : Measure Euc1 := Measure.dirac x₀
    let SStar : Set ℝ := Set.Icc (-1 : ℝ) 1
    let wStar : Euc1 := 0
    IsProbabilityMeasure D ∧ MeasurableSet SStar ∧ IsUnionOfClosedIntervals 1 SStar ∧
      HasSurvivalMass D wStar SStar (1 / 3) ∧ IsSubGaussianFeature D 1 ∧
      HasFeatureMomentBounds D r r ∧ HasIdentifiableObsSecondMoment D wStar SStar r := by
  intro x₀ D SStar wStar
  have hprobD : IsProbabilityMeasure D := inferInstance
  have hSStar : MeasurableSet SStar := measurableSet_Icc
  have hUI : IsUnionOfClosedIntervals 1 SStar :=
    ⟨![(-1 : ℝ)], ![1], by ext z; simp [SStar]⟩
  have hsurv_x₀ : (1 / 3 : ℝ) ≤ survivalProb x₀ wStar SStar := by
    rw [survivalProb_def, inner_zero_left]
    exact gaussianReal_Icc_neg_one_one_ge_one_third
  have hmass : HasSurvivalMass D wStar SStar (1 / 3) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    dsimp only [D]; rw [expectedSurvivalProb_def, integral_dirac]; exact hsurv_x₀
  have hsg : IsSubGaussianFeature D 1 := by
    have hint : Integrable (id : Euc1 → Euc1) D := integrable_dirac (by simp)
    refine ⟨le_rfl, hint, fun v _ ↦ ?_⟩
    have hμ : ∫ x, x ∂D = x₀ := by dsimp only [D]; exact integral_dirac (fun x ↦ x) x₀
    refine psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two zero_lt_one (by fun_prop) ?_
    dsimp only [D]; rw [lintegral_dirac, hμ]; simp
  have hmom : HasFeatureMomentBounds D r r := by
    have hmem : ∀ (v : Euc1) (p : ℝ≥0∞), MemLp (fun x ↦ ⟪x, v⟫_ℝ) p D := fun v p ↦ by
      dsimp only [D]; exact memLp_dirac (by simp)
    refine ⟨hr.le, hr.le, fun v ↦ hmem v 2, fun v ↦ hmem v 4, fun v hv ↦ ?_⟩
    dsimp only [D]; rw [integral_dirac, integral_dirac]
    have hcs : |⟪x₀, v⟫_ℝ| ≤ r := (abs_real_inner_le_norm x₀ v).trans <| by
      rw [hv, mul_one, show x₀ = r • e0 from rfl, norm_smul, norm_e0, mul_one,
        Real.norm_of_nonneg hr.le]
    have hsq : ⟪x₀, v⟫_ℝ ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hpow4 : ⟪x₀, v⟫_ℝ ^ 4 ≤ r ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
    exact ⟨hsq, hpow4⟩
  have hobs_dirac : obsFeatureMeasure D wStar SStar = Measure.dirac x₀ :=
    dirac_obsFeatureMeasure_eq x₀ wStar hSStar (by linarith only [hsurv_x₀])
  have hcons : HasIdentifiableObsSecondMoment D wStar SStar r := by
    refine ⟨hr, fun v ↦ ?_⟩
    rw [hobs_dirac, integral_dirac, show x₀ = r • e0 from rfl, inner_smul_left, RCLike.conj_to_real,
      mul_pow, inner_e0_sq v]
  exact ⟨hprobD, hSStar, hUI, hmass, hsg, hmom, hcons⟩

private lemma variance_le_integral_sq_sub (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmem : MemLp id 2 ν) (c : ℝ) :
    variance id ν ≤ ∫ y, (c - y) ^ 2 ∂ν := by
  set m := ∫ y, y ∂ν
  have hint_id : Integrable (fun y : ℝ ↦ y) ν := hmem.integrable one_le_two
  have hint1 : Integrable (fun y : ℝ ↦ y - m) ν := hint_id.sub (integrable_const m)
  have hint2 : Integrable (fun y : ℝ ↦ (y - m) ^ 2) ν := (hmem.sub (memLp_const m)).integrable_sq
  have hint_eq : (fun y : ℝ ↦ (c - y) ^ 2) =
      fun y ↦ ((y - m) ^ 2 + (c - m) ^ 2) - 2 * (c - m) * (y - m) := by
    ext y; ring
  have hzero : ∫ y : ℝ, 2 * (c - m) * (y - m) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub hint_id (integrable_const m)]
    simp [m]
  have hvar : variance id ν = ∫ y, (y - m) ^ 2 ∂ν := by
    rw [variance_eq_integral hmem.aemeasurable]; rfl
  have hadd : Integrable (fun y : ℝ ↦ (y - m) ^ 2 + (c - m) ^ 2) ν := by
    simpa [Pi.add_def] using hint2.add (integrable_const ((c - m) ^ 2))
  have hmul : Integrable (fun y : ℝ ↦ 2 * (c - m) * (y - m)) ν := by
    simpa [Pi.smul_def, smul_eq_mul, mul_assoc] using hint1.const_mul (2 * (c - m))
  rw [hvar, hint_eq, integral_sub hadd hmul, integral_add hint2 (integrable_const _), hzero,
    sub_zero]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith only [sq_nonneg (c - m)]

end SamplingErrataHelpers

section SamplingErrataCounterexamples

/-- **Counterexample to `main.tex` L2001--2002 (`|\langle w^\star, \hat{\mu} - \mu \rangle| \le
\Lambda / \alpha`)**: when $\|w^\star\|_2 = 20$ on a symmetric $2$-point Rademacher feature
distribution with $\Lambda = M = 1$, $\rho = 1/3$, $\sigma = 2$, and $\alpha = 1/6$, we have
$\mu = 0$ and $|\langle w^\star, \hat{\mu} - \mu \rangle| > 18 > 6 = \Lambda / \alpha$. -/
theorem counterexample_inner_wStar_mean_sub_obsMean_gt :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure D)
      (wStar : EuclideanSpace ℝ (Fin 1)) (SStar : Set ℝ) (α σ Λ M ρ : ℝ),
      0 < α ∧ α < 1 ∧ 1 ≤ σ ∧ 0 ≤ Λ ∧ 0 ≤ M ∧ 0 < ρ ∧
      IsUnionOfClosedIntervals 1 SStar ∧
      HasSurvivalMass D wStar SStar α ∧ IsSubGaussianFeature D σ ∧
      HasFeatureMomentBounds D Λ M ∧ HasIdentifiableObsSecondMoment D wStar SStar ρ ∧
      Λ / α < |⟪wStar, (∫ x, x ∂obsFeatureMeasure D wStar SStar) - ∫ x, x ∂D⟫_ℝ| := by
  let wStar : Euc1 := (20 : ℝ) • e0
  let SStar : Set ℝ := Set.Icc (19 : ℝ) 21
  let D : Measure Euc1 := (1 / 2 : ℝ≥0∞) • Measure.dirac (-e0) + (1 / 2 : ℝ≥0∞) • Measure.dirac e0
  have hprobD : IsProbabilityMeasure D := ⟨by
    dsimp only [D]; rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩
  have hSStar : MeasurableSet SStar := measurableSet_Icc
  have hUI : IsUnionOfClosedIntervals 1 SStar :=
    ⟨![(19 : ℝ)], ![21], by ext z; simp [SStar]⟩
  have hp_pos : (1 / 3 : ℝ) ≤ survivalProb e0 wStar SStar := by
    rw [survivalProb_def, show ⟪wStar, e0⟫_ℝ = 20 by
        simp [wStar, inner_smul_left, norm_e0],
      show SStar = Set.Icc ((20 : ℝ) - 1) ((20 : ℝ) + 1) by norm_num [SStar],
      gaussianReal_Icc_shift_eq 20 20, sub_self]
    exact gaussianReal_Icc_neg_one_one_ge_one_third
  have hp_neg : survivalProb (-e0) wStar SStar < 1 / 10000 := by
    rw [survivalProb_def, show ⟪wStar, -e0⟫_ℝ = -20 by
        simp [wStar, inner_smul_left, inner_neg_right, norm_e0],
      show SStar = Set.Icc ((20 : ℝ) - 1) ((20 : ℝ) + 1) by norm_num [SStar],
      gaussianReal_Icc_shift_eq 20 (-20)]
    have hle := gaussianReal_Icc_neg_one_one_le_exp (μ := -20 - 20) (by norm_num)
    have h40 : Real.exp (-((|-20 - 20| - 1) ^ 2 / 2)) ≤ Real.exp (-40 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith only [hle, h40, exp_neg_forty_lt]
  have hint_D_vec : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (g : Euc1 → E), Integrable g D ∧ ∫ x, g x ∂D = (1 / 2 : ℝ) • g (-e0) + (1 / 2 : ℝ) • g e0 :=
    fun g ↦ by
      have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e0)) :=
        (integrable_dirac (by simp)).smul_measure (by norm_num)
      have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac e0) :=
        (integrable_dirac (by simp)).smul_measure (by norm_num)
      refine ⟨h1.add_measure h2, ?_⟩
      dsimp only [D]
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
        integral_dirac]
      simp [ENNReal.toReal_ofNat]
  have hint_D : ∀ g : Euc1 → ℝ, ∫ x, g x ∂D = (1 / 2 : ℝ) * g (-e0) + (1 / 2 : ℝ) * g e0 :=
    fun g ↦ by simpa [smul_eq_mul] using (hint_D_vec g).2
  have hmass : HasSurvivalMass D wStar SStar (1 / 6) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [expectedSurvivalProb_def, hint_D]
    linarith only [hp_pos, survivalProb_nonneg (-e0) wStar SStar]
  have hZ := hmass.expectedSurvivalProb_pos
  have hZ_le := expectedSurvivalProb_le_one D wStar hSStar
  have hμ0 : ∫ x, x ∂D = 0 := by rw [(hint_D_vec (fun x ↦ x)).2]; simp
  have hsg : IsSubGaussianFeature D 2 := by
    refine ⟨by norm_num, (hint_D_vec id).1, fun v hv ↦ ?_⟩
    refine psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two (by norm_num) (by fun_prop) ?_
    have hpt : ∀ x ∈ ({-e0, e0} : Set Euc1),
        ENNReal.ofReal (Real.exp ((|⟪x - ∫ y, y ∂D, v⟫_ℝ| / 2) ^ (2 : ℝ))) ≤ 2 := fun x hx ↦ by
      rw [hμ0, sub_zero]
      have hx1 : ‖x‖ = 1 := by rcases hx with rfl | rfl <;> [rw [norm_neg]; skip] <;> exact norm_e0
      have hcs : |⟪x, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm x v).trans (by rw [hx1, hv, mul_one])
      have hdiv : (|⟪x, v⟫_ℝ| / 2) ^ (2 : ℝ) ≤ 1 / 2 := by
        rw [Real.rpow_two, div_pow, sq_abs]
        have : ⟪x, v⟫_ℝ ^ 2 ≤ 1 := (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) hcs 2 |>.trans_eq (by norm_num))
        linarith only [this]
      exact (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr hdiv).trans exp_half_le_two)).trans_eq
        (by norm_num)
    dsimp only [D]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop), smul_eq_mul, smul_eq_mul]
    calc (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((|⟪-e0 - ∫ y, y ∂D, v⟫_ℝ| / 2) ^ (2 : ℝ))) +
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((|⟪e0 - ∫ y, y ∂D, v⟫_ℝ| / 2) ^ (2 : ℝ)))
        ≤ (1 / 2 : ℝ≥0∞) * 2 + (1 / 2 : ℝ≥0∞) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hpt (-e0) (Or.inl rfl)) zero_le)
            (mul_le_mul_of_nonneg_left (hpt e0 (Or.inr rfl)) zero_le)
      _ = 2 := by rw [← add_mul, one_div, ENNReal.inv_two_add_inv_two, one_mul]
  have hmom : HasFeatureMomentBounds D 1 1 := by
    have hmem : ∀ (v : Euc1) (p : ℝ≥0∞), MemLp (fun x ↦ ⟪x, v⟫_ℝ) p D := fun v p ↦ by
      refine MemLp.of_bound (by fun_prop) (1 * ‖v‖) ?_
      rw [ae_iff]; simp only [not_le]
      have hm_bad : MeasurableSet {x : Euc1 | 1 * ‖v‖ < ‖⟪x, v⟫_ℝ‖} :=
        measurableSet_lt measurable_const (by fun_prop)
      have hnot : ∀ x ∈ ({-e0, e0} : Set Euc1), ¬ (1 * ‖v‖ < ‖⟪x, v⟫_ℝ‖) := fun x hx ↦ by
        rw [not_lt, Real.norm_eq_abs, one_mul]
        have hx1 : ‖x‖ = 1 := by
          rcases hx with rfl | rfl <;> [rw [norm_neg]; skip] <;> exact norm_e0
        exact (abs_real_inner_le_norm x v).trans (by rw [hx1, one_mul])
      dsimp only [D]; simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm_bad]
      rw [Set.indicator_of_notMem (show (-e0) ∉ {x : Euc1 | 1 * ‖v‖ < ‖⟪x, v⟫_ℝ‖} from
          hnot (-e0) (Or.inl rfl)),
        Set.indicator_of_notMem (show e0 ∉ {x : Euc1 | 1 * ‖v‖ < ‖⟪x, v⟫_ℝ‖} from
          hnot e0 (Or.inr rfl))]
      simp
    refine ⟨zero_le_one, zero_le_one, fun v ↦ hmem v 2, fun v ↦ hmem v 4, fun v hv ↦ ?_⟩
    rw [hint_D, hint_D]
    have hev : ⟪e0, v⟫_ℝ ^ 2 ≤ 1 := by rw [inner_e0_sq v, hv, one_pow]
    have hneg : ⟪-e0, v⟫_ℝ ^ 2 ≤ 1 := by rw [inner_neg_left, neg_sq]; exact hev
    have hev4 : ⟪e0, v⟫_ℝ ^ 4 ≤ 1 := by nlinarith only [hev, sq_nonneg ⟪e0, v⟫_ℝ]
    have hneg4 : ⟪-e0, v⟫_ℝ ^ 4 ≤ 1 := by nlinarith only [hneg, sq_nonneg ⟪-e0, v⟫_ℝ]
    exact ⟨by nlinarith only [hev, hneg], by nlinarith only [hev4, hneg4]⟩
  have hcons : HasIdentifiableObsSecondMoment D wStar SStar (1 / 3) := by
    refine ⟨by norm_num, fun v ↦ ?_⟩
    rw [integral_obsFeatureMeasure_real D wStar hSStar, hint_D, inner_e0_sq v]
    have hnn : 0 ≤ survivalProb (-e0) wStar SStar * ⟪-e0, v⟫_ℝ ^ 2 :=
      mul_nonneg (survivalProb_nonneg _ _ _) (sq_nonneg _)
    calc (1 / 3 : ℝ) ^ 2 * ‖v‖ ^ 2
        ≤ (1 / 2 : ℝ) * ((1 / 3 : ℝ) * ‖v‖ ^ 2) := by linarith only [sq_nonneg ‖v‖]
      _ ≤ (1 / 2 : ℝ) * (survivalProb e0 wStar SStar * ‖v‖ ^ 2) := by
          nlinarith only [hp_pos, sq_nonneg ‖v‖]
      _ ≤ ((1 / 2 : ℝ) * (survivalProb (-e0) wStar SStar * ⟪-e0, v⟫_ℝ ^ 2) +
            (1 / 2 : ℝ) * (survivalProb e0 wStar SStar * ‖v‖ ^ 2)) /
            expectedSurvivalProb D wStar SStar := (le_div_iff₀ hZ).mpr (by
          have : 0 ≤ (1 / 2 : ℝ) * (survivalProb e0 wStar SStar * ‖v‖ ^ 2) :=
            mul_nonneg (by norm_num) (mul_nonneg (survivalProb_nonneg _ _ _) (sq_nonneg _))
          nlinarith only [hnn, hZ_le, this])
  have hZ_eq : expectedSurvivalProb D wStar SStar =
      (1 / 2 : ℝ) * survivalProb (-e0) wStar SStar + (1 / 2 : ℝ) * survivalProb e0 wStar SStar := by
    rw [expectedSurvivalProb_def, hint_D]
  have hobs_inner : ⟪wStar, ∫ x, x ∂obsFeatureMeasure D wStar SStar⟫_ℝ =
      (20 : ℝ) * ((1 / 2 : ℝ) * survivalProb e0 wStar SStar -
        (1 / 2 : ℝ) * survivalProb (-e0) wStar SStar) / expectedSurvivalProb D wStar SStar := by
    have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hZ
    have hint_id : Integrable (id : Euc1 → Euc1) (obsFeatureMeasure D wStar SStar) :=
      integrable_obsFeatureMeasure hSStar (hint_D_vec id).1
    have hcomm := (innerSL ℝ wStar).integral_comp_comm hint_id
    dsimp only [Function.comp_def, innerSL_apply_apply, id_eq] at hcomm
    rw [← hcomm, integral_obsFeatureMeasure_real D wStar hSStar, hint_D]
    have h1 : ⟪wStar, e0⟫_ℝ = 20 := by
      simp [wStar, inner_smul_left, norm_e0]
    have h2 : ⟪wStar, -e0⟫_ℝ = -20 := by
      simp [wStar, inner_smul_left, inner_neg_right, norm_e0]
    rw [h1, h2]; ring
  have hgap : (18 : ℝ) < ⟪wStar, ∫ x, x ∂obsFeatureMeasure D wStar SStar⟫_ℝ := by
    rw [hobs_inner, lt_div_iff₀ hZ, hZ_eq]
    nlinarith only [hp_pos, hp_neg, survivalProb_nonneg (-e0) wStar SStar]
  refine ⟨D, hprobD, wStar, SStar, 1 / 6, 2, 1, 1, 1 / 3, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hUI, hmass, hsg, hmom, hcons, ?_⟩
  rw [hμ0, sub_zero]
  exact (by norm_num : (1 : ℝ) / (1 / 6) < 18).trans_le (hgap.le.trans (le_abs_self _))

/-- **Counterexample to `main.tex` L4372, L4737, and L4944**: a $2$-point distribution in $d = 1$
satisfying all standing assumptions with $\Lambda = 1$, $M = 3$, $\sigma = 20$, $\alpha = 1/1000$,
$\rho = 1$ for which:
1. $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[\|x\|_2^2] > 1 = \Lambda^2 d$ (`main.tex` L4737);
2. $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[p_S(x)^2 \langle u, x \rangle^2] > 1 = \Lambda^2
   \|u\|_2^2$ (`main.tex` L4372);
3. $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[\langle u, x \rangle^2 \|x\|_2^2] > 81 = M^4 d
   \|u\|_2^2$ (`main.tex` L4944). -/
theorem counterexample_obsFeatureMeasure_moment_bound :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure D)
      (wStar u : EuclideanSpace ℝ (Fin 1)) (SStar : Set ℝ) (α σ Λ M ρ : ℝ),
      0 < α ∧ α < 1 ∧ 1 ≤ σ ∧ 0 ≤ Λ ∧ 0 ≤ M ∧ 0 < ρ ∧ ‖u‖ = 1 ∧
      IsUnionOfClosedIntervals 1 SStar ∧
      HasSurvivalMass D wStar SStar α ∧ IsSubGaussianFeature D σ ∧
      HasFeatureMomentBounds D Λ M ∧ HasIdentifiableObsSecondMoment D wStar SStar ρ ∧
      Λ ^ 2 * (1 : ℝ) < ∫ x, ‖x‖ ^ 2 ∂(obsFeatureMeasure D wStar SStar) ∧
      Λ ^ 2 * ‖u‖ ^ 2 <
        ∫ x, survivalProb x wStar SStar ^ 2 * ⟪u, x⟫_ℝ ^ 2 ∂(obsFeatureMeasure D wStar SStar) ∧
      M ^ 4 * (1 : ℝ) * ‖u‖ ^ 2 <
        ∫ x, ⟪u, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 ∂(obsFeatureMeasure D wStar SStar) := by
  let x₁ : Euc1 := (10 : ℝ) • e0
  let wStar : Euc1 := e0
  let SStar : Set ℝ := Set.Icc (9 : ℝ) 11
  let D : Measure Euc1 :=
    ENNReal.ofReal (199 / 200 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 200 : ℝ) • Measure.dirac x₁
  have hprobD : IsProbabilityMeasure D := ⟨by
    dsimp only [D]
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hSStar : MeasurableSet SStar := measurableSet_Icc
  have hUI : IsUnionOfClosedIntervals 1 SStar :=
    ⟨![(9 : ℝ)], ![11], by ext z; simp [SStar]⟩
  have hp_x₁ : (1 / 3 : ℝ) ≤ survivalProb x₁ wStar SStar := by
    rw [survivalProb_def, show ⟪wStar, x₁⟫_ℝ = 10 by
        simp [wStar, x₁, inner_smul_right, norm_e0],
      show SStar = Set.Icc ((10 : ℝ) - 1) ((10 : ℝ) + 1) by norm_num [SStar],
      gaussianReal_Icc_shift_eq 10 10, sub_self]
    exact gaussianReal_Icc_neg_one_one_ge_one_third
  have hp_0 : survivalProb 0 wStar SStar < 1 / 10000 := by
    rw [survivalProb_def, inner_zero_right,
      show SStar = Set.Icc ((10 : ℝ) - 1) ((10 : ℝ) + 1) by norm_num [SStar],
      gaussianReal_Icc_shift_eq 10 0]
    have hle := gaussianReal_Icc_neg_one_one_le_exp (μ := 0 - 10) (by norm_num)
    have h40 : Real.exp (-((|0 - 10| - 1) ^ 2 / 2)) ≤ Real.exp (-40 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith only [hle, h40, exp_neg_forty_lt]
  have hint_D_vec : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (g : Euc1 → E),
      Integrable g D ∧ ∫ x, g x ∂D = (199 / 200 : ℝ) • g 0 + (1 / 200 : ℝ) • g x₁ := fun g ↦ by
    have h1 : Integrable g (ENNReal.ofReal (199 / 200 : ℝ) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable g (ENNReal.ofReal (1 / 200 : ℝ) • Measure.dirac x₁) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨h1.add_measure h2, ?_⟩
    dsimp only [D]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have hint_D : ∀ g : Euc1 → ℝ,
      ∫ x, g x ∂D = (199 / 200 : ℝ) * g 0 + (1 / 200 : ℝ) * g x₁ := fun g ↦ by
    simpa [smul_eq_mul] using (hint_D_vec g).2
  have hmass : HasSurvivalMass D wStar SStar (1 / 1000) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [expectedSurvivalProb_def, hint_D]
    linarith only [hp_x₁, survivalProb_nonneg 0 wStar SStar]
  have hZ := hmass.expectedSurvivalProb_pos
  have hZ_eq : expectedSurvivalProb D wStar SStar =
      (199 / 200 : ℝ) * survivalProb 0 wStar SStar + (1 / 200 : ℝ) * survivalProb x₁ wStar SStar :=
    by rw [expectedSurvivalProb_def, hint_D]
  have hx₁_norm : ‖x₁‖ = 10 := by
    dsimp only [x₁]; rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hμ_val : ∫ x, x ∂D = (1 / 20 : ℝ) • e0 := by
    rw [(hint_D_vec (fun x ↦ x)).2]; simp [x₁, smul_smul]; norm_num
  have hsg : IsSubGaussianFeature D 20 := by
    refine ⟨by norm_num, (hint_D_vec id).1, fun v hv ↦ ?_⟩
    refine psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two (by norm_num) (by fun_prop) ?_
    have hpt : ∀ x : Euc1, ‖x - ∫ y, y ∂D‖ ≤ 10 →
        ENNReal.ofReal (Real.exp ((|⟪x - ∫ y, y ∂D, v⟫_ℝ| / 20) ^ (2 : ℝ))) ≤ 2 := fun x hx ↦ by
      have hcs : |⟪x - ∫ y, y ∂D, v⟫_ℝ| ≤ 10 :=
        (abs_real_inner_le_norm _ v).trans (by simpa [hv] using hx)
      have hdiv : (|⟪x - ∫ y, y ∂D, v⟫_ℝ| / 20) ^ (2 : ℝ) ≤ 1 / 2 := by
        rw [Real.rpow_two, div_pow, sq_abs]
        have : ⟪x - ∫ y, y ∂D, v⟫_ℝ ^ 2 ≤ 100 := (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) hcs 2 |>.trans_eq (by norm_num))
        linarith only [this]
      exact (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr hdiv).trans exp_half_le_two)).trans_eq
        (by norm_num)
    have h0_bd : ‖(0 : Euc1) - ∫ y, y ∂D‖ ≤ 10 := by
      rw [hμ_val, zero_sub, norm_neg, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]; norm_num
    have hx₁_bd : ‖x₁ - ∫ y, y ∂D‖ ≤ 10 := by
      rw [hμ_val, show x₁ = (10 : ℝ) • e0 from rfl, ← sub_smul, norm_smul, norm_e0, mul_one,
        Real.norm_eq_abs]; norm_num
    dsimp only [D]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop), smul_eq_mul, smul_eq_mul]
    calc ENNReal.ofReal (199 / 200 : ℝ) *
            ENNReal.ofReal (Real.exp ((|⟪(0 : Euc1) - ∫ y, y ∂D, v⟫_ℝ| / 20) ^ (2 : ℝ))) +
          ENNReal.ofReal (1 / 200 : ℝ) *
            ENNReal.ofReal (Real.exp ((|⟪x₁ - ∫ y, y ∂D, v⟫_ℝ| / 20) ^ (2 : ℝ)))
        ≤ ENNReal.ofReal (199 / 200 : ℝ) * 2 + ENNReal.ofReal (1 / 200 : ℝ) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hpt 0 h0_bd) zero_le)
            (mul_le_mul_of_nonneg_left (hpt x₁ hx₁_bd) zero_le)
      _ = 2 := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hmom : HasFeatureMomentBounds D 1 3 := by
    have hmem : ∀ (v : Euc1) (p : ℝ≥0∞), MemLp (fun x ↦ ⟪x, v⟫_ℝ) p D := fun v p ↦ by
      refine MemLp.of_bound (by fun_prop) (10 * ‖v‖) ?_
      rw [ae_iff]; simp only [not_le]
      have hm_bad : MeasurableSet {x : Euc1 | 10 * ‖v‖ < ‖⟪x, v⟫_ℝ‖} :=
        measurableSet_lt measurable_const (by fun_prop)
      have hnot : ∀ x ∈ ({0, x₁} : Set Euc1), ¬ (10 * ‖v‖ < ‖⟪x, v⟫_ℝ‖) := fun x hx ↦ by
        rw [not_lt, Real.norm_eq_abs]
        rcases hx with rfl | rfl
        · simp
        · exact (abs_real_inner_le_norm x₁ v).trans (by rw [hx₁_norm])
      dsimp only [D]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm_bad]
      rw [Set.indicator_of_notMem (show (0 : Euc1) ∉ {x : Euc1 | 10 * ‖v‖ < ‖⟪x, v⟫_ℝ‖} from
          hnot 0 (Or.inl rfl)),
        Set.indicator_of_notMem (show x₁ ∉ {x : Euc1 | 10 * ‖v‖ < ‖⟪x, v⟫_ℝ‖} from
          hnot x₁ (Or.inr rfl))]
      simp
    refine ⟨by norm_num, by norm_num, fun v ↦ hmem v 2, fun v ↦ hmem v 4, fun v hv ↦ ?_⟩
    rw [hint_D, hint_D]
    have h1 : ⟪x₁, v⟫_ℝ ^ 2 ≤ 100 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm x₁ v).trans (by rw [hx₁_norm, hv, mul_one])) 2).trans_eq
        (by norm_num)
    have h4 : ⟪x₁, v⟫_ℝ ^ 4 ≤ 10000 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans_eq (by norm_num)
    simp only [inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    exact ⟨by nlinarith only [h1], by nlinarith only [h4]⟩
  have hcons : HasIdentifiableObsSecondMoment D wStar SStar 1 := by
    refine ⟨zero_lt_one, fun v ↦ ?_⟩
    rw [integral_obsFeatureMeasure_real D wStar hSStar, hint_D]
    have hx₁_sq : ⟪x₁, v⟫_ℝ ^ 2 = 100 * ‖v‖ ^ 2 := by
      dsimp only [x₁]; rw [inner_smul_left, RCLike.conj_to_real, mul_pow, inner_e0_sq v]; norm_num
    rw [inner_zero_left, zero_pow two_ne_zero, mul_zero, mul_zero, zero_add, hx₁_sq,
      le_div_iff₀ hZ, hZ_eq]
    have h0_nn : 0 ≤ survivalProb 0 wStar SStar := survivalProb_nonneg 0 wStar SStar
    nlinarith only [hp_0, hp_x₁, h0_nn, sq_nonneg ‖v‖]
  have hZ_upper : expectedSurvivalProb D wStar SStar ≤
      (1 / 10000 : ℝ) + (1 / 200 : ℝ) * survivalProb x₁ wStar SStar := by
    rw [hZ_eq]; linarith only [hp_0, survivalProb_nonneg 0 wStar SStar]
  have hobs1 : (1 : ℝ) ^ 2 * 1 < ∫ x, ‖x‖ ^ 2 ∂(obsFeatureMeasure D wStar SStar) := by
    rw [integral_obsFeatureMeasure_real D wStar hSStar, hint_D, norm_zero, zero_pow two_ne_zero,
      mul_zero, mul_zero, zero_add, hx₁_norm, lt_div_iff₀ hZ]
    nlinarith only [hZ_upper, hp_x₁]
  have hobs2 : (1 : ℝ) ^ 2 * ‖e0‖ ^ 2 <
      ∫ x, survivalProb x wStar SStar ^ 2 * ⟪e0, x⟫_ℝ ^ 2 ∂(obsFeatureMeasure D wStar SStar) := by
    rw [norm_e0, one_pow, mul_one, integral_obsFeatureMeasure_real D wStar hSStar, hint_D,
      inner_zero_right, zero_pow two_ne_zero, mul_zero, mul_zero, mul_zero, zero_add,
      show ⟪e0, x₁⟫_ℝ = 10 by simp [x₁, inner_smul_right, norm_e0], lt_div_iff₀ hZ]
    have hsq_p : (1 / 9 : ℝ) * survivalProb x₁ wStar SStar ≤ survivalProb x₁ wStar SStar ^ 3 := by
      have hp_pos : 0 ≤ survivalProb x₁ wStar SStar := survivalProb_nonneg _ _ _
      have h1 : (1 / 9 : ℝ) ≤ survivalProb x₁ wStar SStar ^ 2 := by nlinarith only [hp_x₁]
      nlinarith only [h1, hp_pos]
    nlinarith only [hZ_upper, hsq_p, hp_x₁]
  have hobs3 : (3 : ℝ) ^ 4 * 1 * ‖e0‖ ^ 2 <
      ∫ x, ⟪e0, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 ∂(obsFeatureMeasure D wStar SStar) := by
    rw [norm_e0, one_pow, mul_one, mul_one, integral_obsFeatureMeasure_real D wStar hSStar, hint_D,
      norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero, mul_zero, zero_add, hx₁_norm,
      show ⟪e0, x₁⟫_ℝ = 10 by simp [x₁, inner_smul_right, norm_e0], lt_div_iff₀ hZ]
    nlinarith only [hZ_upper, hp_x₁]
  exact ⟨D, hprobD, wStar, e0, SStar, 1 / 1000, 20, 1, 3, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, norm_e0, hUI, hmass, hsg, hmom, hcons, hobs1, hobs2,
    hobs3⟩

/-- **Counterexample to `lem:survivalProbabilityLowerBound` (`main.tex` L2452--2467) in the
small-$\Lambda = \rho$ regime**: for every universal constant $C > 0$, there is a $1$-dimensional
Dirac model with $\Lambda = M = \rho = r \ll 1$, $\sigma = 1$, $\alpha = 1/3$, $\varepsilon =
1/100$, $\eta = 1/2$, $w^\star = 0 \in \mathcal{P}$, and $w \in \mathcal{P}$ such that the
paper's survival lower bound fails with $\mathcal{D}_{\mathrm{obs}}$-probability $1 > 1 - \eta$. -/
theorem counterexample_survivalProbabilityLowerBound_small_lambda (C : ℝ) (hC : 0 < C) :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure D)
      (wStar wHat w : EuclideanSpace ℝ (Fin 1)) (SStar S : Set ℝ) (α Λ M ρ σ ε η : ℝ),
      0 < α ∧ α < 1 ∧ 1 ≤ σ ∧ 0 ≤ Λ ∧ 0 ≤ M ∧ 0 < ρ ∧ 0 < ε ∧ ε < α ∧ 0 < η ∧ η < 1 ∧
      MeasurableSet S ∧ MeasurableSet SStar ∧
      HasSurvivalMass D wStar SStar α ∧ IsSubGaussianFeature D σ ∧
      HasFeatureMomentBounds D Λ M ∧ HasIdentifiableObsSecondMoment D wStar SStar ρ ∧
      responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε ∧
      wStar ∈ projectionBall wHat Λ ρ α ∧ w ∈ projectionBall wHat Λ ρ α ∧
      (obsFeatureMeasure D wStar SStar).real {x |
        Real.exp (-C * (1 + ‖wStar‖ ^ 2) *
          (Λ ^ 12 * σ ^ 2 / (ρ ^ 8 * α ^ 6 * (α - ε) ^ 2)) * (1 + Real.log (1 / η))) ≤
          survivalProb x w S} < 1 - η := by
  let Kconst : ℝ := (1 + Real.log 2) / ((1 / 3 : ℝ) ^ 6 * (1 / 3 - 1 / 100 : ℝ) ^ 2)
  have hKconst : 0 < Kconst := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    dsimp only [Kconst]; positivity
  let r : ℝ := min (1 / 2) (1 / (4 * C * Kconst + 1))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hr_lt : C * Kconst * r < 1 / 2 := by
    have h1 : r ≤ 1 / (4 * C * Kconst + 1) := min_le_right _ _
    have h2 : r * (4 * C * Kconst + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hr]
  obtain ⟨hprobD, hSStar, _, hmass, hsg, hmom, hcons⟩ := dirac_scaled_standing_assumptions r hr
  let x₀ : Euc1 := r • e0; let D : Measure Euc1 := Measure.dirac x₀
  let SStar : Set ℝ := Set.Icc (-1 : ℝ) 1
  let wStar : Euc1 := 0
  let wHat : Euc1 := (6 * r / (r ^ 2 * (1 / 3 : ℝ))) • e0
  let w : Euc1 := (12 * r / (r ^ 2 * (1 / 3 : ℝ))) • e0
  have hrad_pos : 0 ≤ 6 * r / (r ^ 2 * (1 / 3 : ℝ)) := by positivity
  have hwStar_mem : wStar ∈ projectionBall wHat r r (1 / 3) := by
    rw [mem_projectionBall_iff, dist_eq_norm, zero_sub, norm_neg]
    dsimp only [wHat]; rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg hrad_pos]
  have hw_mem : w ∈ projectionBall wHat r r (1 / 3) := by
    rw [mem_projectionBall_iff, dist_eq_norm]
    have hsub : w - wHat = (6 * r / (r ^ 2 * (1 / 3 : ℝ))) • e0 := by
      dsimp only [w, wHat]; rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg hrad_pos]
  have hinner_w : ⟪w, x₀⟫_ℝ = 36 := by
    dsimp only [w, x₀]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      norm_e0, one_pow, mul_one]
    field_simp [hr.ne']; norm_num
  have hp_lt : survivalProb x₀ w SStar < 1 / 2 := by
    rw [survivalProb_def, hinner_w]
    have h1 := gaussianReal_Icc_neg_one_one_le_exp (μ := 36) (by norm_num)
    have h40 : Real.exp (-((|36| - 1 : ℝ) ^ 2 / 2)) ≤ Real.exp (-40 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith only [h1, h40, exp_neg_forty_lt]
  have hexp_ge : 1 / 2 ≤ Real.exp (-C * (1 + ‖wStar‖ ^ 2) *
      (r ^ 12 * 1 ^ 2 / (r ^ 8 * (1 / 3 : ℝ) ^ 6 * (1 / 3 - 1 / 100 : ℝ) ^ 2)) *
      (1 + Real.log (1 / (1 / 2)))) := by
    have hr4 : r ^ 4 ≤ r := by
      calc r ^ 4 = r * r ^ 3 := by ring
        _ ≤ r * 1 ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr_le1 3) hr.le
        _ = r := by ring
    have heq : -C * (1 + ‖(0 : Euc1)‖ ^ 2) *
        (r ^ 12 * 1 ^ 2 / (r ^ 8 * (1 / 3 : ℝ) ^ 6 * (1 / 3 - 1 / 100 : ℝ) ^ 2)) *
        (1 + Real.log (1 / (1 / 2))) = -(C * Kconst * r ^ 4) := by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        mul_one, one_pow, one_div_one_div, Kconst]
      field_simp [hr.ne']
    rw [heq]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) exp_half_le_two
    have hexp_arg : -Real.log 2 ≤ -(C * Kconst * r ^ 4) := by
      have hCKr4 : C * Kconst * r ^ 4 ≤ C * Kconst * r :=
        mul_le_mul_of_nonneg_left hr4 (by positivity)
      linarith only [hr_lt, hCKr4, hlog2]
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      _ ≤ Real.exp (-(C * Kconst * r ^ 4)) := Real.exp_le_exp.mpr hexp_arg
  have hobs_dirac : obsFeatureMeasure D wStar SStar = Measure.dirac x₀ :=
    dirac_obsFeatureMeasure_eq x₀ wStar hSStar (by
      rw [survivalProb_def, inner_zero_left]
      exact (by norm_num : (0 : ℝ) < 1 / 3).trans_le gaussianReal_Icc_neg_one_one_ge_one_third)
  have hnot_mem : x₀ ∉ {x : Euc1 | Real.exp (-C * (1 + ‖wStar‖ ^ 2) *
      (r ^ 12 * 1 ^ 2 / (r ^ 8 * (1 / 3 : ℝ) ^ 6 * (1 / 3 - 1 / 100 : ℝ) ^ 2)) *
      (1 + Real.log (1 / (1 / 2)))) ≤ survivalProb x w SStar} := fun h ↦ by
    change _ ≤ survivalProb x₀ w SStar at h
    linarith only [hp_lt, hexp_ge, h]
  have hmarg : responseMarginalMass D wStar wStar SStar (symmDiff SStar SStar) ≤ 1 / 100 := by
    have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
    simp only [responseMarginalMass_def, symmDiff_self, bot_eq_empty, survivalProb_empty,
      integral_zero]; norm_num
  refine ⟨D, hprobD, wStar, wHat, w, SStar, SStar, 1 / 3, r, r, r, 1, 1 / 100, 1 / 2,
    by norm_num, by norm_num, le_rfl, hr.le, hr.le, hr, by norm_num, by norm_num, by norm_num,
    by norm_num, hSStar, hSStar, hmass, hsg, hmom, hcons, hmarg, hwStar_mem, hw_mem, ?_⟩
  rw [hobs_dirac]
  have hsub_compl : {x : Euc1 | Real.exp (-C * (1 + ‖wStar‖ ^ 2) *
      (r ^ 12 * 1 ^ 2 / (r ^ 8 * (1 / 3 : ℝ) ^ 6 * (1 / 3 - 1 / 100 : ℝ) ^ 2)) *
      (1 + Real.log (1 / (1 / 2)))) ≤ survivalProb x w SStar} ⊆ ({x₀} : Set Euc1)ᶜ :=
    fun _ hx hmem ↦ hnot_mem (hmem ▸ hx)
  have hzero : (Measure.dirac x₀).real ({x₀} : Set Euc1)ᶜ = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x₀).compl,
      Set.indicator_of_notMem (by simp), ENNReal.toReal_zero]
  exact ((measureReal_mono hsub_compl (measure_ne_top _ _)).trans_eq hzero).trans_lt (by norm_num)

/-- **Counterexample to `cor:gradientSamplerRuntime` (`main.tex` L2470) when $w^\star \in
\mathcal{P}$ is omitted**: fixing $d = 1$, $w^\star = 0$, $\Lambda = M = \rho = \sigma = 1$,
$\alpha = 1/3$, $k = 1$, $\varepsilon = \zeta = 1/10$, and $\eta = 1/2$, for every bound $B \in
\mathbb{R}$ there exists $w = \hat{w} \in \mathcal{P}$ satisfying all stated hypotheses of
`cor:gradientSamplerRuntime` (without $w^\star \in \mathcal{P}$) such that the DGT19 step count
exceeds $B$ with $\mathcal{D}_{\mathrm{obs}}$-probability $1 > 1 - \eta$. -/
theorem counterexample_gradientSamplerRuntime_missing_hwStar (B : ℝ) :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure D)
      (wStar wHat w : EuclideanSpace ℝ (Fin 1)) (SStar : Set ℝ) (l r : Fin 1 → ℝ)
      (α Λ M ρ σ ε ζ η : ℝ),
      α = 1 / 3 ∧ Λ = 1 ∧ M = 1 ∧ ρ = 1 ∧ σ = 1 ∧ ε = 1 / 10 ∧ ζ = 1 / 10 ∧ η = 1 / 2 ∧
      wStar = 0 ∧ MeasurableSet SStar ∧ IsUnionOfClosedIntervals 1 SStar ∧
      HasSurvivalMass D wStar SStar α ∧ IsSubGaussianFeature D σ ∧
      HasFeatureMomentBounds D Λ M ∧ HasIdentifiableObsSecondMoment D wStar SStar ρ ∧
      responseMarginalMass D wStar wStar SStar
        (symmDiff SStar (⋃ i : Fin 1, Set.Icc (l i) (r i))) ≤ ε ∧
      w ∈ projectionBall wHat Λ ρ α ∧
      (obsFeatureMeasure D wStar SStar).real {x |
        0 < survivalProb x w (⋃ i : Fin 1, Set.Icc (l i) (r i)) ∧
        (dgtSamplerSteps 1 (survivalProb x w (⋃ i : Fin 1, Set.Icc (l i) (r i))) ζ : ℝ) ≤ B} <
        1 - η := by
  obtain ⟨hprobD, hSStar, hUI, hmass, hsg, hmom, hcons⟩ :=
    dirac_scaled_standing_assumptions 1 one_pos
  let x₀ : Euc1 := (1 : ℝ) • e0
  let D : Measure Euc1 := Measure.dirac x₀
  let SStar : Set ℝ := Set.Icc (-1 : ℝ) 1
  let l : Fin 1 → ℝ := ![(-1 : ℝ)]
  let r : Fin 1 → ℝ := ![(1 : ℝ)]
  let L : ℝ := max 2 (|B| + 2)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLB : |B| + 2 ≤ L := le_max_right _ _
  let wHat : Euc1 := L • e0
  let w : Euc1 := L • e0
  have hS_eq : (⋃ i : Fin 1, Set.Icc (l i) (r i)) = SStar := by ext z; simp [l, r, SStar]
  have hw_mem : w ∈ projectionBall wHat 1 1 (1 / 3) := by
    rw [mem_projectionBall_iff, dist_self]; norm_num
  have ha_pos : 0 < survivalProb x₀ w SStar := by
    rw [survivalProb_def]
    exact gaussianReal_real_Icc_neg_one_one_pos ⟪w, x₀⟫_ℝ
  have hinner_w : ⟪w, x₀⟫_ℝ = L := by
    dsimp only [w, x₀]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      norm_e0, one_pow, mul_one, mul_one]
  have ha_le : survivalProb x₀ w SStar ≤ Real.exp (-((L - 1) ^ 2 / 2)) := by
    rw [survivalProb_def, hinner_w]
    have h := gaussianReal_Icc_neg_one_one_le_exp (μ := L) (hμ := hL2.trans (le_abs_self L))
    rwa [abs_of_nonneg (by linarith only [hL2])] at h
  have hlog_ge : (L - 1) ^ 2 / 2 ≤ Real.log (1 / survivalProb x₀ w SStar) := by
    rw [← Real.log_exp ((L - 1) ^ 2 / 2)]
    have hinv : Real.exp ((L - 1) ^ 2 / 2) ≤ 1 / survivalProb x₀ w SStar := by
      rw [one_div, ← inv_inv (Real.exp ((L - 1) ^ 2 / 2)), ← Real.exp_neg]
      exact inv_anti₀ ha_pos ha_le
    exact Real.log_le_log (Real.exp_pos _) hinv
  have hsteps_gt : B < (dgtSamplerSteps 1 (survivalProb x₀ w SStar) (1 / 10) : ℝ) := by
    set a := survivalProb x₀ w SStar
    have hlog_pos : 0 ≤ Real.log (8 / (a * min (1 / 10 : ℝ) (1 / 2))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr <| by
        have ha1 : a ≤ 1 := survivalProb_le_one x₀ w SStar
        nlinarith only [ha1, show min (1 / 10 : ℝ) (1 / 2) = 1 / 10 by norm_num])
    have hR₀_sq : dgtWindowRadius a (1 / 10) ^ 2 =
        4 * Real.log (8 / (a * min (1 / 10 : ℝ) (1 / 2))) := by
      rw [dgtWindowRadius_def, mul_pow, Real.sq_sqrt hlog_pos]; norm_num
    have hR₀_nn : 0 ≤ dgtWindowRadius a (1 / 10) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    have hsub_ge : 2 * dgtWindowRadius a (1 / 10) ^ 2 ≤ (dgtSubdivisions a (1 / 10) : ℝ) := by
      rw [dgtSubdivisions_def, Nat.cast_add, Nat.cast_one]
      have hceil := Nat.le_ceil (2 * dgtWindowRadius a (1 / 10) * (dgtWindowRadius a (1 / 10) + 1))
      nlinarith only [hceil, hR₀_nn]
    have hsteps_ge_sub : (dgtSubdivisions a (1 / 10) : ℝ) ≤ (dgtSamplerSteps 1 a (1 / 10) : ℝ) := by
      rw [dgtSamplerSteps_def]; push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) (dgtTrialCount 1 (1 / 10))]
    have hlog8 : Real.log (1 / a) ≤ Real.log (8 / (a * min (1 / 10 : ℝ) (1 / 2))) :=
      Real.log_le_log (one_div_pos.mpr ha_pos) <| by
        rw [show min (1 / 10 : ℝ) (1 / 2) = (1 / 10 : ℝ) by norm_num]
        exact (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 8 / (1 / 10 : ℝ)) ha_pos.le
          |>.trans_eq (by ring))
    have h4L : B < 4 * (L - 1) ^ 2 := by
      have h1 : B ≤ |B| := le_abs_self B
      have h2 : |B| + 1 ≤ L - 1 := by linarith only [hLB]
      have h3 : (1 : ℝ) ≤ L - 1 := by linarith only [hL2]
      nlinarith only [h1, h2, h3]
    linarith only [h4L, hlog_ge, hlog8, hR₀_sq, hsub_ge, hsteps_ge_sub]
  have hobs_dirac : obsFeatureMeasure D 0 SStar = Measure.dirac x₀ :=
    dirac_obsFeatureMeasure_eq x₀ 0 hSStar (by
      rw [survivalProb_def, inner_zero_left]
      exact (by norm_num : (0 : ℝ) < 1 / 3).trans_le gaussianReal_Icc_neg_one_one_ge_one_third)
  have hnot_mem : x₀ ∉ {x : Euc1 |
      0 < survivalProb x w (⋃ i : Fin 1, Set.Icc (l i) (r i)) ∧
      (dgtSamplerSteps 1 (survivalProb x w (⋃ i : Fin 1, Set.Icc (l i) (r i))) (1 / 10) : ℝ) ≤ B} :=
    fun ⟨_, hle⟩ ↦ by rw [hS_eq] at hle; linarith only [hsteps_gt, hle]
  have hmarg : responseMarginalMass D 0 0 SStar
      (symmDiff SStar (⋃ i : Fin 1, Set.Icc (l i) (r i))) ≤ 1 / 10 := by
    have _ := isProbabilityMeasure_obsFeatureMeasure D 0 hSStar hmass.expectedSurvivalProb_pos
    rw [hS_eq]
    simp only [responseMarginalMass_def, symmDiff_self, bot_eq_empty, survivalProb_empty,
      integral_zero]
    norm_num
  have hsub_compl : {x : Euc1 |
      0 < survivalProb x w (⋃ i : Fin 1, Set.Icc (l i) (r i)) ∧
      (dgtSamplerSteps 1 (survivalProb x w (⋃ i : Fin 1, Set.Icc (l i) (r i))) (1 / 10) : ℝ) ≤ B} ⊆
      ({x₀} : Set Euc1)ᶜ := fun _ hx hmem ↦ hnot_mem (hmem ▸ hx)
  have hzero : (Measure.dirac x₀).real ({x₀} : Set Euc1)ᶜ = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x₀).compl,
      Set.indicator_of_notMem (by simp), ENNReal.toReal_zero]
  refine ⟨D, hprobD, 0, wHat, w, SStar, l, r, 1 / 3, 1, 1, 1, 1, 1 / 10, 1 / 10, 1 / 2, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSStar, hUI, hmass, hsg, hmom, hcons, hmarg, hw_mem, ?_⟩
  rw [hobs_dirac]
  exact ((measureReal_mono hsub_compl (measure_ne_top _ _)).trans_eq hzero).trans_lt (by norm_num)

/-- **Counterexample to `lem:gradientSecondMomentBound` (`main.tex` L2505--2527) in the
small-$(\Lambda, M)$ regime**: for every universal constant $C > 0$ and every polylogarithmic
exponent $p \in \mathbb{N}$, there is a $1$-dimensional Dirac model with $\Lambda = M = \rho = r \ll
1$, $\sigma = 1$, $\alpha = 1/3$, $\varepsilon = 1/100$, $\zeta = 1/20$, $w^\star = \hat{w} = w =
0 \in \mathcal{P}$, and $S = S^\star = [-1, 1]$ satisfying all hypotheses of
`lem:gradientSecondMomentBound`, yet $\mathbb{E}[\|g(w)\|_2^2 \mid w] \ge r^2 / 108$ while the
paper's bound is $O(r^4 \log^p(1/r)) < r^2 / 108$. -/
theorem counterexample_gradientSecondMomentBound_small_lambda_M (C : ℝ) (hC : 0 < C) (p : ℕ) :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure D)
      (wStar wHat w : EuclideanSpace ℝ (Fin 1)) (SStar : Set ℝ) (l r : Fin 1 → ℝ)
      (α Λ M ρ σ ε ζ R_S C_R : ℝ),
      0 < α ∧ α < 1 ∧ 1 ≤ σ ∧ 0 < Λ ∧ 0 < M ∧ 0 < ρ ∧ 0 < ε ∧ ε < α ^ 2 / 4 ∧
      0 < ζ ∧ ζ < Real.sqrt ε ∧ MeasurableSet SStar ∧ IsUnionOfClosedIntervals 1 SStar ∧
      HasSurvivalMass D wStar SStar α ∧ HasFeatureMomentBounds D Λ M ∧
      HasIdentifiableObsSecondMoment D wStar SStar ρ ∧ IsSubGaussianFeature D σ ∧
      responseMarginalMass D wStar wStar SStar
        (symmDiff SStar (⋃ i : Fin 1, Set.Icc (l i) (r i))) ≤ ε ∧
      (⋃ i : Fin 1, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S ∧ 0 ≤ C_R ∧
      R_S ≤ C_R * (8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + ‖wStar‖) *
        (‖∫ x, x ∂D‖ + σ + Λ / α) * Real.sqrt (1 + Real.log (1 / ε))) ∧
      wStar ∈ projectionBall wHat Λ ρ α ∧ w ∈ projectionBall wHat Λ ρ α ∧
      C * (1 + ‖wStar‖ ^ 2) * (‖∫ x, x ∂D‖ ^ 4 + σ ^ 4) * (M ^ 4 * Λ ^ 4 * 1 / (ρ ^ 4 * α ^ 2)) *
        (1 + |Real.log (1 / ρ)|) ^ p <
        ∫ ξ, ‖gradientSamplerVec l r ζ w ξ‖ ^ 2 ∂(gradientSamplerSeedMeasure D wStar SStar) := by
  let m : ℕ := p + 3
  let t : ℝ := max 2 (2000 * C * (2 * (m : ℝ)) ^ p + 2)
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith only [ht2]
  have ht_big : 2000 * C * (2 * (m : ℝ)) ^ p + 2 ≤ t := le_max_right _ _
  let r_p : ℝ := (t ^ m)⁻¹
  have hrp_pos : 0 < r_p := inv_pos.mpr (pow_pos ht_pos m)
  have hrp_le1 : r_p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [ht2]))
  obtain ⟨hprobD, hSStar, hUI, hmass, hsg, hmom, hcons⟩ :=
    dirac_scaled_standing_assumptions r_p hrp_pos
  let x₀ : Euc1 := r_p • e0
  let D : Measure Euc1 := Measure.dirac x₀
  let SStar : Set ℝ := Set.Icc (-1 : ℝ) 1
  let l : Fin 1 → ℝ := ![(-1 : ℝ)]
  let r : Fin 1 → ℝ := ![(1 : ℝ)]
  have hS_eq : (⋃ i : Fin 1, Set.Icc (l i) (r i)) = SStar := by ext z; simp [l, r, SStar]
  have hobs_dirac : obsFeatureMeasure D 0 SStar = Measure.dirac x₀ :=
    dirac_obsFeatureMeasure_eq x₀ 0 hSStar (by
      rw [survivalProb_def, inner_zero_left]
      exact (by norm_num : (0 : ℝ) < 1 / 3).trans_le gaussianReal_Icc_neg_one_one_ge_one_third)
  let ν : Measure ℝ := truncatedNormalMeasure 0 1 SStar
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_truncatedNormalMeasure_of_pos 0
      ((by norm_num : (0 : ℝ) < 1 / 3).trans_le gaussianReal_Icc_neg_one_one_ge_one_third)
  have htrunc_eq : truncatedModelMeasure D 0 SStar = (Measure.dirac x₀).prod ν := by
    have hsp_pos : 0 < survivalProb x₀ 0 SStar := by
      rw [survivalProb_def, inner_zero_left]
      exact (by norm_num : (0 : ℝ) < 1 / 3).trans_le gaussianReal_Icc_neg_one_one_ge_one_third
    rw [truncatedModelMeasure_def, hobs_dirac, dirac_compProd_eq]
    congr 1
    rw [truncatedNormalKernel_apply, inner_zero_left]
    simp only [hsp_pos, ↓reduceIte]
    rfl
  have hseed_eq : gradientSamplerSeedMeasure D 0 SStar =
      ((Measure.dirac x₀).prod ν).prod ((Measure.dirac x₀).prod unifIooMeasure) := by
    rw [gradientSamplerSeedMeasure_def, htrunc_eq, hobs_dirac]
  have hmem2 : MemLp (gradientSamplerVec l r (1 / 20) (0 : Euc1)) 2
      (gradientSamplerSeedMeasure D 0 SStar) :=
    memLp_two_gradientSamplerVec hSStar hmass hmom hsg l r (1 / 20) 0
  have hint_sq : Integrable (fun ξ : GradientSamplerSeed 1 ↦
      ‖gradientSamplerVec l r (1 / 20) 0 ξ‖ ^ 2) (gradientSamplerSeedMeasure D 0 SStar) :=
    hmem2.norm.integrable_sq
  let c : Set.Ioo (0 : ℝ) 1 → ℝ := fun u ↦
    (dgtTruncatedGaussianMeasure l r 0 (1 / 20)).quantile (u : ℝ)
  have hae_x1 : ∀ᵐ ξ ∂(gradientSamplerSeedMeasure D 0 SStar), ξ.1.1 = x₀ := by
    rw [ae_iff, hseed_eq]
    have heq : {ξ : GradientSamplerSeed 1 | ¬ ξ.1.1 = x₀} =
        (({x₀}ᶜ : Set Euc1) ×ˢ (Set.univ : Set ℝ)) ×ˢ
          (Set.univ : Set (Euc1 × Set.Ioo (0 : ℝ) 1)) := by
      ext ξ; simp
    rw [heq, Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply' _
      (measurableSet_singleton x₀).compl, Set.indicator_of_notMem (by simp)]
    simp
  have hae_x2 : ∀ᵐ ξ ∂(gradientSamplerSeedMeasure D 0 SStar), ξ.2.1 = x₀ := by
    rw [ae_iff, hseed_eq]
    have heq : {ξ : GradientSamplerSeed 1 | ¬ ξ.2.1 = x₀} =
        (Set.univ : Set (Euc1 × ℝ)) ×ˢ
          ((({x₀}ᶜ : Set Euc1) ×ˢ (Set.univ : Set (Set.Ioo (0 : ℝ) 1)))) := by
      ext ξ; simp
    rw [heq, Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply' _
      (measurableSet_singleton x₀).compl, Set.indicator_of_notMem (by simp)]
    simp
  let H : ℝ × Set.Ioo (0 : ℝ) 1 → ℝ := fun q ↦ r_p ^ 2 * (c q.2 - q.1) ^ 2
  have hae_eq : (fun ξ : GradientSamplerSeed 1 ↦ ‖gradientSamplerVec l r (1 / 20) 0 ξ‖ ^ 2) =ᵐ[
      gradientSamplerSeedMeasure D 0 SStar] fun ξ ↦ H (ξ.1.2, ξ.2.2) := by
    filter_upwards [hae_x1, hae_x2] with ξ h1 h2
    rw [gradientSamplerVec_apply, h1, h2, inner_zero_left, ← sub_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hx₀_sq : ‖x₀‖ ^ 2 = r_p ^ 2 := by
      dsimp only [x₀]; rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg hrp_pos.le]
    rw [hx₀_sq, mul_comm]
  have hm_c : Measurable c :=
    (Measure.measurable_quantile (dgtTruncatedGaussianMeasure l r 0 (1 / 20))).comp
      measurable_subtype_coe
  have hm_H : AEStronglyMeasurable H (ν.prod unifIooMeasure) :=
    (measurable_const.mul
      (((hm_c.comp measurable_snd).sub measurable_fst).pow_const 2)).aestronglyMeasurable
  have hmp_snd : MeasurePreserving (Prod.map (Prod.snd : Euc1 × ℝ → ℝ)
      (Prod.snd : Euc1 × Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1))
      (gradientSamplerSeedMeasure D 0 SStar) (ν.prod unifIooMeasure) := by
    rw [hseed_eq]; exact measurePreserving_snd.prod measurePreserving_snd
  have hint_Hπ : Integrable (fun ξ : GradientSamplerSeed 1 ↦ H (ξ.1.2, ξ.2.2))
      (gradientSamplerSeedMeasure D 0 SStar) := hint_sq.congr hae_eq
  have hint_H : Integrable H (ν.prod unifIooMeasure) :=
    (hmp_snd.integrable_comp hm_H).mp (hint_Hπ : Integrable (H ∘ Prod.map Prod.snd Prod.snd) _)
  have hmem_ν : MemLp id 2 ν := memLp_id_truncatedNormalMeasure 0 1 SStar 2
  have hvar_lb : (1 / 108 : ℝ) ≤ variance id ν := by
    have h1 := variance_id_truncatedNormalMeasure_ge 0 hSStar
    have h2 : (1 / 9 : ℝ) ≤ ((gaussianReal 0 1).real SStar) ^ 2 := by
      nlinarith only [gaussianReal_Icc_neg_one_one_ge_one_third]
    linarith only [h1, h2]
  have hint_lb : r_p ^ 2 / 108 ≤
      ∫ ξ, ‖gradientSamplerVec l r (1 / 20) 0 ξ‖ ^ 2 ∂(gradientSamplerSeedMeasure D 0 SStar) := by
    rw [integral_congr_ae hae_eq,
      show (fun ξ : GradientSamplerSeed 1 ↦ H (ξ.1.2, ξ.2.2)) =
        fun ξ ↦ H (Prod.map Prod.snd Prod.snd ξ) from rfl,
      ← integral_map hmp_snd.measurable.aemeasurable (by rw [hmp_snd.map_eq]; exact hm_H),
      hmp_snd.map_eq, integral_prod_symm H hint_H]
    have hint_u : Integrable (fun u : Set.Ioo (0 : ℝ) 1 ↦ ∫ y : ℝ, H (y, u) ∂ν)
        unifIooMeasure := Integrable.integral_prod_right hint_H
    have hvar_lb' : (108⁻¹ : ℝ) ≤ variance id ν := by linarith only [hvar_lb]
    have hpt_u : ∀ u : Set.Ioo (0 : ℝ) 1, r_p ^ 2 / 108 ≤ ∫ y : ℝ, H (y, u) ∂ν := fun u ↦ by
      dsimp only [H]; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (hvar_lb'.trans (variance_le_integral_sq_sub ν hmem_ν (c u))) (sq_nonneg r_p)
    calc r_p ^ 2 / 108 = ∫ _ : Set.Ioo (0 : ℝ) 1, r_p ^ 2 / 108 ∂unifIooMeasure := by simp
      _ ≤ ∫ u : Set.Ioo (0 : ℝ) 1, ∫ y : ℝ, H (y, u) ∂ν ∂unifIooMeasure :=
          integral_mono (integrable_const _) hint_u hpt_u
  have hμ_norm : ‖∫ x, x ∂D‖ = r_p := by
    dsimp only [D]; rw [integral_dirac (fun x ↦ x)]; dsimp only [x₀]
    rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg hrp_pos.le]
  have hlog_bd : (1 + |Real.log (1 / r_p)|) ^ p ≤ (2 * (m : ℝ)) ^ p * t ^ p := by
    have hinv_eq : 1 / r_p = t ^ m := by dsimp only [r_p]; rw [one_div, inv_inv]
    have h1_le : 1 ≤ t ^ m := one_le_pow₀ (by linarith only [ht2])
    have hlog_nn : 0 ≤ Real.log (t ^ m) := Real.log_nonneg h1_le
    have hlog_le : Real.log (t ^ m) ≤ (m : ℝ) * t := by
      rw [Real.log_pow]
      have hlt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
      exact mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg m)
    have h1_mt : 1 + (m : ℝ) * t ≤ 2 * (m : ℝ) * t := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by dsimp only [m]; exact_mod_cast (by omega : 1 ≤ p + 3)
      nlinarith only [hm1, ht2]
    rw [hinv_eq, abs_of_nonneg hlog_nn]
    exact (pow_le_pow_left₀ (by positivity) (by linarith only [hlog_le, h1_mt]) p).trans_eq
      (mul_pow _ t p)
  have hr2_pos : 0 < r_p ^ 2 := pow_pos hrp_pos 2
  have hlhs_lt : C * (1 + ‖(0 : Euc1)‖ ^ 2) * (‖∫ x, x ∂D‖ ^ 4 + 1 ^ 4) *
      (r_p ^ 4 * r_p ^ 4 * 1 / (r_p ^ 4 * (1 / 3 : ℝ) ^ 2)) * (1 + |Real.log (1 / r_p)|) ^ p <
      r_p ^ 2 / 108 := by
    have h12 : ‖∫ x, x ∂D‖ ^ 4 + (1 : ℝ) ^ 4 ≤ 2 := by
      rw [hμ_norm]; have : r_p ^ 4 ≤ 1 := pow_le_one₀ hrp_pos.le hrp_le1; linarith only [this]
    have hfrac : r_p ^ 4 * r_p ^ 4 * 1 / (r_p ^ 4 * (1 / 3 : ℝ) ^ 2) = 9 * r_p ^ 4 := by
      field_simp [hrp_pos.ne']; ring
    have hLHS_le : C * (1 + ‖(0 : Euc1)‖ ^ 2) * (‖∫ x, x ∂D‖ ^ 4 + 1 ^ 4) *
        (r_p ^ 4 * r_p ^ 4 * 1 / (r_p ^ 4 * (1 / 3 : ℝ) ^ 2)) * (1 + |Real.log (1 / r_p)|) ^ p ≤
        18 * C * r_p ^ 4 * ((2 * (m : ℝ)) ^ p * t ^ p) := by
      rw [norm_zero, zero_pow two_ne_zero, add_zero, mul_one, hfrac]
      calc C * (‖∫ x, x ∂D‖ ^ 4 + 1 ^ 4) * (9 * r_p ^ 4) * (1 + |Real.log (1 / r_p)|) ^ p
          ≤ C * 2 * (9 * r_p ^ 4) * ((2 * (m : ℝ)) ^ p * t ^ p) := by gcongr
        _ = 18 * C * r_p ^ 4 * ((2 * (m : ℝ)) ^ p * t ^ p) := by ring
    have ht_pow_le : r_p ^ 2 * t ^ p ≤ 1 / t := by
      have hr2_eq : r_p ^ 2 = (t ^ (2 * m))⁻¹ := by
        dsimp only [r_p]; rw [inv_pow, ← pow_mul, mul_comm m 2]
      have hpow_ge : t ^ (p + 1) ≤ t ^ (2 * m) :=
        pow_le_pow_right₀ (by linarith only [ht2]) (by dsimp only [m]; omega)
      rw [hr2_eq, inv_mul_eq_div, div_le_div_iff₀ (pow_pos ht_pos (2 * m)) ht_pos, one_mul,
        ← pow_succ]
      exact hpow_ge
    have hr4_mul : 18 * C * r_p ^ 4 * ((2 * (m : ℝ)) ^ p * t ^ p) ≤
        r_p ^ 2 * (18 * C * (2 * (m : ℝ)) ^ p / t) := by
      calc 18 * C * r_p ^ 4 * ((2 * (m : ℝ)) ^ p * t ^ p)
          = r_p ^ 2 * (18 * C * (2 * (m : ℝ)) ^ p * (r_p ^ 2 * t ^ p)) := by ring
        _ ≤ r_p ^ 2 * (18 * C * (2 * (m : ℝ)) ^ p * (1 / t)) := by gcongr
        _ = r_p ^ 2 * (18 * C * (2 * (m : ℝ)) ^ p / t) := by ring
    have hsmall : 18 * C * (2 * (m : ℝ)) ^ p / t < 1 / 108 := by
      rw [div_lt_div_iff₀ ht_pos (by norm_num), one_mul]
      nlinarith only [ht_big, hC, pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)) p]
    exact hLHS_le.trans_lt (hr4_mul.trans_lt ((mul_lt_mul_of_pos_left hsmall hr2_pos).trans_eq
      (show r_p ^ 2 * (1 / 108 : ℝ) = r_p ^ 2 / 108 by ring)))
  have hmarg : responseMarginalMass D 0 0 SStar
      (symmDiff SStar (⋃ i : Fin 1, Set.Icc (l i) (r i))) ≤ 1 / 100 := by
    have _ := isProbabilityMeasure_obsFeatureMeasure D 0 hSStar hmass.expectedSurvivalProb_pos
    rw [hS_eq]
    simp only [responseMarginalMass_def, symmDiff_self, bot_eq_empty, survivalProb_empty,
      integral_zero]
    norm_num
  have hR_S_le : (1 : ℝ) ≤ 1 * (8 * Real.sqrt (1 + Real.log (1 / (1 / 3 : ℝ))) *
      (1 + ‖(0 : Euc1)‖) * (‖∫ x, x ∂D‖ + 1 + r_p / (1 / 3)) *
      Real.sqrt (1 + Real.log (1 / (1 / 100 : ℝ)))) := by
    have hlog3 : 0 ≤ Real.log (1 / (1 / 3 : ℝ)) := Real.log_nonneg (by norm_num)
    have hlog100 : 0 ≤ Real.log (1 / (1 / 100 : ℝ)) := Real.log_nonneg (by norm_num)
    have hs1 : 1 ≤ Real.sqrt (1 + Real.log (1 / (1 / 3 : ℝ))) := Real.one_le_sqrt.mpr (by linarith)
    have hs2 : 1 ≤ Real.sqrt (1 + Real.log (1 / (1 / 100 : ℝ))) :=
      Real.one_le_sqrt.mpr (by linarith)
    have hmid : 1 ≤ ‖∫ x, x ∂D‖ + 1 + r_p / (1 / 3) := by
      linarith [norm_nonneg (∫ x, x ∂D), hrp_pos]
    rw [norm_zero, add_zero, one_mul]
    have h12 : 1 ≤ Real.sqrt (1 + Real.log (1 / (1 / 3 : ℝ))) *
        Real.sqrt (1 + Real.log (1 / (1 / 100 : ℝ))) := by nlinarith only [hs1, hs2]
    have h123 : 1 ≤ (‖∫ x, x ∂D‖ + 1 + r_p / (1 / 3)) *
        (Real.sqrt (1 + Real.log (1 / (1 / 3 : ℝ))) *
          Real.sqrt (1 + Real.log (1 / (1 / 100 : ℝ)))) := by nlinarith only [hmid, h12]
    nlinarith only [h123]
  have hw_mem : (0 : Euc1) ∈ projectionBall (0 : Euc1) r_p r_p (1 / 3) := by
    rw [mem_projectionBall_iff, dist_self]; positivity
  refine ⟨D, hprobD, 0, 0, 0, SStar, l, r, 1 / 3, r_p, r_p, r_p, 1, 1 / 100, 1 / 20, 1, 1,
    by norm_num, by norm_num, le_rfl, hrp_pos, hrp_pos, hrp_pos, by norm_num, by norm_num,
    by norm_num, ?_, hSStar, hUI, hmass, hmom, hcons, hsg, hmarg, ?_, zero_le_one, hR_S_le,
    hw_mem, hw_mem, hlhs_lt.trans_le hint_lb⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hS_eq]

end SamplingErrataCounterexamples

end Papers.arxiv_2602_12534

end
