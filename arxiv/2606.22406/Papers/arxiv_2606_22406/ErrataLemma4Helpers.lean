module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_22406.Model

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2606_22406.Landscape
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Finite-Sample Gaussian Moment, Chebyshev, and Markov Helpers

Reusable finite-sample standard Gaussian moment, Chebyshev concentration, Markov tail, and
`L^2` Cauchy–Schwarz truncation lemmas supporting the finite-`R` counterexample to Lemma 4
in `Papers/arxiv_2606_22406/ErrataLemma4FiniteR.lean`.

## Main declarations

* `Papers.arxiv_2606_22406.integrable_pow_mul_exp_gaussianReal`,
  `Papers.arxiv_2606_22406.memLp_two_pow_mul_exp_gaussianReal`,
  `Papers.arxiv_2606_22406.integral_sq_mul_exp_two_gaussianReal`,
  `Papers.arxiv_2606_22406.integrable_sub_pow_six_of_hasLaw`: standard Gaussian polynomial
  and exponentially tilted moment integrability and exact second tilted moment `5 e²`.
* `Papers.arxiv_2606_22406.probReal_chebyshev_sum_sub_gt_le`,
  `Papers.arxiv_2606_22406.probReal_chebyshev_erase_gt_le`,
  `Papers.arxiv_2606_22406.probReal_inv_mul_abs_gt_le`: finite-sample Chebyshev and Markov
  deviation bounds for independent standard normal variables.
* `Papers.arxiv_2606_22406.exists_uniform_gaussian_moment_bound`,
  `Papers.arxiv_2606_22406.setIntegral_le_one_fifth_of_measureReal_mul_sq_le`: uniform
  Gaussian moment bound and small-event `L^2` set-integral bound.
* `Papers.arxiv_2606_22406.oneDim_vec_eq_inner_smul`,
  `Papers.arxiv_2606_22406.hasLaw_neg_inner_oneDim`: one-dimensional Euclidean projection and
  negated Gaussian inner-product law helpers.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Supporting probabilistic infrastructure for the Lemma 4 counterexample
    (`Papers/arxiv_2606_22406/ErrataLemma4FiniteR.lean`).

## Formalization Notes

None in this helper module; see `Papers/arxiv_2606_22406/ErrataLemma4FiniteR.lean` and
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Gaussian Moment and Integrability Helpers -/

section GaussianMoments

/-- Exponentially tilted polynomial moments `x ↦ x ^ n * exp (t * x)` are integrable under
`gaussianReal 0 1`. -/
lemma integrable_pow_mul_exp_gaussianReal (n : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (t * x)) (gaussianReal 0 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ n * Real.exp (t * x)) (gaussianReal 0 1) :=
    ((measurable_id.pow_const n).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ ↦
      (n.factorial : ℝ) * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)))
      (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal (t + 1)).add
      (integrable_exp_mul_gaussianReal (t - 1))).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow : |x| ^ n ≤ (n.factorial : ℝ) * (Real.exp x + Real.exp (-x)) := by
    have h1 : |x| ^ n ≤ (n.factorial : ℝ) * Real.exp |x| := by
      have hmul := mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n) hfac.le
      rwa [mul_div_cancel₀ _ hfac.ne'] at hmul
    have hexp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hfac.le)
  calc |x| ^ n * Real.exp (t * x)
      ≤ ((n.factorial : ℝ) * (Real.exp x + Real.exp (-x))) * Real.exp (t * x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = (n.factorial : ℝ) * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) := by
        have e1 : Real.exp x * Real.exp (t * x) = Real.exp ((t + 1) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-x) * Real.exp (t * x) = Real.exp ((t - 1) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ((n.factorial : ℝ) * (Real.exp x + Real.exp (-x))) * Real.exp (t * x)
            = (n.factorial : ℝ) *
                (Real.exp x * Real.exp (t * x) + Real.exp (-x) * Real.exp (t * x)) := by ring
          _ = (n.factorial : ℝ) * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) := by
              rw [e1, e2]

/-- Exponentially tilted polynomial functions `x ↦ x ^ n * exp (t * x)` lie in `L^2` of
`gaussianReal 0 1`. -/
lemma memLp_two_pow_mul_exp_gaussianReal (n : ℕ) (t : ℝ) :
    MemLp (fun x : ℝ ↦ x ^ n * Real.exp (t * x)) 2 (gaussianReal 0 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ n * Real.exp (t * x)) (gaussianReal 0 1) :=
    ((measurable_id.pow_const n).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun x : ℝ ↦ (x ^ n * Real.exp (t * x)) ^ 2) =
      fun x : ℝ ↦ x ^ (2 * n) * Real.exp ((2 * t) * x) := by
    ext x; rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, sq, ← Real.exp_add]; congr 2; ring
  rw [hsq]
  exact integrable_pow_mul_exp_gaussianReal (2 * n) (2 * t)

/-- Exact second tilted Gaussian moment `∫ x^2 exp(2x) dγ(x) = 5 e^2`. -/
lemma integral_sq_mul_exp_two_gaussianReal :
    ∫ x : ℝ, x ^ 2 * Real.exp (2 * x) ∂(gaussianReal 0 1) = 5 * Real.exp 2 := by
  have hd := hasDerivAt_integral_pow_mul_exp_real
    (X := fun x : ℝ ↦ x) (μ := gaussianReal 0 1) (t := 2) (by simp) 1
  have hfn : (fun t : ℝ ↦
      ∫ x : ℝ, (fun ω : ℝ ↦ ω ^ 1 * Real.exp (t * ω)) x ∂(gaussianReal 0 1)) =
      fun t : ℝ ↦ t * Real.exp (t ^ 2 / 2) := by
    ext t
    simpa only [pow_one] using TauCeti.Probability.gaussian_x_exp_integral t
  rw [hfn] at hd
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (t ^ 2 / 2)) (5 * Real.exp 2) 2 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) 2 2 := by
      simpa using ((hasDerivAt_pow 2 (2 : ℝ)).div_const (2 : ℝ))
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) (Real.exp 2 * 2) 2 := by
      simpa [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using hinner.exp
    have hmul := (hasDerivAt_id (2 : ℝ)).fun_mul hexp
    have hval : (1 : ℝ) * Real.exp (2 ^ 2 / 2) + id (2 : ℝ) * (Real.exp 2 * 2) =
        5 * Real.exp 2 := by simp only [id_eq]; norm_num; ring
    exact hval ▸ hmul
  simpa using hd.unique hd2

/-- Sixth-moment integrability of `c - Z` when `Z` has standard normal law `gaussianReal 0 1`. -/
lemma integrable_sub_pow_six_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (c : ℝ) :
    Integrable (fun ω ↦ (c - Z ω) ^ 6) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmem : MemLp (fun ω ↦ c - Z ω) 6 P :=
    (memLp_const c).sub (hZ.memLp (memLp_id_gaussianReal' 6 (by simp)))
  refine (hmem.integrable_norm_pow (by norm_num)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]

end GaussianMoments

/-! ### 2. Chebyshev, Markov, and Small-Event L² Helpers -/

section ConcentrationHelpers

/-- Variance of a finite sum of pairwise independent `L^2` random variables equals the sum of
variances. -/
lemma variance_finset_sum_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⟂ᵢ[P] f j) :
    variance (fun ω ↦ ∑ i ∈ s, f i ω) P = ∑ i ∈ s, variance (f i) P := by
  classical
  rw [variance_fun_sum' hf]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hf i hi).aestronglyMeasurable.aemeasurable
  · intro j hj hij; exact (hind i hi j hj hij.symm).covariance_eq_zero (hf i hi) (hf j hj)
  · intro hi'; exact absurd hi hi'

/-- Finite-sample Chebyshev tail bound for a scaled sum of transformations of independent
standard normal coordinates (allowing a measurable modification `Z_m`). -/
lemma probReal_chebyshev_sum_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    {Z : Ω → Fin L → ℝ} (hZ_law : ∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P)
    (hZ_indep : iIndepFun (fun i ω ↦ Z ω i) P)
    {Z_m : Fin L → Ω → ℝ} (hZm_ae : ∀ i, (fun ω ↦ Z ω i) =ᵐ[P] Z_m i)
    (s : Finset (Fin L)) (c : ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_mem : MemLp φ 2 (gaussianReal 0 1)) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |c * ∑ j ∈ s, φ (Z_m j ω) -
        c * (s.card : ℝ) * (∫ x, φ x ∂(gaussianReal 0 1))|} ≤
      (c ^ 2 * (s.card : ℝ) * variance φ (gaussianReal 0 1)) / ε ^ 2 := by
  let S : Ω → ℝ := fun ω ↦ c * ∑ j ∈ s, φ (Z ω j)
  let S_m : Ω → ℝ := fun ω ↦ c * ∑ j ∈ s, φ (Z_m j ω)
  have hY_mem : ∀ j : Fin L, MemLp (fun ω ↦ φ (Z ω j)) 2 P := fun j ↦
    (memLp_map_measure_iff (by rw [(hZ_law j).map_eq]; exact hφ_meas.aestronglyMeasurable)
      (hZ_law j).aemeasurable).mp (by rw [(hZ_law j).map_eq]; exact hφ_mem)
  have hY_int : ∀ j : Fin L, Integrable (fun ω ↦ φ (Z ω j)) P :=
    fun j ↦ (hZ_law j).integrable_comp (hφ_mem.integrable one_le_two)
  have hY_mean : ∀ j : Fin L, (∫ ω, φ (Z ω j) ∂P) = ∫ x, φ x ∂(gaussianReal 0 1) :=
    fun j ↦ (hZ_law j).integral_comp hφ_meas.aestronglyMeasurable
  have hY_var : ∀ j : Fin L,
      variance (fun ω ↦ φ (Z ω j)) P = variance φ (gaussianReal 0 1) := fun j ↦ by
    rw [← (hZ_law j).map_eq, variance_map hφ_meas.aemeasurable (hZ_law j).aemeasurable]; rfl
  have hS_mean : P[S] = c * (s.card : ℝ) * ∫ x, φ x ∂(gaussianReal 0 1) := by
    dsimp [S]
    rw [integral_const_mul, integral_finsetSum s fun j _ ↦ hY_int j]
    simp_rw [hY_mean, Finset.sum_const, nsmul_eq_mul]; ring
  have hS_mem : MemLp S 2 P := (memLp_finsetSum s fun j _ ↦ hY_mem j).const_mul c
  have hS_var : variance S P = c ^ 2 * (s.card : ℝ) * variance φ (gaussianReal 0 1) := by
    dsimp [S]
    rw [variance_const_mul, variance_finset_sum_of_indep s (fun j _ ↦ hY_mem j)
      (fun j₁ _ j₂ _ hj ↦ (hZ_indep.indepFun hj).comp hφ_meas hφ_meas)]
    simp_rw [hY_var, Finset.sum_const, nsmul_eq_mul]; ring
  have hS_ae : S_m =ᵐ[P] S := by
    filter_upwards [ae_all_iff.mpr hZm_ae] with ω hω
    dsimp [S_m, S]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]
  have hP_eq : P {ω | ε ≤ |S_m ω - c * (s.card : ℝ) * ∫ x, φ x ∂(gaussianReal 0 1)|} =
      P {ω | ε ≤ |S ω - P[S]|} := by
    rw [hS_mean]
    refine measure_congr ?_
    filter_upwards [hS_ae] with ω hω
    simp only [hω]
  rw [Measure.real, hP_eq, ← hS_var]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    (meas_ge_le_variance_div_sq hS_mem hε)

/-- Specialized Chebyshev concentration bound on the `(L - 1)`-element complement
`Finset.univ.erase i₀`. -/
lemma probReal_chebyshev_erase_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} (hL : 2 ≤ L) (i₀ : Fin L)
    {Z : Ω → Fin L → ℝ} (hZ_law : ∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P)
    (hZ_indep : iIndepFun (fun i ω ↦ Z ω i) P)
    {Z_m : Fin L → Ω → ℝ} (hZm_ae : ∀ i, (fun ω ↦ Z ω i) =ᵐ[P] Z_m i)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_mem : MemLp φ 2 (gaussianReal 0 1))
    {μ M δ : ℝ} (hμ : (∫ x, φ x ∂(gaussianReal 0 1)) = μ)
    (hM : variance φ (gaussianReal 0 1) ≤ M) (hδ : 0 < δ) :
    P.real {ω | δ < |((L - 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i₀, φ (Z_m j ω) - μ|} ≤
      (M / δ ^ 2) / ((L - 1 : ℕ) : ℝ) := by
  let N : ℝ := ((L - 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hcard : ((Finset.univ.erase i₀).card : ℝ) = N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hcheb := probReal_chebyshev_sum_sub_gt_le hZ_law hZ_indep hZm_ae (Finset.univ.erase i₀)
    N⁻¹ hφ_meas hφ_mem hδ
  have hmean : N⁻¹ * ((Finset.univ.erase i₀).card : ℝ) * (∫ x, φ x ∂(gaussianReal 0 1)) = μ := by
    rw [hcard, inv_mul_cancel₀ hN_pos.ne', one_mul, hμ]
  rw [hmean] at hcheb
  calc P.real {ω | δ < |N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, φ (Z_m j ω) - μ|}
      ≤ P.real {ω | δ ≤ |N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, φ (Z_m j ω) - μ|} :=
        measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
    _ ≤ (N⁻¹ ^ 2 * ((Finset.univ.erase i₀).card : ℝ) * variance φ (gaussianReal 0 1)) / δ ^ 2 :=
        hcheb
    _ ≤ (M / N) / δ ^ 2 := by
        rw [hcard, show N⁻¹ ^ 2 * N = N⁻¹ by field_simp [hN_pos.ne'], inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hM hN_pos.le) (sq_nonneg _)
    _ = (M / δ ^ 2) / N := by ring

/-- Markov tail bound `P(δ < N⁻¹ |φ(Z_m)|) ≤ (M / δ) / N` given `∫ |φ| dγ ≤ M`. -/
lemma probReal_inv_mul_abs_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) {Z_m : Ω → ℝ} (hZm_ae : Z =ᵐ[P] Z_m)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable φ (gaussianReal 0 1))
    {M N δ : ℝ} (hM : (∫ x, |φ x| ∂(gaussianReal 0 1)) ≤ M) (hN : 0 < N) (hδ : 0 < δ) :
    P.real {ω | δ < N⁻¹ * |φ (Z_m ω)|} ≤ (M / δ) / N := by
  let f : Ω → ℝ := fun ω ↦ N⁻¹ * |φ (Z_m ω)|
  have hf_int : Integrable f P :=
    ((hZ.integrable_comp hφ_int.norm).congr
      (hZm_ae.mono fun ω hω ↦ congrArg (fun x ↦ |φ x|) hω)).const_mul N⁻¹
  have hint : (∫ ω, f ω ∂P) = N⁻¹ * ∫ x, |φ x| ∂(gaussianReal 0 1) := by
    dsimp [f]
    have hcomp : (∫ ω, |φ (Z ω)| ∂P) = ∫ x, |φ x| ∂(gaussianReal 0 1) :=
      hZ.integral_comp (f := fun x ↦ |φ x|)
        (continuous_abs.measurable.comp hφ_meas).aestronglyMeasurable
    rw [integral_const_mul,
      integral_congr_ae (hZm_ae.symm.mono fun ω hω ↦ congrArg (fun x ↦ |φ x|) hω), hcomp]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (inv_nonneg.mpr hN.le) (abs_nonneg _))
    hf_int δ
  calc P.real {ω | δ < f ω} ≤ P.real {ω | δ ≤ f ω} :=
        measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
    _ ≤ (∫ ω, f ω ∂P) / δ := (le_div_iff₀' hδ).mpr hmarkov
    _ = ((∫ x, |φ x| ∂(gaussianReal 0 1)) / δ) / N := by rw [hint]; ring
    _ ≤ (M / δ) / N :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hM hδ.le) hN.le

/-- Existence of a uniform finite bound `M ≥ 1` on all standard Gaussian variances and moments
needed in the finite-`R` counterexample to Lemma 4. -/
lemma exists_uniform_gaussian_moment_bound :
    ∃ M : ℝ, 1 ≤ M ∧
      variance (fun x : ℝ ↦ Real.exp (2 * x)) (gaussianReal 0 1) ≤ M ∧
      variance (fun x : ℝ ↦ x * Real.exp (2 * x)) (gaussianReal 0 1) ≤ M ∧
      variance (fun x : ℝ ↦ x ^ 2 * Real.exp (2 * x)) (gaussianReal 0 1) ≤ M ∧
      (∫ x : ℝ, Real.exp (-4 + 2 * x) ∂(gaussianReal 0 1)) ≤ M ∧
      (∫ x : ℝ, |Real.exp (-4 + 2 * x) * (2 - x)| ∂(gaussianReal 0 1)) ≤ M ∧
      (∫ x : ℝ, (2 - x) ^ 6 ∂(gaussianReal 0 1)) ≤ M ∧
      (∫ x : ℝ, Real.exp (2 * x) * x ^ 6 ∂(gaussianReal 0 1)) ≤ M ∧
      (∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1)) ≤ M := by
  let v0 : ℝ := variance (fun x : ℝ ↦ Real.exp (2 * x)) (gaussianReal 0 1)
  let v1 : ℝ := variance (fun x : ℝ ↦ x * Real.exp (2 * x)) (gaussianReal 0 1)
  let v2 : ℝ := variance (fun x : ℝ ↦ x ^ 2 * Real.exp (2 * x)) (gaussianReal 0 1)
  let m0 : ℝ := ∫ x : ℝ, Real.exp (-4 + 2 * x) ∂(gaussianReal 0 1)
  let m1 : ℝ := ∫ x : ℝ, |Real.exp (-4 + 2 * x) * (2 - x)| ∂(gaussianReal 0 1)
  let m2 : ℝ := ∫ x : ℝ, (2 - x) ^ 6 ∂(gaussianReal 0 1)
  let m3 : ℝ := ∫ x : ℝ, Real.exp (2 * x) * x ^ 6 ∂(gaussianReal 0 1)
  let m4 : ℝ := ∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1)
  have hv0 : 0 ≤ v0 := variance_nonneg _ _
  have hv1 : 0 ≤ v1 := variance_nonneg _ _
  have hv2 : 0 ≤ v2 := variance_nonneg _ _
  have hm0 : 0 ≤ m0 := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hm1 : 0 ≤ m1 := integral_nonneg fun _ ↦ abs_nonneg _
  have hm2 : 0 ≤ m2 := integral_nonneg fun _ ↦ by positivity
  have hm3 : 0 ≤ m3 := integral_nonneg fun _ ↦ by positivity
  have hm4 : 0 ≤ m4 := integral_nonneg fun _ ↦ by positivity
  refine ⟨1 + v0 + v1 + v2 + m0 + m1 + m2 + m3 + m4, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Cauchy–Schwarz truncation bound: if `P(E) * 𝔼[f^2] ≤ 1 / 25`, then `∫_E f dP ≤ 1 / 5`. -/
lemma setIntegral_le_one_fifth_of_measureReal_mul_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ}
    (hf_int : Integrable f P) (hf_sq : Integrable (fun ω ↦ f ω ^ 2) P)
    (hbound : P.real E * (∫ ω, f ω ^ 2 ∂P) ≤ (1 / 25 : ℝ)) :
    (∫ ω in E, f ω ∂P) ≤ (1 / 5 : ℝ) := by
  by_cases hE0 : P.real E = 0
  · have hPE0 : P E = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hE0
      exact hE0.resolve_right (measure_ne_top P E)
    rw [setIntegral_measure_zero f hPE0]; norm_num
  · have hE_pos : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hE0)
    let c : ℝ := 1 / (5 * P.real E)
    have hc_pos : 0 < c := by positivity
    have hpt : ∀ ω, E.indicator (1 : Ω → ℝ) ω * f ω ≤
        (c / 2) * E.indicator (1 : Ω → ℝ) ω + (2 * c)⁻¹ * f ω ^ 2 := by
      intro ω
      by_cases hω : ω ∈ E
      · simp only [hω, Set.indicator_of_mem, Pi.one_apply, one_mul, mul_one]
        have hsq : 0 ≤ (2 * c)⁻¹ * (f ω - c) ^ 2 := by positivity
        have hid : c / 2 + (2 * c)⁻¹ * f ω ^ 2 - f ω = (2 * c)⁻¹ * (f ω - c) ^ 2 := by
          field_simp [hc_pos.ne']; ring
        linarith
      · simp only [hω, not_false_eq_true, Set.indicator_of_notMem, zero_mul, mul_zero, zero_add]
        positivity
    have h_ind_eq : (fun ω ↦ E.indicator (1 : Ω → ℝ) ω * f ω) = E.indicator f := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω]
    have h_ind1_int : Integrable (E.indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hE
    calc (∫ ω in E, f ω ∂P)
        = ∫ ω, E.indicator f ω ∂P := (integral_indicator hE).symm
      _ = ∫ ω, E.indicator (1 : Ω → ℝ) ω * f ω ∂P := by rw [h_ind_eq]
      _ ≤ ∫ ω, ((c / 2) * E.indicator (1 : Ω → ℝ) ω + (2 * c)⁻¹ * f ω ^ 2) ∂P :=
          integral_mono (by rw [h_ind_eq]; exact hf_int.indicator hE)
            ((h_ind1_int.const_mul (c / 2)).add (hf_sq.const_mul _)) hpt
      _ = (c / 2) * P.real E + (2 * c)⁻¹ * ∫ ω, f ω ^ 2 ∂P := by
          rw [integral_add (h_ind1_int.const_mul _) (hf_sq.const_mul _),
            integral_const_mul, integral_const_mul, integral_indicator_one hE]
      _ = 1 / 10 + (5 / 2) * (P.real E * ∫ ω, f ω ^ 2 ∂P) := by
          dsimp [c]; field_simp [hE0]; ring
      _ ≤ 1 / 10 + (5 / 2) * (1 / 25 : ℝ) := by linarith
      _ = 1 / 5 := by norm_num

end ConcentrationHelpers

/-! ### 3. One-Dimensional Projection and Gaussian Negation Helpers -/

section OneDimHelpers

/-- Any vector in `EuclideanSpace ℝ (Fin 1)` expands as `⟨u, ξ⟩ • ξ` along a unit vector `ξ`. -/
lemma oneDim_vec_eq_inner_smul {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ‖ξ‖ = 1)
    (u : EuclideanSpace ℝ (Fin 1)) : u = (inner ℝ u ξ) • ξ := by
  have hnorm : ξ 0 ^ 2 = 1 := by
    have h1 : ‖ξ‖ ^ 2 = ∑ c : Fin 1, ‖ξ c‖ ^ 2 := EuclideanSpace.norm_sq_eq ξ
    rw [hξ, one_pow, Fin.sum_univ_one] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  ext c; fin_cases c
  change u 0 = (inner ℝ u ξ • ξ) 0
  rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial]
  calc u 0 = u 0 * ξ 0 ^ 2 := by rw [hnorm, mul_one]
    _ = ξ 0 * u 0 * ξ 0 := by ring

/-- Negated projection `-⟨z, ξ⟩` of an isotropic Gaussian vector against unit `ξ` is standard
normal. -/
lemma hasLaw_neg_inner_oneDim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ‖ξ‖ = 1) {z : Ω → EuclideanSpace ℝ (Fin 1)}
    (hz : IsStdGaussianVec P z) :
    HasLaw (fun ω ↦ -inner ℝ (z ω) ξ) (gaussianReal 0 1) P := by
  have h := gaussianReal_neg (hz.hasLaw_inner hξ)
  rw [neg_zero] at h
  exact h.congr (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.neg_apply, real_inner_comm])

end OneDimHelpers

end Papers.arxiv_2606_22406
