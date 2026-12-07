module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17232.GeneralRateLosses

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2605_17232.EarlyStoppingLemmas
import Papers.arxiv_2605_17232.MainTheorem
import Papers.arxiv_2605_17232.UniformCoupling

/-!
# Error Bounds under Early Stopping (`Corollary 3.3`, All 5 Cases)

Formalization of `Corollary 3.3` (`main.tex:463-471`) across all five rows of `Table 3`
(`main.tex:375-387`) for `arXiv:2605.17232v5` under standard Lean axioms. All bounds use genuinely
`δ`-truncated training losses (`seLossIcc`, `cubicRemainderLossIcc`,
`cubicRemainderLossUniformIcc`, `cubicRemainderLossGeneralIcc`, `wsmLossIcc`) and impose
score-estimator regularity and boundedness assumptions on `sTil` strictly on `[δ, T]`, covering
singular clean data at `t = 0`.

## Main results

* Case 1 (masked rate, `L_SE^δ + (2 / 3) L_3^δ`):
  `abs_expectation_sub_masked_Icc_truncated_le`, `ipmDist_early_stopped_masked_le`,
  `ipmDist_early_stopped_masked_of_osc_le`.
* Case 2(a) (uniform rate, `L_SE^δ + (2 / 3) L_3^{uniform,δ}`):
  `abs_expectation_sub_uniform_se_Icc_truncated_le`, `ipmDist_early_stopped_uniform_se_le`,
  `ipmDist_early_stopped_uniform_se_of_osc_le`.
* Case 2(b) (uniform rate, `L_WSM^δ`):
  `abs_expectation_sub_uniform_wsm_Icc_truncated_le`, `ipmDist_early_stopped_uniform_wsm_le`,
  `ipmDist_early_stopped_uniform_wsm_of_osc_le`.
* Case 3(a) (general rate, `L_SE^δ + (2 / 3) L_3^{general,δ}` and exit rate `μ^out`):
  `abs_expectation_sub_general_se_Icc_truncated_le`, `ipmDist_early_stopped_general_se_le`,
  `ipmDist_early_stopped_general_se_of_osc_le`.
* Case 3(b) (general rate, `L_WSM^δ` and entrance rate `μ^in`):
  `abs_expectation_sub_general_wsm_Icc_truncated_le`, `ipmDist_early_stopped_general_wsm_le`,
  `ipmDist_early_stopped_general_wsm_of_osc_le`.
* Joint intended-domain non-vacuity on `Fin 2 → Fin 3` with `δ = 1 / 10`, `T = 1`, `β ≡ 1`,
  `sTil = (5 / 4) • s`: `joint_nonvacuity_cor_ES_masked`, `joint_nonvacuity_cor_ES_uniform`.

## References

* `main.tex` (`arXiv:2605.17232v5`): `Corollary 3.3` (`main.tex:463-471`),
  `Table 3` (`main.tex:375-387`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

/-! ### 1. Shared early-stopping IPM lifting and flux helpers -/

section SharedHelpers

private lemma ipmDist_early_stopped_of_weak_bound {Ω : Type*} [Fintype Ω] {Psi : Set (Ω → ℝ)}
    {p₀ pδ pTil : Ω → ℝ} {C_Psi E_δ I S_err : ℝ} (hC : 0 ≤ C_Psi)
    (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) (hB : 0 ≤ I + S_err)
    (h_early : ProbabilityTheory.tvDistVec p₀ pδ ≤ E_δ)
    (h_weak : ∀ ψ : Ω → ℝ, |∑ x, pδ x * ψ x - ∑ x, pTil x * ψ x| ≤ 2 * ‖ψ‖ * (I + S_err)) :
    ipmDist Psi p₀ pTil ≤ 2 * C_Psi * (E_δ + I + S_err) := by
  have h1 : ipmDist Psi p₀ pδ ≤ 2 * C_Psi * E_δ :=
    (ipmDist_le_two_mul_tvDistVec hC hPsi).trans
      (mul_le_mul_of_nonneg_left h_early (by positivity))
  have h2 : ipmDist Psi pδ pTil ≤ 2 * C_Psi * (I + S_err) := by
    rw [ipmDist_def]
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg zero_le_two hC) hB)
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (h_weak ψ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPsi ψ hψ) zero_le_two) hB)
  exact (ipmDist_triangle_of_norm_le hPsi).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma ipmDist_early_stopped_of_osc_of_weak_bound {Ω : Type*} [Fintype Ω]
    {Psi : Set (Ω → ℝ)} {p₀ pδ pTil : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (hpδ : ProbabilityTheory.IsProbDist pδ) (hpTil : ProbabilityTheory.IsProbDist pTil)
    {C_Psi E_δ I S_err : ℝ} (hC : 0 ≤ C_Psi)
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi)
    (hB : 0 ≤ I + S_err) (h_early : ProbabilityTheory.tvDistVec p₀ pδ ≤ E_δ)
    (h_weak : ∀ ψ : Ω → ℝ, |∑ x, pδ x * ψ x - ∑ x, pTil x * ψ x| ≤ 2 * ‖ψ‖ * (I + S_err)) :
    ipmDist Psi p₀ pTil ≤ 2 * C_Psi * (E_δ + I + S_err) := by
  have h1 : ipmDist Psi p₀ pδ ≤ 2 * C_Psi * E_δ :=
    (ipmDist_le_two_mul_tvDistVec_of_osc hp₀ hpδ hC hPsi).trans
      (mul_le_mul_of_nonneg_left h_early (by positivity))
  have h2 : ipmDist Psi pδ pTil ≤ 2 * C_Psi * (I + S_err) := by
    rw [ipmDist_def]
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg zero_le_two hC) hB)
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨a, b, hab, hψ_ab, hosc⟩ := hPsi ψ hψ
    exact (abs_expectation_sub_le_of_osc hpδ hpTil hB h_weak hab hψ_ab).trans
      (mul_le_mul_of_nonneg_right hosc hB)
  exact (ipmDist_triangle_of_osc hp₀ hpδ hpTil hPsi).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma integral_subinterval_le {f : ℝ → ℝ} {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδT : δ ≤ T)
    (hint : IntervalIntegrable f volume 0 T) (hnn : ∀ t ∈ Icc 0 δ, 0 ≤ f t) :
    ∫ t in δ..T, f t ≤ ∫ t in (0 : ℝ)..T, f t := by
  have hT : 0 ≤ T := hδ0.trans hδT
  have h1 : IntervalIntegrable f volume 0 δ :=
    hint.mono_set (by rw [uIcc_of_le hδ0, uIcc_of_le hT]; exact Icc_subset_Icc_right hδT)
  have h2 : IntervalIntegrable f volume δ T :=
    hint.mono_set (by rw [uIcc_of_le hδT, uIcc_of_le hT]; exact Icc_subset_Icc_left hδ0)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..δ, f t := intervalIntegral.integral_nonneg hδ0 hnn
  linarith

private lemma sqrt_prod_se_scaled_le (d : ℕ) {a A C D : ℝ} (ha : a ≤ (d : ℝ) * A) :
    Real.sqrt a * Real.sqrt (2 * C + (4 / 3 : ℝ) * D) ≤
      Real.sqrt (2 * d) * Real.sqrt A * Real.sqrt (C + (2 / 3 : ℝ) * D) := by
  have hloss : 2 * C + (4 / 3 : ℝ) * D = 2 * (C + (2 / 3 : ℝ) * D) := by ring
  calc Real.sqrt a * Real.sqrt (2 * C + (4 / 3 : ℝ) * D)
      ≤ Real.sqrt ((d : ℝ) * A) * Real.sqrt (2 * (C + (2 / 3 : ℝ) * D)) := by
          rw [← hloss]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha) (Real.sqrt_nonneg _)
    _ = (Real.sqrt d * Real.sqrt A) * (Real.sqrt 2 * Real.sqrt (C + (2 / 3 : ℝ) * D)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul zero_le_two]
    _ = (Real.sqrt 2 * Real.sqrt d) * Real.sqrt A * Real.sqrt (C + (2 / 3 : ℝ) * D) := by ring
    _ = Real.sqrt (2 * d) * Real.sqrt A * Real.sqrt (C + (2 / 3 : ℝ) * D) := by
          rw [← Real.sqrt_mul zero_le_two]

private lemma masked_flux_integral_Icc_le {S : Type*} [Fintype S] [DecidableEq S] (m : S) (d : ℕ)
    {β : ℝ → ℝ} {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    (∫ t in δ..T, ∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y,
      maskedRateMatrix m d β t y x *
        forwardMarginalGeneral (maskedRateMatrix m d β) T p₀ t y) ≤
      (d : ℝ) * ∫ t in (0 : ℝ)..T, β t *
        (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d)) := by
  let Q := maskedRateMatrix m d β
  let p := forwardMarginal (maskedTokGenerator S m) d β T p₀
  have hT : 0 ≤ T := hδ0.trans hδT
  have hQ_int : IsIntegrableRateMatrix Q T :=
    isIntegrableRateMatrix_maskedRateMatrix_of_intervalIntegrable m d hT hint_β
  have hp_eq (t : ℝ) (ht : t ∈ Icc 0 T) : forwardMarginalGeneral Q T p₀ t = p t := by
    dsimp only [Q, p]; rw [maskedRateMatrix_def]
    exact forwardMarginalGeneral_scaledProdGen_eq (isMarkovGenerator_maskedTokGenerator m) d hT hnn
      hint_β p₀ ht
  have hpt_le : ∀ t ∈ Icc δ T, (∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y,
      Q t y x * forwardMarginalGeneral Q T p₀ t y) ≤
      (d : ℝ) * (β t * (1 - p t (allMaskSeq m d))) := fun t ht ↦ by
    have ht0 : t ∈ Icc 0 T := ⟨hδ0.trans ht.1, ht.2⟩
    rw [hp_eq t ht0]
    have hpt := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint_β
      hp₀ ht0.1
    dsimp only [Q]
    rw [sum_maskedRateMatrix_eq_sum_successorFinset]
    have hsum_er : ∑ y ∈ Finset.univ.erase (allMaskSeq m d), p t y = 1 - p t (allMaskSeq m d) := by
      have htot := hpt.sum_eq_one
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (allMaskSeq m d))] at htot; linarith
    calc ∑ y ∈ Finset.univ.erase (allMaskSeq m d), ∑ _x ∈ successorFinset m d y, β t * p t y
        = ∑ y ∈ Finset.univ.erase (allMaskSeq m d),
            ((successorFinset m d y).card : ℝ) * (β t * p t y) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Finset.univ.erase (allMaskSeq m d), (d : ℝ) * (β t * p t y) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_successorFinset_le m d y))
              (mul_nonneg (hnn t ht0) (hpt.nonneg y))
      _ = (d : ℝ) * (β t * (1 - p t (allMaskSeq m d))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_er]
  have hcont_sub : ContinuousOn (fun t ↦ 1 - p t (allMaskSeq m d)) (Icc 0 T) :=
    continuousOn_const.sub
      (continuousOn_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint_β p₀ _)
  have hint_rhs0 : IntervalIntegrable (fun t ↦ β t * (1 - p t (allMaskSeq m d))) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont_sub.norm
    have hint_β_on := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint_β
    refine (hint_β_on.norm.const_mul (max M 0)).mono'
      (hint_β_on.aestronglyMeasurable.mul (hcont_sub.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM (mem_image_of_mem _ ht)).trans (le_max_left _ _))
      (norm_nonneg _)
  have hint_lhs : IntervalIntegrable (fun t ↦ ∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y,
      Q t y x * forwardMarginalGeneral Q T p₀ t y) volume δ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hδT]
    refine integrable_finsetSum _ fun y _ ↦ integrable_finsetSum _ fun x _ ↦ ?_
    have hQ_int_xy : IntegrableOn (fun t ↦ Q t y x) (Icc δ T) :=
      ((isIntegrableRateMatrix_iff Q T).mp hQ_int y x).mono_set (Icc_subset_Icc_left hδ0)
    have hp_c := (continuousOn_forwardMarginalGeneral hT hQ_int p₀ y).mono
      (Icc_subset_Icc_left hδ0)
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hp_c.norm
    refine (hQ_int_xy.norm.const_mul (max M 0)).mono'
      (hQ_int_xy.aestronglyMeasurable.mul (hp_c.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM (mem_image_of_mem _ ht)).trans (le_max_left _ _))
      (norm_nonneg _)
  have hint_rhs_Icc : IntervalIntegrable
      (fun t ↦ (d : ℝ) * (β t * (1 - p t (allMaskSeq m d)))) volume δ T :=
    (hint_rhs0.mono_set (by
      rw [uIcc_of_le hδT, uIcc_of_le hT]; exact Icc_subset_Icc_left hδ0)).const_mul _
  calc (∫ t in δ..T, ∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y,
          Q t y x * forwardMarginalGeneral Q T p₀ t y)
      ≤ ∫ t in δ..T, (d : ℝ) * (β t * (1 - p t (allMaskSeq m d))) :=
          intervalIntegral.integral_mono_on hδT hint_lhs hint_rhs_Icc hpt_le
    _ = (d : ℝ) * ∫ t in δ..T, β t * (1 - p t (allMaskSeq m d)) :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ (d : ℝ) * ∫ t in (0 : ℝ)..T, β t * (1 - p t (allMaskSeq m d)) :=
          mul_le_mul_of_nonneg_left (integral_subinterval_le hδ0 hδT hint_rhs0 fun t ht ↦
            mul_nonneg (hnn t ⟨ht.1, ht.2.trans hδT⟩) (sub_nonneg.mpr
              ((isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT
                hint_β hp₀ ht.1).le_one _))) (Nat.cast_nonneg d)

private lemma uniformRateMatrix_symm {S : Type*} [Fintype S] [DecidableEq S] (d : ℕ)
    (β : ℝ → ℝ) (t : ℝ) (x y : Fin d → S) :
    uniformRateMatrix S d β t y x = uniformRateMatrix S d β t x y := by
  simp only [uniformRateMatrix_apply, productTokGenerator_apply,
    ProbabilityTheory.liftGenerator_apply, uniformTokGenerator_apply]
  exact congrArg (β t * ·) (Finset.sum_congr rfl fun i _ ↦ by simp [eq_comm])

private lemma uniform_flux_integral_Icc_le {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    (∫ t in δ..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
      forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x) ≤
      (d : ℝ) * ∫ t in (0 : ℝ)..T, β t := by
  have hT : 0 ≤ T := hδ0.trans hδT
  have hp_prob : ∀ t ∈ Icc 0 T,
      ProbabilityTheory.IsProbDist (forwardMarginal (uniformTokGenerator S) d β T p₀ t) :=
    fun t ht ↦ isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint_β hp₀ ht.1
  have hprod := isMarkovGenerator_productTokGenerator
    (isMarkovGenerator_uniformTokGenerator (S := S)) d
  refine (integral_subinterval_le hδ0 hδT
    (intervalIntegrable_sum_uniformRateMatrix d hT hint_β hp_prob) fun t ht ↦
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y hy ↦ by
        rw [uniformRateMatrix_apply]
        exact mul_nonneg ((hp_prob t ⟨ht.1, ht.2.trans hδT⟩).nonneg x)
          (mul_nonneg (hnn t ⟨ht.1, ht.2.trans hδT⟩)
            (hprod.offDiag (Finset.ne_of_mem_erase hy)))).trans ?_
  exact integral_sum_uniformRateMatrix_le d hT hnn hint_β hp_prob

end SharedHelpers

/-! ### 2. Case 1 — Masked rate (`L_SE^δ + (2 / 3) L_3^δ`) -/

section MaskedEarlyStoppingCor

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Truncated `[δ, T]` weak-error bound for masked discrete diffusion with `sTil` assumptions
restricted strictly to `Icc δ T`. -/
theorem abs_expectation_sub_masked_Icc_truncated_le (m : S) (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    (ψ : (Fin d → S) → ℝ) :
    |∑ x, forwardMarginal (maskedTokGenerator S m) d β T p₀ δ x * ψ x - ∑ x,
        approxReverseMarginalIcc (maskedRateMatrix m d β) sTil δ T (maskedBaseDist m d) δ x *
          ψ x| ≤
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in (0 : ℝ)..T, β t *
          (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
        Real.sqrt (seLossIcc (maskedRateMatrix m d β)
            (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossIcc m d β
            (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil δ T)) := by
  let Q := maskedRateMatrix m d β
  let p := forwardMarginal (maskedTokGenerator S m) d β T p₀
  let s := fun t ↦ discreteScore (p t)
  have hT : 0 ≤ T := hδ0.trans hδT
  have hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator := fun t ht ↦ by
    dsimp only [Q]; rw [maskedRateMatrix_def, scaledProdGen_def]
    exact (isMarkovGenerator_productTokGenerator (isMarkovGenerator_maskedTokGenerator m) d).smul
      (hnn t ht)
  have hQ_int : IsIntegrableRateMatrix Q T :=
    isIntegrableRateMatrix_maskedRateMatrix_of_intervalIntegrable m d hT hint_β
  have hp_eq (t : ℝ) (ht : t ∈ Icc 0 T) : forwardMarginalGeneral Q T p₀ t = p t := by
    dsimp only [Q, p]; rw [maskedRateMatrix_def]
    exact forwardMarginalGeneral_scaledProdGen_eq (isMarkovGenerator_maskedTokGenerator m) d hT hnn
      hint_β p₀ ht
  have hdual := expectation_sub_approxReverseMarginalGeneralIcc_eq hδ0 hδT hQ_gen hQ_int hp₀
    (maskedBaseDist m d) ψ sTil hsTil_nn hint_rev_Icc
  rw [hp_eq δ ⟨hδ0, hδT⟩, hp_eq T ⟨hT, le_rfl⟩] at hdual
  have herr := abs_integral_error_le_se_general_Icc hδ0 hδT hQ_gen hQ_int hp₀ hsTil_meas
    hint_rev_Icc (fun t ht x y hxy hpos ↦ by
      have ht0 : t ∈ Icc 0 T := ⟨hδ0.trans ht.1, ht.2⟩
      rw [hp_eq t ht0] at hpos ⊢; exact hsTil_bdd t ht x y hxy hpos) ψ
  have hse_eq : seLossIcc Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T =
      seLossIcc Q p s sTil δ T := by
    rw [seLossIcc_def, seLossIcc_def]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      simp only [s, hp_eq t ⟨hδ0.trans (uIcc_of_le hδT ▸ ht).1, (uIcc_of_le hδT ▸ ht).2⟩]
  have hL3_eq : cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T =
      cubicRemainderLossIcc m d β p s sTil δ T := by
    have h1 : cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
        (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T =
        cubicRemainderLossGeneralIcc Q p s sTil δ T := by
      rw [cubicRemainderLossGeneralIcc_def, cubicRemainderLossGeneralIcc_def]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        simp only [s, hp_eq t ⟨hδ0.trans (uIcc_of_le hδT ▸ ht).1, (uIcc_of_le hδT ▸ ht).2⟩]
    rw [h1]
    exact cubicRemainderLossGeneralIcc_masked_eq m d β sTil hδT fun t ht ↦
      isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint_β hp₀
        (hδ0.trans ht.1)
  rw [hse_eq, hL3_eq] at herr
  have htermI : |∑ x : Fin d → S, (p T x - maskedBaseDist m d x) *
        adjointBackwardSolIcc Q sTil δ T ψ T x| ≤
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t)) :=
    (abs_termI_le_two_mul_norm_mul_tvDistVec hδT hint_rev_Icc (p T) (maskedBaseDist m d) ψ).trans
      (mul_le_mul_of_nonneg_left (tvDistVec_forwardMarginal_masked_le m d hT hnn hint_β hp₀)
        (by positivity))
  have htermII : |∫ t in δ..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        forwardMarginalGeneral Q T p₀ t x * (adjointBackwardSolIcc Q sTil δ T ψ t y -
          adjointBackwardSolIcc Q sTil δ T ψ t x) * Q t y x *
          (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * (Real.sqrt (2 * d) *
        Real.sqrt (∫ t in (0 : ℝ)..T, β t * (1 - p t (allMaskSeq m d))) *
        Real.sqrt (seLossIcc Q p s sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossIcc m d β p s sTil δ T)) :=
    herr.trans (by
      rw [mul_assoc (2 * ‖ψ‖)]
      exact mul_le_mul_of_nonneg_left
        (sqrt_prod_se_scaled_le d (masked_flux_integral_Icc_le m d hδ0 hδT hnn hint_β hp₀))
        (by positivity))
  rw [hdual]
  exact (abs_add_le _ _).trans ((add_le_add htermI htermII).trans_eq (by ring))

/-- Early-stopping IPM convergence bound under masked transition for sup-norm bounded test classes
(`Corollary 3.3`, Case 1). -/
theorem ipmDist_early_stopped_masked_le (m : S) (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi) (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (maskedRateMatrix m d β) sTil δ T (maskedBaseDist m d) δ) ≤
      2 * C_Psi * ((d : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
        (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t *
          (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
        Real.sqrt (seLossIcc (maskedRateMatrix m d β)
            (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossIcc m d β
            (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil δ T)) :=
  ipmDist_early_stopped_of_weak_bound hC hPsi (by positivity)
    (tvDistVec_forwardMarginal_masked_early_stop_le m d hδ0 hδT hnn hint_β hp₀)
    (abs_expectation_sub_masked_Icc_truncated_le m d hδ0 hδT hnn hint_β hp₀ hsTil_meas hsTil_nn
      hint_rev_Icc hsTil_bdd)

/-- Oscillation-centered early-stopping IPM convergence bound under masked transition
(`Corollary 3.3`, Case 1). -/
theorem ipmDist_early_stopped_masked_of_osc_le (m : S) (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi)
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (maskedRateMatrix m d β) sTil δ T (maskedBaseDist m d) δ) ≤
      2 * C_Psi * ((d : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
        (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t *
          (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
        Real.sqrt (seLossIcc (maskedRateMatrix m d β)
            (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossIcc m d β
            (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil δ T)) :=
  ipmDist_early_stopped_of_osc_of_weak_bound hp₀
    (isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d (hδ0.trans hδT)
      hint_β hp₀ hδ0)
    (isProbDist_approxReverseMarginalIcc (isProbDist_maskedBaseDist m d) hint_rev_Icc hδT)
    hC hPsi (by positivity)
    (tvDistVec_forwardMarginal_masked_early_stop_le m d hδ0 hδT hnn hint_β hp₀)
    (abs_expectation_sub_masked_Icc_truncated_le m d hδ0 hδT hnn hint_β hp₀ hsTil_meas hsTil_nn
      hint_rev_Icc hsTil_bdd)

end MaskedEarlyStoppingCor

/-! ### 3. Case 2(a) — Uniform rate with `L_SE^δ + (2 / 3) L_3^{uniform,δ}` -/

section UniformSEEarlyStoppingCor

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Truncated `[δ, T]` score-entropy weak-error bound for uniform discrete diffusion with `sTil`
assumptions restricted strictly to `Icc δ T`. -/
theorem abs_expectation_sub_uniform_se_Icc_truncated_le (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2))
    (ψ : (Fin d → S) → ℝ) :
    |∑ x, forwardMarginal (uniformTokGenerator S) d β T p₀ δ x * ψ x - ∑ x,
        approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ x *
          ψ x| ≤
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLossIcc (uniformRateMatrix S d β)
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossUniformIcc S d β
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil δ T)) := by
  let Q := uniformRateMatrix S d β
  let p := forwardMarginal (uniformTokGenerator S) d β T p₀
  let s := fun t ↦ discreteScore (p t)
  have hT : 0 ≤ T := hδ0.trans hδT
  have hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator := fun t ht ↦ by
    dsimp only [Q]; rw [uniformRateMatrix_def, scaledProdGen_def]
    exact (isMarkovGenerator_productTokGenerator
      (isMarkovGenerator_uniformTokGenerator (S := S)) d).smul (hnn t ht)
  have hQ_int : IsIntegrableRateMatrix Q T :=
    isIntegrableRateMatrix_uniformRateMatrix_of_intervalIntegrable d hT hint_β
  have hp_eq (t : ℝ) (ht : t ∈ Icc 0 T) : forwardMarginalGeneral Q T p₀ t = p t := by
    dsimp only [Q, p]; rw [uniformRateMatrix_def]
    exact forwardMarginalGeneral_scaledProdGen_eq isMarkovGenerator_uniformTokGenerator d hT hnn
      hint_β p₀ ht
  have hdual := expectation_sub_approxReverseMarginalGeneralIcc_eq hδ0 hδT hQ_gen hQ_int hp₀
    (uniformBaseDist S d) ψ sTil hsTil_nn hint_rev_Icc
  rw [hp_eq δ ⟨hδ0, hδT⟩, hp_eq T ⟨hT, le_rfl⟩] at hdual
  have herr := abs_integral_error_le_se_general_Icc hδ0 hδT hQ_gen hQ_int hp₀ hsTil_meas
    hint_rev_Icc (fun t ht x y hxy hpos ↦ by
      have ht0 : t ∈ Icc 0 T := ⟨hδ0.trans ht.1, ht.2⟩
      rw [hp_eq t ht0] at hpos ⊢; exact hsTil_bdd t ht x y hxy hpos) ψ
  have hse_eq : seLossIcc Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T =
      seLossIcc Q p s sTil δ T := by
    rw [seLossIcc_def, seLossIcc_def]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      simp only [s, hp_eq t ⟨hδ0.trans (uIcc_of_le hδT ▸ ht).1, (uIcc_of_le hδT ▸ ht).2⟩]
  have hL3_eq : cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T =
      cubicRemainderLossUniformIcc S d β p s sTil δ T := by
    have h1 : cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
        (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T =
        cubicRemainderLossGeneralIcc Q p s sTil δ T := by
      rw [cubicRemainderLossGeneralIcc_def, cubicRemainderLossGeneralIcc_def]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        simp only [s, hp_eq t ⟨hδ0.trans (uIcc_of_le hδT ▸ ht).1, (uIcc_of_le hδT ▸ ht).2⟩]
    rw [h1]
    exact cubicRemainderLossGeneralIcc_uniform_eq d β p sTil δ T
  have hflux_eq : (∫ t in δ..T, ∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y,
      Q t y x * forwardMarginalGeneral Q T p₀ t y) =
      ∫ t in δ..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, p t x * Q t y x :=
    intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun x _ ↦ by
        rw [hp_eq t ⟨hδ0.trans (uIcc_of_le hδT ▸ ht).1, (uIcc_of_le hδT ▸ ht).2⟩, mul_comm]
        exact congrArg (p t y * ·) (uniformRateMatrix_symm d β t x y)
  rw [hse_eq, hL3_eq, hflux_eq] at herr
  have htermI : |∑ x : Fin d → S, (p T x - uniformBaseDist S d x) *
        adjointBackwardSolIcc Q sTil δ T ψ T x| ≤
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t)) :=
    (abs_termI_le_two_mul_norm_mul_tvDistVec hδT hint_rev_Icc (p T) (uniformBaseDist S d) ψ).trans
      (mul_le_mul_of_nonneg_left (tvDistVec_forwardMarginal_uniform_le d hT hnn hint_β hp₀)
        (by positivity))
  have htermII : |∫ t in δ..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        forwardMarginalGeneral Q T p₀ t x * (adjointBackwardSolIcc Q sTil δ T ψ t y -
          adjointBackwardSolIcc Q sTil δ T ψ t x) * Q t y x *
          (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * (Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLossIcc Q p s sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossUniformIcc S d β p s sTil δ T)) :=
    herr.trans (by
      rw [mul_assoc (2 * ‖ψ‖)]
      exact mul_le_mul_of_nonneg_left
        (sqrt_prod_se_scaled_le d (uniform_flux_integral_Icc_le d hδ0 hδT hnn hint_β hp₀))
        (by positivity))
  rw [hdual]
  exact (abs_add_le _ _).trans ((add_le_add htermI htermII).trans_eq (by ring))

/-- Early-stopping score-entropy IPM convergence bound under uniform transition for sup-norm
bounded test classes (`Corollary 3.3`, Case 2(a)). -/
theorem ipmDist_early_stopped_uniform_se_le (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi) (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ) ≤
      2 * C_Psi * ((d : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
        (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLossIcc (uniformRateMatrix S d β)
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossUniformIcc S d β
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil δ T)) :=
  ipmDist_early_stopped_of_weak_bound hC hPsi (by positivity)
    (tvDistVec_forwardMarginal_uniform_early_stop_le d hδ0 hδT hnn hint_β hp₀)
    (abs_expectation_sub_uniform_se_Icc_truncated_le d hδ0 hδT hnn hint_β hp₀ hsTil_meas hsTil_nn
      hint_rev_Icc hsTil_bdd)

/-- Oscillation-centered early-stopping score-entropy IPM convergence bound under uniform
transition (`Corollary 3.3`, Case 2(a)). -/
theorem ipmDist_early_stopped_uniform_se_of_osc_le (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi)
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ) ≤
      2 * C_Psi * ((d : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
        (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLossIcc (uniformRateMatrix S d β)
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossUniformIcc S d β
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil δ T)) :=
  ipmDist_early_stopped_of_osc_of_weak_bound hp₀
    (isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d (hδ0.trans hδT)
      hint_β hp₀ hδ0)
    (isProbDist_approxReverseMarginalIcc (isProbDist_uniformBaseDist S d) hint_rev_Icc hδT)
    hC hPsi (by positivity)
    (tvDistVec_forwardMarginal_uniform_early_stop_le d hδ0 hδT hnn hint_β hp₀)
    (abs_expectation_sub_uniform_se_Icc_truncated_le d hδ0 hδT hnn hint_β hp₀ hsTil_meas hsTil_nn
      hint_rev_Icc hsTil_bdd)

end UniformSEEarlyStoppingCor

/-! ### 4. Case 2(b) — Uniform rate with `L_WSM^δ` -/

section UniformWSMEarlyStoppingCor

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Truncated `[δ, T]` WSM weak-error bound for uniform discrete diffusion with `sTil` and WSM
integrability assumptions restricted strictly to `[δ, T]`. -/
theorem abs_expectation_sub_uniform_wsm_Icc_truncated_le (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x,
      forwardMarginal (uniformTokGenerator S) d β T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        uniformRateMatrix S d β t y x *
          (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y - sTil t x y) ^ 2)
      volume δ T) (ψ : (Fin d → S) → ℝ) :
    |∑ x, forwardMarginal (uniformTokGenerator S) d β T p₀ δ x * ψ x - ∑ x,
        approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ x *
          ψ x| ≤
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (wsmLossIcc (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
          sTil δ T)) := by
  let Q := uniformRateMatrix S d β
  let p := forwardMarginal (uniformTokGenerator S) d β T p₀
  let s := fun t ↦ discreteScore (p t)
  have hT : 0 ≤ T := hδ0.trans hδT
  have hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator := fun t ht ↦ by
    dsimp only [Q]; rw [uniformRateMatrix_def, scaledProdGen_def]
    exact (isMarkovGenerator_productTokGenerator
      (isMarkovGenerator_uniformTokGenerator (S := S)) d).smul (hnn t ht)
  have hQ_int : IsIntegrableRateMatrix Q T :=
    isIntegrableRateMatrix_uniformRateMatrix_of_intervalIntegrable d hT hint_β
  have hp_eq (t : ℝ) (ht : t ∈ Icc 0 T) : forwardMarginalGeneral Q T p₀ t = p t := by
    dsimp only [Q, p]; rw [uniformRateMatrix_def]
    exact forwardMarginalGeneral_scaledProdGen_eq isMarkovGenerator_uniformTokGenerator d hT hnn
      hint_β p₀ ht
  have hdual := expectation_sub_approxReverseMarginalGeneralIcc_eq hδ0 hδT hQ_gen hQ_int hp₀
    (uniformBaseDist S d) ψ sTil hsTil_nn hint_rev_Icc
  rw [hp_eq δ ⟨hδ0, hδT⟩, hp_eq T ⟨hT, le_rfl⟩] at hdual
  have hwsm_int_gen : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x,
      forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
      volume δ T :=
    hwsm_int.congr fun t ht ↦ by
      have htI : t ∈ Icc δ T := Ioc_subset_Icc_self (uIoc_of_le hδT ▸ ht)
      simp only [p, Q, hp_eq t ⟨hδ0.trans htI.1, htI.2⟩]
  have herr := abs_integral_error_le_wsm_general_Icc hδ0 hδT hQ_gen hQ_int hp₀ hsTil_meas
    hint_rev_Icc hwsm_int_gen ψ
  have hwsm_eq : wsmLossIcc Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T =
      wsmLossIcc Q p s sTil δ T := by
    rw [wsmLossIcc_def, wsmLossIcc_def]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      simp only [s, hp_eq t ⟨hδ0.trans (uIcc_of_le hδT ▸ ht).1, (uIcc_of_le hδT ▸ ht).2⟩]
  have hflux_eq : (∫ t in δ..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
      forwardMarginalGeneral Q T p₀ t x * Q t y x) =
      ∫ t in δ..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, p t x * Q t y x :=
    intervalIntegral.integral_congr fun t ht ↦ by
      simp only [hp_eq t ⟨hδ0.trans (uIcc_of_le hδT ▸ ht).1, (uIcc_of_le hδT ▸ ht).2⟩]
  rw [hwsm_eq, hflux_eq] at herr
  have htermI : |∑ x : Fin d → S, (p T x - uniformBaseDist S d x) *
        adjointBackwardSolIcc Q sTil δ T ψ T x| ≤
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t)) :=
    (abs_termI_le_two_mul_norm_mul_tvDistVec hδT hint_rev_Icc (p T) (uniformBaseDist S d) ψ).trans
      (mul_le_mul_of_nonneg_left (tvDistVec_forwardMarginal_uniform_le d hT hnn hint_β hp₀)
        (by positivity))
  have hflux_le := uniform_flux_integral_Icc_le d hδ0 hδT hnn hint_β hp₀
  have htermII : |∫ t in δ..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        forwardMarginalGeneral Q T p₀ t x * (adjointBackwardSolIcc Q sTil δ T ψ t y -
          adjointBackwardSolIcc Q sTil δ T ψ t x) * Q t y x *
          (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * (Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (wsmLossIcc Q p s sTil δ T)) := by
    calc |∫ t in δ..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
            forwardMarginalGeneral Q T p₀ t x * (adjointBackwardSolIcc Q sTil δ T ψ t y -
              adjointBackwardSolIcc Q sTil δ T ψ t x) * Q t y x *
              (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)|
        ≤ 2 * ‖ψ‖ * Real.sqrt (∫ t in δ..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
            p t x * Q t y x) * Real.sqrt 2 * Real.sqrt (wsmLossIcc Q p s sTil δ T) := herr
      _ ≤ 2 * ‖ψ‖ * Real.sqrt ((d : ℝ) * ∫ t in (0 : ℝ)..T, β t) * Real.sqrt 2 *
            Real.sqrt (wsmLossIcc Q p s sTil δ T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hflux_le) (by positivity))
            (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = 2 * ‖ψ‖ * ((Real.sqrt 2 * Real.sqrt d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
            Real.sqrt (wsmLossIcc Q p s sTil δ T)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d)]; ring
      _ = 2 * ‖ψ‖ * (Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
            Real.sqrt (wsmLossIcc Q p s sTil δ T)) := by
          rw [← Real.sqrt_mul zero_le_two]
  rw [hdual]
  exact (abs_add_le _ _).trans ((add_le_add htermI htermII).trans_eq (by ring))

/-- Early-stopping WSM IPM convergence bound under uniform transition for sup-norm bounded test
classes (`Corollary 3.3`, Case 2(b)). -/
theorem ipmDist_early_stopped_uniform_wsm_le (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x,
      forwardMarginal (uniformTokGenerator S) d β T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        uniformRateMatrix S d β t y x *
          (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y - sTil t x y) ^ 2)
      volume δ T) {Psi : Set ((Fin d → S) → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi)
    (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ) ≤
      2 * C_Psi * ((d : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
        (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (wsmLossIcc (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
          sTil δ T)) :=
  ipmDist_early_stopped_of_weak_bound hC hPsi (by positivity)
    (tvDistVec_forwardMarginal_uniform_early_stop_le d hδ0 hδT hnn hint_β hp₀)
    (abs_expectation_sub_uniform_wsm_Icc_truncated_le d hδ0 hδT hnn hint_β hp₀ hsTil_meas hsTil_nn
      hint_rev_Icc hwsm_int)

/-- Oscillation-centered early-stopping WSM IPM convergence bound under uniform transition
(`Corollary 3.3`, Case 2(b)). -/
theorem ipmDist_early_stopped_uniform_wsm_of_osc_le (d : ℕ) {β : ℝ → ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x,
      forwardMarginal (uniformTokGenerator S) d β T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        uniformRateMatrix S d β t y x *
          (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y - sTil t x y) ^ 2)
      volume δ T) {Psi : Set ((Fin d → S) → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi)
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ) ≤
      2 * C_Psi * ((d : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
        (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (wsmLossIcc (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
          sTil δ T)) :=
  ipmDist_early_stopped_of_osc_of_weak_bound hp₀
    (isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d (hδ0.trans hδT)
      hint_β hp₀ hδ0)
    (isProbDist_approxReverseMarginalIcc (isProbDist_uniformBaseDist S d) hint_rev_Icc hδT)
    hC hPsi (by positivity)
    (tvDistVec_forwardMarginal_uniform_early_stop_le d hδ0 hδT hnn hint_β hp₀)
    (abs_expectation_sub_uniform_wsm_Icc_truncated_le d hδ0 hδT hnn hint_β hp₀ hsTil_meas hsTil_nn
      hint_rev_Icc hwsm_int)

end UniformWSMEarlyStoppingCor

/-! ### 5. Cases 3(a) and 3(b) — General rate with exit rate `μ^out` and entrance rate `μ^in` -/

section GeneralEarlyStoppingCor

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Truncated `[δ, T]` general-rate score-entropy weak-error bound in terms of the integrated
expected exit rate. -/
theorem abs_expectation_sub_general_se_Icc_truncated_le {Q : ℝ → Matrix Ω Ω ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (pBase : Ω → ℝ) {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Ω, x ≠ y →
      0 < forwardMarginalGeneral Q T p₀ t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)) (ψ : Ω → ℝ) :
    |∑ x, forwardMarginalGeneral Q T p₀ δ x * ψ x -
        ∑ x, approxReverseMarginalIcc Q sTil δ T pBase δ x * ψ x| ≤
      2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω,
            forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
          Real.sqrt (seLossIcc Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T +
            (2 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T)) := by
  let p := forwardMarginalGeneral Q T p₀
  let s := fun t ↦ discreteScore (p t)
  have hT : 0 ≤ T := hδ0.trans hδT
  have hdual := expectation_sub_approxReverseMarginalGeneralIcc_eq hδ0 hδT hQ_gen hQ_int hp₀ pBase ψ
    sTil hsTil_nn hint_rev_Icc
  have herr := abs_integral_error_le_exitRate_se_Icc hδ0 hδT hQ_gen hQ_int hp₀ hsTil_meas
    hint_rev_Icc hsTil_bdd ψ
  have hexit_le := integral_exitRate_Icc_le hδ0 hδT hQ_gen hQ_int
    (fun t ht ↦ isProbDist_forwardMarginalGeneral hQ_int hp₀ ht.1)
    (fun x ↦ (continuousOn_forwardMarginalGeneral hT hQ_int p₀ x).aestronglyMeasurable
      measurableSet_Icc)
  have hloss : 2 * seLossIcc Q p s sTil δ T +
      (4 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q p s sTil δ T =
      2 * (seLossIcc Q p s sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q p s sTil δ T) := by ring
  have htermI := abs_termI_le_two_mul_norm_mul_tvDistVec hδT hint_rev_Icc (p T) pBase ψ
  have htermII : |∫ t in δ..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, p t x *
        (adjointBackwardSolIcc Q sTil δ T ψ t y - adjointBackwardSolIcc Q sTil δ T ψ t x) *
        Q t y x * (s t x y - sTil t x y)| ≤
      2 * ‖ψ‖ * (Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω, p t x * exitRate (Q t) x) *
        Real.sqrt (seLossIcc Q p s sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q p s sTil δ T)) := by
    calc |∫ t in δ..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, p t x *
            (adjointBackwardSolIcc Q sTil δ T ψ t y - adjointBackwardSolIcc Q sTil δ T ψ t x) *
            Q t y x * (s t x y - sTil t x y)|
        ≤ 2 * ‖ψ‖ * Real.sqrt (∫ t in δ..T, ∑ x : Ω, p t x * exitRate (Q t) x) *
            Real.sqrt (2 * seLossIcc Q p s sTil δ T +
              (4 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q p s sTil δ T) := herr
      _ ≤ 2 * ‖ψ‖ * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω, p t x * exitRate (Q t) x) *
            Real.sqrt (2 * (seLossIcc Q p s sTil δ T +
              (2 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q p s sTil δ T)) := by
          rw [← hloss]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexit_le) (by positivity))
            (Real.sqrt_nonneg _)
      _ = 2 * ‖ψ‖ * (Real.sqrt 2 *
            Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω, p t x * exitRate (Q t) x) *
            Real.sqrt (seLossIcc Q p s sTil δ T +
              (2 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q p s sTil δ T)) := by
          rw [Real.sqrt_mul zero_le_two]; ring
  rw [hdual]
  exact (abs_add_le _ _).trans ((add_le_add htermI htermII).trans_eq (by ring))

/-- Early-stopping score-entropy IPM convergence bound for general rates with exit rate `μ^out`
for sup-norm bounded test classes (`Corollary 3.3`, Case 3(a)). -/
theorem ipmDist_early_stopped_general_se_le {Q : ℝ → Matrix Ω Ω ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (pBase : Ω → ℝ) {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Ω, x ≠ y →
      0 < forwardMarginalGeneral Q T p₀ t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2))
    {Psi : Set (Ω → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi) (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginalIcc Q sTil δ T pBase δ) ≤
      2 * C_Psi * (ProbabilityTheory.tvDistVec p₀ (forwardMarginalGeneral Q T p₀ δ) +
        ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω,
            forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
          Real.sqrt (seLossIcc Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T +
            (2 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T)) :=
  ipmDist_early_stopped_of_weak_bound hC hPsi
    (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity)) le_rfl
    (abs_expectation_sub_general_se_Icc_truncated_le hδ0 hδT hQ_gen hQ_int hp₀ pBase hsTil_meas
      hsTil_nn hint_rev_Icc hsTil_bdd)

/-- Oscillation-centered early-stopping score-entropy IPM convergence bound for general rates with
exit rate `μ^out` (`Corollary 3.3`, Case 3(a)). -/
theorem ipmDist_early_stopped_general_se_of_osc_le {Q : ℝ → Matrix Ω Ω ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ pBase : Ω → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (hpBase : ProbabilityTheory.IsProbDist pBase)
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Ω, x ≠ y →
      0 < forwardMarginalGeneral Q T p₀ t x * Q t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2))
    {Psi : Set (Ω → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi)
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginalIcc Q sTil δ T pBase δ) ≤
      2 * C_Psi * (ProbabilityTheory.tvDistVec p₀ (forwardMarginalGeneral Q T p₀ δ) +
        ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω,
            forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
          Real.sqrt (seLossIcc Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T +
            (2 / 3 : ℝ) * cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T)) :=
  ipmDist_early_stopped_of_osc_of_weak_bound hp₀
    (isProbDist_forwardMarginalGeneral hQ_int hp₀ hδ0)
    (isProbDist_approxReverseMarginalIcc hpBase hint_rev_Icc hδT)
    hC hPsi (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity)) le_rfl
    (abs_expectation_sub_general_se_Icc_truncated_le hδ0 hδT hQ_gen hQ_int hp₀ pBase hsTil_meas
      hsTil_nn hint_rev_Icc hsTil_bdd)

/-- Truncated `[δ, T]` general-rate WSM weak-error bound in terms of the integrated expected
entrance rate. -/
theorem abs_expectation_sub_general_wsm_Icc_truncated_le {Q : ℝ → Matrix Ω Ω ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (pBase : Ω → ℝ) {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x : Ω,
      forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
      volume δ T) (ψ : Ω → ℝ) :
    |∑ x, forwardMarginalGeneral Q T p₀ δ x * ψ x -
        ∑ x, approxReverseMarginalIcc Q sTil δ T pBase δ x * ψ x| ≤
      2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω,
            forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) *
          Real.sqrt (wsmLossIcc Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T)) := by
  let p := forwardMarginalGeneral Q T p₀
  let s := fun t ↦ discreteScore (p t)
  have hT : 0 ≤ T := hδ0.trans hδT
  have hdual := expectation_sub_approxReverseMarginalGeneralIcc_eq hδ0 hδT hQ_gen hQ_int hp₀ pBase ψ
    sTil hsTil_nn hint_rev_Icc
  have herr := abs_integral_error_le_entranceRate_wsm_Icc hδ0 hδT hQ_gen hQ_int hp₀ hsTil_meas
    hint_rev_Icc hwsm_int ψ
  have hent_le := integral_entranceRate_Icc_le hδ0 hδT hQ_gen hQ_int
    (fun t ht ↦ isProbDist_forwardMarginalGeneral hQ_int hp₀ ht.1)
    (fun x ↦ (continuousOn_forwardMarginalGeneral hT hQ_int p₀ x).aestronglyMeasurable
      measurableSet_Icc)
  have htermI := abs_termI_le_two_mul_norm_mul_tvDistVec hδT hint_rev_Icc (p T) pBase ψ
  have htermII : |∫ t in δ..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, p t x *
        (adjointBackwardSolIcc Q sTil δ T ψ t y - adjointBackwardSolIcc Q sTil δ T ψ t x) *
        Q t y x * (s t x y - sTil t x y)| ≤
      2 * ‖ψ‖ * (Real.sqrt 2 *
        Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω, p t x * entranceRate (Q t) x) *
        Real.sqrt (wsmLossIcc Q p s sTil δ T)) := by
    calc |∫ t in δ..T, ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, p t x *
            (adjointBackwardSolIcc Q sTil δ T ψ t y - adjointBackwardSolIcc Q sTil δ T ψ t x) *
            Q t y x * (s t x y - sTil t x y)|
        ≤ 2 * ‖ψ‖ * Real.sqrt (∫ t in δ..T, ∑ x : Ω, p t x * entranceRate (Q t) x) *
            Real.sqrt 2 * Real.sqrt (wsmLossIcc Q p s sTil δ T) := herr
      _ ≤ 2 * ‖ψ‖ * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω, p t x * entranceRate (Q t) x) *
            Real.sqrt 2 * Real.sqrt (wsmLossIcc Q p s sTil δ T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hent_le) (by positivity))
            (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = 2 * ‖ψ‖ * (Real.sqrt 2 *
            Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω, p t x * entranceRate (Q t) x) *
            Real.sqrt (wsmLossIcc Q p s sTil δ T)) := by ring
  rw [hdual]
  exact (abs_add_le _ _).trans ((add_le_add htermI htermII).trans_eq (by ring))

/-- Early-stopping WSM IPM convergence bound for general rates with entrance rate `μ^in` for
sup-norm bounded test classes (`Corollary 3.3`, Case 3(b)). -/
theorem ipmDist_early_stopped_general_wsm_le {Q : ℝ → Matrix Ω Ω ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (pBase : Ω → ℝ) {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x : Ω,
      forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
      volume δ T) {Psi : Set (Ω → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi)
    (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginalIcc Q sTil δ T pBase δ) ≤
      2 * C_Psi * (ProbabilityTheory.tvDistVec p₀ (forwardMarginalGeneral Q T p₀ δ) +
        ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω,
            forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) *
          Real.sqrt (wsmLossIcc Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T)) :=
  ipmDist_early_stopped_of_weak_bound hC hPsi
    (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity)) le_rfl
    (abs_expectation_sub_general_wsm_Icc_truncated_le hδ0 hδT hQ_gen hQ_int hp₀ pBase hsTil_meas
      hsTil_nn hint_rev_Icc hwsm_int)

/-- Oscillation-centered early-stopping WSM IPM convergence bound for general rates with entrance
rate `μ^in` (`Corollary 3.3`, Case 3(b)). -/
theorem ipmDist_early_stopped_general_wsm_of_osc_le {Q : ℝ → Matrix Ω Ω ℝ} {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator)
    (hQ_int : IsIntegrableRateMatrix Q T) {p₀ pBase : Ω → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (hpBase : ProbabilityTheory.IsProbDist pBase)
    {sTil : ℝ → Ω → Ω → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T))
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x : Ω,
      forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
      volume δ T) {Psi : Set (Ω → ℝ)} {C_Psi : ℝ} (hC : 0 ≤ C_Psi)
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginalIcc Q sTil δ T pBase δ) ≤
      2 * C_Psi * (ProbabilityTheory.tvDistVec p₀ (forwardMarginalGeneral Q T p₀ δ) +
        ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Ω,
            forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) *
          Real.sqrt (wsmLossIcc Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil δ T)) :=
  ipmDist_early_stopped_of_osc_of_weak_bound hp₀
    (isProbDist_forwardMarginalGeneral hQ_int hp₀ hδ0)
    (isProbDist_approxReverseMarginalIcc hpBase hint_rev_Icc hδT)
    hC hPsi (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity)) le_rfl
    (abs_expectation_sub_general_wsm_Icc_truncated_le hδ0 hδT hQ_gen hQ_int hp₀ pBase hsTil_meas
      hsTil_nn hint_rev_Icc hwsm_int)

end GeneralEarlyStoppingCor

/-! ### 6. Joint intended-domain non-vacuity witnesses for `Corollary 3.3` -/

section EarlyStoppingNonVacuity

private lemma forwardMarginal_masked_unit_pos {S : Type*} [Fintype S] [DecidableEq S] (m : S)
    (d : ℕ) {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (hp₀_pos : ∀ x, 0 < p₀ x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin d → S) :
    0 < forwardMarginal (maskedTokGenerator S m) d (fun _ ↦ 1) 1 p₀ t x := by
  rw [forwardMarginal_eq_sum_prod (isMarkovGenerator_maskedTokGenerator m)
    (maskedTokGenerator_mul_self m) d zero_le_one (fun _ _ ↦ zero_le_one) intervalIntegrable_const
    ht.1 ht.2]
  let c : ℝ := 1 - Real.exp (-∫ u in (0 : ℝ)..t, (1 : ℝ))
  have hint_t : ∫ u in (0 : ℝ)..t, (1 : ℝ) = t := by simp
  have hc0 : 0 ≤ c := by
    dsimp only [c]; rw [hint_t]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  have hc1 : 0 < 1 - c := by
    dsimp only [c]; rw [hint_t, sub_sub_cancel]; exact Real.exp_pos _
  have hentry_nn (u v : S) : 0 ≤ (1 + c • maskedTokGenerator S m) u v := by
    rw [one_add_smul_maskedTokGenerator_apply]; split_ifs <;> linarith
  have hdiag_pos (i : Fin d) : 0 < (1 + c • maskedTokGenerator S m) (x i) (x i) := by
    rw [one_add_smul_maskedTokGenerator_apply]; simp only [↓reduceIte]; split_ifs <;> linarith
  exact lt_of_lt_of_le (mul_pos (hp₀_pos x) (Finset.prod_pos fun i _ ↦ hdiag_pos i))
    (Finset.single_le_sum (f := fun x₀ ↦ p₀ x₀ *
        ∏ i : Fin d, (1 + c • maskedTokGenerator S m) (x₀ i) (x i))
      (fun x₀ _ ↦ mul_nonneg (hp₀.nonneg x₀) (Finset.prod_nonneg fun _ _ ↦ hentry_nn _ _))
      (Finset.mem_univ x))

/-- Joint intended-domain non-vacuity of `Corollary 3.3` (Case 1, masked rate) on
`Fin 2 → Fin 3` with `δ = 1 / 10`, `T = 1`, `β ≡ 1`, and non-exact score `sTil = (5 / 4) • s`. -/
theorem joint_nonvacuity_cor_ES_masked :
    let δ : ℝ := 1 / 10
    let T : ℝ := 1
    let p₀ : (Fin 2 → Fin 3) → ℝ := uniformBaseDist (Fin 3) 2
    let β : ℝ → ℝ := fun _ ↦ 1
    let Q := maskedRateMatrix (0 : Fin 3) 2 β
    let p := forwardMarginal (maskedTokGenerator (Fin 3) 0) 2 β T p₀
    let s := fun t ↦ discreteScore (p t)
    let sTil := fun t x y ↦ (5 / 4 : ℝ) * s t x y
    0 < δ ∧ δ < T ∧ ProbabilityTheory.IsProbDist p₀ ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T))) ∧
      (∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y) ∧
      (∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T)) ∧
      (∀ t ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
        sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2)) ∧
      sTil δ (fun _ ↦ 0) (fun _ ↦ 1) ≠ s δ (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ∀ (Psi : Set ((Fin 2 → Fin 3) → ℝ)) (C_Psi : ℝ), 0 ≤ C_Psi → (∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) →
        ipmDist Psi p₀ (approxReverseMarginalIcc Q sTil δ T (maskedBaseDist 0 2) δ) ≤
          2 * C_Psi * ((2 : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
            (2 : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
            Real.sqrt (2 * (2 : ℕ)) *
              Real.sqrt (∫ t in (0 : ℝ)..T, β t * (1 - p t (allMaskSeq 0 2))) *
              Real.sqrt (seLossIcc Q p s sTil δ T +
                (2 / 3 : ℝ) * cubicRemainderLossIcc 0 2 β p s sTil δ T)) := by
  intro δ T p₀ β Q p s sTil
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hδT_lt : δ < T := by norm_num [δ, T]
  have hδ0 : 0 ≤ δ := hδ_pos.le
  have hδT : δ ≤ T := hδT_lt.le
  have hT : 0 ≤ T := zero_le_one
  have hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t := fun _ _ ↦ zero_le_one
  have hint_β : IntervalIntegrable β volume 0 T := intervalIntegrable_const
  have hp₀ : ProbabilityTheory.IsProbDist p₀ := isProbDist_uniformBaseDist (Fin 3) 2
  have hp_pos (t : ℝ) (ht : t ∈ Icc δ T) (x : Fin 2 → Fin 3) : 0 < p t x :=
    forwardMarginal_masked_unit_pos 0 2 hp₀ (fun _ ↦ by simp [p₀]) ⟨hδ0.trans ht.1, ht.2⟩ x
  have hp_cont (z : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ p t z) (Icc δ T) :=
    (continuousOn_forwardMarginal (isMarkovGenerator_maskedTokGenerator 0) 2 hT hint_β p₀ z).mono
      (Icc_subset_Icc_left hδ0)
  have hsTil_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ sTil t x y) (Icc δ T) := by
    simp_rw [sTil, s, discreteScore_apply]
    exact continuousOn_const.mul ((hp_cont y).div (hp_cont x) fun t ht ↦ (hp_pos t ht x).ne')
  have hsTil_meas (x y : Fin 2 → Fin 3) :
      AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)) :=
    (hsTil_cont x y).aestronglyMeasurable measurableSet_Icc
  have hs_pos (t : ℝ) (ht : t ∈ Icc δ T) (x y : Fin 2 → Fin 3) : 0 < s t x y := by
    dsimp only [s]; rw [discreteScore_apply]; exact div_pos (hp_pos t ht y) (hp_pos t ht x)
  have hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 ≤ sTil t x y :=
    fun t ht x y _ ↦ mul_nonneg (by norm_num) (hs_pos t ht x y).le
  have hint_rev_Icc : ∀ x y : Fin 2 → Fin 3, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T) := fun x y hxy ↦ by
    simp_rw [approxRevGen_of_ne Q sTil _ hxy]
    exact ((hsTil_cont x y).mul (by
      dsimp only [Q]; simp_rw [maskedRateMatrix_apply, β, one_mul]; exact continuousOn_const
      )).integrableOn_Icc
  have hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2) := fun t ht x y _ _ ↦ by
    have hsp := (hs_pos t ht x y).le; dsimp only [sTil]; exact ⟨by linarith, by linarith⟩
  have hne_δ : sTil δ (fun _ ↦ 0) (fun _ ↦ 1) ≠ s δ (fun _ ↦ 0) (fun _ ↦ 1) := by
    have hpos := hs_pos δ ⟨le_rfl, hδT⟩ (fun _ ↦ 0) (fun _ ↦ 1)
    dsimp only [sTil]; linarith
  exact ⟨hδ_pos, hδT_lt, hp₀, hsTil_meas, hsTil_nn, hint_rev_Icc, hsTil_bdd, hne_δ,
    fun _ _ hC hPsi ↦ ipmDist_early_stopped_masked_le (0 : Fin 3) 2 hδ0 hδT hnn hint_β hp₀
      hsTil_meas hsTil_nn hint_rev_Icc hsTil_bdd hC hPsi⟩

/-- Joint intended-domain non-vacuity of `Corollary 3.3` (Cases 2(a) and 2(b), uniform rate)
on `Fin 2 → Fin 3` with singular point-mass clean data `p₀` (vanishing off `0`), `δ = 1 / 10`,
`T = 1`, `β ≡ 1`, and non-exact score `sTil = (5 / 4) • s`. -/
theorem joint_nonvacuity_cor_ES_uniform :
    let δ : ℝ := 1 / 10
    let T : ℝ := 1
    let p₀ : (Fin 2 → Fin 3) → ℝ := fun x ↦ if x = (fun _ ↦ 0) then 1 else 0
    let β : ℝ → ℝ := fun _ ↦ 1
    let Q := uniformRateMatrix (Fin 3) 2 β
    let p := forwardMarginal (uniformTokGenerator (Fin 3)) 2 β T p₀
    let s := fun t ↦ discreteScore (p t)
    let sTil := fun t x y ↦ (5 / 4 : ℝ) * s t x y
    0 < δ ∧ δ < T ∧ ProbabilityTheory.IsProbDist p₀ ∧ p₀ (fun _ ↦ 1) = 0 ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T))) ∧
      (∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y) ∧
      (∀ x y, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T)) ∧
      (∀ t ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
        sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2)) ∧
      IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (s t x y - sTil t x y) ^ 2) volume δ T ∧
      sTil δ (fun _ ↦ 0) (fun _ ↦ 1) ≠ s δ (fun _ ↦ 0) (fun _ ↦ 1) ∧
      (∀ (Psi : Set ((Fin 2 → Fin 3) → ℝ)) (C_Psi : ℝ), 0 ≤ C_Psi → (∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) →
        ipmDist Psi p₀ (approxReverseMarginalIcc Q sTil δ T (uniformBaseDist (Fin 3) 2) δ) ≤
          2 * C_Psi * ((2 : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
            (2 : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
            Real.sqrt (2 * (2 : ℕ)) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
              Real.sqrt (seLossIcc Q p s sTil δ T +
                (2 / 3 : ℝ) * cubicRemainderLossUniformIcc (Fin 3) 2 β p s sTil δ T))) ∧
      ∀ (Psi : Set ((Fin 2 → Fin 3) → ℝ)) (C_Psi : ℝ), 0 ≤ C_Psi → (∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) →
        ipmDist Psi p₀ (approxReverseMarginalIcc Q sTil δ T (uniformBaseDist (Fin 3) 2) δ) ≤
          2 * C_Psi * ((2 : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
            (2 : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
            Real.sqrt (2 * (2 : ℕ)) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
              Real.sqrt (wsmLossIcc Q p s sTil δ T)) := by
  intro δ T p₀ β Q p s sTil
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hδT_lt : δ < T := by norm_num [δ, T]
  have hδ0 : 0 ≤ δ := hδ_pos.le
  have hδT : δ ≤ T := hδT_lt.le
  have hT : 0 ≤ T := zero_le_one
  have hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t := fun _ _ ↦ zero_le_one
  have hint_β : IntervalIntegrable β volume 0 T := intervalIntegrable_const
  have hp₀ : ProbabilityTheory.IsProbDist p₀ := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ by dsimp only [p₀]; split_ifs <;> norm_num, ?_⟩
    simp [p₀]
  have hp₀_sing : p₀ (fun _ ↦ 1) = 0 := by
    dsimp only [p₀]
    exact ite_eq_right_iff.mpr fun h ↦ by have := congrFun h 0; simp at this
  have hp_pos (t : ℝ) (ht : t ∈ Icc δ T) (x : Fin 2 → Fin 3) : 0 < p t x := by
    dsimp only [p]
    rw [forwardMarginal_eq_sum_prod isMarkovGenerator_uniformTokGenerator
      uniformTokGenerator_mul_self 2 hT hnn hint_β (hδ0.trans ht.1) ht.2]
    let c : ℝ := 1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)
    have hint_t : ∫ u in (0 : ℝ)..t, β u = t := by simp [β]
    have hc_pos : 0 < c := by
      dsimp only [c]; rw [hint_t]
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hδ_pos, ht.1]))
    have hc_lt1 : c < 1 := by
      dsimp only [c]; rw [hint_t]; linarith [Real.exp_pos (-t)]
    have hterm_eq : (∑ x₀ : Fin 2 → Fin 3, p₀ x₀ *
        ∏ i : Fin 2, (1 + c • uniformTokGenerator (Fin 3)) (x₀ i) (x i)) =
        ∏ i : Fin 2, (1 + c • uniformTokGenerator (Fin 3)) 0 (x i) := by
      simp [p₀]
    rw [hterm_eq]
    refine Finset.prod_pos fun i _ ↦ ?_
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      uniformTokGenerator_apply]
    split_ifs <;> norm_num <;> linarith
  have hp_cont (z : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ p t z) (Icc δ T) :=
    (continuousOn_forwardMarginal isMarkovGenerator_uniformTokGenerator 2 hT hint_β p₀ z).mono
      (Icc_subset_Icc_left hδ0)
  have hs_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ s t x y) (Icc δ T) := by
    simp_rw [s, discreteScore_apply]
    exact (hp_cont y).div (hp_cont x) fun t ht ↦ (hp_pos t ht x).ne'
  have hsTil_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ sTil t x y) (Icc δ T) :=
    continuousOn_const.mul (hs_cont x y)
  have hQ_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ Q t x y) (Icc δ T) := by
    dsimp only [Q]; simp_rw [uniformRateMatrix_apply, β, one_mul]; exact continuousOn_const
  have hsTil_meas (x y : Fin 2 → Fin 3) :
      AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)) :=
    (hsTil_cont x y).aestronglyMeasurable measurableSet_Icc
  have hs_pos (t : ℝ) (ht : t ∈ Icc δ T) (x y : Fin 2 → Fin 3) : 0 < s t x y := by
    dsimp only [s]; rw [discreteScore_apply]; exact div_pos (hp_pos t ht y) (hp_pos t ht x)
  have hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 ≤ sTil t x y :=
    fun t ht x y _ ↦ mul_nonneg (by norm_num) (hs_pos t ht x y).le
  have hint_rev_Icc : ∀ x y : Fin 2 → Fin 3, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc δ T) := fun x y hxy ↦ by
    simp_rw [approxRevGen_of_ne Q sTil _ hxy]
    exact ((hsTil_cont x y).mul (hQ_cont y x)).integrableOn_Icc
  have hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2) := fun t ht x y _ _ ↦ by
    have hsp := (hs_pos t ht x y).le; dsimp only [sTil]; exact ⟨by linarith, by linarith⟩
  have hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x, p t x *
      ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2) volume δ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hδT]
    refine (integrable_finsetSum _ fun x _ ↦ ?_).const_mul (1 / 2 : ℝ)
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun y _ ↦ ((hp_cont x).mul ((hQ_cont y x).mul
      (((hs_cont x y).sub (hsTil_cont x y)).pow 2))).integrableOn_Icc
  have hne_δ : sTil δ (fun _ ↦ 0) (fun _ ↦ 1) ≠ s δ (fun _ ↦ 0) (fun _ ↦ 1) := by
    have hpos := hs_pos δ ⟨le_rfl, hδT⟩ (fun _ ↦ 0) (fun _ ↦ 1)
    dsimp only [sTil]; linarith
  exact ⟨hδ_pos, hδT_lt, hp₀, hp₀_sing, hsTil_meas, hsTil_nn, hint_rev_Icc, hsTil_bdd, hwsm_int,
    hne_δ,
    fun _ _ hC hPsi ↦ ipmDist_early_stopped_uniform_se_le 2 hδ0 hδT hnn hint_β hp₀ hsTil_meas
      hsTil_nn hint_rev_Icc hsTil_bdd hC hPsi,
    fun _ _ hC hPsi ↦ ipmDist_early_stopped_uniform_wsm_le 2 hδ0 hδT hnn hint_β hp₀ hsTil_meas
      hsTil_nn hint_rev_Icc hwsm_int hC hPsi⟩

end EarlyStoppingNonVacuity

end Papers.arxiv_2605_17232
