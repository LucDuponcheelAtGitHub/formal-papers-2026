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

public import Papers.arxiv_2605_17232.Adjoint
public import Papers.arxiv_2605_17232.TrainingLosses

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2605_17232.GeneralRateLosses

/-!
# Vocabulary-Size-Independent Masked and Base IPM Convergence Bounds

Rate-matrix integrability equivalences, centering shift principle, and
vocabulary-size-independent masked and uniform TV-prior expectation bounds
for `arXiv:2605.17232v5` derived via the general-rate error bounds in `GeneralRateLosses` under
standard Lean axioms.

## Main results

* `Assumption 1` (`main.tex:266-270`):
  `isIntegrableRateMatrix_maskedRateMatrix_of_intervalIntegrable`,
  `isIntegrableRateMatrix_maskedRateMatrix_iff`,
  `isIntegrableRateMatrix_uniformRateMatrix_of_intervalIntegrable`,
  `isIntegrableRateMatrix_uniformRateMatrix_iff`,
  `integrableOn_approxRevGen_of_isIntegrableRateMatrix`.
* `Lemma 3.2` (`main.tex:366-388`), `Appendix D.1` (`main.tex:762`):
  `abs_expectation_sub_le_of_osc`, `abs_expectation_sub_masked_tv_le`,
  `abs_expectation_sub_masked_le`, `abs_expectation_sub_masked_early_stopped_le`,
  `abs_expectation_sub_masked_centered_le`, `abs_expectation_sub_uniform_tv_le`.

## References

* `main.tex` (`arXiv:2605.17232v5`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

section RateMatrixIntegrability

/-- Interval integrability of `β` on `[0, T]` implies `IsIntegrableRateMatrix` for
`maskedRateMatrix m d β`. -/
theorem isIntegrableRateMatrix_maskedRateMatrix_of_intervalIntegrable {S : Type*} [DecidableEq S]
    (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hint : IntervalIntegrable β volume 0 T) :
    IsIntegrableRateMatrix (maskedRateMatrix m d β) T := by
  rw [isIntegrableRateMatrix_iff]; intro x y; simp_rw [maskedRateMatrix_apply]
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint).mul_const _

/-- When `0 < d` and `∃ v : S, v ≠ m`, `IsIntegrableRateMatrix (maskedRateMatrix m d β) T` is
equivalent to `IntervalIntegrable β volume 0 T`. -/
theorem isIntegrableRateMatrix_maskedRateMatrix_iff {S : Type*} [DecidableEq S] (m : S) {d : ℕ}
    {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hS : ∃ v : S, v ≠ m) :
    IsIntegrableRateMatrix (maskedRateMatrix m d β) T ↔ IntervalIntegrable β volume 0 T := by
  refine ⟨fun h ↦ ?_, isIntegrableRateMatrix_maskedRateMatrix_of_intervalIntegrable m d hT⟩
  obtain ⟨v, hvm⟩ := hS; let x : Fin d → S := fun _ ↦ v
  have hgen : productTokGenerator (maskedTokGenerator S m) d x (Function.update x ⟨0, hd⟩ m) = 1 :=
    by rw [productTokGenerator_update_ne _ _ x ⟨0, hd⟩ hvm.symm, maskedTokGenerator_apply]
       simp [x, hvm]
  have hint_xy := (isIntegrableRateMatrix_iff _ _).mp h x (Function.update x ⟨0, hd⟩ m)
  simp_rw [maskedRateMatrix_apply, hgen, mul_one] at hint_xy
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hint_xy

/-- Interval integrability of `β` on `[0, T]` implies `IsIntegrableRateMatrix` for
`uniformRateMatrix S d β`. -/
theorem isIntegrableRateMatrix_uniformRateMatrix_of_intervalIntegrable {S : Type*} [Fintype S]
    [DecidableEq S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) :
    IsIntegrableRateMatrix (uniformRateMatrix S d β) T := by
  rw [isIntegrableRateMatrix_iff]; intro x y; simp_rw [uniformRateMatrix_apply]
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint).mul_const _

/-- On a nontrivial vocabulary `S` with `0 < d`, `IsIntegrableRateMatrix (uniformRateMatrix S d β)
T` is equivalent to `IntervalIntegrable β volume 0 T`. -/
theorem isIntegrableRateMatrix_uniformRateMatrix_iff {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] {d : ℕ} {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hd : 0 < d) :
    IsIntegrableRateMatrix (uniformRateMatrix S d β) T ↔ IntervalIntegrable β volume 0 T := by
  refine ⟨fun h ↦ ?_, isIntegrableRateMatrix_uniformRateMatrix_of_intervalIntegrable d hT⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne S
  let x : Fin d → S := fun _ ↦ u; let y : Fin d → S := Function.update x ⟨0, hd⟩ v
  have hs : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hgen : productTokGenerator (uniformTokGenerator S) d x y = (Fintype.card S : ℝ)⁻¹ := by
    rw [productTokGenerator_update_ne _ _ x ⟨0, hd⟩ huv.symm, uniformTokGenerator_apply]
    simp [x, huv]
  have hint_xy := ((isIntegrableRateMatrix_iff _ _).mp h x y).mul_const (Fintype.card S : ℝ)
  have heq : (fun t ↦ uniformRateMatrix S d β t x y * (Fintype.card S : ℝ)) = β := by
    ext t; rw [uniformRateMatrix_apply, hgen, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  rw [heq] at hint_xy; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hint_xy

/-- Off-diagonal entrywise integrability of `approxRevGen Q sTil` on `[0, T]` extracted from
`IsIntegrableRateMatrix`. -/
theorem integrableOn_approxRevGen_of_isIntegrableRateMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {T : ℝ}
    (h : IsIntegrableRateMatrix (approxRevGen Q sTil) T) :
    ∀ x y : Ω, x ≠ y → IntegrableOn (fun t ↦ approxRevGen Q sTil t x y) (Icc 0 T) := by
  rw [isIntegrableRateMatrix_iff] at h; exact fun x y _ ↦ h x y

end RateMatrixIntegrability

section MainIPMBounds

/-- Centering shift principle converting a sup-norm expectation bound `2 * ‖φ‖ * B` between
probability distributions `p, q` into an oscillation bound `(M - m) * B` for `m ≤ ψ ≤ M`. -/
theorem abs_expectation_sub_le_of_osc {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) {B : ℝ} (hB : 0 ≤ B)
    (hsup : ∀ φ : Ω → ℝ, |∑ x, p x * φ x - ∑ x, q x * φ x| ≤ 2 * ‖φ‖ * B)
    {ψ : Ω → ℝ} {m M : ℝ} (hmM : m ≤ M) (hψ : ∀ x, m ≤ ψ x ∧ ψ x ≤ M) :
    |∑ x, p x * ψ x - ∑ x, q x * ψ x| ≤ (M - m) * B := by
  let φ : Ω → ℝ := fun x ↦ ψ x - (M + m) / 2
  have hshift : (∑ x, p x * ψ x - ∑ x, q x * ψ x) = ∑ x, p x * φ x - ∑ x, q x * φ x := by
    simp only [φ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, hq.sum_eq_one,
      one_mul]; ring
  have hnorm : ‖φ‖ ≤ (M - m) / 2 := (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun x ↦ by
    rw [Real.norm_eq_abs]; dsimp only [φ]
    exact abs_le.mpr ⟨by linarith [(hψ x).1], by linarith [(hψ x).2]⟩
  rw [hshift]; exact (hsup φ).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnorm zero_le_two) hB).trans_eq (by ring))

private lemma integral_subinterval_le {f : ℝ → ℝ} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hint : IntervalIntegrable f volume 0 T) (hnn : ∀ t ∈ Icc 0 t₀, 0 ≤ f t) :
    ∫ t in t₀..T, f t ≤ ∫ t in (0 : ℝ)..T, f t := by
  have hT := ht₀.trans ht₀T
  have h1 : IntervalIntegrable f volume 0 t₀ :=
    hint.mono_set (by rw [uIcc_of_le ht₀, uIcc_of_le hT]; exact Icc_subset_Icc_right ht₀T)
  have h2 : IntervalIntegrable f volume t₀ T :=
    hint.mono_set (by rw [uIcc_of_le ht₀T, uIcc_of_le hT]; exact Icc_subset_Icc_left ht₀)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..t₀, f t := intervalIntegral.integral_nonneg ht₀ hnn
  linarith

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma masked_flux_integral_Icc_le (m : S) (d : ℕ) {β : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    (∫ t in t₀..T, ∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y,
      maskedRateMatrix m d β t y x *
        forwardMarginalGeneral (maskedRateMatrix m d β) T p₀ t y) ≤
      (d : ℝ) * ∫ t in (0 : ℝ)..T, β t *
        (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d)) := by
  let Q := maskedRateMatrix m d β; let p := forwardMarginal (maskedTokGenerator S m) d β T p₀
  have hT : 0 ≤ T := ht₀.trans ht₀T
  have hQ_int : IsIntegrableRateMatrix Q T :=
    isIntegrableRateMatrix_maskedRateMatrix_of_intervalIntegrable m d hT hint_β
  have hp_eq (t : ℝ) (ht : t ∈ Icc 0 T) : forwardMarginalGeneral Q T p₀ t = p t := by
    dsimp only [Q, p]; rw [maskedRateMatrix_def]
    exact forwardMarginalGeneral_scaledProdGen_eq (isMarkovGenerator_maskedTokGenerator m) d hT
      hnn hint_β p₀ ht
  have hpt_le : ∀ t ∈ Icc t₀ T, (∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y,
      Q t y x * forwardMarginalGeneral Q T p₀ t y) ≤
      (d : ℝ) * (β t * (1 - p t (allMaskSeq m d))) := fun t ht ↦ by
    have ht0 : t ∈ Icc 0 T := ⟨ht₀.trans ht.1, ht.2⟩
    rw [hp_eq t ht0]
    have hpt := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT
      hint_β hp₀ ht0.1
    dsimp only [Q]
    rw [sum_maskedRateMatrix_eq_sum_successorFinset]
    have hsum_er : ∑ y ∈ Finset.univ.erase (allMaskSeq m d), p t y =
        1 - p t (allMaskSeq m d) := by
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
      Q t y x * forwardMarginalGeneral Q T p₀ t y) volume t₀ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T]
    refine integrable_finsetSum _ fun y _ ↦ integrable_finsetSum _ fun x _ ↦ ?_
    have hQ_int_xy : IntegrableOn (fun t ↦ Q t y x) (Icc t₀ T) :=
      ((isIntegrableRateMatrix_iff Q T).mp hQ_int y x).mono_set (Icc_subset_Icc_left ht₀)
    have hp_c := (continuousOn_forwardMarginalGeneral hT hQ_int p₀ y).mono
      (Icc_subset_Icc_left ht₀)
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hp_c.norm
    refine (hQ_int_xy.norm.const_mul (max M 0)).mono'
      (hQ_int_xy.aestronglyMeasurable.mul (hp_c.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM (mem_image_of_mem _ ht)).trans (le_max_left _ _))
      (norm_nonneg _)
  have hint_rhs_Icc : IntervalIntegrable
      (fun t ↦ (d : ℝ) * (β t * (1 - p t (allMaskSeq m d)))) volume t₀ T :=
    (hint_rhs0.mono_set (by
      rw [uIcc_of_le ht₀T, uIcc_of_le hT]; exact Icc_subset_Icc_left ht₀)).const_mul _
  calc (∫ t in t₀..T, ∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y,
          Q t y x * forwardMarginalGeneral Q T p₀ t y)
      ≤ ∫ t in t₀..T, (d : ℝ) * (β t * (1 - p t (allMaskSeq m d))) :=
          intervalIntegral.integral_mono_on ht₀T hint_lhs hint_rhs_Icc hpt_le
    _ = (d : ℝ) * ∫ t in t₀..T, β t * (1 - p t (allMaskSeq m d)) :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ (d : ℝ) * ∫ t in (0 : ℝ)..T, β t * (1 - p t (allMaskSeq m d)) :=
          mul_le_mul_of_nonneg_left (integral_subinterval_le ht₀ ht₀T hint_rhs0 fun t ht ↦
            mul_nonneg (hnn t ⟨ht.1, ht.2.trans ht₀T⟩) (sub_nonneg.mpr
              ((isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT
                hint_β hp₀ ht.1).le_one _))) (Nat.cast_nonneg d)

private lemma seLossIcc_masked_le_seLoss (m : S) (d : ℕ) {β : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)) :
    seLossIcc (maskedRateMatrix m d β) (forwardMarginal (maskedTokGenerator S m) d β T p₀)
        (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil t₀ T ≤
      seLoss (maskedRateMatrix m d β) (forwardMarginal (maskedTokGenerator S m) d β T p₀)
        (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T := by
  have hT : 0 ≤ T := ht₀.trans ht₀T
  rw [seLossIcc_def, seLoss_def]
  have hint_se := intervalIntegrable_se_masked m d hT hnn hint_β hp₀ hsTil_meas hsTil_bdd
  have h1 := hint_se.mono_set (by
    rw [uIcc_of_le ht₀, uIcc_of_le hT]; exact Icc_subset_Icc_right ht₀T)
  have h2 := hint_se.mono_set (by
    rw [uIcc_of_le ht₀T, uIcc_of_le hT]; exact Icc_subset_Icc_left ht₀)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have h0 : 0 ≤ seLossIcc (maskedRateMatrix m d β)
      (forwardMarginal (maskedTokGenerator S m) d β T p₀)
      (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil 0 t₀ :=
    seLossIcc_nonneg ht₀
      (fun t ht ↦ isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT
        hint_β hp₀ ht.1)
      (fun t ht x y hxy ↦ by
        rw [maskedRateMatrix_apply]
        exact mul_nonneg (hnn t ⟨ht.1, ht.2.trans ht₀T⟩)
          ((isMarkovGenerator_productTokGenerator
            (isMarkovGenerator_maskedTokGenerator m) d).offDiag hxy.symm))
      (fun t ht x y hxy hpos ↦ hsTil_bdd t ⟨ht.1, ht.2.trans ht₀T⟩ x y hxy hpos)
  rw [seLossIcc_def] at h0; linarith

private lemma cubicRemainderLossIcc_masked_le_full (m : S) (d : ℕ) {β : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)) :
    cubicRemainderLossIcc m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
        (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil t₀ T ≤
      cubicRemainderLoss m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
        (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T := by
  have hT : 0 ≤ T := ht₀.trans ht₀T
  rw [cubicRemainderLossIcc_def, cubicRemainderLoss_def]
  refine integral_subinterval_le ht₀ ht₀T
    (intervalIntegrable_cubicRemainder_masked m d hT hnn hint_β hp₀ hsTil_meas hsTil_bdd)
    fun t ht ↦ ?_
  have ht0 : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ht₀T⟩
  have hpt := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint_β
    hp₀ ht.1
  refine mul_nonneg (mul_nonneg (hnn t ht0) (sub_nonneg.mpr (hpt.le_one _)))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (by
      rw [condNonMaskDist_apply]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hpt.nonneg y) (sub_nonneg.mpr (hpt.le_one _)))
      (Finset.sum_nonneg fun x _ ↦ div_nonneg (pow_nonneg (abs_nonneg _) 3)
        (pow_nonneg (by
          rw [discreteScore_apply]; exact div_nonneg (hpt.nonneg y) (hpt.nonneg x)) 3)))

private lemma sqrt_prod_masked_le (d : ℕ) {a b A C D : ℝ}
    (ha : a ≤ (d : ℝ) * A) (hb : b ≤ 2 * C + (4 / 3 : ℝ) * D) :
    Real.sqrt a * Real.sqrt b ≤
      Real.sqrt (2 * d) * Real.sqrt A * Real.sqrt (C + (2 / 3 : ℝ) * D) := by
  have hloss_eq : 2 * C + (4 / 3 : ℝ) * D = 2 * (C + (2 / 3 : ℝ) * D) := by ring
  calc Real.sqrt a * Real.sqrt b
      ≤ Real.sqrt ((d : ℝ) * A) * Real.sqrt (2 * (C + (2 / 3 : ℝ) * D)) := by
          rw [← hloss_eq]
          exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt d * Real.sqrt A) * (Real.sqrt 2 * Real.sqrt (C + (2 / 3 : ℝ) * D)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul zero_le_two]
    _ = (Real.sqrt 2 * Real.sqrt d) * Real.sqrt A * Real.sqrt (C + (2 / 3 : ℝ) * D) := by ring
    _ = Real.sqrt (2 * d) * Real.sqrt A * Real.sqrt (C + (2 / 3 : ℝ) * D) := by
          rw [← Real.sqrt_mul zero_le_two]

private lemma abs_expectation_sub_masked_Icc_tv_le (m : S) (d : ℕ) {β : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_nn : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc t₀ T))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    (ψ : (Fin d → S) → ℝ) :
    |∑ x, forwardMarginal (maskedTokGenerator S m) d β T p₀ t₀ x * ψ x - ∑ x,
        approxReverseMarginalIcc (maskedRateMatrix m d β) sTil t₀ T (maskedBaseDist m d) t₀ x *
          ψ x| ≤
      2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (forwardMarginal (maskedTokGenerator S m) d β T p₀ T)
          (maskedBaseDist m d) + Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t *
            (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
          Real.sqrt (seLoss (maskedRateMatrix m d β)
            (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T +
            (2 / 3 : ℝ) * cubicRemainderLoss m d β
              (forwardMarginal (maskedTokGenerator S m) d β T p₀)
              (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
              sTil T)) := by
  let Q := maskedRateMatrix m d β; let p := forwardMarginal (maskedTokGenerator S m) d β T p₀
  let s := fun t ↦ discreteScore (p t); have hT : 0 ≤ T := ht₀.trans ht₀T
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
  have hdual := expectation_sub_approxReverseMarginalGeneralIcc_eq ht₀ ht₀T hQ_gen hQ_int hp₀
    (maskedBaseDist m d) ψ sTil hsTil_nn hint_rev_Icc
  rw [hp_eq t₀ ⟨ht₀, ht₀T⟩, hp_eq T ⟨hT, le_rfl⟩] at hdual
  have herr := abs_integral_error_le_se_general_Icc ht₀ ht₀T hQ_gen hQ_int hp₀
    (fun x y ↦ (hsTil_meas x y).mono_set (Icc_subset_Icc_left ht₀)) hint_rev_Icc
    (fun t ht x y hxy hpos ↦ by
      have ht0 : t ∈ Icc 0 T := ⟨ht₀.trans ht.1, ht.2⟩
      rw [hp_eq t ht0] at hpos ⊢; exact hsTil_bdd t ht0 x y hxy hpos) ψ
  have hse_eq : seLossIcc Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil t₀ T =
      seLossIcc Q p s sTil t₀ T := by
    rw [seLossIcc_def, seLossIcc_def]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      simp only [s, hp_eq t ⟨ht₀.trans (uIcc_of_le ht₀T ▸ ht).1, (uIcc_of_le ht₀T ▸ ht).2⟩]
  have hL3_eq : cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil t₀ T =
      cubicRemainderLossIcc m d β p s sTil t₀ T := by
    have h1 : cubicRemainderLossGeneralIcc Q (forwardMarginalGeneral Q T p₀)
        (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil t₀ T =
        cubicRemainderLossGeneralIcc Q p s sTil t₀ T := by
      rw [cubicRemainderLossGeneralIcc_def, cubicRemainderLossGeneralIcc_def]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        simp only [s, hp_eq t ⟨ht₀.trans (uIcc_of_le ht₀T ▸ ht).1, (uIcc_of_le ht₀T ▸ ht).2⟩]
    rw [h1]
    exact cubicRemainderLossGeneralIcc_masked_eq m d β sTil ht₀T fun t ht ↦
      isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint_β hp₀
        (ht₀.trans ht.1)
  have hflux_le := masked_flux_integral_Icc_le m d ht₀ ht₀T hnn hint_β hp₀
  have hse_le := seLossIcc_masked_le_seLoss m d ht₀ ht₀T hnn hint_β hp₀ hsTil_meas hsTil_bdd
  have hL3_le := cubicRemainderLossIcc_masked_le_full m d ht₀ ht₀T hnn hint_β hp₀ hsTil_meas
    hsTil_bdd
  rw [hse_eq, hL3_eq] at herr
  have htermII : |∫ t in t₀..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        forwardMarginalGeneral Q T p₀ t x * (adjointBackwardSolIcc Q sTil t₀ T ψ t y -
          adjointBackwardSolIcc Q sTil t₀ T ψ t x) * Q t y x *
          (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * (Real.sqrt (2 * d) *
        Real.sqrt (∫ t in (0 : ℝ)..T, β t * (1 - p t (allMaskSeq m d))) *
        Real.sqrt (seLoss Q p s sTil T + (2 / 3 : ℝ) * cubicRemainderLoss m d β p s sTil T)) :=
    herr.trans (by
      rw [mul_assoc (2 * ‖ψ‖)]
      exact mul_le_mul_of_nonneg_left
        (sqrt_prod_masked_le d hflux_le (by linarith)) (by positivity))
  rw [hdual]
  exact (abs_add_le _ _).trans ((add_le_add (abs_termI_le_two_mul_norm_mul_tvDistVec ht₀T
    hint_rev_Icc (p T) (maskedBaseDist m d) ψ) htermII).trans_eq (by ring))

/-- Expectation discrepancy bound for masked discrete diffusion with explicit total-variation
prior-mismatch term. -/
theorem abs_expectation_sub_masked_tv_le (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : IsIntegrableRateMatrix (approxRevGen (maskedRateMatrix m d β) sTil) T)
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    (ψ : (Fin d → S) → ℝ) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal (maskedRateMatrix m d β) sTil T
        (maskedBaseDist m d) 0 x * ψ x| ≤
      2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (forwardMarginal (maskedTokGenerator S m) d β T p₀ T)
          (maskedBaseDist m d) + Real.sqrt (2 * d) * Real.sqrt (∫ t in 0..T, β t *
            (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
          Real.sqrt (seLoss (maskedRateMatrix m d β)
            (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T +
            (2 / 3 : ℝ) * cubicRemainderLoss m d β
              (forwardMarginal (maskedTokGenerator S m) d β T p₀)
              (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
              sTil T)) := by
  simpa only [forwardMarginal_zero, approxReverseMarginal_def] using
    abs_expectation_sub_masked_Icc_tv_le m d le_rfl hT hnn hint_β hp₀ hsTil_meas hsTil_nn
      (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev) hsTil_bdd ψ

/-- Vocabulary-size-independent expectation discrepancy bound for masked discrete diffusion on
`[0, T]`. -/
theorem abs_expectation_sub_masked_le (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : IsIntegrableRateMatrix (approxRevGen (maskedRateMatrix m d β) sTil) T)
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    (ψ : (Fin d → S) → ℝ) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal (maskedRateMatrix m d β) sTil T
        (maskedBaseDist m d) 0 x * ψ x| ≤
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in 0..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in 0..T, β t *
          (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
        Real.sqrt (seLoss (maskedRateMatrix m d β)
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLoss m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil T)) := by
  exact (abs_expectation_sub_masked_tv_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev
    hsTil_bdd ψ).trans (mul_le_mul_of_nonneg_left (add_le_add
      (tvDistVec_forwardMarginal_masked_le m d hT hnn hint_β hp₀) le_rfl) (by positivity))

/-- Early-stopped `[t₀, T]` vocabulary-size-independent expectation discrepancy bound for masked
discrete diffusion. -/
theorem abs_expectation_sub_masked_early_stopped_le (m : S) (d : ℕ) {β : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_nn : ∀ t ∈ Icc t₀ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc t₀ T))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    (ψ : (Fin d → S) → ℝ) :
    |∑ x, forwardMarginal (maskedTokGenerator S m) d β T p₀ t₀ x * ψ x - ∑ x,
        approxReverseMarginalIcc (maskedRateMatrix m d β) sTil t₀ T (maskedBaseDist m d) t₀ x *
          ψ x| ≤
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in 0..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in 0..T, β t *
          (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
        Real.sqrt (seLoss (maskedRateMatrix m d β)
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLoss m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil T)) := by
  exact (abs_expectation_sub_masked_Icc_tv_le m d ht₀ ht₀T hnn hint_β hp₀ hsTil_meas hsTil_nn
    hint_rev_Icc hsTil_bdd ψ).trans (mul_le_mul_of_nonneg_left (add_le_add
      (tvDistVec_forwardMarginal_masked_le m d (ht₀.trans ht₀T) hnn hint_β hp₀) le_rfl)
      (by positivity))

/-- Oscillation-centered expectation bound `(b - a) * (...)` for masked discrete diffusion when
`a ≤ ψ x ≤ b`. -/
theorem abs_expectation_sub_masked_centered_le (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : IsIntegrableRateMatrix (approxRevGen (maskedRateMatrix m d β) sTil) T)
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    {ψ : (Fin d → S) → ℝ} {a b : ℝ} (hab : a ≤ b) (hψ : ∀ x, a ≤ ψ x ∧ ψ x ≤ b) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal (maskedRateMatrix m d β) sTil T
        (maskedBaseDist m d) 0 x * ψ x| ≤
      (b - a) * ((d : ℝ) * Real.exp (-∫ t in 0..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in 0..T, β t *
          (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
        Real.sqrt (seLoss (maskedRateMatrix m d β)
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLoss m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil T)) := by
  exact abs_expectation_sub_le_of_osc hp₀ (isProbDist_approxReverseMarginal
    (isProbDist_maskedBaseDist m d) (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev)
    hT) (by positivity) (abs_expectation_sub_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
      hint_rev hsTil_bdd) hab hψ

variable [Nonempty S]

/-- Expectation discrepancy bound for uniform discrete diffusion with explicit total-variation
prior-mismatch term. -/
theorem abs_expectation_sub_uniform_tv_le (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : IsIntegrableRateMatrix (approxRevGen (uniformRateMatrix S d β) sTil) T)
    (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x,
      forwardMarginal (uniformTokGenerator S) d β T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        uniformRateMatrix S d β t y x *
          (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y - sTil t x y) ^ 2)
      volume 0 T) (ψ : (Fin d → S) → ℝ) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal (uniformRateMatrix S d β) sTil T
        (uniformBaseDist S d) 0 x * ψ x| ≤
      2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (forwardMarginal (uniformTokGenerator S) d β T p₀ T)
          (uniformBaseDist S d) + Real.sqrt (2 * d) * Real.sqrt (∫ t in 0..T, β t) *
        Real.sqrt (wsmLoss (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
          sTil T)) := by
  let Q := uniformRateMatrix S d β; let p := forwardMarginal (uniformTokGenerator S) d β T p₀
  let s := fun t ↦ discreteScore (p t)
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
  have hint_rev_off := integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev
  have hdual := expectation_sub_approxReverseMarginalGeneral_eq hT hQ_gen hQ_int hp₀
    (uniformBaseDist S d) ψ sTil hsTil_nn hint_rev_off
  rw [hp_eq T ⟨hT, le_rfl⟩] at hdual
  have hwsm_int_gen : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x,
      forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
      volume 0 T :=
    hwsm_int.congr fun t ht ↦ by
      have ht0 : t ∈ Icc 0 T := Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht)
      simp only [p, Q, hp_eq t ht0]
  have herr := abs_integral_error_le_wsm_general hT hQ_gen hQ_int hp₀ hsTil_meas hint_rev_off
    hwsm_int_gen ψ
  have hwsm_eq : wsmLoss Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T =
      wsmLoss Q p s sTil T := by
    rw [wsmLoss_def, wsmLoss_def]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      simp only [s, hp_eq t (uIcc_of_le hT ▸ ht)]
  have hflux_eq : (∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
      forwardMarginalGeneral Q T p₀ t x * Q t y x) =
      ∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, p t x * Q t y x :=
    intervalIntegral.integral_congr fun t ht ↦ by simp only [hp_eq t (uIcc_of_le hT ▸ ht)]
  have hflux_le := integral_sum_uniformRateMatrix_le d hT hnn hint_β fun t ht ↦
    isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint_β hp₀ ht.1
  rw [hwsm_eq, hflux_eq] at herr
  have htermII : |∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        forwardMarginalGeneral Q T p₀ t x * (adjointBackwardSol Q sTil T ψ t y -
          adjointBackwardSol Q sTil T ψ t x) * Q t y x *
          (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)| ≤
      2 * ‖ψ‖ * (Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (wsmLoss Q p s sTil T)) := by
    calc |∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
            forwardMarginalGeneral Q T p₀ t x * (adjointBackwardSol Q sTil T ψ t y -
              adjointBackwardSol Q sTil T ψ t x) * Q t y x *
              (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y)|
        ≤ 2 * ‖ψ‖ * Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
            p t x * Q t y x) * Real.sqrt 2 * Real.sqrt (wsmLoss Q p s sTil T) := herr
      _ ≤ 2 * ‖ψ‖ * Real.sqrt ((d : ℝ) * ∫ t in (0 : ℝ)..T, β t) * Real.sqrt 2 *
            Real.sqrt (wsmLoss Q p s sTil T) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hflux_le) (by positivity))
                (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = 2 * ‖ψ‖ * ((Real.sqrt 2 * Real.sqrt d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
            Real.sqrt (wsmLoss Q p s sTil T)) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d)]; ring
      _ = 2 * ‖ψ‖ * (Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
            Real.sqrt (wsmLoss Q p s sTil T)) := by
              rw [← Real.sqrt_mul zero_le_two]
  rw [hdual]
  exact (abs_add_le _ _).trans ((add_le_add
    (abs_termI_adjointBackwardSol_le_two_mul_norm_mul_tvDistVec hT hint_rev_off (p T)
      (uniformBaseDist S d) ψ) htermII).trans_eq (by ring))

end MainIPMBounds

end Papers.arxiv_2605_17232
