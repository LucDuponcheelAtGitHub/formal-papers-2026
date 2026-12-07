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


public import Papers.arxiv_2605_17232.MainTheoremBase

import Papers.arxiv_2605_17232.UniformCoupling

/-!
# Vocabulary-Size-Independent Uniform IPM and Total-Variation Convergence Bounds

Final assembly of the uniform-transition expectation and total-variation convergence bounds
for `arXiv:2605.17232v5` combining `MainTheoremBase` with the synchronous coupling bound in
`UniformCoupling` under standard Lean axioms.

## Main results

* `Lemma 3.2` (`main.tex:366-388`, Case 2(b)): `abs_expectation_sub_uniform_le`,
  `abs_expectation_sub_uniform_centered_le`.
* `Corollary D.1` (`main.tex:1010-1030`, Cases 1 and 2(b)): `two_mul_tvDistVec_eq_ipmDist`,
  `tvDistVec_eq_ipmDist_half`, `tvDistVec_masked_le`, `tvDistVec_uniform_le`.

## References

* `main.tex` (`arXiv:2605.17232v5`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

section MainIPMBounds

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Vocabulary-size-independent expectation discrepancy bound for uniform discrete diffusion on
`[0, T]`. -/
theorem abs_expectation_sub_uniform_le (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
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
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in 0..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in 0..T, β t) * Real.sqrt (wsmLoss (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
          sTil T)) := by
  exact (abs_expectation_sub_uniform_tv_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev
    hwsm_int ψ).trans (mul_le_mul_of_nonneg_left (add_le_add
      (tvDistVec_forwardMarginal_uniform_le d hT hnn hint_β hp₀) le_rfl) (by positivity))

/-- Oscillation-centered expectation bound `(b - a) * (...)` for uniform discrete diffusion when
`a ≤ ψ x ≤ b`. -/
theorem abs_expectation_sub_uniform_centered_le (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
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
      volume 0 T) {ψ : (Fin d → S) → ℝ} {a b : ℝ} (hab : a ≤ b) (hψ : ∀ x, a ≤ ψ x ∧ ψ x ≤ b) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal (uniformRateMatrix S d β) sTil T
        (uniformBaseDist S d) 0 x * ψ x| ≤
      (b - a) * ((d : ℝ) * Real.exp (-∫ t in 0..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in 0..T, β t) * Real.sqrt (wsmLoss (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
          sTil T)) := by
  exact abs_expectation_sub_le_of_osc hp₀ (isProbDist_approxReverseMarginal
    (isProbDist_uniformBaseDist S d) (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev)
    hT) (by positivity) (abs_expectation_sub_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
      hint_rev hwsm_int) hab hψ

end MainIPMBounds

section TotalVariationBounds

private lemma two_mul_const_mul_tvDistVec_eq_ipmDist {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    2 * c * ProbabilityTheory.tvDistVec p q = ipmDist {ψ : Ω → ℝ | ∀ x, |ψ x| ≤ c} p q := by
  classical
  let Psi : Set (Ω → ℝ) := {ψ : Ω → ℝ | ∀ x, |ψ x| ≤ c}
  have hupper : ∀ ψ ∈ Psi, |∑ x, p x * ψ x - ∑ x, q x * ψ x| ≤
      2 * c * ProbabilityTheory.tvDistVec p q := by
    intro ψ hψ; rw [ProbabilityTheory.tvDistVec_apply, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; simp_rw [abs_mul]
    refine (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hψ x) (abs_nonneg _)).trans_eq ?_
    rw [← Finset.sum_mul]; ring
  let ψ₀ : Ω → ℝ := fun x ↦ if q x ≤ p x then c else -c
  have hψ₀_mem : ψ₀ ∈ Psi := fun x ↦ by dsimp only [ψ₀]; split_ifs <;> simp [abs_of_nonneg hc]
  have hψ₀_val : |∑ x, p x * ψ₀ x - ∑ x, q x * ψ₀ x| = 2 * c * ProbabilityTheory.tvDistVec p q := by
    rw [ProbabilityTheory.tvDistVec_apply, ← Finset.sum_sub_distrib]; simp_rw [← sub_mul]
    have hterm (x : Ω) : (p x - q x) * ψ₀ x = |p x - q x| * c := by
      dsimp only [ψ₀]; split_ifs with hqp
      · rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
      · push Not at hqp; rw [abs_of_neg (sub_neg.mpr hqp)]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hc)]; ring
  refine le_antisymm ?_ (ipmDist_le ⟨0, fun _ ↦ by simpa using hc⟩ p q hupper)
  rw [← hψ₀_val, ipmDist_def]
  exact le_csSup ⟨2 * c * ProbabilityTheory.tvDistVec p q, fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ hupper φ hφ⟩
    ⟨ψ₀, hψ₀_mem, rfl⟩

/-- Duality identity `2 * tvDistVec p q = sup_{|ψ| ≤ 1} |E_p[ψ] - E_q[ψ]|`. -/
theorem two_mul_tvDistVec_eq_ipmDist {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    2 * ProbabilityTheory.tvDistVec p q = ipmDist {ψ : Ω → ℝ | ∀ x, |ψ x| ≤ 1} p q := by
  simpa using two_mul_const_mul_tvDistVec_eq_ipmDist p q zero_le_one

/-- Normalized IPM representation `tvDistVec p q = sup_{|ψ| ≤ 1/2} |E_p[ψ] - E_q[ψ]|`. -/
theorem tvDistVec_eq_ipmDist_half {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) :
    ProbabilityTheory.tvDistVec p q = ipmDist {ψ : Ω → ℝ | ∀ x, |ψ x| ≤ 1 / 2} p q := by
  linarith [two_mul_const_mul_tvDistVec_eq_ipmDist p q (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma tvDistVec_le_of_expectation_bound {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ ψ : Ω → ℝ, |∑ x, p x * ψ x - ∑ x, q x * ψ x| ≤ 2 * ‖ψ‖ * B) :
    ProbabilityTheory.tvDistVec p q ≤ B := by
  have hipm : ipmDist {ψ : Ω → ℝ | ∀ x, |ψ x| ≤ 1} p q ≤ 2 * B :=
    ipmDist_le ⟨0, fun _ ↦ by norm_num⟩ p q fun ψ hψ ↦ (h ψ).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by rw [Real.norm_eq_abs]; exact hψ x)
        zero_le_two) hB).trans_eq (by ring))
  rw [← two_mul_tvDistVec_eq_ipmDist] at hipm; linarith

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Vocabulary-size-independent total-variation convergence bound for masked discrete diffusion. -/
theorem tvDistVec_masked_le (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev : IsIntegrableRateMatrix (approxRevGen (maskedRateMatrix m d β) sTil) T)
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)) :
    ProbabilityTheory.tvDistVec p₀
        (approxReverseMarginal (maskedRateMatrix m d β) sTil T (maskedBaseDist m d) 0) ≤
      (d : ℝ) * Real.exp (-∫ t in 0..T, β t) + Real.sqrt (2 * d) *
        Real.sqrt (∫ t in 0..T, β t *
          (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d))) *
        Real.sqrt (seLoss (maskedRateMatrix m d β)
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLoss m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t))
            sTil T) := by
  exact tvDistVec_le_of_expectation_bound (by positivity)
    (abs_expectation_sub_masked_le m d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd)

/-- Vocabulary-size-independent total-variation convergence bound for uniform discrete diffusion. -/
theorem tvDistVec_uniform_le [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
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
      volume 0 T) :
    ProbabilityTheory.tvDistVec p₀
        (approxReverseMarginal (uniformRateMatrix S d β) sTil T (uniformBaseDist S d) 0) ≤
      (d : ℝ) * Real.exp (-∫ t in 0..T, β t) + Real.sqrt (2 * d) * Real.sqrt (∫ t in 0..T, β t) *
        Real.sqrt (wsmLoss (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) sTil T) := by
  exact tvDistVec_le_of_expectation_bound (by positivity)
    (abs_expectation_sub_uniform_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int)

end TotalVariationBounds

end Papers.arxiv_2605_17232
