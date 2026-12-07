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

import Papers.arxiv_2605_17232.MainTheorem
import Papers.arxiv_2605_17232.UniformCoupling

/-!
# General-Rate and Uniform Score-Entropy IPM and Total-Variation Convergence Bounds

Final assembly of the remaining cases of `Lemma 3.2`, `Theorem 3.1`, and
`Corollary D.1` for `arXiv:2605.17232v5` under standard Lean axioms:
- Case 3(a): general-rate bounds via score entropy `L_SE + (2 / 3) * L_3` and exit rate `μ^out`.
- Case 3(b): general-rate bounds via weighted score matching `L_WSM` and entrance rate `μ^in`.
- Case 2(a): uniform-rate vocabulary-size-independent bounds via `L_SE + (2 / 3) * L_3` with
  `cubicRemainderLossUniform` and the synchronous coupling prior-mismatch bound.
- Joint intended-domain non-vacuity witnesses on multi-token sequences `Fin 2 → Fin 3`.

## Main results

* `Lemma 3.2`, `Corollary D.1`
  (Case 3a): `abs_expectation_sub_general_se_le`, `abs_expectation_sub_general_se_centered_le`,
  `ipmDist_general_se_le`, `ipmDist_general_se_of_osc_le`, `tvDistVec_general_se_le`.
* `Lemma 3.2`, `Corollary D.1`
  (Case 3b): `abs_expectation_sub_general_wsm_le`, `abs_expectation_sub_general_wsm_centered_le`,
  `ipmDist_general_wsm_le`, `ipmDist_general_wsm_of_osc_le`, `tvDistVec_general_wsm_le`.
* `Lemma 3.2`, `Corollary D.1` (Case 2a):
  `abs_expectation_sub_uniform_se_tv_le`, `abs_expectation_sub_uniform_se_le`,
  `abs_expectation_sub_uniform_se_centered_le`, `ipmDist_uniform_se_le`,
  `ipmDist_uniform_se_of_osc_le`, `tvDistVec_uniform_se_le`.
* Non-vacuity: `joint_nonvacuity_uniform_se_thm_spec`, `joint_nonvacuity_general_rate_thm_spec`.

## References

* `main.tex` (`arXiv:2605.17232v5`): `Theorem 3.1` (`main.tex:276-326`),
  `Lemma 3.2` (`main.tex:366-388`), `Corollary D.1` (`main.tex:1010-1030`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

private lemma tvDistVec_le_of_expectation_bound_aux {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ ψ : Ω → ℝ, |∑ x, p x * ψ x - ∑ x, q x * ψ x| ≤ 2 * ‖ψ‖ * B) :
    ProbabilityTheory.tvDistVec p q ≤ B := by
  have hipm : ipmDist {ψ : Ω → ℝ | ∀ x, |ψ x| ≤ 1} p q ≤ 2 * B :=
    ipmDist_le ⟨0, fun _ ↦ by norm_num⟩ p q fun ψ hψ ↦ (h ψ).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by rw [Real.norm_eq_abs]; exact hψ x)
        zero_le_two) hB).trans_eq (by ring))
  rw [← two_mul_tvDistVec_eq_ipmDist] at hipm; linarith

/-! ### 1. Case 3(a): General-rate bounds with `L_SE + (2 / 3) * L_3` and exit rate `μ^out` -/

section GeneralRateSEBounds

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
  (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
  {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (pBase : Ω → ℝ) {sTil : ℝ → Ω → Ω → ℝ}
  (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
  (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
  (hint_rev : IsIntegrableRateMatrix (approxRevGen Q sTil) T)
  (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Ω, x ≠ y →
    0 < forwardMarginalGeneral Q T p₀ t x * Q t y x →
    sTil t x y ∈ Icc (discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2)
      (3 * discreteScore (forwardMarginalGeneral Q T p₀ t) x y / 2))
include hT hQ_gen hQ_int hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd

/-- General-rate weak error bound via score entropy and expected exit rate on `[0, T]`. -/
theorem abs_expectation_sub_general_se_le (ψ : Ω → ℝ) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal Q sTil T pBase 0 x * ψ x| ≤
      2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x, forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
          Real.sqrt (seLoss Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T +
            (2 / 3 : ℝ) * cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T)) := by
  have hint_off := integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev
  have hdual := expectation_sub_approxReverseMarginalGeneral_eq hT hQ_gen hQ_int hp₀ pBase ψ sTil
    hsTil_nn hint_off
  have htermI := abs_termI_adjointBackwardSol_le_two_mul_norm_mul_tvDistVec hT hint_off
    (forwardMarginalGeneral Q T p₀ T) pBase ψ
  have htermII := abs_integral_error_le_exitRate_se hT hQ_gen hQ_int hp₀ hsTil_meas hint_off
    hsTil_bdd ψ
  have hfac : 2 * seLoss Q (forwardMarginalGeneral Q T p₀)
        (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T +
      (4 / 3 : ℝ) * cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
        (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T =
      2 * (seLoss Q (forwardMarginalGeneral Q T p₀)
          (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T +
        (2 / 3 : ℝ) * cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
          (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T) := by ring
  rw [hfac, Real.sqrt_mul zero_le_two] at htermII
  rw [hdual]
  exact (abs_add_le _ _).trans ((add_le_add htermI htermII).trans_eq (by ring))

/-- Oscillation-centered general-rate weak error bound `(b - a) * (...)` via score entropy when
`a ≤ ψ x ≤ b`. -/
theorem abs_expectation_sub_general_se_centered_le (hpBase : ProbabilityTheory.IsProbDist pBase)
    {ψ : Ω → ℝ} {a b : ℝ} (hab : a ≤ b) (hψ : ∀ x, a ≤ ψ x ∧ ψ x ≤ b) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal Q sTil T pBase 0 x * ψ x| ≤
      (b - a) * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x, forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
          Real.sqrt (seLoss Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T +
            (2 / 3 : ℝ) * cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T)) := by
  exact abs_expectation_sub_le_of_osc hp₀ (isProbDist_approxReverseMarginal hpBase
    (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev) hT)
    (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity))
    (abs_expectation_sub_general_se_le hT hQ_gen hQ_int hp₀ pBase hsTil_meas hsTil_nn hint_rev
      hsTil_bdd) hab hψ

/-- General-rate sup-norm IPM bound via score entropy and exit rate. -/
theorem ipmDist_general_se_le {Psi : Set (Ω → ℝ)} (hPsi : Psi.Nonempty) {C_Psi : ℝ}
    (hC : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginal Q sTil T pBase 0) ≤
      2 * C_Psi * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x, forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
          Real.sqrt (seLoss Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T +
            (2 / 3 : ℝ) * cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T)) := by
  exact ipmDist_le hPsi _ _ fun ψ hψ ↦
    (abs_expectation_sub_general_se_le hT hQ_gen hQ_int hp₀ pBase hsTil_meas hsTil_nn hint_rev
      hsTil_bdd ψ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC ψ hψ) zero_le_two)
        (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity)))

/-- General-rate oscillation-centered IPM bound via score entropy and exit rate. -/
theorem ipmDist_general_se_of_osc_le (hpBase : ProbabilityTheory.IsProbDist pBase)
    {Psi : Set (Ω → ℝ)} (hPsi : Psi.Nonempty) {C_Psi : ℝ}
    (hosc : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginal Q sTil T pBase 0) ≤
      2 * C_Psi * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x, forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
          Real.sqrt (seLoss Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T +
            (2 / 3 : ℝ) * cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T)) := by
  refine ipmDist_le hPsi _ _ fun ψ hψ ↦ ?_
  obtain ⟨a, b, hab, hψ_ab, hba⟩ := hosc ψ hψ
  exact (abs_expectation_sub_general_se_centered_le hT hQ_gen hQ_int hp₀ pBase hsTil_meas
    hsTil_nn hint_rev hsTil_bdd hpBase hab hψ_ab).trans
    (mul_le_mul_of_nonneg_right hba
      (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity)))

/-- General-rate total-variation convergence bound via score entropy and exit rate
(`Corollary D.1`, Case 3a). -/
theorem tvDistVec_general_se_le :
    ProbabilityTheory.tvDistVec p₀ (approxReverseMarginal Q sTil T pBase 0) ≤
      ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x, forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) *
          Real.sqrt (seLoss Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T +
            (2 / 3 : ℝ) * cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
              (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T) := by
  exact tvDistVec_le_of_expectation_bound_aux
    (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity))
    (abs_expectation_sub_general_se_le hT hQ_gen hQ_int hp₀ pBase hsTil_meas hsTil_nn hint_rev
      hsTil_bdd)

end GeneralRateSEBounds

/-! ### 2. Case 3(b): General-rate bounds with `L_WSM` and entrance rate `μ^in` -/

section GeneralRateWSMBounds

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {Q : ℝ → Matrix Ω Ω ℝ} {T : ℝ} (hT : 0 ≤ T)
  (hQ_gen : ∀ t ∈ Icc 0 T, (Q t).IsMarkovGenerator) (hQ_int : IsIntegrableRateMatrix Q T)
  {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (pBase : Ω → ℝ) {sTil : ℝ → Ω → Ω → ℝ}
  (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
  (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
  (hint_rev : IsIntegrableRateMatrix (approxRevGen Q sTil) T)
  (hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x,
    forwardMarginalGeneral Q T p₀ t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * (discreteScore (forwardMarginalGeneral Q T p₀ t) x y - sTil t x y) ^ 2)
    volume 0 T)
include hT hQ_gen hQ_int hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int

/-- General-rate weak error bound via weighted score matching and expected entrance rate on `[0,
T]`. -/
theorem abs_expectation_sub_general_wsm_le (ψ : Ω → ℝ) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal Q sTil T pBase 0 x * ψ x| ≤
      2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x,
            forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) *
          Real.sqrt (wsmLoss Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T)) := by
  have hint_off := integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev
  have hdual := expectation_sub_approxReverseMarginalGeneral_eq hT hQ_gen hQ_int hp₀ pBase ψ sTil
    hsTil_nn hint_off
  have htermI := abs_termI_adjointBackwardSol_le_two_mul_norm_mul_tvDistVec hT hint_off
    (forwardMarginalGeneral Q T p₀ T) pBase ψ
  have htermII := abs_integral_error_le_entranceRate_wsm hT hQ_gen hQ_int hp₀ hsTil_meas hint_off
    hwsm_int ψ
  rw [hdual]
  exact (abs_add_le _ _).trans ((add_le_add htermI htermII).trans_eq (by ring))

/-- Oscillation-centered general-rate weak error bound `(b - a) * (...)` via weighted score
matching when `a ≤ ψ x ≤ b`. -/
theorem abs_expectation_sub_general_wsm_centered_le (hpBase : ProbabilityTheory.IsProbDist pBase)
    {ψ : Ω → ℝ} {a b : ℝ} (hab : a ≤ b) (hψ : ∀ x, a ≤ ψ x ∧ ψ x ≤ b) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal Q sTil T pBase 0 x * ψ x| ≤
      (b - a) * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x,
            forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) *
          Real.sqrt (wsmLoss Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T)) := by
  exact abs_expectation_sub_le_of_osc hp₀ (isProbDist_approxReverseMarginal hpBase
    (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev) hT)
    (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity))
    (abs_expectation_sub_general_wsm_le hT hQ_gen hQ_int hp₀ pBase hsTil_meas hsTil_nn hint_rev
      hwsm_int) hab hψ

/-- General-rate sup-norm IPM bound via weighted score matching and entrance rate. -/
theorem ipmDist_general_wsm_le {Psi : Set (Ω → ℝ)} (hPsi : Psi.Nonempty) {C_Psi : ℝ}
    (hC : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginal Q sTil T pBase 0) ≤
      2 * C_Psi * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x,
            forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) *
          Real.sqrt (wsmLoss Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T)) := by
  exact ipmDist_le hPsi _ _ fun ψ hψ ↦
    (abs_expectation_sub_general_wsm_le hT hQ_gen hQ_int hp₀ pBase hsTil_meas hsTil_nn hint_rev
      hwsm_int ψ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC ψ hψ) zero_le_two)
        (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity)))

/-- General-rate oscillation-centered IPM bound via weighted score matching and entrance rate. -/
theorem ipmDist_general_wsm_of_osc_le (hpBase : ProbabilityTheory.IsProbDist pBase)
    {Psi : Set (Ω → ℝ)} (hPsi : Psi.Nonempty) {C_Psi : ℝ}
    (hosc : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginal Q sTil T pBase 0) ≤
      2 * C_Psi * (ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x,
            forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) *
          Real.sqrt (wsmLoss Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T)) := by
  refine ipmDist_le hPsi _ _ fun ψ hψ ↦ ?_
  obtain ⟨a, b, hab, hψ_ab, hba⟩ := hosc ψ hψ
  exact (abs_expectation_sub_general_wsm_centered_le hT hQ_gen hQ_int hp₀ pBase hsTil_meas
    hsTil_nn hint_rev hwsm_int hpBase hab hψ_ab).trans
    (mul_le_mul_of_nonneg_right hba
      (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity)))

/-- General-rate total-variation convergence bound via weighted score matching and entrance rate
(`Corollary D.1`, Case 3b). -/
theorem tvDistVec_general_wsm_le :
    ProbabilityTheory.tvDistVec p₀ (approxReverseMarginal Q sTil T pBase 0) ≤
      ProbabilityTheory.tvDistVec (forwardMarginalGeneral Q T p₀ T) pBase +
        Real.sqrt 2 *
          Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x,
            forwardMarginalGeneral Q T p₀ t x * entranceRate (Q t) x) *
          Real.sqrt (wsmLoss Q (forwardMarginalGeneral Q T p₀)
            (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T) := by
  exact tvDistVec_le_of_expectation_bound_aux
    (add_nonneg (ProbabilityTheory.tvDistVec_nonneg _ _) (by positivity))
    (abs_expectation_sub_general_wsm_le hT hQ_gen hQ_int hp₀ pBase hsTil_meas hsTil_nn hint_rev
      hwsm_int)

end GeneralRateWSMBounds

/-! ### 3. Case 2(a): Uniform-rate bounds with `L_SE + (2 / 3) * L_3` -/

section UniformRateSEBounds

private lemma uniformRateMatrix_symm {S : Type*} [Fintype S] [DecidableEq S] (d : ℕ)
    (β : ℝ → ℝ) (t : ℝ) (x y : Fin d → S) :
    uniformRateMatrix S d β t x y = uniformRateMatrix S d β t y x := by
  simp only [uniformRateMatrix_apply, productTokGenerator_apply,
    ProbabilityTheory.liftGenerator_apply,
    uniformTokGenerator_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [eq_comm]

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
  (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint_β : IntervalIntegrable β volume 0 T)
  {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
  {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
  (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
  (hsTil_nn : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
  (hint_rev : IsIntegrableRateMatrix (approxRevGen (uniformRateMatrix S d β) sTil) T)
  (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
    0 < forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x →
    sTil t x y ∈ Icc (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2)
      (3 * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2))
include hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd

/-- Uniform-rate score-entropy weak error bound with explicit total-variation prior mismatch
(`Lemma 3.2`, Case 2a). -/
theorem abs_expectation_sub_uniform_se_tv_le (ψ : (Fin d → S) → ℝ) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal (uniformRateMatrix S d β) sTil T
        (uniformBaseDist S d) 0 x * ψ x| ≤
      2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (forwardMarginal (uniformTokGenerator S) d β T p₀ T)
          (uniformBaseDist S d) + Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLoss (uniformRateMatrix S d β)
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLossUniform S d β
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil T)) := by
  let Q := uniformRateMatrix S d β
  let p := forwardMarginal (uniformTokGenerator S) d β T p₀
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
  have hbase := abs_expectation_sub_general_se_le hT hQ_gen hQ_int hp₀ (uniformBaseDist S d)
    hsTil_meas hsTil_nn hint_rev (fun t ht x y hxy hpos ↦ by
      rw [hp_eq t ht] at hpos ⊢; exact hsTil_bdd t ht x y hxy hpos) ψ
  have hse_eq : seLoss Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T = seLoss Q p s sTil T := by
    rw [seLoss_def, seLoss_def]
    exact intervalIntegral.integral_congr fun t ht ↦ by simp only [s, hp_eq t (uIcc_of_le hT ▸ ht)]
  have hL3_eq : cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
      (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T =
      cubicRemainderLossUniform S d β p s sTil T := by
    have h1 : cubicRemainderLossGeneral Q (forwardMarginalGeneral Q T p₀)
        (fun t ↦ discreteScore (forwardMarginalGeneral Q T p₀ t)) sTil T =
        cubicRemainderLossGeneral Q p s sTil T := by
      rw [cubicRemainderLossGeneral_def, cubicRemainderLossGeneral_def,
        cubicRemainderLossGeneralIcc_def, cubicRemainderLossGeneralIcc_def]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        simp only [s, hp_eq t (uIcc_of_le hT ▸ ht)]
    rw [h1]; exact cubicRemainderLossGeneral_uniform_eq d β p sTil T
  have hexit_eq : (∫ t in (0 : ℝ)..T, ∑ x, forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) =
      ∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, p t x * Q t y x := by
    refine intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hp_eq t (uIcc_of_le hT ▸ ht), exitRate_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ congrArg (p t x * ·) (uniformRateMatrix_symm d β t x y)
  have hflux_le : (∫ t in (0 : ℝ)..T, ∑ x, forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) ≤
      (d : ℝ) * ∫ t in (0 : ℝ)..T, β t := by
    rw [hexit_eq]
    exact integral_sum_uniformRateMatrix_le d hT hnn hint_β fun t ht ↦
      isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint_β hp₀ ht.1
  have hsqrt_le : Real.sqrt 2 *
      Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x, forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x) ≤
      Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) := by
    calc Real.sqrt 2 *
            Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x, forwardMarginalGeneral Q T p₀ t x * exitRate (Q t) x)
        ≤ Real.sqrt 2 * Real.sqrt ((d : ℝ) * ∫ t in (0 : ℝ)..T, β t) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hflux_le) (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * Real.sqrt d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), mul_assoc]
      _ = Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) := by
            rw [← Real.sqrt_mul zero_le_two]
  rw [hp_eq T ⟨hT, le_rfl⟩, hse_eq, hL3_eq] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))) (by positivity))

/-- Vocabulary-size-independent score-entropy weak error bound for uniform discrete diffusion on
`[0, T]` (`Lemma 3.2`, Case 2a). -/
theorem abs_expectation_sub_uniform_se_le (ψ : (Fin d → S) → ℝ) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal (uniformRateMatrix S d β) sTil T
        (uniformBaseDist S d) 0 x * ψ x| ≤
      2 * ‖ψ‖ * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLoss (uniformRateMatrix S d β)
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLossUniform S d β
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil T)) := by
  exact (abs_expectation_sub_uniform_se_tv_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev
    hsTil_bdd ψ).trans (mul_le_mul_of_nonneg_left (add_le_add
      (tvDistVec_forwardMarginal_uniform_le d hT hnn hint_β hp₀) le_rfl) (by positivity))

/-- Oscillation-centered score-entropy weak error bound `(b - a) * (...)` for uniform discrete
diffusion when `a ≤ ψ x ≤ b` (`Lemma 3.2`, Case 2a). -/
theorem abs_expectation_sub_uniform_se_centered_le {ψ : (Fin d → S) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hψ : ∀ x, a ≤ ψ x ∧ ψ x ≤ b) :
    |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal (uniformRateMatrix S d β) sTil T
        (uniformBaseDist S d) 0 x * ψ x| ≤
      (b - a) * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLoss (uniformRateMatrix S d β)
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLossUniform S d β
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil T)) := by
  exact abs_expectation_sub_le_of_osc hp₀ (isProbDist_approxReverseMarginal
    (isProbDist_uniformBaseDist S d) (integrableOn_approxRevGen_of_isIntegrableRateMatrix hint_rev)
    hT) (by positivity) (abs_expectation_sub_uniform_se_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
      hint_rev hsTil_bdd) hab hψ

/-- Unified sup-norm score-entropy IPM bound for uniform discrete diffusion
(`Theorem 3.1`, Case 2a). -/
theorem ipmDist_uniform_se_le {Psi : Set ((Fin d → S) → ℝ)} (hPsi : Psi.Nonempty) {C_Psi : ℝ}
    (hC : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginal (uniformRateMatrix S d β) sTil T
        (uniformBaseDist S d) 0) ≤
      2 * C_Psi * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLoss (uniformRateMatrix S d β)
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLossUniform S d β
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil T)) := by
  exact ipmDist_le hPsi _ _ fun ψ hψ ↦
    (abs_expectation_sub_uniform_se_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev
      hsTil_bdd ψ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC ψ hψ) zero_le_two) (by positivity))

/-- Oscillation-centered score-entropy IPM bound for uniform discrete diffusion
(`Theorem 3.1`, Case 2a). -/
theorem ipmDist_uniform_se_of_osc_le {Psi : Set ((Fin d → S) → ℝ)} (hPsi : Psi.Nonempty)
    {C_Psi : ℝ}
    (hosc : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi) :
    ipmDist Psi p₀ (approxReverseMarginal (uniformRateMatrix S d β) sTil T
        (uniformBaseDist S d) 0) ≤
      2 * C_Psi * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLoss (uniformRateMatrix S d β)
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLossUniform S d β
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t))
            sTil T)) := by
  refine ipmDist_le hPsi _ _ fun ψ hψ ↦ ?_
  obtain ⟨a, b, hab, hψ_ab, hba⟩ := hosc ψ hψ
  exact (abs_expectation_sub_uniform_se_centered_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn
    hint_rev hsTil_bdd hab hψ_ab).trans (mul_le_mul_of_nonneg_right hba (by positivity))

/-- Vocabulary-size-independent score-entropy total-variation bound for uniform discrete diffusion
(`Corollary D.1`, Case 2a). -/
theorem tvDistVec_uniform_se_le :
    ProbabilityTheory.tvDistVec p₀
        (approxReverseMarginal (uniformRateMatrix S d β) sTil T (uniformBaseDist S d) 0) ≤
      (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
        Real.sqrt (2 * d) * Real.sqrt (∫ t in (0 : ℝ)..T, β t) *
        Real.sqrt (seLoss (uniformRateMatrix S d β)
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) sTil T +
          (2 / 3 : ℝ) * cubicRemainderLossUniform S d β
            (forwardMarginal (uniformTokGenerator S) d β T p₀)
            (fun t ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t)) sTil T) :=
  by
  exact tvDistVec_le_of_expectation_bound_aux (by positivity)
    (abs_expectation_sub_uniform_se_le d hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd)

end UniformRateSEBounds

/-! ### 4. Joint intended-domain non-vacuity witnesses -/

section NonVacuity

private lemma integrableRateMatrix_approxRevGen_of_continuousOn_aux {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {T : ℝ}
    (hQ : ∀ x y, ContinuousOn (fun t ↦ Q t x y) (Icc 0 T))
    (hsTil : ∀ x y, ContinuousOn (fun t ↦ sTil t x y) (Icc 0 T)) :
    IsIntegrableRateMatrix (approxRevGen Q sTil) T := by
  rw [isIntegrableRateMatrix_iff]; intro x y
  by_cases hxy : x = y
  · subst hxy; simp_rw [approxRevGen_diag]
    exact (integrable_finsetSum _ fun z _ ↦ ((hsTil x z).mul (hQ z x)).integrableOn_Icc).neg
  · simp_rw [approxRevGen_of_ne Q sTil _ hxy]; exact ((hsTil x y).mul (hQ y x)).integrableOn_Icc

private lemma forwardMarginal_uniform_unit_ge_aux {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (d : ℕ) {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin d → S) :
    p₀ x * Real.exp (-1) ^ d ≤ forwardMarginal (uniformTokGenerator S) d (fun _ ↦ 1) 1 p₀ t x := by
  have hQ₀ : (uniformTokGenerator S).IsMarkovGenerator := isMarkovGenerator_uniformTokGenerator
  rw [forwardMarginal_eq_sum_prod hQ₀ uniformTokGenerator_mul_self d zero_le_one
    (fun _ _ ↦ zero_le_one) intervalIntegrable_const ht.1 ht.2]
  let c : ℝ := 1 - Real.exp (-∫ u in (0 : ℝ)..t, (1 : ℝ))
  have hint_t : ∫ u in (0 : ℝ)..t, (1 : ℝ) = t := by simp
  have hc0 : 0 ≤ c := by
    dsimp only [c]; rw [hint_t]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  have hc1_lo : Real.exp (-1) ≤ 1 - c := by
    dsimp only [c]; rw [hint_t, sub_sub_cancel]; exact Real.exp_le_exp.mpr (by linarith [ht.2])
  have hdiag (u : S) : -1 ≤ uniformTokGenerator S u u := by rw [uniformTokGenerator_apply]; simp
  have hK_nn (u v : S) : 0 ≤ (1 + c • uniformTokGenerator S) u v := by
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
      linarith [mul_le_mul_of_nonneg_left (hdiag u) hc0, (Real.exp_pos (-1)).le]
    · rw [ite_eq_right_iff.mpr fun h ↦ (huv h).elim, zero_add]
      exact mul_nonneg hc0 (hQ₀.offDiag huv)
  have hprod_lo : Real.exp (-1) ^ d ≤ ∏ i : Fin d, (1 + c • uniformTokGenerator S) (x i) (x i) := by
    calc Real.exp (-1) ^ d = ∏ _i : Fin d, Real.exp (-1) := by simp
      _ ≤ ∏ i : Fin d, (1 + c • uniformTokGenerator S) (x i) (x i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ by
            rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
            simp only [↓reduceIte]; linarith [mul_le_mul_of_nonneg_left (hdiag (x i)) hc0]
  exact (mul_le_mul_of_nonneg_left hprod_lo (hp₀.nonneg x)).trans (Finset.single_le_sum
    (f := fun x₀ ↦ p₀ x₀ * ∏ i : Fin d, (1 + c • uniformTokGenerator S) (x₀ i) (x i))
    (fun x₀ _ ↦ mul_nonneg (hp₀.nonneg x₀) (Finset.prod_nonneg fun _ _ ↦ hK_nn _ _))
    (Finset.mem_univ x))

private lemma witness_model_setup :
    let p₀ : (Fin 2 → Fin 3) → ℝ := fun x ↦ if x = (fun _ ↦ 0) then 1 / 5 else 1 / 10
    let β : ℝ → ℝ := fun _ ↦ 1
    let Q := uniformRateMatrix (Fin 3) 2 β
    let p := forwardMarginal (uniformTokGenerator (Fin 3)) 2 β 1 p₀
    let s := fun t ↦ discreteScore (p t)
    let sTil := fun t x y ↦ (5 / 4 : ℝ) * s t x y
    ProbabilityTheory.IsProbDist p₀ ∧ p₀ ≠ uniformBaseDist (Fin 3) 2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (Q t).IsMarkovGenerator) ∧ IsIntegrableRateMatrix Q 1 ∧
      IsIntegrableRateMatrix (approxRevGen Q sTil) 1 ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 1))) ∧
      (∀ t ∈ Icc 0 1, ∀ x y, x ≠ y → 0 ≤ sTil t x y) ∧
      (∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
        sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2)) ∧
      IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (s t x y - sTil t x y) ^ 2) volume 0 1 ∧
      sTil 0 (fun _ ↦ 0) (fun _ ↦ 1) ≠ s 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
  intro p₀ β Q p s sTil
  let z₀ : Fin 2 → Fin 3 := fun _ ↦ 0
  have hp₀_lo (x : Fin 2 → Fin 3) : (1 / 10 : ℝ) ≤ p₀ x := by
    dsimp only [p₀]; split_ifs <;> norm_num
  have hp₀ : ProbabilityTheory.IsProbDist p₀ := by
    rw [ProbabilityTheory.isProbDist_iff]; refine ⟨fun x ↦ by linarith [hp₀_lo x], ?_⟩
    rw [← Finset.sum_erase_add Finset.univ p₀ (Finset.mem_univ z₀)]
    have herase : (∑ x ∈ Finset.univ.erase z₀, p₀ x) = ∑ _x ∈ Finset.univ.erase z₀, (1 / 10 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hx) h).elim
    have hcard : (Finset.univ : Finset (Fin 2 → Fin 3)).card = 9 := by decide
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z₀), hcard]
    simp [p₀, z₀]; norm_num
  have hp₀_ne : p₀ ≠ uniformBaseDist (Fin 3) 2 := fun heq ↦ by
    have hval := congrFun heq z₀; simp [p₀, z₀] at hval; norm_num at hval
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t := fun _ _ ↦ zero_le_one
  have hint_β : IntervalIntegrable β volume 0 1 := intervalIntegrable_const
  have hQ_gen : ∀ t ∈ Icc (0 : ℝ) 1, (Q t).IsMarkovGenerator := fun t ht ↦ by
    dsimp only [Q]; rw [uniformRateMatrix_def, scaledProdGen_def]
    exact (isMarkovGenerator_productTokGenerator
      (isMarkovGenerator_uniformTokGenerator (S := Fin 3)) 2).smul (hnn t ht)
  have hQ_int : IsIntegrableRateMatrix Q 1 :=
    isIntegrableRateMatrix_uniformRateMatrix_of_intervalIntegrable 2 hT hint_β
  have hp_pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin 2 → Fin 3) : 0 < p t x :=
    lt_of_lt_of_le (mul_pos (by linarith [hp₀_lo x]) (by positivity))
      ((mul_le_mul_of_nonneg_right (hp₀_lo x) (by positivity)).trans
        (forwardMarginal_uniform_unit_ge_aux 2 hp₀ ht x))
  have hp_cont (z : Fin 2 → Fin 3) :=
    continuousOn_forwardMarginal isMarkovGenerator_uniformTokGenerator 2 hT hint_β p₀ z
  have hs_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ s t x y) (Icc 0 1) := by
    simp_rw [s, discreteScore_apply]
    exact (hp_cont y).div (hp_cont x) fun t ht ↦ (hp_pos t ht x).ne'
  have hsTil_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ sTil t x y) (Icc 0 1) :=
    continuousOn_const.mul (hs_cont x y)
  have hQ_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ Q t x y) (Icc 0 1) := by
    dsimp only [Q]; simp_rw [uniformRateMatrix_apply, β, one_mul]; exact continuousOn_const
  have hint_rev := integrableRateMatrix_approxRevGen_of_continuousOn_aux hQ_cont hsTil_cont
  have hsTil_meas (x y : Fin 2 → Fin 3) :
      AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 1)) :=
    (hsTil_cont x y).aestronglyMeasurable measurableSet_Icc
  have hs_nn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : Fin 2 → Fin 3) : 0 ≤ s t x y := by
    dsimp only [s]; rw [discreteScore_apply]; exact div_nonneg (hp_pos t ht y).le (hp_pos t ht x).le
  have hsTil_nn : ∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 ≤ sTil t x y :=
    fun t ht x y _ ↦ mul_nonneg (by norm_num) (hs_nn t ht x y)
  have hsTil_bdd : ∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2) := fun t ht x y _ _ ↦ by
    have hsnn := hs_nn t ht x y; dsimp only [sTil]; exact ⟨by linarith, by linarith⟩
  have hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x, p t x *
      ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    refine (integrable_finsetSum _ fun x _ ↦ ?_).const_mul (1 / 2 : ℝ); simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun y _ ↦ ((hp_cont x).mul ((hQ_cont y x).mul
      (((hs_cont x y).sub (hsTil_cont x y)).pow 2))).integrableOn_Icc
  have hne0 : sTil 0 (fun _ ↦ 0) (fun _ ↦ 1) ≠ s 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
    have hs0 : s 0 (fun _ ↦ 0) (fun _ ↦ 1) = 1 / 2 := by
      dsimp only [s, p]; rw [forwardMarginal_zero, discreteScore_apply]
      have h10 : (fun _ : Fin 2 ↦ (1 : Fin 3)) ≠ (fun _ : Fin 2 ↦ (0 : Fin 3)) := by decide
      simp [p₀, h10]; norm_num
    dsimp only [sTil]; rw [hs0]; norm_num
  exact ⟨hp₀, hp₀_ne, hQ_gen, hQ_int, hint_rev, hsTil_meas, hsTil_nn, hsTil_bdd, hwsm_int, hne0⟩

/-- Joint intended-domain non-vacuity of the Case 2(a) uniform score-entropy bounds on
`Fin 2 → Fin 3` with `T = 1`, `β ≡ 1`, non-stationary `p₀`, and non-exact `sTil = (5 / 4) • s`. -/
theorem joint_nonvacuity_uniform_se_thm_spec :
    let p₀ : (Fin 2 → Fin 3) → ℝ := fun x ↦ if x = (fun _ ↦ 0) then 1 / 5 else 1 / 10
    let β : ℝ → ℝ := fun _ ↦ 1; let Q := uniformRateMatrix (Fin 3) 2 β
    let p := forwardMarginal (uniformTokGenerator (Fin 3)) 2 β 1 p₀
    let s := fun t ↦ discreteScore (p t); let sTil := fun t x y ↦ (5 / 4 : ℝ) * s t x y
    ProbabilityTheory.IsProbDist p₀ ∧ p₀ ≠ uniformBaseDist (Fin 3) 2 ∧
      IsIntegrableRateMatrix Q 1 ∧ IsIntegrableRateMatrix (approxRevGen Q sTil) 1 ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 1))) ∧
      (∀ t ∈ Icc 0 1, ∀ x y, x ≠ y → 0 ≤ sTil t x y) ∧
      (∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
        sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2)) ∧
      sTil 0 (fun _ ↦ 0) (fun _ ↦ 1) ≠ s 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ∀ ψ : (Fin 2 → Fin 3) → ℝ,
        |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal Q sTil 1 (uniformBaseDist (Fin 3) 2) 0 x *
            ψ x| ≤ 2 * ‖ψ‖ * ((2 : ℝ) * Real.exp (-∫ t in (0 : ℝ)..1, β t) +
          Real.sqrt (2 * (2 : ℕ)) * Real.sqrt (∫ t in (0 : ℝ)..1, β t) *
            Real.sqrt (seLoss Q p s sTil 1 +
              (2 / 3 : ℝ) * cubicRemainderLossUniform (Fin 3) 2 β p s sTil 1)) := by
  obtain ⟨hp₀, hp₀_ne, _, hQ_int, hint_rev, hsTil_meas, hsTil_nn, hsTil_bdd, _, hne0⟩ :=
    witness_model_setup
  exact ⟨hp₀, hp₀_ne, hQ_int, hint_rev, hsTil_meas, hsTil_nn, hsTil_bdd, hne0,
    abs_expectation_sub_uniform_se_le 2 zero_le_one (fun _ _ ↦ zero_le_one)
      intervalIntegrable_const hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd⟩

/-- Joint intended-domain non-vacuity of the Case 3(a) and Case 3(b) general-rate bounds on
`Fin 2 → Fin 3` with `T = 1`, `Q = uniformRateMatrix (Fin 3) 2 (fun _ ↦ 1)`, non-stationary `p₀`,
`pBase = uniformBaseDist (Fin 3) 2`, and non-exact `sTil = (5 / 4) • s`. -/
theorem joint_nonvacuity_general_rate_thm_spec :
    let p₀ : (Fin 2 → Fin 3) → ℝ := fun x ↦ if x = (fun _ ↦ 0) then 1 / 5 else 1 / 10
    let pBase : (Fin 2 → Fin 3) → ℝ := uniformBaseDist (Fin 3) 2
    let Q := uniformRateMatrix (Fin 3) 2 (fun _ ↦ 1)
    let p := forwardMarginalGeneral Q 1 p₀
    let s := fun t ↦ discreteScore (p t); let sTil := fun t x y ↦ (5 / 4 : ℝ) * s t x y
    (∀ t ∈ Icc (0 : ℝ) 1, (Q t).IsMarkovGenerator) ∧ IsIntegrableRateMatrix Q 1 ∧
      ProbabilityTheory.IsProbDist p₀ ∧ ProbabilityTheory.IsProbDist pBase ∧ p₀ ≠ pBase ∧
      IsIntegrableRateMatrix (approxRevGen Q sTil) 1 ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 1))) ∧
      (∀ t ∈ Icc 0 1, ∀ x y, x ≠ y → 0 ≤ sTil t x y) ∧
      (∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
        sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2)) ∧
      IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (s t x y - sTil t x y) ^ 2) volume 0 1 ∧
      sTil 0 (fun _ ↦ 0) (fun _ ↦ 1) ≠ s 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      (∀ ψ : (Fin 2 → Fin 3) → ℝ,
        |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal Q sTil 1 pBase 0 x * ψ x| ≤
          2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (p 1) pBase +
            Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..1, ∑ x, p t x * exitRate (Q t) x) *
              Real.sqrt (seLoss Q p s sTil 1 +
                (2 / 3 : ℝ) * cubicRemainderLossGeneral Q p s sTil 1))) ∧
      ∀ ψ : (Fin 2 → Fin 3) → ℝ,
        |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal Q sTil 1 pBase 0 x * ψ x| ≤
          2 * ‖ψ‖ * (ProbabilityTheory.tvDistVec (p 1) pBase +
            Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..1, ∑ x, p t x * entranceRate (Q t) x) *
              Real.sqrt (wsmLoss Q p s sTil 1)) := by
  intro p₀ pBase Q p s sTil
  let pU := forwardMarginal (uniformTokGenerator (Fin 3)) 2 (fun _ ↦ 1) 1 p₀
  let sU := fun t ↦ discreteScore (pU t); let sTilU := fun t x y ↦ (5 / 4 : ℝ) * sU t x y
  obtain ⟨hp₀, hp₀_ne, hQ_gen, hQ_int, hint_revU, hsTilU_meas, hsTilU_nn, hsTilU_bdd, hwsmU_int,
    hne0U⟩ := witness_model_setup
  have hp_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t = pU t := by
    dsimp only [p, pU, Q]; rw [uniformRateMatrix_def]
    exact forwardMarginalGeneral_scaledProdGen_eq isMarkovGenerator_uniformTokGenerator 2
      zero_le_one (fun _ _ ↦ zero_le_one) intervalIntegrable_const p₀ ht
  have hsTil_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : Fin 2 → Fin 3) :
      sTil t x y = sTilU t x y := by
    dsimp only [sTil, sTilU, s, sU]; rw [hp_eq t ht]
  have hint_rev : IsIntegrableRateMatrix (approxRevGen Q sTil) 1 := by
    rw [isIntegrableRateMatrix_iff] at hint_revU ⊢; intro x y
    refine (hint_revU x y).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    by_cases hxy : x = y
    · subst hxy; simp only [approxRevGen_diag]
      congr 1; exact Finset.sum_congr rfl fun z _ ↦ by rw [hsTil_eq t ht]
    · dsimp only
      rw [approxRevGen_of_ne _ _ _ hxy, approxRevGen_of_ne _ _ _ hxy, hsTil_eq t ht]
  have hsTil_meas (x y : Fin 2 → Fin 3) :
      AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 1)) :=
    (hsTilU_meas x y).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact (hsTil_eq t ht x y).symm)
  have hsTil_nn : ∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 ≤ sTil t x y :=
    fun t ht x y hxy ↦ (hsTil_eq t ht x y).symm ▸ hsTilU_nn t ht x y hxy
  have hsTil_bdd : ∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2) := fun t ht x y hxy hpos ↦ by
    dsimp only [s, sTil] at *; rw [hp_eq t ht] at hpos ⊢; exact hsTilU_bdd t ht x y hxy hpos
  have hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x, p t x *
      ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2) volume 0 1 :=
    hwsmU_int.congr fun t ht ↦ by
      have ht0 : t ∈ Icc (0 : ℝ) 1 :=
        Ioc_subset_Icc_self (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
      simp only [s, sTil, hp_eq t ht0]; rfl
  have hne0 : sTil 0 (fun _ ↦ 0) (fun _ ↦ 1) ≠ s 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
    have h0 : p 0 = pU 0 := hp_eq 0 ⟨le_rfl, zero_le_one⟩
    dsimp only [sTil, s]; rw [h0]; exact hne0U
  exact ⟨hQ_gen, hQ_int, hp₀, isProbDist_uniformBaseDist (Fin 3) 2, hp₀_ne, hint_rev, hsTil_meas,
    hsTil_nn, hsTil_bdd, hwsm_int, hne0,
    abs_expectation_sub_general_se_le zero_le_one hQ_gen hQ_int hp₀ pBase hsTil_meas hsTil_nn
      hint_rev hsTil_bdd,
    abs_expectation_sub_general_wsm_le zero_le_one hQ_gen hQ_int hp₀ pBase hsTil_meas hsTil_nn
      hint_rev hwsm_int⟩

end NonVacuity

end Papers.arxiv_2605_17232
