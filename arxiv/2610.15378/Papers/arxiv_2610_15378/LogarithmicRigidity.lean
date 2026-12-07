module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "The sharp constant in the Chang--Marshall inequality", arXiv:2610.15378 (v2),
   https://arxiv.org/abs/2610.15378v2. Original paper copyright (c) 2026 Rupert L. Frank and
   Paata Ivanisvili, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_15378.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithmic-Derivative Fourier-Recurrence Rigidity (`arXiv:2610.15378`)

Formalizes the logarithmic-derivative Fourier-recurrence rigidity argument showing that any
non-identically-zero analytic function `f` on the open unit disk `Metric.ball (0 : ℂ) 1` with
`f 0 = 0` whose normalized radial dilations satisfy the pointwise circle Cauchy--Schwarz equality
identity `‖(g_r)'‖^2 = C_r ‖g_r‖^2 exp(‖g_r‖^2)` on all sufficiently small circles must be a
monomial `z ↦ c * z ^ m`.

## Main declarations

* `Complex.eq_zero_of_taylor_log_recurrence`: algebraic contradiction proving that Taylor
  coefficients `a n` vanish for all `n > m` whenever `a m ≠ 0` (`m ≥ 1`) and `a` satisfies the
  logarithmic-derivative recurrence `a (n + k) = n * ℓ k * a n` (`n ≥ m`, `k ≥ 1`, `a n ≠ 0`).
* `Complex.eq_const_mul_pow_of_forall_circle_deriv_sq_eq`: if `f` is analytic on
  `Metric.ball (0 : ℂ) 1`, not identically zero, with `f 0 = 0`, and its normalized radial
  dilations satisfy `‖deriv (normalizedRadialDilation f r) z‖ ^ 2 = C * ‖g_r z‖ ^ 2 *
  Real.exp (‖g_r z‖ ^ 2)` on `Metric.sphere (0 : ℂ) 1` for all `r ∈ Set.Ioo (0 : ℝ) r₀`, then
  `f z = c * z ^ analyticOrderNatAt f 0` on `Metric.ball (0 : ℂ) 1` for some `c ≠ 0`.

## Source correspondence

* `main__CM_.tex` (`arXiv:2610.15378v2`):
  - Section 3, `\eqref{eq:log-T}`--`\eqref{eq:recurrence}` (used in the proof of
    `\label{prop:monotonicitysharp}`, lines 282--358):
    `Complex.eq_zero_of_taylor_log_recurrence` and
    `Complex.eq_const_mul_pow_of_forall_circle_deriv_sq_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real ENNReal NNReal Interval

namespace Complex

/-! ### 1. Taylor Recurrence Contradiction -/

section Recurrence

/-- Algebraic Taylor-recurrence rigidity: if `1 ≤ m`, `a m ≠ 0`, and `a (n + k) = n * ℓ k * a n`
for all `n ≥ m` and `k ≥ 1` whenever `a n ≠ 0`, then `a n = 0` for all `n > m`. -/
theorem eq_zero_of_taylor_log_recurrence {a : ℕ → ℂ} {ℓ : ℕ → ℂ} {m : ℕ}
    (hm : 1 ≤ m) (ham : a m ≠ 0)
    (hrec : ∀ n ≥ m, ∀ k ≥ 1, a n ≠ 0 → a (n + k) = (n : ℂ) * ℓ k * a n) :
    ∀ n > m, a n = 0 := by
  intro n hnm
  by_contra han
  set j : ℕ := n - m
  have hj1 : 1 ≤ j := Nat.sub_pos_of_lt hnm
  have hnj : m + j = n := Nat.add_sub_cancel' hnm.le
  have hmj_ne : a (m + j) ≠ 0 := by rwa [hnj]
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have hj_c : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hj1)
  have hmj_c : (m : ℂ) + (j : ℂ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.add_pos_left hm j).ne'
  have h1 : a (m + j) = (m : ℂ) * ℓ j * a m := hrec m le_rfl j hj1 ham
  have hlj : ℓ j ≠ 0 := fun h0 ↦ hmj_ne (by rw [h1, h0, mul_zero, zero_mul])
  have h2 : a (m + 2 * j) = (m : ℂ) * ((m : ℂ) + (j : ℂ)) * ℓ j ^ 2 * a m := by
    rw [show m + 2 * j = (m + j) + j by omega,
      hrec (m + j) (Nat.le_add_right m j) j hj1 hmj_ne, h1]
    push_cast
    ring
  have hm2j_ne : a (m + 2 * j) ≠ 0 := by
    rw [h2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm_c hmj_c) (pow_ne_zero 2 hlj)) ham
  have h3 : a (m + 2 * j) = (m : ℂ) * ℓ (2 * j) * a m :=
    hrec m le_rfl (2 * j) (by omega) ham
  have hl2j : ℓ (2 * j) = ((m : ℂ) + (j : ℂ)) * ℓ j ^ 2 := by
    have heq : (m : ℂ) * a m * ℓ (2 * j) =
        (m : ℂ) * a m * (((m : ℂ) + (j : ℂ)) * ℓ j ^ 2) := by
      calc
        (m : ℂ) * a m * ℓ (2 * j) = (m : ℂ) * ℓ (2 * j) * a m := by ring
        _ = a (m + 2 * j) := h3.symm
        _ = (m : ℂ) * ((m : ℂ) + (j : ℂ)) * ℓ j ^ 2 * a m := h2
        _ = (m : ℂ) * a m * (((m : ℂ) + (j : ℂ)) * ℓ j ^ 2) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hm_c ham) heq
  have h4a : a (m + 3 * j) = (m : ℂ) * ((m : ℂ) + (j : ℂ)) ^ 2 * ℓ j ^ 3 * a m := by
    rw [show m + 3 * j = (m + j) + 2 * j by omega,
      hrec (m + j) (Nat.le_add_right m j) (2 * j) (by omega) hmj_ne, h1, hl2j]
    push_cast
    ring
  have h4b : a (m + 3 * j) =
      (m : ℂ) * ((m : ℂ) + 2 * (j : ℂ)) * ((m : ℂ) + (j : ℂ)) * ℓ j ^ 3 * a m := by
    rw [show m + 3 * j = (m + 2 * j) + j by omega,
      hrec (m + 2 * j) (Nat.le_add_right m (2 * j)) j hj1 hm2j_ne, h2]
    push_cast
    ring
  have hdiff : (m : ℂ) * (j : ℂ) * ((m : ℂ) + (j : ℂ)) * ℓ j ^ 3 * a m = 0 := by
    calc
      (m : ℂ) * (j : ℂ) * ((m : ℂ) + (j : ℂ)) * ℓ j ^ 3 * a m
          = (m : ℂ) * ((m : ℂ) + 2 * (j : ℂ)) * ((m : ℂ) + (j : ℂ)) * ℓ j ^ 3 * a m -
              (m : ℂ) * ((m : ℂ) + (j : ℂ)) ^ 2 * ℓ j ^ 3 * a m := by ring
      _ = a (m + 3 * j) - a (m + 3 * j) := by rw [← h4b, ← h4a]
      _ = 0 := sub_self _
  have hne : (m : ℂ) * (j : ℂ) * ((m : ℂ) + (j : ℂ)) * ℓ j ^ 3 * a m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm_c hj_c) hmj_c) (pow_ne_zero 3 hlj)) ham
  exact hne hdiff

end Recurrence

/-! ### 2. Circle Fourier Extraction Helpers -/

section CircleFourier

private lemma integral_exp_int_mul_I_mul (m : ℤ) :
    ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (((m : ℂ) * Complex.I) * (θ : ℂ)) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp
    field_simp [hpi]
  · have hm_c : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero hm_c Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hper : Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]

private lemma unitCircleParam_pow_mul_star_pow (n k : ℕ) (θ : ℝ) :
    unitCircleParam θ ^ n * star (unitCircleParam θ ^ k) =
      Complex.exp ((((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
  rw [unitCircleParam_def, star_pow, ← Complex.exp_nat_mul, star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma star_unitCircleParam_pow_mul_star_pow (n k : ℕ) (θ : ℝ) :
    star (unitCircleParam θ ^ n) * star (unitCircleParam θ ^ k) =
      Complex.exp (((-((n : ℤ) + (k : ℤ)) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
  rw [unitCircleParam_def, star_pow, star_pow, star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourier_coeff_of_analyticOnNhd {g : ℂ → ℂ} {R r : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) R)) (hr0 : 0 ≤ r) (hrR : r < R) (k : ℕ) :
    ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ k) =
      diskTaylorCoeff g k * (r : ℂ) ^ k := by
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    (diskTaylorCoeff g n * ((r : ℂ) * unitCircleParam θ) ^ n) * star (unitCircleParam θ ^ k)
  have hmem : ∀ θ : ℝ, (r : ℂ) * unitCircleParam θ ∈ ball (0 : ℂ) R := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    exact hrR
  have hsum : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        g ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ k)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ ‖diskTaylorCoeff g n‖ * r ^ n) ?_ ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (F n) := by
        dsimp [F]
        have huc := continuous_unitCircleParam
        fun_prop
      exact hcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun θ _ ↦ ?_
      dsimp [F]
      simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_of_nonneg hr0,
        norm_unitCircleParam, one_pow, mul_one, le_refl]
    · exact ae_of_all _ fun _ _ ↦ summable_norm_diskTaylorCoeff_mul_pow hg hr0 hrR
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun θ _ ↦ ?_
      exact (hasSum_diskTaylorCoeff_mul_pow hg (hmem θ)).mul_right _
  have hmul := hsum.mul_left ((2 * Real.pi : ℂ)⁻¹)
  have heq : (fun n : ℕ ↦ ((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ) =
      fun n : ℕ ↦ if n = k then diskTaylorCoeff g k * (r : ℂ) ^ k else 0 := by
    ext n
    have hFn : (fun θ : ℝ ↦ F n θ) =
        fun θ : ℝ ↦ (diskTaylorCoeff g n * (r : ℂ) ^ n) *
          (unitCircleParam θ ^ n * star (unitCircleParam θ ^ k)) := by
      ext θ
      dsimp [F]
      rw [mul_pow]
      ring
    rw [hFn, intervalIntegral.integral_const_mul, mul_left_comm]
    simp_rw [unitCircleParam_pow_mul_star_pow n k]
    rw [integral_exp_int_mul_I_mul ((n : ℤ) - (k : ℤ))]
    split_ifs with hnk hnk_z
    · obtain rfl : n = k := by omega
      rw [mul_one]
    · exfalso; omega
    · exfalso; omega
    · rw [mul_zero]
  rw [heq] at hmul
  exact hmul.unique (hasSum_ite_eq k (diskTaylorCoeff g k * (r : ℂ) ^ k))

private lemma fourier_coeff_star_of_analyticOnNhd {g : ℂ → ℂ} {R r : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) R)) (hr0 : 0 ≤ r) (hrR : r < R)
    {k : ℕ} (hk : 1 ≤ k) :
    ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          star (g ((r : ℂ) * unitCircleParam θ)) * star (unitCircleParam θ ^ k) = 0 := by
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    star (diskTaylorCoeff g n * ((r : ℂ) * unitCircleParam θ) ^ n) * star (unitCircleParam θ ^ k)
  have hmem : ∀ θ : ℝ, (r : ℂ) * unitCircleParam θ ∈ ball (0 : ℂ) R := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    exact hrR
  have hsum : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        star (g ((r : ℂ) * unitCircleParam θ)) * star (unitCircleParam θ ^ k)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ ‖diskTaylorCoeff g n‖ * r ^ n) ?_ ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (F n) := by
        dsimp [F]
        have huc := continuous_unitCircleParam
        fun_prop
      exact hcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun θ _ ↦ ?_
      dsimp [F]
      simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_of_nonneg hr0,
        norm_unitCircleParam, one_pow, mul_one, le_refl]
    · exact ae_of_all _ fun _ _ ↦ summable_norm_diskTaylorCoeff_mul_pow hg hr0 hrR
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun θ _ ↦ ?_
      have hstar : HasSum (fun n : ℕ ↦ star (diskTaylorCoeff g n *
          ((r : ℂ) * unitCircleParam θ) ^ n)) (star (g ((r : ℂ) * unitCircleParam θ))) :=
        Complex.conjCLE.toContinuousLinearMap.hasSum (hasSum_diskTaylorCoeff_mul_pow hg (hmem θ))
      exact hstar.mul_right _
  have hmul := hsum.mul_left ((2 * Real.pi : ℂ)⁻¹)
  have heq : (fun n : ℕ ↦ ((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ) =
      fun _ : ℕ ↦ (0 : ℂ) := by
    ext n
    have hFn : (fun θ : ℝ ↦ F n θ) =
        fun θ : ℝ ↦ (star (diskTaylorCoeff g n) * (r : ℂ) ^ n) *
          (star (unitCircleParam θ ^ n) * star (unitCircleParam θ ^ k)) := by
      ext θ
      dsimp [F]
      simp only [mul_pow, map_mul, map_pow, Complex.conj_ofReal]
      ring
    rw [hFn, intervalIntegral.integral_const_mul, mul_left_comm]
    simp_rw [star_unitCircleParam_pow_mul_star_pow n k]
    rw [integral_exp_int_mul_I_mul (-((n : ℤ) + (k : ℤ)))]
    have hne : -((n : ℤ) + (k : ℤ)) ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  rw [heq] at hmul
  exact hmul.unique hasSum_zero

private lemma fourier_coeff_norm_sq_of_analyticOnNhd {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦
        diskTaylorCoeff f (n + k) * star (diskTaylorCoeff f n) * (r : ℂ) ^ (2 * n + k))
      (((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ) * star (unitCircleParam θ ^ k)) := by
  have hmem : ∀ θ : ℝ, (r : ℂ) * unitCircleParam θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    exact hr1
  have hf_cont : Continuous (fun θ : ℝ ↦ f ((r : ℂ) * unitCircleParam θ)) :=
    hf.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam) hmem
  have hf_cont_on : ContinuousOn (fun θ : ℝ ↦ f ((r : ℂ) * unitCircleParam θ))
      (Icc (0 : ℝ) (2 * Real.pi)) := hf_cont.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont_on
  set M : ℝ := max B 0
  have hM : ∀ θ ∈ Ι (0 : ℝ) (2 * Real.pi), ‖f ((r : ℂ) * unitCircleParam θ)‖ ≤ M :=
    fun θ hθ ↦ (hB θ (uIcc_of_le Real.two_pi_pos.le ▸ uIoc_subset_uIcc hθ)).trans (le_max_left _ _)
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    f ((r : ℂ) * unitCircleParam θ) *
      star (diskTaylorCoeff f n * ((r : ℂ) * unitCircleParam θ) ^ n) *
      star (unitCircleParam θ ^ k)
  have hnorm_sq : ∀ θ : ℝ, ((‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ) =
      f ((r : ℂ) * unitCircleParam θ) * star (f ((r : ℂ) * unitCircleParam θ)) := fun θ ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hsum : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ) * star (unitCircleParam θ ^ k)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ M * (‖diskTaylorCoeff f n‖ * r ^ n)) ?_ ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (F n) :=
        (hf_cont.mul ((continuous_const.mul
          ((continuous_const.mul continuous_unitCircleParam).pow n)).star)).mul
          (continuous_unitCircleParam.pow k).star
      exact hcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun θ hθ ↦ ?_
      dsimp [F]
      simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_of_nonneg hr0,
        norm_unitCircleParam, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right (hM θ hθ) (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))
    · exact ae_of_all _ fun _ _ ↦ (summable_norm_diskTaylorCoeff_mul_pow hf hr0 hr1).mul_left M
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun θ _ ↦ ?_
      rw [hnorm_sq θ]
      have hstar : HasSum (fun n : ℕ ↦ star (diskTaylorCoeff f n *
          ((r : ℂ) * unitCircleParam θ) ^ n)) (star (f ((r : ℂ) * unitCircleParam θ))) :=
        Complex.conjCLE.toContinuousLinearMap.hasSum (hasSum_diskTaylorCoeff_mul_pow hf (hmem θ))
      have hmul := (hstar.mul_left (f ((r : ℂ) * unitCircleParam θ))).mul_right
        (star (unitCircleParam θ ^ k))
      exact hmul.congr_fun fun n ↦ by dsimp [F]
  have hmul := hsum.mul_left ((2 * Real.pi : ℂ)⁻¹)
  refine hmul.congr_fun fun n ↦ ?_
  have hFn : (fun θ : ℝ ↦ F n θ) =
      fun θ : ℝ ↦ (star (diskTaylorCoeff f n) * (r : ℂ) ^ n) *
        (f ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ (n + k))) := by
    ext θ
    dsimp [F]
    simp only [mul_pow, pow_add, map_mul, map_pow, Complex.conj_ofReal]
    ring
  rw [hFn, intervalIntegral.integral_const_mul, mul_left_comm,
    fourier_coeff_of_analyticOnNhd hf hr0 hr1 (n + k),
    show 2 * n + k = n + (n + k) by omega, pow_add]
  ring

end CircleFourier

/-! ### 3. Power-Series Identity Helpers -/

section PowerSeriesIdentity

private lemma summable_norm_taylor_prod_mul_sq_pow {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦
      ‖diskTaylorCoeff f (n + k) * star (diskTaylorCoeff f n)‖ * (r ^ 2) ^ n) := by
  have hs := summable_norm_diskTaylorCoeff_mul_pow hf hr0.le hr1
  have hs_shift : Summable (fun n : ℕ ↦ ‖diskTaylorCoeff f (n + k)‖ * r ^ n) := by
    have h1 := (summable_nat_add_iff k).mpr hs
    have h2 := h1.mul_left ((r ^ k)⁻¹)
    refine h2.congr fun n ↦ ?_
    rw [pow_add]
    field_simp [pow_ne_zero k hr0.ne']
  have hbound : Summable (fun n : ℕ ↦
      (∑' m : ℕ, ‖diskTaylorCoeff f (m + k)‖ * r ^ m) * (‖diskTaylorCoeff f n‖ * r ^ n)) :=
    hs.mul_left _
  refine hbound.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have heq : ‖diskTaylorCoeff f (n + k) * star (diskTaylorCoeff f n)‖ * (r ^ 2) ^ n =
      (‖diskTaylorCoeff f (n + k)‖ * r ^ n) * (‖diskTaylorCoeff f n‖ * r ^ n) := by
    rw [Complex.star_def, norm_mul, Complex.norm_conj, ← pow_mul, two_mul, pow_add]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (hs_shift.le_tsum n fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
    (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))

private lemma coeff_eq_of_tsum_pow_eq_on_Ioo {c₁ c₂ : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (h1 : ∀ r ∈ Ioo (0 : ℝ) s, Summable (fun n : ℕ ↦ ‖c₁ n‖ * r ^ n))
    (h2 : ∀ r ∈ Ioo (0 : ℝ) s, Summable (fun n : ℕ ↦ ‖c₂ n‖ * r ^ n))
    (heq : ∀ r ∈ Ioo (0 : ℝ) s,
      (∑' n : ℕ, c₁ n * (r : ℂ) ^ n) = ∑' n : ℕ, c₂ n * (r : ℂ) ^ n) :
    ∀ n : ℕ, c₁ n = c₂ n := by
  let p₁ := FormalMultilinearSeries.ofScalars ℂ c₁
  let p₂ := FormalMultilinearSeries.ofScalars ℂ c₂
  let snn : ℝ≥0 := ⟨s, hs.le⟩
  have hrad_le : ∀ (c : ℕ → ℂ),
      (∀ r ∈ Ioo (0 : ℝ) s, Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n)) →
      (snn : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    intro c hc
    refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
    have hr'_lt : (r' : ℝ) < s := ENNReal.coe_lt_coe.mp hr'
    let r'' : ℝ := max (r' : ℝ) (s / 2)
    have hr''_mem : r'' ∈ Ioo (0 : ℝ) s :=
      ⟨lt_of_lt_of_le (half_pos hs) (le_max_right _ _), max_lt hr'_lt (half_lt_self hs)⟩
    have hsum'' : Summable (fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * r'' ^ n) := by
      simp_rw [FormalMultilinearSeries.ofScalars_norm]
      exact hc r'' hr''_mem
    have hsum' : Summable (fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * (r' : ℝ) ^ n) :=
      hsum''.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r'.2 (le_max_left _ _) n) (norm_nonneg _)
    exact FormalMultilinearSeries.le_radius_of_summable _ hsum'
  have hp1_rad : 0 < p₁.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hs) (hrad_le c₁ h1)
  have hp2_rad : 0 < p₂.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hs) (hrad_le c₂ h2)
  have hps1 : HasFPowerSeriesOnBall p₁.sum p₁ 0 (snn : ℝ≥0∞) :=
    (p₁.hasFPowerSeriesOnBall hp1_rad).mono (ENNReal.coe_pos.mpr hs) (hrad_le c₁ h1)
  have hps2 : HasFPowerSeriesOnBall p₂.sum p₂ 0 (snn : ℝ≥0∞) :=
    (p₂.hasFPowerSeriesOnBall hp2_rad).mono (ENNReal.coe_pos.mpr hs) (hrad_le c₂ h2)
  have han1 : AnalyticOnNhd ℂ p₁.sum (ball (0 : ℂ) s) := by
    have h := hps1.analyticOnNhd
    rwa [Metric.eball_coe] at h
  have han2 : AnalyticOnNhd ℂ p₂.sum (ball (0 : ℂ) s) := by
    have h := hps2.analyticOnNhd
    rwa [Metric.eball_coe] at h
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), p₁.sum z = p₂.sum z := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let r : ℝ := min (s / 2) (δ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hs) (half_pos hδ)
    have hr_mem : r ∈ Ioo (0 : ℝ) s := ⟨hr_pos, (min_le_left _ _).trans_lt (half_lt_self hs)⟩
    have hz_mem : (r : ℂ) ∈ ball (0 : ℂ) δ ∩ {(0 : ℂ)}ᶜ := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      · exact Complex.ofReal_ne_zero.mpr hr_pos.ne'
    refine ⟨(r : ℂ), hδ_sub hz_mem, ?_⟩
    change FormalMultilinearSeries.ofScalarsSum c₁ (r : ℂ) =
      FormalMultilinearSeries.ofScalarsSum c₂ (r : ℂ)
    rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
    simpa only [smul_eq_mul] using heq r hr_mem
  have heqOn : Set.EqOn p₁.sum p₂.sum (ball (0 : ℂ) s) :=
    han1.eqOn_of_preconnected_of_frequently_eq han2 (convex_ball (0 : ℂ) s).isPreconnected
      (mem_ball_self hs) hfreq
  have hev : p₁.sum =ᶠ[𝓝 (0 : ℂ)] p₂.sum :=
    eventually_of_mem (ball_mem_nhds (0 : ℂ) hs) fun _ hz ↦ heqOn hz
  have hp_eq : p₁ = p₂ :=
    hps1.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hps2.hasFPowerSeriesAt hev
  have hc_eq : c₁ = c₂ := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hp_eq
  exact fun n ↦ congrFun hc_eq n

end PowerSeriesIdentity

/-! ### 4. Logarithmic-Derivative Construction & Circle Identity Rigidity -/

section LogDerivativeRigidity

private lemma exists_radius_logDeriv_factor {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) :
    ∃ (m : ℕ) (u T L : ℂ → ℂ) (ρ : ℝ),
      1 ≤ m ∧
      analyticOrderAt f 0 = (m : ℕ∞) ∧
      AnalyticOnNhd ℂ u (ball (0 : ℂ) 1) ∧
      diskTaylorCoeff f m ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, f z = z ^ m * u z) ∧
      ρ ∈ Ioo (0 : ℝ) 1 ∧
      AnalyticOnNhd ℂ L (ball (0 : ℂ) ρ) ∧
      L 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) ρ, u z ≠ 0 ∧ T z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → z * deriv f z / f z = T z) ∧
      (∀ z ∈ ball (0 : ℂ) ρ,
        Real.log (‖T z‖ ^ 2) = 2 * Real.log (m : ℝ) + 2 * (L z).re) := by
  let m : ℕ := analyticOrderNatAt f 0
  have hfin : analyticOrderAt f 0 ≠ ⊤ := analyticOrderAt_ne_top_of_not_eqOn_zero hf hne
  have hm : 1 ≤ m := one_le_analyticOrderNatAt_of_apply_zero hf hne hf0
  have hord : analyticOrderAt f 0 = (m : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  have ham : diskTaylorCoeff f m ≠ 0 := diskTaylorCoeff_ne_zero_of_analyticOrderAt hf hord
  obtain ⟨u, hu_an, hu0, _, hu_eq⟩ := exists_eq_pow_mul_of_analyticOrderAt_eq hf hord
  let T : ℂ → ℂ := fun z ↦ (m : ℂ) + z * deriv u z / u z
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have hu0_ne : u 0 ≠ 0 := hu0.symm ▸ ham
  have hu_cont : ContinuousAt u 0 := (hu_an 0 (mem_ball_self zero_lt_one)).continuousAt
  have hdu_cont : ContinuousAt (deriv u) 0 :=
    (hu_an.deriv 0 (mem_ball_self zero_lt_one)).continuousAt
  have hT_cont : ContinuousAt T 0 :=
    continuousAt_const.add ((continuousAt_id.mul hdu_cont).div hu_cont hu0_ne)
  have hT0 : T 0 = (m : ℂ) := by simp [T]
  have hre_cont : ContinuousAt (fun z : ℂ ↦ (T z / (m : ℂ)).re) 0 :=
    Complex.continuous_re.continuousAt.comp (hT_cont.div_const (m : ℂ))
  have hre0 : 0 < (T 0 / (m : ℂ)).re := by rw [hT0, div_self hm_c]; simp
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ),
      z ∈ ball (0 : ℂ) 1 ∧ u z ≠ 0 ∧ 0 < (T z / (m : ℂ)).re :=
    (isOpen_ball.eventually_mem (mem_ball_self zero_lt_one)).and
      ((hu_cont.eventually_ne hu0_ne).and (hre_cont.eventually (lt_mem_nhds hre0)))
  obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp hev
  let ρ : ℝ := min ρ₀ (1 / 2)
  have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hρ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hball_sub : ball (0 : ℂ) ρ ⊆ ball (0 : ℂ) 1 := ball_subset_ball hρ_mem.2.le
  have h_props : ∀ z ∈ ball (0 : ℂ) ρ, u z ≠ 0 ∧ 0 < (T z / (m : ℂ)).re := fun z hz ↦
    (hρ₀_sub (ball_subset_ball (min_le_left _ _) hz)).2
  have h_slit : ∀ z ∈ ball (0 : ℂ) ρ, T z / (m : ℂ) ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (h_props z hz).2)
  have hT_ne : ∀ z ∈ ball (0 : ℂ) ρ, T z ≠ 0 := fun z hz h0 ↦
    Complex.slitPlane_ne_zero (h_slit z hz) (by rw [h0, zero_div])
  have hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) ρ) :=
    (hu_an.mono hball_sub).differentiableOn
  have hdu_diff : DifferentiableOn ℂ (deriv u) (ball (0 : ℂ) ρ) :=
    (hu_an.deriv.mono hball_sub).differentiableOn
  have hT_diff : DifferentiableOn ℂ T (ball (0 : ℂ) ρ) :=
    (differentiableOn_const (m : ℂ)).add
      ((differentiableOn_id.mul hdu_diff).div hu_diff fun z hz ↦ (h_props z hz).1)
  have hTm_diff : DifferentiableOn ℂ (fun z ↦ T z / (m : ℂ)) (ball (0 : ℂ) ρ) :=
    hT_diff.div_const (m : ℂ)
  have hTm_an : AnalyticOnNhd ℂ (fun z ↦ T z / (m : ℂ)) (ball (0 : ℂ) ρ) :=
    hTm_diff.analyticOnNhd isOpen_ball
  let L : ℂ → ℂ := fun z ↦ Complex.log (T z / (m : ℂ))
  have hL_an : AnalyticOnNhd ℂ L (ball (0 : ℂ) ρ) := hTm_an.clog h_slit
  have hL0 : L 0 = 0 := by simp [L, hT0, div_self hm_c]
  have h_logDeriv : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → z * deriv f z / f z = T z := by
    intro z hz hz0
    have hz1 : z ∈ ball (0 : ℂ) 1 := hball_sub hz
    have hu_z : u z ≠ 0 := (h_props z hz).1
    have hzm_ne : z ^ m * u z ≠ 0 := mul_ne_zero (pow_ne_zero m hz0) hu_z
    have hfev : f =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ m * u w :=
      eventually_of_mem (isOpen_ball.mem_nhds hz1) fun w hw ↦ hu_eq w hw
    have hderiv_f : deriv f z = ((m : ℂ) * z ^ (m - 1)) * u z + z ^ m * deriv u z := by
      rw [hfev.deriv_eq]
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ m) ((m : ℂ) * z ^ (m - 1)) z := by
        simpa using (hasDerivAt_pow m z)
      have hu_at : HasDerivAt u (deriv u z) z :=
        (hu_an z hz1).differentiableAt.hasDerivAt
      exact (hpow.mul hu_at).deriv
    have hpow_m : z * z ^ (m - 1) = z ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hnum : z * (((m : ℂ) * z ^ (m - 1)) * u z + z ^ m * deriv u z) =
        (z ^ m * u z) * ((m : ℂ) + z * deriv u z / u z) := by
      calc
        z * (((m : ℂ) * z ^ (m - 1)) * u z + z ^ m * deriv u z)
            = (m : ℂ) * (z * z ^ (m - 1)) * u z + z ^ m * (z * deriv u z) := by ring
        _ = (m : ℂ) * z ^ m * u z + z ^ m * (u z * (z * deriv u z / u z)) := by
              rw [hpow_m, mul_div_cancel₀ _ hu_z]
        _ = (z ^ m * u z) * ((m : ℂ) + z * deriv u z / u z) := by ring
    rw [hderiv_f, hu_eq z hz1, hnum, mul_div_cancel_left₀ _ hzm_ne]
  have h_logRe : ∀ z ∈ ball (0 : ℂ) ρ,
      Real.log (‖T z‖ ^ 2) = 2 * Real.log (m : ℝ) + 2 * (L z).re := fun z hz ↦ by
    have hTz_pos : 0 < ‖T z‖ := norm_pos_iff.mpr (hT_ne z hz)
    have hLre : (L z).re = Real.log ‖T z‖ - Real.log (m : ℝ) := by
      dsimp [L]
      rw [Complex.log_re, norm_div, Complex.norm_natCast, Real.log_div hTz_pos.ne' hm_pos.ne']
    rw [Real.log_pow, Nat.cast_ofNat, hLre]
    ring
  exact ⟨m, u, T, L, ρ, hm, hord, hu_an, ham, hu_eq, hρ_mem, hL_an, hL0,
    fun z hz ↦ ⟨(h_props z hz).1, hT_ne z hz⟩, h_logDeriv, h_logRe⟩

private lemma circle_log_eq_of_cs {f u T : ℂ → ℂ} {m : ℕ} {ρ r C : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hr0 : 0 < r) (hr_ρ : r < ρ) (hr_1 : r < 1)
    (hu_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = z ^ m * u z)
    (hT_ne : ∀ z ∈ ball (0 : ℂ) ρ, u z ≠ 0 ∧ T z ≠ 0)
    (h_logDeriv : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → z * deriv f z / f z = T z)
    (hC_pos : 0 < C)
    (hC : ∀ z ∈ sphere (0 : ℂ) 1,
      ‖deriv (normalizedRadialDilation f r) z‖ ^ 2 =
        C * ‖normalizedRadialDilation f r z‖ ^ 2 *
          Real.exp (‖normalizedRadialDilation f r z‖ ^ 2)) :
    ∀ θ : ℝ, Real.log (‖T ((r : ℂ) * unitCircleParam θ)‖ ^ 2) =
      Real.log C + ‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 /
        dirichletIntegral (fun w ↦ f ((r : ℂ) * w)) := by
  intro θ
  let D : ℝ := dirichletIntegral (fun w ↦ f ((r : ℂ) * w))
  have hD_pos : 0 < D := dirichletIntegral_comp_mul_pos hf hne hf0 ⟨hr0, hr_1⟩
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hsqrt_norm : ‖((Real.sqrt D : ℝ) : ℂ)‖ = Real.sqrt D :=
    Complex.norm_of_nonneg hsqrt_pos.le
  let w : ℂ := unitCircleParam θ
  let z : ℂ := (r : ℂ) * w
  have hw_sph : w ∈ sphere (0 : ℂ) 1 := unitCircleParam_mem_unitCircleSet θ
  have hz_norm : ‖z‖ = r := by
    dsimp [z, w]
    rw [norm_mul, Complex.norm_of_nonneg hr0.le, norm_unitCircleParam, mul_one]
  have hz_ρ : z ∈ ball (0 : ℂ) ρ := by rwa [mem_ball_zero_iff, hz_norm]
  have hz_1 : z ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, hz_norm]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hr0.ne')
  have hu_z : u z ≠ 0 := (hT_ne z hz_ρ).1
  have hfz_ne : f z ≠ 0 := by
    rw [hu_eq z hz_1]
    exact mul_ne_zero (pow_ne_zero m hz_ne) hu_z
  have hderiv_g : deriv (normalizedRadialDilation f r) w =
      deriv f z * (r : ℂ) / ((Real.sqrt D : ℝ) : ℂ) := by
    have hfun : normalizedRadialDilation f r =
        fun v : ℂ ↦ ((Real.sqrt D : ℝ) : ℂ)⁻¹ * f ((r : ℂ) * v) := by
      ext v
      rw [normalizedRadialDilation_def, div_eq_mul_inv, mul_comm]
    rw [hfun, deriv_const_mul_field, deriv_comp_mul_left]
    dsimp [z]
    rw [div_eq_mul_inv]
    ring
  have h_norm_dg : ‖deriv (normalizedRadialDilation f r) w‖ ^ 2 =
      ‖T z‖ ^ 2 * ‖normalizedRadialDilation f r w‖ ^ 2 := by
    rw [hderiv_g, normalizedRadialDilation_def]
    change ‖deriv f z * (r : ℂ) / ((Real.sqrt D : ℝ) : ℂ)‖ ^ 2 =
      ‖T z‖ ^ 2 * ‖f z / ((Real.sqrt D : ℝ) : ℂ)‖ ^ 2
    have hr_norm_eq : ‖deriv f z * (r : ℂ)‖ = ‖T z‖ * ‖f z‖ := by
      rw [← h_logDeriv z hz_ρ hz_ne, norm_div, norm_mul, norm_mul, hz_norm,
        Complex.norm_of_nonneg hr0.le, mul_comm r ‖deriv f z‖,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hfz_ne)]
    rw [norm_div, norm_div, hr_norm_eq, div_pow, div_pow, mul_pow]
    ring
  have hg_pos : 0 < ‖normalizedRadialDilation f r w‖ ^ 2 := by
    rw [normalizedRadialDilation_def]
    change 0 < ‖f z / ((Real.sqrt D : ℝ) : ℂ)‖ ^ 2
    rw [norm_div, hsqrt_norm]
    exact sq_pos_of_pos (div_pos (norm_pos_iff.mpr hfz_ne) hsqrt_pos)
  have hcs_w := hC w hw_sph
  rw [h_norm_dg] at hcs_w
  have hT_sq_eq : ‖T z‖ ^ 2 = C * Real.exp (‖normalizedRadialDilation f r w‖ ^ 2) :=
    mul_right_cancel₀ hg_pos.ne' (by linarith)
  have hnorm_g_sq : ‖normalizedRadialDilation f r w‖ ^ 2 = ‖f z‖ ^ 2 / D := by
    rw [normalizedRadialDilation_def]
    change ‖f z / ((Real.sqrt D : ℝ) : ℂ)‖ ^ 2 = ‖f z‖ ^ 2 / D
    rw [norm_div, hsqrt_norm, div_pow, Real.sq_sqrt hD_pos.le]
  rw [hT_sq_eq, Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hnorm_g_sq]

private lemma fourier_extract_circle_log_eq {f T L : ℂ → ℂ} {m : ℕ} {ρ r C D : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hr0 : 0 ≤ r) (hr_ρ : r < ρ)
    (hL_an : AnalyticOnNhd ℂ L (ball (0 : ℂ) ρ))
    (h_logRe : ∀ z ∈ ball (0 : ℂ) ρ,
      Real.log (‖T z‖ ^ 2) = 2 * Real.log (m : ℝ) + 2 * (L z).re)
    (h_log_eq : ∀ θ : ℝ, Real.log (‖T ((r : ℂ) * unitCircleParam θ)‖ ^ 2) =
      Real.log C + ‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 / D)
    {k : ℕ} (hk : 1 ≤ k) :
    diskTaylorCoeff L k * (r : ℂ) ^ k =
      (D : ℂ)⁻¹ * ∑' n : ℕ, diskTaylorCoeff f (n + k) * star (diskTaylorCoeff f n) *
        (r : ℂ) ^ (2 * n + k) := by
  have hr_1 : r < 1 := hr_ρ.trans hρ.2
  have hmem_ρ : ∀ θ : ℝ, (r : ℂ) * unitCircleParam θ ∈ ball (0 : ℂ) ρ := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    exact hr_ρ
  have hmem_1 : ∀ θ : ℝ, (r : ℂ) * unitCircleParam θ ∈ ball (0 : ℂ) 1 := fun θ ↦
    ball_subset_ball hρ.2.le (hmem_ρ θ)
  have h_pt_c : ∀ θ : ℝ,
      (((2 * Real.pi : ℂ)⁻¹) *
        ((((2 * Real.log (m : ℝ) : ℝ) : ℂ) + L ((r : ℂ) * unitCircleParam θ) +
            star (L ((r : ℂ) * unitCircleParam θ))) *
          star (unitCircleParam θ ^ k))) =
      ((2 * Real.pi : ℂ)⁻¹) *
        ((((Real.log C : ℝ) : ℂ) +
            (D : ℂ)⁻¹ * ((‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ)) *
          star (unitCircleParam θ ^ k)) := by
    intro θ
    have hre_c : ((2 * (L ((r : ℂ) * unitCircleParam θ)).re : ℝ) : ℂ) =
        L ((r : ℂ) * unitCircleParam θ) + star (L ((r : ℂ) * unitCircleParam θ)) := by
      rw [Complex.star_def, Complex.add_conj]
    have h_lhs_r := h_logRe ((r : ℂ) * unitCircleParam θ) (hmem_ρ θ)
    have h_eq_c : ((Real.log (‖T ((r : ℂ) * unitCircleParam θ)‖ ^ 2) : ℝ) : ℂ) =
        ((Real.log C + ‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 / D : ℝ) : ℂ) :=
      congrArg (fun x : ℝ ↦ (x : ℂ)) (h_log_eq θ)
    have h_lhs_c : ((Real.log (‖T ((r : ℂ) * unitCircleParam θ)‖ ^ 2) : ℝ) : ℂ) =
        ((2 * Real.log (m : ℝ) : ℝ) : ℂ) + L ((r : ℂ) * unitCircleParam θ) +
          star (L ((r : ℂ) * unitCircleParam θ)) := by
      rw [h_lhs_r, Complex.ofReal_add, hre_c, add_assoc]
    rw [← h_lhs_c, h_eq_c]
    simp [div_eq_inv_mul]
  have hL_cont : Continuous (fun θ : ℝ ↦ L ((r : ℂ) * unitCircleParam θ)) :=
    hL_an.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam) hmem_ρ
  have hf_cont : Continuous (fun θ : ℝ ↦ f ((r : ℂ) * unitCircleParam θ)) :=
    hf.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam) hmem_1
  have h_star_k_cont : Continuous (fun θ : ℝ ↦ star (unitCircleParam θ ^ k)) := by
    have huc := continuous_unitCircleParam
    fun_prop
  have h_const_int : ∀ c : ℂ,
      ((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..(2 * Real.pi), c * star (unitCircleParam θ ^ k) =
        0 := fun c ↦ by
    rw [intervalIntegral.integral_const_mul, mul_left_comm]
    have h0 : ∀ θ : ℝ, star (unitCircleParam θ ^ k) =
        Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := fun θ ↦ by
      calc
        star (unitCircleParam θ ^ k)
            = star (unitCircleParam θ ^ 0) * star (unitCircleParam θ ^ k) := by simp
        _ = Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
              rw [star_unitCircleParam_pow_mul_star_pow 0 k θ]; simp
    simp_rw [h0]
    rw [integral_exp_int_mul_I_mul (-(k : ℤ)), ite_eq_right_iff.mpr (by intro h; omega),
      mul_zero]
  have h_int_eq := congrArg (fun g : ℝ → ℂ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ)
    (funext h_pt_c)
  have h_lhs_val :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * Real.pi : ℂ)⁻¹) *
          ((((2 * Real.log (m : ℝ) : ℝ) : ℂ) + L ((r : ℂ) * unitCircleParam θ) +
              star (L ((r : ℂ) * unitCircleParam θ))) *
            star (unitCircleParam θ ^ k)) =
      diskTaylorCoeff L k * (r : ℂ) ^ k := by
    have hi1 : IntervalIntegrable
        (fun θ : ℝ ↦ ((2 * Real.log (m : ℝ) : ℝ) : ℂ) * star (unitCircleParam θ ^ k))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul h_star_k_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun θ : ℝ ↦ L ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ k))
        volume 0 (2 * Real.pi) :=
      (hL_cont.mul h_star_k_cont).intervalIntegrable _ _
    have hi3 : IntervalIntegrable
        (fun θ : ℝ ↦ star (L ((r : ℂ) * unitCircleParam θ)) * star (unitCircleParam θ ^ k))
        volume 0 (2 * Real.pi) :=
      (hL_cont.star.mul h_star_k_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      show (fun θ : ℝ ↦ (((2 * Real.log (m : ℝ) : ℝ) : ℂ) + L ((r : ℂ) * unitCircleParam θ) +
          star (L ((r : ℂ) * unitCircleParam θ))) * star (unitCircleParam θ ^ k)) =
        fun θ : ℝ ↦ (((2 * Real.log (m : ℝ) : ℝ) : ℂ) * star (unitCircleParam θ ^ k) +
          L ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ k)) +
          star (L ((r : ℂ) * unitCircleParam θ)) * star (unitCircleParam θ ^ k) by
        ext θ; ring,
      intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      mul_add, mul_add, h_const_int,
      fourier_coeff_of_analyticOnNhd hL_an hr0 hr_ρ k,
      fourier_coeff_star_of_analyticOnNhd hL_an hr0 hr_ρ hk, zero_add, add_zero]
  have h_rhs_val :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * Real.pi : ℂ)⁻¹) *
          ((((Real.log C : ℝ) : ℂ) +
              (D : ℂ)⁻¹ * ((‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ)) *
            star (unitCircleParam θ ^ k)) =
      (D : ℂ)⁻¹ * ∑' n : ℕ, diskTaylorCoeff f (n + k) * star (diskTaylorCoeff f n) *
        (r : ℂ) ^ (2 * n + k) := by
    have hj1 : IntervalIntegrable
        (fun θ : ℝ ↦ ((Real.log C : ℝ) : ℂ) * star (unitCircleParam θ ^ k))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul h_star_k_cont).intervalIntegrable _ _
    have hj2 : IntervalIntegrable
        (fun θ : ℝ ↦ ((D : ℂ)⁻¹ * ((‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ)) *
          star (unitCircleParam θ ^ k))
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp (hf_cont.norm.pow 2))).mul
        h_star_k_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      show (fun θ : ℝ ↦ (((Real.log C : ℝ) : ℂ) +
          (D : ℂ)⁻¹ * ((‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ)) *
          star (unitCircleParam θ ^ k)) =
        fun θ : ℝ ↦ ((Real.log C : ℝ) : ℂ) * star (unitCircleParam θ ^ k) +
          (D : ℂ)⁻¹ * (((‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ) *
            star (unitCircleParam θ ^ k)) by ext θ; ring,
      intervalIntegral.integral_add hj1 (by simpa only [mul_assoc] using hj2),
      mul_add, h_const_int, zero_add, intervalIntegral.integral_const_mul, mul_left_comm,
      ← (fourier_coeff_norm_sq_of_analyticOnNhd hf hr0 hr_1 k).tsum_eq]
  rw [← h_lhs_val, ← h_rhs_val, h_int_eq]

private lemma circle_log_deriv_identity_of_cs {f u T L : ℂ → ℂ} {m : ℕ} {r₀ ρ r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hu_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = z ^ m * u z)
    (hL_an : AnalyticOnNhd ℂ L (ball (0 : ℂ) ρ))
    (hT_ne : ∀ z ∈ ball (0 : ℂ) ρ, u z ≠ 0 ∧ T z ≠ 0)
    (h_logDeriv : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → z * deriv f z / f z = T z)
    (h_logRe : ∀ z ∈ ball (0 : ℂ) ρ,
      Real.log (‖T z‖ ^ 2) = 2 * Real.log (m : ℝ) + 2 * (L z).re)
    (hr : r ∈ Ioo (0 : ℝ) (min r₀ ρ))
    (hcs_r : ∃ C > 0, ∀ z ∈ sphere (0 : ℂ) 1,
      ‖deriv (normalizedRadialDilation f r) z‖ ^ 2 =
        C * ‖normalizedRadialDilation f r z‖ ^ 2 *
          Real.exp (‖normalizedRadialDilation f r z‖ ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, ((n : ℂ) * diskTaylorCoeff L k * ((‖diskTaylorCoeff f n‖ ^ 2 : ℝ) : ℂ)) *
        ((r ^ 2 : ℝ) : ℂ) ^ n) =
      ∑' n : ℕ, (diskTaylorCoeff f (n + k) * star (diskTaylorCoeff f n)) *
        ((r ^ 2 : ℝ) : ℂ) ^ n := by
  have hr_r₀ : r < r₀ := hr.2.trans_le (min_le_left _ _)
  have hr_ρ : r < ρ := hr.2.trans_le (min_le_right _ _)
  have hr_1 : r < 1 := hr_r₀.trans hr₀.2
  obtain ⟨C, hC_pos, hC⟩ := hcs_r
  let D : ℝ := dirichletIntegral (fun w ↦ f ((r : ℂ) * w))
  have hD_pos : 0 < D := dirichletIntegral_comp_mul_pos hf hne hf0 ⟨hr.1, hr_1⟩
  have h_log_eq := circle_log_eq_of_cs hf hne hf0 hr.1 hr_ρ hr_1 hu_eq hT_ne h_logDeriv hC_pos hC
  have h_four := fourier_extract_circle_log_eq hf hρ hr.1.le hr_ρ hL_an h_logRe h_log_eq hk
  have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hrk_c : (r : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr.1.ne')
  have hmul_D : (D : ℂ) * (diskTaylorCoeff L k * (r : ℂ) ^ k) =
      ∑' n : ℕ, diskTaylorCoeff f (n + k) * star (diskTaylorCoeff f n) * (r : ℂ) ^ (2 * n + k) := by
    calc
      (D : ℂ) * (diskTaylorCoeff L k * (r : ℂ) ^ k)
          = (D : ℂ) * ((D : ℂ)⁻¹ * ∑' n : ℕ, diskTaylorCoeff f (n + k) *
              star (diskTaylorCoeff f n) * (r : ℂ) ^ (2 * n + k)) := by rw [h_four]
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hD_c, one_mul]
  have hD_hasSum : HasSum (fun n : ℕ ↦ ((n : ℂ) * diskTaylorCoeff L k *
      ((‖diskTaylorCoeff f n‖ ^ 2 : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ) ^ n * (r : ℂ) ^ k)
      ((D : ℂ) * (diskTaylorCoeff L k * (r : ℂ) ^ k)) := by
    have hbase := Complex.ofRealCLM.hasSum (hasSum_dirichletIntegral_comp_mul hf ⟨hr.1.le, hr_1⟩)
    have hmul : HasSum (fun n : ℕ ↦ (diskTaylorCoeff L k * (r : ℂ) ^ k) *
        (((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ))
        ((D : ℂ) * (diskTaylorCoeff L k * (r : ℂ) ^ k)) := by
      simpa only [Complex.ofRealCLM_apply, mul_comm (D : ℂ)] using
        hbase.mul_left (diskTaylorCoeff L k * (r : ℂ) ^ k)
    refine hmul.congr_fun fun n ↦ ?_
    push_cast
    rw [← pow_mul, mul_comm 2 n]
    ring
  have hrhs_hasSum : HasSum (fun n : ℕ ↦
      (diskTaylorCoeff f (n + k) * star (diskTaylorCoeff f n)) * ((r ^ 2 : ℝ) : ℂ) ^ n *
        (r : ℂ) ^ k)
      ((D : ℂ) * (diskTaylorCoeff L k * (r : ℂ) ^ k)) := by
    have hs_norm : Summable (fun n : ℕ ↦
        ‖diskTaylorCoeff f (n + k) * star (diskTaylorCoeff f n) * (r : ℂ) ^ (2 * n + k)‖) := by
      have hs0 := (summable_norm_taylor_prod_mul_sq_pow hf hr.1 hr_1 k).mul_right (r ^ k)
      refine hs0.congr fun n ↦ ?_
      conv_rhs => rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr.1.le, pow_add]
      conv_lhs => rw [← pow_mul, mul_comm 2 n]
      ring
    have h_tsum := hs_norm.of_norm.hasSum
    rw [← hmul_D] at h_tsum
    refine h_tsum.congr_fun fun n ↦ ?_
    push_cast
    rw [pow_add, ← pow_mul, mul_comm 2 n]
    ring
  have hsum_L := (hD_hasSum.div_const ((r : ℂ) ^ k)).congr_fun (fun n ↦ by
    rw [mul_div_cancel_right₀ _ hrk_c])
  have hsum_R := (hrhs_hasSum.div_const ((r : ℂ) ^ k)).congr_fun (fun n ↦ by
    rw [mul_div_cancel_right₀ _ hrk_c])
  exact hsum_L.tsum_eq.trans hsum_R.tsum_eq.symm

/-- **Circle-differential rigidity for normalized radial dilations**: if `f` is analytic on
`Metric.ball (0 : ℂ) 1`, not identically zero, vanishes at `0`, and on every circle
`Metric.sphere (0 : ℂ) 1` at sufficiently small radii `r ∈ Set.Ioo (0 : ℝ) r₀` the normalized
radial dilation `g_r := normalizedRadialDilation f r` satisfies
`‖deriv g_r z‖ ^ 2 = C_r * ‖g_r z‖ ^ 2 * Real.exp (‖g_r z‖ ^ 2)` for some `C_r > 0`, then
`f z = c * z ^ analyticOrderNatAt f 0` on `Metric.ball (0 : ℂ) 1` for some `c ≠ 0`. -/
theorem eq_const_mul_pow_of_forall_circle_deriv_sq_eq {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hcs : ∀ r ∈ Set.Ioo (0 : ℝ) r₀, ∃ C > 0, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖deriv (normalizedRadialDilation f r) z‖ ^ 2 =
        C * ‖normalizedRadialDilation f r z‖ ^ 2 *
          Real.exp (‖normalizedRadialDilation f r z‖ ^ 2)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * z ^ analyticOrderNatAt f 0 := by
  obtain ⟨m, u, T, L, ρ, hm, hord, hu_an, ham, hu_eq, hρ, hL_an, _, hT_ne, h_logDeriv, h_logRe⟩ :=
    exists_radius_logDeriv_factor hf hne hf0
  have hm_eq : m = analyticOrderNatAt f 0 := by
    have h1 := (Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_not_eqOn_zero hf hne)).symm
    rw [hord] at h1
    exact Nat.cast_injective h1
  let a : ℕ → ℂ := diskTaylorCoeff f
  let ℓ : ℕ → ℂ := diskTaylorCoeff L
  let s : ℝ := (min r₀ ρ) ^ 2
  have hmin_pos : 0 < min r₀ ρ := lt_min hr₀.1 hρ.1
  have hmin_lt : min r₀ ρ < 1 := (min_le_left _ _).trans_lt hr₀.2
  have hs_pos : 0 < s := sq_pos_of_pos hmin_pos
  have hrec : ∀ n ≥ m, ∀ k ≥ 1, a n ≠ 0 → a (n + k) = (n : ℂ) * ℓ k * a n := by
    intro n _ k hk han
    let c₁ : ℕ → ℂ := fun j ↦ (j : ℂ) * ℓ k * ((‖a j‖ ^ 2 : ℝ) : ℂ)
    let c₂ : ℕ → ℂ := fun j ↦ a (j + k) * star (a j)
    have hc_eq : ∀ u ∈ Ioo (0 : ℝ) s,
        (∑' j : ℕ, c₁ j * (u : ℂ) ^ j) = ∑' j : ℕ, c₂ j * (u : ℂ) ^ j := by
      intro u hu
      let r : ℝ := Real.sqrt u
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hu.1
      have hr_lt : r < min r₀ ρ := by
        rw [← Real.sqrt_sq hmin_pos.le]
        exact Real.sqrt_lt_sqrt hu.1.le hu.2
      have hr_sq : r ^ 2 = u := Real.sq_sqrt hu.1.le
      have h_id := circle_log_deriv_identity_of_cs hf hne hf0 hr₀ hρ hu_eq hL_an hT_ne
        h_logDeriv h_logRe ⟨hr_pos, hr_lt⟩ (hcs r ⟨hr_pos, hr_lt.trans_le (min_le_left _ _)⟩) hk
      simpa only [c₁, c₂, a, ℓ, hr_sq] using h_id
    have hs1 : ∀ u ∈ Ioo (0 : ℝ) s, Summable (fun j : ℕ ↦ ‖c₁ j‖ * u ^ j) := by
      intro u hu
      let r : ℝ := Real.sqrt u
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hu.1
      have hr_lt : r < 1 := by
        have : r < min r₀ ρ := by
          rw [← Real.sqrt_sq hmin_pos.le]
          exact Real.sqrt_lt_sqrt hu.1.le hu.2
        exact this.trans hmin_lt
      have hr_sq : r ^ 2 = u := Real.sq_sqrt hu.1.le
      have hdir := (hasSum_dirichletIntegral_comp_mul hf ⟨hr_pos.le, hr_lt⟩).summable.mul_left
        ‖ℓ k‖
      refine hdir.congr fun j ↦ ?_
      dsimp [c₁]
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg (sq_nonneg _),
        ← hr_sq, ← pow_mul, mul_comm 2 j]
      ring
    have hs2 : ∀ u ∈ Ioo (0 : ℝ) s, Summable (fun j : ℕ ↦ ‖c₂ j‖ * u ^ j) := by
      intro u hu
      let r : ℝ := Real.sqrt u
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hu.1
      have hr_lt : r < 1 := by
        have : r < min r₀ ρ := by
          rw [← Real.sqrt_sq hmin_pos.le]
          exact Real.sqrt_lt_sqrt hu.1.le hu.2
        exact this.trans hmin_lt
      have hr_sq : r ^ 2 = u := Real.sq_sqrt hu.1.le
      simpa only [c₂, a, hr_sq] using summable_norm_taylor_prod_mul_sq_pow hf hr_pos hr_lt k
    have hn_eq := coeff_eq_of_tsum_pow_eq_on_Ioo hs_pos hs1 hs2 hc_eq n
    have hnorm_sq : ((‖a n‖ ^ 2 : ℝ) : ℂ) = a n * star (a n) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    dsimp [c₁, c₂] at hn_eq
    rw [hnorm_sq] at hn_eq
    have hstar_ne : star (a n) ≠ 0 := star_ne_zero.mpr han
    rw [Complex.star_def] at hstar_ne hn_eq
    exact mul_right_cancel₀ hstar_ne (by
      rw [← hn_eq]
      ring)
  have hgt : ∀ n > m, a n = 0 := eq_zero_of_taylor_log_recurrence hm ham hrec
  have hlt : ∀ n < m, a n = 0 := fun n hn ↦
    diskTaylorCoeff_eq_zero_of_lt_analyticOrderAt hf hord hn
  refine ⟨a m, ham, fun z hz ↦ ?_⟩
  have hsum := hasSum_diskTaylorCoeff_mul_pow_unit hf hz
  have hsingle : HasSum (fun n : ℕ ↦ a n * z ^ n) (a m * z ^ m) := by
    refine hasSum_single m fun n hnm ↦ ?_
    rcases lt_or_gt_of_ne hnm with hn | hn
    · rw [hlt n hn, zero_mul]
    · rw [hgt n hn, zero_mul]
  rw [← hm_eq]
  exact hsum.unique hsingle

end LogDerivativeRigidity

end Complex
