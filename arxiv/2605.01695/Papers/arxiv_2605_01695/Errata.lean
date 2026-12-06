module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01695.Defs

import Papers.arxiv_2605_01695.Duhamel

/-!
# Counterexample for Source Erratum (`arXiv:2605.01695v2`)

This module provides a compiling, `sorry`-free counterexample on the canonical inertial Winfree
carrier for the typographical factor error documented in `README.md#formalization-notes`:

- `tikhonov_half_factor_counterexample`: for $N = 1$, $\theta^0 = 0$, $\nu = 0$, $\omega^0 = 1$,
  $\kappa = 10^{-3}$, and $m = 1$, both the velocity bound (Eq. (22)) and the phase
  bound (Eq. (21)) of Proposition 3.5 fail when written
  with the spurious leading factor $\frac{1}{2}$ on the initial-mismatch terms
  $\frac{1}{2}(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa)e^{-t/m}$ and
  $\frac{1}{2}m(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa)e^{4\kappa t}$.
-/

namespace Papers.arxiv_2605_01695

public section

/-! ### Counterexample to the Spurious `1/2` Factor in Proposition 3.5 -/

/-- Exact analytical solution to the $N = 1$, $\nu = 0$ inertial Winfree ODE
$\ddot{\theta} + \dot{\theta} = -\kappa (1 + \cos \theta)\sin \theta$ with $\theta(0) = 0$,
$\dot{\theta}(0) = 1$, $\kappa = 10^{-3}$, $m = 1$, constructed via `inertialWinfreeSol`. -/
noncomputable def errataTikhonovSol : ℝ → Fin 1 → ℝ :=
  inertialWinfreeSol (fun _ : Fin 1 ↦ 0) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (by norm_num : (0 : ℝ) < 1) (fun _ ↦ 0) (fun _ ↦ 1)

theorem errataTikhonovSol_isSol :
    IsInertialWinfreeSol (fun _ : Fin 1 ↦ 0) (1 / 1000) 1
      (fun _ ↦ 0) (fun _ ↦ 1) errataTikhonovSol :=
  isInertialWinfreeSol_inertialWinfreeSol _ (by norm_num) (by norm_num) _ _

/-- Counterexample to the quantitative Tikhonov phase and velocity error bounds when stated
with a spurious leading `1/2` factor on the initial-mismatch term: for $N = 1$, $\theta^0 = 0$,
$\nu = 0$, $\omega^0 = 1$, $\kappa = 10^{-3}$, and $m = 1$, the first-order solution is
$\Theta(0, t) \equiv 0$, while the inertial solution satisfies
$\|\dot{\Theta}(m, 0) - \dot{\Theta}(0, 0)\|_\infty = 1$ (violating the velocity bound at
$t = 0$) and $\|\Theta(m, 2) - \Theta(0, 2)\|_\infty > 0.86$ (violating the phase bound at
$t = 2$). -/
theorem tikhonov_half_factor_counterexample :
    let ν : Fin 1 → ℝ := fun _ ↦ 0
    let κ : ℝ := 1 / 1000
    let m : ℝ := 1
    let θ₀ : Fin 1 → ℝ := fun _ ↦ 0
    let ω₀ : Fin 1 → ℝ := fun _ ↦ 1
    let θ0 : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    IsInertialWinfreeSol ν κ m θ₀ ω₀ errataTikhonovSol ∧
    IsFirstOrderWinfreeSol ν κ θ₀ θ0 ∧
    ¬ (‖deriv errataTikhonovSol 0 - deriv θ0 0‖ <
        (1 / 2) * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (-0 / m) +
          4 * m * κ ^ 2 + 2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * 0)) ∧
    ¬ (‖errataTikhonovSol 2 - θ0 2‖ <
        (1 / 2) * m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * 2)) := by
  intro ν κ m θ₀ ω₀ θ0
  have hθm := errataTikhonovSol_isSol
  have hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0 := by
    refine ⟨rfl, fun t ↦ ?_⟩
    have hF0 : winfreeField ν κ (θ0 t) = 0 := by
      ext i; simp [winfreeField_apply, ν, θ0]
    rw [hF0]
    exact hasDerivAt_const t (0 : Fin 1 → ℝ)
  refine ⟨hθm, hθ0, ?_, ?_⟩
  · -- At `t = 0`, LHS = `1`, RHS = `(1/2)(1 + 2e-3) + 4e-6 + 2e-3(1 + 2e-3) < 0.51`
    have hd0 : deriv θ0 0 = 0 := deriv_const (0 : ℝ) (0 : Fin 1 → ℝ)
    have hdm0 : deriv errataTikhonovSol 0 = ω₀ := by
      have h1 := inertial_vel_eq_duhamel (by norm_num : (0 : ℝ) < m) hθm 0 0
      ext i; fin_cases i
      simpa [ω₀] using h1
    rw [hd0, hdm0, sub_zero]
    have hnorm1 : ‖ω₀‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i; simp [ω₀]
      · have h0 : ‖ω₀ 0‖ ≤ ‖ω₀‖ := norm_le_pi_norm ω₀ 0
        simp only [ω₀, norm_one] at h0
        exact h0
    have hnorm2 : ‖ω₀ - ν‖ = 1 := by
      have : ω₀ - ν = ω₀ := by ext i; simp [ν]
      rw [this, hnorm1]
    rw [hnorm1, hnorm2]
    norm_num [κ, m]
  · -- At `t = 2`, by Duhamel `θm 2 0 ≥ 1 - e⁻² - 2κ · 2 > 0.86`, while RHS `< 0.51`
    have hpos2 : (86 : ℝ) / 100 ≤ errataTikhonovSol 2 0 := by
      have hduh := inertial_pos_eq_duhamel (by norm_num : (0 : ℝ) < m) hθm 0 2
      rw [zero_add] at hduh
      have hF_ge : ∀ s ∈ Set.Icc (0 : ℝ) 2,
          -(2 * κ) ≤ winfreeField ν κ (errataTikhonovSol s) 0 := by
        intro s _
        have hb := abs_winfreeField_apply_le ν (by norm_num : (0 : ℝ) ≤ κ) (errataTikhonovSol s) 0
        have hν0 : ν 0 = 0 := rfl
        rw [hν0, abs_zero, zero_add] at hb
        linarith [(abs_le.mp hb).1]
      have hker_nn : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ 1 - Real.exp (-(2 - s) / m) := by
        intro s hs
        have hle : -(2 - s) / m ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by norm_num)
        linarith [Real.exp_le_one_iff.mpr hle]
      have hint_ge :
          ∫ s in (0 : ℝ)..2, -(2 * κ) * (1 - Real.exp (-(2 - s) / m)) ≤
          ∫ s in (0 : ℝ)..2,
            winfreeField ν κ (errataTikhonovSol s) 0 * (1 - Real.exp (-(2 - s) / m)) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) 0 2)
          ((((continuous_apply 0).comp ((continuous_winfreeField _ _).comp
              (Differentiable.continuous fun s ↦ (hθm.2.2 s).1.differentiableAt))).mul
            (by fun_prop)).intervalIntegrable 0 2)
          fun s hs ↦ mul_le_mul_of_nonneg_right (hF_ge s hs) (hker_nn s hs)
      have hint_le_2 : ∫ s in (0 : ℝ)..2, (1 - Real.exp (-(2 - s) / m)) ≤ 2 := by
        have h1 :
            ∫ s in (0 : ℝ)..2, (1 - Real.exp (-(2 - s) / m)) ≤
            ∫ _s in (0 : ℝ)..2, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (Continuous.intervalIntegrable (by fun_prop) 0 2) intervalIntegrable_const
            fun s _ ↦ by linarith [Real.exp_pos (-(2 - s) / m)]
        simpa using h1
      have hint_neg_ge :
          -(4 * κ) ≤ ∫ s in (0 : ℝ)..2, -(2 * κ) * (1 - Real.exp (-(2 - s) / m)) := by
        rw [intervalIntegral.integral_const_mul]
        nlinarith [show (0 : ℝ) ≤ 2 * κ by norm_num [κ]]
      have hexp2 : Real.exp (-2) ≤ 45 / 331 := by
        have h1 : (331 : ℝ) / 45 ≤ Real.exp 2 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 7
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
            Nat.factorial_succ, Nat.mul_one, Nat.cast_one] at hs
          norm_num at hs
          linarith
        have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
        rw [Real.exp_neg, inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 45 / 331)]
        norm_num; linarith
      have hm1 : m = 1 := rfl
      simp only [hm1, div_one] at hduh hint_ge hint_neg_ge
      dsimp only [ν, κ] at hint_ge hint_neg_ge
      rw [hduh, one_mul]
      have h86 : 1 - Real.exp (-2) - 4 * κ ≤
          1 - Real.exp (-2) +
            ∫ s in (0 : ℝ)..2,
              winfreeField (fun _ ↦ 0) (1 / 1000) (errataTikhonovSol s) 0 *
                (1 - Real.exp (-(2 - s))) := by linarith
      norm_num [κ] at h86 ⊢
      linarith only [h86, hexp2]
    have hnorm_lhs : (86 : ℝ) / 100 ≤ ‖errataTikhonovSol 2 - θ0 2‖ := by
      have h0 : θ0 2 0 = 0 := rfl
      have hle := norm_le_pi_norm (errataTikhonovSol 2 - θ0 2) 0
      rw [Pi.sub_apply, h0, sub_zero, Real.norm_eq_abs] at hle
      linarith [le_abs_self (errataTikhonovSol 2 0)]
    have hnorm2 : ‖ω₀ - ν‖ = 1 := by
      have : ω₀ - ν = ω₀ := by ext i; simp [ν]
      rw [this]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i; simp [ω₀]
      · have h0 : ‖ω₀ 0‖ ≤ ‖ω₀‖ := norm_le_pi_norm ω₀ 0
        simp only [ω₀, norm_one] at h0
        exact h0
    rw [hnorm2]
    have hexp_small : Real.exp (4 * κ * 2) ≤ 101 / 100 := by
      have hb := Real.exp_bound (x := 4 * κ * 2) (by norm_num [κ]) (by norm_num : 0 < 2)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat] at hb
      have habs := (abs_le.mp hb).2
      norm_num [κ] at habs ⊢
      linarith
    intro hlt
    have hrhs_lt : (1 / 2) * m * (1 + 2 * κ) * Real.exp (4 * κ * 2) < 86 / 100 := by
      nlinarith [show (0 : ℝ) < (1 / 2) * m * (1 + 2 * κ) by norm_num [m, κ]]
    linarith

end

end Papers.arxiv_2605_01695
