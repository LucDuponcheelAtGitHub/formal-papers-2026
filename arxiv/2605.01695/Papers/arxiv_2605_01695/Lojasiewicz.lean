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


public import Papers.arxiv_2605_01695.LojasiewiczExponent

import PaperLib.Analysis.ODE.OmegaLimitCompact
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!
# Inertial Gradient-Flow Structure and Łojasiewicz Convergence (Proposition 2.1)

Formalizes Section 2.1 of `arXiv:2605.01695`:

1. The real-analytic Winfree potential $P \colon \mathbb{R}^N \to \mathbb{R}$ (Eq. (13))
   and its gradient identity $\nabla_\Theta P(\Theta) = -F(\Theta)$ casting the inertial Winfree
   system (Eq. (6)) into the inertial gradient flow
   $m\ddot{\Theta} + \dot{\Theta} = -\nabla_\Theta P(\Theta)$ (Eq. (14)).
2. The real-analytic Łojasiewicz gradient inequality $|P(\Theta) - P(\Theta^*)|^M \le
   C \|\nabla_\Theta P(\Theta)\|_2$ near every critical point $\Theta^*$, proved via real-analytic
   Łojasiewicz comparison (`Complex.exists_lojasiewicz_comparison`) and definable curve selection in
   $\mathbb{R}_{\mathrm{an}}$ (`FirstOrder.Language.exists_continuousOn_definable_curve_selection`).
3. Proposition 2.1: every $W^{1,\infty}([0, \infty))$ global solution
   $(\Theta, \dot{\Theta})$ to the inertial Winfree model converges to an equilibrium
   $(\Theta^\infty, \mathbf{0}) \in \mathcal{S}$ with algebraic decay
   $\|\Theta(t) - \Theta^\infty\|_\infty \le C(1 + t)^{-c}$ for all $t \ge 0$.

## Main declarations

* `Papers.arxiv_2605_01695.winfreePotential`: the potential $P(\Theta)$ in Eq. (13).
* `Papers.arxiv_2605_01695.hasDerivAt_winfreePotential_comp`: chain rule
  $\frac{d}{dt} P(\Theta(t)) = -\sum_i F_i(\Theta(t)) \dot{\theta}_i(t)$.
* `Papers.arxiv_2605_01695.lojasiewicz_gradient_inequality_winfreePotential`: local real-analytic
  Łojasiewicz gradient inequality around any critical point $\Theta^*$.
* `Papers.arxiv_2605_01695.inertial_winfree_lojasiewicz_convergence`: Proposition 2.1.

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695`, Section 2.1):
  - Eq. (13): `winfreePotential`.
  - Eq. (14): `hasDerivAt_winfreePotential_comp`.
  - Proposition 2.1: `inertial_winfree_lojasiewicz_convergence`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2605_01695

/-! ### 3. Haraux–Jendoubi Inertial Gradient-Flow Convergence (Proposition 2.1) -/

section HarauxJendoubi

/-- Haraux–Jendoubi modified Lyapunov energy dissipation and ω-limit equilibrium extraction. -/
private lemma hj_energy_dissipation {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ}
    {κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) {B : ℝ}
    (hθ_bdd : ∀ t ≥ 0, ‖θ t‖ ≤ B) :
    ∃ (E_lyap D_diss : ℝ → ℝ) (c₁ E_inf : ℝ) (θInf : Fin N → ℝ) (u : ℕ → ℝ),
      0 < c₁ ∧
      (∀ t : ℝ, E_lyap t = winfreePotential ν κ (θ t) + (m / 2) * ∑ i : Fin N, (deriv θ t i) ^ 2 -
        (1 / (2 * ((4 * κ * (N : ℝ) + 1) + 1 / (2 * m) + 1))) *
          ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i) ∧
      (∀ t : ℝ, D_diss t = ∑ i : Fin N, (deriv θ t i) ^ 2 + winfreeGradNormSq ν κ (θ t)) ∧
      (∀ t : ℝ, HasDerivAt E_lyap (deriv E_lyap t) t) ∧
      Continuous (deriv E_lyap) ∧
      Continuous D_diss ∧
      (∀ t : ℝ, deriv E_lyap t ≤ -c₁ * D_diss t) ∧
      AntitoneOn E_lyap (Set.Ici (0 : ℝ)) ∧
      (∀ t ≥ 0, E_inf ≤ E_lyap t) ∧
      Tendsto E_lyap atTop (𝓝 E_inf) ∧
      Tendsto D_diss atTop (𝓝 0) ∧
      Tendsto (deriv θ) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ winfreePotential ν κ (θ t)) atTop (𝓝 E_inf) ∧
      (∀ i : Fin N, winfreeField ν κ θInf i = 0) ∧
      winfreePotential ν κ θInf = E_inf ∧
      Tendsto u atTop atTop ∧
      Tendsto (fun k ↦ θ (u k)) atTop (𝓝 θInf) := by
  let M_v : ℝ := ‖ω₀‖ + fieldBound ν κ + 1
  have hMv_pos : 0 < M_v := by have := norm_nonneg ω₀; have := fieldBound_nonneg ν hκ; positivity
  have hv_bdd : ∀ t ≥ 0, ‖deriv θ t‖ ≤ M_v := fun t ht ↦ by
    rw [pi_norm_le_iff_of_nonneg hMv_pos.le]
    intro i
    rw [Real.norm_eq_abs]
    have hsp := speed_limit_vel hκ hm hθ i ht
    linarith [hsp.1, hsp.2]
  have hF_bdd : ∀ t ≥ 0, ‖winfreeField ν κ (θ t)‖ ≤ M_v := fun t ht ↦ by
    have h1 := norm_winfreeField_le ν hκ (θ t)
    dsimp [M_v]; linarith [norm_nonneg ω₀]
  have hθ_cont : Continuous θ := Differentiable.continuous fun t ↦ (hθ.2.2 t).1.differentiableAt
  have hv_cont : Continuous (deriv θ) :=
    Differentiable.continuous fun t ↦ (hθ.2.2 t).2.differentiableAt
  -- Lipschitz constant for `winfreeField` in Euclidean 2-norm
  let L_F : ℝ := 4 * κ * (N : ℝ) + 1
  have hLF_pos : 0 < L_F := by positivity
  -- Haraux–Jendoubi modified Lyapunov energy `E_ε(t)`
  let eps : ℝ := 1 / (2 * (L_F + 1 / (2 * m) + 1))
  have heps_pos : 0 < eps := by positivity
  let E_lyap : ℝ → ℝ := fun t ↦
    winfreePotential ν κ (θ t) + (m / 2) * ∑ i : Fin N, (deriv θ t i) ^ 2 -
      eps * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i
  -- Derivative of `winfreeField ν κ (θ t) i`
  have hF_deriv : ∀ (i : Fin N) (t : ℝ),
      HasDerivAt (fun s ↦ winfreeField ν κ (θ s) i)
        (-κ * ((-(1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) * Real.sin (θ t i) +
          orderParam (θ t) * (Real.cos (θ t i) * deriv θ t i))) t := by
    intro i t
    have hR := hasDerivAt_orderParam fun j ↦ (hθ.hasDerivAt_coord j t).1
    have hsin := ((hθ.hasDerivAt_coord i t).1).sin
    have hprod := hR.mul hsin
    have heq : (fun s ↦ winfreeField ν κ (θ s) i) =
        fun s ↦ ν i - κ * (orderParam (θ s) * Real.sin (θ s i)) :=
      funext fun s ↦ by simp [winfreeField_apply, mul_assoc]
    rw [heq]
    have hsub := (hprod.const_mul κ).const_sub (ν i)
    convert hsub using 1
    ring
  have hF_deriv_norm : ∀ t : ℝ,
      ∑ i : Fin N, (deriv (fun s ↦ winfreeField ν κ (θ s) i) t) ^ 2 ≤
        L_F ^ 2 * ∑ i : Fin N, (deriv θ t i) ^ 2 := by
    intro t
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hcs : (∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) ^ 2 ≤
        (N : ℝ) * ∑ j : Fin N, (deriv θ t j) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ ↦ (1 : ℝ)) (fun j : Fin N ↦ Real.sin (θ t j) * deriv θ t j)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _))
      rw [mul_pow]
      nlinarith [Real.sin_sq_le_one (θ t j), sq_nonneg (deriv θ t j)]
    calc ∑ i : Fin N, (deriv (fun s ↦ winfreeField ν κ (θ s) i) t) ^ 2
        ≤ ∑ i : Fin N, (2 * κ ^ 2 * (1 / (N : ℝ)) ^ 2 *
            (∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) ^ 2 +
            8 * κ ^ 2 * (deriv θ t i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [(hF_deriv i t).deriv]
          have hsq : (-κ * ((-(1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) *
              Real.sin (θ t i) + orderParam (θ t) * (Real.cos (θ t i) * deriv θ t i))) ^ 2 ≤
              2 * (κ * (1 / (N : ℝ)) * (∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) *
                Real.sin (θ t i)) ^ 2 +
              2 * (κ * orderParam (θ t) * Real.cos (θ t i) * deriv θ t i) ^ 2 := by
            have := two_mul_le_add_sq
              (-κ * (-(1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) *
                Real.sin (θ t i))
              (-κ * orderParam (θ t) * Real.cos (θ t i) * deriv θ t i)
            nlinarith [sq_nonneg
              (-κ * (-(1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) *
                Real.sin (θ t i) +
                (-κ * orderParam (θ t) * Real.cos (θ t i) * deriv θ t i))]
          have ht1 : (κ * (1 / (N : ℝ)) * (∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) *
              Real.sin (θ t i)) ^ 2 ≤
              κ ^ 2 * (1 / (N : ℝ)) ^ 2 * (∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow]
            nlinarith [Real.sin_sq_le_one (θ t i),
              sq_nonneg (κ * (1 / (N : ℝ)) * (∑ j : Fin N, Real.sin (θ t j) * deriv θ t j))]
          have ht2 : (κ * orderParam (θ t) * Real.cos (θ t i) * deriv θ t i) ^ 2 ≤
              4 * κ ^ 2 * (deriv θ t i) ^ 2 := by
            have hR4 : (orderParam (θ t)) ^ 2 ≤ 4 := by
              nlinarith [orderParam_nonneg (θ t), orderParam_le_two (θ t)]
            have hcos1 : (Real.cos (θ t i)) ^ 2 ≤ 1 := Real.cos_sq_le_one (θ t i)
            have hprod4 : (orderParam (θ t) * Real.cos (θ t i)) ^ 2 ≤ 4 := by
              rw [mul_pow]; nlinarith [sq_nonneg (orderParam (θ t)), sq_nonneg (Real.cos (θ t i))]
            calc (κ * orderParam (θ t) * Real.cos (θ t i) * deriv θ t i) ^ 2
                = κ ^ 2 * (orderParam (θ t) * Real.cos (θ t i)) ^ 2 * (deriv θ t i) ^ 2 := by ring
              _ ≤ κ ^ 2 * 4 * (deriv θ t i) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hprod4 (sq_nonneg κ)) (sq_nonneg _)
              _ = 4 * κ ^ 2 * (deriv θ t i) ^ 2 := by ring
          linarith
      _ = (2 * κ ^ 2 / (N : ℝ)) * (∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) ^ 2 +
            8 * κ ^ 2 * ∑ i : Fin N, (deriv θ t i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [hN_pos.ne']
      _ ≤ (2 * κ ^ 2 + 8 * κ ^ 2) * ∑ i : Fin N, (deriv θ t i) ^ 2 := by
          have h1 : (2 * κ ^ 2 / (N : ℝ)) * (∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) ^ 2 ≤
              2 * κ ^ 2 * ∑ j : Fin N, (deriv θ t j) ^ 2 := by
            calc (2 * κ ^ 2 / (N : ℝ)) * (∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) ^ 2
                ≤ (2 * κ ^ 2 / (N : ℝ)) * ((N : ℝ) * ∑ j : Fin N, (deriv θ t j) ^ 2) :=
                  mul_le_mul_of_nonneg_left hcs (by positivity)
              _ = 2 * κ ^ 2 * ∑ j : Fin N, (deriv θ t j) ^ 2 := by field_simp [hN_pos.ne']
          linarith
      _ ≤ L_F ^ 2 * ∑ i : Fin N, (deriv θ t i) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
          have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
          have hκN : 4 * κ ≤ 4 * κ * (N : ℝ) := by nlinarith
          dsimp [L_F]
          calc 2 * κ ^ 2 + 8 * κ ^ 2
              = 10 * κ ^ 2 := by ring
            _ ≤ (4 * κ + 1) ^ 2 := by nlinarith [sq_nonneg κ]
            _ ≤ (4 * κ * (N : ℝ) + 1) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (by linarith) 2
  -- Dissipation rate `c₁ := min (1 / 2) (eps / (2 * m)) > 0`
  let c₁ : ℝ := min (1 / 2) (eps / (2 * m))
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (by positivity)
  have hE_deriv : ∀ t : ℝ, HasDerivAt E_lyap
      (-(∑ i : Fin N, (deriv θ t i) ^ 2) -
        eps * ∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i -
        (eps / m) * winfreeGradNormSq ν κ (θ t) +
        (eps / m) * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i) t := by
    intro t
    have hP_d := hasDerivAt_winfreePotential_comp hN ν κ fun i ↦ (hθ.hasDerivAt_coord i t).1
    have hkin_d : HasDerivAt (fun s ↦ (m / 2) * ∑ i : Fin N, (deriv θ s i) ^ 2)
        (∑ i : Fin N, (winfreeField ν κ (θ t) i * deriv θ t i - (deriv θ t i) ^ 2)) t := by
      have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, (deriv θ s i) ^ 2)
          (∑ i : Fin N, 2 * deriv θ t i *
            (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i))) t := by
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        have hv := ((hθ.hasDerivAt_coord i t).2).pow 2
        simp only [winfreeField_apply]
        convert hv using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      convert hsum.const_mul (m / 2) using 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hm.ne']
    have hcross_d : HasDerivAt (fun s ↦ eps * ∑ i : Fin N, winfreeField ν κ (θ s) i * deriv θ s i)
        (eps * ∑ i : Fin N, (deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i +
          winfreeField ν κ (θ t) i *
            (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i)))) t := by
      have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, winfreeField ν κ (θ s) i * deriv θ s i)
          (∑ i : Fin N, (deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i +
            winfreeField ν κ (θ t) i *
              (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i)))) t := by
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        have hFd := hF_deriv i t
        rw [← hFd.deriv] at hFd
        simp only [winfreeField_apply]
        exact hFd.mul (hθ.hasDerivAt_coord i t).2
      exact hsum.const_mul eps
    convert (hP_d.add hkin_d).sub hcross_d using 1
    simp only [winfreeGradNormSq_def, Finset.mul_sum, sq]
    have h1 : (-∑ x : Fin N, deriv θ t x * deriv θ t x) -
        (∑ i : Fin N, eps * (deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i)) -
        (∑ i : Fin N, (eps / m) * (winfreeField ν κ (θ t) i * winfreeField ν κ (θ t) i)) +
        ∑ i : Fin N, (eps / m) * (winfreeField ν κ (θ t) i * deriv θ t i) =
        ∑ i : Fin N, (-(deriv θ t i * deriv θ t i) -
          eps * (deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i) -
          (eps / m) * (winfreeField ν κ (θ t) i * winfreeField ν κ (θ t) i) +
          (eps / m) * (winfreeField ν κ (θ t) i * deriv θ t i)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have h2 : (-∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i) +
        (∑ x : Fin N, (winfreeField ν κ (θ t) x * deriv θ t x - deriv θ t x * deriv θ t x)) -
        ∑ i : Fin N, eps * (deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i +
          winfreeField ν κ (θ t) i * (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i))) =
        ∑ i : Fin N, (-(winfreeField ν κ (θ t) i * deriv θ t i) +
          (winfreeField ν κ (θ t) i * deriv θ t i - deriv θ t i * deriv θ t i) -
          eps * (deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i +
            winfreeField ν κ (θ t) i * (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i)))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hm.ne']
    ring
  have hE_dissip : ∀ t : ℝ, deriv E_lyap t ≤
      -c₁ * (∑ i : Fin N, (deriv θ t i) ^ 2 + winfreeGradNormSq ν κ (θ t)) := by
    intro t
    rw [(hE_deriv t).deriv]
    have hcs1 : |∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i| ≤
        L_F * ∑ i : Fin N, (deriv θ t i) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun i ↦ |deriv (fun s ↦ winfreeField ν κ (θ s) i) t|) (fun i ↦ |deriv θ t i|)
      simp only [sq_abs] at h1
      have h2 : (∑ i : Fin N, |deriv (fun s ↦ winfreeField ν κ (θ s) i) t| * |deriv θ t i|) ^ 2 ≤
          (L_F * ∑ i : Fin N, (deriv θ t i) ^ 2) ^ 2 := by
        calc (∑ i : Fin N, |deriv (fun s ↦ winfreeField ν κ (θ s) i) t| * |deriv θ t i|) ^ 2
            ≤ (∑ i : Fin N, (deriv (fun s ↦ winfreeField ν κ (θ s) i) t) ^ 2) *
                (∑ i : Fin N, (deriv θ t i) ^ 2) := h1
          _ ≤ (L_F ^ 2 * ∑ i : Fin N, (deriv θ t i) ^ 2) *
                (∑ i : Fin N, (deriv θ t i) ^ 2) :=
              mul_le_mul_of_nonneg_right (hF_deriv_norm t)
                (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
          _ = (L_F * ∑ i : Fin N, (deriv θ t i) ^ 2) ^ 2 := by ring
      have habs_le : |∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i| ≤
          ∑ i : Fin N, |deriv (fun s ↦ winfreeField ν κ (θ s) i) t| * |deriv θ t i| := by
        calc |∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i|
            ≤ ∑ i : Fin N, |deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin N, |deriv (fun s ↦ winfreeField ν κ (θ s) i) t| * |deriv θ t i| :=
              Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      have hnn : 0 ≤ L_F * ∑ i : Fin N, (deriv θ t i) ^ 2 :=
        mul_nonneg hLF_pos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hsq_le := sq_le_sq.mp (h2)
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        abs_of_nonneg hnn] at hsq_le
      exact habs_le.trans hsq_le
    have hcs2 : ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i ≤
        (1 / 2) * winfreeGradNormSq ν κ (θ t) + (1 / 2) * ∑ i : Fin N, (deriv θ t i) ^ 2 := by
      rw [winfreeGradNormSq_def, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [sq_nonneg (winfreeField ν κ (θ t) i - deriv θ t i)]
    have heps_bd : eps * L_F + eps / (2 * m) ≤ 1 / 2 := by
      have hpos1 : 0 < L_F + 1 / (2 * m) + 1 := by positivity
      calc eps * L_F + eps / (2 * m)
          = (L_F + 1 / (2 * m)) / (2 * (L_F + 1 / (2 * m) + 1)) := by dsimp [eps]; ring
        _ ≤ (L_F + 1 / (2 * m) + 1) / (2 * (L_F + 1 / (2 * m) + 1)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp [hpos1.ne']
    have h1 := neg_abs_le (∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i)
    have hc1_v : c₁ ≤ 1 / 2 := min_le_left _ _
    have hc1_F : c₁ ≤ eps / (2 * m) := min_le_right _ _
    have hv_nn : 0 ≤ ∑ i : Fin N, (deriv θ t i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hF_nn : 0 ≤ winfreeGradNormSq ν κ (θ t) := winfreeGradNormSq_nonneg ν κ (θ t)
    have heps_cs1 : -eps * ∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i ≤
        eps * L_F * ∑ i : Fin N, (deriv θ t i) ^ 2 := by
      have : -(∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i) ≤
          L_F * ∑ i : Fin N, (deriv θ t i) ^ 2 := by linarith
      calc -eps * ∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i
          = eps * (-(∑ i : Fin N,
              deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i)) := by ring
        _ ≤ eps * (L_F * ∑ i : Fin N, (deriv θ t i) ^ 2) :=
            mul_le_mul_of_nonneg_left this heps_pos.le
        _ = eps * L_F * ∑ i : Fin N, (deriv θ t i) ^ 2 := by ring
    have heps_cs2 : (eps / m) * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i ≤
        (eps / (2 * m)) * winfreeGradNormSq ν κ (θ t) +
          (eps / (2 * m)) * ∑ i : Fin N, (deriv θ t i) ^ 2 := by
      calc (eps / m) * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i
          ≤ (eps / m) * ((1 / 2) * winfreeGradNormSq ν κ (θ t) +
              (1 / 2) * ∑ i : Fin N, (deriv θ t i) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs2 (div_nonneg heps_pos.le hm.le)
        _ = (eps / (2 * m)) * winfreeGradNormSq ν κ (θ t) +
              (eps / (2 * m)) * ∑ i : Fin N, (deriv θ t i) ^ 2 := by ring
    have hcomb1 : -(∑ i : Fin N, (deriv θ t i) ^ 2) -
        eps * ∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i -
        (eps / m) * winfreeGradNormSq ν κ (θ t) +
        (eps / m) * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i ≤
        (-1 + eps * L_F + eps / (2 * m)) * ∑ i : Fin N, (deriv θ t i) ^ 2 +
          (-(eps / (2 * m))) * winfreeGradNormSq ν κ (θ t) := by
      have hsplit_F : -(eps / m) * winfreeGradNormSq ν κ (θ t) +
          (eps / (2 * m)) * winfreeGradNormSq ν κ (θ t) =
          (-(eps / (2 * m))) * winfreeGradNormSq ν κ (θ t) := by ring
      linarith only [heps_cs1, heps_cs2, hsplit_F]
    have hcoeff_v : (-1 + eps * L_F + eps / (2 * m)) * ∑ i : Fin N, (deriv θ t i) ^ 2 ≤
        (-c₁) * ∑ i : Fin N, (deriv θ t i) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [heps_bd, hc1_v]) hv_nn
    have hcoeff_F : (-(eps / (2 * m))) * winfreeGradNormSq ν κ (θ t) ≤
        (-c₁) * winfreeGradNormSq ν κ (θ t) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc1_F]) hF_nn
    linarith only [hcomb1, hcoeff_v, hcoeff_F]
  -- `E_lyap` is antitone and bounded below on `[0, ∞)`
  have hE_anti : AntitoneOn E_lyap (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (Differentiable.continuous fun t ↦ (hE_deriv t).differentiableAt).continuousOn
      (Differentiable.differentiableOn fun t ↦ (hE_deriv t).differentiableAt)
      fun t _ ↦ (hE_dissip t).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (winfreeGradNormSq_nonneg ν κ _)))
  let E_low : ℝ := -((N : ℝ) * ‖ν‖ * B + 2 * κ * (N : ℝ) + eps * (N : ℝ) * M_v ^ 2)
  have hE_bddBelow : ∀ t ≥ 0, E_low ≤ E_lyap t := fun t ht ↦ by
    have hlin : |∑ k : Fin N, ν k * θ t k| ≤ (N : ℝ) * ‖ν‖ * B := by
      calc |∑ k : Fin N, ν k * θ t k|
          ≤ ∑ k : Fin N, |ν k * θ t k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, ‖ν‖ * B := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            have hνk : |ν k| ≤ ‖ν‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ν k
            have hθk : |θ t k| ≤ B := by
              simpa [Real.norm_eq_abs] using (norm_le_pi_norm (θ t) k).trans (hθ_bdd t ht)
            exact mul_le_mul hνk hθk (abs_nonneg _) (norm_nonneg _)
        _ = (N : ℝ) * ‖ν‖ * B := by simp [mul_assoc]
    have hR2 : (κ * (N : ℝ) / 2) * (orderParam (θ t)) ^ 2 ≤ 2 * κ * (N : ℝ) := by
      have hR_le := orderParam_le_two (θ t)
      have hR_nn := orderParam_nonneg (θ t)
      have hRsq : (orderParam (θ t)) ^ 2 ≤ 4 := by nlinarith
      calc (κ * (N : ℝ) / 2) * (orderParam (θ t)) ^ 2
          ≤ (κ * (N : ℝ) / 2) * 4 := mul_le_mul_of_nonneg_left hRsq (by positivity)
        _ = 2 * κ * (N : ℝ) := by ring
    have hcross : |∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i| ≤ (N : ℝ) * M_v ^ 2 := by
      calc |∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i|
          ≤ ∑ i : Fin N, |winfreeField ν κ (θ t) i * deriv θ t i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, M_v ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, sq]
            have hFi : |winfreeField ν κ (θ t) i| ≤ M_v := by
              simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans (hF_bdd t ht)
            have hvi : |deriv θ t i| ≤ M_v := by
              simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans (hv_bdd t ht)
            exact mul_le_mul hFi hvi (abs_nonneg _) hMv_pos.le
        _ = (N : ℝ) * M_v ^ 2 := by simp
    have hkin_nn : 0 ≤ (m / 2) * ∑ i : Fin N, (deriv θ t i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have heps_cr : -eps * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i ≤
        eps * ((N : ℝ) * M_v ^ 2) := by
      have : -(∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i) ≤ (N : ℝ) * M_v ^ 2 := by
        linarith [neg_abs_le (∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i)]
      calc -eps * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i
          = eps * (-(∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i)) := by ring
        _ ≤ eps * ((N : ℝ) * M_v ^ 2) := mul_le_mul_of_nonneg_left this heps_pos.le
    dsimp [E_lyap, E_low]
    rw [winfreePotential_def]
    simp only [sub_eq_add_neg]
    have h1 : -((N : ℝ) * ‖ν‖ * B) ≤ -∑ k : Fin N, ν k * θ t k :=
      neg_le_neg ((le_abs_self _).trans hlin)
    have h2 : -(eps * ((N : ℝ) * M_v ^ 2)) ≤
        -eps * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i := by
      calc -(eps * ((N : ℝ) * M_v ^ 2))
          = -eps * ((N : ℝ) * M_v ^ 2) := by ring
        _ ≤ -eps * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i :=
            mul_le_mul_of_nonpos_left ((le_abs_self _).trans hcross) (neg_nonpos.mpr heps_pos.le)
    linarith [h1, h2, hR2, hkin_nn]
  -- `E_lyap t` converges to `E_inf := sInf (E_lyap '' Ici 0)`
  have hE_bddSet : BddBelow (E_lyap '' Set.Ici (0 : ℝ)) :=
    ⟨E_low, fun y ⟨t, ht, hyt⟩ ↦ hyt ▸ hE_bddBelow t ht⟩
  let E_inf : ℝ := sInf (E_lyap '' Set.Ici (0 : ℝ))
  have hE_ge_inf : ∀ t ≥ 0, E_inf ≤ E_lyap t := fun t ht ↦
    csInf_le hE_bddSet ⟨t, ht, rfl⟩
  have hE_lim : Tendsto E_lyap atTop (𝓝 E_inf) := by
    have hE_anti' : Antitone (fun t : Set.Ici (0 : ℝ) ↦ E_lyap t.1) :=
      fun a b hab ↦ hE_anti a.2 b.2 hab
    have hE_bdd' : BddBelow (Set.range fun t : Set.Ici (0 : ℝ) ↦ E_lyap t.1) :=
      ⟨E_low, fun y ⟨t, hyt⟩ ↦ hyt ▸ hE_bddBelow t.1 t.2⟩
    have hinf_eq : (⨅ t : Set.Ici (0 : ℝ), E_lyap t.1) = E_inf := by
      refine le_antisymm ?_ ?_
      · refine le_csInf ⟨E_lyap 0, ⟨0, le_rfl, rfl⟩⟩ fun y ⟨t, ht, hyt⟩ ↦ ?_
        rw [← hyt]
        exact ciInf_le hE_bdd' ⟨t, ht⟩
      · exact le_ciInf fun t ↦ hE_ge_inf t.1 t.2
    have hsub_top : Tendsto (fun t : ℝ ↦ (⟨max t 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ)))
        atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨b.1, fun t ht ↦ Subtype.coe_le_coe.mp (le_trans ht (le_max_left _ _))⟩
    have hlim_max := (tendsto_atTop_ciInf hE_anti' hE_bdd').comp hsub_top
    rw [hinf_eq] at hlim_max
    refine hlim_max.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [max_eq_left ht]
  -- Integrability of `∑ i, (deriv θ t i)^2 + winfreeGradNormSq ν κ (θ t)` on `[0, ∞)`
  let D_diss : ℝ → ℝ := fun t ↦ ∑ i : Fin N, (deriv θ t i) ^ 2 + winfreeGradNormSq ν κ (θ t)
  have hD_cont : Continuous D_diss := by
    dsimp [D_diss]; simp only [winfreeGradNormSq_def]; fun_prop
  have hD_int_bound : ∀ T ≥ 0, c₁ * ∫ t in (0 : ℝ)..T, D_diss t ≤ E_lyap 0 - E_inf := by
    intro T hT
    have hEd_cont : Continuous (deriv E_lyap) := by
      have heq : deriv E_lyap = fun t ↦
          -∑ i : Fin N, (deriv θ t i) ^ 2 -
            eps * ∑ i : Fin N, deriv (fun s ↦ winfreeField ν κ (θ s) i) t * deriv θ t i -
            (eps / m) * winfreeGradNormSq ν κ (θ t) +
            (eps / m) * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i :=
        funext fun t ↦ (hE_deriv t).deriv
      have hFd_eq : ∀ i : Fin N, (fun t ↦ deriv (fun s ↦ winfreeField ν κ (θ s) i) t) =
          fun t ↦ -κ * ((-(1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) *
            Real.sin (θ t i) + orderParam (θ t) * (Real.cos (θ t i) * deriv θ t i)) :=
        fun i ↦ funext fun t ↦ (hF_deriv i t).deriv
      rw [heq]
      simp_rw [hFd_eq]
      simp only [winfreeGradNormSq_def, winfreeField_apply, orderParam_def]
      fun_prop
    have hftc : E_lyap T - E_lyap 0 = ∫ t in (0 : ℝ)..T, deriv E_lyap t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hE_deriv t).differentiableAt.hasDerivAt)
        (hEd_cont.intervalIntegrable 0 T)).symm
    have hmono : ∫ t in (0 : ℝ)..T, deriv E_lyap t ≤ ∫ t in (0 : ℝ)..T, (-c₁) * D_diss t :=
      intervalIntegral.integral_mono_on hT
        (hEd_cont.intervalIntegrable 0 T)
        ((hD_cont.const_mul (-c₁)).intervalIntegrable 0 T) fun t _ ↦ hE_dissip t
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith [hE_ge_inf T hT]
  -- Bounded derivative of `D_diss` on `[0, ∞)` gives uniform continuity on `[0, ∞)`,
  -- hence `D_diss t → 0`
  have hD_deriv_bdd : ∃ K_D : ℝ, ∀ t ≥ 0, |deriv D_diss t| ≤ K_D := by
    let K_D : ℝ :=
      (N : ℝ) * (2 * M_v * (m⁻¹ * (2 * M_v)) + 2 * M_v * (L_F * ((N : ℝ) * M_v)))
    refine ⟨K_D, fun t ht ↦ ?_⟩
    have hD_d : HasDerivAt D_diss
        (∑ i : Fin N, 2 * deriv θ t i * (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i)) +
          ∑ i : Fin N, 2 * winfreeField ν κ (θ t) i *
            deriv (fun s ↦ winfreeField ν κ (θ s) i) t) t := by
      dsimp [D_diss]
      simp only [winfreeGradNormSq_def]
      refine HasDerivAt.add (HasDerivAt.fun_sum fun i _ ↦ ?_) (HasDerivAt.fun_sum fun i _ ↦ ?_)
      · have h2 := ((hθ.hasDerivAt_coord i t).2).pow 2
        simp only [winfreeField_apply]
        convert h2 using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      · have h2 := ((hF_deriv i t).differentiableAt.hasDerivAt).pow 2
        convert h2 using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [hD_d.deriv]
    have hterm1 :
        |∑ i : Fin N, 2 * deriv θ t i * (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i))| ≤
          (N : ℝ) * (2 * M_v * (m⁻¹ * (2 * M_v))) := by
      calc |∑ i : Fin N, 2 * deriv θ t i * (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i))|
          ≤ ∑ i : Fin N, |2 * deriv θ t i * (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, 2 * M_v * (m⁻¹ * (2 * M_v)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (inv_pos.mpr hm)]
            have hvi : |deriv θ t i| ≤ M_v := by
              simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans (hv_bdd t ht)
            have hFi : |winfreeField ν κ (θ t) i| ≤ M_v := by
              simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans (hF_bdd t ht)
            have hsub : |winfreeField ν κ (θ t) i - deriv θ t i| ≤ 2 * M_v := by
              linarith [abs_sub (winfreeField ν κ (θ t) i) (deriv θ t i)]
            gcongr
        _ = (N : ℝ) * (2 * M_v * (m⁻¹ * (2 * M_v))) := by simp
    have hterm2 : |∑ i : Fin N, 2 * winfreeField ν κ (θ t) i *
        deriv (fun s ↦ winfreeField ν κ (θ s) i) t| ≤
          (N : ℝ) * (2 * M_v * (L_F * ((N : ℝ) * M_v))) := by
      calc |∑ i : Fin N, 2 * winfreeField ν κ (θ t) i *
              deriv (fun s ↦ winfreeField ν κ (θ s) i) t|
          ≤ ∑ i : Fin N, |2 * winfreeField ν κ (θ t) i *
              deriv (fun s ↦ winfreeField ν κ (θ s) i) t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, 2 * M_v * (L_F * ((N : ℝ) * M_v)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
            have hFi : |winfreeField ν κ (θ t) i| ≤ M_v := by
              simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans (hF_bdd t ht)
            have hdFi : |deriv (fun s ↦ winfreeField ν κ (θ s) i) t| ≤
                L_F * ((N : ℝ) * M_v) := by
              have hsq1 : (deriv (fun s ↦ winfreeField ν κ (θ s) i) t) ^ 2 ≤
                  ∑ j : Fin N, (deriv (fun s ↦ winfreeField ν κ (θ s) j) t) ^ 2 :=
                Finset.single_le_sum
                  (f := fun j ↦ (deriv (fun s ↦ winfreeField ν κ (θ s) j) t) ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
              have hsq2 : ∑ j : Fin N, (deriv θ t j) ^ 2 ≤ (N : ℝ) * M_v ^ 2 := by
                calc ∑ j : Fin N, (deriv θ t j) ^ 2
                    ≤ ∑ _j : Fin N, M_v ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                      have hvj : |deriv θ t j| ≤ M_v := by
                        simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ j).trans (hv_bdd t ht)
                      rw [← sq_abs]
                      exact pow_le_pow_left₀ (abs_nonneg _) hvj 2
                  _ = (N : ℝ) * M_v ^ 2 := by simp
              have hsq3 : (deriv (fun s ↦ winfreeField ν κ (θ s) i) t) ^ 2 ≤
                  (L_F * ((N : ℝ) * M_v)) ^ 2 := by
                have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
                have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
                calc (deriv (fun s ↦ winfreeField ν κ (θ s) i) t) ^ 2
                    ≤ ∑ j : Fin N, (deriv (fun s ↦ winfreeField ν κ (θ s) j) t) ^ 2 := hsq1
                  _ ≤ L_F ^ 2 * ∑ j : Fin N, (deriv θ t j) ^ 2 := hF_deriv_norm t
                  _ ≤ L_F ^ 2 * ((N : ℝ) * M_v ^ 2) :=
                      mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
                  _ ≤ L_F ^ 2 * ((N : ℝ) ^ 2 * M_v ^ 2) := by
                      gcongr
                  _ = (L_F * ((N : ℝ) * M_v)) ^ 2 := by ring
              have := sq_le_sq.mp hsq3
              have hnn : 0 ≤ L_F * ((N : ℝ) * M_v) :=
                mul_nonneg hLF_pos.le (mul_nonneg (Nat.cast_nonneg _) hMv_pos.le)
              rwa [abs_of_nonneg hnn] at this
            gcongr
        _ = (N : ℝ) * (2 * M_v * (L_F * ((N : ℝ) * M_v))) := by simp
    calc |∑ i : Fin N, 2 * deriv θ t i * (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i)) +
            ∑ i : Fin N, 2 * winfreeField ν κ (θ t) i *
              deriv (fun s ↦ winfreeField ν κ (θ s) i) t|
        ≤ |∑ i : Fin N, 2 * deriv θ t i * (m⁻¹ * (winfreeField ν κ (θ t) i - deriv θ t i))| +
            |∑ i : Fin N, 2 * winfreeField ν κ (θ t) i *
              deriv (fun s ↦ winfreeField ν κ (θ s) i) t| := abs_add_le _ _
      _ ≤ (N : ℝ) * (2 * M_v * (m⁻¹ * (2 * M_v))) +
            (N : ℝ) * (2 * M_v * (L_F * ((N : ℝ) * M_v))) :=
          add_le_add hterm1 hterm2
      _ = K_D := by dsimp [K_D]; ring
  obtain ⟨K_D, hKD⟩ := hD_deriv_bdd
  have hD_uc : UniformContinuousOn D_diss (Set.Ici (0 : ℝ)) := by
    have hD_diff : Differentiable ℝ D_diss := by
      dsimp [D_diss]
      simp only [winfreeGradNormSq_def]
      refine Differentiable.add (Differentiable.fun_sum fun i _ ↦ ?_)
        (Differentiable.fun_sum fun i _ ↦ ?_)
      · exact fun t ↦ ((hθ.hasDerivAt_coord i t).2.differentiableAt).pow 2
      · exact fun t ↦ (hF_deriv i t).differentiableAt.pow 2
    have hlip : LipschitzOnWith (max K_D 0).toNNReal D_diss (Set.Ici (0 : ℝ)) :=
      Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun t _ ↦ hD_diff.differentiableAt)
        (fun t ht ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
            Real.coe_toNNReal _ (le_max_right _ _)]
          exact (hKD t ht).trans (le_max_left _ _))
        (convex_Ici 0)
    exact hlip.uniformContinuousOn
  have hD_nn : ∀ t : ℝ, 0 ≤ D_diss t := fun t ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (winfreeGradNormSq_nonneg ν κ _)
  have hD_lim : Tendsto D_diss atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp hD_uc (ε / 2) (half_pos hε)
    have hstep : ∀ M : ℝ, ∃ t ≥ M, ε ≤ D_diss t := fun M ↦ by
      obtain ⟨t, htM, ht_ge⟩ := hfreq M
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD_nn t)] at ht_ge
      exact ⟨t, htM, ht_ge⟩
    choose next_t hnext_ge hnext_val using hstep
    let tseq : ℕ → ℝ := Nat.rec (next_t 0) fun _ prev ↦ next_t (prev + δ)
    have htseq_props : ∀ k : ℕ, 0 ≤ tseq k ∧ ε ≤ D_diss (tseq k) ∧ tseq k + δ ≤ tseq (k + 1) := by
      intro k
      induction k with
      | zero =>
        have h0 := hnext_ge 0
        exact ⟨h0, hnext_val 0, hnext_ge (tseq 0 + δ)⟩
      | succ k ih =>
        have hk1_ge := hnext_ge (tseq k + δ)
        have hpos : 0 ≤ tseq (k + 1) := by linarith [ih.1, hδ]
        exact ⟨hpos, hnext_val (tseq k + δ), hnext_ge (tseq (k + 1) + δ)⟩
    have hchunk : ∀ k : ℕ, (ε / 2) * (δ / 2) ≤ ∫ s in (tseq k)..(tseq k + δ / 2), D_diss s := by
      intro k
      have hk := htseq_props k
      have hsub : ∀ s ∈ Set.Icc (tseq k) (tseq k + δ / 2), ε / 2 ≤ D_diss s := by
        intro s hs
        have hs0 : 0 ≤ s := hk.1.trans hs.1
        have hdist : dist s (tseq k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        have hd_val := huc_δ s hs0 (tseq k) hk.1 hdist
        rw [Real.dist_eq, abs_sub_lt_iff] at hd_val
        linarith [hk.2.1, hd_val.1]
      have hmono : ∫ s in (tseq k)..(tseq k + δ / 2), ε / 2 ≤
          ∫ s in (tseq k)..(tseq k + δ / 2), D_diss s :=
        intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hD_cont.intervalIntegrable (tseq k) (tseq k + δ / 2)) hsub
      have hconst : (∫ s in (tseq k)..(tseq k + δ / 2), ε / 2) = (ε / 2) * (δ / 2) := by
        simp [intervalIntegral.integral_const]
        ring
      linarith
    have hsum_int : ∀ K : ℕ,
        (K : ℝ) * ((ε / 2) * (δ / 2)) ≤ ∫ s in (0 : ℝ)..(tseq K), D_diss s := by
      intro K
      induction K with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        exact intervalIntegral.integral_nonneg (htseq_props 0).1 fun s _ ↦ hD_nn s
      | succ K ih =>
        have hK := htseq_props K
        have hsplit1 : ∫ s in (0 : ℝ)..(tseq (K + 1)), D_diss s =
            (∫ s in (0 : ℝ)..(tseq K), D_diss s) + ∫ s in (tseq K)..(tseq (K + 1)), D_diss s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hD_cont.intervalIntegrable (0 : ℝ) (tseq K))
            (hD_cont.intervalIntegrable (tseq K) (tseq (K + 1)))).symm
        have hsplit2 : ∫ s in (tseq K)..(tseq (K + 1)), D_diss s =
            (∫ s in (tseq K)..(tseq K + δ / 2), D_diss s) +
              ∫ s in (tseq K + δ / 2)..(tseq (K + 1)), D_diss s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hD_cont.intervalIntegrable (tseq K) (tseq K + δ / 2))
            (hD_cont.intervalIntegrable (tseq K + δ / 2) (tseq (K + 1)))).symm
        have htail_nn : 0 ≤ ∫ s in (tseq K + δ / 2)..(tseq (K + 1)), D_diss s :=
          intervalIntegral.integral_nonneg (by linarith [hK.2.2]) fun s _ ↦ hD_nn s
        rw [hsplit1, hsplit2, Nat.cast_add, Nat.cast_one]
        linarith [ih, hchunk K, htail_nn]
    obtain ⟨K, hK⟩ := exists_nat_gt (((E_lyap 0 - E_inf) / c₁) / ((ε / 2) * (δ / 2)))
    have hbd := hD_int_bound (tseq K) (htseq_props K).1
    have h1 := hsum_int K
    have hpos_unit : 0 < (ε / 2) * (δ / 2) := by positivity
    have h2 : (E_lyap 0 - E_inf) / c₁ < (K : ℝ) * ((ε / 2) * (δ / 2)) :=
      (div_lt_iff₀ hpos_unit).mp hK
    have h3 : c₁ * ∫ s in (0 : ℝ)..(tseq K), D_diss s ≤ E_lyap 0 - E_inf := hbd
    have h4 : ∫ s in (0 : ℝ)..(tseq K), D_diss s ≤ (E_lyap 0 - E_inf) / c₁ :=
      (le_div_iff₀' hc₁_pos).mpr h3
    linarith
  have hv_sq_lim : Tendsto (fun t ↦ ∑ i : Fin N, (deriv θ t i) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD_lim
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun t ↦ le_add_of_nonneg_right (winfreeGradNormSq_nonneg ν κ (θ t)))
  have hF_sq_lim : Tendsto (fun t ↦ winfreeGradNormSq ν κ (θ t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD_lim
      (fun _ ↦ winfreeGradNormSq_nonneg ν κ _)
      (fun t ↦ le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hv_lim : Tendsto (deriv θ) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hi_sq : Tendsto (fun t ↦ (deriv θ t i) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv_sq_lim
        (fun _ ↦ sq_nonneg _)
        (fun t ↦ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have hnorm : Tendsto (fun t ↦ ‖deriv θ t i‖) atTop (𝓝 0) := by
      have hsq_rt := Filter.Tendsto.sqrt hi_sq
      simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsq_rt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  -- Nonempty ω-limit point `θInf ∈ omegaLimitSet θ`
  have hcomp_cl : IsCompact (closure (θ '' Set.Ici (0 : ℝ))) := by
    refine (isCompact_closedBall (0 : Fin N → ℝ) B).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro y ⟨t, ht, hyt⟩; subst hyt
    simpa [dist_zero_right] using hθ_bdd t ht
  obtain ⟨θInf, hθInf_mem⟩ := ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp_cl
  -- `θInf` is a critical point of `P` with `P(θInf) = E_inf`
  have hP_lim : Tendsto (fun t ↦ winfreePotential ν κ (θ t)) atTop (𝓝 E_inf) := by
    have heq : (fun t ↦ winfreePotential ν κ (θ t)) = fun t ↦
        E_lyap t - (m / 2) * ∑ i : Fin N, (deriv θ t i) ^ 2 +
          eps * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i :=
      funext fun t ↦ by dsimp [E_lyap]; ring
    rw [heq]
    have hcross_lim : Tendsto (fun t ↦ ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i)
        atTop (𝓝 0) := by
      have hvec : Tendsto (fun t ↦ fun i : Fin N ↦ winfreeField ν κ (θ t) i * deriv θ t i)
          atTop (𝓝 0) := by
        rw [tendsto_pi_nhds]
        intro i
        have hvi_abs : Tendsto (fun t ↦ |deriv θ t i|) atTop (𝓝 0) := by
          simpa [Real.norm_eq_abs] using
            tendsto_zero_iff_norm_tendsto_zero.mp ((tendsto_pi_nhds.mp hv_lim) i)
        have hprod_abs : Tendsto (fun t ↦ |winfreeField ν κ (θ t) i * deriv θ t i|)
            atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (by simpa using hvi_abs.const_mul M_v)
            (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          rw [abs_mul]
          have hFi : |winfreeField ν κ (θ t) i| ≤ M_v := by
            simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans (hF_bdd t ht)
          exact mul_le_mul_of_nonneg_right hFi (abs_nonneg _)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hprod_abs)
      have hsum_c : Continuous (fun f : Fin N → ℝ ↦ ∑ i : Fin N, f i) := by fun_prop
      simpa [Function.comp_def] using (hsum_c.tendsto 0).comp hvec
    simpa using (hE_lim.sub (hv_sq_lim.const_mul (m / 2))).add (hcross_lim.const_mul eps)
  -- Since `θInf ∈ omegaLimitSet θ`, extract sequence `t_k → ∞` with `θ(t_k) → θInf`
  have hseq : ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (fun k ↦ θ (u k)) atTop (𝓝 θInf) := by
    have hcl_k : ∀ k : ℕ, θInf ∈ closure (θ '' Set.Ici (k : ℝ)) := fun k ↦
      ((ODE.omegaLimitSet_eq_iInter_closure θ).symm ▸ Set.iInter_subset _ (k : ℝ)) hθInf_mem
    have hstep : ∀ k : ℕ, ∃ t ≥ (k : ℝ), dist (θ t) θInf < 1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨y, ⟨t, ht, rfl⟩, hy_dist⟩ :=
        Metric.mem_closure_iff.mp (hcl_k k) (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨t, ht, by rwa [dist_comm] at hy_dist⟩
    choose u hu_ge hu_dist using hstep
    refine ⟨u, tendsto_atTop_mono hu_ge tendsto_natCast_atTop_atTop, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk ↦ (hu_dist k).trans ?_⟩
    have hk_cast : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    nlinarith
  obtain ⟨u, hu_top, hu_lim⟩ := hseq
  have hF_θInf : ∀ i : Fin N, winfreeField ν κ θInf i = 0 := by
    rw [← winfreeGradNormSq_eq_zero_iff]
    have hcont_F : Continuous (winfreeGradNormSq ν κ) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (analyticOnNhd_winfreeGradNormSq ν κ x (Set.mem_univ x)).continuousAt
    exact tendsto_nhds_unique ((hcont_F.tendsto θInf).comp hu_lim) (hF_sq_lim.comp hu_top)
  have hP_θInf : winfreePotential ν κ θInf = E_inf := by
    have hcont_P : Continuous (winfreePotential ν κ) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (analyticOnNhd_winfreePotential ν κ x (Set.mem_univ x)).continuousAt
    exact tendsto_nhds_unique ((hcont_P.tendsto θInf).comp hu_lim) (hP_lim.comp hu_top)
  have hE_cont_d : Continuous (deriv E_lyap) := by
    have heq : deriv E_lyap = fun t ↦
        -∑ i : Fin N, (deriv θ t i) ^ 2 -
          eps * ∑ i : Fin N,
            (-κ * ((-(1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j) * deriv θ t j) *
              Real.sin (θ t i) + orderParam (θ t) * (Real.cos (θ t i) * deriv θ t i))) *
            deriv θ t i -
          (eps / m) * winfreeGradNormSq ν κ (θ t) +
          (eps / m) * ∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i := by
      funext t
      rw [(hE_deriv t).deriv]
      simp only [(hF_deriv _ t).deriv]
    rw [heq]
    simp only [winfreeGradNormSq_def, winfreeField_apply, orderParam_def]
    fun_prop
  exact ⟨E_lyap, D_diss, c₁, E_inf, θInf, u, hc₁_pos, fun _ ↦ rfl, fun _ ↦ rfl,
    fun t ↦ (hE_deriv t).differentiableAt.hasDerivAt,
    hE_cont_d, hD_cont, hE_dissip,
    hE_anti, hE_ge_inf, hE_lim, hD_lim, hv_lim, hP_lim, hF_θInf, hP_θInf, hu_top, hu_lim⟩


/-- **Inertial Winfree Łojasiewicz convergence**: every bounded global solution
$(\Theta, \dot{\Theta})$ to the inertial Winfree model relaxes as $t \to \infty$ to a single
equilibrium $(\Theta^\infty, \mathbf{0}) \in \mathcal{S}$ with algebraic convergence rate
$\|\Theta(t) - \Theta^\infty\|_\infty \le C(1 + t)^{-c}$ for all $t \ge 0$. -/
theorem inertial_winfree_lojasiewicz_convergence {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ}
    {κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) (hθ_bdd : ∃ B : ℝ, ∀ t ≥ 0, ‖θ t‖ ≤ B) :
    ∃ (θInf : Fin N → ℝ),
      (∀ i : Fin N, winfreeField ν κ θInf i = 0) ∧
      Tendsto θ atTop (𝓝 θInf) ∧
      Tendsto (deriv θ) atTop (𝓝 0) ∧
      ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ t ≥ 0, ‖θ t - θInf‖ ≤ C * (1 + t) ^ (-c) := by
  obtain ⟨B, hB_le⟩ := hθ_bdd
  obtain ⟨E_lyap, D_diss, c₁, E_inf, θInf, u, hc₁_pos, hE_def, hD_def, hE_deriv, hE_cont_d,
    hD_cont, hE_dissip, hE_anti, hE_ge_inf, hE_lim, hD_lim, hv_lim, hP_lim, hF_θInf, hP_θInf,
    hu_top, hu_lim⟩ := hj_energy_dissipation hN hκ hm hθ hB_le
  have hθ_cont : Continuous θ :=
    Differentiable.continuous fun t ↦ (hθ.2.2 t).1.differentiableAt
  have hv_cont : Continuous (deriv θ) :=
    Differentiable.continuous fun t ↦ (hθ.2.2 t).2.differentiableAt
  have hD_nn : ∀ t : ℝ, 0 ≤ D_diss t := fun t ↦ by
    rw [hD_def]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (winfreeGradNormSq_nonneg ν κ _)
  -- Sharpened Łojasiewicz gradient inequality at `θInf` with exponent `θ_L ∈ [3/4, 1)`
  obtain ⟨C_L, θ_L, hCL_pos, hθL_mem, hLoj_nhds⟩ :=
    lojasiewicz_gradient_exponent_winfreePotential hN ν κ θInf
  have hθL_ge : (3 / 4 : ℝ) ≤ θ_L := hθL_mem.1
  have hθL_lt1 : θ_L < 1 := hθL_mem.2
  have hθL_pos : 0 < θ_L := by linarith
  have hθL_le1 : θ_L ≤ 1 := hθL_lt1.le
  obtain ⟨r₀, hr₀_pos, hLoj_ball⟩ := Metric.eventually_nhds_iff.mp hLoj_nhds
  rw [hP_θInf] at hLoj_ball
  let eps : ℝ := 1 / (2 * ((4 * κ * (N : ℝ) + 1) + 1 / (2 * m) + 1))
  have heps_pos : 0 < eps := by positivity
  -- Relate `|E_lyap t - E_inf| ^ θ_L` to `Real.sqrt (D_diss t)` inside `Ball(θInf, r₀)`
  let K_L : ℝ := C_L + ((m + eps) / 2) ^ θ_L
  have hKL_pos : 0 < K_L := by positivity
  have hrpow_add : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (x + y) ^ θ_L ≤ x ^ θ_L + y ^ θ_L := by
    intro x y hx hy
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [Real.zero_rpow hθL_pos.ne']
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp [Real.zero_rpow hθL_pos.ne']
      · have hxy_pos : 0 < x + y := by linarith
        have h1 : x / (x + y) ≤ (x / (x + y)) ^ θ_L := by
          have h1' := Real.rpow_le_rpow_of_exponent_ge (div_pos hx_pos hxy_pos)
            ((div_le_one hxy_pos).mpr (by linarith)) hθL_le1
          rwa [Real.rpow_one] at h1'
        have h2 : y / (x + y) ≤ (y / (x + y)) ^ θ_L := by
          have h2' := Real.rpow_le_rpow_of_exponent_ge (div_pos hy_pos hxy_pos)
            ((div_le_one hxy_pos).mpr (by linarith)) hθL_le1
          rwa [Real.rpow_one] at h2'
        rw [Real.div_rpow hx hxy_pos.le] at h1
        rw [Real.div_rpow hy hxy_pos.le] at h2
        have h3 : (x + y) / (x + y) ≤ (x ^ θ_L + y ^ θ_L) / (x + y) ^ θ_L := by
          rw [add_div x y (x + y), add_div (x ^ θ_L) (y ^ θ_L) ((x + y) ^ θ_L)]
          exact add_le_add h1 h2
        rw [div_self hxy_pos.ne'] at h3
        exact (one_le_div (Real.rpow_pos_of_pos hxy_pos _)).mp h3
  have hE_loj : ∀ t ≥ 0, dist (θ t) θInf < r₀ → D_diss t ≤ 1 →
      (E_lyap t - E_inf) ^ θ_L ≤ K_L * Real.sqrt (D_diss t) := by
    intro t ht hdist hD_le1
    have hE_diff_nn : 0 ≤ E_lyap t - E_inf := sub_nonneg.mpr (hE_ge_inf t ht)
    have hE_le : E_lyap t - E_inf ≤
        |winfreePotential ν κ (θ t) - E_inf| + ((m + eps) / 2) * D_diss t := by
      have hcross : |∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i| ≤ (1 / 2) * D_diss t := by
        calc |∑ i : Fin N, winfreeField ν κ (θ t) i * deriv θ t i|
            ≤ ∑ i : Fin N, |winfreeField ν κ (θ t) i * deriv θ t i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin N, ((winfreeField ν κ (θ t) i) ^ 2 + (deriv θ t i) ^ 2) / 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_le]
              constructor <;>
                nlinarith [sq_nonneg (winfreeField ν κ (θ t) i - deriv θ t i),
                  sq_nonneg (winfreeField ν κ (θ t) i + deriv θ t i)]
          _ = (1 / 2) * D_diss t := by
              rw [hD_def, ← Finset.sum_div, Finset.sum_add_distrib, winfreeGradNormSq_def]
              ring
      have hkin : (m / 2) * ∑ i : Fin N, (deriv θ t i) ^ 2 ≤ (m / 2) * D_diss t := by
        rw [hD_def]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (winfreeGradNormSq_nonneg ν κ _)) (by positivity)
      rw [hE_def]
      have hP_le := le_abs_self (winfreePotential ν κ (θ t) - E_inf)
      have hcr_le := (abs_le.mp hcross).1
      nlinarith
    have hpow1 := Real.rpow_le_rpow hE_diff_nn hE_le hθL_pos.le
    have hpow2 : (|winfreePotential ν κ (θ t) - E_inf| + ((m + eps) / 2) * D_diss t) ^ θ_L ≤
        |winfreePotential ν κ (θ t) - E_inf| ^ θ_L + (((m + eps) / 2) * D_diss t) ^ θ_L :=
      hrpow_add (abs_nonneg _) (mul_nonneg (by positivity) (hD_nn t))
    have h1 := hLoj_ball hdist
    have h2 : (((m + eps) / 2) * D_diss t) ^ θ_L ≤
        ((m + eps) / 2) ^ θ_L * Real.sqrt (D_diss t) := by
      rw [Real.mul_rpow (by positivity) (hD_nn t)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
      rw [Real.sqrt_eq_rpow]
      rcases eq_or_lt_of_le (hD_nn t) with h0 | hpos
      · rw [← h0, Real.zero_rpow hθL_pos.ne', Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hD_le1 (by linarith)
    have hsqrt_F : Real.sqrt (winfreeGradNormSq ν κ (θ t)) ≤ Real.sqrt (D_diss t) := by
      refine Real.sqrt_le_sqrt ?_
      rw [hD_def]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc (E_lyap t - E_inf) ^ θ_L
        ≤ (|winfreePotential ν κ (θ t) - E_inf| + ((m + eps) / 2) * D_diss t) ^ θ_L := hpow1
      _ ≤ |winfreePotential ν κ (θ t) - E_inf| ^ θ_L +
            (((m + eps) / 2) * D_diss t) ^ θ_L := hpow2
      _ ≤ C_L * Real.sqrt (winfreeGradNormSq ν κ (θ t)) +
            ((m + eps) / 2) ^ θ_L * Real.sqrt (D_diss t) := add_le_add h1 h2
      _ ≤ C_L * Real.sqrt (D_diss t) +
            ((m + eps) / 2) ^ θ_L * Real.sqrt (D_diss t) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hsqrt_F hCL_pos.le) _
      _ = K_L * Real.sqrt (D_diss t) := by dsimp [K_L]; ring
  -- Split into finite-time energy collapse (`∃ t ≥ 0, E_lyap t = E_inf`) vs strict decay
  by_cases hhit : ∃ t ≥ 0, E_lyap t = E_inf
  · obtain ⟨T_hit, hThit_nn, hThit_eq⟩ := hhit
    have hE_const : ∀ t ≥ T_hit, E_lyap t = E_inf := fun t ht ↦
      le_antisymm (hThit_eq ▸ hE_anti hThit_nn (hThit_nn.trans ht) ht)
        (hE_ge_inf t (hThit_nn.trans ht))
    have hD_zero : ∀ t ≥ T_hit, D_diss t = 0 := by
      intro t ht
      have hderiv0 : deriv E_lyap t = 0 := by
        rcases eq_or_lt_of_le ht with rfl | hgt
        · have hd_nhds : ∀ s > T_hit, deriv E_lyap s = 0 := fun s hs ↦ by
            have hev_s : E_lyap =ᶠ[𝓝 s] fun _ ↦ E_inf :=
              Filter.eventually_of_mem (Ioi_mem_nhds hs) fun y hy ↦ hE_const y hy.le
            exact hev_s.deriv_eq.trans (deriv_const s E_inf)
          have hlim_r : Tendsto (deriv E_lyap) (𝓝[>] T_hit) (𝓝 0) :=
            tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
              fun s hs ↦ (hd_nhds s hs).symm)
          have hlim_c : Tendsto (deriv E_lyap) (𝓝[>] T_hit) (𝓝 (deriv E_lyap T_hit)) :=
            (hE_cont_d.tendsto T_hit).mono_left nhdsWithin_le_nhds
          exact tendsto_nhds_unique hlim_c hlim_r
        · have h_ev : E_lyap =ᶠ[𝓝 t] fun _ ↦ E_inf :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ hE_const y hy.le
          exact h_ev.deriv_eq.trans (deriv_const t E_inf)
      have h1 : deriv E_lyap t ≤ -c₁ * D_diss t := hE_dissip t
      have h2 : 0 ≤ D_diss t := hD_nn t
      have h3 : c₁ * D_diss t ≤ 0 := by linarith only [hderiv0, h1]
      have h4 : D_diss t ≤ 0 := nonpos_of_mul_nonpos_right h3 hc₁_pos
      exact le_antisymm h4 h2
    have hv_zero : ∀ t ≥ T_hit, deriv θ t = 0 := by
      intro t ht
      ext i
      have hsq_le : (deriv θ t i) ^ 2 ≤ D_diss t := by
        rw [hD_def]
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right (winfreeGradNormSq_nonneg ν κ _))
      have h0 : (deriv θ t i) ^ 2 = 0 := le_antisymm (hD_zero t ht ▸ hsq_le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    have hθ_const : ∀ t ≥ T_hit, θ t = θ T_hit := by
      intro t ht
      have hdiff : θ t - θ T_hit = ∫ s in T_hit..t, deriv θ s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hθ.2.2 s).1)
          (hv_cont.intervalIntegrable T_hit t)).symm
      have hint0 : ∫ s in T_hit..t, deriv θ s = 0 := by
        have hcongr : ∫ s in T_hit..t, deriv θ s = ∫ _ in T_hit..t, (0 : Fin N → ℝ) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le ht] at hs
            exact hv_zero s hs.1
        rw [hcongr, intervalIntegral.integral_zero]
      exact sub_eq_zero.mp (hdiff.trans hint0)
    have hθInf_eq : θInf = θ T_hit := by
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hu_top.eventually (eventually_ge_atTop T_hit))
      have hlim_const : Tendsto (fun k ↦ θ (u k)) atTop (𝓝 (θ T_hit)) :=
        tendsto_const_nhds.congr'
          (eventually_atTop.mpr ⟨K, fun k hk ↦ (hθ_const (u k) (hK k hk)).symm⟩)
      exact tendsto_nhds_unique hu_lim hlim_const
    have hθ_lim : Tendsto θ atTop (𝓝 θInf) :=
      tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨T_hit, fun t ht ↦ ((hθ_const t ht).trans hθInf_eq.symm).symm⟩)
    -- Bound on compact `[0, T_hit]` gives algebraic bound for all `t ≥ 0`
    have hcomp_Icc : IsCompact
        ((fun t ↦ ‖θ t - θInf‖ * (1 + t)) '' Set.Icc (0 : ℝ) T_hit) :=
      isCompact_Icc.image_of_continuousOn
        (((hθ_cont.sub continuous_const).norm.mul
          (continuous_const.add continuous_id)).continuousOn)
    obtain ⟨M₀, hM₀⟩ := hcomp_Icc.bddAbove
    refine ⟨θInf, hF_θInf, hθ_lim, hv_lim, max M₀ 1, 1, by positivity, zero_lt_one, fun t ht ↦ ?_⟩
    rcases le_or_gt t T_hit with hle | hgt
    · have hbd : ‖θ t - θInf‖ * (1 + t) ≤ max M₀ 1 :=
        (hM₀ ⟨t, ⟨ht, hle⟩, rfl⟩).trans (le_max_left _ _)
      have hpos1 : 0 < 1 + t := by linarith
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hpos1]
      exact hbd
    · rw [hθ_const t hgt.le, hθInf_eq, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  · -- Strict case: `E_inf < E_lyap t` for all `t ≥ 0`
    push Not at hhit
    have hE_gt : ∀ t ≥ 0, E_inf < E_lyap t := fun t ht ↦
      lt_of_le_of_ne (hE_ge_inf t ht) (Ne.symm (hhit t ht))
    let β : ℝ := 1 - θ_L
    have hβ_pos : 0 < β := by dsimp [β]; linarith
    have hβ_lt1 : β < 1 := by dsimp [β]; linarith
    let Φ : ℝ → ℝ := fun t ↦ (E_lyap t - E_inf) ^ β
    have hΦ_pos : ∀ t ≥ 0, 0 < Φ t := fun t ht ↦ Real.rpow_pos_of_pos (sub_pos.mpr (hE_gt t ht)) β
    have hΦ_cont : ContinuousOn Φ (Set.Ici (0 : ℝ)) := fun t ht ↦
      (((Differentiable.continuous fun s ↦ (hE_deriv s).differentiableAt).continuousAt.sub
        continuousAt_const).rpow_const
        (Or.inl (sub_pos.mpr (hE_gt t ht)).ne')).continuousWithinAt
    have hΦ_deriv : ∀ t ≥ 0,
        HasDerivAt Φ (β * (E_lyap t - E_inf) ^ (β - 1) * deriv E_lyap t) t := by
      intro t ht
      have hbase : HasDerivAt (fun s ↦ E_lyap s - E_inf) (deriv E_lyap t) t :=
        (hE_deriv t).differentiableAt.hasDerivAt.sub_const E_inf
      exact (Real.hasDerivAt_rpow_const (Or.inl (sub_pos.mpr (hE_gt t ht)).ne')).comp t hbase
    have hΦ_deriv_cont : ContinuousOn (deriv Φ) (Set.Ici (0 : ℝ)) := by
      have heq : Set.EqOn (deriv Φ)
          (fun t ↦ β * (E_lyap t - E_inf) ^ (β - 1) * deriv E_lyap t) (Set.Ici (0 : ℝ)) :=
        fun t ht ↦ (hΦ_deriv t ht).deriv
      refine ContinuousOn.congr ?_ heq
      intro t ht
      refine ((continuousAt_const.mul (((Differentiable.continuous fun s ↦
        (hE_deriv s).differentiableAt).continuousAt.sub continuousAt_const).rpow_const
        (Or.inl (sub_pos.mpr (hE_gt t ht)).ne'))).mul (hE_cont_d.continuousAt)).continuousWithinAt
    let c_Φ : ℝ := β * c₁ / K_L
    have hcΦ_pos : 0 < c_Φ := by positivity
    -- Differential inequality `deriv Φ t ≤ -c_Φ * Real.sqrt (D_diss t)` inside `Ball(θInf, r₀)`
    have hΦ_ode : ∀ t ≥ 0, dist (θ t) θInf < r₀ → D_diss t ≤ 1 →
        deriv Φ t ≤ -c_Φ * Real.sqrt (D_diss t) := by
      intro t ht hdist hD_le1
      rw [(hΦ_deriv t ht).deriv]
      have hloj := hE_loj t ht hdist hD_le1
      have hE_diff_pos : 0 < E_lyap t - E_inf := sub_pos.mpr (hE_gt t ht)
      have hpow_pos : 0 < (E_lyap t - E_inf) ^ θ_L := Real.rpow_pos_of_pos hE_diff_pos θ_L
      have hsqrt_pos : 0 < Real.sqrt (D_diss t) := by
        by_contra hle
        push Not at hle
        have h0 : Real.sqrt (D_diss t) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
        rw [h0, mul_zero] at hloj
        linarith
      have hD_pos : 0 < D_diss t := Real.sqrt_pos.mp hsqrt_pos
      have hexp_eq : (E_lyap t - E_inf) ^ (β - 1) = ((E_lyap t - E_inf) ^ θ_L)⁻¹ := by
        have hsub : β - 1 = -θ_L := by dsimp [β]; ring
        rw [hsub, Real.rpow_neg hE_diff_pos.le]
      have hinv_ge : (K_L * Real.sqrt (D_diss t))⁻¹ ≤ (E_lyap t - E_inf) ^ (β - 1) := by
        rw [hexp_eq]
        exact inv_anti₀ hpow_pos hloj
      have hdE_le := hE_dissip t
      have hD_eq : D_diss t = Real.sqrt (D_diss t) * Real.sqrt (D_diss t) :=
        (Real.mul_self_sqrt hD_pos.le).symm
      have h1 : β * (E_lyap t - E_inf) ^ (β - 1) * deriv E_lyap t ≤
          β * (E_lyap t - E_inf) ^ (β - 1) * (-c₁ * D_diss t) :=
        mul_le_mul_of_nonneg_left hdE_le
          (mul_nonneg hβ_pos.le (Real.rpow_nonneg hE_diff_pos.le _))
      have h2 : β * (E_lyap t - E_inf) ^ (β - 1) * (-c₁ * D_diss t) ≤
          β * (K_L * Real.sqrt (D_diss t))⁻¹ * (-c₁ * D_diss t) := by
        have hneg : -c₁ * D_diss t ≤ 0 := by nlinarith
        exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hinv_ge hβ_pos.le) hneg
      have h3 : β * (K_L * Real.sqrt (D_diss t))⁻¹ * (-c₁ * D_diss t) =
          -c_Φ * Real.sqrt (D_diss t) := by
        have hD_rhs : -c₁ * D_diss t = -c₁ * (Real.sqrt (D_diss t) * Real.sqrt (D_diss t)) := by
          rw [← hD_eq]
        rw [hD_rhs]
        dsimp [c_Φ]
        field_simp [hKL_pos.ne', hsqrt_pos.ne']
      linarith
    have hv_le_sqrtD : ∀ t : ℝ, ‖deriv θ t‖ ≤ Real.sqrt (D_diss t) := by
      intro t
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [hD_def]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (winfreeGradNormSq_nonneg ν κ _))
    -- Choose `T₀ = u k₀` sufficiently large so `D_diss t ≤ 1`, `(1 / c_Φ) * Φ t < r₀ / 4`, and
    -- `dist (θ T₀) θInf < r₀ / 4`
    have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
      have hsub : Tendsto (fun s ↦ E_lyap s - E_inf) atTop (𝓝 0) := by
        have h1 := hE_lim.sub (tendsto_const_nhds (x := E_inf))
        rwa [sub_self] at h1
      have h0 : (0 : ℝ) = (0 : ℝ) ^ β := (Real.zero_rpow hβ_pos.ne').symm
      rw [h0]
      exact hsub.rpow_const (Or.inr hβ_pos.le)
    have hr4 : (0 : ℝ) < r₀ / 4 := div_pos hr₀_pos (by norm_num : (0 : ℝ) < 4)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      ((hD_lim.eventually (Iic_mem_nhds zero_lt_one)).and
        (((tendsto_const_nhds (x := 1 / c_Φ)).mul hΦ_lim).eventually
          (Iio_mem_nhds (by rw [mul_zero]; exact hr4))))
    have h_ev_u : ∀ᶠ k in atTop, max T₁ 0 ≤ u k ∧ dist (θ (u k)) θInf < r₀ / 4 :=
      (hu_top.eventually (eventually_ge_atTop (max T₁ 0))).and
        (hu_lim.eventually (Metric.ball_mem_nhds θInf (by positivity)))
    obtain ⟨k₀, hk₀_ge, hk₀_dist⟩ := h_ev_u.exists
    let T₀ : ℝ := u k₀
    have hT₀_nn : 0 ≤ T₀ := (le_max_right T₁ 0).trans hk₀_ge
    have hT₀_ge_T₁ : T₁ ≤ T₀ := (le_max_left T₁ 0).trans hk₀_ge
    have hΦ_T₀_lt : (1 / c_Φ) * Φ T₀ < r₀ / 4 := (hT₁ T₀ hT₀_ge_T₁).2
    -- Trapping inside `Metric.ball θInf (r₀ / 2)` for all `t ≥ T₀`
    have htrap_r0 : ∀ t ≥ T₀, dist (θ t) θInf < r₀ / 2 := by
      by_contra hnot
      push Not at hnot
      let S_exit : Set ℝ := {t : ℝ | T₀ ≤ t ∧ r₀ / 2 ≤ dist (θ t) θInf}
      have hS_ne : S_exit.Nonempty := hnot
      have hS_bdd : BddBelow S_exit := ⟨T₀, fun _ ht ↦ ht.1⟩
      have hS_closed : IsClosed S_exit :=
        isClosed_Ici.inter (isClosed_le continuous_const
          (continuous_dist.comp (hθ_cont.prodMk continuous_const)))
      have htexit_mem : sInf S_exit ∈ S_exit := hS_closed.csInf_mem hS_ne hS_bdd
      let t_exit : ℝ := sInf S_exit
      have hT₀_le_exit : T₀ ≤ t_exit := htexit_mem.1
      have hdist_exit_ge : r₀ / 2 ≤ dist (θ t_exit) θInf := htexit_mem.2
      have hT₀_lt_exit : T₀ < t_exit := by
        refine lt_of_le_of_ne hT₀_le_exit fun heq ↦ ?_
        rw [← heq] at hdist_exit_ge
        linarith
      have hIco_lt : ∀ t ∈ Set.Ico T₀ t_exit, dist (θ t) θInf < r₀ / 2 := by
        intro t ht
        by_contra hge
        push Not at hge
        exact notMem_of_lt_csInf ht.2 hS_bdd ⟨ht.1, hge⟩
      have hdist_exit_le : dist (θ t_exit) θInf ≤ r₀ / 2 := by
        have hne : NeBot (𝓝[<] t_exit) := nhdsLT_neBot t_exit
        have hev : ∀ᶠ t in 𝓝[<] t_exit, dist (θ t) θInf ≤ r₀ / 2 := by
          filter_upwards [Ioo_mem_nhdsLT hT₀_lt_exit] with t ht
          exact (hIco_lt t ⟨ht.1.le, ht.2⟩).le
        exact le_of_tendsto ((continuous_dist.comp
          (hθ_cont.prodMk continuous_const)).continuousAt.mono_left nhdsWithin_le_nhds) hev
      have hIcc_lt_r0 : ∀ t ∈ Set.Icc T₀ t_exit, dist (θ t) θInf < r₀ := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · linarith
        · linarith [hIco_lt t ⟨ht.1, hlt⟩]
      have hint_v : θ t_exit - θ T₀ = ∫ t in T₀..t_exit, deriv θ t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hθ.2.2 t).1)
          (hv_cont.intervalIntegrable T₀ t_exit)).symm
      have hint_Φ : Φ t_exit - Φ T₀ = ∫ t in T₀..t_exit, deriv Φ t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ by
            rw [Set.uIcc_of_le hT₀_le_exit] at ht
            exact (hΦ_deriv t (hT₀_nn.trans ht.1)).differentiableAt.hasDerivAt)
          ((hΦ_deriv_cont.mono (fun x hx ↦ by
            rw [Set.uIcc_of_le hT₀_le_exit] at hx
            exact hT₀_nn.trans hx.1)).intervalIntegrable)).symm
      have hmono_int : ∫ t in T₀..t_exit, ‖deriv θ t‖ ≤
          ∫ t in T₀..t_exit, -(1 / c_Φ) * deriv Φ t := by
        refine intervalIntegral.integral_mono_on hT₀_le_exit
          (hv_cont.norm.intervalIntegrable T₀ t_exit)
          (((hΦ_deriv_cont.mono (fun x hx ↦ by
            rw [Set.uIcc_of_le hT₀_le_exit] at hx; exact hT₀_nn.trans hx.1)).const_mul
            (-(1 / c_Φ))).intervalIntegrable)
          fun t ht ↦ ?_
        have ht_nn : 0 ≤ t := hT₀_nn.trans ht.1
        have hD_le1 : D_diss t ≤ 1 := (hT₁ t (hT₀_ge_T₁.trans ht.1)).1
        have hode := hΦ_ode t ht_nn (hIcc_lt_r0 t ht) hD_le1
        have hv1 := hv_le_sqrtD t
        rw [one_div, neg_mul]
        have hmul : -deriv Φ t ≥ c_Φ * Real.sqrt (D_diss t) := by linarith
        have hdiv : Real.sqrt (D_diss t) ≤ -deriv Φ t / c_Φ := (le_div_iff₀' hcΦ_pos).mpr hmul
        rw [div_eq_inv_mul] at hdiv
        linarith
      have hnorm_diff : ‖θ t_exit - θ T₀‖ ≤ (1 / c_Φ) * (Φ T₀ - Φ t_exit) := by
        calc ‖θ t_exit - θ T₀‖
            = ‖∫ t in T₀..t_exit, deriv θ t‖ := by rw [hint_v]
          _ ≤ ∫ t in T₀..t_exit, ‖deriv θ t‖ :=
              intervalIntegral.norm_integral_le_integral_norm hT₀_le_exit
          _ ≤ ∫ t in T₀..t_exit, -(1 / c_Φ) * deriv Φ t := hmono_int
          _ = -(1 / c_Φ) * ∫ t in T₀..t_exit, deriv Φ t := intervalIntegral.integral_const_mul _ _
          _ = -(1 / c_Φ) * (Φ t_exit - Φ T₀) := by rw [← hint_Φ]
          _ = (1 / c_Φ) * (Φ T₀ - Φ t_exit) := by ring
      have htri : dist (θ t_exit) θInf ≤ dist (θ T₀) θInf + ‖θ t_exit - θ T₀‖ := by
        rw [dist_eq_norm, dist_eq_norm]
        calc ‖θ t_exit - θInf‖ = ‖(θ T₀ - θInf) + (θ t_exit - θ T₀)‖ := by abel_nf
          _ ≤ ‖θ T₀ - θInf‖ + ‖θ t_exit - θ T₀‖ := norm_add_le _ _
      have hT₀_dist : dist (θ T₀) θInf < r₀ / 4 := hk₀_dist
      have hΦ_exit_nn : 0 ≤ Φ t_exit := (hΦ_pos t_exit (hT₀_nn.trans hT₀_le_exit)).le
      have h1 : (1 / c_Φ) * (Φ T₀ - Φ t_exit) ≤ (1 / c_Φ) * Φ T₀ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hΦ_exit_nn) (one_div_nonneg.mpr hcΦ_pos.le)
      linarith
    -- Tail arc-length bound `‖θ t - θInf‖ ≤ (1 / c_Φ) * Φ t` for all `t ≥ T₀`
    have harc_tail : ∀ t ≥ T₀, ‖θ t - θInf‖ ≤ (1 / c_Φ) * Φ t := by
      intro t ht
      have hpair : ∀ s ≥ t, ‖θ s - θ t‖ ≤ (1 / c_Φ) * Φ t := by
        intro s hts
        have hs_nn : 0 ≤ s := hT₀_nn.trans (ht.trans hts)
        have hint_v : θ s - θ t = ∫ x in t..s, deriv θ x :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hθ.2.2 x).1)
            (hv_cont.intervalIntegrable t s)).symm
        have hint_Φ : Φ s - Φ t = ∫ x in t..s, deriv Φ x :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x hx ↦ by
              rw [Set.uIcc_of_le hts] at hx
              exact (hΦ_deriv x (hT₀_nn.trans (ht.trans hx.1))).differentiableAt.hasDerivAt)
            ((hΦ_deriv_cont.mono (fun x hx ↦ by
              rw [Set.uIcc_of_le hts] at hx
              exact hT₀_nn.trans (ht.trans hx.1))).intervalIntegrable)).symm
        have hmono_int : ∫ x in t..s, ‖deriv θ x‖ ≤
            ∫ x in t..s, -(1 / c_Φ) * deriv Φ x := by
          refine intervalIntegral.integral_mono_on hts
            (hv_cont.norm.intervalIntegrable t s)
            (((hΦ_deriv_cont.mono (fun x hx ↦ by
              rw [Set.uIcc_of_le hts] at hx; exact hT₀_nn.trans (ht.trans hx.1))).const_mul
              (-(1 / c_Φ))).intervalIntegrable)
            fun x hx ↦ ?_
          have hx_T₀ : T₀ ≤ x := ht.trans hx.1
          have hode := hΦ_ode x (hT₀_nn.trans hx_T₀)
            ((htrap_r0 x hx_T₀).trans (by linarith))
            ((hT₁ x (hT₀_ge_T₁.trans hx_T₀)).1)
          have hv1 := hv_le_sqrtD x
          rw [one_div, neg_mul]
          have hmul : -deriv Φ x ≥ c_Φ * Real.sqrt (D_diss x) := by linarith
          have hdiv : Real.sqrt (D_diss x) ≤ -deriv Φ x / c_Φ := (le_div_iff₀' hcΦ_pos).mpr hmul
          rw [div_eq_inv_mul] at hdiv
          linarith
        have hΦs_nn : 0 ≤ Φ s := (hΦ_pos s hs_nn).le
        calc ‖θ s - θ t‖
            = ‖∫ x in t..s, deriv θ x‖ := by rw [hint_v]
          _ ≤ ∫ x in t..s, ‖deriv θ x‖ := intervalIntegral.norm_integral_le_integral_norm hts
          _ ≤ ∫ x in t..s, -(1 / c_Φ) * deriv Φ x := hmono_int
          _ = -(1 / c_Φ) * ∫ x in t..s, deriv Φ x := intervalIntegral.integral_const_mul _ _
          _ = -(1 / c_Φ) * (Φ s - Φ t) := by rw [← hint_Φ]
          _ = (1 / c_Φ) * (Φ t - Φ s) := by ring
          _ ≤ (1 / c_Φ) * Φ t :=
              mul_le_mul_of_nonneg_left (sub_le_self _ hΦs_nn) (one_div_nonneg.mpr hcΦ_pos.le)
      have hlim_norm : Tendsto (fun k ↦ ‖θ (u k) - θ t‖) atTop (𝓝 ‖θInf - θ t‖) :=
        (hu_lim.sub tendsto_const_nhds).norm
      have hev_le : ∀ᶠ k in atTop, ‖θ (u k) - θ t‖ ≤ (1 / c_Φ) * Φ t := by
        filter_upwards [hu_top.eventually (eventually_ge_atTop t)] with k hk
        exact hpair (u k) hk
      rw [← norm_sub_rev]
      exact le_of_tendsto hlim_norm hev_le
    have hθ_lim : Tendsto θ atTop (𝓝 θInf) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hmul0 : Tendsto (fun t ↦ (1 / c_Φ) * Φ t) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 1 / c_Φ)).mul hΦ_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul0
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop T₀] with t ht
      exact harc_tail t ht
    -- Algebraic decay `Φ t ≤ C_Φ * (1 + t) ^ (-c)` from `deriv Φ t ≤ -c₂ * Φ t ^ (1 + α)`
    let α : ℝ := (2 * θ_L - 1) / β
    have hα_pos : 0 < α := div_pos (by linarith) hβ_pos
    let c₂ : ℝ := c_Φ / K_L
    have hc₂_pos : 0 < c₂ := by positivity
    have hΦ_poly : ∀ t ≥ T₀, deriv Φ t ≤ -c₂ * (Φ t) ^ (1 + α) := by
      intro t ht
      have ht_nn : 0 ≤ t := hT₀_nn.trans ht
      have hode := hΦ_ode t ht_nn ((htrap_r0 t ht).trans (by linarith))
        ((hT₁ t (hT₀_ge_T₁.trans ht)).1)
      have hloj := hE_loj t ht_nn ((htrap_r0 t ht).trans (by linarith))
        ((hT₁ t (hT₀_ge_T₁.trans ht)).1)
      have hpow_eq : (E_lyap t - E_inf) ^ θ_L = (Φ t) ^ (1 + α) := by
        dsimp [Φ]
        rw [← Real.rpow_mul (sub_nonneg.mpr (hE_ge_inf t ht_nn))]
        congr 1
        dsimp [α, β]
        field_simp [show (1 - θ_L) ≠ 0 by linarith]
        ring
      have hsqrt_ge : (Φ t) ^ (1 + α) / K_L ≤ Real.sqrt (D_diss t) := by
        rw [div_le_iff₀' hKL_pos]
        linarith [hpow_eq]
      calc deriv Φ t
          ≤ -c_Φ * Real.sqrt (D_diss t) := hode
        _ ≤ -c_Φ * ((Φ t) ^ (1 + α) / K_L) :=
            mul_le_mul_of_nonpos_left hsqrt_ge (by linarith)
        _ = -c₂ * (Φ t) ^ (1 + α) := by dsimp [c₂]; ring
    let Ψ : ℝ → ℝ := fun t ↦ (Φ t) ^ (-α) - α * c₂ * (t - T₀)
    have hΨ_deriv : ∀ t ≥ T₀,
        HasDerivAt Ψ ((-α) * (Φ t) ^ (-α - 1) * deriv Φ t - α * c₂) t := by
      intro t ht
      have ht_nn : 0 ≤ t := hT₀_nn.trans ht
      have h1 : HasDerivAt (fun s ↦ (Φ s) ^ (-α)) ((-α) * (Φ t) ^ (-α - 1) * deriv Φ t) t :=
        (Real.hasDerivAt_rpow_const (Or.inl (hΦ_pos t ht_nn).ne')).comp t
          ((hΦ_deriv t ht_nn).differentiableAt.hasDerivAt)
      have h2 : HasDerivAt (fun s ↦ α * c₂ * (s - T₀)) (α * c₂) t := by
        simpa using ((hasDerivAt_id t).sub_const T₀).const_mul (α * c₂)
      exact h1.sub h2
    have hΨ_mono : MonotoneOn Ψ (Set.Ici T₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T₀) ?_
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          exact (hΨ_deriv t ht.le).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      · have hΦ_on_T₀ : ContinuousOn Φ (Set.Ici T₀) := hΦ_cont.mono (Set.Ici_subset_Ici.mpr hT₀_nn)
        intro t ht
        exact ((hΦ_on_T₀ t ht).rpow_const
          (Or.inl (hΦ_pos t (hT₀_nn.trans ht)).ne')).sub
          (continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt
      · rw [interior_Ici] at ht
        rw [(hΨ_deriv t ht.le).deriv]
        have ht_nn : 0 ≤ t := hT₀_nn.trans ht.le
        have hpoly := hΦ_poly t ht.le
        have hpow_pos : 0 < (Φ t) ^ (-α - 1) := Real.rpow_pos_of_pos (hΦ_pos t ht_nn) _
        have hmul_eq : (Φ t) ^ (-α - 1) * (Φ t) ^ (1 + α) = 1 := by
          rw [← Real.rpow_add (hΦ_pos t ht_nn)]
          have : (-α - 1) + (1 + α) = 0 := by ring
          rw [this, Real.rpow_zero]
        have h1 : (-α) * (Φ t) ^ (-α - 1) * (-c₂ * (Φ t) ^ (1 + α)) ≤
            (-α) * (Φ t) ^ (-α - 1) * deriv Φ t :=
          mul_le_mul_of_nonpos_left hpoly (by nlinarith)
        have h2 : (-α) * (Φ t) ^ (-α - 1) * (-c₂ * (Φ t) ^ (1 + α)) = α * c₂ := by
          calc (-α) * (Φ t) ^ (-α - 1) * (-c₂ * (Φ t) ^ (1 + α))
              = (α * c₂) * ((Φ t) ^ (-α - 1) * (Φ t) ^ (1 + α)) := by ring
            _ = α * c₂ := by rw [hmul_eq, mul_one]
        linarith
    let A : ℝ := min ((Φ T₀) ^ (-α)) (α * c₂) / (1 + T₀)
    have hA_pos : 0 < A := by
      have h1 : 0 < (Φ T₀) ^ (-α) := Real.rpow_pos_of_pos (hΦ_pos T₀ hT₀_nn) _
      have h2 : 0 < α * c₂ := by positivity
      have h3 : 0 < 1 + T₀ := by linarith
      dsimp [A]; positivity
    let c_exp : ℝ := 1 / α
    have hcexp_pos : 0 < c_exp := by positivity
    have hΦ_decay : ∀ t ≥ T₀, Φ t ≤ A ^ (-c_exp) * (1 + t) ^ (-c_exp) := by
      intro t ht
      have ht_nn : 0 ≤ t := hT₀_nn.trans ht
      have hΨ_ge : Ψ T₀ ≤ Ψ t := hΨ_mono le_rfl ht ht
      have hΨ_T₀ : Ψ T₀ = (Φ T₀) ^ (-α) := by simp [Ψ]
      have hpow_ge : (Φ T₀) ^ (-α) + α * c₂ * (t - T₀) ≤ (Φ t) ^ (-α) := by
        dsimp [Ψ] at hΨ_ge
        linarith
      have hlin_ge : A * (1 + t) ≤ (Φ T₀) ^ (-α) + α * c₂ * (t - T₀) := by
        have hA1 : A * (1 + T₀) ≤ (Φ T₀) ^ (-α) := by
          dsimp [A]
          rw [div_mul_cancel₀ _ (by linarith)]
          exact min_le_left _ _
        have hA2 : A ≤ α * c₂ := by
          have hm_le : min ((Φ T₀) ^ (-α)) (α * c₂) ≤ α * c₂ := min_le_right _ _
          have h1T : 1 ≤ 1 + T₀ := by linarith
          have hmin_nn : 0 ≤ min ((Φ T₀) ^ (-α)) (α * c₂) :=
            le_min (Real.rpow_nonneg (hΦ_pos T₀ hT₀_nn).le _) (mul_nonneg hα_pos.le hc₂_pos.le)
          dsimp [A]
          exact (div_le_self hmin_nn h1T).trans hm_le
        have hA3 : A * (t - T₀) ≤ (α * c₂) * (t - T₀) :=
          mul_le_mul_of_nonneg_right hA2 (sub_nonneg.mpr ht)
        have hsplit : A * (1 + t) = A * (1 + T₀) + A * (t - T₀) := by ring
        linarith
      have hA_t_pos : 0 < A * (1 + t) := by positivity
      have hrpow_le := Real.rpow_le_rpow_of_nonpos hA_t_pos (hlin_ge.trans hpow_ge)
        (neg_nonpos.mpr hcexp_pos.le)
      have hcancel : ((Φ t) ^ (-α)) ^ (-c_exp) = Φ t := by
        rw [← Real.rpow_mul (hΦ_pos t ht_nn).le]
        have : (-α) * (-c_exp) = 1 := by
          dsimp [c_exp]; field_simp [hα_pos.ne']
        rw [this, Real.rpow_one]
      rw [hcancel, Real.mul_rpow hA_pos.le (by linarith)] at hrpow_le
      exact hrpow_le
    -- Combine tail bound `[T₀, ∞)` with compactness on `[0, T₀]`
    have hcomp_Icc : IsCompact
        ((fun t ↦ ‖θ t - θInf‖ * (1 + t) ^ c_exp) '' Set.Icc (0 : ℝ) T₀) :=
      isCompact_Icc.image_of_continuousOn
        (((hθ_cont.sub continuous_const).norm.mul
          ((continuous_const.add continuous_id).rpow_const
            fun t ↦ Or.inr hcexp_pos.le)).continuousOn)
    obtain ⟨M₀, hM₀⟩ := hcomp_Icc.bddAbove
    let C_tot : ℝ := max ((1 / c_Φ) * A ^ (-c_exp)) (max M₀ 1)
    have hCtot_pos : 0 < C_tot := by positivity
    refine ⟨θInf, hF_θInf, hθ_lim, hv_lim, C_tot, c_exp, hCtot_pos, hcexp_pos, fun t ht ↦ ?_⟩
    rcases le_or_gt t T₀ with hle | hgt
    · have hbd : ‖θ t - θInf‖ * (1 + t) ^ c_exp ≤ C_tot :=
        (hM₀ ⟨t, ⟨ht, hle⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hpow_pos : 0 < (1 + t) ^ c_exp := Real.rpow_pos_of_pos (by linarith) _
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
      exact hbd
    · calc ‖θ t - θInf‖
          ≤ (1 / c_Φ) * Φ t := harc_tail t hgt.le
        _ ≤ (1 / c_Φ) * (A ^ (-c_exp) * (1 + t) ^ (-c_exp)) :=
            mul_le_mul_of_nonneg_left (hΦ_decay t hgt.le) (by positivity)
        _ = ((1 / c_Φ) * A ^ (-c_exp)) * (1 + t) ^ (-c_exp) := by ring
        _ ≤ C_tot * (1 + t) ^ (-c_exp) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg (by linarith) _)

end HarauxJendoubi

end Papers.arxiv_2605_01695
