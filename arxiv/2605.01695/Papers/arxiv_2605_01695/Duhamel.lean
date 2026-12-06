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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duhamel Representations, Speed Limits, and Initial-Layer Bounds

Formalizes Section 2.2 of `arXiv:2605.01695`:

1. Duhamel integral representations for velocity $\dot{\theta}_i(t)$ and phase $\theta_i(t)$
   along solutions of the inertial Winfree model.
2. Speed-limit estimates on $|\dot{\theta}_i(t)|$, $|\frac{d}{dt}(R(\Theta(t))\sin\theta_i(t))|$,
   and the cluster variant $|\frac{d}{dt}(R_{\mathcal{B}}(\Theta(t))\sin\theta_i(t))|$.
3. Pointwise approximation of second-order velocity $\dot{\theta}_i(t)$ by its first-order-like
   profile (both full-system and cluster versions).
4. Initial-layer lower bound $R(\Theta(t)) > \delta R_0$ on $[0, \eta m]$.

## Main declarations

* `Papers.arxiv_2605_01695.inertial_vel_eq_duhamel`,
  `Papers.arxiv_2605_01695.inertial_pos_eq_duhamel`: Duhamel integral formulas.
* `Papers.arxiv_2605_01695.speed_limit_vel`,
  `Papers.arxiv_2605_01695.speed_limit_partialOrderParam_sin`,
  `Papers.arxiv_2605_01695.speed_limit_orderParam_sin`: Lemma 2.5.
* `Papers.arxiv_2605_01695.order_lowering_partial`,
  `Papers.arxiv_2605_01695.order_lowering_full`: Lemma 2.6.
* `Papers.arxiv_2605_01695.initial_layer_orderParam_gt`: Lemma 2.7.

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695`, Section 2.2):
  - Eq. (16): `inertial_vel_eq_duhamel`.
  - Eq. (17): `inertial_pos_eq_duhamel`.
  - Lemma 2.5: `speed_limit_vel`,
    `speed_limit_partialOrderParam_sin`, `speed_limit_orderParam_sin`.
  - Lemma 2.6: `order_lowering_partial`, `order_lowering_full`.
  - Lemma 2.7: `initial_layer_orderParam_gt`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_01695

/-! ### 1. Elementary Exponential Integrals and Trigonometric Inequalities -/

section Helpers

private lemma cont_ii {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma cont_partialOrderParam {N : ℕ} (ℬ : Finset (Fin N)) :
    Continuous (partialOrderParam ℬ) := by
  rw [funext (partialOrderParam_def ℬ)]; fun_prop

private lemma abs_cos_mul_cos_add_abs_sin_mul_sin_le_one (a b : ℝ) :
    |Real.cos a| * |Real.cos b| + |Real.sin a| * |Real.sin b| ≤ 1 := by
  have h1 : |Real.cos a * Real.cos b + Real.sin a * Real.sin b| ≤ 1 := by
    rw [← Real.cos_sub]; exact Real.abs_cos_le_one (a - b)
  have h2 : |Real.cos a * Real.cos b - Real.sin a * Real.sin b| ≤ 1 := by
    rw [← Real.cos_add]; exact Real.abs_cos_le_one (a + b)
  rw [← abs_mul, ← abs_mul]
  rcases le_total 0 (Real.cos a * Real.cos b) with hc | hc <;>
    rcases le_total 0 (Real.sin a * Real.sin b) with hs | hs
  · rw [abs_of_nonneg hc, abs_of_nonneg hs]
    exact (le_abs_self _).trans h1
  · rw [abs_of_nonneg hc, abs_of_nonpos hs]
    linarith [(le_abs_self (Real.cos a * Real.cos b - Real.sin a * Real.sin b)).trans h2]
  · rw [abs_of_nonpos hc, abs_of_nonneg hs]
    linarith [(neg_le_abs (Real.cos a * Real.cos b - Real.sin a * Real.sin b)).trans h2]
  · rw [abs_of_nonpos hc, abs_of_nonpos hs]
    linarith [(neg_le_abs (Real.cos a * Real.cos b + Real.sin a * Real.sin b)).trans h1]

private lemma integral_exp_sub_div {m t : ℝ} (hm : 0 < m) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) = m * (1 - Real.exp (-t / m)) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ m * Real.exp (-(t - u) / m)) (Real.exp (-(t - s) / m)) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ -(t - u) / m) m⁻¹ s := by
      have heq : (fun u ↦ -(t - u)) = fun u ↦ u - t := funext fun u ↦ by ring
      have hsub : HasDerivAt (fun u ↦ -(t - u)) 1 s := by
        rw [heq]; simpa using (hasDerivAt_id s).sub_const t
      simpa [div_eq_mul_inv] using hsub.div_const m
    convert (h1.exp).const_mul m using 1
    field_simp [hm.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_ii (by fun_prop) 0 t)]
  have h0 : -(t - 0) / m = -t / m := by ring
  have ht : -(t - t) / m = 0 := by ring
  rw [ht, h0, Real.exp_zero]
  ring

private lemma integral_sub_mul_exp_sub_div {m t : ℝ} (hm : 0 < m) :
    ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s) / m) =
      m ^ 2 * (1 - Real.exp (-t / m) - (t / m) * Real.exp (-t / m)) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ (m * (t - u) + m ^ 2) * Real.exp (-(t - u) / m))
        ((t - s) * Real.exp (-(t - s) / m)) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ m * (t - u) + m ^ 2) (-m) s := by
      have hsub : HasDerivAt (fun u ↦ t - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub t
      simpa using (hsub.const_mul m).add_const (m ^ 2)
    have h2 : HasDerivAt (fun u ↦ Real.exp (-(t - u) / m))
        (Real.exp (-(t - s) / m) * m⁻¹) s := by
      have heq : (fun u ↦ -(t - u)) = fun u ↦ u - t := funext fun u ↦ by ring
      have hsub : HasDerivAt (fun u ↦ -(t - u)) 1 s := by
        rw [heq]; simpa using (hasDerivAt_id s).sub_const t
      convert (hsub.div_const m).exp using 1
      field_simp [hm.ne']
    convert h1.mul h2 using 1
    field_simp [hm.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_ii (by fun_prop) 0 t)]
  have h0 : -(t - 0) / m = -t / m := by ring
  have ht : -(t - t) / m = 0 := by ring
  rw [ht, h0, Real.exp_zero]
  field_simp [hm.ne']
  ring

private lemma integral_exp_sub_mul_exp_sub {m s t : ℝ} (hm : 0 < m) :
    ∫ τ in s..t, Real.exp (-τ / m) = m * (Real.exp (-s / m) - Real.exp (-t / m)) := by
  have hderiv : ∀ τ ∈ Set.uIcc s t,
      HasDerivAt (fun u ↦ -m * Real.exp (-u / m)) (Real.exp (-τ / m)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun u ↦ -u / m) (-m⁻¹) τ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id τ).neg.div_const m
    convert (h1.exp).const_mul (-m) using 1
    field_simp [hm.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_ii (by fun_prop) s t)]
  ring

private lemma elementary_exp_ineq_one {x : ℝ} (_hx : 0 ≤ x) :
    x * Real.exp (-x) - Real.exp (-x) + Real.exp (-2 * x) ≤
      x * Real.exp (-x) * (1 - Real.exp (-x)) := by
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have h2x : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hx1 : (x + 1) * Real.exp (-x) ≤ 1 := by
    calc (x + 1) * Real.exp (-x)
        ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) hexp_pos.le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hmul := mul_le_mul_of_nonneg_left hx1 hexp_pos.le
  rw [h2x]
  linarith

private lemma elementary_exp_ineq_two {x : ℝ} (hx : 0 ≤ x) :
    1 - 2 * x * Real.exp (-x) - Real.exp (-2 * x) ≤ (1 - Real.exp (-x)) ^ 3 := by
  let g₂ : ℝ → ℝ := fun t ↦ (2 * t + 1) * Real.exp t - Real.exp (-t)
  let g₁ : ℝ → ℝ := fun t ↦ (2 * t - 1) * Real.exp t + Real.exp (-t)
  let g₀ : ℝ → ℝ := fun t ↦ (2 * t - 3) * Real.exp t + 4 - Real.exp (-t)
  have hg₂_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g₂ t := fun t ht ↦ by
    have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp ht])
    dsimp [g₂]
    nlinarith [Set.mem_Ici.mp ht, Real.exp_pos t]
  have hg₁_mono : MonotoneOn g₁ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [g₁]; fun_prop)
      (by dsimp [g₁]; fun_prop) fun t ht ↦ ?_
    have hd : HasDerivAt g₁ (g₂ t) t := by
      have h1 : HasDerivAt (fun u ↦ (2 * u - 1) * Real.exp u)
          ((2 * 1 - 0) * Real.exp t + (2 * t - 1) * Real.exp t) t := by
        convert (((hasDerivAt_id t).const_mul 2).sub_const 1).mul (Real.hasDerivAt_exp t) using 1
        · ext u; simp
        · dsimp; ring
      have h2 : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert h1.add h2 using 1
      dsimp [g₂]; ring
    rw [hd.deriv]
    exact hg₂_nn t (interior_subset ht)
  have hg₁_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g₁ t := fun t ht ↦ by
    have h0 : g₁ 0 = 0 := by simp [g₁]
    linarith [hg₁_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht]
  have hg₀_mono : MonotoneOn g₀ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [g₀]; fun_prop)
      (by dsimp [g₀]; fun_prop) fun t ht ↦ ?_
    have hd : HasDerivAt g₀ (g₁ t) t := by
      have h1 : HasDerivAt (fun u ↦ (2 * u - 3) * Real.exp u + 4)
          ((2 * 1 - 0) * Real.exp t + (2 * t - 3) * Real.exp t) t := by
        convert (((hasDerivAt_id t).const_mul 2).sub_const 3).mul (Real.hasDerivAt_exp t)
          |>.add_const 4 using 1
        · ext u; simp
        · dsimp; ring
      have h2 : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert h1.sub h2 using 1
      dsimp [g₁]; ring
    rw [hd.deriv]
    exact hg₁_nn t (interior_subset ht)
  have hg₀_x : 0 ≤ g₀ x := by
    have h0 : g₀ 0 = 0 := by simp [g₀]; ring
    linarith [hg₀_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx]
  have hmul := mul_le_mul_of_nonneg_left hg₀_x (Real.exp_pos (-2 * x)).le
  have h1 : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-2 * x) * Real.exp (-x) = Real.exp (-x) ^ 3 := by
    rw [h3]; ring
  have hexpand : Real.exp (-2 * x) * g₀ x =
      (1 - Real.exp (-x)) ^ 3 - (1 - 2 * x * Real.exp (-x) - Real.exp (-2 * x)) := by
    dsimp [g₀]
    calc Real.exp (-2 * x) * ((2 * x - 3) * Real.exp x + 4 - Real.exp (-x))
        = (2 * x - 3) * (Real.exp (-2 * x) * Real.exp x) + 4 * Real.exp (-2 * x) -
          Real.exp (-2 * x) * Real.exp (-x) := by ring
      _ = (2 * x - 3) * Real.exp (-x) + 4 * Real.exp (-x) ^ 2 - Real.exp (-x) ^ 3 := by
          rw [h1, h2, h3]
      _ = (1 - Real.exp (-x)) ^ 3 - (1 - 2 * x * Real.exp (-x) - Real.exp (-x) ^ 2) := by ring
      _ = (1 - Real.exp (-x)) ^ 3 - (1 - 2 * x * Real.exp (-x) - Real.exp (-2 * x)) := by rw [← h3]
  linarith

end Helpers

/-! ### 2. Duhamel Integral Representations -/

section DuhamelFormulas

/-- **Duhamel formula for velocity**:
$\dot{\theta}_i(t) = \omega_i^0 e^{-t/m} + \frac{1}{m}\int_0^t e^{-(t-s)/m} F_i(\Theta(s))\,ds$. -/
theorem inertial_vel_eq_duhamel {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (hm : 0 < m)
    {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ)
    (i : Fin N) (t : ℝ) :
    deriv θ t i = ω₀ i * Real.exp (-t / m) +
      (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i := by
  have hθ_cont : Continuous θ := Differentiable.continuous fun s ↦ (hθ.2.2 s).1.differentiableAt
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp (u / m) * deriv θ u i)
        ((1 / m) * Real.exp (s / m) * winfreeField ν κ (θ s) i) s := by
    intro s _
    have hexp : HasDerivAt (fun u ↦ Real.exp (u / m)) (Real.exp (s / m) * m⁻¹) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).div_const m).exp
    have hv := (hθ.hasDerivAt_coord i s).2
    convert hexp.mul hv using 1
    rw [winfreeField_apply]
    field_simp [hm.ne']
    ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_ii (by fun_prop) 0 t)
  have h0 : deriv θ 0 i = ω₀ i := congr_fun hθ.2.1 i
  rw [zero_div, Real.exp_zero, one_mul, h0] at hint_eq
  have hmul := congr_arg (fun z ↦ Real.exp (-t / m) * z) hint_eq
  have hexp_cancel : Real.exp (-t / m) * Real.exp (t / m) = 1 := by
    rw [← Real.exp_add, show -t / m + t / m = 0 by ring, Real.exp_zero]
  rw [mul_sub, ← mul_assoc, hexp_cancel, one_mul] at hmul
  have hint_pull : Real.exp (-t / m) *
      ∫ s in (0 : ℝ)..t, (1 / m) * Real.exp (s / m) * winfreeField ν κ (θ s) i =
      (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp_comb : Real.exp (-t / m) * Real.exp (s / m) = Real.exp (-(t - s) / m) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-t / m) * ((1 / m) * Real.exp (s / m) * winfreeField ν κ (θ s) i)
        = (1 / m) * ((Real.exp (-t / m) * Real.exp (s / m)) * winfreeField ν κ (θ s) i) := by ring
      _ = (1 / m) * (Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i) := by rw [hexp_comb]
  linarith

/-- **Duhamel formula for phase**:
$\theta_i(t) = \theta_i^0 + m\omega_i^0(1 - e^{-t/m}) +
\int_0^t F_i(\Theta(s))(1 - e^{-(t-s)/m})\,ds$. -/
theorem inertial_pos_eq_duhamel {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (hm : 0 < m)
    {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ)
    (i : Fin N) (t : ℝ) :
    θ t i = θ₀ i + m * ω₀ i * (1 - Real.exp (-t / m)) +
      ∫ s in (0 : ℝ)..t, winfreeField ν κ (θ s) i * (1 - Real.exp (-(t - s) / m)) := by
  have hθ_cont : Continuous θ := Differentiable.continuous fun s ↦ (hθ.2.2 s).1.differentiableAt
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ θ u i + m * (1 - Real.exp (-(t - u) / m)) * deriv θ u i)
        (winfreeField ν κ (θ s) i * (1 - Real.exp (-(t - s) / m))) s := by
    intro s _
    obtain ⟨hp, hv⟩ := hθ.hasDerivAt_coord i s
    have hexp : HasDerivAt (fun u ↦ m * (1 - Real.exp (-(t - u) / m)))
        (-Real.exp (-(t - s) / m)) s := by
      have hsub : HasDerivAt (fun u ↦ -(t - u) / m) m⁻¹ s := by
        have h1 : HasDerivAt (fun u ↦ -(t - u)) 1 s := by
          have heq : (fun u ↦ -(t - u)) = fun u ↦ u - t := funext fun u ↦ by ring
          rw [heq]
          simpa using (hasDerivAt_id s).sub_const t
        simpa [div_eq_mul_inv] using h1.div_const m
      convert ((hsub.exp).const_sub 1).const_mul m using 1
      field_simp [hm.ne']
    convert hp.add (hexp.mul hv) using 1
    rw [winfreeField_apply]
    field_simp [hm.ne']
    ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_ii (by fun_prop) 0 t)
  have h0_pos : θ 0 i = θ₀ i := congr_fun hθ.1 i
  have h0_vel : deriv θ 0 i = ω₀ i := congr_fun hθ.2.1 i
  have ht_exp : -(t - t) / m = 0 := by ring
  have h0_exp : -(t - 0) / m = -t / m := by ring
  rw [ht_exp, h0_exp, Real.exp_zero, sub_self, mul_zero, zero_mul, add_zero, h0_pos, h0_vel]
    at hint_eq
  linarith

end DuhamelFormulas

/-! ### 3. Speed-Limit Lemma (Lemma 2.5) -/

section SpeedLimit

/-- **Speed limit on oscillator velocities**: for every $i \in [N]$ and $t \ge 0$,
$|\dot{\theta}_i(t)| \le |\omega_i^0| e^{-t/m} + (|\nu_i| + 2\kappa)(1 - e^{-t/m}) \le
\|\Omega^0\|_\infty + M_F$. -/
theorem speed_limit_vel {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m)
    {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    |deriv θ t i| ≤ |ω₀ i| * Real.exp (-t / m) + (|ν i| + 2 * κ) * (1 - Real.exp (-t / m)) ∧
      |ω₀ i| * Real.exp (-t / m) + (|ν i| + 2 * κ) * (1 - Real.exp (-t / m)) ≤
        ‖ω₀‖ + fieldBound ν κ := by
  have hexp_pos : 0 < Real.exp (-t / m) := Real.exp_pos (-t / m)
  have hexp_le_one : Real.exp (-t / m) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)
  have h1m_nn : 0 ≤ 1 - Real.exp (-t / m) := sub_nonneg.mpr hexp_le_one
  have hduhamel := inertial_vel_eq_duhamel hm hθ i t
  have hθ_cont : Continuous θ := Differentiable.continuous fun s ↦ (hθ.2.2 s).1.differentiableAt
  have hF_cont : Continuous (fun s ↦ Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i) := by
    fun_prop
  have hint_le : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i| ≤
      (|ν i| + 2 * κ) * (m * (1 - Real.exp (-t / m))) := by
    calc |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i|
        ≤ ∫ s in (0 : ℝ)..t, |Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i| :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * (|ν i| + 2 * κ) := by
          refine intervalIntegral.integral_mono_on ht (hF_cont.abs.intervalIntegrable 0 t)
            (cont_ii (by fun_prop) 0 t) fun s _ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (abs_winfreeField_apply_le ν hκ (θ s) i)
            (Real.exp_pos _).le
      _ = (|ν i| + 2 * κ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
      _ = (|ν i| + 2 * κ) * (m * (1 - Real.exp (-t / m))) := by rw [integral_exp_sub_div hm]
  have hbound1 : |deriv θ t i| ≤
      |ω₀ i| * Real.exp (-t / m) + (|ν i| + 2 * κ) * (1 - Real.exp (-t / m)) := by
    rw [hduhamel]
    have htri := abs_add_le (ω₀ i * Real.exp (-t / m))
      ((1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i)
    rw [abs_mul, abs_of_pos hexp_pos, abs_mul, abs_of_pos (by positivity : 0 < 1 / m)] at htri
    have hmul : (1 / m) * |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i| ≤
        (|ν i| + 2 * κ) * (1 - Real.exp (-t / m)) := by
      calc (1 / m) * |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i|
          ≤ (1 / m) * ((|ν i| + 2 * κ) * (m * (1 - Real.exp (-t / m)))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (|ν i| + 2 * κ) * (1 - Real.exp (-t / m)) := by field_simp [hm.ne']
    linarith
  refine ⟨hbound1, ?_⟩
  have hω : |ω₀ i| ≤ ‖ω₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₀ i
  have hν : |ν i| ≤ ‖ν‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ν i
  have hMF_nn : 0 ≤ fieldBound ν κ := fieldBound_nonneg ν hκ
  rw [fieldBound_def] at hMF_nn ⊢
  nlinarith [norm_nonneg ω₀, hMF_nn]

/-- Cluster velocity bound: for $i \in \mathcal{B}$ and $t \ge 0$,
$|\dot{\theta}_i(t)| \le \|\Omega_{\mathcal{B}}^0\|_\infty e^{-t/m} +
M_{F,\mathcal{B}}(1 - e^{-t/m})$. -/
theorem speed_limit_vel_subset {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m)
    {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ)
    {ℬ : Finset (Fin N)} {i : Fin N} (hi : i ∈ ℬ) {t : ℝ} (ht : 0 ≤ t) :
    |deriv θ t i| ≤
      subsetSupNorm ℬ ω₀ * Real.exp (-t / m) +
        partialFieldBound ℬ ν κ * (1 - Real.exp (-t / m)) := by
  have hexp_nn : 0 ≤ Real.exp (-t / m) := (Real.exp_pos (-t / m)).le
  have h1m_nn : 0 ≤ 1 - Real.exp (-t / m) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le))
  have h1 := (speed_limit_vel hκ hm hθ i ht).1
  have hω : |ω₀ i| ≤ subsetSupNorm ℬ ω₀ := abs_le_subsetSupNorm hi
  have hν : |ν i| ≤ subsetSupNorm ℬ ν := abs_le_subsetSupNorm hi
  rw [partialFieldBound_def]
  nlinarith

/-- **Speed limit on cluster coupling terms**: for $\mathcal{B} \subseteq [N]$,
$i \in \mathcal{B}$, and $t \ge 0$,
$\left|\frac{d}{dt}(R_{\mathcal{B}}(\Theta(t))\sin\theta_i(t))\right| \le
\frac{2|\mathcal{B}|}{N}\left(\|\Omega_{\mathcal{B}}^0\|_\infty e^{-t/m} +
M_{F,\mathcal{B}}(1 - e^{-t/m})\right)$. -/
theorem speed_limit_partialOrderParam_sin {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) {ℬ : Finset (Fin N)} {i : Fin N} (hi : i ∈ ℬ)
    {t : ℝ} (ht : 0 ≤ t) :
    |deriv (fun s ↦ partialOrderParam ℬ (θ s) * Real.sin (θ s i)) t| ≤
      (2 * (ℬ.card : ℝ) / (N : ℝ)) *
        (subsetSupNorm ℬ ω₀ * Real.exp (-t / m) +
          partialFieldBound ℬ ν κ * (1 - Real.exp (-t / m))) := by
  have hR_deriv : HasDerivAt (fun s ↦ partialOrderParam ℬ (θ s))
      (-(1 / (N : ℝ)) * ∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j) t :=
    hasDerivAt_partialOrderParam ℬ fun j _ ↦ (hθ.hasDerivAt_coord j t).1
  have hsin_deriv : HasDerivAt (fun s ↦ Real.sin (θ s i))
      (Real.cos (θ t i) * deriv θ t i) t :=
    ((hθ.hasDerivAt_coord i t).1).sin
  have hprod_deriv : HasDerivAt (fun s ↦ partialOrderParam ℬ (θ s) * Real.sin (θ s i))
      ((-(1 / (N : ℝ)) * ∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j) * Real.sin (θ t i) +
        partialOrderParam ℬ (θ t) * (Real.cos (θ t i) * deriv θ t i)) t :=
    hR_deriv.mul hsin_deriv
  rw [hprod_deriv.deriv]
  set M_B : ℝ := subsetSupNorm ℬ ω₀ * Real.exp (-t / m) +
    partialFieldBound ℬ ν κ * (1 - Real.exp (-t / m))
  have hM_nn : 0 ≤ M_B := by
    have := subsetSupNorm_nonneg ℬ ω₀
    have := partialFieldBound_nonneg ℬ ν hκ
    have := (Real.exp_pos (-t / m)).le
    have : 0 ≤ 1 - Real.exp (-t / m) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le))
    positivity
  have hvel_le : ∀ j ∈ ℬ, |deriv θ t j| ≤ M_B := fun j hj ↦ speed_limit_vel_subset hκ hm hθ hj ht
  have hR_abs : |partialOrderParam ℬ (θ t)| ≤
      (1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ t j)) := by
    rw [abs_of_nonneg (partialOrderParam_nonneg ℬ (θ t)), partialOrderParam_def]
  have hdR_abs : |-(1 / (N : ℝ)) * ∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j| ≤
      M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, |Real.sin (θ t j)|) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
    have hsum : |∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j| ≤
        M_B * ∑ j ∈ ℬ, |Real.sin (θ t j)| := by
      calc |∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j|
          ≤ ∑ j ∈ ℬ, |Real.sin (θ t j) * deriv θ t j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ ℬ, M_B * |Real.sin (θ t j)| := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hvel_le j hj) (abs_nonneg _)
        _ = M_B * ∑ j ∈ ℬ, |Real.sin (θ t j)| := (Finset.mul_sum _ _ _).symm
    calc (1 / (N : ℝ)) * |∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j|
        ≤ (1 / (N : ℝ)) * (M_B * ∑ j ∈ ℬ, |Real.sin (θ t j)|) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, |Real.sin (θ t j)|) := by ring
  have hterm1 : |partialOrderParam ℬ (θ t) * (Real.cos (θ t i) * deriv θ t i)| ≤
      M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ t j)) * |Real.cos (θ t i)|) := by
    rw [abs_mul, abs_mul]
    have hR_nn : 0 ≤ (1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ t j)) := by
      rw [← partialOrderParam_def]; exact partialOrderParam_nonneg ℬ (θ t)
    calc |partialOrderParam ℬ (θ t)| * (|Real.cos (θ t i)| * |deriv θ t i|)
        ≤ ((1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ t j))) * (|Real.cos (θ t i)| * M_B) :=
          mul_le_mul hR_abs (mul_le_mul_of_nonneg_left (hvel_le i hi) (abs_nonneg _))
            (by positivity) hR_nn
      _ = M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ t j)) * |Real.cos (θ t i)|) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm2 : |(-(1 / (N : ℝ)) * ∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j) * Real.sin (θ t i)| ≤
      M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, |Real.sin (θ t j)| * |Real.sin (θ t i)|) := by
    rw [abs_mul]
    calc |-(1 / (N : ℝ)) * ∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j| * |Real.sin (θ t i)|
        ≤ (M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, |Real.sin (θ t j)|)) * |Real.sin (θ t i)| :=
          mul_le_mul_of_nonneg_right hdR_abs (abs_nonneg _)
      _ = M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, |Real.sin (θ t j)| * |Real.sin (θ t i)|) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have htri := abs_add_le
    ((-(1 / (N : ℝ)) * ∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j) * Real.sin (θ t i))
    (partialOrderParam ℬ (θ t) * (Real.cos (θ t i) * deriv θ t i))
  have hsum_le2 : ∑ j ∈ ℬ, ((1 + Real.cos (θ t j)) * |Real.cos (θ t i)| +
      |Real.sin (θ t j)| * |Real.sin (θ t i)|) ≤ 2 * (ℬ.card : ℝ) := by
    calc ∑ j ∈ ℬ, ((1 + Real.cos (θ t j)) * |Real.cos (θ t i)| +
          |Real.sin (θ t j)| * |Real.sin (θ t i)|)
        ≤ ∑ _j ∈ ℬ, (2 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hcos_i := Real.abs_cos_le_one (θ t i)
          have hcs := abs_cos_mul_cos_add_abs_sin_mul_sin_le_one (θ t j) (θ t i)
          have hcos_j : Real.cos (θ t j) ≤ |Real.cos (θ t j)| := le_abs_self _
          nlinarith [abs_nonneg (Real.cos (θ t i))]
      _ = 2 * (ℬ.card : ℝ) := by simp [mul_comm]
  calc |(-(1 / (N : ℝ)) * ∑ j ∈ ℬ, Real.sin (θ t j) * deriv θ t j) * Real.sin (θ t i) +
        partialOrderParam ℬ (θ t) * (Real.cos (θ t i) * deriv θ t i)|
      ≤ M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, |Real.sin (θ t j)| * |Real.sin (θ t i)|) +
        M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ t j)) * |Real.cos (θ t i)|) := by
        linarith
    _ = M_B * ((1 / (N : ℝ)) * ∑ j ∈ ℬ, ((1 + Real.cos (θ t j)) * |Real.cos (θ t i)| +
          |Real.sin (θ t j)| * |Real.sin (θ t i)|)) := by
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ M_B * ((1 / (N : ℝ)) * (2 * (ℬ.card : ℝ))) := by gcongr
    _ = (2 * (ℬ.card : ℝ) / (N : ℝ)) * M_B := by ring

/-- **Speed limit on full coupling terms**: for every $i \in [N]$ and $t \ge 0$,
$\left|\frac{d}{dt}(R(\Theta(t))\sin\theta_i(t))\right| \le
2\|\Omega^0\|_\infty e^{-t/m} + 2M_F(1 - e^{-t/m})$. -/
theorem speed_limit_orderParam_sin {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    |deriv (fun s ↦ orderParam (θ s) * Real.sin (θ s i)) t| ≤
      2 * ‖ω₀‖ * Real.exp (-t / m) + 2 * fieldBound ν κ * (1 - Real.exp (-t / m)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub := speed_limit_partialOrderParam_sin hκ hm hθ (Finset.mem_univ i) ht
  simp only [partialOrderParam_univ, Finset.card_univ, Fintype.card_fin, subsetSupNorm_univ] at hsub
  have hdiv : 2 * (N : ℝ) / (N : ℝ) = 2 := by field_simp [hN_pos.ne']
  have hMF : partialFieldBound Finset.univ ν κ = fieldBound ν κ := by
    simp only [partialFieldBound_def, fieldBound_def, subsetSupNorm_univ]
  rw [hdiv, hMF] at hsub
  linarith

end SpeedLimit

/-! ### 4. First-Order Velocity Approximation (Lemma 2.6) -/

section OrderLowering

private lemma integral_diff_bound_of_speed_limit {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) {ℬ : Finset (Fin N)} {i : Fin N} (hi : i ∈ ℬ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |partialOrderParam ℬ (θ t) * Real.sin (θ t i) -
      partialOrderParam ℬ (θ s) * Real.sin (θ s i)| ≤
      (2 * (ℬ.card : ℝ) / (N : ℝ)) *
        (m * subsetSupNorm ℬ ω₀ * (Real.exp (-s / m) - Real.exp (-t / m)) +
          partialFieldBound ℬ ν κ * (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m))) := by
  have hRB_cont : Continuous (partialOrderParam ℬ) := cont_partialOrderParam ℬ
  let g : ℝ → ℝ := fun τ ↦ partialOrderParam ℬ (θ τ) * Real.sin (θ τ i)
  have hg_diff : ∀ τ : ℝ, DifferentiableAt ℝ g τ := by
    intro τ
    have hR : DifferentiableAt ℝ (fun u ↦ partialOrderParam ℬ (θ u)) τ :=
      (hasDerivAt_partialOrderParam ℬ fun j _ ↦ (hθ.hasDerivAt_coord j τ).1).differentiableAt
    have hsin : DifferentiableAt ℝ (fun u ↦ Real.sin (θ u i)) τ :=
      ((hθ.hasDerivAt_coord i τ).1).sin.differentiableAt
    exact hR.mul hsin
  have hderiv_cont : Continuous (deriv g) := by
    have heq : deriv g = fun τ ↦
        (-(1 / (N : ℝ)) * ∑ j ∈ ℬ, Real.sin (θ τ j) * deriv θ τ j) * Real.sin (θ τ i) +
          partialOrderParam ℬ (θ τ) * (Real.cos (θ τ i) * deriv θ τ i) := by
      ext τ
      have hR_d := hasDerivAt_partialOrderParam ℬ fun j _ ↦ (hθ.hasDerivAt_coord j τ).1
      have hsin_d := ((hθ.hasDerivAt_coord i τ).1).sin
      exact (hR_d.mul hsin_d).deriv
    rw [heq]
    have hθ_cont : Continuous θ := Differentiable.continuous fun τ ↦ (hθ.2.2 τ).1.differentiableAt
    have hv_cont : Continuous (deriv θ) :=
      Differentiable.continuous fun τ ↦ (hθ.2.2 τ).2.differentiableAt
    fun_prop
  have hftc : g t - g s = ∫ τ in s..t, deriv g τ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ (hg_diff τ).hasDerivAt)
      (hderiv_cont.intervalIntegrable s t)).symm
  let C : ℝ := 2 * (ℬ.card : ℝ) / (N : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  calc |g t - g s| = |∫ τ in s..t, deriv g τ| := by rw [hftc]
    _ ≤ ∫ τ in s..t, |deriv g τ| := intervalIntegral.abs_integral_le_integral_abs hst
    _ ≤ ∫ τ in s..t, C * (subsetSupNorm ℬ ω₀ * Real.exp (-τ / m) +
          partialFieldBound ℬ ν κ * (1 - Real.exp (-τ / m))) := by
        refine intervalIntegral.integral_mono_on hst (hderiv_cont.abs.intervalIntegrable s t)
          (cont_ii (by fun_prop) s t) fun τ hτ ↦ ?_
        exact speed_limit_partialOrderParam_sin hκ hm hθ hi (hs.trans hτ.1)
    _ = C * (subsetSupNorm ℬ ω₀ * (∫ τ in s..t, Real.exp (-τ / m)) +
          partialFieldBound ℬ ν κ * ((∫ _τ in s..t, (1 : ℝ)) -
            ∫ τ in s..t, Real.exp (-τ / m))) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral.integral_add (cont_ii (by fun_prop) s t) (cont_ii (by fun_prop) s t),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (cont_ii (by fun_prop) s t) (cont_ii (by fun_prop) s t)]
    _ = C * (m * subsetSupNorm ℬ ω₀ * (Real.exp (-s / m) - Real.exp (-t / m)) +
          partialFieldBound ℬ ν κ * (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m))) := by
        rw [integral_exp_sub_mul_exp_sub hm, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        ring

/-- **Pointwise approximation of second-order velocity by first-order** (cluster form):
for $\mathcal{B} \subseteq [N]$, $i \in \mathcal{B}$, and $t \ge 0$,
$\left|\dot{\theta}_i(t) - \omega_i^0 e^{-t/m} - \nu_i(1 - e^{-t/m}) +
\kappa R_{\mathcal{B}}(\Theta(t))\sin\theta_i(t)(1 - e^{-t/m})\right| \le
2\kappa(1 - e^{-t/m})\left(\frac{|\mathcal{B}|}{N}\left(\|\Omega_{\mathcal{B}}^0\|_\infty t e^{-t/m}
+ m M_{F,\mathcal{B}}(1 - e^{-t/m})^2\right) + \frac{N - |\mathcal{B}|}{N}\right)$. -/
theorem order_lowering_partial {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m)
    {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ)
    {ℬ : Finset (Fin N)} {i : Fin N} (hi : i ∈ ℬ) {t : ℝ} (ht : 0 ≤ t) :
    |deriv θ t i - ω₀ i * Real.exp (-t / m) - ν i * (1 - Real.exp (-t / m)) +
      κ * partialOrderParam ℬ (θ t) * Real.sin (θ t i) * (1 - Real.exp (-t / m))| ≤
      2 * κ * (1 - Real.exp (-t / m)) *
        (((ℬ.card : ℝ) / (N : ℝ)) *
          (subsetSupNorm ℬ ω₀ * t * Real.exp (-t / m) +
            m * partialFieldBound ℬ ν κ * (1 - Real.exp (-t / m)) ^ 2) +
          (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ))) := by
  have hRB_cont : Continuous (partialOrderParam ℬ) := cont_partialOrderParam ℬ
  have hRBc_cont : Continuous (partialOrderParam ℬᶜ) := cont_partialOrderParam ℬᶜ
  have hduhamel := inertial_vel_eq_duhamel hm hθ i t
  have hθ_cont : Continuous θ := Differentiable.continuous fun s ↦ (hθ.2.2 s).1.differentiableAt
  let diffInt : ℝ := ∫ s in (0 : ℝ)..t,
    (partialOrderParam ℬ (θ t) * Real.sin (θ t i) -
      partialOrderParam ℬ (θ s) * Real.sin (θ s i)) * Real.exp (-(t - s) / m)
  let complInt : ℝ := ∫ s in (0 : ℝ)..t,
    partialOrderParam ℬᶜ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m)
  have hdecomp : deriv θ t i - ω₀ i * Real.exp (-t / m) - ν i * (1 - Real.exp (-t / m)) +
      κ * partialOrderParam ℬ (θ t) * Real.sin (θ t i) * (1 - Real.exp (-t / m)) =
      (κ / m) * diffInt - (κ / m) * complInt := by
    have hint1 : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i =
        ν i * (m * (1 - Real.exp (-t / m))) -
        κ * (∫ s in (0 : ℝ)..t,
          partialOrderParam ℬ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m)) -
        κ * complInt := by
      have h1 : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i =
          (∫ s in (0 : ℝ)..t, ν i * Real.exp (-(t - s) / m)) -
          (∫ s in (0 : ℝ)..t,
            κ * (partialOrderParam ℬ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m))) -
          (∫ s in (0 : ℝ)..t,
            κ * (partialOrderParam ℬᶜ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m))) := by
        rw [intervalIntegral.integral_congr (fun s _ ↦ show
              Real.exp (-(t - s) / m) * winfreeField ν κ (θ s) i =
              (ν i * Real.exp (-(t - s) / m) -
                κ * (partialOrderParam ℬ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m))) -
                κ * (partialOrderParam ℬᶜ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m)) by
              rw [winfreeField_apply, orderParam_eq_add_compl ℬ (θ s)]; ring),
          intervalIntegral.integral_sub
            (cont_ii (by fun_prop) 0 t) (cont_ii (by fun_prop) 0 t),
          intervalIntegral.integral_sub
            (cont_ii (by fun_prop) 0 t) (cont_ii (by fun_prop) 0 t)]
      rw [h1, intervalIntegral.integral_const_mul, integral_exp_sub_div hm,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hint2 : (κ / m) * diffInt =
        κ * partialOrderParam ℬ (θ t) * Real.sin (θ t i) * (1 - Real.exp (-t / m)) -
        (κ / m) * (∫ s in (0 : ℝ)..t,
          partialOrderParam ℬ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m)) := by
      dsimp [diffInt]
      have hsub2 : ∫ s in (0 : ℝ)..t,
          (partialOrderParam ℬ (θ t) * Real.sin (θ t i) -
            partialOrderParam ℬ (θ s) * Real.sin (θ s i)) * Real.exp (-(t - s) / m) =
          ∫ s in (0 : ℝ)..t,
            ((partialOrderParam ℬ (θ t) * Real.sin (θ t i)) * Real.exp (-(t - s) / m) -
              partialOrderParam ℬ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m)) :=
        intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hsub2,
        intervalIntegral.integral_sub (cont_ii (by fun_prop) 0 t) (cont_ii (by fun_prop) 0 t),
        intervalIntegral.integral_const_mul, integral_exp_sub_div hm]
      field_simp [hm.ne']
    rw [hduhamel, hint1, hint2]
    field_simp [hm.ne']
    ring
  rw [hdecomp]
  have hcompl_card : (ℬᶜ.card : ℝ) = ((N - ℬ.card : ℕ) : ℝ) := by
    have hcard : ℬᶜ.card = N - ℬ.card := by simp [Finset.card_compl]
    rw [hcard]
  have hcompl_bound : |(κ / m) * complInt| ≤
      2 * κ * (1 - Real.exp (-t / m)) * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ)) := by
    dsimp [complInt]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ / m)]
    have hint_c : |∫ s in (0 : ℝ)..t,
        partialOrderParam ℬᶜ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m)| ≤
        (2 * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ))) * (m * (1 - Real.exp (-t / m))) := by
      calc |∫ s in (0 : ℝ)..t,
            partialOrderParam ℬᶜ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m)|
          ≤ ∫ s in (0 : ℝ)..t,
              |partialOrderParam ℬᶜ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m)| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ s in (0 : ℝ)..t,
              (2 * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ))) * Real.exp (-(t - s) / m) := by
            refine intervalIntegral.integral_mono_on ht (cont_ii (by fun_prop) 0 t)
              (cont_ii (by fun_prop) 0 t) fun s _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (partialOrderParam_nonneg ℬᶜ (θ s)),
              abs_of_pos (Real.exp_pos _)]
            have hR_le : partialOrderParam ℬᶜ (θ s) ≤ 2 * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ)) := by
              have h1 := partialOrderParam_le ℬᶜ (θ s)
              rw [hcompl_card] at h1
              linarith [show 2 * ((N - ℬ.card : ℕ) : ℝ) / (N : ℝ) =
                2 * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ)) by ring]
            have hsin_le := Real.abs_sin_le_one (θ s i)
            have hexp_nn := (Real.exp_pos (-(t - s) / m)).le
            calc partialOrderParam ℬᶜ (θ s) * |Real.sin (θ s i)| * Real.exp (-(t - s) / m)
                ≤ (2 * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ))) * 1 * Real.exp (-(t - s) / m) := by
                  gcongr
              _ = (2 * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ))) * Real.exp (-(t - s) / m) := by ring
        _ = (2 * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ))) *
              ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) :=
            intervalIntegral.integral_const_mul _ _
        _ = (2 * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ))) * (m * (1 - Real.exp (-t / m))) := by
            rw [integral_exp_sub_div hm]
    calc (κ / m) * |∫ s in (0 : ℝ)..t,
          partialOrderParam ℬᶜ (θ s) * Real.sin (θ s i) * Real.exp (-(t - s) / m)|
        ≤ (κ / m) * ((2 * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ))) * (m * (1 - Real.exp (-t / m)))) :=
          mul_le_mul_of_nonneg_left hint_c (by positivity)
      _ = 2 * κ * (1 - Real.exp (-t / m)) * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ)) := by
          field_simp [hm.ne']
  have hmain_int_bound : |(κ / m) * diffInt| ≤
      2 * κ * (1 - Real.exp (-t / m)) * (((ℬ.card : ℝ) / (N : ℝ)) *
        (subsetSupNorm ℬ ω₀ * t * Real.exp (-t / m) +
          m * partialFieldBound ℬ ν κ * (1 - Real.exp (-t / m)) ^ 2)) := by
    dsimp [diffInt]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ / m)]
    let C : ℝ := 2 * (ℬ.card : ℝ) / (N : ℝ)
    let A : ℝ := m * subsetSupNorm ℬ ω₀
    let B : ℝ := partialFieldBound ℬ ν κ
    have hC_nn : 0 ≤ C := by positivity
    have hint_step : |∫ s in (0 : ℝ)..t,
        (partialOrderParam ℬ (θ t) * Real.sin (θ t i) -
          partialOrderParam ℬ (θ s) * Real.sin (θ s i)) * Real.exp (-(t - s) / m)| ≤
        C * (A * (Real.exp (-t / m) * ∫ s in (0 : ℝ)..t, (1 - Real.exp (-(t - s) / m))) +
          B * ∫ s in (0 : ℝ)..t, (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)) *
            Real.exp (-(t - s) / m)) := by
      calc |∫ s in (0 : ℝ)..t,
            (partialOrderParam ℬ (θ t) * Real.sin (θ t i) -
              partialOrderParam ℬ (θ s) * Real.sin (θ s i)) * Real.exp (-(t - s) / m)|
          ≤ ∫ s in (0 : ℝ)..t,
              |(partialOrderParam ℬ (θ t) * Real.sin (θ t i) -
                partialOrderParam ℬ (θ s) * Real.sin (θ s i)) * Real.exp (-(t - s) / m)| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ s in (0 : ℝ)..t,
              (C * (A * (Real.exp (-s / m) - Real.exp (-t / m)) +
                B * (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)))) *
              Real.exp (-(t - s) / m) := by
            refine intervalIntegral.integral_mono_on ht (cont_ii (by fun_prop) 0 t)
              (cont_ii (by fun_prop) 0 t) fun s hs ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right
              (integral_diff_bound_of_speed_limit hκ hm hθ hi hs.1 hs.2) (Real.exp_pos _).le
        _ = C * (A * (Real.exp (-t / m) * ∫ s in (0 : ℝ)..t, (1 - Real.exp (-(t - s) / m))) +
              B * ∫ s in (0 : ℝ)..t, (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)) *
                Real.exp (-(t - s) / m)) := by
            have hlin : ∀ s : ℝ,
                (C * (A * (Real.exp (-s / m) - Real.exp (-t / m)) +
                  B * (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)))) *
                Real.exp (-(t - s) / m) =
                C * (A * (Real.exp (-t / m) * (1 - Real.exp (-(t - s) / m))) +
                  B * ((t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)) *
                    Real.exp (-(t - s) / m))) := by
              intro s
              have hexp1 : Real.exp (-s / m) * Real.exp (-(t - s) / m) = Real.exp (-t / m) := by
                rw [← Real.exp_add]; congr 1; ring
              calc (C * (A * (Real.exp (-s / m) - Real.exp (-t / m)) +
                    B * (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)))) *
                  Real.exp (-(t - s) / m)
                  = C * (A * (Real.exp (-s / m) * Real.exp (-(t - s) / m) -
                      Real.exp (-t / m) * Real.exp (-(t - s) / m)) +
                    B * ((t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)) *
                      Real.exp (-(t - s) / m))) := by ring
                _ = C * (A * (Real.exp (-t / m) * (1 - Real.exp (-(t - s) / m))) +
                      B * ((t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)) *
                        Real.exp (-(t - s) / m))) := by rw [hexp1]; ring
            simp_rw [hlin]
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (cont_ii (by fun_prop) 0 t) (cont_ii (by fun_prop) 0 t),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
    have hint_a : ∫ s in (0 : ℝ)..t, (1 - Real.exp (-(t - s) / m)) =
        t - m + m * Real.exp (-t / m) := by
      rw [intervalIntegral.integral_sub (cont_ii (by fun_prop) 0 t) (cont_ii (by fun_prop) 0 t),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_exp_sub_div hm]
      ring
    have hint_b : ∫ s in (0 : ℝ)..t,
        (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)) * Real.exp (-(t - s) / m) =
        m * (m - 2 * t * Real.exp (-t / m) - m * Real.exp (-2 * (t / m))) := by
      have hsplit_b : ∀ s : ℝ,
          (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)) * Real.exp (-(t - s) / m) =
          (t - s) * Real.exp (-(t - s) / m) - m * Real.exp (-t / m) +
            m * Real.exp (-t / m) * Real.exp (-(t - s) / m) := by
        intro s
        have hexp1 : Real.exp (-s / m) * Real.exp (-(t - s) / m) = Real.exp (-t / m) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (t - s - m * Real.exp (-s / m) + m * Real.exp (-t / m)) * Real.exp (-(t - s) / m)
            = (t - s) * Real.exp (-(t - s) / m) -
              m * (Real.exp (-s / m) * Real.exp (-(t - s) / m)) +
              m * Real.exp (-t / m) * Real.exp (-(t - s) / m) := by ring
          _ = (t - s) * Real.exp (-(t - s) / m) - m * Real.exp (-t / m) +
              m * Real.exp (-t / m) * Real.exp (-(t - s) / m) := by rw [hexp1]
      simp_rw [hsplit_b]
      rw [intervalIntegral.integral_add (cont_ii (by fun_prop) 0 t) (cont_ii (by fun_prop) 0 t),
        intervalIntegral.integral_sub (cont_ii (by fun_prop) 0 t) (cont_ii (by fun_prop) 0 t),
        integral_sub_mul_exp_sub_div hm, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, integral_exp_sub_div hm]
      have h2t : Real.exp (-2 * (t / m)) = Real.exp (-t / m) * Real.exp (-t / m) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2t]
      field_simp [hm.ne']
      ring
    rw [hint_a, hint_b] at hint_step
    have hx_nn : 0 ≤ t / m := div_nonneg ht hm.le
    have he1 := elementary_exp_ineq_one hx_nn
    have he2 := elementary_exp_ineq_two hx_nn
    have hA_nn : 0 ≤ A := mul_nonneg hm.le (subsetSupNorm_nonneg ℬ ω₀)
    have hB_nn : 0 ≤ B := partialFieldBound_nonneg ℬ ν hκ
    have hterm_a : A * (Real.exp (-t / m) * (t - m + m * Real.exp (-t / m))) ≤
        m * (subsetSupNorm ℬ ω₀ * t * Real.exp (-t / m) * (1 - Real.exp (-t / m))) := by
      have hscale := mul_le_mul_of_nonneg_left he1 hm.le
      have hrew1 : m * ((t / m) * Real.exp (-(t / m)) - Real.exp (-(t / m)) +
          Real.exp (-2 * (t / m))) =
          Real.exp (-t / m) * (t - m + m * Real.exp (-t / m)) := by
        have h2t : Real.exp (-2 * (t / m)) = Real.exp (-t / m) * Real.exp (-t / m) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [show -(t / m) = -t / m by ring] at *
        rw [h2t]
        field_simp [hm.ne']
      have hrew2 : m * ((t / m) * Real.exp (-(t / m)) * (1 - Real.exp (-(t / m)))) =
          t * Real.exp (-t / m) * (1 - Real.exp (-t / m)) := by
        rw [show -(t / m) = -t / m by ring]
        field_simp [hm.ne']
      rw [hrew1, hrew2] at hscale
      calc A * (Real.exp (-t / m) * (t - m + m * Real.exp (-t / m)))
          ≤ A * (t * Real.exp (-t / m) * (1 - Real.exp (-t / m))) :=
            mul_le_mul_of_nonneg_left hscale hA_nn
        _ = m * (subsetSupNorm ℬ ω₀ * t * Real.exp (-t / m) * (1 - Real.exp (-t / m))) := by
            dsimp [A]; ring
    have hterm_b : B * (m * (m - 2 * t * Real.exp (-t / m) - m * Real.exp (-2 * (t / m)))) ≤
        m * (m * B * (1 - Real.exp (-t / m)) ^ 3) := by
      have hscale := mul_le_mul_of_nonneg_left he2 (sq_nonneg m)
      have hrew1 : m ^ 2 * (1 - 2 * (t / m) * Real.exp (-(t / m)) - Real.exp (-2 * (t / m))) =
          m * (m - 2 * t * Real.exp (-t / m) - m * Real.exp (-2 * (t / m))) := by
        rw [show -(t / m) = -t / m by ring]
        field_simp [hm.ne']
      rw [hrew1, show -(t / m) = -t / m by ring] at hscale
      calc B * (m * (m - 2 * t * Real.exp (-t / m) - m * Real.exp (-2 * (t / m))))
          ≤ B * (m ^ 2 * (1 - Real.exp (-t / m)) ^ 3) := mul_le_mul_of_nonneg_left hscale hB_nn
        _ = m * (m * B * (1 - Real.exp (-t / m)) ^ 3) := by ring
    have hint_comb : |∫ s in (0 : ℝ)..t,
        (partialOrderParam ℬ (θ t) * Real.sin (θ t i) -
          partialOrderParam ℬ (θ s) * Real.sin (θ s i)) * Real.exp (-(t - s) / m)| ≤
        C * (m * (subsetSupNorm ℬ ω₀ * t * Real.exp (-t / m) * (1 - Real.exp (-t / m))) +
          m * (m * B * (1 - Real.exp (-t / m)) ^ 3)) :=
      hint_step.trans (mul_le_mul_of_nonneg_left (add_le_add hterm_a hterm_b) hC_nn)
    calc (κ / m) * |∫ s in (0 : ℝ)..t,
          (partialOrderParam ℬ (θ t) * Real.sin (θ t i) -
            partialOrderParam ℬ (θ s) * Real.sin (θ s i)) * Real.exp (-(t - s) / m)|
        ≤ (κ / m) * (C * (m * (subsetSupNorm ℬ ω₀ * t * Real.exp (-t / m) *
              (1 - Real.exp (-t / m))) + m * (m * B * (1 - Real.exp (-t / m)) ^ 3))) :=
          mul_le_mul_of_nonneg_left hint_comb (by positivity)
      _ = 2 * κ * (1 - Real.exp (-t / m)) * (((ℬ.card : ℝ) / (N : ℝ)) *
            (subsetSupNorm ℬ ω₀ * t * Real.exp (-t / m) +
              m * partialFieldBound ℬ ν κ * (1 - Real.exp (-t / m)) ^ 2)) := by
          dsimp [C, B]
          field_simp [hm.ne']
  calc |(κ / m) * diffInt - (κ / m) * complInt|
      ≤ |(κ / m) * diffInt| + |(κ / m) * complInt| := abs_sub _ _
    _ ≤ 2 * κ * (1 - Real.exp (-t / m)) * (((ℬ.card : ℝ) / (N : ℝ)) *
          (subsetSupNorm ℬ ω₀ * t * Real.exp (-t / m) +
            m * partialFieldBound ℬ ν κ * (1 - Real.exp (-t / m)) ^ 2)) +
        2 * κ * (1 - Real.exp (-t / m)) * (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ)) :=
        add_le_add hmain_int_bound hcompl_bound
    _ = 2 * κ * (1 - Real.exp (-t / m)) *
          (((ℬ.card : ℝ) / (N : ℝ)) *
            (subsetSupNorm ℬ ω₀ * t * Real.exp (-t / m) +
              m * partialFieldBound ℬ ν κ * (1 - Real.exp (-t / m)) ^ 2) +
            (((N - ℬ.card : ℕ) : ℝ) / (N : ℝ))) := by ring

/-- **Pointwise approximation of second-order velocity by first-order** (full system):
for every $i \in [N]$ and $t \ge 0$,
$\left|\dot{\theta}_i(t) - \omega_i^0 e^{-t/m} - \nu_i(1 - e^{-t/m}) +
\kappa R(\Theta(t))\sin\theta_i(t)(1 - e^{-t/m})\right| \le
2\kappa \|\Omega^0\|_\infty t e^{-t/m}(1 - e^{-t/m}) + 2m\kappa M_F(1 - e^{-t/m})^3$. -/
theorem order_lowering_full {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    |deriv θ t i - ω₀ i * Real.exp (-t / m) - ν i * (1 - Real.exp (-t / m)) +
      κ * orderParam (θ t) * Real.sin (θ t i) * (1 - Real.exp (-t / m))| ≤
      2 * κ * ‖ω₀‖ * t * Real.exp (-t / m) * (1 - Real.exp (-t / m)) +
        2 * m * κ * fieldBound ν κ * (1 - Real.exp (-t / m)) ^ 3 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub := order_lowering_partial hκ hm hθ (Finset.mem_univ i) ht
  simp only [partialOrderParam_univ, Finset.card_univ, Fintype.card_fin, Nat.sub_self,
    Nat.cast_zero, zero_div, add_zero, subsetSupNorm_univ] at hsub
  have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self hN_pos.ne'
  rw [hdiv, one_mul] at hsub
  have hMF : partialFieldBound Finset.univ ν κ = fieldBound ν κ := by
    simp only [partialFieldBound_def, fieldBound_def, subsetSupNorm_univ]
  rw [hMF] at hsub
  linarith

end OrderLowering

/-! ### 5. Initial-Layer Effect on the Order Parameter (Lemma 2.7) -/

section InitialLayer

/-- **Initial-layer lower bound on $R(t)$**: if $\delta \in (0, 1)$ and $\eta > 0$ satisfy
$m\|\Omega^0\|_\infty(1 - e^{-\eta}) + M_F \cdot m(\eta - 1 + e^{-\eta}) < (1 - \delta) R_0$,
then $R(\Theta(t)) > \delta R_0$ for all $t \in [0, \eta m]$. -/
theorem initial_layer_orderParam_gt {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) {δ η : ℝ} (hη : 0 < η)
    (hsmall : m * ‖ω₀‖ * (1 - Real.exp (-η)) +
      fieldBound ν κ * m * (η - 1 + Real.exp (-η)) < (1 - δ) * orderParam θ₀)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (η * m)) :
    δ * orderParam θ₀ < orderParam (θ t) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hθ_cont : Continuous θ := Differentiable.continuous fun s ↦ (hθ.2.2 s).1.differentiableAt
  have hv_cont : Continuous (deriv θ) :=
    Differentiable.continuous fun s ↦ (hθ.2.2 s).2.differentiableAt
  have hR_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ orderParam (θ u))
      (-(1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ s j) * deriv θ s j) s := fun s ↦
    hasDerivAt_orderParam fun j ↦ (hθ.hasDerivAt_coord j s).1
  have hR_deriv_cont : Continuous (deriv (fun u ↦ orderParam (θ u))) := by
    have heq : deriv (fun u ↦ orderParam (θ u)) = fun s ↦
        -(1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ s j) * deriv θ s j :=
      funext fun s ↦ (hR_deriv s).deriv
    rw [heq]; fun_prop
  have hftc : orderParam (θ t) - orderParam (θ 0) =
      ∫ s in (0 : ℝ)..t, deriv (fun u ↦ orderParam (θ u)) s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hR_deriv s).deriv ▸ hR_deriv s)
      (hR_deriv_cont.intervalIntegrable 0 t)).symm
  let M : ℝ → ℝ := fun s ↦ ‖ω₀‖ * Real.exp (-s / m) + fieldBound ν κ * (1 - Real.exp (-s / m))
  have hM_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ M s := fun s hs ↦ by
    have hexp := (Real.exp_pos (-s / m)).le
    have h1m : 0 ≤ 1 - Real.exp (-s / m) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le))
    have hMF := fieldBound_nonneg ν hκ
    dsimp [M]; positivity
  have hdR_le : ∀ s ∈ Set.Icc (0 : ℝ) (η * m),
      |deriv (fun u ↦ orderParam (θ u)) s| ≤ M s := by
    intro s hs
    rw [(hR_deriv s).deriv, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
    have hsum : |∑ j : Fin N, Real.sin (θ s j) * deriv θ s j| ≤ (N : ℝ) * M s := by
      calc |∑ j : Fin N, Real.sin (θ s j) * deriv θ s j|
          ≤ ∑ j : Fin N, |Real.sin (θ s j) * deriv θ s j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, M s := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hsin := Real.abs_sin_le_one (θ s j)
            have hv_le' : |deriv θ s j| ≤ M s := by
              have h1 := (speed_limit_vel hκ hm hθ j hs.1).1
              have hω : |ω₀ j| ≤ ‖ω₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₀ j
              have hν : |ν j| ≤ ‖ν‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ν j
              have hexp := (Real.exp_pos (-s / m)).le
              have h1m : 0 ≤ 1 - Real.exp (-s / m) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) hm.le))
              dsimp [M]; rw [fieldBound_def]
              nlinarith
            nlinarith [abs_nonneg (Real.sin (θ s j)), abs_nonneg (deriv θ s j)]
        _ = (N : ℝ) * M s := by simp
    calc (1 / (N : ℝ)) * |∑ j : Fin N, Real.sin (θ s j) * deriv θ s j|
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * M s) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M s := by field_simp [hN_pos.ne']
  have hM_cont : Continuous M := by dsimp [M]; fun_prop
  have hint_t_le : ∫ s in (0 : ℝ)..t, M s ≤ ∫ s in (0 : ℝ)..(η * m), M s := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (cont_ii hM_cont 0 t) (cont_ii hM_cont t (η * m))
    have htail : 0 ≤ ∫ s in t..(η * m), M s :=
      intervalIntegral.integral_nonneg ht.2 fun s hs ↦ hM_nn s (ht.1.trans hs.1)
    linarith
  have hint_eval : ∫ s in (0 : ℝ)..(η * m), M s =
      m * ‖ω₀‖ * (1 - Real.exp (-η)) + fieldBound ν κ * m * (η - 1 + Real.exp (-η)) := by
    dsimp [M]
    rw [intervalIntegral.integral_add (cont_ii (by fun_prop) 0 (η * m))
          (cont_ii (by fun_prop) 0 (η * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cont_ii (by fun_prop) 0 (η * m))
        (cont_ii (by fun_prop) 0 (η * m)),
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      integral_exp_sub_mul_exp_sub hm, neg_zero, zero_div, Real.exp_zero]
    have hdiv : -(η * m) / m = -η := by field_simp [hm.ne']
    rw [hdiv]
    ring
  have habs_int : |∫ s in (0 : ℝ)..t, deriv (fun u ↦ orderParam (θ u)) s| ≤
      ∫ s in (0 : ℝ)..t, M s := by
    calc |∫ s in (0 : ℝ)..t, deriv (fun u ↦ orderParam (θ u)) s|
        ≤ ∫ s in (0 : ℝ)..t, |deriv (fun u ↦ orderParam (θ u)) s| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, M s :=
          intervalIntegral.integral_mono_on ht.1 (hR_deriv_cont.abs.intervalIntegrable 0 t)
            (cont_ii (by dsimp [M]; fun_prop) 0 t) fun s hs ↦ hdR_le s ⟨hs.1, hs.2.trans ht.2⟩
  rw [hθ.1] at hftc
  have hlower : orderParam θ₀ - ∫ s in (0 : ℝ)..(η * m), M s ≤ orderParam (θ t) := by
    linarith [(neg_le_abs _).trans habs_int]
  linarith

end InitialLayer

end Papers.arxiv_2605_01695
