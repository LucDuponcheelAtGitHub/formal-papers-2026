module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02106.SemiclassicalFlow
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Irrelevant Perturbations of the Linear Chaotic Fixed Point

Formalization of Section 6.2, Classes 1 and 2 (irrelevant constant shifts `b(n) = α * (n + c)`
with `O(1 / n)` corrections, the `SU(1, 1)` Lanczos realization, and irrelevant logarithmic drift
`b(n) = α * n + β * log n`), of Murugan and van Zyl (`arXiv:2602.02106v2`), *A Schwinger-Keldysh
Formulation of Semiclassical Operator Dynamics*, under standard Lean axioms.

## Main Results

- **Class 1 (Constant Shift & `O(1 / n)` Corrections)**: `constShift_hasDerivAt`,
  `constShift_growing_trajectory`, `constShift_growing_asymptotic`, `constShift_general_trajectory`,
  `constShift_su11_origin_identity`, `constShift_general_asymptotic`,
  `su11_lanczos_half_shift_bound`, `su11_lanczos_asymptotic`, `invLinearShift_tendsto`, and
  `invLinearShift_asymptotic_exp`.
- **Class 2 (Logarithmic Drift `b(n) = α * n + β * log n`)**: `logDrift_hasDerivAt`,
  `logDrift_deriv_tendsto`, `logDrift_ode_equiv`, `logDriftFirstIterate`,
  `logDriftFirstIterate_apply`, `logDriftFirstIterate_def`, `logDriftFirstIterate_zero`,
  `logDrift_first_iterate_deriv`, `logDrift_first_iterate_expand`,
  `logDrift_asymptotic_exp_of_lowerBound`, and `logDrift_asymptotic_exp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_02106

open Filter Real
open scoped Topology

/-! ### Internal Calculus Helpers -/

private theorem exp_mul_hasDerivAt (c s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
  simpa using ((hasDerivAt_id s).const_mul c).exp

private theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun t : ℝ ↦ Real.exp (-(c * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  simpa [neg_mul] using hcomp

private theorem monotoneOn_Ici_of_deriv {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x) (hf' : ∀ x, a ≤ x → 0 ≤ f' x) :
    MonotoneOn f (Set.Ici a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  exact fun x hx ↦ by rw [(hf x hx.le).deriv]; exact hf' x hx.le

private theorem antitoneOn_Ici_of_deriv {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x) (hf' : ∀ x, a ≤ x → f' x ≤ 0) :
    AntitoneOn f (Set.Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  exact fun x hx ↦ by rw [(hf x hx.le).deriv]; exact hf' x hx.le

private theorem monotoneOn_tendsto_of_bddAbove {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Set.Ici 0)) (hbdd : BddAbove (g '' Set.Ici 0)) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  refine ⟨sSup (g '' Set.Ici 0), Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hne : (g '' Set.Ici 0).Nonempty := ⟨g 0, 0, Set.self_mem_Ici, rfl⟩
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hygt⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (sSup (g '' Set.Ici 0)) hε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hmono ht₀ (le_trans ht₀ ht) ht],
    by linarith [le_csSup hbdd ⟨t, le_trans ht₀ ht, rfl⟩]⟩

/-! ### Class 1: Irrelevant Constant Shift `b(n) = α * (n + c)` and `O(1 / n)` Corrections -/

/-- Derivative of `b(n) = α * (n + c)` is `α`, unchanged from the linear fixed point. -/
theorem constShift_hasDerivAt (α c x : ℝ) : HasDerivAt (fun s ↦ α * (s + c)) α x := by
  simpa using ((hasDerivAt_id x).add_const c).const_mul α

/-- Exact growing-manifold trajectory for constant-shifted Lanczos `b(n) = α * (n + c)`. -/
theorem constShift_growing_trajectory (α c n₀ : ℝ) :
    IsSemiclassicalTrajectory (fun x ↦ α * (x + c)) (fun _ ↦ α)
      (fun t ↦ (n₀ + c) * Real.exp (2 * α * t) - c) (fun _ ↦ -Real.pi / 2) :=
  (isSemiclassicalTrajectory_iff _ _ _ _).mpr fun t ↦
    ⟨((((exp_mul_hasDerivAt (2 * α) t).const_mul (n₀ + c)).sub_const c).congr_deriv (by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring)),
     ((hasDerivAt_const t (-Real.pi / 2)).congr_deriv (by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]; ring))⟩

/-- Late-time asymptotic `n(t) ~ (n₀ + c) * exp(2 * α * t)` on the shifted growing manifold. -/
theorem constShift_growing_asymptotic {α c n₀ : ℝ} (hα : 0 < α) (hnc : 0 < n₀ + c) :
    Tendsto
      (fun t ↦ ((n₀ + c) * Real.exp (2 * α * t) - c) / ((n₀ + c) * Real.exp (2 * α * t)))
      atTop (𝓝 1) := by
  have hcongr : (fun t ↦ ((n₀ + c) * Real.exp (2 * α * t) - c) /
        ((n₀ + c) * Real.exp (2 * α * t))) =
      (fun t ↦ 1 - (c / (n₀ + c)) * Real.exp (-2 * α * t)) := by
    ext t; have := (Real.exp_pos (2 * α * t)).ne'; have := hnc.ne'
    rw [show (-2 * α * t : ℝ) = -(2 * α * t) by ring, Real.exp_neg, sub_div,
      div_self (mul_ne_zero ‹_› ‹_›), div_mul_eq_div_div, div_eq_mul_inv]
  rw [hcongr]
  simpa using tendsto_const_nhds.sub
    ((tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * α)).const_mul (c / (n₀ + c)))

/-- Exact general 2D trajectory for `b(n) = α * (n + c)` with `p₀ ∈ (-π / 2, π / 2)`. -/
theorem constShift_general_trajectory (α c n₀ : ℝ) {p₀ : ℝ}
    (hlo : -(Real.pi / 2) < p₀) (hhi : p₀ < Real.pi / 2) :
    IsSemiclassicalTrajectory (fun x ↦ α * (x + c)) (fun _ ↦ α)
      (fun t ↦ linearRadialSol α (n₀ + c) p₀ t - c) (linearAngularSol α p₀) :=
  (isSemiclassicalTrajectory_iff _ _ _ _).mpr fun t ↦
    let ⟨hn, hp⟩ :=
      (isSemiclassicalTrajectory_iff _ _ _ _).mp
        (linear_general_trajectory α (n₀ + c) hlo hhi) t
    ⟨(hn.sub_const c).congr_deriv (by ring), hp⟩

/-- Special case `n₀ = 0, p₀ = 0, c = k` recovering `k * (cosh(2αt) - 1) = 2 * k * sinh(αt)^2`. -/
theorem constShift_su11_origin_identity (α k t : ℝ) :
    k * (Real.cosh (2 * α * t) - 1) = 2 * k * Real.sinh (α * t) ^ 2 := by
  have h2 : Real.cosh (2 * (α * t)) = Real.cosh (α * t) ^ 2 + Real.sinh (α * t) ^ 2 := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq,
      show Real.exp (2 * (α * t)) = Real.exp (α * t) ^ 2 by rw [← Real.exp_nat_mul]; congr 1,
      show Real.exp (-(2 * (α * t))) = Real.exp (-(α * t)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; ring]
    ring
  rw [show 2 * α * t = 2 * (α * t) by ring, h2]
  have hid := Real.cosh_sq_sub_sinh_sq (α * t)
  calc k * (Real.cosh (α * t) ^ 2 + Real.sinh (α * t) ^ 2 - 1)
      = k * ((Real.cosh (α * t) ^ 2 - Real.sinh (α * t) ^ 2 - 1) + 2 * Real.sinh (α * t) ^ 2) :=
        by ring
    _ = 2 * k * Real.sinh (α * t) ^ 2 := by rw [hid]; ring

/-- Late-time asymptotic for the general 2D trajectory under `b(n) = α * (n + c)`. -/
theorem constShift_general_asymptotic {α c n₀ p₀ : ℝ} (hα : 0 < α) (hnc : 0 < n₀ + c)
    (hlo : -(Real.pi / 2) < p₀) (hhi : p₀ < Real.pi / 2) :
    Tendsto
      (fun t ↦ (linearRadialSol α (n₀ + c) p₀ t - c) /
        (((n₀ + c) * (1 - Real.sin p₀) / 2) * Real.exp (2 * α * t)))
      atTop (𝓝 1) := by
  have hrem := (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * α)).const_mul
    (c / ((n₀ + c) * (1 - Real.sin p₀) / 2))
  have hsub : (fun t ↦ (linearRadialSol α (n₀ + c) p₀ t - c) /
        (((n₀ + c) * (1 - Real.sin p₀) / 2) * Real.exp (2 * α * t))) =
      (fun t ↦ linearRadialSol α (n₀ + c) p₀ t /
        (((n₀ + c) * (1 - Real.sin p₀) / 2) * Real.exp (2 * α * t)) -
        (c / ((n₀ + c) * (1 - Real.sin p₀) / 2)) * Real.exp (-2 * α * t)) := by
    ext t
    rw [show (-2 * α * t : ℝ) = -(2 * α * t) by ring, Real.exp_neg, sub_div]
    congr 1; rw [← div_div, div_eq_mul_inv]
  rw [hsub]
  simpa using (linearRadialSol_asymptotic hα hnc hlo hhi).sub hrem

/-- Exact `O(1 / n)` bound for `su(1,1)` Lanczos coefficients around `n + k + 1 / 2`. -/
theorem su11_lanczos_half_shift_bound {k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    |Real.sqrt ((n + 1) * (n + 2 * k)) - (n + k + 1 / 2)| ≤ (k - 1 / 2) ^ 2 / (2 * n) := by
  set A := Real.sqrt ((n + 1) * (n + 2 * k)); set M := n + k + 1 / 2
  have hA_le : A ≤ M := Real.sqrt_le_iff.mpr ⟨by positivity, by
    linarith [sq_nonneg (k - 1 / 2), show M ^ 2 - (n + 1) * (n + 2 * k) = (k - 1 / 2) ^ 2 by
      dsimp [M]; ring]⟩
  have hn_lt_A : n < A := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hsum_gt : 2 * n < M + A := by dsimp [M]; linarith
  have hMA : M - A = (k - 1 / 2) ^ 2 / (M + A) := (eq_div_iff (by linarith)).mpr (by
    rw [show (M - A) * (M + A) = M ^ 2 - A ^ 2 by ring, Real.sq_sqrt (by positivity)]
    dsimp [M]; ring)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hA_le), hMA]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsum_gt.le

/-- Asymptotic bound for `su(1,1)` Lanczos coefficients `sqrt((n + 1) * (n + 2k))`. -/
theorem su11_lanczos_asymptotic {k n : ℝ} (hk : 0 < k) (hn : 1 ≤ n) :
    |Real.sqrt ((n + 1) * (n + 2 * k)) - (n + k)| ≤ 1 / 2 + (k - 1 / 2) ^ 2 / (2 * n) := by
  have h1 := su11_lanczos_half_shift_bound hk (by linarith)
  have htri := abs_add_le (Real.sqrt ((n + 1) * (n + 2 * k)) - (n + k + 1 / 2)) (1 / 2)
  rw [show (Real.sqrt ((n + 1) * (n + 2 * k)) - (n + k + 1 / 2)) + 1 / 2 =
    Real.sqrt ((n + 1) * (n + 2 * k)) - (n + k) by ring] at htri
  linarith [show |(1 / 2 : ℝ)| = 1 / 2 from abs_of_pos (by norm_num)]

/-- Convergence of `exp(-2 * α * t) * n(t)` for Class 1 with `O(1 / n)` corrections
`n' = 2 * (α * (n + c) + r(n))` (`|r x| ≤ C / x`), with explicit lower bound
`n 0 + c - C / α ≤ y_inf`. -/
theorem invLinearShift_tendsto {α c C : ℝ} (hα : 0 < α) {n r : ℝ → ℝ}
    (hn1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ n t) (hr : ∀ x : ℝ, 1 ≤ x → |r x| ≤ C / x)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt n (2 * (α * (n t + c) + r (n t))) t) :
    ∃ y_inf : ℝ, n 0 + c - C / α ≤ y_inf ∧
      Tendsto (fun t ↦ Real.exp (-2 * α * t) * n t) atTop (𝓝 y_inf) := by
  have hC : 0 ≤ C := by
    have h1 := hr 1 le_rfl
    rw [div_one] at h1
    exact (abs_nonneg _).trans h1
  let y : ℝ → ℝ := fun s ↦ Real.exp (-2 * α * s) * (n s + c)
  let F : ℝ → ℝ := fun s ↦ -(C / α) * Real.exp (-2 * α * s)
  have hy_deriv : ∀ s, 0 ≤ s → HasDerivAt y (2 * Real.exp (-2 * α * s) * r (n s)) s :=
    fun s hs ↦ ((exp_mul_hasDerivAt (-2 * α) s).fun_mul
      ((hode s hs).add_const c)).congr_deriv (by ring)
  have hF_deriv : ∀ s, HasDerivAt F (2 * C * Real.exp (-2 * α * s)) s := fun s ↦ by
    refine ((exp_mul_hasDerivAt (-2 * α) s).const_mul (-(C / α))).congr_deriv ?_
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp
  have hy_bound : ∀ s, 0 ≤ s →
      |2 * Real.exp (-2 * α * s) * r (n s)| ≤ 2 * C * Real.exp (-2 * α * s) := fun s hs ↦ by
    have hr_le : |r (n s)| ≤ C :=
      (hr (n s) (hn1 s hs)).trans (div_le_self hC (hn1 s hs))
    rw [abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (-2 * α * s) * |r (n s)|
        ≤ 2 * Real.exp (-2 * α * s) * C :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = 2 * C * Real.exp (-2 * α * s) := by ring
  have hyF_mono := monotoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ y s + F s)
    (fun s hs ↦ (hy_deriv s hs).fun_add (hF_deriv s))
    (fun s hs ↦ by linarith [neg_le_abs (2 * Real.exp (-2 * α * s) * r (n s)), hy_bound s hs])
  have hyF_anti := antitoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ y s - F s)
    (fun s hs ↦ (hy_deriv s hs).fun_sub (hF_deriv s))
    (fun s hs ↦ by linarith [le_abs_self (2 * Real.exp (-2 * α * s) * r (n s)), hy_bound s hs])
  have hbdd : BddAbove ((fun s ↦ y s + F s) '' Set.Ici 0) := by
    refine ⟨y 0 - F 0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hFs : F s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hC hα.le)) (Real.exp_pos _).le
    linarith [show y s - F s ≤ y 0 - F 0 from hyF_anti Set.self_mem_Ici hs hs]
  obtain ⟨y_inf, hy_lim⟩ := monotoneOn_tendsto_of_bddAbove hyF_mono hbdd
  have hy_low : n 0 + c - C / α ≤ y_inf := by
    have h0 : n 0 + c - C / α = y 0 + F 0 := by simp [y, F]; ring
    rw [h0]
    exact ge_of_tendsto hy_lim (eventually_ge_atTop 0 |>.mono fun t ht ↦
      hyF_mono Set.self_mem_Ici ht ht)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * α)).const_mul (-(C / α))
  have hc_lim : Tendsto (fun t ↦ c * Real.exp (-2 * α * t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * α)).const_mul c
  have hn_lim : Tendsto (fun t ↦ ((y t + F t) - F t) - c * Real.exp (-2 * α * t))
      atTop (𝓝 y_inf) := by
    simpa using (hy_lim.sub hF_lim).sub hc_lim
  exact ⟨y_inf, hy_low, hn_lim.congr fun t ↦ by dsimp [y]; ring⟩

/-- Late-time exponential growth `n(t) ~ y_∞ * exp(2 * α * t)` (`y_∞ > 0`) for Class 1 with
`O(1 / n)` corrections `n' = 2 * (α * (n + c) + r(n))` (`|r x| ≤ C / x`), under the initial
dominance condition `C < α * (n 0 + c)`. -/
theorem invLinearShift_asymptotic_exp {α c C : ℝ} (hα : 0 < α) {n r : ℝ → ℝ}
    (hn1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ n t) (hr : ∀ x : ℝ, 1 ≤ x → |r x| ≤ C / x)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt n (2 * (α * (n t + c) + r (n t))) t)
    (hinit : C < α * (n 0 + c)) :
    ∃ y_inf : ℝ, 0 < y_inf ∧
      Tendsto (fun t ↦ Real.exp (-2 * α * t) * n t) atTop (𝓝 y_inf) ∧
      Tendsto (fun t ↦ n t / (y_inf * Real.exp (2 * α * t))) atTop (𝓝 1) := by
  obtain ⟨y_inf, hlow, hy_lim⟩ := invLinearShift_tendsto hα hn1 hr hode
  have hy_pos : 0 < y_inf := lt_of_lt_of_le (by rw [sub_pos, div_lt_iff₀ hα]; linarith) hlow
  refine ⟨y_inf, hy_pos, hy_lim, ?_⟩
  rw [show (fun t ↦ n t / (y_inf * Real.exp (2 * α * t))) =
      (fun t ↦ (Real.exp (-2 * α * t) * n t) / y_inf) by
    ext t; rw [show (-2 * α * t : ℝ) = -(2 * α * t) by ring, Real.exp_neg]; ring]
  simpa [hy_pos.ne'] using hy_lim.div_const y_inf

/-! ### Class 2: Irrelevant Logarithmic Drift `b(n) = α * n + β * Real.log n` -/

/-- Derivative `b'(x) = α + β / x` of `b(x) = α * x + β * Real.log x` for `x > 0`. -/
theorem logDrift_hasDerivAt {α β x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s ↦ α * s + β * Real.log s) (α + β / x) x :=
  (((hasDerivAt_id x).const_mul α).fun_add ((Real.hasDerivAt_log hx.ne').const_mul β)).congr_deriv
    (by ring)

/-- Slope convergence `α + β / x → α` as `x → ∞`. -/
theorem logDrift_deriv_tendsto (α β : ℝ) : Tendsto (fun x ↦ α + β / x) atTop (𝓝 α) := by
  simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_add α

/-- Exact ODE substitution equivalence under `n(t) = exp(2 * α * t) * y(t)`. -/
theorem logDrift_ode_equiv {α β : ℝ} {y : ℝ → ℝ} (hy : ∀ t : ℝ, 0 < y t) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (2 * α * s) * y s)
        (2 * α * (Real.exp (2 * α * t) * y t) +
          2 * β * Real.log (Real.exp (2 * α * t) * y t)) t ↔
      HasDerivAt y (2 * β * Real.exp (-2 * α * t) * (2 * α * t + Real.log (y t))) t := by
  have hlog : Real.log (Real.exp (2 * α * t) * y t) = 2 * α * t + Real.log (y t) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (hy t).ne', Real.log_exp]
  have hexp1 : Real.exp (-2 * α * t) * Real.exp (2 * α * t) = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · intro hn
    refine (((exp_mul_hasDerivAt (-2 * α) t).fun_mul hn).congr_of_eventuallyEq (f₁ := y)
      (Filter.Eventually.of_forall fun s ↦ by simp [← mul_assoc, ← Real.exp_add])).congr_deriv ?_
    rw [hlog]; ring
  · intro hy_deriv
    refine ((exp_mul_hasDerivAt (2 * α) t).fun_mul hy_deriv).congr_deriv ?_
    rw [hlog]
    calc Real.exp (2 * α * t) * (2 * α) * y t +
        Real.exp (2 * α * t) * (2 * β * Real.exp (-2 * α * t) * (2 * α * t + Real.log (y t)))
      _ = 2 * α * (Real.exp (2 * α * t) * y t) +
          2 * β * (Real.exp (-2 * α * t) * Real.exp (2 * α * t)) *
            (2 * α * t + Real.log (y t)) := by ring
      _ = 2 * α * (Real.exp (2 * α * t) * y t) + 2 * β * (2 * α * t + Real.log (y t)) := by
          rw [hexp1, mul_one]

/-- First-order iterative integral `y₁(t)` for the logarithmic drift equation. -/
@[nolint defsWithUnderscore]
def logDriftFirstIterate (α β n₀ t : ℝ) : ℝ :=
  n₀ + (β / α) *
    ((1 + Real.log n₀) * (1 - Real.exp (-2 * α * t)) - 2 * α * t * Real.exp (-2 * α * t))

@[simp]
theorem logDriftFirstIterate_apply (α β n₀ t : ℝ) :
    logDriftFirstIterate α β n₀ t = n₀ + (β / α) *
      ((1 + Real.log n₀) * (1 - Real.exp (-2 * α * t)) - 2 * α * t * Real.exp (-2 * α * t)) := by
  rw [logDriftFirstIterate]

theorem logDriftFirstIterate_def :
    logDriftFirstIterate = fun α β n₀ t ↦ n₀ + (β / α) *
      ((1 + Real.log n₀) * (1 - Real.exp (-2 * α * t)) - 2 * α * t * Real.exp (-2 * α * t)) := by
  rfl

theorem logDriftFirstIterate_zero (α β n₀ : ℝ) :
    logDriftFirstIterate α β n₀ 0 = n₀ := by simp [logDriftFirstIterate_apply]

/-- Derivative of `logDriftFirstIterate` matches `2 * β * exp(-2αt) * (2αt + log n₀)`. -/
theorem logDrift_first_iterate_deriv {α β n₀ : ℝ} (hα : α ≠ 0) (t : ℝ) :
    HasDerivAt (logDriftFirstIterate α β n₀)
      (2 * β * Real.exp (-2 * α * t) * (2 * α * t + Real.log n₀)) t := by
  have hexp := exp_mul_hasDerivAt (-2 * α) t
  have h1 := ((hasDerivAt_const t 1).fun_sub hexp).const_mul (1 + Real.log n₀)
  have h2 := ((hasDerivAt_id t).const_mul (2 * α)).fun_mul hexp
  refine (((h1.fun_sub h2).const_mul (β / α)).const_add n₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [logDriftFirstIterate_apply]) |>.congr_deriv ?_
  simp only [id_eq]; field_simp; ring

/-- Expanded form `exp(2αt) * y₁(t) = (n₀ + (β / α)(1 + log n₀)) * exp(2αt) - ... - 2βt`. -/
theorem logDrift_first_iterate_expand {α β n₀ : ℝ} (hα : α ≠ 0) (t : ℝ) :
    Real.exp (2 * α * t) * logDriftFirstIterate α β n₀ t =
      (n₀ + (β / α) * (1 + Real.log n₀)) * Real.exp (2 * α * t) -
        (β / α) * (1 + Real.log n₀) - 2 * β * t := by
  rw [logDriftFirstIterate_apply]
  have h1 : Real.exp (2 * α * t) * Real.exp (-2 * α * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (2 * α * t) * (n₀ + (β / α) *
        ((1 + Real.log n₀) * (1 - Real.exp (-2 * α * t)) - 2 * α * t * Real.exp (-2 * α * t)))
      = n₀ * Real.exp (2 * α * t) + (β / α) * ((1 + Real.log n₀) * (Real.exp (2 * α * t) -
          Real.exp (2 * α * t) * Real.exp (-2 * α * t)) -
          2 * α * t * (Real.exp (2 * α * t) * Real.exp (-2 * α * t))) := by ring
    _ = (n₀ + (β / α) * (1 + Real.log n₀)) * Real.exp (2 * α * t) -
          (β / α) * (1 + Real.log n₀) - 2 * β * t := by
        rw [h1]; field_simp; ring

private theorem logDrift_y_converges {α β : ℝ} (hα : 0 < α) {n : ℝ → ℝ}
    (hn1 : ∀ t, 0 ≤ t → 1 ≤ n t)
    (hode : ∀ t, 0 ≤ t → HasDerivAt n (2 * α * n t + 2 * β * Real.log (n t)) t) :
    ∃ y_inf : ℝ, Tendsto (fun t ↦ Real.exp (-2 * α * t) * n t) atTop (𝓝 y_inf) := by
  set C := 2 * (α + |β|)
  have hn_upper : ∀ t, 0 ≤ t → n t ≤ n 0 * Real.exp (C * t) := fun t ht ↦ by
    have hw := antitoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ Real.exp (-C * s) * n s)
      (f' := fun s ↦ Real.exp (-C * s) * (2 * β * Real.log (n s) - 2 * |β| * n s))
      (fun s hs ↦ ((exp_mul_hasDerivAt (-C) s).fun_mul (hode s hs)).congr_deriv
        (by dsimp [C]; ring))
      (fun s hs ↦ by
        have hns_pos : 0 < n s := lt_of_lt_of_le zero_lt_one (hn1 s hs)
        have hlog := (Real.log_le_sub_one_of_pos hns_pos).trans (sub_le_self _ zero_le_one)
        have h1 : 2 * β * Real.log (n s) ≤ 2 * |β| * n s := by
          calc 2 * β * Real.log (n s) ≤ |2 * β * Real.log (n s)| := le_abs_self _
            _ = 2 * |β| * Real.log (n s) := by
              rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (Real.log_nonneg (hn1 s hs))]
            _ ≤ 2 * |β| * n s := mul_le_mul_of_nonneg_left hlog (by positivity)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h1))
    have hwt : Real.exp (-C * t) * n t ≤ n 0 := by simpa using hw Set.self_mem_Ici ht ht
    calc n t = Real.exp (C * t) * (Real.exp (-C * t) * n t) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ n 0 * Real.exp (C * t) := by nlinarith [Real.exp_pos (C * t)]
  set M := 2 * |β| * Real.log (n 0); set K := 2 * |β| * C
  have hM : 0 ≤ M := mul_nonneg (by positivity) (Real.log_nonneg (hn1 0 le_rfl))
  have hK : 0 ≤ K := by positivity
  let y : ℝ → ℝ := fun s ↦ Real.exp (-2 * α * s) * n s
  let F : ℝ → ℝ :=
    fun s ↦ -(M / (2 * α) + K / (4 * α ^ 2) + K / (2 * α) * s) * Real.exp (-2 * α * s)
  have hF_deriv : ∀ s, HasDerivAt F ((M + K * s) * Real.exp (-2 * α * s)) s := fun s ↦ by
    have hlin := (((hasDerivAt_id s).const_mul (K / (2 * α))).const_add
      (M / (2 * α) + K / (4 * α ^ 2))).fun_neg
    refine (hlin.fun_mul (exp_mul_hasDerivAt (-2 * α) s)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [F]) |>.congr_deriv ?_
    simp only [id_eq]; field_simp; ring
  have hy_deriv : ∀ s, 0 ≤ s → HasDerivAt y (2 * β * Real.exp (-2 * α * s) * Real.log (n s)) s :=
    fun s hs ↦ ((exp_mul_hasDerivAt (-2 * α) s).fun_mul (hode s hs)).congr_deriv (by ring)
  have hy_bound : ∀ s, 0 ≤ s →
      |2 * β * Real.exp (-2 * α * s) * Real.log (n s)| ≤ (M + K * s) * Real.exp (-2 * α * s) :=
    fun s hs ↦ by
    have hns_pos : 0 < n s := lt_of_lt_of_le zero_lt_one (hn1 s hs)
    have hn0_pos : 0 < n 0 := lt_of_lt_of_le zero_lt_one (hn1 0 le_rfl)
    have hlog_le : Real.log (n s) ≤ Real.log (n 0) + C * s := by
      have h1 := Real.log_le_log hns_pos (hn_upper s hs)
      rwa [Real.log_mul hn0_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    rw [show |2 * β * Real.exp (-2 * α * s) * Real.log (n s)| =
        2 * |β| * Real.log (n s) * Real.exp (-2 * α * s) by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Real.log_nonneg (hn1 s hs))]; ring]
    exact mul_le_mul_of_nonneg_right (by
      dsimp [M, K]; nlinarith [mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * |β|)])
      (Real.exp_pos _).le
  have hyF_mono := monotoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ y s + F s)
    (fun s hs ↦ (hy_deriv s hs).fun_add (hF_deriv s))
    (fun s hs ↦ by
      linarith [neg_le_abs (2 * β * Real.exp (-2 * α * s) * Real.log (n s)), hy_bound s hs])
  have hyF_anti := antitoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ y s - F s)
    (fun s hs ↦ (hy_deriv s hs).fun_sub (hF_deriv s))
    (fun s hs ↦ by
      linarith [le_abs_self (2 * β * Real.exp (-2 * α * s) * Real.log (n s)), hy_bound s hs])
  have hbdd : BddAbove ((fun s ↦ y s + F s) '' Set.Ici 0) := by
    refine ⟨y 0 - F 0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 ≤ s := hs
    have hFs : F s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (Real.exp_pos _).le
    linarith [show y s - F s ≤ y 0 - F 0 from hyF_anti Set.self_mem_Ici hs hs]
  obtain ⟨L, hL⟩ := monotoneOn_tendsto_of_bddAbove hyF_mono hbdd
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hsexp0 : Tendsto (fun s ↦ s * Real.exp (-2 * α * s)) atTop (𝓝 0) := by
      have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * α))).const_mul (1 / (2 * α))
      have h2' : Tendsto (fun s ↦ (1 / (2 * α)) * ((2 * α * s) ^ 1 * Real.exp (-(2 * α * s))))
          atTop (𝓝 0) := by simpa using h2
      refine h2'.congr fun s ↦ ?_
      have : (2 * α : ℝ) ≠ 0 := by positivity
      rw [pow_one, show -2 * α * s = -(2 * α * s) by ring]; field_simp
    have h1 := (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * α)).const_mul
      (-(M / (2 * α) + K / (4 * α ^ 2)))
    have h2 := hsexp0.const_mul (K / (2 * α))
    have hsub := h1.sub h2
    rw [mul_zero, mul_zero, sub_zero] at hsub
    exact hsub.congr fun s ↦ by
      dsimp [F]; rw [show -(2 * α) * s = -2 * α * s by ring]; ring
  have hlim : Tendsto (fun s ↦ (y s + F s) - F s) atTop (𝓝 L) := by simpa using hL.sub hF_lim
  exact ⟨L, hlim.congr fun s ↦ by dsimp [y]; ring⟩

/-- Late-time exponential growth `n(t) ~ y_∞ * exp(2 * α * t)` with `y_∞ > 0` when
`exp(-2 * α * t) * n(t)` has a positive lower bound on `[0, ∞)`. -/
theorem logDrift_asymptotic_exp_of_lowerBound {α β : ℝ} (hα : 0 < α) {n : ℝ → ℝ}
    (hn1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ n t)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt n (2 * α * n t + 2 * β * Real.log (n t)) t)
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hlow : ∀ t : ℝ, 0 ≤ t → y₀ ≤ Real.exp (-2 * α * t) * n t) :
    ∃ y_inf : ℝ, 0 < y_inf ∧
      Tendsto (fun t ↦ Real.exp (-2 * α * t) * n t) atTop (𝓝 y_inf) ∧
      Tendsto (fun t ↦ n t / (y_inf * Real.exp (2 * α * t))) atTop (𝓝 1) := by
  obtain ⟨y_inf, hy_lim⟩ := logDrift_y_converges hα hn1 hode
  have hy_pos : 0 < y_inf := lt_of_lt_of_le hy₀
    (ge_of_tendsto hy_lim (eventually_ge_atTop 0 |>.mono fun t ht ↦ hlow t ht))
  refine ⟨y_inf, hy_pos, hy_lim, ?_⟩
  rw [show (fun t ↦ n t / (y_inf * Real.exp (2 * α * t))) =
      (fun t ↦ (Real.exp (-2 * α * t) * n t) / y_inf) by
    ext t; rw [show (-2 * α * t : ℝ) = -(2 * α * t) by ring, Real.exp_neg]; ring]
  simpa [hy_pos.ne'] using hy_lim.div_const y_inf

private theorem logDrift_ge_init {α β : ℝ} (hα : 0 < α) {n : ℝ → ℝ}
    (hode : ∀ t, 0 ≤ t → HasDerivAt n (2 * α * n t + 2 * β * Real.log (n t)) t)
    (hn0 : 1 < n 0) (hinit1 : 0 < α * n 0 + β * Real.log (n 0))
    (hinit2 : 0 < α + β / n 0) (t : ℝ) (ht : 0 ≤ t) : n 0 ≤ n t := by
  by_contra! hlt
  let S : Set ℝ := {s ∈ Set.Icc 0 t | ∀ u ∈ Set.Icc 0 s, n 0 ≤ n u}
  have hS0 : 0 ∈ S := ⟨⟨le_rfl, ht⟩, fun u hu ↦ by rw [le_antisymm hu.2 hu.1]⟩
  have hSbdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
  set T := sSup S
  have hT0 : 0 ≤ T := le_csSup hSbdd hS0
  have hTt : T ≤ t := csSup_le ⟨0, hS0⟩ fun s hs ↦ hs.1.2
  have hle_on_T : ∀ u ∈ Set.Icc 0 T, n 0 ≤ n u := fun u ⟨hu0, huT⟩ ↦ by
    rcases eq_or_lt_of_le huT with rfl | hu_lt
    · rcases eq_or_lt_of_le hT0 with h0 | hT_pos
      · rw [← h0]
      · have hcont : Tendsto n (𝓝[<] T) (𝓝 (n T)) :=
          (hode T hT0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hcont ?_
        filter_upwards [Ioo_mem_nhdsLT hT_pos] with x ⟨hx0, hxT⟩
        obtain ⟨s, hsS, hxs⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hxT
        exact hsS.2 x ⟨hx0.le, hxs.le⟩
    · obtain ⟨s, hsS, hxs⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hu_lt
      exact hsS.2 u ⟨hu0, hxs.le⟩
  have hnT_ge : n 0 ≤ n T := hle_on_T T ⟨hT0, le_rfl⟩
  have hT_lt_t : T < t := lt_of_le_of_ne hTt fun hEq ↦ by rw [hEq] at hnT_ge; linarith
  have hdrift_pos : 0 < 2 * (α * n T + β * Real.log (n T)) := by
    rcases le_total 0 β with hβ | hβ
    · have h1 : Real.log (n 0) ≤ Real.log (n T) := Real.log_le_log (by linarith) hnT_ge
      have h2 : 0 ≤ Real.log (n 0) := Real.log_nonneg hn0.le
      nlinarith
    · have hmono := monotoneOn_Ici_of_deriv (a := n 0) (f := fun x ↦ α * x + β * Real.log x)
        (f' := fun x ↦ α + β / x) (fun x hx ↦ logDrift_hasDerivAt (by linarith))
        (fun x hx ↦ by
          have hinv := (inv_le_inv₀ (by linarith : 0 < x) (by linarith : 0 < n 0)).mpr hx
          rw [div_eq_mul_inv] at hinit2 ⊢; nlinarith [mul_le_mul_of_nonpos_left hinv hβ])
      linarith [hmono Set.self_mem_Ici hnT_ge hnT_ge]
  have hdT : HasDerivAt n (2 * (α * n T + β * Real.log (n T))) T :=
    (hode T hT0).congr_deriv (by ring)
  obtain ⟨U, hTU, hIoo⟩ := (nhdsGT_basis T).mem_iff.mp
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hdT).2 (Ioi_mem_nhds hdrift_pos))
  set T' := min t ((T + U) / 2)
  have hT'_S : T' ∈ S := by
    refine ⟨⟨le_min ht (by linarith), min_le_left _ _⟩, fun u ⟨hu0, huT'⟩ ↦ ?_⟩
    rcases le_total u T with huT | hTu
    · exact hle_on_T u ⟨hu0, huT⟩
    · rcases eq_or_lt_of_le hTu with rfl | hT_lt_u
      · exact hnT_ge
      · have hq : 0 < slope n T u :=
          hIoo ⟨hT_lt_u, lt_of_le_of_lt (huT'.trans (min_le_right _ _)) (by linarith)⟩
        rw [slope_def_field] at hq
        linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hT_lt_u)).mp hq]
  exact not_lt_of_ge (le_csSup hSbdd hT'_S) (lt_min hT_lt_t (by linarith))

/-- Rigorous late-time exponential growth `n(t) ~ y_∞ * exp(2 * α * t)` (`y_∞ > 0`) for
the logarithmic drift equation `n' = 2 * α * n + 2 * β * log n`. -/
theorem logDrift_asymptotic_exp {α β : ℝ} (hα : 0 < α) {n : ℝ → ℝ}
    (hn1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ n t)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt n (2 * α * n t + 2 * β * Real.log (n t)) t)
    (hn0 : 1 < n 0) (hinit1 : 0 < α * n 0 + β * Real.log (n 0))
    (hinit2 : 0 < α + β / n 0) :
    ∃ y_inf : ℝ, 0 < y_inf ∧
      Tendsto (fun t ↦ Real.exp (-2 * α * t) * n t) atTop (𝓝 y_inf) ∧
      Tendsto (fun t ↦ n t / (y_inf * Real.exp (2 * α * t))) atTop (𝓝 1) := by
  have hn_ge : ∀ t, 0 ≤ t → n 0 ≤ n t := logDrift_ge_init hα hode hn0 hinit1 hinit2
  rcases le_total 0 β with hβ | hβ
  · refine logDrift_asymptotic_exp_of_lowerBound hα hn1 hode (by linarith : 0 < n 0) fun t ht ↦ ?_
    have hy_mono := monotoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ Real.exp (-2 * α * s) * n s)
      (f' := fun s ↦ 2 * β * Real.exp (-2 * α * s) * Real.log (n s))
      (fun s hs ↦ ((exp_mul_hasDerivAt (-2 * α) s).fun_mul (hode s hs)).congr_deriv (by ring))
      (fun s hs ↦ mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Real.log_nonneg (hn1 s hs)))
    simpa using hy_mono Set.self_mem_Ici ht ht
  · have hn0_pos : 0 < n 0 := by linarith
    set c := min (α + β / n 0) ((α * n 0 + β * Real.log (n 0)) / n 0)
    have hc_pos : 0 < c := lt_min hinit2 (div_pos hinit1 hn0_pos)
    have hdrift_ge : ∀ x, n 0 ≤ x → c * x ≤ α * x + β * Real.log x := fun x hx ↦ by
      have hh := monotoneOn_Ici_of_deriv (a := n 0) (f := fun s ↦ (α - c) * s + β * Real.log s)
        (f' := fun s ↦ (α - c) + β / s) (fun s hs ↦ logDrift_hasDerivAt (by linarith))
        (fun s hs ↦ by
          have hinv := (inv_le_inv₀ (by linarith) hn0_pos).mpr hs
          have hc_le : c ≤ α + β / n 0 := min_le_left _ _
          rw [div_eq_mul_inv] at hc_le ⊢; nlinarith [mul_le_mul_of_nonpos_left hinv hβ])
      have hh0 : 0 ≤ (α - c) * n 0 + β * Real.log (n 0) := by
        have hc2 : c * n 0 ≤ α * n 0 + β * Real.log (n 0) :=
          (le_div_iff₀ hn0_pos).mp (min_le_right _ _)
        linarith
      linarith [hh Set.self_mem_Ici hx hx]
    have hn_exp : ∀ t, 0 ≤ t → n 0 * Real.exp (2 * c * t) ≤ n t := fun t ht ↦ by
      have hz := monotoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ Real.exp (-2 * c * s) * n s)
        (f' := fun s ↦ 2 * Real.exp (-2 * c * s) * (α * n s + β * Real.log (n s) - c * n s))
        (fun s hs ↦ ((exp_mul_hasDerivAt (-2 * c) s).fun_mul (hode s hs)).congr_deriv (by ring))
        (fun s hs ↦ mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
          (sub_nonneg.mpr (hdrift_ge (n s) (hn_ge s hs))))
      have hzt : n 0 ≤ Real.exp (-2 * c * t) * n t := by simpa using hz Set.self_mem_Ici ht ht
      calc n 0 * Real.exp (2 * c * t) ≤ Real.exp (2 * c * t) * (Real.exp (-2 * c * t) * n t) :=
            by nlinarith [Real.exp_pos (2 * c * t)]
        _ = n t := by rw [← mul_assoc, ← Real.exp_add]; simp
    let y : ℝ → ℝ := fun s ↦ Real.exp (-2 * α * s) * n s
    have hy_pos : ∀ s, 0 ≤ s → 0 < y s :=
      fun s hs ↦ mul_pos (Real.exp_pos _) (lt_of_lt_of_le hn0_pos (hn_ge s hs))
    set K := 4 * (-β) / (c * √(n 0))
    have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hβ))
      (mul_nonneg hc_pos.le (Real.sqrt_nonneg _))
    have hg_mono := monotoneOn_Ici_of_deriv (a := 0)
      (f := fun s ↦ Real.log (y s) - K * Real.exp (-c * s))
      (f' := fun s ↦ 2 * β * (Real.log (n s) / n s) + 4 * (-β) / √(n 0) * Real.exp (-c * s))
      (fun s hs ↦ by
        have hdy : HasDerivAt y (2 * β * Real.exp (-2 * α * s) * Real.log (n s)) s :=
          ((exp_mul_hasDerivAt (-2 * α) s).fun_mul (hode s hs)).congr_deriv (by ring)
        refine ((hdy.log (hy_pos s hs).ne').fun_sub
          ((exp_mul_hasDerivAt (-c) s).const_mul K)).congr_deriv ?_
        have := (Real.exp_pos (-2 * α * s)).ne'; have := (by linarith [hn_ge s hs] : n s ≠ 0)
        have := hc_pos.ne'; dsimp [y, K]; field_simp; ring)
      (fun s hs ↦ by
        have hns : 0 < n s := by linarith [hn_ge s hs]
        have hsqrt : 0 < √(n s) := Real.sqrt_pos.mpr hns
        have hlog_sqrt : Real.log (n s) ≤ 2 * √(n s) := by
          have h1 := (Real.log_le_sub_one_of_pos hsqrt).trans (sub_le_self _ zero_le_one)
          have h2 : Real.log (n s) = 2 * Real.log (√(n s)) := by
            calc Real.log (n s) = Real.log (√(n s) * √(n s)) := by rw [Real.mul_self_sqrt hns.le]
              _ = 2 * Real.log (√(n s)) := by rw [Real.log_mul hsqrt.ne' hsqrt.ne']; ring
          linarith
        have hdiv_le : Real.log (n s) / n s ≤ 2 / √(n s) := (div_le_div_iff₀ hns hsqrt).mpr (by
          calc Real.log (n s) * √(n s) ≤ (2 * √(n s)) * √(n s) :=
                mul_le_mul_of_nonneg_right hlog_sqrt hsqrt.le
            _ = 2 * n s := by rw [mul_assoc, Real.mul_self_sqrt hns.le])
        have hsqrt_ge : √(n 0) * Real.exp (c * s) ≤ √(n s) := by
          simpa [Real.sqrt_mul hn0_pos.le,
            show Real.exp (2 * c * s) = Real.exp (c * s) ^ 2 by
              rw [← Real.exp_nat_mul]; congr 1; ring,
            Real.sqrt_sq (Real.exp_pos _).le] using Real.sqrt_le_sqrt (hn_exp s hs)
        have hlog_div : Real.log (n s) / n s ≤ (2 / √(n 0)) * Real.exp (-c * s) :=
          (hdiv_le.trans
            (div_le_div_of_nonneg_left zero_le_two (by positivity) hsqrt_ge)).trans_eq
            (by rw [show (-c * s : ℝ) = -(c * s) by ring, Real.exp_neg]; ring)
        have hmul := mul_le_mul_of_nonneg_left hlog_div (by linarith : 0 ≤ 2 * (-β))
        have hrew : 2 * (-β) * ((2 / √(n 0)) * Real.exp (-c * s)) =
            4 * (-β) / √(n 0) * Real.exp (-c * s) := by ring
        linarith)
    refine logDrift_asymptotic_exp_of_lowerBound hα hn1 hode
      (by positivity : 0 < n 0 * Real.exp (-K)) fun t ht ↦ ?_
    have hgt : Real.log (n 0) - K ≤ Real.log (y t) - K * Real.exp (-c * t) := by
      simpa [y] using hg_mono Set.self_mem_Ici ht ht
    have hlog_le : Real.log (n 0) + -K ≤ Real.log (y t) := by
      linarith [mul_nonneg hK (Real.exp_pos (-c * t)).le]
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_add, Real.exp_log hn0_pos, Real.exp_log (hy_pos t ht)] at hexp_le

end Papers.arxiv_2602_02106

end
end
