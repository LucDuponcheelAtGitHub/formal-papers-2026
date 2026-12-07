module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Wiratama, Kenneth Duru, Yunho Kim, "A
   space-time dual-pairing summation-by-parts framework for forward and adjoint wave equations",
   arXiv:2603.17014, https://arxiv.org/abs/2603.17014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.SquareRootGronwall
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Forward Wave IBVP and Energy Estimates

Continuous energy identities and stability bounds for the damped 1D second-order wave IBVP
(`arXiv:2603.17014v2`, Section 2.1).

## Main declarations

* $L^2([x_L, x_R])$: `contInner`, `contNormSq`, `contNorm`, `contInner_eq_l2Inner`,
  `contNorm_eq_l2Norm`, `abs_contInner_le_contNorm_mul`.
* Operators & IBVP: `dt`, `dx`, `dtt`, `dxx`, `dt_dx_eq_dx_dt`, `IsAdmissibleBC`, `IsContWaveEq`,
  `HasContBCs`, `HasContICs`, `contEnergy`, `contBTL`, `contBTR`, `contBT`.
* Forward estimates (Sec. 2.1): `cont_energy_deriv_eq`, `cont_energy_conservation`,
  `cont_energy_damped_bound_sharp`, `cont_energy_damped_bound`,
  `cont_sqrt_energy_bound_of_rate`, `cont_sqrt_energy_bound`.

## Source correspondence

* Section 2.1 (Eqs. (2)–(7), `template.tex:259-308`): `IsAdmissibleBC`, `IsContWaveEq`,
  `HasContBCs`, `HasContICs`, `contEnergy`, `contBTL`, `contBTR`, `contBT`.
* Theorem 1 (Eqs. (8)–(9), `template.tex:310-328`): `cont_energy_deriv_eq`,
  `cont_energy_conservation`.
* Corollary 1 (Eq. (11), `template.tex:331-338`):
  `cont_energy_damped_bound_sharp`, `cont_energy_damped_bound`.
* Theorem 2 (Eq. (12), `template.tex:341-348`): `cont_sqrt_energy_bound_of_rate`,
  `cont_sqrt_energy_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_17014

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Interval ContDiff

/-! ### Section 1: $L^2([x_L, x_R])$ inner product, norm, and Mathlib $L^2$ bridge -/

/-- Continuous $L^2([x_L, x_R])$ inner product `∫ x in x_L..x_R, f x * g x`. -/
@[expose, nolint defsWithUnderscore]
def contInner (xL xR : ℝ) (f g : ℝ → ℝ) : ℝ := ∫ x in xL..xR, f x * g x
/-- Squared $L^2([x_L, x_R])$ norm `‖f‖^2 = (f, f)_{[x_L, x_R]}`. -/
@[expose, nolint defsWithUnderscore]
def contNormSq (xL xR : ℝ) (f : ℝ → ℝ) : ℝ := contInner xL xR f f
/-- Continuous $L^2([x_L, x_R])$ norm `‖f‖ = √(‖f‖^2)`. -/
@[expose, nolint defsWithUnderscore]
def contNorm (xL xR : ℝ) (f : ℝ → ℝ) : ℝ := Real.sqrt (contNormSq xL xR f)
theorem contInner_def (xL xR : ℝ) (f g : ℝ → ℝ) :
    contInner xL xR f g = ∫ x in xL..xR, f x * g x := rfl
theorem contNormSq_def (xL xR : ℝ) (f : ℝ → ℝ) : contNormSq xL xR f = contInner xL xR f f := rfl
theorem contNorm_def (xL xR : ℝ) (f : ℝ → ℝ) : contNorm xL xR f = Real.sqrt (contNormSq xL xR f) :=
  rfl
/-- Symmetry of `contInner`. -/
theorem contInner_comm (xL xR : ℝ) (f g : ℝ → ℝ) : contInner xL xR f g = contInner xL xR g f := by
  simp only [contInner_def]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
@[simp, grind =] theorem contInner_zero_left (xL xR : ℝ) (g : ℝ → ℝ) : contInner xL xR 0 g = 0 := by
  simp [contInner_def]
@[simp, grind =] theorem contInner_zero_right (xL xR : ℝ) (f : ℝ → ℝ) :
    contInner xL xR f 0 = 0 := by simp [contInner_def]
theorem contInner_self (xL xR : ℝ) (f : ℝ → ℝ) : contInner xL xR f f = contNormSq xL xR f := rfl
@[simp, grind =] theorem contNormSq_zero (xL xR : ℝ) : contNormSq xL xR 0 = 0 := by
  simp [contNormSq_def]
@[simp, grind =] theorem contNorm_zero (xL xR : ℝ) : contNorm xL xR 0 = 0 := by simp [contNorm_def]
theorem contNorm_nonneg (xL xR : ℝ) (f : ℝ → ℝ) : 0 ≤ contNorm xL xR f := Real.sqrt_nonneg _
/-- Nonnegativity of `contNormSq` when `x_L ≤ x_R`. -/
theorem contNormSq_nonneg {xL xR : ℝ} (hx : xL ≤ xR) (f : ℝ → ℝ) : 0 ≤ contNormSq xL xR f :=
  intervalIntegral.integral_nonneg hx fun x _ ↦ mul_self_nonneg (f x)
@[simp, grind =] theorem contNorm_sq {xL xR : ℝ} (hx : xL ≤ xR) (f : ℝ → ℝ) :
    contNorm xL xR f ^ 2 = contNormSq xL xR f := Real.sq_sqrt (contNormSq_nonneg hx f)
/-- Equality between `contNormSq` and the set integral of `f^2` on `[x_L, x_R]`. -/
theorem contNormSq_eq_integral_Icc {xL xR : ℝ} (hx : xL ≤ xR) (f : ℝ → ℝ) :
    contNormSq xL xR f = ∫ x in Set.Icc xL xR, f x ^ 2 := by
  rw [contNormSq_def, contInner_def, intervalIntegral.integral_of_le hx,
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ (sq (f x)).symm
/-- Bridge identifying `contInner` with the Mathlib `Lp ℝ 2` inner product on `[x_L, x_R]`. -/
theorem contInner_eq_l2Inner {xL xR : ℝ} (hx : xL ≤ xR) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc xL xR)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc xL xR))) :
    contInner xL xR f g = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
  rw [contInner_def, intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc,
    MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx; simp [hfx, hgx, mul_comm]
/-- Bridge identifying `contNorm` with the Mathlib `Lp ℝ 2` norm on `[x_L, x_R]`. -/
theorem contNorm_eq_l2Norm {xL xR : ℝ} (hx : xL ≤ xR) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc xL xR))) : contNorm xL xR f = ‖hf.toLp f‖ := by
  rw [contNorm_def, contNormSq_def, contInner_eq_l2Inner hx hf hf,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
/-- Cauchy–Schwarz inequality for `contInner` and `contNorm`. -/
theorem abs_contInner_le_contNorm_mul {xL xR : ℝ} (hx : xL ≤ xR) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ f x * f x) volume xL xR)
    (hg : IntervalIntegrable (fun x ↦ g x * g x) volume xL xR)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume xL xR) :
    |contInner xL xR f g| ≤ contNorm xL xR f * contNorm xL xR g := by
  have hquad : ∀ t : ℝ, 0 ≤ contNormSq xL xR f + 2 * t * contInner xL xR f g +
      t ^ 2 * contNormSq xL xR g := fun t ↦ by
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hx
      fun x _ ↦ mul_self_nonneg (f x + t * g x)
    rw [intervalIntegral.integral_congr (fun x _ ↦ show (f x + t * g x) * (f x + t * g x) =
        f x * f x + 2 * t * (f x * g x) + t ^ 2 * (g x * g x) by ring),
      intervalIntegral.integral_add (hf.add (hfg.const_mul (2 * t))) (hg.const_mul (t ^ 2)),
      intervalIntegral.integral_add hf (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    simpa [contNormSq_def, contInner_def] using hnn
  have hsq : contInner xL xR f g ^ 2 ≤ contNormSq xL xR f * contNormSq xL xR g := by
    rcases eq_or_lt_of_le (contNormSq_nonneg hx g) with hg0 | hg_pos
    · have hc0 : contInner xL xR f g = 0 := by
        by_contra hc_ne; have ht := hquad (-(contNormSq xL xR f + 1) / (2 * contInner xL xR f g))
        rw [← hg0, mul_zero, add_zero] at ht
        linarith [show contNormSq xL xR f + 2 * (-(contNormSq xL xR f + 1) /
            (2 * contInner xL xR f g)) * contInner xL xR f g = -1 by
          field_simp [mul_ne_zero two_ne_zero hc_ne]; ring]
      rw [hc0, zero_pow two_ne_zero, ← hg0, mul_zero]
    · have hm := mul_le_mul_of_nonneg_left
        (hquad (-contInner xL xR f g / contNormSq xL xR g)) hg_pos.le
      linarith [show contNormSq xL xR g * (contNormSq xL xR f + 2 * (-contInner xL xR f g /
          contNormSq xL xR g) * contInner xL xR f g + (-contInner xL xR f g /
          contNormSq xL xR g) ^ 2 * contNormSq xL xR g) =
          contNormSq xL xR f * contNormSq xL xR g - contInner xL xR f g ^ 2 by
        field_simp [hg_pos.ne']; ring]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (contNormSq_nonneg hx f)] at hsqrt
  simpa [contNorm_def] using hsqrt
/-- Cauchy–Schwarz inequality for continuous functions on `[x_L, x_R]`. -/
theorem abs_contInner_le_contNorm_mul_of_continuousOn {xL xR : ℝ} (hx : xL ≤ xR) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc xL xR)) (hg : ContinuousOn g (Set.Icc xL xR)) :
    |contInner xL xR f g| ≤ contNorm xL xR f * contNorm xL xR g :=
  abs_contInner_le_contNorm_mul hx ((hf.mul hf).intervalIntegrable_of_Icc hx)
    ((hg.mul hg).intervalIntegrable_of_Icc hx) ((hf.mul hg).intervalIntegrable_of_Icc hx)

/-! ### Section 2: Partial derivatives, Clairaut symmetry, and IBVP predicates -/

/-- First partial time derivative `∂_t u(x, t)`. -/
@[expose, nolint defsWithUnderscore]
def dt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s ↦ u x s) t
/-- First partial spatial derivative `∂_x u(x, t)`. -/
@[expose, nolint defsWithUnderscore]
def dx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y ↦ u y t) x
/-- Second partial time derivative `∂_{tt} u(x, t)`. -/
@[expose, nolint defsWithUnderscore]
def dtt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s ↦ dt u x s) t
/-- Second partial spatial derivative `∂_{xx} u(x, t)`. -/
@[expose, nolint defsWithUnderscore]
def dxx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y ↦ dx u y t) x
theorem dt_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dt u x t = deriv (fun s ↦ u x s) t := rfl
theorem dx_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dx u x t = deriv (fun y ↦ u y t) x := rfl
theorem dtt_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dtt u x t = deriv (fun s ↦ dt u x s) t := rfl
theorem dxx_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dxx u x t = deriv (fun y ↦ dx u y t) x := rfl
@[simp, grind =] theorem dt_zero (x t : ℝ) : dt 0 x t = 0 := by simp [dt_def]
@[simp, grind =] theorem dx_zero (x t : ℝ) : dx 0 x t = 0 := by simp [dx_def]
@[simp, grind =] theorem dtt_zero (x t : ℝ) : dtt 0 x t = 0 := by simp [dtt_def]
@[simp, grind =] theorem dxx_zero (x t : ℝ) : dxx 0 x t = 0 := by simp [dxx_def]
/-- Pointwise `C^2` partial-derivative bundle for a space-time function `u(x, t)` at `(x, t)`,
recording first, second, and mixed partial derivatives together with their continuity. -/
structure CD2 (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop where
  ux : HasDerivAt (fun y ↦ u y t) (dx u x t) x
  ut : HasDerivAt (fun s ↦ u x s) (dt u x t) t
  dtt_ : HasDerivAt (fun s ↦ dt u x s) (dtt u x t) t
  dxx_ : HasDerivAt (fun y ↦ dx u y t) (dxx u x t) x
  dtx : HasDerivAt (fun y ↦ dt u y t)
    (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (1, 0) (0, 1)) x
  dxt : HasDerivAt (fun s ↦ dx u x s)
    (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (0, 1) (1, 0)) t
  cdt : ContinuousAt (Function.uncurry (dt u)) (x, t)
  cdx : ContinuousAt (Function.uncurry (dx u)) (x, t)
  cdtt : ContinuousAt (Function.uncurry (dtt u)) (x, t)
  cdxx : ContinuousAt (Function.uncurry (dxx u)) (x, t)
  cdtdx : ContinuousAt (Function.uncurry (dt (dx u))) (x, t)
theorem cd2 {u : ℝ → ℝ → ℝ} {x t : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    CD2 u x t := by
  have pl : ∀ y s : ℝ, HasDerivAt (fun z : ℝ ↦ (z, s)) ((1 : ℝ), (0 : ℝ)) y := fun y s ↦
    (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
  have pr : ∀ y s : ℝ, HasDerivAt (fun r : ℝ ↦ (y, r)) ((0 : ℝ), (1 : ℝ)) s := fun y s ↦
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  have dx_d : ∀ {y s}, DifferentiableAt ℝ (Function.uncurry u) (y, s) →
      HasDerivAt (fun z ↦ u z s) (fderiv ℝ (Function.uncurry u) (y, s) (1, 0)) y :=
    fun {y s} hd ↦ (HasFDerivAt.comp_hasDerivAt y hd.hasFDerivAt (pl y s) :
      HasDerivAt (Function.uncurry u ∘ fun z ↦ (z, s)) _ y)
  have dt_d : ∀ {y s}, DifferentiableAt ℝ (Function.uncurry u) (y, s) →
      HasDerivAt (fun r ↦ u y r) (fderiv ℝ (Function.uncurry u) (y, s) (0, 1)) s :=
    fun {y s} hd ↦ (HasFDerivAt.comp_hasDerivAt s hd.hasFDerivAt (pr y s) :
      HasDerivAt (Function.uncurry u ∘ fun r ↦ (y, r)) _ s)
  have ev_dx : ∀ {y s}, ContDiffAt ℝ 2 (Function.uncurry u) (y, s) →
      Function.uncurry (dx u) =ᶠ[𝓝 (y, s)]
        (fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) := fun hp ↦
    (hp.eventually (by decide)).mono fun _ q ↦ (dx_d (q.differentiableAt two_ne_zero)).deriv
  have ev_dt : ∀ {y s}, ContDiffAt ℝ 2 (Function.uncurry u) (y, s) →
      Function.uncurry (dt u) =ᶠ[𝓝 (y, s)]
        (fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1)) := fun hp ↦
    (hp.eventually (by decide)).mono fun _ q ↦ (dt_d (q.differentiableAt two_ne_zero)).deriv
  have dir_x : ∀ {y s}, ContDiffAt ℝ 2 (Function.uncurry u) (y, s) → ∀ w,
      HasDerivAt (fun z ↦ fderiv ℝ (Function.uncurry u) (z, s) w)
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, s) (1, 0) w) y := fun {y s} hp w ↦
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt y
      (((hp.fderiv_right (m := 1) (by decide)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt y (pl y s))
  have dir_t : ∀ {y s}, ContDiffAt ℝ 2 (Function.uncurry u) (y, s) → ∀ w,
      HasDerivAt (fun r ↦ fderiv ℝ (Function.uncurry u) (y, r) w)
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, s) (0, 1) w) s := fun {y s} hp w ↦
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt s
      (((hp.fderiv_right (m := 1) (by decide)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s (pr y s))
  have dxt_fn : ∀ {y s}, ContDiffAt ℝ 2 (Function.uncurry u) (y, s) → HasDerivAt (fun r ↦ dx u y r)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, s) (0, 1) (1, 0)) s := fun hp ↦
    (dir_t hp (1, 0)).congr_of_eventuallyEq
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (ev_dx hp))
  have dtx_fn : ∀ {y s}, ContDiffAt ℝ 2 (Function.uncurry u) (y, s) → HasDerivAt (fun z ↦ dt u z s)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, s) (1, 0) (0, 1)) y := fun hp ↦
    (dir_x hp (0, 1)).congr_of_eventuallyEq
      ((continuous_id.prodMk continuous_const).continuousAt.eventually (ev_dt hp))
  have dtt_fn : ∀ {y s}, ContDiffAt ℝ 2 (Function.uncurry u) (y, s) →
      HasDerivAt (fun r ↦ dt u y r) (dtt u y s) s := fun hp ↦ by
    let h2 := (dir_t hp (0, 1)).congr_of_eventuallyEq
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (ev_dt hp))
    exact h2.congr_deriv h2.deriv.symm
  have dxx_fn : ∀ {y s}, ContDiffAt ℝ 2 (Function.uncurry u) (y, s) →
      HasDerivAt (fun z ↦ dx u z s) (dxx u y s) y := fun hp ↦ by
    let h2 := (dir_x hp (1, 0)).congr_of_eventuallyEq
      ((continuous_id.prodMk continuous_const).continuousAt.eventually (ev_dx hp))
    exact h2.congr_deriv h2.deriv.symm
  have snd : ∀ v w, ContinuousAt
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) p v w) (x, t) := fun v w ↦
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) v).continuous).continuousAt.comp
        ((h.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) le_rfl).continuousAt
  have hd := h.differentiableAt two_ne_zero
  exact ⟨(dx_d hd).congr_deriv (dx_d hd).deriv.symm, (dt_d hd).congr_deriv (dt_d hd).deriv.symm,
    dtt_fn h, dxx_fn h, dtx_fn h, dxt_fn h,
    ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.continuousAt.comp
      (h.fderiv_right (m := 1) (by decide)).continuousAt).congr_of_eventuallyEq (ev_dt h),
    ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.continuousAt.comp
      (h.fderiv_right (m := 1) (by decide)).continuousAt).congr_of_eventuallyEq (ev_dx h),
    (snd (0, 1) (0, 1)).congr_of_eventuallyEq ((h.eventually (by decide)).mono fun _ hp ↦
      (dtt_fn hp).deriv.symm.trans ((dir_t hp (0, 1)).congr_of_eventuallyEq
        ((continuous_const.prodMk continuous_id).continuousAt.eventually (ev_dt hp))).deriv),
    (snd (1, 0) (1, 0)).congr_of_eventuallyEq ((h.eventually (by decide)).mono fun _ hp ↦
      (dxx_fn hp).deriv.symm.trans ((dir_x hp (1, 0)).congr_of_eventuallyEq
        ((continuous_id.prodMk continuous_const).continuousAt.eventually (ev_dx hp))).deriv),
    (snd (0, 1) (1, 0)).congr_of_eventuallyEq
      ((h.eventually (by decide)).mono fun _ hp ↦ (dxt_fn hp).deriv)⟩
/-- Clairaut symmetry of mixed second partial derivatives for $C^2$ functions on $\mathbb{R}^2$. -/
theorem dt_dx_eq_dx_dt {u : ℝ → ℝ → ℝ} {x t : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    dt (dx u) x t = dx (dt u) x t := by
  let d := cd2 h; rw [dt_def, d.dxt.deriv, dx_def, d.dtx.deriv]
  exact h.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
/-- Admissibility conditions on the linear boundary parameters `(α_L, β_L, α_R, β_R)`. -/
@[expose, nolint defsWithUnderscore]
def IsAdmissibleBC (αL βL αR βR : ℝ) : Prop :=
  αL ^ 2 + βL ^ 2 ≠ 0 ∧ αR ^ 2 + βR ^ 2 ≠ 0 ∧ αL * βL ≤ 0 ∧ 0 ≤ αR * βR
/-- Predicate stating that `u` satisfies the continuous damped wave PDE on `[x_L, x_R] × [0, T]`. -/
@[expose, nolint defsWithUnderscore]
def IsContWaveEq (xL xR T : ℝ) (c σ : ℝ → ℝ) (S u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T,
    dtt u x t + (σ x) ^ 2 * dt u x t = (c x) ^ 2 * dxx u x t + S x t
/-- Predicate stating that `u` satisfies the linear boundary conditions on `[0, T]`. -/
@[expose, nolint defsWithUnderscore]
def HasContBCs (xL xR T αL βL αR βR : ℝ) (bL bR : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T,
    αL * dx u xL t + βL * dt u xL t = bL t ∧ αR * dx u xR t + βR * dt u xR t = bR t
/-- Predicate stating that `u` satisfies the initial displacement and velocity conditions. -/
@[expose, nolint defsWithUnderscore]
def HasContICs (xL xR : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc xL xR, u x 0 = f x ∧ dt u x 0 = g x
/-- Continuous mechanical energy `E(t)` of the wave field on `[x_L, x_R]`. -/
@[expose, nolint defsWithUnderscore]
def contEnergy (xL xR : ℝ) (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * (contNormSq xL xR (fun x ↦ (c x)⁻¹ * dt u x t) + contNormSq xL xR (fun x ↦ dx u x t))
/-- Left boundary dissipation term `BT_L(t)`. -/
@[expose, nolint defsWithUnderscore]
def contBTL (αL βL xL : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  if αL = 0 then 0 else -(βL / αL) * dt u xL t ^ 2
/-- Right boundary dissipation term `BT_R(t)`. -/
@[expose, nolint defsWithUnderscore]
def contBTR (αR βR xR : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  if αR = 0 then 0 else (βR / αR) * dt u xR t ^ 2
/-- Total boundary dissipation term `BT(t) = BT_L(t) + BT_R(t)`. -/
@[expose, nolint defsWithUnderscore]
def contBT (αL βL αR βR xL xR : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  contBTL αL βL xL u t + contBTR αR βR xR u t
theorem IsAdmissibleBC_def (αL βL αR βR : ℝ) : IsAdmissibleBC αL βL αR βR =
    (αL ^ 2 + βL ^ 2 ≠ 0 ∧ αR ^ 2 + βR ^ 2 ≠ 0 ∧ αL * βL ≤ 0 ∧ 0 ≤ αR * βR) := rfl
@[grind =] theorem IsAdmissibleBC_iff (αL βL αR βR : ℝ) : IsAdmissibleBC αL βL αR βR ↔
    αL ^ 2 + βL ^ 2 ≠ 0 ∧ αR ^ 2 + βR ^ 2 ≠ 0 ∧ αL * βL ≤ 0 ∧ 0 ≤ αR * βR := Iff.rfl
theorem IsContWaveEq_def (xL xR T : ℝ) (c σ : ℝ → ℝ) (S u : ℝ → ℝ → ℝ) :
    IsContWaveEq xL xR T c σ S u = (∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T,
      dtt u x t + (σ x) ^ 2 * dt u x t = (c x) ^ 2 * dxx u x t + S x t) := rfl
@[grind =] theorem IsContWaveEq_iff (xL xR T : ℝ) (c σ : ℝ → ℝ) (S u : ℝ → ℝ → ℝ) :
    IsContWaveEq xL xR T c σ S u ↔ ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T,
      dtt u x t + (σ x) ^ 2 * dt u x t = (c x) ^ 2 * dxx u x t + S x t := Iff.rfl
theorem HasContBCs_def (xL xR T αL βL αR βR : ℝ) (bL bR : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    HasContBCs xL xR T αL βL αR βR bL bR u = (∀ t ∈ Set.Icc 0 T,
      αL * dx u xL t + βL * dt u xL t = bL t ∧ αR * dx u xR t + βR * dt u xR t = bR t) := rfl
@[grind =] theorem HasContBCs_iff (xL xR T αL βL αR βR : ℝ) (bL bR : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    HasContBCs xL xR T αL βL αR βR bL bR u ↔ ∀ t ∈ Set.Icc 0 T,
      αL * dx u xL t + βL * dt u xL t = bL t ∧ αR * dx u xR t + βR * dt u xR t = bR t := Iff.rfl
theorem HasContICs_def (xL xR : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    HasContICs xL xR f g u = (∀ x ∈ Set.Icc xL xR, u x 0 = f x ∧ dt u x 0 = g x) := rfl
@[grind =] theorem HasContICs_iff (xL xR : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    HasContICs xL xR f g u ↔ ∀ x ∈ Set.Icc xL xR, u x 0 = f x ∧ dt u x 0 = g x := Iff.rfl
theorem contEnergy_def (xL xR : ℝ) (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    contEnergy xL xR c u t = 1 / 2 *
      (contNormSq xL xR (fun x ↦ (c x)⁻¹ * dt u x t) + contNormSq xL xR (fun x ↦ dx u x t)) := rfl
@[simp, grind =] theorem contEnergy_zero_fun (xL xR : ℝ) (c : ℝ → ℝ) (t : ℝ) :
    contEnergy xL xR c 0 t = 0 := by simp [contEnergy_def, contNormSq_def, contInner_def]
theorem contEnergy_nonneg {xL xR : ℝ} (hx : xL ≤ xR) (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ contEnergy xL xR c u t :=
  mul_nonneg (by norm_num) (add_nonneg (contNormSq_nonneg hx _) (contNormSq_nonneg hx _))
theorem contBTL_def (αL βL xL : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    contBTL αL βL xL u t = if αL = 0 then 0 else -(βL / αL) * dt u xL t ^ 2 := rfl
theorem contBTR_def (αR βR xR : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    contBTR αR βR xR u t = if αR = 0 then 0 else (βR / αR) * dt u xR t ^ 2 := rfl
theorem contBT_def (αL βL αR βR xL xR : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    contBT αL βL αR βR xL xR u t = contBTL αL βL xL u t + contBTR αR βR xR u t := rfl
@[simp, grind =] theorem contBTL_zero_fun (αL βL xL t : ℝ) : contBTL αL βL xL 0 t = 0 := by
  simp [contBTL_def]
@[simp, grind =] theorem contBTR_zero_fun (αR βR xR t : ℝ) : contBTR αR βR xR 0 t = 0 := by
  simp [contBTR_def]
@[simp, grind =] theorem contBT_zero_fun (αL βL αR βR xL xR t : ℝ) :
    contBT αL βL αR βR xL xR 0 t = 0 := by simp [contBT_def]
private lemma contBT_side_nonneg (a b z : ℝ) (h : 0 ≤ a * b) :
    0 ≤ if a = 0 then 0 else (b / a) * z ^ 2 := by
  split_ifs with h0
  · exact le_rfl
  · exact mul_nonneg ((show b / a = (a * b) / a ^ 2 by field_simp [h0]) ▸
      div_nonneg h (sq_nonneg _)) (sq_nonneg _)
/-- Nonnegativity of `contBTL` under admissible boundary parameters. -/
theorem contBTL_nonneg {αL βL αR βR : ℝ} (h : IsAdmissibleBC αL βL αR βR) (xL : ℝ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ contBTL αL βL xL u t := by
  simpa [contBTL_def, neg_div] using contBT_side_nonneg αL (-βL) (dt u xL t) (by linarith [h.2.2.1])
/-- Nonnegativity of `contBTR` under admissible boundary parameters. -/
theorem contBTR_nonneg {αL βL αR βR : ℝ} (h : IsAdmissibleBC αL βL αR βR) (xR : ℝ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ contBTR αR βR xR u t :=
  contBT_side_nonneg αR βR (dt u xR t) h.2.2.2
/-- Nonnegativity of `contBT` under admissible boundary parameters. -/
theorem contBT_nonneg {αL βL αR βR : ℝ} (h : IsAdmissibleBC αL βL αR βR) (xL xR : ℝ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ contBT αL βL αR βR xL xR u t :=
  add_nonneg (contBTL_nonneg h xL u t) (contBTR_nonneg h xR u t)

/-! ### Section 3: Regularity helpers and Section 2.1 forward energy estimates -/

theorem continuousOn_swap {f : ℝ → ℝ → ℝ} {S T : Set ℝ}
    (h : ∀ x ∈ T, ∀ t ∈ S, ContinuousAt (Function.uncurry f) (x, t)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f p.2 p.1) (S ×ˢ T) := fun p hp ↦
  (ContinuousAt.comp (g := Function.uncurry f) (f := fun q : ℝ × ℝ ↦ (q.2, q.1))
    (h p.2 hp.2 p.1 hp.1) (continuous_snd.prodMk continuous_fst).continuousAt).continuousWithinAt
theorem continuousOn_slice_x {f : ℝ → ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (h : ∀ x ∈ S, ContinuousAt (Function.uncurry f) (x, t)) : ContinuousOn (fun x ↦ f x t) S :=
  fun x hx ↦ (ContinuousAt.comp (g := Function.uncurry f) (f := fun y : ℝ ↦ (y, t))
    (h x hx) (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
theorem continuousOn_slice_t {f : ℝ → ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (h : ∀ t ∈ S, ContinuousAt (Function.uncurry f) (x, t)) : ContinuousOn (fun t ↦ f x t) S :=
  fun t ht ↦ (ContinuousAt.comp (g := Function.uncurry f) (f := fun s : ℝ ↦ (x, s))
    (h t ht) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
theorem continuousOn_intervalIntegral {f : ℝ → ℝ → ℝ} {a b c d : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun t ↦ ∫ x in c..d, f t x) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc c d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine ContinuousOn.congr (f := fun t ↦ ∫ x, f t x ∂(volume.restrict (Set.Ioc c d)))
    (MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ max M 0)
      (fun t ht ↦ ((hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦
        ⟨ht, hx⟩).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (fun t ht ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (hM (t, x) ⟨ht, Ioc_subset_Icc_self hx⟩).trans (le_max_left M 0))
      (integrable_const _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦
          ⟨ht, Ioc_subset_Icc_self hx⟩)) fun t _ ↦ intervalIntegral.integral_of_le hcd
private lemma hasDerivAt_integral_of_continuousOn {f f' : ℝ → ℝ → ℝ} {xL xR t₀ : ℝ}
    (hx : xL ≤ xR) {V : Set ℝ} (hV : IsOpen V) (ht₀ : t₀ ∈ V)
    (hf_cont : ContinuousOn (Function.uncurry f) (V ×ˢ Set.Icc xL xR))
    (hf'_cont : ContinuousOn (Function.uncurry f') (V ×ˢ Set.Icc xL xR))
    (hderiv : ∀ t ∈ V, ∀ x ∈ Set.Icc xL xR, HasDerivAt (fun s ↦ f s x) (f' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in xL..xR, f t x) (∫ x in xL..xR, f' t₀ x) t₀ := by
  have huIcc : [[xL, xR]] = Set.Icc xL xR := uIcc_of_le hx
  have hf_fderiv : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ f s p.2) p.1)
      (V ×ˢ [[xL, xR]]) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn (huIcc ▸ hf'_cont)).congr
      fun p hp ↦ by rw [huIcc] at hp; exact (hderiv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hD := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hV.mem_nhds ht₀) (huIcc ▸ hf_cont) (fun x hx' t ht ↦
      (hderiv t ht x (huIcc ▸ hx')).differentiableAt.differentiableWithinAt) hf_fderiv).hasDerivAt
  have hi : IntervalIntegrable (fun x ↦ fderiv ℝ (fun t ↦ f t x) t₀) volume xL xR :=
    ((hf_fderiv.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx' ↦
      ⟨ht₀, hx'⟩).congr fun _ _ ↦ rfl).intervalIntegrable
  have hint_fderiv : (∫ x in xL..xR, fderiv ℝ (fun t ↦ f t x) t₀) 1 = ∫ x in xL..xR, f' t₀ x := by
    change ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (∫ x in xL..xR, fderiv ℝ (fun t ↦ f t x) t₀) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hi]
    exact intervalIntegral.integral_congr fun x hx' ↦ by
      simp [(hderiv t₀ ht₀ x (huIcc ▸ hx')).hasFDerivAt.fderiv]
  simpa [hint_fderiv] using hD
private lemma hasDerivAt_contEnergy_parts {xL xR t₀ : ℝ} (hx : xL ≤ xR)
    {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc xL xR))
    (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hu_t₀ : ∀ x ∈ Set.Icc xL xR, ContDiffAt ℝ 2 (Function.uncurry u) (x, t₀)) :
    HasDerivAt (fun t ↦ ∫ x in xL..xR, ((c x)⁻¹ * dt u x t) ^ 2)
      (∫ x in xL..xR, 2 * ((c x)⁻¹ ^ 2 * dt u x t₀ * dtt u x t₀)) t₀ ∧
    HasDerivAt (fun t ↦ ∫ x in xL..xR, dx u x t ^ 2)
      (∫ x in xL..xR, 2 * (dx u x t₀ * dx (dt u) x t₀)) t₀ := by
  have hsub : Set.Icc xL xR ×ˢ ({t₀} : Set ℝ) ⊆
      interior {p | ContDiffAt ℝ 2 (Function.uncurry u) p} := fun ⟨x, t⟩ ⟨hx', ht⟩ ↦ by
    simp only [mem_singleton_iff] at ht; subst ht
    exact mem_interior_iff_mem_nhds.mpr ((hu_t₀ x hx').eventually (by decide))
  obtain ⟨U, V, _, hV, hxU, htV, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hsub
  have hUV' : ∀ x ∈ U, ∀ t ∈ V, ContDiffAt ℝ 2 (Function.uncurry u) (x, t) :=
    fun _ hx' _ ht ↦ interior_subset (hUV ⟨hx', ht⟩)
  have hdt := continuousOn_swap fun x hx' t ht ↦ (cd2 (hUV' x (hxU hx') t ht)).cdt
  have hdtt := continuousOn_swap fun x hx' t ht ↦ (cd2 (hUV' x (hxU hx') t ht)).cdtt
  have hdx := continuousOn_swap fun x hx' t ht ↦ (cd2 (hUV' x (hxU hx') t ht)).cdx
  have hdxdt : ContinuousOn (fun p : ℝ × ℝ ↦ dx (dt u) p.2 p.1) (V ×ˢ Set.Icc xL xR) :=
    (continuousOn_swap fun x hx' t ht ↦ (cd2 (hUV' x (hxU hx') t ht)).cdtdx).congr
      fun p hp ↦ (dt_dx_eq_dx_dt (hUV' p.2 (hxU hp.2) p.1 hp.1)).symm
  have hcinv : ContinuousOn (fun p : ℝ × ℝ ↦ (c p.2)⁻¹) (V ×ˢ Set.Icc xL xR) :=
    (hc_cont.inv₀ hc_ne).comp continuousOn_snd fun _ hp ↦ hp.2
  refine ⟨hasDerivAt_integral_of_continuousOn (f := fun t x ↦ ((c x)⁻¹ * dt u x t) ^ 2)
      (f' := fun t x ↦ 2 * ((c x)⁻¹ ^ 2 * dt u x t * dtt u x t)) hx hV (htV rfl)
      ((hcinv.mul hdt).pow 2) (continuousOn_const.mul (((hcinv.pow 2).mul hdt).mul hdtt))
      fun t ht x hx' ↦ ?_,
    hasDerivAt_integral_of_continuousOn (f := fun t x ↦ dx u x t ^ 2)
      (f' := fun t x ↦ 2 * (dx u x t * dx (dt u) x t)) hx hV (htV rfl) (hdx.pow 2)
      (continuousOn_const.mul (hdx.mul hdxdt)) fun t ht x hx' ↦ ?_⟩
  · have hd := (cd2 (hUV' x (hxU hx') t ht)).dtt_.const_mul (c x)⁻¹
    rw [show (fun s ↦ ((c x)⁻¹ * dt u x s) ^ 2) = fun s ↦ ((c x)⁻¹ * dt u x s) *
      ((c x)⁻¹ * dt u x s) from funext fun _ ↦ sq _]; exact (hd.mul hd).congr_deriv (by ring)
  · have hcd := hUV' x (hxU hx') t ht; have h1 := (cd2 hcd).dxt
    have hd := h1.congr_deriv (h1.deriv.symm.trans (dt_dx_eq_dx_dt hcd))
    rw [show (fun s ↦ dx u x s ^ 2) = fun s ↦ dx u x s * dx u x s from funext fun _ ↦ sq _]
    exact (hd.mul hd).congr_deriv (by ring)
private lemma continuousOn_energy_dissip (αL βL αR βR : ℝ) {xL xR T : ℝ} {c σ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hx : xL ≤ xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) :
    ContinuousOn (contEnergy xL xR c u) (Set.Icc 0 T) ∧
    ContinuousOn (contBT αL βL αR βR xL xR u) (Set.Icc 0 T) ∧
    ContinuousOn (fun s ↦ contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) +
      contBT αL βL αR βR xL xR u s) (Set.Icc 0 T) := by
  have hdt := continuousOn_swap fun x hx' t ht ↦ (cd2 (hu x hx' t ht)).cdt
  have hdx := continuousOn_swap fun x hx' t ht ↦ (cd2 (hu x hx' t ht)).cdx
  have hcinv : ContinuousOn (fun p : ℝ × ℝ ↦ (c p.2)⁻¹) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    (hc_cont.inv₀ hc_ne).comp continuousOn_snd fun _ hp ↦ hp.2
  have hσc : ContinuousOn (fun p : ℝ × ℝ ↦ σ p.2 / c p.2) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    (hσ_cont.div hc_cont hc_ne).comp continuousOn_snd fun _ hp ↦ hp.2
  have hBT : ContinuousOn (contBT αL βL αR βR xL xR u) (Set.Icc 0 T) := by
    let hs : ∀ x₀ ∈ Set.Icc xL xR, ∀ a b : ℝ, ContinuousOn
        (fun s ↦ if a = 0 then 0 else b * dt u x₀ s ^ 2) (Set.Icc 0 T) := fun x₀ hx₀ a b ↦ by
      have ht := continuousOn_slice_t (x := x₀) fun s hs ↦ (cd2 (hu x₀ hx₀ s hs)).cdt
      split_ifs <;> [exact continuousOn_const; exact continuousOn_const.mul (ht.pow 2)]
    exact (hs xL (left_mem_Icc.mpr hx) αL (-(βL / αL))).add
      (hs xR (right_mem_Icc.mpr hx) αR (βR / αR))
  refine ⟨((continuousOn_const (c := (1 / 2 : ℝ))).mul ((continuousOn_intervalIntegral
      (f := fun t x ↦ ((c x)⁻¹ * dt u x t) ^ 2) hx ((hcinv.mul hdt).pow 2)).add
      (continuousOn_intervalIntegral (f := fun t x ↦ dx u x t ^ 2) hx (hdx.pow 2)))).congr
      fun _ _ ↦ by simp only [contEnergy_def, contNormSq_def, contInner_def, sq, Pi.mul_apply,
        Pi.add_apply], hBT, ?_⟩
  have h1 := hσc.mul hdt
  exact ((continuousOn_intervalIntegral (f := fun s x ↦ (σ x / c x * dt u x s) *
    (σ x / c x * dt u x s)) hx (h1.mul h1)).congr fun _ _ ↦ rfl).add hBT
private lemma continuousOn_source_terms {xL xR T : ℝ} {c σ : ℝ → ℝ} {S u : ℝ → ℝ → ℝ}
    (hx : xL ≤ xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hwave : IsContWaveEq xL xR T c σ S u) :
    ContinuousOn (Function.uncurry S) (Set.Icc xL xR ×ˢ Set.Icc 0 T) ∧
    ContinuousOn (fun s ↦ contNorm xL xR (fun x ↦ S x s / c x)) (Set.Icc 0 T) ∧
    ContinuousOn (fun s ↦ contInner xL xR (fun x ↦ S x s) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x s))
      (Set.Icc 0 T) := by
  let B := Set.Icc xL xR ×ˢ Set.Icc 0 T
  have hdtt_c : ContinuousOn (Function.uncurry (dtt u)) B :=
    fun p hp ↦ (cd2 (hu p.1 hp.1 p.2 hp.2)).cdtt.continuousWithinAt
  have hdt_c : ContinuousOn (Function.uncurry (dt u)) B :=
    fun p hp ↦ (cd2 (hu p.1 hp.1 p.2 hp.2)).cdt.continuousWithinAt
  have hdxx_c : ContinuousOn (Function.uncurry (dxx u)) B :=
    fun p hp ↦ (cd2 (hu p.1 hp.1 p.2 hp.2)).cdxx.continuousWithinAt
  have hσ_c : ContinuousOn (fun p : ℝ × ℝ ↦ σ p.1) B := hσ_cont.comp continuousOn_fst fun _ h ↦ h.1
  have hc_c : ContinuousOn (fun p : ℝ × ℝ ↦ c p.1) B := hc_cont.comp continuousOn_fst fun _ h ↦ h.1
  have hS : ContinuousOn (Function.uncurry S) B :=
    ((hdtt_c.add ((hσ_c.pow 2).mul hdt_c)).sub ((hc_c.pow 2).mul hdxx_c)).congr fun p hp ↦ by
      have hw := hwave p.1 hp.1 p.2 hp.2
      dsimp only [Function.uncurry, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      linarith
  have hS_sw : ContinuousOn (fun p : ℝ × ℝ ↦ S p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    hS.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hdiv := hS_sw.div (hc_cont.comp continuousOn_snd fun _ hp ↦ hp.2) fun p hp ↦ hc_ne p.2 hp.2
  have hcinv : ContinuousOn (fun p : ℝ × ℝ ↦ (c p.2)⁻¹) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    (hc_cont.inv₀ hc_ne).comp continuousOn_snd fun _ hp ↦ hp.2
  exact ⟨hS, (continuousOn_intervalIntegral (f := fun s x ↦ (S x s / c x) * (S x s / c x))
      hx (hdiv.mul hdiv)).sqrt,
    continuousOn_intervalIntegral (f := fun s x ↦ S x s * ((c x)⁻¹ ^ 2 * dt u x s)) hx
      (hS_sw.mul ((hcinv.pow 2).mul (continuousOn_swap fun x hx' t ht ↦
        (cd2 (hu x hx' t ht)).cdt)))⟩
private lemma continuousOn_dt_slice {xL xR T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ContinuousOn (fun x ↦ dt u x t) (Set.Icc xL xR) :=
  continuousOn_slice_x fun x hx ↦ (cd2 (hu x hx t ht)).cdt
private lemma continuousOn_S_slice {xL xR T : ℝ} {c σ : ℝ → ℝ} {S u : ℝ → ℝ → ℝ} (hx : xL ≤ xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hwave : IsContWaveEq xL xR T c σ S u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ContinuousOn (fun x ↦ S x t) (Set.Icc xL xR) :=
  (continuousOn_source_terms hx hu hc_cont hc_ne hσ_cont hwave).1.comp
    (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩

/-- Time derivative of the continuous mechanical energy along a smooth wave solution. -/
theorem cont_energy_deriv_eq {xL xR T : ℝ} {c σ : ℝ → ℝ} {S u : ℝ → ℝ → ℝ}
    (hx : xL < xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hwave : IsContWaveEq xL xR T c σ S u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (contEnergy xL xR c u)
      (-contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x t) +
        (dt u xR t * dx u xR t - dt u xL t * dx u xL t) +
        contInner xL xR (fun x ↦ S x t) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x t)) t := by
  have hxle := hx.le; have huIcc : [[xL, xR]] = Set.Icc xL xR := uIcc_of_le hxle
  have hu_t : ∀ x ∈ Set.Icc xL xR, ContDiffAt ℝ 2 (Function.uncurry u) (x, t) :=
    fun x h ↦ hu x h t ht
  have hdE : HasDerivAt (contEnergy xL xR c u) (1 / 2 * ((∫ x in xL..xR,
      2 * ((c x)⁻¹ ^ 2 * dt u x t * dtt u x t)) +
        ∫ x in xL..xR, 2 * (dx u x t * dx (dt u) x t))) t := by
    rw [show (contEnergy xL xR c u) = fun s ↦ 1 / 2 *
        ((∫ x in xL..xR, ((c x)⁻¹ * dt u x s) ^ 2) + ∫ x in xL..xR, dx u x s ^ 2) from
      funext fun _ ↦ by simp only [contEnergy_def, contNormSq_def, contInner_def, sq] ]
    have hparts := hasDerivAt_contEnergy_parts hxle hc_cont hc_ne hu_t
    exact (hparts.1.add hparts.2).const_mul (1 / 2)
  have hdt_c := continuousOn_dt_slice hu ht
  have hdx_c := continuousOn_slice_x fun x hx' ↦ (cd2 (hu_t x hx')).cdx
  have hdtt_c := continuousOn_slice_x fun x hx' ↦ (cd2 (hu_t x hx')).cdtt
  have hdxx_c := continuousOn_slice_x fun x hx' ↦ (cd2 (hu_t x hx')).cdxx
  have hdxdt_c : ContinuousOn (fun x ↦ dx (dt u) x t) (Set.Icc xL xR) :=
    (continuousOn_slice_x fun x hx' ↦ (cd2 (hu_t x hx')).cdtdx).congr
      fun x hx' ↦ (dt_dx_eq_dx_dt (hu_t x hx')).symm
  have h_ibp := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx' ↦ (cd2 (hu_t x (huIcc ▸ hx'))).dtx.congr_deriv
      (by rw [dx_def, (cd2 (hu_t x (huIcc ▸ hx'))).dtx.deriv]))
    (fun x hx' ↦ (cd2 (hu_t x (huIcc ▸ hx'))).dxx_)
    ((huIcc ▸ hdxdt_c).intervalIntegrable (μ := volume))
    ((huIcc ▸ hdxx_c).intervalIntegrable (μ := volume))
  have hcinv_c := hc_cont.inv₀ hc_ne; refine hdE.congr_deriv ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcomm : ∫ x in xL..xR, dx u x t * dx (dt u) x t =
      ∫ x in xL..xR, dx (dt u) x t * dx u x t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hadd := intervalIntegral.integral_add
    ((hdxdt_c.mul hdx_c).intervalIntegrable_of_Icc (μ := volume) hxle)
    ((hdt_c.mul hdxx_c).intervalIntegrable_of_Icc (μ := volume) hxle)
  have hL1 : IntervalIntegrable (fun x ↦ (c x)⁻¹ ^ 2 * dt u x t * dtt u x t) volume xL xR :=
    ((((hcinv_c.pow 2).mul hdt_c).mul hdtt_c).intervalIntegrable_of_Icc (μ := volume) hxle)
  have hL2 : IntervalIntegrable (fun x ↦ dt u x t * dxx u x t) volume xL xR :=
    ((hdt_c.mul hdxx_c).intervalIntegrable_of_Icc (μ := volume) hxle)
  have hR1 : IntervalIntegrable (fun x ↦ -(σ x / c x * dt u x t) ^ 2) volume xL xR :=
    (((((hσ_cont.div hc_cont hc_ne).mul hdt_c).pow 2).neg).intervalIntegrable_of_Icc
      (μ := volume) hxle)
  have hR2 : IntervalIntegrable (fun x ↦ S x t * ((c x)⁻¹ ^ 2 * dt u x t)) volume xL xR :=
    (((continuousOn_S_slice hxle hu hc_cont hc_ne hσ_cont hwave ht).mul
      ((hcinv_c.pow 2).mul hdt_c)).intervalIntegrable_of_Icc (μ := volume) hxle)
  have hdiff : (∫ x in xL..xR, (c x)⁻¹ ^ 2 * dt u x t * dtt u x t) -
        ∫ x in xL..xR, dt u x t * dxx u x t = (∫ x in xL..xR, -(σ x / c x * dt u x t) ^ 2) +
        ∫ x in xL..xR, S x t * ((c x)⁻¹ ^ 2 * dt u x t) := by
    rw [← intervalIntegral.integral_sub hL1 hL2, ← intervalIntegral.integral_add hR1 hR2]
    refine intervalIntegral.integral_congr fun x hx' ↦ ?_
    rw [huIcc] at hx'; have hcx := hc_ne x hx'; have hw := hwave x hx' t ht; field_simp [hcx]
    rw [show dtt u x t - c x ^ 2 * dxx u x t = -(dt u x t * σ x ^ 2) + S x t by linarith]
  dsimp only [Pi.mul_apply] at hadd; simp only [contNormSq_def, contInner_def, sq] at hdiff ⊢
  rw [intervalIntegral.integral_neg] at hdiff; linarith
private lemma cont_energy_deriv_bc {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ} {S u : ℝ → ℝ → ℝ}
    (hx : xL < xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hwave : IsContWaveEq xL xR T c σ S u)
    (hbc : HasContBCs xL xR T αL βL αR βR 0 0 u) (hαβ : IsAdmissibleBC αL βL αR βR)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) : HasDerivAt (contEnergy xL xR c u)
      (-(contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) + contBT αL βL αR βR xL xR u s) +
        contInner xL xR (fun x ↦ S x s) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x s)) s := by
  obtain ⟨hL, hR⟩ := hbc s hs; simp only [Pi.zero_apply] at hL hR
  have hside : ∀ α β w z : ℝ, α ^ 2 + β ^ 2 ≠ 0 → α * w + β * z = 0 →
      z * w = -(if α = 0 then 0 else (β / α) * z ^ 2) := fun α β w z hne heq ↦ by
    split_ifs with h0
    · rw [h0, zero_mul, zero_add] at heq
      simp [(mul_eq_zero.mp heq).resolve_left fun hβ0 ↦ hne (by rw [h0, hβ0]; norm_num)]
    · have : w = -(β / α) * z := by field_simp [h0]; linarith
      rw [this]; ring
  have h1 := hside αL βL (dx u xL s) (dt u xL s) hαβ.1 hL
  have h2 := hside αR βR (dx u xR s) (dt u xR s) hαβ.2.1 hR
  have hbnd : dt u xR s * dx u xR s - dt u xL s * dx u xL s = -contBT αL βL αR βR xL xR u s := by
    rw [contBT_def, contBTL_def, contBTR_def]; split_ifs at h1 h2 ⊢ <;> linarith
  exact (cont_energy_deriv_eq hx hu hc_cont hc_ne hσ_cont hwave hs).congr_deriv
    (by rw [hbnd]; ring)
/-- Energy balance identity for the source-free forward wave IBVP with homogeneous admissible
boundary conditions. -/
theorem cont_energy_conservation {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hx : xL < xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hwave : IsContWaveEq xL xR T c σ 0 u)
    (hbc : HasContBCs xL xR T αL βL αR βR 0 0 u) (hαβ : IsAdmissibleBC αL βL αR βR) :
    ∀ t ∈ Set.Icc 0 T, contEnergy xL xR c u t + ∫ s in (0 : ℝ)..t,
        (contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) + contBT αL βL αR βR xL xR u s) =
      contEnergy xL xR c u 0 := fun t ht ↦ by
  have hd : ∀ s ∈ [[(0 : ℝ), t]], HasDerivAt (fun r ↦ -contEnergy xL xR c u r)
      (contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) + contBT αL βL αR βR xL xR u s) s :=
    fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hd0 := (cont_energy_deriv_bc hx hu hc_cont hc_ne hσ_cont hwave hbc hαβ
        ⟨hs.1, hs.2.trans ht.2⟩).neg
      have hz : contInner xL xR (fun x ↦ (0 : ℝ → ℝ → ℝ) x s)
          (fun x ↦ (c x)⁻¹ ^ 2 * dt u x s) = 0 := by simp [contInner_def]
      exact hd0.congr_deriv (by linarith)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (uIcc_of_le ht.1 ▸ (continuousOn_energy_dissip αL βL αR βR hx.le hu hc_cont hc_ne
      hσ_cont).2.2.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable; linarith
/-- Sharper energy estimate for the damped forward wave IBVP with `1 / (2 * δ)` source constant. -/
theorem cont_energy_damped_bound_sharp {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {S u : ℝ → ℝ → ℝ} (hx : xL < xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hσ_ne : ∀ x ∈ Set.Icc xL xR, σ x ≠ 0)
    (hwave : IsContWaveEq xL xR T c σ S u) (hbc : HasContBCs xL xR T αL βL αR βR 0 0 u)
    (hαβ : IsAdmissibleBC αL βL αR βR) :
    let δ := 2 * sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc xL xR)
    0 < δ ∧ ∀ t ∈ Set.Icc 0 T,
      contEnergy xL xR c u t + ∫ s in (0 : ℝ)..t, contBT αL βL αR βR xL xR u s ≤
        contEnergy xL xR c u 0 +
          (2 * δ)⁻¹ * ∫ s in (0 : ℝ)..t, (contNorm xL xR (fun x ↦ S x s / c x)) ^ 2 := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨xL, left_mem_Icc.mpr hx.le⟩ (hσ_cont.pow 2)
  have hsInf_eq : sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc xL xR) = (σ x₀) ^ 2 := le_antisymm
    (csInf_le (isCompact_Icc.image_of_continuousOn (hσ_cont.pow 2)).bddBelow ⟨x₀, hx₀_mem, rfl⟩)
    (le_csInf ⟨(σ xL) ^ 2, xL, left_mem_Icc.mpr hx.le, rfl⟩ fun _ ⟨_, hx', hy⟩ ↦ hy ▸ hx₀_min hx')
  have hδ_pos : 0 < 2 * sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc xL xR) :=
    hsInf_eq ▸ mul_pos two_pos (sq_pos_of_ne_zero (hσ_ne x₀ hx₀_mem))
  refine ⟨hδ_pos, fun t ht ↦ ?_⟩
  set δ := 2 * sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc xL xR)
  obtain ⟨_, hBT_c, hdiss_c⟩ :=
    continuousOn_energy_dissip αL βL αR βR hx.le hu hc_cont hc_ne hσ_cont
  obtain ⟨_, hSc_c, hInn_c⟩ := continuousOn_source_terms hx.le hu hc_cont hc_ne hσ_cont hwave
  have hE'_c : ContinuousOn (fun s ↦ -(contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) +
      contBT αL βL αR βR xL xR u s) + contInner xL xR (fun x ↦ S x s)
      (fun x ↦ (c x)⁻¹ ^ 2 * dt u x s)) (Set.Icc 0 t) :=
    (hdiss_c.neg.add hInn_c).mono (Icc_subset_Icc_right ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦
      cont_energy_deriv_bc hx hu hc_cont hc_ne hσ_cont hwave hbc hαβ
        (by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
    (uIcc_of_le ht.1 ▸ hE'_c).intervalIntegrable
  have hpt : ∀ s ∈ Set.Icc 0 t, -(contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) +
      contBT αL βL αR βR xL xR u s) + contInner xL xR (fun x ↦ S x s)
      (fun x ↦ (c x)⁻¹ ^ 2 * dt u x s) ≤ -contBT αL βL αR βR xL xR u s +
      (2 * δ)⁻¹ * (contNorm xL xR (fun x ↦ S x s / c x)) ^ 2 := fun s hs ↦ by
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hS_c := continuousOn_S_slice hx.le hu hc_cont hc_ne hσ_cont hwave hsT
    have hdt_c := continuousOn_dt_slice hu hsT
    have hA : IntervalIntegrable (fun x ↦ S x s * ((c x)⁻¹ ^ 2 * dt u x s)) volume xL xR :=
      (hS_c.mul (((hc_cont.inv₀ hc_ne).pow 2).mul hdt_c)).intervalIntegrable_of_Icc
        (μ := volume) hx.le
    have hB : IntervalIntegrable (fun x ↦ (σ x / c x * dt u x s) ^ 2) volume xL xR :=
      (((hσ_cont.div hc_cont hc_ne).mul hdt_c).pow 2).intervalIntegrable_of_Icc (μ := volume) hx.le
    have h2 : IntervalIntegrable (fun x ↦ (2 * δ)⁻¹ * (S x s / c x) ^ 2) volume xL xR :=
      (((hS_c.div hc_cont hc_ne).pow 2).const_mul (2 * δ)⁻¹).intervalIntegrable_of_Icc
        (μ := volume) hx.le
    have hmono := intervalIntegral.integral_mono_on hx.le (hA.sub hB) h2 fun x hx' ↦ by
      have hcx := hc_ne x hx'
      have hσx : δ / 2 ≤ (σ x) ^ 2 := by
        have : (σ x₀) ^ 2 ≤ (σ x) ^ 2 := hx₀_min hx'
        linarith [show δ = 2 * (σ x₀) ^ 2 from hsInf_eq ▸ rfl]
      have hid : (2 * δ)⁻¹ * (S x s / c x) ^ 2 - (S x s * ((c x)⁻¹ ^ 2 * dt u x s) -
          (σ x / c x * dt u x s) ^ 2) = (2 * δ)⁻¹ * (S x s / c x - δ * (dt u x s / c x)) ^ 2 +
          ((σ x) ^ 2 - δ / 2) * (dt u x s / c x) ^ 2 := by field_simp [hcx, hδ_pos.ne']; ring
      linarith [add_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ 2 * δ))
        (sq_nonneg (S x s / c x - δ * (dt u x s / c x))))
        (mul_nonneg (sub_nonneg.mpr hσx) (sq_nonneg (dt u x s / c x)))]
    have hS_eq : (2 * δ)⁻¹ * (contNorm xL xR (fun x ↦ S x s / c x)) ^ 2 =
        ∫ x in xL..xR, (2 * δ)⁻¹ * (S x s / c x) ^ 2 := by
      rw [contNorm_sq hx.le, contNormSq_def, contInner_def, intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun x _ ↦ (sq _).symm
    have hsub := intervalIntegral.integral_sub hA hB
    have hB_eq : ∫ x in xL..xR, (σ x / c x * dt u x s) ^ 2 =
        contNormSq xL xR (fun x ↦ σ x / c x * dt u x s) := by
      rw [contNormSq_def, contInner_def]; exact intervalIntegral.integral_congr fun _ _ ↦ sq _
    have hA_eq : ∫ x in xL..xR, S x s * ((c x)⁻¹ ^ 2 * dt u x s) =
        contInner xL xR (fun x ↦ S x s) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x s) := rfl
    linarith
  have hi_neg :=
    (uIcc_of_le ht.1 ▸ hBT_c.neg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable (μ := volume)
  have hi_mul := ((uIcc_of_le ht.1 ▸ (hSc_c.pow 2).mono
    (Icc_subset_Icc_right ht.2)).intervalIntegrable (μ := volume)).const_mul (2 * δ)⁻¹
  have hint_le := intervalIntegral.integral_mono_on ht.1
    (uIcc_of_le ht.1 ▸ hE'_c).intervalIntegrable (hi_neg.add hi_mul) hpt
  have hadd := intervalIntegral.integral_add hi_neg hi_mul
  dsimp only [Pi.pow_apply, Pi.neg_apply] at hint_le hadd
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hadd; linarith
/-- Damped energy estimate for the forward wave IBVP when `σ ≠ 0` everywhere on `[x_L, x_R]`. -/
theorem cont_energy_damped_bound {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {S u : ℝ → ℝ → ℝ} (hx : xL < xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hσ_ne : ∀ x ∈ Set.Icc xL xR, σ x ≠ 0)
    (hwave : IsContWaveEq xL xR T c σ S u) (hbc : HasContBCs xL xR T αL βL αR βR 0 0 u)
    (hαβ : IsAdmissibleBC αL βL αR βR) :
    let δ := 2 * sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc xL xR)
    0 < δ ∧ ∀ t ∈ Set.Icc 0 T,
      contEnergy xL xR c u t + ∫ s in (0 : ℝ)..t, contBT αL βL αR βR xL xR u s ≤
        contEnergy xL xR c u 0 +
          δ⁻¹ * ∫ s in (0 : ℝ)..t, (contNorm xL xR (fun x ↦ S x s / c x)) ^ 2 := by
  obtain ⟨hδ_pos, hsharp⟩ :=
    cont_energy_damped_bound_sharp hx hu hc_cont hc_ne hσ_cont hσ_ne hwave hbc hαβ
  refine ⟨hδ_pos, fun t ht ↦ (hsharp t ht).trans ?_⟩
  have hinv := (inv_le_inv₀ (by linarith) hδ_pos).mpr
    (by linarith : 2 * sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc xL xR) ≤
      2 * (2 * sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc xL xR)))
  linarith [mul_le_mul_of_nonneg_right hinv (intervalIntegral.integral_nonneg ht.1
    fun _ _ ↦ sq_nonneg _ : 0 ≤ ∫ s in (0 : ℝ)..t, (contNorm xL xR (fun x ↦ S x s / c x)) ^ 2)]
/-- Exponential square-root energy estimate for any dissipation rate `γ` dominating the ratio of
dissipation to twice the energy on `[0, t]`. -/
theorem cont_sqrt_energy_bound_of_rate {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {S u : ℝ → ℝ → ℝ} {t γ : ℝ} (hx : xL < xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hwave : IsContWaveEq xL xR T c σ S u)
    (hbc : HasContBCs xL xR T αL βL αR βR 0 0 u) (hαβ : IsAdmissibleBC αL βL αR βR)
    (ht : t ∈ Set.Icc 0 T) (hγ : ∀ s ∈ Set.Icc 0 t, 2 * γ * contEnergy xL xR c u s ≤
      contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) + contBT αL βL αR βR xL xR u s) :
    Real.sqrt (contEnergy xL xR c u t) ≤
      Real.exp (-γ * t) * (Real.sqrt (contEnergy xL xR c u 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * contNorm xL xR (fun x ↦ (c x)⁻¹ * S x s)) := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * Real.sqrt (2 * contEnergy xL xR c u s)
  let g : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * contNorm xL xR (fun x ↦ (c x)⁻¹ * S x s)
  obtain ⟨hE0_c, _, hdiss_c⟩ :=
    continuousOn_energy_dissip αL βL αR βR hx.le hu hc_cont hc_ne hσ_cont
  obtain ⟨_, hSc_c, hInn_c⟩ := continuousOn_source_terms hx.le hu hc_cont hc_ne hσ_cont hwave
  have hexp_c : ∀ k : ℝ, ContinuousOn (fun s ↦ Real.exp (k * s)) (Set.Icc 0 t) := fun k ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hE_c := hE0_c.mono (Icc_subset_Icc_right ht.2)
  have hφ_c := (hexp_c γ).mul ((continuousOn_const (c := (2 : ℝ))).mul hE_c).sqrt
  have hg_c : ContinuousOn g (Set.Icc 0 t) := ((hexp_c γ).mul
    (hSc_c.mono (Icc_subset_Icc_right ht.2))).congr fun _ _ ↦ by
    dsimp only [g]; congr 2; ext x; rw [div_eq_inv_mul]
  have hF_c : ContinuousOn (fun s ↦ 2 * γ * (Real.exp (2 * γ * s) * contEnergy xL xR c u s) +
      Real.exp (2 * γ * s) * (-(contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) +
        contBT αL βL αR βR xL xR u s) + contInner xL xR (fun x ↦ S x s)
        (fun x ↦ (c x)⁻¹ ^ 2 * dt u x s))) (Set.Icc 0 t) :=
    (continuousOn_const.mul ((hexp_c (2 * γ)).mul hE_c)).add ((hexp_c (2 * γ)).mul
      ((hdiss_c.mono (Icc_subset_Icc_right ht.2)).neg.add
        (hInn_c.mono (Icc_subset_Icc_right ht.2))))
  have hle : ∀ r ∈ Set.Icc 0 t,
      φ r ^ 2 / 2 ≤ φ 0 ^ 2 / 2 + ∫ s in (0 : ℝ)..r, g s * φ s := fun r hr ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        rw [uIcc_of_le hr.1] at hs
        exact ((by simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * γ)).exp :
          HasDerivAt (fun q ↦ Real.exp (2 * γ * q)) (Real.exp (2 * γ * s) * (2 * γ)) s).mul
          (cont_energy_deriv_bc hx hu hc_cont hc_ne hσ_cont hwave hbc hαβ
            ⟨hs.1, hs.2.trans (hr.2.trans ht.2)⟩)).congr_deriv (by ring))
      (uIcc_of_le hr.1 ▸ hF_c.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable
    dsimp only [Pi.mul_apply] at hftc
    have hpt : ∀ s ∈ Set.Icc 0 r, 2 * γ * (Real.exp (2 * γ * s) * contEnergy xL xR c u s) +
        Real.exp (2 * γ * s) * (-(contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) +
          contBT αL βL αR βR xL xR u s) + contInner xL xR (fun x ↦ S x s)
          (fun x ↦ (c x)⁻¹ ^ 2 * dt u x s)) ≤ g s * φ s := fun s hs ↦ by
      have hst : s ∈ Set.Icc 0 t := ⟨hs.1, hs.2.trans hr.2⟩
      have hsT : s ∈ Set.Icc 0 T := ⟨hst.1, hst.2.trans ht.2⟩
      have hinn_eq : contInner xL xR (fun x ↦ S x s) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x s) =
          contInner xL xR (fun x ↦ (c x)⁻¹ * S x s) (fun x ↦ (c x)⁻¹ * dt u x s) := by
        simp only [contInner_def]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hS_inv : ContinuousOn (fun x ↦ (c x)⁻¹ * S x s) (Set.Icc xL xR) :=
        ((hc_cont.inv₀ hc_ne).mul
          (continuousOn_S_slice hx.le hu hc_cont hc_ne hσ_cont hwave hsT)).congr fun _ _ ↦ rfl
      have hdt_inv : ContinuousOn (fun x ↦ (c x)⁻¹ * dt u x s) (Set.Icc xL xR) :=
        ((hc_cont.inv₀ hc_ne).mul (continuousOn_dt_slice hu hsT)).congr fun _ _ ↦ rfl
      have hcs := abs_contInner_le_contNorm_mul_of_continuousOn hx.le hS_inv hdt_inv
      have hnorm_le : contNorm xL xR (fun x ↦ (c x)⁻¹ * dt u x s) ≤
          Real.sqrt (2 * contEnergy xL xR c u s) := by
        rw [contNorm_def]; exact Real.sqrt_le_sqrt
          (by rw [contEnergy_def]; linarith [contNormSq_nonneg hx.le (fun x ↦ dx u x s)])
      have hmul_exp := mul_le_mul_of_nonneg_left (hinn_eq ▸ (le_abs_self _).trans
        (hcs.trans (mul_le_mul_of_nonneg_left hnorm_le (contNorm_nonneg _ _ _))))
        (Real.exp_nonneg (2 * γ * s))
      have hgφ : g s * φ s = Real.exp (2 * γ * s) * (contNorm xL xR (fun x ↦ (c x)⁻¹ * S x s) *
          Real.sqrt (2 * contEnergy xL xR c u s)) := by
        dsimp only [g, φ]; rw [show Real.exp (2 * γ * s) = Real.exp (γ * s) * Real.exp (γ * s) by
          rw [← Real.exp_add]; congr 1; ring]; ring
      linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (2 * γ * s))
        (sub_nonpos.mpr (hγ s hst))]
    have hint_mono := intervalIntegral.integral_mono_on hr.1 (uIcc_of_le hr.1 ▸ hF_c.mono
      (Icc_subset_Icc_right hr.2)).intervalIntegrable ((uIcc_of_le hr.1 ▸ (hg_c.mul hφ_c).mono
        (Icc_subset_Icc_right hr.2)).intervalIntegrable (μ := volume)) hpt
    have hφ_sq : ∀ q, φ q ^ 2 / 2 = Real.exp (2 * γ * q) * contEnergy xL xR c u q := fun q ↦ by
      dsimp only [φ]; rw [mul_pow, Real.sq_sqrt (mul_nonneg two_pos.le
        (contEnergy_nonneg hx.le c u q)), ← Real.exp_nat_mul,
        show (2 : ℕ) * (γ * q) = 2 * γ * q by push_cast; ring]; ring
    rw [hφ_sq r, hφ_sq 0]; linarith
  have hgron := TauCeti.brezis_gronwall_le hφ_c (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _)
    (Real.sqrt_nonneg _)) (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))
    hg_c.integrableOn_Icc (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_nonneg _)
      (contNorm_nonneg _ _ _)) hle t (right_mem_Icc.mpr ht.1)
  change φ t ≤ φ 0 + ∫ s in (0 : ℝ)..t, g s at hgron
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hφ_t : φ t = Real.exp (γ * t) * Real.sqrt 2 * Real.sqrt (contEnergy xL xR c u t) := by
    dsimp only [φ]; rw [Real.sqrt_mul zero_le_two]; ring
  have hφ_0 : φ 0 = Real.sqrt 2 * Real.sqrt (contEnergy xL xR c u 0) := by
    dsimp only [φ]; rw [mul_zero, Real.exp_zero, one_mul, Real.sqrt_mul zero_le_two]
  have hdiv : Real.exp (γ * t) * Real.sqrt (contEnergy xL xR c u t) ≤
      Real.sqrt (contEnergy xL xR c u 0) + (Real.sqrt 2)⁻¹ * ∫ s in (0 : ℝ)..t, g s :=
    le_of_mul_le_mul_left
      (by rw [mul_add, mul_inv_cancel_left₀ hs2.ne']; linarith [hgron, hφ_0, hφ_t]) hs2
  have hmul_exp := mul_le_mul_of_nonneg_left (hdiv.trans (add_le_add le_rfl (mul_le_of_le_one_left
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg (Real.exp_nonneg _)
      (contNorm_nonneg _ _ _)) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr one_le_two)))))
    (Real.exp_nonneg (-γ * t))
  rw [← mul_assoc, ← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero, one_mul]
    at hmul_exp; exact hmul_exp
/-- Exponential square-root energy estimate using the minimum dissipation-to-energy ratio
`γ = inf_{s ∈ [0, t]} (‖(σ/c) u_t‖^2 + BT(s)) / (2 E(s))`. -/
theorem cont_sqrt_energy_bound {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {S u : ℝ → ℝ → ℝ} {t : ℝ} (hx : xL < xR)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hwave : IsContWaveEq xL xR T c σ S u)
    (hbc : HasContBCs xL xR T αL βL αR βR 0 0 u) (hαβ : IsAdmissibleBC αL βL αR βR)
    (ht : t ∈ Set.Icc 0 T) :
    let γ := sInf ((fun s ↦ (contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) +
      contBT αL βL αR βR xL xR u s) / (2 * contEnergy xL xR c u s)) '' Set.Icc 0 t)
    Real.sqrt (contEnergy xL xR c u t) ≤
      Real.exp (-γ * t) * (Real.sqrt (contEnergy xL xR c u 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * contNorm xL xR (fun x ↦ (c x)⁻¹ * S x s)) := by
  let r : ℝ → ℝ := fun s ↦ (contNormSq xL xR (fun x ↦ (σ x / c x) * dt u x s) +
    contBT αL βL αR βR xL xR u s) / (2 * contEnergy xL xR c u s)
  have hbdd : BddBelow (r '' Set.Icc 0 t) := ⟨0, fun _ ⟨s, _, hs⟩ ↦ hs ▸ div_nonneg
    (add_nonneg (contNormSq_nonneg hx.le _) (contBT_nonneg hαβ xL xR u s))
    (mul_nonneg two_pos.le (contEnergy_nonneg hx.le c u s))⟩
  refine cont_sqrt_energy_bound_of_rate hx hu hc_cont hc_ne hσ_cont hwave hbc hαβ ht
    fun s hs ↦ ?_
  rcases eq_or_lt_of_le (contEnergy_nonneg hx.le c u s) with hE0 | hE_pos
  · rw [← hE0, mul_zero]; exact add_nonneg (contNormSq_nonneg hx.le _) (contBT_nonneg hαβ xL xR u s)
  · linarith [(le_div_iff₀ (mul_pos two_pos hE_pos)).mp (csInf_le hbdd (mem_image_of_mem r hs))]

end Papers.arxiv_2603_17014
