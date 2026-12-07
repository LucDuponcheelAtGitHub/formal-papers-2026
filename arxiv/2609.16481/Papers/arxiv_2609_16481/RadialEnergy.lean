module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Energy Identity and Obstruction to One-Dimensional Reconstruction

Formalization of Section 5 (*Radial energy identity and obstruction to one-dimensional
reconstruction*) of Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal
problems for singular weighted Sturm--Liouville equations: variational selection and spectral
matching* (`arXiv:2609.16481v2`, `radial_inverse_nodal260916.tex`).

On an interval $I \Subset (0, R)$ where $U$ solves
$-U'' - \frac{n - 1}{r} U' + q_0(r) U + \eta |U|^{2 p^\dagger - 2} U = \lambda U$
with $p^\dagger = p / (p - 1)$ ($p > 1$) and $q_0 \in W^{1,1}_{\mathrm{loc}}(I)$, the radial energy
$\mathcal E_U(r) = \frac{1}{2} U'(r)^2 + \frac{\lambda - q_0(r)}{2} U(r)^2
  - \frac{\eta}{2 p^\dagger} |U(r)|^{2 p^\dagger}$
satisfies $\mathcal E_U'(r) = -\frac{n - 1}{r} U'(r)^2 - \frac{1}{2} q_0'(r) U(r)^2$ a.e. on $I$
and in integrated form on every compact $[a, b] \subseteq I$. When $q_0 \equiv c$ and $n > 1$,
$\mathcal E_U$ is antitone on $I$; by Picard--Lindelöf uniqueness, any nonconstant solution on
$(a, b) \subseteq (0, \infty)$ has nonvanishing derivative on every nontrivial subinterval and
isolated critical points, so $\mathcal E_U$ is strictly decreasing and admits no closed orbit.

## Main declarations

- **Conjugate exponent**: `conjugateExp`, `conjugateExp_def`, `conjugateExp_pos`,
  `one_lt_conjugateExp`, `two_lt_two_mul_conjugateExp`, `two_mul_conjugateExp_sub_two_mul_eq`.
- **Power-law calculus**: `hasDerivAt_abs_rpow_of_one_lt`, `hasDerivAt_comp_abs_rpow_of_one_lt`,
  `lipschitzOnWith_abs_rpow_closedBall`, `hasDerivAt_abs_rpow_mul_self`,
  `lipschitzOnWith_abs_rpow_mul_self_closedBall`.
- **Local Sobolev & solutions**: `IsLocalW11On`, `IsLocalW11On.hasWeakLineDerivOn_Ioo`,
  `IsLocalW11On.exists_w1p_Ioo`, `isLocalW11On_of_hasWeakLineDerivOn_Ioo`, `radialCriticalAccel`,
  `IsRadialCriticalSolOn`, `IsClassicalRadialCriticalSolOn`,
  `IsClassicalRadialCriticalSolOn.to_isRadialCriticalSolOn`,
  `IsRadialCriticalSolOn.to_isClassicalRadialCriticalSolOn_of_isOpen`.
- **Radial energy & balance laws**: `radialEnergy`, `hasDerivAt_radialEnergy_at`,
  `IsRadialCriticalSolOn.ae_hasDerivAt_radialEnergy`,
  `IsRadialCriticalSolOn.absolutelyContinuousOnInterval_radialEnergy`,
  `IsRadialCriticalSolOn.integral_energy_balance`,
  `IsClassicalRadialCriticalSolOn.hasDerivAt_radialEnergy_const`,
  `IsClassicalRadialCriticalSolOn.radialEnergy_deriv_nonpos_const`,
  `IsClassicalRadialCriticalSolOn.integral_energy_dissipation_const`.
- **Phase-plane obstruction & witnesses**:
  `IsClassicalRadialCriticalSolOn.antitoneOn_radialEnergy`,
  `IsClassicalRadialCriticalSolOn.radialEnergy_lt_of_not_const_on_Icc`,
  `IsClassicalRadialCriticalSolOn.radialEnergy_lt_of_not_const_on_Ioo`,
  `IsClassicalRadialCriticalSolOn.eq_const_of_deriv_eq_zero_on_Ioo`,
  `IsClassicalRadialCriticalSolOn.exists_deriv_ne_zero_on_Ioo`,
  `IsClassicalRadialCriticalSolOn.strictAntiOn_radialEnergy`,
  `IsRadialCriticalSolOn.strictAntiOn_radialEnergy`,
  `IsClassicalRadialCriticalSolOn.phase_pair_ne_of_lt`,
  `IsClassicalRadialCriticalSolOn.critical_points_isolated`, `example_radialCriticalSol_inv`,
  `example_radialCriticalSol_nonconst_potential`, `not_isClassicalRadialCriticalSolOn_const_one`.

## Source correspondence

`radial_inverse_nodal260916.tex` (`arXiv:2609.16481v2`), Section 5
(`\label{sec:energy}`, lines 1844--1906): `\label{eq:energy-equation}` (`IsLocalW11On`,
`radialCriticalAccel`, `IsRadialCriticalSolOn`, `IsClassicalRadialCriticalSolOn`),
`\label{eq:energy-def}` (`radialEnergy`), and `\label{cor:phase-obstruction}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2609_16481

/-! ### 1. Conjugate Exponent -/

section ConjugateExp

/-- The Hölder conjugate exponent `p† = p / (p - 1)` of `p : ℝ`. -/
noncomputable def conjugateExp (p : ℝ) : ℝ := p / (p - 1)

/-- Definitional unfolding of `conjugateExp`. -/
theorem conjugateExp_def (p : ℝ) : conjugateExp p = p / (p - 1) := rfl

/-- Identification with Mathlib's `Real.conjExponent`. -/
theorem conjugateExp_eq_conjExponent (p : ℝ) : conjugateExp p = Real.conjExponent p := rfl

/-- Decomposition `p / (p - 1) = 1 + 1 / (p - 1)` for `p ≠ 1`. -/
theorem conjugateExp_eq_one_add {p : ℝ} (hp : p ≠ 1) : conjugateExp p = 1 + 1 / (p - 1) := by
  rw [conjugateExp_def]; have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp; field_simp [hp1]; ring

@[simp]
theorem conjugateExp_pos {p : ℝ} (hp : 1 < p) : 0 < conjugateExp p := by
  rw [conjugateExp_def]; have : 0 < p - 1 := sub_pos.mpr hp; positivity

@[simp]
theorem one_lt_conjugateExp {p : ℝ} (hp : 1 < p) : 1 < conjugateExp p := by
  rw [conjugateExp_eq_one_add hp.ne']; linarith [one_div_pos.mpr (sub_pos.mpr hp)]

/-- Strictly super-quadratic inequality `2 < 2 p†` for `1 < p`. -/
theorem two_lt_two_mul_conjugateExp {p : ℝ} (hp : 1 < p) : 2 < 2 * conjugateExp p := by
  linarith [one_lt_conjugateExp hp]

@[simp]
theorem one_lt_two_mul_conjugateExp {p : ℝ} (hp : 1 < p) : 1 < 2 * conjugateExp p := by
  linarith [two_lt_two_mul_conjugateExp hp]

/-- Positivity of the nonlinearity exponent `2 p† - 2` for `1 < p`. -/
theorem two_mul_conjugateExp_sub_two_pos {p : ℝ} (hp : 1 < p) : 0 < 2 * conjugateExp p - 2 := by
  linarith [two_lt_two_mul_conjugateExp hp]

/-- Explicit value `2 p† - 2 = 2 / (p - 1)` for `p ≠ 1`. -/
theorem two_mul_conjugateExp_sub_two_eq {p : ℝ} (hp : p ≠ 1) :
    2 * conjugateExp p - 2 = 2 / (p - 1) := by
  rw [conjugateExp_eq_one_add hp]; ring

@[simp]
theorem two_mul_conjugateExp_sub_two_mul_eq {p : ℝ} (hp : p ≠ 1) :
    (2 * conjugateExp p - 2) * p = 2 * conjugateExp p := by
  rw [conjugateExp_def]; have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp; field_simp [hp1]; ring

/-- The reciprocal relation `1 / p + 1 / p† = 1` for `p ≠ 0, 1`. -/
theorem conjugateExp_holder {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    1 / p + 1 / conjugateExp p = 1 := by
  rw [conjugateExp_def]; have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1; field_simp [hp0, hp1']; ring

/-- Involution `(p†)† = p` for `p ≠ 1`. -/
theorem conjugateExp_involutive {p : ℝ} (hp : p ≠ 1) : conjugateExp (conjugateExp p) = p := by
  rw [conjugateExp_def, conjugateExp_def]; have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  field_simp [hp1]; ring

end ConjugateExp

/-! ### 2. Differentiability and Local Lipschitz Bounds for `|x|^α` and `|x|^α x` -/

section AbsPowerCalculus

/-- For `1 < α`, the map `t ↦ |t| ^ α` is everywhere differentiable on `ℝ` (including at `0`)
with derivative `α * |x| ^ (α - 2) * x`. -/
theorem hasDerivAt_abs_rpow_of_one_lt (x : ℝ) {α : ℝ} (hα : 1 < α) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ α) (α * |x| ^ (α - 2) * x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ((Real.hasDerivAt_rpow_const (p := α) (Or.inl (abs_pos.mpr hx.ne).ne')).comp x
      (hasDerivAt_abs_neg hx)).congr_deriv ?_
    have hsub : |x| ^ (α - 1) = |x| ^ (α - 2) * |x| := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx.ne).ne']; ring_nf
    rw [hsub, abs_of_neg hx]; ring
  · simp only [abs_zero, mul_zero]; rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    have hlo : (fun h : ℝ ↦ |h| ^ (α - 1)) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_const_iff (one_ne_zero' ℝ)).mpr <| by
        simpa [Real.zero_rpow hα1.ne'] using
          (continuous_abs.rpow_const fun _ ↦ Or.inr hα1.le).tendsto 0
    have hbig : (fun h : ℝ ↦ |h|) =O[𝓝 0] (fun h : ℝ ↦ h) :=
      Asymptotics.isBigO_iff.mpr ⟨1, by simp⟩
    refine (hlo.mul_isBigO hbig).congr' ?_ (Eventually.of_forall fun h ↦ one_mul h)
    filter_upwards with h
    simp only [zero_add, abs_zero, Real.zero_rpow hα0, sub_zero, smul_eq_mul, mul_zero]
    rcases eq_or_ne h 0 with rfl | hh
    · simp [Real.zero_rpow hα0]
    · rw [← Real.rpow_add_one (abs_pos.mpr hh).ne']; ring_nf
  · refine ((Real.hasDerivAt_rpow_const (p := α) (Or.inl (abs_pos.mpr hx.ne').ne')).comp x
      (hasDerivAt_abs_pos hx)).congr_deriv ?_
    have hsub : |x| ^ (α - 1) = |x| ^ (α - 2) * |x| := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx.ne').ne']; ring_nf
    rw [hsub, abs_of_pos hx]; ring

/-- Chain rule for `t ↦ |f t| ^ α` when `1 < α`. -/
theorem hasDerivAt_comp_abs_rpow_of_one_lt {f : ℝ → ℝ} {f' r α : ℝ}
    (hf : HasDerivAt f f' r) (hα : 1 < α) :
    HasDerivAt (fun t ↦ |f t| ^ α) (α * |f r| ^ (α - 2) * f r * f') r :=
  (hasDerivAt_abs_rpow_of_one_lt (f r) hα).comp r hf

/-- For `1 < α`, the map `x ↦ |x| ^ α` is Lipschitz on `closedBall 0 M` for `0 ≤ M`. -/
theorem lipschitzOnWith_abs_rpow_closedBall {α : ℝ} (hα : 1 < α) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzOnWith (NNReal.mk (α * M ^ (α - 1)) (by positivity))
      (fun x : ℝ ↦ |x| ^ α) (Metric.closedBall 0 M) := by
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  refine (convex_closedBall (0 : ℝ) M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_abs_rpow_of_one_lt x hα).hasDerivWithinAt) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hα0, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [abs_zero, mul_zero]; positivity
  · have hmul : |x| ^ (α - 2) * |x| = |x| ^ (α - 1) := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx0).ne']; ring_nf
    rw [mul_assoc, hmul]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hx (sub_nonneg.mpr hα.le))
      hα0

/-- For `0 < α`, the map `t ↦ |t| ^ α * t` is everywhere differentiable on `ℝ` (including at `0`)
with derivative `(α + 1) * |x| ^ α`. -/
theorem hasDerivAt_abs_rpow_mul_self (x : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ α * t) ((α + 1) * |x| ^ α) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (((Real.hasDerivAt_rpow_const (p := α) (Or.inl (abs_pos.mpr hx.ne).ne')).comp x
      (hasDerivAt_abs_neg hx)).fun_mul (hasDerivAt_id x)).congr_deriv ?_
    have hsub : |x| ^ (α - 1) * |x| = |x| ^ α := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx.ne).ne']; ring_nf
    calc α * |x| ^ (α - 1) * (-1) * x + |x| ^ α * 1
        = α * (|x| ^ (α - 1) * (-x)) + |x| ^ α := by ring
      _ = α * (|x| ^ (α - 1) * |x|) + |x| ^ α := by rw [← abs_of_neg hx]
      _ = (α + 1) * |x| ^ α := by rw [hsub]; ring
  · simp only [abs_zero, Real.zero_rpow hα.ne', mul_zero]; rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hlo : (fun h : ℝ ↦ |h| ^ α) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_const_iff (one_ne_zero' ℝ)).mpr <| by
        simpa [Real.zero_rpow hα.ne'] using
          (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).tendsto 0
    simpa [Real.zero_rpow hα.ne'] using hlo.mul_isBigO (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) _)
  · refine (((Real.hasDerivAt_rpow_const (p := α) (Or.inl (abs_pos.mpr hx.ne').ne')).comp x
      (hasDerivAt_abs_pos hx)).fun_mul (hasDerivAt_id x)).congr_deriv ?_
    have hsub : |x| ^ (α - 1) * |x| = |x| ^ α := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx.ne').ne']; ring_nf
    calc α * |x| ^ (α - 1) * 1 * x + |x| ^ α * 1
        = α * (|x| ^ (α - 1) * |x|) + |x| ^ α := by rw [abs_of_pos hx]; ring
      _ = (α + 1) * |x| ^ α := by rw [hsub]; ring

/-- For `0 < α`, the map `x ↦ |x| ^ α * x` is Lipschitz on `closedBall 0 M` for `0 ≤ M`. -/
theorem lipschitzOnWith_abs_rpow_mul_self_closedBall {α : ℝ} (hα : 0 < α) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzOnWith (NNReal.mk ((α + 1) * M ^ α) (by positivity))
      (fun x : ℝ ↦ |x| ^ α * x) (Metric.closedBall 0 M) := by
  have hα1 : 0 ≤ α + 1 := by linarith
  refine (convex_closedBall (0 : ℝ) M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_abs_rpow_mul_self x hα).hasDerivWithinAt) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hα1, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hx hα.le) hα1

end AbsPowerCalculus

/-! ### 3. Local `W^{1,1}` Functions and Radial Critical Equation Predicates -/

section SolutionPredicates

/-- A pair `(f, f')` belongs to `W^{1,1}_{loc}(I)` if `f` is continuous on `I`,
absolutely continuous on every compact subinterval `uIcc a b ⊆ I`, and has derivative `f' r`
at Lebesgue-almost every `r ∈ I`. -/
def IsLocalW11On (f f' : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContinuousOn f I ∧
  (∀ a b : ℝ, uIcc a b ⊆ I → AbsolutelyContinuousOnInterval f a b) ∧
  (∀ᵐ r, r ∈ I → HasDerivAt f (f' r) r)

/-- Definitional unfolding of `IsLocalW11On`. -/
theorem isLocalW11On_def (f f' : ℝ → ℝ) (I : Set ℝ) :
    IsLocalW11On f f' I =
      (ContinuousOn f I ∧
        (∀ a b : ℝ, uIcc a b ⊆ I → AbsolutelyContinuousOnInterval f a b) ∧
        (∀ᵐ r, r ∈ I → HasDerivAt f (f' r) r)) := rfl

@[grind =]
theorem isLocalW11On_iff {f f' : ℝ → ℝ} {I : Set ℝ} :
    IsLocalW11On f f' I ↔
      ContinuousOn f I ∧
      (∀ a b : ℝ, uIcc a b ⊆ I → AbsolutelyContinuousOnInterval f a b) ∧
      (∀ᵐ r, r ∈ I → HasDerivAt f (f' r) r) := Iff.rfl

section IsLocalW11OnAPI

variable {f f' : ℝ → ℝ} {I J : Set ℝ}

/-- Continuity on `I` of a `W^{1,1}_{loc}(I)` function. -/
theorem IsLocalW11On.continuousOn (h : IsLocalW11On f f' I) : ContinuousOn f I := h.1

/-- Local absolute continuity on any compact subinterval `uIcc a b ⊆ I`. -/
theorem IsLocalW11On.absolutelyContinuousOnInterval (h : IsLocalW11On f f' I)
    {a b : ℝ} (hab : uIcc a b ⊆ I) : AbsolutelyContinuousOnInterval f a b := h.2.1 a b hab

/-- Almost-everywhere differentiability on `I` with derivative `f'`. -/
theorem IsLocalW11On.ae_hasDerivAt (h : IsLocalW11On f f' I) :
    ∀ᵐ r, r ∈ I → HasDerivAt f (f' r) r := h.2.2

/-- Restriction of `IsLocalW11On` to a subset `J ⊆ I`. -/
theorem IsLocalW11On.mono (h : IsLocalW11On f f' I) (hJI : J ⊆ I) : IsLocalW11On f f' J :=
  ⟨h.continuousOn.mono hJI, fun _ _ hab ↦ h.absolutelyContinuousOnInterval (hab.trans hJI),
    h.ae_hasDerivAt.mono fun _ hr hmem ↦ hr (hJI hmem)⟩

/-- Interval integrability of the weak derivative `f'` on any `uIcc a b ⊆ I`. -/
theorem IsLocalW11On.intervalIntegrable (h : IsLocalW11On f f' I)
    {a b : ℝ} (hab : uIcc a b ⊆ I) : IntervalIntegrable f' volume a b :=
  (h.absolutelyContinuousOnInterval hab).intervalIntegrable_of_ae_hasDerivAt <|
    h.ae_hasDerivAt.mono fun _ hr hmem ↦ hr (hab (uIoc_subset_uIcc hmem))

/-- Fundamental theorem of calculus for `IsLocalW11On` on any `uIcc a b ⊆ I`. -/
theorem IsLocalW11On.integral_eq_sub (h : IsLocalW11On f f' I)
    {a b : ℝ} (hab : uIcc a b ⊆ I) : ∫ r in a..b, f' r = f b - f a :=
  (h.absolutelyContinuousOnInterval hab).integral_eq_sub_of_ae_hasDerivAt <|
    h.ae_hasDerivAt.mono fun _ hr hmem ↦ hr (hab (uIoc_subset_uIcc hmem))

/-- Any constant function belongs to `W^{1,1}_{loc}(I)` with zero derivative. -/
theorem isLocalW11On_const (c : ℝ) (I : Set ℝ) : IsLocalW11On (fun _ ↦ c) (fun _ ↦ 0) I :=
  ⟨continuousOn_const,
    fun _ _ _ ↦ (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval,
    Eventually.of_forall fun r _ ↦ hasDerivAt_const r c⟩

/-- Any function on `I` that is pointwise differentiable with continuous derivative belongs to
`W^{1,1}_{loc}(I)`. -/
theorem isLocalW11On_of_hasDerivAt_continuousOn {f f' : ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ r ∈ I, HasDerivAt f (f' r) r) (hf' : ContinuousOn f' I) : IsLocalW11On f f' I := by
  have hf_cont : ContinuousOn f I := fun r hr ↦ (hf r hr).continuousAt.continuousWithinAt
  refine ⟨hf_cont, fun a b hab ↦ ?_, Eventually.of_forall hf⟩
  have hsub : Ioo (min a b) (max a b) ⊆ I :=
    Ioo_subset_Icc_self.trans (by simpa only [uIcc] using hab)
  exact (hf_cont.mono hab).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (s := ∅) countable_empty (fun r hr ↦ hf r (hsub hr.1)) ((hf'.mono hab).intervalIntegrable)

private lemma IsLocalW11On.deriv_ae_eq_Ioo (h : IsLocalW11On f f' I) {a b : ℝ}
    (hsub : Icc a b ⊆ I) : deriv f =ᵐ[volume.restrict (Ioo a b)] f' := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h.ae_hasDerivAt] with r hr hmem
  exact (hr (hsub (Ioo_subset_Icc_self hmem))).deriv

/-- Bridge to `TauCeti.HasWeakLineDerivOn`: a `W^{1,1}_{loc}(I)` pair `(f, f')` has weak
derivative `f'` on every open interval `(a, b)` with `[a, b] ⊆ I`. -/
theorem IsLocalW11On.hasWeakLineDerivOn_Ioo (h : IsLocalW11On f f' I) {a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ I) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1 :=
  (h.absolutelyContinuousOnInterval (uIcc_of_le hab.le ▸ hsub)).hasWeakLineDerivOn.congr_ae_deriv
    (h.deriv_ae_eq_Ioo hsub)

/-- Bridge to `TauCeti.W1p`: on every open interval `(a, b)` with `[a, b] ⊆ I`, a
`W^{1,1}_{loc}(I)` pair `(f, f')` represents an element of `W^{1,1}(a, b)`. -/
theorem IsLocalW11On.exists_w1p_Ioo (h : IsLocalW11On f f' I) {a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ I) :
    ∃ u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo a b)] f ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo a b)] f' := by
  have hac := h.absolutelyContinuousOnInterval (uIcc_of_le hab.le ▸ hsub)
  have hmem : MemLp (deriv f) 1 (volume.restrict (Ioo a b)) :=
    memLp_one_iff_integrable.2
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hac.intervalIntegrable_deriv)
  obtain ⟨u, hu_val, hu_grad⟩ := hac.exists_w1p_value_gradient_ae_eq hmem
  exact ⟨u, hu_val, hu_grad.trans (h.deriv_ae_eq_Ioo hsub)⟩

/-- Conversely, any continuous function on an open interval `(a, b)` possessing a weak derivative
`f'` on `(a, b)` in the sense of `TauCeti.HasWeakLineDerivOn` belongs to `W^{1,1}_{loc}(a, b)`. -/
theorem isLocalW11On_of_hasWeakLineDerivOn_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf_cont : ContinuousOn f (Ioo a b))
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) :
    IsLocalW11On f f' (Ioo a b) := by
  refine ⟨hf_cont, fun c d hcd ↦ ?_, ?_⟩
  · wlog hle : c ≤ d generalizing c d
    · exact (this d c (uIcc_comm c d ▸ hcd) (le_of_not_ge hle)).symm
    rw [uIcc_of_le hle] at hcd
    have hf'_int : IntegrableOn f' (Ioo c d) :=
      (hw.locallyIntegrableOn_deriv.integrableOn_compact_subset hcd isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    exact (hw.mono (Ω' := ⟨Ioo c d, isOpen_Ioo⟩)
      (Ioo_subset_Icc_self.trans hcd)).absolutelyContinuousOnInterval
      hf'_int (hf_cont.mono hcd) EventuallyEq.rfl hle
  · filter_upwards [hw.ae_hasDerivAt hf_cont EventuallyEq.rfl hab.le] with r hr hmem
    exact hr (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hmem)

end IsLocalW11OnAPI

/-- The right-hand side `U''` of the radial critical equation
`-U'' - ((n - 1) / r) U' + q₀(r) U + η |U|^(2 p† - 2) U = λ U`. -/
noncomputable def radialCriticalAccel (n : ℕ) (p lam η : ℝ) (q₀ U U' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(((n : ℝ) - 1) / r) * U' r + (q₀ r - lam) * U r + η * |U r| ^ (2 * conjugateExp p - 2) * U r

/-- Function-level unfolding of `radialCriticalAccel`. -/
theorem radialCriticalAccel_def (n : ℕ) (p lam η : ℝ) (q₀ U U' : ℝ → ℝ) :
    radialCriticalAccel n p lam η q₀ U U' = fun r ↦
      -(((n : ℝ) - 1) / r) * U' r + (q₀ r - lam) * U r +
        η * |U r| ^ (2 * conjugateExp p - 2) * U r := rfl

@[simp, grind =]
theorem radialCriticalAccel_apply (n : ℕ) (p lam η : ℝ) (q₀ U U' : ℝ → ℝ) (r : ℝ) :
    radialCriticalAccel n p lam η q₀ U U' r =
      -(((n : ℝ) - 1) / r) * U' r + (q₀ r - lam) * U r +
        η * |U r| ^ (2 * conjugateExp p - 2) * U r := rfl

/-- Equivalence between `-U'' - ((n - 1) / r) U' + q₀(r) U + η |U|^(2 p† - 2) U = λ U`
and `U'' = radialCriticalAccel n p lam η q₀ U U' r`. -/
theorem radialCriticalAccel_eq_iff {n : ℕ} {p lam η : ℝ} {q₀ U U' : ℝ → ℝ} {r U'' : ℝ} :
    -U'' - (((n : ℝ) - 1) / r) * U' r + q₀ r * U r +
        η * |U r| ^ (2 * conjugateExp p - 2) * U r = lam * U r ↔
      U'' = radialCriticalAccel n p lam η q₀ U U' r := by
  rw [radialCriticalAccel_apply]; constructor <;> intro h <;> linarith

/-- A pair `(U, U')` is a `W^{1,1}_{loc}(I)` solution of the radial critical equation
`-U'' - ((n - 1) / r) U' + q₀(r) U + η |U|^(2 p† - 2) U = λ U` on `I ⊆ (0, ∞)` if
`q₀ ∈ W^{1,1}_{loc}(I)` with weak derivative `q₀'`, `U` has pointwise derivative `U'` on `I`,
and `U' ∈ W^{1,1}_{loc}(I)` with a.e. derivative given by the radial critical equation. -/
def IsRadialCriticalSolOn (n : ℕ) (p lam η : ℝ) (q₀ q₀' : ℝ → ℝ) (I : Set ℝ)
    (U U' : ℝ → ℝ) : Prop :=
  I ⊆ Ioi 0 ∧ IsLocalW11On q₀ q₀' I ∧ (∀ r ∈ I, HasDerivAt U (U' r) r) ∧
    IsLocalW11On U' (radialCriticalAccel n p lam η q₀ U U') I

/-- Definitional unfolding of `IsRadialCriticalSolOn`. -/
theorem isRadialCriticalSolOn_def (n : ℕ) (p lam η : ℝ) (q₀ q₀' : ℝ → ℝ) (I : Set ℝ)
    (U U' : ℝ → ℝ) :
    IsRadialCriticalSolOn n p lam η q₀ q₀' I U U' =
      (I ⊆ Ioi 0 ∧ IsLocalW11On q₀ q₀' I ∧ (∀ r ∈ I, HasDerivAt U (U' r) r) ∧
        IsLocalW11On U' (radialCriticalAccel n p lam η q₀ U U') I) := rfl

@[grind =]
theorem isRadialCriticalSolOn_iff {n : ℕ} {p lam η : ℝ} {q₀ q₀' : ℝ → ℝ} {I : Set ℝ}
    {U U' : ℝ → ℝ} :
    IsRadialCriticalSolOn n p lam η q₀ q₀' I U U' ↔
      I ⊆ Ioi 0 ∧ IsLocalW11On q₀ q₀' I ∧ (∀ r ∈ I, HasDerivAt U (U' r) r) ∧
        IsLocalW11On U' (radialCriticalAccel n p lam η q₀ U U') I := Iff.rfl

/-- Classical pointwise solution predicate for the radial critical equation on `I ⊆ (0, ∞)`. -/
def IsClassicalRadialCriticalSolOn (n : ℕ) (p lam η : ℝ) (q₀ : ℝ → ℝ) (I : Set ℝ)
    (U U' : ℝ → ℝ) : Prop :=
  I ⊆ Ioi 0 ∧
  ∀ r ∈ I, HasDerivAt U (U' r) r ∧ HasDerivAt U' (radialCriticalAccel n p lam η q₀ U U' r) r

/-- Definitional unfolding of `IsClassicalRadialCriticalSolOn`. -/
theorem isClassicalRadialCriticalSolOn_def (n : ℕ) (p lam η : ℝ) (q₀ : ℝ → ℝ) (I : Set ℝ)
    (U U' : ℝ → ℝ) :
    IsClassicalRadialCriticalSolOn n p lam η q₀ I U U' =
      (I ⊆ Ioi 0 ∧ ∀ r ∈ I,
        HasDerivAt U (U' r) r ∧ HasDerivAt U' (radialCriticalAccel n p lam η q₀ U U' r) r) := rfl

@[grind =]
theorem isClassicalRadialCriticalSolOn_iff {n : ℕ} {p lam η : ℝ} {q₀ : ℝ → ℝ} {I : Set ℝ}
    {U U' : ℝ → ℝ} :
    IsClassicalRadialCriticalSolOn n p lam η q₀ I U U' ↔
      I ⊆ Ioi 0 ∧ ∀ r ∈ I,
        HasDerivAt U (U' r) r ∧ HasDerivAt U' (radialCriticalAccel n p lam η q₀ U U' r) r :=
  Iff.rfl

section SolAPI

variable {n : ℕ} {p lam η c : ℝ} {q₀ q₀' U U' : ℝ → ℝ} {I J : Set ℝ}

/-- Domain positivity `I ⊆ (0, ∞)` from `IsRadialCriticalSolOn`. -/
theorem IsRadialCriticalSolOn.subset_Ioi (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') :
    I ⊆ Ioi 0 := h.1

/-- Local `W^{1,1}` potential property from `IsRadialCriticalSolOn`. -/
theorem IsRadialCriticalSolOn.isLocalW11On_potential
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') : IsLocalW11On q₀ q₀' I := h.2.1

/-- Pointwise differentiability of `U` on `I` from `IsRadialCriticalSolOn`. -/
theorem IsRadialCriticalSolOn.hasDerivAt_sol (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U')
    {r : ℝ} (hr : r ∈ I) : HasDerivAt U (U' r) r := h.2.2.1 r hr

/-- Local `W^{1,1}` regularity of `U'` from `IsRadialCriticalSolOn`. -/
theorem IsRadialCriticalSolOn.isLocalW11On_deriv
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') :
    IsLocalW11On U' (radialCriticalAccel n p lam η q₀ U U') I := h.2.2.2

/-- Continuity of `U` on `I` from `IsRadialCriticalSolOn`. -/
theorem IsRadialCriticalSolOn.continuousOn_sol
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') : ContinuousOn U I :=
  fun _ hr ↦ (h.hasDerivAt_sol hr).continuousAt.continuousWithinAt

/-- Continuity of `U'` on `I` from `IsRadialCriticalSolOn`. -/
theorem IsRadialCriticalSolOn.continuousOn_deriv
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') : ContinuousOn U' I :=
  h.isLocalW11On_deriv.continuousOn

/-- Local absolute continuity of `U` on compact subintervals of `I`. -/
theorem IsRadialCriticalSolOn.absolutelyContinuousOnInterval_sol
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') {a b : ℝ} (hab : uIcc a b ⊆ I) :
    AbsolutelyContinuousOnInterval U a b :=
  (h.continuousOn_sol.mono hab).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (s := ∅) countable_empty (fun _ hr ↦ h.hasDerivAt_sol ((Ioo_subset_Icc_self.trans hab) hr.1))
    ((h.continuousOn_deriv.mono hab).intervalIntegrable)

/-- Restriction of `IsRadialCriticalSolOn` to a subset `J ⊆ I`. -/
theorem IsRadialCriticalSolOn.mono (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U')
    (hJI : J ⊆ I) : IsRadialCriticalSolOn n p lam η q₀ q₀' J U U' :=
  ⟨hJI.trans h.subset_Ioi, h.isLocalW11On_potential.mono hJI,
    fun _ hr ↦ h.hasDerivAt_sol (hJI hr), h.isLocalW11On_deriv.mono hJI⟩

/-- Domain positivity `I ⊆ (0, ∞)` from `IsClassicalRadialCriticalSolOn`. -/
theorem IsClassicalRadialCriticalSolOn.subset_Ioi
    (h : IsClassicalRadialCriticalSolOn n p lam η q₀ I U U') : I ⊆ Ioi 0 := h.1

/-- Pointwise differentiability of `U` on `I` from `IsClassicalRadialCriticalSolOn`. -/
theorem IsClassicalRadialCriticalSolOn.hasDerivAt_sol
    (h : IsClassicalRadialCriticalSolOn n p lam η q₀ I U U') {r : ℝ} (hr : r ∈ I) :
    HasDerivAt U (U' r) r := (h.2 r hr).1

/-- Pointwise differentiability of `U'` on `I` from `IsClassicalRadialCriticalSolOn`. -/
theorem IsClassicalRadialCriticalSolOn.hasDerivAt_deriv
    (h : IsClassicalRadialCriticalSolOn n p lam η q₀ I U U') {r : ℝ} (hr : r ∈ I) :
    HasDerivAt U' (radialCriticalAccel n p lam η q₀ U U' r) r := (h.2 r hr).2

/-- Continuity of `U` on `I` from `IsClassicalRadialCriticalSolOn`. -/
theorem IsClassicalRadialCriticalSolOn.continuousOn_sol
    (h : IsClassicalRadialCriticalSolOn n p lam η q₀ I U U') : ContinuousOn U I :=
  fun _ hr ↦ (h.hasDerivAt_sol hr).continuousAt.continuousWithinAt

/-- Continuity of `U'` on `I` from `IsClassicalRadialCriticalSolOn`. -/
theorem IsClassicalRadialCriticalSolOn.continuousOn_deriv
    (h : IsClassicalRadialCriticalSolOn n p lam η q₀ I U U') : ContinuousOn U' I :=
  fun _ hr ↦ (h.hasDerivAt_deriv hr).continuousAt.continuousWithinAt

/-- Restriction of `IsClassicalRadialCriticalSolOn` to a subset `J ⊆ I`. -/
theorem IsClassicalRadialCriticalSolOn.mono
    (h : IsClassicalRadialCriticalSolOn n p lam η q₀ I U U') (hJI : J ⊆ I) :
    IsClassicalRadialCriticalSolOn n p lam η q₀ J U U' :=
  ⟨hJI.trans h.subset_Ioi, fun r hr ↦ h.2 r (hJI hr)⟩

private lemma continuousOn_radialCriticalAccel {n : ℕ} {p lam η : ℝ} {q₀ U U' : ℝ → ℝ}
    {I : Set ℝ} (hp : 1 < p) (hI : I ⊆ Ioi 0) (hq₀ : ContinuousOn q₀ I)
    (hU : ContinuousOn U I) (hU' : ContinuousOn U' I) :
    ContinuousOn (radialCriticalAccel n p lam η q₀ U U') I := by
  have hα : 0 ≤ 2 * conjugateExp p - 2 := (two_mul_conjugateExp_sub_two_pos hp).le
  rw [radialCriticalAccel_def]
  refine (((continuousOn_const.div continuousOn_id fun r hr ↦ (hI hr).ne').neg.mul hU').add
    ((hq₀.sub continuousOn_const).mul hU)).add ?_
  exact (continuousOn_const.mul ((continuous_abs.continuousOn.comp hU (mapsTo_univ _ _)).rpow_const
    fun _ _ ↦ Or.inr hα)).mul hU

/-- Every classical solution with `1 < p` and `q₀ ∈ W^{1,1}_{loc}(I)` is an
`IsRadialCriticalSolOn`. -/
theorem IsClassicalRadialCriticalSolOn.to_isRadialCriticalSolOn
    (h : IsClassicalRadialCriticalSolOn n p lam η q₀ I U U') (hp : 1 < p)
    (hq₀ : IsLocalW11On q₀ q₀' I) : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U' :=
  ⟨h.subset_Ioi, hq₀, fun _ hr ↦ h.hasDerivAt_sol hr,
    isLocalW11On_of_hasDerivAt_continuousOn (fun _ hr ↦ h.hasDerivAt_deriv hr)
      (continuousOn_radialCriticalAccel hp h.subset_Ioi hq₀.continuousOn
        h.continuousOn_sol h.continuousOn_deriv)⟩

/-- Specialization of `to_isRadialCriticalSolOn` to a constant potential `q₀ ≡ c`. -/
theorem IsClassicalRadialCriticalSolOn.to_isRadialCriticalSolOn_const
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) I U U') (hp : 1 < p) :
    IsRadialCriticalSolOn n p lam η (fun _ ↦ c) (fun _ ↦ 0) I U U' :=
  h.to_isRadialCriticalSolOn hp (isLocalW11On_const c I)

/-- Regularity bootstrap: on an open set `I ⊆ (0, ∞)` with `1 < p`, every `W^{1,1}_{loc}`
solution is automatically a classical pointwise solution. -/
theorem IsRadialCriticalSolOn.to_isClassicalRadialCriticalSolOn_of_isOpen
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') (hI : IsOpen I) (hp : 1 < p) :
    IsClassicalRadialCriticalSolOn n p lam η q₀ I U U' := by
  refine ⟨h.subset_Ioi, fun r hr ↦ ⟨h.hasDerivAt_sol hr, ?_⟩⟩
  let F : ℝ → ℝ := radialCriticalAccel n p lam η q₀ U U'
  have hF : ContinuousOn F I := continuousOn_radialCriticalAccel hp h.subset_Ioi
    h.isLocalW11On_potential.continuousOn h.continuousOn_sol h.continuousOn_deriv
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hI r hr
  have hsub : Icc (r - ε / 2) (r + ε / 2) ⊆ I := fun s hs ↦ hb <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hint : IntervalIntegrable F volume (r - ε / 2) r :=
    ((hF.mono hsub).intervalIntegrable_of_Icc (by linarith)).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨by linarith, by linarith⟩))
  have hprim : HasDerivAt (fun t ↦ U' (r - ε / 2) + ∫ s in (r - ε / 2)..t, F s) (F r) r := by
    simpa using (intervalIntegral.integral_hasDerivAt_right hint
      ((hF.stronglyMeasurableAtFilter hI) r hr)
      (hF.continuousAt (hI.mem_nhds hr))).const_add (U' (r - ε / 2))
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : r - ε / 2 < r) (by linarith : r < r + ε / 2)]
    with t ht
  have ht_sub : uIcc (r - ε / 2) t ⊆ I := by
    rw [uIcc_of_le ht.1.le]; exact (Icc_subset_Icc_right ht.2.le).trans hsub
  linarith [h.isLocalW11On_deriv.integral_eq_sub ht_sub]

end SolAPI

end SolutionPredicates

/-! ### 4. Radial Energy and Energy Balance Laws -/

section EnergyIdentity

/-- The radial energy functional
`E_U(r) = (1/2) U'(r)^2 + ((λ - q₀(r)) / 2) U(r)^2 - (η / (2 p†)) |U(r)|^(2 p†)`. -/
noncomputable def radialEnergy (p lam η : ℝ) (q₀ U U' : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * U' r ^ 2 + ((lam - q₀ r) / 2) * U r ^ 2 -
    (η / (2 * conjugateExp p)) * |U r| ^ (2 * conjugateExp p)

/-- Function-level unfolding of `radialEnergy`. -/
theorem radialEnergy_def (p lam η : ℝ) (q₀ U U' : ℝ → ℝ) :
    radialEnergy p lam η q₀ U U' = fun r ↦
      (1 / 2 : ℝ) * U' r ^ 2 + ((lam - q₀ r) / 2) * U r ^ 2 -
        (η / (2 * conjugateExp p)) * |U r| ^ (2 * conjugateExp p) := rfl

@[simp, grind =]
theorem radialEnergy_apply (p lam η : ℝ) (q₀ U U' : ℝ → ℝ) (r : ℝ) :
    radialEnergy p lam η q₀ U U' r =
      (1 / 2 : ℝ) * U' r ^ 2 + ((lam - q₀ r) / 2) * U r ^ 2 -
        (η / (2 * conjugateExp p)) * |U r| ^ (2 * conjugateExp p) := rfl

/-- The radial energy of the zero profile vanishes when `1 < p`. -/
theorem radialEnergy_zero {p lam η : ℝ} (hp : 1 < p) (q₀ : ℝ → ℝ) (r : ℝ) :
    radialEnergy p lam η q₀ (fun _ ↦ 0) (fun _ ↦ 0) r = 0 := by
  have hα : (2 * conjugateExp p) ≠ 0 := (zero_lt_one.trans (one_lt_two_mul_conjugateExp hp)).ne'
  simp [radialEnergy_apply, hα]

/-- Pointwise radial energy derivative identity: at any point `r` where `U`, `U'`, and `q₀`
have derivatives `U' r`, `U''`, and `q₀'` satisfying
`-U'' - ((n - 1) / r) U' + q₀ U + η |U|^(2 p† - 2) U = λ U` with `1 < p`, the radial energy
has derivative `-((n - 1) / r) * U'(r)^2 - (1/2) q₀' U(r)^2` at `r`. -/
theorem hasDerivAt_radialEnergy_at {n : ℕ} {p lam η : ℝ} {q₀ U U' : ℝ → ℝ}
    {r U'' q₀'_val : ℝ} (hp : 1 < p) (hU : HasDerivAt U (U' r) r) (hU' : HasDerivAt U' U'' r)
    (hq₀ : HasDerivAt q₀ q₀'_val r)
    (heq : -U'' - (((n : ℝ) - 1) / r) * U' r + q₀ r * U r +
      η * |U r| ^ (2 * conjugateExp p - 2) * U r = lam * U r) :
    HasDerivAt (radialEnergy p lam η q₀ U U')
      (-(((n : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * q₀'_val * U r ^ 2) r := by
  have hα : 1 < 2 * conjugateExp p := one_lt_two_mul_conjugateExp hp
  have hα0 : 2 * conjugateExp p ≠ 0 := (zero_lt_one.trans hα).ne'
  have hcp0 : conjugateExp p ≠ 0 := (conjugateExp_pos hp).ne'
  have h1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * U' s ^ 2) (U' r * U'') r := by
    refine ((hU'.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
  have h2 : HasDerivAt (fun s ↦ ((lam - q₀ s) / 2) * U s ^ 2)
      (-(1 / 2 : ℝ) * q₀'_val * U r ^ 2 + (lam - q₀ r) * U r * U' r) r := by
    have hc : HasDerivAt (fun s ↦ (lam - q₀ s) / 2) (-q₀'_val / 2) r := by
      simpa using ((hasDerivAt_const r lam).fun_sub hq₀).div_const 2
    exact (hc.fun_mul (by simpa [Nat.cast_ofNat] using hU.fun_pow 2)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s ↦ (η / (2 * conjugateExp p)) * |U s| ^ (2 * conjugateExp p))
      (η * |U r| ^ (2 * conjugateExp p - 2) * U r * U' r) r :=
    ((hasDerivAt_comp_abs_rpow_of_one_lt hU hα).const_mul (η / (2 * conjugateExp p))).congr_deriv
      (by field_simp [hα0, hcp0])
  rw [radialEnergy_def]
  refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
  have heq' : U'' + (lam - q₀ r) * U r - η * |U r| ^ (2 * conjugateExp p - 2) * U r =
      -(((n : ℝ) - 1) / r) * U' r := by linarith
  calc U' r * U'' + (-(1 / 2 : ℝ) * q₀'_val * U r ^ 2 + (lam - q₀ r) * U r * U' r) -
        η * |U r| ^ (2 * conjugateExp p - 2) * U r * U' r
      = (U'' + (lam - q₀ r) * U r - η * |U r| ^ (2 * conjugateExp p - 2) * U r) * U' r -
          (1 / 2 : ℝ) * q₀'_val * U r ^ 2 := by ring
    _ = -(((n : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * q₀'_val * U r ^ 2 := by rw [heq']; ring

/-- Pointwise radial energy derivative identity phrased with `radialCriticalAccel`. -/
theorem hasDerivAt_radialEnergy_of_eq_accel {n : ℕ} {p lam η : ℝ} {q₀ U U' : ℝ → ℝ}
    {r q₀'_val : ℝ} (hp : 1 < p) (hU : HasDerivAt U (U' r) r)
    (hU' : HasDerivAt U' (radialCriticalAccel n p lam η q₀ U U' r) r)
    (hq₀ : HasDerivAt q₀ q₀'_val r) :
    HasDerivAt (radialEnergy p lam η q₀ U U')
      (-(((n : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * q₀'_val * U r ^ 2) r :=
  hasDerivAt_radialEnergy_at hp hU hU' hq₀ (radialCriticalAccel_eq_iff.mpr rfl)

section EnergyBalance

variable {n : ℕ} {p lam η c : ℝ} {q₀ q₀' U U' : ℝ → ℝ} {I : Set ℝ}

/-- For every `W^{1,1}_{loc}(I)` solution with `1 < p`, the radial energy satisfies the
dissipative balance law `E_U'(r) = -((n - 1) / r) U'(r)^2 - (1/2) q₀'(r) U(r)^2` almost
everywhere on `I`. -/
theorem IsRadialCriticalSolOn.ae_hasDerivAt_radialEnergy
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') (hp : 1 < p) :
    ∀ᵐ r, r ∈ I →
      HasDerivAt (radialEnergy p lam η q₀ U U')
        (-(((n : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * q₀' r * U r ^ 2) r := by
  filter_upwards [h.isLocalW11On_potential.ae_hasDerivAt,
    h.isLocalW11On_deriv.ae_hasDerivAt] with r hq₀ hU' hr
  exact hasDerivAt_radialEnergy_of_eq_accel hp (h.hasDerivAt_sol hr) (hU' hr) (hq₀ hr)

/-- Measure-restricted formulation of `IsRadialCriticalSolOn.ae_hasDerivAt_radialEnergy`
for measurable `I`. -/
theorem IsRadialCriticalSolOn.ae_restrict_hasDerivAt_radialEnergy
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') (hI : MeasurableSet I) (hp : 1 < p) :
    ∀ᵐ r ∂volume.restrict I,
      HasDerivAt (radialEnergy p lam η q₀ U U')
        (-(((n : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * q₀' r * U r ^ 2) r :=
  (ae_restrict_iff' hI).mpr (h.ae_hasDerivAt_radialEnergy hp)

/-- Local absolute continuity of the radial energy on every compact subinterval of `I`. -/
theorem IsRadialCriticalSolOn.absolutelyContinuousOnInterval_radialEnergy
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') (hp : 1 < p)
    {a b : ℝ} (hab : uIcc a b ⊆ I) :
    AbsolutelyContinuousOnInterval (radialEnergy p lam η q₀ U U') a b := by
  have hU_ac := h.absolutelyContinuousOnInterval_sol hab
  have hU'_ac := h.isLocalW11On_deriv.absolutelyContinuousOnInterval hab
  have hq₀_ac := h.isLocalW11On_potential.absolutelyContinuousOnInterval hab
  have h1 : AbsolutelyContinuousOnInterval (fun r ↦ (1 / 2 : ℝ) * U' r ^ 2) a b := by
    simpa only [sq] using (hU'_ac.fun_mul hU'_ac).const_mul (1 / 2 : ℝ)
  have h2 : AbsolutelyContinuousOnInterval (fun r ↦ ((lam - q₀ r) / 2) * U r ^ 2) a b := by
    have hc : AbsolutelyContinuousOnInterval (fun r ↦ (lam - q₀ r) / 2) a b := by
      simpa only [div_eq_mul_inv] using
        (((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).fun_sub
          hq₀_ac).fun_mul (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    simpa only [sq] using hc.fun_mul (hU_ac.fun_mul hU_ac)
  have h3 : AbsolutelyContinuousOnInterval
      (fun r ↦ (η / (2 * conjugateExp p)) * |U r| ^ (2 * conjugateExp p)) a b := by
    obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hU_ac.continuousOn
    have hm : MapsTo U (uIcc a b) (Metric.closedBall 0 (max M 0)) := fun r hr ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hM r hr).trans (le_max_left M 0)
    exact ((lipschitzOnWith_abs_rpow_closedBall (one_lt_two_mul_conjugateExp hp)
      (le_max_right M 0)).comp_absolutelyContinuousOnInterval hm hU_ac).const_mul _
  simpa only [radialEnergy_def] using (h1.fun_add h2).fun_sub h3

/-- Integrability of the radial energy balance integrand on every compact subinterval of `I`. -/
theorem IsRadialCriticalSolOn.intervalIntegrable_energy_balance
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') (hp : 1 < p)
    {a b : ℝ} (hab : uIcc a b ⊆ I) :
    IntervalIntegrable
      (fun r ↦ -(((n : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * q₀' r * U r ^ 2)
      volume a b :=
  (h.absolutelyContinuousOnInterval_radialEnergy hp hab).intervalIntegrable_of_ae_hasDerivAt <|
    (h.ae_hasDerivAt_radialEnergy hp).mono fun _ hr hmem ↦ hr (hab (uIoc_subset_uIcc hmem))

/-- Integrated radial energy balance identity on every compact subinterval `[a, b] ⊆ I`:
`∫ r in a..b, (-((n - 1) / r) U'(r)^2 - (1/2) q₀'(r) U(r)^2) = E_U(b) - E_U(a)`. -/
theorem IsRadialCriticalSolOn.integral_energy_balance
    (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U U') (hp : 1 < p)
    {a b : ℝ} (hab : uIcc a b ⊆ I) :
    ∫ r in a..b, (-(((n : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * q₀' r * U r ^ 2) =
      radialEnergy p lam η q₀ U U' b - radialEnergy p lam η q₀ U U' a :=
  (h.absolutelyContinuousOnInterval_radialEnergy hp hab).integral_eq_sub_of_ae_hasDerivAt <|
    (h.ae_hasDerivAt_radialEnergy hp).mono fun _ hr hmem ↦ hr (hab (uIoc_subset_uIcc hmem))

/-- Constant-potential specialization of the a.e. radial energy identity: when `q₀ ≡ c`
and `q₀' ≡ 0`, `E_U'(r) = -((n - 1) / r) U'(r)^2` almost everywhere on `I`. -/
theorem IsRadialCriticalSolOn.ae_hasDerivAt_radialEnergy_const
    (h : IsRadialCriticalSolOn n p lam η (fun _ ↦ c) (fun _ ↦ 0) I U U') (hp : 1 < p) :
    ∀ᵐ r, r ∈ I →
      HasDerivAt (radialEnergy p lam η (fun _ ↦ c) U U') (-(((n : ℝ) - 1) / r) * U' r ^ 2) r := by
  filter_upwards [h.ae_hasDerivAt_radialEnergy hp] with r hr hmem; simpa using hr hmem

/-- Nonpositivity of the constant-potential radial energy dissipation rate for `W^{1,1}_{loc}`
solutions when `1 ≤ n` and `r ∈ I ⊆ (0, ∞)`. -/
theorem IsRadialCriticalSolOn.radialEnergy_deriv_nonpos_const
    (h : IsRadialCriticalSolOn n p lam η (fun _ ↦ c) (fun _ ↦ 0) I U U') (hn : 1 ≤ n)
    {r : ℝ} (hr : r ∈ I) : -(((n : ℝ) - 1) / r) * U' r ^ 2 ≤ 0 := by
  have hrpos : 0 < r := h.subset_Ioi hr
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hn)
  linarith [show 0 ≤ (((n : ℝ) - 1) / r) * U' r ^ 2 by positivity]

/-- Pointwise constant-potential energy dissipation identity for classical solutions: when
`q₀ ≡ c` and `1 < p`, `E_U'(r) = -((n - 1) / r) U'(r)^2` at every `r ∈ I`. -/
theorem IsClassicalRadialCriticalSolOn.hasDerivAt_radialEnergy_const
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) I U U') (hp : 1 < p)
    {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (radialEnergy p lam η (fun _ ↦ c) U U') (-(((n : ℝ) - 1) / r) * U' r ^ 2) r := by
  simpa using hasDerivAt_radialEnergy_of_eq_accel hp (h.hasDerivAt_sol hr)
    (h.hasDerivAt_deriv hr) (hasDerivAt_const r c)

/-- Nonpositivity of the constant-potential radial energy dissipation rate for classical solutions
when `1 ≤ n` and `r ∈ I ⊆ (0, ∞)`. -/
theorem IsClassicalRadialCriticalSolOn.radialEnergy_deriv_nonpos_const
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) I U U') (hn : 1 ≤ n)
    {r : ℝ} (hr : r ∈ I) : -(((n : ℝ) - 1) / r) * U' r ^ 2 ≤ 0 := by
  have hrpos : 0 < r := h.subset_Ioi hr
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hn)
  linarith [show 0 ≤ (((n : ℝ) - 1) / r) * U' r ^ 2 by positivity]

/-- Integrated constant-potential energy dissipation identity for classical solutions. -/
theorem IsClassicalRadialCriticalSolOn.integral_energy_dissipation_const
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) I U U') (hp : 1 < p)
    {s t : ℝ} (hst : uIcc s t ⊆ I) :
    ∫ r in s..t, (-(((n : ℝ) - 1) / r) * U' r ^ 2) =
      radialEnergy p lam η (fun _ ↦ c) U U' t - radialEnergy p lam η (fun _ ↦ c) U U' s := by
  simpa using (h.to_isRadialCriticalSolOn_const hp).integral_energy_balance hp hst

end EnergyBalance

end EnergyIdentity

/-! ### 5. Obstruction to One-Dimensional Reconstruction -/

section PhaseObstruction

variable {n : ℕ} {p lam η c a b : ℝ} {U U' : ℝ → ℝ} {I : Set ℝ}

/-- Monotonicity of the radial energy: for a classical solution with `1 ≤ n`, `1 < p`, and
constant `q₀ ≡ c` on a convex interval `I ⊆ (0, ∞)`, `radialEnergy` is antitone on `I`. -/
theorem IsClassicalRadialCriticalSolOn.antitoneOn_radialEnergy
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) I U U')
    (hI : Convex ℝ I) (hn : 1 ≤ n) (hp : 1 < p) :
    AntitoneOn (radialEnergy p lam η (fun _ ↦ c) U U') I := by
  have hderiv : ∀ r ∈ I, HasDerivAt (radialEnergy p lam η (fun _ ↦ c) U U')
      (-(((n : ℝ) - 1) / r) * U' r ^ 2) r := fun r hr ↦ h.hasDerivAt_radialEnergy_const hp hr
  refine antitoneOn_of_hasDerivWithinAt_nonpos hI
    (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hderiv r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr ↦ h.radialEnergy_deriv_nonpos_const hn (interior_subset hr))

private lemma radialEnergy_lt_of_deriv_ne_zero
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) I U U')
    (hn : 1 < n) (hp : 1 < p) {s t : ℝ} (hst : s < t) (hsub : Icc s t ⊆ I)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Icc s t) (hU'r₀ : U' r₀ ≠ 0) :
    radialEnergy p lam η (fun _ ↦ c) U U' t < radialEnergy p lam η (fun _ ↦ c) U U' s := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [Nat.one_lt_cast (α := ℝ).mpr hn]
  let g : ℝ → ℝ := fun r ↦ (((n : ℝ) - 1) / r) * U' r ^ 2
  have hg_cont : ContinuousOn g (Icc s t) :=
    (continuousOn_const.div continuousOn_id fun r hr ↦ (h.subset_Ioi (hsub hr)).ne').mul
      ((h.continuousOn_deriv.mono hsub).pow 2)
  have hg_nonneg : ∀ r ∈ Ioc s t, 0 ≤ g r := fun r hr ↦ by
    have : 0 < r := h.subset_Ioi (hsub (Ioc_subset_Icc_self hr))
    dsimp only [g]; positivity
  have hg_pos : 0 < g r₀ := by
    have : 0 < r₀ := h.subset_Ioi (hsub hr₀)
    have : 0 < U' r₀ ^ 2 := sq_pos_of_ne_zero hU'r₀
    dsimp only [g]; positivity
  have hint_pos : 0 < ∫ r in s..t, g r :=
    intervalIntegral.integral_pos hst hg_cont hg_nonneg ⟨r₀, hr₀, hg_pos⟩
  have hid := h.integral_energy_dissipation_const hp (uIcc_of_le hst.le ▸ hsub)
  have hneg : ∫ r in s..t, (-(((n : ℝ) - 1) / r) * U' r ^ 2) = -(∫ r in s..t, g r) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [g]; ring
  linarith [hid, hneg, hint_pos]

/-- Strict drop of the radial energy on any subinterval `[s, t] ⊆ I` (`s < t`) where `U`
is not constant, assuming `1 < n`, `1 < p`, and constant `q₀ ≡ c`. -/
theorem IsClassicalRadialCriticalSolOn.radialEnergy_lt_of_not_const_on_Icc
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) I U U')
    (hn : 1 < n) (hp : 1 < p) {s t : ℝ} (hst : s < t) (hsub : Icc s t ⊆ I)
    (hnc : ∃ r₁ ∈ Icc s t, ∃ r₂ ∈ Icc s t, U r₁ ≠ U r₂) :
    radialEnergy p lam η (fun _ ↦ c) U U' t < radialEnergy p lam η (fun _ ↦ c) U U' s := by
  have hU'_ne : ∃ r₀ ∈ Icc s t, U' r₀ ≠ 0 := by
    by_contra! hall
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := hnc
    exact hne <| (convex_Icc s t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun r hr ↦ (h.hasDerivAt_sol (hsub hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(h.hasDerivAt_sol (hsub hr)).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          ((uniqueDiffOn_Icc hst).uniqueDiffWithinAt hr), hall r hr]; simp)
      hr₁ hr₂
  obtain ⟨r₀, hr₀, hU'r₀⟩ := hU'_ne
  exact radialEnergy_lt_of_deriv_ne_zero h hn hp hst hsub hr₀ hU'r₀

/-- Strict drop of the radial energy on `[s, t] ⊆ I` (`s < t`) whenever `U` is not constant
on the open subinterval `(s, t)`. -/
theorem IsClassicalRadialCriticalSolOn.radialEnergy_lt_of_not_const_on_Ioo
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) I U U')
    (hn : 1 < n) (hp : 1 < p) {s t : ℝ} (hst : s < t) (hsub : Icc s t ⊆ I)
    (hnc : ∃ r₁ ∈ Ioo s t, ∃ r₂ ∈ Ioo s t, U r₁ ≠ U r₂) :
    radialEnergy p lam η (fun _ ↦ c) U U' t < radialEnergy p lam η (fun _ ↦ c) U U' s :=
  let ⟨r₁, hr₁, r₂, hr₂, hne⟩ := hnc
  h.radialEnergy_lt_of_not_const_on_Icc hn hp hst hsub
    ⟨r₁, Ioo_subset_Icc_self hr₁, r₂, Ioo_subset_Icc_self hr₂, hne⟩

private theorem eq_const_of_equilibrium_at
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) (Ioo a b) U U')
    (hp : 1 < p) {r₀ u₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b) (hUr₀ : U r₀ = u₀) (hU'r₀ : U' r₀ = 0)
    (hequil : (c - lam) * u₀ + η * |u₀| ^ (2 * conjugateExp p - 2) * u₀ = 0) :
    ∀ r ∈ Ioo a b, U r = u₀ ∧ U' r = 0 := by
  intro r₁ hr₁
  let A : ℝ := (a + min r₀ r₁) / 2
  let B : ℝ := (b + max r₀ r₁) / 2
  have hA : a < A ∧ A < r₀ ∧ A < r₁ := by
    dsimp only [A]; refine ⟨?_, ?_, ?_⟩ <;> linarith [lt_min hr₀.1 hr₁.1, min_le_left r₀ r₁,
      min_le_right r₀ r₁]
  have hB : B < b ∧ r₀ < B ∧ r₁ < B := by
    dsimp only [B]; refine ⟨?_, ?_, ?_⟩ <;> linarith [max_lt hr₀.2 hr₁.2, le_max_left r₀ r₁,
      le_max_right r₀ r₁]
  have hAB_sub : Icc A B ⊆ Ioo a b := fun _ hr ↦ ⟨hA.1.trans_le hr.1, hr.2.trans_lt hB.1⟩
  have hA_pos : 0 < A := h.subset_Ioi ⟨hA.1, hA.2.1.trans hr₀.2⟩
  let Z : ℝ → ℝ × ℝ := fun r ↦ (U r, U' r)
  let W : ℝ → ℝ × ℝ := fun _ ↦ (u₀, 0)
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h.continuousOn_sol.mono hAB_sub).prodMk (h.continuousOn_deriv.mono hAB_sub))
  let M : ℝ := max C₁ ‖(u₀, (0 : ℝ))‖
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (le_max_right C₁ _)
  let α : ℝ := 2 * conjugateExp p - 2
  have hα : 0 < α := two_mul_conjugateExp_sub_two_pos hp
  have hlip_g := lipschitzOnWith_abs_rpow_mul_self_closedBall hα hM
  let K : ℝ≥0 := NNReal.mk (max 1 (|(n : ℝ) - 1| / A + |c - lam| + |η| * ((α + 1) * M ^ α)))
    (le_trans zero_le_one (le_max_left _ _))
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun r z ↦
    (z.2, -(((n : ℝ) - 1) / r) * z.2 + (c - lam) * z.1 + η * |z.1| ^ α * z.1)
  have hv_lip : ∀ r ∈ Ioo A B, LipschitzOnWith K (v r) (Metric.closedBall (0 : ℝ × ℝ) M) := by
    intro r hr; refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
    have mem_fst : ∀ {u : ℝ × ℝ}, u ∈ Metric.closedBall (0 : ℝ × ℝ) M →
        u.1 ∈ Metric.closedBall (0 : ℝ) M := fun hu ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hu
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (le_max_left _ _).trans hu
    have hdz1 : |z.1 - w.1| ≤ dist z w := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hdz2 : |z.2 - w.2| ≤ dist z w := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hg : |(|z.1| ^ α * z.1 - |w.1| ^ α * w.1)| ≤ ((α + 1) * M ^ α) * |z.1 - w.1| := by
      simpa only [Real.dist_eq, NNReal.coe_mk] using hlip_g.dist_le_mul z.1 (mem_fst hz) w.1
        (mem_fst hw)
    have hcomp1 : dist (v r z).1 (v r w).1 ≤ K * dist z w := by
      rw [Real.dist_eq]; exact hdz2.trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
    have hcomp2 : dist (v r z).2 (v r w).2 ≤ K * dist z w := by
      rw [Real.dist_eq, show (v r z).2 - (v r w).2 = (-(((n : ℝ) - 1) / r)) * (z.2 - w.2) +
        (c - lam) * (z.1 - w.1) + η * (|z.1| ^ α * z.1 - |w.1| ^ α * w.1) by dsimp [v]; ring]
      have hb1 : |(-(((n : ℝ) - 1) / r)) * (z.2 - w.2)| ≤ (|(n : ℝ) - 1| / A) * dist z w := by
        rw [abs_mul, abs_neg, abs_div, abs_of_pos (hA_pos.trans hr.1)]
        exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hA_pos hr.1.le) hdz2
          (abs_nonneg _) (div_nonneg (abs_nonneg _) hA_pos.le)
      have hb2 : |(c - lam) * (z.1 - w.1)| ≤ |c - lam| * dist z w := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdz1 (abs_nonneg _)
      have hb3 : |η * (|z.1| ^ α * z.1 - |w.1| ^ α * w.1)| ≤
          (|η| * ((α + 1) * M ^ α)) * dist z w := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hg.trans (mul_le_mul_of_nonneg_left hdz1 (by positivity))) (abs_nonneg _)
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      exact (show _ ≤ (|(n : ℝ) - 1| / A + |c - lam| + |η| * ((α + 1) * M ^ α)) * dist z w by
        linarith [hb1, hb2, hb3]).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    rw [Prod.dist_eq]; exact max_le hcomp1 hcomp2
  have hZ : ∀ r ∈ Ioo A B, HasDerivAt Z (v r (Z r)) r ∧
      Z r ∈ Metric.closedBall (0 : ℝ × ℝ) M := fun r hr ↦ by
    have hs := hAB_sub (Ioo_subset_Icc_self hr)
    refine ⟨by simpa only [v, Z, α, radialCriticalAccel_apply] using
      HasDerivAt.prodMk (h.hasDerivAt_sol hs) (h.hasDerivAt_deriv hs), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC₁ r (Ioo_subset_Icc_self hr)).trans (le_max_left C₁ _)
  have hW : ∀ r ∈ Ioo A B, HasDerivAt W (v r (W r)) r ∧
      W r ∈ Metric.closedBall (0 : ℝ × ℝ) M := fun r _ ↦
    ⟨by rw [show v r (W r) = (0, 0) by ext <;> simp [v, W, α, hequil]]
        exact hasDerivAt_const r (u₀, 0),
      by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right C₁ _⟩
  have hZW := ODE_solution_unique_of_mem_Ioo hv_lip ⟨hA.2.1, hB.2.1⟩ hZ hW
    (Prod.ext hUr₀ hU'r₀) ⟨hA.2.2, hB.2.2⟩
  exact ⟨congrArg Prod.fst hZW, congrArg Prod.snd hZW⟩

/-- Picard--Lindelöf subinterval constancy: if `U'` vanishes identically on some nontrivial
subinterval `(s, t) ⊆ (a, b)` (`1 < p`, `q₀ ≡ c`), then `U` is constant on `(a, b)`. -/
theorem IsClassicalRadialCriticalSolOn.eq_const_of_deriv_eq_zero_on_Ioo
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) (Ioo a b) U U')
    (hp : 1 < p) {s t : ℝ} (hst : s < t) (hsub : Ioo s t ⊆ Ioo a b)
    (hzero : ∀ r ∈ Ioo s t, U' r = 0) :
    ∃ u₀ : ℝ, ∀ r ∈ Ioo a b, U r = u₀ ∧ U' r = 0 := by
  let r₀ : ℝ := (s + t) / 2
  have hr₀ : r₀ ∈ Ioo s t := ⟨by dsimp only [r₀]; linarith, by dsimp only [r₀]; linarith⟩
  have hd0 : HasDerivAt U' 0 r₀ := (hasDerivAt_const r₀ (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hr₀.1 hr₀.2) fun r hr ↦ hzero r hr)
  have hequil : (c - lam) * U r₀ + η * |U r₀| ^ (2 * conjugateExp p - 2) * U r₀ = 0 := by
    simpa [radialCriticalAccel_apply, hzero r₀ hr₀] using
      (h.hasDerivAt_deriv (hsub hr₀)).unique hd0
  exact ⟨U r₀, eq_const_of_equilibrium_at h hp (hsub hr₀) rfl (hzero r₀ hr₀) hequil⟩

/-- For a nonconstant classical solution on `(a, b) ⊆ (0, ∞)` (`1 < p`, `q₀ ≡ c`), `U'`
cannot vanish identically on any nontrivial open subinterval `(s, t) ⊆ (a, b)`. -/
theorem IsClassicalRadialCriticalSolOn.exists_deriv_ne_zero_on_Ioo
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) (Ioo a b) U U')
    (hp : 1 < p) (hnc : ∃ r₁ ∈ Ioo a b, ∃ r₂ ∈ Ioo a b, U r₁ ≠ U r₂)
    {s t : ℝ} (hst : s < t) (hsub : Ioo s t ⊆ Ioo a b) : ∃ r ∈ Ioo s t, U' r ≠ 0 := by
  by_contra! hall
  obtain ⟨u₀, hu₀⟩ := h.eq_const_of_deriv_eq_zero_on_Ioo hp hst hsub hall
  obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := hnc
  exact hne ((hu₀ r₁ hr₁).1.trans (hu₀ r₂ hr₂).1.symm)

/-- Strict decrease of the radial energy: for any nonconstant classical solution on
`(a, b) ⊆ (0, ∞)` with `1 < n`, `1 < p`, and constant `q₀ ≡ c`, `E_U` is strictly decreasing on
`(a, b)`. -/
theorem IsClassicalRadialCriticalSolOn.strictAntiOn_radialEnergy
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) (Ioo a b) U U')
    (hn : 1 < n) (hp : 1 < p) (hnc : ∃ r₁ ∈ Ioo a b, ∃ r₂ ∈ Ioo a b, U r₁ ≠ U r₂) :
    StrictAntiOn (radialEnergy p lam η (fun _ ↦ c) U U') (Ioo a b) := by
  intro s hs t ht hst
  obtain ⟨r₀, hr₀, hU'r₀⟩ := h.exists_deriv_ne_zero_on_Ioo hp hnc hst
    (Ioo_subset_Ioo hs.1.le ht.2.le)
  exact radialEnergy_lt_of_deriv_ne_zero h hn hp hst (Icc_subset_Ioo hs.1 ht.2)
    (Ioo_subset_Icc_self hr₀) hU'r₀

/-- Strict decrease of the radial energy for any nonconstant `W^{1,1}_{loc}` solution on
`(a, b) ⊆ (0, ∞)` with `1 < n`, `1 < p`, and constant `q₀ ≡ c`. -/
theorem IsRadialCriticalSolOn.strictAntiOn_radialEnergy
    (h : IsRadialCriticalSolOn n p lam η (fun _ ↦ c) (fun _ ↦ 0) (Ioo a b) U U')
    (hn : 1 < n) (hp : 1 < p) (hnc : ∃ r₁ ∈ Ioo a b, ∃ r₂ ∈ Ioo a b, U r₁ ≠ U r₂) :
    StrictAntiOn (radialEnergy p lam η (fun _ ↦ c) U U') (Ioo a b) :=
  (h.to_isClassicalRadialCriticalSolOn_of_isOpen isOpen_Ioo hp).strictAntiOn_radialEnergy hn hp hnc

/-- Obstruction to closed autonomous Hamiltonian orbits: for any nonconstant classical solution
on `(a, b) ⊆ (0, ∞)` with `1 < n`, `1 < p`, and constant `q₀ ≡ c`, no two distinct times
`s < t` in `(a, b)` occupy the same phase point `(U, U')`. -/
theorem IsClassicalRadialCriticalSolOn.phase_pair_ne_of_lt
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) (Ioo a b) U U')
    (hn : 1 < n) (hp : 1 < p) (hnc : ∃ r₁ ∈ Ioo a b, ∃ r₂ ∈ Ioo a b, U r₁ ≠ U r₂)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t) :
    (U t, U' t) ≠ (U s, U' s) := by
  intro heq
  have hu : U t = U s := congrArg Prod.fst heq
  have hu' : U' t = U' s := congrArg Prod.snd heq
  exact (h.strictAntiOn_radialEnergy hn hp hnc hs ht hst).ne
    (by simp only [radialEnergy_apply, hu, hu'])

/-- Isolated critical points: for a nonconstant classical solution on `(a, b) ⊆ (0, ∞)` with
`1 < p` and constant `q₀ ≡ c`, every critical point `r ∈ (a, b)` with `U' r = 0` has
nonvanishing second derivative and is isolated in `ℝ`. -/
theorem IsClassicalRadialCriticalSolOn.critical_points_isolated
    (h : IsClassicalRadialCriticalSolOn n p lam η (fun _ ↦ c) (Ioo a b) U U')
    (hp : 1 < p) (hnc : ∃ r₁ ∈ Ioo a b, ∃ r₂ ∈ Ioo a b, U r₁ ≠ U r₂)
    {r : ℝ} (hr : r ∈ Ioo a b) (hU'r : U' r = 0) :
    radialCriticalAccel n p lam η (fun _ ↦ c) U U' r ≠ 0 ∧
      ∃ δ > 0, ∀ r' ∈ Ioo (r - δ) (r + δ), r' ≠ r → U' r' ≠ 0 := by
  have hU''_ne : radialCriticalAccel n p lam η (fun _ ↦ c) U U' r ≠ 0 := by
    intro h0
    have heq : (c - lam) * U r + η * |U r| ^ (2 * conjugateExp p - 2) * U r = 0 := by
      simpa [radialCriticalAccel_apply, hU'r] using h0
    have hc := eq_const_of_equilibrium_at h hp hr rfl hU'r heq
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := hnc
    exact hne ((hc r₁ hr₁).1.trans (hc r₂ hr₂).1.symm)
  refine ⟨hU''_ne, ?_⟩
  have hev := (hasDerivAt_iff_tendsto_slope.mp (h.hasDerivAt_deriv hr)).eventually_ne hU''_ne
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun r' hr' hne hU'r' ↦ ?_⟩
  have hmem : dist r' r < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.1, hr'.2]
  simpa [slope_def_field, hU'r, hU'r'] using hb hmem hne

end PhaseObstruction

/-! ### 6. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Positive intended-domain witness: for `n = 2`, `p = 2`, `λ = 0`, `η = 1`, and constant
potential `q₀ ≡ 0` on `(1, 2) ⊆ (0, ∞)`, the nonconstant radial profile `U(r) = r⁻¹` solves
`-U'' - (1/r) U' + |U|² U = 0` classically, has strictly decreasing radial energy, and admits
no closed orbit on `(1, 2)`. -/
theorem example_radialCriticalSol_inv :
    IsClassicalRadialCriticalSolOn 2 2 0 1 (fun _ ↦ 0) (Ioo 1 2)
      (fun r ↦ r⁻¹) (fun r ↦ -(r ^ 2)⁻¹) ∧
    StrictAntiOn (radialEnergy 2 0 1 (fun _ ↦ 0) (fun r ↦ r⁻¹) (fun r ↦ -(r ^ 2)⁻¹))
      (Ioo 1 2) := by
  have hsol : IsClassicalRadialCriticalSolOn 2 2 0 1 (fun _ ↦ 0) (Ioo 1 2)
      (fun r ↦ r⁻¹) (fun r ↦ -(r ^ 2)⁻¹) := by
    refine ⟨fun _ hr ↦ zero_lt_one.trans hr.1, fun r hr ↦ ?_⟩
    have hr0 : r ≠ 0 := (zero_lt_one.trans hr.1).ne'
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r :=
      ((hasDerivAt_id r).fun_pow 2).congr_deriv (by simp)
    refine ⟨hasDerivAt_inv hr0, ((hsq.inv (pow_ne_zero 2 hr0)).neg).congr_deriv ?_⟩
    have hce : conjugateExp 2 = 2 := by rw [conjugateExp_def]; norm_num
    rw [radialCriticalAccel_apply, hce, show (2 : ℝ) * 2 - 2 = 2 by norm_num, Real.rpow_two, sq_abs]
    field_simp [hr0]; ring
  exact ⟨hsol, hsol.strictAntiOn_radialEnergy (by norm_num) (by norm_num)
    ⟨5 / 4, ⟨by norm_num, by norm_num⟩, 3 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩

/-- Positive non-constant potential witness (`q₀ ∈ W^{1,1}_{loc}(1, 2)`): for `n = 2`, `p = 2`,
`λ = 0`, `η = 1`, `q₀(r) = r⁻² - r²`, `q₀'(r) = -2 r⁻³ - 2 r`, and `U(r) = r`, `U'(r) = 1` on
`(1, 2)`, the pair `(U, U')` satisfies `IsRadialCriticalSolOn`. -/
theorem example_radialCriticalSol_nonconst_potential :
    IsRadialCriticalSolOn 2 2 0 1 (fun r ↦ (r ^ 2)⁻¹ - r ^ 2)
      (fun r ↦ -2 * (r ^ 3)⁻¹ - 2 * r) (Ioo 1 2) (fun r ↦ r) (fun _ ↦ 1) := by
  have hI : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := fun _ hr ↦ zero_lt_one.trans hr.1
  have hq₀ : IsLocalW11On (fun r ↦ (r ^ 2)⁻¹ - r ^ 2) (fun r ↦ -2 * (r ^ 3)⁻¹ - 2 * r)
      (Ioo 1 2) := by
    refine isLocalW11On_of_hasDerivAt_continuousOn (fun r hr ↦ ?_) ?_
    · have hr0 : r ≠ 0 := (hI hr).ne'
      have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r :=
        ((hasDerivAt_id r).fun_pow 2).congr_deriv (by simp)
      exact ((hpow2.inv (pow_ne_zero 2 hr0)).fun_sub hpow2).congr_deriv (by field_simp [hr0])
    · exact (continuousOn_const.mul ((continuousOn_id.pow 3).inv₀ fun r hr ↦
        pow_ne_zero 3 (hI hr).ne')).sub (continuousOn_const.mul continuousOn_id)
  have hcl : IsClassicalRadialCriticalSolOn 2 2 0 1 (fun r ↦ (r ^ 2)⁻¹ - r ^ 2) (Ioo 1 2)
      (fun r ↦ r) (fun _ ↦ 1) := by
    refine ⟨hI, fun r hr ↦ ⟨hasDerivAt_id r, ?_⟩⟩
    have hr0 : r ≠ 0 := (hI hr).ne'
    have hce : conjugateExp 2 = 2 := by rw [conjugateExp_def]; norm_num
    refine (hasDerivAt_const r (1 : ℝ)).congr_deriv ?_
    rw [radialCriticalAccel_apply, hce, show (2 : ℝ) * 2 - 2 = 2 by norm_num, Real.rpow_two, sq_abs]
    field_simp [hr0]; ring
  exact hcl.to_isRadialCriticalSolOn (by norm_num) hq₀

/-- Negative benchmark check: the constant nonzero function `U ≡ 1` does not satisfy the radial
critical equation for `n = 2`, `p = 2`, `λ = 0`, `η = 1`, `q₀ ≡ 0` on `(1, 2)`. -/
theorem not_isClassicalRadialCriticalSolOn_const_one :
    ¬ IsClassicalRadialCriticalSolOn 2 2 0 1 (fun _ ↦ 0) (Ioo 1 2)
      (fun _ ↦ 1) (fun _ ↦ 0) := by
  intro h
  have heq := (h.hasDerivAt_deriv ⟨by norm_num, by norm_num⟩).unique
    (hasDerivAt_const (3 / 2 : ℝ) (0 : ℝ))
  have hce : conjugateExp 2 = 2 := by rw [conjugateExp_def]; norm_num
  rw [radialCriticalAccel_apply, hce] at heq
  norm_num at heq

end NonVacuityWitnesses

end Papers.arxiv_2609_16481
