module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiya Sakabe, "Nesterov's accelerated
   gradient for unbounded convex functions finds the minimum-norm point in the dual space",
   arXiv:2602.08618, https://arxiv.org/abs/2602.08618v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Papers.arxiv_2602_08618.Preliminaries

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ellipsoid Projection Objective and Concrete 2D Example

Formalizes the ellipsoid projection objective, its smoothness,
convexity, Fenchel conjugate, bounded-dual property, and ellipsoid dual domain (`main.tex:1561`,
Footnote 4), together with the concrete two-dimensional example (`main.tex:1562-1564`) of Keiya
Sakabe, *"Nesterov's Accelerated Gradient for Unbounded Convex Functions Finds the Minimum-Norm
Point in the Dual Space"* (`arXiv:2602.08618`), under standard Lean axioms.

## Main declarations

* Objective and gradient: `ellipsoidObj`, `hasFDerivAt_ellipsoidObj`, `differentiable_ellipsoidObj`,
  `hasGradientAt_ellipsoidObj`, `gradient_ellipsoidObj`.
* Smooth convexity (`f \in \mathcal{F}_{\|A\|}(E)`): `convexOn_ellipsoidObj`,
  `ellipsoidObj_quad_upper`, `isSmoothConvex_ellipsoidObj`, `isSmoothConvex_ellipsoidObj_equiv`.
* Conjugate, dual domain, and `f^\star \le 0` (`main.tex:1561`, Footnote 4):
  `fenchelConjugate_ellipsoidObj_of_le`, `fenchelConjugate_ellipsoidObj_of_gt`,
  `mem_dualDomain_ellipsoidObj_iff`, `dualDomain_ellipsoidObj`, `dualDomain_ellipsoidObj_eq_add`,
  `toReal_fenchelConjugate_ellipsoidObj`, `hasDualUpperBound_ellipsoidObj`.
* Concrete 2D example (`main.tex:1562-1564`): `ellipsoid2DOp`, `ellipsoid2DB`,
  `norm_ellipsoid2DOp`, `ellipsoid2D_isSmoothConvex`, `ellipsoid2D_hasDualUpperBound`,
  `mem_dualDomain_ellipsoid2D_iff`, `ellipsoid2D_minNormPoint`, `ellipsoid2D_hasMinNormPoint`,
  `ellipsoid2D_not_bddBelow`, `ellipsoid2D_iInf_shiftedObj`.

## Source correspondence

* `main.tex`: Section 6 (`\label{eqn:ellipsoid}`, Footnote 4,
  L1555-L1565).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2602_08618

/-! ### Ellipsoid Objective Definition and Gradient (`eqn:ellipsoid`) -/

section EllipsoidDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ellipsoid projection objective `f(x) = \sqrt{1 + \langle x, A x \rangle} + \langle b, x
\rangle`. -/
def ellipsoidObj (A : E →L[ℝ] E) (b x : E) : ℝ :=
  Real.sqrt (1 + ⟪x, A x⟫_ℝ) + ⟪b, x⟫_ℝ

/-- Unapplied defining identity for `ellipsoidObj`. -/
theorem ellipsoidObj_def (A : E →L[ℝ] E) (b : E) :
    ellipsoidObj A b = fun x ↦ Real.sqrt (1 + ⟪x, A x⟫_ℝ) + ⟪b, x⟫_ℝ := by rfl

/-- Evaluation formula for `ellipsoidObj`. -/
@[simp] theorem ellipsoidObj_apply (A : E →L[ℝ] E) (b x : E) :
    ellipsoidObj A b x = Real.sqrt (1 + ⟪x, A x⟫_ℝ) + ⟪b, x⟫_ℝ := by rfl

/-- Value of `ellipsoidObj A b` at the origin: `f(0) = 1`. -/
theorem ellipsoidObj_zero (A : E →L[ℝ] E) (b : E) : ellipsoidObj A b 0 = 1 := by
  simp [ellipsoidObj_apply]

private lemma inner_symm_comm {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric) (u v : E) :
    ⟪u, A v⟫_ℝ = ⟪A u, v⟫_ℝ :=
  (real_inner_comm (A v) u).trans ((hAsym.apply_clm v u).trans (real_inner_comm (A u) v))

private lemma hasFDerivAt_inner_self_apply {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (x : E) : HasFDerivAt (fun z : E ↦ ⟪z, A z⟫_ℝ) (innerSL ℝ ((2 : ℝ) • A x)) x := by
  refine (HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id (𝕜 := ℝ) x)
    (A.hasFDerivAt (x := x))).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, innerSL_apply_apply,
    real_inner_smul_left]
  rw [inner_symm_comm hAsym x v, real_inner_comm (A x) v]; ring

/-- Fréchet derivative of `ellipsoidObj A b` for symmetric positive-semidefinite `A`. -/
theorem hasFDerivAt_ellipsoidObj {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b x : E) :
    HasFDerivAt (ellipsoidObj A b)
      (innerSL ℝ ((1 / Real.sqrt (1 + ⟪x, A x⟫_ℝ)) • A x + b)) x := by
  have hQ_pos : 0 < 1 + ⟪x, A x⟫_ℝ := by linarith [hApsd x]
  have hinner : HasFDerivAt (fun z : E ↦ 1 + ⟪z, A z⟫_ℝ) (innerSL ℝ ((2 : ℝ) • A x)) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).add (hasFDerivAt_inner_self_apply hAsym x)).congr_fderiv
      (by ext v; simp)
  have hsqrt := (Real.hasDerivAt_sqrt hQ_pos.ne').comp_hasFDerivAt x hinner
  refine ((hsqrt.add (innerSL ℝ b).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp [ellipsoidObj_apply])).congr_fderiv ?_
  ext v
  have hs_ne : Real.sqrt (1 + ⟪x, A x⟫_ℝ) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left]
  field_simp [hs_ne]

/-- Global differentiability of `ellipsoidObj A b` for symmetric PSD `A`. -/
theorem differentiable_ellipsoidObj {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b : E) : Differentiable ℝ (ellipsoidObj A b) :=
  fun x ↦ (hasFDerivAt_ellipsoidObj hAsym hApsd b x).differentiableAt

section CompleteGrad

variable [CompleteSpace E]

/-- Gradient witness for `ellipsoidObj A b` when `A` is symmetric positive-semidefinite. -/
theorem hasGradientAt_ellipsoidObj {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b x : E) :
    HasGradientAt (ellipsoidObj A b) ((1 / Real.sqrt (1 + ⟪x, A x⟫_ℝ)) • A x + b) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_ellipsoidObj hAsym hApsd b x)

/-- Explicit gradient formula `∇f(x) = (1 / \sqrt{1 + \langle x, A x \rangle}) A x + b`. -/
theorem gradient_ellipsoidObj {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b x : E) :
    gradient (ellipsoidObj A b) x = (1 / Real.sqrt (1 + ⟪x, A x⟫_ℝ)) • A x + b :=
  (hasGradientAt_ellipsoidObj hAsym hApsd b x).gradient

end CompleteGrad

end EllipsoidDefs

/-! ### Smooth Convexity (`f ∈ \mathcal{F}_{\|A\|}(E)`) -/

section EllipsoidSmoothConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma psd_inner_sq_le {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (u v : E) :
    ⟪u, A v⟫_ℝ ^ 2 ≤ ⟪u, A u⟫_ℝ * ⟪v, A v⟫_ℝ := by
  have hexp : ∀ s : ℝ, 0 ≤ ⟪u, A u⟫_ℝ - 2 * s * ⟪u, A v⟫_ℝ + s ^ 2 * ⟪v, A v⟫_ℝ := fun s ↦ by
    have hnn := hApsd (u - s • v)
    have hsym : ⟪v, A u⟫_ℝ = ⟪u, A v⟫_ℝ := (real_inner_comm (A u) v).trans (hAsym.apply_clm u v)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hsym] at hnn
    linarith
  by_cases hv : ⟪v, A v⟫_ℝ = 0
  · have hzero : ⟪u, A v⟫_ℝ = 0 := by
      by_contra hne
      have hbad := hexp ((⟪u, A u⟫_ℝ + 1) / (2 * ⟪u, A v⟫_ℝ))
      rw [hv, mul_zero, add_zero] at hbad
      have hmul : 2 * ((⟪u, A u⟫_ℝ + 1) / (2 * ⟪u, A v⟫_ℝ)) * ⟪u, A v⟫_ℝ = ⟪u, A u⟫_ℝ + 1 := by
        field_simp [hne]
      linarith
    rw [hzero, hv, mul_zero]; norm_num
  · have hv_pos : 0 < ⟪v, A v⟫_ℝ := lt_of_le_of_ne (hApsd v) (Ne.symm hv)
    have hmul := mul_le_mul_of_nonneg_right (hexp (⟪u, A v⟫_ℝ / ⟪v, A v⟫_ℝ)) hv_pos.le
    have hcalc : (⟪u, A u⟫_ℝ - 2 * (⟪u, A v⟫_ℝ / ⟪v, A v⟫_ℝ) * ⟪u, A v⟫_ℝ +
        (⟪u, A v⟫_ℝ / ⟪v, A v⟫_ℝ) ^ 2 * ⟪v, A v⟫_ℝ) * ⟪v, A v⟫_ℝ =
        ⟪u, A u⟫_ℝ * ⟪v, A v⟫_ℝ - ⟪u, A v⟫_ℝ ^ 2 := by field_simp [hv_pos.ne']; ring
    linarith

private lemma line_quad_eq {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric) (x d : E)
    (t : ℝ) :
    1 + ⟪x + t • d, A (x + t • d)⟫_ℝ =
      1 + ⟪x, A x⟫_ℝ + 2 * t * ⟪x, A d⟫_ℝ + t ^ 2 * ⟪d, A d⟫_ℝ := by
  have hsym : ⟪d, A x⟫_ℝ = ⟪x, A d⟫_ℝ := (real_inner_comm (A x) d).trans (hAsym.apply_clm x d)
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, hsym]
  ring

private lemma line_deriv_setup {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b x d : E) :
    let φ : ℝ → ℝ := fun t ↦ ellipsoidObj A b (x + t • d)
    let Q : ℝ → ℝ := fun t ↦ 1 + ⟪x + t • d, A (x + t • d)⟫_ℝ
    let ψ : ℝ → ℝ := fun t ↦ ⟪x + t • d, A d⟫_ℝ / Real.sqrt (Q t) + ⟪b, d⟫_ℝ
    let ψ' : ℝ → ℝ :=
      fun t ↦ (⟪d, A d⟫_ℝ * Q t - ⟪x + t • d, A d⟫_ℝ ^ 2) / (Q t * Real.sqrt (Q t))
    (∀ t : ℝ, HasDerivAt φ (ψ t) t) ∧ (∀ t : ℝ, HasDerivAt ψ (ψ' t) t) ∧
      (∀ t : ℝ, 0 ≤ ψ' t) ∧ (∀ t : ℝ, ψ' t ≤ ‖A‖ * ‖d‖ ^ 2) := by
  intro φ Q ψ ψ'
  have hQ_ge : ∀ t : ℝ, 1 ≤ Q t := fun t ↦ by dsimp only [Q]; linarith [hApsd (x + t • d)]
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by linarith [hQ_ge t]
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (2 * ⟪x + t • d, A d⟫_ℝ) t := fun t ↦ by
    have h1 := (hasDerivAt_id t).const_mul (2 * ⟪x, A d⟫_ℝ)
    have h2 := (hasDerivAt_pow 2 t).const_mul ⟪d, A d⟫_ℝ
    have hadd := ((hasDerivAt_const t (1 + ⟪x, A x⟫_ℝ)).add h1).add h2
    refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only [Q]; simp only [Pi.add_apply, id_eq]
      rw [line_quad_eq hAsym x d s]; ring)).congr_deriv ?_
    rw [inner_add_left, real_inner_smul_left]; ring
  have hsqrt_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.sqrt (Q s)) (⟪x + t • d, A d⟫_ℝ / Real.sqrt (Q t)) t :=
    fun t ↦ by
      refine ((Real.hasDerivAt_sqrt (hQ_pos t).ne').comp t (hQ_deriv t)).congr_deriv ?_
      have hrt : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
      field_simp [hrt]
  have hφ : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t ↦ by
    have hlin := (hasDerivAt_const t ⟪b, x⟫_ℝ).add ((hasDerivAt_id t).mul_const ⟪b, d⟫_ℝ)
    refine (((hsqrt_deriv t).add hlin).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply, id_eq, φ, Q, ellipsoidObj_apply, inner_add_right,
        real_inner_smul_right])).congr_deriv (by simp [ψ])
  have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hu : HasDerivAt (fun s : ℝ ↦ ⟪x + s • d, A d⟫_ℝ) ⟪d, A d⟫_ℝ t := by
      have hlin := (hasDerivAt_const t ⟪x, A d⟫_ℝ).add ((hasDerivAt_id t).mul_const ⟪d, A d⟫_ℝ)
      refine (hlin.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.add_apply, id_eq, inner_add_left, real_inner_smul_left])).congr_deriv
        (by simp)
    have hrt : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
    have hdiv := (hu.fun_div (hsqrt_deriv t) hrt).add (hasDerivAt_const t ⟪b, d⟫_ℝ)
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [ψ])).congr_deriv ?_
    have hsq : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt (hQ_pos t).le
    dsimp only [ψ']; rw [add_zero]; field_simp [hrt, (hQ_pos t).ne']; rw [hsq]; ring
  have hψ'_nn : ∀ t : ℝ, 0 ≤ ψ' t := fun t ↦ by
    have hcs := psd_inner_sq_le hAsym hApsd (x + t • d) d
    have hq : ⟪x + t • d, A (x + t • d)⟫_ℝ ≤ Q t := by dsimp only [Q]; linarith
    have hle : ⟪x + t • d, A d⟫_ℝ ^ 2 ≤ ⟪d, A d⟫_ℝ * Q t :=
      hcs.trans ((mul_le_mul_of_nonneg_right hq (hApsd d)).trans_eq (mul_comm _ _))
    exact div_nonneg (sub_nonneg.mpr hle) (mul_nonneg (hQ_pos t).le (Real.sqrt_nonneg _))
  have hψ'_le : ∀ t : ℝ, ψ' t ≤ ‖A‖ * ‖d‖ ^ 2 := fun t ↦ by
    have hdenom_pos : 0 < Q t * Real.sqrt (Q t) := mul_pos (hQ_pos t) (Real.sqrt_pos.mpr (hQ_pos t))
    have hnum : ⟪d, A d⟫_ℝ * Q t - ⟪x + t • d, A d⟫_ℝ ^ 2 ≤ ⟪d, A d⟫_ℝ * Q t := by
      linarith [sq_nonneg ⟪x + t • d, A d⟫_ℝ]
    have h1 := div_le_div_of_nonneg_right hnum hdenom_pos.le
    have h2 : (⟪d, A d⟫_ℝ * Q t) / (Q t * Real.sqrt (Q t)) = ⟪d, A d⟫_ℝ / Real.sqrt (Q t) := by
      have hrt : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.mpr (hQ_pos t)).ne'
      field_simp [(hQ_pos t).ne', hrt]
    have h3 : ⟪d, A d⟫_ℝ / Real.sqrt (Q t) ≤ ⟪d, A d⟫_ℝ :=
      div_le_self (hApsd d) (by simpa using Real.sqrt_le_sqrt (hQ_ge t))
    have h4 : ⟪d, A d⟫_ℝ ≤ ‖A‖ * ‖d‖ ^ 2 :=
      (le_abs_self _).trans ((abs_real_inner_le_norm d (A d)).trans
        ((mul_le_mul_of_nonneg_left (A.le_opNorm d) (norm_nonneg d)).trans_eq (by ring)))
    change ψ' t ≤ _; dsimp only [ψ'] at h1 ⊢; linarith
  exact ⟨hφ, hψ, hψ'_nn, hψ'_le⟩

variable [CompleteSpace E]

private lemma line_grad_zero {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b x y : E) :
    ⟪x + (0 : ℝ) • (y - x), A (y - x)⟫_ℝ /
        Real.sqrt (1 + ⟪x + (0 : ℝ) • (y - x), A (x + (0 : ℝ) • (y - x))⟫_ℝ) +
        ⟪b, y - x⟫_ℝ = ⟪gradient (ellipsoidObj A b) x, y - x⟫_ℝ := by
  simp only [zero_smul, add_zero]
  rw [gradient_ellipsoidObj hAsym hApsd b x, inner_add_left, real_inner_smul_left,
    inner_symm_comm hAsym x (y - x)]
  ring

/-- Global convexity of `ellipsoidObj A b` for symmetric positive-semidefinite `A`. -/
theorem convexOn_ellipsoidObj {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b : E) : ConvexOn ℝ univ (ellipsoidObj A b) := by
  rw [convexOn_univ_iff_tangent_le (differentiable_ellipsoidObj hAsym hApsd b)]
  intro x y
  let d : E := y - x
  obtain ⟨hφ, hψ, hψ'_nn, _⟩ := line_deriv_setup hAsym hApsd b x d
  let φ : ℝ → ℝ := fun t ↦ ellipsoidObj A b (x + t • d)
  let ψ : ℝ → ℝ := fun t ↦
    ⟪x + t • d, A d⟫_ℝ / Real.sqrt (1 + ⟪x + t • d, A (x + t • d)⟫_ℝ) + ⟪b, d⟫_ℝ
  have hmono_ψ : Monotone ψ := monotone_of_hasDerivAt_nonneg hψ hψ'_nn
  let h₀ : ℝ → ℝ := fun t ↦ φ t - ψ 0 * t
  have hh₀_deriv : ∀ t : ℝ, HasDerivAt h₀ (ψ t - ψ 0) t := fun t ↦
    (((hφ t).sub ((hasDerivAt_id t).const_mul (ψ 0))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [ψ]; simp only [mul_one])
  have hh₀_cont : ContinuousOn h₀ (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hh₀_deriv t).continuousAt).continuousOn
  have hh₀_mono : MonotoneOn h₀ (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hh₀_cont
      (fun t _ ↦ (hh₀_deriv t).hasDerivWithinAt)
      fun t ht ↦ sub_nonneg.mpr (hmono_ψ (interior_subset ht))
  have h01 := hh₀_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  dsimp only [h₀, φ] at h01
  simp only [zero_smul, add_zero, mul_zero, sub_zero, one_smul, mul_one] at h01
  have hgrad := line_grad_zero hAsym hApsd b x y
  dsimp only [ψ, d] at h01 hgrad
  rw [add_sub_cancel x y, hgrad] at h01
  linarith

/-- Quadratic smoothness upper bound for `ellipsoidObj A b` with constant `‖A‖`. -/
theorem ellipsoidObj_quad_upper {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b x y : E) :
    ellipsoidObj A b y ≤ ellipsoidObj A b x + ⟪gradient (ellipsoidObj A b) x, y - x⟫_ℝ +
      ‖A‖ / 2 * ‖y - x‖ ^ 2 := by
  let d : E := y - x
  let M : ℝ := ‖A‖ * ‖d‖ ^ 2
  obtain ⟨hφ, hψ, _, hψ'_le⟩ := line_deriv_setup hAsym hApsd b x d
  let φ : ℝ → ℝ := fun t ↦ ellipsoidObj A b (x + t • d)
  let ψ : ℝ → ℝ := fun t ↦
    ⟪x + t • d, A d⟫_ℝ / Real.sqrt (1 + ⟪x + t • d, A (x + t • d)⟫_ℝ) + ⟪b, d⟫_ℝ
  let h₁ : ℝ → ℝ := fun t ↦ ψ t - M * t
  have hh₁_deriv : ∀ t : ℝ, HasDerivAt h₁
      ((⟪d, A d⟫_ℝ * (1 + ⟪x + t • d, A (x + t • d)⟫_ℝ) - ⟪x + t • d, A d⟫_ℝ ^ 2) /
        ((1 + ⟪x + t • d, A (x + t • d)⟫_ℝ) *
          Real.sqrt (1 + ⟪x + t • d, A (x + t • d)⟫_ℝ)) - M) t := fun t ↦
    (((hψ t).sub ((hasDerivAt_id t).const_mul M)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [mul_one])
  have hanti_h₁ : Antitone h₁ :=
    antitone_of_hasDerivAt_nonpos hh₁_deriv fun t ↦ sub_nonpos.mpr (hψ'_le t)
  let h₂ : ℝ → ℝ := fun t ↦ φ t - ψ 0 * t - (M / 2) * t ^ 2
  have hh₂_deriv : ∀ t : ℝ, HasDerivAt h₂ (ψ t - ψ 0 - M * t) t := fun t ↦ by
    have hsub := ((hφ t).sub ((hasDerivAt_id t).const_mul (ψ 0))).sub
      ((hasDerivAt_pow 2 t).const_mul (M / 2))
    refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [mul_one]; ring
  have hh₂_cont : ContinuousOn h₂ (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hh₂_deriv t).continuousAt).continuousOn
  have hh₂_anti : AntitoneOn h₂ (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hh₂_cont
      (fun t _ ↦ (hh₂_deriv t).hasDerivWithinAt) fun t ht ↦ by
        have hle := hanti_h₁ (mem_Ici.mp (interior_subset ht))
        dsimp only [h₁] at hle; simp only [mul_zero, sub_zero] at hle; linarith
  have h10 := hh₂_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  dsimp only [h₂, φ] at h10
  simp only [zero_smul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, one_smul, mul_one, one_pow] at h10
  have hgrad := line_grad_zero hAsym hApsd b x y
  dsimp only [ψ, M, d] at h10 hgrad
  rw [add_sub_cancel x y, hgrad] at h10
  linarith

/-- Smooth convexity `f \in \mathcal{F}_{\|A\|}(E)` for symmetric PSD `A` with `0 < ‖A‖`
(`main.tex:1561`, Footnote 4). -/
theorem isSmoothConvex_ellipsoidObj {A : E →L[ℝ] E} (hAsym : A.toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (hAnorm : 0 < ‖A‖) (b : E) :
    IsSmoothConvex ‖A‖ (ellipsoidObj A b) :=
  isSmoothConvex_of_quad_upper hAnorm (differentiable_ellipsoidObj hAsym hApsd b)
    (convexOn_ellipsoidObj hAsym hApsd b) (ellipsoidObj_quad_upper hAsym hApsd b)

/-- Smooth convexity `f \in \mathcal{F}_{\|A\|}(E)` for an invertible symmetric PSD operator
`A : E ≃L[ℝ] E` on a nontrivial Hilbert space. -/
theorem isSmoothConvex_ellipsoidObj_equiv [Nontrivial E] {A : E ≃L[ℝ] E}
    (hAsym : (A : E →L[ℝ] E).toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b : E) :
    IsSmoothConvex ‖(A : E →L[ℝ] E)‖ (ellipsoidObj (A : E →L[ℝ] E) b) := by
  have hAnorm : 0 < ‖(A : E →L[ℝ] E)‖ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hAv : (A : E →L[ℝ] E) v ≠ 0 := fun h0 ↦ hv (A.injective (by simpa using h0))
    exact norm_pos_iff.mpr fun hA0 ↦ hAv (by simp [hA0])
  exact isSmoothConvex_ellipsoidObj hAsym hApsd hAnorm b

end EllipsoidSmoothConvex

/-! ### Conjugate, Dual Domain, and Bounded-Dual Property (`main.tex:1561`, Footnote 4) -/

section EllipsoidConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma psd_symm_of_equiv {A : E ≃L[ℝ] E}
    (hAsym : (A : E →L[ℝ] E).toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (y : E) : 0 ≤ ⟪y, A.symm y⟫_ℝ := by
  have hy : (A : E →L[ℝ] E) (A.symm y) = y := A.apply_symm_apply y
  have heq : ⟪y, A.symm y⟫_ℝ = ⟪A.symm y, (A : E →L[ℝ] E) (A.symm y)⟫_ℝ := by
    calc ⟪y, A.symm y⟫_ℝ = ⟪(A : E →L[ℝ] E) (A.symm y), A.symm y⟫_ℝ := by rw [hy]
      _ = ⟪A.symm y, (A : E →L[ℝ] E) (A.symm y)⟫_ℝ := hAsym.apply_clm (A.symm y) (A.symm y)
  rw [heq]; exact hApsd (A.symm y)

private lemma ellipsoid_conj_term_eq (A : E →L[ℝ] E) (b q x : E) :
    ⟪x, q⟫_ℝ - ellipsoidObj A b x = ⟪q - b, x⟫_ℝ - Real.sqrt (1 + ⟪x, A x⟫_ℝ) := by
  rw [ellipsoidObj_apply, real_inner_comm q x, inner_sub_left]; ring

private lemma ellipsoid_ray_eval {A : E ≃L[ℝ] E} (b q : E) (t : ℝ) :
    let p := q - b; let x := t • A.symm p
    ⟪x, q⟫_ℝ - ellipsoidObj (A : E →L[ℝ] E) b x =
      t * ⟪p, A.symm p⟫_ℝ - Real.sqrt (1 + t ^ 2 * ⟪p, A.symm p⟫_ℝ) := by
  intro p x; rw [ellipsoid_conj_term_eq]
  have h1 : ⟪p, x⟫_ℝ = t * ⟪p, A.symm p⟫_ℝ := by dsimp [x]; rw [real_inner_smul_right]
  have h2 : ⟪x, (A : E →L[ℝ] E) x⟫_ℝ = t ^ 2 * ⟪p, A.symm p⟫_ℝ := by
    dsimp [x]; rw [map_smul, real_inner_smul_left, real_inner_smul_right,
      A.apply_symm_apply, real_inner_comm]
    ring
  rw [h1, h2]

/-- Explicit Fenchel conjugate value
`f^\star(q) = -\sqrt{1 - \langle q - b, A^{-1}(q - b) \rangle}` when
`\langle q - b, A^{-1}(q - b) \rangle \le 1` (`main.tex:1561`, Footnote 4). -/
theorem fenchelConjugate_ellipsoidObj_of_le {A : E ≃L[ℝ] E}
    (hAsym : (A : E →L[ℝ] E).toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b q : E)
    (hq : ⟪q - b, A.symm (q - b)⟫_ℝ ≤ 1) :
    TauCeti.fenchelConjugate (innerₗ E)
        (fun x ↦ (ellipsoidObj (A : E →L[ℝ] E) b x : EReal)) q =
      ((-Real.sqrt (1 - ⟪q - b, A.symm (q - b)⟫_ℝ) : ℝ) : EReal) := by
  let p : E := q - b; let ρ : ℝ := ⟪p, A.symm p⟫_ℝ
  have hρ_nn : 0 ≤ ρ := psd_symm_of_equiv hAsym hApsd p
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hq
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, ellipsoid_conj_term_eq]
    set s : ℝ := ⟪x, (A : E →L[ℝ] E) x⟫_ℝ
    have hs_nn : 0 ≤ s := hApsd x
    have hcs_sq : ⟪p, x⟫_ℝ ^ 2 ≤ ρ * s := by
      have hp_eq : ⟪p, x⟫_ℝ = ⟪A.symm p, (A : E →L[ℝ] E) x⟫_ℝ := by
        calc ⟪p, x⟫_ℝ = ⟪(A : E →L[ℝ] E) (A.symm p), x⟫_ℝ := by simp
          _ = ⟪A.symm p, (A : E →L[ℝ] E) x⟫_ℝ := hAsym.apply_clm (A.symm p) x
      rw [hp_eq]
      have hcs := psd_inner_sq_le hAsym hApsd (A.symm p) x
      have hsym_ρ : ⟪A.symm p, (A : E →L[ℝ] E) (A.symm p)⟫_ℝ = ρ := by
        simp [ρ, real_inner_comm]
      rw [hsym_ρ] at hcs; exact hcs
    have hpx_le : ⟪p, x⟫_ℝ ≤ Real.sqrt ρ * Real.sqrt s :=
      (Real.le_sqrt_of_sq_le hcs_sq).trans_eq (Real.sqrt_mul hρ_nn s)
    have hsum_sq : (Real.sqrt (1 - ρ) + Real.sqrt ρ * Real.sqrt s) ^ 2 ≤ 1 + s := by
      have hdiff : (1 + s) - (Real.sqrt (1 - ρ) + Real.sqrt ρ * Real.sqrt s) ^ 2 =
          (Real.sqrt ρ - Real.sqrt (1 - ρ) * Real.sqrt s) ^ 2 := by
        have h1 : Real.sqrt (1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt h1ρ_nn
        have h2 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ_nn
        have h3 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_nn
        ring_nf; rw [h1, h2, h3]; ring
      linarith [sq_nonneg (Real.sqrt ρ - Real.sqrt (1 - ρ) * Real.sqrt s)]
    linarith [Real.le_sqrt_of_sq_le hsum_sq]
  · rcases lt_or_eq_of_le hq with hρ_lt | hρ_eq
    · have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
      have hrt_pos : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr h1ρ_pos
      let c : ℝ := 1 / Real.sqrt (1 - ρ)
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (fun z ↦ (ellipsoidObj (A : E →L[ℝ] E) b z : EReal)) (c • A.symm p) q
      rw [innerₗ_apply_apply, ← EReal.coe_sub, ellipsoid_ray_eval] at hle
      have hsqrt_eq : Real.sqrt (1 + c ^ 2 * ρ) = 1 / Real.sqrt (1 - ρ) := by
        have hid : 1 + c ^ 2 * ρ = (1 / Real.sqrt (1 - ρ)) ^ 2 := by
          dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt h1ρ_pos.le]
          field_simp [h1ρ_pos.ne']; ring
        rw [hid, Real.sqrt_sq (by positivity)]
      have hval : c * ρ - Real.sqrt (1 + c ^ 2 * ρ) = -Real.sqrt (1 - ρ) := by
        rw [hsqrt_eq]; dsimp only [c]
        have hsq : Real.sqrt (1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt h1ρ_pos.le
        field_simp [hrt_pos.ne']; nlinarith
      change ((c * ρ - Real.sqrt (1 + c ^ 2 * ρ) : ℝ) : EReal) ≤ _ at hle
      rwa [hval] at hle
    · have hρ1 : ρ = 1 := hρ_eq
      rw [show ((-Real.sqrt (1 - ρ) : ℝ) : EReal) = 0 by simp [hρ1]]
      by_contra hlt; rw [not_le] at hlt
      have hbot : TauCeti.fenchelConjugate (innerₗ E)
          (fun z ↦ (ellipsoidObj (A : E →L[ℝ] E) b z : EReal)) q ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) q
      cases hfc : TauCeti.fenchelConjugate (innerₗ E)
          (fun z ↦ (ellipsoidObj (A : E →L[ℝ] E) b z : EReal)) q with
      | bot => exact hbot hfc
      | top => rw [hfc] at hlt; exact lt_irrefl ⊤ (lt_trans hlt (EReal.coe_lt_top 0))
      | coe r =>
        rw [hfc] at hlt
        have hr : r < 0 := EReal.coe_lt_coe_iff.mp hlt
        let t : ℝ := 1 / (-r); have ht_pos : 0 < t := div_pos one_pos (neg_pos.mpr hr)
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E)
          (fun z ↦ (ellipsoidObj (A : E →L[ℝ] E) b z : EReal)) (t • A.symm p) q
        rw [innerₗ_apply_apply, ← EReal.coe_sub, hfc, EReal.coe_le_coe_iff,
          ellipsoid_ray_eval] at hsub
        change t * ρ - Real.sqrt (1 + t ^ 2 * ρ) ≤ r at hsub
        rw [hρ1, mul_one, mul_one] at hsub
        have hsum_pos : 0 < t + Real.sqrt (1 + t ^ 2) := by positivity
        have hrat : t - Real.sqrt (1 + t ^ 2) = -(1 / (t + Real.sqrt (1 + t ^ 2))) := by
          have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hsum_pos.ne']; linarith
        have hrt_gt : t < Real.sqrt (1 + t ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
        have hinv : 1 / (t + Real.sqrt (1 + t ^ 2)) < 1 / (2 * t) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hhalf : -(1 / (2 * t)) = r / 2 := by dsimp only [t]; field_simp [hr.ne]
        linarith

/-- Divergence of the Fenchel conjugate to `⊤` outside the ellipsoid dual domain. -/
theorem fenchelConjugate_ellipsoidObj_of_gt {A : E ≃L[ℝ] E} (b q : E)
    (hq : 1 < ⟪q - b, A.symm (q - b)⟫_ℝ) :
    TauCeti.fenchelConjugate (innerₗ E)
        (fun x ↦ (ellipsoidObj (A : E →L[ℝ] E) b x : EReal)) q = ⊤ := by
  let p : E := q - b; let ρ : ℝ := ⟪p, A.symm p⟫_ℝ
  have hrt_lt : Real.sqrt ρ < ρ := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
    (by rw [Real.sq_sqrt (by linarith)]; nlinarith)
  have hgap : 0 < ρ - Real.sqrt ρ := sub_pos.mpr hrt_lt
  by_contra hne_top
  have hne_bot : TauCeti.fenchelConjugate (innerₗ E)
      (fun z ↦ (ellipsoidObj (A : E →L[ℝ] E) b z : EReal)) q ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) q
  cases hfc : TauCeti.fenchelConjugate (innerₗ E)
      (fun z ↦ (ellipsoidObj (A : E →L[ℝ] E) b z : EReal)) q with
  | bot => exact hne_bot hfc
  | top => exact hne_top hfc
  | coe r =>
    let t : ℝ := max 1 ((r + 2) / (ρ - Real.sqrt ρ))
    have ht_nn : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (fun z ↦ (ellipsoidObj (A : E →L[ℝ] E) b z : EReal)) (t • A.symm p) q
    rw [innerₗ_apply_apply, ← EReal.coe_sub, hfc, EReal.coe_le_coe_iff,
      ellipsoid_ray_eval] at hsub
    have hsqrt_le : Real.sqrt (1 + t ^ 2 * ρ) ≤ 1 + t * Real.sqrt ρ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt (by linarith)
      nlinarith [mul_nonneg ht_nn (Real.sqrt_nonneg ρ)]
    have hmul_ge : r + 2 ≤ t * (ρ - Real.sqrt ρ) := (div_le_iff₀ hgap).mp (le_max_right _ _)
    change t * ρ - Real.sqrt (1 + t ^ 2 * ρ) ≤ r at hsub
    linarith

/-- Membership characterization for the ellipsoid dual domain (`main.tex:1561`, Footnote 4). -/
theorem mem_dualDomain_ellipsoidObj_iff {A : E ≃L[ℝ] E}
    (hAsym : (A : E →L[ℝ] E).toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b q : E) :
    q ∈ dualDomain (ellipsoidObj (A : E →L[ℝ] E) b) ↔ ⟪q - b, A.symm (q - b)⟫_ℝ ≤ 1 := by
  rw [mem_dualDomain_iff]
  refine ⟨fun hne ↦ by_contra fun hnot ↦
      hne (fenchelConjugate_ellipsoidObj_of_gt b q (lt_of_not_ge hnot)),
    fun hle ↦ ?_⟩
  rw [fenchelConjugate_ellipsoidObj_of_le hAsym hApsd b q hle]; exact EReal.coe_ne_top _

/-- Explicit ellipsoid representation of `dom f^\ast` (`main.tex:1561`, Footnote 4). -/
theorem dualDomain_ellipsoidObj {A : E ≃L[ℝ] E}
    (hAsym : (A : E →L[ℝ] E).toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b : E) :
    dualDomain (ellipsoidObj (A : E →L[ℝ] E) b) = {q : E | ⟪q - b, A.symm (q - b)⟫_ℝ ≤ 1} := by
  ext q; exact mem_dualDomain_ellipsoidObj_iff hAsym hApsd b q

/-- Translated ellipsoid form `dom f^\ast = {p + b | \langle p, A^{-1} p \rangle \le 1}`
(`main.tex:1561`, Footnote 4). -/
theorem dualDomain_ellipsoidObj_eq_add {A : E ≃L[ℝ] E}
    (hAsym : (A : E →L[ℝ] E).toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b : E) :
    dualDomain (ellipsoidObj (A : E →L[ℝ] E) b) =
      {p + b | (p : E) (_ : ⟪p, A.symm p⟫_ℝ ≤ 1)} := by
  ext q; rw [mem_dualDomain_ellipsoidObj_iff hAsym hApsd b q]
  exact ⟨fun hq ↦ ⟨q - b, hq, sub_add_cancel q b⟩,
    fun ⟨p, hp, hq⟩ ↦ by simpa [← hq, add_sub_cancel_right] using hp⟩

/-- Real-valued Fenchel conjugate on `dom f^\ast`:
`(f^\ast q).toReal = -\sqrt{1 - \langle q - b, A^{-1}(q - b) \rangle}` (`main.tex:1561`,
Footnote 4). -/
theorem toReal_fenchelConjugate_ellipsoidObj {A : E ≃L[ℝ] E}
    (hAsym : (A : E →L[ℝ] E).toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b : E) {q : E}
    (hq : q ∈ dualDomain (ellipsoidObj (A : E →L[ℝ] E) b)) :
    (TauCeti.fenchelConjugate (innerₗ E)
        (fun x ↦ (ellipsoidObj (A : E →L[ℝ] E) b x : EReal)) q).toReal =
      -Real.sqrt (1 - ⟪q - b, A.symm (q - b)⟫_ℝ) := by
  have hle := (mem_dualDomain_ellipsoidObj_iff hAsym hApsd b q).mp hq
  rw [fenchelConjugate_ellipsoidObj_of_le hAsym hApsd b q hle, EReal.toReal_coe]

/-- Boundedness of the dual objective `f^\ast \le 0` (`main.tex:1561`). -/
theorem hasDualUpperBound_ellipsoidObj {A : E ≃L[ℝ] E}
    (hAsym : (A : E →L[ℝ] E).toLinearMap.IsSymmetric)
    (hApsd : ∀ z : E, 0 ≤ ⟪z, A z⟫_ℝ) (b : E) :
    HasDualUpperBound (ellipsoidObj (A : E →L[ℝ] E) b) 0 := by
  rw [hasDualUpperBound_iff]; intro q hq
  rw [toReal_fenchelConjugate_ellipsoidObj hAsym hApsd b hq]
  exact neg_nonpos.mpr (Real.sqrt_nonneg _)

end EllipsoidConjugate

/-! ### Concrete 2D Ellipsoid Example (`main.tex:1562-1564`) -/

section Ellipsoid2D

/-- Diagonal linear equivalence `A = \mathrm{diag}(8, 2)` on `EuclideanSpace ℝ (Fin 2)`
(`main.tex:1562`). -/
def ellipsoid2DOp : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![8 * x 0, 2 * x 1]
  invFun x := WithLp.toLp 2 ![x 0 / 8, x 1 / 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> (simp; linarith)
  continuous_toFun := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ![8 * x 0, 2 * x 1]) =
        fun x i ↦ if i = 0 then 8 * x 0 else 2 * x 1 := by ext x i; fin_cases i <;> simp
    rw [hfun]; refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  continuous_invFun := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ![x 0 / 8, x 1 / 2]) =
        fun x i ↦ if i = 0 then x 0 / 8 else x 1 / 2 := by ext x i; fin_cases i <;> simp
    rw [hfun]; refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).div_const 8
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).div_const 2

/-- Evaluation formula for `ellipsoid2DOp`. -/
@[simp] theorem ellipsoid2DOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ellipsoid2DOp x = WithLp.toLp 2 ![8 * x 0, 2 * x 1] := by rfl

/-- Inverse evaluation formula for `ellipsoid2DOp`. -/
@[simp] theorem ellipsoid2DOp_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ellipsoid2DOp.symm x = WithLp.toLp 2 ![x 0 / 8, x 1 / 2] := by rfl

/-- Shift vector `b = (3, 3)` in `EuclideanSpace ℝ (Fin 2)` (`main.tex:1562`). -/
def ellipsoid2DB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]

/-- Unfolding identity for `ellipsoid2DB`. -/
theorem ellipsoid2DB_def : ellipsoid2DB = WithLp.toLp 2 ![3, 3] := by rfl

/-- Symmetry of `ellipsoid2DOp`. -/
theorem ellipsoid2DOp_isSymmetric :
    ellipsoid2DOp.toContinuousLinearMap.toLinearMap.IsSymmetric := by
  change ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪ellipsoid2DOp x, y⟫_ℝ = ⟪x, ellipsoid2DOp y⟫_ℝ
  intro x y; rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [ellipsoid2DOp_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Positive-semidefiniteness of `ellipsoid2DOp`. -/
theorem ellipsoid2DOp_psd (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ⟪x, ellipsoid2DOp x⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [ellipsoid2DOp_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Exact operator norm `‖diag(8, 2)‖ = 8` (`main.tex:1562`). -/
theorem norm_ellipsoid2DOp : ‖ellipsoid2DOp.toContinuousLinearMap‖ = 8 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hsq : ‖ellipsoid2DOp.toContinuousLinearMap x‖ ^ 2 ≤ (8 * ‖x‖) ^ 2 := by
      rw [mul_pow, ContinuousLinearEquiv.coe_coe, ellipsoid2DOp_apply, PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e₀]
      nlinarith [norm_nonneg e₀]
    have hAe₀_norm : ‖ellipsoid2DOp.toContinuousLinearMap e₀‖ = 8 := by
      have hsq : ‖ellipsoid2DOp.toContinuousLinearMap e₀‖ ^ 2 = 64 := by
        rw [ContinuousLinearEquiv.coe_coe, ellipsoid2DOp_apply, PiLp.norm_sq_eq_of_L2,
          Fin.sum_univ_two]
        simp [e₀]; norm_num
      nlinarith [norm_nonneg (ellipsoid2DOp.toContinuousLinearMap e₀)]
    have hle := ellipsoid2DOp.toContinuousLinearMap.le_opNorm e₀
    rwa [he₀_norm, hAe₀_norm, mul_one] at hle

/-- Smooth convexity `f \in \mathcal{F}_8(\mathbb{R}^2)` for the 2D ellipsoid objective. -/
theorem ellipsoid2D_isSmoothConvex :
    IsSmoothConvex 8 (ellipsoidObj ellipsoid2DOp.toContinuousLinearMap ellipsoid2DB) := by
  have h := isSmoothConvex_ellipsoidObj_equiv ellipsoid2DOp_isSymmetric ellipsoid2DOp_psd
    ellipsoid2DB
  rwa [norm_ellipsoid2DOp] at h

/-- Bounded dual property `f^\star \le 0` for the 2D ellipsoid objective. -/
theorem ellipsoid2D_hasDualUpperBound :
    HasDualUpperBound (ellipsoidObj ellipsoid2DOp.toContinuousLinearMap ellipsoid2DB) 0 :=
  hasDualUpperBound_ellipsoidObj ellipsoid2DOp_isSymmetric ellipsoid2DOp_psd ellipsoid2DB

/-- Coordinate characterization of the 2D ellipsoid dual domain:
`((q 0 - 3)^2 / 8 + (q 1 - 3)^2 / 2 \le 1)`. -/
theorem mem_dualDomain_ellipsoid2D_iff (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ dualDomain (ellipsoidObj ellipsoid2DOp.toContinuousLinearMap ellipsoid2DB) ↔
      (q 0 - 3) ^ 2 / 8 + (q 1 - 3) ^ 2 / 2 ≤ 1 := by
  rw [mem_dualDomain_ellipsoidObj_iff ellipsoid2DOp_isSymmetric ellipsoid2DOp_psd ellipsoid2DB q,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [ellipsoid2DOp_symm_apply, ellipsoid2DB_def, PiLp.sub_apply, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  rw [show ((q 0 - 3) / 8) * (q 0 - 3) + ((q 1 - 3) / 2) * (q 1 - 3) =
    (q 0 - 3) ^ 2 / 8 + (q 1 - 3) ^ 2 / 2 by ring]

/-- Minimum-norm point of the 2D ellipsoid dual domain is `p^\star = (1, 2)` (`main.tex:1563`). -/
theorem ellipsoid2D_minNormPoint :
    minNormPoint (ellipsoidObj ellipsoid2DOp.toContinuousLinearMap ellipsoid2DB) =
      WithLp.toLp 2 ![1, 2] := by
  let f := ellipsoidObj ellipsoid2DOp.toContinuousLinearMap ellipsoid2DB
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hp₀_mem : p₀ ∈ dualDomain f := by
    rw [mem_dualDomain_ellipsoid2D_iff]; simp [p₀]; norm_num
  have hclosed : IsClosed (dualDomain f) := by
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦
        ⟪q - ellipsoid2DB, ellipsoid2DOp.symm (q - ellipsoid2DB)⟫_ℝ) :=
      (continuous_id.sub continuous_const).inner
        (ellipsoid2DOp.symm.continuous.comp (continuous_id.sub continuous_const))
    rw [dualDomain_ellipsoidObj ellipsoid2DOp_isSymmetric ellipsoid2DOp_psd ellipsoid2DB]
    exact isClosed_le hcont continuous_const
  have hmin : ∀ q ∈ closure (dualDomain f), ‖p₀‖ ≤ ‖q‖ := by
    intro q hq
    rw [hclosed.closure_eq, mem_dualDomain_ellipsoid2D_iff] at hq
    have hinner : 0 ≤ ⟪q - p₀, p₀⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, p₀,
        RCLike.inner_apply, conj_trivial]
      have hid : (q 0 - 3) ^ 2 / 8 + (q 1 - 3) ^ 2 / 2 =
          1 - (1 * (q 0 - 1) + 2 * (q 1 - 2)) / 2 +
            (q 0 - 1) ^ 2 / 8 + (q 1 - 2) ^ 2 / 2 := by ring
      nlinarith [sq_nonneg (q 0 - 1), sq_nonneg (q 1 - 2)]
    have hsq : ‖p₀‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      have hexp : ‖q‖ ^ 2 = ‖p₀‖ ^ 2 + 2 * ⟪p₀, q - p₀⟫_ℝ + ‖q - p₀‖ ^ 2 := by
        simpa [add_sub_cancel] using norm_add_sq_real p₀ (q - p₀)
      rw [real_inner_comm (q - p₀) p₀] at hexp
      linarith [sq_nonneg ‖q - p₀‖]
    exact (sq_le_sq₀ (norm_nonneg p₀) (norm_nonneg q)).mp hsq
  exact (ellipsoid2D_isSmoothConvex.eq_minNormPoint_of_isMinOn
    (subset_closure hp₀_mem) hmin).symm

/-- Attainment of the minimum-norm point in `dom f^\ast` for the 2D ellipsoid objective. -/
theorem ellipsoid2D_hasMinNormPoint :
    HasMinNormPoint (ellipsoidObj ellipsoid2DOp.toContinuousLinearMap ellipsoid2DB) := by
  rw [hasMinNormPoint_iff, ellipsoid2D_minNormPoint, mem_dualDomain_ellipsoid2D_iff]
  simp; norm_num

/-- The 2D ellipsoid objective is lower-unbounded (`p^\star = (1, 2) \ne 0`). -/
theorem ellipsoid2D_not_bddBelow :
    ¬ BddBelow (Set.range (ellipsoidObj ellipsoid2DOp.toContinuousLinearMap ellipsoid2DB)) := by
  refine ellipsoid2D_isSmoothConvex.not_bddBelow_of_minNormPoint_ne_zero ?_
  rw [ellipsoid2D_minNormPoint]
  intro h0
  have hev := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp at hev

/-- Exact infimum `\inf g = 0` of the shifted 2D ellipsoid objective (`main.tex:1563`). -/
theorem ellipsoid2D_iInf_shiftedObj :
    ⨅ x : EuclideanSpace ℝ (Fin 2),
      shiftedObj (ellipsoidObj ellipsoid2DOp.toContinuousLinearMap ellipsoid2DB) x = 0 := by
  let f := ellipsoidObj ellipsoid2DOp.toContinuousLinearMap ellipsoid2DB
  have hdiv :=
    dualDivReal_minNormPoint_eq ellipsoid2D_hasMinNormPoint (0 : EuclideanSpace ℝ (Fin 2))
  have hf0 : f 0 = 1 := ellipsoidObj_zero _ _
  have hconj :
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (f z : EReal)) (minNormPoint f)).toReal = 0 := by
    rw [toReal_fenchelConjugate_ellipsoidObj ellipsoid2DOp_isSymmetric ellipsoid2DOp_psd
        ellipsoid2DB (hasMinNormPoint_iff.mp ellipsoid2D_hasMinNormPoint),
      ellipsoid2D_minNormPoint, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [ellipsoid2DOp_symm_apply, ellipsoid2DB_def, PiLp.sub_apply, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hdiv_val : dualDivReal f 0 (minNormPoint f) = 1 := by
    rw [dualDivReal_def, hf0, hconj, inner_zero_right]; ring
  have hsh0 : shiftedObj f 0 = 1 := by
    rw [shiftedObj_apply, hf0, inner_zero_right, sub_zero]
  change dualDivReal f 0 (minNormPoint f) = shiftedObj f 0 - ⨅ x, shiftedObj f x at hdiv
  linarith

end Ellipsoid2D

end Papers.arxiv_2602_08618

end
