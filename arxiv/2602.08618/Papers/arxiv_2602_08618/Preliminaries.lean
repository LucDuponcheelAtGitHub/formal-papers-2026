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

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Papers.arxiv_2602_08618.Defs

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Preliminaries on Smooth Convex Functions, Dual Space, and Minimum-Norm Points

Formalizes Section 2 of Keiya Sakabe, *"Nesterov's Accelerated
Gradient for Unbounded Convex Functions Finds the Minimum-Norm Point in the Dual Space"*
(`arXiv:2602.08618`).

## Main declarations

* `IsSmoothConvex` calculus, tangent, and shifted-objective bridges (`isSmoothConvex_sub_inner`).
* `convex_iff_tangent_le_of_hasFDerivWithinAt`, `convexOn_univ_iff_tangent_le`.
* `smooth_convex_tfae`, `isSmoothConvex_of_quad_upper`.
* `IsSmoothConvex.norm_grad_sq_le_two_mul_sub_iInf`, `IsSmoothConvex.norm_grad_sq_ereal_le`.
* `dualDiv_lt_top_iff`, `dualDivReal_nonneg`, `dualDivReal_grad_eq_bregmanDivergence`
  (`\label{dfn:divergence}` and remark).
* `range_gradient_subset_dualDomain`, `dualDomain_subset_closure_range_gradient`,
  `closure_dualDomain_eq_closure_range_gradient`.
* `IsSmoothConvex.minNormPoint_mem_closure`, `IsSmoothConvex.norm_minNormPoint_le`,
  `IsSmoothConvex.minNormPoint_eq_zero_of_bddBelow` (`\label{dfn:minimum-norm point}` and remark).
* `IsSmoothConvex.inner_sub_minNormPoint_nonneg`, `IsSmoothConvex.norm_sub_minNormPoint_sq_le`,
  `IsSmoothConvex.inner_grad_shiftedObj_minNormPoint_nonneg`,
  `IsSmoothConvex.shiftedObj_le_add_smul_minNormPoint`,
  `IsSmoothConvex.hasMinNormPoint_iff_bddBelow_shiftedObj`,
  `IsSmoothConvex.dualDivReal_minNormPoint_eq` (`\label{prop:pg}` (a)–(f)).

## Source correspondence

* `main.tex`: Section 2 (`\label{sec:preliminaries}`,
  L320–L419).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2602_08618

/-! ### `IsSmoothConvex` API and Shifted Objectives -/

section SmoothConvexAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global Fréchet derivative of `f ∈ IsSmoothConvex L` at `x`. -/
theorem IsSmoothConvex.hasFDerivAt {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (x : E) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  hf.hasLipschitzGrad.hasFDerivAt x

/-- Global gradient witness of `f ∈ IsSmoothConvex L` at `x`. -/
theorem IsSmoothConvex.hasGradientAt {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (x : E) :
    HasGradientAt f (gradient f x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf.hasFDerivAt x)

/-- Global differentiability of `f ∈ IsSmoothConvex L`. -/
theorem IsSmoothConvex.differentiable {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) :
    Differentiable ℝ f := fun x ↦
  (hf.hasFDerivAt x).differentiableAt

/-- Global continuity of `f ∈ IsSmoothConvex L`. -/
theorem IsSmoothConvex.continuous {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) :
    Continuous f :=
  hf.hasLipschitzGrad.continuous

/-- Global continuity of `gradient f` for `f ∈ IsSmoothConvex L`. -/
theorem IsSmoothConvex.continuous_grad {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) :
    Continuous (gradient f) :=
  hf.hasLipschitzGrad.continuous_grad

/-- Global `L`-Lipschitz bound on `gradient f`. -/
theorem IsSmoothConvex.lipschitz {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  hf.hasLipschitzGrad.lipschitz x y

/-- Monotonicity of `IsSmoothConvex` in `L ≤ L'`. -/
theorem IsSmoothConvex.mono {L L' : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (hLL' : L ≤ L') :
    IsSmoothConvex L' f := by
  rw [isSmoothConvex_iff]
  exact ⟨hf.pos.trans_le hLL', hf.convexOn, hf.hasLipschitzGrad.mono hLL'⟩

/-- First-order convexity tangent lower bound `f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y`. -/
theorem IsSmoothConvex.add_inner_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (x y : E) :
    f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y :=
  hf.convexOn.add_inner_le_of_hasFDerivAt (hf.hasFDerivAt x) y

/-- Quadratic smoothness upper bound `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L/2 * ‖y - x‖^2`. -/
theorem IsSmoothConvex.apply_le_add_inner_add_div {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (x y : E) : f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- Gradient of `x ↦ f x - ⟪p, x⟫_ℝ` for differentiable `f`. -/
theorem gradient_sub_inner {f : E → ℝ} (hdiff : Differentiable ℝ f) (p x : E) :
    gradient (fun z ↦ f z - ⟪p, z⟫_ℝ) x = gradient f x - p := by
  have hlin : HasFDerivAt (fun z : E ↦ ⟪p, z⟫_ℝ) (innerSL ℝ p) x :=
    (innerSL ℝ p).hasFDerivAt
  have hsub : HasFDerivAt (fun z ↦ f z - ⟪p, z⟫_ℝ) (innerSL ℝ (gradient f x - p)) x := by
    have h1 := (hdiff x).hasGradientAt.hasFDerivAt.sub hlin
    refine h1.congr_fderiv ?_
    ext v
    simp
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsub).gradient

/-- Linearly tilting `f ∈ IsSmoothConvex L` preserves `IsSmoothConvex L`. -/
theorem IsSmoothConvex.sub_inner {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (p : E) :
    IsSmoothConvex L (fun z ↦ f z - ⟪p, z⟫_ℝ) := by
  rw [isSmoothConvex_iff]
  refine ⟨hf.pos, ?_, hf.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hconv := hf.convexOn.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hconv ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith
  · have hlin : HasFDerivAt (fun z : E ↦ ⟪p, z⟫_ℝ) (innerSL ℝ p) x :=
      (innerSL ℝ p).hasFDerivAt
    have hsub := (hf.hasFDerivAt x).sub hlin
    rw [gradient_sub_inner hf.differentiable p x]
    refine hsub.congr_fderiv ?_
    ext v
    simp
  · rw [gradient_sub_inner hf.differentiable p x, gradient_sub_inner hf.differentiable p y]
    simpa [sub_sub_sub_cancel_right] using hf.lipschitz x y

end SmoothConvexAPI

/-! ### Convexity and Smoothness Characterizations (`prop:convexity`, `prop:smoothness`) -/

section ConvexSmoothChar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **First-order convexity characterization** for an extended-real
function `f : E → EReal` (`f ≠ ⊥` everywhere) differentiable within `effDom f` with inner
gradient `g`. -/
theorem convex_iff_tangent_le_of_hasFDerivWithinAt {f : E → EReal} {g : E → E}
    (hbot : ∀ x, f x ≠ ⊥)
    (hg : ∀ x ∈ effDom f,
      HasFDerivWithinAt (fun z ↦ (f z).toReal) (innerSL ℝ (g x)) (effDom f) x) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ↔
      Convex ℝ (effDom f) ∧
        ∀ x ∈ effDom f, ∀ y ∈ effDom f, (f x).toReal + ⟪g x, y - x⟫_ℝ ≤ (f y).toReal := by
  constructor
  · intro hf
    have hdom : Convex ℝ (effDom f) := by
      simpa [effDom_def] using TauCeti.convex_setOf_ne_top hf
    have hconv : ConvexOn ℝ (effDom f) (fun z ↦ (f z).toReal) := by
      simpa [effDom_def] using TauCeti.convexOn_toReal hf hbot
    refine ⟨hdom, fun x hx y hy ↦ ?_⟩
    simpa [innerSL_apply_apply] using
      (convexOn_iff_tangent_le_of_hasFDerivWithinAt hdom hg).mp hconv y hy x hx
  · rintro ⟨hdom, htan⟩
    have hconv : ConvexOn ℝ (effDom f) (fun z ↦ (f z).toReal) :=
      (convexOn_iff_tangent_le_of_hasFDerivWithinAt hdom hg).mpr fun x hx y hy ↦ by
        simpa [innerSL_apply_apply] using htan y hy x hx
    classical
    have hepi : {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} =
        {p : E × ℝ | (if p.1 ∈ effDom f then ((f p.1).toReal : EReal) else ⊤) ≤
          (p.2 : EReal)} := by
      ext ⟨z, r⟩
      simp only [mem_ofPred_eq]
      split_ifs with hz
      · rw [EReal.coe_toReal (mem_effDom_iff.mp hz) (hbot z)]
      · rw [not_not.mp (mt mem_effDom_iff.mpr hz)]
    rw [hepi]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv

/-- **Global first-order convexity characterization** for a
differentiable finite-valued function `f : E → ℝ`. -/
theorem convexOn_univ_iff_tangent_le {f : E → ℝ} (hf : Differentiable ℝ f) :
    ConvexOn ℝ univ f ↔ ∀ x y : E, f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  simpa using convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ (hf x).hasGradientAt)

/-- **Characterization of `L`-smooth convexity**: for a globally
differentiable convex function `f : E → ℝ` and `L > 0`, `L`-Lipschitz gradient, quadratic upper
bound, and quadratic cocoercive lower bound are equivalent. -/
theorem smooth_convex_tfae {L : ℝ} (hL : 0 < L) {f : E → ℝ} (hdiff : Differentiable ℝ f)
    (hconv : ConvexOn ℝ univ f) :
    List.TFAE [
      ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖,
      ∀ x y : E, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2,
      ∀ x y : E,
        f x + ⟪gradient f x, y - x⟫_ℝ + 1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y
    ] := by
  have hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
    fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff x).hasGradientAt
  tfae_have 1 → 2 := fun h1 x y ↦
    TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq ⟨hL.le, hderiv, h1⟩ x y
  tfae_have 2 → 3 := fun h2 x y ↦ by
    let v : E := y - (1 / L) • (gradient f y - gradient f x)
    have htan : f x + ⟪gradient f x, v - x⟫_ℝ ≤ f v :=
      hconv.add_inner_le_of_hasFDerivAt (hderiv x) v
    have hupp := h2 y v
    have hvy : v - y = -(1 / L) • (gradient f y - gradient f x) := by
      simp only [v, sub_sub_cancel_left, neg_smul]
    have hvx : v - x = (y - x) - (1 / L) • (gradient f y - gradient f x) := by
      simp only [v]; abel
    have hnorm : ‖v - y‖ ^ 2 = (1 / L) ^ 2 * ‖gradient f y - gradient f x‖ ^ 2 := by
      rw [hvy, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), mul_pow]
    have hinner1 : ⟪gradient f y, v - y⟫_ℝ =
        -(1 / L * ⟪gradient f y, gradient f y - gradient f x⟫_ℝ) := by
      rw [hvy, real_inner_smul_right]; ring
    have hinner2 : ⟪gradient f x, v - x⟫_ℝ =
        ⟪gradient f x, y - x⟫_ℝ - 1 / L * ⟪gradient f x, gradient f y - gradient f x⟫_ℝ := by
      rw [hvx, inner_sub_right, real_inner_smul_right]
    have hdiff_scaled :
        1 / L * ⟪gradient f y, gradient f y - gradient f x⟫_ℝ -
          1 / L * ⟪gradient f x, gradient f y - gradient f x⟫_ℝ =
          1 / L * ‖gradient f y - gradient f x‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
    have hLne : L ≠ 0 := hL.ne'
    have hcalc : 1 / L * ‖gradient f y - gradient f x‖ ^ 2 -
        L / 2 * ((1 / L) ^ 2 * ‖gradient f y - gradient f x‖ ^ 2) =
        1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 := by
      field_simp; ring
    rw [hnorm, hinner1] at hupp
    rw [hinner2] at htan
    linarith
  tfae_have 3 → 1 := fun h3 x y ↦ by
    have hxy := h3 x y
    have hyx := h3 y x
    have hswap : ⟪gradient f y, x - y⟫_ℝ = -⟪gradient f y, y - x⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hsub : ⟪gradient f y - gradient f x, y - x⟫_ℝ =
        ⟪gradient f y, y - x⟫_ℝ - ⟪gradient f x, y - x⟫_ℝ := inner_sub_left _ _ _
    have hnorm_rev : ‖gradient f x - gradient f y‖ = ‖gradient f y - gradient f x‖ :=
      norm_sub_rev _ _
    rw [hnorm_rev] at hyx
    have hLne : L ≠ 0 := hL.ne'
    have hhalf : 1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 +
        1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 =
        1 / L * ‖gradient f y - gradient f x‖ ^ 2 := by
      field_simp; ring
    have hquad : 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
        ⟪gradient f y - gradient f x, y - x⟫_ℝ := by
      rw [hnorm_rev]; linarith
    have hcs : ⟪gradient f y - gradient f x, y - x⟫_ℝ ≤
        ‖gradient f y - gradient f x‖ * ‖y - x‖ := by
      calc ⟪gradient f y - gradient f x, y - x⟫_ℝ
          ≤ |⟪gradient f y - gradient f x, y - x⟫_ℝ| := le_abs_self _
        _ ≤ ‖gradient f y - gradient f x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
    have hmul : ‖gradient f x - gradient f y‖ ^ 2 ≤
        L * (‖gradient f x - gradient f y‖ * ‖x - y‖) := by
      have h1 : 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
          ‖gradient f x - gradient f y‖ * ‖x - y‖ := by
        calc 1 / L * ‖gradient f x - gradient f y‖ ^ 2
            ≤ ⟪gradient f y - gradient f x, y - x⟫_ℝ := hquad
          _ ≤ ‖gradient f y - gradient f x‖ * ‖y - x‖ := hcs
          _ = ‖gradient f x - gradient f y‖ * ‖x - y‖ := by
            rw [hnorm_rev, norm_sub_rev x y]
      have h2 := mul_le_mul_of_nonneg_left h1 hL.le
      rwa [← mul_assoc, mul_one_div_cancel hLne, one_mul] at h2
    by_cases h0 : ‖gradient f x - gradient f y‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖gradient f x - gradient f y‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  tfae_finish

/-- Cocoercive quadratic lower bound `(iii)` for `IsSmoothConvex`. -/
theorem IsSmoothConvex.cocoercive_sub_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (x y : E) :
    f x + ⟪gradient f x, y - x⟫_ℝ + 1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y := by
  have h3 : ∀ u v : E,
      f u + ⟪gradient f u, v - u⟫_ℝ + 1 / (2 * L) * ‖gradient f v - gradient f u‖ ^ 2 ≤ f v :=
    ((smooth_convex_tfae hf.pos hf.differentiable hf.convexOn).out 1 3).mp hf.lipschitz
  exact h3 x y

/-- Construct `IsSmoothConvex L f` from global differentiability, convexity, and the quadratic
smoothness upper bound (`prop:smoothness` `(ii) → (i)`). -/
theorem isSmoothConvex_of_quad_upper {L : ℝ} (hL : 0 < L) {f : E → ℝ}
    (hdiff : Differentiable ℝ f) (hconv : ConvexOn ℝ univ f)
    (hquad : ∀ x y : E, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    IsSmoothConvex L f := by
  rw [isSmoothConvex_iff]
  exact ⟨hL, hconv, hL.le,
    fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff x).hasGradientAt,
    ((smooth_convex_tfae hL hdiff hconv).out 2 1).mp hquad⟩

/-- One-step gradient-norm bound (`\label{cor:smoothness}` before taking the infimum). -/
theorem IsSmoothConvex.norm_grad_sq_le_two_mul_sub_step {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (x : E) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - f (x - (1 / L) • gradient f x)) := by
  have hL : 0 < L := hf.pos
  have hupp := hf.apply_le_add_inner_add_div x (x - (1 / L) • gradient f x)
  have hsub : (x - (1 / L) • gradient f x) - x = -(1 / L) • gradient f x := by
    simp only [sub_sub_cancel_left, neg_smul]
  rw [hsub, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity), mul_pow] at hupp
  have hLne : L ≠ 0 := hL.ne'
  have h1 : 1 / L * ‖gradient f x‖ ^ 2 - L / 2 * ((1 / L) ^ 2 * ‖gradient f x‖ ^ 2) =
      1 / (2 * L) * ‖gradient f x‖ ^ 2 := by
    field_simp; ring
  have h2 : 1 / (2 * L) * ‖gradient f x‖ ^ 2 ≤ f x - f (x - (1 / L) • gradient f x) := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * L)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at h3

/-- **Gradient norm upper bound**: for bounded-below
`f ∈ IsSmoothConvex L`, `‖∇f(x)‖^2 ≤ 2 L (f(x) - inf_{x'} f(x'))`. -/
theorem IsSmoothConvex.norm_grad_sq_le_two_mul_sub_iInf {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hbdd : BddBelow (Set.range f)) (x : E) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - ⨅ x', f x') := by
  have hstep := hf.norm_grad_sq_le_two_mul_sub_step x
  have hinf : ⨅ x', f x' ≤ f (x - (1 / L) • gradient f x) :=
    ciInf_le hbdd (x - (1 / L) • gradient f x)
  nlinarith [hf.nonneg]

/-- Unconditional `EReal` form of `\label{cor:smoothness}` (valid even when `inf f = -∞`). -/
theorem IsSmoothConvex.norm_grad_sq_ereal_le {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (x : E) :
    ((‖gradient f x‖ ^ 2 : ℝ) : EReal) ≤
      ((2 * L : ℝ) : EReal) * ((f x : EReal) - ⨅ x', (f x' : EReal)) := by
  have hstep := hf.norm_grad_sq_le_two_mul_sub_step x
  have h1 : ((‖gradient f x‖ ^ 2 : ℝ) : EReal) ≤
      (((2 * L) * (f x - f (x - (1 / L) • gradient f x)) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr hstep
  have hinf : ⨅ x', (f x' : EReal) ≤ (f (x - (1 / L) • gradient f x) : EReal) :=
    iInf_le (fun x' ↦ (f x' : EReal)) (x - (1 / L) • gradient f x)
  have hsub : ((f x - f (x - (1 / L) • gradient f x) : ℝ) : EReal) ≤
      (f x : EReal) - ⨅ x', (f x' : EReal) := by
    rw [EReal.coe_sub]
    conv_lhs => rw [sub_eq_add_neg]
    conv_rhs => rw [sub_eq_add_neg]
    exact add_le_add_right (EReal.neg_le_neg_iff.mpr hinf) (f x : EReal)
  have hmul : (((2 * L) * (f x - f (x - (1 / L) • gradient f x)) : ℝ) : EReal) ≤
      ((2 * L : ℝ) : EReal) * ((f x : EReal) - ⨅ x', (f x' : EReal)) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.mpr (mul_nonneg zero_le_two hf.nonneg))
  exact h1.trans hmul

end ConvexSmoothChar

/-! ### Dual Divergence and Dual Space (`dfn:divergence`, `prop:dual_space`) -/

section DualDivAndSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finiteness characterization (`\label{dfn:divergence}` remark): for proper `f : E → EReal`,
`D_f(x, p) < ⊤ ↔ x ∈ dom f ∧ p ∈ dom f⋆`. -/
theorem dualDiv_lt_top_iff {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hprop : ∃ x₀, f x₀ ≠ ⊤)
    (x p : E) :
    dualDiv f x p < ⊤ ↔
      x ∈ effDom f ∧ p ∈ effDom (TauCeti.fenchelConjugate (innerₗ E) f) := by
  obtain ⟨x₀, hx₀⟩ := hprop
  have hc_ne_bot : TauCeti.fenchelConjugate (innerₗ E) f p ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀ p
  rw [dualDiv_def, mem_effDom_iff, mem_effDom_iff, lt_top_iff_ne_top]
  have hsub_ne_top : f x + TauCeti.fenchelConjugate (innerₗ E) f p - ((⟪p, x⟫_ℝ : ℝ) : EReal) ≠
      ⊤ ↔ f x + TauCeti.fenchelConjugate (innerₗ E) f p ≠ ⊤ := by
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact ⟨fun h htop ↦ h (by rw [htop, EReal.top_add_coe]),
      fun h ↦ EReal.add_ne_top h (EReal.coe_ne_top _)⟩
  rw [hsub_ne_top]
  exact ⟨fun h ↦ ⟨fun hx ↦ h (by rw [hx, EReal.top_add_of_ne_bot hc_ne_bot]),
      fun hp ↦ h (by rw [hp, EReal.add_top_of_ne_bot (hbot x)])⟩,
    fun ⟨hx, hp⟩ ↦ EReal.add_ne_top hx hp⟩

/-- Nonnegativity of extended-real dual divergence (`D_f(x, p) ≥ 0`) by Fenchel-Young. -/
theorem dualDiv_nonneg {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hprop : ∃ x₀, f x₀ ≠ ⊤)
    (x p : E) : 0 ≤ dualDiv f x p := by
  obtain ⟨x₀, hx₀⟩ := hprop
  have hfy : ((⟪p, x⟫_ℝ : ℝ) : EReal) ≤ f x + TauCeti.fenchelConjugate (innerₗ E) f p := by
    simpa [innerₗ_apply_apply, real_inner_comm] using
      TauCeti.le_add_fenchelConjugate (innerₗ E) (hbot x)
        (TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀ p)
  have hzero : (0 : EReal) = ((⟪p, x⟫_ℝ : ℝ) : EReal) - ((⟪p, x⟫_ℝ : ℝ) : EReal) :=
    (EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).symm
  rw [dualDiv_def, hzero, sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_left hfy _

/-- Nonnegativity of `dualDivReal f x p` when `p ∈ dualDomain f`. -/
theorem dualDivReal_nonneg {f : E → ℝ} {p : E} (hp : p ∈ dualDomain f) (x : E) :
    0 ≤ dualDivReal f x p := by
  rw [dualDivReal_def]
  have hle := TauCeti.inner_le_add_toReal_fenchelConjugate (mem_dualDomain_iff.mp hp) x
  rw [real_inner_comm] at hle
  linarith

/-- Bridge between `dualDivReal` and `dualDiv` when `p ∈ dualDomain f`. -/
theorem coe_dualDivReal_eq_dualDiv {f : E → ℝ} {p : E} (hp : p ∈ dualDomain f) (x : E) :
    ((dualDivReal f x p : ℝ) : EReal) = dualDiv (fun z ↦ (f z : EReal)) x p := by
  rw [dualDivReal_def, dualDiv_def, EReal.coe_sub, EReal.coe_add,
    TauCeti.coe_toReal_fenchelConjugate_coe (mem_dualDomain_iff.mp hp)]

/-- Dual divergence `D_f(x, p)` is lower semicontinuous in `(x, p)` / in `p` via conjugate LSC. -/
theorem fenchelConjugate_coe_le_of_mem_closure_dualDomain {f : E → ℝ} {M : ℝ}
    (hM : HasDualUpperBound f M) {p : E} (hp : p ∈ closure (dualDomain f)) :
    TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p ≤ (M : EReal) := by
  have hlsc : LowerSemicontinuous (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))) :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _
  have hclosed : IsClosed {q : E |
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) q ≤ (M : EReal)} :=
    hlsc.isClosed_preimage (M : EReal)
  have hsub : dualDomain f ⊆
      {q : E | TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) q ≤ (M : EReal)} := by
    intro q hq
    have hq_top := mem_dualDomain_iff.mp hq
    change TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) q ≤ (M : EReal)
    rw [← TauCeti.coe_toReal_fenchelConjugate_coe hq_top, EReal.coe_le_coe_iff]
    exact hasDualUpperBound_iff.mp hM q hq
  exact hclosed.closure_subset_iff.mpr hsub hp

section CompleteDualSpace

variable [CompleteSpace E]

/-- Every gradient `gradient f x` of `f ∈ IsSmoothConvex L` lies in `dualDomain f`. -/
theorem gradient_mem_dualDomain {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (x : E) :
    gradient f x ∈ dualDomain f :=
  mem_dualDomain_iff.mpr (TauCeti.fenchelConjugate_coe_grad_ne_top hf.convexOn (hf.hasFDerivAt x))

/-- Explicit Fenchel conjugate value `(f⋆ (gradient f x)).toReal = ⟪gradient f x, x⟫_ℝ - f x`. -/
theorem toReal_fenchelConjugate_grad {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (x : E) :
    (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) (gradient f x)).toReal =
      ⟪gradient f x, x⟫_ℝ - f x := by
  rw [TauCeti.toReal_fenchelConjugate_coe_grad hf.convexOn (hf.hasFDerivAt x), real_inner_comm]

/-- At `p = gradient f y`, `dualDivReal f x (gradient f y)` equals `bregmanDivergence f x y`. -/
theorem dualDivReal_grad_eq_bregmanDivergence {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (x y : E) : dualDivReal f x (gradient f y) = bregmanDivergence f x y := by
  rw [dualDivReal_def, toReal_fenchelConjugate_grad hf y,
    (hf.hasFDerivAt y).bregmanDivergence_eq x, innerSL_apply_apply, inner_sub_right]
  ring

/-- First inclusion of `\label{prop:dual_space}`: `∇f(E) ⊆ dom f⋆`. -/
theorem range_gradient_subset_dualDomain {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) :
    Set.range (gradient f) ⊆ dualDomain f := by
  rintro p ⟨x, rfl⟩
  exact gradient_mem_dualDomain hf x

/-- Second inclusion of `\label{prop:dual_space}`: in finite-dimensional Euclidean space `E`,
`dom f⋆ ⊆ closure (∇f(E))`. -/
theorem dualDomain_subset_closure_range_gradient [FiniteDimensional ℝ E] {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) :
    dualDomain f ⊆ closure (Set.range (gradient f)) := by
  intro p hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let M : ℝ := f 0 + (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p).toReal
  have hMnn : 0 ≤ M := by
    have h0 := dualDivReal_nonneg hp 0
    rw [dualDivReal_def, inner_zero_right, sub_zero] at h0
    exact h0
  let δ : ℝ := ε ^ 2 / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  let h : E → ℝ := fun x ↦ f x - ⟪p, x⟫_ℝ + (δ / 2) * ‖x‖ ^ 2
  have hgrad_h : ∀ x, HasGradientAt h (gradient f x - p + δ • x) x := fun x ↦ by
    have h1 := ((hf.sub_inner p).hasFDerivAt x)
    rw [gradient_sub_inner hf.differentiable p x] at h1
    have h2 : HasFDerivAt (fun z : E ↦ (δ / 2) * ‖z‖ ^ 2) (innerSL ℝ (δ • x)) x := by
      have hh := (hasFDerivAt_half_norm_sq x).const_smul δ
      refine hh.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) |>.congr_fderiv ?_
      · simp [smul_eq_mul]; ring
      · ext v; simp [innerSL_apply_apply]
    have h12 : HasFDerivAt h (innerSL ℝ (gradient f x - p + δ • x)) x := by
      have hsum := (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact hsum.congr_fderiv (by ext v; simp [map_add])
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr h12
  have hsc : StrongConvexOn univ δ h := by
    refine (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hgrad_h x)).mpr fun x _ y _ ↦ ?_
    have htan := (hf.sub_inner p).add_inner_le x y
    rw [gradient_sub_inner hf.differentiable p x] at htan
    have hquad : (δ / 2) * ‖x‖ ^ 2 + ⟪δ • x, y - x⟫_ℝ + δ / 2 * ‖y - x‖ ^ 2 =
        (δ / 2) * ‖y‖ ^ 2 := by
      have hy : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        simpa [add_sub_cancel] using norm_add_sq_real x (y - x)
      rw [real_inner_smul_left, hy]
      ring
    have hinner_add : ⟪gradient f x - p + δ • x, y - x⟫_ℝ =
        ⟪gradient f x - p, y - x⟫_ℝ + ⟪δ • x, y - x⟫_ℝ := inner_add_left _ _ _
    dsimp only [h]
    linarith
  obtain ⟨xδ, hxδ, -⟩ := existsUnique_isMinOn_of_strongConvexOn hδ hsc
  have hstat : gradient f xδ - p + δ • xδ = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn
      (hsc.convexOn (fun _ ↦ by positivity)) hgrad_h xδ).mp hxδ
  have hgrad_eq : p - gradient f xδ = δ • xδ := by
    have hneg := eq_neg_of_add_eq_zero_left hstat
    calc p - gradient f xδ = -(gradient f xδ - p) := by abel
      _ = -(-(δ • xδ)) := congrArg Neg.neg hneg
      _ = δ • xδ := neg_neg _
  have hxδ_le : h xδ ≤ h 0 := hxδ (mem_univ 0)
  have h0_eq : h 0 = f 0 := by simp [h]
  rw [h0_eq] at hxδ_le
  have hfy : -((TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p).toReal) ≤
      f xδ - ⟪p, xδ⟫_ℝ := by
    linarith [TauCeti.inner_le_add_toReal_fenchelConjugate (mem_dualDomain_iff.mp hp) xδ,
      real_inner_comm xδ p]
  have hnorm_sq : (δ / 2) * ‖xδ‖ ^ 2 ≤ M := by
    dsimp only [h] at hxδ_le
    linarith
  have hdist_sq : dist p (gradient f xδ) ^ 2 ≤ 2 * δ * M := by
    rw [dist_eq_norm, hgrad_eq, norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]
    nlinarith [hδ.le, hnorm_sq]
  have hdist_lt : dist p (gradient f xδ) < ε := by
    have hsq_lt : dist p (gradient f xδ) ^ 2 < ε ^ 2 := by
      have hdm : 2 * δ * M = ε ^ 2 * (M / (M + 1)) := by
        dsimp only [δ]; field_simp [show M + 1 ≠ 0 by linarith]
      have hfrac : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (lt_add_one M)
      calc dist p (gradient f xδ) ^ 2 ≤ 2 * δ * M := hdist_sq
        _ = ε ^ 2 * (M / (M + 1)) := hdm
        _ < ε ^ 2 * 1 := mul_lt_mul_of_pos_left hfrac (sq_pos_of_pos hε)
        _ = ε ^ 2 := mul_one _
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp hsq_lt
  exact ⟨gradient f xδ, ⟨xδ, rfl⟩, hdist_lt⟩

/-- Closure equality:
`closure (dualDomain f) = closure (Set.range (gradient f))`. -/
theorem closure_dualDomain_eq_closure_range_gradient [FiniteDimensional ℝ E] {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) :
    closure (dualDomain f) = closure (Set.range (gradient f)) :=
  Subset.antisymm
    (closure_minimal (dualDomain_subset_closure_range_gradient hf) isClosed_closure)
    (closure_mono (range_gradient_subset_dualDomain hf))

end CompleteDualSpace

end DualDivAndSpace

/-! ### Minimum-Norm Point and Shifted Objective (`dfn:minimum-norm point`, `prop:pg`) -/

section MinNormPointSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Convexity of `dualDomain f`. -/
theorem convex_dualDomain (f : E → ℝ) : Convex ℝ (dualDomain f) := by
  simpa [dualDomain_def] using TauCeti.convex_setOf_fenchelConjugate_coe_ne_top f

omit [CompleteSpace E] in
/-- Convexity of `closure (dualDomain f)`. -/
theorem convex_closure_dualDomain (f : E → ℝ) : Convex ℝ (closure (dualDomain f)) :=
  (convex_dualDomain f).closure

private lemma exists_minNormPoint_of_nonempty {f : E → ℝ}
    (hne : (closure (dualDomain f)).Nonempty) :
    ∃ p ∈ closure (dualDomain f), ∀ q ∈ closure (dualDomain f), ‖p‖ ≤ ‖q‖ := by
  obtain ⟨p, hp, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne isClosed_closure.isComplete
      (convex_closure_dualDomain f) 0
  simp only [zero_sub, norm_neg] at hmin
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  rw [hmin]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨q, hq⟩ : closure (dualDomain f))

/-- `minNormPoint f` belongs to `closure (dualDomain f)` for `f ∈ IsSmoothConvex L`. -/
theorem IsSmoothConvex.minNormPoint_mem_closure {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) :
    minNormPoint f ∈ closure (dualDomain f) := by
  classical
  have hne : (closure (dualDomain f)).Nonempty :=
    ⟨gradient f 0, subset_closure (gradient_mem_dualDomain hf 0)⟩
  have hex := exists_minNormPoint_of_nonempty hne
  rw [minNormPoint_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- `minNormPoint f` minimizes norm on `closure (dualDomain f)`. -/
theorem IsSmoothConvex.norm_minNormPoint_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {q : E} (hq : q ∈ closure (dualDomain f)) : ‖minNormPoint f‖ ≤ ‖q‖ := by
  classical
  have hne : (closure (dualDomain f)).Nonempty :=
    ⟨gradient f 0, subset_closure (gradient_mem_dualDomain hf 0)⟩
  have hex := exists_minNormPoint_of_nonempty hne
  rw [minNormPoint_def, dite_eq_left hex]
  exact hex.choose_spec.2 q hq

/-- Norm minimality of `minNormPoint f` on `dualDomain f`. -/
theorem IsSmoothConvex.norm_minNormPoint_le_of_mem {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {q : E} (hq : q ∈ dualDomain f) : ‖minNormPoint f‖ ≤ ‖q‖ :=
  hf.norm_minNormPoint_le (subset_closure hq)

/-- **Proposition (`\label{prop:pg}` (a))**: `0 ≤ ⟪p - minNormPoint f, minNormPoint f⟫_ℝ`
for all `p ∈ closure (dualDomain f)`. -/
theorem IsSmoothConvex.inner_sub_minNormPoint_nonneg {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) {p : E} (hp : p ∈ closure (dualDomain f)) :
    0 ≤ ⟪p - minNormPoint f, minNormPoint f⟫_ℝ := by
  let pStar := minNormPoint f
  have hconv := convex_closure_dualDomain f
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • pStar + t • p ∈ closure (dualDomain f) :=
    fun t ht ↦ hconv hf.minNormPoint_mem_closure hp (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ 2 * ⟪p - pStar, pStar⟫_ℝ + t * ‖p - pStar‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : (1 - t) • pStar + t • p = pStar + t • (p - pStar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hnorm : ‖pStar‖ ≤ ‖pStar + t • (p - pStar)‖ :=
      hpt ▸ hf.norm_minNormPoint_le (hmem t ht)
    have hsq : ‖pStar‖ ^ 2 ≤ ‖pStar + t • (p - pStar)‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg pStar, norm_nonneg (pStar + t • (p - pStar))]) hnorm
    have hexp : ‖pStar + t • (p - pStar)‖ ^ 2 =
        ‖pStar‖ ^ 2 + 2 * t * ⟪p - pStar, pStar⟫_ℝ + t ^ 2 * ‖p - pStar‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm pStar (p - pStar),
        norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow]
      ring
    rw [hexp] at hsq
    have hmul : 0 ≤ t * (2 * ⟪p - pStar, pStar⟫_ℝ + t * ‖p - pStar‖ ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ 2 * ⟪p - pStar, pStar⟫_ℝ + t * ‖p - pStar‖ ^ 2) (𝓝[>] 0)
      (𝓝 (2 * ⟪p - pStar, pStar⟫_ℝ + 0 * ‖p - pStar‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := ge_of_tendsto hlim hev
  simp only [zero_mul, add_zero] at hle
  linarith

/-- Uniqueness of the minimum-norm point of `closure (dualDomain f)`. -/
theorem IsSmoothConvex.eq_minNormPoint_of_isMinOn {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {p : E} (hp : p ∈ closure (dualDomain f))
    (hmin : ∀ q ∈ closure (dualDomain f), ‖p‖ ≤ ‖q‖) : p = minNormPoint f := by
  have h1 := hf.inner_sub_minNormPoint_nonneg hp
  have hle : ‖p‖ ≤ ‖minNormPoint f‖ := hmin (minNormPoint f) hf.minNormPoint_mem_closure
  have hsq : ‖p‖ ^ 2 ≤ ‖minNormPoint f‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg p, norm_nonneg (minNormPoint f)]) hle
  have hexp : ‖p‖ ^ 2 =
      ‖minNormPoint f‖ ^ 2 + 2 * ⟪p - minNormPoint f, minNormPoint f⟫_ℝ +
        ‖p - minNormPoint f‖ ^ 2 := by
    calc ‖p‖ ^ 2 = ‖minNormPoint f + (p - minNormPoint f)‖ ^ 2 := by simp
      _ = ‖minNormPoint f‖ ^ 2 + 2 * ⟪minNormPoint f, p - minNormPoint f⟫_ℝ +
            ‖p - minNormPoint f‖ ^ 2 := norm_add_sq_real _ _
      _ = _ := by rw [real_inner_comm]
  have hzero : ‖p - minNormPoint f‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))

/-- Characterization of `HasMinNormPoint f` as existence of a norm-minimizing element in
`dualDomain f`. -/
theorem IsSmoothConvex.hasMinNormPoint_iff_exists_isMinOn {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) :
    HasMinNormPoint f ↔ ∃ p ∈ dualDomain f, ∀ q ∈ dualDomain f, ‖p‖ ≤ ‖q‖ := by
  refine ⟨fun h ↦ ⟨minNormPoint f, hasMinNormPoint_iff.mp h,
    fun q hq ↦ hf.norm_minNormPoint_le (subset_closure hq)⟩, ?_⟩
  rintro ⟨p, hp, hmin⟩
  have hcl : ∀ q ∈ closure (dualDomain f), ‖p‖ ≤ ‖q‖ := fun q hq ↦ by
    have hclosed : IsClosed {w : E | ‖p‖ ≤ ‖w‖} := isClosed_le continuous_const continuous_norm
    exact hclosed.closure_subset_iff.mpr hmin hq
  rw [hasMinNormPoint_iff, ← hf.eq_minNormPoint_of_isMinOn (subset_closure hp) hcl]
  exact hp

/-- **Remark on bounded-below objectives** (`\label{dfn:minimum-norm point}` remark):
if `f` is bounded below, then `p⋆ = 0` and `g = f`. -/
theorem IsSmoothConvex.minNormPoint_eq_zero_of_bddBelow {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hbdd : BddBelow (Set.range f)) :
    minNormPoint f = 0 ∧ shiftedObj f = f := by
  obtain ⟨c, hc⟩ := hbdd
  have h0_mem : (0 : E) ∈ dualDomain f := by
    rw [mem_dualDomain_iff]
    intro htop
    have hle : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) 0 ≤
        ((-c : ℝ) : EReal) :=
      TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ by
        rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, ← EReal.coe_neg,
          EReal.coe_le_coe_iff]
        exact neg_le_neg (hc ⟨x, rfl⟩)
    rw [htop] at hle
    exact (EReal.coe_lt_top (-c)).not_ge hle
  have h0_eq : (0 : E) = minNormPoint f :=
    hf.eq_minNormPoint_of_isMinOn (subset_closure h0_mem) fun q _ ↦ by simp
  refine ⟨h0_eq.symm, ?_⟩
  ext x
  simp [shiftedObj_apply, ← h0_eq]

/-- Contrapositive criterion for lower-unboundedness: `p⋆ ≠ 0 → ¬ BddBelow (Set.range f)`. -/
theorem IsSmoothConvex.not_bddBelow_of_minNormPoint_ne_zero {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hne : minNormPoint f ≠ 0) : ¬ BddBelow (Set.range f) :=
  fun hbdd ↦ hne (hf.minNormPoint_eq_zero_of_bddBelow hbdd).1

/-- Shifted objective `shiftedObj f` inherits `IsSmoothConvex L`. -/
theorem IsSmoothConvex.shiftedObj_isSmoothConvex {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) :
    IsSmoothConvex L (shiftedObj f) := by
  simpa only [shiftedObj_def] using hf.sub_inner (minNormPoint f)

/-- Gradient identity `gradient (shiftedObj f) x = gradient f x - minNormPoint f`. -/
theorem IsSmoothConvex.gradient_shiftedObj {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (x : E) :
    gradient (shiftedObj f) x = gradient f x - minNormPoint f := by
  rw [shiftedObj_def, gradient_sub_inner hf.differentiable]

/-- **Proposition (`\label{prop:pg}` (b))**: `‖p - p⋆‖^2 ≤ ‖p‖^2 - ‖p⋆‖^2` for all
`p ∈ closure (dualDomain f)`. -/
theorem IsSmoothConvex.norm_sub_minNormPoint_sq_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {p : E} (hp : p ∈ closure (dualDomain f)) :
    ‖p - minNormPoint f‖ ^ 2 ≤ ‖p‖ ^ 2 - ‖minNormPoint f‖ ^ 2 := by
  have hinner := hf.inner_sub_minNormPoint_nonneg hp
  have hexp : ‖p‖ ^ 2 - ‖minNormPoint f‖ ^ 2 - ‖p - minNormPoint f‖ ^ 2 =
      2 * ⟪p - minNormPoint f, minNormPoint f⟫_ℝ := by
    have hnorm := norm_add_sq_real (minNormPoint f) (p - minNormPoint f)
    rw [add_sub_cancel, real_inner_comm] at hnorm
    linarith
  linarith

/-- **Proposition (`\label{prop:pg}` (c))**: `0 ≤ ⟪∇g(x), p⋆⟫_ℝ` for all `x : E`. -/
theorem IsSmoothConvex.inner_grad_shiftedObj_minNormPoint_nonneg {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (x : E) :
    0 ≤ ⟪gradient (shiftedObj f) x, minNormPoint f⟫_ℝ := by
  rw [hf.gradient_shiftedObj]
  exact hf.inner_sub_minNormPoint_nonneg (subset_closure (gradient_mem_dualDomain hf x))

/-- **Proposition (`\label{prop:pg}` (d))**: `g(x) ≤ g(x + s • p⋆)` for all `x : E` and
`s ≥ 0`. -/
theorem IsSmoothConvex.shiftedObj_le_add_smul_minNormPoint {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (x : E) {s : ℝ} (hs : 0 ≤ s) :
    shiftedObj f x ≤ shiftedObj f (x + s • minNormPoint f) := by
  have htan := hf.shiftedObj_isSmoothConvex.add_inner_le x (x + s • minNormPoint f)
  rw [add_sub_cancel_left, real_inner_smul_right] at htan
  have hnn : 0 ≤ s * ⟪gradient (shiftedObj f) x, minNormPoint f⟫_ℝ :=
    mul_nonneg hs (hf.inner_grad_shiftedObj_minNormPoint_nonneg x)
  linarith

omit [CompleteSpace E] in
/-- Conjugate value at `p⋆`: `f⋆(p⋆) = -(⨅ x, (g x : EReal))`. -/
theorem fenchelConjugate_minNormPoint_eq_neg_iInf (f : E → ℝ) :
    TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) (minNormPoint f) =
      -(⨅ x : E, (shiftedObj f x : EReal)) := by
  have hneg : -(⨅ x : E, (shiftedObj f x : EReal)) =
      ⨆ x : E, -(shiftedObj f x : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [← neg_neg (⨆ x : E, -(shiftedObj f x : EReal))]
      refine EReal.neg_le_neg_iff.mpr (le_iInf fun x ↦ ?_)
      rw [← neg_neg (shiftedObj f x : EReal)]
      exact EReal.neg_le_neg_iff.mpr
        (le_iSup (fun z : E ↦ -(shiftedObj f z : EReal)) x)
    · exact iSup_le fun x ↦ EReal.neg_le_neg_iff.mpr (iInf_le _ x)
  rw [TauCeti.fenchelConjugate_apply, hneg]
  refine iSup_congr fun x ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm, shiftedObj_apply, ← EReal.coe_neg, neg_sub,
    ← EReal.coe_sub]

omit [CompleteSpace E] in
/-- **Proposition (`\label{prop:pg}` (e))**: `p⋆ ∈ dom f⋆ ↔ BddBelow (Set.range g)`. -/
theorem hasMinNormPoint_iff_bddBelow_shiftedObj (f : E → ℝ) :
    HasMinNormPoint f ↔ BddBelow (Set.range (shiftedObj f)) := by
  rw [hasMinNormPoint_iff, mem_dualDomain_iff, fenchelConjugate_minNormPoint_eq_neg_iInf]
  constructor
  · intro hne
    have hne_bot : (⨅ x : E, (shiftedObj f x : EReal)) ≠ ⊥ := by
      intro hbot
      apply hne
      rw [hbot, EReal.neg_bot]
    have hne_top : (⨅ x : E, (shiftedObj f x : EReal)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top (shiftedObj f 0))
        (iInf_le (fun x : E ↦ (shiftedObj f x : EReal)) 0)
    refine ⟨(⨅ x : E, (shiftedObj f x : EReal)).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
    exact iInf_le (fun z : E ↦ (shiftedObj f z : EReal)) x
  · rintro ⟨c, hc⟩
    have hc_le : (c : EReal) ≤ ⨅ x : E, (shiftedObj f x : EReal) :=
      le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hc ⟨x, rfl⟩)
    have hneg_le : -(⨅ x : E, (shiftedObj f x : EReal)) ≤ ((-c : ℝ) : EReal) := by
      rw [EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr hc_le
    exact ne_top_of_le_ne_top (EReal.coe_ne_top (-c)) hneg_le

omit [CompleteSpace E] in
/-- **Proposition (`\label{prop:pg}` (f), EReal form)**:
`D_f(y, p⋆) = g(y) - ⨅ x, g(x)` unconditionally. -/
theorem dualDiv_minNormPoint_eq (f : E → ℝ) (y : E) :
    dualDiv (fun z ↦ (f z : EReal)) y (minNormPoint f) =
      (shiftedObj f y : EReal) - ⨅ x : E, (shiftedObj f x : EReal) := by
  rw [dualDiv_def, fenchelConjugate_minNormPoint_eq_neg_iInf, shiftedObj_apply, EReal.coe_sub]
  simp only [sub_eq_add_neg, add_assoc]
  congr 1
  exact add_comm _ _

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma iInf_coe_eq_coe_iInf_of_bddBelow {s : E → ℝ} (hbdd : BddBelow (Set.range s)) :
    (⨅ x : E, (s x : EReal)) = ((⨅ x : E, s x : ℝ) : EReal) := by
  have hne_bot : (⨅ x : E, (s x : EReal)) ≠ ⊥ := by
    obtain ⟨c, hc⟩ := hbdd
    exact ne_bot_of_gt ((EReal.bot_lt_coe c).trans_le (le_iInf fun x ↦
      EReal.coe_le_coe_iff.mpr (hc ⟨x, rfl⟩)))
  have hne_top : (⨅ x : E, (s x : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (s 0)) (iInf_le (fun x : E ↦ (s x : EReal)) 0)
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_eq_coe_iff]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun x ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
    exact iInf_le (fun z : E ↦ (s z : EReal)) x
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
    exact le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd x)

omit [CompleteSpace E] in
/-- **Proposition (`\label{prop:pg}` (f), real-valued form)**: when `p⋆ ∈ dom f⋆`,
`D_f(y, p⋆) = g(y) - ⨅ x, g(x)`. -/
theorem dualDivReal_minNormPoint_eq {f : E → ℝ} (hmin : HasMinNormPoint f) (y : E) :
    dualDivReal f y (minNormPoint f) = shiftedObj f y - ⨅ x : E, shiftedObj f x := by
  have hbdd := (hasMinNormPoint_iff_bddBelow_shiftedObj f).mp hmin
  rw [dualDivReal_def, fenchelConjugate_minNormPoint_eq_neg_iInf,
    iInf_coe_eq_coe_iInf_of_bddBelow hbdd, ← EReal.coe_neg, EReal.toReal_coe, shiftedObj_apply]
  ring

omit [CompleteSpace E] in
/-- Shifted-objective gap bound `g(x₀) - g(x) ≤ D_f(x₀, p⋆)` when `p⋆ ∈ dom f⋆`. -/
theorem shiftedObj_sub_le_dualDivReal {f : E → ℝ} (hmin : HasMinNormPoint f) (x₀ x : E) :
    shiftedObj f x₀ - shiftedObj f x ≤ dualDivReal f x₀ (minNormPoint f) := by
  have hbdd := (hasMinNormPoint_iff_bddBelow_shiftedObj f).mp hmin
  rw [dualDivReal_minNormPoint_eq hmin x₀]
  linarith [ciInf_le hbdd x]

/-- When `p⋆ ∈ dom f⋆` and `g(u_i) → inf g`, `∇f(u_i) → p⋆`. -/
theorem IsSmoothConvex.tendsto_grad_of_tendsto_shiftedObj {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hmin : HasMinNormPoint f) {ι : Type*} {l : Filter ι}
    {u : ι → E} (hu : Tendsto (fun i ↦ shiftedObj f (u i)) l (𝓝 (⨅ x, shiftedObj f x))) :
    Tendsto (fun i ↦ gradient f (u i)) l (𝓝 (minNormPoint f)) := by
  have hbdd := (hasMinNormPoint_iff_bddBelow_shiftedObj f).mp hmin
  have hg := hf.shiftedObj_isSmoothConvex
  have hsq : Tendsto (fun i ↦ ‖gradient f (u i) - minNormPoint f‖ ^ 2) l (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ 2 * L * (shiftedObj f (u i) - ⨅ x, shiftedObj f x)) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * L)).mul (hu.sub_const (⨅ x, shiftedObj f x))
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) h0
    rw [← hf.gradient_shiftedObj (u i)]
    exact hg.norm_grad_sq_le_two_mul_sub_iInf hbdd (u i)
  have hnorm : Tendsto (fun i ↦ ‖gradient f (u i) - minNormPoint f‖) l (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hs
    convert hs using 2 with i
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

end MinNormPointSection

end Papers.arxiv_2602_08618

end
