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

public import Papers.arxiv_2602_08618.Preliminaries

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Gradient Descent as Gradient Norm Minimization

Formalizes Section 3 of Keiya Sakabe, *"Nesterov's Accelerated Gradient for
Unbounded Convex Functions Finds the Minimum-Norm Point in the Dual Space"* (`arXiv:2602.08618`),
under standard Lean axioms.

## Main declarations

* `IsMirrorSmoothOn` APIs and `isMirrorSmoothOn_half_norm_sq`.
* Mirror descent equivalences and domain invariance: `mirrorXSeq_mem_dualDomain`,
  `mirrorStep_iff_isMinOn_prox`, `mirror_eq_mirror2`, `dualGradInverse_of_hasFDerivAt`,
  and the concrete instantiation `dualGradInverse_half_norm_sq`.
* Mirror descent convergence:
  `mdEnergy_succ_le`, `mirror_suboptimal_le`, `mirror_suboptimal_le_const`,
  `tendsto_mirror_of_bddBelow`, `tendsto_mirror_atBot`, `tendsto_mirror_ereal`,
  `mirror_suboptimal_le_of_isMinOn`.
* Gradient descent norm minimization: `mirrorThetaSeq_half_norm_sq_eq_gdSeq`,
  `grad_norm_sq_sub_le_of_gdSeq`, `grad_norm_sq_sub_le_of_gdSeq_const`, `tendsto_grad_gdSeq`,
  `norm_grad_gdSeq_sub_minNormPoint_sq_le`, `norm_grad_gdSeq_sub_minNormPoint_sq_le_const`.
* Gradient descent displacement `q_k` (`gdAvgDisp`): `gdAvgDisp_eq_weighted_sum`,
  `gdAvgDisp_mem_dualDomain`, `tendsto_gdAvgDisp`, `norm_gdAvgDisp_sub_minNormPoint_sq_le`,
  `norm_gdAvgDisp_sq_sub_minNormPoint_sq_le_cleared`, `norm_gdAvgDisp_sq_sub_minNormPoint_sq_le`.
* Bounded dual and unboundedness detection: `IsSmoothConvex.hasMinNormPoint_of_hasDualUpperBound`,
  `gd_detection_bound`, `not_bddBelow_of_gd_detection`, `gd_detection_complexity`.

## Source correspondence

* `main.tex`: Section 3 (`\label{sec:gd}`, L420–L653).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2602_08618

/-! ### `IsMirrorSmoothOn` API and Quadratic Instantiation -/

section MirrorSmoothAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Positivity of the mirror-smoothness parameter `LF`. -/
theorem IsMirrorSmoothOn.pos {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) : 0 < LF :=
  (isMirrorSmoothOn_iff.mp hF).1

/-- Nonnegativity of the mirror-smoothness parameter `LF`. -/
theorem IsMirrorSmoothOn.nonneg {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) : 0 ≤ LF :=
  hF.pos.le

/-- Convexity of `F` on `𝒳`. -/
theorem IsMirrorSmoothOn.convexOn {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) : ConvexOn ℝ 𝒳 F :=
  (isMirrorSmoothOn_iff.mp hF).2.choose_spec.2.2.1

/-- Convexity of the domain `𝒳`. -/
theorem IsMirrorSmoothOn.convex {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) : Convex ℝ 𝒳 :=
  hF.convexOn.1

/-- Differentiability of `F` at every point `x ∈ 𝒳`. -/
theorem IsMirrorSmoothOn.differentiableAt {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) {x : E} (hx : x ∈ 𝒳) : DifferentiableAt ℝ F x := by
  obtain ⟨_, U, _, hsub, _, hdiff, _⟩ := isMirrorSmoothOn_iff.mp hF
  exact hdiff x (hsub hx)

/-- Fréchet derivative of `F` at `x ∈ 𝒳` via `gradient F x`. -/
theorem IsMirrorSmoothOn.hasFDerivAt {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) {x : E} (hx : x ∈ 𝒳) :
    HasFDerivAt F (innerSL ℝ (gradient F x)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mp (hF.differentiableAt hx).hasGradientAt

/-- Fréchet derivative of `F` within `𝒳` at `x ∈ 𝒳`. -/
theorem IsMirrorSmoothOn.hasFDerivWithinAt {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) {x : E} (hx : x ∈ 𝒳) :
    HasFDerivWithinAt F (innerSL ℝ (gradient F x)) 𝒳 x :=
  (hF.hasFDerivAt hx).hasFDerivWithinAt

/-- `LF`-Lipschitz gradient bound on `𝒳`. -/
theorem IsMirrorSmoothOn.lipschitzOn {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) :
    ‖gradient F x - gradient F y‖ ≤ LF * ‖x - y‖ :=
  (isMirrorSmoothOn_iff.mp hF).2.choose_spec.2.2.2.2 x hx y hy

/-- First-order convexity tangent lower bound `F x + ⟪gradient F x, y - x⟫_ℝ ≤ F y` on `𝒳`. -/
theorem IsMirrorSmoothOn.add_inner_le {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) :
    F x + ⟪gradient F x, y - x⟫_ℝ ≤ F y := by
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt hF.convex
    (fun z hz ↦ hF.hasFDerivWithinAt hz)).mp hF.convexOn
  simpa only [innerSL_apply_apply] using htan y hy x hx

/-- Quadratic smoothness upper bound `F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + LF/2 * ‖y - x‖^2`
on `𝒳`. -/
theorem IsMirrorSmoothOn.apply_le_add_inner_add_div {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) :
    F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + LF / 2 * ‖y - x‖ ^ 2 := by
  have hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳,
      ‖innerSL ℝ (gradient F u) - innerSL ℝ (gradient F v)‖ ≤ LF * ‖u - v‖ := by
    intro u hu v hv
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hF.nonneg (norm_nonneg _)) fun w ↦ ?_
    have hsub : (innerSL ℝ (gradient F u) - innerSL ℝ (gradient F v)) w =
        ⟪gradient F u - gradient F v, w⟫_ℝ := by
      simp [inner_sub_left]
    rw [hsub, Real.norm_eq_abs]
    calc |⟪gradient F u - gradient F v, w⟫_ℝ|
        ≤ ‖gradient F u - gradient F v‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (LF * ‖u - v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hF.lipschitzOn hu hv) (norm_nonneg w)
  simpa only [innerSL_apply_apply] using
    le_add_fderiv_add_div_two hF.convex (fun z hz ↦ hF.hasFDerivWithinAt hz) hlip hy hx

/-- Any globally `L`-smooth convex function satisfies `IsMirrorSmoothOn L 𝒳 F` on every
convex subset `𝒳`. -/
theorem IsSmoothConvex.isMirrorSmoothOn {L : ℝ} {F : E → ℝ} (hF : IsSmoothConvex L F)
    {𝒳 : Set E} (h𝒳 : Convex ℝ 𝒳) : IsMirrorSmoothOn L 𝒳 F := by
  rw [isMirrorSmoothOn_iff]
  exact ⟨hF.pos, univ, isOpen_univ, subset_univ 𝒳, hF.convexOn.subset (subset_univ 𝒳) h𝒳,
    fun x _ ↦ hF.differentiable x, fun x _ y _ ↦ hF.lipschitz x y⟩

/-- Gradient of the half-squared norm `p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2` is the identity. -/
theorem gradient_half_norm_sq (p : E) :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) p = p :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_half_norm_sq p)).gradient

/-- The half-squared norm `p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2` belongs to `IsSmoothConvex 1`. -/
theorem isSmoothConvex_half_norm_sq :
    IsSmoothConvex 1 (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := by
  rw [isSmoothConvex_iff]
  refine ⟨zero_lt_one, ?_, zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h := TauCeti.convexOn_half_mul_norm_sq (H := E) (L := 1) zero_le_one
    simpa only [one_div] using h
  · rw [gradient_half_norm_sq]
    exact hasFDerivAt_half_norm_sq x
  · rw [gradient_half_norm_sq, gradient_half_norm_sq, one_mul]

/-- The half-squared norm `p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2` is `1`-mirror-smooth on `dualDomain f`. -/
theorem isMirrorSmoothOn_half_norm_sq (f : E → ℝ) :
    IsMirrorSmoothOn 1 (dualDomain f) (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) :=
  (isSmoothConvex_half_norm_sq (E := E)).isMirrorSmoothOn (convex_dualDomain f)

end MirrorSmoothAPI

/-! ### Mirror Descent Equivalences and Domain Invariance (`eqn:mirror`, `eqn:mirror2`) -/

section MirrorEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every primal mirror-descent iterate `X_k = ∇ψ⋆(θ_k)` stays in `dualDomain psiStar`. -/
theorem mirrorXSeq_mem_dualDomain {L_psi : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (η : ℕ → ℝ) (θ₀ : E) (k : ℕ) :
    mirrorXSeq psiStar F η θ₀ k ∈ dualDomain psiStar := by
  rw [mirrorXSeq_apply]
  exact gradient_mem_dualDomain hpsi _

private lemma fenchelConjugate_fenchelConjugate_eq_of_isSmoothConvex {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) :
    TauCeti.fenchelConjugate (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))) =
      fun z ↦ (f z : EReal) := by
  refine TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ ?_ ?_
    (fun _ ↦ EReal.coe_ne_bot _)
  · have hepi := hf.convexOn.convex_epigraph
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hepi
  · exact (continuous_coe_real_ereal.comp hf.continuous).lowerSemicontinuous

/-- Explicit formula for the dual divergence of `ψ := ψ⋆⋆` on `dualDomain psiStar`. -/
theorem dualDiv_fenchelConjugate_eq {L_psi : ℝ} {psiStar : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) {x : E} (hx : x ∈ dualDomain psiStar) (θ : E) :
    dualDiv (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (psiStar z : EReal))) x θ =
      (((TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (psiStar z : EReal)) x).toReal +
        psiStar θ - ⟪θ, x⟫_ℝ : ℝ) : EReal) := by
  rw [dualDiv_def, fenchelConjugate_fenchelConjugate_eq_of_isSmoothConvex hpsi]
  dsimp only
  conv_lhs => rw [← TauCeti.coe_toReal_fenchelConjugate_coe (mem_dualDomain_iff.mp hx)]
  rw [EReal.coe_sub, EReal.coe_add]

/-- Real-valued formula for the dual divergence of `ψ := ψ⋆⋆` on `dualDomain psiStar`. -/
theorem toReal_dualDiv_fenchelConjugate_eq {L_psi : ℝ} {psiStar : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) {x : E} (hx : x ∈ dualDomain psiStar) (θ : E) :
    (dualDiv (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (psiStar z : EReal))) x θ).toReal =
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (psiStar z : EReal)) x).toReal +
        psiStar θ - ⟪θ, x⟫_ℝ := by
  rw [dualDiv_fenchelConjugate_eq hpsi hx θ, EReal.toReal_coe]

/-- Equivalence between a single mirror-descent update `y = ∇ψ⋆(θ_k - η_k ∇F(X_k))` and
minimizing the Bregman proximal surrogate over `dualDomain psiStar` (with no differentiability
assumption on `ψ`). -/
theorem mirrorStep_iff_isMinOn_prox {L_psi : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) {ηk : ℝ} (hηk : 0 < ηk) (Xk θk y : E) :
    y = gradient psiStar (θk - ηk • gradient F Xk) ↔
      y ∈ dualDomain psiStar ∧
        IsMinOn (fun x ↦ F Xk + ⟪gradient F Xk, x - Xk⟫_ℝ +
          (1 / ηk) * (dualDiv
            (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (psiStar z : EReal)))
            x θk).toReal)
          (dualDomain psiStar) y := by
  let psi : E → EReal := TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (psiStar z : EReal))
  let θNext : E := θk - ηk • gradient F Xk
  have hsub_iff : ∀ z ∈ dualDomain psiStar,
      IsMinOn (fun x ↦ F Xk + ⟪gradient F Xk, x - Xk⟫_ℝ +
        (1 / ηk) * (dualDiv psi x θk).toReal) (dualDomain psiStar) z ↔
      θNext ∈ TauCeti.subdifferential (innerₗ E) psi z := by
    intro z hz
    have hdiff : ∀ x ∈ dualDomain psiStar,
        (F Xk + ⟪gradient F Xk, x - Xk⟫_ℝ + (1 / ηk) * (dualDiv psi x θk).toReal) -
          (F Xk + ⟪gradient F Xk, z - Xk⟫_ℝ + (1 / ηk) * (dualDiv psi z θk).toReal) =
        (1 / ηk) * ((psi x).toReal - (psi z).toReal - ⟪θNext, x - z⟫_ℝ) := by
      intro x hx
      rw [toReal_dualDiv_fenchelConjugate_eq hpsi hx θk,
        toReal_dualDiv_fenchelConjugate_eq hpsi hz θk]
      have hinner : ⟪θNext, x - z⟫_ℝ =
          ⟪θk, x - z⟫_ℝ - ηk * ⟪gradient F Xk, x - z⟫_ℝ := by
        simp only [θNext, inner_sub_left, real_inner_smul_left]
      have hsplit1 : ⟪gradient F Xk, x - Xk⟫_ℝ - ⟪gradient F Xk, z - Xk⟫_ℝ =
          ⟪gradient F Xk, x - z⟫_ℝ := by
        rw [← inner_sub_right]
        congr 1
        abel
      have hsplit2 : ⟪θk, x⟫_ℝ - ⟪θk, z⟫_ℝ = ⟪θk, x - z⟫_ℝ := by
        rw [inner_sub_right]
      have hηne : ηk ≠ 0 := hηk.ne'
      rw [hinner]
      calc (F Xk + ⟪gradient F Xk, x - Xk⟫_ℝ +
            1 / ηk * ((psi x).toReal + psiStar θk - ⟪θk, x⟫_ℝ)) -
          (F Xk + ⟪gradient F Xk, z - Xk⟫_ℝ +
            1 / ηk * ((psi z).toReal + psiStar θk - ⟪θk, z⟫_ℝ))
          = ⟪gradient F Xk, x - z⟫_ℝ +
              1 / ηk * ((psi x).toReal - (psi z).toReal - ⟪θk, x - z⟫_ℝ) := by
            linear_combination hsplit1 - (1 / ηk) * hsplit2
        _ = 1 / ηk * ((psi x).toReal - (psi z).toReal -
              (⟪θk, x - z⟫_ℝ - ηk * ⟪gradient F Xk, x - z⟫_ℝ)) := by
            field_simp [hηne]
            ring
    rw [isMinOn_iff, TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
      (TauCeti.fenchelConjugate_coe_ne_bot psiStar) (mem_dualDomain_iff.mp hz)]
    constructor
    · intro hmin x hx_top
      have hx : x ∈ dualDomain psiStar := mem_dualDomain_iff.mpr hx_top
      have hle : 0 ≤ (1 / ηk) * ((psi x).toReal - (psi z).toReal - ⟪θNext, x - z⟫_ℝ) := by
        rw [← hdiff x hx]
        exact sub_nonneg.mpr (hmin x hx)
      have hpos : 0 < 1 / ηk := one_div_pos.mpr hηk
      have hnn : 0 ≤ (psi x).toReal - (psi z).toReal - ⟪θNext, x - z⟫_ℝ :=
        nonneg_of_mul_nonneg_right hle hpos
      rw [innerₗ_apply_apply, real_inner_comm]
      dsimp only [psi] at hnn
      linarith
    · intro hsub x hx
      have hle := hsub x (mem_dualDomain_iff.mp hx)
      rw [innerₗ_apply_apply, real_inner_comm] at hle
      rw [← sub_nonneg, hdiff x hx]
      dsimp only [psi]
      exact mul_nonneg (one_div_nonneg.mpr hηk.le) (by linarith)
  constructor
  · rintro rfl
    have hy : gradient psiStar θNext ∈ dualDomain psiStar := gradient_mem_dualDomain hpsi θNext
    refine ⟨hy, (hsub_iff _ hy).mpr ?_⟩
    exact (TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hpsi.convexOn
      (hpsi.hasFDerivAt θNext)).mpr rfl
  · rintro ⟨hy, hmin⟩
    have hsub := (hsub_iff y hy).mp hmin
    exact ((TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hpsi.convexOn
      (hpsi.hasFDerivAt θNext)).mp hsub).symm

/-- Equivalence of the three mirror-descent formulations (`\label{eqn:mirror}`, and Bregman
proximal gradient descent) when `gradPsi` inverts
`gradient psiStar` on `dualDomain psiStar`. -/
theorem mirror_eq_mirror2 {L_psi : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (gradPsi : E → E)
    (hinv : ∀ x ∈ dualDomain psiStar, ∀ θ, gradPsi x = θ ↔ gradient psiStar θ = x)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (θ₀ : E) (X : ℕ → E) :
    List.TFAE [
      (∀ k, X k = mirrorXSeq psiStar F η θ₀ k),
      (X 0 = gradient psiStar θ₀ ∧
        ∀ k, X k ∈ dualDomain psiStar ∧
          gradPsi (X (k + 1)) - gradPsi (X k) = -(η k • gradient F (X k))),
      (X 0 = gradient psiStar θ₀ ∧
        ∀ k, X k ∈ dualDomain psiStar ∧
          IsMinOn (fun x ↦ F (X k) + ⟪gradient F (X k), x - X k⟫_ℝ +
            (1 / η k) * (dualDiv
              (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (psiStar z : EReal)))
              x (gradPsi (X k))).toReal)
            (dualDomain psiStar) (X (k + 1)))
    ] := by
  tfae_have 1 → 2 := fun hX ↦ by
    refine ⟨by rw [hX 0, mirrorXSeq_apply, mirrorThetaSeq_zero], fun k ↦ ?_⟩
    have hk_mem : X k ∈ dualDomain psiStar := by
      rw [hX k]
      exact mirrorXSeq_mem_dualDomain hpsi η θ₀ k
    have hk1_mem : X (k + 1) ∈ dualDomain psiStar := by
      rw [hX (k + 1)]
      exact mirrorXSeq_mem_dualDomain hpsi η θ₀ (k + 1)
    have hgk : gradPsi (X k) = mirrorThetaSeq psiStar F η θ₀ k :=
      (hinv (X k) hk_mem _).mpr (by rw [hX k, mirrorXSeq_apply])
    have hgk1 : gradPsi (X (k + 1)) = mirrorThetaSeq psiStar F η θ₀ (k + 1) :=
      (hinv (X (k + 1)) hk1_mem _).mpr (by rw [hX (k + 1), mirrorXSeq_apply])
    refine ⟨hk_mem, ?_⟩
    rw [hgk1, hgk, mirrorThetaSeq_succ, hX k, mirrorXSeq_apply]
    abel
  tfae_have 2 → 3 := fun ⟨h0, hstep⟩ ↦ by
    refine ⟨h0, fun k ↦ ⟨(hstep k).1, ?_⟩⟩
    have hk1_mem : X (k + 1) ∈ dualDomain psiStar := (hstep (k + 1)).1
    have heq : gradPsi (X (k + 1)) = gradPsi (X k) - η k • gradient F (X k) :=
      sub_eq_iff_eq_add'.mp (hstep k).2 |>.trans (by abel)
    have hgrad_eq : X (k + 1) = gradient psiStar (gradPsi (X k) - η k • gradient F (X k)) :=
      ((hinv (X (k + 1)) hk1_mem _).mp heq).symm
    exact ((mirrorStep_iff_isMinOn_prox hpsi (hη k) (X k) (gradPsi (X k))
      (X (k + 1))).mp hgrad_eq).2
  tfae_have 3 → 1 := fun ⟨h0, hprox⟩ k ↦ by
    induction k with
    | zero =>
      rw [h0, mirrorXSeq_apply, mirrorThetaSeq_zero]
    | succ k ih =>
      have hk_mem : X k ∈ dualDomain psiStar := (hprox k).1
      have hgk : gradPsi (X k) = mirrorThetaSeq psiStar F η θ₀ k :=
        (hinv (X k) hk_mem _).mpr (by rw [ih, mirrorXSeq_apply])
      have hk1_mem : X (k + 1) ∈ dualDomain psiStar := (hprox (k + 1)).1
      have hstep := (mirrorStep_iff_isMinOn_prox hpsi (hη k) (X k) (gradPsi (X k))
        (X (k + 1))).mpr ⟨hk1_mem, (hprox k).2⟩
      rw [mirrorXSeq_apply, mirrorThetaSeq_succ, ← mirrorXSeq_apply]
      rw [hstep, hgk, ih]
  tfae_finish

/-- When `dualDomain psiStar` is open and `ψ := ψ⋆⋆` has Fréchet derivative
`innerSL ℝ (gradPsi x)` at every `x ∈ dualDomain psiStar`, `gradPsi` is a two-sided inverse to
`gradient psiStar` on `dualDomain psiStar`. -/
theorem dualGradInverse_of_hasFDerivAt {L_psi : ℝ} {psiStar : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (gradPsi : E → E)
    (hopen : IsOpen (dualDomain psiStar))
    (hderiv : ∀ x ∈ dualDomain psiStar,
      HasFDerivAt
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (psiStar w : EReal)) z).toReal)
        (innerSL ℝ (gradPsi x)) x) :
    ∀ x ∈ dualDomain psiStar, ∀ θ, gradPsi x = θ ↔ gradient psiStar θ = x := by
  let psi : E → EReal := TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (psiStar w : EReal))
  intro x hx θ
  rw [← TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hpsi.convexOn (hpsi.hasFDerivAt θ)]
  constructor
  · rintro rfl
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
      (TauCeti.fenchelConjugate_coe_ne_bot psiStar)
      (mem_dualDomain_iff.mp hx)).mpr fun x' hx' ↦ ?_
    have hx'm : x' ∈ dualDomain psiStar := mem_dualDomain_iff.mpr hx'
    have hconv : ConvexOn ℝ (dualDomain psiStar) (fun z ↦ (psi z).toReal) := by
      simpa only [dualDomain_def] using TauCeti.convexOn_toReal_fenchelConjugate_coe psiStar
    have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_dualDomain psiStar)
      (fun z hz ↦ (hderiv z hz).hasFDerivWithinAt)).mp hconv
    simpa only [innerSL_apply_apply, innerₗ_apply_apply, real_inner_comm] using
      htan x' hx'm x hx
  · intro hsub
    have hinner : ∀ v : E, ⟪gradPsi x - θ, v⟫_ℝ = 0 := fun v ↦ by
      have hdir : ∀ w : E, ⟪θ, w⟫_ℝ ≤ ⟪gradPsi x, w⟫_ℝ := fun w ↦ by
        have hpath : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
        have hcomp : HasDerivAt (fun t : ℝ ↦ (psi (x + t • w)).toReal) ⟪gradPsi x, w⟫_ℝ 0 := by
          have hfd : HasFDerivAt (fun z ↦ (psi z).toReal) (innerSL ℝ (gradPsi x))
              (x + (0 : ℝ) • w) := by
            simpa only [zero_smul, add_zero] using hderiv x hx
          have hfx := (hfd.comp 0 hpath.hasFDerivAt).hasDerivAt
          simpa [Function.comp_def, innerSL_apply_apply] using hfx
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
          (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
        have hev_dom : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∈ dualDomain psiStar := by
          have hc : ContinuousAt (fun t : ℝ ↦ x + t • w) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          have hmem : (fun t : ℝ ↦ x + t • w) 0 ∈ dualDomain psiStar := by simpa using hx
          exact nhdsWithin_le_nhds (hc.preimage_mem_nhds (hopen.mem_nhds hmem))
        refine ge_of_tendsto hslope ?_
        filter_upwards [self_mem_nhdsWithin, hev_dom] with t ht hdom
        have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub
          (mem_dualDomain_iff.mp hdom)
        rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm]
          at hle
        rw [slope_def_field, sub_zero, zero_smul, add_zero]
        exact (le_div_iff₀ (Set.mem_Ioi.mp ht)).mpr (by linarith)
      have h1 := hdir v
      have h2 := hdir (-v)
      rw [inner_neg_right, inner_neg_right] at h2
      rw [inner_sub_left]
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner (gradPsi x - θ)))

/-- Concrete instantiation of `dualGradInverse_of_hasFDerivAt` for `ψ⋆(θ) = (1 / 2) * ‖θ‖ ^ 2`
with primal conjugate `ψ(x) = (1 / 2) * ‖x‖ ^ 2`, `dualDomain ψ⋆ = Set.univ`, and
`gradPsi = id`. -/
theorem dualGradInverse_half_norm_sq :
    dualDomain (fun θ : E ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) = Set.univ ∧
      ∀ x ∈ dualDomain (fun θ : E ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2),
        ∀ θ : E, id x = θ ↔ gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) θ = x := by
  have hconj : ∀ z : E,
      TauCeti.fenchelConjugate (innerₗ E) (fun w : E ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) z =
        (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) := fun z ↦ by
    simpa only [one_div, mul_one] using
      TauCeti.fenchelConjugate_half_mul_norm_sq (H := E) (L := 1) zero_lt_one z
  have hdom : dualDomain (fun θ : E ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) = Set.univ := by
    ext z
    simp only [mem_dualDomain_iff, mem_univ, iff_true]
    rw [hconj z]
    exact EReal.coe_ne_top _
  refine ⟨hdom, dualGradInverse_of_hasFDerivAt isSmoothConvex_half_norm_sq id
    (hdom ▸ isOpen_univ) fun x _ ↦ ?_⟩
  have hfun : (fun z : E ↦ (TauCeti.fenchelConjugate (innerₗ E)
      (fun w : E ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) z).toReal) =
      fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z
    rw [hconj z, EReal.toReal_coe]
  rw [hfun]
  exact hasFDerivAt_half_norm_sq x

end MirrorEquiv

/-! ### Mirror Descent Energy and Convergence (`prop:mirror`, `cor:mirror`) -/

section MirrorConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Initial mirror descent energy `V_w^(0) = D_{ψ⋆}(θ₀, w)`. -/
@[simp]
theorem mdEnergy_zero (psiStar F : E → ℝ) (η : ℕ → ℝ) (θ₀ w : E) :
    mdEnergy psiStar F η θ₀ w 0 = dualDivReal psiStar θ₀ w := by
  simp [mdEnergy_def]

/-- Single-step energy monotonicity `V_w^(k + 1) ≤ V_w^(k)` under per-step conditions. -/
theorem mdEnergy_succ_le_of_step {L_psi LF : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (hF : IsMirrorSmoothOn LF (dualDomain psiStar) F)
    {η : ℕ → ℝ} {k : ℕ} (hη_nonneg : ∀ i < k, 0 ≤ η i) (hηk_pos : 0 < η k)
    (hηk_le : η k ≤ 1 / (LF * L_psi)) (θ₀ : E) {w : E} (hw : w ∈ dualDomain psiStar) :
    mdEnergy psiStar F η θ₀ w (k + 1) ≤ mdEnergy psiStar F η θ₀ w k := by
  let θk := mirrorThetaSeq psiStar F η θ₀ k
  let θk1 := mirrorThetaSeq psiStar F η θ₀ (k + 1)
  let Xk := mirrorXSeq psiStar F η θ₀ k
  let Xk1 := mirrorXSeq psiStar F η θ₀ (k + 1)
  let ak := cumsum η k
  let ak1 := cumsum η (k + 1)
  have hXk_mem : Xk ∈ dualDomain psiStar := mirrorXSeq_mem_dualDomain hpsi η θ₀ k
  have hXk1_mem : Xk1 ∈ dualDomain psiStar := mirrorXSeq_mem_dualDomain hpsi η θ₀ (k + 1)
  have hak_nonneg : 0 ≤ ak := by
    rw [show ak = cumsum η k from rfl, cumsum_apply]
    exact Finset.sum_nonneg fun i hi ↦ hη_nonneg i (Finset.mem_range.mp hi)
  have hak1_eq : ak1 = ak + η k := by simp [ak1, ak, Finset.sum_range_succ]
  have hak1_nonneg : 0 ≤ ak1 := hak1_eq ▸ add_nonneg hak_nonneg hηk_pos.le
  have hθ_step : θk - θk1 = η k • gradient F Xk := by
    simp [θk1, θk, Xk]
  have hF_smooth : F Xk1 - F Xk ≤
      LF / 2 * ‖Xk1 - Xk‖ ^ 2 + ⟪gradient F Xk, Xk1 - Xk⟫_ℝ := by
    linarith [hF.apply_le_add_inner_add_div hXk_mem hXk1_mem]
  have hF_conv : F Xk - F w ≤ ⟪gradient F Xk, Xk - w⟫_ℝ := by
    have htan := hF.add_inner_le hXk_mem hw
    have hneg : ⟪gradient F Xk, w - Xk⟫_ℝ = -⟪gradient F Xk, Xk - w⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hdiv_diff : dualDivReal psiStar θk1 w - dualDivReal psiStar θk w =
      psiStar θk1 - psiStar θk + η k * ⟪gradient F Xk, w⟫_ℝ := by
    rw [dualDivReal_def, dualDivReal_def]
    have hinn : ⟪w, θk⟫_ℝ - ⟪w, θk1⟫_ℝ = η k * ⟪gradient F Xk, w⟫_ℝ := by
      rw [← inner_sub_right, hθ_step, real_inner_smul_right, real_inner_comm]
    linarith
  have hV_diff : mdEnergy psiStar F η θ₀ w (k + 1) - mdEnergy psiStar F η θ₀ w k =
      ak1 * (F Xk1 - F Xk) + η k * (F Xk - F w) +
        (dualDivReal psiStar θk1 w - dualDivReal psiStar θk w) := by
    simp only [mdEnergy_def]
    change ak1 * (F Xk1 - F w) + dualDivReal psiStar θk1 w -
        (ak * (F Xk - F w) + dualDivReal psiStar θk w) = _
    rw [hak1_eq]
    ring
  have hinner_grad :
      ak1 * ⟪gradient F Xk, Xk1 - Xk⟫_ℝ + η k * ⟪gradient F Xk, Xk - w⟫_ℝ +
        η k * ⟪gradient F Xk, w⟫_ℝ =
      (ak1 / η k) * ⟪θk - θk1, Xk1⟫_ℝ - (ak / η k) * ⟪θk - θk1, Xk⟫_ℝ := by
    have hηne : η k ≠ 0 := hηk_pos.ne'
    have hg1 : ⟪gradient F Xk, Xk1⟫_ℝ = (1 / η k) * ⟪θk - θk1, Xk1⟫_ℝ := by
      rw [hθ_step, real_inner_smul_left]
      field_simp [hηne]
    have hg2 : ⟪gradient F Xk, Xk⟫_ℝ = (1 / η k) * ⟪θk - θk1, Xk⟫_ℝ := by
      rw [hθ_step, real_inner_smul_left]
      field_simp [hηne]
    have hsplit1 : ⟪gradient F Xk, Xk1 - Xk⟫_ℝ =
        ⟪gradient F Xk, Xk1⟫_ℝ - ⟪gradient F Xk, Xk⟫_ℝ := inner_sub_right _ _ _
    have hsplit2 : ⟪gradient F Xk, Xk - w⟫_ℝ =
        ⟪gradient F Xk, Xk⟫_ℝ - ⟪gradient F Xk, w⟫_ℝ := inner_sub_right _ _ _
    rw [hsplit1, hsplit2, hg1, hg2, hak1_eq]
    field_simp [hηne]
    ring
  have hpsi_split : psiStar θk1 - psiStar θk =
      (ak1 / η k) * (psiStar θk1 - psiStar θk) + (ak / η k) * (psiStar θk - psiStar θk1) := by
    have hηne : η k ≠ 0 := hηk_pos.ne'
    rw [hak1_eq]
    field_simp [hηne]
    ring
  have hc1 : psiStar θk1 - psiStar θk + ⟪θk - θk1, Xk1⟫_ℝ ≤
      -(1 / (2 * L_psi)) * ‖Xk1 - Xk‖ ^ 2 := by
    have hco := hpsi.cocoercive_sub_le θk1 θk
    have hXk_eq : gradient psiStar θk = Xk := (mirrorXSeq_apply psiStar F η θ₀ k).symm
    have hXk1_eq : gradient psiStar θk1 = Xk1 := (mirrorXSeq_apply psiStar F η θ₀ (k + 1)).symm
    rw [hXk_eq, hXk1_eq, real_inner_comm, norm_sub_rev Xk Xk1] at hco
    linarith
  have hc2 : psiStar θk - psiStar θk1 - ⟪θk - θk1, Xk⟫_ℝ ≤
      -(1 / (2 * L_psi)) * ‖Xk1 - Xk‖ ^ 2 := by
    have hco := hpsi.cocoercive_sub_le θk θk1
    have hXk_eq : gradient psiStar θk = Xk := (mirrorXSeq_apply psiStar F η θ₀ k).symm
    have hXk1_eq : gradient psiStar θk1 = Xk1 := (mirrorXSeq_apply psiStar F η θ₀ (k + 1)).symm
    rw [hXk_eq, hXk1_eq] at hco
    have hneg : ⟪Xk, θk1 - θk⟫_ℝ = -⟪θk - θk1, Xk⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    linarith
  have hstep1 : mdEnergy psiStar F η θ₀ w (k + 1) - mdEnergy psiStar F η θ₀ w k ≤
      (ak1 / η k) * (psiStar θk1 - psiStar θk + ⟪θk - θk1, Xk1⟫_ℝ) +
        (ak / η k) * (psiStar θk - psiStar θk1 - ⟪θk - θk1, Xk⟫_ℝ) +
        (ak1 * LF / 2) * ‖Xk1 - Xk‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hF_smooth hak1_nonneg
    have h2 := mul_le_mul_of_nonneg_left hF_conv hηk_pos.le
    rw [hV_diff, hdiv_diff]
    linarith
  have hstep2 : mdEnergy psiStar F η θ₀ w (k + 1) - mdEnergy psiStar F η θ₀ w k ≤
      -((1 / 2) * ((ak + ak1) / (L_psi * η k) - ak1 * LF)) * ‖Xk1 - Xk‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hc1 (div_nonneg hak1_nonneg hηk_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hc2 (div_nonneg hak_nonneg hηk_pos.le)
    have hcoef :
        (ak1 / η k) * (-(1 / (2 * L_psi)) * ‖Xk1 - Xk‖ ^ 2) +
          (ak / η k) * (-(1 / (2 * L_psi)) * ‖Xk1 - Xk‖ ^ 2) +
          (ak1 * LF / 2) * ‖Xk1 - Xk‖ ^ 2 =
        -((1 / 2) * ((ak + ak1) / (L_psi * η k) - ak1 * LF)) * ‖Xk1 - Xk‖ ^ 2 := by
      have hLne : L_psi ≠ 0 := hpsi.pos.ne'
      have hηne : η k ≠ 0 := hηk_pos.ne'
      field_simp [hLne, hηne]
      ring
    linarith
  have hcoef_nonneg : 0 ≤ (ak + ak1) / (L_psi * η k) - ak1 * LF := by
    have hprod_pos : 0 < L_psi * η k := mul_pos hpsi.pos hηk_pos
    have hηLF : LF * L_psi * η k ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hηk_le (mul_pos hF.pos hpsi.pos).le
      rwa [mul_one_div_cancel (mul_pos hF.pos hpsi.pos).ne'] at h
    have hinv : LF ≤ 1 / (L_psi * η k) := (le_div_iff₀ hprod_pos).mpr (by linarith)
    have hsplit : (ak + ak1) / (L_psi * η k) - ak1 * LF =
        ak1 * (1 / (L_psi * η k) - LF) + ak / (L_psi * η k) := by
      field_simp [hprod_pos.ne']
      ring
    rw [hsplit]
    exact add_nonneg (mul_nonneg hak1_nonneg (sub_nonneg.mpr hinv))
      (div_nonneg hak_nonneg hprod_pos.le)
  have hnonpos : mdEnergy psiStar F η θ₀ w (k + 1) - mdEnergy psiStar F η θ₀ w k ≤ 0 := by
    refine hstep2.trans ?_
    rw [neg_mul, neg_nonpos]
    exact mul_nonneg (mul_nonneg (by positivity) hcoef_nonneg) (sq_nonneg _)
  linarith

/-- Energy monotonicity for mirror descent: `V_w^(k + 1) ≤ V_w^(k)`. -/
theorem mdEnergy_succ_le {L_psi LF : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (hF : IsMirrorSmoothOn LF (dualDomain psiStar) F)
    {η : ℕ → ℝ} (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / (LF * L_psi))
    (θ₀ : E) {w : E} (hw : w ∈ dualDomain psiStar) (k : ℕ) :
    mdEnergy psiStar F η θ₀ w (k + 1) ≤ mdEnergy psiStar F η θ₀ w k :=
  mdEnergy_succ_le_of_step hpsi hF (fun i _ ↦ (hη i).1.le) (hη k).1 (hη k).2 θ₀ hw

/-- **Suboptimality bound for mirror descent**:
`F(X_k) - F(w) ≤ D_{ψ⋆}(θ₀, w) / a_k` for all `k ≥ 1` and `w ∈ dualDomain psiStar`. -/
theorem mirror_suboptimal_le {L_psi LF : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (hF : IsMirrorSmoothOn LF (dualDomain psiStar) F)
    {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hη : ∀ i < k, 0 < η i ∧ η i ≤ 1 / (LF * L_psi))
    (θ₀ : E) {w : E} (hw : w ∈ dualDomain psiStar) :
    F (mirrorXSeq psiStar F η θ₀ k) - F w ≤ dualDivReal psiStar θ₀ w / cumsum η k := by
  have henergy : ∀ m ≤ k, mdEnergy psiStar F η θ₀ w m ≤ mdEnergy psiStar F η θ₀ w 0 := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hm_lt : m < k := hm
      have hsucc := mdEnergy_succ_le_of_step hpsi hF
        (fun i hi ↦ (hη i (hi.trans hm_lt)).1.le) (hη m hm_lt).1 (hη m hm_lt).2 θ₀ hw
      exact hsucc.trans (ih (Nat.le_of_succ_le hm))
  have hk_le := henergy k le_rfl
  rw [mdEnergy_def, mdEnergy_zero] at hk_le
  have hdiv_nn : 0 ≤ dualDivReal psiStar (mirrorThetaSeq psiStar F η θ₀ k) w :=
    dualDivReal_nonneg hw _
  have hmul :
      cumsum η k * (F (mirrorXSeq psiStar F η θ₀ k) - F w) ≤ dualDivReal psiStar θ₀ w := by
    linarith
  have ha_pos : 0 < cumsum η k := by
    rw [cumsum_apply]
    exact Finset.sum_pos (fun i hi ↦ (hη i (Finset.mem_range.mp hi)).1)
      (Finset.nonempty_range_iff.mpr (by omega))
  exact (le_div_iff₀ ha_pos).mpr (by linarith)

/-- **Constant stepsize mirror descent bound (`\label{cor:mirror}` (a))**. -/
theorem mirror_suboptimal_le_const {L_psi LF : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (hF : IsMirrorSmoothOn LF (dualDomain psiStar) F)
    {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hη : ∀ i < k, η i = 1 / (LF * L_psi))
    (θ₀ : E) {w : E} (hw : w ∈ dualDomain psiStar) :
    F (mirrorXSeq psiStar F η θ₀ k) - F w ≤ LF * L_psi * dualDivReal psiStar θ₀ w / k := by
  have hstep : ∀ i < k, 0 < η i ∧ η i ≤ 1 / (LF * L_psi) := fun i hi ↦ by
    rw [hη i hi]
    exact ⟨one_div_pos.mpr (mul_pos hF.pos hpsi.pos), le_rfl⟩
  have hsub := mirror_suboptimal_le hpsi hF hk hstep θ₀ hw
  have hsum : cumsum η k = (k : ℝ) / (LF * L_psi) := by
    rw [cumsum_apply]
    calc ∑ i ∈ Finset.range k, η i
        = ∑ _i ∈ Finset.range k, 1 / (LF * L_psi) :=
          Finset.sum_congr rfl fun i hi ↦ hη i (Finset.mem_range.mp hi)
      _ = (k : ℝ) * (1 / (LF * L_psi)) := by simp
      _ = (k : ℝ) / (LF * L_psi) := by ring
  rw [hsum] at hsub
  have heq : dualDivReal psiStar θ₀ w / ((k : ℝ) / (LF * L_psi)) =
      LF * L_psi * dualDivReal psiStar θ₀ w / k := by
    field_simp
  rwa [heq] at hsub

/-- **Value convergence for bounded-below objectives (`\label{cor:mirror}` (b), finite case)**. -/
theorem tendsto_mirror_of_bddBelow {L_psi LF : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (hF : IsMirrorSmoothOn LF (dualDomain psiStar) F)
    {η : ℕ → ℝ} (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / (LF * L_psi))
    (hη_sum : Tendsto (cumsum η) atTop atTop) (hbdd : BddBelow (F '' dualDomain psiStar))
    (θ₀ : E) :
    Tendsto (fun k ↦ F (mirrorXSeq psiStar F η θ₀ k)) atTop
      (𝓝 (sInf (F '' dualDomain psiStar))) := by
  let m : ℝ := sInf (F '' dualDomain psiStar)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : (F '' dualDomain psiStar).Nonempty :=
    ⟨F (mirrorXSeq psiStar F η θ₀ 0), mirrorXSeq psiStar F η θ₀ 0,
      mirrorXSeq_mem_dualDomain hpsi η θ₀ 0, rfl⟩
  obtain ⟨y, ⟨w, hw, rfl⟩, hwy⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right m (half_pos hε))
  have hdiv_lim : Tendsto (fun k ↦ dualDivReal psiStar θ₀ w / cumsum η k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hη_sum.inv_tendsto_atTop.const_mul (dualDivReal psiStar θ₀ w)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (hdiv_lim.eventually (Iio_mem_nhds (half_pos hε))))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hdiv_lt⟩ := hN k hk
  have hlow : m ≤ F (mirrorXSeq psiStar F η θ₀ k) :=
    csInf_le hbdd ⟨mirrorXSeq psiStar F η θ₀ k, mirrorXSeq_mem_dualDomain hpsi η θ₀ k, rfl⟩
  have hupp := mirror_suboptimal_le hpsi hF hk1 (fun i _ ↦ hη i) θ₀ hw
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Divergence to `-∞` for lower-unbounded objectives (`\label{cor:mirror}` (b), unbounded
case)**. -/
theorem tendsto_mirror_atBot {L_psi LF : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (hF : IsMirrorSmoothOn LF (dualDomain psiStar) F)
    {η : ℕ → ℝ} (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / (LF * L_psi))
    (hη_sum : Tendsto (cumsum η) atTop atTop)
    (hunbdd : ¬ BddBelow (F '' dualDomain psiStar)) (θ₀ : E) :
    Tendsto (fun k ↦ F (mirrorXSeq psiStar F η θ₀ k)) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  rw [not_bddBelow_iff] at hunbdd
  obtain ⟨_, ⟨w, hw, rfl⟩, hw_lt⟩ := hunbdd (M - 1)
  have hdiv_lim : Tendsto (fun k ↦ dualDivReal psiStar θ₀ w / cumsum η k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hη_sum.inv_tendsto_atTop.const_mul (dualDivReal psiStar θ₀ w)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (hdiv_lim.eventually (Iio_mem_nhds zero_lt_one)))
  rw [eventually_atTop]
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hdiv_lt⟩ := hN k hk
  have hupp := mirror_suboptimal_le hpsi hF hk1 (fun i _ ↦ hη i) θ₀ hw
  linarith

/-- **Unified `EReal` convergence (`\label{cor:mirror}` (b))**: `F(X_k) → ⨅ x ∈ dom ψ, F(x)` in
`EReal`, covering both bounded and unbounded objectives. -/
theorem tendsto_mirror_ereal {L_psi LF : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (hF : IsMirrorSmoothOn LF (dualDomain psiStar) F)
    {η : ℕ → ℝ} (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / (LF * L_psi))
    (hη_sum : Tendsto (cumsum η) atTop atTop) (θ₀ : E) :
    Tendsto (fun k ↦ (F (mirrorXSeq psiStar F η θ₀ k) : EReal)) atTop
      (𝓝 (⨅ x ∈ dualDomain psiStar, (F x : EReal))) := by
  by_cases hbdd : BddBelow (F '' dualDomain psiStar)
  · have hlim := tendsto_mirror_of_bddBelow hpsi hF hη hη_sum hbdd θ₀
    have hinf_eq : (⨅ x ∈ dualDomain psiStar, (F x : EReal)) =
        ((sInf (F '' dualDomain psiStar) : ℝ) : EReal) := by
      have hne : (F '' dualDomain psiStar).Nonempty :=
        ⟨F (mirrorXSeq psiStar F η θ₀ 0), mirrorXSeq psiStar F η θ₀ 0,
          mirrorXSeq_mem_dualDomain hpsi η θ₀ 0, rfl⟩
      have hne_bot : (⨅ x ∈ dualDomain psiStar, (F x : EReal)) ≠ ⊥ := by
        obtain ⟨c, hc⟩ := hbdd
        exact ne_bot_of_gt ((EReal.bot_lt_coe c).trans_le
          (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hc ⟨x, hx, rfl⟩)))
      have hne_top : (⨅ x ∈ dualDomain psiStar, (F x : EReal)) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _)
          (iInf₂_le (mirrorXSeq psiStar F η θ₀ 0) (mirrorXSeq_mem_dualDomain hpsi η θ₀ 0))
      rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_eq_coe_iff]
      refine le_antisymm ?_ ?_
      · refine le_csInf hne ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
        exact iInf₂_le x hx
      · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
        exact le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)
    rw [hinf_eq]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp hlim
  · have hbot : (⨅ x ∈ dualDomain psiStar, (F x : EReal)) = ⊥ := by
      by_contra hne_bot
      have hne_top : (⨅ x ∈ dualDomain psiStar, (F x : EReal)) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _)
          (iInf₂_le (mirrorXSeq psiStar F η θ₀ 0) (mirrorXSeq_mem_dualDomain hpsi η θ₀ 0))
      obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := (not_bddBelow_iff.mp hbdd)
        (⨅ x ∈ dualDomain psiStar, (F x : EReal)).toReal
      have hle := iInf₂_le (f := fun x (_ : x ∈ dualDomain psiStar) ↦ (F x : EReal)) w hw
      rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
      linarith
    rw [hbot]
    exact EReal.tendsto_coe_atBot.comp (tendsto_mirror_atBot hpsi hF hη hη_sum hbdd θ₀)

/-- **Optimal-value bound when `F` attains its constrained minimum (`\label{cor:mirror}`
(c))**. -/
theorem mirror_suboptimal_le_of_isMinOn {L_psi LF : ℝ} {psiStar F : E → ℝ}
    (hpsi : IsSmoothConvex L_psi psiStar) (hF : IsMirrorSmoothOn LF (dualDomain psiStar) F)
    {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hη : ∀ i < k, 0 < η i ∧ η i ≤ 1 / (LF * L_psi))
    (θ₀ : E) {xStar : E} (hxStar : xStar ∈ dualDomain psiStar)
    (hmin : IsMinOn F (dualDomain psiStar) xStar) :
    F (mirrorXSeq psiStar F η θ₀ k) - sInf (F '' dualDomain psiStar) ≤
      dualDivReal psiStar θ₀ xStar / cumsum η k := by
  have hleast : IsLeast (F '' dualDomain psiStar) (F xStar) :=
    ⟨⟨xStar, hxStar, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
  rw [hleast.csInf_eq]
  exact mirror_suboptimal_le hpsi hF hk hη θ₀ hxStar

end MirrorConvergence

/-! ### Gradient Descent as Mirror Descent (`thm:gradientdescent`, `cor:gradientdescent`) -/

section GradientDescentMirror

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Norm-minimization correspondence**: mirror descent with `ψ⋆ = f` and
`F(p) = (1 / 2) * ‖p‖ ^ 2` produces the gradient descent sequence `gdSeq f η x₀`. -/
theorem mirrorThetaSeq_half_norm_sq_eq_gdSeq (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    mirrorThetaSeq f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) η x₀ k = gdSeq f η x₀ k := by
  induction k with
  | zero => rw [mirrorThetaSeq_zero, gdSeq_zero]
  | succ k ih =>
    rw [mirrorThetaSeq_succ, gdSeq_succ, ih, gradient_half_norm_sq]

/-- Primal sequence correspondence `X_k = ∇f(x_k)` for mirror descent with `ψ⋆ = f` and
`F(p) = (1 / 2) * ‖p‖ ^ 2`. -/
theorem mirrorXSeq_half_norm_sq_eq_grad_gdSeq (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    mirrorXSeq f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) η x₀ k =
      gradient f (gdSeq f η x₀ k) := by
  rw [mirrorXSeq_apply, mirrorThetaSeq_half_norm_sq_eq_gdSeq]

/-- **Gradient norm minimization**:
`‖∇f(x_k)‖^2 - ‖p‖^2 ≤ 2 D_f(x₀, p) / a_k` for all `p ∈ dom f⋆` and `k ≥ 1`. -/
theorem grad_norm_sq_sub_le_of_gdSeq {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hη : ∀ i < k, 0 < η i ∧ η i ≤ 1 / L)
    (x₀ : E) {p : E} (hp : p ∈ dualDomain f) :
    ‖gradient f (gdSeq f η x₀ k)‖ ^ 2 - ‖p‖ ^ 2 ≤ 2 * dualDivReal f x₀ p / cumsum η k := by
  have hη' : ∀ i < k, 0 < η i ∧ η i ≤ 1 / (1 * L) := by
    simpa only [one_mul] using hη
  have hsub := mirror_suboptimal_le hf (isMirrorSmoothOn_half_norm_sq f) hk hη' x₀ hp
  rw [mirrorXSeq_half_norm_sq_eq_grad_gdSeq] at hsub
  calc ‖gradient f (gdSeq f η x₀ k)‖ ^ 2 - ‖p‖ ^ 2
      = 2 * ((1 / 2 : ℝ) * ‖gradient f (gdSeq f η x₀ k)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖p‖ ^ 2) := by ring
    _ ≤ 2 * (dualDivReal f x₀ p / cumsum η k) := mul_le_mul_of_nonneg_left hsub zero_le_two
    _ = 2 * dualDivReal f x₀ p / cumsum η k := by ring

/-- **Constant stepsize gradient norm bound (`\label{cor:gradientdescent}` (a))**. -/
theorem grad_norm_sq_sub_le_of_gdSeq_const {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hη : ∀ i < k, η i = 1 / L)
    (x₀ : E) {p : E} (hp : p ∈ dualDomain f) :
    ‖gradient f (gdSeq f η x₀ k)‖ ^ 2 - ‖p‖ ^ 2 ≤ 2 * L * dualDivReal f x₀ p / k := by
  have hη' : ∀ i < k, η i = 1 / (1 * L) := by
    simpa only [one_mul] using hη
  have hsub := mirror_suboptimal_le_const hf (isMirrorSmoothOn_half_norm_sq f) hk hη' x₀ hp
  rw [mirrorXSeq_half_norm_sq_eq_grad_gdSeq] at hsub
  calc ‖gradient f (gdSeq f η x₀ k)‖ ^ 2 - ‖p‖ ^ 2
      = 2 * ((1 / 2 : ℝ) * ‖gradient f (gdSeq f η x₀ k)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖p‖ ^ 2) := by ring
    _ ≤ 2 * (1 * L * dualDivReal f x₀ p / k) := mul_le_mul_of_nonneg_left hsub zero_le_two
    _ = 2 * L * dualDivReal f x₀ p / k := by ring

/-- **Gradient convergence (`\label{cor:gradientdescent}` (b))**: `∇f(x_k) → p⋆` whenever
`a_k → ∞`, without assuming `HasMinNormPoint f`. -/
theorem tendsto_grad_gdSeq {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {η : ℕ → ℝ} (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / L)
    (hη_sum : Tendsto (cumsum η) atTop atTop) (x₀ : E) :
    Tendsto (fun k ↦ gradient f (gdSeq f η x₀ k)) atTop (𝓝 (minNormPoint f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun z : E ↦ ‖z‖ ^ 2) (minNormPoint f) :=
    (continuous_norm.pow 2).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε ^ 2 / 2) (by positivity)
  obtain ⟨p, hp_mem, hp_dist⟩ :=
    Metric.mem_closure_iff.mp hf.minNormPoint_mem_closure δ hδ_pos
  have hp_sq : ‖p‖ ^ 2 - ‖minNormPoint f‖ ^ 2 < ε ^ 2 / 2 := by
    have hp_lt := hδ (by simpa only [dist_comm] using hp_dist)
    rw [Real.dist_eq] at hp_lt
    exact (abs_lt.mp hp_lt).2
  have hdiv_lim : Tendsto (fun k ↦ 2 * dualDivReal f x₀ p / cumsum η k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hη_sum.inv_tendsto_atTop.const_mul (2 * dualDivReal f x₀ p)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (hdiv_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε ^ 2 / 2))))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hdiv_lt⟩ := hN k hk
  have hgd := grad_norm_sq_sub_le_of_gdSeq hf hk1 (fun i _ ↦ hη i) x₀ hp_mem
  have hsub_sq := hf.norm_sub_minNormPoint_sq_le
    (subset_closure (gradient_mem_dualDomain hf (gdSeq f η x₀ k)))
  have hsq_lt : ‖gradient f (gdSeq f η x₀ k) - minNormPoint f‖ ^ 2 < ε ^ 2 := by linarith
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt

/-- **Quantitative gradient convergence (`\label{cor:gradientdescent}` (c))** under
`HasMinNormPoint f`. -/
theorem norm_grad_gdSeq_sub_minNormPoint_sq_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hmin : HasMinNormPoint f) {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hη : ∀ i < k, 0 < η i ∧ η i ≤ 1 / L) (x₀ : E) :
    ‖gradient f (gdSeq f η x₀ k) - minNormPoint f‖ ^ 2 ≤
      2 * dualDivReal f x₀ (minNormPoint f) / cumsum η k := by
  have h1 := hf.norm_sub_minNormPoint_sq_le
    (subset_closure (gradient_mem_dualDomain hf (gdSeq f η x₀ k)))
  have h2 := grad_norm_sq_sub_le_of_gdSeq hf hk hη x₀ (hasMinNormPoint_iff.mp hmin)
  exact h1.trans h2

/-- **Constant stepsize gradient convergence (`\label{cor:gradientdescent}` (d))** under
`HasMinNormPoint f`. -/
theorem norm_grad_gdSeq_sub_minNormPoint_sq_le_const {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hmin : HasMinNormPoint f) {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hη : ∀ i < k, η i = 1 / L) (x₀ : E) :
    ‖gradient f (gdSeq f η x₀ k) - minNormPoint f‖ ^ 2 ≤
        ‖gradient f (gdSeq f η x₀ k)‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ∧
      ‖gradient f (gdSeq f η x₀ k)‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
        2 * L * dualDivReal f x₀ (minNormPoint f) / k :=
  ⟨hf.norm_sub_minNormPoint_sq_le
      (subset_closure (gradient_mem_dualDomain hf (gdSeq f η x₀ k))),
    grad_norm_sq_sub_le_of_gdSeq_const hf hk hη x₀ (hasMinNormPoint_iff.mp hmin)⟩

end GradientDescentMirror

/-! ### Average Displacement `q_k` (`gdAvgDisp`) Convergence -/

section GDAvgDisplacement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Telescoping displacement identity `x_k - x₀ = -∑_{i < k} η_i ∇f(x_i)`. -/
theorem gdSeq_sub_initial_eq (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    gdSeq f η x₀ k - x₀ = -∑ i ∈ Finset.range k, η i • gradient f (gdSeq f η x₀ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gdSeq_succ, Finset.sum_range_succ]
    calc gdSeq f η x₀ k - η k • gradient f (gdSeq f η x₀ k) - x₀
        = (gdSeq f η x₀ k - x₀) - η k • gradient f (gdSeq f η x₀ k) := by abel
      _ = -(∑ i ∈ Finset.range k, η i • gradient f (gdSeq f η x₀ i) +
            η k • gradient f (gdSeq f η x₀ k)) := by rw [ih]; abel

/-- **Weighted-average representation**:
`q_k = (1 / a_k) • ∑_{i < k} η_i • ∇f(x_i)`. -/
theorem gdAvgDisp_eq_weighted_sum (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    gdAvgDisp f η x₀ k =
      (1 / cumsum η k) • ∑ i ∈ Finset.range k, η i • gradient f (gdSeq f η x₀ i) := by
  rw [gdAvgDisp_def, gdSeq_sub_initial_eq, neg_smul_neg]

/-- Equivalence between `gdAvgDisp f η x₀ k` and `Filter.rieszMean`. -/
private lemma gdAvgDisp_eq_rieszMean (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    gdAvgDisp f η x₀ k = Filter.rieszMean η (fun i ↦ gradient f (gdSeq f η x₀ i)) k := by
  rw [gdAvgDisp_eq_weighted_sum, Filter.rieszMean_def, cumsum_apply, one_div]

/-- **Dual domain membership of `q_k`** (GD `q_k` theorem (a)): `q_k ∈ dom f⋆` for `k ≥ 1`. -/
theorem gdAvgDisp_mem_dualDomain {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hη : ∀ i < k, 0 < η i) (x₀ : E) :
    gdAvgDisp f η x₀ k ∈ dualDomain f := by
  have ha_pos : 0 < cumsum η k := by
    rw [cumsum_apply]
    exact Finset.sum_pos (fun i hi ↦ hη i (Finset.mem_range.mp hi))
      (Finset.nonempty_range_iff.mpr (by omega))
  have hsum_w : ∑ i ∈ Finset.range k, η i / cumsum η k = 1 := by
    rw [← Finset.sum_div, ← cumsum_apply, div_self ha_pos.ne']
  have hmem := (convex_dualDomain f).sum_mem
    (t := Finset.range k) (w := fun i ↦ η i / cumsum η k)
    (z := fun i ↦ gradient f (gdSeq f η x₀ i))
    (fun i hi ↦ div_nonneg (hη i (Finset.mem_range.mp hi)).le ha_pos.le)
    hsum_w
    (fun i _ ↦ gradient_mem_dualDomain hf _)
  have heq : gdAvgDisp f η x₀ k =
      ∑ i ∈ Finset.range k, (η i / cumsum η k) • gradient f (gdSeq f η x₀ i) := by
    rw [gdAvgDisp_eq_weighted_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, one_div_mul_eq_div]
  rwa [heq]

/-- **Convergence of `q_k` to `p⋆`** (GD `q_k` theorem (b)) via `Filter.Tendsto.rieszMean`. -/
theorem tendsto_gdAvgDisp {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {η : ℕ → ℝ} (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / L)
    (hη_sum : Tendsto (cumsum η) atTop atTop) (x₀ : E) :
    Tendsto (gdAvgDisp f η x₀) atTop (𝓝 (minNormPoint f)) := by
  have hgrad := tendsto_grad_gdSeq hf hη hη_sum x₀
  have hriesz := hgrad.rieszMean (fun k ↦ (hη k).1.le)
    (hη_sum.congr fun n ↦ cumsum_apply η n)
  exact hriesz.congr fun k ↦ (gdAvgDisp_eq_rieszMean f η x₀ k).symm

private lemma one_add_sum_inv_sqrt_le {k : ℕ} (hk : 1 ≤ k) :
    1 + ∑ i ∈ Finset.Ico 1 k, (1 / Real.sqrt i) ≤ 2 * Real.sqrt k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have hm : ∀ m : ℕ, 2 ≤ m →
        1 + ∑ i ∈ Finset.Ico 1 m, (1 / Real.sqrt i) ≤ 2 * Real.sqrt (m - 1 : ℕ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m), Nat.add_sub_cancel]
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        have hsqrt_m : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by positivity)
        have hsqrt_m1 : 0 ≤ Real.sqrt (m - 1 : ℕ) := Real.sqrt_nonneg _
        have hle_sqrt : Real.sqrt (m - 1 : ℕ) ≤ Real.sqrt m :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
        have hconj : (Real.sqrt m - Real.sqrt (m - 1 : ℕ)) *
            (Real.sqrt m + Real.sqrt (m - 1 : ℕ)) = 1 := by
          have hsq1 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
          have hsq2 : Real.sqrt (m - 1 : ℕ) ^ 2 = ((m - 1 : ℕ) : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          nlinarith
        have hsum_pos : 0 < Real.sqrt m + Real.sqrt (m - 1 : ℕ) := by linarith
        have hstep : 1 / Real.sqrt m ≤ 2 * (Real.sqrt m - Real.sqrt (m - 1 : ℕ)) := by
          have h1 : 1 / (2 * Real.sqrt m) ≤ 1 / (Real.sqrt m + Real.sqrt (m - 1 : ℕ)) :=
            one_div_le_one_div_of_le hsum_pos (by linarith)
          have h2 : 1 / (Real.sqrt m + Real.sqrt (m - 1 : ℕ)) =
              Real.sqrt m - Real.sqrt (m - 1 : ℕ) := by
            exact (div_eq_iff hsum_pos.ne').mpr hconj.symm
          have h3 : 1 / Real.sqrt m = 2 * (1 / (2 * Real.sqrt m)) := by ring
          linarith
        linarith
    have h1 := hm k hk2
    have h2 : Real.sqrt (k - 1 : ℕ) ≤ Real.sqrt k :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
    linarith

private lemma sum_inv_Ico_two_le_log {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico 2 k, (1 / (i : ℝ)) ≤ Real.log k := by
  rcases le_or_gt k 1 with hk1 | hk2
  · have hk_eq : k = 1 := le_antisymm hk1 hk
    subst hk_eq
    simp
  · have hm : ∀ m : ℕ, 2 ≤ m →
        ∑ i ∈ Finset.Ico 2 m, (1 / (i : ℝ)) ≤ Real.log (m - 1 : ℕ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ m), Nat.add_sub_cancel]
        have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm0)
        rw [Real.log_div hm1_pos.ne' hm0.ne', hcast] at hlog
        rw [hcast] at ih
        have hdiv : ((m : ℝ) - 1) / m - 1 = -(1 / m) := by
          field_simp [hm0.ne']
          ring
        linarith
    have h1 := hm k hk2
    have h2 : Real.log (k - 1 : ℕ) ≤ Real.log k := by
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < k - 1)) ?_
      exact_mod_cast Nat.sub_le k 1
    exact h1.trans h2

private lemma gdAvgDisp_const_eq {L : ℝ} (hL : 0 < L) {f : E → ℝ} {η : ℕ → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hη : ∀ i < k, η i = 1 / L) (x₀ : E) :
    gdAvgDisp f η x₀ k =
      (1 / (k : ℝ)) • ∑ i ∈ Finset.range k, gradient f (gdSeq f η x₀ i) := by
  have hsum : cumsum η k = (k : ℝ) / L := by
    rw [cumsum_apply]
    calc ∑ i ∈ Finset.range k, η i
        = ∑ _i ∈ Finset.range k, (1 / L) :=
          Finset.sum_congr rfl fun i hi ↦ hη i (Finset.mem_range.mp hi)
      _ = (k : ℝ) / L := by simp [div_eq_mul_inv]
  rw [gdAvgDisp_eq_weighted_sum, hsum]
  have heq : ∑ i ∈ Finset.range k, η i • gradient f (gdSeq f η x₀ i) =
      (1 / L) • ∑ i ∈ Finset.range k, gradient f (gdSeq f η x₀ i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hη i (Finset.mem_range.mp hi)]
  rw [heq, smul_smul]
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hL.ne', hk0]

private lemma norm_grad_initial_sub_minNormPoint_sq_le {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hmin : HasMinNormPoint f) (x₀ : E) :
    ‖gradient f x₀ - minNormPoint f‖ ^ 2 ≤ 2 * L * dualDivReal f x₀ (minNormPoint f) := by
  have hbdd := (hasMinNormPoint_iff_bddBelow_shiftedObj f).mp hmin
  have hsq := hf.shiftedObj_isSmoothConvex.norm_grad_sq_le_two_mul_sub_iInf hbdd x₀
  rw [hf.gradient_shiftedObj x₀, ← dualDivReal_minNormPoint_eq hmin x₀] at hsq
  exact hsq

/-- **Convergence rate of `‖q_k - p⋆‖^2`** (GD `q_k` theorem (c), part 1). -/
theorem norm_gdAvgDisp_sub_minNormPoint_sq_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hmin : HasMinNormPoint f) {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hη : ∀ i < k, η i = 1 / L) (x₀ : E) :
    ‖gdAvgDisp f η x₀ k - minNormPoint f‖ ^ 2 ≤
      8 * L * dualDivReal f x₀ (minNormPoint f) / k := by
  set D : ℝ := dualDivReal f x₀ (minNormPoint f)
  have hD_nn : 0 ≤ D := dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀
  have h2LD_nn : 0 ≤ 2 * L * D := mul_nonneg (mul_nonneg zero_le_two hf.nonneg) hD_nn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hq_diff : gdAvgDisp f η x₀ k - minNormPoint f =
      (1 / (k : ℝ)) • ∑ i ∈ Finset.range k, (gradient f (gdSeq f η x₀ i) - minNormPoint f) := by
    rw [gdAvgDisp_const_eq hf.pos hk hη x₀, Finset.sum_sub_distrib, smul_sub,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ k (minNormPoint f),
      smul_smul, one_div_mul_cancel hk_pos.ne', one_smul]
  have hterm : ∀ i ∈ Finset.range k,
      ‖gradient f (gdSeq f η x₀ i) - minNormPoint f‖ ≤
        Real.sqrt (2 * L * D) * (if i = 0 then 1 else 1 / Real.sqrt i) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [↓reduceIte, mul_one, gdSeq_zero]
      exact Real.le_sqrt_of_sq_le (norm_grad_initial_sub_minNormPoint_sq_le hf hmin x₀)
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hsub := norm_grad_gdSeq_sub_minNormPoint_sq_le_const hf hmin hi1
        (fun j hj ↦ hη j (hj.trans hi_lt)) x₀
      have hsq : ‖gradient f (gdSeq f η x₀ i) - minNormPoint f‖ ^ 2 ≤ 2 * L * D / i :=
        hsub.1.trans hsub.2
      have hsqrt := Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_div h2LD_nn] at hsqrt
      simpa only [hi0, ↓reduceIte, mul_one_div] using hsqrt
  have hsum_terms : ∑ i ∈ Finset.range k, (if i = 0 then (1 : ℝ) else 1 / Real.sqrt i) =
      1 + ∑ i ∈ Finset.Ico 1 k, (1 / Real.sqrt i) := by
    have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
    simp [hi0]
  have hnorm_le : ‖gdAvgDisp f η x₀ k - minNormPoint f‖ ≤
      Real.sqrt (2 * L * D) * (2 / Real.sqrt k) := by
    calc ‖gdAvgDisp f η x₀ k - minNormPoint f‖
        = (1 / (k : ℝ)) * ‖∑ i ∈ Finset.range k,
            (gradient f (gdSeq f η x₀ i) - minNormPoint f)‖ := by
          rw [hq_diff, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hk_pos.le)]
      _ ≤ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
            ‖gradient f (gdSeq f η x₀ i) - minNormPoint f‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_nonneg.mpr hk_pos.le)
      _ ≤ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
            (Real.sqrt (2 * L * D) * (if i = 0 then 1 else 1 / Real.sqrt i)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (one_div_nonneg.mpr hk_pos.le)
      _ = (1 / (k : ℝ)) * (Real.sqrt (2 * L * D) *
            (1 + ∑ i ∈ Finset.Ico 1 k, (1 / Real.sqrt i))) := by
          rw [← Finset.mul_sum, hsum_terms]
      _ ≤ (1 / (k : ℝ)) * (Real.sqrt (2 * L * D) * (2 * Real.sqrt k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (one_add_sum_inv_sqrt_le hk) (Real.sqrt_nonneg _))
            (one_div_nonneg.mpr hk_pos.le)
      _ = Real.sqrt (2 * L * D) * (2 / Real.sqrt k) := by
          have hsqk : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
          have hsqrtk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
          field_simp [hk_pos.ne', hsqrtk_pos.ne']
          rw [hsqk]
          ring
  have hsq : ‖gdAvgDisp f η x₀ k - minNormPoint f‖ ^ 2 ≤
      (Real.sqrt (2 * L * D) * (2 / Real.sqrt k)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (gdAvgDisp f η x₀ k - minNormPoint f)]) hnorm_le
  have hrhs : (Real.sqrt (2 * L * D) * (2 / Real.sqrt k)) ^ 2 = 8 * L * D / k := by
    rw [mul_pow, div_pow, Real.sq_sqrt h2LD_nn, Real.sq_sqrt hk_pos.le]
    ring
  rwa [hrhs] at hsq

/-- **Unconditional cleared convergence rate of `‖q_k‖^2 - ‖p⋆‖^2`** (GD `q_k` theorem (c),
part 2), valid for every `x₀` including `D_f(x₀, p⋆) = 0`. -/
theorem norm_gdAvgDisp_sq_sub_minNormPoint_sq_le_cleared {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hmin : HasMinNormPoint f) {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hη : ∀ i < k, η i = 1 / L) (x₀ : E) :
    ‖gdAvgDisp f η x₀ k‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      ((‖gradient f x₀‖ ^ 2 - ‖minNormPoint f‖ ^ 2) +
        2 * L * dualDivReal f x₀ (minNormPoint f) * (1 + Real.log k)) / k := by
  set D : ℝ := dualDivReal f x₀ (minNormPoint f)
  have hD_nn : 0 ≤ D := dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀
  have h2LD_nn : 0 ≤ 2 * L * D := mul_nonneg (mul_nonneg zero_le_two hf.nonneg) hD_nn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hjensen : ‖gdAvgDisp f η x₀ k‖ ^ 2 ≤
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, ‖gradient f (gdSeq f η x₀ i)‖ ^ 2 := by
    rw [gdAvgDisp_const_eq hf.pos hk hη x₀, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hk_pos.le), mul_pow]
    have hnorm_sum : ‖∑ i ∈ Finset.range k, gradient f (gdSeq f η x₀ i)‖ ^ 2 ≤
        (∑ i ∈ Finset.range k, ‖gradient f (gdSeq f η x₀ i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range k)
      (f := fun i ↦ ‖gradient f (gdSeq f η x₀ i)‖)
    rw [Finset.card_range] at hcs
    have h1 : (1 / (k : ℝ)) ^ 2 *
        ((k : ℝ) * ∑ i ∈ Finset.range k, ‖gradient f (gdSeq f η x₀ i)‖ ^ 2) =
        (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, ‖gradient f (gdSeq f η x₀ i)‖ ^ 2 := by
      field_simp [hk_pos.ne']
    nlinarith [sq_nonneg (1 / (k : ℝ))]
  have hsub_avg : ‖gdAvgDisp f η x₀ k‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
        (‖gradient f (gdSeq f η x₀ i)‖ ^ 2 - ‖minNormPoint f‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc, one_div_mul_cancel hk_pos.ne', one_mul]
    linarith
  have hsum_split : ∑ i ∈ Finset.range k,
      (‖gradient f (gdSeq f η x₀ i)‖ ^ 2 - ‖minNormPoint f‖ ^ 2) ≤
      (‖gradient f x₀‖ ^ 2 - ‖minNormPoint f‖ ^ 2) +
        2 * L * D * (1 + ∑ i ∈ Finset.Ico 2 k, (1 / (i : ℝ))) := by
    have htail : ∀ i ∈ Finset.range k, 1 ≤ i →
        ‖gradient f (gdSeq f η x₀ i)‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤ 2 * L * D / i := by
      intro i hi hi1
      exact (norm_grad_gdSeq_sub_minNormPoint_sq_le_const hf hmin hi1
        (fun j hj ↦ hη j (hj.trans (Finset.mem_range.mp hi))) x₀).2
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Finset.range_one, Finset.sum_singleton, gdSeq_zero]
      have hIco : Finset.Ico 2 1 = ∅ := by simp
      rw [hIco, Finset.sum_empty, add_zero, mul_one]
      linarith [h2LD_nn]
    · have h0_split : Finset.range k = insert 0 (insert 1 (Finset.Ico 2 k)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [h0_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp), gdSeq_zero]
      have h1_bound : ‖gradient f (gdSeq f η x₀ 1)‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤ 2 * L * D := by
        simpa only [Nat.cast_one, div_one] using
          htail 1 (Finset.mem_range.mpr hk2) le_rfl
      have h2_bound : ∑ i ∈ Finset.Ico 2 k,
          (‖gradient f (gdSeq f η x₀ i)‖ ^ 2 - ‖minNormPoint f‖ ^ 2) ≤
          2 * L * D * ∑ i ∈ Finset.Ico 2 k, (1 / (i : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_mem : i ∈ Finset.range k := Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
        have hi1 : 1 ≤ i := le_trans (by norm_num) (Finset.mem_Ico.mp hi).1
        simpa only [mul_one_div] using htail i hi_mem hi1
      linarith
  have hlog_bound : (‖gradient f x₀‖ ^ 2 - ‖minNormPoint f‖ ^ 2) +
      2 * L * D * (1 + ∑ i ∈ Finset.Ico 2 k, (1 / (i : ℝ))) ≤
      (‖gradient f x₀‖ ^ 2 - ‖minNormPoint f‖ ^ 2) + 2 * L * D * (1 + Real.log k) := by
    have hs := sum_inv_Ico_two_le_log hk
    nlinarith
  have hfinal := hsub_avg.trans (mul_le_mul_of_nonneg_left (hsum_split.trans hlog_bound)
    (one_div_nonneg.mpr hk_pos.le))
  simpa only [one_div_mul_eq_div] using hfinal

/-- **Exact `C₀` convergence rate of `‖q_k‖^2 - ‖p⋆‖^2`** (GD `q_k` theorem (c), part 2)
when `0 < D_f(x₀, p⋆)`. -/
theorem norm_gdAvgDisp_sq_sub_minNormPoint_sq_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hmin : HasMinNormPoint f) {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hη : ∀ i < k, η i = 1 / L) (x₀ : E) (hD : 0 < dualDivReal f x₀ (minNormPoint f)) :
    ‖gdAvgDisp f η x₀ k‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      2 * L * dualDivReal f x₀ (minNormPoint f) *
        (1 + (‖gradient f x₀‖ ^ 2 - ‖minNormPoint f‖ ^ 2) /
          (2 * L * dualDivReal f x₀ (minNormPoint f)) + Real.log k) / k := by
  have hcl := norm_gdAvgDisp_sq_sub_minNormPoint_sq_le_cleared hf hmin hk hη x₀
  have h2LD : 2 * L * dualDivReal f x₀ (minNormPoint f) ≠ 0 :=
    (mul_pos (mul_pos two_pos hf.pos) hD).ne'
  have heq : 2 * L * dualDivReal f x₀ (minNormPoint f) *
        (1 + (‖gradient f x₀‖ ^ 2 - ‖minNormPoint f‖ ^ 2) /
          (2 * L * dualDivReal f x₀ (minNormPoint f)) + Real.log k) / k =
      ((‖gradient f x₀‖ ^ 2 - ‖minNormPoint f‖ ^ 2) +
        2 * L * dualDivReal f x₀ (minNormPoint f) * (1 + Real.log k)) / k := by
    field_simp [h2LD, hf.pos.ne']
    ring
  rwa [heq]

end GDAvgDisplacement

/-! ### Bounded Dual and Unboundedness Detection (`prop:boundeddual`, `cor:gd-detection`) -/

section BoundedDualDetection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Closedness of `dom f⋆`** under `HasDualUpperBound f M`. -/
theorem isClosed_dualDomain_of_hasDualUpperBound {f : E → ℝ} {M : ℝ}
    (hM : HasDualUpperBound f M) : IsClosed (dualDomain f) := by
  rw [← closure_subset_iff_isClosed]
  intro p hp
  rw [mem_dualDomain_iff]
  exact ne_top_of_le_ne_top (EReal.coe_ne_top M)
    (fenchelConjugate_coe_le_of_mem_closure_dualDomain hM hp)

variable [CompleteSpace E]

/-- **Bounded dual domain attainment and divergence bound**:
if `f⋆ ≤ M`, then `p⋆ ∈ dom f⋆` (`HasMinNormPoint f`) and
`D_f(x₀, p⋆) ≤ M + f(x₀) + ‖x₀‖ * ‖∇f(x₀)‖` for all `x₀`. -/
theorem IsSmoothConvex.hasMinNormPoint_of_hasDualUpperBound {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) {M : ℝ} (hM : HasDualUpperBound f M) :
    HasMinNormPoint f ∧
      ∀ x₀ : E, dualDivReal f x₀ (minNormPoint f) ≤ M + f x₀ + ‖x₀‖ * ‖gradient f x₀‖ := by
  have hmin : HasMinNormPoint f := by
    rw [hasMinNormPoint_iff]
    exact (isClosed_dualDomain_of_hasDualUpperBound hM).closure_subset_iff.mpr Subset.rfl
      hf.minNormPoint_mem_closure
  refine ⟨hmin, fun x₀ ↦ ?_⟩
  have hM_le : (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))
      (minNormPoint f)).toReal ≤ M :=
    hasDualUpperBound_iff.mp hM (minNormPoint f) (hasMinNormPoint_iff.mp hmin)
  have hcs : -⟪minNormPoint f, x₀⟫_ℝ ≤ ‖minNormPoint f‖ * ‖x₀‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hnorm_le : ‖minNormPoint f‖ ≤ ‖gradient f x₀‖ :=
    hf.norm_minNormPoint_le_of_mem (gradient_mem_dualDomain hf x₀)
  have hmul : ‖minNormPoint f‖ * ‖x₀‖ ≤ ‖x₀‖ * ‖gradient f x₀‖ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg x₀)
  rw [dualDivReal_def]
  linarith

/-- **Explicit unboundedness-detection bound (`\label{cor:gd-detection}` (a))**:
with `x₀ = 0` and `η_i = 1 / L`, for all `k ≥ 1`,
`‖∇f(x_k) - p⋆‖^2 ≤ ‖∇f(x_k)‖^2 - ‖p⋆‖^2 ≤ 2 L (M + f(0)) / k`. -/
theorem gd_detection_bound {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hη : ∀ i < k, η i = 1 / L) :
    ‖gradient f (gdSeq f η 0 k) - minNormPoint f‖ ^ 2 ≤
        ‖gradient f (gdSeq f η 0 k)‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ∧
      ‖gradient f (gdSeq f η 0 k)‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
        2 * L * (M + f 0) / k := by
  obtain ⟨hmin, hbound⟩ := hf.hasMinNormPoint_of_hasDualUpperBound hM
  have h0 := hbound 0
  rw [norm_zero, zero_mul, add_zero] at h0
  have ⟨h1, h2⟩ := norm_grad_gdSeq_sub_minNormPoint_sq_le_const hf hmin hk hη 0
  have hcoeff : 0 ≤ 2 * L / (k : ℝ) :=
    div_nonneg (mul_nonneg zero_le_two hf.nonneg) (Nat.cast_nonneg k)
  have h3 : 2 * L * dualDivReal f 0 (minNormPoint f) / k ≤ 2 * L * (M + f 0) / k := by
    have := mul_le_mul_of_nonneg_left h0 hcoeff
    rwa [div_mul_eq_mul_div, div_mul_eq_mul_div] at this
  exact ⟨h1, h2.trans h3⟩

/-- **Unboundedness witness criterion (`\label{cor:gd-detection}` (b))**:
if `‖∇f(x_k)‖^2 > 2 L (M + f(0)) / k` for some `k ≥ 1`, then `f` is lower-unbounded. -/
theorem not_bddBelow_of_gd_detection {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {η : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hη : ∀ i < k, η i = 1 / L)
    (hdet : 2 * L * (M + f 0) / k < ‖gradient f (gdSeq f η 0 k)‖ ^ 2) :
    ¬ BddBelow (Set.range f) := by
  have hbd := (gd_detection_bound hf hM hk hη).2
  have hp_pos : 0 < ‖minNormPoint f‖ ^ 2 := by linarith
  have hp_ne : minNormPoint f ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, sq, mul_zero] at hp_pos
    exact lt_irrefl 0 hp_pos
  exact hf.not_bddBelow_of_minNormPoint_ne_zero hp_ne

/-- **Iteration complexity for unboundedness detection (`\label{cor:gd-detection}` (c))**:
if `0 < ‖p⋆‖` and `k > 2 L (M + f(0)) / ‖p⋆‖^2`, then `1 ≤ k` and the detection threshold in (b)
is satisfied. -/
theorem gd_detection_complexity {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) (hp : 0 < ‖minNormPoint f‖) {k : ℕ}
    (hk : 2 * L * (M + f 0) / ‖minNormPoint f‖ ^ 2 < k) {η : ℕ → ℝ} :
    1 ≤ k ∧ 2 * L * (M + f 0) / k < ‖gradient f (gdSeq f η 0 k)‖ ^ 2 := by
  obtain ⟨hmin, hbound⟩ := hf.hasMinNormPoint_of_hasDualUpperBound hM
  have h0 := hbound 0
  rw [norm_zero, zero_mul, add_zero] at h0
  have hD_nn : 0 ≤ dualDivReal f 0 (minNormPoint f) :=
    dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) 0
  have hMf0_nn : 0 ≤ M + f 0 := hD_nn.trans h0
  have hp2_pos : 0 < ‖minNormPoint f‖ ^ 2 := sq_pos_of_pos hp
  have hk_pos : (0 : ℝ) < k :=
    lt_of_le_of_lt
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hf.nonneg) hMf0_nn) hp2_pos.le) hk
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos)
  have hmul : 2 * L * (M + f 0) < (k : ℝ) * ‖minNormPoint f‖ ^ 2 :=
    (div_lt_iff₀ hp2_pos).mp hk
  have hdiv : 2 * L * (M + f 0) / k < ‖minNormPoint f‖ ^ 2 :=
    (div_lt_iff₀ hk_pos).mpr (by linarith)
  have hnorm_le : ‖minNormPoint f‖ ≤ ‖gradient f (gdSeq f η 0 k)‖ :=
    hf.norm_minNormPoint_le_of_mem (gradient_mem_dualDomain hf _)
  have hnorm_sq : ‖minNormPoint f‖ ^ 2 ≤ ‖gradient f (gdSeq f η 0 k)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_le
  exact ⟨hk1, hdiv.trans_le hnorm_sq⟩

end BoundedDualDetection

end Papers.arxiv_2602_08618

end
