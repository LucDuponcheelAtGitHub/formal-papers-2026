module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.Convex.Hessian

/-!
# Bregman Divergences, Bregman Quantization Error, and Euclidean Comparison

Foundational definitions and analytic comparisons for optimal $L^r$ vector quantization on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with respect to a Bregman divergence, formalizing
Sections 2.2 and 3 (up to the Euclidean comparison and continuous extension properties) of
Boutoille and Pagès (*Zador Theorem for optimal quantization with respect to Bregman
divergences*, `arXiv:2604.02354`):

1. Bregman divergence `bregmanDiv`, affine invariance, quadratic special case `‖·‖ ^ 2`,
   nonnegativity for convex functions and strict positivity for strictly convex functions,
   the Fréchet Hessian operator `hessianOp` with symmetry and positivity, second-order Taylor
   integral formulas, and concrete smooth strictly convex counterexamples to symmetry and the
   triangle inequality (both for `bregmanDiv` and `Real.sqrt ∘ bregmanDiv`).
2. Bregman quantization distortion and error (`bregmanSqrtDist`, `bregmanQuantDistortion`,
   `bregmanQuantError`, `bregmanOptQuantDistortion`, `bregmanOptQuantError`), bridges to the
   `(r / 2)`-th power Lebesgue and Bochner integrals, and recovery of Euclidean quantization when
   `F x = ‖x‖ ^ 2`.
3. Finiteness and `P`-integrability of `|bregmanDiv F ξ x| ^ (r / 2)` under finite `(r / 2)`-th
   moment of `max |F ξ| ‖ξ‖`.
4. Quadratic upper bounds and continuous closure extensions under Lipschitz gradients, and
   quadratic lower bounds and strong convexity under coercivity of the gradient difference.

## Main declarations

- `Papers.arxiv_2604_02354.bregmanDiv`, `Papers.arxiv_2604_02354.hessianOp`
- `Papers.arxiv_2604_02354.bregmanDiv_add_affine`,
  `Papers.arxiv_2604_02354.bregmanDiv_nonneg_of_convexOn`,
  `Papers.arxiv_2604_02354.bregmanDiv_pos_of_strictConvexOn`
- `Papers.arxiv_2604_02354.bregmanDiv_eq_integral_one_sub`,
  `Papers.arxiv_2604_02354.bregmanDiv_eq_integral_mul`
- `Papers.arxiv_2604_02354.exists_bregmanDiv_not_symmetric`,
  `Papers.arxiv_2604_02354.exists_bregmanDiv_not_triangle`
- `Papers.arxiv_2604_02354.bregmanSqrtDist`,
  `Papers.arxiv_2604_02354.bregmanQuantDistortion`,
  `Papers.arxiv_2604_02354.bregmanQuantError`,
  `Papers.arxiv_2604_02354.bregmanOptQuantDistortion`,
  `Papers.arxiv_2604_02354.bregmanOptQuantError`
- `Papers.arxiv_2604_02354.lintegral_bregmanDiv_rpow_lt_top`,
  `Papers.arxiv_2604_02354.integrable_bregmanDiv_rpow`
- `Papers.arxiv_2604_02354.bregmanDiv_le_half_lipschitz_norm_sq`,
  `Papers.arxiv_2604_02354.exists_continuousOn_closure_extension`,
  `Papers.arxiv_2604_02354.bregmanOptQuantError_le_sqrt_lipschitz_mul_edist`
- `Papers.arxiv_2604_02354.half_coercive_norm_sq_le_bregmanDiv`,
  `Papers.arxiv_2604_02354.strongConvexOn_of_inner_gradient_sub_ge`,
  `Papers.arxiv_2604_02354.sqrt_half_coercive_mul_edist_le_bregmanOptQuantError`

## Source correspondence

- `bregmanDiv`, `bregmanDiv_add_affine`, `bregmanDiv_nonneg_of_convexOn`,
  `bregmanDiv_pos_of_strictConvexOn`, `bregmanDiv_eq_integral_one_sub`,
  `bregmanDiv_eq_integral_mul`, `exists_bregmanDiv_not_symmetric`,
  `exists_bregmanDiv_not_triangle`: Section 2.2.
- `bregmanSqrtDist`, `bregmanQuantDistortion`, `bregmanQuantError`,
  `bregmanOptQuantDistortion`, `bregmanOptQuantError`, Euclidean recovery, and integrability:
  Section 3 (Bregman quantization error and integrability proposition).
- `bregmanDiv_le_half_lipschitz_norm_sq`, `exists_continuousOn_closure_extension`,
  `bregmanOptQuantError_le_sqrt_lipschitz_mul_edist`, `half_coercive_norm_sq_le_bregmanDiv`,
  `strongConvexOn_of_inner_gradient_sub_ge`, and lower quantization error comparison: Section 3
  (Euclidean comparison properties).

## Formalization notes

None for the material in this module. Note that in the source preprint's Section 2.2 discussion of
triangle-inequality failure, the left-hand side of the displayed counterexample inequality has a
typographical `x` in place of `y`; the intended inequality `φ_F(ξ, y) ≤ φ_F(ξ, x) + φ_F(x, y)` is
formalized and disproved here.
-/

public section

open Filter InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Bregman Divergence and Hessian Operator -/

section BregmanDivergence

variable {d : ℕ}

/-- The Bregman divergence `F ξ - F x - ⟪∇ F x, ξ - x⟫` induced by a function
`F : EuclideanSpace ℝ (Fin d) → ℝ`. -/
@[expose]
def bregmanDiv (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F ξ - F x - ⟪gradient F x, ξ - x⟫_ℝ

/-- Definitional expansion of `bregmanDiv`. -/
theorem bregmanDiv_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ x : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv F ξ x = F ξ - F x - ⟪gradient F x, ξ - x⟫_ℝ := rfl

/-- The Bregman divergence vanishes on the diagonal. -/
@[simp, grind =]
theorem bregmanDiv_self (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : bregmanDiv F x x = 0 := by
  simp [bregmanDiv]

/-- Adding an affine function `y ↦ ⟪v, y⟫ + c` leaves `bregmanDiv` invariant at any point
where `F` is differentiable. -/
theorem bregmanDiv_add_affine_of_differentiableAt (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : DifferentiableAt ℝ F x) (ξ : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv (fun y ↦ F y + ⟪v, y⟫_ℝ + c) ξ x = bregmanDiv F ξ x := by
  have haff : HasGradientAt (fun y ↦ ⟪v, y⟫_ℝ + c) v x := by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v) x :=
      (innerSL ℝ v).hasFDerivAt
    exact hasGradientAt_iff_hasFDerivAt.mpr (hlin.add_const c)
  have hgrad : gradient (fun y ↦ F y + ⟪v, y⟫_ℝ + c) x = gradient F x + v := by
    have heq : (fun y ↦ F y + ⟪v, y⟫_ℝ + c) = F + fun y ↦ ⟪v, y⟫_ℝ + c := by
      funext y
      simp [Pi.add_apply, add_assoc]
    rw [heq, TauCeti.gradient_add hx haff.differentiableAt, haff.gradient]
  rw [bregmanDiv, bregmanDiv, hgrad, inner_add_left, inner_sub_right, inner_sub_right]
  ring

/-- Adding an affine function `y ↦ ⟪v, y⟫ + c` leaves `bregmanDiv` invariant on an open set `U`
where `F` is differentiable. -/
theorem bregmanDiv_add_affine {U : Set (EuclideanSpace ℝ (Fin d))}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (hU : IsOpen U) (hF : DifferentiableOn ℝ F U) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) (ξ : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv (fun y ↦ F y + ⟪v, y⟫_ℝ + c) ξ x = bregmanDiv F ξ x :=
  bregmanDiv_add_affine_of_differentiableAt F v c (hF.differentiableAt (hU.mem_nhds hx)) ξ

/-- The Bregman divergence of the squared Euclidean norm `y ↦ ‖y‖ ^ 2` is the squared Euclidean
distance `‖ξ - x‖ ^ 2`. -/
theorem bregmanDiv_norm_sq (ξ x : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv (fun y ↦ ‖y‖ ^ 2) ξ x = ‖ξ - x‖ ^ 2 := by
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    simpa using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x
  rw [bregmanDiv, hgrad, norm_sub_sq_real, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x ξ]
  ring

/-- The Bregman divergence of a convex function differentiable on an open convex set `U` is
nonnegative on `U × U`. -/
theorem bregmanDiv_nonneg_of_convexOn {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {ξ x : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hx : x ∈ U) :
    0 ≤ bregmanDiv F ξ x := by
  have hsc : StrongConvexOn U 0 F := strongConvexOn_zero.mpr hFconv
  have hgrad : HasFDerivWithinAt F
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient F x)) U x :=
    (hFd.hasGradientAt (hU.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  have hle := hsc.add_add_le_of_hasFDerivWithinAt hx hξ hgrad
  simp only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at hle
  rw [bregmanDiv]
  linarith

/-- If a function has nonnegative Bregman divergence everywhere on a convex set `U`, then it is
convex on `U`. -/
theorem convexOn_of_bregmanDiv_nonneg {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hUconv : Convex ℝ U)
    (hnn : ∀ ξ ∈ U, ∀ x ∈ U, 0 ≤ bregmanDiv F ξ x) : ConvexOn ℝ U F := by
  refine ⟨hUconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : EuclideanSpace ℝ (Fin d) := a • x + b • y
  have hz : z ∈ U := hUconv hx hy ha hb hab
  have hx' := hnn x hx z hz
  have hy' := hnn y hy z hz
  rw [bregmanDiv] at hx' hy'
  have hcomb : a * ⟪gradient F z, x - z⟫_ℝ + b * ⟪gradient F z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hzero : a • (x - z) + b • (y - z) = 0 := by
      calc a • (x - z) + b • (y - z)
        _ = (a • x + b • y) - (a + b) • z := by module
        _ = z - z := by rw [hab, one_smul]
        _ = 0 := sub_self z
    rw [hzero, inner_zero_right]
  have hsum : 0 ≤ a * (F x - F z - ⟪gradient F z, x - z⟫_ℝ) +
      b * (F y - F z - ⟪gradient F z, y - z⟫_ℝ) :=
    add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
  have hlin : a * (F x - F z - ⟪gradient F z, x - z⟫_ℝ) +
      b * (F y - F z - ⟪gradient F z, y - z⟫_ℝ) =
      (a * F x + b * F y) - (a + b) * F z -
        (a * ⟪gradient F z, x - z⟫_ℝ + b * ⟪gradient F z, y - z⟫_ℝ) := by
    ring
  rw [hlin, hab, one_mul, hcomb, sub_zero] at hsum
  simp only [smul_eq_mul]
  linarith

/-- The Bregman divergence of a strictly convex function differentiable on an open convex set `U`
is strictly positive off the diagonal in `U × U`. -/
theorem bregmanDiv_pos_of_strictConvexOn {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : StrictConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {ξ x : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hx : x ∈ U)
    (hne : ξ ≠ x) : 0 < bregmanDiv F ξ x := by
  set z : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • x
  have hz : z ∈ U := hFconv.1 hξ hx (by norm_num) (by norm_num) (by norm_num)
  have hnn : 0 ≤ bregmanDiv F z x :=
    bregmanDiv_nonneg_of_convexOn hFconv.convexOn hU hFd hz hx
  have hlt : F z < (1 / 2 : ℝ) * F ξ + (1 / 2 : ℝ) * F x := by
    have hraw := hFconv.2 hξ hx hne (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simpa [z, smul_eq_mul, one_div] using hraw
  have hzx : z - x = (1 / 2 : ℝ) • (ξ - x) := by
    simp only [z]
    module
  rw [bregmanDiv, hzx, real_inner_smul_right] at hnn
  rw [bregmanDiv]
  linarith

/-- For a strictly convex function differentiable on an open convex set `U`, `bregmanDiv F ξ x = 0`
if and only if `ξ = x` on `U × U`. -/
theorem bregmanDiv_eq_zero_iff {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : StrictConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {ξ x : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hx : x ∈ U) :
    bregmanDiv F ξ x = 0 ↔ ξ = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bregmanDiv_self F x⟩
  by_contra hne
  exact (bregmanDiv_pos_of_strictConvexOn hFconv hU hFd hξ hx hne).ne' h

/-- The Fréchet Hessian operator `fderiv ℝ (gradient F) x` of `F : EuclideanSpace ℝ (Fin d) → ℝ`
at `x`. -/
@[expose]
def hessianOp (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (gradient F) x

/-- Definitional expansion of `hessianOp`. -/
theorem hessianOp_def (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianOp F x = fderiv ℝ (gradient F) x := rfl

/-- For a `C²` function on an open set `U`, `gradient F` is differentiable at every `x ∈ U`. -/
theorem differentiableAt_gradient_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    DifferentiableAt ℝ (gradient F) x :=
  ((hF.contDiffAt (hU.mem_nhds hx)).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero

/-- The Fréchet Hessian operator `hessianOp F x` is symmetric at any point `x` of an open set `U`
where `F` is differentiable and `gradient F` is differentiable at `x`. -/
theorem isSymmetric_hessianOp {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hg : DifferentiableAt ℝ (gradient F) x) :
    (hessianOp F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := by
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hU.eventually_mem hx).mono fun y hy ↦ hFd.differentiableAt (hU.mem_nhds hy)
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff hg.hasFDerivAt

/-- The Fréchet Hessian operator `hessianOp F x` of a convex function differentiable on an open set
`U` is positive semidefinite (`LinearMap.IsPositive`) at every `x ∈ U` where `gradient F` is
differentiable. -/
theorem isPositive_hessianOp_of_convexOn {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hg : DifferentiableAt ℝ (gradient F) x) :
    (hessianOp F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsPositive := by
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hU.eventually_mem hx).mono fun y hy ↦ hFd.differentiableAt (hU.mem_nhds hy)
  exact hFconv.isPositive_of_hasFDerivAt_gradient (hU.mem_nhds hx) hdiff hg.hasFDerivAt

/-- The Hessian operator of `y ↦ ‖y‖ ^ 2` at any point is `2 • id`. -/
theorem hessianOp_norm_sq (x : EuclideanSpace ℝ (Fin d)) :
    hessianOp (fun y ↦ ‖y‖ ^ 2) x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) =
      ⇑((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    funext y
    simpa using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) y
  rw [hessianOp, hgrad, ContinuousLinearMap.fderiv]

/-- Second-order Taylor integral representation of `bregmanDiv` for `C²` functions on an open
convex set `U`, with weight `(1 - u)` along `[x, ξ]`. -/
theorem bregmanDiv_eq_integral_one_sub {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) {ξ x : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hx : x ∈ U) :
    bregmanDiv F ξ x =
      ∫ u in (0 : ℝ)..1,
        (1 - u) * ⟪hessianOp F (x + u • (ξ - x)) (ξ - x), ξ - x⟫_ℝ := by
  set v : EuclideanSpace ℝ (Fin d) := ξ - x
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ x + u • v
  let g : ℝ → ℝ := fun u ↦ F (γ u) + (1 - u) * ⟪gradient F (γ u), v⟫_ℝ
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ U := by
    intro u hu
    have hlin : γ u = (1 - u) • x + u • ξ := by
      simp only [γ, v]
      module
    rw [hlin]
    exact hUconv hx hξ (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hγ_cont : Continuous γ := by fun_prop
  have hFat : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (γ u) := fun u hu ↦
    hF.contDiffAt (hU.mem_nhds (hγ_mem u hu))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g ((1 - u) * ⟪hessianOp F (γ u) v, v⟫_ℝ) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hF2 : ContDiffAt ℝ 2 F (γ u) := hFat u hu
    have hγ' : HasDerivAt γ v u := by
      convert ((hasDerivAt_id u).smul_const v).const_add x <;> simp
    have hF' : HasDerivAt (fun s ↦ F (γ s)) ⟪gradient F (γ u), v⟫_ℝ u := by
      have hf1 : DifferentiableAt ℝ F (γ u) := hF2.differentiableAt two_ne_zero
      convert hf1.hasGradientAt.hasFDerivAt.comp_hasDerivAt u hγ' <;> rfl
    have hg1 : DifferentiableAt ℝ (gradient F) (γ u) :=
      (hF2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hgrad' : HasDerivAt (fun s ↦ ⟪gradient F (γ s), v⟫_ℝ) ⟪hessianOp F (γ u) v, v⟫_ℝ u := by
      have hlin := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt u
        (hg1.hasFDerivAt.comp_hasDerivAt u hγ')
      convert hlin using 1
      · ext s
        simp [Function.comp_def, real_inner_comm]
      · simp [hessianOp, real_inner_comm]
    have h1u : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
      convert (hasDerivAt_id u).const_sub (1 : ℝ); rfl
    have hprod := h1u.mul hgrad'
    have hsum := hF'.add hprod
    convert hsum using 1
    ring
  have hcont_int : ContinuousOn (fun u ↦ (1 - u) * ⟪hessianOp F (γ u) v, v⟫_ℝ)
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (continuousOn_const.sub continuousOn_id).mul ?_
    have hcont_H : ContinuousOn (fun u ↦ hessianOp F (γ u)) (Set.Icc (0 : ℝ) 1) := by
      intro u hu
      exact ((hFat u hu).continuousAt_fderiv_gradient le_rfl).continuousWithinAt.comp
        hγ_cont.continuousWithinAt (fun _ _ ↦ Set.mem_univ _)
    have hcont_apply : ContinuousOn (fun u ↦ hessianOp F (γ u) v) (Set.Icc (0 : ℝ) 1) :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).continuous.comp_continuousOn
        hcont_H
    exact hcont_apply.inner continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_int.intervalIntegrable
  have hg1 : g 1 = F ξ := by
    simp [g, γ, v]
  have hg0 : g 0 = F x + ⟪gradient F x, ξ - x⟫_ℝ := by
    simp [g, γ, v]
  rw [hftc, hg1, hg0, bregmanDiv]
  ring

/-- Second-order Taylor integral representation of `bregmanDiv` for `C²` functions on an open
convex set `U`, with weight `v` along `[ξ, x]`. -/
theorem bregmanDiv_eq_integral_mul {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) {ξ x : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hx : x ∈ U) :
    bregmanDiv F ξ x =
      ∫ v in (0 : ℝ)..1,
        v * ⟪hessianOp F (ξ + v • (x - ξ)) (x - ξ), x - ξ⟫_ℝ := by
  rw [bregmanDiv_eq_integral_one_sub hU hUconv hF hξ hx]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u ↦ (1 - u) * ⟪hessianOp F (x + u • (ξ - x)) (ξ - x), ξ - x⟫_ℝ) (1 : ℝ)
      (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hpt : x + (1 - v) • (ξ - x) = ξ + v • (x - ξ) := by module
  have hneg : x - ξ = -(ξ - x) := by module
  rw [hpt, hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg, sub_sub_cancel]

/-- Helper single-variable quartic-quadratic potential `x ↦ (x 0) ^ 4 + (x 0) ^ 2` on `ℝ^1`. -/
private def quarticQuad1D (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (y 0) ^ 4 + (y 0) ^ 2

private lemma contDiff_quarticQuad1D : ContDiff ℝ ⊤ quarticQuad1D := by
  have h0 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact (h0.pow 4).add (h0.pow 2)

private lemma strictConvexOn_quarticQuad1D : StrictConvexOn ℝ Set.univ quarticQuad1D := by
  have h4 : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 4) := by
    have hpow : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) :=
      Even.convexOn_pow (by decide)
    simpa [Function.comp_def] using hpow.comp_linearMap (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1))
  have h2_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) = fun y ↦ ‖y‖ ^ 2 := by
    ext y
    simp [EuclideanSpace.real_norm_sq_eq]
  have h2 : StrictConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) := by
    rw [h2_eq]
    have hstrong : StrongConvexOn Set.univ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) := by
      rw [strongConvexOn_iff_convex]
      have hzero : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 - 2 / (2 : ℝ) * ‖y‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        ext y
        ring
      rw [hzero]
      exact convexOn_const 0 convex_univ
    exact hstrong.strictConvexOn (by norm_num)
  have hsum :
      StrictConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2 + (y 0) ^ 4) :=
    h2.add_convexOn h4
  convert hsum using 1
  funext y
  simp [quarticQuad1D, add_comm]

private lemma bregmanDiv_quarticQuad1D (ξ x : EuclideanSpace ℝ (Fin 1)) :
    bregmanDiv quarticQuad1D ξ x =
      (ξ 0) ^ 4 + (ξ 0) ^ 2 - ((x 0) ^ 4 + (x 0) ^ 2) -
        (4 * (x 0) ^ 3 + 2 * (x 0)) * (ξ 0 - x 0) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_inner : ∀ v : EuclideanSpace ℝ (Fin 1), ⟪e0, v⟫_ℝ = v 0 := fun v ↦ by
    simpa [e0] using EuclideanSpace.inner_single_left (0 : Fin 1) (1 : ℝ) v
  have hproj_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = fun y ↦ ⟪e0, y⟫_ℝ :=
    funext fun y ↦ (he0_inner y).symm
  have hproj : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) e0 x := by
    rw [hproj_eq]
    exact hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ e0).hasFDerivAt
  have hpow4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * (x 0) ^ 3) (x 0) := by
    simpa using (hasDerivAt_pow 4 (x 0))
  have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (x 0)) (x 0) := by
    simpa using (hasDerivAt_pow 2 (x 0))
  have hsum : HasDerivAt (fun t : ℝ ↦ t ^ 4 + t ^ 2) (4 * (x 0) ^ 3 + 2 * (x 0)) (x 0) :=
    hpow4.add hpow2
  have hcomp : HasGradientAt quarticQuad1D ((4 * (x 0) ^ 3 + 2 * (x 0)) • e0) x :=
    HasDerivAt.comp_hasGradientAt (f := fun t : ℝ ↦ t ^ 4 + t ^ 2)
      (g := fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) hsum hproj
  rw [bregmanDiv, hcomp.gradient, real_inner_smul_left, he0_inner, quarticQuad1D, quarticQuad1D]
  rfl

/-- There exists a smooth (`C^∞`) strictly convex function on `ℝ^1` whose Bregman divergence is
not symmetric. -/
theorem exists_bregmanDiv_not_symmetric :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (ξ x : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ F ∧ StrictConvexOn ℝ Set.univ F ∧
      bregmanDiv F ξ x ≠ bregmanDiv F x ξ := by
  let ξ : EuclideanSpace ℝ (Fin 1) := 0
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨quarticQuad1D, ξ, x, contDiff_quarticQuad1D, strictConvexOn_quarticQuad1D, ?_⟩
  rw [bregmanDiv_quarticQuad1D, bregmanDiv_quarticQuad1D]
  have hξ0 : ξ 0 = 0 := rfl
  have hx0 : x 0 = 1 := by simp [x]
  rw [hξ0, hx0]
  norm_num

/-- There exists a smooth (`C^∞`) strictly convex function on `ℝ^1` whose Bregman divergence
violates the triangle inequality, both directly and after taking `Real.sqrt`. -/
theorem exists_bregmanDiv_not_triangle :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (ξ x y : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ F ∧ StrictConvexOn ℝ Set.univ F ∧
      ¬ (bregmanDiv F ξ y ≤ bregmanDiv F ξ x + bregmanDiv F x y) ∧
      ¬ (Real.sqrt (bregmanDiv F ξ y) ≤
        Real.sqrt (bregmanDiv F ξ x) + Real.sqrt (bregmanDiv F x y)) := by
  let ξ : EuclideanSpace ℝ (Fin 1) := 0
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 : ℝ)
  refine ⟨quarticQuad1D, ξ, x, y, contDiff_quarticQuad1D, strictConvexOn_quarticQuad1D, ?_⟩
  have hξ0 : ξ 0 = 0 := rfl
  have hx0 : x 0 = 1 := by simp [x]
  have hy0 : y 0 = 3 := by simp [y]
  have hξx : bregmanDiv quarticQuad1D ξ x = 4 := by
    rw [bregmanDiv_quarticQuad1D, hξ0, hx0]
    norm_num
  have hxy : bregmanDiv quarticQuad1D x y = 140 := by
    rw [bregmanDiv_quarticQuad1D, hx0, hy0]
    norm_num
  have hξy : bregmanDiv quarticQuad1D ξ y = 252 := by
    rw [bregmanDiv_quarticQuad1D, hξ0, hy0]
    norm_num
  rw [hξx, hxy, hξy]
  refine ⟨by norm_num, ?_⟩
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs140 : Real.sqrt 140 < 12 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs252 : (15 : ℝ) < Real.sqrt 252 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end BregmanDivergence

/-! ### 2. Bregman Quantization Distortion and Error -/

section BregmanQuantization

variable {d : ℕ}

/-- Extended `ℝ≥0∞`-valued square-root Bregman dissimilarity `ENNReal.ofReal √(bregmanDiv F ξ a)`
matching `L^r` quantization error scaling. -/
@[expose]
def bregmanSqrtDist (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ a : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (bregmanDiv F ξ a))

/-- Definitional expansion of `bregmanSqrtDist`. -/
theorem bregmanSqrtDist_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ a : EuclideanSpace ℝ (Fin d)) :
    bregmanSqrtDist F ξ a = ENNReal.ofReal (Real.sqrt (bregmanDiv F ξ a)) := rfl

/-- `bregmanSqrtDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem bregmanSqrtDist_self (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : bregmanSqrtDist F x x = 0 := by
  simp [bregmanSqrtDist]

/-- Extended `r`-th power Bregman quantization distortion. -/
@[expose]
def bregmanQuantDistortion (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  quantizationDistortion (bregmanSqrtDist F) P r Γ

/-- Definitional expansion of `bregmanQuantDistortion`. -/
theorem bregmanQuantDistortion_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    bregmanQuantDistortion F P r Γ = quantizationDistortion (bregmanSqrtDist F) P r Γ := rfl

@[simp]
theorem bregmanQuantDistortion_empty (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    bregmanQuantDistortion F P r ∅ = ⊤ :=
  quantizationDistortion_empty (bregmanSqrtDist F) P r

@[simp]
theorem bregmanQuantDistortion_singleton (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    bregmanQuantDistortion F P r {a} = ∫⁻ ξ, (bregmanSqrtDist F ξ a) ^ r ∂P :=
  quantizationDistortion_singleton (bregmanSqrtDist F) P r a

/-- Extended `(r, φ_F)`-mean Bregman quantization error. -/
@[expose]
def bregmanQuantError (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  quantizationError (bregmanSqrtDist F) P r Γ

/-- Definitional expansion of `bregmanQuantError`. -/
theorem bregmanQuantError_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    bregmanQuantError F P r Γ = quantizationError (bregmanSqrtDist F) P r Γ := rfl

theorem bregmanQuantError_rpow (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : r ≠ 0)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    (bregmanQuantError F P r Γ) ^ r = bregmanQuantDistortion F P r Γ :=
  quantizationError_rpow (bregmanSqrtDist F) P hr Γ

/-- Extended optimal `n`-point `(r, φ_F)` quantization distortion over codebooks `Γ ⊆ U`. -/
@[expose]
def bregmanOptQuantDistortion (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  optQuantizationDistortion (bregmanSqrtDist F) P U r n

/-- Definitional expansion of `bregmanOptQuantDistortion`. -/
theorem bregmanOptQuantDistortion_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    bregmanOptQuantDistortion F P U r n =
      optQuantizationDistortion (bregmanSqrtDist F) P U r n := rfl

@[simp]
theorem bregmanOptQuantDistortion_zero_card (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    bregmanOptQuantDistortion F P U r 0 = ⊤ :=
  optQuantizationDistortion_zero_card (bregmanSqrtDist F) P U r

theorem bregmanOptQuantDistortion_le_of_subset (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    {n : ℕ} {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓU : (Γ : Set _) ⊆ U)
    (hΓne : Γ.Nonempty) (hΓcard : Γ.card ≤ n) :
    bregmanOptQuantDistortion F P U r n ≤ bregmanQuantDistortion F P r Γ :=
  optQuantizationDistortion_le_of_subset (bregmanSqrtDist F) P U r hΓU hΓne hΓcard

theorem bregmanOptQuantDistortion_antitone_card (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    {n m : ℕ} (hnm : n ≤ m) :
    bregmanOptQuantDistortion F P U r m ≤ bregmanOptQuantDistortion F P U r n :=
  optQuantizationDistortion_antitone_card (bregmanSqrtDist F) P U r hnm

/-- Extended optimal `n`-point `(r, φ_F)`-mean Bregman quantization error over codebooks `Γ ⊆ U`. -/
@[expose]
def bregmanOptQuantError (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  optQuantizationError (bregmanSqrtDist F) P U r n

/-- Definitional expansion of `bregmanOptQuantError`. -/
theorem bregmanOptQuantError_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    bregmanOptQuantError F P U r n = optQuantizationError (bregmanSqrtDist F) P U r n := rfl

theorem bregmanOptQuantError_rpow (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    (bregmanOptQuantError F P U r n) ^ r = bregmanOptQuantDistortion F P U r n :=
  optQuantizationError_rpow (bregmanSqrtDist F) P U hr n

theorem bregmanOptQuantError_le_of_subset (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) {n : ℕ} {Γ : Finset (EuclideanSpace ℝ (Fin d))}
    (hΓU : (Γ : Set _) ⊆ U) (hΓne : Γ.Nonempty) (hΓcard : Γ.card ≤ n) :
    bregmanOptQuantError F P U r n ≤ bregmanQuantError F P r Γ :=
  optQuantizationError_le_of_subset (bregmanSqrtDist F) P U hr hΓU hΓne hΓcard

theorem bregmanOptQuantError_antitone_card (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 ≤ r) {n m : ℕ} (hnm : n ≤ m) :
    bregmanOptQuantError F P U r m ≤ bregmanOptQuantError F P U r n :=
  optQuantizationError_antitone_card (bregmanSqrtDist F) P U hr hnm

/-- Raising `bregmanSqrtDist F ξ a` to the power `r > 0` yields `ENNReal.ofReal (φ_F(ξ, a)^(r/2))`
whenever `0 ≤ bregmanDiv F ξ a`. -/
theorem bregmanSqrtDist_rpow_eq_ofReal_rpow_div_two (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ a : EuclideanSpace ℝ (Fin d)) (hnn : 0 ≤ bregmanDiv F ξ a) {r : ℝ} (hr : 0 < r) :
    (bregmanSqrtDist F ξ a) ^ r = ENNReal.ofReal (bregmanDiv F ξ a ^ (r / 2)) := by
  rw [bregmanSqrtDist, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hnn, one_div, inv_mul_eq_div]

private lemma finset_inf'_ofReal {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    s.inf' hs (fun a ↦ ENNReal.ofReal (f a)) = ENNReal.ofReal (s.inf' hs f) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.inf'_cons ht, ih, Finset.inf'_cons ht]
    exact (ENNReal.ofReal_min (f a) (t.inf' ht f)).symm

private lemma finset_inf'_sqrt {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    (s.inf' hs fun a ↦ Real.sqrt (f a)) = Real.sqrt (s.inf' hs f) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.inf'_cons ht, ih, Finset.inf'_cons ht]
    exact (Monotone.map_min (f := Real.sqrt) fun _ _ h ↦ Real.sqrt_le_sqrt h).symm

/-- Integral representation of `bregmanQuantDistortion` as `∫⁻ ξ, ENNReal.ofReal ((min_{a ∈ Γ}
bregmanDiv F ξ a) ^ (r / 2)) ∂P` when `P` is supported on `U` and `Γ ⊆ U`. -/
theorem bregmanQuantDistortion_eq_lintegral_rpow_div_two
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFconv : ConvexOn ℝ U F) (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) {Γ : Finset (EuclideanSpace ℝ (Fin d))}
    (hΓU : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ U) (hΓ : Γ.Nonempty) :
    bregmanQuantDistortion F P r Γ =
      ∫⁻ ξ, ENNReal.ofReal ((Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ^ (r / 2)) ∂P := by
  rw [bregmanQuantDistortion, quantizationDistortion_of_nonempty _ _ _ hΓ]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.mpr hP] with ξ hξ
  have hinf_nonneg : 0 ≤ Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a :=
    (Finset.le_inf' hΓ _) fun a ha ↦ bregmanDiv_nonneg_of_convexOn hFconv hU hFd hξ (hΓU ha)
  have hsqrt : (Γ.inf' hΓ fun a ↦ bregmanSqrtDist F ξ a) =
      ENNReal.ofReal (Real.sqrt (Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a)) := by
    simp_rw [bregmanSqrtDist]
    rw [finset_inf'_ofReal, finset_inf'_sqrt]
  rw [hsqrt, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hinf_nonneg, one_div, inv_mul_eq_div]

/-- Bochner integral representation of `bregmanQuantError` under integrability of
`ξ ↦ (min_{a ∈ Γ} bregmanDiv F ξ a) ^ (r / 2)`. -/
theorem bregmanQuantError_eq_ofReal_integral
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFconv : ConvexOn ℝ U F) (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) {Γ : Finset (EuclideanSpace ℝ (Fin d))}
    (hΓU : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ U) (hΓ : Γ.Nonempty)
    (hint : Integrable (fun ξ ↦ (Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ^ (r / 2)) P) :
    bregmanQuantError F P r Γ =
      ENNReal.ofReal ((∫ ξ, (Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ^ (r / 2) ∂P) ^ (1 / r)) := by
  have hae : ∀ᵐ ξ ∂P, 0 ≤ (Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ^ (r / 2) := by
    filter_upwards [ae_iff.mpr hP] with ξ hξ
    refine Real.rpow_nonneg ?_ (r / 2)
    exact (Finset.le_inf' hΓ _) fun a ha ↦ bregmanDiv_nonneg_of_convexOn hFconv hU hFd hξ (hΓU ha)
  have hint_nonneg : 0 ≤ ∫ ξ, (Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ^ (r / 2) ∂P :=
    integral_nonneg_of_ae hae
  rw [bregmanQuantError, quantizationError_def, ← bregmanQuantDistortion_def,
    bregmanQuantDistortion_eq_lintegral_rpow_div_two hFconv hU hFd P hP hr hΓU hΓ,
    ← ofReal_integral_eq_lintegral_ofReal hint hae,
    ENNReal.ofReal_rpow_of_nonneg hint_nonneg (one_div_nonneg.mpr hr.le)]

/-- For `F y = ‖y‖ ^ 2`, `bregmanSqrtDist F` coincides with the Euclidean `edist`. -/
@[simp]
theorem bregmanSqrtDist_norm_sq_eq_edist :
    bregmanSqrtDist (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) =
      (edist : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
  ext ξ a
  rw [bregmanSqrtDist, bregmanDiv_norm_sq, Real.sqrt_sq (norm_nonneg _), edist_dist, dist_eq_norm]

/-- For `F y = ‖y‖ ^ 2`, `bregmanQuantDistortion` coincides with Euclidean distortion. -/
theorem bregmanQuantDistortion_norm_sq_eq_edist (P : Measure (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    bregmanQuantDistortion (fun y ↦ ‖y‖ ^ 2) P r Γ = quantizationDistortion edist P r Γ := by
  rw [bregmanQuantDistortion, bregmanSqrtDist_norm_sq_eq_edist]

/-- For `F y = ‖y‖ ^ 2`, `bregmanQuantError` coincides with Euclidean quantization error. -/
theorem bregmanQuantError_norm_sq_eq_edist (P : Measure (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    bregmanQuantError (fun y ↦ ‖y‖ ^ 2) P r Γ = quantizationError edist P r Γ := by
  rw [bregmanQuantError, bregmanSqrtDist_norm_sq_eq_edist]

/-- For `F y = ‖y‖ ^ 2`, `bregmanOptQuantDistortion` coincides with optimal Euclidean distortion. -/
theorem bregmanOptQuantDistortion_norm_sq_eq_edist (P : Measure (EuclideanSpace ℝ (Fin d)))
    (U : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) (n : ℕ) :
    bregmanOptQuantDistortion (fun y ↦ ‖y‖ ^ 2) P U r n =
      optQuantizationDistortion edist P U r n := by
  rw [bregmanOptQuantDistortion, bregmanSqrtDist_norm_sq_eq_edist]

/-- For `F y = ‖y‖ ^ 2`, `bregmanOptQuantError` over codebooks in `U` coincides with optimal
Euclidean quantization error over `U`. -/
theorem bregmanOptQuantError_norm_sq_eq_edist (P : Measure (EuclideanSpace ℝ (Fin d)))
    (U : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) (n : ℕ) :
    bregmanOptQuantError (fun y ↦ ‖y‖ ^ 2) P U r n = optQuantizationError edist P U r n := by
  rw [bregmanOptQuantError, bregmanSqrtDist_norm_sq_eq_edist]

/-- For `F y = ‖y‖ ^ 2` and a finite measure supported on `closure U` for nonempty convex `U`,
`bregmanOptQuantError` over `U` equals unrestricted optimal Euclidean quantization error over
`Set.univ`. -/
theorem bregmanOptQuantError_norm_sq_eq_edist_univ (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty)
    (hUconv : Convex ℝ U) (hP : P (closure U)ᶜ = 0) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    bregmanOptQuantError (fun y ↦ ‖y‖ ^ 2) P U r n =
      optQuantizationError edist P Set.univ r n := by
  rw [bregmanOptQuantError_norm_sq_eq_edist]
  exact optQuantizationError_edist_convex_eq P hUne hUconv hP hr n

end BregmanQuantization

/-! ### 3. Integrability of Bregman Divergence Moments -/

section Integrability

variable {d : ℕ}

/-- If `max |F ξ| ‖ξ‖` has finite `(r / 2)`-th moment (`r > 0`) under a finite measure `P`, then
`|bregmanDiv F ξ x| ^ (r / 2)` has finite Lebesgue integral for every `x`. -/
theorem lintegral_bregmanDiv_rpow_lt_top (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d))
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤) :
    ∫⁻ ξ, ENNReal.ofReal |bregmanDiv F ξ x| ^ (r / 2) ∂P < ⊤ := by
  set s : ℝ := r / 2
  have hs : 0 ≤ s := by positivity
  set A : ℝ := 1 + ‖gradient F x‖
  set B : ℝ := |F x| + |⟪gradient F x, x⟫_ℝ|
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal |bregmanDiv F ξ x| ^ s ≤
        (2 * ENNReal.ofReal A) ^ s * ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ s +
          (2 * ENNReal.ofReal B) ^ s := by
    intro ξ
    have hdiv : bregmanDiv F ξ x =
        F ξ - F x - ⟪gradient F x, ξ⟫_ℝ + ⟪gradient F x, x⟫_ℝ := by
      rw [bregmanDiv, inner_sub_right]
      ring
    have habs : |bregmanDiv F ξ x| ≤ A * max |F ξ| ‖ξ‖ + B := by
      calc |bregmanDiv F ξ x|
        _ = |F ξ - F x - ⟪gradient F x, ξ⟫_ℝ + ⟪gradient F x, x⟫_ℝ| := by rw [hdiv]
        _ ≤ |F ξ| + |F x| + |⟪gradient F x, ξ⟫_ℝ| + |⟪gradient F x, x⟫_ℝ| := by
          have h1 := abs_add_le (F ξ - F x - ⟪gradient F x, ξ⟫_ℝ) ⟪gradient F x, x⟫_ℝ
          have h2 := abs_sub (F ξ - F x) ⟪gradient F x, ξ⟫_ℝ
          have h3 := abs_sub (F ξ) (F x)
          linarith
        _ ≤ |F ξ| + ‖gradient F x‖ * ‖ξ‖ + B := by
          have hcs := abs_real_inner_le_norm (gradient F x) ξ
          linarith
        _ ≤ 1 * max |F ξ| ‖ξ‖ + ‖gradient F x‖ * max |F ξ| ‖ξ‖ + B := by
          have hm1 : |F ξ| ≤ max |F ξ| ‖ξ‖ := le_max_left _ _
          have hm2 : ‖ξ‖ ≤ max |F ξ| ‖ξ‖ := le_max_right _ _
          nlinarith [norm_nonneg (gradient F x)]
        _ = A * max |F ξ| ‖ξ‖ + B := by
          simp only [A]
          ring
    have hM : 0 ≤ max |F ξ| ‖ξ‖ := le_max_of_le_right (norm_nonneg ξ)
    have hof : ENNReal.ofReal |bregmanDiv F ξ x| ≤
        ENNReal.ofReal A * ENNReal.ofReal (max |F ξ| ‖ξ‖) + ENNReal.ofReal B := by
      calc ENNReal.ofReal |bregmanDiv F ξ x|
        _ ≤ ENNReal.ofReal (A * max |F ξ| ‖ξ‖ + B) := ENNReal.ofReal_le_ofReal habs
        _ = ENNReal.ofReal (A * max |F ξ| ‖ξ‖) + ENNReal.ofReal B :=
          ENNReal.ofReal_add (mul_nonneg hA hM) hB
        _ = ENNReal.ofReal A * ENNReal.ofReal (max |F ξ| ‖ξ‖) + ENNReal.ofReal B := by
          rw [ENNReal.ofReal_mul hA]
    calc ENNReal.ofReal |bregmanDiv F ξ x| ^ s
      _ ≤ (ENNReal.ofReal A * ENNReal.ofReal (max |F ξ| ‖ξ‖) + ENNReal.ofReal B) ^ s :=
        ENNReal.rpow_le_rpow hof hs
      _ ≤ 2 ^ s * ((ENNReal.ofReal A * ENNReal.ofReal (max |F ξ| ‖ξ‖)) ^ s +
          ENNReal.ofReal B ^ s) :=
        ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hs
      _ = (2 * ENNReal.ofReal A) ^ s * ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ s +
          (2 * ENNReal.ofReal B) ^ s := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.mul_rpow_of_nonneg _ _ hs,
          ENNReal.mul_rpow_of_nonneg _ _ hs]
        ring
  have h2A : (2 * ENNReal.ofReal A) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  have h2B : (2 * ENNReal.ofReal B) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  calc ∫⁻ ξ, ENNReal.ofReal |bregmanDiv F ξ x| ^ s ∂P
    _ ≤ ∫⁻ ξ, ((2 * ENNReal.ofReal A) ^ s * ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ s +
        (2 * ENNReal.ofReal B) ^ s) ∂P := lintegral_mono hpt
    _ = (2 * ENNReal.ofReal A) ^ s * ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ s ∂P +
        (2 * ENNReal.ofReal B) ^ s * P Set.univ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ h2A, lintegral_const]
    _ < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top h2A.lt_top hmom, ENNReal.mul_lt_top h2B.lt_top (measure_lt_top P _)⟩

/-- Under the hypotheses of `lintegral_bregmanDiv_rpow_lt_top`, if `P` is supported on an open set
`U` on which `F` is differentiable, then `ξ ↦ |bregmanDiv F ξ x| ^ (r / 2)` is `P`-integrable. -/
theorem integrable_bregmanDiv_rpow {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hP : P Uᶜ = 0) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d))
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤) :
    Integrable (fun ξ ↦ |bregmanDiv F ξ x| ^ (r / 2)) P := by
  have hF_ae : AEStronglyMeasurable F P := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      Function.extend (Subtype.val : U → EuclideanSpace ℝ (Fin d)) (U.domRestrict F) (fun _ ↦ 0)
    have hg_sm : StronglyMeasurable g :=
      (MeasurableEmbedding.subtype_coe hU.measurableSet).stronglyMeasurable_extend
        (continuousOn_iff_continuous_domRestrict.mp hFd.continuousOn).stronglyMeasurable
        stronglyMeasurable_const
    have hg_ae : F =ᵐ[P] g := by
      filter_upwards [ae_iff.mpr hP] with ξ hξ
      symm
      exact Subtype.val_injective.extend_apply (U.domRestrict F) (fun _ ↦ 0) ⟨ξ, hξ⟩
    exact ⟨g, hg_sm, hg_ae⟩
  have hdiv_ae : AEStronglyMeasurable (fun ξ ↦ bregmanDiv F ξ x) P := by
    have hid : AEStronglyMeasurable
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) P :=
      aestronglyMeasurable_id
    have hinner : AEStronglyMeasurable (fun ξ ↦ ⟪gradient F x, ξ - x⟫_ℝ) P :=
      (innerSL ℝ (gradient F x)).continuous.comp_aestronglyMeasurable
        (hid.sub aestronglyMeasurable_const)
    exact (hF_ae.sub aestronglyMeasurable_const).sub hinner
  have hpow_ae : AEStronglyMeasurable (fun ξ ↦ |bregmanDiv F ξ x| ^ (r / 2)) P :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable hdiv_ae
  refine ⟨hpow_ae, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖|bregmanDiv F ξ x| ^ (r / 2)‖ₑ = ENNReal.ofReal |bregmanDiv F ξ x| ^ (r / 2) := by
    intro ξ
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
  simp_rw [hle]
  exact lintegral_bregmanDiv_rpow_lt_top F P hr x hmom

/-- If `F` is convex and differentiable on an open set `U`, `P` is a finite measure supported on
`U` with finite `(r / 2)`-th moment of `max |F ξ| ‖ξ‖`, and `x ∈ U`, then the singleton codebook
`{x}` has finite Bregman quantization distortion and error. -/
theorem bregmanQuantDistortion_singleton_lt_top {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hP : P Uᶜ = 0) {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤) :
    bregmanQuantDistortion F P r {x} < ⊤ := by
  have hsub : (({x} : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := by
    simpa using hx
  rw [bregmanQuantDistortion_eq_lintegral_rpow_div_two hFconv hU hFd P hP hr hsub
    (Finset.singleton_nonempty x)]
  have hcongr : (∫⁻ ξ, ENNReal.ofReal (({x} : Finset _).inf' (Finset.singleton_nonempty x)
        (fun a ↦ bregmanDiv F ξ a) ^ (r / 2)) ∂P) =
      ∫⁻ ξ, ENNReal.ofReal |bregmanDiv F ξ x| ^ (r / 2) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr hP] with ξ hξ
    have hnn := bregmanDiv_nonneg_of_convexOn hFconv hU hFd hξ hx
    rw [Finset.inf'_singleton, abs_of_nonneg hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
  rw [hcongr]
  exact lintegral_bregmanDiv_rpow_lt_top F P hr x hmom

/-- Singleton codebook `{x}` (`x ∈ U`) has finite Bregman quantization error under the moment
condition of `bregmanQuantDistortion_singleton_lt_top`. -/
theorem bregmanQuantError_singleton_lt_top {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hP : P Uᶜ = 0) {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤) :
    bregmanQuantError F P r {x} < ⊤ := by
  rw [bregmanQuantError, quantizationError_def, ← bregmanQuantDistortion_def]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr.le)
    (bregmanQuantDistortion_singleton_lt_top hFconv hU hFd P hP hr hx hmom).ne

end Integrability

/-! ### 4. Euclidean Comparison and Continuous Extension -/

section EuclideanComparison

variable {d : ℕ}

/-- Quadratic upper bound on `|bregmanDiv F ξ x|` when `gradient F` is `K`-Lipschitz on an open
convex set `U`. -/
theorem bregmanDiv_le_half_lipschitz_norm_sq {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hFd : DifferentiableOn ℝ F U) (hLip : LipschitzOnWith K (gradient F) U)
    {ξ x : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hx : x ∈ U) :
    |bregmanDiv F ξ x| ≤ (K : ℝ) / 2 * ‖ξ - x‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (ξ - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := by
    intro t ht
    have hlin : γ t = (1 - t) • x + t • ξ := by
      simp only [γ]
      module
    rw [hlin]
    exact hUconv hx hξ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_cont : Continuous γ := by fun_prop
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F (γ s)) ⟪gradient F (γ t), ξ - x⟫_ℝ t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hF_diff : DifferentiableAt ℝ F (γ t) := hFd.differentiableAt (hU.mem_nhds (hγ_mem t ht))
    have hγ' : HasDerivAt γ (ξ - x) t := by
      convert ((hasDerivAt_id t).smul_const (ξ - x)).const_add x <;> simp
    convert hF_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ' <;> rfl
  have hcont_int : ContinuousOn (fun t ↦ ⟪gradient F (γ t), ξ - x⟫_ℝ) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hcont_g : ContinuousOn (fun t ↦ gradient F (γ t)) (Set.Icc (0 : ℝ) 1) :=
      hLip.continuousOn.comp hγ_cont.continuousOn hγ_mem
    exact hcont_g.inner continuousOn_const
  have hftc : ∫ t in (0 : ℝ)..1, ⟪gradient F (γ t), ξ - x⟫_ℝ = F ξ - F x := by
    simpa [γ] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_int.intervalIntegrable
  have hconst : ∫ _ in (0 : ℝ)..1, ⟪gradient F x, ξ - x⟫_ℝ = ⟪gradient F x, ξ - x⟫_ℝ := by
    simp
  have hdiff_eq : bregmanDiv F ξ x =
      ∫ t in (0 : ℝ)..1, ⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ := by
    rw [bregmanDiv, ← hftc, ← hconst,
      ← intervalIntegral.integral_sub hcont_int.intervalIntegrable intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_sub_left]
  have hint_abs : IntervalIntegrable (fun t ↦ |⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ|)
      volume 0 1 :=
    (hcont_int.sub (continuousOn_const (c := ⟪gradient F x, ξ - x⟫_ℝ))).abs.congr
      (fun t _ ↦ by simp only [Pi.sub_apply, inner_sub_left]) |>.intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ t * ((K : ℝ) * ‖ξ - x‖ ^ 2)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hmono : (∫ t in (0 : ℝ)..1, |⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ|) ≤
      ∫ t in (0 : ℝ)..1, t * ((K : ℝ) * ‖ξ - x‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_abs hint_rhs fun t ht ↦ ?_
    have hcs : |⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ| ≤
        dist (gradient F (γ t)) (gradient F x) * ‖ξ - x‖ := by
      rw [dist_eq_norm]
      exact abs_real_inner_le_norm _ _
    have hlip_t : dist (gradient F (γ t)) (gradient F x) ≤ (K : ℝ) * dist (γ t) x :=
      hLip.dist_le_mul (γ t) (hγ_mem t ht) x hx
    have hdist_t : dist (γ t) x = t * ‖ξ - x‖ := by
      simp [γ, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht.1]
    calc |⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ|
      _ ≤ dist (gradient F (γ t)) (gradient F x) * ‖ξ - x‖ := hcs
      _ ≤ ((K : ℝ) * dist (γ t) x) * ‖ξ - x‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)
      _ = t * ((K : ℝ) * ‖ξ - x‖ ^ 2) := by rw [hdist_t]; ring
  have hrhs_val : (∫ t in (0 : ℝ)..1, t * ((K : ℝ) * ‖ξ - x‖ ^ 2)) =
      (K : ℝ) / 2 * ‖ξ - x‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  calc |bregmanDiv F ξ x|
    _ = |∫ t in (0 : ℝ)..1, ⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ| := by rw [hdiff_eq]
    _ ≤ ∫ t in (0 : ℝ)..1, |⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, t * ((K : ℝ) * ‖ξ - x‖ ^ 2) := hmono
    _ = (K : ℝ) / 2 * ‖ξ - x‖ ^ 2 := hrhs_val

/-- If `F` is convex and differentiable on an open set `U` with `K`-Lipschitz gradient on `U`,
then `bregmanDiv F ξ x ∈ [0, (K / 2) * ‖ξ - x‖ ^ 2]` for all `ξ, x ∈ U`. -/
theorem bregmanDiv_mem_Icc_of_convexOn_lipschitzOnWith {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) (hLip : LipschitzOnWith K (gradient F) U)
    {ξ x : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hx : x ∈ U) :
    bregmanDiv F ξ x ∈ Set.Icc 0 ((K : ℝ) / 2 * ‖ξ - x‖ ^ 2) :=
  ⟨bregmanDiv_nonneg_of_convexOn hFconv hU hFd hξ hx,
    (le_abs_self _).trans (bregmanDiv_le_half_lipschitz_norm_sq hU hFconv.1 hFd hLip hξ hx)⟩

/-- If `F` is differentiable on an open convex set `U` and `gradient F` is `K`-Lipschitz on `U`,
then `F` and `gradient F` admit continuous extensions to `closure U` agreeing with `F` and
`gradient F` on `U`. -/
theorem exists_continuousOn_closure_extension {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0} (hU : IsOpen U)
    (hUconv : Convex ℝ U) (hFd : DifferentiableOn ℝ F U)
    (hLip : LipschitzOnWith K (gradient F) U) :
    ∃ (Fbar : EuclideanSpace ℝ (Fin d) → ℝ)
      (Gbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      ContinuousOn Fbar (closure U) ∧ ContinuousOn Gbar (closure U) ∧
      Set.EqOn Fbar F U ∧ Set.EqOn Gbar (gradient F) U := by
  refine ⟨extendFrom U F, extendFrom U (gradient F), ?_, ?_,
    extendFrom_extends hFd.continuousOn, extendFrom_extends hLip.continuousOn⟩
  · refine continuousOn_extendFrom subset_rfl fun x₀ hx₀ ↦ ?_
    obtain ⟨y₀, hy₀U, hy₀ball⟩ := Metric.mem_closure_iff.mp hx₀ 1 zero_lt_one
    let S : Set (EuclideanSpace ℝ (Fin d)) := U ∩ Metric.ball x₀ 1
    let C : ℝ := ‖gradient F y₀‖ + 3 * (K : ℝ)
    have hFLip : LipschitzOnWith C.toNNReal F S := by
      refine LipschitzOnWith.of_dist_le' fun ξ hξ x hx ↦ ?_
      have hdiv_eq : F ξ - F x = bregmanDiv F ξ x + ⟪gradient F x, ξ - x⟫_ℝ := by
        rw [bregmanDiv]
        ring
      have hbd1 : |bregmanDiv F ξ x| ≤ (K : ℝ) / 2 * ‖ξ - x‖ ^ 2 :=
        bregmanDiv_le_half_lipschitz_norm_sq hU hUconv hFd hLip hξ.1 hx.1
      have hgrad_x : ‖gradient F x‖ ≤ ‖gradient F y₀‖ + 2 * (K : ℝ) := by
        have hlip_xy : dist (gradient F x) (gradient F y₀) ≤ (K : ℝ) * dist x y₀ :=
          hLip.dist_le_mul x hx.1 y₀ hy₀U
        have hxy : dist x y₀ ≤ 2 := by
          have h1 : dist x x₀ < 1 := hx.2
          have h2 : dist x₀ y₀ < 1 := hy₀ball
          linarith [dist_triangle x x₀ y₀]
        have htri : ‖gradient F x‖ ≤ dist (gradient F x) (gradient F y₀) + ‖gradient F y₀‖ := by
          rw [dist_eq_norm]
          calc ‖gradient F x‖ = ‖(gradient F x - gradient F y₀) + gradient F y₀‖ := by simp
            _ ≤ ‖gradient F x - gradient F y₀‖ + ‖gradient F y₀‖ := norm_add_le _ _
        nlinarith [K.coe_nonneg]
      have hξx : dist ξ x ≤ 2 := by
        have h1 : dist ξ x₀ < 1 := hξ.2
        have h2 : dist x₀ x < 1 := by simpa [dist_comm] using hx.2
        linarith [dist_triangle ξ x₀ x]
      calc dist (F ξ) (F x) = |F ξ - F x| := Real.dist_eq _ _
        _ ≤ |bregmanDiv F ξ x| + |⟪gradient F x, ξ - x⟫_ℝ| := by
          rw [hdiv_eq]
          exact abs_add_le _ _
        _ ≤ (K : ℝ) / 2 * ‖ξ - x‖ ^ 2 + ‖gradient F x‖ * ‖ξ - x‖ := by
          linarith [abs_real_inner_le_norm (gradient F x) (ξ - x)]
        _ ≤ ((K : ℝ) * dist ξ x) + (‖gradient F y₀‖ + 2 * (K : ℝ)) * dist ξ x := by
          rw [← dist_eq_norm]
          have hsq : (K : ℝ) / 2 * dist ξ x ^ 2 ≤ (K : ℝ) * dist ξ x := by
            have hd2 : dist ξ x ^ 2 ≤ 2 * dist ξ x := by
              nlinarith [dist_nonneg (x := ξ) (y := x)]
            nlinarith [K.coe_nonneg]
          gcongr
        _ = C * dist ξ x := by
          simp only [C]
          ring
    have hnhds : 𝓝[S] x₀ = 𝓝[U] x₀ := by
      rw [show S = U ∩ Metric.ball x₀ 1 from rfl, nhdsWithin_inter, inf_eq_left]
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ zero_lt_one)))
    have : (𝓝[U] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx₀
    have hcau : Cauchy (Filter.map F (𝓝[U] x₀)) := by
      rw [← hnhds]
      have : (𝓝[S] x₀).NeBot := by rwa [hnhds]
      exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hFLip.uniformContinuousOn inf_le_right
    exact CompleteSpace.complete hcau
  · refine continuousOn_extendFrom subset_rfl fun x₀ hx₀ ↦ ?_
    have : (𝓝[U] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx₀
    exact CompleteSpace.complete
      ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hLip.uniformContinuousOn inf_le_right)

/-- Codebook-level upper comparison between Bregman quantization error and Euclidean quantization
error under a `K`-Lipschitz gradient on `U`. -/
theorem bregmanQuantError_le_sqrt_lipschitz_mul_edist {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) (hLip : LipschitzOnWith K (gradient F) U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (hP : P Uᶜ = 0) {r : ℝ} (hr : 0 < r)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓU : (Γ : Set _) ⊆ U) (hΓ : Γ.Nonempty) :
    bregmanQuantError F P r Γ ≤
      ENNReal.ofReal (Real.sqrt ((K : ℝ) / 2)) * quantizationError edist P r Γ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt ((K : ℝ) / 2))
  have hpt : ∀ᵐ ξ ∂P, ∀ a ∈ Γ, bregmanSqrtDist F ξ a ≤ c * edist ξ a := by
    filter_upwards [ae_iff.mpr hP] with ξ hξ a ha
    have hbd := bregmanDiv_le_half_lipschitz_norm_sq hU hFconv.1 hFd hLip hξ (hΓU ha)
    have hle : bregmanDiv F ξ a ≤ (K : ℝ) / 2 * ‖ξ - a‖ ^ 2 := (le_abs_self _).trans hbd
    have hsqrt : Real.sqrt (bregmanDiv F ξ a) ≤ Real.sqrt ((K : ℝ) / 2) * ‖ξ - a‖ := by
      calc Real.sqrt (bregmanDiv F ξ a)
        _ ≤ Real.sqrt ((K : ℝ) / 2 * ‖ξ - a‖ ^ 2) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt ((K : ℝ) / 2) * Real.sqrt (‖ξ - a‖ ^ 2) :=
          Real.sqrt_mul (by positivity) _
        _ = Real.sqrt ((K : ℝ) / 2) * ‖ξ - a‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
    rw [bregmanSqrtDist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsqrt
  by_cases hK : K = 0
  · subst hK
    have hzero : bregmanQuantDistortion F P r Γ = 0 := by
      rw [bregmanQuantDistortion, quantizationDistortion_of_nonempty _ _ _ hΓ]
      have hae0 : ∀ᵐ ξ ∂P, (Γ.inf' hΓ fun a ↦ bregmanSqrtDist F ξ a) ^ r = 0 := by
        filter_upwards [hpt] with ξ hξ
        have hle0 : (Γ.inf' hΓ fun a ↦ bregmanSqrtDist F ξ a) ≤ 0 := by
          obtain ⟨a, ha⟩ := hΓ
          exact (Finset.inf'_le (fun a ↦ bregmanSqrtDist F ξ a) ha).trans
            (by simpa [c] using hξ a ha)
        rw [nonpos_iff_eq_zero.mp hle0, ENNReal.zero_rpow_of_pos hr]
      simpa using lintegral_congr_ae hae0
    rw [bregmanQuantError, quantizationError_def, ← bregmanQuantDistortion_def, hzero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)]
    exact zero_le
  · have hKpos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdist_le : bregmanQuantDistortion F P r Γ ≤
        c ^ r * quantizationDistortion edist P r Γ := by
      rw [← quantizationDistortion_smul_cost edist P hc0 hctop hr.le hΓ,
        bregmanQuantDistortion, quantizationDistortion_of_nonempty _ _ _ hΓ,
        quantizationDistortion_of_nonempty _ _ _ hΓ]
      refine lintegral_mono_ae ?_
      filter_upwards [hpt] with ξ hξ
      refine ENNReal.rpow_le_rpow ?_ hr.le
      exact Finset.le_inf' hΓ _ fun a ha ↦
        (Finset.inf'_le (fun b ↦ bregmanSqrtDist F ξ b) ha).trans (hξ a ha)
    calc bregmanQuantError F P r Γ
      _ = (bregmanQuantDistortion F P r Γ) ^ (1 / r) := rfl
      _ ≤ (c ^ r * quantizationDistortion edist P r Γ) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hdist_le (one_div_nonneg.mpr hr.le)
      _ = c * quantizationError edist P r Γ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le), one_div,
          ENNReal.rpow_rpow_inv hr.ne', quantizationError_def, one_div]

/-- Optimal `n`-point (`n ≥ 1`) upper comparison between Bregman quantization error over `U` and
Euclidean quantization error over `U` under a `K`-Lipschitz gradient on `U`. -/
theorem bregmanOptQuantError_le_sqrt_lipschitz_mul_edist {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0} (hUne : U.Nonempty) (hFconv : ConvexOn ℝ U F)
    (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U) (hLip : LipschitzOnWith K (gradient F) U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (hP : P Uᶜ = 0) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) :
    bregmanOptQuantError F P U r n ≤
      ENNReal.ofReal (Real.sqrt ((K : ℝ) / 2)) * optQuantizationError edist P U r n := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt ((K : ℝ) / 2))
  by_cases hK : K = 0
  · subst hK
    obtain ⟨a, haU⟩ := hUne
    have haSub : (({a} : Finset (EuclideanSpace ℝ (Fin d))) : Set _) ⊆ U := by
      simpa using haU
    have hzero : bregmanQuantError F P r {a} = 0 := by
      have hle := bregmanQuantError_le_sqrt_lipschitz_mul_edist hFconv hU hFd hLip P hP hr
        haSub (Finset.singleton_nonempty a)
      have hle0 : bregmanQuantError F P r {a} ≤ 0 := by simpa using hle
      exact le_antisymm hle0 zero_le
    calc bregmanOptQuantError F P U r n
      _ ≤ bregmanQuantError F P r {a} :=
        bregmanOptQuantError_le_of_subset F P U hr haSub
          (Finset.singleton_nonempty a) (by simpa using hn)
      _ = 0 := hzero
      _ ≤ c * optQuantizationError edist P U r n := zero_le
  · have hKpos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    change bregmanOptQuantError F P U r n ≤ c * optQuantizationError edist P U r n
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop),
      optQuantizationError_eq_iInf _ _ _ hr]
    refine le_iInf fun Γ ↦ le_iInf fun hΓU ↦ le_iInf fun hΓne ↦ le_iInf fun hΓcard ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm]
    exact (bregmanOptQuantError_le_of_subset F P U hr hΓU hΓne hΓcard).trans
      (bregmanQuantError_le_sqrt_lipschitz_mul_edist hFconv hU hFd hLip P hP hr hΓU hΓne)

/-- Optimal `n`-point (`n ≥ 1`) upper comparison between Bregman quantization error over `U` and
unrestricted Euclidean quantization error over `Set.univ`, for a finite measure supported on `U`. -/
theorem bregmanOptQuantError_le_sqrt_lipschitz_mul_edist_univ
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hUne : U.Nonempty) (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) (hLip : LipschitzOnWith K (gradient F) U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    bregmanOptQuantError F P U r n ≤
      ENNReal.ofReal (Real.sqrt ((K : ℝ) / 2)) * optQuantizationError edist P Set.univ r n := by
  have hPcl : P (closure U)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr subset_closure) hP
  rw [← optQuantizationError_edist_convex_eq P hUne hFconv.1 hPcl hr n]
  exact bregmanOptQuantError_le_sqrt_lipschitz_mul_edist hUne hFconv hU hFd hLip P hP hr hn

/-- Quadratic lower bound `(α / 2) * ‖ξ - x‖ ^ 2 ≤ bregmanDiv F ξ x` when `gradient F` satisfies
the monotonicity-coercivity bound `α * ‖ξ - x‖ ^ 2 ≤ ⟪∇ F ξ - ∇ F x, ξ - x⟫` on open convex `U`. -/
theorem half_coercive_norm_sq_le_bregmanDiv {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hFd : DifferentiableOn ℝ F U)
    (hcoerc : ∀ ξ ∈ U, ∀ x ∈ U, α * ‖ξ - x‖ ^ 2 ≤ ⟪gradient F ξ - gradient F x, ξ - x⟫_ℝ)
    {ξ x : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hx : x ∈ U) :
    α / 2 * ‖ξ - x‖ ^ 2 ≤ bregmanDiv F ξ x := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (ξ - x)
  let g : ℝ → ℝ := fun t ↦
    F (γ t) - F x - t * ⟪gradient F x, ξ - x⟫_ℝ - α / 2 * t ^ 2 * ‖ξ - x‖ ^ 2
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := by
    intro t ht
    have hlin : γ t = (1 - t) • x + t • ξ := by
      simp only [γ]
      module
    rw [hlin]
    exact hUconv hx hξ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g
      (⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ - α * t * ‖ξ - x‖ ^ 2) t := by
    intro t ht
    have hF_diff : DifferentiableAt ℝ F (γ t) := hFd.differentiableAt (hU.mem_nhds (hγ_mem t ht))
    have hγ' : HasDerivAt γ (ξ - x) t := by
      convert ((hasDerivAt_id t).smul_const (ξ - x)).const_add x <;> simp
    have hF' : HasDerivAt (fun s ↦ F (γ s)) ⟪gradient F (γ t), ξ - x⟫_ℝ t := by
      convert hF_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ' <;> rfl
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient F x, ξ - x⟫_ℝ)
        ⟪gradient F x, ξ - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient F x, ξ - x⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ α / 2 * s ^ 2 * ‖ξ - x‖ ^ 2)
        (α * t * ‖ξ - x‖ ^ 2) t := by
      have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert ((hs2.const_mul (α / 2)).mul_const (‖ξ - x‖ ^ 2)) using 1
      ring
    have hall := ((hF'.sub_const (F x)).sub hlin).sub hquad
    convert hall using 1
    rw [inner_sub_left]
  have hcont_g : ContinuousOn (-g) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hderiv t ht).continuousAt.neg.continuousWithinAt
  have hderiv_neg : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (-g)
        (-(⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ - α * t * ‖ξ - x‖ ^ 2)) (Set.Ici t) t :=
    fun t ht ↦ (hderiv t (Set.Ico_subset_Icc_self ht)).neg.hasDerivWithinAt
  have hle0 : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      -(⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ - α * t * ‖ξ - x‖ ^ 2) ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp [γ]
    have hc := hcoerc (γ t) (hγ_mem t (Set.Ico_subset_Icc_self ht)) x hx
    have hγx : γ t - x = t • (ξ - x) := by
      simp [γ]
    rw [hγx, norm_smul, Real.norm_of_nonneg ht.1, mul_pow, real_inner_smul_right] at hc
    have hmul : t * (α * t * ‖ξ - x‖ ^ 2) ≤
        t * ⟪gradient F (γ t) - gradient F x, ξ - x⟫_ℝ := by
      linarith
    have hdiv := le_of_mul_le_mul_left hmul htpos
    linarith
  have hg_le := image_le_of_deriv_right_le_deriv_boundary hcont_g hderiv_neg (B := fun _ ↦ 0)
    (B' := fun _ ↦ 0) (by simp [g, γ]) continuousOn_const
    (fun _ _ ↦ hasDerivWithinAt_const _ _ _) hle0 (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = bregmanDiv F ξ x - α / 2 * ‖ξ - x‖ ^ 2 := by
    simp [g, γ, bregmanDiv]
  have hneg : -g 1 ≤ 0 := hg_le
  linarith

/-- Coercivity of the gradient difference on an open convex set `U` implies
`StrongConvexOn U α F`. -/
theorem strongConvexOn_of_inner_gradient_sub_ge {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hFd : DifferentiableOn ℝ F U)
    (hcoerc : ∀ ξ ∈ U, ∀ x ∈ U, α * ‖ξ - x‖ ^ 2 ≤ ⟪gradient F ξ - gradient F x, ξ - x⟫_ℝ) :
    StrongConvexOn U α F := by
  rw [strongConvexOn_iff_convex]
  refine convexOn_of_bregmanDiv_nonneg hUconv fun ξ hξ x hx ↦ ?_
  have hF_diff : DifferentiableAt ℝ F x := hFd.differentiableAt (hU.mem_nhds hx)
  have hq_at : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ α / 2 * ‖y‖ ^ 2) (α • x) x := by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add α (0 : ℝ) x
  have hgrad_sub :
      gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ F y - α / 2 * ‖y‖ ^ 2) x =
        gradient F x - α • x := by
    change gradient (F - fun y ↦ α / 2 * ‖y‖ ^ 2) x = _
    rw [TauCeti.gradient_sub hF_diff hq_at.differentiableAt, hq_at.gradient]
  have hdiv_sub :
      bregmanDiv (fun y ↦ F y - α / 2 * ‖y‖ ^ 2) ξ x =
        bregmanDiv F ξ x - α / 2 * ‖ξ - x‖ ^ 2 := by
    rw [bregmanDiv, bregmanDiv, hgrad_sub]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_comm x ξ]
    ring
  rw [hdiv_sub]
  linarith [half_coercive_norm_sq_le_bregmanDiv hU hUconv hFd hcoerc hξ hx]

/-- Lower comparison between optimal Bregman quantization error over `U` and unrestricted Euclidean
quantization error over `Set.univ` under gradient-difference coercivity with `α > 0`. -/
theorem sqrt_half_coercive_mul_edist_le_bregmanOptQuantError
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hFd : DifferentiableOn ℝ F U) (hα : 0 < α)
    (hcoerc : ∀ ξ ∈ U, ∀ x ∈ U, α * ‖ξ - x‖ ^ 2 ≤ ⟪gradient F ξ - gradient F x, ξ - x⟫_ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (hP : P Uᶜ = 0) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ENNReal.ofReal (Real.sqrt (α / 2)) * optQuantizationError edist P Set.univ r n ≤
      bregmanOptQuantError F P U r n := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (α / 2))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle_U : c * optQuantizationError edist P U r n ≤ bregmanOptQuantError F P U r n := by
    have hdist_le : c ^ r * optQuantizationDistortion edist P U r n ≤
        bregmanOptQuantDistortion F P U r n := by
      rw [bregmanOptQuantDistortion, optQuantizationDistortion_def]
      refine le_iInf fun Γ ↦ le_iInf fun hΓU ↦ le_iInf fun hΓne ↦ le_iInf fun hΓcard ↦ ?_
      have hsub : c ^ r * optQuantizationDistortion edist P U r n ≤
          c ^ r * quantizationDistortion edist P r Γ := by
        gcongr
        exact optQuantizationDistortion_le_of_subset edist P U r hΓU hΓne hΓcard
      refine hsub.trans ?_
      rw [← quantizationDistortion_smul_cost edist P hc0 hctop hr.le hΓne,
        quantizationDistortion_of_nonempty _ _ _ hΓne,
        quantizationDistortion_of_nonempty _ _ _ hΓne]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_iff.mpr hP] with ξ hξ
      refine ENNReal.rpow_le_rpow ?_ hr.le
      refine Finset.le_inf' hΓne _ fun a ha ↦ ?_
      have hbd := half_coercive_norm_sq_le_bregmanDiv hU hUconv hFd hcoerc hξ (hΓU ha)
      have hsqrt : Real.sqrt (α / 2) * ‖ξ - a‖ ≤ Real.sqrt (bregmanDiv F ξ a) := by
        calc Real.sqrt (α / 2) * ‖ξ - a‖
          _ = Real.sqrt (α / 2) * Real.sqrt (‖ξ - a‖ ^ 2) := by
            rw [Real.sqrt_sq (norm_nonneg _)]
          _ = Real.sqrt (α / 2 * ‖ξ - a‖ ^ 2) := (Real.sqrt_mul (by positivity) _).symm
          _ ≤ Real.sqrt (bregmanDiv F ξ a) := Real.sqrt_le_sqrt hbd
      have hle_pt : c * edist ξ a ≤ bregmanSqrtDist F ξ a := by
        rw [bregmanSqrtDist, edist_dist, dist_eq_norm,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hsqrt
      exact (Finset.inf'_le (fun b ↦ c * edist ξ b) ha).trans hle_pt
    calc c * optQuantizationError edist P U r n
      _ = (c ^ r * optQuantizationDistortion edist P U r n) ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le), one_div,
          ENNReal.rpow_rpow_inv hr.ne', optQuantizationError_def, one_div]
      _ ≤ (bregmanOptQuantDistortion F P U r n) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hdist_le (one_div_nonneg.mpr hr.le)
      _ = bregmanOptQuantError F P U r n := by
        rw [bregmanOptQuantError_def, optQuantizationError_def, bregmanOptQuantDistortion_def]
  refine le_trans ?_ hle_U
  exact mul_le_mul_right (optQuantizationError_antitone_set edist P hr.le n (Set.subset_univ U)) c

end EuclideanComparison

end Papers.arxiv_2604_02354

end
