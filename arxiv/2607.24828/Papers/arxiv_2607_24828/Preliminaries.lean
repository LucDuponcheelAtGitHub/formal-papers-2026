module
/- Source paper attribution (adapted work):
   Adapted from: O. O. Pokutnyi, R. R. Salimov, M. V. Stefanchuk,
   "Extremal problem of area approximation", arXiv:2607.24828 (v2),
   https://arxiv.org/abs/2607.24828. Copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Preliminaries: Multivariate Convexity Criterion and Polygonal Area Calculus

This module develops the multivariable differential calculus and planar piecewise-linear
approximation foundations for O. O. Pokutnyi, R. R. Salimov, and M. V. Stefanchuk,
*"Extremal problem of area approximation"* (`arXiv:2607.24828v2`):

1. **Coordinate partial derivatives, Hessian matrices, and global optimality on `ℝⁿ`**
   (`EuclideanSpace ℝ (Fin n)`):
   coordinate directional derivatives `EuclideanSpace.partialDeriv`, their Riesz identification with
   coordinates of the gradient `∇ F x`, the Hessian matrix `EuclideanSpace.hessianMatrix`, Schwarz
   symmetry and quadratic-form evaluation for `C²` functions, strict convexity on open convex
   domains under positive-definite Hessian matrices, and unique global minimization at a critical
   point.
2. **Interval partitions, secant lines, inscribed polygonal interpolants, and enclosed area**
   (`PiecewiseLinear`):
   endpoint extension `PiecewiseLinear.extendPartition`, interior node extraction
   `PiecewiseLinear.interiorNodes`, open convex partition domains
   `PiecewiseLinear.openPartitionDomain`, secant affine lines `PiecewiseLinear.secantLine`,
   inscribed polygonal interpolants `PiecewiseLinear.polygonalInterpolant` (bridged to
   `TauCeti.IsPolygonalOnInterval`), planar enclosed area `PiecewiseLinear.enclosedArea` (bridged
   to two-dimensional Lebesgue measure on `regionBetween`), and finite-subdivision additivity of
   `PiecewiseLinear.polygonalArea` and `PiecewiseLinear.interiorPolygonalArea`.

## Main declarations

- `EuclideanSpace.partialDeriv`, `EuclideanSpace.partialDeriv_def`,
  `EuclideanSpace.partialDeriv_eq_gradient_apply`,
  `EuclideanSpace.gradient_eq_zero_iff_forall_partialDeriv`,
  `EuclideanSpace.partialDeriv_congr_nhds`, `EuclideanSpace.gradient_congr_nhds`,
  `EuclideanSpace.partialDeriv_eq_deriv_update`
- `EuclideanSpace.hessianMatrix`, `EuclideanSpace.hessianMatrix_def`,
  `EuclideanSpace.hessianMatrix_apply`, `EuclideanSpace.hessianMatrix_congr_nhds`,
  `EuclideanSpace.hessianMatrix_apply_eq_fderiv_fderiv`, `EuclideanSpace.hessianMatrix_isSymm`,
  `EuclideanSpace.hessianMatrix_isHermitian`, `EuclideanSpace.dotProduct_hessianMatrix_mulVec`,
  `EuclideanSpace.dotProduct_hessianMatrix_mulVec_eq_inner_fderiv_gradient`
- `EuclideanSpace.strictConvexOn_of_posDef_hessianMatrix`,
  `EuclideanSpace.lt_of_ne_of_gradient_eq_zero_of_posDef_hessianMatrix`,
  `EuclideanSpace.isUniqueGlobalMinOn_of_gradient_eq_zero_of_posDef_hessianMatrix`
- `PiecewiseLinear.extendPartition`, `PiecewiseLinear.interiorNodes`,
  `PiecewiseLinear.extendPartitionCoordCLM`, `PiecewiseLinear.contDiff_extendPartition_coord`,
  `PiecewiseLinear.hasFDerivAt_extendPartition_coord`,
  `PiecewiseLinear.partialDeriv_extendPartition_coord`
- `PiecewiseLinear.openPartitionDomain`, `PiecewiseLinear.convex_openPartitionDomain`,
  `PiecewiseLinear.isOpen_openPartitionDomain`, `PiecewiseLinear.lt_of_mem_openPartitionDomain`,
  `PiecewiseLinear.sub_pos_of_mem_openPartitionDomain`,
  `PiecewiseLinear.mem_openPartitionDomain_one_iff`,
  `PiecewiseLinear.mem_openPartitionDomain_two_iff`,
  `PiecewiseLinear.interiorNodes_toLp_mem_openPartitionDomain`
- `PiecewiseLinear.secantLine`, `PiecewiseLinear.eq_secantLine_of_affine`,
  `PiecewiseLinear.integral_secantLine`, `PiecewiseLinear.le_secantLine_of_convexOn`
- `PiecewiseLinear.polygonalInterpolant`,
  `PiecewiseLinear.polygonalInterpolant_eq_secantLine_of_mem_Icc`,
  `PiecewiseLinear.polygonalInterpolant_node`,
  `PiecewiseLinear.isPolygonalOnInterval_polygonalInterpolant`,
  `PiecewiseLinear.continuousOn_polygonalInterpolant`
- `PiecewiseLinear.enclosedArea`, `PiecewiseLinear.enclosedArea_eq_intervalIntegral`,
  `PiecewiseLinear.enclosedArea_eq_abs_intervalIntegral_sub`,
  `PiecewiseLinear.enclosedArea_eq_intervalIntegral_sub_of_le`,
  `PiecewiseLinear.volume_real_regionBetween_min_max_eq_enclosedArea`
- `PiecewiseLinear.secantArea`, `PiecewiseLinear.polygonalArea`,
  `PiecewiseLinear.interiorPolygonalArea`, `PiecewiseLinear.polygonalArea_eq_sum_secantArea`,
  `PiecewiseLinear.interiorPolygonalArea_eq_sum_secantArea`

## Source correspondence

- **Proposition 1.1 (`\label{prop1}`, `arxivPSS.tex:113–120`)** of `arXiv:2607.24828v2`:
  `EuclideanSpace.strictConvexOn_of_posDef_hessianMatrix`,
  `EuclideanSpace.lt_of_ne_of_gradient_eq_zero_of_posDef_hessianMatrix`, and
  `EuclideanSpace.isUniqueGlobalMinOn_of_gradient_eq_zero_of_posDef_hessianMatrix`.
- **Standing partition, secant, polygonal line, and deviation-area definitions** across Sections
  1–5 of `arXiv:2607.24828v2`: `PiecewiseLinear.extendPartition`,
  `PiecewiseLinear.openPartitionDomain`, `PiecewiseLinear.secantLine`,
  `PiecewiseLinear.polygonalInterpolant`, `PiecewiseLinear.enclosedArea`,
  `PiecewiseLinear.secantArea`, `PiecewiseLinear.polygonalArea`, and
  `PiecewiseLinear.interiorPolygonalArea`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2607_24828

/-! ### Coordinate partial derivatives, Hessian matrices, and strict convexity on `ℝⁿ` -/

namespace EuclideanSpace

open scoped Gradient InnerProductSpace Matrix

/-- The `i`-th partial derivative of `F : EuclideanSpace ℝ (Fin n) → ℝ` at `x`, defined as the
directional Fréchet derivative along the `i`-th standard basis vector
`EuclideanSpace.single i 1`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ F x (EuclideanSpace.single i 1)

theorem partialDeriv_def {n : ℕ} (i : Fin n) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i F x = fderiv ℝ F x (EuclideanSpace.single i 1) := by rfl

/-- The `i`-th partial derivative of `F` at `x` equals the `i`-th coordinate of `∇ F x`. -/
@[simp, grind =]
theorem partialDeriv_eq_gradient_apply {n : ℕ} (i : Fin n) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : partialDeriv i F x = (∇ F x).ofLp i := by
  have hdual : ⟪∇ F x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ F x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [partialDeriv_def, ← hdual, EuclideanSpace.inner_single_right]
  simp

/-- The gradient `∇ F x` vanishes if and only if every coordinate partial derivative vanishes. -/
theorem gradient_eq_zero_iff_forall_partialDeriv {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : ∇ F x = 0 ↔ ∀ i : Fin n, partialDeriv i F x = 0 := by
  simp_rw [partialDeriv_eq_gradient_apply]
  exact ⟨fun h i ↦ by simp [h], fun h ↦ by ext i; exact h i⟩

/-- Evaluation of `EuclideanSpace.partialDeriv` from a `HasFDerivAt` witness. -/
theorem partialDeriv_of_hasFDerivAt {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasFDerivAt F L x) (i : Fin n) :
    partialDeriv i F x = L (EuclideanSpace.single i 1) := by rw [partialDeriv_def, h.fderiv]

/-- Coordinate partial derivatives depend only on the germ of `F` at `x`. -/
theorem partialDeriv_congr_nhds {n : ℕ} (i : Fin n) {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : F₁ =ᶠ[𝓝 x] F₂) :
    partialDeriv i F₁ x = partialDeriv i F₂ x := by
  rw [partialDeriv_def, partialDeriv_def, h.fderiv_eq]

/-- The gradient `∇ F x` depends only on the germ of `F` at `x`. -/
theorem gradient_congr_nhds {n : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : F₁ =ᶠ[𝓝 x] F₂) : ∇ F₁ x = ∇ F₂ x := by
  ext i
  simpa only [← partialDeriv_eq_gradient_apply] using partialDeriv_congr_nhds i h

/-- If `F` is differentiable at `x`, then `partialDeriv i F x` equals the one-variable derivative
obtained by varying the `i`-th coordinate of `x` while holding all other coordinates fixed. -/
theorem partialDeriv_eq_deriv_update {n : ℕ} (i : Fin n) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    partialDeriv i F x =
      deriv (fun t : ℝ ↦ F (WithLp.toLp 2 (Function.update x.ofLp i t))) (x.ofLp i) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ x + (t - x.ofLp i) • EuclideanSpace.single i (1 : ℝ)
  have hγ_eq : ∀ t : ℝ, WithLp.toLp 2 (Function.update x.ofLp i t) = γ t := fun t ↦ by
    ext j
    by_cases hji : j = i
    · subst hji; simp [γ]
    · simp [γ, hji]
  have hγ_deriv : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) (x.ofLp i) := by
    simpa [γ] using (((hasDerivAt_id (x.ofLp i)).sub_const (x.ofLp i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hF' : HasFDerivAt F (fderiv ℝ F x) (γ (x.ofLp i)) := by
    simpa [γ] using hF.hasFDerivAt
  simp_rw [hγ_eq]
  exact (hF'.comp_hasDerivAt (x.ofLp i) hγ_deriv).deriv.symm

/-- The Hessian matrix of `F : EuclideanSpace ℝ (Fin n) → ℝ` at `x`, with `(i, j)`-entry given by
the directional derivative of `partialDeriv i F` along `EuclideanSpace.single j 1`. -/
noncomputable def hessianMatrix {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (partialDeriv i F) x (EuclideanSpace.single j 1)

theorem hessianMatrix_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix F x =
      Matrix.of fun i j ↦ fderiv ℝ (partialDeriv i F) x (EuclideanSpace.single j 1) := by rfl

@[simp, grind =]
theorem hessianMatrix_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix F x i j = fderiv ℝ (partialDeriv i F) x (EuclideanSpace.single j 1) := by rfl

/-- Each entry `(i, j)` of `hessianMatrix F x` is `partialDeriv j (partialDeriv i F) x`. -/
theorem hessianMatrix_apply_eq_partialDeriv {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix F x i j = partialDeriv j (partialDeriv i F) x := by rfl

/-- Evaluation of an entry of `EuclideanSpace.hessianMatrix` from a `HasFDerivAt` witness. -/
theorem hessianMatrix_apply_of_hasFDerivAt {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (h : HasFDerivAt (partialDeriv i F) L x) (j : Fin n) :
    hessianMatrix F x i j = L (EuclideanSpace.single j 1) := by
  rw [EuclideanSpace.hessianMatrix_apply, h.fderiv]

/-- The Hessian matrix `hessianMatrix F x` depends only on the germ of `F` at `x`. -/
theorem hessianMatrix_congr_nhds {n : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : F₁ =ᶠ[𝓝 x] F₂) :
    hessianMatrix F₁ x = hessianMatrix F₂ x := by
  ext i j
  have hpd : partialDeriv i F₁ =ᶠ[𝓝 x] partialDeriv i F₂ := by
    filter_upwards [h.eventuallyEq_nhds] with y hy using partialDeriv_congr_nhds i hy
  rw [hessianMatrix_apply, hessianMatrix_apply, hpd.fderiv_eq]

/-- If `F` is `C²` at `x`, then the `(i, j)`-entry of `hessianMatrix F x` equals the second Fréchet
derivative `fderiv ℝ (fderiv ℝ F) x` evaluated on `single j 1` and `single i 1`. -/
theorem hessianMatrix_apply_eq_fderiv_fderiv {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (i j : Fin n) :
    hessianMatrix F x i j =
      fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have hfd := (hF.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)).fderiv
  rw [hessianMatrix_apply, show partialDeriv i F = fun y ↦ fderiv ℝ F y (EuclideanSpace.single i 1)
    from funext (partialDeriv_def i F), hfd]
  rfl

/-- Schwarz symmetry: if `F` is `C²` at `x`, then `hessianMatrix F x` is a symmetric matrix. -/
theorem hessianMatrix_isSymm {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) : (hessianMatrix F x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply_eq_fderiv_fderiv hF,
    hessianMatrix_apply_eq_fderiv_fderiv hF]
  exact (hF.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- If `F` is `C²` at `x`, then the real matrix `hessianMatrix F x` is Hermitian. -/
theorem hessianMatrix_isHermitian {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) : (hessianMatrix F x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hessianMatrix_isSymm hF

private lemma toLp_eq_sum_single {n : ℕ} (v : Fin n → ℝ) :
    WithLp.toLp 2 v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

/-- For `F` twice continuously differentiable at `x`, the quadratic form of `hessianMatrix F x` on
`v : Fin n → ℝ` coincides with `fderiv ℝ (fderiv ℝ F) x` evaluated along `WithLp.toLp 2 v`. -/
theorem dotProduct_hessianMatrix_mulVec {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (v : Fin n → ℝ) :
    star v ⬝ᵥ (hessianMatrix F x *ᵥ v) =
      fderiv ℝ (fderiv ℝ F) x (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
  conv_rhs => rw [toLp_eq_sum_single v]
  simp only [star_trivial, dotProduct, Matrix.mulVec, map_sum, map_smul, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hessianMatrix_apply_eq_fderiv_fderiv hF i j,
    (hF.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
  ring

/-- For `F` twice continuously differentiable at `x`, the quadratic form of `hessianMatrix F x` on
`v : Fin n → ℝ` equals `⟪fderiv ℝ (∇ F) x (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℝ`. -/
theorem dotProduct_hessianMatrix_mulVec_eq_inner_fderiv_gradient {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) (v : Fin n → ℝ) :
    star v ⬝ᵥ (hessianMatrix F x *ᵥ v) =
      ⟪fderiv ℝ (∇ F) x (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℝ := by
  rw [dotProduct_hessianMatrix_mulVec hF v]
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have hfderiv : fderiv ℝ (∇ F) x =
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ F) x) :=
    e.toContinuousLinearEquiv.comp_fderiv
  rw [hfderiv]
  simp [e, InnerProductSpace.toDual_symm_apply]

/-- If `F` is `C²` on an open convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)` and its Hessian matrix is
positive definite at every point of `Ω`, then `F` is strictly convex on `Ω`. -/
theorem strictConvexOn_of_posDef_hessianMatrix {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hH : ∀ x ∈ Ω, (hessianMatrix F x).PosDef) : StrictConvexOn ℝ Ω F := by
  refine ⟨hΩ_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  set ℓ : ℝ → EuclideanSpace ℝ (Fin n) :=
    ⇑(AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
  set D : Set ℝ := ℓ ⁻¹' Ω
  have hD_conv : Convex ℝ D :=
    hΩ_conv.affine_preimage (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
  have hD_open : IsOpen D := hΩ_open.preimage (AffineMap.lineMap_continuous (R := ℝ))
  have hℓ : ∀ t : ℝ, HasDerivAt ℓ (y - x) t := fun _ ↦ AffineMap.hasDerivAt_lineMap
  have hFat : ∀ t ∈ D, ContDiffAt ℝ 2 F (ℓ t) := fun t ht ↦ hF.contDiffAt (hΩ_open.mem_nhds ht)
  have h₁ : ∀ t ∈ D, HasDerivAt (F ∘ ℓ) (fderiv ℝ F (ℓ t) (y - x)) t := fun t ht ↦
    ((hFat t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hℓ t)
  have h₂ : ∀ t ∈ D, HasDerivAt (fun s ↦ fderiv ℝ F (ℓ s) (y - x))
      (fderiv ℝ (fderiv ℝ F) (ℓ t) (y - x) (y - x)) t := fun t ht ↦
    ((hFat t ht).hasFDerivAt_fderiv_apply le_rfl (y - x)).comp_hasDerivAt t (hℓ t)
  have hcont : ContinuousOn (F ∘ ℓ) D := fun t ht ↦ (h₁ t ht).continuousAt.continuousWithinAt
  have hv_ne : (y - x).ofLp ≠ 0 := fun h0 ↦
    hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0)).symm
  have hsconv : StrictConvexOn ℝ D (F ∘ ℓ) := by
    refine strictConvexOn_of_deriv2_pos' hD_conv hcont fun t ht ↦ ?_
    have hev : deriv (F ∘ ℓ) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ F (ℓ s) (y - x) := by
      filter_upwards [hD_open.mem_nhds ht] with s hs using (h₁ s hs).deriv
    have hd2 : (deriv^[2] (F ∘ ℓ)) t = fderiv ℝ (fderiv ℝ F) (ℓ t) (y - x) (y - x) := by
      change deriv (deriv (F ∘ ℓ)) t = _
      rw [hev.deriv_eq, (h₂ t ht).deriv]
    have hquad := dotProduct_hessianMatrix_mulVec (hFat t ht) (y - x).ofLp
    rw [WithLp.toLp_ofLp] at hquad
    rw [hd2, ← hquad]
    exact (hH (ℓ t) ht).dotProduct_mulVec_pos hv_ne
  have h0 : (0 : ℝ) ∈ D := by simpa [D, ℓ] using hx
  have h1 : (1 : ℝ) ∈ D := by simpa [D, ℓ] using hy
  have hineq := hsconv.2 h0 h1 zero_ne_one ha hb hab
  simp only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add, mul_one, ℓ,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hineq
  rwa [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] at hineq

/-- If `F` is `C²` on an open convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)` with positive-definite
Hessian matrix everywhere on `Ω`, and `xStar ∈ Ω` satisfies `∇ F xStar = 0`, then
`F xStar < F y` for every `y ∈ Ω` with `y ≠ xStar`. -/
theorem lt_of_ne_of_gradient_eq_zero_of_posDef_hessianMatrix {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 F Ω) (hxStar : xStar ∈ Ω) (hcrit : ∇ F xStar = 0)
    (hH : ∀ x ∈ Ω, (hessianMatrix F x).PosDef) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Ω) (hne : y ≠ xStar) : F xStar < F y := by
  have hsconv := strictConvexOn_of_posDef_hessianMatrix hΩ_conv hΩ_open hF hH
  set ℓ : ℝ → EuclideanSpace ℝ (Fin n) :=
    ⇑(AffineMap.lineMap xStar y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
  set D : Set ℝ := ℓ ⁻¹' Ω
  have hℓ_inj : Function.Injective ℓ := AffineMap.lineMap_injective ℝ hne.symm
  have hg_sconv : StrictConvexOn ℝ D (F ∘ ℓ) := by
    refine ⟨hΩ_conv.affine_preimage (AffineMap.lineMap xStar y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)),
      fun u hu v hv huv a b ha hb hab ↦ ?_⟩
    have hmap : ℓ (a • u + b • v) = a • ℓ u + b • ℓ v := by
      ext k
      simp only [ℓ, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -xStar.ofLp k * hab
    simpa only [Function.comp_apply, hmap] using hsconv.2 hu hv (hℓ_inj.ne huv) ha hb hab
  have h0 : (0 : ℝ) ∈ D := by simpa [D, ℓ] using hxStar
  have h1 : (1 : ℝ) ∈ D := by simpa [D, ℓ] using hy
  have hF_diff : DifferentiableAt ℝ F xStar :=
    (hF.contDiffAt (hΩ_open.mem_nhds hxStar)).differentiableAt (by norm_num)
  have hg_deriv : HasDerivAt (F ∘ ℓ) 0 0 := by
    have hF0 : HasFDerivAt F
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ F xStar)) (ℓ 0) := by
      simpa [ℓ] using hF_diff.hasGradientAt.hasFDerivAt
    simpa [hcrit] using hF0.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  have hlt := hg_sconv.deriv_lt_slope h0 h1 zero_lt_one hg_deriv.differentiableAt
  rw [hg_deriv.deriv, slope_def_field] at hlt
  simpa only [Function.comp_apply, ℓ, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero,
    sub_zero, div_one, sub_pos] using hlt

/-- If `F` is `C²` on an open convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)` with positive-definite
Hessian matrix at every point of `Ω`, then any critical point `xStar ∈ Ω` with `∇ F xStar = 0` is
the unique global minimizer of `F` on `Ω`. -/
theorem isUniqueGlobalMinOn_of_gradient_eq_zero_of_posDef_hessianMatrix {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 F Ω) (hxStar : xStar ∈ Ω) (hcrit : ∇ F xStar = 0)
    (hH : ∀ x ∈ Ω, (hessianMatrix F x).PosDef) :
    IsMinOn F Ω xStar ∧ ∀ y ∈ Ω, F y ≤ F xStar → y = xStar := by
  refine ⟨fun y hy ↦ ?_, fun y hy hle ↦ ?_⟩
  · rcases eq_or_ne y xStar with rfl | hne
    · exact le_rfl
    · exact (lt_of_ne_of_gradient_eq_zero_of_posDef_hessianMatrix
        hΩ_conv hΩ_open hF hxStar hcrit hH hy hne).le
  · by_contra hne
    exact (lt_of_ne_of_gradient_eq_zero_of_posDef_hessianMatrix
      hΩ_conv hΩ_open hF hxStar hcrit hH hy hne).not_ge hle

end EuclideanSpace

/-! ### Partitions, secant lines, polygonal interpolants, and planar enclosed area -/

namespace PiecewiseLinear

section Partitions

/-- Extends `n` interior nodes `u : Fin n → ℝ` by fixed left and right endpoints `a` and `b` to a
full `(n + 2)`-node sequence `Fin (n + 2) → ℝ` with node `0` equal to `a` and node
`Fin.last (n + 1)` equal to `b`. -/
def extendPartition (a b : ℝ) {n : ℕ} (u : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases a (Fin.lastCases b u)

theorem extendPartition_def (a b : ℝ) {n : ℕ} (u : Fin n → ℝ) :
    extendPartition a b u = Fin.cases a (Fin.lastCases b u) := by rfl

@[simp, grind =]
theorem extendPartition_zero (a b : ℝ) {n : ℕ} (u : Fin n → ℝ) :
    extendPartition a b u 0 = a := by simp [extendPartition]

@[simp, grind =]
theorem extendPartition_last (a b : ℝ) {n : ℕ} (u : Fin n → ℝ) :
    extendPartition a b u (Fin.last (n + 1)) = b := by
  unfold extendPartition
  rw [← Fin.succ_last n, Fin.cases_succ, Fin.lastCases_last]

@[simp, grind =]
theorem extendPartition_castSucc_succ (a b : ℝ) {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    extendPartition a b u i.castSucc.succ = u i := by simp [extendPartition]

/-- Rewriting helper for `extendPartition` at `(i.succ).castSucc`. -/
@[grind =]
theorem extendPartition_succ_castSucc (a b : ℝ) {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    extendPartition a b u i.succ.castSucc = u i := by
  rw [← Fin.succ_castSucc, extendPartition_castSucc_succ]

/-- Extracts the `n` interior nodes `i ↦ x i.castSucc.succ` from `x : Fin (n + 2) → ℝ`. -/
def interiorNodes {n : ℕ} (x : Fin (n + 2) → ℝ) : Fin n → ℝ := fun i ↦ x i.castSucc.succ

theorem interiorNodes_def {n : ℕ} (x : Fin (n + 2) → ℝ) :
    interiorNodes x = fun i ↦ x i.castSucc.succ := by rfl

@[simp, grind =]
theorem interiorNodes_apply {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) :
    interiorNodes x i = x i.castSucc.succ := by rfl

@[simp, grind =]
theorem interiorNodes_extendPartition (a b : ℝ) {n : ℕ} (u : Fin n → ℝ) :
    interiorNodes (extendPartition a b u) = u := by ext; simp

/-- Extending the interior nodes of `x : Fin (n + 2) → ℝ` by `a` and `b` recovers `x` whenever
`x 0 = a` and `x (Fin.last (n + 1)) = b`. -/
theorem extendPartition_interiorNodes {n : ℕ} {a b : ℝ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = a) (hxl : x (Fin.last (n + 1)) = b) :
    extendPartition a b (interiorNodes x) = x := by
  ext j
  refine Fin.cases ?_ (fun k ↦ Fin.lastCases ?_ (fun _ ↦ ?_) k) j
  · exact (extendPartition_zero a b (interiorNodes x)).trans hx0.symm
  · rw [Fin.succ_last]
    exact (extendPartition_last a b (interiorNodes x)).trans hxl.symm
  · simp

/-- Continuous linear functional representing the Fréchet derivative of the `j`-th extended node
`u ↦ extendPartition a b u.ofLp j` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def extendPartitionCoordCLM {n : ℕ} (j : Fin (n + 2)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  Fin.cases 0 (Fin.lastCases 0 fun i ↦ EuclideanSpace.proj i) j

theorem extendPartitionCoordCLM_def {n : ℕ} (j : Fin (n + 2)) :
    extendPartitionCoordCLM j =
      Fin.cases 0 (Fin.lastCases 0 fun i ↦ EuclideanSpace.proj i) j := by rfl

@[simp, grind =]
theorem extendPartitionCoordCLM_zero {n : ℕ} :
    extendPartitionCoordCLM (0 : Fin (n + 2)) = 0 := by simp [extendPartitionCoordCLM]

@[simp, grind =]
theorem extendPartitionCoordCLM_last {n : ℕ} :
    extendPartitionCoordCLM (Fin.last (n + 1)) = 0 := by
  unfold extendPartitionCoordCLM
  rw [← Fin.succ_last n, Fin.cases_succ, Fin.lastCases_last]

@[simp, grind =]
theorem extendPartitionCoordCLM_castSucc_succ {n : ℕ} (i : Fin n) :
    extendPartitionCoordCLM i.castSucc.succ = EuclideanSpace.proj i := by
  simp [extendPartitionCoordCLM]

/-- Rewriting helper for `extendPartitionCoordCLM` at `(i.succ).castSucc`. -/
@[grind =]
theorem extendPartitionCoordCLM_succ_castSucc {n : ℕ} (i : Fin n) :
    extendPartitionCoordCLM i.succ.castSucc = EuclideanSpace.proj i := by
  rw [← Fin.succ_castSucc, extendPartitionCoordCLM_castSucc_succ]

@[simp, grind =]
theorem extendPartitionCoordCLM_apply_single {n : ℕ} (j : Fin (n + 2)) (i : Fin n) :
    extendPartitionCoordCLM j (EuclideanSpace.single i 1) =
      if j = i.castSucc.succ then 1 else 0 := by
  refine Fin.cases ?_ (fun k ↦ Fin.lastCases ?_ (fun _ ↦ ?_) k) j
  · simp [(Fin.succ_ne_zero _).symm]
  · rw [Fin.succ_last]
    have hne : Fin.last (n + 1) ≠ i.castSucc.succ := by
      rw [← Fin.succ_last n]
      exact Fin.succ_inj.not.mpr (Fin.castSucc_ne_last i).symm
    simp [hne]
  · rw [extendPartitionCoordCLM_castSucc_succ]
    simp only [Fin.succ_inj, Fin.castSucc_inj, EuclideanSpace.coe_proj, PiLp.single_apply, eq_comm]

/-- Each coordinate `u ↦ extendPartition a b u.ofLp j` is `C^∞` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_extendPartition_coord (a b : ℝ) {n : ℕ} (j : Fin (n + 2)) :
    ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin n) ↦ extendPartition a b u.ofLp j) := by
  refine Fin.cases ?_ (fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k) j
  · simpa using (contDiff_const : ContDiff ℝ ⊤ fun _ : EuclideanSpace ℝ (Fin n) ↦ a)
  · rw [Fin.succ_last]
    simpa using (contDiff_const : ContDiff ℝ ⊤ fun _ : EuclideanSpace ℝ (Fin n) ↦ b)
  · simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The `0`-th coordinate of `extendPartition a b u.ofLp` is constant with zero derivative. -/
theorem hasFDerivAt_extendPartition_zero (a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ extendPartition a b v.ofLp 0)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) u := by
  simpa using hasFDerivAt_const (𝕜 := ℝ) a u

/-- The last coordinate of `extendPartition a b u.ofLp` is constant with zero derivative. -/
theorem hasFDerivAt_extendPartition_last (a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ extendPartition a b v.ofLp (Fin.last (n + 1)))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) u := by
  simpa using hasFDerivAt_const (𝕜 := ℝ) b u

/-- The `(i + 1)`-st coordinate of `extendPartition a b u.ofLp` has derivative
`EuclideanSpace.proj i`. -/
theorem hasFDerivAt_extendPartition_castSucc_succ (a b : ℝ) {n : ℕ} (i : Fin n)
    (u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ extendPartition a b v.ofLp i.castSucc.succ)
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) u := by
  simpa using
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt

/-- Unified Fréchet derivative formula for `v ↦ extendPartition a b v.ofLp j` at `u`. -/
theorem hasFDerivAt_extendPartition_coord (a b : ℝ) {n : ℕ} (j : Fin (n + 2))
    (u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ extendPartition a b v.ofLp j)
      (extendPartitionCoordCLM j) u := by
  refine Fin.cases ?_ (fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k) j
  · rw [extendPartitionCoordCLM_zero]
    exact hasFDerivAt_extendPartition_zero a b u
  · rw [Fin.succ_last, extendPartitionCoordCLM_last]
    exact hasFDerivAt_extendPartition_last a b u
  · rw [extendPartitionCoordCLM_castSucc_succ]
    exact hasFDerivAt_extendPartition_castSucc_succ a b i u

/-- Coordinate partial derivative of `v ↦ extendPartition a b v.ofLp j`. -/
theorem partialDeriv_extendPartition_coord (a b : ℝ) {n : ℕ} (i : Fin n) (j : Fin (n + 2))
    (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.partialDeriv i
      (fun v : EuclideanSpace ℝ (Fin n) ↦ extendPartition a b v.ofLp j) u =
      if j = i.castSucc.succ then 1 else 0 := by
  rw [EuclideanSpace.partialDeriv_of_hasFDerivAt (hasFDerivAt_extendPartition_coord a b j u) i,
    extendPartitionCoordCLM_apply_single]

/-- The open convex domain `Ω = {u ∈ ℝⁿ | a = x₀ < x₁ < ⋯ < xₙ < xₙ₊₁ = b}` of strictly
increasing interior partition nodes on `[a, b]`. -/
def openPartitionDomain (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | StrictMono (extendPartition a b u.ofLp)}

theorem openPartitionDomain_def (n : ℕ) (a b : ℝ) :
    openPartitionDomain n a b = {u | StrictMono (extendPartition a b u.ofLp)} := by rfl

@[simp, grind =]
theorem mem_openPartitionDomain_iff {n : ℕ} {a b : ℝ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ openPartitionDomain n a b ↔ StrictMono (extendPartition a b u.ofLp) := by rfl

/-- Membership in `openPartitionDomain n a b` via positivity of consecutive subinterval steps. -/
theorem mem_openPartitionDomain_iff_forall_lt {n : ℕ} {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ openPartitionDomain n a b ↔
      ∀ i : Fin (n + 1),
        extendPartition a b u.ofLp i.castSucc < extendPartition a b u.ofLp i.succ := by
  rw [mem_openPartitionDomain_iff, Fin.strictMono_iff_lt_succ]

private lemma extendPartition_combo (a b : ℝ) {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    {s t : ℝ} (hst : s + t = 1) (j : Fin (n + 2)) :
    extendPartition a b (s • u + t • v).ofLp j =
      s * extendPartition a b u.ofLp j + t * extendPartition a b v.ofLp j := by
  refine Fin.cases ?_ (fun k ↦ Fin.lastCases ?_ (fun _ ↦ ?_) k) j
  · simp only [extendPartition_zero]; linear_combination -a * hst
  · rw [Fin.succ_last]; simp only [extendPartition_last]; linear_combination -b * hst
  · simp

/-- The domain `openPartitionDomain n a b` is convex in `EuclideanSpace ℝ (Fin n)` for every
`n : ℕ` and `a b : ℝ`. -/
theorem convex_openPartitionDomain (n : ℕ) (a b : ℝ) : Convex ℝ (openPartitionDomain n a b) := by
  intro u hu v hv s t hs ht hst j₁ j₂ hj
  rw [extendPartition_combo a b u v hst j₁, extendPartition_combo a b u v hst j₂]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · obtain rfl : t = 1 := by linarith
    simpa using hv hj
  · linarith [mul_lt_mul_of_pos_left (hu hj) hs_pos,
      mul_le_mul_of_nonneg_left (hv hj).le ht]

/-- The domain `openPartitionDomain n a b` is open in `EuclideanSpace ℝ (Fin n)` for every `n : ℕ`
and `a b : ℝ`. -/
theorem isOpen_openPartitionDomain (n : ℕ) (a b : ℝ) : IsOpen (openPartitionDomain n a b) := by
  have heq : openPartitionDomain n a b = ⋂ i : Fin (n + 1),
      {u | extendPartition a b u.ofLp i.castSucc < extendPartition a b u.ofLp i.succ} := by
    ext u; rw [mem_openPartitionDomain_iff_forall_lt, Set.mem_iInter]; rfl
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (contDiff_extendPartition_coord a b i.castSucc).continuous
      (contDiff_extendPartition_coord a b i.succ).continuous

/-- If `openPartitionDomain n a b` contains a point, then `a < b`. -/
theorem lt_of_mem_openPartitionDomain {n : ℕ} {a b : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ openPartitionDomain n a b) : a < b := by
  simpa using hu (show (0 : Fin (n + 2)) < Fin.last (n + 1) by simp [Fin.lt_def])

/-- Every consecutive subinterval length in `openPartitionDomain n a b` is strictly positive. -/
theorem sub_pos_of_mem_openPartitionDomain {n : ℕ} {a b : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ openPartitionDomain n a b) (i : Fin (n + 1)) :
    0 < extendPartition a b u.ofLp i.succ - extendPartition a b u.ofLp i.castSucc :=
  sub_pos.mpr (hu i.castSucc_lt_succ)

/-- Every interior node of `u ∈ openPartitionDomain n a b` lies strictly between `a` and `b`. -/
theorem mem_Ioo_of_mem_openPartitionDomain {n : ℕ} {a b : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ openPartitionDomain n a b) (i : Fin n) : u.ofLp i ∈ Set.Ioo a b := by
  have hl : i.castSucc.succ < Fin.last (n + 1) :=
    (Fin.succ_last n) ▸ Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i)
  exact ⟨by simpa using hu (Fin.succ_pos i.castSucc), by simpa using hu hl⟩

/-- Explicit inequality characterization of `openPartitionDomain 1 a b` (`a < u₀ < b`). -/
theorem mem_openPartitionDomain_one_iff {a b : ℝ} {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ openPartitionDomain 1 a b ↔ a < u.ofLp 0 ∧ u.ofLp 0 < b := by
  rw [mem_openPartitionDomain_iff_forall_lt, Fin.forall_fin_two,
    show extendPartition a b u.ofLp (0 : Fin 2).castSucc = a from extendPartition_zero a b u.ofLp,
    show extendPartition a b u.ofLp (0 : Fin 2).succ = u.ofLp 0 from
      extendPartition_castSucc_succ a b u.ofLp 0,
    show extendPartition a b u.ofLp (1 : Fin 2).castSucc = u.ofLp 0 from
      extendPartition_castSucc_succ a b u.ofLp 0,
    show extendPartition a b u.ofLp (1 : Fin 2).succ = b from extendPartition_last a b u.ofLp]

/-- Explicit inequality characterization of `openPartitionDomain 2 a b` (`a < u₀ < u₁ < b`). -/
theorem mem_openPartitionDomain_two_iff {a b : ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ openPartitionDomain 2 a b ↔
      a < u.ofLp 0 ∧ u.ofLp 0 < u.ofLp 1 ∧ u.ofLp 1 < b := by
  rw [mem_openPartitionDomain_iff_forall_lt, Fin.forall_fin_succ, Fin.forall_fin_two,
    show extendPartition a b u.ofLp (0 : Fin 3).castSucc = a from extendPartition_zero a b u.ofLp,
    show extendPartition a b u.ofLp (0 : Fin 3).succ = u.ofLp 0 from
      extendPartition_castSucc_succ a b u.ofLp 0,
    show extendPartition a b u.ofLp (0 : Fin 2).succ.castSucc = u.ofLp 0 from
      extendPartition_castSucc_succ a b u.ofLp 0,
    show extendPartition a b u.ofLp (0 : Fin 2).succ.succ = u.ofLp 1 from
      extendPartition_castSucc_succ a b u.ofLp 1,
    show extendPartition a b u.ofLp (1 : Fin 2).succ.castSucc = u.ofLp 1 from
      extendPartition_castSucc_succ a b u.ofLp 1,
    show extendPartition a b u.ofLp (1 : Fin 2).succ.succ = b from extendPartition_last a b u.ofLp]

/-- If `x : Fin (n + 2) → ℝ` is strictly monotone with `x 0 = a` and `x (Fin.last (n + 1)) = b`,
then its interior node vector belongs to `openPartitionDomain n a b`. -/
theorem interiorNodes_toLp_mem_openPartitionDomain {n : ℕ} {a b : ℝ} {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = a) (hxl : x (Fin.last (n + 1)) = b) (hx : StrictMono x) :
    WithLp.toLp 2 (interiorNodes x) ∈ openPartitionDomain n a b := by
  rwa [mem_openPartitionDomain_iff, WithLp.ofLp_toLp, extendPartition_interiorNodes hx0 hxl]

end Partitions

section SecantAndPolygonal

/-- The secant affine line `ℓ_{p,q}(x) = f(p) + ((f(q) - f(p)) / (q - p)) (x - p)` passing through
`(p, f(p))` and `(q, f(q))` when `p ≠ q`. -/
noncomputable def secantLine (f : ℝ → ℝ) (p q x : ℝ) : ℝ :=
  f p + (f q - f p) / (q - p) * (x - p)

theorem secantLine_def (f : ℝ → ℝ) (p q x : ℝ) :
    secantLine f p q x = f p + (f q - f p) / (q - p) * (x - p) := by rfl

@[simp, grind =]
theorem secantLine_left (f : ℝ → ℝ) (p q : ℝ) : secantLine f p q p = f p := by simp [secantLine]

/-- At the right endpoint `q`, `secantLine f p q q = f q` whenever `p ≠ q`. -/
theorem secantLine_right {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≠ q) : secantLine f p q q = f q := by
  have hsub : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  rw [secantLine_def, div_mul_cancel₀ _ hsub]
  ring

/-- Any affine function `g(x) = m x + c` matching `f` at two distinct points `p ≠ q` coincides
everywhere with `secantLine f p q`. -/
theorem eq_secantLine_of_affine {f g : ℝ → ℝ} {p q m c : ℝ} (hpq : p ≠ q)
    (hp : g p = f p) (hq : g q = f q) (haff : ∀ x, g x = m * x + c) (x : ℝ) :
    g x = secantLine f p q x := by
  have hsub : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  rw [haff x, secantLine_def, hp.symm.trans (haff p), hq.symm.trans (haff q)]
  field_simp [hsub]
  ring

/-- `secantLine f p q` is continuous on `ℝ`. -/
theorem continuous_secantLine (f : ℝ → ℝ) (p q : ℝ) : Continuous (secantLine f p q) := by
  unfold secantLine
  fun_prop

/-- `secantLine f p q` is continuous on every subset `s ⊆ ℝ`. -/
theorem continuousOn_secantLine (f : ℝ → ℝ) (p q : ℝ) (s : Set ℝ) :
    ContinuousOn (secantLine f p q) s :=
  (continuous_secantLine f p q).continuousOn

/-- Trapezoidal formula for the integral of `secantLine f p q` over `[p, q]` when `p < q`. -/
theorem integral_secantLine {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q) :
    (∫ x in p..q, secantLine f p q x) = (f p + f q) / 2 * (q - p) := by
  let F : ℝ → ℝ := fun x ↦ f p * (x - p) + (f q - f p) / (q - p) * ((x - p) ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.uIcc p q, HasDerivAt F (secantLine f p q x) x := by
    intro x _
    have hsub : HasDerivAt (fun y : ℝ ↦ y - p) 1 x := (hasDerivAt_id x).sub_const p
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - p) ^ 2 / 2) (x - p) x := by
      simpa [pow_one] using (hsub.pow 2).div_const 2
    exact ((hsub.const_mul (f p)).fun_add
      (hsq.const_mul ((f q - f p) / (q - p)))).congr_deriv (by rw [secantLine_def]; ring)
  have hint : IntervalIntegrable (secantLine f p q) volume p q :=
    (continuous_secantLine f p q).intervalIntegrable p q
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
  dsimp only [F]
  field_simp [hne]
  ring

/-- A function `f` that is convex on `s` lies below its secant line `secantLine f p q` at every
point of `[p, q]` whenever `p, q ∈ s` and `p < q`. -/
theorem le_secantLine_of_convexOn {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {p q : ℝ} (hp : p ∈ s) (hq : q ∈ s) (hpq : p < q) {x : ℝ} (hx : x ∈ Set.Icc p q) :
    f x ≤ secantLine f p q x := by
  have hsub_pos : 0 < q - p := sub_pos.mpr hpq
  have hsub_ne : q - p ≠ 0 := hsub_pos.ne'
  let t : ℝ := (x - p) / (q - p)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hsub_pos.le
  have ht1 : 0 ≤ 1 - t := by
    have hqx : 0 ≤ (q - x) / (q - p) := div_nonneg (sub_nonneg.mpr hx.2) hsub_pos.le
    have hteq : 1 - t = (q - x) / (q - p) := by dsimp only [t]; field_simp [hsub_ne]; ring
    rwa [hteq]
  have hcomb : (1 - t) • p + t • q = x := by simp only [smul_eq_mul, t]; field_simp [hsub_ne]; ring
  have hineq := hf.2 hp hq ht1 ht0 (by ring)
  rw [hcomb] at hineq
  calc
    f x ≤ (1 - t) * f p + t * f q := by simpa only [smul_eq_mul] using hineq
    _ = secantLine f p q x := by simp only [secantLine_def, t]; ring

/-- The inscribed polygonal interpolant of `f : ℝ → ℝ` through `s : Fin (N + 1) → ℝ`: constant
`f (s 0)` on `(-∞, s 0]`, equal to `secantLine f (s i.castSucc) (s i.succ)` on each cell
`(s i.castSucc, s i.succ]`, and constant `f (s (Fin.last N))` elsewhere. -/
noncomputable def polygonalInterpolant (f : ℝ → ℝ) {N : ℕ} (s : Fin (N + 1) → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ≤ s 0 then f (s 0)
    else if h : ∃ i : Fin N, x ∈ Set.Ioc (s i.castSucc) (s i.succ) then
      secantLine f (s (Classical.choose h).castSucc) (s (Classical.choose h).succ) x
    else f (s (Fin.last N))

theorem polygonalInterpolant_def (f : ℝ → ℝ) {N : ℕ} (s : Fin (N + 1) → ℝ) (x : ℝ) :
    polygonalInterpolant f s x = by
      classical
      exact if x ≤ s 0 then f (s 0)
        else if h : ∃ i : Fin N, x ∈ Set.Ioc (s i.castSucc) (s i.succ) then
          secantLine f (s (Classical.choose h).castSucc) (s (Classical.choose h).succ) x
        else f (s (Fin.last N)) := by rfl

private lemma polygonalInterpolant_eq_secantLine_of_mem_Ioc {f : ℝ → ℝ} {N : ℕ}
    {s : Fin (N + 1) → ℝ} (hs : StrictMono s) (i : Fin N) {x : ℝ}
    (hx : x ∈ Set.Ioc (s i.castSucc) (s i.succ)) :
    polygonalInterpolant f s x = secantLine f (s i.castSucc) (s i.succ) x := by
  classical
  have hnot_le : ¬ x ≤ s 0 := not_le.mpr ((hs.monotone (Fin.zero_le i.castSucc)).trans_lt hx.1)
  have hex : ∃ m : Fin N, x ∈ Set.Ioc (s m.castSucc) (s m.succ) := ⟨i, hx⟩
  have huniq : ∀ m : Fin N, x ∈ Set.Ioc (s m.castSucc) (s m.succ) → m = i := fun m hm ↦ by
    rcases lt_trichotomy m i with hmi | rfl | him
    · exact False.elim ((hm.2.trans (hs.monotone (Fin.succ_le_castSucc_iff.mpr hmi))).not_gt hx.1)
    · rfl
    · exact False.elim ((hx.2.trans (hs.monotone (Fin.succ_le_castSucc_iff.mpr him))).not_gt hm.1)
  rw [polygonalInterpolant_def, ite_eq_right hnot_le, dite_eq_left hex,
    huniq _ (Classical.choose_spec hex)]

/-- On each closed subinterval `[s i.castSucc, s i.succ]` of a strictly increasing node sequence
`s`, `polygonalInterpolant f s` coincides with `secantLine f (s i.castSucc) (s i.succ)`. -/
theorem polygonalInterpolant_eq_secantLine_of_mem_Icc {f : ℝ → ℝ} {N : ℕ}
    {s : Fin (N + 1) → ℝ} (hs : StrictMono s) (i : Fin N) {x : ℝ}
    (hx : x ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    polygonalInterpolant f s x = secantLine f (s i.castSucc) (s i.succ) x := by
  classical
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [secantLine_left]
    cases N with
    | zero => exact i.elim0
    | succ M =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [Fin.castSucc_zero, polygonalInterpolant_def, ite_eq_left le_rfl]
      · have hlt : s j.castSucc.castSucc < s j.castSucc.succ := hs j.castSucc.castSucc_lt_succ
        rw [show s j.succ.castSucc = s j.castSucc.succ by rw [Fin.succ_castSucc],
          polygonalInterpolant_eq_secantLine_of_mem_Ioc hs j.castSucc ⟨hlt, le_rfl⟩,
          secantLine_right hlt.ne]
  · exact polygonalInterpolant_eq_secantLine_of_mem_Ioc hs i ⟨hgt, hx.2⟩

/-- At every node `s j` of a strictly increasing sequence `s`, `polygonalInterpolant f s (s j)`
takes the exact nodal value `f (s j)`. -/
@[simp]
theorem polygonalInterpolant_node {f : ℝ → ℝ} {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hs : StrictMono s) (j : Fin (N + 1)) : polygonalInterpolant f s (s j) = f (s j) := by
  classical
  cases N with
  | zero =>
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [polygonalInterpolant_def, ite_eq_left le_rfl]
  | succ M =>
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have hlt : s (Fin.last M).castSucc < s (Fin.last M).succ := hs (Fin.last M).castSucc_lt_succ
      rw [← Fin.succ_last M,
        polygonalInterpolant_eq_secantLine_of_mem_Icc hs (Fin.last M) ⟨hlt.le, le_rfl⟩,
        secantLine_right hlt.ne]
    · have hlt : s k.castSucc < s k.succ := hs k.castSucc_lt_succ
      rw [polygonalInterpolant_eq_secantLine_of_mem_Icc hs k ⟨le_rfl, hlt.le⟩, secantLine_left]

/-- For `0 < N` and `StrictMono s`, `polygonalInterpolant f s` satisfies
`TauCeti.IsPolygonalOnInterval` on `[s 0, s (Fin.last N)]`. -/
theorem isPolygonalOnInterval_polygonalInterpolant {f : ℝ → ℝ} {N : ℕ}
    {s : Fin (N + 1) → ℝ} (hN : 0 < N) (hs : StrictMono s) :
    TauCeti.IsPolygonalOnInterval (polygonalInterpolant f s) (s 0) (s (Fin.last N)) := by
  refine ⟨N, hN, s, hs, rfl, rfl, fun i t ht ↦ ?_⟩
  rw [polygonalInterpolant_eq_secantLine_of_mem_Icc hs i ht,
    polygonalInterpolant_node hs i.castSucc, polygonalInterpolant_node hs i.succ,
    secantLine_def, smul_eq_mul]
  ring

/-- For any strictly increasing node sequence `s : Fin (N + 1) → ℝ`, `polygonalInterpolant f s` is
continuous on `[s 0, s (Fin.last N)]`. -/
theorem continuousOn_polygonalInterpolant {f : ℝ → ℝ} {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hs : StrictMono s) :
    ContinuousOn (polygonalInterpolant f s) (Set.Icc (s 0) (s (Fin.last N))) := by
  cases N with
  | zero =>
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, Set.Icc_self]
    exact continuousOn_singleton _ _
  | succ M =>
    simpa only [Set.uIcc_of_le (hs.monotone (Fin.zero_le _))] using
      (isPolygonalOnInterval_polygonalInterpolant (f := f) (Nat.succ_pos M)
        hs).absolutelyContinuousOnInterval.continuousOn

end SecantAndPolygonal

section EnclosedArea

/-- The planar area enclosed between the graphs of `f` and `g` over `[p, q]`, defined as the
Lebesgue integral `∫ x in Set.Icc p q, |f x - g x|`. -/
noncomputable def enclosedArea (f g : ℝ → ℝ) (p q : ℝ) : ℝ :=
  ∫ x in Set.Icc p q, |f x - g x|

theorem enclosedArea_def (f g : ℝ → ℝ) (p q : ℝ) :
    enclosedArea f g p q = ∫ x in Set.Icc p q, |f x - g x| := by rfl

/-- Symmetry of `enclosedArea` in the two functions `f` and `g`. -/
theorem enclosedArea_comm (f g : ℝ → ℝ) (p q : ℝ) :
    enclosedArea f g p q = enclosedArea g f p q := by simp only [enclosedArea_def, abs_sub_comm]

/-- Nonnegativity of `enclosedArea f g p q`. -/
theorem enclosedArea_nonneg (f g : ℝ → ℝ) (p q : ℝ) : 0 ≤ enclosedArea f g p q :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- For `p ≤ q`, `enclosedArea f g p q` coincides with the oriented interval integral
`∫ x in p..q, |f x - g x|`. -/
theorem enclosedArea_eq_intervalIntegral {f g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) :
    enclosedArea f g p q = ∫ x in p..q, |f x - g x| := by
  rw [enclosedArea_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hpq]

/-- When `p ≤ q`, `f` and `g` are continuous on `[p, q]`, and `f ≤ g` on `[p, q]`, the enclosed
area equals `(∫ x in p..q, g x) - ∫ x in p..q, f x`. -/
theorem enclosedArea_eq_intervalIntegral_sub_of_le {f g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hf : ContinuousOn f (Set.Icc p q)) (hg : ContinuousOn g (Set.Icc p q))
    (hfg : ∀ x ∈ Set.Icc p q, f x ≤ g x) :
    enclosedArea f g p q = (∫ x in p..q, g x) - ∫ x in p..q, f x := by
  rw [enclosedArea_eq_intervalIntegral hpq]
  have hcongr : ∫ x in p..q, |f x - g x| = ∫ x in p..q, (g x - f x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hpq] at hx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hfg x hx))]
  rw [hcongr]
  exact intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc hpq)
    (hf.intervalIntegrable_of_Icc hpq)

/-- When `p ≤ q`, `f` and `g` are continuous on `[p, q]`, and one graph lies weakly above the
other throughout `[p, q]`, the enclosed area equals `|(∫ x in p..q, g x) - ∫ x in p..q, f x|`. -/
theorem enclosedArea_eq_abs_intervalIntegral_sub {f g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hf : ContinuousOn f (Set.Icc p q)) (hg : ContinuousOn g (Set.Icc p q))
    (hord : (∀ x ∈ Set.Icc p q, f x ≤ g x) ∨ (∀ x ∈ Set.Icc p q, g x ≤ f x)) :
    enclosedArea f g p q = |(∫ x in p..q, g x) - ∫ x in p..q, f x| := by
  have hfi : IntervalIntegrable f volume p q := hf.intervalIntegrable_of_Icc hpq
  have hgi : IntervalIntegrable g volume p q := hg.intervalIntegrable_of_Icc hpq
  rcases hord with hfg | hgf
  · rw [enclosedArea_eq_intervalIntegral_sub_of_le hpq hf hg hfg]
    have hle : (∫ x in p..q, f x) ≤ ∫ x in p..q, g x :=
      intervalIntegral.integral_mono_on hpq hfi hgi hfg
    exact (abs_of_nonneg (sub_nonneg.mpr hle)).symm
  · rw [enclosedArea_comm, enclosedArea_eq_intervalIntegral_sub_of_le hpq hg hf hgf]
    have hle : (∫ x in p..q, g x) ≤ ∫ x in p..q, f x :=
      intervalIntegral.integral_mono_on hpq hgi hfi hgf
    rw [abs_sub_comm]
    exact (abs_of_nonneg (sub_nonneg.mpr hle)).symm

/-- Two-dimensional planar Lebesgue measure bridge: for continuous functions `f, g` on `[p, q]`
with `p ≤ q`, the planar Lebesgue measure of the open region between `min f g` and `max f g` over
`[p, q]` equals `enclosedArea f g p q`. -/
theorem volume_real_regionBetween_min_max_eq_enclosedArea {f g : ℝ → ℝ} {p q : ℝ}
    (hpq : p ≤ q) (hf : ContinuousOn f (Set.Icc p q)) (hg : ContinuousOn g (Set.Icc p q)) :
    (MeasureTheory.volume.prod MeasureTheory.volume).real
      (regionBetween (fun x ↦ min (f x) (g x)) (fun x ↦ max (f x) (g x)) (Set.Icc p q)) =
      enclosedArea f g p q := by
  have hmin_int : IntegrableOn (fun x ↦ min (f x) (g x)) (Set.Icc p q) volume :=
    (hf.inf hg).integrableOn_Icc
  have hmax_int : IntegrableOn (fun x ↦ max (f x) (g x)) (Set.Icc p q) volume :=
    (hf.sup hg).integrableOn_Icc
  have hdiff : ((fun x ↦ max (f x) (g x)) - fun x ↦ min (f x) (g x)) = fun x ↦ |f x - g x| := by
    ext x
    rcases le_total (f x) (g x) with hle | hle
    · simp [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    · simp [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [Measure.real_def,
    volume_regionBetween_eq_integral hmin_int hmax_int measurableSet_Icc (fun _ _ ↦ min_le_max),
    hdiff, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hpq fun _ _ ↦ abs_nonneg _),
    ← enclosedArea_eq_intervalIntegral hpq]

/-- The area enclosed between `f` and its secant line `secantLine f p q` over `[p, q]`. -/
noncomputable def secantArea (f : ℝ → ℝ) (p q : ℝ) : ℝ :=
  enclosedArea f (secantLine f p q) p q

theorem secantArea_def (f : ℝ → ℝ) (p q : ℝ) :
    secantArea f p q = enclosedArea f (secantLine f p q) p q := by rfl

/-- For a function `f` that is convex on `s` and continuous on `[p, q]` with `p, q ∈ s` and
`p < q`, `secantArea f p q` equals `(f p + f q) / 2 * (q - p) - ∫ x in p..q, f x`. -/
theorem secantArea_eq_sub_integral_of_convexOn {f : ℝ → ℝ} {s : Set ℝ} (hf_conv : ConvexOn ℝ s f)
    {p q : ℝ} (hp : p ∈ s) (hq : q ∈ s) (hpq : p < q) (hf_cont : ContinuousOn f (Set.Icc p q)) :
    secantArea f p q = (f p + f q) / 2 * (q - p) - ∫ x in p..q, f x := by
  rw [secantArea_def,
    enclosedArea_eq_intervalIntegral_sub_of_le hpq.le hf_cont
      (continuousOn_secantLine f p q (Set.Icc p q))
      (fun x hx ↦ le_secantLine_of_convexOn hf_conv hp hq hpq hx),
    integral_secantLine hpq]

/-- The total area enclosed between `f` and its inscribed polygonal interpolant along a full
`(n + 2)`-node partition `x : Fin (n + 2) → ℝ` over `[x 0, x (Fin.last (n + 1))]`. -/
noncomputable def polygonalArea (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ) : ℝ :=
  enclosedArea f (polygonalInterpolant f x) (x 0) (x (Fin.last (n + 1)))

theorem polygonalArea_def (f : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ) :
    polygonalArea f x =
      enclosedArea f (polygonalInterpolant f x) (x 0) (x (Fin.last (n + 1))) := by rfl

/-- The enclosed polygonal deviation area on `[a, b]` viewed as a function of the interior node
vector `u : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def interiorPolygonalArea (f : ℝ → ℝ) (a b : ℝ) {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  polygonalArea f (extendPartition a b u.ofLp)

theorem interiorPolygonalArea_def (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    interiorPolygonalArea f a b u = polygonalArea f (extendPartition a b u.ofLp) := by rfl

@[simp, grind =]
theorem interiorPolygonalArea_apply (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    interiorPolygonalArea f a b u = polygonalArea f (extendPartition a b u.ofLp) := by rfl

/-- Bridge between `polygonalArea` on a full `(n + 2)`-node tuple `x` with endpoints `a` and `b`
and `interiorPolygonalArea` at `WithLp.toLp 2 (interiorNodes x)`. -/
theorem polygonalArea_eq_interiorPolygonalArea (f : ℝ → ℝ) {n : ℕ} {a b : ℝ}
    {x : Fin (n + 2) → ℝ} (hx0 : x 0 = a) (hxl : x (Fin.last (n + 1)) = b) :
    polygonalArea f x =
      interiorPolygonalArea f a b (WithLp.toLp 2 (interiorNodes x)) := by
  rw [interiorPolygonalArea_apply, WithLp.ofLp_toLp, extendPartition_interiorNodes hx0 hxl]

private lemma intervalIntegral_eq_sum_fin {φ : ℝ → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Monotone s) (hφ : ContinuousOn φ (Set.Icc (s 0) (s (Fin.last m)))) :
    (∫ t in (s 0)..(s (Fin.last m)), φ t) =
      ∑ i : Fin m, ∫ t in (s i.castSucc)..(s i.succ), φ t := by
  induction m with
  | zero => simp [show Fin.last 0 = (0 : Fin 1) from rfl]
  | succ k ih =>
    have hsub : Set.Icc (s 0) (s (Fin.last k).castSucc) ⊆ Set.Icc (s 0) (s (Fin.last (k + 1))) :=
      Set.Icc_subset_Icc_right (hs (Fin.le_last _))
    have hsub_r : Set.Icc (s (Fin.last k).castSucc) (s (Fin.last (k + 1))) ⊆
        Set.Icc (s 0) (s (Fin.last (k + 1))) := Set.Icc_subset_Icc_left (hs (Fin.zero_le _))
    have hi1 : IntervalIntegrable φ volume (s 0) (s (Fin.last k).castSucc) :=
      (hφ.mono hsub).intervalIntegrable_of_Icc (hs (Fin.zero_le _))
    have hi2 : IntervalIntegrable φ volume (s (Fin.last k).castSucc) (s (Fin.last (k + 1))) :=
      (hφ.mono hsub_r).intervalIntegrable_of_Icc (hs (Fin.le_last _))
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [← ih (s := fun j ↦ s j.castSucc)
      (fun _ _ hij ↦ hs (Fin.castSucc_le_castSucc_iff.mpr hij)) (hφ.mono hsub)]
    simpa only [Fin.castSucc_zero, Fin.succ_last] using
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm

/-- Subdivision additivity: for a strictly increasing partition `x : Fin (n + 2) → ℝ` and a
function `f` continuous on `[x 0, x (Fin.last (n + 1))]`, `polygonalArea f x` decomposes as the
sum of the subinterval secant areas `secantArea f (x i.castSucc) (x i.succ)`. -/
theorem polygonalArea_eq_sum_secantArea {f : ℝ → ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : StrictMono x) (hf : ContinuousOn f (Set.Icc (x 0) (x (Fin.last (n + 1))))) :
    polygonalArea f x = ∑ i : Fin (n + 1), secantArea f (x i.castSucc) (x i.succ) := by
  have hle : x 0 ≤ x (Fin.last (n + 1)) := hx.monotone (Fin.zero_le _)
  have hcont : ContinuousOn (fun t ↦ |f t - polygonalInterpolant f x t|)
      (Set.Icc (x 0) (x (Fin.last (n + 1)))) :=
    (hf.sub (continuousOn_polygonalInterpolant hx)).abs
  rw [polygonalArea_def, enclosedArea_eq_intervalIntegral hle,
    intervalIntegral_eq_sum_fin hx.monotone hcont]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcell_le : x i.castSucc ≤ x i.succ := (hx i.castSucc_lt_succ).le
  rw [secantArea_def, enclosedArea_eq_intervalIntegral hcell_le]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hcell_le] at ht
  rw [polygonalInterpolant_eq_secantLine_of_mem_Icc hx i ht]

/-- Subdivision additivity for `interiorPolygonalArea`: for `u ∈ openPartitionDomain n a b` and `f`
continuous on `[a, b]`, `interiorPolygonalArea f a b u` equals the sum of `secantArea` over the
`n + 1` consecutive partition cells. -/
theorem interiorPolygonalArea_eq_sum_secantArea {f : ℝ → ℝ} {n : ℕ} {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ openPartitionDomain n a b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    interiorPolygonalArea f a b u =
      ∑ i : Fin (n + 1),
        secantArea f (extendPartition a b u.ofLp i.castSucc)
          (extendPartition a b u.ofLp i.succ) := by
  rw [interiorPolygonalArea_apply]
  refine polygonalArea_eq_sum_secantArea (mem_openPartitionDomain_iff.mp hu) ?_
  simpa only [extendPartition_zero, extendPartition_last] using hf

end EnclosedArea

end PiecewiseLinear

end Papers.arxiv_2607_24828
