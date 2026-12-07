module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Leventidis, Evangelos Melas, "A
   Differential-Geometric Framework for Risk-Optimal Asset Reallocation", arXiv:2609.22459v1,
   https://arxiv.org/abs/2609.22459v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import Papers.arxiv_2609_22459.LengthAndGeodesics
public import Papers.arxiv_2609_22459.MarkowitzAndFlow
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Geometry.Manifold.Riemannian.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Flatness of Constant Market Risk Metrics and Straight-Line Optimality

This module formalizes Section 4.1 (Proposition 1, `\label{prop:flat}`) and the quadratic
transaction-cost flatness observation of Section 8 of `paper.tex`
(`arXiv:2609.22459`), proved under standard Lean axioms.

For any constant symmetric positive-definite matrix $g_0$ on an open set $U \subseteq \mathbb{R}^d$,
`TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) ...)` is smoothly Riemannian
isometric via $u \mapsto g_0^{1/2} u$ to the open set $g_0^{1/2}(U) \subseteq \mathbb{R}^d$ (convex
when $U$ is convex), has vanishing Christoffel symbols and Riemann, Ricci, scalar, sectional, and
Gaussian curvatures, and—when $U$ is convex—has affine segments as its unique geodesics and
length/energy minimizers. Specializing to `simplexMarketOnlyMetric` yields Proposition 1, together
with flatness and straight-line optimality for the $\kappa = 0$ market–Fisher, $\kappa = \eta = 0$
endogenous, and $\kappa = 0$ quadratic transaction-cost ($\Sigma + \Lambda$) metrics.

## Main declarations

* `Papers.«arxiv-2609.22459».constMatrixSqrtCLE`, `Papers.«arxiv-2609.22459».constMatrixImageOpens`,
  `Papers.«arxiv-2609.22459».constMatrixOpenIsometry`: square-root linear equivalence $g_0^{1/2}$
  and `TauCeti.RiemannianIsometry` onto a (convex) open subset of Euclidean space.
* `Papers.«arxiv-2609.22459».christoffelSymbol_constMatrixOpen_eq_zero`,
  `Papers.«arxiv-2609.22459».curvatureTensor_constMatrixOpen_eq_zero`,
  `Papers.«arxiv-2609.22459».gaussianCurvature_constMatrixOpen_eq_zero`: complete flatness.
* `Papers.«arxiv-2609.22459».affineOpenCurve`,
  `Papers.«arxiv-2609.22459».isGeodesicCurveOn_constMatrixOpen_iff_affine`,
  `Papers.«arxiv-2609.22459».dist_constMatrixOpen_eq`,
  `Papers.«arxiv-2609.22459».transitionEnergy_affineOpenCurve_lt_of_ne`,
  `Papers.«arxiv-2609.22459».transitionRisk_affineOpenCurve_le`,
  `Papers.«arxiv-2609.22459».transitionRisk_affineOpenCurve_lt_of_constSpeed_of_ne`: affine
  geodesics, Riemannian distance, quadratic energy completion, and strict optimality.
* `Papers.«arxiv-2609.22459».directSimplexPoint`, `Papers.«arxiv-2609.22459».directSimplexCurve`,
  `Papers.«arxiv-2609.22459».prop_flat_christoffel_zero`,
  `Papers.«arxiv-2609.22459».prop_flat_curvature_zero`,
  `Papers.«arxiv-2609.22459».prop_flat_gaussianCurvature_zero`,
  `Papers.«arxiv-2609.22459».prop_flat_geodesic_iff_directPath`,
  `Papers.«arxiv-2609.22459».prop_flat_transitionRisk_directPath_eq`,
  `Papers.«arxiv-2609.22459».prop_flat_directPath_optimal`,
  `Papers.«arxiv-2609.22459».prop_flat_directPath_unique_constSpeed`: Proposition 1 and
  zero-concentration / quadratic transaction-cost reductions.

## Source correspondence

* `paper.tex`, §4.1 Proposition 1 (`\label{prop:flat}`,
  lines 343–365) and §8 (`Transaction costs`, lines 677–680).
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix MatrixOrder TauCeti Topology

namespace Papers.arxiv_2609_22459

/-! ### 1. Euclidean Isometry & Flatness of Constant SPD Matrix Metrics -/

section ConstMatrixIsometryAndCurvature

/-- The matrix square root `CFC.sqrt g₀` of a positive-definite matrix has nonzero determinant. -/
theorem det_cfc_sqrt_ne_zero {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef) :
    (CFC.sqrt g₀).det ≠ 0 := by
  intro h0
  have hpos := hg₀.det_pos
  rw [← CFC.sqrt_mul_sqrt_self g₀ hg₀.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The symmetric positive-definite square root $g_0^{1/2}$ as a continuous linear equivalence on
`EuclideanSpace ℝ (Fin d)`. -/
def constMatrixSqrtCLE {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (CFC.sqrt g₀).toEuclideanCLE (det_cfc_sqrt_ne_zero hg₀)

/-- Definitional unfolding of `constMatrixSqrtCLE`. -/
theorem constMatrixSqrtCLE_def {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef) :
    constMatrixSqrtCLE hg₀ = (CFC.sqrt g₀).toEuclideanCLE (det_cfc_sqrt_ne_zero hg₀) := by rfl

/-- Evaluation of `constMatrixSqrtCLE hg₀` via `(CFC.sqrt g₀).toEuclideanLin`. -/
theorem constMatrixSqrtCLE_apply {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    constMatrixSqrtCLE hg₀ v = (CFC.sqrt g₀).toEuclideanLin v := by
  rw [constMatrixSqrtCLE_def, Matrix.toEuclideanCLE_apply]

/-- Evaluation of `(constMatrixSqrtCLE hg₀).symm` via `(CFC.sqrt g₀)⁻¹.toEuclideanLin`. -/
theorem constMatrixSqrtCLE_symm_apply {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    (constMatrixSqrtCLE hg₀).symm v = (CFC.sqrt g₀)⁻¹.toEuclideanLin v := by
  rw [constMatrixSqrtCLE_def, Matrix.toEuclideanCLE_symm_apply]

/-- `constMatrixSqrtCLE hg₀` pulls back the Euclidean inner product to `matrixBilinearForm g₀`. -/
theorem inner_constMatrixSqrtCLE {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef)
    (v w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (constMatrixSqrtCLE hg₀ v) (constMatrixSqrtCLE hg₀ w) =
      TauCeti.Manifold.matrixBilinearForm g₀ v w := by
  have hsymm : (CFC.sqrt g₀)ᴴ = CFC.sqrt g₀ :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg g₀)).isHermitian.eq
  have hmul : (CFC.sqrt g₀).toEuclideanLin ((CFC.sqrt g₀).toEuclideanLin w) =
      g₀.toEuclideanLin w := by
    ext i; change (CFC.sqrt g₀ *ᵥ (CFC.sqrt g₀ *ᵥ w.ofLp)) i = (g₀ *ᵥ w.ofLp) i
    rw [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self g₀ hg₀.posSemidef.nonneg]
  rw [constMatrixSqrtCLE_apply, constMatrixSqrtCLE_apply, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hsymm, hmul,
    TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin]

/-- Squared Euclidean norm of `constMatrixSqrtCLE hg₀ v`. -/
theorem norm_sq_constMatrixSqrtCLE {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖constMatrixSqrtCLE hg₀ v‖ ^ 2 = TauCeti.Manifold.matrixBilinearForm g₀ v v := by
  rw [← real_inner_self_eq_norm_sq, inner_constMatrixSqrtCLE]

/-- Euclidean norm of `constMatrixSqrtCLE hg₀ v` as the square root of the quadratic form. -/
theorem norm_constMatrixSqrtCLE {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖constMatrixSqrtCLE hg₀ v‖ = √(TauCeti.Manifold.matrixBilinearForm g₀ v v) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_constMatrixSqrtCLE]

/-- The open image $V = g_0^{1/2}(U) \subseteq \mathbb{R}^d$ of `U` under `constMatrixSqrtCLE`. -/
def constMatrixImageOpens {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨constMatrixSqrtCLE hg₀ '' (U : Set (EuclideanSpace ℝ (Fin d))),
    (constMatrixSqrtCLE hg₀).toHomeomorph.isOpenMap _ U.isOpen⟩

/-- Definitional unfolding of `constMatrixImageOpens`. -/
theorem constMatrixImageOpens_def {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    constMatrixImageOpens hg₀ U =
      ⟨constMatrixSqrtCLE hg₀ '' (U : Set (EuclideanSpace ℝ (Fin d))),
        (constMatrixSqrtCLE hg₀).toHomeomorph.isOpenMap _ U.isOpen⟩ := by rfl

/-- Membership characterization for `constMatrixImageOpens hg₀ U`. -/
@[simp]
theorem mem_constMatrixImageOpens_iff {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ constMatrixImageOpens hg₀ U ↔ (constMatrixSqrtCLE hg₀).symm y ∈ U := by
  change y ∈ constMatrixSqrtCLE hg₀ '' (U : Set _) ↔ _
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ((constMatrixSqrtCLE hg₀).symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨(constMatrixSqrtCLE hg₀).symm y, hy, (constMatrixSqrtCLE hg₀).apply_symm_apply y⟩⟩

/-- Convexity of `U` implies convexity of `constMatrixImageOpens hg₀ U`. -/
theorem convex_constMatrixImageOpens {d : ℕ} {g₀ : Matrix (Fin d) (Fin d) ℝ} (hg₀ : g₀.PosDef)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    Convex ℝ (constMatrixImageOpens hg₀ U : Set (EuclideanSpace ℝ (Fin d))) :=
  hU.linear_image (constMatrixSqrtCLE hg₀).toLinearMap

section ConstMatrixOpen

variable {d : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {g₀ : Matrix (Fin d) (Fin d) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ g₀ i j) U}
  {hg_pos : ∀ x ∈ U, g₀.PosDef}

private theorem mfderiv_constMatrixSqrt_comp_val (hg₀ : g₀.PosDef)
    (p : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    mfderiv (𝓡 d) (𝓡 d)
        ((constMatrixSqrtCLE hg₀ ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin d))) ∘
          TauCeti.WithMetric.ofWithMetric) p =
      (((tangentSpaceCastModel (𝓡 d) p).trans (constMatrixSqrtCLE hg₀)).trans
        (NormedSpace.fromTangentSpace (constMatrixSqrtCLE hg₀ p.ofWithMetric.1)).symm
        ).toContinuousLinearMap := by
  ext v
  rw [TauCeti.WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
    mfderiv_comp_apply p.ofWithMetric
      ((constMatrixSqrtCLE hg₀).contDiff.contMDiff.mdifferentiableAt one_ne_zero)
      ((contMDiff_subtype_val (x := p.ofWithMetric)).mdifferentiableAt one_ne_zero),
    DFunLike.congr_fun (TauCeti.Manifold.mfderiv_subtype_val (I := 𝓡 d) p.ofWithMetric),
    mfderiv_eq_fderiv, (constMatrixSqrtCLE hg₀).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply]
  apply congrArg
    ((NormedSpace.fromTangentSpace (constMatrixSqrtCLE hg₀ p.ofWithMetric.1)).symm)
  apply congrArg (constMatrixSqrtCLE hg₀)
  have h1 : NormedSpace.fromTangentSpace p.ofWithMetric.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 d) p.ofWithMetric
        (mfderiv (𝓡 d) (𝓡 d) TauCeti.WithMetric.ofWithMetric p v)) =
      tangentSpaceCastModel (𝓡 d) p.ofWithMetric
        (mfderiv (𝓡 d) (𝓡 d) TauCeti.WithMetric.ofWithMetric p v) :=
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply p.ofWithMetric _
  have h2 : tangentSpaceCastModel (𝓡 d) p.ofWithMetric
      (mfderiv (𝓡 d) (𝓡 d) TauCeti.WithMetric.ofWithMetric p v) =
      tangentSpaceCastModel (𝓡 d) p v := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; rfl
  exact h1.trans h2

private theorem isLocalRiemannianIsometry_constMatrixSqrt (hg₀ : g₀.PosDef) :
    TauCeti.IsLocalRiemannianIsometry (𝓡 d) (𝓡 d)
      ((constMatrixSqrtCLE hg₀ ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin d))) ∘
        (TauCeti.WithMetric.ofWithMetric :
          TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos) →
            U)) where
  contMDiff := ((constMatrixSqrtCLE hg₀).contDiff.contMDiff.comp contMDiff_subtype_val).comp
    TauCeti.WithMetric.contMDiff_ofWithMetric
  isInvertible_mfderiv p := ⟨((tangentSpaceCastModel (𝓡 d) p).trans (constMatrixSqrtCLE hg₀)).trans
    (NormedSpace.fromTangentSpace (constMatrixSqrtCLE hg₀ p.ofWithMetric.1)).symm,
    (mfderiv_constMatrixSqrt_comp_val hg₀ p).symm⟩
  inner_mfderiv p v w := by
    rw [DFunLike.congr_fun (mfderiv_constMatrixSqrt_comp_val hg₀ p) v,
      DFunLike.congr_fun (mfderiv_constMatrixSqrt_comp_val hg₀ p) w,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change inner ℝ (constMatrixSqrtCLE hg₀ (tangentSpaceCastModel (𝓡 d) p v))
      (constMatrixSqrtCLE hg₀ (tangentSpaceCastModel (𝓡 d) p w)) = inner ℝ v w
    rw [inner_constMatrixSqrtCLE, inner_withMetric_openMatrixRiemannianMetric,
      TauCeti.Manifold.matrixBilinearForm_apply]

/-- Smooth `TauCeti.RiemannianIsometry` between `WithMetric (openMatrixRiemannianMetric ...)` for a
constant SPD matrix `g₀` and the open Euclidean domain `constMatrixImageOpens hg₀ U`. -/
def constMatrixOpenIsometry (hg₀ : g₀.PosDef) :
    TauCeti.RiemannianIsometry (𝓡 d) (𝓡 d)
      (TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos))
      (constMatrixImageOpens hg₀ U) where
  toFun p := ⟨constMatrixSqrtCLE hg₀ p.ofWithMetric.1,
    (mem_constMatrixImageOpens_iff hg₀).mpr
      (((constMatrixSqrtCLE hg₀).symm_apply_apply p.ofWithMetric.1).symm ▸ p.ofWithMetric.2)⟩
  invFun q := TauCeti.WithMetric.toWithMetric
    (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
    ⟨(constMatrixSqrtCLE hg₀).symm q.1, (mem_constMatrixImageOpens_iff hg₀).mp q.2⟩
  left_inv p := TauCeti.WithMetric.ext (Subtype.ext
    ((constMatrixSqrtCLE hg₀).symm_apply_apply p.ofWithMetric.1))
  right_inv q := Subtype.ext ((constMatrixSqrtCLE hg₀).apply_symm_apply q.1)
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (constMatrixImageOpens hg₀ U) _).mp
    (((constMatrixSqrtCLE hg₀).contDiff.contMDiff.comp contMDiff_subtype_val).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric)
  contMDiff_invFun := TauCeti.WithMetric.contMDiff_toWithMetric.comp <|
    (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp
      ((constMatrixSqrtCLE hg₀).symm.contDiff.contMDiff.comp contMDiff_subtype_val)
  inner_mfderiv' p v w := by
    let V := constMatrixImageOpens hg₀ U
    let f₀ : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos) →
        V := fun q ↦ ⟨constMatrixSqrtCLE hg₀ q.ofWithMetric.1,
          (mem_constMatrixImageOpens_iff hg₀).mpr
            (((constMatrixSqrtCLE hg₀).symm_apply_apply q.ofWithMetric.1).symm ▸ q.ofWithMetric.2)⟩
    have hf₀ : ContMDiff (𝓡 d) (𝓡 d) ∞ f₀ := (TauCeti.ContMDiff.subtypeVal_comp_iff V f₀).mp
      (((constMatrixSqrtCLE hg₀).contDiff.contMDiff.comp contMDiff_subtype_val).comp
        TauCeti.WithMetric.contMDiff_ofWithMetric)
    have hsub (u : TangentSpace (𝓡 d) p) :
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 d) (f₀ p) (mfderiv (𝓡 d) (𝓡 d) f₀ p u) =
          mfderiv (𝓡 d) (𝓡 d) (Subtype.val ∘ f₀) p u :=
      (DFunLike.congr_fun (TauCeti.Manifold.mfderiv_subtype_val (I := 𝓡 d) (f₀ p)) _).symm.trans
        (mfderiv_comp_apply p ((contMDiff_subtype_val (x := f₀ p)).mdifferentiableAt one_ne_zero)
          ((hf₀ p).mdifferentiableAt (by simp)) u).symm
    rw [TauCeti.Manifold.inner_tangentSpace_open V (f₀ p)]
    change inner ℝ
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 d) (f₀ p) (mfderiv (𝓡 d) (𝓡 d) f₀ p v))
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 d) (f₀ p) (mfderiv (𝓡 d) (𝓡 d) f₀ p w)) =
      inner ℝ v w
    rw [hsub v, hsub w]
    exact (isLocalRiemannianIsometry_constMatrixSqrt
      (hg_smooth := hg_smooth) (hg_pos := hg_pos) hg₀).inner_mfderiv p v w

/-- Ambient coordinate evaluation of `constMatrixOpenIsometry hg₀`. -/
@[simp]
theorem coe_constMatrixOpenIsometry_apply (hg₀ : g₀.PosDef)
    (p : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    ((constMatrixOpenIsometry (hg_smooth := hg_smooth) (hg_pos := hg_pos) hg₀ p :
      constMatrixImageOpens hg₀ U) : EuclideanSpace ℝ (Fin d)) =
      constMatrixSqrtCLE hg₀ p.ofWithMetric.1 := by rfl

/-- All coordinate Christoffel symbols $\Gamma^k_{ij}$ of a constant SPD matrix metric vanish. -/
theorem christoffelSymbol_constMatrixOpen_eq_zero
    (x₀ y : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos))
    (i j k : Fin d) :
    TauCeti.Manifold.christoffelSymbol (𝓡 d) (euclideanBasis d)
      (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀)
      (CovariantDerivative.leviCivitaConnection (𝓡 d)
        (TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)))
      i j k y = 0 := by
  rw [christoffelSymbol_withMetric_open_eq, coordChristoffelSymbol_const]

/-- The `(1, 3)` Riemann curvature tensor of a constant SPD matrix metric vanishes everywhere. -/
theorem curvatureTensor_constMatrixOpen_eq_zero
    (x : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      (TauCeti.WithMetric
        (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos))).curvatureTensor x = 0 := by
  have hg₀ : g₀.PosDef := hg_pos x.ofWithMetric.1 x.ofWithMetric.2
  have hf := isLocalRiemannianIsometry_constMatrixSqrt
    (hg_smooth := hg_smooth) (hg_pos := hg_pos) hg₀
  ext u v w
  apply (hf.isInvertible_mfderiv x).injective
  simp only [LinearMap.zero_apply]
  rw [map_zero, hf.mfderiv_curvatureTensor x u v w,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  simp only [LinearMap.zero_apply]

/-- The `(0, 4)` Riemann curvature tensor of a constant SPD matrix metric vanishes everywhere. -/
theorem riemannCurvatureTensor_constMatrixOpen_eq_zero
    (x : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      (TauCeti.WithMetric
        (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos))).riemannCurvatureTensor
      x = 0 := by
  ext u v w z
  rw [CovariantDerivative.riemannCurvatureTensor_apply, curvatureTensor_constMatrixOpen_eq_zero]
  simp only [LinearMap.zero_apply, inner_zero_left]

/-- The Ricci tensor of a constant SPD matrix metric vanishes everywhere. -/
theorem ricciTensor_constMatrixOpen_eq_zero
    (x : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      (TauCeti.WithMetric
        (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos))).ricciTensor x = 0 :=
  CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_constMatrixOpen_eq_zero x)

/-- Scalar curvature of `WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) ...)` vanishes. -/
theorem scalarCurvature_withMetric_constMatrixOpen_eq_zero
    (x : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      (TauCeti.WithMetric
        (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos))).scalarCurvature x = 0 :=
  CovariantDerivative.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_constMatrixOpen_eq_zero x)

/-- Scalar curvature of `openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos` vanishes. -/
theorem scalarCurvature_constMatrixOpen_eq_zero (x : U) :
    (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos).scalarCurvature x = 0 := by
  let gM := openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace (𝓡 d) y) := ⟨gM.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun y : U ↦ TangentSpace (𝓡 d) y) := Bundle.instIsContMDiffRiemannianBundle gM
  have hf : TauCeti.IsLocalRiemannianIsometry (𝓡 d) (𝓡 d) (TauCeti.WithMetric.toWithMetric gM) :=
    { contMDiff := TauCeti.WithMetric.contMDiff_toWithMetric
      isInvertible_mfderiv := fun y ↦ ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace (𝓡 d) y),
        (TauCeti.WithMetric.mfderiv_toWithMetric y).symm⟩
      inner_mfderiv := fun y v w ↦ by
        rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
          TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
          TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
        rfl }
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def, ← hf.scalarCurvature_map x]
  exact scalarCurvature_withMetric_constMatrixOpen_eq_zero (TauCeti.WithMetric.toWithMetric gM x)

/-- A constant SPD matrix metric on `U` has constant sectional curvature `0`. -/
theorem hasConstantSectionalCurvature_zero_constMatrixOpen :
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      (TauCeti.WithMetric
        (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos))).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 d)) 0 :=
  CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero _
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 d))
    curvatureTensor_constMatrixOpen_eq_zero

/-- Sectional curvature of a constant SPD matrix metric vanishes on every pair of vectors. -/
theorem sectionalCurvature_constMatrixOpen_eq_zero
    (x : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos))
    (u v : TangentSpace (𝓡 d) x) :
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      (TauCeti.WithMetric
        (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos))).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 d)) x u v = 0 := by
  rw [CovariantDerivative.sectionalCurvature_apply, curvatureTensor_constMatrixOpen_eq_zero]
  simp only [LinearMap.zero_apply, inner_zero_left, zero_div]

/-- Gaussian curvature $K = \frac{1}{2}\mathrm{Scal}$ of a constant SPD matrix metric vanishes. -/
theorem gaussianCurvature_constMatrixOpen_eq_zero
    (x : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    TauCeti.Manifold.gaussianCurvature (𝓡 d)
      (TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) x = 0 := by
  rw [TauCeti.Manifold.gaussianCurvature_def,
    scalarCurvature_withMetric_constMatrixOpen_eq_zero, mul_zero]

end ConstMatrixOpen

end ConstMatrixIsometryAndCurvature

/-! ### 2. Affine Geodesics, Distance, and Straight-Line Optimality on Convex Open Domains -/

section ConstMatrixConvexGeodesicsAndOptimality

section AffineOpenCurve

variable {d : ℕ} {m : ℕ∞ω} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
    (fun x : U ↦ TangentSpace (𝓡 d) x)}

/-- Straight-line curve on $[0, 1]$ between `p` and `q` in `TauCeti.WithMetric gM` over a convex
open set $U \subseteq \mathbb{R}^d$, returning `p` outside $[0, 1]$. -/
def affineOpenCurve (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric gM) (t : ℝ) : TauCeti.WithMetric gM :=
  if ht : 0 ≤ t ∧ t ≤ 1 then
    TauCeti.WithMetric.toWithMetric gM
      ⟨(1 - t) • p.ofWithMetric.1 + t • q.ofWithMetric.1,
        hU p.ofWithMetric.2 q.ofWithMetric.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩
  else p

/-- Definitional unfolding of `affineOpenCurve`. -/
theorem affineOpenCurve_def (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric gM) (t : ℝ) :
    affineOpenCurve hU p q t =
      if ht : 0 ≤ t ∧ t ≤ 1 then
        TauCeti.WithMetric.toWithMetric gM
          ⟨(1 - t) • p.ofWithMetric.1 + t • q.ofWithMetric.1,
            hU p.ofWithMetric.2 q.ofWithMetric.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩
      else p := by rfl

/-- For $t \in [0, 1]$, `affineOpenCurve hU p q t` has ambient coordinate $(1 - t)p + t q$. -/
theorem ofWithMetric_affineOpenCurve_of_mem (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric gM) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (affineOpenCurve hU p q t).ofWithMetric.1 =
      (1 - t) • p.ofWithMetric.1 + t • q.ofWithMetric.1 := by
  have ht' : 0 ≤ t ∧ t ≤ 1 := Set.mem_Icc.mp ht
  simp only [affineOpenCurve_def, ht', and_self, ↓reduceDIte,
    TauCeti.WithMetric.ofWithMetric_toWithMetric]

/-- Outside $[0, 1]$, `affineOpenCurve hU p q t = p`. -/
theorem affineOpenCurve_of_notMem (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric gM) {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) :
    affineOpenCurve hU p q t = p := by
  have ht' : ¬(0 ≤ t ∧ t ≤ 1) := mt Set.mem_Icc.mpr ht
  simp only [affineOpenCurve_def, ht', ↓reduceDIte]

/-- Initial endpoint: `affineOpenCurve hU p q 0 = p`. -/
@[simp]
theorem affineOpenCurve_zero (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric gM) : affineOpenCurve hU p q 0 = p := by
  apply TauCeti.WithMetric.ext; apply Subtype.ext
  rw [ofWithMetric_affineOpenCurve_of_mem hU p q (Set.left_mem_Icc.mpr zero_le_one)]; simp

/-- Terminal endpoint: `affineOpenCurve hU p q 1 = q`. -/
@[simp]
theorem affineOpenCurve_one (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric gM) : affineOpenCurve hU p q 1 = q := by
  apply TauCeti.WithMetric.ext; apply Subtype.ext
  rw [ofWithMetric_affineOpenCurve_of_mem hU p q (Set.right_mem_Icc.mpr zero_le_one)]; simp

/-- Ambient `C^k` smoothness of `affineOpenCurve hU p q` on `[0, 1]`. -/
theorem contDiffOn_affineOpenCurve {k : ℕ∞ω} (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric gM) :
    ContDiffOn ℝ k (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ affineOpenCurve hU p q)
      (Set.Icc 0 1) :=
  (contDiff_directPath p.ofWithMetric.1 q.ofWithMetric.1).contDiffOn.congr fun _ ht ↦
    ofWithMetric_affineOpenCurve_of_mem hU p q ht

/-- Within-interval coordinate velocity of `affineOpenCurve hU p q` on `[0, 1]`. -/
theorem derivWithin_affineOpenCurve (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric gM) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ affineOpenCurve hU p q)
        (Set.Icc 0 1) t = q.ofWithMetric.1 - p.ofWithMetric.1 :=
  (((hasDerivAt_directPath p.ofWithMetric.1 q.ofWithMetric.1 t).hasDerivWithinAt).congr
    (fun _ hs ↦ ofWithMetric_affineOpenCurve_of_mem hU p q hs)
    (ofWithMetric_affineOpenCurve_of_mem hU p q ht)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

end AffineOpenCurve

section ConstMatrixConvexResults

variable {d : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {g₀ : Matrix (Fin d) (Fin d) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ g₀ i j) U}
  {hg_pos : ∀ x ∈ U, g₀.PosDef}

private lemma eq_affine_of_derivWithin_const {u : ℝ → EuclideanSpace ℝ (Fin d)}
    {p₀ q₀ : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableOn ℝ u (Set.Icc 0 1)) (hu0 : u 0 = p₀)
    (hvel : ∀ t ∈ Set.Icc (0 : ℝ) 1, derivWithin u (Set.Icc 0 1) t = q₀ - p₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = (1 - t) • p₀ + t • q₀ := by
  have heq : Set.EqOn u (directPath p₀ q₀) (Set.Icc 0 1) :=
    (convex_Icc 0 1).eqOn_of_fderivWithin_eq hu
      (fun r _ ↦ (hasDerivAt_directPath p₀ q₀ r).differentiableAt.differentiableWithinAt)
      (uniqueDiffOn_Icc zero_lt_one)
      (fun r hr ↦ by
        rw [← toSpanSingleton_derivWithin, ← toSpanSingleton_derivWithin, hvel r hr,
          (hasDerivAt_directPath p₀ q₀ r).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc zero_lt_one r hr)])
      (Set.left_mem_Icc.mpr zero_le_one) (by simp [hu0])
  exact fun t ht ↦ (heq ht).trans (directPath_def p₀ q₀ t)

/-- Under a constant SPD matrix metric on `U`, a curve `γ` on `[0, 1]` from `p` to `q` is a
geodesic on `[0, 1]` iff its ambient coordinate curve is $(1 - t)p + t q$ on `[0, 1]`. -/
theorem isGeodesicCurveOn_constMatrixOpen_iff_affine
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc 0 1) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (γ t).ofWithMetric.1 = (1 - t) • p.ofWithMetric.1 + t • q.ofWithMetric.1 := by
  let u : ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [isGeodesicCurveOn_withMetric_open_iff γ hs]
  constructor
  · rintro ⟨hC2, hacc⟩
    have hacc0 : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        derivWithin (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) r = 0 := fun r hr ↦ by
      simpa [christoffelSecondKind_const] using hacc r hr
    have hdu_diff : DifferentiableOn ℝ (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) :=
      (hC2.derivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero
    set v := derivWithin u (Set.Icc 0 1) 0
    have hvel_const : Set.EqOn (derivWithin u (Set.Icc 0 1)) (fun _ ↦ v) (Set.Icc 0 1) :=
      (convex_Icc 0 1).eqOn_of_fderivWithin_eq hdu_diff (differentiableOn_const v) hs
        (fun r hr ↦ by simp [← toSpanSingleton_derivWithin, hacc0 r hr])
        (Set.left_mem_Icc.mpr zero_le_one) rfl
    have hu_aff := eq_affine_of_derivWithin_const (hC2.differentiableOn (by norm_num))
      (p₀ := p.ofWithMetric.1) (q₀ := p.ofWithMetric.1 + v)
      (by simp [hγ0]) (fun t ht ↦ by simpa using hvel_const ht)
    have hv_eq : v = q.ofWithMetric.1 - p.ofWithMetric.1 := by
      have h1_eq := hu_aff 1 (Set.right_mem_Icc.mpr zero_le_one)
      simp only [Function.comp_apply, hγ1, sub_self, zero_smul, one_smul, zero_add] at h1_eq
      exact eq_sub_iff_add_eq'.mpr h1_eq.symm
    rw [hv_eq, add_sub_cancel] at hu_aff; exact hu_aff
  · intro haff
    have hEq : Set.EqOn u (directPath p.ofWithMetric.1 q.ofWithMetric.1) (Set.Icc 0 1) := haff
    have hdu : Set.EqOn (derivWithin u (Set.Icc 0 1))
        (fun _ ↦ q.ofWithMetric.1 - p.ofWithMetric.1) (Set.Icc 0 1) := fun t ht ↦
      (((hasDerivAt_directPath p.ofWithMetric.1 q.ofWithMetric.1 t).hasDerivWithinAt).congr
        hEq (hEq ht)).derivWithin (hs t ht)
    refine ⟨(contDiff_directPath p.ofWithMetric.1 q.ofWithMetric.1).contDiffOn.congr hEq,
      fun r hr ↦ ?_⟩
    rw [christoffelSecondKind_const]; simp only [zero_apply, add_zero]
    rw [derivWithin_congr hdu (hdu hr)]
    exact (hasDerivWithinAt_const r (Set.Icc 0 1) _).derivWithin (hs r hr)

/-- On a convex open domain `U`, `affineOpenCurve hU p q` is a geodesic on `[0, 1]`. -/
theorem isGeodesicCurveOn_affineOpenCurve (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) (affineOpenCurve hU p q) (Set.Icc 0 1) :=
  (isGeodesicCurveOn_constMatrixOpen_iff_affine (affineOpenCurve_zero hU p q)
    (affineOpenCurve_one hU p q)).mpr fun _ ht ↦ ofWithMetric_affineOpenCurve_of_mem hU p q ht

/-- Closed-form transition energy of `affineOpenCurve hU p q` on `[0, 1]`. -/
theorem transitionEnergy_affineOpenCurve_eq (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    transitionEnergy (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
        (affineOpenCurve hU p q) 0 1 =
      TauCeti.Manifold.matrixBilinearForm g₀
        (q.ofWithMetric.1 - p.ofWithMetric.1) (q.ofWithMetric.1 - p.ofWithMetric.1) := by
  rw [transitionEnergy_eq_integral_withMetric_open _ zero_le_one,
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [derivWithin_affineOpenCurve hU p q (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht)],
    intervalIntegral.integral_const]
  simp

/-- Closed-form transition risk (arc length) of `affineOpenCurve hU p q` on `[0, 1]`. -/
theorem transitionRisk_affineOpenCurve_eq (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    transitionRisk (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
        (affineOpenCurve hU p q) 0 1 =
      √(TauCeti.Manifold.matrixBilinearForm g₀
        (q.ofWithMetric.1 - p.ofWithMetric.1) (q.ofWithMetric.1 - p.ofWithMetric.1)) := by
  rw [transitionRisk_eq_integral_withMetric_open _ zero_le_one (contDiffOn_affineOpenCurve hU p q),
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [derivWithin_affineOpenCurve hU p q (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht)],
    intervalIntegral.integral_const]
  simp

/-- `affineOpenCurve hU p q` minimizes `transitionRisk` among all `C¹` curves on `[0, 1]` joining
`p` to `q`. -/
theorem transitionRisk_affineOpenCurve_le (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q) :
    transitionRisk (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
        (affineOpenCurve hU p q) 0 1 ≤
      transitionRisk (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos) γ 0 1 := by
  have hg₀ : g₀.PosDef := hg_pos p.ofWithMetric.1 p.ofWithMetric.2
  let e := (constMatrixSqrtCLE hg₀).toContinuousLinearMap
  let u : ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ
  have hcont_d := hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hFTC : ∫ t in (0 : ℝ)..1, e (derivWithin u (Set.Icc 0 1) t) =
      e (q.ofWithMetric.1 - p.ofWithMetric.1) := by
    have hsub : e (q.ofWithMetric.1 - p.ofWithMetric.1) = (e ∘ u) 1 - (e ∘ u) 0 := by
      simp [u, hγ0, hγ1, map_sub]
    rw [hsub]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (e.continuous.comp_continuousOn hγ.continuousOn)
      (fun t ht ↦ e.hasFDerivAt.comp_hasDerivAt t
        (((hγ.differentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt
          ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
      ((e.continuous.comp_continuousOn hcont_d).intervalIntegrable_of_Icc zero_le_one)
  rw [transitionRisk_affineOpenCurve_eq hU p q, ← norm_constMatrixSqrtCLE hg₀,
    transitionRisk_eq_integral_withMetric_open γ zero_le_one hγ,
    intervalIntegral.integral_congr fun t _ ↦ (norm_constMatrixSqrtCLE hg₀ _).symm]
  change ‖e (q.ofWithMetric.1 - p.ofWithMetric.1)‖ ≤ _
  rw [← hFTC]; exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

/-- Exact `riemannianEDist` formula on a convex open domain under a constant SPD matrix metric. -/
theorem riemannianEDist_constMatrixOpen_eq (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    Manifold.riemannianEDist (𝓡 d) p q =
      ENNReal.ofReal √(TauCeti.Manifold.matrixBilinearForm g₀
        (q.ofWithMetric.1 - p.ofWithMetric.1) (q.ofWithMetric.1 - p.ofWithMetric.1)) := by
  have hg₀ : g₀.PosDef := hg_pos p.ofWithMetric.1 p.ofWithMetric.2
  let Φ := constMatrixOpenIsometry (hg_smooth := hg_smooth) (hg_pos := hg_pos) hg₀
  rw [← Φ.riemannianEDist_eq p q,
    TopologicalSpace.Opens.riemannianEDist_eq_enorm_sub_of_convex _
      (convex_constMatrixImageOpens hg₀ hU),
    coe_constMatrixOpenIsometry_apply, coe_constMatrixOpenIsometry_apply, ← ofReal_norm,
    norm_sub_rev, ← map_sub, norm_constMatrixSqrtCLE]

/-- Exact Riemannian distance formula on a convex open domain under a constant SPD matrix metric. -/
theorem dist_constMatrixOpen_eq [PreconnectedSpace U]
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    dist p q =
      √(TauCeti.Manifold.matrixBilinearForm g₀
        (q.ofWithMetric.1 - p.ofWithMetric.1) (q.ofWithMetric.1 - p.ofWithMetric.1)) := by
  rw [dist_edist, IsRiemannianManifold.out (I := 𝓡 d) p q,
    riemannianEDist_constMatrixOpen_eq hU p q, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- On a convex open domain, `transitionRisk` of `affineOpenCurve hU p q` equals `dist p q`. -/
theorem transitionRisk_affineOpenCurve_eq_dist [PreconnectedSpace U]
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)) :
    transitionRisk (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
        (affineOpenCurve hU p q) 0 1 = dist p q := by
  rw [transitionRisk_affineOpenCurve_eq hU p q, dist_constMatrixOpen_eq hU p q]

/-- Quadratic completion identity for `transitionEnergy` on a convex open domain. -/
theorem transitionEnergy_sub_affineOpenCurve_eq
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q) :
    transitionEnergy (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos) γ 0 1 -
        transitionEnergy (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
          (affineOpenCurve hU p q) 0 1 =
      ∫ t in (0 : ℝ)..1,
        TauCeti.Manifold.matrixBilinearForm g₀
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1) t -
            (q.ofWithMetric.1 - p.ofWithMetric.1))
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1) t -
            (q.ofWithMetric.1 - p.ofWithMetric.1)) := by
  have hg₀ : g₀.PosDef := hg_pos p.ofWithMetric.1 p.ofWithMetric.2
  have hg₀_symm : g₀.IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hg₀.isHermitian
  let B := TauCeti.Manifold.matrixBilinearForm g₀
  let u : ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ
  let v : ℝ → EuclideanSpace ℝ (Fin d) := derivWithin u (Set.Icc 0 1)
  let Δ : EuclideanSpace ℝ (Fin d) := q.ofWithMetric.1 - p.ofWithMetric.1
  have hv_cont : ContinuousOn v (Set.Icc 0 1) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hBvv_int : IntervalIntegrable (fun t ↦ B (v t) (v t)) volume 0 1 :=
    ((B.continuous.comp_continuousOn hv_cont).clm_apply hv_cont).intervalIntegrable_of_Icc
      zero_le_one
  have hBΔv_int : IntervalIntegrable (fun t ↦ B Δ (v t)) volume 0 1 :=
    ((B Δ).continuous.comp_continuousOn hv_cont).intervalIntegrable_of_Icc zero_le_one
  have hFTC : ∫ t in (0 : ℝ)..1, B Δ (v t) = B Δ Δ := by
    have hsub : B Δ Δ = ((B Δ) ∘ u) 1 - ((B Δ) ∘ u) 0 := by simp [Δ, u, hγ0, hγ1, map_sub]
    rw [hsub]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((B Δ).continuous.comp_continuousOn hγ.continuousOn)
      (fun t ht ↦ (B Δ).hasFDerivAt.comp_hasDerivAt t
        (((hγ.differentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt
          ).hasDerivAt (Icc_mem_nhds ht.1 ht.2))) hBΔv_int
  have hexp : (fun t ↦ B (v t - Δ) (v t - Δ)) =
      fun t ↦ (B (v t) (v t) - 2 * B Δ (v t)) + B Δ Δ := by
    ext t
    have hsym : B (v t) Δ = B Δ (v t) := TauCeti.Manifold.matrixBilinearForm_symm hg₀_symm (v t) Δ
    simp only [map_sub, sub_apply]; linarith [hsym]
  change transitionEnergy _ γ 0 1 - transitionEnergy _ (affineOpenCurve hU p q) 0 1 =
    ∫ t in (0 : ℝ)..1, B (v t - Δ) (v t - Δ)
  rw [hexp, intervalIntegral.integral_add (hBvv_int.sub (hBΔv_int.const_mul 2))
    intervalIntegrable_const, intervalIntegral.integral_sub hBvv_int (hBΔv_int.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hFTC,
    transitionEnergy_eq_integral_withMetric_open γ zero_le_one,
    transitionEnergy_affineOpenCurve_eq hU p q]
  change _ - B Δ Δ = (∫ t in (0 : ℝ)..1, B (v t) (v t)) - 2 * B Δ Δ + (1 - 0) * B Δ Δ; ring

/-- Global energy optimality of `affineOpenCurve hU p q` among `C¹` curves on `[0, 1]`. -/
theorem transitionEnergy_affineOpenCurve_le
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q) :
    transitionEnergy (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
        (affineOpenCurve hU p q) 0 1 ≤
      transitionEnergy (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos) γ 0 1 := by
  have hg₀ : g₀.PosDef := hg_pos p.ofWithMetric.1 p.ofWithMetric.2
  rw [← sub_nonneg, transitionEnergy_sub_affineOpenCurve_eq hU hγ hγ0 hγ1]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by
    rw [← norm_sq_constMatrixSqrtCLE hg₀]; exact sq_nonneg _

/-- Equality in `transitionEnergy_affineOpenCurve_le` holds iff `γ` agrees with the straight
segment on `[0, 1]`. -/
theorem transitionEnergy_eq_affineOpenCurve_iff
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q) :
    transitionEnergy (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos) γ 0 1 =
        transitionEnergy (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
          (affineOpenCurve hU p q) 0 1 ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (γ t).ofWithMetric.1 = (1 - t) • p.ofWithMetric.1 + t • q.ofWithMetric.1 := by
  have hg₀ : g₀.PosDef := hg_pos p.ofWithMetric.1 p.ofWithMetric.2
  let u : ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ
  let Δ : EuclideanSpace ℝ (Fin d) := q.ofWithMetric.1 - p.ofWithMetric.1
  let φ : ℝ → ℝ := fun t ↦ TauCeti.Manifold.matrixBilinearForm g₀
    (derivWithin u (Set.Icc 0 1) t - Δ) (derivWithin u (Set.Icc 0 1) t - Δ)
  have hφ_nn : ∀ t, 0 ≤ φ t := fun t ↦ by
    dsimp only [φ]; rw [← norm_sq_constMatrixSqrtCLE hg₀]; exact sq_nonneg _
  have hv_cont : ContinuousOn (fun t ↦ derivWithin u (Set.Icc 0 1) t - Δ) (Set.Icc 0 1) :=
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).sub continuousOn_const
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    ((TauCeti.Manifold.matrixBilinearForm g₀).continuous.comp_continuousOn hv_cont).clm_apply
      hv_cont
  constructor
  · intro heq
    have hint_ioc : ∫ t in Set.Ioc (0 : ℝ) 1, φ t = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hsub := transitionEnergy_sub_affineOpenCurve_eq hU hγ hγ0 hγ1
      rw [heq, sub_self] at hsub; exact hsub.symm
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hφ_nn)
      (hφ_cont.intervalIntegrable_of_Icc zero_le_one).1).mp hint_ioc
    have hoo : Set.EqOn φ (fun _ ↦ 0) (Set.Ioo 0 1) :=
      Measure.eqOn_open_of_ae_eq
        (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae) isOpen_Ioo
        (hφ_cont.mono Set.Ioo_subset_Icc_self) continuousOn_const
    have hvel : ∀ t ∈ Set.Icc (0 : ℝ) 1, derivWithin u (Set.Icc 0 1) t = Δ := fun t ht ↦ by
      have ht_cl : t ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
      have hne : (𝓝[Set.Ioo 0 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
      have h0 : φ t = 0 := tendsto_nhds_unique
        ((hφ_cont t ht).mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self))
        (tendsto_const_nhds.congr'
          (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall hoo.symm)))
      dsimp only [φ] at h0
      rwa [← norm_sq_constMatrixSqrtCLE hg₀, sq_eq_zero_iff, norm_eq_zero,
        ContinuousLinearEquiv.map_eq_zero_iff, sub_eq_zero] at h0
    exact eq_affine_of_derivWithin_const (hγ.differentiableOn one_ne_zero) (by simp [hγ0]) hvel
  · intro haff
    refine transitionEnergy_congr fun t ht ↦ ?_
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Ioo_subset_Icc_self (Set.uIoo_of_le (zero_le_one' ℝ) ▸ ht)
    apply TauCeti.WithMetric.ext; apply Subtype.ext
    rw [haff t ht_cc, ofWithMetric_affineOpenCurve_of_mem hU p q ht_cc]

/-- Strict energy optimality: any `C¹` curve `γ` on `[0, 1]` from `p` to `q` deviating from the
straight segment at some $t \in [0, 1]$ has strictly larger `transitionEnergy`. -/
theorem transitionEnergy_affineOpenCurve_lt_of_ne
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q)
    (hne : ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (γ t).ofWithMetric.1 ≠ (1 - t) • p.ofWithMetric.1 + t • q.ofWithMetric.1) :
    transitionEnergy (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
        (affineOpenCurve hU p q) 0 1 <
      transitionEnergy (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos) γ 0 1 := by
  refine lt_of_le_of_ne (transitionEnergy_affineOpenCurve_le hU hγ hγ0 hγ1) fun heq ↦ ?_
  obtain ⟨t, ht, hne_t⟩ := hne
  exact hne_t (((transitionEnergy_eq_affineOpenCurve_iff hU hγ hγ0 hγ1).mp heq.symm) t ht)

/-- Strict `transitionRisk` optimality among constant-speed `C¹` curves on `[0, 1]`. -/
theorem transitionRisk_affineOpenCurve_lt_of_constSpeed_of_ne
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q)
    (hspeed : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc 0 1) t‖ =
        ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc 0 1) 0‖)
    (hne : ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (γ t).ofWithMetric.1 ≠ (1 - t) • p.ofWithMetric.1 + t • q.ofWithMetric.1) :
    transitionRisk (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos)
        (affineOpenCurve hU p q) 0 1 <
      transitionRisk (openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos) γ 0 1 := by
  let gM := openMatrixRiemannianMetric U (fun _ ↦ g₀) hg_smooth hg_pos
  have hγM : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 1 γ (Set.Icc 0 1) :=
    (contMDiffOn_withMetric_open_iff γ (Set.Icc 0 1)).mpr hγ
  have hR_eq : transitionRisk gM γ 0 1 =
      ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc 0 1) 0‖ := by
    have hlen : Manifold.pathELength (𝓡 d) γ 0 1 =
        ENNReal.ofReal (∫ t in (0 : ℝ)..1,
          ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc 0 1) t‖) :=
      hγM.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl
    rw [transitionRisk_def, hlen,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _),
      intervalIntegral.integral_congr (fun t ht ↦ hspeed t (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht)),
      intervalIntegral.integral_const]
    simp
  have hsq_γ : transitionRisk gM γ 0 1 ^ 2 = transitionEnergy gM γ 0 1 := by
    simpa using (sq_transitionRisk_eq_mul_transitionEnergy_iff γ zero_lt_one hγ).mpr fun t ht ↦ by
      rw [sub_zero, div_one, hR_eq]; exact hspeed t ht
  have hsq_p0 : transitionRisk gM (affineOpenCurve hU p q) 0 1 ^ 2 =
      transitionEnergy gM (affineOpenCurve hU p q) 0 1 := by
    simpa using sq_transitionRisk_eq_mul_transitionEnergy_of_isGeodesicCurveOn zero_le_one
      (isGeodesicCurveOn_affineOpenCurve hU p q)
  have hlt : transitionRisk gM (affineOpenCurve hU p q) 0 1 ^ 2 < transitionRisk gM γ 0 1 ^ 2 := by
    rw [hsq_p0, hsq_γ]; exact transitionEnergy_affineOpenCurve_lt_of_ne hU hγ hγ0 hγ1 hne
  nlinarith [transitionRisk_nonneg gM γ 0 1, transitionRisk_nonneg gM (affineOpenCurve hU p q) 0 1]

end ConstMatrixConvexResults

end ConstMatrixConvexGeodesicsAndOptimality

/-! ### 3. Direct Simplex Curve, Proposition 1 (`\label{prop:flat}`), and Zero-`κ` Reductions -/

section PropositionOneAndReductions

section DirectSimplexCurve

variable {n : ℕ} [NeZero n]

/-- Straight-line trajectory in `simplexChartOpens n` joining $A, B \in \Delta^{n-1}$, agreeing
with `simplexProject n (directPath A B t)` on $[0, 1]$ and returning `simplexProject n A` outside
$[0, 1]$. -/
def directSimplexPoint {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n) (t : ℝ) :
    simplexChartOpens n :=
  if ht : 0 ≤ t ∧ t ≤ 1 then
    ⟨simplexProject n (directPath A B t),
      simplexProject_mem_simplexChartOpens
        (convex_openSimplexWeights n hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))⟩
  else ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩

/-- Definitional unfolding of `directSimplexPoint`. -/
theorem directSimplexPoint_def {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n) (t : ℝ) :
    directSimplexPoint hA hB t =
      if ht : 0 ≤ t ∧ t ≤ 1 then
        ⟨simplexProject n (directPath A B t),
          simplexProject_mem_simplexChartOpens
            (convex_openSimplexWeights n hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))⟩
      else ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩ := by rfl

/-- For $t \in [0, 1]$, `(directSimplexPoint hA hB t).1 = simplexProject n (directPath A B t)`. -/
theorem coe_directSimplexPoint_of_mem {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (directSimplexPoint hA hB t : EuclideanSpace ℝ (Fin (n - 1))) =
      simplexProject n (directPath A B t) := by
  have ht' : 0 ≤ t ∧ t ≤ 1 := Set.mem_Icc.mp ht
  simp only [directSimplexPoint_def, ht', and_self, ↓reduceDIte]

/-- Outside $[0, 1]$, `directSimplexPoint hA hB t` returns the chart point of `A`. -/
theorem directSimplexPoint_of_notMem {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n) {t : ℝ}
    (ht : t ∉ Set.Icc (0 : ℝ) 1) :
    directSimplexPoint hA hB t = ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩ := by
  have ht' : ¬(0 ≤ t ∧ t ≤ 1) := mt Set.mem_Icc.mpr ht
  simp only [directSimplexPoint_def, ht', ↓reduceDIte]

/-- For $t \in [0, 1]$, embedding `directSimplexPoint hA hB t` recovers `directPath A B t`. -/
theorem simplexEmbed_directSimplexPoint_of_mem {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    simplexEmbed n (directSimplexPoint hA hB t).1 = directPath A B t := by
  rw [coe_directSimplexPoint_of_mem hA hB ht,
    simplexEmbed_simplexProject_of_sum_eq_one
      (sum_directPath_eq_one (mem_openSimplexWeights_iff.mp hA).2
        (mem_openSimplexWeights_iff.mp hB).2 t)]

/-- At $t = 0$, `directSimplexPoint hA hB 0` projects `A`. -/
@[simp]
theorem directSimplexPoint_zero {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n) :
    directSimplexPoint hA hB 0 = ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩ :=
  Subtype.ext <| (coe_directSimplexPoint_of_mem hA hB (Set.left_mem_Icc.mpr zero_le_one)).trans
    (congrArg (simplexProject n) (directPath_zero A B))

/-- At $t = 1$, `directSimplexPoint hA hB 1` projects `B`. -/
@[simp]
theorem directSimplexPoint_one {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n) :
    directSimplexPoint hA hB 1 = ⟨simplexProject n B, simplexProject_mem_simplexChartOpens hB⟩ :=
  Subtype.ext <| (coe_directSimplexPoint_of_mem hA hB (Set.right_mem_Icc.mpr zero_le_one)).trans
    (congrArg (simplexProject n) (directPath_one A B))

/-- `directSimplexPoint hA hB` lifted into `TauCeti.WithMetric gM`. -/
def directSimplexCurve {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) (t : ℝ) : TauCeti.WithMetric gM :=
  TauCeti.WithMetric.toWithMetric gM (directSimplexPoint hA hB t)

/-- Definitional unfolding of `directSimplexCurve`. -/
theorem directSimplexCurve_def {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) (t : ℝ) :
    directSimplexCurve gM hA hB t =
      TauCeti.WithMetric.toWithMetric gM (directSimplexPoint hA hB t) := by rfl

/-- Exact equality of `directSimplexCurve gM hA hB` with `affineOpenCurve` on
`simplexChartOpens n`. -/
theorem directSimplexCurve_eq_affineOpenCurve {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) :
    directSimplexCurve gM hA hB =
      affineOpenCurve (convex_simplexChartSet n)
        (TauCeti.WithMetric.toWithMetric gM
          ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩)
        (TauCeti.WithMetric.toWithMetric gM
          ⟨simplexProject n B, simplexProject_mem_simplexChartOpens hB⟩) := by
  funext t
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · apply TauCeti.WithMetric.ext; apply Subtype.ext
    rw [directSimplexCurve_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      coe_directSimplexPoint_of_mem hA hB ht,
      ofWithMetric_affineOpenCurve_of_mem (convex_simplexChartSet n) _ _ ht]
    simp [directPath_def, map_add, map_smul]
  · rw [directSimplexCurve_def, directSimplexPoint_of_notMem hA hB ht,
      affineOpenCurve_of_notMem (convex_simplexChartSet n) _ _ ht]

/-- Ambient `C^k` smoothness of `directSimplexCurve gM hA hB` on `[0, 1]`. -/
theorem contDiffOn_directSimplexCurve {m k : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) :
    ContDiffOn ℝ k
      (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ directSimplexCurve gM hA hB)
      (Set.Icc 0 1) := by
  rw [directSimplexCurve_eq_affineOpenCurve]
  exact contDiffOn_affineOpenCurve (convex_simplexChartSet n) _ _

/-- At $t = 0$, `directSimplexCurve` starts at the chart point of `A`. -/
@[simp]
theorem directSimplexCurve_zero {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) :
    directSimplexCurve gM hA hB 0 =
      TauCeti.WithMetric.toWithMetric gM
        ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩ := by
  rw [directSimplexCurve_def, directSimplexPoint_zero]

/-- At $t = 1$, `directSimplexCurve` ends at the chart point of `B`. -/
@[simp]
theorem directSimplexCurve_one {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) :
    directSimplexCurve gM hA hB 1 =
      TauCeti.WithMetric.toWithMetric gM
        ⟨simplexProject n B, simplexProject_mem_simplexChartOpens hB⟩ := by
  rw [directSimplexCurve_def, directSimplexPoint_one]

omit [NeZero n] in
private lemma chartBilinear_marketOnly_sub_eq_inner (M : Matrix (Fin n) (Fin n) ℝ)
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) :
    TauCeti.Manifold.matrixBilinearForm ((simplexJacobian n)ᵀ * M * simplexJacobian n)
        (simplexProject n B - simplexProject n A)
        (simplexProject n B - simplexProject n A) =
      inner ℝ (B - A) (Matrix.toEuclideanLin M (B - A)) := by
  have hsum : ∑ i : Fin n, (B - A) i = 0 := by
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib,
      (mem_openSimplexWeights_iff.mp hA).2, (mem_openSimplexWeights_iff.mp hB).2, sub_self]
  obtain ⟨u, hu⟩ := (mem_range_toEuclideanLin_simplexJacobian_iff n (B - A)).mpr hsum
  have hproj : simplexProject n B - simplexProject n A = u := by
    rw [← map_sub, ← hu]; ext i
    rw [simplexProject_apply, toEuclideanLin_simplexJacobian_apply_lt u (by simp)]
    exact congrArg u (Fin.ext rfl)
  change TauCeti.Manifold.matrixBilinearForm (inducedChartMatrix (fun _ ↦ M) 0) _ _ = _
  rw [matrixBilinearForm_inducedChartMatrix, hproj, hu,
    TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin]

private lemma chart_eq_affine_iff_embed_eq_directPath
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) {u : EuclideanSpace ℝ (Fin (n - 1))} {t : ℝ} :
    u = (1 - t) • simplexProject n A + t • simplexProject n B ↔
      simplexEmbed n u = directPath A B t := by
  have hsum : ∑ i : Fin n, directPath A B t i = 1 :=
    sum_directPath_eq_one (mem_openSimplexWeights_iff.mp hA).2
      (mem_openSimplexWeights_iff.mp hB).2 t
  have hproj : (1 - t) • simplexProject n A + t • simplexProject n B =
      simplexProject n (directPath A B t) := by simp [directPath_def, map_add, map_smul]
  rw [hproj]
  exact ⟨fun hu ↦ by rw [hu, simplexEmbed_simplexProject_of_sum_eq_one hsum],
    fun hw ↦ by rw [← hw, simplexProject_simplexEmbed]⟩

end DirectSimplexCurve

section MarketOnlyPropOne

section MarketOnlyCurvature

variable {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)

/-- **Proposition 1 (Christoffel vanishing, `\label{prop:flat}`):** Under
`simplexMarketOnlyMetric hSigma`, all Christoffel symbols vanish identically. -/
theorem prop_flat_christoffel_zero (x₀ y : TauCeti.WithMetric (simplexMarketOnlyMetric hSigma))
    (i j k : Fin (n - 1)) :
    TauCeti.Manifold.christoffelSymbol (𝓡 (n - 1)) (euclideanBasis (n - 1))
      (trivializationAt (EuclideanSpace ℝ (Fin (n - 1))) (TangentSpace (𝓡 (n - 1))) x₀)
      (CovariantDerivative.leviCivitaConnection (𝓡 (n - 1))
        (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)))
      i j k y = 0 :=
  christoffelSymbol_constMatrixOpen_eq_zero x₀ y i j k

/-- **Proposition 1 (Euclidean convex-subset isometry, `\label{prop:flat}`, lines 358–359):**
$(\Delta^{n-1}, \Sigma)$ is smoothly Riemannian-isometric to a convex open subset of
$\mathbb{R}^{n-1}$. -/
def prop_flat_isometry_convex_euclidean :
    TauCeti.RiemannianIsometry (𝓡 (n - 1)) (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma))
      (constMatrixImageOpens
        (posDef_inducedChartMatrix (G := fun _ ↦ Sigma) (u := 0) hSigma)
        (simplexChartOpens n)) :=
  constMatrixOpenIsometry (posDef_inducedChartMatrix (G := fun _ ↦ Sigma) (u := 0) hSigma)

/-- **Proposition 1 (`(1, 3)` Riemann curvature vanishing, `\label{prop:flat}`):** The Riemann
curvature tensor of `simplexMarketOnlyMetric hSigma` vanishes everywhere. -/
theorem prop_flat_curvature_zero (x : TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma))).curvatureTensor x = 0 :=
  curvatureTensor_constMatrixOpen_eq_zero x

/-- **Proposition 1 (`(0, 4)` Riemann tensor vanishing, `\label{prop:flat}`):** The metric-lowered
Riemann curvature tensor of `simplexMarketOnlyMetric hSigma` vanishes everywhere. -/
theorem prop_flat_riemannCurvatureTensor_zero
    (x : TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma))).riemannCurvatureTensor x = 0 :=
  riemannCurvatureTensor_constMatrixOpen_eq_zero x

/-- **Proposition 1 (Ricci tensor vanishing, `\label{prop:flat}`):** The Ricci tensor of
`simplexMarketOnlyMetric hSigma` vanishes everywhere. -/
theorem prop_flat_ricciTensor_zero (x : TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma))).ricciTensor x = 0 :=
  ricciTensor_constMatrixOpen_eq_zero x

/-- **Proposition 1 (Scalar curvature vanishing, `\label{prop:flat}`):** Scalar curvature of
`simplexMarketOnlyMetric hSigma` vanishes everywhere. -/
theorem prop_flat_scalarCurvature_zero (x : simplexChartOpens n) :
    (simplexMarketOnlyMetric hSigma).scalarCurvature x = 0 :=
  scalarCurvature_constMatrixOpen_eq_zero x

/-- **Proposition 1 (Constant sectional curvature zero, `\label{prop:flat}`):**
`simplexMarketOnlyMetric hSigma` has constant sectional curvature `0`. -/
theorem prop_flat_hasConstantSectionalCurvature_zero :
    (CovariantDerivative.leviCivitaConnection (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma))).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (n - 1))) 0 :=
  hasConstantSectionalCurvature_zero_constMatrixOpen

/-- **Proposition 1 (Sectional curvature vanishing, `\label{prop:flat}`):** Every tangent pair has
sectional curvature `0` under `simplexMarketOnlyMetric hSigma`. -/
theorem prop_flat_sectionalCurvature_zero
    (x : TauCeti.WithMetric (simplexMarketOnlyMetric hSigma))
    (u v : TangentSpace (𝓡 (n - 1)) x) :
    (CovariantDerivative.leviCivitaConnection (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma))).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (n - 1))) x u v = 0 :=
  sectionalCurvature_constMatrixOpen_eq_zero x u v

/-- **Proposition 1 (Gaussian curvature vanishing, `\label{prop:flat}`):** Gaussian curvature
$K \equiv 0$ everywhere on `TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)`. -/
theorem prop_flat_gaussianCurvature_zero
    (x : TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :
    TauCeti.Manifold.gaussianCurvature (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) x = 0 :=
  gaussianCurvature_constMatrixOpen_eq_zero x

end MarketOnlyCurvature

variable {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
  {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n)

/-- **Proposition 1 (Unique geodesic characterization, `\label{prop:flat}`):** Under
`simplexMarketOnlyMetric hSigma`, a curve `γ` on `[0, 1]` between $A, B \in \Delta^{n-1}$ is a
geodesic iff its ambient weight trajectory is `directPath A B` on `[0, 1]`. -/
theorem prop_flat_geodesic_iff_directPath
    {γ : ℝ → TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)}
    (hγ0 : γ 0 = directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 0)
    (hγ1 : γ 1 = directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 1) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 (n - 1)) γ (Set.Icc 0 1) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, simplexEmbed n (γ t).ofWithMetric.1 = directPath A B t := by
  rw [directSimplexCurve_zero] at hγ0; rw [directSimplexCurve_one] at hγ1
  exact (isGeodesicCurveOn_constMatrixOpen_iff_affine hγ0 hγ1).trans
    (forall₂_congr fun _ _ ↦ chart_eq_affine_iff_embed_eq_directPath hA hB)

/-- `directSimplexCurve` is a geodesic on `[0, 1]` under `simplexMarketOnlyMetric hSigma`. -/
theorem prop_flat_isGeodesicCurveOn_directPath :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 (n - 1))
      (directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB) (Set.Icc 0 1) :=
  (prop_flat_geodesic_iff_directPath hSigma hA hB rfl rfl).mpr fun _ ht ↦
    simplexEmbed_directSimplexPoint_of_mem hA hB ht

/-- Closed-form transition energy $E[p_0] = (B - A)^\top \Sigma (B - A)$ under
`simplexMarketOnlyMetric hSigma`. -/
theorem prop_flat_transitionEnergy_directPath_eq :
    transitionEnergy (simplexMarketOnlyMetric hSigma)
        (directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB) 0 1 =
      inner ℝ (B - A) (Matrix.toEuclideanLin Sigma (B - A)) := by
  rw [directSimplexCurve_eq_affineOpenCurve]
  exact (transitionEnergy_affineOpenCurve_eq (convex_simplexChartSet n) _ _).trans
    (chartBilinear_marketOnly_sub_eq_inner Sigma hA hB)

/-- **Proposition 1 (Closed-form direct transition risk, `\label{prop:flat}`):** Under
`simplexMarketOnlyMetric hSigma`, $\mathcal{R}[p_0] = \sqrt{(B - A)^\top \Sigma (B - A)}$. -/
theorem prop_flat_transitionRisk_directPath_eq :
    transitionRisk (simplexMarketOnlyMetric hSigma)
        (directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB) 0 1 =
      √(inner ℝ (B - A) (Matrix.toEuclideanLin Sigma (B - A))) := by
  rw [directSimplexCurve_eq_affineOpenCurve]
  exact (transitionRisk_affineOpenCurve_eq (convex_simplexChartSet n) _ _).trans
    (congrArg Real.sqrt (chartBilinear_marketOnly_sub_eq_inner Sigma hA hB))

/-- Closed-form Riemannian distance between $A$ and $B$ under `simplexMarketOnlyMetric hSigma`. -/
theorem prop_flat_dist_eq :
    dist (directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 0)
        (directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 1) =
      √(inner ℝ (B - A) (Matrix.toEuclideanLin Sigma (B - A))) := by
  rw [directSimplexCurve_zero, directSimplexCurve_one]
  exact (dist_constMatrixOpen_eq (convex_simplexChartSet n) _ _).trans
    (congrArg Real.sqrt (chartBilinear_marketOnly_sub_eq_inner Sigma hA hB))

/-- **Proposition 1 (Direct rebalancing is risk-optimal, `\label{prop:flat}`):** For every `C¹`
rebalancing trajectory `γ` on `[0, 1]` from $A$ to $B$,
$\mathcal{R}[p_0] \le \mathcal{R}[\gamma]$. -/
theorem prop_flat_directPath_optimal
    {γ : ℝ → TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 0)
    (hγ1 : γ 1 = directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 1) :
    transitionRisk (simplexMarketOnlyMetric hSigma)
        (directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB) 0 1 ≤
      transitionRisk (simplexMarketOnlyMetric hSigma) γ 0 1 := by
  rw [directSimplexCurve_zero] at hγ0; rw [directSimplexCurve_one] at hγ1
  rw [directSimplexCurve_eq_affineOpenCurve]
  exact transitionRisk_affineOpenCurve_le (convex_simplexChartSet n) hγ hγ0 hγ1

/-- **Proposition 1 (Strict energy optimality of `directPath`, `\label{prop:flat}`):** Any `C¹`
curve `γ` on `[0, 1]` from $A$ to $B$ differing from `directPath A B` at some $t \in [0, 1]$ has
strictly larger `transitionEnergy` under `simplexMarketOnlyMetric hSigma`. -/
theorem prop_flat_directPath_energy_lt_of_ne
    {γ : ℝ → TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 0)
    (hγ1 : γ 1 = directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 1)
    (hne : ∃ t ∈ Set.Icc (0 : ℝ) 1, simplexEmbed n (γ t).ofWithMetric.1 ≠ directPath A B t) :
    transitionEnergy (simplexMarketOnlyMetric hSigma)
        (directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB) 0 1 <
      transitionEnergy (simplexMarketOnlyMetric hSigma) γ 0 1 := by
  rw [directSimplexCurve_zero] at hγ0; rw [directSimplexCurve_one] at hγ1
  rw [directSimplexCurve_eq_affineOpenCurve]
  obtain ⟨t, ht, hne_t⟩ := hne
  exact transitionEnergy_affineOpenCurve_lt_of_ne (convex_simplexChartSet n) hγ hγ0 hγ1
    ⟨t, ht, mt (chart_eq_affine_iff_embed_eq_directPath hA hB).mp hne_t⟩

/-- **Proposition 1 (Strict `transitionRisk` uniqueness among constant-speed curves,
`\label{prop:flat}`):** Any constant-speed `C¹` curve `γ` on `[0, 1]` from $A$ to $B$ differing
from `directPath A B` at some $t \in [0, 1]$ has strictly larger `transitionRisk` under
`simplexMarketOnlyMetric hSigma`. -/
theorem prop_flat_directPath_unique_constSpeed
    {γ : ℝ → TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 0)
    (hγ1 : γ 1 = directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB 1)
    (hspeed : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖TauCeti.Manifold.curveVelocityWithin (𝓡 (n - 1)) γ (Set.Icc 0 1) t‖ =
        ‖TauCeti.Manifold.curveVelocityWithin (𝓡 (n - 1)) γ (Set.Icc 0 1) 0‖)
    (hne : ∃ t ∈ Set.Icc (0 : ℝ) 1, simplexEmbed n (γ t).ofWithMetric.1 ≠ directPath A B t) :
    transitionRisk (simplexMarketOnlyMetric hSigma)
        (directSimplexCurve (simplexMarketOnlyMetric hSigma) hA hB) 0 1 <
      transitionRisk (simplexMarketOnlyMetric hSigma) γ 0 1 := by
  rw [directSimplexCurve_zero] at hγ0; rw [directSimplexCurve_one] at hγ1
  rw [directSimplexCurve_eq_affineOpenCurve]
  obtain ⟨t, ht, hne_t⟩ := hne
  exact transitionRisk_affineOpenCurve_lt_of_constSpeed_of_ne (convex_simplexChartSet n)
    hγ hγ0 hγ1 hspeed ⟨t, ht, mt (chart_eq_affine_iff_embed_eq_directPath hA hB).mp hne_t⟩

end MarketOnlyPropOne

/-! #### Zero-Concentration ($\kappa = 0$) and Quadratic Transaction-Cost ($\Sigma + \Lambda$)
Specializations -/

section ZeroKappaAndTransactionCosts

variable {n : ℕ} [NeZero n] {Sigma Lambda : Matrix (Fin n) (Fin n) ℝ}

/-- `TauCeti.WithMetric (simplexTransactionCostMetric ...)` is Hausdorff (`T2Space`). -/
instance instT2SpaceWithMetricSimplexTransactionCost (hSigma : Sigma.PosDef)
    (hLambda : Lambda.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    T2Space (TauCeti.WithMetric (simplexTransactionCostMetric hSigma hLambda hkappa)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t2Space

omit [NeZero n] in
private lemma gaussianCurvature_eq_zero_of_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x)}
    [T2Space (TauCeti.WithMetric g)]
    (hg : g = simplexMarketOnlyMetric hM) (x : TauCeti.WithMetric g) :
    TauCeti.Manifold.gaussianCurvature (𝓡 (n - 1)) (TauCeti.WithMetric g) x = 0 := by
  subst hg; convert prop_flat_gaussianCurvature_zero hM x

private lemma isGeodesicCurveOn_iff_directPath_of_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x)}
    [T2Space (TauCeti.WithMetric g)] (hg : g = simplexMarketOnlyMetric hM)
    {γ : ℝ → TauCeti.WithMetric g} (hγ0 : γ 0 = directSimplexCurve g hA hB 0)
    (hγ1 : γ 1 = directSimplexCurve g hA hB 1) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 (n - 1)) γ (Set.Icc 0 1) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, simplexEmbed n (γ t).ofWithMetric.1 = directPath A B t := by
  subst hg; convert prop_flat_geodesic_iff_directPath hM hA hB hγ0 hγ1

private lemma transitionRisk_directPath_le_of_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x)}
    (hg : g = simplexMarketOnlyMetric hM) {γ : ℝ → TauCeti.WithMetric g}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = directSimplexCurve g hA hB 0) (hγ1 : γ 1 = directSimplexCurve g hA hB 1) :
    transitionRisk g (directSimplexCurve g hA hB) 0 1 ≤ transitionRisk g γ 0 1 := by
  subst hg; exact prop_flat_directPath_optimal hM hA hB hγ hγ0 hγ1

/-- At $\kappa = 0$, the quadratic transaction-cost metric `simplexTransactionCostMetric` reduces
to `simplexMarketOnlyMetric (hSigma.add hLambda)`. -/
theorem simplexTransactionCostMetric_kappa_zero (hSigma : Sigma.PosDef) (hLambda : Lambda.PosDef) :
    simplexTransactionCostMetric hSigma hLambda (le_refl 0) =
      simplexMarketOnlyMetric (hSigma.add hLambda) := by
  rw [simplexTransactionCostMetric_eq_marketFisher, simplexMarketFisherMetric_kappa_zero]

/-- At $\kappa = 0$, `simplexMarketFisherMetric` has identically zero Gaussian curvature. -/
theorem gaussianCurvature_simplexMarketFisher_kappa_zero (hSigma : Sigma.PosDef)
    (x : TauCeti.WithMetric (simplexMarketFisherMetric hSigma (le_refl 0))) :
    TauCeti.Manifold.gaussianCurvature (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketFisherMetric hSigma (le_refl 0))) x = 0 :=
  gaussianCurvature_eq_zero_of_eq hSigma (simplexMarketFisherMetric_kappa_zero hSigma) x

/-- At $\kappa = 0$ and $\eta = 0$, `simplexEndoMetric` has identically zero Gaussian curvature. -/
theorem gaussianCurvature_simplexEndo_kappa_zero_eta_zero (hSigma : Sigma.PosDef)
    (C : Finset (Fin n × Fin n))
    (x : TauCeti.WithMetric (simplexEndoMetric hSigma (le_refl 0) (le_refl 0) C)) :
    TauCeti.Manifold.gaussianCurvature (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexEndoMetric hSigma (le_refl 0) (le_refl 0) C)) x = 0 :=
  gaussianCurvature_eq_zero_of_eq hSigma (simplexEndoMetric_kappa_zero_eta_zero hSigma C) x

/-- **Section 8 (`Transaction costs`, lines 677–680):** Adding a constant positive-definite
quadratic market-impact matrix $\Lambda$ at $\kappa = 0$ leaves the manifold flat ($K \equiv 0$). -/
theorem gaussianCurvature_simplexTransactionCost_kappa_zero
    (hSigma : Sigma.PosDef) (hLambda : Lambda.PosDef)
    (x : TauCeti.WithMetric (simplexTransactionCostMetric hSigma hLambda (le_refl 0))) :
    TauCeti.Manifold.gaussianCurvature (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexTransactionCostMetric hSigma hLambda (le_refl 0))) x = 0 :=
  gaussianCurvature_eq_zero_of_eq (hSigma.add hLambda)
    (simplexTransactionCostMetric_kappa_zero hSigma hLambda) x

/-- **Section 8 (`Transaction costs`, lines 677–680):** Adding a constant positive-definite
quadratic market-impact matrix $\Lambda$ at $\kappa = 0$ does not bend geodesics: the unique
geodesic between $A$ and $B$ remains `directPath A B`. -/
theorem isGeodesicCurveOn_simplexTransactionCost_kappa_zero_iff_directPath
    (hSigma : Sigma.PosDef) (hLambda : Lambda.PosDef)
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n)
    {γ : ℝ → TauCeti.WithMetric (simplexTransactionCostMetric hSigma hLambda (le_refl 0))}
    (hγ0 : γ 0 =
      directSimplexCurve (simplexTransactionCostMetric hSigma hLambda (le_refl 0)) hA hB 0)
    (hγ1 : γ 1 =
      directSimplexCurve (simplexTransactionCostMetric hSigma hLambda (le_refl 0)) hA hB 1) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 (n - 1)) γ (Set.Icc 0 1) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, simplexEmbed n (γ t).ofWithMetric.1 = directPath A B t :=
  isGeodesicCurveOn_iff_directPath_of_eq (hSigma.add hLambda) hA hB
    (simplexTransactionCostMetric_kappa_zero hSigma hLambda) hγ0 hγ1

/-- **Section 8 (`Transaction costs`, lines 677–680):** Adding $\Lambda$ reweights the direct
rebalancing risk to $\sqrt{(B - A)^\top (\Sigma + \Lambda)(B - A)}$. -/
theorem transitionRisk_simplexTransactionCost_kappa_zero_directPath_eq
    (hSigma : Sigma.PosDef) (hLambda : Lambda.PosDef)
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) :
    transitionRisk (simplexTransactionCostMetric hSigma hLambda (le_refl 0))
        (directSimplexCurve (simplexTransactionCostMetric hSigma hLambda (le_refl 0)) hA hB) 0 1 =
      √(inner ℝ (B - A) (Matrix.toEuclideanLin (Sigma + Lambda) (B - A))) := by
  rw [simplexTransactionCostMetric_kappa_zero hSigma hLambda]
  exact prop_flat_transitionRisk_directPath_eq (hSigma.add hLambda) hA hB

/-- **Section 8 (`Transaction costs`, lines 677–680):** Under $G \equiv \Sigma + \Lambda$
($\kappa = 0$), direct straight-line rebalancing remains globally risk-optimal among all `C¹`
trajectories from $A$ to $B$. -/
theorem transitionRisk_simplexTransactionCost_kappa_zero_directPath_le
    (hSigma : Sigma.PosDef) (hLambda : Lambda.PosDef)
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n)
    {γ : ℝ → TauCeti.WithMetric (simplexTransactionCostMetric hSigma hLambda (le_refl 0))}
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 =
      directSimplexCurve (simplexTransactionCostMetric hSigma hLambda (le_refl 0)) hA hB 0)
    (hγ1 : γ 1 =
      directSimplexCurve (simplexTransactionCostMetric hSigma hLambda (le_refl 0)) hA hB 1) :
    transitionRisk (simplexTransactionCostMetric hSigma hLambda (le_refl 0))
        (directSimplexCurve (simplexTransactionCostMetric hSigma hLambda (le_refl 0)) hA hB) 0 1 ≤
      transitionRisk (simplexTransactionCostMetric hSigma hLambda (le_refl 0)) γ 0 1 :=
  transitionRisk_directPath_le_of_eq (hSigma.add hLambda) hA hB
    (simplexTransactionCostMetric_kappa_zero hSigma hLambda) hγ hγ0 hγ1

end ZeroKappaAndTransactionCosts

end PropositionOneAndReductions

end Papers.arxiv_2609_22459

end
end
