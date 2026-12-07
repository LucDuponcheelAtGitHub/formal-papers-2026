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
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Coordinate Riemann Tensor, 2D Gaussian Curvature Bridge, and Pure Fisher–Rao Geometry

This module formalizes the coordinate Riemann curvature tensor, coordinate jet expansions, the
exact bridge to `TauCeti.Manifold.gaussianCurvature` in dimension 2, the sign discrepancy of Eq.
(12) ($R_{1212} / \det g = -K_{\mathrm{Gauss}}$), and the constant-curvature spherical-octant
geometry of the pure Fisher–Rao metric from Sections 3.6 and 6.2 of
`paper.tex` (`arXiv:2609.22459`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.22459».coordRiemannTensor`, `Papers.«arxiv-2609.22459».coordRiemannLowered`,
  `Papers.«arxiv-2609.22459».paperCurvatureFormula`,
  `Papers.«arxiv-2609.22459».matrixMetricFirstJet`,
  `Papers.«arxiv-2609.22459».matrixMetricSecondJet`: coordinate Riemann tensor $R^\ell_{\ ijk}$,
  lowered tensor $R_{ijkl}$, Eq. (12) quotient $R_{1212} / \det g$, and chart metric jets.
* `Papers.«arxiv-2609.22459».coordRiemannTensor_eq_riemannOfJet`,
  `Papers.«arxiv-2609.22459».scalarCurvature_withMetric_open_eq`,
  `Papers.«arxiv-2609.22459».gaussianCurvature_withMetric_open_dim2`,
  `Papers.«arxiv-2609.22459».paperCurvatureFormula_eq_neg_gaussianCurvature`,
  `Papers.«arxiv-2609.22459».coordRiemannLowered_0110_eq_of_jet`: manifold curvature bridges.
* `Papers.«arxiv-2609.22459».fisherSphereMap`,
  `Papers.«arxiv-2609.22459».gaussianCurvature_simplexPureFisher_dim3`,
  `Papers.«arxiv-2609.22459».paperCurvatureFormula_simplexPureFisher_dim3`: spherical-octant map
  $w \mapsto 2\sqrt{\kappa w}$ of squared norm $4\kappa$, proving constant intrinsic curvature
  $+1 / (4\kappa) > 0$ on the $3$-asset pure Fisher–Rao manifold while Eq. (12) evaluates to
  $-1 / (4\kappa) < 0$.

## Source correspondence

* `paper.tex`, §3.6 (Eq. (12), lines 327–340) and §6.2
  (lines 511–526).
-/

public section
noncomputable section

namespace Papers.arxiv_2609_22459

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix Topology

/-! ### 1. Coordinate Riemann Tensor and 2D Gaussian Curvature Bridge (§3.6, Eq. (12)) -/

section CoordinateRiemannAndGaussianBridge

/-- Coordinate `(1, 3)` Riemann curvature tensor $R^l_{\ ijk}(u)$ matching Eq. (12) verbatim. -/
def coordRiemannTensor {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i j k l : Fin d) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (coordChristoffelSymbol g j k l) u (euclideanBasis d i) -
    fderiv ℝ (coordChristoffelSymbol g i k l) u (euclideanBasis d j) +
    ∑ m : Fin d, (coordChristoffelSymbol g i m l u * coordChristoffelSymbol g j k m u -
      coordChristoffelSymbol g j m l u * coordChristoffelSymbol g i k m u)

/-- Definitional unfolding of `coordRiemannTensor`. -/
theorem coordRiemannTensor_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i j k l : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordRiemannTensor g i j k l u =
      fderiv ℝ (coordChristoffelSymbol g j k l) u (euclideanBasis d i) -
        fderiv ℝ (coordChristoffelSymbol g i k l) u (euclideanBasis d j) +
        ∑ m : Fin d, (coordChristoffelSymbol g i m l u * coordChristoffelSymbol g j k m u -
          coordChristoffelSymbol g j m l u * coordChristoffelSymbol g i k m u) := by
  rfl

/-- Antisymmetry of `coordRiemannTensor` in its first two indices `i, j`. -/
theorem coordRiemannTensor_antisymm_first {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i j k l : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordRiemannTensor g i j k l u = -coordRiemannTensor g j i k l u := by
  simp only [coordRiemannTensor_def]
  have hsum : (∑ m : Fin d, (coordChristoffelSymbol g i m l u * coordChristoffelSymbol g j k m u -
        coordChristoffelSymbol g j m l u * coordChristoffelSymbol g i k m u)) =
      -(∑ m : Fin d, (coordChristoffelSymbol g j m l u * coordChristoffelSymbol g i k m u -
        coordChristoffelSymbol g i m l u * coordChristoffelSymbol g j k m u)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- A constant matrix field has vanishing coordinate Riemann tensor everywhere. -/
theorem coordRiemannTensor_const {d : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (i j k l : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordRiemannTensor (fun _ ↦ G₀) i j k l u = 0 := by
  have hΓ (a b c : Fin d) : coordChristoffelSymbol (fun _ ↦ G₀) a b c = fun _ ↦ 0 :=
    funext (coordChristoffelSymbol_const G₀ a b c)
  simp [coordRiemannTensor_def, hΓ]

/-- Metric-lowered coordinate Riemann tensor $R_{ijkl}(u) = \sum_m g_{lm}(u)\,R^m_{\ ijk}(u)$. -/
def coordRiemannLowered {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i j k l : Fin d) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m : Fin d, g u l m * coordRiemannTensor g i j k m u

/-- Definitional unfolding of `coordRiemannLowered`. -/
theorem coordRiemannLowered_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i j k l : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordRiemannLowered g i j k l u = ∑ m : Fin d, g u l m * coordRiemannTensor g i j k m u := by
  rfl

/-- A constant matrix field has vanishing lowered coordinate Riemann tensor everywhere. -/
theorem coordRiemannLowered_const {d : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (i j k l : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordRiemannLowered (fun _ ↦ G₀) i j k l u = 0 := by
  simp [coordRiemannLowered_def, coordRiemannTensor_const]

/-- The literal Eq. (12) curvature quotient $R_{1212}(u) / \det g(u)$ on $\mathbb{R}^2$. -/
def paperCurvatureFormula (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  coordRiemannLowered g 0 1 0 1 u / (g u).det

/-- Definitional unfolding of `paperCurvatureFormula`. -/
theorem paperCurvatureFormula_def (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    paperCurvatureFormula g u = coordRiemannLowered g 0 1 0 1 u / (g u).det := by
  rfl

/-- A constant $2 \times 2$ matrix field gives `paperCurvatureFormula = 0` everywhere. -/
theorem paperCurvatureFormula_const (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    paperCurvatureFormula (fun _ ↦ G₀) u = 0 := by
  simp [paperCurvatureFormula_def, coordRiemannLowered_const]

/-- First coordinate jet $\partial_k g_{ij}(u)$ of a matrix field `g` in `euclideanBasis d`. -/
def matrixMetricFirstJet {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) : ℝ :=
  fderiv ℝ (fun z ↦ g z i j) u (euclideanBasis d k)

/-- Definitional unfolding of `matrixMetricFirstJet`. -/
theorem matrixMetricFirstJet_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    matrixMetricFirstJet g u k i j = fderiv ℝ (fun z ↦ g z i j) u (euclideanBasis d k) := by
  rfl

/-- Second coordinate jet $\partial_m \partial_k g_{ij}(u)$ of a matrix field `g`. -/
def matrixMetricSecondJet {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (m k i j : Fin d) : ℝ :=
  fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ g w i j) z (euclideanBasis d k)) u (euclideanBasis d m)

/-- Definitional unfolding of `matrixMetricSecondJet`. -/
theorem matrixMetricSecondJet_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (m k i j : Fin d) :
    matrixMetricSecondJet g u m k i j =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ g w i j) z (euclideanBasis d k)) u
        (euclideanBasis d m) := by
  rfl

/-- `coordChristoffelSymbol` agrees identically with `TauCeti.Manifold.christoffelOfJet`. -/
theorem coordChristoffelSymbol_eq_christoffelOfJet {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i j k : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordChristoffelSymbol g i j k u =
      TauCeti.Manifold.christoffelOfJet (g u) (matrixMetricFirstJet g u) i j k := by
  rw [coordChristoffelSymbol_def, TauCeti.Manifold.christoffelOfJet_def]; rfl

section OpenMatrixBridge

variable {d : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {g_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U}
  {hg_pos : ∀ x ∈ U, (g_mat x).PosDef}

private lemma toMatrix₂_euclideanBasis_matrixBilinearForm' (A : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.toMatrix₂ (euclideanBasis d) (euclideanBasis d)
      (TauCeti.Manifold.matrixBilinearForm A).toBilinForm = A := by
  ext i j; simp [LinearMap.toMatrix₂_apply, TauCeti.Manifold.matrixBilinearForm_apply]

private lemma bilinearForm_jets_on_open
    {F : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hF : ∀ {z : EuclideanSpace ℝ (Fin d)}, z ∈ (U : Set _) →
      F z = TauCeti.Manifold.matrixBilinearForm (g_mat z))
    {z₀ : EuclideanSpace ℝ (Fin d)} (hz₀ : z₀ ∈ (U : Set _)) :
    (fun k a b ↦ fderiv ℝ (fun z ↦ F z (euclideanBasis d a) (euclideanBasis d b)) z₀
        (euclideanBasis d k)) = matrixMetricFirstJet g_mat z₀ ∧
      (fun m k a b ↦ fderiv ℝ (fun z ↦ fderiv ℝ
        (fun w ↦ F w (euclideanBasis d a) (euclideanBasis d b)) z (euclideanBasis d k)) z₀
        (euclideanBasis d m)) = matrixMetricSecondJet g_mat z₀ := by
  have hloc : ∀ {z : EuclideanSpace ℝ (Fin d)}, z ∈ (U : Set _) → ∀ a b : Fin d,
      (fun w ↦ F w (euclideanBasis d a) (euclideanBasis d b)) =ᶠ[𝓝 z] fun w ↦ g_mat w a b :=
    fun hz a b ↦ Filter.eventually_of_mem (U.isOpen.mem_nhds hz) fun w hw ↦ by
      dsimp only; rw [hF hw]; simp [TauCeti.Manifold.matrixBilinearForm_apply]
  refine ⟨by ext k a b; rw [(hloc hz₀ a b).fderiv_eq, matrixMetricFirstJet_def], ?_⟩
  ext m k a b
  have hev2 : (fun z ↦ fderiv ℝ (fun w ↦ F w (euclideanBasis d a) (euclideanBasis d b)) z
      (euclideanBasis d k)) =ᶠ[𝓝 z₀]
      (fun z ↦ fderiv ℝ (fun w ↦ g_mat w a b) z (euclideanBasis d k)) :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds hz₀) fun z hz ↦ by
      dsimp only; rw [(hloc hz a b).fderiv_eq]
  rw [hev2.fderiv_eq, matrixMetricSecondJet_def]

/-- Directional derivatives of `coordChristoffelSymbol` on `U` coincide with
`TauCeti.Manifold.christoffelDerivOfJet`. -/
theorem fderiv_coordChristoffelSymbol_eq_christoffelDerivOfJet
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U)
    (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d))))
    (m i j k : Fin d) :
    fderiv ℝ (coordChristoffelSymbol g_mat i j k) z (euclideanBasis d m) =
      TauCeti.Manifold.christoffelDerivOfJet (g_mat z) (matrixMetricFirstJet g_mat z)
        (matrixMetricSecondJet g_mat z) m i j k := by
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun y ↦ TauCeti.Manifold.matrixBilinearForm (g_mat y)
  have hG2 : ContDiffAt ℝ 2 G z :=
    (contDiffAt_matrixBilinearForm_open hg_smooth hz).of_le (WithTop.coe_le_coe.mpr le_top)
  have hsymm {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ (U : Set _)) :
      LinearMap.IsSymm (G y).toBilinForm :=
    LinearMap.BilinForm.isSymm_iff.mp
      ⟨fun v w ↦ TauCeti.Manifold.matrixBilinearForm_symm (hg_pos y hy).isHermitian v w⟩
  have hev : coordChristoffelSymbol g_mat i j k =ᶠ[𝓝 z] fun y ↦ (euclideanBasis d).repr
      (TauCeti.Manifold.christoffelSecondKind G y (euclideanBasis d i) (euclideanBasis d j)) k :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds hz) fun y hy ↦ by
      dsimp only
      have hdiff := (contDiffAt_matrixBilinearForm_open hg_smooth hy).differentiableAt (by simp)
      rw [TauCeti.Manifold.repr_christoffelSecondKind_eq_christoffelOfJet (euclideanBasis d) hdiff
        (hsymm hy) i j k, toMatrix₂_euclideanBasis_matrixBilinearForm',
        coordChristoffelSymbol_eq_christoffelOfJet,
        (bilinearForm_jets_on_open (U := U) (g_mat := g_mat) (fun _ ↦ rfl) hy).1]
  obtain ⟨hj1, hj2⟩ := bilinearForm_jets_on_open (U := U) (g_mat := g_mat) (fun _ ↦ rfl) hz
  rw [hev.fderiv_eq,
    TauCeti.Manifold.fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet (euclideanBasis d)
      hG2 (hsymm hz) (nondegenerate_matrixBilinearForm_open hg_pos hz) m i j k,
    toMatrix₂_euclideanBasis_matrixBilinearForm', hj1, hj2]

/-- On `U`, `coordRiemannTensor` coincides identically with `TauCeti.Manifold.riemannOfJet`. -/
theorem coordRiemannTensor_eq_riemannOfJet
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U) (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d))))
    (i j k l : Fin d) :
    coordRiemannTensor g_mat i j k l z =
      TauCeti.Manifold.riemannOfJet (g_mat z) (matrixMetricFirstJet g_mat z)
        (matrixMetricSecondJet g_mat z) i j k l := by
  rw [coordRiemannTensor_def, TauCeti.Manifold.riemannOfJet_def,
    fderiv_coordChristoffelSymbol_eq_christoffelDerivOfJet hg_smooth hg_pos hz i j k l,
    fderiv_coordChristoffelSymbol_eq_christoffelDerivOfJet hg_smooth hg_pos hz j i k l]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [coordChristoffelSymbol_eq_christoffelOfJet]; ring

private lemma mem_extChartAt_source_withMetric_open' {m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    (x₀ y : TauCeti.WithMetric gM) : y ∈ (extChartAt (𝓡 d) x₀).source := by
  rw [extChartAt_source]
  change y.ofWithMetric ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x₀.ofWithMetric).source
  simp [TopologicalSpace.Opens.chartAt_eq]

private lemma extChartAt_withMetric_open_apply' {m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    (x₀ y : TauCeti.WithMetric gM) : extChartAt (𝓡 d) x₀ y = y.ofWithMetric.1 := by
  rw [TauCeti.WithMetric.extChartAt_apply]; rfl

private lemma chartMetric_withMetric_metric_open
    (x₀ : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    (TauCeti.WithMetric.metric
      (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)).toNondegenerateMetric.chartMetric
        x₀ z = TauCeti.Manifold.matrixBilinearForm (g_mat z) := by
  have heq : (TauCeti.WithMetric.metric
      (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)).toNondegenerateMetric =
    TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 d)
      (TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) := by
    ext p v w
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]; rfl
  rw [heq, chartMetric_withMetric_open x₀ hz]

/-- Scalar curvature on `TauCeti.WithMetric (openMatrixRiemannianMetric ...)` via jets. -/
theorem scalarCurvature_withMetric_open_eq_jet
    (y : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      (TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))).scalarCurvature
        y =
      TauCeti.Manifold.scalarCurvatureOfJet (g_mat y.ofWithMetric.1)
        (matrixMetricFirstJet g_mat y.ofWithMetric.1)
        (matrixMetricSecondJet g_mat y.ofWithMetric.1) := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  have hy_int : extChartAt (𝓡 d) y y ∈ interior (Set.range (𝓡 d)) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact Set.mem_univ _
  obtain ⟨hj1, hj2⟩ := bilinearForm_jets_on_open (g_mat := g_mat)
    (fun hz ↦ chartMetric_withMetric_metric_open
      (hg_smooth := hg_smooth) (hg_pos := hg_pos) y hz) y.ofWithMetric.2
  rw [((TauCeti.WithMetric.metric gM).scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl
      y).symm,
    (TauCeti.WithMetric.metric gM).scalarCurvature_eq_scalarCurvatureOfJet (euclideanBasis d)
      (mem_extChartAt_source_withMetric_open' y y) hy_int,
    extChartAt_withMetric_open_apply' y y,
    chartMetric_withMetric_metric_open (hg_smooth := hg_smooth) (hg_pos := hg_pos) y
      y.ofWithMetric.2,
    toMatrix₂_euclideanBasis_matrixBilinearForm', hj1, hj2]

/-- Scalar curvature on `TauCeti.WithMetric (openMatrixRiemannianMetric ...)` expressed via
`coordRiemannTensor`. -/
theorem scalarCurvature_withMetric_open_eq
    (y : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      (TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))).scalarCurvature
        y =
      ∑ j : Fin d, ∑ k : Fin d,
        (g_mat y.ofWithMetric.1)⁻¹ j k *
          ∑ i : Fin d, coordRiemannTensor g_mat i j k i y.ofWithMetric.1 := by
  rw [scalarCurvature_withMetric_open_eq_jet, TauCeti.Manifold.scalarCurvatureOfJet_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  exact Finset.sum_congr rfl fun i _ ↦
    (coordRiemannTensor_eq_riemannOfJet hg_smooth hg_pos y.ofWithMetric.2 i j k i).symm

/-- Evaluating `CovariantDerivative.riemannCurvatureTensor` on the coordinate frame vectors yields
`coordRiemannLowered g_mat i j k l y.ofWithMetric.1`. -/
theorem riemannCurvatureTensor_withMetric_open_eq_coordRiemannLowered
    (y : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    (i j k l : Fin d) :
    let e := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) y
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      (TauCeti.WithMetric
        (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))).riemannCurvatureTensor y
      (e.localFrame (euclideanBasis d) i y) (e.localFrame (euclideanBasis d) j y)
      (e.localFrame (euclideanBasis d) k y) (e.localFrame (euclideanBasis d) l y) =
    coordRiemannLowered g_mat i j k l y.ofWithMetric.1 := by
  intro e
  let M := TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)
  let cov := CovariantDerivative.leviCivitaConnection (𝓡 d) M
  have hy_src : y ∈ (extChartAt (𝓡 d) y).source := mem_extChartAt_source_withMetric_open' y y
  have hbase : y ∈ e.baseSet := by simp [e]
  have hy_int : extChartAt (𝓡 d) y y ∈ interior (Set.range (𝓡 d)) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact Set.mem_univ _
  let _ : IsManifold (𝓡 d) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 d) (∞ : ℕ∞ω) M)
  have : ContMDiffCovariantDerivativeOn (EuclideanSpace ℝ (Fin d)) 1 cov.toFun e.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      e.open_baseSet (WithTop.coe_le_coe.2 le_top) (WithTop.coe_le_coe.2 le_top)
  open TauCeti.Manifold.ContMDiffNondegenerateMetric in
  have hlc := isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection (𝓡 d) M
  have hframe (a : Fin d) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 d) (∞ : ℕ∞ω) (euclideanBasis d) a
  have : IsManifold (𝓡 d) (1 + 1) M :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top)
  have : ContMDiffVectorBundle 1 (EuclideanSpace ℝ (Fin d))
      (TangentSpace (𝓡 d) : M → Type _) (𝓡 d) := TangentBundle.contMDiffVectorBundle
  rw [CovariantDerivative.riemannCurvatureTensor_apply,
    cov.curvatureTensor_apply_of_contMDiffOn y e.open_baseSet hbase (hframe i) (hframe j)
      (hframe k)]
  set B := e.basisAt (euclideanBasis d) hbase
  set V := cov.curvatureOperator (e.localFrame (euclideanBasis d) i)
    (e.localFrame (euclideanBasis d) j) (e.localFrame (euclideanBasis d) k) y
  rw [(B.sum_repr V).symm, sum_inner, coordRiemannLowered_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcast (a : Fin d) :
      tangentSpaceCastModel (𝓡 d) y (e.localFrame (euclideanBasis d) a y) = euclideanBasis d a := by
    rw [e.localFrame_apply_of_mem_baseSet (euclideanBasis d) hbase]
    exact trivializationAt_symm_withMetric_open y y (euclideanBasis d a)
  have hcoeff : B.repr V m = coordRiemannTensor g_mat i j k m y.ofWithMetric.1 := by
    have hc := hlc.localFrameCoeff_curvatureOperator_eq_riemannOfJet (euclideanBasis d) hy_src
      hy_int i j k m
    rw [e.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡 d) (euclideanBasis d) hbase] at hc
    change B.repr V m = _ at hc
    obtain ⟨hj1, hj2⟩ := bilinearForm_jets_on_open (g_mat := g_mat)
      (fun hz ↦ chartMetric_withMetric_open (hg_smooth := hg_smooth) (hg_pos := hg_pos) y hz)
      y.ofWithMetric.2
    rw [hc, extChartAt_withMetric_open_apply' y y, chartMetric_withMetric_open y y.ofWithMetric.2,
      toMatrix₂_euclideanBasis_matrixBilinearForm', hj1, hj2,
      ← coordRiemannTensor_eq_riemannOfJet hg_smooth hg_pos y.ofWithMetric.2]
  rw [real_inner_smul_left, hcoeff,
    (e.localFrame_apply_of_mem_baseSet (euclideanBasis d) hbase).symm,
    inner_withMetric_openMatrixRiemannianMetric, hcast m, hcast l]
  have hinner : (∑ a : Fin d, ∑ b : Fin d,
      g_mat y.ofWithMetric.1 a b * euclideanBasis d m a * euclideanBasis d l b) =
      g_mat y.ofWithMetric.1 l m := by
    simp only [euclideanBasis_apply]
    rw [Finset.sum_eq_single m (fun a _ ha ↦ by simp [ha.symm]) (by simp),
      Finset.sum_eq_single l (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
    simpa using (hg_pos _ y.ofWithMetric.2).isHermitian.apply l m
  rw [hinner, mul_comm]

/-- Antisymmetry of `coordRiemannLowered` in its first pair of indices on `U`. -/
theorem coordRiemannLowered_antisymm_first
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U) (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d))))
    (i j k l : Fin d) :
    coordRiemannLowered g_mat i j k l z = -coordRiemannLowered g_mat j i k l z := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  let y : TauCeti.WithMetric gM := TauCeti.WithMetric.toWithMetric gM ⟨z, hz⟩
  have hy : y.ofWithMetric.1 = z := rfl
  rw [← hy, ← riemannCurvatureTensor_withMetric_open_eq_coordRiemannLowered y,
    ← riemannCurvatureTensor_withMetric_open_eq_coordRiemannLowered y]
  exact (CovariantDerivative.leviCivitaConnection (𝓡 d)
    (TauCeti.WithMetric gM)).riemannCurvatureTensor_antisymm_first y _ _ _ _

/-- Antisymmetry of `coordRiemannLowered` in its last pair of indices on `U`. -/
theorem coordRiemannLowered_antisymm_last
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U) (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d))))
    (i j k l : Fin d) :
    coordRiemannLowered g_mat i j k l z = -coordRiemannLowered g_mat i j l k z := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  let M := TauCeti.WithMetric gM
  let y : M := TauCeti.WithMetric.toWithMetric gM ⟨z, hz⟩
  have hy : y.ofWithMetric.1 = z := rfl
  have : IsContMDiffRiemannianBundle (𝓡 d) 2 (EuclideanSpace ℝ (Fin d))
      (TangentSpace (𝓡 d) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top)
  rw [← hy, ← riemannCurvatureTensor_withMetric_open_eq_coordRiemannLowered y,
    ← riemannCurvatureTensor_withMetric_open_eq_coordRiemannLowered y]
  exact CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
    (CovariantDerivative.leviCivitaConnection (𝓡 d) M)
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 d)) y _ _ _ _

/-- Diagonal vanishing of `coordRiemannLowered` in the first two indices on `U`. -/
theorem coordRiemannLowered_self_first
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U) (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d))))
    (i k l : Fin d) : coordRiemannLowered g_mat i i k l z = 0 := by
  linarith [coordRiemannLowered_antisymm_first hg_smooth hg_pos hz i i k l]

/-- Diagonal vanishing of `coordRiemannLowered` in the last two indices on `U`. -/
theorem coordRiemannLowered_self_last
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U) (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d))))
    (i j k : Fin d) : coordRiemannLowered g_mat i j k k z = 0 := by
  linarith [coordRiemannLowered_antisymm_last hg_smooth hg_pos hz i j k k]

/-- Raising the fourth index of `coordRiemannLowered` recovers `coordRiemannTensor` on `U`. -/
theorem coordRiemannTensor_eq_sum_inv_mul_coordRiemannLowered (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d))))
    (i j k p : Fin d) :
    coordRiemannTensor g_mat i j k p z =
      ∑ l : Fin d, (g_mat z)⁻¹ p l * coordRiemannLowered g_mat i j k l z := by
  have hinv : (g_mat z)⁻¹ * g_mat z = 1 :=
    Matrix.nonsing_inv_mul (g_mat z) (isUnit_iff_ne_zero.mpr (hg_pos z hz).det_pos.ne')
  simp_rw [coordRiemannLowered_def, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have hsum (m : Fin d) :
      (∑ l : Fin d, (g_mat z)⁻¹ p l * g_mat z l m * coordRiemannTensor g_mat i j k m z) =
        ((g_mat z)⁻¹ * g_mat z) p m * coordRiemannTensor g_mat i j k m z := by
    rw [← Finset.sum_mul, Matrix.mul_apply]
  simp_rw [hsum, hinv, Matrix.one_apply]; simp

end OpenMatrixBridge

section SurfaceBridge

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
  {g_mat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U}
  {hg_pos : ∀ x ∈ U, (g_mat x).PosDef}

/-- Explicit $2 \times 2$ inverse entries of a symmetric matrix with nonzero determinant. -/
theorem inv_fin2_entries {A : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : A 1 0 = A 0 1) (hdet : A.det ≠ 0) :
    A⁻¹ 0 0 = A 1 1 / A.det ∧ A⁻¹ 1 1 = A 0 0 / A.det ∧
      A⁻¹ 0 1 = -A 0 1 / A.det ∧ A⁻¹ 1 0 = -A 0 1 / A.det := by
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have h00 : A 0 0 * A⁻¹ 0 0 + A 0 1 * A⁻¹ 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 0 0) hmul
  have h01 : A 0 0 * A⁻¹ 0 1 + A 0 1 * A⁻¹ 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 0 1) hmul
  have h10 : A 0 1 * A⁻¹ 0 0 + A 1 1 * A⁻¹ 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hsymm] using congrArg (fun M ↦ M 1 0) hmul
  have h11 : A 0 1 * A⁻¹ 0 1 + A 1 1 * A⁻¹ 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hsymm] using congrArg (fun M ↦ M 1 1) hmul
  have hd : A.det = A 0 0 * A 1 1 - A 0 1 * A 0 1 := by rw [Matrix.det_fin_two, hsymm]
  refine ⟨eq_div_iff hdet |>.mpr ?_, eq_div_iff hdet |>.mpr ?_,
    eq_div_iff hdet |>.mpr ?_, eq_div_iff hdet |>.mpr ?_⟩
  · rw [hd]; linear_combination A 1 1 * h00 - A 0 1 * h10
  · rw [hd]; linear_combination A 0 0 * h11 - A 0 1 * h01
  · rw [hd]; linear_combination A 1 1 * h01 - A 0 1 * h11
  · rw [hd]; linear_combination A 0 0 * h10 - A 0 1 * h00

/-- Lowering the upper index of $R^m_{\ ijk}$ into the first slot ($g_{0m} R^m_{\ 101}$) yields
`coordRiemannLowered g_mat 0 1 0 1 z`, confirming the Eq. (12) sign relation under both
conventions. -/
theorem sum_first_slot_eq_coordRiemannLowered_0101
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U) (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    (∑ m : Fin 2, g_mat z 0 m * coordRiemannTensor g_mat 1 0 1 m z) =
      coordRiemannLowered g_mat 0 1 0 1 z := by
  rw [← coordRiemannLowered_def g_mat 1 0 1 0 z,
    coordRiemannLowered_antisymm_first hg_smooth hg_pos hz 1 0 1 0,
    coordRiemannLowered_antisymm_last hg_smooth hg_pos hz 0 1 1 0, neg_neg]

/-- **Intrinsic Gaussian curvature of a 2D open matrix metric:** on $U \subseteq \mathbb{R}^2$,
`TauCeti.Manifold.gaussianCurvature` equals $R_{0110}(z) / \det g(z) = -R_{0101}(z) / \det g(z)$. -/
theorem gaussianCurvature_withMetric_open_dim2
    (y : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) :
    TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) y =
    coordRiemannLowered g_mat 0 1 1 0 y.ofWithMetric.1 / (g_mat y.ofWithMetric.1).det := by
  have hz : y.ofWithMetric.1 ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) := y.ofWithMetric.2
  rw [TauCeti.Manifold.gaussianCurvature_def, scalarCurvature_withMetric_open_eq]
  have hterm (j k i : Fin 2) :=
    coordRiemannTensor_eq_sum_inv_mul_coordRiemannLowered hg_pos hz i j k i
  have hinner_sum (j k : Fin 2) :
      (∑ i : Fin 2, coordRiemannTensor g_mat i j k i y.ofWithMetric.1) =
        ((g_mat y.ofWithMetric.1)⁻¹ 0 0 * coordRiemannLowered g_mat 0 j k 0 y.ofWithMetric.1 +
          (g_mat y.ofWithMetric.1)⁻¹ 0 1 * coordRiemannLowered g_mat 0 j k 1 y.ofWithMetric.1) +
        ((g_mat y.ofWithMetric.1)⁻¹ 1 0 * coordRiemannLowered g_mat 1 j k 0 y.ofWithMetric.1 +
          (g_mat y.ofWithMetric.1)⁻¹ 1 1 * coordRiemannLowered g_mat 1 j k 1 y.ofWithMetric.1) := by
    rw [Fin.sum_univ_two, hterm j k 0, hterm j k 1, Fin.sum_univ_two, Fin.sum_univ_two]
  simp_rw [hinner_sum]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 (k l : Fin 2) := coordRiemannLowered_self_first hg_smooth hg_pos hz 0 k l
  have h11 (k l : Fin 2) := coordRiemannLowered_self_first hg_smooth hg_pos hz 1 k l
  have hl00 (i j : Fin 2) := coordRiemannLowered_self_last hg_smooth hg_pos hz i j 0
  have hl11 (i j : Fin 2) := coordRiemannLowered_self_last hg_smooth hg_pos hz i j 1
  have h0101 := coordRiemannLowered_antisymm_last hg_smooth hg_pos hz 0 1 0 1
  have h1001 : coordRiemannLowered g_mat 1 0 0 1 y.ofWithMetric.1 =
      coordRiemannLowered g_mat 0 1 1 0 y.ofWithMetric.1 := by
    rw [coordRiemannLowered_antisymm_first hg_smooth hg_pos hz 1 0 0 1, h0101, neg_neg]
  have h1010 := coordRiemannLowered_antisymm_first hg_smooth hg_pos hz 1 0 1 0
  rw [h00 0 0, h00 0 1, h00 1 0, h00 1 1, h11 0 0, h11 0 1, h11 1 0, h11 1 1,
    hl00 1 0, hl00 0 1, hl11 1 0, hl11 0 1, h0101, h1001, h1010]
  have hdet2 : (g_mat y.ofWithMetric.1)⁻¹ 0 0 * (g_mat y.ofWithMetric.1)⁻¹ 1 1 -
      (g_mat y.ofWithMetric.1)⁻¹ 0 1 * (g_mat y.ofWithMetric.1)⁻¹ 1 0 =
      ((g_mat y.ofWithMetric.1).det)⁻¹ := by
    rw [← Matrix.det_fin_two, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  linear_combination coordRiemannLowered g_mat 0 1 1 0 y.ofWithMetric.1 * hdet2

/-- **Sign discrepancy of Eq. (12):** on any smooth two-dimensional open matrix Riemannian
manifold, $R_{1212} / \det g$ in Eq. (12) equals `-TauCeti.Manifold.gaussianCurvature`. -/
theorem paperCurvatureFormula_eq_neg_gaussianCurvature
    (y : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) :
    paperCurvatureFormula g_mat y.ofWithMetric.1 =
      -TauCeti.Manifold.gaussianCurvature (𝓡 2)
        (TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) y := by
  rw [paperCurvatureFormula_def, gaussianCurvature_withMetric_open_dim2,
    coordRiemannLowered_antisymm_last hg_smooth hg_pos y.ofWithMetric.2 0 1 0 1, neg_div]

private lemma sum_mul_christoffelOfJet_fin2 {g : Matrix (Fin 2) (Fin 2) ℝ}
    (dg : Fin 2 → Fin 2 → Fin 2 → ℝ) (hinv : g * g⁻¹ = 1) (m i j : Fin 2) :
    ∑ l : Fin 2, g m l * TauCeti.Manifold.christoffelOfJet g dg i j l =
      2⁻¹ * (dg i j m + dg j i m - dg m i j) := by
  simp only [TauCeti.Manifold.christoffelOfJet_def, Fin.sum_univ_two]
  have h1 : g m 0 * (2⁻¹ * (g⁻¹ 0 0 * (dg i j 0 + dg j i 0 - dg 0 i j) +
        g⁻¹ 0 1 * (dg i j 1 + dg j i 1 - dg 1 i j))) +
      g m 1 * (2⁻¹ * (g⁻¹ 1 0 * (dg i j 0 + dg j i 0 - dg 0 i j) +
        g⁻¹ 1 1 * (dg i j 1 + dg j i 1 - dg 1 i j))) =
      2⁻¹ * ((g * g⁻¹) m 0 * (dg i j 0 + dg j i 0 - dg 0 i j) +
        (g * g⁻¹) m 1 * (dg i j 1 + dg j i 1 - dg 1 i j)) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [h1, hinv]; fin_cases m <;> simp [Matrix.one_apply]

private lemma sum_mul_christoffelDerivOfJet_fin2 {g : Matrix (Fin 2) (Fin 2) ℝ}
    (dg : Fin 2 → Fin 2 → Fin 2 → ℝ) (ddg : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hinv : g * g⁻¹ = 1) (m a b c : Fin 2) :
    ∑ l : Fin 2, g m l * TauCeti.Manifold.christoffelDerivOfJet g dg ddg a b c l =
      2⁻¹ * (ddg a b c m + ddg a c b m - ddg a m b c) -
        ∑ q : Fin 2, dg a q m * TauCeti.Manifold.christoffelOfJet g dg b c q := by
  simp only [TauCeti.Manifold.christoffelDerivOfJet_def, Fin.sum_univ_two]
  set E : Fin 2 → ℝ := fun r ↦ 2⁻¹ * (ddg a b c r + ddg a c b r - ddg a r b c) -
    (dg a 0 r * TauCeti.Manifold.christoffelOfJet g dg b c 0 +
      dg a 1 r * TauCeti.Manifold.christoffelOfJet g dg b c 1)
  have h1 : g m 0 * (g⁻¹ 0 0 * E 0 + g⁻¹ 0 1 * E 1) +
      g m 1 * (g⁻¹ 1 0 * E 0 + g⁻¹ 1 1 * E 1) =
      (g * g⁻¹) m 0 * E 0 + (g * g⁻¹) m 1 * E 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [h1, hinv]; fin_cases m <;> simp [Matrix.one_apply, E]

private lemma hasSymmDerivAt_jet_symm {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {g_mat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    (∀ k : Fin 2, matrixMetricFirstJet g_mat z k 1 0 = matrixMetricFirstJet g_mat z k 0 1) ∧
      (∀ m k : Fin 2, matrixMetricSecondJet g_mat z m k 1 0 =
        matrixMetricSecondJet g_mat z m k 0 1) := by
  have hsymm_at : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ (U : Set _) →
      (fun y ↦ g_mat y 1 0) =ᶠ[𝓝 w] fun y ↦ g_mat y 0 1 :=
    fun hw ↦ Filter.eventually_of_mem (U.isOpen.mem_nhds hw) fun y hy ↦ by
      dsimp only; simpa using (hg_pos y hy).isHermitian.apply 0 1
  refine ⟨fun k ↦ by rw [matrixMetricFirstJet_def, matrixMetricFirstJet_def,
      (hsymm_at hz).fderiv_eq], fun m k ↦ ?_⟩
  have hev : (fun w ↦ fderiv ℝ (fun y ↦ g_mat y 1 0) w (euclideanBasis 2 k)) =ᶠ[𝓝 z]
      (fun w ↦ fderiv ℝ (fun y ↦ g_mat y 0 1) w (euclideanBasis 2 k)) :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds hz) fun w hw ↦ by
      dsimp only; rw [(hsymm_at hw).fderiv_eq]
  rw [matrixMetricSecondJet_def, matrixMetricSecondJet_def, hev.fderiv_eq]

/-- Frobenius–Gauss second-jet expansion of `coordRiemannLowered g_mat 0 1 1 0 z` on `U`. -/
theorem coordRiemannLowered_0110_eq_of_jet
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U) (hg_pos : ∀ x ∈ U, (g_mat x).PosDef)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    let dg := matrixMetricFirstJet g_mat z
    let ddg := matrixMetricSecondJet g_mat z
    let C : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j l ↦ 2⁻¹ * (dg i j l + dg j i l - dg l i j)
    coordRiemannLowered g_mat 0 1 1 0 z =
      (ddg 0 1 0 1 - 2⁻¹ * ddg 0 0 1 1 - 2⁻¹ * ddg 1 1 0 0) +
        ∑ p : Fin 2, ∑ q : Fin 2,
          (g_mat z)⁻¹ p q * (C 0 1 p * C 0 1 q - C 0 0 p * C 1 1 q) := by
  intro dg ddg C
  have hdet_ne : (g_mat z).det ≠ 0 := (hg_pos z hz).det_pos.ne'
  have hinv : g_mat z * (g_mat z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
  have hinvT : ((g_mat z)⁻¹)ᵀ = (g_mat z)⁻¹ := by
    have hT : (g_mat z)ᵀ = g_mat z := by simpa using (hg_pos z hz).isHermitian.eq
    calc ((g_mat z)⁻¹)ᵀ = ((g_mat z)⁻¹)ᵀ * (g_mat z * (g_mat z)⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = ((g_mat z)⁻¹)ᵀ * ((g_mat z)ᵀ * (g_mat z)⁻¹) := by rw [hT]
      _ = (g_mat z * (g_mat z)⁻¹)ᵀ * (g_mat z)⁻¹ := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (g_mat z)⁻¹ := by rw [hinv, Matrix.transpose_one, Matrix.one_mul]
  obtain ⟨hdg_s, hddg_s⟩ := hasSymmDerivAt_jet_symm hg_pos hz
  have hddg_comm (a b : Fin 2) :
      matrixMetricSecondJet g_mat z 0 1 a b = matrixMetricSecondJet g_mat z 1 0 a b := by
    have hsm : ContDiffAt ℝ 2 (fun w ↦ g_mat w a b) z :=
      ((hg_smooth a b).contDiffAt (U.isOpen.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ g_mat w a b)) z :=
      (((hg_smooth a b).contDiffAt (U.isOpen.mem_nhds hz)).fderiv_right (m := (1 : ℕ∞ω))
        (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
    rw [matrixMetricSecondJet_def, matrixMetricSecondJet_def,
      TauCeti.fderiv_clm_apply_const_apply hdiff, TauCeti.fderiv_clm_apply_const_apply hdiff]
    exact (hsm.isSymmSndFDerivAt (by norm_num)).eq (euclideanBasis 2 0) (euclideanBasis 2 1)
  rw [coordRiemannLowered_def]
  simp_rw [coordRiemannTensor_eq_riemannOfJet hg_smooth hg_pos hz,
    TauCeti.Manifold.riemannOfJet_def]
  change (∑ x : Fin 2, g_mat z 0 x *
      (TauCeti.Manifold.christoffelDerivOfJet (g_mat z) dg ddg 0 1 1 x -
        TauCeti.Manifold.christoffelDerivOfJet (g_mat z) dg ddg 1 0 1 x +
        ∑ m : Fin 2, (TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 m *
            TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 m x -
          TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 m *
            TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 m x))) = _
  have hsplit : (∑ x : Fin 2, g_mat z 0 x *
      (TauCeti.Manifold.christoffelDerivOfJet (g_mat z) dg ddg 0 1 1 x -
        TauCeti.Manifold.christoffelDerivOfJet (g_mat z) dg ddg 1 0 1 x +
        ∑ m : Fin 2, (TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 m *
            TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 m x -
          TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 m *
            TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 m x))) =
      (∑ x : Fin 2, g_mat z 0 x *
        TauCeti.Manifold.christoffelDerivOfJet (g_mat z) dg ddg 0 1 1 x) -
      (∑ x : Fin 2, g_mat z 0 x *
        TauCeti.Manifold.christoffelDerivOfJet (g_mat z) dg ddg 1 0 1 x) +
      ∑ x : Fin 2, g_mat z 0 x *
        ∑ m : Fin 2, (TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 m *
            TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 m x -
          TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 m *
            TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 m x) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, sum_mul_christoffelDerivOfJet_fin2 dg ddg hinv 0 0 1 1,
    sum_mul_christoffelDerivOfJet_fin2 dg ddg hinv 0 1 0 1]
  have hsum_cancel :
      (∑ x : Fin 2, g_mat z 0 x * ∑ m : Fin 2,
        (TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 m *
          TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 m x -
        TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 m *
          TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 m x)) =
      ∑ p : Fin 2, (C 0 p 0 * TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 p -
        C 1 p 0 * TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 p) := by
    simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have ht1 : (∑ p : Fin 2, ∑ m : Fin 2, g_mat z 0 m *
        (TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 p *
          TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 p m)) =
        ∑ p : Fin 2, C 0 p 0 * TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h := sum_mul_christoffelOfJet_fin2 dg hinv 0 0 p
      calc ∑ m : Fin 2, g_mat z 0 m * (TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 p *
            TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 p m)
          = (∑ m : Fin 2, g_mat z 0 m * TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 p m) *
              TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 p := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = C 0 p 0 * TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 1 p := by rw [h]
    rw [ht1, Finset.sum_comm]
    have ht2 : (∑ p : Fin 2, ∑ m : Fin 2, g_mat z 0 m *
        (TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 p *
          TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 p m)) =
        ∑ p : Fin 2, C 1 p 0 * TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h := sum_mul_christoffelOfJet_fin2 dg hinv 0 1 p
      calc ∑ m : Fin 2, g_mat z 0 m * (TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 p *
            TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 p m)
          = (∑ m : Fin 2, g_mat z 0 m * TauCeti.Manifold.christoffelOfJet (g_mat z) dg 1 p m) *
              TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 p := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = C 1 p 0 * TauCeti.Manifold.christoffelOfJet (g_mat z) dg 0 1 p := by rw [h]
    rw [ht2, ← Finset.sum_sub_distrib]
  have h10 : (g_mat z)⁻¹ 1 0 = (g_mat z)⁻¹ 0 1 := by
    simpa using congrArg (fun M ↦ M 0 1) hinvT
  rw [hsum_cancel]
  dsimp only [dg, ddg, C]
  simp only [Fin.sum_univ_two, hdg_s 0, hdg_s 1, hddg_s 0 1, hddg_s 1 0, hddg_comm 0 1,
    TauCeti.Manifold.christoffelOfJet_def, h10]
  ring

end SurfaceBridge

end CoordinateRiemannAndGaussianBridge

/-! ### 2. Pure Fisher–Rao Spherical Octant Geometry & Eq. (12) Sign Counterexample -/

section PureFisherSphericalOctant

/-- Fisher–Rao spherical-octant embedding $\Psi_\kappa(w)_i = 2\sqrt{\kappa w_i}$ mapping
$\Delta^{n-1}$ onto the positive octant of the sphere of radius $2\sqrt{\kappa}$. -/
def fisherSphereMap {n : ℕ} (kappa : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ 2 * √(kappa * w i))

/-- Definitional unfolding of `fisherSphereMap`. -/
theorem fisherSphereMap_def {n : ℕ} (kappa : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    fisherSphereMap kappa w = WithLp.toLp 2 (fun i : Fin n ↦ 2 * √(kappa * w i)) := by
  rfl

/-- Coordinate evaluation of `fisherSphereMap`. -/
@[simp, grind =]
theorem fisherSphereMap_apply {n : ℕ} (kappa : ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fisherSphereMap kappa w i = 2 * √(kappa * w i) := by
  rfl

/-- For `0 ≤ kappa` and `w ∈ openSimplexWeights n`, `‖fisherSphereMap kappa w‖ ^ 2 = 4 * kappa`. -/
theorem norm_sq_fisherSphereMap {n : ℕ} {kappa : ℝ} (hkappa : 0 ≤ kappa)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    ‖fisherSphereMap kappa w‖ ^ 2 = 4 * kappa := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm (i : Fin n) : ‖fisherSphereMap kappa w i‖ ^ 2 = 4 * kappa * w i := by
    rw [fisherSphereMap_apply, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (mul_nonneg hkappa (hw.1 i).le)]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, hw.2, mul_one]

/-- For `0 ≤ kappa` and `w ∈ openSimplexWeights n`, `‖fisherSphereMap kappa w‖ = 2 * √kappa`. -/
theorem norm_fisherSphereMap {n : ℕ} {kappa : ℝ} (hkappa : 0 ≤ kappa)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    ‖fisherSphereMap kappa w‖ = 2 * √kappa := by
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fisherSphereMap hkappa hw,
    Real.sqrt_mul (by positivity), h4]

/-- Infinitesimal pullback identity of `fisherSphereMap`: the Euclidean squared norm of the
differential of `fisherSphereMap kappa ∘ simplexEmbed n` equals the pure Fisher–Rao quadratic form
on `simplexChartOpens n`. -/
theorem norm_sq_fderiv_fisherSphereMap_comp_simplexEmbed {n : ℕ} [NeZero n] {kappa : ℝ}
    (hkappa : 0 < kappa) {u : EuclideanSpace ℝ (Fin (n - 1))} (hu : u ∈ simplexChartOpens n)
    (v : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖fderiv ℝ (fisherSphereMap kappa ∘ simplexEmbed n) u v‖ ^ 2 =
      inner ℝ v (Matrix.toEuclideanLin
        (inducedChartMatrix (fun w ↦ kappa • fisherDiagMatrix w) u) v) := by
  have hw : ∀ i, 0 < simplexEmbed n u i :=
    (mem_openSimplexWeights_iff.mp (simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).1
  have hsum_eq : (fisherSphereMap kappa ∘ simplexEmbed n) =
      fun z ↦ ∑ i : Fin n, (2 * √(kappa * simplexEmbed n z i)) • euclideanBasis n i := by
    ext z j; simp [Function.comp_apply, fisherSphereMap_apply, euclideanBasis_apply]
  have hcoord (i : Fin n) :
      HasFDerivAt (fun z ↦ 2 * √(kappa * simplexEmbed n z i))
        ((kappa / √(kappa * simplexEmbed n u i)) •
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
            (Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap)) u := by
    have hlin : HasFDerivAt (fun y ↦ kappa * simplexEmbed n y i)
        (kappa • ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
          (Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap)) u :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp u
        (hasFDerivAt_simplexEmbed n u)).const_mul kappa
    have hrt := (hlin.sqrt (mul_pos hkappa (hw i)).ne').const_mul 2
    convert hrt using 1
    ext x
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      EuclideanSpace.proj, LinearMap.coe_toContinuousLinearMap', PiLp.proj_apply, smul_eq_mul]
    ring
  have hfderiv : fderiv ℝ (fun z ↦ ∑ i : Fin n,
      (2 * √(kappa * simplexEmbed n z i)) • euclideanBasis n i) u =
      ∑ i ∈ Finset.univ, ((kappa / √(kappa * simplexEmbed n u i)) •
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
          (Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap)).smulRight
            (euclideanBasis n i) := by
    refine HasFDerivAt.fderiv ?_
    convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hcoord i).smul_const (euclideanBasis n i) using 1
    ext z j; simp
  rw [hsum_eq, hfderiv, PiLp.norm_sq_eq_of_L2, inner_toEuclideanLin_inducedChartMatrix,
    map_smul, LinearMap.smul_apply, real_inner_smul_right,
    inner_toEuclideanLin_fisherDiagMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heval : (∑ i ∈ Finset.univ, ((kappa / √(kappa * simplexEmbed n u i)) •
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
        (Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap)).smulRight
          (euclideanBasis n i)) v j =
      (kappa / √(kappa * simplexEmbed n u j)) *
        (Matrix.toEuclideanLin (simplexJacobian n) v) j := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    have hsum_j : ∀ s : Finset (Fin n), ∀ f : Fin n → EuclideanSpace ℝ (Fin n),
        (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    change ((Finset.univ.sum fun i ↦ (((kappa / √(kappa * simplexEmbed n u i)) •
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
        (Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap)).smulRight
          (euclideanBasis n i) v)) : EuclideanSpace ℝ (Fin n)) j = _
    rw [hsum_j, Finset.sum_eq_single j]
    · simp [euclideanBasis_apply, EuclideanSpace.proj]
    · intro b _ hb; simp [euclideanBasis_apply, hb]
    · simp
  rw [heval, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (mul_pos hkappa (hw j)).le]
  have hpos := (hw j).ne'; have hk := hkappa.ne'; field_simp

private lemma hasFDerivAt_inv_and_neg_inv_sq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hf : ∀ z, HasFDerivAt f L z)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : f u ≠ 0) :
    HasFDerivAt (fun y ↦ (f y)⁻¹) (-(f u ^ 2)⁻¹ • L) u ∧
      HasFDerivAt (fun z ↦ -(f z ^ 2)⁻¹) ((2 * (f u ^ 3)⁻¹) • L) u := by
  refine ⟨(hasDerivAt_inv hu).comp_hasFDerivAt u (hf u), ?_⟩
  have hsq : HasFDerivAt (fun z ↦ f z ^ 2) ((2 * f u) • L) u := by
    convert (hf u).mul (hf u) using 1
    · ext z; exact sq (f z)
    · ext x; simp [smul_eq_mul]; ring
  have hinv := ((hasDerivAt_inv (pow_ne_zero 2 hu)).comp_hasFDerivAt u hsq).neg
  have hfun : -((fun y : ℝ ↦ y⁻¹) ∘ fun z ↦ f z ^ 2) = fun z ↦ -(f z ^ 2)⁻¹ := rfl
  have hder : -(-((f u ^ 2) ^ 2)⁻¹ • (2 * f u) • L) = (2 * (f u ^ 3)⁻¹) • L := by
    ext x; simp only [neg_apply, smul_apply, smul_eq_mul]; field_simp [hu]
  rwa [hfun, hder] at hinv

private lemma jets_inv_combo (a b d : ℝ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ simplexChartOpens 3) (k m : Fin 2) :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ a * (z 0)⁻¹ + b * (z 1)⁻¹ + d * (1 - z 0 - z 1)⁻¹
    let c := 1 - u 0 - u 1
    fderiv ℝ F u (euclideanBasis 2 k) =
      (if k = 0 then -a * (u 0 ^ 2)⁻¹ else -b * (u 1 ^ 2)⁻¹) + d * (c ^ 2)⁻¹ ∧
    fderiv ℝ (fun z ↦ fderiv ℝ F z (euclideanBasis 2 k)) u (euclideanBasis 2 m) =
      (if k = 0 then (if m = 0 then 2 * a * (u 0 ^ 3)⁻¹ else 0)
        else (if m = 1 then 2 * b * (u 1 ^ 3)⁻¹ else 0)) + 2 * d * (c ^ 3)⁻¹ := by
  intro F c
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let L2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := -L0 - L1
  have hf0 (z : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt (fun y ↦ y 0) L0 z := L0.hasFDerivAt
  have hf1 (z : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt (fun y ↦ y 1) L1 z := L1.hasFDerivAt
  have hf2 (z : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt (fun y ↦ 1 - y 0 - y 1) L2 z := by
    convert (L2.hasFDerivAt (x := z)).const_add (1 : ℝ) using 1; ext y; simp [L2, L0, L1]; ring
  have hne : ∀ {z : EuclideanSpace ℝ (Fin 2)}, z ∈ simplexChartOpens 3 →
      z 0 ≠ 0 ∧ z 1 ≠ 0 ∧ 1 - z 0 - z 1 ≠ 0 := fun {z} hz ↦ by
    have hs : z 0 + z 1 < 1 := by simpa [Fin.sum_univ_two] using hz.2
    exact ⟨(hz.1 0).ne', (hz.1 1).ne', by linarith⟩
  have hd_at (k' : Fin 2) : ∀ {z : EuclideanSpace ℝ (Fin 2)}, z ∈ simplexChartOpens 3 →
      fderiv ℝ F z (euclideanBasis 2 k') =
        (if k' = 0 then -a * (z 0 ^ 2)⁻¹ else -b * (z 1 ^ 2)⁻¹) + d * ((1 - z 0 - z 1) ^ 2)⁻¹ := by
    intro z hz; obtain ⟨hz0, hz1, hzc⟩ := hne hz
    have hF : HasFDerivAt F
        (a • (-(z 0 ^ 2)⁻¹ • L0) + b • (-(z 1 ^ 2)⁻¹ • L1) +
          d • (-((1 - z 0 - z 1) ^ 2)⁻¹ • L2)) z := by
      convert (((hasFDerivAt_inv_and_neg_inv_sq hf0 hz0).1.const_mul a).add
        ((hasFDerivAt_inv_and_neg_inv_sq hf1 hz1).1.const_mul b)).add
        ((hasFDerivAt_inv_and_neg_inv_sq hf2 hzc).1.const_mul d) using 1
    rw [hF.fderiv]; fin_cases k' <;> simp [L0, L1, L2, euclideanBasis_apply]
  refine ⟨hd_at k hu, ?_⟩
  obtain ⟨hu0, hu1, huc⟩ := hne hu
  have h2_0 := (hasFDerivAt_inv_and_neg_inv_sq hf0 hu0).2
  have h2_1 := (hasFDerivAt_inv_and_neg_inv_sq hf1 hu1).2
  have h2_2 := (hasFDerivAt_inv_and_neg_inv_sq hf2 huc).2
  fin_cases k
  · have hev : (fun z ↦ fderiv ℝ F z (euclideanBasis 2 0)) =ᶠ[𝓝 u]
        fun z ↦ a * -(z 0 ^ 2)⁻¹ + (-d) * -((1 - z 0 - z 1) ^ 2)⁻¹ :=
      Filter.eventually_of_mem ((simplexChartOpens 3).isOpen.mem_nhds hu) fun z hz ↦ by
        dsimp only; rw [hd_at 0 hz]; simp only [↓reduceIte]; ring
    have h2 : HasFDerivAt (fun z ↦ a * -(z 0 ^ 2)⁻¹ + (-d) * -((1 - z 0 - z 1) ^ 2)⁻¹)
        (a • ((2 * (u 0 ^ 3)⁻¹) • L0) + (-d) • ((2 * ((1 - u 0 - u 1) ^ 3)⁻¹) • L2)) u := by
      convert (h2_0.const_mul a).add (h2_2.const_mul (-d)) using 1
    change fderiv ℝ (fun z ↦ fderiv ℝ F z (euclideanBasis 2 0)) u (euclideanBasis 2 m) = _
    rw [hev.fderiv_eq, h2.fderiv]
    fin_cases m <;> simp [L0, L1, L2, euclideanBasis_apply, c] <;> ring
  · have hev : (fun z ↦ fderiv ℝ F z (euclideanBasis 2 1)) =ᶠ[𝓝 u]
        fun z ↦ b * -(z 1 ^ 2)⁻¹ + (-d) * -((1 - z 0 - z 1) ^ 2)⁻¹ :=
      Filter.eventually_of_mem ((simplexChartOpens 3).isOpen.mem_nhds hu) fun z hz ↦ by
        dsimp only; rw [hd_at 1 hz]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; ring
    have h2 : HasFDerivAt (fun z ↦ b * -(z 1 ^ 2)⁻¹ + (-d) * -((1 - z 0 - z 1) ^ 2)⁻¹)
        (b • ((2 * (u 1 ^ 3)⁻¹) • L1) + (-d) • ((2 * ((1 - u 0 - u 1) ^ 3)⁻¹) • L2)) u := by
      convert (h2_1.const_mul b).add (h2_2.const_mul (-d)) using 1
    change fderiv ℝ (fun z ↦ fderiv ℝ F z (euclideanBasis 2 1)) u (euclideanBasis 2 m) = _
    rw [hev.fderiv_eq, h2.fderiv]
    fin_cases m <;> simp [L0, L1, L2, euclideanBasis_apply, c] <;> ring

/-- Coordinate components of `simplexEmbed 3 z` in terms of `z 0` and `z 1`. -/
theorem simplexEmbed_dim3_coords (z : EuclideanSpace ℝ (Fin 2)) :
    simplexEmbed 3 z 0 = z 0 ∧ simplexEmbed 3 z 1 = z 1 ∧
      simplexEmbed 3 z 2 = 1 - z 0 - z 1 := by
  refine ⟨simplexEmbed_apply_lt (n := 3) z (i := 0) (by decide),
    simplexEmbed_apply_lt (n := 3) z (i := 1) (by decide), ?_⟩
  rw [simplexEmbed_apply_last (n := 3) z (i := 2) (by decide), Fin.sum_univ_two]; ring

/-- Explicit $2 \times 2$ entries of the 3-asset pure Fisher–Rao chart matrix on $\mathbb{R}^2$. -/
theorem pureFisherChartMatrix_dim3_entries (kappa : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w)
    g z 0 0 = kappa * ((z 0)⁻¹ + (1 - z 0 - z 1)⁻¹) ∧
      g z 0 1 = kappa * (1 - z 0 - z 1)⁻¹ ∧
      g z 1 0 = kappa * (1 - z 0 - z 1)⁻¹ ∧
      g z 1 1 = kappa * ((z 1)⁻¹ + (1 - z 0 - z 1)⁻¹) := by
  intro g; obtain ⟨h0, h1, h2⟩ := simplexEmbed_dim3_coords z
  have hJ00 : simplexJacobian 3 0 0 = 1 := by rw [simplexJacobian_def]; simp
  have hJ01 : simplexJacobian 3 0 1 = 0 := by rw [simplexJacobian_def]; simp
  have hJ10 : simplexJacobian 3 1 0 = 0 := by rw [simplexJacobian_def]; simp
  have hJ11 : simplexJacobian 3 1 1 = 1 := by rw [simplexJacobian_def]; simp
  have hJ20 : simplexJacobian 3 2 0 = -1 := by rw [simplexJacobian_def]; simp
  have hJ21 : simplexJacobian 3 2 1 = -1 := by rw [simplexJacobian_def]; simp
  have hrow (a : Fin 3) (r s : Fin 2) :
      (∑ b : Fin 3, simplexJacobian 3 a r *
          (kappa • fisherDiagMatrix (simplexEmbed 3 z)) a b * simplexJacobian 3 b s) =
        kappa * (simplexEmbed 3 z a)⁻¹ * simplexJacobian 3 a r * simplexJacobian 3 a s := by
    rw [Fin.sum_univ_three]
    fin_cases a <;>
      (dsimp; simp only [fisherDiagMatrix_apply, ↓reduceIte, Fin.reduceEq]; ring)
  have hentry (r s : Fin 2) : g z r s =
      kappa * (simplexEmbed 3 z 0)⁻¹ * simplexJacobian 3 0 r * simplexJacobian 3 0 s +
      kappa * (simplexEmbed 3 z 1)⁻¹ * simplexJacobian 3 1 r * simplexJacobian 3 1 s +
      kappa * (simplexEmbed 3 z 2)⁻¹ * simplexJacobian 3 2 r * simplexJacobian 3 2 s := by
    dsimp only [g]
    rw [inducedChartMatrix_apply, Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hentry 0 0, h0, h1, h2, hJ00, hJ10, hJ20]; ring
  · rw [hentry 0 1, h0, h1, h2, hJ00, hJ01, hJ10, hJ11, hJ20, hJ21]; ring
  · rw [hentry 1 0, h0, h1, h2, hJ00, hJ01, hJ10, hJ11, hJ20, hJ21]; ring
  · rw [hentry 1 1, h0, h1, h2, hJ01, hJ11, hJ21]; ring

/-- Closed-form determinant $\det g_{\mathrm{PF}}(u) = \kappa^2 / (u_0 u_1 (1 - u_0 - u_1))$ on
`simplexChartOpens 3`. -/
theorem det_pureFisherChartMatrix_dim3 (kappa : ℝ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ simplexChartOpens 3) :
    (inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w) u).det =
      kappa ^ 2 / (u 0 * u 1 * (1 - u 0 - u 1)) := by
  have hu2 : (0 : ℝ) < 1 - u 0 - u 1 := by
    have hsum : u 0 + u 1 < 1 := by simpa [Fin.sum_univ_two] using hu.2
    linarith
  obtain ⟨h00, h01, h10, h11⟩ := pureFisherChartMatrix_dim3_entries kappa u
  set M := inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w) u
  have hdetM : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  have hm00 : M 0 0 = kappa * ((u 0)⁻¹ + (1 - u 0 - u 1)⁻¹) := h00
  have hm01 : M 0 1 = kappa * (1 - u 0 - u 1)⁻¹ := h01
  have hm10 : M 1 0 = kappa * (1 - u 0 - u 1)⁻¹ := h10
  have hm11 : M 1 1 = kappa * ((u 1)⁻¹ + (1 - u 0 - u 1)⁻¹) := h11
  have hne0 := (hu.1 0).ne'; have hne1 := (hu.1 1).ne'; have hne2 := hu2.ne'
  set a := u 0; set b := u 1; set c := 1 - a - b
  have hdet_eq : M.det = kappa ^ 2 * (a⁻¹ * b⁻¹ + a⁻¹ * c⁻¹ + b⁻¹ * c⁻¹) := by
    rw [hdetM, hm00, hm01, hm10, hm11]
    change kappa * (a⁻¹ + c⁻¹) * (kappa * (b⁻¹ + c⁻¹)) - kappa * c⁻¹ * (kappa * c⁻¹) = _
    ring
  have hc_sum : a + b + c = 1 := by dsimp [c]; ring
  rw [hdet_eq]
  change kappa ^ 2 * (a⁻¹ * b⁻¹ + a⁻¹ * c⁻¹ + b⁻¹ * c⁻¹) = kappa ^ 2 / (a * b * c)
  calc kappa ^ 2 * (a⁻¹ * b⁻¹ + a⁻¹ * c⁻¹ + b⁻¹ * c⁻¹)
      = kappa ^ 2 * (a + b + c) / (a * b * c) := by field_simp [hne0, hne1, hne2]; ring
    _ = kappa ^ 2 / (a * b * c) := by rw [hc_sum, mul_one]

/-- Coordinate first and second jets of the 3-asset pure Fisher–Rao chart matrix on
`simplexChartOpens 3`. -/
theorem pureFisherChartMatrix_dim3_jets (kappa : ℝ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ simplexChartOpens 3) :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w)
    let dg := matrixMetricFirstJet g u
    let ddg := matrixMetricSecondJet g u
    let c := 1 - u 0 - u 1
    dg 0 0 0 = kappa * ((c ^ 2)⁻¹ - (u 0 ^ 2)⁻¹) ∧ dg 1 0 0 = kappa * (c ^ 2)⁻¹ ∧
      dg 0 0 1 = kappa * (c ^ 2)⁻¹ ∧ dg 0 1 0 = kappa * (c ^ 2)⁻¹ ∧
      dg 1 0 1 = kappa * (c ^ 2)⁻¹ ∧ dg 1 1 0 = kappa * (c ^ 2)⁻¹ ∧
      dg 0 1 1 = kappa * (c ^ 2)⁻¹ ∧ dg 1 1 1 = kappa * ((c ^ 2)⁻¹ - (u 1 ^ 2)⁻¹) ∧
      ddg 0 1 0 1 = 2 * kappa * (c ^ 3)⁻¹ ∧ ddg 0 0 1 1 = 2 * kappa * (c ^ 3)⁻¹ ∧
      ddg 1 1 0 0 = 2 * kappa * (c ^ 3)⁻¹ := by
  intro g dg ddg c
  have hg00 : (fun z ↦ g z 0 0) =
      fun z ↦ kappa * (z 0)⁻¹ + 0 * (z 1)⁻¹ + kappa * (1 - z 0 - z 1)⁻¹ :=
    funext fun z ↦ by dsimp only [g]; rw [(pureFisherChartMatrix_dim3_entries kappa z).1]; ring
  have hg01 : (fun z ↦ g z 0 1) =
      fun z ↦ 0 * (z 0)⁻¹ + 0 * (z 1)⁻¹ + kappa * (1 - z 0 - z 1)⁻¹ :=
    funext fun z ↦ by dsimp only [g]; rw [(pureFisherChartMatrix_dim3_entries kappa z).2.1]; ring
  have hg10 : (fun z ↦ g z 1 0) =
      fun z ↦ 0 * (z 0)⁻¹ + 0 * (z 1)⁻¹ + kappa * (1 - z 0 - z 1)⁻¹ :=
    funext fun z ↦ by dsimp only [g]; rw [(pureFisherChartMatrix_dim3_entries kappa z).2.2.1]; ring
  have hg11 : (fun z ↦ g z 1 1) =
      fun z ↦ 0 * (z 0)⁻¹ + kappa * (z 1)⁻¹ + kappa * (1 - z 0 - z 1)⁻¹ :=
    funext fun z ↦ by dsimp only [g]; rw [(pureFisherChartMatrix_dim3_entries kappa z).2.2.2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [dg]; rw [matrixMetricFirstJet_def, hg00, (jets_inv_combo kappa 0 kappa hu 0 0).1]
    simp only [↓reduceIte]; dsimp only [c]; ring
  · dsimp only [dg]; rw [matrixMetricFirstJet_def, hg00, (jets_inv_combo kappa 0 kappa hu 1 0).1]
    simp [c]
  · dsimp only [dg]; rw [matrixMetricFirstJet_def, hg01, (jets_inv_combo 0 0 kappa hu 0 0).1]
    simp [c]
  · dsimp only [dg]; rw [matrixMetricFirstJet_def, hg10, (jets_inv_combo 0 0 kappa hu 0 0).1]
    simp [c]
  · dsimp only [dg]; rw [matrixMetricFirstJet_def, hg01, (jets_inv_combo 0 0 kappa hu 1 0).1]
    simp [c]
  · dsimp only [dg]; rw [matrixMetricFirstJet_def, hg10, (jets_inv_combo 0 0 kappa hu 1 0).1]
    simp [c]
  · dsimp only [dg]; rw [matrixMetricFirstJet_def, hg11, (jets_inv_combo 0 kappa kappa hu 0 0).1]
    simp [c]
  · dsimp only [dg]; rw [matrixMetricFirstJet_def, hg11, (jets_inv_combo 0 kappa kappa hu 1 0).1]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; dsimp only [c]; ring
  · dsimp only [ddg]; rw [matrixMetricSecondJet_def]; simp_rw [hg01]
    rw [(jets_inv_combo 0 0 kappa hu 1 0).2]; simp [c]
  · dsimp only [ddg]; rw [matrixMetricSecondJet_def]; simp_rw [hg11]
    rw [(jets_inv_combo 0 kappa kappa hu 0 0).2]; simp [c]
  · dsimp only [ddg]; rw [matrixMetricSecondJet_def]; simp_rw [hg00]
    rw [(jets_inv_combo kappa 0 kappa hu 1 1).2]; simp [c]

/-- **Constant positive Gaussian curvature of the 3-asset pure Fisher–Rao manifold:**
for every `kappa > 0` and every `y`, the intrinsic Gaussian curvature equals $+1 / (4\kappa)$. -/
theorem gaussianCurvature_simplexPureFisher_dim3 {kappa : ℝ} (hkappa : 0 < kappa)
    (y : TauCeti.WithMetric (simplexPureFisherMetric (n := 3) hkappa)) :
    TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (simplexPureFisherMetric (n := 3) hkappa)) y = 1 / (4 * kappa) := by
  let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w)
  let y' : TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3) g
        (contDiffOn_inducedChartMatrix_pureFisher (n := 3) kappa)
        (fun _ hx ↦ pureFisherChartMatrix_posDef (n := 3) hkappa hx)) := y
  change TauCeti.Manifold.gaussianCurvature (𝓡 2) _ y' = 1 / (4 * kappa)
  have hu : y'.ofWithMetric.1 ∈ simplexChartOpens 3 := y'.ofWithMetric.2
  set u : EuclideanSpace ℝ (Fin 2) := y'.ofWithMetric.1
  have hu2 : (0 : ℝ) < 1 - u 0 - u 1 := by
    have hs : u 0 + u 1 < 1 := by simpa [Fin.sum_univ_two] using hu.2
    linarith
  rw [gaussianCurvature_withMetric_open_dim2 y',
    coordRiemannLowered_0110_eq_of_jet (contDiffOn_inducedChartMatrix_pureFisher (n := 3) kappa)
      (fun _ hx ↦ pureFisherChartMatrix_posDef (n := 3) hkappa hx) hu]
  obtain ⟨h00, h01, h10, h11⟩ := pureFisherChartMatrix_dim3_entries kappa u
  obtain ⟨hd000, hd100, hd001, hd010, hd101, hd110, hd011, hd111, hdd0101, hdd0011, hdd1100⟩ :=
    pureFisherChartMatrix_dim3_jets kappa hu
  have hdet := det_pureFisherChartMatrix_dim3 kappa hu
  have hdet_ne : (g u).det ≠ 0 := (pureFisherChartMatrix_posDef (n := 3) hkappa hu).det_pos.ne'
  have hsymm : g u 1 0 = g u 0 1 := by dsimp only [g]; rw [h10, h01]
  obtain ⟨hi00, hi11, hi01, hi10⟩ := inv_fin2_entries hsymm hdet_ne
  dsimp only
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hi00, hi11, hi01, hi10]
  change (_ + ((g u 1 1 / (g u).det) * _ + (-g u 0 1 / (g u).det) * _ +
    ((-g u 0 1 / (g u).det) * _ + (g u 0 0 / (g u).det) * _))) / (g u).det = _
  dsimp only [g]
  rw [hd000, hd100, hd001, hd010, hd101, hd110, hd011, hd111, hdd0101, hdd0011, hdd1100,
    h00, h01, h11, hdet]
  have hk := hkappa.ne'; have ha := (hu.1 0).ne'; have hb := (hu.1 1).ne'; have hc := hu2.ne'
  field_simp; ring

/-- Strict positivity of intrinsic Gaussian curvature on the 3-asset pure Fisher–Rao manifold. -/
theorem gaussianCurvature_simplexPureFisher_dim3_pos {kappa : ℝ} (hkappa : 0 < kappa)
    (y : TauCeti.WithMetric (simplexPureFisherMetric (n := 3) hkappa)) :
    0 < TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (simplexPureFisherMetric (n := 3) hkappa)) y := by
  rw [gaussianCurvature_simplexPureFisher_dim3 hkappa y]; positivity

/-- **Eq. (12) sign counterexample on the 3-asset pure Fisher–Rao manifold:** $R_{1212} / \det g$
evaluates everywhere to $-1 / (4\kappa) < 0$, the negative of $+1 / (4\kappa)$. -/
theorem paperCurvatureFormula_simplexPureFisher_dim3 {kappa : ℝ} (hkappa : 0 < kappa)
    (y : TauCeti.WithMetric (simplexPureFisherMetric (n := 3) hkappa)) :
    paperCurvatureFormula
      (inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w))
      y.ofWithMetric.1 = -(1 / (4 * kappa)) := by
  let y' : TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3)
        (inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w))
        (contDiffOn_inducedChartMatrix_pureFisher (n := 3) kappa)
        (fun _ hx ↦ pureFisherChartMatrix_posDef (n := 3) hkappa hx)) := y
  rw [paperCurvatureFormula_eq_neg_gaussianCurvature y']
  exact congrArg Neg.neg (gaussianCurvature_simplexPureFisher_dim3 hkappa y)

/-- Strict negativity of `paperCurvatureFormula` on the 3-asset pure Fisher–Rao manifold. -/
theorem paperCurvatureFormula_simplexPureFisher_dim3_neg {kappa : ℝ} (hkappa : 0 < kappa)
    (y : TauCeti.WithMetric (simplexPureFisherMetric (n := 3) hkappa)) :
    paperCurvatureFormula
      (inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w))
      y.ofWithMetric.1 < 0 := by
  rw [paperCurvatureFormula_simplexPureFisher_dim3 hkappa y]
  linarith [div_pos one_pos (by linarith : 0 < 4 * kappa)]

end PureFisherSphericalOctant

end Papers.arxiv_2609_22459

end
end
