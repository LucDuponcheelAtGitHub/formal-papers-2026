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

public import Papers.arxiv_2609_22459.RiskMetrics
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FirstVariation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.Topology.MetricSpace.Length

/-!
# Transition Risk, Energy, Christoffel Symbols, and Geodesic Equations

This module formalizes transition risk (Riemannian arc length), transition energy, reparametrization
invariance, the Cauchy–Schwarz speed-constancy characterization, coordinate Christoffel symbols, and
the coordinate geodesic equation on open matrix Riemannian manifolds
`TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)` and on the global allocation
simplex chart `simplexChartOpens n`, from Section 3.4 of `paper.tex`
(`arXiv:2609.22459`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.22459».coordChristoffelSymbol`,
  `Papers.«arxiv-2609.22459».chartMetric_withMetric_open`,
  `Papers.«arxiv-2609.22459».christoffelMap_withMetric_open`,
  `Papers.«arxiv-2609.22459».christoffelSymbol_withMetric_open_eq`: exact identification of the
  chart metric, Christoffel map, and scalar Christoffel symbols $\Gamma^k_{ij}$ of
  `openMatrixRiemannianMetric` with
  $\frac{1}{2}\sum_\ell g^{k\ell}(\partial_i g_{j\ell} + \partial_j g_{i\ell}
  - \partial_\ell g_{ij})$.
* `Papers.«arxiv-2609.22459».isGeodesicCurveOn_withMetric_open_iff`,
  `Papers.«arxiv-2609.22459».isGeodesicCurveOn_withMetric_open_iff_coords`: equivalence between
  `TauCeti.Manifold.IsGeodesicCurveOn` and the coordinate geodesic ODE
  $\ddot{u}^k + \Gamma^k_{ij}(u)\dot{u}^i\dot{u}^j = 0$.
* `Papers.«arxiv-2609.22459».transitionRisk`, `Papers.«arxiv-2609.22459».transitionEnergy`:
  the transition-risk length functional $\mathcal{R}[\gamma]$ and energy functional $E[\gamma]$,
  with ambient integral formulas, reparametrization invariance, Cauchy–Schwarz inequality
  $\mathcal{R}[\gamma]^2 \le (b - a) E[\gamma]$, constant-speed equality characterization, and
  energy-minimizer geodesic characterization.

## Source correspondence

* `paper.tex`, §3.4 (`Transition risk as length; geodesics`,
  lines 270–295): `transitionRisk`, `transitionEnergy`,
  `transitionRisk_eq_integral_withMetric_open`, `transitionRisk_simplexMarketFisher_eq_integral`,
  `transitionRisk_simplexEndo_eq_integral`, `transitionRisk_comp_of_monotoneOn`,
  `sq_transitionRisk_le_mul_transitionEnergy`, `sq_transitionRisk_eq_mul_transitionEnergy_iff`,
  `isGeodesicCurveOn_withMetric_open_iff_coords`, `coordChristoffelSymbol`.
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace Papers.arxiv_2609_22459

/-! ### 1. Chart Metric, Christoffel Symbols, and Geodesic ODE on Open Matrix Metrics -/

section OpenMatrixChristoffelAndGeodesic

/-- The canonical basis of `EuclideanSpace ℝ (Fin d)` used for coordinate indices. -/
def euclideanBasis (d : ℕ) : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- Definitional unfolding of `euclideanBasis`. -/
theorem euclideanBasis_def (d : ℕ) :
    euclideanBasis d = (EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
  rfl

/-- Coordinate evaluation of `euclideanBasis d i`. -/
@[simp, grind =]
theorem euclideanBasis_apply (d : ℕ) (i j : Fin d) :
    (euclideanBasis d i) j = if i = j then 1 else 0 := by
  simp [euclideanBasis, EuclideanSpace.basisFun_apply, eq_comm]

/-- Representation of a vector in `euclideanBasis d` is coordinate evaluation. -/
@[simp, grind =]
theorem euclideanBasis_repr (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (euclideanBasis d).repr v i = v i := by
  rfl

/-- Explicit coordinate Christoffel symbol of the second kind
$\Gamma^k_{ij}(u) = \frac{1}{2}\sum_\ell g(u)^{-1}_{k\ell}
(\partial_i g_{j\ell}(u) + \partial_j g_{i\ell}(u) - \partial_\ell g_{ij}(u))$
for a matrix field `g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ`. -/
def coordChristoffelSymbol {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i j k : Fin d) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2⁻¹ * ∑ l : Fin d, (g u)⁻¹ k l *
    (fderiv ℝ (fun z ↦ g z j l) u (euclideanBasis d i) +
      fderiv ℝ (fun z ↦ g z i l) u (euclideanBasis d j) -
      fderiv ℝ (fun z ↦ g z i j) u (euclideanBasis d l))

/-- Definitional unfolding of `coordChristoffelSymbol`. -/
theorem coordChristoffelSymbol_def {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i j k : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordChristoffelSymbol g i j k u =
      2⁻¹ * ∑ l : Fin d, (g u)⁻¹ k l *
        (fderiv ℝ (fun z ↦ g z j l) u (euclideanBasis d i) +
          fderiv ℝ (fun z ↦ g z i l) u (euclideanBasis d j) -
          fderiv ℝ (fun z ↦ g z i j) u (euclideanBasis d l)) := by
  rfl

/-- Symmetry of `coordChristoffelSymbol` in its lower indices when `g` is symmetric everywhere. -/
theorem coordChristoffelSymbol_comm {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hsymm : ∀ z, (g z).IsSymm)
    (i j k : Fin d) :
    coordChristoffelSymbol g i j k u = coordChristoffelSymbol g j i k u := by
  simp only [coordChristoffelSymbol_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hij : (fun z ↦ g z i j) = (fun z ↦ g z j i) := funext fun z ↦ (hsymm z).apply j i
  rw [hij]
  ring

/-- A constant matrix field has vanishing coordinate Christoffel symbols everywhere. -/
theorem coordChristoffelSymbol_const {d : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (i j k : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordChristoffelSymbol (fun _ ↦ G₀) i j k u = 0 := by
  simp [coordChristoffelSymbol_def]

/-- A constant bilinear-form field has vanishing `christoffelSecondKind` everywhere. -/
theorem christoffelSecondKind_const {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Manifold.christoffelSecondKind (fun _ ↦ B) u = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have hfirst : TauCeti.Manifold.christoffelFirstKind (fun _ ↦ B) u v w = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [TauCeti.Manifold.christoffelFirstKind_apply]
  simp [TauCeti.Manifold.christoffelSecondKind_apply, hfirst]

variable {d : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {g_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U}
  {hg_pos : ∀ x ∈ U, (g_mat x).PosDef}

private lemma mem_chartAt_source_withMetric_open {m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    (x₀ y : TauCeti.WithMetric gM) :
    y ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x₀).source := by
  change y.ofWithMetric ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x₀.ofWithMetric).source
  simp [TopologicalSpace.Opens.chartAt_eq]

private lemma mem_extChartAt_source_withMetric_open {m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    (x₀ y : TauCeti.WithMetric gM) :
    y ∈ (extChartAt (𝓡 d) x₀).source := by
  rw [extChartAt_source]
  exact mem_chartAt_source_withMetric_open x₀ y

private lemma extChartAt_withMetric_open_apply {m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    (x₀ y : TauCeti.WithMetric gM) :
    extChartAt (𝓡 d) x₀ y = y.ofWithMetric.1 := by
  rw [TauCeti.WithMetric.extChartAt_apply]
  rfl

private lemma extChartAt_withMetric_open_target {m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    (x₀ : TauCeti.WithMetric gM) :
    (extChartAt (𝓡 d) x₀).target = (U : Set (EuclideanSpace ℝ (Fin d))) := by
  ext z
  change z ∈ (extChartAt (𝓡 d) x₀.ofWithMetric).target ↔ z ∈ U
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr]

private lemma extChartAt_withMetric_open_symm_val {m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    (x₀ : TauCeti.WithMetric gM)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    ((extChartAt (𝓡 d) x₀).symm z).ofWithMetric.1 = z := by
  have hz' : z ∈ (extChartAt (𝓡 d) x₀).target := by
    rw [extChartAt_withMetric_open_target]
    exact hz
  rw [← extChartAt_withMetric_open_apply x₀]
  exact (extChartAt (𝓡 d) x₀).right_inv hz'

private lemma tangentCoordChange_withMetric_open
    (x₀ y : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    (v : EuclideanSpace ℝ (Fin d)) :
    tangentCoordChange (𝓡 d) x₀ y y v = v := by
  have heq :
      extChartAt (𝓡 d) y ∘ (extChartAt (𝓡 d) x₀).symm =ᶠ[𝓝 (extChartAt (𝓡 d) x₀ y)] id := by
    rw [extChartAt_withMetric_open_apply]
    refine Filter.eventually_of_mem (U.isOpen.mem_nhds y.ofWithMetric.2) fun z hz ↦ ?_
    simp only [Function.comp_apply, id_eq, extChartAt_withMetric_open_apply]
    exact extChartAt_withMetric_open_symm_val x₀ hz
  have hderiv :
      fderivWithin ℝ (extChartAt (𝓡 d) y ∘ (extChartAt (𝓡 d) x₀).symm) (Set.range (𝓡 d))
          (extChartAt (𝓡 d) x₀ y) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [show Set.range (𝓡 d) = Set.univ from ModelWithCorners.range_eq_univ (𝓡 d),
      fderivWithin_univ, heq.fderiv_eq, fderiv_id]
  rw [tangentCoordChange_def, hderiv, ContinuousLinearMap.id_apply]

/-- For any `x₀ y` in `TauCeti.WithMetric (openMatrixRiemannianMetric ...)`, the tangent
trivialization inverse at `y` is the identity on the model space `EuclideanSpace ℝ (Fin d)`. -/
theorem trivializationAt_symm_withMetric_open
    (x₀ y : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    (v : EuclideanSpace ℝ (Fin d)) :
    (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).symm y v = v := by
  have hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).baseSet :=
    mem_chartAt_source_withMetric_open x₀ y
  rw [← Trivialization.symmL_apply (R := ℝ) _ hy,
    TangentBundle.symmL_trivializationAt_eq_core (mem_chartAt_source_withMetric_open x₀ y)]
  exact tangentCoordChange_withMetric_open x₀ y v

/-- For any `x₀` in `TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat ...)`, the chart
metric of `ContMDiffNondegenerateMetric.ofRiemannianBundle` agrees on `U` with
`TauCeti.Manifold.matrixBilinearForm ∘ g_mat`. -/
theorem chartMetric_withMetric_open
    (x₀ : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 d)
      (TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))).chartMetric x₀
        z =
      TauCeti.Manifold.matrixBilinearForm (g_mat z) := by
  have hz' : z ∈ (extChartAt (𝓡 d) x₀).target := by
    rw [extChartAt_withMetric_open_target]
    exact hz
  ext u w
  let p := (extChartAt (𝓡 d) x₀).symm z
  let u' : TangentSpace (𝓡 d) p :=
    (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).symm p u
  let w' : TangentSpace (𝓡 d) p :=
    (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).symm p w
  have hu' : tangentSpaceCastModel (𝓡 d) p u' = u := by
    change ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).symm p u) = u
    exact trivializationAt_symm_withMetric_open x₀ p u
  have hw' : tangentSpaceCastModel (𝓡 d) p w' = w := by
    change ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).symm p w) = w
    exact trivializationAt_symm_withMetric_open x₀ p w
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric_apply _ hz' u w,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
  change inner ℝ u' w' = TauCeti.Manifold.matrixBilinearForm (g_mat z) u w
  rw [inner_withMetric_openMatrixRiemannianMetric p u' w', hu', hw',
    extChartAt_withMetric_open_symm_val x₀ hz, TauCeti.Manifold.matrixBilinearForm_apply]

/-- Local equality of `chartMetric` with `matrixBilinearForm ∘ g_mat` near any point of `U`. -/
theorem chartMetric_withMetric_open_eventuallyEq
    (x₀ : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 d)
      (TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))).chartMetric
        x₀ =ᶠ[𝓝 z]
      fun w ↦ TauCeti.Manifold.matrixBilinearForm (g_mat w) :=
  Filter.eventually_of_mem (U.isOpen.mem_nhds hz) fun _ hw ↦ chartMetric_withMetric_open x₀ hw

/-- Smoothness of `fun z ↦ TauCeti.Manifold.matrixBilinearForm (g z)` on `U`. -/
theorem contDiffOn_matrixBilinearForm_open {m : ℕ∞ω}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hg : ∀ i j, ContDiffOn ℝ m (fun x ↦ g x i j) U) :
    ContDiffOn ℝ m (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g z)) U := by
  have hfun : (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g z)) =
      fun z ↦ ∑ i : Fin d, ∑ j : Fin d,
        g z i j • ContinuousLinearMap.smulRight (EuclideanSpace.proj i)
          (EuclideanSpace.proj j) :=
    funext fun z ↦ TauCeti.Manifold.matrixBilinearForm_def (g z)
  rw [hfun]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (hg i j).smul contDiffOn_const

/-- Pointwise smoothness of `fun z ↦ TauCeti.Manifold.matrixBilinearForm (g z)` at `z ∈ U`. -/
theorem contDiffAt_matrixBilinearForm_open {m : ℕ∞ω}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ i j, ContDiffOn ℝ m (fun x ↦ g x i j) U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    ContDiffAt ℝ m (fun w ↦ TauCeti.Manifold.matrixBilinearForm (g w)) z :=
  (contDiffOn_matrixBilinearForm_open U g hg).contDiffAt (U.isOpen.mem_nhds hz)

open TauCeti.Manifold.ContMDiffNondegenerateMetric in
/-- The Christoffel map of the Levi-Civita connection on
`TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat ...)` equals `christoffelSecondKind`
of `TauCeti.Manifold.matrixBilinearForm ∘ g_mat` at `y.ofWithMetric.1`. -/
theorem christoffelMap_withMetric_open {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (x₀ y : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    (v u : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Manifold.christoffelMap b
        ((CovariantDerivative.leviCivitaConnection (𝓡 d)
          (TauCeti.WithMetric
            (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))).isCovariantDerivativeOn
          (s := (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).baseSet))
        y v u =
      TauCeti.Manifold.christoffelSecondKind
        (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z)) y.ofWithMetric.1 u v := by
  let M := TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)
  let gND := ofRiemannianBundle (𝓡 d) M
  have hLC := isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection (𝓡 d) M
  have hy : y ∈ (extChartAt (𝓡 d) x₀).source := mem_extChartAt_source_withMetric_open x₀ y
  have hint : extChartAt (𝓡 d) x₀ y ∈ interior (Set.range (𝓡 d)) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]
    exact Set.mem_univ _
  rw [hLC.christoffelMap_apply_eq_christoffelSecondKind b hy hint v u,
    extChartAt_withMetric_open_apply]
  have hloc := chartMetric_withMetric_open_eventuallyEq x₀ y.ofWithMetric.2
  have h0 : gND.chartMetric x₀ y.ofWithMetric.1 =
      TauCeti.Manifold.matrixBilinearForm (g_mat y.ofWithMetric.1) :=
    chartMetric_withMetric_open x₀ y.ofWithMetric.2
  have hfirst : TauCeti.Manifold.christoffelFirstKind (gND.chartMetric x₀) y.ofWithMetric.1 u v =
      TauCeti.Manifold.christoffelFirstKind
        (fun w ↦ TauCeti.Manifold.matrixBilinearForm (g_mat w)) y.ofWithMetric.1 u v := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [TauCeti.Manifold.christoffelFirstKind_apply,
      TauCeti.Manifold.christoffelFirstKind_apply, hloc.fderiv_eq]
  change TauCeti.Manifold.christoffelSecondKind (gND.chartMetric x₀) y.ofWithMetric.1 u v = _
  rw [TauCeti.Manifold.christoffelSecondKind_apply, TauCeti.Manifold.christoffelSecondKind_apply,
    h0, hfirst]

/-- Nondegeneracy of `TauCeti.Manifold.matrixBilinearForm (g_mat z)` for `z ∈ U`. -/
theorem nondegenerate_matrixBilinearForm_open
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hg_pos : ∀ x ∈ U, (g x).PosDef)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    (TauCeti.Manifold.matrixBilinearForm (g z)).toBilinForm.Nondegenerate := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · by_contra hv0
    have hpos := ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos (g z)).1
      (hg_pos z hz)).2 v hv0
    have heq := hv v
    rw [ContinuousLinearMap.toBilinForm_apply, TauCeti.Manifold.matrixBilinearForm_apply] at heq
    linarith
  · by_contra hv0
    have hpos := ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos (g z)).1
      (hg_pos z hz)).2 v hv0
    have heq := hv v
    rw [ContinuousLinearMap.toBilinForm_apply, TauCeti.Manifold.matrixBilinearForm_apply] at heq
    linarith

private lemma toMatrix₂_euclideanBasis_matrixBilinearForm (A : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.toMatrix₂ (euclideanBasis d) (euclideanBasis d)
      (TauCeti.Manifold.matrixBilinearForm A).toBilinForm = A := by
  ext i j
  simp [LinearMap.toMatrix₂_apply, TauCeti.Manifold.matrixBilinearForm_apply]

/-- The scalar Christoffel symbols of
`TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat ...)` in `euclideanBasis d` equal
`coordChristoffelSymbol g_mat i j k y.ofWithMetric.1`. -/
theorem christoffelSymbol_withMetric_open_eq
    (x₀ y : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    (i j k : Fin d) :
    TauCeti.Manifold.christoffelSymbol (𝓡 d) (euclideanBasis d)
        (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀)
        (CovariantDerivative.leviCivitaConnection (𝓡 d)
          (TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)))
        i j k y =
      coordChristoffelSymbol g_mat i j k y.ofWithMetric.1 := by
  let M := TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)
  have hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).baseSet :=
    mem_chartAt_source_withMetric_open x₀ y
  have hcovOn := (CovariantDerivative.leviCivitaConnection (𝓡 d) M).isCovariantDerivativeOn
    (s := (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).baseSet)
  rw [← TauCeti.Manifold.coord_christoffelMap_apply_basis (euclideanBasis d) hcovOn hy i j k,
    christoffelMap_withMetric_open]
  have hsymm :
      (TauCeti.Manifold.matrixBilinearForm (g_mat y.ofWithMetric.1)).toBilinForm.IsSymm :=
    ⟨fun v w ↦
      TauCeti.Manifold.matrixBilinearForm_symm (hg_pos _ y.ofWithMetric.2).isHermitian v w⟩
  have hnd := nondegenerate_matrixBilinearForm_open hg_pos y.ofWithMetric.2
  rw [Basis.coord_apply, TauCeti.Manifold.repr_christoffelSecondKind hsymm hnd (euclideanBasis d),
    toMatrix₂_euclideanBasis_matrixBilinearForm]
  have hdiff : DifferentiableAt ℝ (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z))
      y.ofWithMetric.1 :=
    (contDiffAt_matrixBilinearForm_open hg_smooth y.ofWithMetric.2).differentiableAt (by simp)
  have hcoord_eq (a b c : Fin d) :
      fderiv ℝ (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z)) y.ofWithMetric.1
          (euclideanBasis d a) (euclideanBasis d b) (euclideanBasis d c) =
        fderiv ℝ (fun z ↦ g_mat z b c) y.ofWithMetric.1 (euclideanBasis d a) := by
    have hfun : (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z)
        (euclideanBasis d b) (euclideanBasis d c)) = fun z ↦ g_mat z b c := by
      funext z
      simp [TauCeti.Manifold.matrixBilinearForm_apply]
    rw [← TauCeti.fderiv_clm_apply_const_apply₂ hdiff, hfun]
  simp only [coordChristoffelSymbol_def, hcoord_eq]

/-- Coordinate form of the geodesic equation on
`TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat ...)`: a curve `γ` is a geodesic on `s`
(`UniqueDiffOn ℝ s`) iff its coordinate curve `u := Subtype.val ∘ ofWithMetric ∘ γ` is `C²` on `s`
and solves $u'' + \Gamma(u', u') = 0$ on `s`. -/
theorem isGeodesicCurveOn_withMetric_open_iff
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ s ↔
      ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s ∧
        ∀ r ∈ s,
          derivWithin (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s) s r +
            TauCeti.Manifold.christoffelSecondKind
              (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z))
              ((γ r).ofWithMetric.1)
              (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s r)
              (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s r) = 0 := by
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_chart hs, contMDiffOn_withMetric_open_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_
  have hcomp : extChartAt (𝓡 d) (γ r) ∘ γ =
      Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ :=
    funext fun τ ↦ extChartAt_withMetric_open_apply (γ r) (γ τ)
  rw [hcomp, christoffelMap_withMetric_open]

/-- Componentwise coordinate ODE
$\ddot{u}^k + \sum_{i,j} \Gamma^k_{ij}(u)\,\dot{u}^i \dot{u}^j = 0$
characterizing geodesics on `TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat ...)`. -/
theorem isGeodesicCurveOn_withMetric_open_iff_coords
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ s ↔
      ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s ∧
        ∀ r ∈ s, ∀ k : Fin d,
          derivWithin (fun t ↦ derivWithin
            (fun τ ↦ (γ τ).ofWithMetric.1 k) s t) s r +
            ∑ i : Fin d, ∑ j : Fin d,
              coordChristoffelSymbol g_mat i j k (γ r).ofWithMetric.1 *
                derivWithin (fun τ ↦ (γ τ).ofWithMetric.1 i) s r *
                derivWithin (fun τ ↦ (γ τ).ofWithMetric.1 j) s r = 0 := by
  let M := TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)
  let u : ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ
  rw [isGeodesicCurveOn_withMetric_open_iff γ hs]
  refine and_congr_right fun hu ↦ forall₂_congr fun r hr ↦ ?_
  have hderiv1_coord (t : ℝ) (ht : t ∈ s) (i : Fin d) :
      (derivWithin u s t) i = derivWithin (fun τ ↦ u τ i) s t := by
    change (EuclideanSpace.proj i) (derivWithin u s t) =
      derivWithin (⇑(EuclideanSpace.proj i) ∘ u) s t
    exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ]
      ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      ((hu.differentiableOn (by norm_num) t ht).hasDerivWithinAt)).derivWithin (hs t ht)).symm
  have hcoord_eq (k : Fin d) :
      derivWithin (fun t ↦ (derivWithin u s t) k) s r =
        derivWithin (fun t ↦ derivWithin (fun τ ↦ u τ k) s t) s r :=
    derivWithin_congr (fun t ht ↦ hderiv1_coord t ht k) (hderiv1_coord r hr k)
  have hderiv2_coord (k : Fin d) :
      (derivWithin (derivWithin u s) s r) k =
        derivWithin (fun t ↦ derivWithin (fun τ ↦ u τ k) s t) s r := by
    have hdu : DifferentiableWithinAt ℝ (derivWithin u s) s r :=
      (hu.derivWithin hs (m := 1) (by norm_num)).differentiableOn (by norm_num) r hr
    rw [← hcoord_eq k]
    change (EuclideanSpace.proj k) (derivWithin (derivWithin u s) s r) =
      derivWithin (⇑(EuclideanSpace.proj k) ∘ derivWithin u s) s r
    exact (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ]
      ℝ).hasFDerivAt.comp_hasDerivWithinAt r hdu.hasDerivWithinAt).derivWithin (hs r hr)).symm
  have hΓ_coord (k : Fin d) :
      (TauCeti.Manifold.christoffelSecondKind
        (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z))
        ((γ r).ofWithMetric.1) (derivWithin u s r) (derivWithin u s r)) k =
        ∑ i : Fin d, ∑ j : Fin d,
          coordChristoffelSymbol g_mat i j k ((γ r).ofWithMetric.1) *
            derivWithin (fun τ ↦ u τ i) s r *
            derivWithin (fun τ ↦ u τ j) s r := by
    let Γ := TauCeti.Manifold.christoffelSecondKind
      (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z)) (u r)
    let v := derivWithin u s r
    have hv : v = ∑ i : Fin d, v i • euclideanBasis d i := by
      simpa [euclideanBasis_repr] using ((euclideanBasis d).sum_repr v).symm
    have hv_apply : (Γ v v) k =
        ∑ i : Fin d, ∑ j : Fin d,
          (euclideanBasis d).repr (Γ (euclideanBasis d i) (euclideanBasis d j)) k *
            v i * v j := by
      have h1 : Γ v = ∑ i : Fin d, v i • Γ (euclideanBasis d i) := by
        rw [congrArg Γ hv, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul Γ (v i) (euclideanBasis d i)
      have hv_vec : Γ v v =
          ∑ i : Fin d, ∑ j : Fin d,
            (v i * v j) • Γ (euclideanBasis d i) (euclideanBasis d j) := by
        rw [congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ f v) h1,
          FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [FunLike.coe_smul, Pi.smul_apply, congrArg (Γ (euclideanBasis d i)) hv, map_sum,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_smul]
      have hk := congrArg (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hv_vec
      simp only [map_sum, map_smul, smul_eq_mul] at hk
      refine hk.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      change (v i * v j) * (Γ (euclideanBasis d i) (euclideanBasis d j)) k = _
      rw [← euclideanBasis_repr d (Γ (euclideanBasis d i) (euclideanBasis d j)) k]
      ring
    change (Γ v v) k = _
    rw [hv_apply]
    have hrepr_eq (i j : Fin d) :
        (euclideanBasis d).repr (Γ (euclideanBasis d i) (euclideanBasis d j)) k =
          coordChristoffelSymbol g_mat i j k (u r) := by
      have htmp := christoffelSymbol_withMetric_open_eq (hg_smooth := hg_smooth)
        (hg_pos := hg_pos) (γ r) (γ r) i j k
      have hy : γ r ∈ (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d))
          (γ r)).baseSet := mem_chartAt_source_withMetric_open (γ r) (γ r)
      have hcovOn := (CovariantDerivative.leviCivitaConnection (𝓡 d) M).isCovariantDerivativeOn
        (s := (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) (γ r)).baseSet)
      rw [← TauCeti.Manifold.coord_christoffelMap_apply_basis (euclideanBasis d) hcovOn hy i j k,
        christoffelMap_withMetric_open, Basis.coord_apply] at htmp
      exact htmp
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrepr_eq i j, hderiv1_coord r hr i, hderiv1_coord r hr j]
    rfl
  constructor
  · intro h k
    have hk := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w k) h
    simp only [PiLp.add_apply, PiLp.zero_apply] at hk
    change (derivWithin (derivWithin u s) s r) k +
        (TauCeti.Manifold.christoffelSecondKind
          (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z))
          ((γ r).ofWithMetric.1) (derivWithin u s r) (derivWithin u s r)) k = 0 at hk
    rw [hderiv2_coord k, hΓ_coord k] at hk
    exact hk
  · intro h
    ext k
    simp only [PiLp.add_apply, PiLp.zero_apply]
    change (derivWithin (derivWithin u s) s r) k +
        (TauCeti.Manifold.christoffelSecondKind
          (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z))
          ((γ r).ofWithMetric.1) (derivWithin u s r) (derivWithin u s r)) k = 0
    rw [hderiv2_coord k, hΓ_coord k]
    exact h k

end OpenMatrixChristoffelAndGeodesic

/-! ### 2. Transition Risk (Length), Transition Energy, and Cauchy–Schwarz -/

section TransitionRiskAndEnergy

variable {d : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {g_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g_mat x i j) U}
  {hg_pos : ∀ x ∈ U, (g_mat x).PosDef}

/-- The transition risk $\mathcal{R}[\gamma]$ of a curve $\gamma$ in
`TauCeti.WithMetric gM` over `[a, b]`, defined as its Riemannian length
`(Manifold.pathELength (𝓡 d) γ a b).toReal`. -/
def transitionRisk {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) (a b : ℝ) : ℝ :=
  (Manifold.pathELength (𝓡 d) γ a b).toReal

/-- Definitional unfolding of `transitionRisk`. -/
theorem transitionRisk_def {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) (a b : ℝ) :
    transitionRisk gM γ a b = (Manifold.pathELength (𝓡 d) γ a b).toReal := by
  rfl

/-- Transition risk is always nonnegative. -/
theorem transitionRisk_nonneg {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) (a b : ℝ) :
    0 ≤ transitionRisk gM γ a b :=
  ENNReal.toReal_nonneg

/-- Transition risk vanishes on a degenerate parameter interval `[a, a]`. -/
@[simp, grind =]
theorem transitionRisk_self {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) (a : ℝ) :
    transitionRisk gM γ a a = 0 := by
  simp [transitionRisk_def]

/-- Transition risk depends only on the values of `γ` on `[a, b]`. -/
theorem transitionRisk_congr {m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    {γ γ' : ℝ → TauCeti.WithMetric gM} {a b : ℝ} (h : EqOn γ γ' (Set.Icc a b)) :
    transitionRisk gM γ a b = transitionRisk gM γ' a b := by
  simp only [transitionRisk_def, Manifold.pathELength_congr h]

/-- Transition risk is invariant under monotone reparametrizations on `[a, b]`. -/
theorem transitionRisk_comp_of_monotoneOn {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : MonotoneOn φ (Set.Icc a b)) (hφdiff : DifferentiableOn ℝ φ (Set.Icc a b))
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 d) γ (Set.Icc (φ a) (φ b))) :
    transitionRisk gM (γ ∘ φ) a b = transitionRisk gM γ (φ a) (φ b) := by
  rw [transitionRisk_def, transitionRisk_def,
    Manifold.pathELength_comp_of_monotoneOn hab hφ hφdiff hγ]

/-- The transition energy functional $E[\gamma] = \int_a^b \|\dot\gamma(t)\|_g^2\,\mathrm{d}t$,
matching `E[γ] = 2 * TauCeti.Manifold.energy` in the paper. -/
def transitionEnergy {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) (a b : ℝ) : ℝ :=
  2 * TauCeti.Manifold.energy (𝓡 d) γ a b

/-- Definitional unfolding of `transitionEnergy`. -/
theorem transitionEnergy_def {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) (a b : ℝ) :
    transitionEnergy gM γ a b = 2 * TauCeti.Manifold.energy (𝓡 d) γ a b := by
  rfl

/-- Transition energy as the integral of squared Riemannian speed. -/
theorem transitionEnergy_eq_integral_norm_sq {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) (a b : ℝ) :
    transitionEnergy gM γ a b =
      ∫ t in a..b, ‖TauCeti.Manifold.curveVelocity (𝓡 d) γ t‖ ^ 2 := by
  rw [transitionEnergy_def, TauCeti.Manifold.energy_def]
  ring

/-- Transition energy vanishes on a degenerate parameter interval `[a, a]`. -/
@[simp, grind =]
theorem transitionEnergy_self {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) (a : ℝ) :
    transitionEnergy gM γ a a = 0 := by
  simp [transitionEnergy_def]

/-- Transition energy is nonnegative for `a ≤ b`. -/
theorem transitionEnergy_nonneg {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (γ : ℝ → TauCeti.WithMetric gM) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ transitionEnergy gM γ a b :=
  mul_nonneg two_pos.le (TauCeti.Manifold.energy_nonneg _ hab)

/-- Transition energy depends only on `γ` on the open interval `(a, b)`. -/
theorem transitionEnergy_congr {m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    {γ γ' : ℝ → TauCeti.WithMetric gM} {a b : ℝ} (h : EqOn γ γ' (Set.uIoo a b)) :
    transitionEnergy gM γ a b = transitionEnergy gM γ' a b := by
  simp only [transitionEnergy_def, TauCeti.Manifold.energy_congr h]

/-- Coordinate integral formula for `pathELength` of a `C¹` curve in
`TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat ...)`. -/
theorem pathELength_withMetric_open_eq_ofReal_integral
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b)) :
    Manifold.pathELength (𝓡 d) γ a b =
      ENNReal.ofReal (∫ t in a..b,
        √(TauCeti.Manifold.matrixBilinearForm (g_mat (γ t).ofWithMetric.1)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b) t)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b) t))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hγM : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 1 γ (Set.Icc a b) :=
      (contMDiffOn_withMetric_open_iff γ (Set.Icc a b)).mpr hγ
    rw [hγM.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_curveVelocityWithin_withMetric_open,
      TauCeti.Manifold.matrixBilinearForm_apply]

/-- Coordinate integral formula for `transitionRisk` of a `C¹` curve in
`TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat ...)`. -/
theorem transitionRisk_eq_integral_withMetric_open
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b)) :
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b =
      ∫ t in a..b,
        √(TauCeti.Manifold.matrixBilinearForm (g_mat (γ t).ofWithMetric.1)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b) t)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b) t)) := by
  rw [transitionRisk_def, pathELength_withMetric_open_eq_ofReal_integral γ hab hγ,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _)]

/-- Coordinate integral formula for `transitionEnergy` of a `C¹` curve in
`TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat ...)`. -/
theorem transitionEnergy_eq_integral_withMetric_open
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {a b : ℝ} (hab : a ≤ b) :
    transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b =
      ∫ t in a..b,
        TauCeti.Manifold.matrixBilinearForm (g_mat (γ t).ofWithMetric.1)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b) t)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b) t) := by
  rw [transitionEnergy_def, TauCeti.Manifold.energy_eq_integral_curveVelocityWithin (I := 𝓡 d) γ
    (by rw [Set.uIcc_of_le hab])]
  have h2 : 2 * ((∫ t in a..b,
      ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc a b) t‖ ^ 2) / 2) =
      ∫ t in a..b, ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc a b) t‖ ^ 2 := by
    ring
  rw [h2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [norm_sq_curveVelocityWithin_withMetric_open, TauCeti.Manifold.matrixBilinearForm_apply]

private lemma derivWithin_simplexEmbed_comp {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin (n - 1))}
    {a b : ℝ} (hab : a < b) (hu : ContDiffOn ℝ 1 u (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (fun τ ↦ simplexEmbed n (u τ)) (Set.Icc a b) t =
      Matrix.toEuclideanLin (simplexJacobian n) (derivWithin u (Set.Icc a b) t) := by
  have hdu : DifferentiableWithinAt ℝ u (Set.Icc a b) t :=
    (hu.differentiableOn one_ne_zero) t ht
  have hcomp : HasDerivWithinAt (simplexEmbed n ∘ u)
      ((Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap
        (derivWithin u (Set.Icc a b) t)) (Set.Icc a b) t :=
    (hasFDerivAt_simplexEmbed n (u t)).comp_hasDerivWithinAt t hdu.hasDerivWithinAt
  exact HasDerivWithinAt.derivWithin hcomp (uniqueDiffOn_Icc hab t ht)

/-- Ambient-weight integral formula for `transitionRisk` under `simplexMarketFisherMetric`,
matching $\mathcal{R}[\gamma] = \int_a^b \sqrt{\dot{w}(t)^\top G(w(t)) \dot{w}(t)}\,\mathrm{d}t$. -/
theorem transitionRisk_simplexMarketFisher_eq_integral {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (γ : ℝ → TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa))
    {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b)) :
    transitionRisk (simplexMarketFisherMetric hSigma hkappa) γ a b =
      ∫ t in a..b,
        √(inner ℝ
          (derivWithin (fun τ ↦ simplexEmbed n (γ τ).ofWithMetric.1) (Set.Icc a b) t)
          (Matrix.toEuclideanLin
            (marketFisherMatrix Sigma kappa (simplexEmbed n (γ t).ofWithMetric.1))
            (derivWithin (fun τ ↦ simplexEmbed n (γ τ).ofWithMetric.1) (Set.Icc a b) t))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let γ' : ℝ → TauCeti.WithMetric
        (openMatrixRiemannianMetric (simplexChartOpens n)
          (inducedChartMatrix (marketFisherMatrix Sigma kappa))
          (contDiffOn_inducedChartMatrix_marketFisher Sigma kappa)
          (fun _ hx ↦ posDef_inducedChartMatrix (marketFisherMatrix_posDef hSigma hkappa
            (mem_openSimplexWeights_iff.mp
              (simplexEmbed_mem_openSimplexWeights_iff.mpr hx)).1))) := γ
    change transitionRisk _ γ' a b =
      ∫ t in a..b,
        √(inner ℝ
          (derivWithin (fun τ ↦ simplexEmbed n (γ' τ).ofWithMetric.1) (Set.Icc a b) t)
          (Matrix.toEuclideanLin
            (marketFisherMatrix Sigma kappa (simplexEmbed n (γ' t).ofWithMetric.1))
            (derivWithin (fun τ ↦ simplexEmbed n (γ' τ).ofWithMetric.1) (Set.Icc a b) t)))
    rw [transitionRisk_eq_integral_withMetric_open γ' hab hγ]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc a b := Set.uIcc_of_le hab ▸ ht
    rw [derivWithin_simplexEmbed_comp (u := fun τ ↦ (γ' τ).ofWithMetric.1) hlt hγ ht',
      TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
      inner_toEuclideanLin_inducedChartMatrix]
    rfl

/-- Ambient-weight integral formula for `transitionRisk` under `simplexEndoMetric`,
matching $\mathcal{R}[\gamma] = \int_a^b \sqrt{\dot{w}(t)^\top G_{\mathrm{endo}}(w(t))
\dot{w}(t)}\,\mathrm{d}t$. -/
theorem transitionRisk_simplexEndo_eq_integral {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta) (C : Finset (Fin n × Fin n))
    (γ : ℝ → TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C))
    {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b)) :
    transitionRisk (simplexEndoMetric hSigma hkappa heta C) γ a b =
      ∫ t in a..b,
        √(inner ℝ
          (derivWithin (fun τ ↦ simplexEmbed n (γ τ).ofWithMetric.1) (Set.Icc a b) t)
          (Matrix.toEuclideanLin
            (endoRiskMatrix Sigma kappa eta C (simplexEmbed n (γ t).ofWithMetric.1))
            (derivWithin (fun τ ↦ simplexEmbed n (γ τ).ofWithMetric.1) (Set.Icc a b) t))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let γ' : ℝ → TauCeti.WithMetric
        (openMatrixRiemannianMetric (simplexChartOpens n)
          (inducedChartMatrix (endoRiskMatrix Sigma kappa eta C))
          (contDiffOn_inducedChartMatrix_endoRisk Sigma kappa eta C)
          (fun _ hx ↦ posDef_inducedChartMatrix (endoRiskMatrix_posDef hSigma hkappa heta C
            (mem_openSimplexWeights_iff.mp
              (simplexEmbed_mem_openSimplexWeights_iff.mpr hx)).1))) := γ
    change transitionRisk _ γ' a b =
      ∫ t in a..b,
        √(inner ℝ
          (derivWithin (fun τ ↦ simplexEmbed n (γ' τ).ofWithMetric.1) (Set.Icc a b) t)
          (Matrix.toEuclideanLin
            (endoRiskMatrix Sigma kappa eta C (simplexEmbed n (γ' t).ofWithMetric.1))
            (derivWithin (fun τ ↦ simplexEmbed n (γ' τ).ofWithMetric.1) (Set.Icc a b) t)))
    rw [transitionRisk_eq_integral_withMetric_open γ' hab hγ]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc a b := Set.uIcc_of_le hab ▸ ht
    rw [derivWithin_simplexEmbed_comp (u := fun τ ↦ (γ' τ).ofWithMetric.1) hlt hγ ht',
      TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
      inner_toEuclideanLin_inducedChartMatrix]
    rfl

/-- Cauchy–Schwarz inequality relating transition risk and transition energy for a `C¹` curve:
$\mathcal{R}[\gamma]^2 \le (b - a)\,E[\gamma]$. -/
theorem sq_transitionRisk_le_mul_transitionEnergy
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b)) :
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b ^ 2 ≤
      (b - a) *
        transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hγM : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 1 γ (Set.Icc a b) :=
      (contMDiffOn_withMetric_open_iff γ (Set.Icc a b)).mpr hγ
    have hlen : Manifold.pathELength (𝓡 d) γ a b ≤
        ENNReal.ofReal √(2 * (b - a) * TauCeti.Manifold.energy (𝓡 d) γ a b) :=
      hγM.pathELength_le_ofReal_sqrt_energy subset_rfl
    have hle : transitionRisk gM γ a b ≤
        √((b - a) * transitionEnergy gM γ a b) := by
      rw [transitionRisk_def]
      have heq : 2 * (b - a) * TauCeti.Manifold.energy (𝓡 d) γ a b =
           (b - a) * transitionEnergy gM γ a b := by
        rw [transitionEnergy_def]
        ring
      rw [heq] at hlen
      exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hlen
    have hnn : 0 ≤ (b - a) * transitionEnergy gM γ a b :=
      mul_nonneg (sub_nonneg.mpr hab) (transitionEnergy_nonneg gM γ hab)
    have hsq : transitionRisk gM γ a b ^ 2 ≤
        (√((b - a) * transitionEnergy gM γ a b)) ^ 2 :=
      pow_le_pow_left₀ (transitionRisk_nonneg gM γ a b) hle 2
    rwa [Real.sq_sqrt hnn] at hsq

/-- On `[0, 1]`, transition risk squared is bounded by transition energy:
$\mathcal{R}[\gamma]^2 \le E[\gamma]$. -/
theorem sq_transitionRisk_le_transitionEnergy
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1)) :
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 ^ 2 ≤
      transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 := by
  simpa using sq_transitionRisk_le_mul_transitionEnergy γ zero_le_one hγ

/-- For a `C¹` curve on `[a, b]` with `a < b`, Cauchy–Schwarz equality
$\mathcal{R}[\gamma]^2 = (b - a) E[\gamma]$ holds if and only if the curve has constant speed
$\mathcal{R}[\gamma] / (b - a)$ on `[a, b]`. -/
theorem sq_transitionRisk_eq_mul_transitionEnergy_iff
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b)) :
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b ^ 2 =
        (b - a) *
          transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b ↔
      ∀ t ∈ Set.Icc a b,
        ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc a b) t‖ =
          transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b /
            (b - a) := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  have hγM : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 1 γ (Set.Icc a b) :=
    (contMDiffOn_withMetric_open_iff γ (Set.Icc a b)).mpr hγ
  set v : ℝ → ℝ := fun t ↦ ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc a b) t‖
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    hγM.continuousOn_norm_curveVelocityWithin (uniqueDiffOn_Icc hab).uniqueMDiffOn
  have hv_int : IntervalIntegrable v volume a b :=
    (hv_cont.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hv2_int : IntervalIntegrable (fun t ↦ v t ^ 2) volume a b :=
    ((hv_cont.pow 2).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hL : transitionRisk gM γ a b = ∫ t in a..b, v t := by
    have hlen : Manifold.pathELength (𝓡 d) γ a b =
        ENNReal.ofReal (∫ t in a..b,
          ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc a b) t‖) :=
      hγM.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl
    rw [transitionRisk_def, hlen,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _)]
  have hE : transitionEnergy gM γ a b = ∫ t in a..b, v t ^ 2 := by
    rw [transitionEnergy_def, TauCeti.Manifold.energy_eq_integral_curveVelocityWithin (I := 𝓡 d) γ
      (by rw [Set.uIcc_of_le hab.le])]
    ring
  set c : ℝ := transitionRisk gM γ a b / (b - a)
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hc_cont : ContinuousOn (fun s ↦ (v s - c) ^ 2) (Set.Icc a b) :=
    (hv_cont.sub continuousOn_const).pow 2
  have hc_int : IntervalIntegrable (fun t ↦ (v t - c) ^ 2) volume a b :=
    (hc_cont.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hvar : ∫ t in a..b, (v t - c) ^ 2 =
      transitionEnergy gM γ a b - transitionRisk gM γ a b ^ 2 / (b - a) := by
    have hexp : (fun t ↦ (v t - c) ^ 2) = fun t ↦ v t ^ 2 - 2 * c * v t + c ^ 2 := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_add (hv2_int.sub (hv_int.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hv2_int (hv_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      ← hE, ← hL]
    dsimp only [c]
    field_simp [hba.ne']
    ring
  constructor
  · intro heq t ht
    have hzero : ∫ s in a..b, (v s - c) ^ 2 = 0 := by
      rw [hvar, sub_eq_zero, eq_div_iff hba.ne', mul_comm, heq]
    have hzero' : ∫ s in Set.Ioc a b, (v s - c) ^ 2 = 0 := by
      rwa [intervalIntegral.integral_of_le hab.le] at hzero
    have hae : (fun s ↦ (v s - c) ^ 2) =ᶠ[ae (volume.restrict (Set.Ioc a b))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hc_int.1).mp hzero'
    have hoo : EqOn (fun s ↦ (v s - c) ^ 2) (fun _ ↦ 0) (Set.Ioo a b) :=
      Measure.eqOn_open_of_ae_eq
        (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae) isOpen_Ioo
        (hc_cont.mono Set.Ioo_subset_Icc_self) continuousOn_const
    have ht_cl : t ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact ht
    have hne : (𝓝[Set.Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
    have h1 : Tendsto (fun s ↦ (v s - c) ^ 2) (𝓝[Set.Ioo a b] t) (𝓝 ((v t - c) ^ 2)) :=
      (hc_cont t ht).mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
    have h2 : Tendsto (fun s ↦ (v s - c) ^ 2) (𝓝[Set.Ioo a b] t) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall hoo.symm))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique h1 h2))
  · intro hconst
    have hconst' : EqOn (fun s ↦ (v s - c) ^ 2) (fun _ ↦ 0) (Set.Icc a b) := fun s hs ↦ by
      simp [v, hconst s hs, c]
    have hzero : ∫ s in a..b, (v s - c) ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (fun s hs ↦ hconst' (Set.uIcc_of_le hab.le ▸ hs)),
        intervalIntegral.integral_zero]
    rw [hvar, sub_eq_zero, eq_div_iff hba.ne', mul_comm] at hzero
    exact hzero.symm

/-- Any geodesic on `[a, b]` (`a ≤ b`) attains equality in the Cauchy–Schwarz bound:
$\mathcal{R}[\gamma]^2 = (b - a)\,E[\gamma]$. -/
theorem sq_transitionRisk_eq_mul_transitionEnergy_of_isGeodesicCurveOn
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {a b : ℝ} (hab : a ≤ b) (hgeo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc a b)) :
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b ^ 2 =
      (b - a) *
        transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hconst : ∀ t ∈ Set.Icc a b,
        ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc a b) t‖ =
          ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc a b) a‖ := fun t ht ↦
      hgeo.norm_curveVelocityWithin_eq isPreconnected_Icc ht (Set.left_mem_Icc.mpr hab)
    have hE : transitionEnergy gM γ a b =
        (b - a) * ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc a b) a‖ ^ 2 := by
      rw [transitionEnergy_def, hgeo.energy_eq (by rw [Set.uIcc_of_le hab])]
      ring
    have hγ1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 1 γ (Set.Icc a b) :=
      hgeo.contMDiffOn.of_le (by norm_num)
    have hR : transitionRisk gM γ a b =
        (b - a) * ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc a b) a‖ := by
      rw [transitionRisk_def,
        hγ1.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl,
        ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _),
        intervalIntegral.integral_congr (fun t ht ↦ hconst t (Set.uIcc_of_le hab ▸ ht)),
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hR, hE]
    ring

private lemma contMDiffOn_withMetric_iff {k m : ℕ∞ω}
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    (γ : ℝ → TauCeti.WithMetric gM) (s : Set ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) k γ s ↔
      ContDiffOn ℝ k (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s := by
  rw [← contMDiffOn_iff_contDiffOn]
  constructor
  · intro h
    exact contMDiff_subtype_val.comp_contMDiffOn
      (TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn h)
  · intro h
    have hsub : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) k (TauCeti.WithMetric.ofWithMetric ∘ γ) s :=
      (TauCeti.ContMDiffOn.subtypeVal_comp_iff U
        (TauCeti.WithMetric.ofWithMetric ∘ γ) s).mp h
    simpa [Function.comp_def, TauCeti.WithMetric.toWithMetric_ofWithMetric] using
      (TauCeti.WithMetric.contMDiff_toWithMetric (g := gM)).comp_contMDiffOn hsub

private lemma inner_variationField_chartVariation_withMetric
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    {γ : ℝ → TauCeti.WithMetric gM} {x₀ : TauCeti.WithMetric gM}
    {J : Set ℝ} {φ : ℝ → ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt (𝓡 d) x₀).source)
    (hφJ : Function.support φ ⊆ J) (t : ℝ) :
    inner ℝ
        (TauCeti.Manifold.variationField (𝓡 d)
          (TauCeti.Manifold.chartVariation (𝓡 d) γ x₀ J φ e) t)
        (CovariantDerivative.acceleration
          (CovariantDerivative.leviCivitaConnection (𝓡 d) (TauCeti.WithMetric gM))
          (TauCeti.Manifold.chartVariation (𝓡 d) γ x₀ J φ e 0) t) =
      φ t * inner ℝ
        ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x₀).symmL ℝ (γ t) e)
        (CovariantDerivative.acceleration
          (CovariantDerivative.leviCivitaConnection (𝓡 d) (TauCeti.WithMetric gM)) γ t) := by
  by_cases htJ : t ∈ J
  · rw [TauCeti.Manifold.chartVariation_zero hJ,
      TauCeti.Manifold.variationField_chartVariation hJ htJ, real_inner_smul_left]
  · have hφt : φ t = 0 := Function.notMem_support.mp fun h ↦ htJ (hφJ h)
    rw [TauCeti.Manifold.variationField_eq_zero (Eventually.of_forall fun s ↦ by
      rw [TauCeti.Manifold.chartVariation_of_notMem htJ,
        TauCeti.Manifold.chartVariation_of_notMem htJ]),
      inner_zero_left, hφt, zero_mul]

private lemma isGeodesicCurveOn_Ioo_of_energy_min
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)}
    {γ : ℝ → TauCeti.WithMetric gM} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b))
    (hmin : ∀ δ : ℝ → TauCeti.WithMetric gM,
      ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ δ) (Set.Icc a b) →
      δ a = γ a → δ b = γ b →
      TauCeti.Manifold.energy (𝓡 d) γ a b ≤ TauCeti.Manifold.energy (𝓡 d) δ a b) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Ioo a b) := by
  let u : ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ
  have hγM_cc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 2 γ (Set.Icc a b) :=
    (contMDiffOn_withMetric_iff γ (Set.Icc a b)).mpr hγ
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo]
  refine ⟨hγM_cc.mono Set.Ioo_subset_Icc_self, fun r hr ↦ ?_⟩
  by_contra hA
  set acc := CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection (𝓡 d)
    (TauCeti.WithMetric gM)) γ
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hr)
  have hJab : Metric.ball r δ ⊆ Set.Ioo a b := hδJ
  have hJsrc : ∀ t ∈ Metric.ball r δ, γ t ∈ (extChartAt (𝓡 d) (γ r)).source := fun t _ ↦
    mem_extChartAt_source_withMetric_open (γ r) (γ t)
  have hγ_at : ∀ t ∈ Set.Ioo a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) 2 γ t := fun t ht ↦
    hγM_cc.contMDiffAt (mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, ht⟩)
  have hbump : ∀ (φ : ContDiffBump r) (e : EuclideanSpace ℝ (Fin d)), φ.rOut < δ →
      (∫ t in (r - φ.rOut)..(r + φ.rOut),
        φ t * inner ℝ ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d))
          (γ r)).symmL ℝ (γ t) e) (acc t)) = 0 ∧
      ∀ t ∈ Set.uIcc (r - φ.rOut) (r + φ.rOut), ContinuousAt (fun τ ↦
        φ τ * inner ℝ ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d))
          (γ r)).symmL ℝ (γ τ) e) (acc τ)) t := by
    intro φ e hφ
    set a' := r - φ.rOut
    set b' := r + φ.rOut
    have ha'b' : a' ≤ b' := by dsimp [a', b']; linarith [φ.rOut_pos]
    have hsub_oo : Set.uIcc a' b' ⊆ Set.Ioo a b := by
      rw [Set.uIcc_of_le ha'b']
      intro t ht
      refine hJab ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have htsub : tsupport φ ⊆ Metric.ball r δ := by
      rw [φ.tsupport_eq]
      exact Metric.closedBall_subset_ball hφ
    let F := TauCeti.Manifold.chartVariation (𝓡 d) γ (γ r) (Metric.ball r δ) φ e
    have hF0 : F 0 = γ := TauCeti.Manifold.chartVariation_zero hJsrc
    have hU_stay : ∀ᶠ s in 𝓝 (0 : ℝ),
        ∀ t ∈ Set.Icc a b, u t + (s * φ t) • e ∈ (U : Set _) := by
      have hcomp : IsCompact (u '' Set.Icc a b) :=
        isCompact_Icc.image_of_continuousOn hγ.continuousOn
      have hsubU : u '' Set.Icc a b ⊆ (U : Set _) := by
        rintro _ ⟨t, _, rfl⟩
        exact (γ t).ofWithMetric.2
      have heps : ∃ ε > 0, ∀ z ∈ u '' Set.Icc a b, Metric.ball z ε ⊆ (U : Set _) := by
        by_cases hne : (u '' Set.Icc a b).Nonempty
        · obtain ⟨ε, hε, hball⟩ := hcomp.exists_thickening_subset_open U.isOpen hsubU
          refine ⟨ε, hε, fun z hz w hw ↦ hball ?_⟩
          rw [Metric.mem_thickening_iff]
          exact ⟨z, hz, by simpa [Metric.mem_ball, dist_comm] using hw⟩
        · exact ⟨1, one_pos, fun z hz ↦ False.elim (hne ⟨z, hz⟩)⟩
      obtain ⟨ε, hε, hball⟩ := heps
      have hφ_bd : ∀ t : ℝ, φ t ≤ 1 := fun t ↦ φ.le_one
      have he_pos : 0 < ‖e‖ + 1 := by positivity
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (div_pos hε he_pos))
        fun s hs t ht ↦ ?_
      by_cases h0 : s * φ t = 0
      · rw [h0, zero_smul, add_zero]
        exact (γ t).ofWithMetric.2
      · refine hball (u t) ⟨t, ht, rfl⟩ ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_mul]
        have hφ0 : 0 ≤ φ t := φ.nonneg
        rw [abs_of_nonneg hφ0]
        have hs' : |s| < ε / (‖e‖ + 1) := by simpa [Real.dist_eq] using hs
        have hmul1 : |s| * φ t ≤ |s| := mul_le_of_le_one_right (abs_nonneg s) (hφ_bd t)
        have hmul2 : |s| * ‖e‖ < ε := by
          calc |s| * ‖e‖ ≤ |s| * (‖e‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
            _ < (ε / (‖e‖ + 1)) * (‖e‖ + 1) :=
                mul_lt_mul_of_pos_right hs' he_pos
            _ = ε := div_mul_cancel₀ ε he_pos.ne'
        calc |s| * φ t * ‖e‖ ≤ |s| * ‖e‖ := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg e)
          _ < ε := hmul2
    have hF_smooth : ∀ t ∈ Set.uIcc a' b',
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 d) 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) := by
      intro t ht
      refine TauCeti.Manifold.contMDiffAt_chartVariation Metric.isOpen_ball hJsrc φ.contDiff
        htsub (hγ_at t (hsub_oo ht)) fun _ ↦ ?_
      rw [extChartAt_withMetric_open_target, zero_mul, zero_smul, add_zero,
        extChartAt_withMetric_open_apply]
      exact (γ t).ofWithMetric.2
    have hF_C2_ab : ∀ᶠ s in 𝓝 (0 : ℝ),
        ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ F s) (Set.Icc a b) := by
      filter_upwards [hU_stay] with s hs
      have hEq : Set.EqOn (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ F s)
          (fun t ↦ u t + (s * φ t) • e) (Set.Icc a b) := by
        intro t ht
        dsimp only [Function.comp_apply, F]
        by_cases htJ : t ∈ Metric.ball r δ
        · rw [TauCeti.Manifold.chartVariation_of_mem htJ, extChartAt_withMetric_open_apply]
          exact extChartAt_withMetric_open_symm_val (γ r) (hs t ht)
        · rw [TauCeti.Manifold.chartVariation_of_notMem htJ]
          have hφ0 : φ t = 0 := Function.notMem_support.mp fun hsup ↦
            htJ (htsub (subset_tsupport φ hsup))
          simp [u, hφ0]
      refine ContDiffOn.congr ?_ hEq
      exact hγ.add (((contDiffOn_const.mul φ.contDiff.contDiffOn).smul contDiffOn_const))
    have hF_left : ∀ s t, t ≤ a' → F s t = γ t := fun s t ht ↦ by
      have hφt : φ t = 0 := by
        refine Function.notMem_support.mp ?_
        rw [φ.support_eq, Metric.mem_ball, Real.dist_eq, not_lt]
        dsimp only [a'] at ht
        linarith [neg_le_abs (t - r)]
      exact TauCeti.Manifold.chartVariation_of_mul_eq_zero hJsrc (mul_eq_zero_of_right s hφt)
    have hF_right : ∀ s t, b' ≤ t → F s t = γ t := fun s t ht ↦ by
      have hφt : φ t = 0 := by
        refine Function.notMem_support.mp ?_
        rw [φ.support_eq, Metric.mem_ball, Real.dist_eq, not_lt]
        dsimp only [b'] at ht
        linarith [le_abs_self (t - r)]
      exact TauCeti.Manifold.chartVariation_of_mul_eq_zero hJsrc (mul_eq_zero_of_right s hφt)
    have hF_min : IsLocalMin (fun s ↦ TauCeti.Manifold.energy (𝓡 d) (F s) a' b') 0 := by
      filter_upwards [hF_C2_ab] with s hs
      have ha'_lt : a < a' := (hsub_oo (Set.left_mem_uIcc)).1
      have hb'_lt : b' < b := (hsub_oo (Set.right_mem_uIcc)).2
      have hFs_a : F s a = γ a := hF_left s a ha'_lt.le
      have hFs_b : F s b = γ b := hF_right s b hb'_lt.le
      have hE_le : TauCeti.Manifold.energy (𝓡 d) γ a b ≤
          TauCeti.Manifold.energy (𝓡 d) (F s) a b :=
        hmin (F s) hs hFs_a hFs_b
      have hγ_int (x y : ℝ) (hxy : Set.uIcc x y ⊆ Set.Icc a b) :
          IntervalIntegrable (fun t ↦ ‖TauCeti.Manifold.curveVelocity (𝓡 d) γ t‖ ^ 2)
            volume x y :=
        (hγM_cc.of_le (by norm_num)).intervalIntegrable_norm_curveVelocity_sq
          (uniqueDiffOn_Icc hab).uniqueMDiffOn hxy
      have hFs_int (x y : ℝ) (hxy : Set.uIcc x y ⊆ Set.Icc a b) :
          IntervalIntegrable (fun t ↦ ‖TauCeti.Manifold.curveVelocity (𝓡 d) (F s) t‖ ^ 2)
            volume x y :=
        (((contMDiffOn_withMetric_iff (F s) (Set.Icc a b)).mpr hs).of_le
          (by norm_num)).intervalIntegrable_norm_curveVelocity_sq
          (uniqueDiffOn_Icc hab).uniqueMDiffOn hxy
      have hsub_aa' : Set.uIcc a a' ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le ha'_lt.le]
        exact Set.Icc_subset_Icc_right (by linarith)
      have hsub_a'b' : Set.uIcc a' b' ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le ha'b']
        exact Set.Icc_subset_Icc ha'_lt.le hb'_lt.le
      have hsub_ab' : Set.uIcc a b' ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le (ha'_lt.le.trans ha'b')]
        exact Set.Icc_subset_Icc_right hb'_lt.le
      have hsub_b'b : Set.uIcc b' b ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le hb'_lt.le]
        exact Set.Icc_subset_Icc_left (ha'_lt.le.trans ha'b')
      have hE_γ : TauCeti.Manifold.energy (𝓡 d) γ a b =
          TauCeti.Manifold.energy (𝓡 d) γ a a' + TauCeti.Manifold.energy (𝓡 d) γ a' b' +
            TauCeti.Manifold.energy (𝓡 d) γ b' b := by
        rw [TauCeti.Manifold.energy_add_adjacent γ (hγ_int a a' hsub_aa')
          (hγ_int a' b' hsub_a'b'),
          TauCeti.Manifold.energy_add_adjacent γ (hγ_int a b' hsub_ab') (hγ_int b' b hsub_b'b)]
      have hE_Fs : TauCeti.Manifold.energy (𝓡 d) (F s) a b =
          TauCeti.Manifold.energy (𝓡 d) γ a a' + TauCeti.Manifold.energy (𝓡 d) (F s) a' b' +
            TauCeti.Manifold.energy (𝓡 d) γ b' b := by
        have hL_congr : TauCeti.Manifold.energy (𝓡 d) (F s) a a' =
            TauCeti.Manifold.energy (𝓡 d) γ a a' :=
          TauCeti.Manifold.energy_congr fun t ht ↦
            hF_left s t (Set.uIoo_of_le ha'_lt.le ▸ ht).2.le
        have hR_congr : TauCeti.Manifold.energy (𝓡 d) (F s) b' b =
            TauCeti.Manifold.energy (𝓡 d) γ b' b :=
          TauCeti.Manifold.energy_congr fun t ht ↦
            hF_right s t (Set.uIoo_of_le hb'_lt.le ▸ ht).1.le
        rw [← hL_congr, ← hR_congr,
          TauCeti.Manifold.energy_add_adjacent (F s) (hFs_int a a' hsub_aa')
            (hFs_int a' b' hsub_a'b'),
          TauCeti.Manifold.energy_add_adjacent (F s) (hFs_int a b' hsub_ab')
            (hFs_int b' b hsub_b'b)]
      change TauCeti.Manifold.energy (𝓡 d) (F 0) a' b' ≤
        TauCeti.Manifold.energy (𝓡 d) (F s) a' b'
      rw [hF0]
      linarith
    have hderiv := TauCeti.Manifold.hasDerivAt_energy hF_smooth
    have hVa : TauCeti.Manifold.variationField (𝓡 d) F a' = 0 :=
      TauCeti.Manifold.variationField_eq_zero (Eventually.of_forall fun s ↦ by
        rw [hF_left s a' le_rfl, hF_left 0 a' le_rfl])
    have hVb : TauCeti.Manifold.variationField (𝓡 d) F b' = 0 :=
      TauCeti.Manifold.variationField_eq_zero (Eventually.of_forall fun s ↦ by
        rw [hF_right s b' le_rfl, hF_right 0 b' le_rfl])
    rw [hVa, hVb, inner_zero_left, inner_zero_left, sub_self, zero_sub] at hderiv
    have hint_eq := neg_eq_zero.mp (hF_min.hasDerivAt_eq_zero hderiv)
    have hpt := inner_variationField_chartVariation_withMetric (gM := gM) (e := e) hJsrc
      ((subset_tsupport φ).trans htsub)
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simpa only [F, acc, hpt] using hint_eq
    · simpa only [F, acc, hpt] using
        TauCeti.Manifold.continuousAt_inner_variationField_acceleration (hF_smooth t ht)
  set triv := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) (γ r)
  set e : EuclideanSpace ℝ (Fin d) := triv.continuousLinearMapAt ℝ (γ r) (acc r)
  set g : ℝ → ℝ := fun t ↦ inner ℝ (triv.symmL ℝ (γ t) e) (acc t)
  have hg0 : 0 < g r := by
    dsimp only [g, e]
    rw [Trivialization.symmL_continuousLinearMapAt _
      (FiberBundle.mem_baseSet_trivializationAt' (γ r)), real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hA) 2
  let φ₁ : ContDiffBump r := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hgcont : ContinuousAt g r := by
    have hr_mem : r ∈ Set.uIcc (r - φ₁.rOut) (r + φ₁.rOut) := by
      rw [Set.uIcc_of_le (by dsimp [φ₁]; linarith)]
      exact ⟨by dsimp [φ₁]; linarith, by dsimp [φ₁]; linarith⟩
    refine ((hbump φ₁ e (by dsimp [φ₁]; linarith)).2 r hr_mem).congr ?_
    filter_upwards [Metric.ball_mem_nhds r (by positivity : 0 < δ / 4)] with t ht
    rw [φ₁.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), one_mul]
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.mp (hgcont.eventually (lt_mem_nhds hg0))
  set ρ := min ε (δ / 2)
  have hρ : 0 < ρ := lt_min hε (by positivity)
  let φ₂ : ContDiffBump r := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hφ₂_lt : φ₂.rOut < δ := by
    dsimp [φ₂]
    linarith [min_le_right ε (δ / 2)]
  obtain ⟨hint2, hcont2⟩ := hbump φ₂ e hφ₂_lt
  have hnn : ∀ t, 0 ≤ φ₂ t * g t := fun t ↦ by
    by_cases ht : t ∈ Metric.ball r ρ
    · exact mul_nonneg φ₂.nonneg (hεg (lt_of_lt_of_le ht (min_le_left _ _))).le
    · have hφt : φ₂ t = 0 := Function.notMem_support.mp (by rwa [φ₂.support_eq])
      rw [hφt, zero_mul]
  have hzero := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hnn) (ContinuousOn.intervalIntegrable fun t ht ↦
      (hcont2 t ht).continuousWithinAt)).mp hint2
  have hsub2 : Set.Ioo (r - φ₂.rOut) (r + φ₂.rOut) ⊆
      Set.Ioc (r - φ₂.rOut) (r + φ₂.rOut) ∪ Set.Ioc (r + φ₂.rOut) (r - φ₂.rOut) :=
    Set.Ioo_subset_Ioc_self.trans Set.subset_union_left
  have hr_oo : r ∈ Set.Ioo (r - φ₂.rOut) (r + φ₂.rOut) :=
    ⟨by linarith [φ₂.rOut_pos], by linarith [φ₂.rOut_pos]⟩
  have hr_ucc : ∀ t ∈ Set.Ioo (r - φ₂.rOut) (r + φ₂.rOut),
      t ∈ Set.uIcc (r - φ₂.rOut) (r + φ₂.rOut) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith [φ₂.rOut_pos])]
    exact Set.Ioo_subset_Icc_self ht
  have heq : φ₂ r * g r = 0 :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub2 hzero) isOpen_Ioo
      (fun t ht ↦ (hcont2 t (hr_ucc t ht)).continuousWithinAt) continuousOn_const hr_oo
  rw [φ₂.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), one_mul] at heq
  exact hg0.ne' heq

/-- Any `C²` curve on `[a, b]` (`a < b`) that minimizes `transitionEnergy` among `C²` curves with
the same endpoints is a geodesic on `[a, b]`. -/
theorem isGeodesicCurveOn_of_transitionEnergy_min
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b))
    (hmin : ∀ δ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos),
      ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ δ) (Set.Icc a b) →
      δ a = γ a → δ b = γ b →
      transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b ≤
        transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) δ a b) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc a b) := by
  let u : ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ
  have hγ_oo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Ioo a b) :=
    isGeodesicCurveOn_Ioo_of_energy_min hab hγ fun δ hδ hδa hδb ↦ by
      have h := hmin δ hδ hδa hδb
      rw [transitionEnergy_def, transitionEnergy_def] at h
      linarith
  rw [isGeodesicCurveOn_withMetric_open_iff γ (uniqueDiffOn_Icc hab)]
  refine ⟨hγ, fun r hr ↦ ?_⟩
  have hoo_eq := (isGeodesicCurveOn_withMetric_open_iff γ isOpen_Ioo.uniqueDiffOn).mp hγ_oo
  let F_lhs : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t +
      TauCeti.Manifold.christoffelSecondKind
        (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z)) (u t)
        (derivWithin u (Set.Icc a b) t) (derivWithin u (Set.Icc a b) t)
  have hF_zero_oo : Set.EqOn F_lhs (fun _ ↦ 0) (Set.Ioo a b) := fun t ht ↦ by
    have hnhds : Set.Icc a b ∈ 𝓝 t :=
      mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, ht⟩
    have hdu : derivWithin u (Set.Icc a b) t = derivWithin u (Set.Ioo a b) t := by
      rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)]
    have hdu_ev : derivWithin u (Set.Icc a b) =ᶠ[𝓝 t] derivWithin u (Set.Ioo a b) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      have hτ_nhds : Set.Icc a b ∈ 𝓝 τ :=
        mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, hτ⟩
      rw [derivWithin_of_mem_nhds hτ_nhds, derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hτ)]
    have hd2u : derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t =
        derivWithin (derivWithin u (Set.Ioo a b)) (Set.Ioo a b) t := by
      rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)]
      exact hdu_ev.deriv_eq
    dsimp only [F_lhs]
    rw [hd2u, hdu]
    exact hoo_eq.2 t ht
  have hF_cont : ContinuousOn F_lhs (Set.Icc a b) := by
    have hd1 : ContinuousOn (derivWithin u (Set.Icc a b)) (Set.Icc a b) :=
      (hγ.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)).continuousOn
    have hd2 : ContinuousOn (derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b))
        (Set.Icc a b) :=
      ((hγ.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)).derivWithin
        (uniqueDiffOn_Icc hab) (m := 0) le_rfl).continuousOn
    have hB_smooth : ContDiffOn ℝ ∞
        (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z)) U :=
      contDiffOn_matrixBilinearForm_open U g_mat hg_smooth
    have hΓ_cont : ContinuousOn (TauCeti.Manifold.christoffelSecondKind
        (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z))) U :=
      (TauCeti.Manifold.contDiffOn_christoffelSecondKind (m := ∞) (n := 1)
        U.isOpen hB_smooth
        (show ((1 + 1 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top)
        (fun z hz ↦ nondegenerate_matrixBilinearForm_open hg_pos hz)).continuousOn
    have hΓu_cont : ContinuousOn (fun t ↦ TauCeti.Manifold.christoffelSecondKind
        (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z)) (u t)) (Set.Icc a b) :=
      hΓ_cont.comp hγ.continuousOn fun t _ ↦ (γ t).ofWithMetric.2
    exact hd2.add ((hΓu_cont.clm_apply hd1).clm_apply hd1)
  have hr_cl : r ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact hr
  have hne : (𝓝[Set.Ioo a b] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr_cl
  have h1 : Tendsto F_lhs (𝓝[Set.Ioo a b] r) (𝓝 (F_lhs r)) :=
    (hF_cont r hr).mono_left (nhdsWithin_mono r Set.Ioo_subset_Icc_self)
  have h2 : Tendsto F_lhs (𝓝[Set.Ioo a b] r) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall hF_zero_oo.symm))
  exact tendsto_nhds_unique h1 h2

end TransitionRiskAndEnergy

end Papers.arxiv_2609_22459

end
end
