module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2604_22055.Defs
public import Papers.arxiv_2604_22055.TubularGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Epidemiological and Molecular Dynamics Case Studies (`arXiv:2604.22055v1`)

Formalizes Section 5.2 (Case Study C2, two-strain SIR epidemiological inverse problem) and
Section 5.3 (Case Study C3, tetrahedral molecular configuration manifold) of `arXiv:2604.22055v1`:

1. **Section 5.2 (`sir*`)**: Governing ODE vector field `sirVectorField` on `ℝ⁴`, reported
   incidence observation `sirOutput`, strain-swap involutions `sirSwapState` and `sirSwapParams`,
   ODE equivariance and observation invariance, exact and regularized identifiable combination maps
   `sirIdentifiableMap` (`ξ`) and `sirRegularizedMap` (`\tilde{ξ}`), global `C^∞` smoothness of
   `sirRegularizedMap δ` on `ℝ⁵` whenever `δ ≠ 0`, and disconnected open-half-space separation of
   `θ` and `sirSwapParams θ` on the identifiable level set whenever `γ₁ ≠ γ₂`.
2. **Section 5.3 (`tetra*`)**: Six-constraint tetrahedral bond-length and bond-angle map
   `tetraConstraint : ℝ⁹ → ℝ⁶`, `ConstraintAssumptions`, `IsCompact`, `AmbientHessianAssumptions`,
   constant signed-volume magnitude `|tetraSignedDet q| = 4 * √3 / 9` on `M`, decomposition
   `M = tetraPlus ∪ tetraMinus` into two nonempty compact disjoint enantiomeric components related
   by the isometric mirror reflection `q ↦ -q`, equal surface measures
   `surfaceMeasure 9 6 M tetraPlus = surfaceMeasure 9 6 M tetraMinus` (`0 < ... < ⊤`), and the
   exact chiral Boltzmann probability ratio
   `targetMeasure (fun q ↦ α * tetraSignedDet q) tetraConstraint tetraPlus /
     targetMeasure (fun q ↦ α * tetraSignedDet q) tetraConstraint tetraMinus =
     ENNReal.ofReal (Real.exp (-2 * α * (4 * √3 / 9)))`.

## Main declarations

- `Papers.arxiv_2604_22055.sirVectorField`, `Papers.arxiv_2604_22055.sirOutput`,
  `Papers.arxiv_2604_22055.sirSwapState`, `Papers.arxiv_2604_22055.sirSwapParams`,
  `Papers.arxiv_2604_22055.sirIdentifiableMap`, `Papers.arxiv_2604_22055.sirRegularizedMap`,
  `Papers.arxiv_2604_22055.sirLevelConstraint`.
- `Papers.arxiv_2604_22055.sir_vectorField_swap`,
  `Papers.arxiv_2604_22055.sir_output_swap`,
  `Papers.arxiv_2604_22055.sir_ode_hasDerivAt_swap`,
  `Papers.arxiv_2604_22055.sir_ode_deriv_swap`,
  `Papers.arxiv_2604_22055.sir_identifiableMap_swap`,
  `Papers.arxiv_2604_22055.sir_regularizedMap_swap`,
  `Papers.arxiv_2604_22055.sir_contDiff_regularizedMap`,
  `Papers.arxiv_2604_22055.sir_levelSet_halfSpace_separation`.
- `Papers.arxiv_2604_22055.tetraBond2`, `Papers.arxiv_2604_22055.tetraBond3`,
  `Papers.arxiv_2604_22055.tetraBond4`, `Papers.arxiv_2604_22055.tetraConstraint`,
  `Papers.arxiv_2604_22055.tetraBondMatrix`, `Papers.arxiv_2604_22055.tetraSignedDet`,
  `Papers.arxiv_2604_22055.tetraPlus`, `Papers.arxiv_2604_22055.tetraMinus`.
- `Papers.arxiv_2604_22055.tetra_abs_det_eq`,
  `Papers.arxiv_2604_22055.tetra_isCompact_implicitManifold`,
  `Papers.arxiv_2604_22055.tetra_constraintAssumptions`,
  `Papers.arxiv_2604_22055.tetra_ambientHessianAssumptions`,
  `Papers.arxiv_2604_22055.tetra_implicitManifold_eq_union`,
  `Papers.arxiv_2604_22055.tetra_mirror_image_plus`,
  `Papers.arxiv_2604_22055.tetra_surfaceMeasure_plus_eq_minus`,
  `Papers.arxiv_2604_22055.tetra_boltzmann_ratio`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Sections 5.2–5.3 (Case Studies C2 and C3).

## Formalization Notes

In Section 5.3, for unit bond vectors `q₂, q₃, q₄ ∈ ℝ³` with pairwise inner
products `-1/3`, the signed determinant `V(q) = det [q₂ q₃ q₄]` satisfies `|V(q)| = 4√3 / 9`
rather than the unit-edge regular tetrahedron volume `√2 / 12`; see
`Papers/arxiv_2604_22055/ErrataMarkovAndC3.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_22055

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Real Matrix

section PrivateSurfaceHelpers

private lemma surfaceMeasure_open_inter_pos {n m : ℕ} (hmn : m ≤ n)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {q₀ : EuclideanSpace ℝ (Fin n)} (hq₀M : q₀ ∈ implicitManifold ξ) (hq₀O : q₀ ∈ O) :
    0 < surfaceMeasure n m (implicitManifold ξ) O := by
  obtain ⟨e, hq₀_src, he_smooth, he_symm, hslice⟩ := exists_isSliceChart_implicitManifold hξ hq₀M
  let K₀ := cotangentSpace ξ q₀
  have hfinK : Module.finrank ℝ K₀ = n - m := by
    have hker : K₀ = (fderiv ℝ ξ q₀).ker := cotangentSpace_eq_ker ξ q₀
    rw [hker]
    have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ ξ q₀).toLinearMap
    have hrng : (fderiv ℝ ξ q₀).toLinearMap.range = ⊤ := range_fderiv_eq_top_of_mem hξ hq₀M
    rw [hrng, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
    omega
  obtain ⟨L₀, t, ht_nhds, hL₀⟩ :=
    ((he_smooth q₀ hq₀_src).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_lipschitzOnWith
  let L : ℝ≥0 := L₀ + 1
  have hLip : LipschitzOnWith L e t := hL₀.weaken (le_add_of_nonneg_right zero_le_one)
  let u₀ : K₀ := ⟨e q₀, (hslice.mem_iff hq₀_src).mp hq₀M⟩
  let γ : K₀ → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u : EuclideanSpace ℝ (Fin n))
  have hγ_cont : ContinuousAt γ u₀ :=
    ContinuousAt.comp (f := Subtype.val)
      (he_symm (e q₀) (e.map_source hq₀_src)).continuousAt continuous_subtype_val.continuousAt
  have hγu₀ : γ u₀ = q₀ := e.left_inv hq₀_src
  have hq₀_nhds : (O ∩ e.source) ∩ t ∈ 𝓝 q₀ :=
    Filter.inter_mem ((hO.inter e.open_source).mem_nhds ⟨hq₀O, hq₀_src⟩) ht_nhds
  have hu₀_tgt : ∀ᶠ u : K₀ in 𝓝 u₀, (u : EuclideanSpace ℝ (Fin n)) ∈ e.target :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (e.map_source hq₀_src))
  have hu₀_nhds : ∀ᶠ u : K₀ in 𝓝 u₀,
      (u : EuclideanSpace ℝ (Fin n)) ∈ e.target ∧ γ u ∈ (O ∩ e.source) ∩ t :=
    hu₀_tgt.and (hγ_cont.preimage_mem_nhds (hγu₀.symm ▸ hq₀_nhds))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu₀_nhds
  let S : Set (EuclideanSpace ℝ (Fin n)) := γ '' ball u₀ r
  have hS_sub_MO : S ⊆ O ∩ implicitManifold ξ := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu_tgt, ⟨huO, hu_src⟩, _⟩ := hball hu
    refine ⟨huO, (hslice.mem_iff hu_src).mpr ?_⟩
    change e (e.symm (u : EuclideanSpace ℝ (Fin n))) ∈ (K₀ : Set _)
    rw [e.right_inv hu_tgt]
    exact u.2
  have hS_sub_t : S ⊆ t := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hball hu).2.2
  have heS : e '' S = (Subtype.val : K₀ → EuclideanSpace ℝ (Fin n)) '' ball u₀ r := by
    ext y
    simp only [S, mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (e.right_inv (hball hu).1).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨γ u, ⟨u, hu, rfl⟩, e.right_inv (hball hu).1⟩
  have hvol_pos : 0 < μHE[n - m] (e '' S) := by
    rw [heS, isometry_subtype_coe.euclideanHausdorffMeasure_image, ← hfinK,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact Metric.measure_ball_pos volume u₀ hr
  have hle : μHE[n - m] (e '' S) ≤ (L : ℝ≥0∞) ^ (n - m) * μHE[n - m] S :=
    (hLip.mono hS_sub_t).euclideanHausdorffMeasure_image_le (n - m)
  have hS_pos : 0 < μHE[n - m] S := by
    by_contra h0
    have hS0 : μHE[n - m] S = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    rw [hS0, mul_zero] at hle
    exact (hvol_pos.trans_le hle).false
  rw [surfaceMeasure_def, Measure.restrict_apply hO.measurableSet]
  exact hS_pos.trans_le (measure_mono hS_sub_MO)

private lemma surfaceMeasure_lt_top_of_isCompact {n m : ℕ} (hmn : m ≤ n)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM_comp : IsCompact (implicitManifold ξ)) :
    surfaceMeasure n m (implicitManifold ξ) univ < ⊤ := by
  let M := implicitManifold ξ
  have hlocal : ∀ q ∈ M, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ q ∈ U ∧ μHE[n - m] (M ∩ U) < ⊤ := by
    intro q hq
    obtain ⟨e, hq_src, _, he_symm, hslice⟩ := exists_isSliceChart_implicitManifold hξ hq
    let K := cotangentSpace ξ q
    have hfinK : Module.finrank ℝ K = n - m := by
      have hker : K = (fderiv ℝ ξ q).ker := cotangentSpace_eq_ker ξ q
      rw [hker]
      have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ ξ q).toLinearMap
      have hrng : (fderiv ℝ ξ q).toLinearMap.range = ⊤ := range_fderiv_eq_top_of_mem hξ hq
      rw [hrng, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
      omega
    obtain ⟨L₀, t, ht_nhds, hL₀⟩ := ((he_symm (e q) (e.map_source hq_src)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_lipschitzOnWith
    have ht_ball : e.target ∩ t ∈ 𝓝 (e q) :=
      Filter.inter_mem (e.open_target.mem_nhds (e.map_source hq_src)) ht_nhds
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht_ball
    let U : Set (EuclideanSpace ℝ (Fin n)) := e.source ∩ (fun z ↦ e z) ⁻¹' ball (e q) r
    have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
    have hqU : q ∈ U := ⟨hq_src, Set.mem_preimage.mpr (mem_ball_self hr)⟩
    let u₀ : K := ⟨e q, (hslice.mem_iff hq_src).mp hq⟩
    let B : Set (EuclideanSpace ℝ (Fin n)) :=
      (Subtype.val : K → EuclideanSpace ℝ (Fin n)) '' ball u₀ r
    have hB_sub_t : B ⊆ t := by
      rintro _ ⟨u, hu, rfl⟩
      have hd : dist (u : EuclideanSpace ℝ (Fin n)) (e q) < r := mem_ball.mp hu
      exact (hball (mem_ball.mpr hd)).2
    have hMU_sub : M ∩ U ⊆ e.symm '' B := by
      rintro x ⟨hxM, hx_src, hx_ball⟩
      have hxK : e x ∈ (K : Set _) := (hslice.mem_iff hx_src).mp hxM
      let u : K := ⟨e x, hxK⟩
      have hu_ball : u ∈ ball u₀ r := mem_ball.mp hx_ball
      exact ⟨e x, ⟨u, hu_ball, rfl⟩, e.left_inv hx_src⟩
    have hB_fin : μHE[n - m] B < ⊤ := by
      rw [isometry_subtype_coe.euclideanHausdorffMeasure_image, ← hfinK,
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact measure_ball_lt_top
    have himg_fin : μHE[n - m] (e.symm '' B) < ⊤ := by
      calc μHE[n - m] (e.symm '' B)
        _ ≤ (L₀ : ℝ≥0∞) ^ (n - m) * μHE[n - m] B :=
            (hL₀.mono hB_sub_t).euclideanHausdorffMeasure_image_le (n - m)
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hB_fin
    exact ⟨U, hU_open, hqU, (measure_mono hMU_sub).trans_lt himg_fin⟩
  choose U hU_open hqU hMU_fin using hlocal
  obtain ⟨s, hs_cov⟩ := hM_comp.elim_finite_subcover (fun q : M ↦ U q.1 q.2)
    (fun q ↦ hU_open q.1 q.2) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hqU x hx⟩)
  rw [surfaceMeasure_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hcov : M ⊆ ⋃ i ∈ s, (M ∩ U i.1 i.2) := by
    intro x hx
    obtain ⟨i, hi_s, hi_U⟩ := mem_iUnion₂.mp (hs_cov hx)
    exact mem_iUnion₂.mpr ⟨i, hi_s, hx, hi_U⟩
  calc μHE[n - m] M
    _ ≤ μHE[n - m] (⋃ i ∈ s, (M ∩ U i.1 i.2)) := measure_mono hcov
    _ ≤ ∑ i ∈ s, μHE[n - m] (M ∩ U i.1 i.2) := measure_biUnion_finset_le s _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun i _ ↦ hMU_fin i.1 i.2

end PrivateSurfaceHelpers

section TwoStrainSIR

/-- Two-strain SIR epidemic vector field on `u = (S, I₁, I₂, R) ∈ ℝ⁴` with parameter vector
`θ = (β₁, β₂, γ₁, γ₂, ρ) ∈ ℝ⁵`. -/
noncomputable def sirVectorField (θ : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (-θ 0 * u 0 * u 1 - θ 1 * u 0 * u 2) • EuclideanSpace.single 0 1 +
    (θ 0 * u 0 * u 1 - θ 2 * u 1 - θ 4 * u 1) • EuclideanSpace.single 1 1 +
    (θ 1 * u 0 * u 2 - θ 3 * u 2 - θ 4 * u 2) • EuclideanSpace.single 2 1 +
    (θ 2 * u 1 + θ 3 * u 2) • EuclideanSpace.single 3 1

lemma sirVectorField_def (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) :
    sirVectorField θ u =
      (-θ 0 * u 0 * u 1 - θ 1 * u 0 * u 2) • EuclideanSpace.single 0 1 +
        (θ 0 * u 0 * u 1 - θ 2 * u 1 - θ 4 * u 1) • EuclideanSpace.single 1 1 +
        (θ 1 * u 0 * u 2 - θ 3 * u 2 - θ 4 * u 2) • EuclideanSpace.single 2 1 +
        (θ 2 * u 1 + θ 3 * u 2) • EuclideanSpace.single 3 1 := by
  rfl

@[simp]
lemma sirVectorField_zero (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) :
    sirVectorField θ u 0 = -θ 0 * u 0 * u 1 - θ 1 * u 0 * u 2 := by
  simp [sirVectorField_def]

@[simp]
lemma sirVectorField_one (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) :
    sirVectorField θ u 1 = θ 0 * u 0 * u 1 - θ 2 * u 1 - θ 4 * u 1 := by
  simp [sirVectorField_def]

@[simp]
lemma sirVectorField_two (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) :
    sirVectorField θ u 2 = θ 1 * u 0 * u 2 - θ 3 * u 2 - θ 4 * u 2 := by
  simp [sirVectorField_def]

@[simp]
lemma sirVectorField_three (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) :
    sirVectorField θ u 3 = θ 2 * u 1 + θ 3 * u 2 := by
  simp [sirVectorField_def]

/-- Reported case incidence output `h(t, θ) = ρ (I₁ + I₂)`. -/
def sirOutput (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  θ 4 * (u 1 + u 2)

lemma sirOutput_def (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) :
    sirOutput θ u = θ 4 * (u 1 + u 2) := by
  rfl

@[simp]
lemma sirOutput_apply (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) :
    sirOutput θ u = θ 4 * (u 1 + u 2) := by
  rfl

/-- Continuous linear involution swapping the two infectious compartments
`(S, I₁, I₂, R) ↦ (S, I₂, I₁, R)`. -/
noncomputable def sirSwapState : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.single 2 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.single 3 1)

lemma sirSwapState_def :
    sirSwapState =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.single 0 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.single 1 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.single 2 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.single 3 1) := by
  rfl

@[simp]
lemma sirSwapState_zero (u : EuclideanSpace ℝ (Fin 4)) : sirSwapState u 0 = u 0 := by
  simp [sirSwapState_def]

@[simp]
lemma sirSwapState_one (u : EuclideanSpace ℝ (Fin 4)) : sirSwapState u 1 = u 2 := by
  simp [sirSwapState_def]

@[simp]
lemma sirSwapState_two (u : EuclideanSpace ℝ (Fin 4)) : sirSwapState u 2 = u 1 := by
  simp [sirSwapState_def]

@[simp]
lemma sirSwapState_three (u : EuclideanSpace ℝ (Fin 4)) : sirSwapState u 3 = u 3 := by
  simp [sirSwapState_def]

@[simp]
theorem sirSwapState_involutive (u : EuclideanSpace ℝ (Fin 4)) :
    sirSwapState (sirSwapState u) = u := by
  ext i
  fin_cases i <;> simp

/-- Continuous linear involution swapping the strain parameters
`(β₁, β₂, γ₁, γ₂, ρ) ↦ (β₂, β₁, γ₂, γ₁, ρ)`. -/
noncomputable def sirSwapParams : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).smulRight (EuclideanSpace.single 2 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight (EuclideanSpace.single 3 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight (EuclideanSpace.single 4 1)

lemma sirSwapParams_def :
    sirSwapParams =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).smulRight (EuclideanSpace.single 0 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).smulRight (EuclideanSpace.single 1 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).smulRight (EuclideanSpace.single 2 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight (EuclideanSpace.single 3 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight (EuclideanSpace.single 4 1) := by
  rfl

@[simp]
lemma sirSwapParams_zero (θ : EuclideanSpace ℝ (Fin 5)) : sirSwapParams θ 0 = θ 1 := by
  simp [sirSwapParams_def]

@[simp]
lemma sirSwapParams_one (θ : EuclideanSpace ℝ (Fin 5)) : sirSwapParams θ 1 = θ 0 := by
  simp [sirSwapParams_def]

@[simp]
lemma sirSwapParams_two (θ : EuclideanSpace ℝ (Fin 5)) : sirSwapParams θ 2 = θ 3 := by
  simp [sirSwapParams_def]

@[simp]
lemma sirSwapParams_three (θ : EuclideanSpace ℝ (Fin 5)) : sirSwapParams θ 3 = θ 2 := by
  simp [sirSwapParams_def]

@[simp]
lemma sirSwapParams_four (θ : EuclideanSpace ℝ (Fin 5)) : sirSwapParams θ 4 = θ 4 := by
  simp [sirSwapParams_def]

@[simp]
theorem sirSwapParams_involutive (θ : EuclideanSpace ℝ (Fin 5)) :
    sirSwapParams (sirSwapParams θ) = θ := by
  ext i
  fin_cases i <;> simp

/-- Equivariance of the two-strain SIR vector field under simultaneous strain swap of parameters
and infectious compartments. -/
theorem sir_vectorField_swap (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) :
    sirVectorField (sirSwapParams θ) (sirSwapState u) =
      sirSwapState (sirVectorField θ u) := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Invariance of the reported case output `h(t, θ) = ρ (I₁ + I₂)` under strain swap. -/
theorem sir_output_swap (θ : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 4)) :
    sirOutput (sirSwapParams θ) (sirSwapState u) = sirOutput θ u := by
  rw [sirOutput_def, sirOutput_def, sirSwapParams_four, sirSwapState_one, sirSwapState_two]
  ring

/-- ODE trajectory equivariance (`HasDerivAt` form): if `u` satisfies `u'(t) = F(θ, u(t))`, then
`sirSwapState ∘ u` satisfies `(sirSwapState ∘ u)'(t) = F(sirSwapParams θ, sirSwapState (u(t)))`
with identical reported incidence output. -/
theorem sir_ode_hasDerivAt_swap {θ : EuclideanSpace ℝ (Fin 5)}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hu : HasDerivAt u (sirVectorField θ (u t)) t) :
    HasDerivAt (sirSwapState ∘ u) (sirVectorField (sirSwapParams θ) (sirSwapState (u t))) t ∧
      sirOutput (sirSwapParams θ) (sirSwapState (u t)) = sirOutput θ (u t) := by
  refine ⟨?_, sir_output_swap θ (u t)⟩
  rw [sir_vectorField_swap]
  exact sirSwapState.hasFDerivAt.comp_hasDerivAt t hu

/-- ODE trajectory equivariance (`deriv` form). -/
theorem sir_ode_deriv_swap {θ : EuclideanSpace ℝ (Fin 5)}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hdiff : DifferentiableAt ℝ u t) (hu : deriv u t = sirVectorField θ (u t)) :
    deriv (sirSwapState ∘ u) t = sirVectorField (sirSwapParams θ) (sirSwapState (u t)) ∧
      sirOutput (sirSwapParams θ) (sirSwapState (u t)) = sirOutput θ (u t) := by
  have h := sir_ode_hasDerivAt_swap (hu ▸ hdiff.hasDerivAt)
  exact ⟨h.1.deriv, h.2⟩

/-- Exact identifiable parameter combination map
`ξ(θ) = (γ₁ + γ₂, γ₁ γ₂, (β₁ + β₂) / ρ, ρ (γ₁ - γ₂) / (β₁ - β₂))`. -/
noncomputable def sirIdentifiableMap (θ : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 4) :=
  (θ 2 + θ 3) • EuclideanSpace.single 0 1 +
    (θ 2 * θ 3) • EuclideanSpace.single 1 1 +
    ((θ 0 + θ 1) / θ 4) • EuclideanSpace.single 2 1 +
    (θ 4 * (θ 2 - θ 3) / (θ 0 - θ 1)) • EuclideanSpace.single 3 1

lemma sirIdentifiableMap_def (θ : EuclideanSpace ℝ (Fin 5)) :
    sirIdentifiableMap θ =
      (θ 2 + θ 3) • EuclideanSpace.single 0 1 +
        (θ 2 * θ 3) • EuclideanSpace.single 1 1 +
        ((θ 0 + θ 1) / θ 4) • EuclideanSpace.single 2 1 +
        (θ 4 * (θ 2 - θ 3) / (θ 0 - θ 1)) • EuclideanSpace.single 3 1 := by
  rfl

@[simp]
lemma sirIdentifiableMap_zero (θ : EuclideanSpace ℝ (Fin 5)) :
    sirIdentifiableMap θ 0 = θ 2 + θ 3 := by
  simp [sirIdentifiableMap_def]

@[simp]
lemma sirIdentifiableMap_one (θ : EuclideanSpace ℝ (Fin 5)) :
    sirIdentifiableMap θ 1 = θ 2 * θ 3 := by
  simp [sirIdentifiableMap_def]

@[simp]
lemma sirIdentifiableMap_two (θ : EuclideanSpace ℝ (Fin 5)) :
    sirIdentifiableMap θ 2 = (θ 0 + θ 1) / θ 4 := by
  simp [sirIdentifiableMap_def]

@[simp]
lemma sirIdentifiableMap_three (θ : EuclideanSpace ℝ (Fin 5)) :
    sirIdentifiableMap θ 3 = θ 4 * (θ 2 - θ 3) / (θ 0 - θ 1) := by
  simp [sirIdentifiableMap_def]

@[simp]
theorem sir_identifiableMap_swap (θ : EuclideanSpace ℝ (Fin 5)) :
    sirIdentifiableMap (sirSwapParams θ) = sirIdentifiableMap θ := by
  ext i
  fin_cases i
  · change sirIdentifiableMap (sirSwapParams θ) 0 = sirIdentifiableMap θ 0; simp; ring
  · change sirIdentifiableMap (sirSwapParams θ) 1 = sirIdentifiableMap θ 1; simp; ring
  · change sirIdentifiableMap (sirSwapParams θ) 2 = sirIdentifiableMap θ 2; simp; ring
  · change sirIdentifiableMap (sirSwapParams θ) 3 = sirIdentifiableMap θ 3
    simp only [sirIdentifiableMap_three, sirSwapParams_four, sirSwapParams_two,
      sirSwapParams_three, sirSwapParams_zero, sirSwapParams_one]
    have hnum : θ 4 * (θ 3 - θ 2) = -(θ 4 * (θ 2 - θ 3)) := by ring
    have hden : θ 1 - θ 0 = -(θ 0 - θ 1) := by ring
    rw [hnum, hden, neg_div_neg_eq]

/-- Smoothly regularized identifiable parameter combination map `\tilde{ξ}_δ`. -/
noncomputable def sirRegularizedMap (δ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 4) :=
  (θ 2 + θ 3) • EuclideanSpace.single 0 1 +
    (θ 2 * θ 3) • EuclideanSpace.single 1 1 +
    ((θ 0 + θ 1) * θ 4 / (θ 4 ^ 2 + δ ^ 2)) • EuclideanSpace.single 2 1 +
    (θ 4 * (θ 2 - θ 3) * (θ 0 - θ 1) / ((θ 0 - θ 1) ^ 2 + δ ^ 2)) •
      EuclideanSpace.single 3 1

lemma sirRegularizedMap_def (δ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    sirRegularizedMap δ θ =
      (θ 2 + θ 3) • EuclideanSpace.single 0 1 +
        (θ 2 * θ 3) • EuclideanSpace.single 1 1 +
        ((θ 0 + θ 1) * θ 4 / (θ 4 ^ 2 + δ ^ 2)) • EuclideanSpace.single 2 1 +
        (θ 4 * (θ 2 - θ 3) * (θ 0 - θ 1) / ((θ 0 - θ 1) ^ 2 + δ ^ 2)) •
          EuclideanSpace.single 3 1 := by
  rfl

@[simp]
lemma sirRegularizedMap_zero (δ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    sirRegularizedMap δ θ 0 = θ 2 + θ 3 := by
  simp [sirRegularizedMap_def]

@[simp]
lemma sirRegularizedMap_one (δ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    sirRegularizedMap δ θ 1 = θ 2 * θ 3 := by
  simp [sirRegularizedMap_def]

@[simp]
lemma sirRegularizedMap_two (δ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    sirRegularizedMap δ θ 2 = (θ 0 + θ 1) * θ 4 / (θ 4 ^ 2 + δ ^ 2) := by
  simp [sirRegularizedMap_def]

@[simp]
lemma sirRegularizedMap_three (δ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    sirRegularizedMap δ θ 3 =
      θ 4 * (θ 2 - θ 3) * (θ 0 - θ 1) / ((θ 0 - θ 1) ^ 2 + δ ^ 2) := by
  simp [sirRegularizedMap_def]

@[simp]
theorem sir_regularizedMap_swap (δ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    sirRegularizedMap δ (sirSwapParams θ) = sirRegularizedMap δ θ := by
  ext i
  fin_cases i <;> simp [sirRegularizedMap_def] <;> ring

/-- Away from the singular locus (`ρ ≠ 0` and `β₁ ≠ β₂`), `sirRegularizedMap 0` agrees with
`sirIdentifiableMap`. -/
theorem sir_regularizedMap_zero_eq {θ : EuclideanSpace ℝ (Fin 5)}
    (hρ : θ 4 ≠ 0) (hβ : θ 0 ≠ θ 1) :
    sirRegularizedMap 0 θ = sirIdentifiableMap θ := by
  have hβ_sub : θ 0 - θ 1 ≠ 0 := sub_ne_zero.mpr hβ
  ext i
  fin_cases i
  · change sirRegularizedMap 0 θ 0 = sirIdentifiableMap θ 0; simp
  · change sirRegularizedMap 0 θ 1 = sirIdentifiableMap θ 1; simp
  · change sirRegularizedMap 0 θ 2 = sirIdentifiableMap θ 2
    rw [sirRegularizedMap_two, sirIdentifiableMap_two]; field_simp [hρ]; ring
  · change sirRegularizedMap 0 θ 3 = sirIdentifiableMap θ 3
    rw [sirRegularizedMap_three, sirIdentifiableMap_three]; field_simp [hβ_sub]; ring

/-- For every `δ ≠ 0`, `sirRegularizedMap δ` is globally `C^∞` on `ℝ⁵`. -/
theorem sir_contDiff_regularizedMap {δ : ℝ} (hδ : δ ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (sirRegularizedMap δ) := by
  have hp : ∀ i : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun θ : EuclideanSpace ℝ (Fin 5) ↦ θ i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun θ : EuclideanSpace ℝ (Fin 5) ↦ θ 2 + θ 3) :=
    (hp 2).add (hp 3)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun θ : EuclideanSpace ℝ (Fin 5) ↦ θ 2 * θ 3) :=
    (hp 2).mul (hp 3)
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun θ : EuclideanSpace ℝ (Fin 5) ↦ (θ 0 + θ 1) * θ 4 / (θ 4 ^ 2 + δ ^ 2)) :=
    (((hp 0).add (hp 1)).mul (hp 4)).div (((hp 4).pow 2).add contDiff_const)
      fun θ ↦ by positivity
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun θ : EuclideanSpace ℝ (Fin 5) ↦
      θ 4 * (θ 2 - θ 3) * (θ 0 - θ 1) / ((θ 0 - θ 1) ^ 2 + δ ^ 2)) :=
    (((hp 4).mul ((hp 2).sub (hp 3))).mul ((hp 0).sub (hp 1))).div
      ((((hp 0).sub (hp 1)).pow 2).add contDiff_const) fun θ ↦ by positivity
  unfold sirRegularizedMap
  exact (((h0.smul contDiff_const).add (h1.smul contDiff_const)).add
    (h2.smul contDiff_const)).add (h3.smul contDiff_const)

/-- Regularized level-set constraint `θ ↦ \tilde{ξ}_δ(θ) - ϑ`. -/
noncomputable def sirLevelConstraint (δ : ℝ) (ϑ : EuclideanSpace ℝ (Fin 4))
    (θ : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 4) :=
  sirRegularizedMap δ θ - ϑ

lemma sirLevelConstraint_def (δ : ℝ) (ϑ : EuclideanSpace ℝ (Fin 4))
    (θ : EuclideanSpace ℝ (Fin 5)) :
    sirLevelConstraint δ ϑ θ = sirRegularizedMap δ θ - ϑ := by
  rfl

/-- Open half-space `{θ ∈ ℝ⁵ | γ₂ < γ₁}`. -/
def sirUpperHalfSpace : Set (EuclideanSpace ℝ (Fin 5)) :=
  {θ | θ 3 < θ 2}

/-- Open half-space `{θ ∈ ℝ⁵ | γ₁ < γ₂}`. -/
def sirLowerHalfSpace : Set (EuclideanSpace ℝ (Fin 5)) :=
  {θ | θ 2 < θ 3}

/-- When `γ₁ ≠ γ₂` (`θ₀ 2 ≠ θ₀ 3`), the regularized identifiable level-set manifold
`M_{ϑ̂} = {θ | \tilde{ξ}_δ(θ) = \tilde{ξ}_δ(θ₀)}` contains both `θ₀` and `sirSwapParams θ₀`,
avoids the diagonal hyperplane `{γ₁ = γ₂}`, is covered by the disjoint open half-spaces
`sirUpperHalfSpace` and `sirLowerHalfSpace` separating `θ₀` from `sirSwapParams θ₀`, and is
disconnected. -/
theorem sir_levelSet_halfSpace_separation (δ : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 5)}
    (hγ : θ₀ 2 ≠ θ₀ 3) :
    let M := implicitManifold (sirLevelConstraint δ (sirRegularizedMap δ θ₀))
    θ₀ ∈ M ∧
      sirSwapParams θ₀ ∈ M ∧
      IsOpen sirUpperHalfSpace ∧
      IsOpen sirLowerHalfSpace ∧
      Disjoint sirUpperHalfSpace sirLowerHalfSpace ∧
      M ⊆ sirUpperHalfSpace ∪ sirLowerHalfSpace ∧
      ((θ₀ ∈ sirUpperHalfSpace ∧ sirSwapParams θ₀ ∈ sirLowerHalfSpace) ∨
        (θ₀ ∈ sirLowerHalfSpace ∧ sirSwapParams θ₀ ∈ sirUpperHalfSpace)) ∧
      ¬ IsPreconnected M := by
  intro M
  have hθ₀M : θ₀ ∈ M := by
    simp [M, mem_implicitManifold_iff, sirLevelConstraint_def]
  have hswapM : sirSwapParams θ₀ ∈ M := by
    simp [M, mem_implicitManifold_iff, sirLevelConstraint_def]
  have hU_open : IsOpen sirUpperHalfSpace :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).continuous
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).continuous
  have hL_open : IsOpen sirLowerHalfSpace :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).continuous
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).continuous
  have hdisj : Disjoint sirUpperHalfSpace sirLowerHalfSpace := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    change θ 3 < θ 2 at h1
    change θ 2 < θ 3 at h2
    linarith
  have hcov : M ⊆ sirUpperHalfSpace ∪ sirLowerHalfSpace := by
    intro θ hθ
    rw [mem_implicitManifold_iff, sirLevelConstraint_def, sub_eq_zero] at hθ
    have hc0 : θ 2 + θ 3 = θ₀ 2 + θ₀ 3 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hθ
      simpa using this
    have hc1 : θ 2 * θ 3 = θ₀ 2 * θ₀ 3 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hθ
      simpa using this
    have hdiff_sq : (θ 2 - θ 3) ^ 2 = (θ₀ 2 - θ₀ 3) ^ 2 := by
      calc (θ 2 - θ 3) ^ 2
        _ = (θ 2 + θ 3) ^ 2 - 4 * (θ 2 * θ 3) := by ring
        _ = (θ₀ 2 + θ₀ 3) ^ 2 - 4 * (θ₀ 2 * θ₀ 3) := by rw [hc0, hc1]
        _ = (θ₀ 2 - θ₀ 3) ^ 2 := by ring
    have hne : θ 2 ≠ θ 3 := by
      intro heq
      rw [heq, sub_self, zero_pow two_ne_zero] at hdiff_sq
      exact hγ (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq.symm))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  have hsep : (θ₀ ∈ sirUpperHalfSpace ∧ sirSwapParams θ₀ ∈ sirLowerHalfSpace) ∨
      (θ₀ ∈ sirLowerHalfSpace ∧ sirSwapParams θ₀ ∈ sirUpperHalfSpace) := by
    rcases lt_or_gt_of_ne hγ with hlt | hgt
    · right
      exact ⟨hlt, by change (sirSwapParams θ₀) 3 < (sirSwapParams θ₀) 2; simpa using hlt⟩
    · left
      exact ⟨hgt, by change (sirSwapParams θ₀) 2 < (sirSwapParams θ₀) 3; simpa using hgt⟩
  have hnot_conn : ¬ IsPreconnected M := by
    intro hconn
    have hMU : (M ∩ sirUpperHalfSpace).Nonempty := by
      rcases hsep with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨θ₀, hθ₀M, h1⟩
      · exact ⟨sirSwapParams θ₀, hswapM, h2⟩
    have hML : (M ∩ sirLowerHalfSpace).Nonempty := by
      rcases hsep with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ⟨sirSwapParams θ₀, hswapM, h2⟩
      · exact ⟨θ₀, hθ₀M, h1⟩
    obtain ⟨θ, _, hU, hL⟩ := hconn sirUpperHalfSpace sirLowerHalfSpace hU_open hL_open hcov hMU hML
    exact Set.disjoint_left.mp hdisj hU hL
  exact ⟨hθ₀M, hswapM, hU_open, hL_open, hdisj, hcov, hsep, hnot_conn⟩

end TwoStrainSIR

section TetrahedralMoleculeC3

private lemma eucl3_norm_sq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma eucl3_inner {p q : EuclideanSpace ℝ (Fin 3)} :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp
  ring

private noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
    z • EuclideanSpace.single 2 1

@[simp]
private lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := by
  simp [vec3]

@[simp]
private lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := by
  simp [vec3]

@[simp]
private lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := by
  simp [vec3]

/-- Extraction of the first bond vector `q₂ = (q₀, q₁, q₂) ∈ ℝ³` from `q ∈ ℝ⁹`. -/
noncomputable def tetraBond2 : EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 9)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 9)).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 9)).smulRight (EuclideanSpace.single 2 1)

/-- Extraction of the second bond vector `q₃ = (q₃, q₄, q₅) ∈ ℝ³` from `q ∈ ℝ⁹`. -/
noncomputable def tetraBond3 : EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 9)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 9)).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 9)).smulRight (EuclideanSpace.single 2 1)

/-- Extraction of the third bond vector `q₄ = (q₆, q₇, q₈) ∈ ℝ³` from `q ∈ ℝ⁹`. -/
noncomputable def tetraBond4 : EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 9)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 9)).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (8 : Fin 9)).smulRight (EuclideanSpace.single 2 1)

lemma tetraBond2_def :
    tetraBond2 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 9)).smulRight (EuclideanSpace.single 0 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 9)).smulRight (EuclideanSpace.single 1 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 9)).smulRight (EuclideanSpace.single 2 1) := by
  rfl

lemma tetraBond3_def :
    tetraBond3 =
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 9)).smulRight (EuclideanSpace.single 0 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 9)).smulRight (EuclideanSpace.single 1 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 9)).smulRight (EuclideanSpace.single 2 1) := by
  rfl

lemma tetraBond4_def :
    tetraBond4 =
      (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 9)).smulRight (EuclideanSpace.single 0 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 9)).smulRight (EuclideanSpace.single 1 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (8 : Fin 9)).smulRight (EuclideanSpace.single 2 1) := by
  rfl

private noncomputable def tetraPack (v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 9) :=
  v₂ 0 • EuclideanSpace.single 0 1 + v₂ 1 • EuclideanSpace.single 1 1 +
    v₂ 2 • EuclideanSpace.single 2 1 + v₃ 0 • EuclideanSpace.single 3 1 +
    v₃ 1 • EuclideanSpace.single 4 1 + v₃ 2 • EuclideanSpace.single 5 1 +
    v₄ 0 • EuclideanSpace.single 6 1 + v₄ 1 • EuclideanSpace.single 7 1 +
    v₄ 2 • EuclideanSpace.single 8 1

@[simp]
private lemma tetraBond2_pack (v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 3)) :
    tetraBond2 (tetraPack v₂ v₃ v₄) = v₂ := by
  ext i; fin_cases i <;> simp [tetraBond2_def, tetraPack]

@[simp]
private lemma tetraBond3_pack (v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 3)) :
    tetraBond3 (tetraPack v₂ v₃ v₄) = v₃ := by
  ext i; fin_cases i <;> simp [tetraBond3_def, tetraPack]

@[simp]
private lemma tetraBond4_pack (v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 3)) :
    tetraBond4 (tetraPack v₂ v₃ v₄) = v₄ := by
  ext i; fin_cases i <;> simp [tetraBond4_def, tetraPack]

private lemma eucl9_norm_sq_eq_bonds (q : EuclideanSpace ℝ (Fin 9)) :
    ‖q‖ ^ 2 = ‖tetraBond2 q‖ ^ 2 + ‖tetraBond3 q‖ ^ 2 + ‖tetraBond4 q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, eucl3_norm_sq, eucl3_norm_sq, eucl3_norm_sq]
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, tetraBond2_def, tetraBond3_def,
    tetraBond4_def]
  ring

/-- Six-component tetrahedral bond-length and bond-angle constraint map `ξ : ℝ⁹ → ℝ⁶`. -/
noncomputable def tetraConstraint (q : EuclideanSpace ℝ (Fin 9)) : EuclideanSpace ℝ (Fin 6) :=
  (‖tetraBond2 q‖ ^ 2 - 1) • EuclideanSpace.single 0 1 +
    (‖tetraBond3 q‖ ^ 2 - 1) • EuclideanSpace.single 1 1 +
    (‖tetraBond4 q‖ ^ 2 - 1) • EuclideanSpace.single 2 1 +
    (⟪tetraBond2 q, tetraBond3 q⟫_ℝ + 1 / 3) • EuclideanSpace.single 3 1 +
    (⟪tetraBond2 q, tetraBond4 q⟫_ℝ + 1 / 3) • EuclideanSpace.single 4 1 +
    (⟪tetraBond3 q, tetraBond4 q⟫_ℝ + 1 / 3) • EuclideanSpace.single 5 1

lemma tetraConstraint_def (q : EuclideanSpace ℝ (Fin 9)) :
    tetraConstraint q =
      (‖tetraBond2 q‖ ^ 2 - 1) • EuclideanSpace.single 0 1 +
        (‖tetraBond3 q‖ ^ 2 - 1) • EuclideanSpace.single 1 1 +
        (‖tetraBond4 q‖ ^ 2 - 1) • EuclideanSpace.single 2 1 +
        (⟪tetraBond2 q, tetraBond3 q⟫_ℝ + 1 / 3) • EuclideanSpace.single 3 1 +
        (⟪tetraBond2 q, tetraBond4 q⟫_ℝ + 1 / 3) • EuclideanSpace.single 4 1 +
        (⟪tetraBond3 q, tetraBond4 q⟫_ℝ + 1 / 3) • EuclideanSpace.single 5 1 := by
  rfl

@[simp]
lemma tetraConstraint_zero (q : EuclideanSpace ℝ (Fin 9)) :
    tetraConstraint q 0 = ‖tetraBond2 q‖ ^ 2 - 1 := by
  simp [tetraConstraint_def]

@[simp]
lemma tetraConstraint_one (q : EuclideanSpace ℝ (Fin 9)) :
    tetraConstraint q 1 = ‖tetraBond3 q‖ ^ 2 - 1 := by
  simp [tetraConstraint_def]

@[simp]
lemma tetraConstraint_two (q : EuclideanSpace ℝ (Fin 9)) :
    tetraConstraint q 2 = ‖tetraBond4 q‖ ^ 2 - 1 := by
  simp [tetraConstraint_def]

@[simp]
lemma tetraConstraint_three (q : EuclideanSpace ℝ (Fin 9)) :
    tetraConstraint q 3 = ⟪tetraBond2 q, tetraBond3 q⟫_ℝ + 1 / 3 := by
  simp [tetraConstraint_def]

@[simp]
lemma tetraConstraint_four (q : EuclideanSpace ℝ (Fin 9)) :
    tetraConstraint q 4 = ⟪tetraBond2 q, tetraBond4 q⟫_ℝ + 1 / 3 := by
  simp [tetraConstraint_def]

@[simp]
lemma tetraConstraint_five (q : EuclideanSpace ℝ (Fin 9)) :
    tetraConstraint q 5 = ⟪tetraBond3 q, tetraBond4 q⟫_ℝ + 1 / 3 := by
  simp [tetraConstraint_def]

/-- Characterization of `implicitManifold tetraConstraint` by unit bond lengths and `-1/3`
pairwise inner products. -/
theorem mem_implicitManifold_tetraConstraint_iff {q : EuclideanSpace ℝ (Fin 9)} :
    q ∈ implicitManifold tetraConstraint ↔
      ‖tetraBond2 q‖ ^ 2 = 1 ∧ ‖tetraBond3 q‖ ^ 2 = 1 ∧ ‖tetraBond4 q‖ ^ 2 = 1 ∧
      ⟪tetraBond2 q, tetraBond3 q⟫_ℝ = -1 / 3 ∧
      ⟪tetraBond2 q, tetraBond4 q⟫_ℝ = -1 / 3 ∧
      ⟪tetraBond3 q, tetraBond4 q⟫_ℝ = -1 / 3 := by
  rw [mem_implicitManifold_iff]
  constructor
  · intro h
    have h0 : tetraConstraint q 0 = 0 := by rw [h]; simp
    have h1 : tetraConstraint q 1 = 0 := by rw [h]; simp
    have h2 : tetraConstraint q 2 = 0 := by rw [h]; simp
    have h3 : tetraConstraint q 3 = 0 := by rw [h]; simp
    have h4 : tetraConstraint q 4 = 0 := by rw [h]; simp
    have h5 : tetraConstraint q 5 = 0 := by rw [h]; simp
    rw [tetraConstraint_zero] at h0; rw [tetraConstraint_one] at h1
    rw [tetraConstraint_two] at h2; rw [tetraConstraint_three] at h3
    rw [tetraConstraint_four] at h4; rw [tetraConstraint_five] at h5
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    ext i
    fin_cases i
    · change tetraConstraint q 0 = 0; rw [tetraConstraint_zero, h0]; norm_num
    · change tetraConstraint q 1 = 0; rw [tetraConstraint_one, h1]; norm_num
    · change tetraConstraint q 2 = 0; rw [tetraConstraint_two, h2]; norm_num
    · change tetraConstraint q 3 = 0; rw [tetraConstraint_three, h3]; norm_num
    · change tetraConstraint q 4 = 0; rw [tetraConstraint_four, h4]; norm_num
    · change tetraConstraint q 5 = 0; rw [tetraConstraint_five, h5]; norm_num

@[simp]
theorem tetraConstraint_neg (q : EuclideanSpace ℝ (Fin 9)) :
    tetraConstraint (-q) = tetraConstraint q := by
  simp [tetraConstraint_def]

/-- The `3 × 3` bond matrix `[q₂ q₃ q₄]` associated with `q ∈ ℝ⁹`. -/
noncomputable def tetraBondMatrix (q : EuclideanSpace ℝ (Fin 9)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (![tetraBond2 q, tetraBond3 q, tetraBond4 q] j) i

lemma tetraBondMatrix_def (q : EuclideanSpace ℝ (Fin 9)) :
    tetraBondMatrix q = Matrix.of fun i j ↦ (![tetraBond2 q, tetraBond3 q, tetraBond4 q] j) i := by
  rfl

@[simp]
lemma tetraBondMatrix_apply (q : EuclideanSpace ℝ (Fin 9)) (i j : Fin 3) :
    tetraBondMatrix q i j = (![tetraBond2 q, tetraBond3 q, tetraBond4 q] j) i := by
  rfl

/-- Signed tetrahedral determinant `V(q) = det [q₂ q₃ q₄]`. -/
noncomputable def tetraSignedDet (q : EuclideanSpace ℝ (Fin 9)) : ℝ :=
  (tetraBondMatrix q).det

lemma tetraSignedDet_def (q : EuclideanSpace ℝ (Fin 9)) :
    tetraSignedDet q = (tetraBondMatrix q).det := by
  rfl

@[simp]
theorem tetraSignedDet_neg (q : EuclideanSpace ℝ (Fin 9)) :
    tetraSignedDet (-q) = -tetraSignedDet q := by
  have hneg : tetraBondMatrix (-q) = -tetraBondMatrix q := by
    ext i j; fin_cases j <;> simp [tetraBondMatrix_apply]
  rw [tetraSignedDet_def, hneg, Matrix.det_neg, Fintype.card_fin]
  norm_num [tetraSignedDet_def]

private lemma continuous_tetraSignedDet : Continuous tetraSignedDet := by
  have hentry : ∀ i j : Fin 3, Continuous (fun q ↦ tetraBondMatrix q i j) := fun i j ↦ by
    fin_cases j
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp tetraBond2).continuous
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp tetraBond3).continuous
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp tetraBond4).continuous
  exact (continuous_matrix fun i j ↦ hentry i j).matrix_det

/-- On `implicitManifold tetraConstraint`, the signed determinant satisfies
`|tetraSignedDet q| = 4 * √3 / 9`. -/
theorem tetra_abs_det_eq {q : EuclideanSpace ℝ (Fin 9)}
    (hq : q ∈ implicitManifold tetraConstraint) :
    |tetraSignedDet q| = 4 * √3 / 9 := by
  obtain ⟨h2, h3, h4, h23, h24, h34⟩ := mem_implicitManifold_tetraConstraint_iff.mp hq
  have hinner_eq : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ∑ k : Fin 3, u k * v k = ⟪u, v⟫_ℝ := fun u v ↦ by
    rw [eucl3_inner, Fin.sum_univ_three]
  have h22 : ⟪tetraBond2 q, tetraBond2 q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h2]
  have h33 : ⟪tetraBond3 q, tetraBond3 q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h3]
  have h44 : ⟪tetraBond4 q, tetraBond4 q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h4]
  have h32 : ⟪tetraBond3 q, tetraBond2 q⟫_ℝ = -1 / 3 := by rw [real_inner_comm, h23]
  have h42 : ⟪tetraBond4 q, tetraBond2 q⟫_ℝ = -1 / 3 := by rw [real_inner_comm, h24]
  have h43 : ⟪tetraBond4 q, tetraBond3 q⟫_ℝ = -1 / 3 := by rw [real_inner_comm, h34]
  have hgram : (tetraBondMatrix q)ᵀ * tetraBondMatrix q =
      Matrix.of ![![(1 : ℝ), -1 / 3, -1 / 3],
        ![-1 / 3, 1, -1 / 3], ![-1 / 3, -1 / 3, 1]] := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, tetraBondMatrix_apply, Matrix.of_apply]
    rw [hinner_eq]
    fin_cases i <;> fin_cases j <;> dsimp
    · exact h22
    · exact h23
    · exact h24
    · exact h32
    · exact h33
    · exact h34
    · exact h42
    · exact h43
    · exact h44
  have hsq : tetraSignedDet q ^ 2 = 16 / 27 := by
    have hdet : ((tetraBondMatrix q)ᵀ * tetraBondMatrix q).det = tetraSignedDet q ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq, tetraSignedDet_def]
    rw [← hdet, hgram, Matrix.det_fin_three]
    norm_num
  have hrhs_sq : (4 * √3 / 9) ^ 2 = (16 / 27 : ℝ) := by
    calc (4 * √3 / 9) ^ 2
      _ = 16 * (√3 ^ 2) / 81 := by ring
      _ = 16 / 27 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [← Real.sqrt_sq_eq_abs, hsq, ← hrhs_sq, Real.sqrt_sq (by positivity)]

/-- Positive-enantiomer component `M_+ = {q ∈ M | V(q) = 4√3 / 9}`. -/
def tetraPlus : Set (EuclideanSpace ℝ (Fin 9)) :=
  {q ∈ implicitManifold tetraConstraint | tetraSignedDet q = 4 * √3 / 9}

/-- Negative-enantiomer component `M_- = {q ∈ M | V(q) = -4√3 / 9}`. -/
def tetraMinus : Set (EuclideanSpace ℝ (Fin 9)) :=
  {q ∈ implicitManifold tetraConstraint | tetraSignedDet q = -(4 * √3 / 9)}

lemma tetraPlus_def :
    tetraPlus = {q ∈ implicitManifold tetraConstraint | tetraSignedDet q = 4 * √3 / 9} := by
  rfl

lemma tetraMinus_def :
    tetraMinus = {q ∈ implicitManifold tetraConstraint | tetraSignedDet q = -(4 * √3 / 9)} := by
  rfl

/-- Decomposition of the tetrahedral manifold into `tetraPlus ∪ tetraMinus`. -/
theorem tetra_implicitManifold_eq_union :
    implicitManifold tetraConstraint = tetraPlus ∪ tetraMinus := by
  ext q
  rw [tetraPlus_def, tetraMinus_def, mem_union]
  constructor
  · intro hq
    rcases abs_cases (tetraSignedDet q) with ⟨hab, _⟩ | ⟨hab, _⟩
    · left; exact ⟨hq, hab.symm.trans (tetra_abs_det_eq hq)⟩
    · right; refine ⟨hq, ?_⟩; have := hab.symm.trans (tetra_abs_det_eq hq); linarith
  · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq

/-- The two enantiomeric components `tetraPlus` and `tetraMinus` are disjoint. -/
theorem tetra_disjoint_plus_minus : Disjoint tetraPlus tetraMinus := by
  rw [Set.disjoint_left]
  rintro q ⟨_, h1⟩ ⟨_, h2⟩
  have hpos : 0 < 4 * √3 / 9 := by positivity
  linarith

private noncomputable def tetraRefConfig : EuclideanSpace ℝ (Fin 9) :=
  tetraPack (vec3 1 0 0) (vec3 (-1 / 3) (2 * √2 / 3) 0) (vec3 (-1 / 3) (-√2 / 3) (√6 / 3))

private lemma tetraRefConfig_mem_plus : tetraRefConfig ∈ tetraPlus := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hm2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hM : tetraRefConfig ∈ implicitManifold tetraConstraint := by
    rw [mem_implicitManifold_tetraConstraint_iff]
    simp only [tetraRefConfig, tetraBond2_pack, tetraBond3_pack, tetraBond4_pack,
      eucl3_norm_sq, eucl3_inner, vec3_zero, vec3_one, vec3_two]
    refine ⟨by norm_num, by nlinarith [hs2], by nlinarith [hs2, hs6],
      by norm_num, by norm_num, by nlinarith [hm2]⟩
  refine ⟨hM, ?_⟩
  rw [tetraSignedDet_def, Matrix.det_fin_three]
  simp only [tetraBondMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    tetraRefConfig, tetraBond2_pack, tetraBond3_pack, tetraBond4_pack,
    vec3_zero, vec3_one, vec3_two]
  have hmul : √2 * √6 = 2 * √3 := by
    have h12 : √2 * √6 = √(2 * 6) := (Real.sqrt_mul (by norm_num) 6).symm
    have h43 : √(2 * 6 : ℝ) = √((2 : ℝ) ^ 2 * 3) := by norm_num
    rw [h12, h43, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  nlinarith [hmul]

/-- The positive-enantiomer component `tetraPlus` is nonempty. -/
theorem tetra_plus_nonempty : tetraPlus.Nonempty :=
  ⟨tetraRefConfig, tetraRefConfig_mem_plus⟩

/-- Mirror reflection `q ↦ -q` sends `tetraPlus` into `tetraMinus` and vice versa. -/
theorem tetra_mirror_mem_minus_iff {q : EuclideanSpace ℝ (Fin 9)} :
    -q ∈ tetraMinus ↔ q ∈ tetraPlus := by
  rw [tetraMinus_def, tetraPlus_def]
  change (-q ∈ implicitManifold tetraConstraint ∧ tetraSignedDet (-q) = -(4 * √3 / 9)) ↔
    q ∈ implicitManifold tetraConstraint ∧ tetraSignedDet q = 4 * √3 / 9
  rw [mem_implicitManifold_iff, mem_implicitManifold_iff, tetraConstraint_neg, tetraSignedDet_neg]
  exact ⟨fun ⟨hM, hd⟩ ↦ ⟨hM, by linarith⟩, fun ⟨hM, hd⟩ ↦ ⟨hM, by linarith⟩⟩

/-- Mirror reflection `q ↦ -q` maps `tetraPlus` bijectively onto `tetraMinus`. -/
theorem tetra_mirror_image_plus :
    (Neg.neg : EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin 9)) '' tetraPlus = tetraMinus := by
  ext q
  simp only [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact tetra_mirror_mem_minus_iff.mpr hp
  · intro hq; refine ⟨-q, ?_, neg_neg q⟩; rw [← tetra_mirror_mem_minus_iff, neg_neg]; exact hq

/-- The negative-enantiomer component `tetraMinus` is nonempty. -/
theorem tetra_minus_nonempty : tetraMinus.Nonempty := by
  rw [← tetra_mirror_image_plus]; exact tetra_plus_nonempty.image _

/-- The tetrahedral implicit manifold is nonempty. -/
theorem tetra_nonempty_implicitManifold :
    (implicitManifold tetraConstraint).Nonempty := by
  rw [tetra_implicitManifold_eq_union]; exact tetra_plus_nonempty.inl

private lemma contDiff_tetraConstraint : ContDiff ℝ (⊤ : ℕ∞) tetraConstraint := by
  have hb2 : ContDiff ℝ (⊤ : ℕ∞) tetraBond2 := tetraBond2.contDiff
  have hb3 : ContDiff ℝ (⊤ : ℕ∞) tetraBond3 := tetraBond3.contDiff
  have hb4 : ContDiff ℝ (⊤ : ℕ∞) tetraBond4 := tetraBond4.contDiff
  have hb22 : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 9) ↦ ‖tetraBond2 q‖ ^ 2 - 1) := by
    have heq : (fun q ↦ ‖tetraBond2 q‖ ^ 2 - 1) = fun q ↦ ⟪tetraBond2 q, tetraBond2 q⟫_ℝ - 1 :=
      funext fun q ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact (hb2.inner ℝ hb2).sub contDiff_const
  have hb33 : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 9) ↦ ‖tetraBond3 q‖ ^ 2 - 1) := by
    have heq : (fun q ↦ ‖tetraBond3 q‖ ^ 2 - 1) = fun q ↦ ⟪tetraBond3 q, tetraBond3 q⟫_ℝ - 1 :=
      funext fun q ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact (hb3.inner ℝ hb3).sub contDiff_const
  have hb44 : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 9) ↦ ‖tetraBond4 q‖ ^ 2 - 1) := by
    have heq : (fun q ↦ ‖tetraBond4 q‖ ^ 2 - 1) = fun q ↦ ⟪tetraBond4 q, tetraBond4 q⟫_ℝ - 1 :=
      funext fun q ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact (hb4.inner ℝ hb4).sub contDiff_const
  have hb23 : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin 9) ↦ ⟪tetraBond2 q, tetraBond3 q⟫_ℝ + 1 / 3) :=
    (hb2.inner ℝ hb3).add contDiff_const
  have hb24 : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin 9) ↦ ⟪tetraBond2 q, tetraBond4 q⟫_ℝ + 1 / 3) :=
    (hb2.inner ℝ hb4).add contDiff_const
  have hb34 : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin 9) ↦ ⟪tetraBond3 q, tetraBond4 q⟫_ℝ + 1 / 3) :=
    (hb3.inner ℝ hb4).add contDiff_const
  unfold tetraConstraint
  exact (((((hb22.smul contDiff_const).add (hb33.smul contDiff_const)).add
    (hb44.smul contDiff_const)).add (hb23.smul contDiff_const)).add
    (hb24.smul contDiff_const)).add (hb34.smul contDiff_const)

/-- The tetrahedral implicit manifold is compact (contained in the sphere of radius `√3`). -/
theorem tetra_isCompact_implicitManifold : IsCompact (implicitManifold tetraConstraint) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 9)) √3).of_isClosed_subset
    (isClosed_implicitManifold contDiff_tetraConstraint.continuous) fun q hq ↦ ?_
  obtain ⟨h2, h3, h4, _, _, _⟩ := mem_implicitManifold_tetraConstraint_iff.mp hq
  rw [mem_closedBall, dist_zero_right]
  have hsq : ‖q‖ ^ 2 = 3 := by rw [eucl9_norm_sq_eq_bonds, h2, h3, h4]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg q), hsq]

/-- `tetraPlus` is closed in `ℝ⁹`. -/
theorem tetra_isClosed_plus : IsClosed tetraPlus :=
  (isClosed_implicitManifold contDiff_tetraConstraint.continuous).inter
    (isClosed_singleton.preimage continuous_tetraSignedDet)

/-- `tetraMinus` is closed in `ℝ⁹`. -/
theorem tetra_isClosed_minus : IsClosed tetraMinus :=
  (isClosed_implicitManifold contDiff_tetraConstraint.continuous).inter
    (isClosed_singleton.preimage continuous_tetraSignedDet)

/-- `tetraPlus` is compact. -/
theorem tetra_isCompact_plus : IsCompact tetraPlus :=
  tetra_isCompact_implicitManifold.of_isClosed_subset tetra_isClosed_plus fun _ h ↦ h.1

/-- `tetraMinus` is compact. -/
theorem tetra_isCompact_minus : IsCompact tetraMinus :=
  tetra_isCompact_implicitManifold.of_isClosed_subset tetra_isClosed_minus fun _ h ↦ h.1

/-- The tetrahedral implicit manifold is not preconnected. -/
theorem tetra_not_isPreconnected_implicitManifold :
    ¬ IsPreconnected (implicitManifold tetraConstraint) := by
  intro hconn
  let U : Set (EuclideanSpace ℝ (Fin 9)) := {q | 0 < tetraSignedDet q}
  let V : Set (EuclideanSpace ℝ (Fin 9)) := {q | tetraSignedDet q < 0}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_tetraSignedDet
  have hV : IsOpen V := isOpen_lt continuous_tetraSignedDet continuous_const
  have hpos : 0 < 4 * √3 / 9 := by positivity
  have hcov : implicitManifold tetraConstraint ⊆ U ∪ V := by
    intro q hq
    rw [tetra_implicitManifold_eq_union] at hq
    rcases hq with ⟨_, hd⟩ | ⟨_, hd⟩
    · left; change 0 < tetraSignedDet q; linarith
    · right; change tetraSignedDet q < 0; linarith
  obtain ⟨qPlus, hqPlus⟩ := tetra_plus_nonempty
  obtain ⟨qMinus, hqMinus⟩ := tetra_minus_nonempty
  have hMU : (implicitManifold tetraConstraint ∩ U).Nonempty :=
    ⟨qPlus, hqPlus.1, by change 0 < tetraSignedDet qPlus; linarith [hqPlus.2]⟩
  have hMV : (implicitManifold tetraConstraint ∩ V).Nonempty :=
    ⟨qMinus, hqMinus.1, by change tetraSignedDet qMinus < 0; linarith [hqMinus.2]⟩
  obtain ⟨q, _, hqU, hqV⟩ := hconn U V hU hV hcov hMU hMV
  change 0 < tetraSignedDet q at hqU
  change tetraSignedDet q < 0 at hqV
  linarith

private lemma fderiv_tetraConstraint_pack (q : EuclideanSpace ℝ (Fin 9))
    (δ₂ δ₃ δ₄ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ tetraConstraint q (tetraPack δ₂ δ₃ δ₄) =
      (2 * ⟪tetraBond2 q, δ₂⟫_ℝ) • EuclideanSpace.single 0 1 +
        (2 * ⟪tetraBond3 q, δ₃⟫_ℝ) • EuclideanSpace.single 1 1 +
        (2 * ⟪tetraBond4 q, δ₄⟫_ℝ) • EuclideanSpace.single 2 1 +
        (⟪tetraBond2 q, δ₃⟫_ℝ + ⟪tetraBond3 q, δ₂⟫_ℝ) • EuclideanSpace.single 3 1 +
        (⟪tetraBond2 q, δ₄⟫_ℝ + ⟪tetraBond4 q, δ₂⟫_ℝ) • EuclideanSpace.single 4 1 +
        (⟪tetraBond3 q, δ₄⟫_ℝ + ⟪tetraBond4 q, δ₃⟫_ℝ) • EuclideanSpace.single 5 1 := by
  have hf_eq : tetraConstraint = fun x : EuclideanSpace ℝ (Fin 9) ↦
      (⟪tetraBond2 x, tetraBond2 x⟫_ℝ - 1) • EuclideanSpace.single 0 1 +
        (⟪tetraBond3 x, tetraBond3 x⟫_ℝ - 1) • EuclideanSpace.single 1 1 +
        (⟪tetraBond4 x, tetraBond4 x⟫_ℝ - 1) • EuclideanSpace.single 2 1 +
        (⟪tetraBond2 x, tetraBond3 x⟫_ℝ + 1 / 3) • EuclideanSpace.single 3 1 +
        (⟪tetraBond2 x, tetraBond4 x⟫_ℝ + 1 / 3) • EuclideanSpace.single 4 1 +
        (⟪tetraBond3 x, tetraBond4 x⟫_ℝ + 1 / 3) • EuclideanSpace.single 5 1 := by
    ext x i
    rw [tetraConstraint_def]
    simp only [real_inner_self_eq_norm_sq]
  have hb2 : HasFDerivAt tetraBond2 tetraBond2 q := tetraBond2.hasFDerivAt
  have hb3 : HasFDerivAt tetraBond3 tetraBond3 q := tetraBond3.hasFDerivAt
  have hb4 : HasFDerivAt tetraBond4 tetraBond4 q := tetraBond4.hasFDerivAt
  have hd0 := ((hb2.inner ℝ hb2).sub_const 1).smul_const (EuclideanSpace.single (0 : Fin 6) (1 : ℝ))
  have hd1 := ((hb3.inner ℝ hb3).sub_const 1).smul_const (EuclideanSpace.single (1 : Fin 6) (1 : ℝ))
  have hd2 := ((hb4.inner ℝ hb4).sub_const 1).smul_const (EuclideanSpace.single (2 : Fin 6) (1 : ℝ))
  have hd3 := ((hb2.inner ℝ hb3).add_const (1 / 3 : ℝ)).smul_const
    (EuclideanSpace.single (3 : Fin 6) (1 : ℝ))
  have hd4 := ((hb2.inner ℝ hb4).add_const (1 / 3 : ℝ)).smul_const
    (EuclideanSpace.single (4 : Fin 6) (1 : ℝ))
  have hd5 := ((hb3.inner ℝ hb4).add_const (1 / 3 : ℝ)).smul_const
    (EuclideanSpace.single (5 : Fin 6) (1 : ℝ))
  have hsum := ((((hd0.add hd1).add hd2).add hd3).add hd4).add hd5
  have htc : HasFDerivAt tetraConstraint _ q :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      rw [hf_eq]
      rfl)
  rw [htc.fderiv]
  ext i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsym2 : ⟪δ₂, tetraBond2 q⟫_ℝ = ⟪tetraBond2 q, δ₂⟫_ℝ := real_inner_comm _ _
  have hsym3 : ⟪δ₃, tetraBond3 q⟫_ℝ = ⟪tetraBond3 q, δ₃⟫_ℝ := real_inner_comm _ _
  have hsym4 : ⟪δ₄, tetraBond4 q⟫_ℝ = ⟪tetraBond4 q, δ₄⟫_ℝ := real_inner_comm _ _
  have hsym23 : ⟪δ₂, tetraBond3 q⟫_ℝ = ⟪tetraBond3 q, δ₂⟫_ℝ := real_inner_comm _ _
  have hsym24 : ⟪δ₂, tetraBond4 q⟫_ℝ = ⟪tetraBond4 q, δ₂⟫_ℝ := real_inner_comm _ _
  have hsym34 : ⟪δ₃, tetraBond4 q⟫_ℝ = ⟪tetraBond4 q, δ₃⟫_ℝ := real_inner_comm _ _
  fin_cases i <;> simp [hsym2, hsym3, hsym4, hsym23, hsym24, hsym34] <;> ring

private lemma exists_bond_dual_vec {q : EuclideanSpace ℝ (Fin 9)}
    (hq : q ∈ implicitManifold tetraConstraint) (a b c : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 3),
      ⟪tetraBond2 q, v⟫_ℝ = a ∧ ⟪tetraBond3 q, v⟫_ℝ = b ∧ ⟪tetraBond4 q, v⟫_ℝ = c := by
  have hdet_abs := tetra_abs_det_eq hq
  have hdet_ne : (tetraBondMatrix q)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, ← tetraSignedDet_def]
    intro h0
    rw [h0, abs_zero] at hdet_abs
    have : (0 : ℝ) < 4 * √3 / 9 := by positivity
    linarith
  have hunit : IsUnit (tetraBondMatrix q)ᵀ.det := isUnit_iff_ne_zero.mpr hdet_ne
  let w : Fin 3 → ℝ := ((tetraBondMatrix q)ᵀ)⁻¹ *ᵥ ![a, b, c]
  let v : EuclideanSpace ℝ (Fin 3) := vec3 (w 0) (w 1) (w 2)
  have hv_fun : (fun i : Fin 3 ↦ v i) = w := by
    ext i; fin_cases i <;> simp [v]
  have hmul : (tetraBondMatrix q)ᵀ *ᵥ (fun i : Fin 3 ↦ v i) = ![a, b, c] := by
    rw [hv_fun, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have row_eq : ∀ j : Fin 3,
      ((tetraBondMatrix q)ᵀ *ᵥ (fun i : Fin 3 ↦ v i)) j =
        ⟪![tetraBond2 q, tetraBond3 q, tetraBond4 q] j, v⟫_ℝ := fun j ↦ by
    rw [Matrix.mulVec, dotProduct, eucl3_inner, Fin.sum_univ_three]
    simp [tetraBondMatrix_apply]
  refine ⟨v, ?_, ?_, ?_⟩
  · have h0 := congrFun hmul 0; rw [row_eq 0] at h0; simpa using h0
  · have h1 := congrFun hmul 1; rw [row_eq 1] at h1; simpa using h1
  · have h2 := congrFun hmul 2; rw [row_eq 2] at h2; simpa using h2

private lemma surjective_fderiv_tetraConstraint {q : EuclideanSpace ℝ (Fin 9)}
    (hq : q ∈ implicitManifold tetraConstraint) :
    Function.Surjective (fderiv ℝ tetraConstraint q) := by
  intro w
  obtain ⟨δ₂, h22, h32, h42⟩ := exists_bond_dual_vec hq (w 0 / 2) (w 3) (w 4)
  obtain ⟨δ₃, h23, h33, h43⟩ := exists_bond_dual_vec hq 0 (w 1 / 2) (w 5)
  obtain ⟨δ₄, h24, h34, h44⟩ := exists_bond_dual_vec hq 0 0 (w 2 / 2)
  refine ⟨tetraPack δ₂ δ₃ δ₄, ?_⟩
  rw [fderiv_tetraConstraint_pack, h22, h32, h42, h23, h33, h43, h24, h34, h44]
  ext i
  fin_cases i <;> simp <;> ring

/-- Smoothness, uniform Gram lower bound, and manifold Hessian bound for `tetraConstraint`. -/
theorem tetra_constraintAssumptions : ConstraintAssumptions tetraConstraint := by
  have hsmooth := contDiff_tetraConstraint
  let S : Set (EuclideanSpace ℝ (Fin 9) × EuclideanSpace ℝ (Fin 6)) :=
    implicitManifold tetraConstraint ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1
  have hS_comp : IsCompact S :=
    tetra_isCompact_implicitManifold.prod (isCompact_sphere 0 1)
  have hS_ne : S.Nonempty :=
    tetra_nonempty_implicitManifold.prod ⟨EuclideanSpace.single 0 1, by simp⟩
  have hng_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 9) × EuclideanSpace ℝ (Fin 6) ↦
      ‖normalGrad tetraConstraint p.1 p.2‖ ^ 2) := by
    let adjL : (EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 6)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 9)) :=
      { toFun := fun A ↦ A.adjoint
        map_add' := fun A B ↦ map_add ContinuousLinearMap.adjoint A B
        map_smul' := fun r A ↦ (map_smulₛₗ ContinuousLinearMap.adjoint r A).trans (by simp)
        cont := ContinuousLinearMap.adjoint.continuous }
    have hng_op : Continuous (normalGrad tetraConstraint) := by
      have heq : normalGrad tetraConstraint = fun q ↦ adjL (fderiv ℝ tetraConstraint q) :=
        funext fun q ↦ normalGrad_def tetraConstraint q
      rw [heq]
      exact adjL.continuous.comp (hsmooth.continuous_fderiv (by simp))
    exact ((hng_op.comp continuous_fst).clm_apply continuous_snd).norm.pow 2
  obtain ⟨p₀, hp₀S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hng_cont.continuousOn
  let q₀ := p₀.1
  let v₀ := p₀.2
  have hq₀M : q₀ ∈ implicitManifold tetraConstraint := hp₀S.1
  have hv₀S : v₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := hp₀S.2
  have hmin' : ∀ q ∈ implicitManifold tetraConstraint,
      ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1,
      ‖normalGrad tetraConstraint q₀ v₀‖ ^ 2 ≤ ‖normalGrad tetraConstraint q u‖ ^ 2 :=
    fun q hq u hu ↦ isMinOn_iff.mp hmin (q, u) ⟨hq, hu⟩
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hv₀S
  have hng₀_ne : normalGrad tetraConstraint q₀ v₀ ≠ 0 := by
    intro h0
    obtain ⟨δq, hδq⟩ := surjective_fderiv_tetraConstraint hq₀M v₀
    have hinner : ⟪v₀, v₀⟫_ℝ = 0 := calc
      ⟪v₀, v₀⟫_ℝ = ⟪v₀, fderiv ℝ tetraConstraint q₀ δq⟫_ℝ := by rw [hδq]
      _ = ⟪normalGrad tetraConstraint q₀ v₀, δq⟫_ℝ :=
          (inner_normalGrad_left tetraConstraint q₀ v₀ δq).symm
      _ = 0 := by rw [h0, inner_zero_left]
    rw [real_inner_self_eq_norm_sq, hv₀_norm] at hinner
    norm_num at hinner
  let c : ℝ := ‖normalGrad tetraConstraint q₀ v₀‖ ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr hng₀_ne)
  have hgram_lb : ∀ q ∈ implicitManifold tetraConstraint, ∀ v : EuclideanSpace ℝ (Fin 6),
      c * ‖v‖ ^ 2 ≤ ‖normalGrad tetraConstraint q v‖ ^ 2 := by
    intro q hq v
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℝ (Fin 6) := ‖v‖⁻¹ • v
      have huS : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
          inv_mul_cancel₀ hvn.ne']
      have hle : c ≤ ‖normalGrad tetraConstraint q u‖ ^ 2 := hmin' q hq u huS
      have hscale : ‖normalGrad tetraConstraint q u‖ ^ 2 =
          (‖v‖ ^ 2)⁻¹ * ‖normalGrad tetraConstraint q v‖ ^ 2 := by
        simp only [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), mul_pow,
          inv_pow]
      rw [hscale] at hle
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
      rwa [inv_mul_eq_div, div_mul_comm, div_self (pow_ne_zero 2 hvn.ne'), one_mul] at this
  have hhess : ∃ C : ℝ, 0 < C ∧ ∀ q ∈ implicitManifold tetraConstraint, ∀ i : Fin 6,
      ‖fderiv ℝ (gradient (coordConstraint tetraConstraint i)) q‖ ≤ C := by
    have hξ2 : ContDiff ℝ 2 tetraConstraint := hsmooth.of_le (by simp)
    have hcont : ∀ i : Fin 6, Continuous fun x : EuclideanSpace ℝ (Fin 9) ↦
        ‖fderiv ℝ (gradient (coordConstraint tetraConstraint i)) x‖ := fun i ↦ by
      have hc_eq : coordConstraint tetraConstraint i =
          (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ tetraConstraint :=
        funext fun x ↦ coordConstraint_apply tetraConstraint i x
      have hc2 : ContDiff ℝ 2 (coordConstraint tetraConstraint i) := by
        rw [hc_eq]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hξ2
      let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 9)) →L[ℝ] EuclideanSpace ℝ (Fin 9) :=
        (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin 9))).symm.toLinearIsometry.toContinuousLinearMap
      have hgrad_c1 : ContDiff ℝ 1 (gradient (coordConstraint tetraConstraint i)) :=
        L.contDiff.comp (hc2.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num))
      exact (hgrad_c1.continuous_fderiv one_ne_zero).norm
    have hbdd : ∀ i : Fin 6, ∃ Cᵢ : ℝ, ∀ q ∈ implicitManifold tetraConstraint,
        ‖fderiv ℝ (gradient (coordConstraint tetraConstraint i)) q‖ ≤ Cᵢ := fun i ↦ by
      obtain ⟨qᵢ, _, hqᵢ⟩ := tetra_isCompact_implicitManifold.exists_isMaxOn
        tetra_nonempty_implicitManifold (hcont i).continuousOn
      exact ⟨‖fderiv ℝ (gradient (coordConstraint tetraConstraint i)) qᵢ‖, fun q hq ↦ hqᵢ hq⟩
    choose C_fn hC_fn using hbdd
    let C : ℝ := 1 + ∑ i : Fin 6, max (C_fn i) 0
    have hC : 0 < C := by
      have hsum : 0 ≤ ∑ i : Fin 6, max (C_fn i) 0 :=
        Finset.sum_nonneg fun i _ ↦ le_max_right _ 0
      linarith
    refine ⟨C, hC, fun q hq i ↦ ?_⟩
    have hle_sum : max (C_fn i) 0 ≤ ∑ j : Fin 6, max (C_fn j) 0 :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (C_fn j) 0) (Finset.mem_univ i)
    linarith [hC_fn i q hq, le_max_left (C_fn i) 0]
  exact ⟨hsmooth, ⟨c, hc_pos, hgram_lb⟩, hhess⟩

/-- Uniform ambient Hessian bound on a tubular neighborhood of `tetraConstraint`. -/
theorem tetra_ambientHessianAssumptions : AmbientHessianAssumptions tetraConstraint :=
  ambientHessianAssumptions_of_isCompact tetra_constraintAssumptions
    tetra_nonempty_implicitManifold tetra_isCompact_implicitManifold

private lemma tetraPlus_subset_implicitManifold :
    tetraPlus ⊆ implicitManifold tetraConstraint :=
  fun _ h ↦ h.1

private lemma tetraMinus_subset_implicitManifold :
    tetraMinus ⊆ implicitManifold tetraConstraint :=
  fun _ h ↦ h.1

/-- Isometric mirror symmetry `q ↦ -q` implies equal Euclidean Hausdorff surface measures on the
two enantiomeric components `tetraPlus` and `tetraMinus`. -/
theorem tetra_surfaceMeasure_plus_eq_minus :
    surfaceMeasure 9 6 (implicitManifold tetraConstraint) tetraPlus =
      surfaceMeasure 9 6 (implicitManifold tetraConstraint) tetraMinus := by
  rw [surfaceMeasure_def,
    Measure.restrict_apply tetra_isClosed_plus.measurableSet,
    Measure.restrict_apply tetra_isClosed_minus.measurableSet,
    inter_eq_self_of_subset_left tetraPlus_subset_implicitManifold,
    inter_eq_self_of_subset_left tetraMinus_subset_implicitManifold,
    ← tetra_mirror_image_plus]
  exact (isometry_neg.euclideanHausdorffMeasure_image tetraPlus).symm

/-- `tetraPlus` has strictly positive `3`-dimensional Hausdorff surface measure. -/
theorem tetra_surfaceMeasure_plus_pos :
    0 < surfaceMeasure 9 6 (implicitManifold tetraConstraint) tetraPlus := by
  let O : Set (EuclideanSpace ℝ (Fin 9)) := {q | 0 < tetraSignedDet q}
  have hO_open : IsOpen O := isOpen_lt continuous_const continuous_tetraSignedDet
  obtain ⟨q₀, hq₀⟩ := tetra_plus_nonempty
  have hq₀O : q₀ ∈ O := by
    change 0 < tetraSignedDet q₀
    have : 0 < 4 * √3 / 9 := by positivity
    linarith [hq₀.2]
  have hpos := surfaceMeasure_open_inter_pos (by omega) tetra_constraintAssumptions hO_open
    hq₀.1 hq₀O
  have hOM : O ∩ implicitManifold tetraConstraint = tetraPlus := by
    ext q
    rw [mem_inter_iff, tetraPlus_def]
    change (0 < tetraSignedDet q ∧ q ∈ implicitManifold tetraConstraint) ↔
      q ∈ implicitManifold tetraConstraint ∧ tetraSignedDet q = 4 * √3 / 9
    constructor
    · rintro ⟨hq_pos, hqM⟩
      rw [tetra_implicitManifold_eq_union] at hqM
      rcases hqM with hplus | ⟨_, hminus⟩
      · exact hplus
      · have : 0 < 4 * √3 / 9 := by positivity
        linarith
    · rintro ⟨hqM, hd⟩
      have : 0 < 4 * √3 / 9 := by positivity
      exact ⟨by linarith, hqM⟩
  rw [surfaceMeasure_def, Measure.restrict_apply hO_open.measurableSet, hOM] at hpos
  rw [surfaceMeasure_def, Measure.restrict_apply tetra_isClosed_plus.measurableSet,
    inter_eq_self_of_subset_left tetraPlus_subset_implicitManifold]
  exact hpos

/-- Total `3`-dimensional Hausdorff surface measure of the tetrahedral manifold is finite. -/
theorem tetra_surfaceMeasure_lt_top :
    surfaceMeasure 9 6 (implicitManifold tetraConstraint) univ < ⊤ :=
  surfaceMeasure_lt_top_of_isCompact (by omega) tetra_constraintAssumptions
    tetra_isCompact_implicitManifold

/-- For any chiral coupling `α ∈ ℝ`, `targetMeasure (fun q ↦ α * tetraSignedDet q) tetraConstraint`
is a probability measure on the tetrahedral manifold. -/
theorem tetra_isProbabilityMeasure_targetMeasure (α : ℝ) :
    IsProbabilityMeasure
      (targetMeasure (fun q ↦ α * tetraSignedDet q) tetraConstraint) := by
  let M := implicitManifold tetraConstraint
  let σ := surfaceMeasure 9 6 M
  let V : EuclideanSpace ℝ (Fin 9) → ℝ := fun q ↦ α * tetraSignedDet q
  rw [targetMeasure_def]
  refine isProbabilityMeasure_normalizedDensityMeasure ?_ ?_
  · have hsub : ∫⁻ q in tetraPlus, ENNReal.ofReal (Real.exp (-(α * (4 * √3 / 9)))) ∂σ ≤
        ∫⁻ q, targetWeight V q ∂σ := by
      calc ∫⁻ q in tetraPlus, ENNReal.ofReal (Real.exp (-(α * (4 * √3 / 9)))) ∂σ
        _ = ∫⁻ q in tetraPlus, targetWeight V q ∂σ := by
            refine setLIntegral_congr_fun tetra_isClosed_plus.measurableSet fun q hq ↦ ?_
            rw [targetWeight_def, show V q = α * (4 * √3 / 9) by dsimp [V]; rw [hq.2]]
        _ ≤ ∫⁻ q, targetWeight V q ∂σ := setLIntegral_le_lintegral _ _
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hsub
    have hpos : 0 < ENNReal.ofReal (Real.exp (-(α * (4 * √3 / 9)))) * σ tetraPlus :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        tetra_surfaceMeasure_plus_pos.ne'
    exact hpos.trans_le hsub
  · let B := Real.exp (|α| * (4 * √3 / 9))
    have hle : ∀ q ∈ M, targetWeight V q ≤ ENNReal.ofReal B := by
      intro q hq
      rw [targetWeight_def]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have habs : |-(α * tetraSignedDet q)| = |α| * (4 * √3 / 9) := by
        rw [abs_neg, abs_mul, tetra_abs_det_eq hq]
      linarith [le_abs_self (-(α * tetraSignedDet q))]
    have hae : targetWeight V ≤ᵐ[σ] fun _ ↦ ENNReal.ofReal B := by
      rw [Filter.EventuallyLE, ae_iff]
      have hsub : {q | ¬ targetWeight V q ≤ ENNReal.ofReal B} ⊆ Mᶜ :=
        fun q hq hqM ↦ hq (hle q hqM)
      refine measure_mono_null hsub ?_
      rw [show σ = (μHE[9 - 6]).restrict M from surfaceMeasure_def 9 6 M,
        Measure.restrict_apply (isClosed_implicitManifold
          contDiff_tetraConstraint.continuous).isOpen_compl.measurableSet,
        compl_inter_self, measure_empty]
    have hlt : ∫⁻ q, targetWeight V q ∂σ < ⊤ := by
      calc ∫⁻ q, targetWeight V q ∂σ
        _ ≤ ∫⁻ _, ENNReal.ofReal B ∂σ := lintegral_mono_ae hae
        _ = ENNReal.ofReal B * σ univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top tetra_surfaceMeasure_lt_top
    exact hlt.ne

/-- Exact chiral Boltzmann probability ratio on the tetrahedral manifold: for the chiral potential
`U(q) = α * tetraSignedDet q`, `P(M_+) / P(M_-) = exp(-2 * α * (4√3 / 9))`. -/
theorem tetra_boltzmann_ratio (α : ℝ) :
    targetMeasure (fun q ↦ α * tetraSignedDet q) tetraConstraint tetraPlus /
      targetMeasure (fun q ↦ α * tetraSignedDet q) tetraConstraint tetraMinus =
      ENNReal.ofReal (Real.exp (-2 * α * (4 * √3 / 9))) := by
  let M := implicitManifold tetraConstraint
  let σ := surfaceMeasure 9 6 M
  let V : EuclideanSpace ℝ (Fin 9) → ℝ := fun q ↦ α * tetraSignedDet q
  let V₀ : ℝ := 4 * √3 / 9
  let wPlus : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(α * V₀)))
  let wMinus : ℝ≥0∞ := ENNReal.ofReal (Real.exp (α * V₀))
  let s₀ : ℝ≥0∞ := σ tetraPlus
  have hs₀_pos : 0 < s₀ := tetra_surfaceMeasure_plus_pos
  have hs₀_top : s₀ ≠ ⊤ :=
    ((measure_mono (subset_univ tetraPlus)).trans_lt tetra_surfaceMeasure_lt_top).ne
  have hs_eq : σ tetraMinus = s₀ := tetra_surfaceMeasure_plus_eq_minus.symm
  have hint_plus : ∫⁻ q in tetraPlus, targetWeight V q ∂σ = wPlus * s₀ := by
    have heq : ∫⁻ q in tetraPlus, targetWeight V q ∂σ = ∫⁻ _ in tetraPlus, wPlus ∂σ :=
      setLIntegral_congr_fun tetra_isClosed_plus.measurableSet fun q hq ↦ by
        simp only [targetWeight_def, V, wPlus, V₀, hq.2]
    rw [heq, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hint_minus : ∫⁻ q in tetraMinus, targetWeight V q ∂σ = wMinus * s₀ := by
    have heq : ∫⁻ q in tetraMinus, targetWeight V q ∂σ = ∫⁻ _ in tetraMinus, wMinus ∂σ :=
      setLIntegral_congr_fun tetra_isClosed_minus.measurableSet fun q hq ↦ by
        simp only [targetWeight_def, V, wMinus, V₀, hq.2, mul_neg, neg_neg]
    rw [heq, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hs_eq]
  have hσ_compl : σ Mᶜ = 0 := by
    rw [show σ = (μHE[9 - 6]).restrict M from surfaceMeasure_def 9 6 M,
      Measure.restrict_apply (isClosed_implicitManifold
        contDiff_tetraConstraint.continuous).isOpen_compl.measurableSet,
      compl_inter_self, measure_empty]
  have hZ_eq : ∫⁻ q, targetWeight V q ∂σ = (wPlus + wMinus) * s₀ := by
    have huniv : ∫⁻ q, targetWeight V q ∂σ = ∫⁻ q in M, targetWeight V q ∂σ := by
      have hadd := lintegral_add_compl (targetWeight V)
        (isClosed_implicitManifold contDiff_tetraConstraint.continuous).measurableSet (μ := σ)
      have h0 : ∫⁻ q in Mᶜ, targetWeight V q ∂σ = 0 := by
        rw [Measure.restrict_eq_zero.mpr hσ_compl, lintegral_zero_measure]
      rw [h0, add_zero] at hadd
      exact hadd.symm
    rw [huniv, show M = tetraPlus ∪ tetraMinus from tetra_implicitManifold_eq_union,
      lintegral_union tetra_isClosed_minus.measurableSet tetra_disjoint_plus_minus,
      hint_plus, hint_minus, add_mul]
  have hwPlus_pos : wPlus ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hwPlus_top : wPlus ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwMinus_top : wMinus ≠ ⊤ := ENNReal.ofReal_ne_top
  have hZ_ne0 : (∫⁻ q, targetWeight V q ∂σ)⁻¹ ≠ 0 := by
    rw [hZ_eq, ENNReal.inv_ne_zero]
    exact (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hwPlus_top.lt_top, hwMinus_top.lt_top⟩)
      hs₀_top.lt_top).ne
  have hZ_top : (∫⁻ q, targetWeight V q ∂σ)⁻¹ ≠ ⊤ := by
    rw [hZ_eq, ENNReal.inv_ne_top]
    exact mul_ne_zero (fun h ↦ hwPlus_pos (add_eq_zero.mp h).1) hs₀_pos.ne'
  rw [targetMeasure_def,
    normalizedDensityMeasure_apply σ (targetWeight V) tetra_isClosed_plus.measurableSet,
    normalizedDensityMeasure_apply σ (targetWeight V) tetra_isClosed_minus.measurableSet,
    hint_plus, hint_minus, ENNReal.mul_div_mul_left _ _ hZ_ne0 hZ_top,
    ENNReal.mul_div_mul_right _ _ hs₀_pos.ne' hs₀_top]
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  congr 2
  dsimp [V₀]
  ring

end TetrahedralMoleculeC3

end Papers.arxiv_2604_22055
