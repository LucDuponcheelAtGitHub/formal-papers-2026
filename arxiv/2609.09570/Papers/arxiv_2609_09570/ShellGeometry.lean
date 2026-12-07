/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Piersanti, "On the feasible set of a
   membrane shell under confinement. Smooth inactive admissible displacements are dense",
   arXiv:2609.09570v1, https://arxiv.org/abs/2609.09570v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Algebra.Order.Star.Real

/-!
# Geometry of Bounded Lipschitz Reference Domains and Immersed Surfaces in $\mathbb{R}^3$

Formalizes Section 1 (Geometrical preliminaries, lines 8--26 and 39--47) of Paolo Piersanti's
*On the feasible set of a membrane shell under confinement. Smooth inactive admissible
displacements are dense* (`arXiv:2609.09570v2`):

1. **Unique differentiability of Lipschitz domain closures**: `UniqueDiffOn ℝ (closure Ω)` for
   any domain with `HasLipschitzBoundary` or `IsBoundedLipschitzDomain`, proved via an open
   interior cone in `BoundaryGraphChart` coordinates.
2. **Covariant and contravariant surface frames on $\overline{\omega}$**: 3D cross product,
   covariant/contravariant tangent and normal bases, first fundamental form, inverse metric, and
   area element, with bi-orthogonality, dual-basis uniqueness, and interior `ParametricSurface`
   agreement.
3. **Regularity and bounds**: `ContDiffOn ℝ (n - 1)` frame regularity on $\overline{\omega}$,
   uniform Lipschitz bounds on convex subsets of compact $K \subseteq \omega$, and positive
   infimum on closures of bounded sets.
4. **Second-order shell tensors for Problem $\mathcal{P}_M(\omega)$**: within-closure second
   derivatives, second fundamental form, Christoffel symbols, and Ciarlet's isotropic 2D membrane
   elasticity tensor (with coercivity and $C^2$ continuity on $\overline{\omega}$).
5. **Intended-domain witness**: the tilted parabolic cap `unitDiscTiltMap` over `unitDisc`,
   satisfying all $C^3$ immersion and positive-height hypotheses while `⟪a₃, e₀⟫_ℝ < 0`.

## Main declarations (`namespace Papers.arxiv_2609_09570`)

- `uniqueDiffOn_closure_of_hasLipschitzBoundary`,
  `uniqueDiffOn_closure_of_isBoundedLipschitzDomain`.
- `crossProd3`, `inner_crossProd3_left`, `inner_crossProd3_right`, `norm_sq_crossProd3`,
  `crossProd3_ne_zero_iff_linearIndependent`.
- `covariantTangent`, `covariantTangent_eq_paramTangent_of_mem`, `IsImmersionOn`,
  `isImmersionOn_iff`, `covariantNormal`, `covariantNormal_eq_unitNormal_of_mem`,
  `covariantBasis`.
- `firstFundFormWithin`, `invFirstFundFormWithin`, `areaElementWithin`, `contravariantTangent`,
  `contravariantBasis`, `inner_contravariantBasis_covariantBasis`,
  `eq_contravariantBasis_of_inner_covariantBasis`,
  `contravariantTangent_mem_span_covariantTangent`.
- `contDiffOn_covariantTangent`, `contDiffOn_covariantNormal`, `contDiffOn_contravariantBasis`,
  `exists_lipschitz_bound_on_compact_subset`, `exists_pos_le_of_forall_pos_on_closure`.
- `paramSecondDerivWithin`, `secondFundFormWithin`, `christoffelSecondWithin`,
  `shellElasticityTensor`, `shellElasticityTensor_quad_pos`.
- `unitDisc`, `unitDiscTiltMap`, `isBoundedLipschitzDomain_unitDisc`,
  `contDiffOn_unitDiscTiltMap`, `isImmersionOn_unitDiscTiltMap`,
  `one_le_inner_unitDiscTiltMap_closure`, `inner_covariantNormal_unitDiscTiltMap_lt_zero`.

## Source correspondence

Corresponds to Section 1 (Geometrical preliminaries, lines 8--26 and 39--47) of
`paper.tex` (`arXiv:2609.09570v2`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Matrix Topology

noncomputable section

namespace Papers.arxiv_2609_09570

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Unique differentiability of Lipschitz domain closures -/

section UniqueDiffClosure

private lemma tangentialCoord_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    tangentialCoord (x - y) = tangentialCoord x - tangentialCoord y := by ext i; simp
private lemma tangentialCoord_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tangentialCoord (c • x) = c • tangentialCoord x := by ext i; simp
private lemma verticalCoord_smul {d : ℕ} (hd : 0 < d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    verticalCoord (c • x) = c * verticalCoord x := by simp [verticalCoord_apply_of_pos hd]

private lemma continuous_tangentialCoord (d : ℕ) : Continuous (@tangentialCoord d) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm, ← tangentialCoord_sub]
  exact (norm_tangentialCoord_le (y - x)).trans_lt (by simpa [dist_eq_norm] using hy)

/-- If $\Omega \subseteq \mathbb{R}^d$ has a uniformly Lipschitz boundary
(`MeasureTheory.HasLipschitzBoundary`), then its closure $\overline{\Omega}$ has the unique
differentiability property (`UniqueDiffOn ℝ (closure Ω)`). -/
theorem uniqueDiffOn_closure_of_hasLipschitzBoundary {d : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hL : HasLipschitzBoundary r₀ M Ω) :
    UniqueDiffOn ℝ (closure Ω) := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM, hopen, hcharts⟩
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · exact (hopen.uniqueDiffWithinAt hxΩ).closure
  obtain ⟨C, hcent, hC0, hClip, hCmatch⟩ := hcharts x ⟨hx, by rwa [hopen.interior_eq]⟩
  let cone : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | M * ‖tangentialCoord y‖ < verticalCoord y}
  have hcone_open : IsOpen cone :=
    isOpen_lt (continuous_const.mul (continuous_tangentialCoord d).norm)
      (continuous_verticalCoord d)
  let y₀ : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 1
  have hy₀ : y₀ ∈ cone := by simp [cone, y₀, verticalCoord_euclideanSplitJoin hd]
  have hcyl_open : IsOpen (boundaryCylinder d r₀ M) := by
    rw [boundaryCylinder_def]
    exact (isOpen_lt (continuous_tangentialCoord d).norm continuous_const).inter
      (isOpen_lt (continuous_verticalCoord d).abs continuous_const)
  have hcone_sub : C.rotation.symm '' cone ⊆ tangentConeAt ℝ (closure Ω) x := by
    rintro _ ⟨y, hy_cone, rfl⟩
    have hy_cyl : ∀ᶠ t : ℝ in 𝓝[>] 0, t • y ∈ boundaryCylinder d r₀ M := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t • y) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have h0 : (0 : ℝ) • y ∈ boundaryCylinder d r₀ M := by
        rw [zero_smul, mem_boundaryCylinder]
        have h0_t : tangentialCoord (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp
        have h0_v : verticalCoord (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
          simp [verticalCoord_apply_of_pos hd]
        rw [h0_t, h0_v, norm_zero, abs_zero]
        exact ⟨hr₀, by positivity⟩
      exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds (hcyl_open.mem_nhds h0))
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • C.rotation.symm y ∈ closure Ω := by
      filter_upwards [self_mem_nhdsWithin, hy_cyl] with t ht_pos ht_cyl
      have hprof : C.profile (tangentialCoord (t • y)) < verticalCoord (t • y) := by
        have hlip0 : |C.profile (t • tangentialCoord y)| ≤ M * ‖t • tangentialCoord y‖ := by
          simpa [hC0] using hClip (t • tangentialCoord y) 0
        have hle : C.profile (tangentialCoord (t • y)) ≤ t * (M * ‖tangentialCoord y‖) := by
          rw [tangentialCoord_smul]
          calc C.profile (t • tangentialCoord y)
            _ ≤ |C.profile (t • tangentialCoord y)| := le_abs_self _
            _ ≤ M * ‖t • tangentialCoord y‖ := hlip0
            _ = t * (M * ‖tangentialCoord y‖) := by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
        have hlt : t * (M * ‖tangentialCoord y‖) < verticalCoord (t • y) := by
          rw [verticalCoord_smul hd]; exact mul_lt_mul_of_pos_left hy_cone ht_pos
        exact hle.trans_lt hlt
      have him : t • y ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M := by
        rw [(BoundaryGraphChart.matchesCylinder_iff.mp hCmatch).1]
        exact ⟨ht_cyl, hprof⟩
      have hΩ : C.fromCoord (t • y) ∈ Ω := C.mem_image_toCoord.mp him.1
      have hfrom : C.fromCoord (t • y) = x + t • C.rotation.symm y := by
        rw [BoundaryGraphChart.fromCoord_apply, hcent, map_smul]
      exact subset_closure (hfrom ▸ hΩ)
    exact mem_tangentConeAt_of_add_smul_mem (tendsto_id'.mpr <| nhdsGT_le_nhdsNE 0) hmem
  have him_open : IsOpen (C.rotation.symm '' cone) := by
    have him_eq : C.rotation.symm '' cone = C.rotation ⁻¹' cone := by
      ext v
      exact ⟨fun ⟨y, hy, hy_eq⟩ ↦ by simpa [← hy_eq] using hy,
        fun hv ↦ ⟨C.rotation v, hv, C.rotation.symm_apply_apply v⟩⟩
    rw [him_eq]
    exact hcone_open.preimage C.rotation.continuous
  have hspan : Submodule.span ℝ (tangentConeAt ℝ (closure Ω) x) = ⊤ := by
    refine (Submodule.span ℝ (tangentConeAt ℝ (closure Ω) x)).eq_top_of_nonempty_interior' ?_
    refine ⟨C.rotation.symm y₀, interior_mono (hcone_sub.trans Submodule.subset_span) ?_⟩
    rw [him_open.interior_eq]
    exact ⟨y₀, hy₀, rfl⟩
  rw [uniqueDiffWithinAt_iff, hspan]
  exact ⟨dense_univ, subset_closure hx⟩

/-- Every bounded Lipschitz domain (`MeasureTheory.IsBoundedLipschitzDomain`) has a closure with
the unique differentiability property (`UniqueDiffOn ℝ (closure Ω)`). -/
theorem uniqueDiffOn_closure_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    UniqueDiffOn ℝ (closure Ω) := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
  exact uniqueDiffOn_closure_of_hasLipschitzBoundary hL

end UniqueDiffClosure

/-! ### 2. Three-dimensional cross product and surface frames on `closure ω` -/

section CrossProduct3D

/-- Euclidean cross product `u × v` on `EuclideanSpace ℝ (Fin 3)`. -/
def crossProd3 (u v : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

theorem crossProd3_def (u v : ℝ³) :
    crossProd3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := rfl

@[simp] theorem crossProd3_self (u : ℝ³) : crossProd3 u u = 0 := by simp [crossProd3_def]
theorem crossProd3_anticomm (u v : ℝ³) : -crossProd3 u v = crossProd3 v u := by
  apply WithLp.ofLp_injective 2; simp [crossProd3_def]
theorem crossProd3_add_left (u₁ u₂ v : ℝ³) :
    crossProd3 (u₁ + u₂) v = crossProd3 u₁ v + crossProd3 u₂ v := by
  apply WithLp.ofLp_injective 2; simp [crossProd3_def, map_add]
theorem crossProd3_add_right (u v₁ v₂ : ℝ³) :
    crossProd3 u (v₁ + v₂) = crossProd3 u v₁ + crossProd3 u v₂ := by
  apply WithLp.ofLp_injective 2; simp [crossProd3_def, map_add]
theorem crossProd3_smul_left (c : ℝ) (u v : ℝ³) :
    crossProd3 (c • u) v = c • crossProd3 u v := by
  apply WithLp.ofLp_injective 2; simp [crossProd3_def, map_smul]
theorem crossProd3_smul_right (c : ℝ) (u v : ℝ³) :
    crossProd3 u (c • v) = c • crossProd3 u v := by
  apply WithLp.ofLp_injective 2; simp [crossProd3_def, map_smul]

/-- `crossProd3 u v` is orthogonal to its left argument `u`. -/
@[simp] theorem inner_crossProd3_left (u v : ℝ³) : ⟪crossProd3 u v, u⟫_ℝ = 0 := by
  rw [crossProd3_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; simp

/-- `crossProd3 u v` is orthogonal to its right argument `v`. -/
@[simp] theorem inner_crossProd3_right (u v : ℝ³) : ⟪crossProd3 u v, v⟫_ℝ = 0 := by
  rw [crossProd3_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; simp

@[simp] theorem inner_left_crossProd3 (u v : ℝ³) : ⟪u, crossProd3 u v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_crossProd3_left]

@[simp] theorem inner_right_crossProd3 (u v : ℝ³) : ⟪v, crossProd3 u v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_crossProd3_right]

/-- Lagrange identity for `crossProd3`: `‖u × v‖² = ‖u‖² ‖v‖² - ⟪u, v⟫²`. -/
theorem norm_sq_crossProd3 (u v : ℝ³) :
    ‖crossProd3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, crossProd3_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, cross_dot_cross]
  have hu : WithLp.ofLp u ⬝ᵥ WithLp.ofLp u = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have huv : WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = ⟪u, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hvu : WithLp.ofLp v ⬝ᵥ WithLp.ofLp u = ⟪u, v⟫_ℝ := by rw [dotProduct_comm, huv]
  rw [hu, hv, huv, hvu, sq]
  ring

/-- Nonvanishing of `crossProd3 u v` is equivalent to linear independence of `![u, v]`. -/
theorem crossProd3_ne_zero_iff_linearIndependent (u v : ℝ³) :
    crossProd3 u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  have hne : crossProd3 u v ≠ 0 ↔ WithLp.ofLp u ⨯₃ WithLp.ofLp v ≠ 0 := by
    rw [crossProd3_def, ne_eq, ne_eq]
    exact ⟨fun h heq ↦ h (WithLp.ofLp_injective 2 (by simpa using heq)),
      fun h heq ↦ h (by simpa using congrArg WithLp.ofLp heq)⟩
  rw [hne, crossProduct_ne_zero_iff_linearIndependent]
  let e : ℝ³ ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hcomp : ![WithLp.ofLp u, WithLp.ofLp v] = e.toLinearMap ∘ ![u, v] := by
    ext i j; fin_cases i <;> rfl
  rw [hcomp, e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)]

private def crossProd3CLM : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ crossProd3 u v
          map_add' := crossProd3_add_right u
          map_smul' := fun c v ↦ crossProd3_smul_right c u v }
      map_add' := fun u₁ u₂ ↦ by ext v i; simp [crossProd3_add_left]
      map_smul' := fun c u ↦ by ext v i; simp [crossProd3_smul_left] }
    1
    fun u v ↦ by
      have hsq : ‖crossProd3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [norm_sq_crossProd3]; nlinarith [sq_nonneg ⟪u, v⟫_ℝ]
      have hle : ‖crossProd3 u v‖ ≤ ‖u‖ * ‖v‖ := by
        nlinarith [norm_nonneg (crossProd3 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]
      dsimp; rw [one_mul]; exact hle

end CrossProduct3D

section SurfaceFrames

/-- The `α`-th covariant tangent vector `a_α(y) := ∂_α θ(y)` computed via `fderivWithin` on
`closure (ω : Set ℝ²)`. -/
def covariantTangent (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (α : Fin 2) : ℝ³ :=
  fderivWithin ℝ θ (closure (ω : Set ℝ²)) y (EuclideanSpace.single α 1)

theorem covariantTangent_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (α : Fin 2) :
    covariantTangent θ ω y α =
      fderivWithin ℝ θ (closure (ω : Set ℝ²)) y (EuclideanSpace.single α 1) := rfl

/-- At an interior point `y ∈ ω`, `covariantTangent θ ω y α` coincides with
`ParametricSurface.paramTangent θ y α`. -/
theorem covariantTangent_eq_paramTangent_of_mem {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²} (hy : y ∈ ω) (α : Fin 2) :
    covariantTangent θ ω y α = ParametricSurface.paramTangent θ y α := by
  have hnhds : closure (ω : Set ℝ²) ∈ 𝓝 y :=
    mem_nhds_iff.mpr ⟨(ω : Set ℝ²), subset_closure, ω.isOpen, hy⟩
  rw [covariantTangent_def, fderivWithin_of_mem_nhds hnhds, ParametricSurface.paramTangent_def]

/-- Expanding `fderivWithin ℝ θ (closure (ω : Set ℝ²)) y v` in the covariant tangent vectors. -/
theorem fderivWithin_eq_sum_covariantTangent (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (y v : ℝ²) :
    fderivWithin ℝ θ (closure (ω : Set ℝ²)) y v =
      ∑ α : Fin 2, v α • covariantTangent θ ω y α := by
  have hv : ∑ α : Fin 2, v α • EuclideanSpace.single α (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  calc fderivWithin ℝ θ (closure (ω : Set ℝ²)) y v
    _ = fderivWithin ℝ θ (closure (ω : Set ℝ²)) y
          (∑ α : Fin 2, v α • EuclideanSpace.single α 1) := by rw [hv]
    _ = ∑ α : Fin 2, v α • covariantTangent θ ω y α := by
          simp [map_smul, covariantTangent_def]

/-- Immersion predicate on `s ⊆ ℝ²`: the within-set coordinate tangent vectors are linearly
independent at every point of `s`. -/
def IsImmersionOn (θ : ℝ² → ℝ³) (s : Set ℝ²) : Prop :=
  ∀ y ∈ s, LinearIndependent ℝ (fun α : Fin 2 ↦ fderivWithin ℝ θ s y (EuclideanSpace.single α 1))

@[simp, grind =]
theorem isImmersionOn_iff (θ : ℝ² → ℝ³) (s : Set ℝ²) :
    IsImmersionOn θ s ↔
      ∀ y ∈ s,
        LinearIndependent ℝ (fun α : Fin 2 ↦ fderivWithin ℝ θ s y (EuclideanSpace.single α 1)) :=
  Iff.rfl

theorem isImmersionOn_closure_iff (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) :
    IsImmersionOn θ (closure (ω : Set ℝ²)) ↔
      ∀ y ∈ closure (ω : Set ℝ²), LinearIndependent ℝ (covariantTangent θ ω y) :=
  Iff.rfl

private lemma covariantTangent_pair_eq (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    ![covariantTangent θ ω y 0, covariantTangent θ ω y 1] = covariantTangent θ ω y := by
  ext α k; fin_cases α <;> rfl

theorem crossProd3_covariantTangent_ne_zero_iff (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    crossProd3 (covariantTangent θ ω y 0) (covariantTangent θ ω y 1) ≠ 0 ↔
      LinearIndependent ℝ (covariantTangent θ ω y) := by
  rw [crossProd3_ne_zero_iff_linearIndependent, covariantTangent_pair_eq]

/-- On an open set `s`, `IsImmersionOn θ s` is equivalent to injectivity of `fderiv ℝ θ y` at
every `y ∈ s`. -/
theorem isImmersionOn_iff_injective_fderiv_of_isOpen {θ : ℝ² → ℝ³} {s : Set ℝ²}
    (hs : IsOpen s) :
    IsImmersionOn θ s ↔ ∀ y ∈ s, Function.Injective (fderiv ℝ θ y) := by
  rw [isImmersionOn_iff]
  refine forall₂_congr fun y hy ↦ ?_
  have hf : (fun α : Fin 2 ↦ fderivWithin ℝ θ s y (EuclideanSpace.single α 1)) =
      ParametricSurface.paramTangent θ y := by
    funext α; rw [fderivWithin_of_isOpen hs hy, ParametricSurface.paramTangent_def]
  rw [hf, ← ParametricSurface.injective_fderiv_iff_linearIndependent_paramTangent]

/-- On an open set `s`, `IsImmersionOn θ s` is equivalent to positive definiteness of
`ParametricSurface.firstFundForm θ y` at every `y ∈ s`. -/
theorem isImmersionOn_iff_firstFundForm_posDef_of_isOpen {θ : ℝ² → ℝ³} {s : Set ℝ²}
    (hs : IsOpen s) :
    IsImmersionOn θ s ↔ ∀ y ∈ s, (ParametricSurface.firstFundForm θ y).PosDef := by
  rw [isImmersionOn_iff_injective_fderiv_of_isOpen hs]
  exact forall₂_congr fun y _ ↦ (ParametricSurface.firstFundForm_posDef_iff θ y).symm

/-- If `θ` is an immersion on `closure (ω : Set ℝ²)`, then `fderiv ℝ θ y` is injective at every
interior point `y ∈ ω`. -/
theorem injective_fderiv_of_isImmersionOn_closure {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} (himm : IsImmersionOn θ (closure (ω : Set ℝ²)))
    {y : ℝ²} (hy : y ∈ ω) :
    Function.Injective (fderiv ℝ θ y) := by
  have heq : ParametricSurface.paramTangent θ y = covariantTangent θ ω y :=
    funext fun α ↦ (covariantTangent_eq_paramTangent_of_mem hy α).symm
  exact (ParametricSurface.injective_fderiv_iff_linearIndependent_paramTangent θ y).mpr
    (heq ▸ (isImmersionOn_closure_iff θ ω).mp himm y (subset_closure hy))

/-- If `θ` is an immersion on `closure (ω : Set ℝ²)`, then `ParametricSurface.firstFundForm θ y`
is positive definite at every interior point `y ∈ ω`. -/
theorem firstFundForm_posDef_of_isImmersionOn_closure {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} (himm : IsImmersionOn θ (closure (ω : Set ℝ²)))
    {y : ℝ²} (hy : y ∈ ω) :
    (ParametricSurface.firstFundForm θ y).PosDef :=
  (ParametricSurface.firstFundForm_posDef_iff θ y).mpr
    (injective_fderiv_of_isImmersionOn_closure himm hy)

/-- The unit normal vector `a_3(y) := (a_0(y) × a_1(y)) / ‖a_0(y) × a_1(y)‖` on
`closure (ω : Set ℝ²)` (defaulting to `0` when the cross product vanishes). -/
def covariantNormal (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) : ℝ³ :=
  ‖crossProd3 (covariantTangent θ ω y 0) (covariantTangent θ ω y 1)‖⁻¹ •
    crossProd3 (covariantTangent θ ω y 0) (covariantTangent θ ω y 1)

theorem covariantNormal_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    covariantNormal θ ω y =
      ‖crossProd3 (covariantTangent θ ω y 0) (covariantTangent θ ω y 1)‖⁻¹ •
        crossProd3 (covariantTangent θ ω y 0) (covariantTangent θ ω y 1) := rfl

/-- At an interior point `y ∈ ω`, `covariantNormal θ ω y` agrees with
`ParametricSurface.unitNormal θ y`. -/
theorem covariantNormal_eq_unitNormal_of_mem {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²} (hy : y ∈ ω) :
    covariantNormal θ ω y = ParametricSurface.unitNormal θ y := by
  rw [covariantNormal_def, ParametricSurface.unitNormal_def, ParametricSurface.normalCross_def,
    covariantTangent_eq_paramTangent_of_mem hy 0, covariantTangent_eq_paramTangent_of_mem hy 1,
    crossProd3_def]

@[simp]
theorem inner_covariantNormal_covariantTangent (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) (α : Fin 2) :
    ⟪covariantNormal θ ω y, covariantTangent θ ω y α⟫_ℝ = 0 := by
  rw [covariantNormal_def, real_inner_smul_left]
  fin_cases α <;> simp

@[simp]
theorem inner_covariantTangent_covariantNormal (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) (α : Fin 2) :
    ⟪covariantTangent θ ω y α, covariantNormal θ ω y⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_covariantNormal_covariantTangent]

theorem norm_covariantNormal {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²}
    (hli : LinearIndependent ℝ (covariantTangent θ ω y)) :
    ‖covariantNormal θ ω y‖ = 1 := by
  have hnc := (crossProd3_covariantTangent_ne_zero_iff θ ω y).mpr hli
  rw [covariantNormal_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnc)]

theorem inner_self_covariantNormal {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²}
    (hli : LinearIndependent ℝ (covariantTangent θ ω y)) :
    ⟪covariantNormal θ ω y, covariantNormal θ ω y⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_covariantNormal hli, one_pow]

/-- The covariant basis `(a_0(y), a_1(y), a_3(y))` at `y ∈ closure (ω : Set ℝ²)`. -/
def covariantBasis (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) : Fin 3 → ℝ³ :=
  Fin.snoc (covariantTangent θ ω y) (covariantNormal θ ω y)

theorem covariantBasis_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    covariantBasis θ ω y = Fin.snoc (covariantTangent θ ω y) (covariantNormal θ ω y) := rfl

@[simp] theorem covariantBasis_zero (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    covariantBasis θ ω y 0 = covariantTangent θ ω y 0 := rfl
@[simp] theorem covariantBasis_one (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    covariantBasis θ ω y 1 = covariantTangent θ ω y 1 := rfl
@[simp] theorem covariantBasis_two (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    covariantBasis θ ω y 2 = covariantNormal θ ω y := rfl
@[simp] theorem covariantBasis_castSucc (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (α : Fin 2) :
    covariantBasis θ ω y α.castSucc = covariantTangent θ ω y α := by fin_cases α <;> rfl

/-- When `covariantTangent θ ω y` is linearly independent, `covariantBasis θ ω y` is linearly
independent in `ℝ³`. -/
theorem linearIndependent_covariantBasis {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {y : ℝ²} (hli : LinearIndependent ℝ (covariantTangent θ ω y)) :
    LinearIndependent ℝ (covariantBasis θ ω y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_eq :
      c 0 • covariantTangent θ ω y 0 + c 1 • covariantTangent θ ω y 1 +
        c 2 • covariantNormal θ ω y = 0 := by simpa [Fin.sum_univ_three] using hc
  have hc2 : c 2 = 0 := by
    have hcn := congrArg (inner ℝ (covariantNormal θ ω y)) hc_eq
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, inner_covariantNormal_covariantTangent,
      inner_covariantNormal_covariantTangent, inner_self_covariantNormal hli,
      inner_zero_right] at hcn
    linarith
  have hc_tang : ∑ α : Fin 2, c α.castSucc • covariantTangent θ ω y α = 0 := by
    rw [Fin.sum_univ_two]; simpa [hc2] using hc_eq
  have hc01 := Fintype.linearIndependent_iff.mp hli (fun α ↦ c α.castSucc) hc_tang
  intro i; fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2]

/-- The within-closure first fundamental form `a_{αβ}(y) := ⟪a_α(y), a_β(y)⟫_ℝ` on
`closure (ω : Set ℝ²)`. -/
def firstFundFormWithin (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ ⟪covariantTangent θ ω y α, covariantTangent θ ω y β⟫_ℝ

theorem firstFundFormWithin_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    firstFundFormWithin θ ω y =
      Matrix.of fun α β ↦ ⟪covariantTangent θ ω y α, covariantTangent θ ω y β⟫_ℝ := rfl

@[simp] theorem firstFundFormWithin_apply (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (α β : Fin 2) :
    firstFundFormWithin θ ω y α β =
      ⟪covariantTangent θ ω y α, covariantTangent θ ω y β⟫_ℝ := rfl

/-- At an interior point `y ∈ ω`, `firstFundFormWithin θ ω y` agrees with
`ParametricSurface.firstFundForm θ y`. -/
theorem firstFundFormWithin_eq_firstFundForm_of_mem {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²} (hy : y ∈ ω) :
    firstFundFormWithin θ ω y = ParametricSurface.firstFundForm θ y := by
  ext α β
  rw [firstFundFormWithin_apply, ParametricSurface.firstFundForm_apply,
    covariantTangent_eq_paramTangent_of_mem hy α, covariantTangent_eq_paramTangent_of_mem hy β]

theorem firstFundFormWithin_isSymm (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    (firstFundFormWithin θ ω y).IsSymm := by
  ext α β; simp [real_inner_comm]

theorem firstFundFormWithin_posSemidef (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    (firstFundFormWithin θ ω y).PosSemidef :=
  Matrix.posSemidef_gram ℝ (covariantTangent θ ω y)

/-- Determinant of `firstFundFormWithin` equals `‖a_0(y) × a_1(y)‖²`. -/
theorem firstFundFormWithin_det_eq_norm_sq_crossProd3 (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    (firstFundFormWithin θ ω y).det =
      ‖crossProd3 (covariantTangent θ ω y 0) (covariantTangent θ ω y 1)‖ ^ 2 := by
  rw [norm_sq_crossProd3, Matrix.det_fin_two, firstFundFormWithin_apply,
    firstFundFormWithin_apply, firstFundFormWithin_apply, firstFundFormWithin_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (covariantTangent θ ω y 1) (covariantTangent θ ω y 0)]
  ring

theorem firstFundFormWithin_det_pos_iff (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (y : ℝ²) :
    0 < (firstFundFormWithin θ ω y).det ↔ LinearIndependent ℝ (covariantTangent θ ω y) := by
  rw [firstFundFormWithin_det_eq_norm_sq_crossProd3, sq_pos_iff, norm_ne_zero_iff,
    crossProd3_covariantTangent_ne_zero_iff]

theorem isUnit_firstFundFormWithin_det_iff (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (y : ℝ²) :
    IsUnit (firstFundFormWithin θ ω y).det ↔ LinearIndependent ℝ (covariantTangent θ ω y) := by
  rw [isUnit_iff_ne_zero, ← (firstFundFormWithin_posSemidef θ ω y).posDef_iff_det_ne_zero,
    firstFundFormWithin_def]
  exact Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℝ) (v := covariantTangent θ ω y)

theorem firstFundFormWithin_posDef_iff (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (y : ℝ²) :
    (firstFundFormWithin θ ω y).PosDef ↔ LinearIndependent ℝ (covariantTangent θ ω y) := by
  rw [(firstFundFormWithin_posSemidef θ ω y).posDef_iff_det_ne_zero, ← isUnit_iff_ne_zero]
  exact isUnit_firstFundFormWithin_det_iff θ ω y

/-- The inverse within-closure first fundamental form `a^{αβ}(y) := (firstFundFormWithin θ ω y)⁻¹`
(`0` when singular). -/
def invFirstFundFormWithin (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (firstFundFormWithin θ ω y)⁻¹

theorem invFirstFundFormWithin_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    invFirstFundFormWithin θ ω y = (firstFundFormWithin θ ω y)⁻¹ := rfl

/-- At an interior point `y ∈ ω`, `invFirstFundFormWithin θ ω y` agrees with
`ParametricSurface.invFirstFundForm θ y`. -/
theorem invFirstFundFormWithin_eq_invFirstFundForm_of_mem {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²} (hy : y ∈ ω) :
    invFirstFundFormWithin θ ω y = ParametricSurface.invFirstFundForm θ y := by
  rw [invFirstFundFormWithin_def, ParametricSurface.invFirstFundForm_def,
    firstFundFormWithin_eq_firstFundForm_of_mem hy]

theorem invFirstFundFormWithin_isSymm (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (y : ℝ²) : (invFirstFundFormWithin θ ω y).IsSymm :=
  (firstFundFormWithin_isSymm θ ω y).inv
theorem firstFundFormWithin_mul_invFirstFundFormWithin {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²}
    (hli : LinearIndependent ℝ (covariantTangent θ ω y)) :
    firstFundFormWithin θ ω y * invFirstFundFormWithin θ ω y = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_firstFundFormWithin_det_iff θ ω y).mpr hli)
theorem invFirstFundFormWithin_mul_firstFundFormWithin {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²}
    (hli : LinearIndependent ℝ (covariantTangent θ ω y)) :
    invFirstFundFormWithin θ ω y * firstFundFormWithin θ ω y = 1 :=
  Matrix.nonsing_inv_mul _ ((isUnit_firstFundFormWithin_det_iff θ ω y).mpr hli)
theorem invFirstFundFormWithin_posDef {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²}
    (hli : LinearIndependent ℝ (covariantTangent θ ω y)) :
    (invFirstFundFormWithin θ ω y).PosDef :=
  Matrix.posDef_inv_iff.mpr ((firstFundFormWithin_posDef_iff θ ω y).mpr hli)

/-- The within-closure surface area element `√(det (firstFundFormWithin θ ω y))`. -/
def areaElementWithin (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) : ℝ :=
  √((firstFundFormWithin θ ω y).det)

theorem areaElementWithin_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    areaElementWithin θ ω y = √((firstFundFormWithin θ ω y).det) := rfl

/-- At an interior point `y ∈ ω`, `areaElementWithin θ ω y` agrees with
`ParametricSurface.areaElement θ y`. -/
theorem areaElementWithin_eq_areaElement_of_mem {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²} (hy : y ∈ ω) :
    areaElementWithin θ ω y = ParametricSurface.areaElement θ y := by
  rw [areaElementWithin_def, ParametricSurface.areaElement_def,
    firstFundFormWithin_eq_firstFundForm_of_mem hy]

theorem areaElementWithin_eq_norm_crossProd3 (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    areaElementWithin θ ω y =
      ‖crossProd3 (covariantTangent θ ω y 0) (covariantTangent θ ω y 1)‖ := by
  rw [areaElementWithin_def, firstFundFormWithin_det_eq_norm_sq_crossProd3,
    Real.sqrt_sq (norm_nonneg _)]

theorem areaElementWithin_pos_iff (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    0 < areaElementWithin θ ω y ↔ LinearIndependent ℝ (covariantTangent θ ω y) := by
  rw [areaElementWithin_eq_norm_crossProd3, norm_pos_iff, crossProd3_covariantTangent_ne_zero_iff]

/-- The `α`-th contravariant tangent vector `a^α(y) := ∑_β a^{αβ}(y) a_β(y)`. -/
def contravariantTangent (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (α : Fin 2) : ℝ³ :=
  ∑ β : Fin 2, invFirstFundFormWithin θ ω y α β • covariantTangent θ ω y β

theorem contravariantTangent_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (α : Fin 2) :
    contravariantTangent θ ω y α =
      ∑ β : Fin 2, invFirstFundFormWithin θ ω y α β • covariantTangent θ ω y β := rfl

/-- Each contravariant tangent vector `a^α(y)` lies in the tangent plane spanned by
`covariantTangent θ ω y`. -/
theorem contravariantTangent_mem_span_covariantTangent (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) (α : Fin 2) :
    contravariantTangent θ ω y α ∈ Submodule.span ℝ (Set.range (covariantTangent θ ω y)) := by
  rw [contravariantTangent_def]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

/-- When `covariantTangent θ ω y` is linearly independent, the contravariant tangent vectors span
the same tangent plane as the covariant tangent vectors. -/
theorem span_contravariantTangent_eq_span_covariantTangent {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²}
    (hli : LinearIndependent ℝ (covariantTangent θ ω y)) :
    Submodule.span ℝ (Set.range (contravariantTangent θ ω y)) =
      Submodule.span ℝ (Set.range (covariantTangent θ ω y)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨α, rfl⟩
    exact contravariantTangent_mem_span_covariantTangent θ ω y α
  · rw [Submodule.span_le]; rintro _ ⟨α, rfl⟩
    have heq : covariantTangent θ ω y α =
        ∑ β : Fin 2, firstFundFormWithin θ ω y α β • contravariantTangent θ ω y β := by
      simp_rw [contravariantTangent_def, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      calc covariantTangent θ ω y α
        _ = ∑ γ : Fin 2, (if α = γ then (1 : ℝ) else 0) • covariantTangent θ ω y γ := by simp
        _ = ∑ γ : Fin 2,
              (∑ β : Fin 2, firstFundFormWithin θ ω y α β * invFirstFundFormWithin θ ω y β γ) •
                covariantTangent θ ω y γ := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            have hmul := congrFun (congrFun (firstFundFormWithin_mul_invFirstFundFormWithin hli) α)
              γ
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congrArg (· • covariantTangent θ ω y γ) hmul.symm
        _ = ∑ γ : Fin 2, ∑ β : Fin 2,
              (firstFundFormWithin θ ω y α β * invFirstFundFormWithin θ ω y β γ) •
                covariantTangent θ ω y γ :=
            Finset.sum_congr rfl fun γ _ ↦ Finset.sum_smul
    rw [heq]
    exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

/-- The contravariant basis `(a^0(y), a^1(y), a_3(y))` at `y ∈ closure (ω : Set ℝ²)`. -/
def contravariantBasis (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    Fin 3 → ℝ³ :=
  Fin.snoc (contravariantTangent θ ω y) (covariantNormal θ ω y)

theorem contravariantBasis_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    contravariantBasis θ ω y = Fin.snoc (contravariantTangent θ ω y) (covariantNormal θ ω y) := rfl

@[simp] theorem contravariantBasis_zero (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    contravariantBasis θ ω y 0 = contravariantTangent θ ω y 0 := rfl
@[simp] theorem contravariantBasis_one (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    contravariantBasis θ ω y 1 = contravariantTangent θ ω y 1 := rfl
@[simp] theorem contravariantBasis_two (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    contravariantBasis θ ω y 2 = covariantNormal θ ω y := rfl
@[simp] theorem contravariantBasis_castSucc (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (y : ℝ²) (α : Fin 2) :
    contravariantBasis θ ω y α.castSucc = contravariantTangent θ ω y α := by fin_cases α <;> rfl

/-- **Bi-orthogonality of the covariant and contravariant bases**: when `covariantTangent θ ω y` is
linearly independent, `⟪a^j(y), a_i(y)⟫_ℝ = δ^j_i`. -/
theorem inner_contravariantBasis_covariantBasis {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²}
    (hli : LinearIndependent ℝ (covariantTangent θ ω y)) (j i : Fin 3) :
    ⟪contravariantBasis θ ω y j, covariantBasis θ ω y i⟫_ℝ = if j = i then 1 else 0 := by
  have hdual : ∀ α β : Fin 2,
      ⟪contravariantTangent θ ω y α, covariantTangent θ ω y β⟫_ℝ = if α = β then 1 else 0 := by
    intro α β
    calc ⟪contravariantTangent θ ω y α, covariantTangent θ ω y β⟫_ℝ
      _ = ∑ γ : Fin 2, invFirstFundFormWithin θ ω y α γ * firstFundFormWithin θ ω y γ β := by
          simp [contravariantTangent_def, Fin.sum_univ_two, inner_add_left, real_inner_smul_left]
      _ = (invFirstFundFormWithin θ ω y * firstFundFormWithin θ ω y) α β := rfl
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) α β := by
          rw [invFirstFundFormWithin_mul_firstFundFormWithin hli]
      _ = if α = β then 1 else 0 := Matrix.one_apply
  have hnorm_tang : ∀ α : Fin 2,
      ⟪contravariantTangent θ ω y α, covariantNormal θ ω y⟫_ℝ = 0 := fun α ↦ by
    simp [contravariantTangent_def, Fin.sum_univ_two, inner_add_left, real_inner_smul_left]
  fin_cases j <;> fin_cases i <;>
    first
    | exact hdual _ _
    | exact hnorm_tang _
    | exact inner_covariantNormal_covariantTangent θ ω y _
    | exact inner_self_covariantNormal hli

/-- **Uniqueness of the dual basis in `ℝ³`**: any family `b : Fin 3 → ℝ³` satisfying the
Kronecker bi-orthogonality relations against `covariantBasis θ ω y` equals
`contravariantBasis θ ω y`. -/
theorem eq_contravariantBasis_of_inner_covariantBasis {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²}
    (hli : LinearIndependent ℝ (covariantTangent θ ω y)) {b : Fin 3 → ℝ³}
    (hb : ∀ j i : Fin 3, ⟪b j, covariantBasis θ ω y i⟫_ℝ = if j = i then 1 else 0) :
    b = contravariantBasis θ ω y := by
  have hspan : Submodule.span ℝ (Set.range (covariantBasis θ ω y)) = ⊤ :=
    (linearIndependent_covariantBasis hli).span_eq_top_of_card_eq_finrank (by simp)
  funext j
  have hdiff_basis : ∀ i : Fin 3,
      ⟪b j - contravariantBasis θ ω y j, covariantBasis θ ω y i⟫_ℝ = 0 := fun i ↦ by
    rw [inner_sub_left, hb j i, inner_contravariantBasis_covariantBasis hli j i, sub_self]
  have hdiff_all : ∀ w : ℝ³, ⟪b j - contravariantBasis θ ω y j, w⟫_ℝ = 0 := by
    intro w
    have hw : w ∈ Submodule.span ℝ (Set.range (covariantBasis θ ω y)) := by rw [hspan]; trivial
    induction hw using Submodule.span_induction with
    | mem _ hmem => rcases hmem with ⟨i, rfl⟩; exact hdiff_basis i
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_right, hx, hy]
    | smul _ _ _ hx => simp [real_inner_smul_right, hx]
  exact sub_eq_zero.mp (ext_inner_right ℝ fun w ↦ by rw [hdiff_all w, inner_zero_left])

end SurfaceFrames

/-! ### 3. Higher regularity on `closure ω` and Lipschitz bounds on compact interior subsets -/

section RegularityAndBounds

private lemma contDiffOn_covariantTangent_of_uniqueDiffOn {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {n : ℕ} (hn : 1 ≤ n)
    (huniq : UniqueDiffOn ℝ (closure (ω : Set ℝ²)))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²))) (α : Fin 2) :
    ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ covariantTangent θ ω y α) (closure (ω : Set ℝ²)) :=
  (hθ.fderivWithin huniq (by exact_mod_cast (Nat.sub_add_cancel hn).le)).clm_apply contDiffOn_const

/-- If `ω` is a bounded Lipschitz domain and `θ` is `C^n` (`1 ≤ n`) on `closure (ω : Set ℝ²)`,
then `y ↦ covariantTangent θ ω y α` is `C^{n - 1}` on `closure (ω : Set ℝ²)`. -/
theorem contDiffOn_covariantTangent {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {n : ℕ}
    (hn : 1 ≤ n) (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²))) (α : Fin 2) :
    ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ covariantTangent θ ω y α) (closure (ω : Set ℝ²)) :=
  contDiffOn_covariantTangent_of_uniqueDiffOn hn
    (uniqueDiffOn_closure_of_isBoundedLipschitzDomain hω) hθ α

private lemma contDiffOn_crossProd3 {m : WithTop ℕ∞} {f g : ℝ² → ℝ³} {s : Set ℝ²}
    (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s) :
    ContDiffOn ℝ m (fun y ↦ crossProd3 (f y) (g y)) s := by
  have hfn : (fun y ↦ crossProd3 (f y) (g y)) = fun y ↦ crossProd3CLM (f y) (g y) := rfl
  rw [hfn]
  exact (crossProd3CLM.contDiff.comp_contDiffOn hf).clm_apply hg

private lemma contDiffOn_covariantNormal_of_uniqueDiffOn {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {n : ℕ} (hn : 1 ≤ n)
    (huniq : UniqueDiffOn ℝ (closure (ω : Set ℝ²)))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) :
    ContDiffOn ℝ (n - 1 : ℕ) (covariantNormal θ ω) (closure (ω : Set ℝ²)) := by
  have hcross := contDiffOn_crossProd3
    (contDiffOn_covariantTangent_of_uniqueDiffOn hn huniq hθ 0)
    (contDiffOn_covariantTangent_of_uniqueDiffOn hn huniq hθ 1)
  have hne : ∀ y ∈ closure (ω : Set ℝ²),
      crossProd3 (covariantTangent θ ω y 0) (covariantTangent θ ω y 1) ≠ 0 := fun y hy ↦
    (crossProd3_covariantTangent_ne_zero_iff θ ω y).mpr
      ((isImmersionOn_closure_iff θ ω).mp himm y hy)
  exact ((hcross.norm ℝ hne).inv fun y hy ↦ norm_ne_zero_iff.mpr (hne y hy)).smul hcross

/-- If `ω` is a bounded Lipschitz domain and `θ` is a `C^n` (`1 ≤ n`) immersion on
`closure (ω : Set ℝ²)`, then `covariantNormal θ ω` is `C^{n - 1}` on `closure (ω : Set ℝ²)`. -/
theorem contDiffOn_covariantNormal {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {n : ℕ}
    (hn : 1 ≤ n) (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) :
    ContDiffOn ℝ (n - 1 : ℕ) (covariantNormal θ ω) (closure (ω : Set ℝ²)) :=
  contDiffOn_covariantNormal_of_uniqueDiffOn hn
    (uniqueDiffOn_closure_of_isBoundedLipschitzDomain hω) hθ himm

private lemma contDiffOn_firstFundFormWithin_apply_of_uniqueDiffOn {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {n : ℕ} (hn : 1 ≤ n)
    (huniq : UniqueDiffOn ℝ (closure (ω : Set ℝ²)))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²))) (α β : Fin 2) :
    ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ firstFundFormWithin θ ω y α β)
      (closure (ω : Set ℝ²)) :=
  (contDiffOn_covariantTangent_of_uniqueDiffOn hn huniq hθ α).inner ℝ
    (contDiffOn_covariantTangent_of_uniqueDiffOn hn huniq hθ β)

private lemma contDiffOn_det_firstFundFormWithin_of_uniqueDiffOn {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {n : ℕ} (hn : 1 ≤ n)
    (huniq : UniqueDiffOn ℝ (closure (ω : Set ℝ²)))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²))) :
    ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ (firstFundFormWithin θ ω y).det)
      (closure (ω : Set ℝ²)) := by
  have hg := contDiffOn_firstFundFormWithin_apply_of_uniqueDiffOn hn huniq hθ
  have hfun : (fun y ↦ (firstFundFormWithin θ ω y).det) =
      fun y ↦ firstFundFormWithin θ ω y 0 0 * firstFundFormWithin θ ω y 1 1 -
        firstFundFormWithin θ ω y 0 1 * firstFundFormWithin θ ω y 1 0 :=
    funext fun y ↦ Matrix.det_fin_two _
  rw [hfun]
  exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))

private lemma contDiffOn_invFirstFundFormWithin_apply_of_uniqueDiffOn {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {n : ℕ} (hn : 1 ≤ n)
    (huniq : UniqueDiffOn ℝ (closure (ω : Set ℝ²)))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (α β : Fin 2) :
    ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ invFirstFundFormWithin θ ω y α β)
      (closure (ω : Set ℝ²)) := by
  have hg := contDiffOn_firstFundFormWithin_apply_of_uniqueDiffOn hn huniq hθ
  have hdet := contDiffOn_det_firstFundFormWithin_of_uniqueDiffOn hn huniq hθ
  have hdet_ne : ∀ y ∈ closure (ω : Set ℝ²), (firstFundFormWithin θ ω y).det ≠ 0 := fun y hy ↦
    ((firstFundFormWithin_det_pos_iff θ ω y).mpr
      ((isImmersionOn_closure_iff θ ω).mp himm y hy)).ne'
  have hadj : ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ (firstFundFormWithin θ ω y).adjugate α β)
      (closure (ω : Set ℝ²)) := by
    have hadj_eq : (fun y ↦ (firstFundFormWithin θ ω y).adjugate α β) =
        fun y ↦
          if α = 0 ∧ β = 0 then firstFundFormWithin θ ω y 1 1
          else if α = 0 ∧ β = 1 then -firstFundFormWithin θ ω y 0 1
          else if α = 1 ∧ β = 0 then -firstFundFormWithin θ ω y 1 0
          else firstFundFormWithin θ ω y 0 0 := by
      funext y
      fin_cases α <;> fin_cases β <;>
        simp [Matrix.adjugate_apply, Matrix.det_fin_two, Matrix.updateRow_apply]
    rw [hadj_eq]
    fin_cases α <;> fin_cases β <;> dsimp only [Fin.isValue] <;>
      first | exact hg _ _ | exact (hg _ _).neg
  exact ((hdet.inv hdet_ne).mul hadj).congr fun y _ ↦ by
    change invFirstFundFormWithin θ ω y α β =
      (firstFundFormWithin θ ω y).det⁻¹ * (firstFundFormWithin θ ω y).adjugate α β
    rw [invFirstFundFormWithin_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]

/-- Entrywise `ContDiffOn ℝ (n - 1)` regularity of `invFirstFundFormWithin` on
`closure (ω : Set ℝ²)`. -/
theorem contDiffOn_invFirstFundFormWithin_apply {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {n : ℕ} (hn : 1 ≤ n) (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (α β : Fin 2) :
    ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ invFirstFundFormWithin θ ω y α β)
      (closure (ω : Set ℝ²)) :=
  contDiffOn_invFirstFundFormWithin_apply_of_uniqueDiffOn hn
    (uniqueDiffOn_closure_of_isBoundedLipschitzDomain hω) hθ himm α β

/-- `ContDiffOn ℝ (n - 1)` regularity of `areaElementWithin` on `closure (ω : Set ℝ²)`. -/
theorem contDiffOn_areaElementWithin {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {n : ℕ}
    (hn : 1 ≤ n) (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) :
    ContDiffOn ℝ (n - 1 : ℕ) (areaElementWithin θ ω) (closure (ω : Set ℝ²)) := by
  have hdet := contDiffOn_det_firstFundFormWithin_of_uniqueDiffOn hn
    (uniqueDiffOn_closure_of_isBoundedLipschitzDomain hω) hθ
  exact hdet.sqrt fun y hy ↦ ((firstFundFormWithin_det_pos_iff θ ω y).mpr
    ((isImmersionOn_closure_iff θ ω).mp himm y hy)).ne'

private lemma contDiffOn_contravariantTangent_of_uniqueDiffOn {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {n : ℕ} (hn : 1 ≤ n)
    (huniq : UniqueDiffOn ℝ (closure (ω : Set ℝ²)))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (α : Fin 2) :
    ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ contravariantTangent θ ω y α)
      (closure (ω : Set ℝ²)) := by
  have hinv := contDiffOn_invFirstFundFormWithin_apply_of_uniqueDiffOn hn huniq hθ himm α
  have hcov := contDiffOn_covariantTangent_of_uniqueDiffOn hn huniq hθ
  have hfun : (fun y ↦ contravariantTangent θ ω y α) =
      fun y ↦ invFirstFundFormWithin θ ω y α 0 • covariantTangent θ ω y 0 +
        invFirstFundFormWithin θ ω y α 1 • covariantTangent θ ω y 1 := by
    funext y; rw [contravariantTangent_def, Fin.sum_univ_two]
  rw [hfun]
  exact ((hinv 0).smul (hcov 0)).add ((hinv 1).smul (hcov 1))

/-- If `ω` is a bounded Lipschitz domain and `θ` is a `C^n` (`1 ≤ n`) immersion on
`closure (ω : Set ℝ²)`, then `contravariantBasis θ ω` is `C^{n - 1}` on `closure (ω : Set ℝ²)`. -/
theorem contDiffOn_contravariantBasis {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {n : ℕ}
    (hn : 1 ≤ n) (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) :
    ContDiffOn ℝ (n - 1 : ℕ) (contravariantBasis θ ω) (closure (ω : Set ℝ²)) := by
  have huniq := uniqueDiffOn_closure_of_isBoundedLipschitzDomain hω
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiffOn_contravariantTangent_of_uniqueDiffOn hn huniq hθ himm 0
  · exact contDiffOn_contravariantTangent_of_uniqueDiffOn hn huniq hθ himm 1
  · exact contDiffOn_covariantNormal_of_uniqueDiffOn hn huniq hθ himm

/-- Continuity of `covariantTangent`, `covariantNormal`, and `contravariantBasis` on
`closure (ω : Set ℝ²)` under `C^n` (`1 ≤ n`) immersion assumptions. -/
theorem continuousOn_frame_of_contDiffOn {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {n : ℕ} (hn : 1 ≤ n) (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) :
    (∀ α : Fin 2, ContinuousOn (fun y ↦ covariantTangent θ ω y α) (closure (ω : Set ℝ²))) ∧
      ContinuousOn (covariantNormal θ ω) (closure (ω : Set ℝ²)) ∧
      ContinuousOn (contravariantBasis θ ω) (closure (ω : Set ℝ²)) :=
  ⟨fun α ↦ (contDiffOn_covariantTangent hn hω hθ α).continuousOn,
    (contDiffOn_covariantNormal hn hω hθ himm).continuousOn,
    (contDiffOn_contravariantBasis hn hω hθ himm).continuousOn⟩

/-- When `θ` is a `C^3` immersion on `closure (ω : Set ℝ²)`, the frame fields are `C^2` on the
open interior `(ω : Set ℝ²)`. -/
theorem contDiffOn_two_frame_opens_of_three {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 3 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) :
    (∀ α : Fin 2, ContDiffOn ℝ 2 (fun y ↦ covariantTangent θ ω y α) (ω : Set ℝ²)) ∧
      ContDiffOn ℝ 2 (covariantNormal θ ω) (ω : Set ℝ²) ∧
      ContDiffOn ℝ 2 (contravariantBasis θ ω) (ω : Set ℝ²) :=
  ⟨fun α ↦ (contDiffOn_covariantTangent (n := 3) (by omega) hω hθ α).mono subset_closure,
    (contDiffOn_covariantNormal (n := 3) (by omega) hω hθ himm).mono subset_closure,
    (contDiffOn_contravariantBasis (n := 3) (by omega) hω hθ himm).mono subset_closure⟩

/-- **Compact interior Lipschitz bounds**: if `θ` is a `C^n` (`2 ≤ n`) immersion on
`closure (ω : Set ℝ²)` for a bounded Lipschitz domain `ω`, then on any compact interior subset
`K ⊆ (ω : Set ℝ²)`, both `θ` and `contravariantBasis θ ω · i` admit uniform Lipschitz bounds
on every convex subset `B ⊆ K`. -/
theorem exists_lipschitz_bound_on_compact_subset {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {n : ℕ} (hn : 2 ≤ n)
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²)))
    {K : Set ℝ²} (hK : IsCompact K) (hKω : K ⊆ (ω : Set ℝ²)) :
    ∃ Lθ L_a : ℝ, 0 ≤ Lθ ∧ 0 ≤ L_a ∧
      ∀ B : Set ℝ², Convex ℝ B → B ⊆ K → ∀ y ∈ B, ∀ z ∈ B,
        ‖θ y - θ z‖ ≤ Lθ * ‖y - z‖ ∧
        ∀ i : Fin 3, ‖contravariantBasis θ ω y i - contravariantBasis θ ω z i‖ ≤ L_a * ‖y - z‖ := by
  have hθ_ω : ContDiffOn ℝ n θ (ω : Set ℝ²) := hθ.mono subset_closure
  have hn1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ n)
  have hθ_diff : ∀ x ∈ (ω : Set ℝ²), DifferentiableAt ℝ θ x := fun x hx ↦
    (hθ_ω.differentiableOn (by exact_mod_cast (by omega : n ≠ 0)) x hx).differentiableAt
      (ω.isOpen.mem_nhds hx)
  have hθ_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ θ x‖) (ω : Set ℝ²) :=
    (hθ_ω.continuousOn_fderiv_of_isOpen ω.isOpen hn1).norm
  obtain ⟨Cθ, hCθ⟩ := hK.exists_bound_of_continuousOn (hθ_cont.mono hKω)
  have ha_cd : ContDiffOn ℝ (n - 1 : ℕ) (contravariantBasis θ ω) (ω : Set ℝ²) :=
    (contDiffOn_contravariantBasis (by omega) hω hθ himm).mono subset_closure
  have hm1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n - 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 1 ≤ n - 1)
  have ha_i_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun y ↦ contravariantBasis θ ω y i) (ω : Set ℝ²) :=
    fun i ↦ ((contDiffOn_pi.mp ha_cd) i).of_le hm1
  have ha_diff : ∀ i : Fin 3, ∀ x ∈ (ω : Set ℝ²),
      DifferentiableAt ℝ (fun y ↦ contravariantBasis θ ω y i) x := fun i x hx ↦
    ((ha_i_cd i).differentiableOn one_ne_zero x hx).differentiableAt (ω.isOpen.mem_nhds hx)
  have ha_cont : ∀ i : Fin 3,
      ContinuousOn (fun x ↦ ‖fderiv ℝ (fun y ↦ contravariantBasis θ ω y i) x‖) (ω : Set ℝ²) :=
    fun i ↦ ((ha_i_cd i).continuousOn_fderiv_of_isOpen ω.isOpen le_rfl).norm
  choose Ca hCa using fun i : Fin 3 ↦ hK.exists_bound_of_continuousOn ((ha_cont i).mono hKω)
  let Lθ : ℝ := max Cθ 0
  let L_a : ℝ := max 0 (max (Ca 0) (max (Ca 1) (Ca 2)))
  refine ⟨Lθ, L_a, le_max_right _ _, le_max_left _ _, fun B hBconv hBK y hy z hz ↦ ?_⟩
  have hθ_bd : ∀ x ∈ B, ‖fderiv ℝ θ x‖ ≤ Lθ := fun x hx ↦
    (le_abs_self _).trans ((hCθ x (hBK hx)).trans (le_max_left _ _))
  have ha_bd : ∀ i : Fin 3, ∀ x ∈ B,
      ‖fderiv ℝ (fun w ↦ contravariantBasis θ ω w i) x‖ ≤ L_a := by
    intro i x hx
    have hxi : ‖fderiv ℝ (fun w ↦ contravariantBasis θ ω w i) x‖ ≤ Ca i :=
      (le_abs_self _).trans (hCa i x (hBK hx))
    refine hxi.trans ?_
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  exact ⟨hBconv.norm_image_sub_le_of_norm_fderiv_le (fun x hx ↦ hθ_diff x (hKω (hBK hx)))
      hθ_bd hz hy,
    fun i ↦ hBconv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ ha_diff i x (hKω (hBK hx))) (ha_bd i) hz hy⟩

/-- Any function `f : E → ℝ` that is continuous and strictly positive on the closure of a bounded
subset `s` of a proper metric space attains a strictly positive uniform lower bound `c > 0` on
`closure s` (taking `c = 1` when `closure s = ∅`). -/
theorem exists_pos_le_of_forall_pos_on_closure {E : Type*} [MetricSpace E] [ProperSpace E]
    {s : Set E} {f : E → ℝ} (hs : Bornology.IsBounded s) (hf : ContinuousOn f (closure s))
    (hpos : ∀ y ∈ closure s, 0 < f y) :
    ∃ c > 0, ∀ y ∈ closure s, c ≤ f y := by
  by_cases hne : (closure s).Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := hs.isCompact_closure.exists_isMinOn hne hf
    exact ⟨f y₀, hpos y₀ hy₀, fun y hy ↦ hmin hy⟩
  · exact ⟨1, one_pos, fun y hy ↦ (hne ⟨y, hy⟩).elim⟩

end RegularityAndBounds

/-! ### 4. Second-order shell tensors for Problem $\mathcal{P}_M(\omega)$ -/

section SecondOrderShellTensors

/-- Within-closure second coordinate derivative `∂_α ∂_β θ(y)` on `closure (ω : Set ℝ²)`. -/
def paramSecondDerivWithin (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (α β : Fin 2) : ℝ³ :=
  fderivWithin ℝ (fun z ↦ covariantTangent θ ω z β) (closure (ω : Set ℝ²)) y
    (EuclideanSpace.single α 1)

theorem paramSecondDerivWithin_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (α β : Fin 2) :
    paramSecondDerivWithin θ ω y α β =
      fderivWithin ℝ (fun z ↦ covariantTangent θ ω z β) (closure (ω : Set ℝ²)) y
        (EuclideanSpace.single α 1) := rfl

/-- At an interior point `y ∈ ω`, `paramSecondDerivWithin θ ω y α β` coincides with
`ParametricSurface.paramSecondDeriv θ y α β`. -/
theorem paramSecondDerivWithin_eq_paramSecondDeriv_of_mem {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²} (hy : y ∈ ω) (α β : Fin 2) :
    paramSecondDerivWithin θ ω y α β = ParametricSurface.paramSecondDeriv θ y α β := by
  have hω_nhds : (ω : Set ℝ²) ∈ 𝓝 y := ω.isOpen.mem_nhds hy
  have hcl_nhds : closure (ω : Set ℝ²) ∈ 𝓝 y := mem_of_superset hω_nhds subset_closure
  have hev : (fun z ↦ covariantTangent θ ω z β) =ᶠ[𝓝 y]
      fun z ↦ ParametricSurface.paramTangent θ z β :=
    eventually_of_mem hω_nhds fun z hz ↦ covariantTangent_eq_paramTangent_of_mem hz β
  rw [paramSecondDerivWithin_def, fderivWithin_of_mem_nhds hcl_nhds, hev.fderiv_eq,
    ParametricSurface.paramSecondDeriv_def]

/-- When `ω` is a bounded Lipschitz domain and `θ` is `C^n` (`2 ≤ n`) on `closure (ω : Set ℝ²)`,
`paramSecondDerivWithin θ ω · α β` is `C^{n - 2}` on `closure (ω : Set ℝ²)`. -/
theorem contDiffOn_paramSecondDerivWithin {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {n : ℕ} (hn : 2 ≤ n) (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²))) (α β : Fin 2) :
    ContDiffOn ℝ (n - 2 : ℕ) (fun y ↦ paramSecondDerivWithin θ ω y α β)
      (closure (ω : Set ℝ²)) := by
  have huniq := uniqueDiffOn_closure_of_isBoundedLipschitzDomain hω
  have ht := contDiffOn_covariantTangent (by omega) hω hθ β
  have hm : ((n - 2 : ℕ) : WithTop ℕ∞) + 1 ≤ ((n - 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n - 1)).le
  exact (ht.fderivWithin huniq hm).clm_apply contDiffOn_const

/-- Schwarz symmetry of `paramSecondDerivWithin` on `closure (ω : Set ℝ²)` when `ω` is a bounded
Lipschitz domain and `θ` is `C^2` on `closure (ω : Set ℝ²)`. -/
theorem paramSecondDerivWithin_comm {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²))) {y : ℝ²}
    (hy : y ∈ closure (ω : Set ℝ²)) (α β : Fin 2) :
    paramSecondDerivWithin θ ω y α β = paramSecondDerivWithin θ ω y β α := by
  have huniq := uniqueDiffOn_closure_of_isBoundedLipschitzDomain hω
  have hcl_int : closure (ω : Set ℝ²) ⊆ closure (interior (closure (ω : Set ℝ²))) :=
    closure_mono (interior_maximal subset_closure ω.isOpen)
  have hsymm : IsSymmSndFDerivWithinAt ℝ θ (closure (ω : Set ℝ²)) y :=
    (hθ y hy).isSymmSndFDerivWithinAt (by simp) huniq (hcl_int hy) hy
  have hf_eq : ∀ γ δ : Fin 2,
      paramSecondDerivWithin θ ω y δ γ =
        fderivWithin ℝ (fderivWithin ℝ θ (closure (ω : Set ℝ²))) (closure (ω : Set ℝ²)) y
          (EuclideanSpace.single δ 1) (EuclideanSpace.single γ 1) := by
    intro γ δ
    have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ θ (closure (ω : Set ℝ²)))
        (closure (ω : Set ℝ²)) y :=
      (hθ.fderivWithin huniq (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero y hy
    rw [paramSecondDerivWithin_def]
    have hfun : (fun z ↦ covariantTangent θ ω z γ) =
        fun z ↦ fderivWithin ℝ θ (closure (ω : Set ℝ²)) z (EuclideanSpace.single γ 1) := rfl
    rw [hfun, fderivWithin_clm_apply (huniq y hy) hdiff (differentiableWithinAt_const _),
      fderivWithin_const_apply]
    simp [ContinuousLinearMap.flip_apply]
  rw [hf_eq β α, hf_eq α β]
  exact hsymm.eq _ _

/-- The within-closure second fundamental form `b_{αβ}(y) := ⟪∂_α ∂_β θ(y), a_3(y)⟫_ℝ` on
`closure (ω : Set ℝ²)`. -/
def secondFundFormWithin (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ ⟪paramSecondDerivWithin θ ω y α β, covariantNormal θ ω y⟫_ℝ

theorem secondFundFormWithin_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) :
    secondFundFormWithin θ ω y =
      Matrix.of fun α β ↦ ⟪paramSecondDerivWithin θ ω y α β, covariantNormal θ ω y⟫_ℝ := rfl

@[simp]
theorem secondFundFormWithin_apply (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (α β : Fin 2) :
    secondFundFormWithin θ ω y α β =
      ⟪paramSecondDerivWithin θ ω y α β, covariantNormal θ ω y⟫_ℝ := rfl

/-- At an interior point `y ∈ ω`, `secondFundFormWithin θ ω y` agrees with
`ParametricSurface.secondFundFormMat θ y`. -/
theorem secondFundFormWithin_eq_secondFundFormMat_of_mem {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²} (hy : y ∈ ω) :
    secondFundFormWithin θ ω y = ParametricSurface.secondFundFormMat θ y := by
  ext α β
  rw [secondFundFormWithin_apply, ParametricSurface.secondFundFormMat_apply,
    paramSecondDerivWithin_eq_paramSecondDeriv_of_mem hy α β,
    covariantNormal_eq_unitNormal_of_mem hy]

theorem secondFundFormWithin_isSymm {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²))) {y : ℝ²}
    (hy : y ∈ closure (ω : Set ℝ²)) :
    (secondFundFormWithin θ ω y).IsSymm := by
  ext α β; simp [paramSecondDerivWithin_comm hω hθ hy]

/-- `ContDiffOn ℝ (n - 2)` regularity of `secondFundFormWithin θ ω · α β` on
`closure (ω : Set ℝ²)` for a `C^n` (`2 ≤ n`) immersion. -/
theorem contDiffOn_secondFundFormWithin_apply {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {n : ℕ} (hn : 2 ≤ n) (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (α β : Fin 2) :
    ContDiffOn ℝ (n - 2 : ℕ) (fun y ↦ secondFundFormWithin θ ω y α β)
      (closure (ω : Set ℝ²)) :=
  (contDiffOn_paramSecondDerivWithin hn hω hθ α β).inner ℝ
    ((contDiffOn_covariantNormal (by omega) hω hθ himm).of_le
      (by exact_mod_cast (by omega : n - 2 ≤ n - 1)))

/-- Continuity of `secondFundFormWithin θ ω · α β` on `closure (ω : Set ℝ²)` under `C^2`
immersion hypotheses. -/
theorem continuousOn_secondFundFormWithin_apply {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (α β : Fin 2) :
    ContinuousOn (fun y ↦ secondFundFormWithin θ ω y α β) (closure (ω : Set ℝ²)) :=
  (contDiffOn_secondFundFormWithin_apply le_rfl hω hθ himm α β).continuousOn

/-- Within-closure Christoffel symbols of the second kind
`Γ^σ_{αβ}(y) := ∑_τ a^{στ}(y) ⟪∂_α ∂_β θ(y), a_τ(y)⟫_ℝ` on `closure (ω : Set ℝ²)`. -/
def christoffelSecondWithin (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (σ α β : Fin 2) : ℝ :=
  ∑ τ : Fin 2, invFirstFundFormWithin θ ω y σ τ *
    ⟪paramSecondDerivWithin θ ω y α β, covariantTangent θ ω y τ⟫_ℝ

theorem christoffelSecondWithin_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²)
    (σ α β : Fin 2) :
    christoffelSecondWithin θ ω y σ α β =
      ∑ τ : Fin 2, invFirstFundFormWithin θ ω y σ τ *
        ⟪paramSecondDerivWithin θ ω y α β, covariantTangent θ ω y τ⟫_ℝ := rfl

theorem christoffelSecondWithin_eq_inner_contravariantTangent (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) (σ α β : Fin 2) :
    christoffelSecondWithin θ ω y σ α β =
      ⟪paramSecondDerivWithin θ ω y α β, contravariantTangent θ ω y σ⟫_ℝ := by
  simp [christoffelSecondWithin_def, contravariantTangent_def, Fin.sum_univ_two,
    inner_add_right, real_inner_smul_right]

/-- At an interior point `y ∈ ω`, `christoffelSecondWithin θ ω y σ α β` agrees with
`ParametricSurface.christoffelSecond θ y σ α β`. -/
theorem christoffelSecondWithin_eq_christoffelSecond_of_mem {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²} (hy : y ∈ ω) (σ α β : Fin 2) :
    christoffelSecondWithin θ ω y σ α β = ParametricSurface.christoffelSecond θ y σ α β := by
  rw [christoffelSecondWithin_def, ParametricSurface.christoffelSecond_def]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [invFirstFundFormWithin_eq_invFirstFundForm_of_mem hy,
    ParametricSurface.christoffelFirst_def,
    paramSecondDerivWithin_eq_paramSecondDeriv_of_mem hy α β,
    covariantTangent_eq_paramTangent_of_mem hy τ]

theorem christoffelSecondWithin_comm {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²))) {y : ℝ²}
    (hy : y ∈ closure (ω : Set ℝ²)) (σ α β : Fin 2) :
    christoffelSecondWithin θ ω y σ α β = christoffelSecondWithin θ ω y σ β α := by
  simp only [christoffelSecondWithin_def, paramSecondDerivWithin_comm hω hθ hy α β]

/-- `ContDiffOn ℝ (n - 2)` regularity of `christoffelSecondWithin θ ω · σ α β` on
`closure (ω : Set ℝ²)` for a `C^n` (`2 ≤ n`) immersion. -/
theorem contDiffOn_christoffelSecondWithin {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {n : ℕ} (hn : 2 ≤ n) (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (σ α β : Fin 2) :
    ContDiffOn ℝ (n - 2 : ℕ) (fun y ↦ christoffelSecondWithin θ ω y σ α β)
      (closure (ω : Set ℝ²)) := by
  have ha := (contDiffOn_contravariantTangent_of_uniqueDiffOn (by omega)
    (uniqueDiffOn_closure_of_isBoundedLipschitzDomain hω) hθ himm σ).of_le
      (m := ((n - 2 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast (by omega : n - 2 ≤ n - 1))
  have heq : (fun y ↦ christoffelSecondWithin θ ω y σ α β) =
      fun y ↦ ⟪paramSecondDerivWithin θ ω y α β, contravariantTangent θ ω y σ⟫_ℝ :=
    funext fun y ↦ christoffelSecondWithin_eq_inner_contravariantTangent θ ω y σ α β
  rw [heq]
  exact (contDiffOn_paramSecondDerivWithin hn hω hθ α β).inner ℝ ha

/-- Continuity of `christoffelSecondWithin θ ω · σ α β` on `closure (ω : Set ℝ²)` under `C^2`
immersion hypotheses. -/
theorem continuousOn_christoffelSecondWithin {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (σ α β : Fin 2) :
    ContinuousOn (fun y ↦ christoffelSecondWithin θ ω y σ α β) (closure (ω : Set ℝ²)) :=
  (contDiffOn_christoffelSecondWithin le_rfl hω hθ himm σ α β).continuousOn

/-- Ciarlet's isotropic two-dimensional membrane shell elasticity tensor
`a^{αβστ}(y) := (4 λ μ / (λ + 2 μ)) a^{αβ} a^{στ} + 2 μ (a^{ασ} a^{βτ} + a^{ατ} a^{βσ})`. -/
def shellElasticityTensor (lam mu : ℝ) (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (y : ℝ²) (α β σ τ : Fin 2) : ℝ :=
  (4 * lam * mu / (lam + 2 * mu)) *
      invFirstFundFormWithin θ ω y α β * invFirstFundFormWithin θ ω y σ τ +
    2 * mu * (invFirstFundFormWithin θ ω y α σ * invFirstFundFormWithin θ ω y β τ +
      invFirstFundFormWithin θ ω y α τ * invFirstFundFormWithin θ ω y β σ)

theorem shellElasticityTensor_def (lam mu : ℝ) (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) (α β σ τ : Fin 2) :
    shellElasticityTensor lam mu θ ω y α β σ τ =
      (4 * lam * mu / (lam + 2 * mu)) *
          invFirstFundFormWithin θ ω y α β * invFirstFundFormWithin θ ω y σ τ +
        2 * mu * (invFirstFundFormWithin θ ω y α σ * invFirstFundFormWithin θ ω y β τ +
          invFirstFundFormWithin θ ω y α τ * invFirstFundFormWithin θ ω y β σ) := rfl

theorem shellElasticityTensor_symm_fst (lam mu : ℝ) (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) (α β σ τ : Fin 2) :
    shellElasticityTensor lam mu θ ω y α β σ τ =
      shellElasticityTensor lam mu θ ω y β α σ τ := by
  have hsym := Matrix.IsSymm.ext_iff.mp (invFirstFundFormWithin_isSymm θ ω y)
  simp only [shellElasticityTensor_def, hsym α β]; ring
theorem shellElasticityTensor_symm_snd (lam mu : ℝ) (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) (α β σ τ : Fin 2) :
    shellElasticityTensor lam mu θ ω y α β σ τ =
      shellElasticityTensor lam mu θ ω y α β τ σ := by
  have hsym := Matrix.IsSymm.ext_iff.mp (invFirstFundFormWithin_isSymm θ ω y)
  simp only [shellElasticityTensor_def, hsym σ τ]; ring
theorem shellElasticityTensor_symm_swap (lam mu : ℝ) (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (y : ℝ²) (α β σ τ : Fin 2) :
    shellElasticityTensor lam mu θ ω y α β σ τ =
      shellElasticityTensor lam mu θ ω y σ τ α β := by
  have hsym := Matrix.IsSymm.ext_iff.mp (invFirstFundFormWithin_isSymm θ ω y)
  rw [shellElasticityTensor_def, shellElasticityTensor_def, hsym α σ, hsym β τ, hsym β σ,
    hsym α τ]
  ring

/-- When `0 ≤ lam` and `0 < mu`, the Lamé denominator `lam + 2 * mu` is strictly positive and
the bulk coefficient `4 * lam * mu / (lam + 2 * mu)` is nonnegative. -/
theorem shellElasticityTensor_coeff_nonneg {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    0 < lam + 2 * mu ∧ 0 ≤ 4 * lam * mu / (lam + 2 * mu) := by
  have hden : 0 < lam + 2 * mu := by linarith
  exact ⟨hden, div_nonneg (by positivity) hden.le⟩

private theorem inner_contravariantTangent_self {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {y : ℝ²} (hli : LinearIndependent ℝ (covariantTangent θ ω y)) (α β : Fin 2) :
    ⟪contravariantTangent θ ω y α, contravariantTangent θ ω y β⟫_ℝ =
      invFirstFundFormWithin θ ω y α β := by
  have hdual : ∀ γ δ : Fin 2,
      ⟪covariantTangent θ ω y γ, contravariantTangent θ ω y δ⟫_ℝ = if γ = δ then 1 else 0 := by
    intro γ δ
    rw [real_inner_comm]
    simpa [eq_comm] using inner_contravariantBasis_covariantBasis hli δ.castSucc γ.castSucc
  calc ⟪contravariantTangent θ ω y α, contravariantTangent θ ω y β⟫_ℝ
    _ = ∑ γ : Fin 2, invFirstFundFormWithin θ ω y α γ *
          ⟪covariantTangent θ ω y γ, contravariantTangent θ ω y β⟫_ℝ := by
        simp [contravariantTangent_def, Fin.sum_univ_two, inner_add_left, real_inner_smul_left]
    _ = invFirstFundFormWithin θ ω y α β := by simp [hdual]

/-- **Strict positive definiteness of Ciarlet's membrane elasticity tensor**: at any regular point
(`LinearIndependent ℝ (covariantTangent θ ω y)`), when `0 ≤ lam` and `0 < mu`, the quadratic
form `∑ α β σ τ, a^{αβστ}(y) E_{αβ} E_{στ}` is strictly positive on every nonzero symmetric
`2 × 2` matrix `E`. -/
theorem shellElasticityTensor_quad_pos {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {y : ℝ²}
    (hli : LinearIndependent ℝ (covariantTangent θ ω y)) {E : Matrix (Fin 2) (Fin 2) ℝ}
    (hEsymm : E.IsSymm) (hE0 : E ≠ 0) :
    0 < ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      shellElasticityTensor lam mu θ ω y α β σ τ * E α β * E σ τ := by
  let S : Fin 3 → Fin 3 → ℝ := fun k l ↦
    ∑ α : Fin 2, ∑ β : Fin 2,
      E α β * contravariantTangent θ ω y α k * contravariantTangent θ ω y β l
  have hinner : ∀ α σ : Fin 2,
      ∑ k : Fin 3, contravariantTangent θ ω y α k * contravariantTangent θ ω y σ k =
        invFirstFundFormWithin θ ω y α σ := fun α σ ↦ by
    have h := inner_contravariantTangent_self hli α σ
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm] using h
  have hS_sq :
      ∑ k : Fin 3, ∑ l : Fin 3, (S k l) ^ 2 =
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          invFirstFundFormWithin θ ω y α σ * invFirstFundFormWithin θ ω y β τ *
            E α β * E σ τ := by
    have h1 :
        ∑ k : Fin 3, ∑ l : Fin 3, (S k l) ^ 2 =
          ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            (∑ k : Fin 3, contravariantTangent θ ω y α k * contravariantTangent θ ω y σ k) *
              (∑ l : Fin 3, contravariantTangent θ ω y β l * contravariantTangent θ ω y τ l) *
              E α β * E σ τ := by simp only [S, sq, Fin.sum_univ_three, Fin.sum_univ_two]; ring
    rw [h1]; simp_rw [hinner]
  have hquad_eq :
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          shellElasticityTensor lam mu θ ω y α β σ τ * E α β * E σ τ =
        (4 * lam * mu / (lam + 2 * mu)) *
            (∑ α : Fin 2, ∑ β : Fin 2, invFirstFundFormWithin θ ω y α β * E α β) ^ 2 +
          4 * mu * ∑ k : Fin 3, ∑ l : Fin 3, (S k l) ^ 2 := by
    have hE_eq := Matrix.IsSymm.ext_iff.mp hEsymm
    have hsym_a := Matrix.IsSymm.ext_iff.mp (invFirstFundFormWithin_isSymm θ ω y)
    rw [hS_sq]
    simp only [shellElasticityTensor_def, Fin.sum_univ_two, hE_eq 0 1, hsym_a 0 1, sq]
    ring
  have hS_pos : 0 < ∑ k : Fin 3, ∑ l : Fin 3, (S k l) ^ 2 := by
    have horth : ∀ α ε : Fin 2,
        ∑ k : Fin 3, contravariantTangent θ ω y α k * covariantTangent θ ω y ε k =
          if α = ε then 1 else 0 := fun α ε ↦ by
      have h := inner_contravariantBasis_covariantBasis hli α.castSucc ε.castSucc
      simp only [contravariantBasis_castSucc, covariantBasis_castSucc,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h
      simpa [Fin.castSucc_inj, mul_comm] using h
    have hE_rec : ∀ γ δ : Fin 2,
        ∑ k : Fin 3, ∑ l : Fin 3,
          S k l * covariantTangent θ ω y γ k * covariantTangent θ ω y δ l = E γ δ := by
      intro γ δ
      have hsum_eq :
          ∑ k : Fin 3, ∑ l : Fin 3,
              S k l * covariantTangent θ ω y γ k * covariantTangent θ ω y δ l =
            ∑ α : Fin 2, ∑ β : Fin 2, E α β *
              (∑ k : Fin 3, contravariantTangent θ ω y α k * covariantTangent θ ω y γ k) *
              (∑ l : Fin 3, contravariantTangent θ ω y β l * covariantTangent θ ω y δ l) := by
        simp only [S, Fin.sum_univ_three, Fin.sum_univ_two]; ring
      rw [hsum_eq]; simp [horth]
    have hE_ne : ∃ γ δ : Fin 2, E γ δ ≠ 0 := by
      by_contra h; push Not at h; exact hE0 (Matrix.ext fun γ δ ↦ h γ δ)
    rcases hE_ne with ⟨γ, δ, hγδ⟩
    by_contra hle
    have hzero_sum : ∑ k : Fin 3, ∑ l : Fin 3, (S k l) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle)
        (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)
    have hS0 : ∀ k l : Fin 3, S k l = 0 := fun k l ↦ by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ sq_nonneg (S k l)).mp hzero_sum k (Finset.mem_univ k)
      have hl := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        sq_nonneg (S k l)).mp hk l (Finset.mem_univ l)
      exact sq_eq_zero_iff.mp hl
    exact hγδ (by rw [← hE_rec γ δ]; simp [hS0])
  rw [hquad_eq]
  have h1 : 0 ≤ (4 * lam * mu / (lam + 2 * mu)) *
      (∑ α : Fin 2, ∑ β : Fin 2, invFirstFundFormWithin θ ω y α β * E α β) ^ 2 :=
    mul_nonneg (shellElasticityTensor_coeff_nonneg hlam hmu).2 (sq_nonneg _)
  have h2 : 0 < 4 * mu * ∑ k : Fin 3, ∑ l : Fin 3, (S k l) ^ 2 :=
    mul_pos (by positivity) hS_pos
  linarith

/-- `ContDiffOn ℝ (n - 1)` regularity of `shellElasticityTensor lam mu θ ω · α β σ τ` on
`closure (ω : Set ℝ²)`. -/
theorem contDiffOn_shellElasticityTensor (lam mu : ℝ) {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {n : ℕ} (hn : 1 ≤ n)
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ n θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (α β σ τ : Fin 2) :
    ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ shellElasticityTensor lam mu θ ω y α β σ τ)
      (closure (ω : Set ℝ²)) := by
  have hinv := contDiffOn_invFirstFundFormWithin_apply hn hω hθ himm
  exact ((contDiffOn_const.mul (hinv α β)).mul (hinv σ τ)).add
    (contDiffOn_const.mul (((hinv α σ).mul (hinv β τ)).add ((hinv α τ).mul (hinv β σ))))

/-- Continuity of `shellElasticityTensor lam mu θ ω · α β σ τ` on `closure (ω : Set ℝ²)` under
`C^2` immersion hypotheses. -/
theorem continuousOn_shellElasticityTensor (lam mu : ℝ) {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (α β σ τ : Fin 2) :
    ContinuousOn (fun y ↦ shellElasticityTensor lam mu θ ω y α β σ τ)
      (closure (ω : Set ℝ²)) :=
  (contDiffOn_shellElasticityTensor lam mu (n := 2) (by omega) hω hθ himm α β σ τ).continuousOn

end SecondOrderShellTensors

/-! ### 5. Non-degenerate intended-domain witness -/

section Witness

/-- The open unit disc `B(0, 1) ⊆ ℝ²`. -/
def unitDisc : Set ℝ² := Metric.ball (0 : ℝ²) 1

theorem unitDisc_def : unitDisc = Metric.ball (0 : ℝ²) 1 := rfl

/-- Curved parabolic-cap parametrization `y ↦ (y₀ + 2, y₁, y₀²)` over `ℝ²`. -/
def unitDiscTiltMap (y : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![y 0 + 2, y 1, (y 0) ^ 2]

theorem unitDiscTiltMap_def (y : ℝ²) :
    unitDiscTiltMap y = WithLp.toLp 2 ![y 0 + 2, y 1, (y 0) ^ 2] := rfl

/-- The open unit disc `unitDisc ⊆ ℝ²` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_unitDisc : IsBoundedLipschitzDomain unitDisc := by
  rw [unitDisc_def]
  exact (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one
    one_pos (0 : ℝ²)).isBoundedLipschitzDomain

private lemma unitDiscTiltMap_eq_sum :
    unitDiscTiltMap = fun y : ℝ² ↦
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 y + 2) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 y •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 y *
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 y) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext y; ext k; fin_cases k <;> simp [unitDiscTiltMap_def, sq]

/-- `unitDiscTiltMap` is `C^3` on `closure unitDisc`. -/
theorem contDiffOn_unitDiscTiltMap : ContDiffOn ℝ 3 unitDiscTiltMap (closure unitDisc) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hcd : ContDiff ℝ (3 : ℕ) unitDiscTiltMap := by
    rw [unitDiscTiltMap_eq_sum]
    exact (((P0.contDiff.add contDiff_const).smul contDiff_const).add
      (P1.contDiff.smul contDiff_const)).add ((P0.contDiff.mul P0.contDiff).smul contDiff_const)
  exact hcd.contDiffOn

private lemma hasFDerivAt_unitDiscTiltMap (y : ℝ²) :
    HasFDerivAt unitDiscTiltMap
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        (((2 * y 0) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1))) y := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have h0 : HasFDerivAt (fun p ↦ (P0 p + 2) • e0) (P0.smulRight e0) y := by
    simpa using ((P0.hasFDerivAt (x := y)).fun_add (hasFDerivAt_const 2 y)).smul_const e0
  have h1 : HasFDerivAt (fun p ↦ P1 p • e1) (P1.smulRight e1) y :=
    (P1.hasFDerivAt (x := y)).smul_const e1
  have h2 : HasFDerivAt (fun p ↦ (P0 p * P0 p) • e2) (((2 * y 0) • P0).smulRight e2) y := by
    have hmul : HasFDerivAt (fun p ↦ P0 p * P0 p) ((2 * y 0) • P0) y := by
      convert (P0.hasFDerivAt (x := y)).mul (P0.hasFDerivAt (x := y)) using 1
      ext v; simp [P0]; ring
    exact hmul.smul_const e2
  rw [unitDiscTiltMap_eq_sum]
  exact (h0.fun_add h1).fun_add h2

private lemma covariantTangent_unitDiscTiltMap {y : ℝ²} (hy : y ∈ closure unitDisc) (α : Fin 2) :
    covariantTangent unitDiscTiltMap ⟨unitDisc, isOpen_ball⟩ y α =
      if α = 0 then EuclideanSpace.single (0 : Fin 3) 1 +
        (2 * y 0) • EuclideanSpace.single (2 : Fin 3) 1
      else EuclideanSpace.single (1 : Fin 3) 1 := by
  have huniq : UniqueDiffOn ℝ (closure unitDisc) :=
    uniqueDiffOn_closure_of_isBoundedLipschitzDomain isBoundedLipschitzDomain_unitDisc
  have hf := (hasFDerivAt_unitDiscTiltMap y).hasFDerivWithinAt.fderivWithin (huniq y hy)
  rw [covariantTangent_def]
  change fderivWithin ℝ unitDiscTiltMap (closure unitDisc) y (EuclideanSpace.single α 1) = _
  rw [hf]
  fin_cases α <;> ext k <;> simp

/-- `unitDiscTiltMap` is an immersion on `closure unitDisc`. -/
theorem isImmersionOn_unitDiscTiltMap : IsImmersionOn unitDiscTiltMap (closure unitDisc) := by
  let ω₀ : TopologicalSpace.Opens ℝ² := ⟨unitDisc, isOpen_ball⟩
  have himm : ∀ y ∈ closure (ω₀ : Set ℝ²),
      LinearIndependent ℝ (covariantTangent unitDiscTiltMap ω₀ y) := by
    intro y hy
    rw [← crossProd3_covariantTangent_ne_zero_iff]
    have hcross : crossProd3 (covariantTangent unitDiscTiltMap ω₀ y 0)
        (covariantTangent unitDiscTiltMap ω₀ y 1) = WithLp.toLp 2 ![-2 * y 0, 0, 1] := by
      rw [covariantTangent_unitDiscTiltMap hy 0, covariantTangent_unitDiscTiltMap hy 1,
        crossProd3_def]
      ext k; fin_cases k <;> simp [cross_apply]
    rw [hcross]
    intro hzero
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) hzero
    simp at h2
  exact himm

/-- The reference surface `unitDiscTiltMap` lies in `{x : 1 ≤ ⟪x, e₀⟫_ℝ}` on `closure unitDisc`. -/
theorem one_le_inner_unitDiscTiltMap_closure :
    ∀ y ∈ closure unitDisc,
      (1 : ℝ) ≤ ⟪unitDiscTiltMap y, EuclideanSpace.single (0 : Fin 3) 1⟫_ℝ := by
  intro y hy
  rw [unitDisc_def, closure_ball (0 : ℝ²) one_ne_zero, mem_closedBall_zero_iff] at hy
  have hy0_abs : |y 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y 0).trans hy
  have hy0_ge : -1 ≤ y 0 := (abs_le.mp hy0_abs).1
  have hinner : ⟪unitDiscTiltMap y, EuclideanSpace.single (0 : Fin 3) 1⟫_ℝ = y 0 + 2 := by
    simp [unitDiscTiltMap_def, EuclideanSpace.inner_single_right]
  rw [hinner]
  linarith

/-- At `(1 / 2, 0) ∈ unitDisc`, the covariant normal satisfies `⟪a_3, e₀⟫_ℝ < 0`. -/
theorem inner_covariantNormal_unitDiscTiltMap_lt_zero :
    ⟪covariantNormal unitDiscTiltMap ⟨unitDisc, isOpen_ball⟩ !₂[1 / 2, 0],
      EuclideanSpace.single (0 : Fin 3) 1⟫_ℝ < 0 := by
  let y : ℝ² := !₂[1 / 2, 0]
  have hy_mem : y ∈ closure unitDisc := by
    rw [unitDisc_def, closure_ball (0 : ℝ²) one_ne_zero, mem_closedBall_zero_iff,
      ← sq_le_one_iff₀ (norm_nonneg y), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [y]
  have hcross : crossProd3
      (covariantTangent unitDiscTiltMap ⟨unitDisc, isOpen_ball⟩ y 0)
      (covariantTangent unitDiscTiltMap ⟨unitDisc, isOpen_ball⟩ y 1) =
      WithLp.toLp 2 ![-1, 0, 1] := by
    rw [covariantTangent_unitDiscTiltMap hy_mem 0, covariantTangent_unitDiscTiltMap hy_mem 1,
      crossProd3_def]
    ext k; fin_cases k <;> simp [cross_apply, y]
  have hnorm_pos : 0 < ‖WithLp.toLp 2 ![-1, 0, (1 : ℝ)]‖ := by
    rw [norm_pos_iff]
    intro hzero
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) hzero
    simp at h2
  rw [covariantNormal_def]
  change ⟪‖crossProd3 (covariantTangent unitDiscTiltMap ⟨unitDisc, isOpen_ball⟩ y 0)
      (covariantTangent unitDiscTiltMap ⟨unitDisc, isOpen_ball⟩ y 1)‖⁻¹ •
    crossProd3 (covariantTangent unitDiscTiltMap ⟨unitDisc, isOpen_ball⟩ y 0)
      (covariantTangent unitDiscTiltMap ⟨unitDisc, isOpen_ball⟩ y 1),
    EuclideanSpace.single (0 : Fin 3) 1⟫_ℝ < 0
  rw [hcross, real_inner_smul_left, EuclideanSpace.inner_single_right]
  simp only [Matrix.cons_val_zero, starRingEnd_apply, star_trivial, mul_neg, mul_one, neg_lt_zero]
  exact inv_pos.mpr hnorm_pos

end Witness

end Papers.arxiv_2609_09570

end
