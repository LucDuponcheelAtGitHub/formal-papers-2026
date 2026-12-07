module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_20103.SpectralBase

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Affine-Hull Lemmas and Subspace Lebesgue Measure Theory

This module formalizes the elementary affine-hull and relative-interior lemmas of Section 7.2
together with the subspace Lebesgue measure, proper-subspace nullity, infinite measure of
full-dimensional convex cones, and polynomial determinant zero-set nullity used in Section 8.2 of
Kang & Yang (`arXiv:2602.20103v3`).

## Main declarations

- `affineSpan_eq_of_closedBall_inter_subset`, `affineSpan_eq_of_ball_inter_subset`.
- `affineSpan_inter_eq_inf_of_intrinsicInterior_inter_nonempty`,
  `coe_affineSpan_inter_eq_inter`.
- `coe_affineSpan_add`, `affineSpan_eq_toAffineSubspace_span_of_zero_mem`.
- `subspaceLebesgue`, `subspaceLebesgue_def`, `subspaceLebesgue_apply`,
  `subspaceLebesgue_eq_smul_of_linearEquiv`,
  `subspaceLebesgue_apply_eq_zero_of_proper_submodule`, `subspaceLebesgue_cone_eq_top`,
  `subspaceLebesgue_diff_eq_top_of_eq_top_of_eq_zero`,
  `subspaceLebesgue_principalSubmatrix_det_zero`.

## Source correspondence

Formalizes Section 7.2 (`lem:mdvZ-range:ri-aff-1`, `lem:mdvZ-range:ri-aff-2`,
`lem:mdvZ-range:ri-aff-3`) and Section 8.2 (`eq:mdvZ-continuity:Lebesgue-measure-L` and supporting
measure lemmas for `prop:mdvZ-continuity:measure-zero` and
`prop:mdvZ-continuity:coneC-divide-coneT`) of Kang & Yang (`arXiv:2602.20103v3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise Polynomial

/-! ### 1. Relative-interior and affine-hull lemmas (Section 7.2) -/

section AffineHullLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `S ⊆ M` contains a closed ball around `x̄ ∈ M` intersected with `M`, then
`affineSpan ℝ S = M`. -/
theorem affineSpan_eq_of_closedBall_inter_subset {M : AffineSubspace ℝ H} {S : Set H}
    (hSM : S ⊆ (M : Set H)) {xbar : H} (hxbar : xbar ∈ M) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.closedBall xbar ε ∩ (M : Set H) ⊆ S) :
    affineSpan ℝ S = M := by
  refine le_antisymm (affineSpan_le.mpr hSM) ?_
  have hxbarS : xbar ∈ S := hball ⟨Metric.mem_closedBall_self hε.le, hxbar⟩
  intro y hyM
  have hv : y - xbar ∈ M.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hyM hxbar
  by_cases h0 : y - xbar = 0
  · have hyx : y = xbar := sub_eq_zero.mp h0
    rw [hyx]
    exact subset_affineSpan ℝ S hxbarS
  · have hnorm_pos : 0 < ‖y - xbar‖ := norm_pos_iff.mpr h0
    let t : ℝ := ‖y - xbar‖ / ε
    have ht_pos : 0 < t := div_pos hnorm_pos hε
    let z : H := xbar + t⁻¹ • (y - xbar)
    have hzM : z ∈ M := by
      have hsmul : t⁻¹ • (y - xbar) ∈ M.direction := M.direction.smul_mem t⁻¹ hv
      simpa [z, vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hsmul hxbar
    have hzB : z ∈ Metric.closedBall xbar ε := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show z - xbar = t⁻¹ • (y - xbar) by simp [z], norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos ht_pos]
      dsimp [t]
      rw [inv_div]
      have : ε / ‖y - xbar‖ * ‖y - xbar‖ = ε := div_mul_cancel₀ ε hnorm_pos.ne'
      exact this.le
    have hzS : z ∈ S := hball ⟨hzB, hzM⟩
    have hy_eq : y = AffineMap.lineMap xbar z t := by
      rw [AffineMap.lineMap_apply_module]
      simp only [z]
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      module
    rw [hy_eq]
    exact AffineMap.lineMap_mem t (subset_affineSpan ℝ S hxbarS) (subset_affineSpan ℝ S hzS)

/-- Open-ball variant of `affineSpan_eq_of_closedBall_inter_subset`: if `S ⊆ M` contains
`Metric.ball x̄ ε ∩ M` for some `x̄ ∈ M` and `0 < ε`, then `affineSpan ℝ S = M`. -/
theorem affineSpan_eq_of_ball_inter_subset {M : AffineSubspace ℝ H} {S : Set H}
    (hSM : S ⊆ (M : Set H)) {xbar : H} (hxbar : xbar ∈ M) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball xbar ε ∩ (M : Set H) ⊆ S) :
    affineSpan ℝ S = M := by
  refine affineSpan_eq_of_closedBall_inter_subset hSM hxbar (half_pos hε) ?_
  intro y ⟨hyB, hyM⟩
  refine hball ⟨?_, hyM⟩
  rw [Metric.mem_ball]
  rw [Metric.mem_closedBall] at hyB
  linarith

/-- If two sets have nonempty intersection of their relative interiors, the affine hull of
their intersection equals the infimum of their affine hulls. -/
theorem affineSpan_inter_eq_inf_of_intrinsicInterior_inter_nonempty {C₁ C₂ : Set H}
    (hri : (intrinsicInterior ℝ C₁ ∩ intrinsicInterior ℝ C₂).Nonempty) :
    affineSpan ℝ (C₁ ∩ C₂) = affineSpan ℝ C₁ ⊓ affineSpan ℝ C₂ := by
  obtain ⟨xbar, hx₁, hx₂⟩ := hri
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hx₁ hx₂
  obtain ⟨hxM₁, hev₁⟩ := hx₁
  obtain ⟨hxM₂, hev₂⟩ := hx₂
  obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.eventually_nhds_iff.mp hev₁
  obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.eventually_nhds_iff.mp hev₂
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hsub : C₁ ∩ C₂ ⊆ ((affineSpan ℝ C₁ ⊓ affineSpan ℝ C₂ : AffineSubspace ℝ H) : Set H) := by
    intro y ⟨hy₁, hy₂⟩
    exact ⟨subset_affineSpan ℝ C₁ hy₁, subset_affineSpan ℝ C₂ hy₂⟩
  refine affineSpan_eq_of_ball_inter_subset hsub ⟨hxM₁, hxM₂⟩ hε ?_
  intro y ⟨hyB, hyM₁, hyM₂⟩
  rw [Metric.mem_ball] at hyB
  exact ⟨hB₁ (hyB.trans_le (min_le_left _ _)) hyM₁, hB₂ (hyB.trans_le (min_le_right _ _)) hyM₂⟩

/-- Set-carrier form of `affineSpan_inter_eq_inf_of_intrinsicInterior_inter_nonempty`. -/
theorem coe_affineSpan_inter_eq_inter {C₁ C₂ : Set H}
    (hri : (intrinsicInterior ℝ C₁ ∩ intrinsicInterior ℝ C₂).Nonempty) :
    (affineSpan ℝ (C₁ ∩ C₂) : Set H) = (affineSpan ℝ C₁ : Set H) ∩ (affineSpan ℝ C₂ : Set H) := by
  rw [affineSpan_inter_eq_inf_of_intrinsicInterior_inter_nonempty hri]
  rfl

end AffineHullLemmas

section AffineHullAdd

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

private lemma affineSpan_add_subset_add (C₁ C₂ : Set H) :
    (affineSpan ℝ (C₁ + C₂) : Set H) ⊆ (affineSpan ℝ C₁ : Set H) + (affineSpan ℝ C₂ : Set H) := by
  rcases C₁.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  rcases C₂.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  let A : AffineSubspace ℝ H :=
    { carrier := (affineSpan ℝ C₁ : Set H) + (affineSpan ℝ C₂ : Set H)
      smul_vsub_vadd_mem' := by
        intro c p₁ p₂ p₃ hp₁ hp₂ hp₃
        rcases hp₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
        rcases hp₂ with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
        rcases hp₃ with ⟨u₃, hu₃, v₃, hv₃, rfl⟩
        refine ⟨c • (u₁ -ᵥ u₂) +ᵥ u₃,
          (affineSpan ℝ C₁).smul_vsub_vadd_mem c hu₁ hu₂ hu₃,
          c • (v₁ -ᵥ v₂) +ᵥ v₃,
          (affineSpan ℝ C₂).smul_vsub_vadd_mem c hv₁ hv₂ hv₃, ?_⟩
        simp only [vsub_eq_sub, vadd_eq_add]
        module }
  have hle : affineSpan ℝ (C₁ + C₂) ≤ A := by
    rw [affineSpan_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, subset_affineSpan ℝ C₁ hx, y, subset_affineSpan ℝ C₂ hy, rfl⟩
  exact hle

/-- The affine hull of a Minkowski sum equals the Minkowski sum of the affine hulls:
`affineSpan ℝ (C₁ + C₂) = affineSpan ℝ C₁ + affineSpan ℝ C₂`. -/
theorem coe_affineSpan_add (C₁ C₂ : Set H) :
    (affineSpan ℝ (C₁ + C₂) : Set H) = (affineSpan ℝ C₁ : Set H) + (affineSpan ℝ C₂ : Set H) := by
  refine Subset.antisymm (affineSpan_add_subset_add C₁ C₂) ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have hu' : u ∈ affineSpan ℝ (Set.range (Subtype.val : C₁ → H)) := by
    simpa [Subtype.range_coe] using hu
  have hv' : v ∈ affineSpan ℝ (Set.range (Subtype.val : C₂ → H)) := by
    simpa [Subtype.range_coe] using hv
  obtain ⟨s₁, w₁, hw₁, rfl⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ H).mp hu'
  obtain ⟨s₂, w₂, hw₂, rfl⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ H).mp hv'
  let p : C₁ × C₂ → H := fun q ↦ q.1.1 + q.2.1
  let w : C₁ × C₂ → ℝ := fun q ↦ w₁ q.1 * w₂ q.2
  have hw_sum : ∑ q ∈ s₁ ×ˢ s₂, w q = 1 := by
    rw [Finset.sum_product]
    simp_rw [w, ← Finset.mul_sum, hw₂, mul_one]
    exact hw₁
  have hcomb : (s₁ ×ˢ s₂).affineCombination ℝ p w =
      s₁.affineCombination ℝ (Subtype.val : C₁ → H) w₁ +
      s₂.affineCombination ℝ (Subtype.val : C₂ → H) w₂ := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
    rw [Finset.sum_product]
    simp_rw [p, w, smul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum, hw₂, mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.sum_mul, hw₁, one_mul]
  have hmem : (s₁ ×ˢ s₂).affineCombination ℝ p w ∈ affineSpan ℝ (Set.range p) :=
    affineCombination_mem_affineSpan hw_sum p
  have hrange : Set.range p ⊆ C₁ + C₂ := by
    rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  change s₁.affineCombination ℝ (Subtype.val : C₁ → H) w₁ +
      s₂.affineCombination ℝ (Subtype.val : C₂ → H) w₂ ∈ affineSpan ℝ (C₁ + C₂)
  rw [← hcomb]
  exact affineSpan_mono ℝ hrange hmem

/-- For any subset `S` containing `0`, `affineSpan ℝ S` coincides with
`(Submodule.span ℝ S).toAffineSubspace`. -/
theorem affineSpan_eq_toAffineSubspace_span_of_zero_mem {S : Set H} (h0 : (0 : H) ∈ S) :
    affineSpan ℝ S = (Submodule.span ℝ S).toAffineSubspace := by
  refine le_antisymm ?_ ?_
  · rw [affineSpan_le]
    intro x hx
    exact Submodule.subset_span hx
  · intro x hx
    have hdir : (affineSpan ℝ S).direction = vectorSpan ℝ S := direction_affineSpan ℝ S
    have hsub : Submodule.span ℝ S ≤ vectorSpan ℝ S := by
      rw [Submodule.span_le]
      intro y hy
      have hy0 : y -ᵥ (0 : H) ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hy h0
      simpa using hy0
    have hx_dir : x ∈ (affineSpan ℝ S).direction := by
      rw [hdir]
      exact hsub hx
    simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction hx_dir (subset_affineSpan ℝ S h0)

end AffineHullAdd

/-! ### 2. Subspace Lebesgue measure and basic properties (Section 8.2) -/

section SubspaceLebesgue

section SubspaceLebesgueDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- The $d$-dimensional Lebesgue measure $\rho_{\mathcal{L}}$ on a linear subspace `L` of `H`,
defined as the pushforward of Lebesgue measure on `EuclideanSpace ℝ (Fin d)` through a linear
isomorphism `F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L`. -/
noncomputable def subspaceLebesgue (L : Submodule ℝ H) {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L) : MeasureTheory.Measure H :=
  MeasureTheory.Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ (F x : H)) MeasureTheory.volume

lemma subspaceLebesgue_def (L : Submodule ℝ H) {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L) :
    subspaceLebesgue L F =
      MeasureTheory.Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ (F x : H))
        MeasureTheory.volume := by
  rfl

/-- If a set `C` has `subspaceLebesgue L F C = ⊤` and a subset `T` has measure `0`,
then `C \ T` also has infinite `subspaceLebesgue L F` measure. -/
theorem subspaceLebesgue_diff_eq_top_of_eq_top_of_eq_zero {L : Submodule ℝ H} {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L) {C T : Set H}
    (hC : subspaceLebesgue L F C = ⊤) (hT : subspaceLebesgue L F T = 0) :
    subspaceLebesgue L F (C \ T) = ⊤ := by
  have hle : subspaceLebesgue L F C ≤ subspaceLebesgue L F (C \ T) + subspaceLebesgue L F T := by
    calc subspaceLebesgue L F C
      _ ≤ subspaceLebesgue L F ((C \ T) ∪ T) := measure_mono (fun x hx ↦ by
            by_cases hxT : x ∈ T
            · exact Or.inr hxT
            · exact Or.inl ⟨hx, hxT⟩)
      _ ≤ subspaceLebesgue L F (C \ T) + subspaceLebesgue L F T := measure_union_le _ _
  rw [hC, hT, add_zero] at hle
  exact top_unique hle

end SubspaceLebesgueDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma isClosedEmbedding_coe_linearEquiv (L : Submodule ℝ H) {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L) :
    IsClosedEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ (F x : H)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] L := F.toContinuousLinearEquiv
  have hsub : IsClosedEmbedding (Subtype.val : L → H) :=
    (Submodule.isClosed_of_finiteDimensional L).isClosedEmbedding_subtypeVal
  exact hsub.comp e.toHomeomorph.isClosedEmbedding

variable [MeasurableSpace H] [BorelSpace H]

private lemma measurableEmbedding_coe_linearEquiv (L : Submodule ℝ H) {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L) :
    MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ (F x : H)) :=
  (isClosedEmbedding_coe_linearEquiv L F).measurableEmbedding

/-- Evaluation of `subspaceLebesgue L F` on any set `A : Set H` via preimage volume. -/
@[simp]
theorem subspaceLebesgue_apply (L : Submodule ℝ H) {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L) (A : Set H) :
    subspaceLebesgue L F A =
      MeasureTheory.volume ((fun x : EuclideanSpace ℝ (Fin d) ↦ (F x : H)) ⁻¹' A) :=
  (measurableEmbedding_coe_linearEquiv L F).map_apply MeasureTheory.volume A

/-- Changing the linear isomorphism `F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L` scales
`subspaceLebesgue L F` by a positive constant. -/
theorem subspaceLebesgue_eq_smul_of_linearEquiv (L : Submodule ℝ H) {d : ℕ}
    (F₁ F₂ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L) :
    ∃ c : ℝ, 0 < c ∧ subspaceLebesgue L F₁ = ENNReal.ofReal c • subspaceLebesgue L F₂ := by
  let g : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := F₁.trans F₂.symm
  have hdet_ne : LinearMap.det (g.toLinearMap) ≠ 0 := by
    have hu : IsUnit (LinearMap.det g.toLinearMap) := by
      simpa [LinearEquiv.coe_det] using (LinearEquiv.det g).isUnit
    exact hu.ne_zero
  refine ⟨|(LinearMap.det g.toLinearMap)⁻¹|, abs_pos.mpr (inv_ne_zero hdet_ne), ?_⟩
  ext A _
  rw [smul_apply, smul_eq_mul, subspaceLebesgue_apply, subspaceLebesgue_apply]
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (F₁ x : H)) ⁻¹' A =
      (g.toLinearMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        ((fun y : EuclideanSpace ℝ (Fin d) ↦ (F₂ y : H)) ⁻¹' A) := by
    ext x
    simp [g]
  rw [hpre, Measure.addHaar_preimage_linearMap MeasureTheory.volume hdet_ne]

/-- Any strict linear subspace `W < L` has zero `subspaceLebesgue L F` measure. -/
theorem subspaceLebesgue_apply_eq_zero_of_proper_submodule {L W : Submodule ℝ H} {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L) (hWL : W < L) :
    subspaceLebesgue L F (W : Set H) = 0 := by
  rw [subspaceLebesgue_apply]
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] H := L.subtype.comp F.toLinearMap
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W.comap f
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (F x : H)) ⁻¹' (W : Set H) = (W' : Set _) := rfl
  rw [hpre]
  have hW'_ne_top : W' ≠ ⊤ := by
    intro htop
    have hLW : L ≤ W := by
      intro x hxL
      have hmem : F.symm ⟨x, hxL⟩ ∈ W' := by rw [htop]; trivial
      simpa [W', f] using hmem
    exact hWL.not_ge hLW
  exact Measure.addHaar_submodule MeasureTheory.volume W' hW'_ne_top

/-- A nonempty convex cone `C ⊆ L` spanning a positive-dimensional subspace `L` has infinite
`subspaceLebesgue L F` measure. -/
theorem subspaceLebesgue_cone_eq_top {L : Submodule ℝ H} {d : ℕ} (hd : d ≠ 0)
    (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L) {C : Set H}
    (hC_conv : Convex ℝ C) (hC_cone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C)
    (hCL : C ⊆ (L : Set H)) (hspan : affineSpan ℝ C = L.toAffineSubspace) :
    subspaceLebesgue L F C = ⊤ := by
  rw [subspaceLebesgue_apply]
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] H := L.subtype.comp F.toLinearMap
  let C' : Set (EuclideanSpace ℝ (Fin d)) := (fun x ↦ (F x : H)) ⁻¹' C
  change MeasureTheory.volume C' = ⊤
  have hC'_conv : Convex ℝ C' := hC_conv.linear_preimage f
  have hC'_cone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C', t • x ∈ C' := by
    intro t ht x hx
    change (F (t • x) : H) ∈ C
    rw [map_smul]
    exact hC_cone t ht (F x : H) hx
  have hC'_span : affineSpan ℝ C' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hpre_eq : C' = (F.symm.toAffineEquiv : L →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) ''
        ((Subtype.val : L → H) ⁻¹' C) := by
      ext y
      constructor
      · intro hy
        exact ⟨F y, hy, by simp⟩
      · rintro ⟨z, hz, rfl⟩
        change (F (F.symm z) : H) ∈ C
        simpa using hz
    have hL_span : affineSpan ℝ ((Subtype.val : L → H) ⁻¹' C) = ⊤ := by
      have hmap := AffineSubspace.map_span L.subtype.toAffineMap ((Subtype.val : L → H) ⁻¹' C)
      have himg : (Subtype.val : L → H) '' ((Subtype.val : L → H) ⁻¹' C) = C := by
        rw [Set.image_preimage_eq_iff]
        simpa using hCL
      rw [show (L.subtype.toAffineMap : L → H) '' ((Subtype.val : L → H) ⁻¹' C) = C from himg,
        hspan] at hmap
      rw [eq_top_iff]
      intro z _
      have hz_mem : (z : H) ∈ (affineSpan ℝ ((Subtype.val : L → H) ⁻¹' C)).map
          L.subtype.toAffineMap := by
        rw [hmap]
        exact z.2
      obtain ⟨w, hw, hwz⟩ := AffineSubspace.mem_map.mp hz_mem
      have : w = z := Subtype.ext hwz
      rwa [← this]
    have hFspan := AffineSubspace.map_span F.symm.toAffineEquiv.toAffineMap
      ((Subtype.val : L → H) ⁻¹' C)
    rw [← hpre_eq, hL_span] at hFspan
    rw [← hFspan]
    exact AffineSubspace.mem_map.mpr ⟨F x, trivial, by simp⟩
  have hint : (interior C').Nonempty :=
    (hC'_conv.interior_nonempty_iff_affineSpan_eq_top).mpr hC'_span
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hballC' : Metric.ball x₀ r ⊆ C' := hball.trans interior_subset
  have hvol_pos : 0 < MeasureTheory.volume (Metric.ball x₀ r) :=
    Metric.measure_ball_pos MeasureTheory.volume x₀ hr
  have hvol_ne_zero : MeasureTheory.volume (Metric.ball x₀ r) ≠ 0 := hvol_pos.ne'
  by_contra hfin
  have hbound : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ d) * MeasureTheory.volume (Metric.ball x₀ r) ≤
        MeasureTheory.volume C' := by
    intro t ht
    have hsmul_sub : t • Metric.ball x₀ r ⊆ C' := by
      rintro _ ⟨y, hy, rfl⟩
      exact hC'_cone t ht.le y (hballC' hy)
    have hmeas : MeasureTheory.volume (t • Metric.ball x₀ r) ≤ MeasureTheory.volume C' :=
      measure_mono hsmul_sub
    rw [Measure.addHaar_smul_of_nonneg MeasureTheory.volume ht.le (Metric.ball x₀ r),
      finrank_euclideanSpace_fin] at hmeas
    exact hmeas
  have hball_le : MeasureTheory.volume (Metric.ball x₀ r) ≤ MeasureTheory.volume C' :=
    measure_mono hballC'
  have hball_ne_top : MeasureTheory.volume (Metric.ball x₀ r) ≠ ⊤ :=
    (lt_of_le_of_lt hball_le (lt_top_iff_ne_top.mpr hfin)).ne
  let c : ℝ := (MeasureTheory.volume (Metric.ball x₀ r)).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hvol_ne_zero hball_ne_top
  let M : ℝ := (MeasureTheory.volume C').toReal
  let t : ℝ := max 1 ((M + 1) / c)
  have ht_ge1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have htd_ge : t ≤ t ^ d := by
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    simpa only [pow_one] using pow_le_pow_right₀ ht_ge1 hd1
  have hle_real : t ^ d * c ≤ M := by
    have hb := hbound t ht_pos
    have h1 := ENNReal.toReal_mono hfin hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht_pos.le d)] at h1
    exact h1
  have hgt : M < t ^ d * c := by
    have htc : M + 1 ≤ t * c := by
      have ht_ge : (M + 1) / c ≤ t := le_max_right _ _
      exact (div_le_iff₀ hc_pos).mp ht_ge
    nlinarith
  linarith

end SubspaceLebesgue

/-! ### 3. Zero-measure of principal-submatrix determinant vanishing (Section 8.2) -/

section PrincipalSubmatrixDetZero

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma polynomial_eval_det_add_smul (p : n → Prop) [DecidablePred p]
    (H₀ V : Matrix.SymmFrobenius n) :
    ∃ P : ℝ[X], ∀ t : ℝ,
      Polynomial.eval t P = (principalSubmatrix p (H₀ + t • V)).toMatrix.det := by
  let M : Matrix {i // p i} {i // p i} ℝ[X] :=
    Matrix.of fun i j ↦
      Polynomial.C ((principalSubmatrix p H₀).toMatrix i j) +
      Polynomial.X * Polynomial.C ((principalSubmatrix p V).toMatrix i j)
  refine ⟨M.det, fun t ↦ ?_⟩
  have hmap := RingHom.map_det (Polynomial.evalRingHom t) M
  have hM : (Polynomial.evalRingHom t).mapMatrix M =
      (principalSubmatrix p (H₀ + t • V)).toMatrix := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      toMatrix_principalSubmatrix_apply, map_add, map_mul, map_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, M]
    change Polynomial.eval t (Polynomial.C (H₀.toMatrix i.1 j.1)) +
      Polynomial.eval t Polynomial.X * Polynomial.eval t (Polynomial.C (V.toMatrix i.1 j.1)) =
      H₀.toMatrix i.1 j.1 + t * V.toMatrix i.1 j.1
    simp
  rw [← hM]
  exact hmap

/-- If some matrix `H₀ ∈ L` has nonsingular `p`-principal submatrix, then the locus in `L` where
the `p`-principal submatrix determinant vanishes has zero `subspaceLebesgue L F` measure. -/
theorem subspaceLebesgue_principalSubmatrix_det_zero (p : n → Prop) [DecidablePred p]
    [MeasurableSpace (Matrix.SymmFrobenius n)] [BorelSpace (Matrix.SymmFrobenius n)]
    (L : Submodule ℝ (Matrix.SymmFrobenius n)) {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] L)
    (hH₀ : ∃ H₀ ∈ L, (principalSubmatrix p H₀).toMatrix.det ≠ 0) :
    subspaceLebesgue L F
      {H : Matrix.SymmFrobenius n | (principalSubmatrix p H).toMatrix.det = 0} = 0 := by
  rw [subspaceLebesgue_apply]
  obtain ⟨H₀, hH₀L, hdet₀⟩ := hH₀
  by_cases hd : d = 0
  · subst hd
    have hsub : ((fun x : EuclideanSpace ℝ (Fin 0) ↦ (F x : Matrix.SymmFrobenius n)) ⁻¹'
        {H | (principalSubmatrix p H).toMatrix.det = 0}) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hx0 : x = 0 := Subsingleton.elim x 0
      have hH₀_eq : (⟨H₀, hH₀L⟩ : L) = F 0 := by
        have := F.apply_symm_apply ⟨H₀, hH₀L⟩
        rw [Subsingleton.elim (F.symm ⟨H₀, hH₀L⟩) 0] at this
        exact this.symm
      rw [hx0, show (F 0 : Matrix.SymmFrobenius n) = H₀ from (congrArg Subtype.val hH₀_eq).symm]
      exact hdet₀
    rw [hsub, measure_empty]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    let x₀ : EuclideanSpace ℝ (Fin d) := F.symm ⟨H₀, hH₀L⟩
    have hFx₀ : (F x₀ : Matrix.SymmFrobenius n) = H₀ := by
      simp [x₀]
    let A : Set (EuclideanSpace ℝ (Fin d)) :=
      {v | (principalSubmatrix p (H₀ + (F v : Matrix.SymmFrobenius n))).toMatrix.det = 0}
    have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (F x : Matrix.SymmFrobenius n)) ⁻¹'
        {H | (principalSubmatrix p H).toMatrix.det = 0} = (fun v ↦ x₀ + v) '' A := by
      ext x
      constructor
      · intro hx
        refine ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩
        change (principalSubmatrix p (H₀ + (F (x - x₀) : Matrix.SymmFrobenius n))).toMatrix.det = 0
        rw [map_sub, Submodule.coe_sub, hFx₀, add_sub_cancel]
        exact hx
      · rintro ⟨v, hv, rfl⟩
        change (principalSubmatrix p (F (x₀ + v) : Matrix.SymmFrobenius n)).toMatrix.det = 0
        rw [map_add, Submodule.coe_add, hFx₀]
        exact hv
    have htrans : MeasureTheory.volume ((fun v ↦ x₀ + v) '' A) = MeasureTheory.volume A := by
      have himg : (fun v ↦ x₀ + v) '' A = (fun v ↦ -x₀ + v) ⁻¹' A := by
        ext y
        constructor
        · rintro ⟨v, hv, rfl⟩
          simpa [neg_add_cancel_left] using hv
        · intro hy
          exact ⟨-x₀ + y, hy, by simp⟩
      rw [himg, measure_preimage_add MeasureTheory.volume (-x₀) A]
    rw [hpre, htrans]
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
        (principalSubmatrix p (H₀ + (F v : Matrix.SymmFrobenius n))).toMatrix.det) := by
      have hFcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
          (F v : Matrix.SymmFrobenius n)) :=
        continuous_subtype_val.comp F.toContinuousLinearEquiv.continuous
      have hsubcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
          (principalSubmatrix p (H₀ + (F v : Matrix.SymmFrobenius n))).toMatrix) :=
        continuous_matrix fun i j ↦
          (Matrix.SymmFrobenius.continuous_toMatrix_apply i.1 j.1).comp
            (continuous_const.add hFcont)
      exact hsubcont.matrix_det
    have hAmeas : MeasurableSet A := (isClosed_eq hcont continuous_const).measurableSet
    refine Measure.addHaar_eq_zero_of_ae_ray_notMem MeasureTheory.volume hAmeas ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    obtain ⟨P, hP⟩ := polynomial_eval_det_add_smul p H₀ (F (ω : EuclideanSpace ℝ (Fin d)) :
      Matrix.SymmFrobenius n)
    have hP_ne_zero : P ≠ 0 := by
      intro hP0
      have h0 := hP 0
      rw [hP0, Polynomial.eval_zero, zero_smul, add_zero] at h0
      exact hdet₀ h0.symm
    have hslice_sub : {t : ℝ | 0 < t ∧ t • (ω : EuclideanSpace ℝ (Fin d)) ∈ A} ⊆
        (P.roots.toFinset : Set ℝ) := by
      intro t ⟨_, htA⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne_zero,
        Polynomial.IsRoot.def, hP t]
      change (principalSubmatrix p (H₀ + (F (t • (ω : EuclideanSpace ℝ (Fin d))) :
        Matrix.SymmFrobenius n))).toMatrix.det = 0 at htA
      simpa [map_smul] using htA
    exact measure_mono_null hslice_sub ((Finset.finite_toSet _).measure_zero MeasureTheory.volume)

end PrincipalSubmatrixDetZero

end Papers.arxiv_2602_20103
