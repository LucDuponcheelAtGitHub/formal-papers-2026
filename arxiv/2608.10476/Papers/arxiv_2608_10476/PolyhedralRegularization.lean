module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.NormedSpace.Polyhedral
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2608_10476.Defs
public import Papers.arxiv_2608_10476.ExoticExamples
public import TauCeti.Analysis.Convex.Body
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2608_10476.CurveProjections
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Polyhedral Norm Regularization and Stable Bregman Good-Witness Pins

Formalization of Section 5.2.2 (`main.tex:2555–3069`, up to
`cor:stablepolyhedralbregmanpins-esoteric`) of `arXiv:2608.10476v1`: $C^\infty$ log-sum-exp
Bregman approximations to an arbitrary polyhedral norm on `Euc d` and their good-witness and
pin-stability theorems.

## Main declarations

- **Part 1 (`main.tex:2556–2583`)**: `polyhedralUnitBall`, `polyhedralUnitConvexBody`,
  `norm_minkowskiNormedSpace_polyhedral`, `minkowskiNormedSpace_polyhedral_isPolyhedral`,
  `polarPolytope`, `supportingHyperplane_frontier_polyhedralUnitBall`, `polarVertices`,
  `affineSpan_polarVertices_eq_top`, `polyhedralNorm_eq_sup_polarVertices`.
- **Part 2 (`main.tex:2584–2731`)**: `polyhedralLogSumExp`, `polyhedralLogSumExp_bounds`,
  `polyhedralLogSumExp_uniform_tendsto`, `polyhedralSoftmax`, `polyhedralLogSumExp_contDiff`,
  `gradient_polyhedralLogSumExp`, `hessian_polyhedralLogSumExp`,
  `hessian_polyhedralLogSumExp_pos`, `gradient_polyhedralLogSumExp_strictMono`,
  `exists_diffeomorphism_gradient_polyhedralLogSumExp`, `isOpen_range_gradient_polyhedralLogSumExp`,
  `range_gradient_polyhedralLogSumExp_subset_interior`, `polyhedralLogSumExp_neg`,
  `polyhedralLogSumExp_zero`, `gradient_polyhedralLogSumExp_zero`,
  `bregmanFn_polyhedralLogSumExp_zero`.
- **Part 3 (`main.tex:2792–3069`)**: `polyhedralBregmanWitness`, `stablePolyhedralBregmanPins`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set Filter
open scoped ContDiff Pointwise RealInnerProductSpace Topology

/-! ### Part 1: Polyhedral norms, polar polytopes, and vertex representation -/

section PolyhedralPolar

/-- The closed unit ball `P := {z : Euc d | ρ z ≤ 1}` of a seminorm `ρ` on `Euc d`. -/
def polyhedralUnitBall {d : ℕ} (ρ : Seminorm ℝ (Euc d)) : Set (Euc d) := {z : Euc d | ρ z ≤ 1}

/-- Definitional unfolding of `polyhedralUnitBall`. -/
theorem polyhedralUnitBall_def {d : ℕ} (ρ : Seminorm ℝ (Euc d)) :
    polyhedralUnitBall ρ = {z : Euc d | ρ z ≤ 1} := rfl

/-- Membership characterization for `polyhedralUnitBall`. -/
@[simp, grind =]
theorem mem_polyhedralUnitBall_iff {d : ℕ} {ρ : Seminorm ℝ (Euc d)} {z : Euc d} :
    z ∈ polyhedralUnitBall ρ ↔ ρ z ≤ 1 := Iff.rfl

private lemma seminorm_finset_sum_le {d : ℕ} {ι : Type*} (ρ : Seminorm ℝ (Euc d))
    (s : Finset ι) (f : ι → Euc d) : ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ρ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add ρ _ _).trans (add_le_add le_rfl ih)

private lemma exists_pos_seminorm_le_mul_norm {d : ℕ} (ρ : Seminorm ℝ (Euc d)) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : Euc d, ρ z ≤ M * ‖z‖ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨(∑ i : Fin d, ρ (b i)) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => apply_nonneg ρ (b i)) zero_lt_one,
    fun z => ?_⟩
  have hrep : z = ∑ i : Fin d, z i • b i := by
    simpa [b, EuclideanSpace.basisFun_repr] using (b.sum_repr z).symm
  calc
    ρ z = ρ (∑ i : Fin d, z i • b i) := by rw [← hrep]
    _ ≤ ∑ i : Fin d, ρ (z i • b i) := seminorm_finset_sum_le ρ Finset.univ _
    _ = ∑ i : Fin d, |z i| * ρ (b i) :=
      Finset.sum_congr rfl fun i _ => by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖z‖ * ρ (b i) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i) (apply_nonneg ρ (b i))
    _ = (∑ i : Fin d, ρ (b i)) * ‖z‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ ((∑ i : Fin d, ρ (b i)) + 1) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg z)

/-- Every seminorm on `Euc d` is continuous. -/
theorem continuous_seminorm_euc {d : ℕ} (ρ : Seminorm ℝ (Euc d)) : Continuous ρ := by
  obtain ⟨M, hM, hle⟩ := exists_pos_seminorm_le_mul_norm ρ
  have hsub : ∀ a b : Euc d, ρ a - ρ b ≤ M * ‖a - b‖ := fun a b =>
    (sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using map_add_le_add ρ (a - b) b)).trans
      (hle (a - b))
  exact (LipschitzWith.of_dist_le_mul (K := ⟨M, hM.le⟩) fun x y => by
    rw [Real.dist_eq, dist_eq_norm]; change |ρ x - ρ y| ≤ M * ‖x - y‖
    exact abs_sub_le_iff.mpr ⟨hsub x y, by simpa [norm_sub_rev] using hsub y x⟩).continuous

/-- The origin lies in the interior of `polyhedralUnitBall ρ` for any seminorm `ρ` on `Euc d`. -/
theorem zero_mem_interior_polyhedralUnitBall {d : ℕ} (ρ : Seminorm ℝ (Euc d)) :
    (0 : Euc d) ∈ interior (polyhedralUnitBall ρ) := by
  obtain ⟨M, hM, hle⟩ := exists_pos_seminorm_le_mul_norm ρ
  have hsub : Metric.ball (0 : Euc d) M⁻¹ ⊆ polyhedralUnitBall ρ := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (hle z).trans
      ((mul_le_mul_of_nonneg_left hz.le hM.le).trans_eq (mul_inv_cancel₀ hM.ne'))
  exact (interior_maximal hsub Metric.isOpen_ball) (Metric.mem_ball_self (inv_pos.mpr hM))

/-- When `polyhedralUnitBall ρ` is a polytope, it is a centered symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_polyhedralUnitBall {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    Convex.IsCenteredSymmetricConvexBody (polyhedralUnitBall ρ) :=
  ⟨hpoly.convex, hpoly.isCompact.isClosed, hpoly.isBounded,
    zero_mem_interior_polyhedralUnitBall ρ, fun x hx => by
      simpa [mem_polyhedralUnitBall_iff, map_neg_eq_map] using hx⟩

/-- Any seminorm on `Euc d` whose closed unit ball is a polytope is definite
(`ρ x = 0 → x = 0`). -/
theorem polyhedralUnitBall_definite {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {x : Euc d} (hx : ρ x = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨R, hR⟩ := hpoly.isBounded.subset_closedBall (0 : Euc d)
  have hnorm : ‖((|R| + 1) / ‖x‖) • x‖ ≤ R := by
    simpa [mem_closedBall_zero_iff] using hR (by
      rw [mem_polyhedralUnitBall_iff, map_smul_eq_mul, hx, mul_zero]; exact zero_le_one)
  rw [norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)] at hnorm
  linarith [le_abs_self R]

/-- For a polyhedral norm `ρ`, the Minkowski gauge of `polyhedralUnitBall ρ` equals `ρ`. -/
theorem gauge_polyhedralUnitBall_eq {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) (z : Euc d) :
    gauge (polyhedralUnitBall ρ) z = ρ z := by
  let hK := isCenteredSymmetricConvexBody_polyhedralUnitBall hpoly
  by_cases hz : z = 0
  · subst hz; simp
  · have hρ_pos : 0 < ρ z := lt_of_le_of_ne (apply_nonneg ρ z)
      fun h => hz (polyhedralUnitBall_definite hpoly h.symm)
    have hg_pos : 0 < gauge (polyhedralUnitBall ρ) z := hK.pos_gauge_of_ne_zero hz
    refine le_antisymm ?_ ?_
    · have hle1 := hK.mem_iff_gauge_le_one.mp (by
        rw [mem_polyhedralUnitBall_iff, map_smul_eq_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_cancel₀ hρ_pos.ne'])
      rw [hK.gauge_smul, abs_of_pos (inv_pos.mpr hρ_pos)] at hle1
      exact ((inv_mul_le_iff₀ hρ_pos).mp hle1).trans_eq (mul_one _)
    · have hmem : (gauge (polyhedralUnitBall ρ) z)⁻¹ • z ∈ polyhedralUnitBall ρ := by
        rw [hK.mem_iff_gauge_le_one, hK.gauge_smul, abs_of_pos (inv_pos.mpr hg_pos),
          inv_mul_cancel₀ hg_pos.ne']
      rw [mem_polyhedralUnitBall_iff, map_smul_eq_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le)] at hmem
      exact ((inv_mul_le_iff₀ hg_pos).mp hmem).trans_eq (mul_one _)

/-- Bundle `polyhedralUnitBall ρ` as a `ConvexBody (Euc d)`. -/
def polyhedralUnitConvexBody {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) : ConvexBody (Euc d) where
  carrier := polyhedralUnitBall ρ
  convex' := hpoly.convex
  isCompact' := hpoly.isCompact
  nonempty' := ⟨0, interior_subset (zero_mem_interior_polyhedralUnitBall ρ)⟩

/-- Definitional unfolding of the carrier of `polyhedralUnitConvexBody`. -/
@[simp, grind =]
theorem coe_polyhedralUnitConvexBody {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    (polyhedralUnitConvexBody ρ hpoly : Set (Euc d)) = polyhedralUnitBall ρ := rfl

/-- `0` lies in the interior of `polyhedralUnitConvexBody ρ hpoly`. -/
theorem zero_mem_interior_polyhedralUnitConvexBody {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    (0 : Euc d) ∈ interior (polyhedralUnitConvexBody ρ hpoly : Set (Euc d)) :=
  zero_mem_interior_polyhedralUnitBall ρ

/-- The Minkowski norm induced by `polyhedralUnitBall ρ` equals `ρ`. -/
theorem norm_minkowskiNormedSpace_polyhedral {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) (z : Euc d) :
    ‖Convex.MinkowskiNormedSpace.toMinkowski (polyhedralUnitBall ρ)
        (isCenteredSymmetricConvexBody_polyhedralUnitBall hpoly) z‖ = ρ z := by
  rw [Convex.MinkowskiNormedSpace.norm_eq_gauge,
    Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski, gauge_polyhedralUnitBall_eq hpoly z]

/-- The `Convex.MinkowskiNormedSpace` induced by `polyhedralUnitBall ρ` is polyhedral. -/
theorem minkowskiNormedSpace_polyhedral_isPolyhedral {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    NormedSpace.IsPolyhedral (Convex.MinkowskiNormedSpace (polyhedralUnitBall ρ)
      (isCenteredSymmetricConvexBody_polyhedralUnitBall hpoly)) := by
  rw [NormedSpace.isPolyhedral_iff, Convex.MinkowskiNormedSpace.extremePoints_closedBall_eq]
  exact hpoly.extremePoints_finite.preimage
    (Function.Injective.injOn fun _ _ h => Convex.MinkowskiNormedSpace.ext h)

/-- The **polar polytope** `P^∘ := {ξ : Euc d | ∀ x ∈ P, ⟪x, ξ⟫ ≤ 1}`, as a `ConvexBody`. -/
noncomputable def polarPolytope {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) : ConvexBody (Euc d) :=
  (polyhedralUnitConvexBody ρ hpoly).polarBody
    (zero_mem_interior_polyhedralUnitConvexBody ρ hpoly)

/-- Definitional unfolding of `polarPolytope`. -/
theorem polarPolytope_def {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    polarPolytope ρ hpoly = (polyhedralUnitConvexBody ρ hpoly).polarBody
      (zero_mem_interior_polyhedralUnitConvexBody ρ hpoly) := rfl

/-- Membership characterization for `polarPolytope`. -/
@[simp, grind =]
theorem mem_polarPolytope_iff {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    {hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)} {ξ : Euc d} :
    ξ ∈ polarPolytope ρ hpoly ↔ ∀ x ∈ polyhedralUnitBall ρ, ⟪x, ξ⟫ ≤ 1 :=
  ConvexBody.mem_polarBody

/-- `0` lies in the interior of `polarPolytope ρ hpoly`. -/
theorem zero_mem_interior_polarPolytope {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    (0 : Euc d) ∈ interior (polarPolytope ρ hpoly : Set (Euc d)) :=
  ConvexBody.zero_mem_interior_polarBody _ _

/-- `polarPolytope ρ hpoly` is a centered symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_polarPolytope {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    Convex.IsCenteredSymmetricConvexBody (polarPolytope ρ hpoly : Set (Euc d)) := by
  refine ⟨(polarPolytope ρ hpoly).convex, (polarPolytope ρ hpoly).isCompact.isClosed,
    (polarPolytope ρ hpoly).isBounded, zero_mem_interior_polarPolytope ρ hpoly, fun ξ hξ => ?_⟩
  rw [SetLike.mem_coe, mem_polarPolytope_iff] at hξ ⊢
  intro x hx; rw [inner_neg_right, ← inner_neg_left]
  exact hξ (-x) (by simpa [mem_polyhedralUnitBall_iff, map_neg_eq_map] using hx)

/-- `polarPolytope ρ hpoly` is a convex polytope (`Convex.IsPolytope`). -/
theorem polarPolytope_isPolytope {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    Convex.IsPolytope (polarPolytope ρ hpoly : Set (Euc d)) := by
  simpa [polarPolytope_def, ConvexBody.coe_polarBody] using
    (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hpoly
      (zero_mem_interior_polyhedralUnitBall ρ)).1

/-- **Supporting Hyperplane Boundary Property (`main.tex:2564–2572`)**: for any
`ξ ∈ frontier (polarPolytope ρ hpoly : Set (Euc d))`, `H_ξ := {x | ⟪ξ, x⟫ = 1}` meets
`frontier (polyhedralUnitBall ρ)` and is disjoint from `interior (polyhedralUnitBall ρ)`. -/
theorem supportingHyperplane_frontier_polyhedralUnitBall {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ξ : Euc d}
    (hξ : ξ ∈ frontier (polarPolytope ρ hpoly : Set (Euc d))) :
    ({x : Euc d | ⟪ξ, x⟫ = 1} ∩ frontier (polyhedralUnitBall ρ)).Nonempty ∧
      {x : Euc d | ⟪ξ, x⟫ = 1} ∩ interior (polyhedralUnitBall ρ) = ∅ := by
  let hK := isCenteredSymmetricConvexBody_polyhedralUnitBall hpoly
  let hK' := isCenteredSymmetricConvexBody_polarPolytope ρ hpoly
  have hξ_mem : ξ ∈ (polarPolytope ρ hpoly : Set (Euc d)) := by
    simpa [hK'.isClosed.closure_eq] using frontier_subset_closure hξ
  have hξ_gauge : gauge (polarPolytope ρ hpoly : Set (Euc d)) ξ = 1 :=
    hK'.mem_frontier_iff_gauge_eq_one.mp hξ
  rw [polarPolytope_def, ConvexBody.gauge_polarBody_eq_innerSupportFun] at hξ_gauge
  obtain ⟨x, hxP, hx_eq⟩ :=
    (polyhedralUnitConvexBody ρ hpoly).exists_mem_inner_eq_innerSupportFun ξ
  have hx_inner : ⟪ξ, x⟫ = 1 := by rw [real_inner_comm, hx_eq, hξ_gauge]
  have hle_gauge : ∀ y : Euc d, ⟪ξ, y⟫ ≤ gauge (polyhedralUnitBall ρ) y := fun y => by
    have h1 := (polarPolytope ρ hpoly).inner_le_innerSupportFun y hξ_mem
    have h2 := (polyhedralUnitConvexBody ρ hpoly).gauge_eq_innerSupportFun_polarBody
      (zero_mem_interior_polyhedralUnitConvexBody ρ hpoly) y
    rw [coe_polyhedralUnitConvexBody, ← polarPolytope_def] at h2; exact h1.trans_eq h2.symm
  refine ⟨⟨x, hx_inner, hK.mem_frontier_iff_gauge_eq_one.mpr
    (le_antisymm (hK.mem_iff_gauge_le_one.mp hxP) (hx_inner ▸ hle_gauge x))⟩, ?_⟩
  ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  exact fun _ hy_int => by linarith [hK.mem_interior_iff_gauge_lt_one.mp hy_int, hle_gauge y]

/-- The finite vertex set `polarVertices ρ hpoly` of the polar polytope `P^∘`. -/
noncomputable def polarVertices {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) : Finset (Euc d) :=
  (Convex.IsPolytope.extremePoints_finite (polarPolytope_isPolytope ρ hpoly)).toFinset

/-- Membership characterization for `polarVertices`. -/
@[simp, grind =]
theorem mem_polarVertices_iff {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    {hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)} {u : Euc d} :
    u ∈ polarVertices ρ hpoly ↔ u ∈ (polarPolytope ρ hpoly : Set (Euc d)).extremePoints ℝ :=
  Set.Finite.mem_toFinset _

/-- Coercion of `polarVertices` to a set equals the extreme points of `polarPolytope`. -/
@[simp]
theorem coe_polarVertices {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    (polarVertices ρ hpoly : Set (Euc d)) =
      (polarPolytope ρ hpoly : Set (Euc d)).extremePoints ℝ :=
  (Convex.IsPolytope.extremePoints_finite (polarPolytope_isPolytope ρ hpoly)).coe_toFinset

/-- The convex hull of `polarVertices ρ hpoly` equals the polar polytope `P^∘`. -/
theorem convexHull_polarVertices_eq {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    convexHull ℝ (polarVertices ρ hpoly : Set (Euc d)) =
      (polarPolytope ρ hpoly : Set (Euc d)) := by
  rw [coe_polarVertices]
  exact (Convex.IsPolytope.convexHull_extremePoints (polarPolytope_isPolytope ρ hpoly)).symm

/-- `polarVertices ρ hpoly` is nonempty. -/
theorem polarVertices_nonempty {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) : (polarVertices ρ hpoly).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have hconv := convexHull_polarVertices_eq ρ hpoly
  rw [h, Finset.coe_empty, convexHull_empty] at hconv
  have h0 : (0 : Euc d) ∈ (polarPolytope ρ hpoly : Set (Euc d)) :=
    ConvexBody.zero_mem_polarBody _ _
  rw [← hconv] at h0; exact h0

/-- Central symmetry of `polarVertices ρ hpoly`: `-u ∈ polarVertices ↔ u ∈ polarVertices`. -/
theorem neg_mem_polarVertices_iff {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    {hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)} {u : Euc d} :
    -u ∈ polarVertices ρ hpoly ↔ u ∈ polarVertices ρ hpoly := by
  simp only [mem_polarVertices_iff]
  exact (isCenteredSymmetricConvexBody_polarPolytope ρ hpoly).neg_mem_extremePoints_iff

/-- The polar vertices `polarVertices ρ hpoly` affinely span `Euc d`. -/
theorem affineSpan_polarVertices_eq_top {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) :
    affineSpan ℝ (polarVertices ρ hpoly : Set (Euc d)) = ⊤ := by
  rw [← affineSpan_convexHull, convexHull_polarVertices_eq, eq_top_iff]; intro v _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : Euc d)
    (zero_mem_interior_polarPolytope ρ hpoly)
  let t : ℝ := r / (2 * (‖v‖ + 1)); have ht : 0 < t := div_pos hr (by positivity)
  have h0_mem : (0 : Euc d) ∈ affineSpan ℝ (polarPolytope ρ hpoly : Set (Euc d)) :=
    subset_affineSpan ℝ _ (ConvexBody.zero_mem_polarBody _ _)
  have htv_mem : t • v ∈ affineSpan ℝ (polarPolytope ρ hpoly : Set (Euc d)) := by
    refine subset_affineSpan ℝ _ (interior_subset (hball ?_))
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  simpa [vsub_eq_sub, vadd_eq_add, inv_smul_smul₀ ht.ne'] using
    (affineSpan ℝ (polarPolytope ρ hpoly : Set (Euc d))).smul_vsub_vadd_mem t⁻¹ htv_mem h0_mem
      h0_mem

/-- **Vertex Representation of Polyhedral Norms (`eq:polynormvertexidentity-esoteric`,
`main.tex:2576–2580`)**: `ρ z = max_{u ∈ polarVertices} ⟪u, z⟫`. -/
theorem polyhedralNorm_eq_sup_polarVertices {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) (z : Euc d) :
    ρ z = (polarVertices ρ hpoly).sup' (polarVertices_nonempty ρ hpoly) fun u => ⟪u, z⟫ := by
  have hgauge : ρ z = (polarPolytope ρ hpoly).innerSupportFun z := by
    rw [← gauge_polyhedralUnitBall_eq hpoly z, ← coe_polyhedralUnitConvexBody ρ hpoly,
      polarPolytope_def, (polyhedralUnitConvexBody ρ hpoly).gauge_eq_innerSupportFun_polarBody
        (zero_mem_interior_polyhedralUnitConvexBody ρ hpoly) z]
  rw [hgauge]
  refine le_antisymm ?_ (Finset.sup'_le (polarVertices_nonempty ρ hpoly) _ fun u hu =>
    (polarPolytope ρ hpoly).inner_le_innerSupportFun z (SetLike.mem_coe.mp
      (convexHull_polarVertices_eq ρ hpoly ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hu))))
  let M := (polarVertices ρ hpoly).sup' (polarVertices_nonempty ρ hpoly) fun u => ⟪u, z⟫
  rw [ConvexBody.innerSupportFun_le_iff]
  have hconv : Convex ℝ {x : Euc d | ⟪x, z⟫ ≤ M} := fun x hx y hy a b ha hb hab => by
    simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
    calc a * ⟪x, z⟫ + b * ⟪y, z⟫ ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  have hsub := convexHull_min
    (fun u hu => Finset.le_sup' (fun v => ⟪v, z⟫) (Finset.mem_coe.mp hu)) hconv
  rw [convexHull_polarVertices_eq] at hsub; exact fun x hx => hsub hx

end PolyhedralPolar

/-! ### Part 2: Log-sum-exp regularization, derivatives, Hessian, and diffeomorphism -/

section LogSumExpRegularization

/-- The log-sum-exp smoothing `F_ε(z) := ε log ((1 / |U|) ∑_{u ∈ U} exp(⟪u, z⟫ / ε))`
(`eq:polyhedrallogsumexp-esoteric`, `main.tex:2584–2598`). -/
noncomputable def polyhedralLogSumExp {d : ℕ} (U : Finset (Euc d)) (ε : ℝ) (z : Euc d) : ℝ :=
  ε * Real.log ((U.card : ℝ)⁻¹ * ∑ u ∈ U, Real.exp (⟪u, z⟫ / ε))

/-- Definitional unfolding of `polyhedralLogSumExp`. -/
theorem polyhedralLogSumExp_def {d : ℕ} (U : Finset (Euc d)) (ε : ℝ) (z : Euc d) :
    polyhedralLogSumExp U ε z =
      ε * Real.log ((U.card : ℝ)⁻¹ * ∑ u ∈ U, Real.exp (⟪u, z⟫ / ε)) := rfl

/-- Pointwise evaluation formula for `polyhedralLogSumExp`. -/
@[simp, grind =]
theorem polyhedralLogSumExp_apply {d : ℕ} (U : Finset (Euc d)) (ε : ℝ) (z : Euc d) :
    polyhedralLogSumExp U ε z =
      ε * Real.log ((U.card : ℝ)⁻¹ * ∑ u ∈ U, Real.exp (⟪u, z⟫ / ε)) := rfl

/-- Link between `polyhedralLogSumExp` and `Finset.logSumExp`. -/
theorem polyhedralLogSumExp_eq_finset_logSumExp {d : ℕ} {U : Finset (Euc d)}
    (hU : U.Nonempty) (ε : ℝ) (z : Euc d) :
    polyhedralLogSumExp U ε z =
      ε * U.logSumExp (fun u => ⟪u, z⟫ / ε) - ε * Real.log (U.card : ℝ) := by
  rw [polyhedralLogSumExp_apply, Finset.logSumExp_def, Real.log_mul
    (inv_ne_zero (Nat.cast_ne_zero.mpr hU.card_pos.ne')) (Finset.sum_exp_pos hU _).ne',
    Real.log_inv]
  ring

private lemma sup'_div_pos_eq {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty) {ε : ℝ}
    (hε : 0 < ε) (z : Euc d) :
    U.sup' hU (fun u => ⟪u, z⟫ / ε) = (U.sup' hU fun u => ⟪u, z⟫) / ε := by
  refine le_antisymm (Finset.sup'_le hU _ fun u hu => div_le_div_of_nonneg_right
      (Finset.le_sup' (fun v => ⟪v, z⟫) hu) hε.le) ((div_le_iff₀ hε).mpr <|
    Finset.sup'_le hU _ fun u hu => (div_le_iff₀ hε).mp (Finset.le_sup' (fun v => ⟪v, z⟫ / ε) hu))

/-- **Log-Sum-Exp Sandwich Bound (`eq:polyhedrallogsumexpbound-esoteric`, `main.tex:2601–2608`)**:
`ρ z - ε * Real.log (polarVertices ρ hpoly).card ≤ F_ε z ≤ ρ z`. -/
theorem polyhedralLogSumExp_bounds {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε) (z : Euc d) :
    ρ z - ε * Real.log (polarVertices ρ hpoly).card ≤
      polyhedralLogSumExp (polarVertices ρ hpoly) ε z ∧
      polyhedralLogSumExp (polarVertices ρ hpoly) ε z ≤ ρ z := by
  let U := polarVertices ρ hpoly
  have hU : U.Nonempty := polarVertices_nonempty ρ hpoly
  have hlo := mul_le_mul_of_nonneg_left (U.sup'_le_logSumExp hU (fun u => ⟪u, z⟫ / ε)) hε.le
  have hhi := mul_le_mul_of_nonneg_left
    (U.logSumExp_le_sup'_add_log_card hU (fun u => ⟪u, z⟫ / ε)) hε.le
  rw [sup'_div_pos_eq hU hε z, ← polyhedralNorm_eq_sup_polarVertices hpoly z] at hlo hhi
  rw [mul_div_cancel₀ _ hε.ne'] at hlo; rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hhi
  rw [polyhedralLogSumExp_eq_finset_logSumExp hU ε z]; exact ⟨by linarith, by linarith⟩

/-- Uniform error bound `|F_ε z - ρ z| ≤ ε * Real.log N`. -/
theorem abs_polyhedralLogSumExp_sub_le {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε) (z : Euc d) :
    |polyhedralLogSumExp (polarVertices ρ hpoly) ε z - ρ z| ≤
      ε * Real.log (polarVertices ρ hpoly).card := by
  obtain ⟨h1, h2⟩ := polyhedralLogSumExp_bounds hpoly hε z
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Uniform Convergence (`main.tex:2609–2612`)**: `F_ε → ρ` uniformly on `Euc d` as `ε → 0⁺`. -/
theorem polyhedralLogSumExp_uniform_tendsto {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z : Euc d,
      |polyhedralLogSumExp (polarVertices ρ hpoly) ε z - ρ z| < δ := by
  have hlog_nn : 0 ≤ Real.log ((polarVertices ρ hpoly).card : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (polarVertices_nonempty ρ hpoly).card_pos)
  refine ⟨δ / (Real.log ((polarVertices ρ hpoly).card : ℝ) + 1),
    div_pos hδ (by linarith), fun ε hε z => ?_⟩
  have hbound := abs_polyhedralLogSumExp_sub_le hpoly hε.1 z
  have h1 : ε * Real.log ((polarVertices ρ hpoly).card : ℝ) ≤
      ε * (Real.log ((polarVertices ρ hpoly).card : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.1.le
  linarith [(lt_div_iff₀ (by linarith)).mp hε.2]

/-- Gibbs--Boltzmann softmax weights `p_u(z) := exp(⟪u, z⟫ / ε) / ∑_{r ∈ U} exp(⟪r, z⟫ / ε)`
(`main.tex:2618–2626`). -/
noncomputable def polyhedralSoftmax {d : ℕ} (U : Finset (Euc d)) (ε : ℝ) (z u : Euc d) : ℝ :=
  U.softmax (fun r => ⟪r, z⟫ / ε) u

/-- Definitional unfolding of `polyhedralSoftmax`. -/
theorem polyhedralSoftmax_def {d : ℕ} (U : Finset (Euc d)) (ε : ℝ) (z u : Euc d) :
    polyhedralSoftmax U ε z u = U.softmax (fun r => ⟪r, z⟫ / ε) u := rfl

/-- Explicit fraction formula for `polyhedralSoftmax`. -/
@[simp, grind =]
theorem polyhedralSoftmax_apply {d : ℕ} (U : Finset (Euc d)) (ε : ℝ) (z u : Euc d) :
    polyhedralSoftmax U ε z u =
      Real.exp (⟪u, z⟫ / ε) / ∑ r ∈ U, Real.exp (⟪r, z⟫ / ε) := rfl

/-- Strict positivity of `polyhedralSoftmax` weights when `U.Nonempty`. -/
theorem polyhedralSoftmax_pos {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty) (ε : ℝ)
    (z u : Euc d) : 0 < polyhedralSoftmax U ε z u := Finset.softmax_pos hU _ u

/-- Nonnegativity of `polyhedralSoftmax` weights. -/
theorem polyhedralSoftmax_nonneg {d : ℕ} (U : Finset (Euc d)) (ε : ℝ) (z u : Euc d) :
    0 ≤ polyhedralSoftmax U ε z u := Finset.softmax_nonneg U _ u

/-- Partition-of-unity property `∑ u ∈ U, polyhedralSoftmax U ε z u = 1`. -/
@[grind =]
theorem sum_polyhedralSoftmax {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty) (ε : ℝ)
    (z : Euc d) : ∑ u ∈ U, polyhedralSoftmax U ε z u = 1 := Finset.sum_softmax hU _

private lemma contDiff_exp_inner_div {d : ℕ} (u : Euc d) (ε : ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) fun z : Euc d => Real.exp (⟪u, z⟫ / ε) :=
  (((innerSL ℝ u).contDiff).div_const ε).exp

private lemma hasFDerivAt_exp_inner_div {d : ℕ} (u : Euc d) (ε : ℝ) (z : Euc d) :
    HasFDerivAt (fun x : Euc d => Real.exp (⟪u, x⟫ / ε))
      ((Real.exp (⟪u, z⟫ / ε) * ε⁻¹) • innerSL ℝ u) z := by
  have hlin : HasFDerivAt (fun x : Euc d => ⟪u, x⟫ / ε) (ε⁻¹ • innerSL ℝ u) z := by
    simpa [div_eq_inv_mul, smul_eq_mul] using ((innerSL ℝ u).hasFDerivAt).const_mul ε⁻¹
  simpa [smul_smul] using hlin.exp

private lemma hasFDerivAt_sum_exp_inner_div {d : ℕ} (U : Finset (Euc d)) (ε : ℝ) (z : Euc d) :
    HasFDerivAt (fun x : Euc d => ∑ u ∈ U, Real.exp (⟪u, x⟫ / ε))
      (∑ u ∈ U, (Real.exp (⟪u, z⟫ / ε) * ε⁻¹) • innerSL ℝ u) z := by
  convert HasFDerivAt.sum (u := U) fun u _ => hasFDerivAt_exp_inner_div u ε z using 1
  ext x; simp

/-- Global $C^\infty$ smoothness (`ContDiff ℝ (∞ : ℕ∞ω)`) of `polyhedralLogSumExp U ε`. -/
theorem polyhedralLogSumExp_contDiff {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty) (ε : ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (polyhedralLogSumExp U ε) := by
  have hprod : ContDiff ℝ (∞ : ℕ∞ω) fun z : Euc d =>
      (U.card : ℝ)⁻¹ * ∑ u ∈ U, Real.exp (⟪u, z⟫ / ε) :=
    contDiff_const.mul (ContDiff.sum fun u _ => contDiff_exp_inner_div u ε)
  exact contDiff_const.mul (hprod.log fun z => mul_ne_zero
    (inv_ne_zero (Nat.cast_ne_zero.mpr hU.card_pos.ne')) (Finset.sum_exp_pos hU _).ne')

private lemma sum_exp_mul_inner_div {d : ℕ} (U : Finset (Euc d)) (ε : ℝ) (z v : Euc d) :
    (∑ u ∈ U, Real.exp (⟪u, z⟫ / ε) * ε⁻¹ * ⟪u, v⟫ =
      ε⁻¹ * ∑ u ∈ U, Real.exp (⟪u, z⟫ / ε) * ⟪u, v⟫) ∧
    ∀ S : ℝ, ∑ u ∈ U, (Real.exp (⟪u, z⟫ / ε) / S) * ⟪u, v⟫ =
      (∑ u ∈ U, Real.exp (⟪u, z⟫ / ε) * ⟪u, v⟫) / S :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
   fun S => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring⟩

/-- `HasFDerivAt` for `polyhedralLogSumExp U ε` in terms of the softmax barycenter. -/
theorem hasFDerivAt_polyhedralLogSumExp {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (z : Euc d) :
    HasFDerivAt (polyhedralLogSumExp U ε)
      (innerSL ℝ (∑ u ∈ U, polyhedralSoftmax U ε z u • u)) z := by
  let S : ℝ := ∑ r ∈ U, Real.exp (⟪r, z⟫ / ε)
  have hS_pos : 0 < S := Finset.sum_exp_pos hU _
  have hcard : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.card_pos.ne'
  have hlog := ((hasFDerivAt_sum_exp_inner_div U ε z).const_mul (U.card : ℝ)⁻¹).log
    (mul_ne_zero (inv_ne_zero hcard) hS_pos.ne')
  refine (hlog.const_mul ε).congr_fderiv ?_; ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    innerSL_apply_apply, sum_inner, real_inner_smul_left, polyhedralSoftmax_apply]
  change ε * (((U.card : ℝ)⁻¹ * S)⁻¹ * ((U.card : ℝ)⁻¹ *
      ∑ u ∈ U, Real.exp (⟪u, z⟫ / ε) * ε⁻¹ * ⟪u, v⟫)) =
    ∑ u ∈ U, Real.exp (⟪u, z⟫ / ε) / S * ⟪u, v⟫
  obtain ⟨hL, hR⟩ := sum_exp_mul_inner_div U ε z v
  rw [hL, hR S]; field_simp [hε, hcard, hS_pos.ne']

/-- Exact gradient formula `∇ F_ε(z) = ∑_{u ∈ U} p_u(z) u` (`main.tex:2632–2637`). -/
theorem gradient_polyhedralLogSumExp {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (z : Euc d) :
    gradient (polyhedralLogSumExp U ε) z = ∑ u ∈ U, polyhedralSoftmax U ε z u • u :=
  (hasGradientAt_iff_hasFDerivAt.mpr ((hasFDerivAt_polyhedralLogSumExp hU hε z).congr_fderiv
    (by ext v; simp [InnerProductSpace.toDual_apply_apply]))).gradient

/-- Exact Fréchet derivative formula for `polyhedralLogSumExp U ε`. -/
theorem fderiv_polyhedralLogSumExp_apply {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (z v : Euc d) :
    fderiv ℝ (polyhedralLogSumExp U ε) z v = ⟪∑ u ∈ U, polyhedralSoftmax U ε z u • u, v⟫ := by
  rw [(hasFDerivAt_polyhedralLogSumExp hU hε z).fderiv, innerSL_apply_apply]

/-- Smoothness (`ContDiff ℝ (∞ : ℕ∞ω)`) of `polyhedralSoftmax U ε · u` when `U.Nonempty`. -/
theorem polyhedralSoftmax_contDiff {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    (ε : ℝ) (u : Euc d) :
    ContDiff ℝ (∞ : ℕ∞ω) fun z : Euc d => polyhedralSoftmax U ε z u :=
  (contDiff_exp_inner_div u ε).div (ContDiff.sum fun r _ => contDiff_exp_inner_div r ε)
    fun z => (Finset.sum_exp_pos hU fun r => ⟪r, z⟫ / ε).ne'

/-- Smoothness (`ContDiff ℝ (∞ : ℕ∞ω)`) of `gradient (polyhedralLogSumExp U ε)`. -/
theorem gradient_polyhedralLogSumExp_contDiff {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ (∞ : ℕ∞ω) (gradient (polyhedralLogSumExp U ε)) := by
  rw [show gradient (polyhedralLogSumExp U ε) = fun z => ∑ u ∈ U, polyhedralSoftmax U ε z u • u
    from funext (gradient_polyhedralLogSumExp hU hε)]
  exact ContDiff.sum fun u _ => (polyhedralSoftmax_contDiff hU ε u).smul contDiff_const

private lemma inner_fderiv_gradient_eq {d : ℕ} {F : Euc d → ℝ} {z v w : Euc d}
    (hgd : DifferentiableAt ℝ (gradient F) z) :
    fderiv ℝ (fderiv ℝ F) z v w = ⟪fderiv ℝ (gradient F) z v, w⟫ := by
  let D := (InnerProductSpace.toDual ℝ (Euc d)).toContinuousLinearMap
  have hcomp : HasFDerivAt (fderiv ℝ F) (D.comp (fderiv ℝ (gradient F) z)) z := by
    rw [← toDual_comp_gradient]; exact D.hasFDerivAt.comp z hgd.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  simp [D, InnerProductSpace.toDual_apply_apply]

private lemma hasFDerivAt_polyhedralSoftmax {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (z u : Euc d) :
    HasFDerivAt (fun x : Euc d => polyhedralSoftmax U ε x u)
      ((ε⁻¹ * polyhedralSoftmax U ε z u) •
        innerSL ℝ (u - gradient (polyhedralLogSumExp U ε) z)) z := by
  let S : Euc d → ℝ := fun x => ∑ r ∈ U, Real.exp (⟪r, x⟫ / ε)
  have hS_pos : 0 < S z := Finset.sum_exp_pos hU _
  have hinv : HasFDerivAt (fun x : Euc d => (S x)⁻¹)
      ((-(S z ^ 2)⁻¹) • (∑ r ∈ U, (Real.exp (⟪r, z⟫ / ε) * ε⁻¹) • innerSL ℝ r)) z :=
    (hasDerivAt_inv hS_pos.ne').comp_hasFDerivAt z (hasFDerivAt_sum_exp_inner_div U ε z)
  rw [show (fun x : Euc d => polyhedralSoftmax U ε x u) =
      (fun x : Euc d => Real.exp (⟪u, x⟫ / ε)) * (fun x : Euc d => (S x)⁻¹) from
    funext fun x => by simp [polyhedralSoftmax_apply, S, div_eq_mul_inv]]
  refine ((hasFDerivAt_exp_inner_div u ε z).mul hinv).congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    innerSL_apply_apply, inner_sub_left, gradient_polyhedralLogSumExp hU hε z, sum_inner,
    real_inner_smul_left, polyhedralSoftmax_apply, mul_sub]
  dsimp only [S]; obtain ⟨hL, hT⟩ := sum_exp_mul_inner_div U ε z v
  rw [hT (∑ s ∈ U, Real.exp (⟪s, z⟫ / ε)), hL]
  have hS_ne : (∑ s ∈ U, Real.exp (⟪s, z⟫ / ε)) ≠ 0 := hS_pos.ne'
  field_simp [hS_ne, hε]; ring

/-- Fréchet derivative of `gradient (polyhedralLogSumExp U ε)` at `z` in direction `v`. -/
theorem fderiv_gradient_polyhedralLogSumExp_apply {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (z v : Euc d) :
    fderiv ℝ (gradient (polyhedralLogSumExp U ε)) z v =
      ∑ u ∈ U, (ε⁻¹ * polyhedralSoftmax U ε z u *
        ⟪u - gradient (polyhedralLogSumExp U ε) z, v⟫) • u := by
  have hsum : HasFDerivAt (fun x => ∑ u ∈ U, polyhedralSoftmax U ε x u • u)
      (∑ u ∈ U, ((ε⁻¹ * polyhedralSoftmax U ε z u) •
        innerSL ℝ (u - gradient (polyhedralLogSumExp U ε) z)).smulRight u) z := by
    convert HasFDerivAt.sum (u := U) fun u _ =>
      (hasFDerivAt_polyhedralSoftmax hU hε z u).smul_const u using 1
    ext x; simp
  rw [← funext (gradient_polyhedralLogSumExp hU hε)] at hsum; rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply, mul_assoc]

/-- **Hessian Formula (`eq:polyhedrallogsumexphessian-esoteric`, `main.tex:2640–2652`)**:
`D² F_ε(z)[v, w] = ε⁻¹ ∑_{u ∈ U} p_u(z) ⟪u - ∇ F_ε(z), v⟫ ⟪u - ∇ F_ε(z), w⟫`. -/
theorem hessian_polyhedralLogSumExp {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (z v w : Euc d) :
    fderiv ℝ (fderiv ℝ (polyhedralLogSumExp U ε)) z v w =
      ε⁻¹ * ∑ u ∈ U, polyhedralSoftmax U ε z u *
        ⟪u - gradient (polyhedralLogSumExp U ε) z, v⟫ *
        ⟪u - gradient (polyhedralLogSumExp U ε) z, w⟫ := by
  let g := gradient (polyhedralLogSumExp U ε) z
  have hgd : DifferentiableAt ℝ (gradient (polyhedralLogSumExp U ε)) z :=
    ((gradient_polyhedralLogSumExp_contDiff hU hε).differentiable (by simp)).differentiableAt
  rw [inner_fderiv_gradient_eq hgd,
    fderiv_gradient_polyhedralLogSumExp_apply hU hε z v, sum_inner]
  have hmean : ∑ u ∈ U, polyhedralSoftmax U ε z u * ⟪u - g, v⟫ = 0 := by
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_polyhedralSoftmax hU]
    simp [g, gradient_polyhedralLogSumExp hU hε z, sum_inner, real_inner_smul_left]
  calc
    ∑ u ∈ U, ⟪(ε⁻¹ * polyhedralSoftmax U ε z u * ⟪u - g, v⟫) • u, w⟫
      = ε⁻¹ * ∑ u ∈ U, polyhedralSoftmax U ε z u * ⟪u - g, v⟫ * (⟪u - g, w⟫ + ⟪g, w⟫) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [real_inner_smul_left]; simp only [inner_sub_left]; ring
    _ = ε⁻¹ * (∑ u ∈ U, polyhedralSoftmax U ε z u * ⟪u - g, v⟫ * ⟪u - g, w⟫ +
          (∑ u ∈ U, polyhedralSoftmax U ε z u * ⟪u - g, v⟫) * ⟪g, w⟫) := by
        refine congrArg (ε⁻¹ * ·) ?_; simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ = ε⁻¹ * ∑ u ∈ U, polyhedralSoftmax U ε z u * ⟪u - g, v⟫ * ⟪u - g, w⟫ := by
        rw [hmean, zero_mul, add_zero]

/-- **Positive Definiteness of the Hessian (`main.tex:2655–2670`)**: when `U` affinely spans
`Euc d` and `0 < ε`, the Hessian `D² F_ε(z)` is strictly positive definite everywhere. -/
theorem hessian_polyhedralLogSumExp_pos {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    (hspan : affineSpan ℝ (U : Set (Euc d)) = ⊤) {ε : ℝ} (hε : 0 < ε) (z : Euc d)
    {v : Euc d} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (polyhedralLogSumExp U ε)) z v v := by
  rw [hessian_polyhedralLogSumExp hU hε.ne' z v v]
  let g := gradient (polyhedralLogSumExp U ε) z
  have hnn : ∀ u ∈ U, 0 ≤ polyhedralSoftmax U ε z u * ⟪u - g, v⟫ * ⟪u - g, v⟫ := fun u _ => by
    rw [mul_assoc]; exact mul_nonneg (polyhedralSoftmax_nonneg U ε z u) (mul_self_nonneg _)
  refine lt_of_le_of_ne (mul_nonneg (inv_nonneg.mpr hε.le) (Finset.sum_nonneg hnn)) fun heq => ?_
  have hzero := (mul_eq_zero.mp heq.symm).resolve_left (inv_ne_zero hε.ne')
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hzero
  have hu_eq : ∀ u ∈ U, ⟪u, v⟫ = ⟪g, v⟫ := fun u hu => by
    have hprod := hzero u hu; rw [mul_assoc, mul_eq_zero] at hprod
    have hsq := mul_self_eq_zero.mp (hprod.resolve_left (polyhedralSoftmax_pos hU ε z u).ne')
    exact sub_eq_zero.mp (by simpa [inner_sub_left] using hsq)
  obtain ⟨u₀, hu₀⟩ := hU
  let A : AffineSubspace ℝ (Euc d) :=
    { carrier := {y : Euc d | ⟪y, v⟫ = ⟪u₀, v⟫}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_left,
          real_inner_smul_left, inner_sub_left] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃]; ring }
  have hle : affineSpan ℝ (U : Set (Euc d)) ≤ A := affineSpan_le.mpr fun u hu => by
    change ⟪u, v⟫ = ⟪u₀, v⟫; rw [hu_eq u (Finset.mem_coe.mp hu), hu_eq u₀ hu₀]
  rw [hspan, top_le_iff] at hle
  have hv_mem : u₀ + v ∈ A := hle ▸ trivial
  change ⟪u₀ + v, v⟫ = ⟪u₀, v⟫ at hv_mem; rw [inner_add_left] at hv_mem
  exact hv (inner_self_eq_zero.mp (by linarith : ⟪v, v⟫ = 0))

/-- **Strict Monotonicity of `∇ F_ε` (`main.tex:2672–2686`)**: for `x ≠ y`,
`0 < ⟪∇ F_ε(x) - ∇ F_ε(y), x - y⟫`. -/
theorem gradient_polyhedralLogSumExp_strictMono {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    (hspan : affineSpan ℝ (U : Set (Euc d)) = ⊤) {ε : ℝ} (hε : 0 < ε)
    {x y : Euc d} (hxy : x ≠ y) :
    0 < ⟪gradient (polyhedralLogSumExp U ε) x - gradient (polyhedralLogSumExp U ε) y,
      x - y⟫ := by
  let v := x - y; have hv : v ≠ 0 := sub_ne_zero.mpr hxy
  let g := gradient (polyhedralLogSumExp U ε)
  have hg_diff : Differentiable ℝ g :=
    (gradient_polyhedralLogSumExp_contDiff hU hε.ne').differentiable (by simp)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪g (y + s • v), v⟫)
      (fderiv ℝ (fderiv ℝ (polyhedralLogSumExp U ε)) (y + t • v) v v) t := fun t => by
    have hline : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      simpa using (hasDerivAt_id t |>.smul_const v).const_add y
    have hgrad := HasFDerivAt.comp_hasDerivAt t (hg_diff (y + t • v)).hasFDerivAt hline
    simpa only [Function.comp_apply, inner_zero_right, zero_add,
      inner_fderiv_gradient_eq (hg_diff (y + t • v))] using
      HasDerivAt.inner ℝ hgrad (hasDerivAt_const t v)
  have hlt := strictMono_of_hasDerivAt_pos hderiv
    (fun t => hessian_polyhedralLogSumExp_pos hU hspan hε (y + t • v) hv) zero_lt_one
  simp only [zero_smul, add_zero, one_smul, v, add_sub_cancel] at hlt
  rw [inner_sub_left]; linarith

/-- **Global Injectivity of `∇ F_ε` (`main.tex:2672–2686`)**. -/
theorem gradient_polyhedralLogSumExp_injective {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    (hspan : affineSpan ℝ (U : Set (Euc d)) = ⊤) {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (gradient (polyhedralLogSumExp U ε)) := fun _ _ heq => by
  by_contra hne
  have hpos := gradient_polyhedralLogSumExp_strictMono hU hspan hε hne
  rw [heq, sub_self, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

private lemma exists_clm_equiv_fderiv_gradient {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    (hspan : affineSpan ℝ (U : Set (Euc d)) = ⊤) {ε : ℝ} (hε : 0 < ε) (x : Euc d) :
    ∃ e : Euc d ≃L[ℝ] Euc d,
      (e : Euc d →L[ℝ] Euc d) = fderiv ℝ (gradient (polyhedralLogSumExp U ε)) x := by
  let T := fderiv ℝ (gradient (polyhedralLogSumExp U ε)) x
  have hgd : DifferentiableAt ℝ (gradient (polyhedralLogSumExp U ε)) x :=
    ((gradient_polyhedralLogSumExp_contDiff hU hε.ne').differentiable (by simp)).differentiableAt
  have hT_inj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    have hpos := hessian_polyhedralLogSumExp_pos hU hspan hε x hv0
    rw [inner_fderiv_gradient_eq hgd, show fderiv ℝ (gradient (polyhedralLogSumExp U ε)) x v = 0
      from hv, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap
    ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩).toContinuousLinearEquiv,
    by ext v; rfl⟩

/-- **Global $C^\infty$ Diffeomorphism (`main.tex:2686–2697`)**: `∇ F_ε` is a global $C^\infty$
diffeomorphism (`OpenPartialHomeomorph` with `source = Set.univ`, smooth forward map, and smooth
inverse on its open range `A_ε := Set.range (∇ F_ε)`). -/
theorem exists_diffeomorphism_gradient_polyhedralLogSumExp {d : ℕ} {U : Finset (Euc d)}
    (hU : U.Nonempty) (hspan : affineSpan ℝ (U : Set (Euc d)) = ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : OpenPartialHomeomorph (Euc d) (Euc d),
      (Φ : Euc d → Euc d) = gradient (polyhedralLogSumExp U ε) ∧
      Φ.source = Set.univ ∧
      Φ.target = Set.range (gradient (polyhedralLogSumExp U ε)) ∧
      ContDiff ℝ (∞ : ℕ∞ω) Φ ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) Φ.symm Φ.target := by
  classical
  let g := gradient (polyhedralLogSumExp U ε); let A := Set.range g
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g := gradient_polyhedralLogSumExp_contDiff hU hε.ne'
  have hg_inj : Function.Injective g := gradient_polyhedralLogSumExp_injective hU hspan hε
  let gInv : Euc d → Euc d := fun y => if hy : y ∈ A then hy.choose else 0
  have hgInv_right : ∀ y ∈ A, g (gInv y) = y := fun y hy => by
    simp only [gInv, hy, ↓reduceDIte]; exact hy.choose_spec
  have hloc : ∀ x : Euc d, ∃ Θ : OpenPartialHomeomorph (Euc d) (Euc d),
      (Θ : Euc d → Euc d) = g ∧ x ∈ Θ.source ∧ ContDiffOn ℝ (∞ : ℕ∞ω) Θ.symm Θ.target := by
    intro x; obtain ⟨e, he⟩ := exists_clm_equiv_fderiv_gradient hU hspan hε x
    obtain ⟨Θ, hΘ, hxΘ, _, hΘ_symm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
      hg_cd.contDiffOn isOpen_univ (Set.mem_univ x) (by simp) he
    exact ⟨Θ, hΘ, hxΘ, hΘ_symm⟩
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun y ⟨x, hx⟩ => by
    subst hx; obtain ⟨Θ, hΘ, hxΘ, -⟩ := hloc x
    exact Filter.mem_of_superset (Θ.open_target.mem_nhds (hΘ ▸ Θ.map_source hxΘ))
      fun z hz => ⟨Θ.symm z, by rw [← hΘ]; exact Θ.right_inv hz⟩
  have hgInv_cd : ContDiffOn ℝ (∞ : ℕ∞ω) gInv A := by
    rintro y ⟨x, rfl⟩; obtain ⟨Θ, hΘ, hxΘ, hΘ_symm⟩ := hloc x
    have hyΘ : g x ∈ Θ.target := hΘ ▸ Θ.map_source hxΘ
    have hev : Θ.symm =ᶠ[𝓝 (g x)] gInv :=
      Filter.eventually_of_mem (Θ.open_target.mem_nhds hyΘ) fun z hz => hg_inj (by
        rw [hgInv_right z ⟨Θ.symm z, hΘ ▸ Θ.right_inv hz⟩, ← hΘ, Θ.right_inv hz])
    exact ((hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hyΘ)).congr_of_eventuallyEq
      hev.symm).contDiffWithinAt
  exact ⟨{
      toFun := g, invFun := gInv, source := Set.univ, target := A,
      map_source' := fun x _ => Set.mem_range_self x, map_target' := fun _ _ => Set.mem_univ _,
      left_inv' := fun x _ => hg_inj (hgInv_right (g x) (Set.mem_range_self x)),
      right_inv' := hgInv_right, open_source := isOpen_univ, open_target := hA_open,
      continuousOn_toFun := hg_cd.continuous.continuousOn,
      continuousOn_invFun := hgInv_cd.continuousOn }, rfl, rfl, rfl, hg_cd, hgInv_cd⟩

/-- Openness of `A_ε := Set.range (∇ F_ε)` (`main.tex:2690–2697`). -/
theorem isOpen_range_gradient_polyhedralLogSumExp {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    (hspan : affineSpan ℝ (U : Set (Euc d)) = ⊤) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (Set.range (gradient (polyhedralLogSumExp U ε))) := by
  obtain ⟨Φ, -, -, htarget, -⟩ := exists_diffeomorphism_gradient_polyhedralLogSumExp hU hspan hε
  exact htarget ▸ Φ.open_target

/-- **Interior Polar Containment (`main.tex:2692–2697, 2757–2763`)**:
`Set.range (∇ F_ε) ⊆ interior (polarPolytope ρ hpoly : Set (Euc d))`. -/
theorem range_gradient_polyhedralLogSumExp_subset_interior {d : ℕ}
    (ρ : Seminorm ℝ (Euc d)) (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ))
    {ε : ℝ} (hε : 0 < ε) :
    Set.range (gradient (polyhedralLogSumExp (polarVertices ρ hpoly) ε)) ⊆
      interior (polarPolytope ρ hpoly : Set (Euc d)) := by
  let U := polarVertices ρ hpoly; have hU : U.Nonempty := polarVertices_nonempty ρ hpoly
  let hK' := isCenteredSymmetricConvexBody_polarPolytope ρ hpoly
  rintro _ ⟨z, rfl⟩; let ξ := gradient (polyhedralLogSumExp U ε) z
  have hξ_mem : ξ ∈ (polarPolytope ρ hpoly : Set (Euc d)) := by
    rw [show ξ = ∑ u ∈ U, polyhedralSoftmax U ε z u • u from
      gradient_polyhedralLogSumExp hU hε.ne' z]
    exact hK'.convex.sum_mem (fun u _ => polyhedralSoftmax_nonneg U ε z u)
      (sum_polyhedralSoftmax hU ε z) fun u hu =>
      convexHull_polarVertices_eq ρ hpoly ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)
  rw [hK'.mem_interior_iff_gauge_lt_one]
  refine lt_of_le_of_ne (hK'.mem_iff_gauge_le_one.mp hξ_mem) fun heq => ?_
  rw [polarPolytope_def, ConvexBody.gauge_polarBody_eq_innerSupportFun] at heq
  obtain ⟨x, hxP, hx_eq⟩ :=
    (polyhedralUnitConvexBody ρ hpoly).exists_mem_inner_eq_innerSupportFun ξ
  rw [heq] at hx_eq
  have hdot : ∑ u ∈ U, polyhedralSoftmax U ε z u * ⟪x, u⟫ = 1 := by
    rw [← hx_eq, show ξ = ∑ u ∈ U, polyhedralSoftmax U ε z u • u from
      gradient_polyhedralLogSumExp hU hε.ne' z, inner_sum]
    exact Finset.sum_congr rfl fun u _ => (real_inner_smul_right x u _).symm
  have hsum_eq : ∑ u ∈ U, polyhedralSoftmax U ε z u * (1 - ⟪x, u⟫) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_polyhedralSoftmax hU ε z, hdot,
      sub_self]
  have hnn : ∀ u ∈ U, 0 ≤ polyhedralSoftmax U ε z u * (1 - ⟪x, u⟫) := fun u hu => by
    have hu_mem : u ∈ polarPolytope ρ hpoly := by
      rw [← SetLike.mem_coe, ← convexHull_polarVertices_eq]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)
    exact mul_nonneg (polyhedralSoftmax_nonneg U ε z u)
      (sub_nonneg.mpr (mem_polarPolytope_iff.mp hu_mem x hxP))
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum_eq
  obtain ⟨u₀, hu₀⟩ := polarVertices_nonempty ρ hpoly
  have h1 : ⟪x, u₀⟫ = 1 := by
    linarith [(mul_eq_zero.mp (hsum_eq u₀ hu₀)).resolve_left
      (polyhedralSoftmax_pos hU ε z u₀).ne']
  have h2 : ⟪x, -u₀⟫ = 1 := by
    linarith [(mul_eq_zero.mp (hsum_eq (-u₀) (neg_mem_polarVertices_iff.mpr hu₀))).resolve_left
      (polyhedralSoftmax_pos hU ε z (-u₀)).ne']
  rw [inner_neg_right, h1] at h2; linarith

/-- Evenness of `polyhedralLogSumExp U ε` for any centrally symmetric `U` (`main.tex:2715–2717`).
-/
theorem polyhedralLogSumExp_neg {d : ℕ} {U : Finset (Euc d)}
    (hsym : ∀ u ∈ U, -u ∈ U) (ε : ℝ) (z : Euc d) :
    polyhedralLogSumExp U ε (-z) = polyhedralLogSumExp U ε z := by
  simp only [polyhedralLogSumExp_apply]; congr 3
  refine Finset.sum_bij (fun u _ => -u) (fun u hu => hsym u hu)
    (fun _ _ _ _ h => neg_inj.mp h) (fun u hu => ⟨-u, hsym u hu, neg_neg u⟩)
    fun u _ => by simp only [inner_neg_left, inner_neg_right]

/-- Vanishing of `polyhedralLogSumExp U ε 0` when `U.Nonempty` (`main.tex:2718–2720`). -/
theorem polyhedralLogSumExp_zero {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty) (ε : ℝ) :
    polyhedralLogSumExp U ε 0 = 0 := by
  have hcard : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.card_pos.ne'
  simp [polyhedralLogSumExp_apply, inv_mul_cancel₀ hcard]

/-- Vanishing of `∇ F_ε(0)` for any nonempty centrally symmetric `U` (`main.tex:2721–2724`). -/
@[simp]
theorem gradient_polyhedralLogSumExp_zero {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    (hsym : ∀ u ∈ U, -u ∈ U) {ε : ℝ} (hε : ε ≠ 0) :
    gradient (polyhedralLogSumExp U ε) 0 = 0 := by
  rw [gradient_polyhedralLogSumExp hU hε 0]
  have hsum0 : ∑ u ∈ U, u = 0 := by
    have hbij : ∑ u ∈ U, (-u) = ∑ u ∈ U, u :=
      Finset.sum_bij (fun u _ => -u) (fun u hu => hsym u hu)
        (fun _ _ _ _ h => neg_inj.mp h) (fun u hu => ⟨-u, hsym u hu, neg_neg u⟩) fun _ _ => rfl
    rw [Finset.sum_neg_distrib] at hbij
    have h2 : (2 : ℝ) • ∑ u ∈ U, u = 0 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      exact add_eq_zero_iff_neg_eq.mpr hbij
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  simp only [polyhedralSoftmax_apply, inner_zero_right, zero_div, Real.exp_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one, one_div]
  rw [← Finset.smul_sum, hsum0, smul_zero]

/-- Identity `bregmanFn F_ε 0 = F_ε` when `U` is nonempty and centrally symmetric
(`main.tex:2725–2730`). -/
@[simp]
theorem bregmanFn_polyhedralLogSumExp_zero {d : ℕ} {U : Finset (Euc d)} (hU : U.Nonempty)
    (hsym : ∀ u ∈ U, -u ∈ U) {ε : ℝ} (hε : ε ≠ 0) :
    bregmanFn (polyhedralLogSumExp U ε) 0 = polyhedralLogSumExp U ε := by
  ext x; rw [bregmanFn_def, polyhedralLogSumExp_zero hU,
    gradient_polyhedralLogSumExp_zero hU hsym hε, inner_zero_left, sub_zero, sub_zero]

end LogSumExpRegularization

/-! ### Part 3: Regularized polyhedral Bregman witnesses and stability -/

section BregmanWitnessAndStability

/-- **Bregman Functionals for Arbitrary Polyhedral Norms
(`cor:polyhedralbregmanwitness-esoteric`, `main.tex:2792–2831`)**: for `2 ≤ d`, any polyhedral
norm `ρ` on `Euc d`, `0 < ε`, and any pin tuple `α : Fin d → Euc d` whose dual points
`∇ F_ε(α j)` are affinely independent, `j ↦ bregmanFn F_ε (α j)` is fold non-degenerate on
`Set.univ`, admissible, and has a good witness for every Borel `1`-rectifiable set `E` with
`0 < μH[1] E`. -/
theorem polyhedralBregmanWitness {d : ℕ} (hd : 2 ≤ d) (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε) {α : Fin d → Euc d}
    (hα : AffineIndependent ℝ
      (fun j => gradient (polyhedralLogSumExp (polarVertices ρ hpoly) ε) (α j))) :
    let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
    IsFoldNondegenerateOn Set.univ (fun j => bregmanFn F (α j)) ∧
      IsAdmissible (fun j => bregmanFn F (α j)) ∧
      ∀ E : Set (Euc d), MeasurableSet E → TauCeti.CountablyRectifiable 1 E → 0 < μH[1] E →
        ∃ j : Fin d, 0 < μH[1] (bregmanFn F (α j) '' E) := by
  let U := polarVertices ρ hpoly; let F := polyhedralLogSumExp U ε
  have hU : U.Nonempty := polarVertices_nonempty ρ hpoly
  have hspan : affineSpan ℝ (U : Set (Euc d)) = ⊤ := affineSpan_polarVertices_eq_top ρ hpoly
  have hF_cd : ContDiff ℝ 2 F := (polyhedralLogSumExp_contDiff hU ε).of_le (by simp)
  have hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v := fun x v hv =>
    hessian_polyhedralLogSumExp_pos hU hspan hε x hv
  have hadm : IsAdmissible (fun j => bregmanFn F (α j)) :=
    bregman_isAdmissible (by omega) hF_cd hF_pd hα
  exact ⟨bregman_isFoldNondegenerate (by omega) hF_cd hF_pd hα, hadm, fun E hEm hEr hpos =>
    goodWitness_of_isAdmissible (fun j => (bregmanFn_contDiff hF_cd (α j)).of_le one_le_two)
      hadm hEm hEr hpos⟩

/-- **Stable Neighbourhoods of Bregman Pins
(`cor:stablepolyhedralbregmanpins-esoteric`, `main.tex:3001–3068`)**: under the hypotheses of
`polyhedralBregmanWitness`, there exist open neighbourhoods `α j ∈ U j` such that every
`β ∈ ∏ j, U j` yields an affinely independent dual tuple, fold non-degenerate admissible Bregman
projections, and for every Borel `1`-rectifiable set `E` with `0 < μH[1] E`, some index `j_E`
has `0 < μH[1] (bregmanFn F_ε β '' E)` for every `β ∈ U j_E`. -/
theorem stablePolyhedralBregmanPins {d : ℕ} (hd : 2 ≤ d) (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε) (α : Fin d → Euc d)
    (hα : AffineIndependent ℝ
      (fun j => gradient (polyhedralLogSumExp (polarVertices ρ hpoly) ε) (α j))) :
    let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
    ∃ U : Fin d → Set (Euc d),
      (∀ j, IsOpen (U j)) ∧ (∀ j, α j ∈ U j) ∧
      (∀ β : Fin d → Euc d, (∀ j, β j ∈ U j) →
        AffineIndependent ℝ (fun j => gradient F (β j)) ∧
        IsFoldNondegenerateOn Set.univ (fun j => bregmanFn F (β j)) ∧
        IsAdmissible (fun j => bregmanFn F (β j))) ∧
      (∀ E : Set (Euc d), MeasurableSet E → TauCeti.CountablyRectifiable 1 E → 0 < μH[1] E →
        ∃ j : Fin d, ∀ β ∈ U j, 0 < μH[1] (bregmanFn F β '' E)) := by
  let Uv := polarVertices ρ hpoly; let F := polyhedralLogSumExp Uv ε
  have hgrad_cont : Continuous (gradient F) :=
    (gradient_polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) hε.ne').continuous
  have hV_open : IsOpen {β : Fin d → Euc d | AffineIndependent ℝ (fun j => gradient F (β j))} :=
    (isOpen_setOfPred_affineIndependent (𝕜 := ℝ) (E := Euc d) (ι := Fin d)).preimage
      (continuous_pi fun j => hgrad_cont.comp (continuous_apply j))
  obtain ⟨U, hU_mem, hU_sub⟩ := isOpen_pi_iff'.mp hV_open α hα
  have h_all : ∀ β : Fin d → Euc d, (∀ j, β j ∈ U j) →
      AffineIndependent ℝ (fun j => gradient F (β j)) ∧
      IsFoldNondegenerateOn Set.univ (fun j => bregmanFn F (β j)) ∧
      IsAdmissible (fun j => bregmanFn F (β j)) := fun β hβ => by
    have hβ_aff : AffineIndependent ℝ (fun j => gradient F (β j)) := hU_sub fun j _ => hβ j
    obtain ⟨hfold, hadm, -⟩ := polyhedralBregmanWitness hd ρ hpoly hε hβ_aff
    exact ⟨hβ_aff, hfold, hadm⟩
  refine ⟨U, fun j => (hU_mem j).1, fun j => (hU_mem j).2, h_all, fun E hEm hEr hpos => ?_⟩
  by_contra hfail; push Not at hfail; choose β hβU hβzero using hfail
  obtain ⟨j, hj_pos⟩ :=
    (polyhedralBregmanWitness hd ρ hpoly hε (h_all β hβU).1).2.2 E hEm hEr hpos
  exact (hβzero j).not_gt hj_pos

end BregmanWitnessAndStability

end Papers.arxiv_2608_10476
