module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12093.K5Axial

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases

/-!
# Exterior-Hub 3D $K_5$ and 2D $K_4$ Warmup Varieties

This module formalizes the exterior-hub 3D $K_5$ variety with its 4D 5-cell Legendre reciprocal
and the classical 2D $K_4$ warmup frames under standard Lean axioms, following Allan McRobie,
*A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 2: Homology of loops*
(`arXiv:2603.12093`, §3.1, lines 199–216, Fig. 5):

1. **Interior vs. exterior-hub 3D $K_5$**: convex-hull membership of `o` in `k5Pos` vs. exterior
   placement `k5ExteriorHubPos`, valence-4 no-three-coplanar uniqueness (`finrank = 1`), mixed
   spoke signs in `k5ExteriorHubAxialWitness`, and exact 4D 5-cell Legendre reciprocity
   (`k5ExteriorLegendreSelfStress`).
2. **2D $K_4$ warmup**: `k4Graph` isomorphism to `⊤ : SimpleGraph K4Node`, planar coned triangle
   `k4ConedTrianglePos` and cross-braced square `k4CrossQuadPos` in $z = 0$ with nonzero axial
   self-stresses and non-degenerate 3D tetrahedral lifts.

The 2D $K_5$ varieties, crossing planarization, Airy dual, and 4D 5-cell lifts continue in
`Papers.arxiv_2603_12093.K5PlanarAndConed`.

## Main declarations

* `Papers.arxiv_2603_12093.k5_hub_mem_convexHull`,
  `Papers.arxiv_2603_12093.k5ExteriorHubPos`,
  `Papers.arxiv_2603_12093.k5ExteriorHub_notMem_convexHull`,
  `Papers.arxiv_2603_12093.k5ExteriorHub_isFourValent`,
  `Papers.arxiv_2603_12093.k5ExteriorHubAxialWitness`,
  `Papers.arxiv_2603_12093.k5ExteriorHub_finrank_axialSelfStress`,
  `Papers.arxiv_2603_12093.k5ExteriorHubAxialWitness_spoke_mixed_signs`,
  `Papers.arxiv_2603_12093.k5ExteriorStressF`,
  `Papers.arxiv_2603_12093.k5ExteriorDualGrad`,
  `Papers.arxiv_2603_12093.k5ExteriorDualPhi`,
  `Papers.arxiv_2603_12093.k5Exterior_legendre_facet_incidence`,
  `Papers.arxiv_2603_12093.k5ExteriorLegendreSelfStress`,
  `Papers.arxiv_2603_12093.k5ExteriorLegendreSelfStress_eq_eighth_axial`
* `Papers.arxiv_2603_12093.K4Node`, `Papers.arxiv_2603_12093.K4Bar`,
  `Papers.arxiv_2603_12093.k4Graph`, `Papers.arxiv_2603_12093.k4GraphIsoCompleteGraph`,
  `Papers.arxiv_2603_12093.k4ConedTrianglePos`,
  `Papers.arxiv_2603_12093.k4ConedTriangleAxialWitness`,
  `Papers.arxiv_2603_12093.k4ConedTriangleLift3D`,
  `Papers.arxiv_2603_12093.k4ConedTriangleLift3D_proj_and_det`,
  `Papers.arxiv_2603_12093.k4CrossQuadPos`, `Papers.arxiv_2603_12093.k4CrossQuadAxialWitness`,
  `Papers.arxiv_2603_12093.k4CrossQuadLift3D`,
  `Papers.arxiv_2603_12093.k4CrossQuadLift3D_proj_and_det`

## Source correspondence

Source file: `main.tex` (§3.1, lines 199–216, Fig. 5):

* 3D interior vs. exterior hub and 4D 5-cell Legendre reciprocal:
  `k5_hub_mem_convexHull`, `k5ExteriorHubPos`, `k5ExteriorHub_notMem_convexHull`,
  `k5ExteriorHub_isFourValent`, `k5ExteriorHubAxialWitness`,
  `k5ExteriorHub_finrank_axialSelfStress`, `k5ExteriorHubAxialWitness_spoke_mixed_signs`,
  `k5ExteriorStressF`, `k5ExteriorDualGrad`, `k5ExteriorDualPhi`,
  `k5Exterior_legendre_facet_incidence`, `k5ExteriorLegendreSelfStress`,
  `k5ExteriorLegendreSelfStress_eq_eighth_axial`.
* 2D $K_4$ warmup (line 199): `k4Graph`, `k4GraphIsoCompleteGraph`,
  `k4ConedTrianglePos`, `k4ConedTriangleAxialWitness`, `k4ConedTriangleLift3D_proj_and_det`,
  `k4CrossQuadPos`, `k4CrossQuadAxialWitness`, `k4CrossQuadLift3D_proj_and_det`.

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Affine Graph

namespace Papers.arxiv_2603_12093

/-! ### Private Algebraic and Combinatorial Helpers -/

private theorem finset_sum_finsupp_single_var {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) (a : α) :
    (∑ x ∈ s, Finsupp.single x (f x)) a = if a ∈ s then f a else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hax : a = x
    · subst hax; simp [hx]
    · simp [hax, Ne.symm hax]

private theorem axialForceOfDensity_sum_eval_var {V E : Type*} [DecidableEq V] {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation)
    (s : Finset G.edgeSet) (w : G.edgeSet → ℝ) (v : G.vertexSet) (i : Fin 3) :
    vecBoundary o (Fin 3 → ℝ)
      (axialForceOfDensity pos o (∑ e ∈ s, Finsupp.single e (w e))) v i =
      ∑ e ∈ s, w e * (pos (o.head e) i - pos (o.tail e) i) *
        ((if o.head e = v then 1 else 0) - (if o.tail e = v then 1 else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s hes ih =>
    rw [Finset.sum_insert hes, Finset.sum_insert hes, map_add, map_add, Finsupp.add_apply,
      Pi.add_apply, ih]
    congr 1
    have hs : axialForceOfDensity pos o (Finsupp.single e (w e)) =
        Finsupp.single e (w e • (pos (o.head e) - pos (o.tail e))) := by
      ext f j
      by_cases hfe : f = e
      · subst hfe; simp [axialForceOfDensity_apply]
      · simp [axialForceOfDensity_apply, Finsupp.single_eq_of_ne hfe]
    rw [hs, vecBoundary_single]
    simp only [Finsupp.sub_apply, Finsupp.single_apply, Pi.sub_apply]
    by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v <;> simp [hh, ht]

private noncomputable def mkAxialSelfStress {V E : Type*} [DecidableEq V] {G : Graph V E}
    [Fintype G.edgeSet] (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation)
    (w : G.edgeSet → ℝ)
    (hbal : ∀ v : G.vertexSet, ∀ i : Fin 3,
      ∑ e : G.edgeSet, w e * (pos (o.head e) i - pos (o.tail e) i) *
        ((if o.head e = v then (1 : ℝ) else 0) - (if o.tail e = v then 1 else 0)) = 0) :
    AxialSelfStress pos o :=
  ⟨∑ e : G.edgeSet, Finsupp.single e (w e), by
    rw [mem_axialSelfStress_iff]
    ext v i
    rw [Finsupp.zero_apply, Pi.zero_apply, axialForceOfDensity_sum_eval_var]
    exact hbal v i⟩

private theorem mkAxialSelfStress_apply {V E : Type*} [DecidableEq V] {G : Graph V E}
    [Fintype G.edgeSet] (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (w : G.edgeSet → ℝ)
    (hbal : ∀ v : G.vertexSet, ∀ i : Fin 3,
      ∑ e : G.edgeSet, w e * (pos (o.head e) i - pos (o.tail e) i) *
        ((if o.head e = v then (1 : ℝ) else 0) - (if o.tail e = v then 1 else 0)) = 0)
    (e : G.edgeSet) : (mkAxialSelfStress pos o w hbal).1 e = w e := by
  classical
  change (∑ f : G.edgeSet, Finsupp.single f (w f)) e = w e
  rw [finset_sum_finsupp_single_var]; simp

private theorem det3_ne_zero_linearIndependent (u₀ u₁ u₂ : Fin 3 → ℝ)
    (hdet : Matrix.det !![u₀ 0, u₀ 1, u₀ 2; u₁ 0, u₁ 1, u₁ 2; u₂ 0, u₂ 1, u₂ 2] ≠ 0) :
    LinearIndependent ℝ ![u₀, u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : ∀ k : Fin 3, u₀ k * c 0 + u₁ k * c 1 + u₂ k * c 2 = 0 := fun k ↦ by
    have hk := congrFun hc k
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hk
    change c 0 * u₀ k + c 1 * u₁ k + c 2 * u₂ k = 0 at hk
    linarith
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![u₀ 0, u₁ 0, u₂ 0; u₀ 1, u₁ 1, u₂ 1; u₀ 2, u₁ 2, u₂ 2]
  have hmul : A *ᵥ c = 0 := by
    ext k; fin_cases k <;>
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hvec _
  have hAdet : A.det ≠ 0 := by
    have hT : A = Matrix.transpose !![u₀ 0, u₀ 1, u₀ 2; u₁ 0, u₁ 1, u₁ 2; u₂ 0, u₂ 1, u₂ 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hT, Matrix.det_transpose]; exact hdet
  have hinv := Matrix.eq_zero_of_mulVec_eq_zero hAdet hmul
  intro i; rw [hinv]; rfl

private theorem k5Tail_apply_var (bar : K5Bar) :
    k5Tail bar = match bar with
      | .a | .b | .c | .w => .o | .p | .y => .v2 | .q | .z => .v3 | .r | .x => .v1 := by
  cases bar <;> rfl

private theorem k5Head_apply_var (bar : K5Bar) :
    k5Head bar = match bar with
      | .a => .v1 | .b => .v2 | .c => .v3 | .w => .v4
      | .p => .v3 | .q => .v1 | .r => .v2 | .x | .y | .z => .v4 := by
  cases bar <;> rfl

private theorem k5Bar_sum {M : Type*} [AddCommMonoid M] (f : k5Graph.edgeSet → M) :
    (∑ e : k5Graph.edgeSet, f e) =
      f ⟨.a, Set.mem_univ _⟩ + f ⟨.b, Set.mem_univ _⟩ + f ⟨.c, Set.mem_univ _⟩ +
        f ⟨.w, Set.mem_univ _⟩ + f ⟨.p, Set.mem_univ _⟩ + f ⟨.q, Set.mem_univ _⟩ +
        f ⟨.r, Set.mem_univ _⟩ + f ⟨.x, Set.mem_univ _⟩ + f ⟨.y, Set.mem_univ _⟩ +
        f ⟨.z, Set.mem_univ _⟩ := by
  have heq : (Finset.univ : Finset k5Graph.edgeSet) =
      ({⟨.a, Set.mem_univ _⟩, ⟨.b, Set.mem_univ _⟩, ⟨.c, Set.mem_univ _⟩,
        ⟨.w, Set.mem_univ _⟩, ⟨.p, Set.mem_univ _⟩, ⟨.q, Set.mem_univ _⟩,
        ⟨.r, Set.mem_univ _⟩, ⟨.x, Set.mem_univ _⟩, ⟨.y, Set.mem_univ _⟩,
        ⟨.z, Set.mem_univ _⟩} : Finset k5Graph.edgeSet) := by decide
  rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-! ### 1. Interior vs. Exterior-Hub 3D $K_5$ and 4D 5-Cell Legendre Reciprocal -/

section K5ExteriorHub

/-- In the canonical interior-hub $K_5$ embedding `k5Pos`, the central hub `o = (0,0,0)` lies
in the convex hull of the four outer tetrahedral vertices `{v1, v2, v3, v4}`. -/
theorem k5_hub_mem_convexHull :
    k5Pos ⟨.o, Set.mem_univ _⟩ ∈
      convexHull ℝ ({k5Pos ⟨.v1, Set.mem_univ _⟩, k5Pos ⟨.v2, Set.mem_univ _⟩,
        k5Pos ⟨.v3, Set.mem_univ _⟩, k5Pos ⟨.v4, Set.mem_univ _⟩} : Set (Fin 3 → ℝ)) := by
  refine mem_convexHull_of_exists_fintype (fun _ : Fin 4 ↦ (1 / 4 : ℝ))
    ![k5Pos ⟨.v1, Set.mem_univ _⟩, k5Pos ⟨.v2, Set.mem_univ _⟩,
      k5Pos ⟨.v3, Set.mem_univ _⟩, k5Pos ⟨.v4, Set.mem_univ _⟩]
    (fun _ ↦ by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> simp) ?_
  change (∑ i : Fin 4, (1 / 4 : ℝ) •
    ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] i) = ![0, 0, 0]
  ext j; fin_cases j <;> norm_num [Fin.sum_univ_four]

/-- Exterior-hub 3D $K_5$ embedding placing the central vertex `o = (-1, -1, -1)` outside the
`v2 v3 v4` face of the regular outer tetrahedron `v1=(1,1,1), v2=(1,-1,-1), v3=(-1,1,-1),
v4=(-1,-1,1)`. -/
@[expose] def k5ExteriorHubPos : k5Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨.o, _⟩ => ![-1, -1, -1] | ⟨.v1, _⟩ => ![1, 1, 1]
  | ⟨.v2, _⟩ => ![1, -1, -1] | ⟨.v3, _⟩ => ![-1, 1, -1] | ⟨.v4, _⟩ => ![-1, -1, 1]

/-- Unfolding identity for `k5ExteriorHubPos`. -/
theorem k5ExteriorHubPos_def :
    k5ExteriorHubPos = fun v : k5Graph.vertexSet ↦ match v.1 with
      | .o => ![-1, -1, -1] | .v1 => ![1, 1, 1]
      | .v2 => ![1, -1, -1] | .v3 => ![-1, 1, -1] | .v4 => ![-1, -1, 1] := by
  ext ⟨v, _⟩ i; cases v <;> rfl

/-- In `k5ExteriorHubPos`, the hub `o` lies strictly outside the convex hull of
`{v1, v2, v3, v4}`, separated by the `v2 v3 v4` face plane `x + y + z = -1`. -/
theorem k5ExteriorHub_notMem_convexHull :
    k5ExteriorHubPos ⟨.o, Set.mem_univ _⟩ ∉
      convexHull ℝ ({k5ExteriorHubPos ⟨.v1, Set.mem_univ _⟩,
        k5ExteriorHubPos ⟨.v2, Set.mem_univ _⟩,
        k5ExteriorHubPos ⟨.v3, Set.mem_univ _⟩,
        k5ExteriorHubPos ⟨.v4, Set.mem_univ _⟩} : Set (Fin 3 → ℝ)) := by
  let H : Set (Fin 3 → ℝ) := {p | -1 ≤ p 0 + p 1 + p 2}
  have hconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  have hsub : ({k5ExteriorHubPos ⟨.v1, Set.mem_univ _⟩,
      k5ExteriorHubPos ⟨.v2, Set.mem_univ _⟩,
      k5ExteriorHubPos ⟨.v3, Set.mem_univ _⟩,
      k5ExteriorHubPos ⟨.v4, Set.mem_univ _⟩} : Set (Fin 3 → ℝ)) ⊆ H := by
    rintro p (rfl | rfl | rfl | rfl) <;> norm_num [H, k5ExteriorHubPos]
  intro hmem
  have h0 := convexHull_min hsub hconv hmem
  norm_num [H, k5ExteriorHubPos] at h0

private def k5ExtIncBars : K5Node → Fin 4 → K5Bar
  | .o => ![.a, .b, .c, .w] | .v1 => ![.a, .q, .r, .x]
  | .v2 => ![.b, .p, .r, .y] | .v3 => ![.c, .p, .q, .z] | .v4 => ![.w, .x, .y, .z]

private def k5ExtIncIdx (v : K5Node) (e : K5Bar) : Fin 4 :=
  if k5ExtIncBars v 0 = e then 0 else if k5ExtIncBars v 1 = e then 1
  else if k5ExtIncBars v 2 = e then 2 else 3

private theorem k5ExtIncIdx_bars (v : K5Node) (i : Fin 4) :
    k5ExtIncIdx v (k5ExtIncBars v i) = i := by
  cases v <;> fin_cases i <;> rfl

private theorem k5ExtIncBars_idx {v : K5Node} {e : K5Bar}
    (he : k5Tail e = v ∨ k5Head e = v) : k5ExtIncBars v (k5ExtIncIdx v e) = e := by
  cases v <;> cases e <;> simp_all [k5ExtIncBars, k5ExtIncIdx, k5Tail_apply_var, k5Head_apply_var]

private def k5ExtIncEquiv (v : k5Graph.vertexSet) :
    Fin 4 ≃ {e : k5Graph.edgeSet // k5Orientation.tail e = v ∨ k5Orientation.head e = v} where
  toFun := fun i ↦ ⟨⟨k5ExtIncBars v.1 i, Set.mem_univ _⟩, by
    rcases v with ⟨v, _⟩
    cases v <;> fin_cases i <;> simp [k5ExtIncBars, k5Tail_apply_var, k5Head_apply_var]⟩
  invFun := fun ⟨⟨e, _⟩, _⟩ ↦ k5ExtIncIdx v.1 e
  left_inv := fun i ↦ k5ExtIncIdx_bars v.1 i
  right_inv := fun ⟨⟨e, _⟩, he⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext
    rcases he with ht | hh
    · exact k5ExtIncBars_idx (Or.inl (congrArg Subtype.val ht))
    · exact k5ExtIncBars_idx (Or.inr (congrArg Subtype.val hh))

private def k5ExtEdgeVec (v : K5Node) (k : Fin 4) (j : Fin 3) : Fin 3 → ℝ :=
  let e : k5Graph.edgeSet := ⟨k5ExtIncBars v (k.succAbove j), Set.mem_univ _⟩
  k5ExteriorHubPos (k5Orientation.head e) - k5ExteriorHubPos (k5Orientation.tail e)

private theorem k5Ext_det_of_node (v : K5Node) (k : Fin 4) :
    Matrix.det !![
      k5ExtEdgeVec v k 0 0, k5ExtEdgeVec v k 0 1, k5ExtEdgeVec v k 0 2;
      k5ExtEdgeVec v k 1 0, k5ExtEdgeVec v k 1 1, k5ExtEdgeVec v k 1 2;
      k5ExtEdgeVec v k 2 0, k5ExtEdgeVec v k 2 1, k5ExtEdgeVec v k 2 2] ≠ 0 := by
  cases v <;> fin_cases k <;>
    · simp only [k5ExtEdgeVec, k5ExtIncBars, k5ExteriorHubPos, k5Orientation_head,
        k5Orientation_tail, k5Head_apply_var, k5Tail_apply_var, Fin.succAbove, Fin.isValue,
        Matrix.det_fin_three, Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val']
      norm_num

/-- Every joint of `k5ExteriorHubPos` has valence 4 with no three incident bars coplanar. -/
theorem k5ExteriorHub_isFourValent :
    IsFourValentNoThreeCoplanar k5ExteriorHubPos k5Orientation := by
  have hloop : ∀ e : k5Graph.edgeSet, k5Orientation.tail e ≠ k5Orientation.head e := by
    rintro ⟨e, _⟩ h; exact k5_tail_ne_head e (congrArg Subtype.val h)
  refine isFourValentNoThreeCoplanar_of_equiv hloop k5ExtIncEquiv ?_
  rintro ⟨v, hv⟩ k
  have hfun : (fun j : Fin 3 ↦
      let e := (k5ExtIncEquiv ⟨v, hv⟩ (k.succAbove j)).1
      k5ExteriorHubPos (k5Orientation.head e) - k5ExteriorHubPos (k5Orientation.tail e)) =
      ![k5ExtEdgeVec v k 0, k5ExtEdgeVec v k 1, k5ExtEdgeVec v k 2] := by
    ext j i; fin_cases j <;> rfl
  rw [hfun]
  exact det3_ne_zero_linearIndependent _ _ _ (k5Ext_det_of_node v k)

private def k5ExtAxialWeight (e : k5Graph.edgeSet) : ℝ :=
  match e.1 with
  | .a => 2 | .b | .c | .w => -2 | .p | .y | .z => 1 | .q | .r | .x => -1

/-- Nonzero purely axial self-stress on the exterior-hub 3D $K_5$ configuration `k5ExteriorHubPos`
with force densities `a ↦ 2`, `{b, c, w} ↦ -2`, `{p, y, z} ↦ 1`, `{q, r, x} ↦ -1`. -/
noncomputable def k5ExteriorHubAxialWitness :
    AxialSelfStress k5ExteriorHubPos k5Orientation :=
  mkAxialSelfStress k5ExteriorHubPos k5Orientation k5ExtAxialWeight (by
    intro ⟨v, _⟩ i
    rw [k5Bar_sum]
    cases v <;> fin_cases i <;>
      simp [k5ExtAxialWeight, k5ExteriorHubPos, k5Orientation_head, k5Orientation_tail,
        k5Head_apply_var, k5Tail_apply_var, Subtype.ext_iff] <;> norm_num)

/-- Bar-wise force density evaluation for `k5ExteriorHubAxialWitness`. -/
@[simp]
theorem k5ExteriorHubAxialWitness_apply (e : k5Graph.edgeSet) :
    k5ExteriorHubAxialWitness.1 e =
      match e.1 with
      | .a => 2 | .b | .c | .w => -2 | .p | .y | .z => 1 | .q | .r | .x => -1 := by
  rw [k5ExteriorHubAxialWitness, mkAxialSelfStress_apply]
  rcases e with ⟨bar, _⟩; cases bar <;> rfl

/-- `k5ExteriorHubAxialWitness` is nonzero. -/
theorem k5ExteriorHubAxialWitness_ne_zero : k5ExteriorHubAxialWitness ≠ 0 := by
  intro h
  have ha := congrArg (fun ω : AxialSelfStress k5ExteriorHubPos k5Orientation ↦
    ω.1 ⟨.a, Set.mem_univ _⟩) h
  simp at ha

/-- The axial self-stress space of the exterior-hub 3D $K_5$ configuration has dimension `1`. -/
theorem k5ExteriorHub_finrank_axialSelfStress :
    Module.finrank ℝ (AxialSelfStress k5ExteriorHubPos k5Orientation) = 1 :=
  (finrank_axialSelfStress_eq_one_of_ne_zero k5Graph_connected k5ExteriorHub_isFourValent
    k5ExteriorHubAxialWitness_ne_zero).1

/-- Unlike `k5AxialWitness` (where all four radial spokes have positive density `4 > 0`), the
exterior-hub self-stress `k5ExteriorHubAxialWitness` reverses sign across the `v2 v3 v4` face:
`ω(a) > 0` while `ω(b), ω(c), ω(w) < 0`. -/
theorem k5ExteriorHubAxialWitness_spoke_mixed_signs :
    0 < k5ExteriorHubAxialWitness.1 ⟨.a, Set.mem_univ _⟩ ∧
      k5ExteriorHubAxialWitness.1 ⟨.b, Set.mem_univ _⟩ < 0 ∧
      k5ExteriorHubAxialWitness.1 ⟨.c, Set.mem_univ _⟩ < 0 ∧
      k5ExteriorHubAxialWitness.1 ⟨.w, Set.mem_univ _⟩ < 0 ∧
      (∀ t ∈ k5TreeBarSet, 0 < k5AxialWitness.1 ⟨t, Set.mem_univ _⟩) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun t ht ↦ ?_⟩
  rw [k5TreeBarSet_def] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

/-- Primal 4-simplex stress lifting `k5ExteriorStressF : K5Node → ℝ` (`o ↦ 1`, `v1..v4 ↦ 0`). -/
@[expose] def k5ExteriorStressF : K5Node → ℝ
  | .o => 1 | .v1 | .v2 | .v3 | .v4 => 0

/-- Unfolding identity for `k5ExteriorStressF`. -/
theorem k5ExteriorStressF_def :
    k5ExteriorStressF = fun v : K5Node ↦ match v with
      | .o => (1 : ℝ) | .v1 | .v2 | .v3 | .v4 => 0 := by
  ext v; cases v <;> rfl

/-- Dual 3D gradient `g` of the exterior-hub 5-cell facet omitting primal vertex `u : K5Node`. -/
@[expose] noncomputable def k5ExteriorDualGrad : K5Node → (Fin 3 → ℝ)
  | .o => ![0, 0, 0]
  | .v1 => ![-1 / 2, -1 / 2, -1 / 2] | .v2 => ![1 / 2, -1 / 2, -1 / 2]
  | .v3 => ![-1 / 2, 1 / 2, -1 / 2] | .v4 => ![-1 / 2, -1 / 2, 1 / 2]

/-- Dual Legendre scalar `φ` of the exterior-hub 5-cell facet omitting primal vertex `u`. -/
@[expose] noncomputable def k5ExteriorDualPhi : K5Node → ℝ
  | .o => 0 | .v1 => 1 / 2 | .v2 | .v3 | .v4 => -1 / 2

/-- **Exterior-hub 5-cell Legendre facet incidence**: `g_u ⬝ᵥ p_v - φ_u = f_v` for all `u ≠ v`. -/
theorem k5Exterior_legendre_facet_incidence {u v : K5Node} (huv : u ≠ v) :
    k5ExteriorDualGrad u ⬝ᵥ k5ExteriorHubPos ⟨v, Set.mem_univ _⟩ - k5ExteriorDualPhi u =
      k5ExteriorStressF v := by
  cases u <;> cases v <;> first | contradiction |
    norm_num [k5ExteriorDualGrad, k5ExteriorDualPhi, k5ExteriorHubPos, k5ExteriorStressF,
      Matrix.vec3_dotProduct]

/-- Non-degeneracy of the exterior-hub lifted 4-simplex: each facet strictly misses its omitted
primal node `u`. -/
theorem k5Exterior_legendre_facet_nonincidence (u : K5Node) :
    k5ExteriorDualGrad u ⬝ᵥ k5ExteriorHubPos ⟨u, Set.mem_univ _⟩ - k5ExteriorDualPhi u ≠
      k5ExteriorStressF u := by
  cases u <;> norm_num [k5ExteriorDualGrad, k5ExteriorDualPhi, k5ExteriorHubPos,
    k5ExteriorStressF, Matrix.vec3_dotProduct]

/-- 4D Legendre-lifted dual vertex positions `(g, φ) ∈ ℝ⁴` for the exterior-hub 5-cell. -/
@[expose] noncomputable def k5ExteriorDualPos4D : k5Graph.vertexSet → (Fin 4 → ℝ) :=
  fun u ↦ legendreLift4D (k5ExteriorDualGrad u.1) (k5ExteriorDualPhi u.1)

@[simp, grind =]
theorem k5ExteriorDualPos4D_apply (u : k5Graph.vertexSet) :
    k5ExteriorDualPos4D u = legendreLift4D (k5ExteriorDualGrad u.1) (k5ExteriorDualPhi u.1) := rfl

private noncomputable def k5ExtDualChordLoop
    (c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) :
    integralLoopCycles k5Orientation :=
  match c.1.1 with
  | .p => k5DualLoopP | .q => k5DualLoopQ | .r => k5DualLoopR
  | .x => k5DualLoopX | .y => k5DualLoopY | _ => k5DualLoopZ

private noncomputable def k5ExteriorCutBivectors :
    {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} →₀ ⋀[ℝ]^2 (Fin 4 → ℝ) :=
  ∑ c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)},
    Finsupp.single c
      (integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D (k5ExtDualChordLoop c))

private theorem k5ExteriorCutBivectors_apply
    (c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) :
    k5ExteriorCutBivectors c =
      integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D (k5ExtDualChordLoop c) := by
  change (∑ d : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)},
    Finsupp.single d
      (integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D
        (k5ExtDualChordLoop d))) c = _
  rw [finset_sum_finsupp_single_var]; simp

/-- The rigid-frame self-stress on `(k5Graph, k5ExteriorHubPos)` generated by the six shared-hub
4D Legendre dual triangles `(P, Q, R, X, Y, Z)` embedded at `k5ExteriorDualPos4D`. -/
noncomputable def k5ExteriorLegendreSelfStress :
    RigidFrameSelfStress k5ExteriorHubPos k5Orientation :=
  (rigidFrameSelfStressCutEquiv k5ExteriorHubPos k5Orientation
    k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)).symm k5ExteriorCutBivectors

private def k5ExtDualV0 : K5Bar → K5Node
  | .p | .q | .r | .x | .y | .z => .o | .a => .v2 | .b | .c | .w => .v1

private def k5ExtDualV1 : K5Bar → K5Node
  | .p | .z => .v1 | .q | .x | .c => .v2 | .r | .y | .a | .w => .v3 | .b => .v4

private def k5ExtDualV2 : K5Bar → K5Node
  | .p | .q | .r | .a | .c => .v4 | .x | .b => .v3 | .y => .v1 | .z | .w => .v2

private def k5ExtDualE0 : K5Bar → K5Bar
  | .p | .z => .a | .q | .x => .b | .r | .y => .c
  | .a => .p | .b => .x | .c => .r | .w => .q

private def k5ExtDualE1 : K5Bar → K5Bar
  | .p => .x | .q => .y | .r | .a | .b => .z
  | .x | .w => .p | .y => .q | .z => .r | .c => .y

private def k5ExtDualE2 : K5Bar → K5Bar
  | .p | .q | .r => .w | .x => .c | .y => .a
  | .z => .b | .a => .y | .b => .q | .c => .x | .w => .r

private theorem k5ExtDual_link0 (bar : K5Bar) :
    k5Graph.IsLink (k5ExtDualE0 bar) (k5ExtDualV0 bar) (k5ExtDualV1 bar) := by
  cases bar <;> simp [k5Graph_def, ofEndpoints_isLink, k5ExtDualE0, k5ExtDualV0, k5ExtDualV1,
    k5Tail_apply_var, k5Head_apply_var]

private theorem k5ExtDual_link1 (bar : K5Bar) :
    k5Graph.IsLink (k5ExtDualE1 bar) (k5ExtDualV1 bar) (k5ExtDualV2 bar) := by
  cases bar <;> simp [k5Graph_def, ofEndpoints_isLink, k5ExtDualE1, k5ExtDualV1, k5ExtDualV2,
    k5Tail_apply_var, k5Head_apply_var]

private theorem k5ExtDual_link2 (bar : K5Bar) :
    k5Graph.IsLink (k5ExtDualE2 bar) (k5ExtDualV2 bar) (k5ExtDualV0 bar) := by
  cases bar <;> simp [k5Graph_def, ofEndpoints_isLink, k5ExtDualE2, k5ExtDualV2, k5ExtDualV0,
    k5Tail_apply_var, k5Head_apply_var]

private def k5ExtDualVert (bar : K5Bar) : Fin 3 → K5Node
  | 0 => k5ExtDualV0 bar | 1 => k5ExtDualV1 bar | 2 => k5ExtDualV2 bar

private theorem k5ExtDualVert_ne_ends (bar : K5Bar) (k : Fin 3) :
    k5ExtDualVert bar k ≠ k5Tail bar ∧ k5ExtDualVert bar k ≠ k5Head bar := by
  cases bar <;> fin_cases k <;> decide

private noncomputable def k5ExtBarDualPolygon (bar : K5Bar) : Polygon (Fin 4 → ℝ) 3 :=
  ⟨fun k ↦ legendreLift4D (k5ExteriorDualGrad (k5ExtDualVert bar k))
    (k5ExteriorDualPhi (k5ExtDualVert bar k))⟩

private noncomputable def k5ExtDualCycle (bar : K5Bar) : integralLoopCycles k5Orientation :=
  match bar with
  | .p => k5DualLoopP | .q => k5DualLoopQ | .r => k5DualLoopR
  | .x => k5DualLoopX | .y => k5DualLoopY | .z => k5DualLoopZ
  | .a => k5DualLoopA | .b => k5DualLoopB | .c => k5DualLoopC | .w => k5DualLoopW

private theorem k5ExtDualCycle_eq_walk (bar : K5Bar) :
    let w : k5Graph.Walk (k5ExtDualV0 bar) (k5ExtDualV0 bar) :=
      .cons (k5ExtDualE0 bar) (k5ExtDual_link0 bar)
        (.cons (k5ExtDualE1 bar) (k5ExtDual_link1 bar)
          (.cons (k5ExtDualE2 bar) (k5ExtDual_link2 bar) .nil))
    k5ExtDualCycle bar =
      ⟨walkChain k5Orientation ℤ w, walkChain_mem_loopCycleSubmodule k5Orientation ℤ w⟩ := by
  intro w
  apply Subtype.ext
  change (k5ExtDualCycle bar).1 = walkChain k5Orientation ℤ w
  simp only [w, walkChain_cons, walkChain_nil, add_zero]
  cases bar with
  | b =>
    rw [k5ExtDualCycle, k5DualLoopB_coe,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .b) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .b) (by decide),
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .b) rfl rfl]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel
  | w =>
    rw [k5ExtDualCycle, k5DualLoopW_coe,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .w) (by decide),
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .w) (by decide),
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .w) (by decide)]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel
  | p =>
    rw [k5ExtDualCycle, k5DualLoopP_coe,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .p) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .p) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .p) (by decide)]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel
  | q =>
    rw [k5ExtDualCycle, k5DualLoopQ_coe,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .q) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .q) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .q) (by decide)]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel
  | r =>
    rw [k5ExtDualCycle, k5DualLoopR_coe,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .r) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .r) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .r) (by decide)]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel
  | x =>
    rw [k5ExtDualCycle, k5DualLoopX_coe,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .x) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .x) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .x) (by decide)]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel
  | y =>
    rw [k5ExtDualCycle, k5DualLoopY_coe,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .y) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .y) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .y) (by decide)]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel
  | z =>
    rw [k5ExtDualCycle, k5DualLoopZ_coe,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .z) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .z) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .z) (by decide)]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel
  | a =>
    rw [k5ExtDualCycle, k5DualLoopA_coe,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .a) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .a) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .a) (by decide)]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel
  | c =>
    rw [k5ExtDualCycle, k5DualLoopC_coe,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link0 .c) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (k5ExtDual_link1 .c) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (k5ExtDual_link2 .c) (by decide)]
    simp only [k5ExtDualE0, k5ExtDualE1, k5ExtDualE2, k5BarChain_def]; abel

private theorem k5ExtDualCycle_bivector_eq_polygon (bar : K5Bar) :
    integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D (k5ExtDualCycle bar) =
      polygonBivectorArea (k5ExtBarDualPolygon bar) := by
  rw [k5ExtDualCycle_eq_walk bar]
  refine (integralCycleBivectorArea_walkChain_three k5Orientation k5ExteriorDualPos4D
    (k5ExtDual_link0 bar) (k5ExtDual_link1 bar) (k5ExtDual_link2 bar)).trans ?_
  congr 1; congr 1; ext k i; fin_cases k <;> rfl

private theorem k5ExteriorLegendreSelfStress_wrench_eq_barDualPolygon (bar : K5Bar) :
    let e : k5Graph.edgeSet := ⟨bar, Set.mem_univ _⟩
    (k5ExteriorLegendreSelfStress.1.force e,
        totalMomentTail k5ExteriorHubPos k5Orientation k5ExteriorLegendreSelfStress.1 e) =
      (polygonForce (k5ExtBarDualPolygon bar),
        polygonTotalMoment (k5ExtBarDualPolygon bar)) := by
  intro e
  have hcut : rigidFrameSelfStressCutEquiv k5ExteriorHubPos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)
        k5ExteriorLegendreSelfStress = k5ExteriorCutBivectors :=
    (rigidFrameSelfStressCutEquiv k5ExteriorHubPos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)).apply_symm_apply
        k5ExteriorCutBivectors
  suffices hbiv :
      (k5ExteriorLegendreSelfStress.1.force e,
        totalMomentTail k5ExteriorHubPos k5Orientation k5ExteriorLegendreSelfStress.1 e) =
      wrenchBivectorEquiv
        (integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D (k5ExtDualCycle bar)) by
    rw [hbiv, k5ExtDualCycle_bivector_eq_polygon bar, wrenchBivectorEquiv_polygonBivectorArea]
  have hchord (c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) (hc : c.1 = e)
      (hl : k5ExtDualChordLoop c = k5ExtDualCycle bar) :
      (k5ExteriorLegendreSelfStress.1.force e,
        totalMomentTail k5ExteriorHubPos k5Orientation k5ExteriorLegendreSelfStress.1 e) =
      wrenchBivectorEquiv
        (integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D (k5ExtDualCycle bar)) := by
    have hch := rigidFrameSelfStress_wrench_chord k5ExteriorHubPos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) k5ExteriorLegendreSelfStress c
    simpa [← hc, hcut, k5ExteriorCutBivectors_apply, hl] using hch
  cases bar with
  | a =>
    rw [k5_wrench_treeBar_a k5ExteriorHubPos k5ExteriorLegendreSelfStress, hcut]
    congr 1; simp only [k5ExteriorCutBivectors_apply, k5ExtDualChordLoop, k5ExtDualCycle]
    rw [← map_neg, ← map_add, ← map_add]
    exact congrArg (integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D)
      k5_dualLoop_superposition_a.1
  | b =>
    rw [k5_wrench_treeBar_b k5ExteriorHubPos k5ExteriorLegendreSelfStress, hcut]
    congr 1; simp only [k5ExteriorCutBivectors_apply, k5ExtDualChordLoop, k5ExtDualCycle]
    rw [← map_add, ← map_sub]
    exact congrArg (integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D)
      k5_dualLoop_superposition_b.1
  | c =>
    rw [k5_wrench_treeBar_c k5ExteriorHubPos k5ExteriorLegendreSelfStress, hcut]
    congr 1; simp only [k5ExteriorCutBivectors_apply, k5ExtDualChordLoop, k5ExtDualCycle]
    rw [← map_neg, ← map_add, ← map_add]
    exact congrArg (integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D)
      k5_dualLoop_superposition_c
  | w =>
    rw [k5_wrench_treeBar_w k5ExteriorHubPos k5ExteriorLegendreSelfStress, hcut]
    congr 1; simp only [k5ExteriorCutBivectors_apply, k5ExtDualChordLoop, k5ExtDualCycle]
    rw [← map_neg, ← map_sub, ← map_sub]
    exact congrArg (integralCycleBivectorArea k5Orientation k5ExteriorDualPos4D)
      k5_dualLoop_superposition_w
  | p => exact hchord k5ChordP rfl rfl
  | q => exact hchord k5ChordQ rfl rfl
  | r => exact hchord k5ChordR rfl rfl
  | x => exact hchord k5ChordX rfl rfl
  | y => exact hchord k5ChordY rfl rfl
  | z => exact hchord k5ChordZ rfl rfl

private theorem k5ExteriorHubPos_head_ne_tail (e : k5Graph.edgeSet) :
    k5ExteriorHubPos (k5Orientation.head e) ≠ k5ExteriorHubPos (k5Orientation.tail e) := by
  rcases e with ⟨e, he⟩
  intro h
  have h012 :
      k5ExteriorHubPos (k5Orientation.head ⟨e, he⟩) 0 =
        k5ExteriorHubPos (k5Orientation.tail ⟨e, he⟩) 0 ∧
      k5ExteriorHubPos (k5Orientation.head ⟨e, he⟩) 1 =
        k5ExteriorHubPos (k5Orientation.tail ⟨e, he⟩) 1 ∧
      k5ExteriorHubPos (k5Orientation.head ⟨e, he⟩) 2 =
        k5ExteriorHubPos (k5Orientation.tail ⟨e, he⟩) 2 :=
    ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  cases e <;> norm_num [k5ExteriorHubPos, k5Head_apply_var, k5Tail_apply_var] at h012

/-- **Exterior-hub 5-cell Legendre reciprocal theorem**: `k5ExteriorLegendreSelfStress` has
force field `(1 / 8 : ℝ) • k5ExteriorHubAxialWitness`, zero internal end moments, and lies in the
image of `axialToRigidSelfStress` on a nonzero scalar multiple of `k5ExteriorHubAxialWitness`. -/
theorem k5ExteriorLegendreSelfStress_eq_eighth_axial :
    k5ExteriorLegendreSelfStress.1.force =
        axialForceOfDensity k5ExteriorHubPos k5Orientation
          ((1 / 8 : ℝ) • k5ExteriorHubAxialWitness).1 ∧
      k5ExteriorLegendreSelfStress.1.momentTail = 0 ∧
      k5ExteriorLegendreSelfStress.1.momentHead = 0 ∧
      k5ExteriorLegendreSelfStress ≠ 0 ∧
      ∃ c : ℝ, c ≠ 0 ∧
        axialToRigidSelfStress k5ExteriorHubPos k5Orientation
          (c • k5ExteriorHubAxialWitness) = k5ExteriorLegendreSelfStress := by
  classical
  have hrec : ∀ e : k5Graph.edgeSet,
      (totalMomentTail k5ExteriorHubPos k5Orientation k5ExteriorLegendreSelfStress.1 e =
        k5ExteriorHubPos (k5Orientation.tail e) ⨯₃ k5ExteriorLegendreSelfStress.1.force e ∧
       totalMomentTail k5ExteriorHubPos k5Orientation k5ExteriorLegendreSelfStress.1 e =
        k5ExteriorHubPos (k5Orientation.head e) ⨯₃ k5ExteriorLegendreSelfStress.1.force e) ∧
      ∃ ω_e : ℝ, k5ExteriorLegendreSelfStress.1.force e =
        ω_e • (k5ExteriorHubPos (k5Orientation.head e) -
          k5ExteriorHubPos (k5Orientation.tail e)) := by
    rintro ⟨bar, hb⟩
    have hinc : ∀ k : Fin 3,
        k5ExteriorDualGrad (k5ExtDualVert bar k) ⬝ᵥ
            k5ExteriorHubPos (k5Orientation.tail ⟨bar, hb⟩) -
          k5ExteriorDualPhi (k5ExtDualVert bar k) = k5ExteriorStressF (k5Tail bar) ∧
        k5ExteriorDualGrad (k5ExtDualVert bar k) ⬝ᵥ
            k5ExteriorHubPos (k5Orientation.head ⟨bar, hb⟩) -
          k5ExteriorDualPhi (k5ExtDualVert bar k) = k5ExteriorStressF (k5Head bar) := fun k ↦
      ⟨k5Exterior_legendre_facet_incidence (k5ExtDualVert_ne_ends bar k).1,
        k5Exterior_legendre_facet_incidence (k5ExtDualVert_ne_ends bar k).2⟩
    have hw := k5ExteriorLegendreSelfStress_wrench_eq_barDualPolygon bar
    have hf : k5ExteriorLegendreSelfStress.1.force ⟨bar, hb⟩ =
        polygonForce (k5ExtBarDualPolygon bar) := congrArg Prod.fst hw
    have hm : totalMomentTail k5ExteriorHubPos k5Orientation
        k5ExteriorLegendreSelfStress.1 ⟨bar, hb⟩ =
        polygonTotalMoment (k5ExtBarDualPolygon bar) := congrArg Prod.snd hw
    have hleg := legendreLift4D_reciprocity hinc
    have hax := legendreLift4D_exists_polygonForce_eq_smul hinc
      (k5ExteriorHubPos_head_ne_tail ⟨bar, hb⟩).symm
    rw [hf, hm]
    exact ⟨⟨hleg.2.2.2.1, hleg.2.2.2.2⟩, hax⟩
  have hmT : k5ExteriorLegendreSelfStress.1.momentTail = 0 := by
    ext e i
    have h1 := congrFun (hrec e).1.1 i
    rw [totalMomentTail_apply, Pi.add_apply] at h1
    rw [Finsupp.zero_apply, Pi.zero_apply]; linarith
  have hmH : k5ExteriorLegendreSelfStress.1.momentHead = 0 := by
    ext e i
    have hbar := ((mem_rigidFrameSelfStress_iff k5ExteriorHubPos k5Orientation
      k5ExteriorLegendreSelfStress.1).mp k5ExteriorLegendreSelfStress.2).1
    have h2 := congrFun (hrec e).1.2 i
    rw [totalMomentTail_eq_head hbar e, Pi.add_apply] at h2
    rw [Finsupp.zero_apply, Pi.zero_apply]; linarith
  have hfp : k5ExteriorLegendreSelfStress.1.force ⟨.p, Set.mem_univ _⟩ =
      (1 / 8 : ℝ) •
        (k5ExteriorHubPos (k5Orientation.head ⟨.p, Set.mem_univ _⟩) -
          k5ExteriorHubPos (k5Orientation.tail ⟨.p, Set.mem_univ _⟩)) := by
    have hw := congrArg Prod.fst (k5ExteriorLegendreSelfStress_wrench_eq_barDualPolygon .p)
    dsimp only at hw
    rw [hw, k5ExtBarDualPolygon, polygonForce_three]
    simp only [proj3D_sub, proj3D_legendreLift4D, k5ExtDualVert, k5ExtDualV0, k5ExtDualV1,
      k5ExtDualV2, k5ExteriorDualGrad, k5Orientation_head, k5Orientation_tail, k5Head_apply_var,
      k5Tail_apply_var, k5ExteriorHubPos]
    ext i; fin_cases i <;> norm_num [cross_apply]
  have hne : k5ExteriorLegendreSelfStress ≠ 0 := by
    intro h0
    rw [h0] at hfp
    have hfp0 := congrFun hfp 0
    norm_num [k5ExteriorHubPos, k5Head_apply_var, k5Tail_apply_var] at hfp0
  let ωfun : k5Graph.edgeSet → ℝ := fun e ↦ (hrec e).2.choose
  let ω0 : k5Graph.edgeSet →₀ ℝ := ∑ e : k5Graph.edgeSet, Finsupp.single e (ωfun e)
  have hforce : axialForceOfDensity k5ExteriorHubPos k5Orientation ω0 =
      k5ExteriorLegendreSelfStress.1.force := by
    ext e i
    rw [axialForceOfDensity_apply]
    have hω0e : ω0 e = ωfun e := by rw [finset_sum_finsupp_single_var]; simp
    rw [hω0e]; exact congrFun (hrec e).2.choose_spec.symm i
  have hker : ω0 ∈ AxialSelfStress k5ExteriorHubPos k5Orientation := by
    rw [mem_axialSelfStress_iff, hforce]
    exact ((mem_rigidFrameSelfStress_iff k5ExteriorHubPos k5Orientation
      k5ExteriorLegendreSelfStress.1).mp k5ExteriorLegendreSelfStress.2).2.1
  let ω' : AxialSelfStress k5ExteriorHubPos k5Orientation := ⟨ω0, hker⟩
  have hω'_eq : ω' = (1 / 8 : ℝ) • k5ExteriorHubAxialWitness := by
    rw [← sub_eq_zero]
    refine axialSelfStress_eq_zero_of_apply_eq_zero k5Graph_connected k5ExteriorHub_isFourValent
      (e₀ := ⟨.p, Set.mem_univ _⟩) ?_
    have hp := congrArg (fun g : k5Graph.edgeSet →₀ (Fin 3 → ℝ) ↦
      g ⟨.p, Set.mem_univ _⟩) hforce
    rw [axialForceOfDensity_apply, hfp] at hp
    have hp0 := congrFun hp 0
    have hωp : ω'.1 ⟨.p, Set.mem_univ _⟩ = 1 / 8 := by
      norm_num [k5ExteriorHubPos, k5Head_apply_var, k5Tail_apply_var] at hp0; linarith
    simp [ω', hωp]
  have hforce_eq : k5ExteriorLegendreSelfStress.1.force =
      axialForceOfDensity k5ExteriorHubPos k5Orientation
        ((1 / 8 : ℝ) • k5ExteriorHubAxialWitness).1 := by
    rw [← hω'_eq]; exact hforce.symm
  obtain ⟨ω, hω⟩ := exists_axialToRigidSelfStress_eq_of_totalMoment k5ExteriorHubPos k5Orientation
    k5ExteriorLegendreSelfStress (fun e ↦ (hrec e).1) (fun e ↦ (hrec e).2)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' k5ExteriorHubAxialWitness
    k5ExteriorHubAxialWitness_ne_zero).mp k5ExteriorHub_finrank_axialSelfStress ω
  have hc_ne : c ≠ 0 := by
    intro hc0; apply hne
    rw [← hω, ← hc, hc0, zero_smul, map_zero]
  exact ⟨hforce_eq, hmT, hmH, hne, c, hc_ne, by rw [hc, hω]⟩

end K5ExteriorHub

/-! ### 2. 2D $K_4$ Warmup: Coned Triangle and Cross-Braced Quadrilateral -/

section K4Warmup

/-- The four nodes of the $K_4$ frame: central/first corner `o` and outer corners `v1, v2, v3`. -/
inductive K4Node : Type
  | o | v1 | v2 | v3
  deriving DecidableEq, Repr

instance : Fintype K4Node where
  elems := ⟨([.o, .v1, .v2, .v3] : List K4Node), by decide⟩
  complete u := by cases u <;> simp

/-- The six bars of the $K_4$ frame: spokes `{a, b, c}` and outer bars `{p, q, r}`. -/
inductive K4Bar : Type
  | a | b | c | p | q | r
  deriving DecidableEq, Repr

instance : Fintype K4Bar where
  elems := ⟨([.a, .b, .c, .p, .q, .r] : List K4Bar), by decide⟩
  complete e := by cases e <;> simp

/-- Initial (tail) node of each bar in `k4Graph`. -/
@[expose] def k4Tail : K4Bar → K4Node
  | .a | .b | .c => .o | .p => .v2 | .q => .v3 | .r => .v1

/-- Final (head) node of each bar in `k4Graph`. -/
@[expose] def k4Head : K4Bar → K4Node
  | .a => .v1 | .b => .v2 | .c => .v3 | .p => .v3 | .q => .v1 | .r => .v2

/-- The 4-node, 6-bar $K_4$ frame multigraph. -/
@[expose] def k4Graph : Graph K4Node K4Bar := ofEndpoints k4Tail k4Head

/-- Unfolding identity for `k4Graph`. -/
theorem k4Graph_def : k4Graph = ofEndpoints k4Tail k4Head := rfl

/-- Canonical bar orientation on `k4Graph`. -/
@[expose] def k4Orientation : k4Graph.Orientation := canonicalOrientation k4Tail k4Head

@[simp, grind =]
theorem k4Orientation_tail (e : k4Graph.edgeSet) :
    k4Orientation.tail e = ⟨k4Tail e.1, Set.mem_univ _⟩ := rfl

@[simp, grind =]
theorem k4Orientation_head (e : k4Graph.edgeSet) :
    k4Orientation.head e = ⟨k4Head e.1, Set.mem_univ _⟩ := rfl

instance : Fintype k4Graph.edgeSet :=
  Fintype.ofEquiv K4Bar
    { toFun := fun bar ↦ ⟨bar, Set.mem_univ _⟩, invFun := fun e ↦ e.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Every bar of `k4Graph` connects two distinct vertices. -/
theorem k4_tail_ne_head (e : K4Bar) : k4Tail e ≠ k4Head e := by cases e <;> decide

private def k4BarOfNodes : K4Node → K4Node → K4Bar
  | .o, .v1 | .v1, .o => .a | .o, .v2 | .v2, .o => .b | .o, .v3 | .v3, .o => .c
  | .v2, .v3 | .v3, .v2 => .p | .v3, .v1 | .v1, .v3 => .q | .v1, .v2 | .v2, .v1 => .r
  | _, _ => .a

private theorem k4BarOfNodes_symm (u v : K4Node) : k4BarOfNodes u v = k4BarOfNodes v u := by
  cases u <;> cases v <;> rfl

private theorem k4BarOfNodes_ends (e : K4Bar) : k4BarOfNodes (k4Tail e) (k4Head e) = e := by
  cases e <;> rfl

private theorem k4_sym2_ends {u v : K4Node} (hne : u ≠ v) :
    s(k4Tail (k4BarOfNodes u v), k4Head (k4BarOfNodes u v)) = s(u, v) := by
  cases u <;> cases v <;> first | contradiction | decide

/-- Multigraph isomorphism between `k4Graph` and `Graph.ofSimpleGraph (⊤ : SimpleGraph K4Node)`. -/
def k4GraphIsoCompleteGraph : k4Graph.Iso (Graph.ofSimpleGraph (⊤ : SimpleGraph K4Node)) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨v.1, by simp⟩, invFun := fun v ↦ ⟨v.1, Set.mem_univ _⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨s(k4Tail e.1, k4Head e.1), by simp [k4_tail_ne_head e.1]⟩
      invFun := fun p ↦ ⟨Sym2.lift ⟨k4BarOfNodes, k4BarOfNodes_symm⟩ p.1, Set.mem_univ _⟩
      left_inv := fun e ↦ Subtype.ext (k4BarOfNodes_ends e.1)
      right_inv := fun ⟨p, hp⟩ ↦ by
        induction p using Sym2.ind with
        | _ u v =>
          have hne : u ≠ v := by simpa [SimpleGraph.mem_edgeSet] using hp
          exact Subtype.ext (k4_sym2_ends hne) }
  map_isLink_iff e x y := by
    have hmem : s(k4Tail e.1, k4Head e.1) ∈ (⊤ : SimpleGraph K4Node).edgeSet := by
      simp [k4_tail_ne_head e.1]
    change s(k4Tail e.1, k4Head e.1) = s(x.1, y.1) ∧
        s(k4Tail e.1, k4Head e.1) ∈ (⊤ : SimpleGraph K4Node).edgeSet ↔
      (x.1 = k4Tail e.1 ∧ y.1 = k4Head e.1) ∨ (x.1 = k4Head e.1 ∧ y.1 = k4Tail e.1)
    simp only [hmem, and_true, Sym2.eq_iff]; tauto

private theorem k4Bar_sum {M : Type*} [AddCommMonoid M] (f : k4Graph.edgeSet → M) :
    (∑ e : k4Graph.edgeSet, f e) =
      f ⟨.a, Set.mem_univ _⟩ + f ⟨.b, Set.mem_univ _⟩ + f ⟨.c, Set.mem_univ _⟩ +
        f ⟨.p, Set.mem_univ _⟩ + f ⟨.q, Set.mem_univ _⟩ + f ⟨.r, Set.mem_univ _⟩ := by
  have heq : (Finset.univ : Finset k4Graph.edgeSet) =
      ({⟨.a, Set.mem_univ _⟩, ⟨.b, Set.mem_univ _⟩, ⟨.c, Set.mem_univ _⟩,
        ⟨.p, Set.mem_univ _⟩, ⟨.q, Set.mem_univ _⟩,
        ⟨.r, Set.mem_univ _⟩} : Finset k4Graph.edgeSet) := by decide
  rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- 2D $K_4$ variety 1: coned triangle in $z = 0$ (`v1=(1,0,0), v2=(0,1,0), v3=(-1,-1,0)`, central
hub `o=(0,0,0)`). -/
@[expose] def k4ConedTrianglePos : k4Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨.o, _⟩ => ![0, 0, 0] | ⟨.v1, _⟩ => ![1, 0, 0]
  | ⟨.v2, _⟩ => ![0, 1, 0] | ⟨.v3, _⟩ => ![-1, -1, 0]

/-- `k4ConedTrianglePos` lies in the horizontal plane $z = 0$. -/
theorem k4ConedTrianglePos_planar (v : k4Graph.vertexSet) : k4ConedTrianglePos v 2 = 0 := by
  rcases v with ⟨v, _⟩; cases v <;> rfl

private def k4ConedTriangleWeight (e : k4Graph.edgeSet) : ℝ :=
  match e.1 with | .a | .b | .c => -3 | .p | .q | .r => 1

/-- Nonzero purely axial self-stress on the 2D coned triangle `k4ConedTrianglePos` (`-3` on radial
spokes `{a, b, c}` and `+1` on outer triangle `{p, q, r}`). -/
noncomputable def k4ConedTriangleAxialWitness :
    AxialSelfStress k4ConedTrianglePos k4Orientation :=
  mkAxialSelfStress k4ConedTrianglePos k4Orientation k4ConedTriangleWeight (by
    intro ⟨v, _⟩ i
    rw [k4Bar_sum]
    cases v <;> fin_cases i <;>
      simp [k4ConedTriangleWeight, k4ConedTrianglePos, k4Orientation_head, k4Orientation_tail,
        k4Head, k4Tail, Subtype.ext_iff] <;> norm_num)

@[simp]
theorem k4ConedTriangleAxialWitness_apply (e : k4Graph.edgeSet) :
    k4ConedTriangleAxialWitness.1 e =
      match e.1 with | .a | .b | .c => -3 | .p | .q | .r => 1 := by
  rw [k4ConedTriangleAxialWitness, mkAxialSelfStress_apply]
  rcases e with ⟨bar, _⟩; cases bar <;> rfl

/-- `k4ConedTriangleAxialWitness` is strictly nonzero on every bar. -/
theorem k4ConedTriangleAxialWitness_ne_zero :
    k4ConedTriangleAxialWitness ≠ 0 ∧
      ∀ e : k4Graph.edgeSet, k4ConedTriangleAxialWitness.1 e ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨e, _⟩ ↦ by cases e <;> norm_num⟩
  have ha := congrArg (fun ω : AxialSelfStress k4ConedTrianglePos k4Orientation ↦
    ω.1 ⟨.a, Set.mem_univ _⟩) h
  simp at ha

/-- Non-degenerate 3D tetrahedral lift of `k4ConedTrianglePos` lifting `o` to `(0, 0, 1)`. -/
@[expose] def k4ConedTriangleLift3D : k4Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨.o, _⟩ => ![0, 0, 1] | ⟨.v1, _⟩ => ![1, 0, 0]
  | ⟨.v2, _⟩ => ![0, 1, 0] | ⟨.v3, _⟩ => ![-1, -1, 0]

/-- `k4ConedTriangleLift3D` projects horizontally to `k4ConedTrianglePos` and spans a non-degenerate
3D tetrahedron (`3 × 3` determinant `≠ 0`). -/
theorem k4ConedTriangleLift3D_proj_and_det :
    (∀ (v : k4Graph.vertexSet) (i : Fin 2),
      k4ConedTriangleLift3D v i.castSucc = k4ConedTrianglePos v i.castSucc) ∧
      Matrix.det ![
        k4ConedTriangleLift3D ⟨.v1, by simp [k4Graph_def]⟩ -
          k4ConedTriangleLift3D ⟨.o, by simp [k4Graph_def]⟩,
        k4ConedTriangleLift3D ⟨.v2, by simp [k4Graph_def]⟩ -
          k4ConedTriangleLift3D ⟨.o, by simp [k4Graph_def]⟩,
        k4ConedTriangleLift3D ⟨.v3, by simp [k4Graph_def]⟩ -
          k4ConedTriangleLift3D ⟨.o, by simp [k4Graph_def]⟩] ≠
        0 := by
  refine ⟨fun ⟨v, _⟩ i ↦ by cases v <;> fin_cases i <;> rfl, ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![
    k4ConedTriangleLift3D ⟨.v1, by simp [k4Graph_def]⟩ -
      k4ConedTriangleLift3D ⟨.o, by simp [k4Graph_def]⟩,
    k4ConedTriangleLift3D ⟨.v2, by simp [k4Graph_def]⟩ -
      k4ConedTriangleLift3D ⟨.o, by simp [k4Graph_def]⟩,
    k4ConedTriangleLift3D ⟨.v3, by simp [k4Graph_def]⟩ -
      k4ConedTriangleLift3D ⟨.o, by simp [k4Graph_def]⟩]
  change M.det ≠ 0
  rw [Matrix.det_fin_three]; norm_num [M, k4ConedTriangleLift3D]

/-- 2D $K_4$ variety 2: cross-braced square in $z = 0$ (`o=(-1,-1,0), v1=(1,-1,0), v2=(1,1,0),
v3=(-1,1,0)`). -/
@[expose] def k4CrossQuadPos : k4Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨.o, _⟩ => ![-1, -1, 0] | ⟨.v1, _⟩ => ![1, -1, 0]
  | ⟨.v2, _⟩ => ![1, 1, 0] | ⟨.v3, _⟩ => ![-1, 1, 0]

/-- `k4CrossQuadPos` lies in the horizontal plane $z = 0$. -/
theorem k4CrossQuadPos_planar (v : k4Graph.vertexSet) : k4CrossQuadPos v 2 = 0 := by
  rcases v with ⟨v, _⟩; cases v <;> rfl

private def k4CrossQuadWeight (e : k4Graph.edgeSet) : ℝ :=
  match e.1 with | .a | .c | .p | .r => 1 | .b | .q => -1

/-- Nonzero purely axial self-stress on the 2D cross-braced square `k4CrossQuadPos`: `+1` on rim
bars `{a, r, p, c}` and `-1` on crossing diagonals `{b, q}`. -/
noncomputable def k4CrossQuadAxialWitness : AxialSelfStress k4CrossQuadPos k4Orientation :=
  mkAxialSelfStress k4CrossQuadPos k4Orientation k4CrossQuadWeight (by
    intro ⟨v, _⟩ i
    rw [k4Bar_sum]
    cases v <;> fin_cases i <;>
      simp [k4CrossQuadWeight, k4CrossQuadPos, k4Orientation_head, k4Orientation_tail,
        k4Head, k4Tail, Subtype.ext_iff])

@[simp]
theorem k4CrossQuadAxialWitness_apply (e : k4Graph.edgeSet) :
    k4CrossQuadAxialWitness.1 e =
      match e.1 with | .a | .c | .p | .r => 1 | .b | .q => -1 := by
  rw [k4CrossQuadAxialWitness, mkAxialSelfStress_apply]
  rcases e with ⟨bar, _⟩; cases bar <;> rfl

/-- `k4CrossQuadAxialWitness` is strictly nonzero on every bar. -/
theorem k4CrossQuadAxialWitness_ne_zero :
    k4CrossQuadAxialWitness ≠ 0 ∧ ∀ e : k4Graph.edgeSet, k4CrossQuadAxialWitness.1 e ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨e, _⟩ ↦ by cases e <;> norm_num⟩
  have ha := congrArg (fun ω : AxialSelfStress k4CrossQuadPos k4Orientation ↦
    ω.1 ⟨.a, Set.mem_univ _⟩) h
  simp at ha

/-- Non-degenerate 3D tetrahedral lift of `k4CrossQuadPos` lifting diagonal endpoints `{v1, v3}` to
$z = 1$. -/
@[expose] def k4CrossQuadLift3D : k4Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨.o, _⟩ => ![-1, -1, 0] | ⟨.v1, _⟩ => ![1, -1, 1]
  | ⟨.v2, _⟩ => ![1, 1, 0] | ⟨.v3, _⟩ => ![-1, 1, 1]

/-- `k4CrossQuadLift3D` projects horizontally to `k4CrossQuadPos` and spans a non-degenerate 3D
tetrahedron (`3 × 3` determinant `≠ 0`). -/
theorem k4CrossQuadLift3D_proj_and_det :
    (∀ (v : k4Graph.vertexSet) (i : Fin 2),
      k4CrossQuadLift3D v i.castSucc = k4CrossQuadPos v i.castSucc) ∧
      Matrix.det ![
        k4CrossQuadLift3D ⟨.v1, by simp [k4Graph_def]⟩ -
          k4CrossQuadLift3D ⟨.o, by simp [k4Graph_def]⟩,
        k4CrossQuadLift3D ⟨.v2, by simp [k4Graph_def]⟩ -
          k4CrossQuadLift3D ⟨.o, by simp [k4Graph_def]⟩,
        k4CrossQuadLift3D ⟨.v3, by simp [k4Graph_def]⟩ -
          k4CrossQuadLift3D ⟨.o, by simp [k4Graph_def]⟩] ≠ 0 := by
  refine ⟨fun ⟨v, _⟩ i ↦ by cases v <;> fin_cases i <;> rfl, ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![
    k4CrossQuadLift3D ⟨.v1, by simp [k4Graph_def]⟩ -
      k4CrossQuadLift3D ⟨.o, by simp [k4Graph_def]⟩,
    k4CrossQuadLift3D ⟨.v2, by simp [k4Graph_def]⟩ -
      k4CrossQuadLift3D ⟨.o, by simp [k4Graph_def]⟩,
    k4CrossQuadLift3D ⟨.v3, by simp [k4Graph_def]⟩ -
      k4CrossQuadLift3D ⟨.o, by simp [k4Graph_def]⟩]
  change M.det ≠ 0
  rw [Matrix.det_fin_three]; norm_num [M, k4CrossQuadLift3D]

end K4Warmup

end Papers.arxiv_2603_12093
