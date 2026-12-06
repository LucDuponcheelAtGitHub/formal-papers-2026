module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Curvature-Distortion Numbers of
   Graphs: Nonnegative Lin--Lu--Yau Curvature", arXiv:2609.12125,
   https://arxiv.org/abs/2609.12125. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12125.TreeFixedPoint
public import Papers.arxiv_2609_12125.ForestObstruction
public import Papers.arxiv_2609_12125.TreeExamples
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tree-Like Subgraph Comparison, Local Degree Bounds, and High-Girth Classification

Formalizes the comparison, counterexample, degree-bound, and finite high-girth classification
results of Section 6 (and Theorem 1.8) of Qing Xia, *Curvature-Distortion Numbers of Graphs:
Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`), under standard Lean axioms:

* **Theorem 1.8**: every subgraph `H` of a locally finite graph `G`
  whose edges lie in `treeLikeSkeleton G` satisfies `DN_LLY(H) ≤ DN_LLY(G)`
  (`llyDistortion_subgraph_le_of_edgeSet_subset_treeLike`), and similarly every connected component
  `C` of `treeLikeSkeleton G` satisfies `DN_LLY(C) ≤ DN_LLY(G)`
  (`llyDistortion_treeLikeSkeleton_component_le`).
* **Remark 6.1**: the tree-like hypothesis is
  essential: `doubleStar 2 2` embeds as a subgraph into `completeGraph (Fin 6)`
  (`doubleStarTwoTwoCopyCompleteSix`), yet `DN_LLY(K_n) = 1` for all `n ≥ 2`
  (`llyDistortion_completeGraph`) so `DN_LLY(K_6) = 1 < 2 = DN_LLY(ST_{2,2})`
  (`llyDistortion_completeGraph_six_lt_doubleStar_two_two`).
* **Corollary 6.2**: on every tree-like edge `x ∼ y` of a
  locally finite graph `G`, `√((d_x - 1)(d_y - 1)) ≤ DN_LLY(G)`
  (`sqrt_deg_sub_one_mul_le_llyDistortion`), giving the global supremum lower bound over
  `E_tl(G)` (`iSup_sqrt_deg_le_llyDistortion`).
* **Remark 6.4**: on `threeCenterTree 2 1`, every adjacent pair
  satisfies `√((d_x - 1)(d_y - 1)) ≤ 2` (`threeCenterTree_two_one_edge_sqrt_le`), whereas
  `2 < 1 + √3 = DN_LLY(threeCenterTree 2 1)` (`two_lt_llyDistortion_threeCenterTree_two_one`).
* **Corollary 6.6**: `DN_LLY(C_n) = 1` for all `n ≥ 6`
  (`llyDistortion_cycleGraph_of_six_le`), and a finite connected graph `G` with girth at least `6`
  has `DN_LLY(G) < ∞` iff `G` is a tree or `G ≃g C_n` (`n ≥ 6`), with edge-count consequences
  (`finite_high_girth_llyDistortion_lt_top_iff`,
  `finite_high_girth_llyDistortion_eq_top_of_card_lt`,
  `finite_high_girth_llyDistortion_lt_top_iff_of_card_eq`).

## Source correspondence

Corresponds to Theorem 1.8 (lines 288–294) and Section 6 (lines 1651–1789) of `arXiv:2609.12125`:

* `\label{thm:skeleton-intro}`: `subgraphEdgeMap`, `compEdgeMap`,
  `llyDistortion_subgraph_le_of_edgeSet_subset_treeLike`,
  `llyDistortion_treeLikeSkeleton_component_le`.
* `\label{rem:no-general-subgraph-monotonicity}`: `doubleStarTwoTwoCopyCompleteSix`,
  `doubleStarTwoTwo_isContained_completeSix`, `llyDistortion_completeGraph`,
  `llyDistortion_completeGraph_six_lt_doubleStar_two_two`.
* `\label{cor:tree-like-degree-bound}`,
  `\label{eq:tree-like-degree-global}`: `edgeDegreeBound`,
  `sqrt_deg_sub_one_mul_le_llyDistortion`, `iSup_sqrt_deg_le_llyDistortion`,
  `iSup_real_sqrt_deg_le_toReal_llyDistortion`.
* `\label{rem:skeleton-global}`: `threeCenterTree_two_one_edge_sqrt_le`,
  `two_lt_llyDistortion_threeCenterTree_two_one`.
* `\label{cor:girth6}`: `llyDistortion_cycleGraph_of_six_le`,
  `finite_high_girth_llyDistortion_lt_top_iff`,
  `finite_high_girth_llyDistortion_eq_top_of_card_lt`,
  `finite_high_girth_llyDistortion_lt_top_iff_of_card_eq`.

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. Local Finiteness, Edge Restriction Maps, and Theorem 1.8 -/

section SubgraphComparison

variable {V W : Type*}

/-- Every subgraph coercion of a locally finite graph is locally finite. -/
noncomputable scoped instance instLocallyFiniteSubgraphCoe (G : SimpleGraph V) [G.LocallyFinite]
    (H : G.Subgraph) : H.coe.LocallyFinite := fun v ↦ by
  classical
  exact @Subgraph.coeFiniteAt _ G H v
    (Set.Finite.fintype ((Set.toFinite (G.neighborSet v.1)).subset (H.neighborSet_subset v.1)))

/-- The tree-like skeleton of a locally finite graph is locally finite. -/
noncomputable scoped instance instLocallyFiniteTreeLikeSkeleton (G : SimpleGraph V)
    [G.LocallyFinite] : (treeLikeSkeleton G).LocallyFinite := fun v ↦ by
  classical
  exact Set.Finite.fintype ((Set.toFinite (G.neighborSet v)).subset
    fun _ hw ↦ ((treeLikeSkeleton_adj G v _).1 hw).adj)

/-- Every connected component graph of a locally finite graph is locally finite. -/
noncomputable scoped instance instLocallyFiniteConnectedComponent (G : SimpleGraph V)
    [G.LocallyFinite] (C : G.ConnectedComponent) : C.toSimpleGraph.LocallyFinite := fun v ↦ by
  classical
  exact Set.Finite.fintype
    ((Set.toFinite (G.neighborSet v.1)).preimage Subtype.val_injective.injOn)

/-- Canonical edge-set injection from a subgraph `H : G.Subgraph` into `G.edgeSet`. -/
def subgraphEdgeMap {G : SimpleGraph V} (H : G.Subgraph) (e : H.coe.edgeSet) : G.edgeSet :=
  H.hom.mapEdgeSet e

lemma subgraphEdgeMap_def {G : SimpleGraph V} (H : G.Subgraph) (e : H.coe.edgeSet) :
    subgraphEdgeMap H e = H.hom.mapEdgeSet e := by rfl

@[simp, grind =] lemma subgraphEdgeMap_mk {G : SimpleGraph V} (H : G.Subgraph)
    {u v : H.verts} (h : H.coe.Adj u v) :
    subgraphEdgeMap H ⟨s(u, v), h⟩ = ⟨s(u.1, v.1), H.adj_sub h⟩ := by rfl

theorem subgraphEdgeMap_injective {G : SimpleGraph V} (H : G.Subgraph) :
    Function.Injective (subgraphEdgeMap H) :=
  Hom.mapEdgeSet.injective H.hom H.hom_injective

/-- Canonical edge-set injection from a connected component `C` of `treeLikeSkeleton G` into
`G.edgeSet`. -/
def compEdgeMap (G : SimpleGraph V) (C : (treeLikeSkeleton G).ConnectedComponent)
    (e : C.toSimpleGraph.edgeSet) : G.edgeSet :=
  ((Hom.ofLE (treeLikeSkeleton_le G)).comp C.toSimpleGraph_hom).mapEdgeSet e

lemma compEdgeMap_def (G : SimpleGraph V) (C : (treeLikeSkeleton G).ConnectedComponent)
    (e : C.toSimpleGraph.edgeSet) :
    compEdgeMap G C e =
      ((Hom.ofLE (treeLikeSkeleton_le G)).comp C.toSimpleGraph_hom).mapEdgeSet e := by rfl

@[simp, grind =] lemma compEdgeMap_mk (G : SimpleGraph V)
    (C : (treeLikeSkeleton G).ConnectedComponent) {u v : C} (h : C.toSimpleGraph.Adj u v) :
    compEdgeMap G C ⟨s(u, v), h⟩ =
      ⟨s(u.1, v.1), ((treeLikeSkeleton_adj G u.1 v.1).1 h).adj⟩ := by rfl

theorem compEdgeMap_injective (G : SimpleGraph V)
    (C : (treeLikeSkeleton G).ConnectedComponent) :
    Function.Injective (compEdgeMap G C) :=
  Hom.mapEdgeSet.injective ((Hom.ofLE (treeLikeSkeleton_le G)).comp C.toSimpleGraph_hom)
    (Function.injective_id.comp Subtype.val_injective)

private lemma isTreeLikeEdge_of_hom_injective {K : SimpleGraph W} {G : SimpleGraph V}
    (f : K →g G) (hf : Function.Injective f)
    (htl : ∀ ⦃u v : W⦄, K.Adj u v → G.IsTreeLikeEdge (f u) (f v))
    {u v : W} (huv : K.Adj u v) : K.IsTreeLikeEdge u v := by
  rw [K.isTreeLikeEdge_iff]
  refine ⟨huv, fun _ p hp hmem ↦ ?_⟩
  have hmem' : s(f u, f v) ∈ (p.map f).edges := by
    rw [Walk.edges_map, List.mem_map]
    exact ⟨s(u, v), hmem, rfl⟩
  have htl' := ((G.isTreeLikeEdge_iff (f u) (f v)).1 (htl huv)).2
  simpa [Walk.length_map] using htl' (p.map f) (hp.map hf) hmem'

private lemma edgeWeightFun_hom_of_adj {K : SimpleGraph W} {G : SimpleGraph V} (f : K →g G)
    (w : G.edgeSet → ℝ) {u v : W} (huv : K.Adj u v) :
    K.edgeWeightFun (w ∘ f.mapEdgeSet) u v = G.edgeWeightFun w (f u) (f v) := by
  rw [K.edgeWeightFun_of_adj _ huv, G.edgeWeightFun_of_adj w (f.map_adj huv)]
  rfl

private lemma edgeWeightedDegree_hom_le {K : SimpleGraph W} {G : SimpleGraph V}
    [K.LocallyFinite] [G.LocallyFinite] (f : K →g G) (hf : Function.Injective f)
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) (x : W) :
    K.edgeWeightedDegree (w ∘ f.mapEdgeSet) x ≤ G.edgeWeightedDegree w (f x) := by
  classical
  rw [edgeWeightedDegree_def, edgeWeightedDegree_def]
  have hsub : (K.neighborFinset x).map ⟨f, hf⟩ ⊆ G.neighborFinset (f x) := by
    intro z hz
    rcases Finset.mem_map.1 hz with ⟨y, hy, rfl⟩
    exact (G.mem_neighborFinset (f x) (f y)).2 (f.map_adj ((K.mem_neighborFinset x y).1 hy))
  calc
    ∑ y ∈ K.neighborFinset x, K.edgeWeightFun (w ∘ f.mapEdgeSet) x y
        = ∑ y ∈ K.neighborFinset x, G.edgeWeightFun w (f x) (f y) :=
          Finset.sum_congr rfl fun y hy ↦
            edgeWeightFun_hom_of_adj f w ((K.mem_neighborFinset x y).1 hy)
    _ = ∑ z ∈ (K.neighborFinset x).map ⟨f, hf⟩, G.edgeWeightFun w (f x) z :=
          (Finset.sum_map (K.neighborFinset x) ⟨f, hf⟩ (G.edgeWeightFun w (f x))).symm
    _ ≤ ∑ z ∈ G.neighborFinset (f x), G.edgeWeightFun w (f x) z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ G.edgeWeightFun_nonneg hw (f x) z

private lemma weightedLinLuYau_hom_ge {K : SimpleGraph W} {G : SimpleGraph V}
    [K.LocallyFinite] [G.LocallyFinite] (f : K →g G) (hf : Function.Injective f)
    (htl : ∀ ⦃u v : W⦄, K.Adj u v → G.IsTreeLikeEdge (f u) (f v))
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {u v : W} (huv : K.Adj u v) :
    G.weightedLinLuYau w (f u) (f v) ≤ K.weightedLinLuYau (w ∘ f.mapEdgeSet) u v := by
  set wK := w ∘ f.mapEdgeSet
  have hwK : K.IsPosEdgeSetWeight wK :=
    (K.isPosEdgeSetWeight_iff _).2 fun e ↦ hw.pos (f.mapEdgeSet e)
  have htlK : K.IsTreeLikeEdge u v := isTreeLikeEdge_of_hom_injective f hf htl huv
  rw [treeLike_curvature_formula hw (htl huv), treeLike_curvature_formula hwK htlK,
    edgeWeightFun_hom_of_adj f w huv]
  have hdu_pos : 0 < K.edgeWeightedDegree wK u := K.edgeWeightedDegree_pos_of_adj hwK huv
  have hdv_pos : 0 < K.edgeWeightedDegree wK v := K.edgeWeightedDegree_pos_of_adj hwK huv.symm
  have hinv_u : (G.edgeWeightedDegree w (f u))⁻¹ ≤ (K.edgeWeightedDegree wK u)⁻¹ :=
    inv_anti₀ hdu_pos (edgeWeightedDegree_hom_le f hf hw u)
  have hinv_v : (G.edgeWeightedDegree w (f v))⁻¹ ≤ (K.edgeWeightedDegree wK v)⁻¹ :=
    inv_anti₀ hdv_pos (edgeWeightedDegree_hom_le f hf hw v)
  have hw_nonneg : 0 ≤ 2 * G.edgeWeightFun w (f u) (f v) :=
    mul_nonneg zero_le_two (G.edgeWeightFun_nonneg hw (f u) (f v))
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (add_le_add hinv_u hinv_v) hw_nonneg) 2

private lemma isAdmissibleWeight_hom_of_isAdmissibleWeight {K : SimpleGraph W} {G : SimpleGraph V}
    [K.LocallyFinite] [G.LocallyFinite] (f : K →g G) (hf : Function.Injective f)
    (htl : ∀ ⦃u v : W⦄, K.Adj u v → G.IsTreeLikeEdge (f u) (f v))
    {w : G.edgeSet → ℝ} (hw : IsAdmissibleWeight G w) :
    IsAdmissibleWeight K (w ∘ f.mapEdgeSet) := by
  rw [isAdmissibleWeight_iff]
  refine ⟨(K.isPosEdgeSetWeight_iff _).2 fun e ↦ hw.pos.pos (f.mapEdgeSet e), fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : K.Adj u v := he
    rw [K.edgeWeightedLinLuYau_mk _ huv]
    refine le_trans ?_ (weightedLinLuYau_hom_ge f hf htl hw.pos huv)
    have hcurv := hw.curv_nonneg ⟨s(f u, f v), f.map_adj huv⟩
    rwa [G.edgeWeightedLinLuYau_mk w (f.map_adj huv)] at hcurv

private lemma weightDistortion_hom_le {K : SimpleGraph W} {G : SimpleGraph V}
    (f : K →g G) {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) (hfin : weightDistortion G w < ⊤) :
    weightDistortion K (w ∘ f.mapEdgeSet) ≤ weightDistortion G w := by
  by_cases hneK : Nonempty K.edgeSet
  · have : Nonempty G.edgeSet := ⟨f.mapEdgeSet hneK.some⟩
    obtain ⟨hb, hinf⟩ := weightDistortion_lt_top_iff.1 hfin
    have hbb : BddBelow (Set.range w) := ⟨0, by rintro _ ⟨e, rfl⟩; exact hw.nonneg e⟩
    rw [weightDistortion_of_bddAbove_pos_sInf hb hinf]
    refine weightDistortion_le_of_bounds hinf fun e ↦ ?_
    exact ⟨csInf_le hbb ⟨f.mapEdgeSet e, rfl⟩, le_csSup hb ⟨f.mapEdgeSet e, rfl⟩⟩
  · rw [weightDistortion_of_isEmpty (not_nonempty_iff.1 hneK)]
    exact one_le_weightDistortion hw

private lemma llyDistortion_hom_le {K : SimpleGraph W} {G : SimpleGraph V}
    [K.LocallyFinite] [G.LocallyFinite] (f : K →g G) (hf : Function.Injective f)
    (htl : ∀ ⦃u v : W⦄, K.Adj u v → G.IsTreeLikeEdge (f u) (f v)) :
    llyDistortion K ≤ llyDistortion G := by
  by_cases hneK : Nonempty K.edgeSet
  · have : Nonempty G.edgeSet := ⟨f.mapEdgeSet hneK.some⟩
    rw [llyDistortion_of_nonempty (G := G)]
    refine le_sInf ?_
    rintro d ⟨w, hw, rfl⟩
    by_cases hfin : weightDistortion G w < ⊤
    · exact (llyDistortion_le_of_admissible
        (isAdmissibleWeight_hom_of_isAdmissibleWeight f hf htl hw)).trans
        (weightDistortion_hom_le f hw.pos hfin)
    · exact le_of_le_of_eq le_top (top_unique (not_lt.1 hfin)).symm
  · rw [llyDistortion_of_isEmpty (not_nonempty_iff.1 hneK)]
    exact one_le_llyDistortion G

/-- Every edge of a subgraph `H` with `H.edgeSet ⊆ (treeLikeSkeleton G).edgeSet` is tree-like in
`H.coe`. -/
theorem subgraph_isTreeLikeEdge {G : SimpleGraph V} {H : G.Subgraph}
    (hsub : H.edgeSet ⊆ (treeLikeSkeleton G).edgeSet) {u v : H.verts} (huv : H.coe.Adj u v) :
    H.coe.IsTreeLikeEdge u v :=
  isTreeLikeEdge_of_hom_injective H.hom H.hom_injective (fun _ _ h ↦
    (treeLikeSkeleton_adj G _ _).1 (hsub (Subgraph.mem_edgeSet.2 h))) huv

/-- Restricting an admissible weight `w` on `G` to a subgraph `H` with edges in `E_tl(G)` yields
an admissible weight on `H.coe`. -/
theorem isAdmissibleWeight_subgraph_of_isAdmissibleWeight {G : SimpleGraph V} [G.LocallyFinite]
    {H : G.Subgraph} (hsub : H.edgeSet ⊆ (treeLikeSkeleton G).edgeSet)
    {w : G.edgeSet → ℝ} (hw : IsAdmissibleWeight G w) :
    IsAdmissibleWeight H.coe (w ∘ subgraphEdgeMap H) :=
  isAdmissibleWeight_hom_of_isAdmissibleWeight H.hom H.hom_injective
    (fun _ _ h ↦ (treeLikeSkeleton_adj G _ _).1 (hsub (Subgraph.mem_edgeSet.2 h))) hw

/-- Restricting a finite-distortion positive weight on `G` to a subgraph `H` does not increase
its multiplicative distortion. -/
theorem weightDistortion_subgraph_le {G : SimpleGraph V} (H : G.Subgraph) {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) (hfin : weightDistortion G w < ⊤) :
    weightDistortion H.coe (w ∘ subgraphEdgeMap H) ≤ weightDistortion G w :=
  weightDistortion_hom_le H.hom hw hfin

/-- **Theorem 1.8 (`\label{thm:skeleton-intro}`, subgraph form)**: if `H` is a subgraph of a
locally finite graph `G` with `H.edgeSet ⊆ (treeLikeSkeleton G).edgeSet`, then
`DN_LLY(H) ≤ DN_LLY(G)`. -/
theorem llyDistortion_subgraph_le_of_edgeSet_subset_treeLike {G : SimpleGraph V} [G.LocallyFinite]
    {H : G.Subgraph} (hsub : H.edgeSet ⊆ (treeLikeSkeleton G).edgeSet) :
    llyDistortion H.coe ≤ llyDistortion G :=
  llyDistortion_hom_le H.hom H.hom_injective
    (fun _ _ h ↦ (treeLikeSkeleton_adj G _ _).1 (hsub (Subgraph.mem_edgeSet.2 h)))

/-- Restricting an admissible weight `w` on `G` to a connected component `C` of
`treeLikeSkeleton G` yields an admissible weight on `C.toSimpleGraph`. -/
theorem isAdmissibleWeight_comp_of_isAdmissibleWeight {G : SimpleGraph V} [G.LocallyFinite]
    (C : (treeLikeSkeleton G).ConnectedComponent) {w : G.edgeSet → ℝ}
    (hw : IsAdmissibleWeight G w) :
    IsAdmissibleWeight C.toSimpleGraph (w ∘ compEdgeMap G C) :=
  isAdmissibleWeight_hom_of_isAdmissibleWeight
    ((Hom.ofLE (treeLikeSkeleton_le G)).comp C.toSimpleGraph_hom)
    (Function.injective_id.comp Subtype.val_injective)
    (fun _ _ h ↦ (treeLikeSkeleton_adj G _ _).1 h) hw

/-- Restricting a finite-distortion positive weight on `G` to a connected component `C` of
`treeLikeSkeleton G` does not increase its multiplicative distortion. -/
theorem weightDistortion_comp_le {G : SimpleGraph V}
    (C : (treeLikeSkeleton G).ConnectedComponent) {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) (hfin : weightDistortion G w < ⊤) :
    weightDistortion C.toSimpleGraph (w ∘ compEdgeMap G C) ≤ weightDistortion G w :=
  weightDistortion_hom_le ((Hom.ofLE (treeLikeSkeleton_le G)).comp C.toSimpleGraph_hom) hw hfin

/-- **Theorem 1.8 (`\label{thm:skeleton-intro}`, skeleton component form)**: every connected
component `C` of `treeLikeSkeleton G` satisfies `DN_LLY(C) ≤ DN_LLY(G)`. -/
theorem llyDistortion_treeLikeSkeleton_component_le {G : SimpleGraph V} [G.LocallyFinite]
    (C : (treeLikeSkeleton G).ConnectedComponent) :
    llyDistortion C.toSimpleGraph ≤ llyDistortion G :=
  llyDistortion_hom_le ((Hom.ofLE (treeLikeSkeleton_le G)).comp C.toSimpleGraph_hom)
    (Function.injective_id.comp Subtype.val_injective)
    (fun _ _ h ↦ (treeLikeSkeleton_adj G _ _).1 h)

end SubgraphComparison

/-! ### 2. Failure of Arbitrary Subgraph Monotonicity (Remark 6.1) -/

section NoGeneralSubgraphMonotonicity

private def doubleStarTwoTwoToFin6 : Option (Fin 2) ⊕ Option (Fin 2) ≃ Fin 6 where
  toFun
    | .inl none => 0
    | .inl (some 0) => 1
    | .inl (some 1) => 2
    | .inr none => 3
    | .inr (some 0) => 4
    | .inr (some 1) => 5
  invFun
    | 0 => .inl none
    | 1 => .inl (some 0)
    | 2 => .inl (some 1)
    | 3 => .inr none
    | 4 => .inr (some 0)
    | 5 => .inr (some 1)
  left_inv
    | .inl none | .inl (some 0) | .inl (some 1)
    | .inr none | .inr (some 0) | .inr (some 1) => rfl
  right_inv
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl

/-- **Remark 6.1**: explicit copy witnessing that
`doubleStar 2 2` is isomorphic to a subgraph of `completeGraph (Fin 6)`. -/
def doubleStarTwoTwoCopyCompleteSix : Copy (doubleStar 2 2) (completeGraph (Fin 6)) where
  toHom :=
    { toFun := doubleStarTwoTwoToFin6
      map_rel' := fun hab ↦
        doubleStarTwoTwoToFin6.injective.ne ((doubleStar 2 2).ne_of_adj hab) }
  injective' := doubleStarTwoTwoToFin6.injective

/-- `doubleStar 2 2` is contained as a subgraph in `completeGraph (Fin 6)`. -/
theorem doubleStarTwoTwo_isContained_completeSix :
    doubleStar 2 2 ⊑ completeGraph (Fin 6) :=
  ⟨doubleStarTwoTwoCopyCompleteSix⟩

/-- Every edge of `completeGraph (Fin n)` for `n ≥ 3` lies on a triangle and is therefore not
tree-like. -/
theorem not_isTreeLikeEdge_completeGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} :
    ¬ (completeGraph (Fin n)).IsTreeLikeEdge x y := by
  intro htl
  have hxy : x ≠ y := htl.adj
  have hex : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {x, y} := fun z _ ↦ by
      by_cases hzx : z = x
      · simp [hzx]
      · simp [hnot z hzx]
    have hcard := Finset.card_le_card hsub
    have hpair : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_fin] at hcard
    omega
  obtain ⟨z, hzx, hzy⟩ := hex
  have hxz : (completeGraph (Fin n)).Adj x z := hzx.symm
  have hzy' : (completeGraph (Fin n)).Adj z y := hzy
  have hyx : (completeGraph (Fin n)).Adj y x := hxy.symm
  let c : (completeGraph (Fin n)).Walk x x :=
    Walk.cons hxz (Walk.cons hzy' (Walk.cons hyx Walk.nil))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [c], ?_⟩
    · rw [Walk.isTrail_def]
      simp [c, hzx, hzx.symm, hzy, hxy, hxy.symm]
    · simp [c, hzy, hzx, hxy.symm]
  have h6 := (((completeGraph (Fin n)).isTreeLikeEdge_iff x y).1 htl).2 c hc
    (by simp [c, Sym2.eq_swap])
  simp [c] at h6

/-- For every `n : ℕ`, the complete graph `completeGraph (Fin n)` has nonnegative unweighted
Lin–Lu–Yau curvature everywhere and hence `DN_LLY(K_n) = 1`. -/
theorem llyDistortion_completeGraph {n : ℕ} :
    llyDistortion (completeGraph (Fin n)) = 1 := by
  rw [llyDistortion_eq_one_iff_of_finite]
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : (completeGraph (Fin n)).Adj x y := he
    have hne : x ≠ y := hxy
    rw [(completeGraph (Fin n)).edgeWeightedLinLuYau_mk _ hxy]
    refine le_weightedLinLuYau_of_forall_potential
      ((completeGraph (Fin n)).isPosEdgeSetWeight_const zero_lt_one) hxy fun f _ hdiff ↦ ?_
    have hnbr (u : Fin n) : (completeGraph (Fin n)).neighborFinset u = Finset.univ.erase u := by
      ext z
      simp [ne_comm]
    have hdeg (u : Fin n) : (completeGraph (Fin n)).degree u = n - 1 := by
      rw [← card_neighborFinset_eq_degree, hnbr u, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_fin]
    have hLap (u : Fin n) : (completeGraph (Fin n)).normWeightedLaplacian (fun _ ↦ 1) f u =
        ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ z ∈ Finset.univ.erase u, (f z - f u) := by
      rw [normWeightedLaplacian_def, edgeWeightedDegree_const_one, hdeg u, hnbr u]
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have huz : (completeGraph (Fin n)).Adj u z := (Finset.mem_erase.1 hz).1.symm
      rw [(completeGraph (Fin n)).edgeWeightFun_const_one huz, one_mul]
    rw [hLap x, hLap y, ← mul_sub]
    have hy_mem : y ∈ (Finset.univ : Finset (Fin n)).erase x :=
      Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ y⟩
    have hx_mem : x ∈ (Finset.univ : Finset (Fin n)).erase y :=
      Finset.mem_erase.2 ⟨hne, Finset.mem_univ x⟩
    have hsplit_x : ∑ z ∈ Finset.univ.erase x, (f z - f x) =
        (f y - f x) + ∑ z ∈ (Finset.univ.erase x).erase y, (f z - f x) :=
      (Finset.add_sum_erase _ _ hy_mem).symm
    have hsplit_y : ∑ z ∈ Finset.univ.erase y, (f z - f y) =
        (f x - f y) + ∑ z ∈ (Finset.univ.erase y).erase x, (f z - f y) :=
      (Finset.add_sum_erase _ _ hx_mem).symm
    rw [hsplit_x, hsplit_y, Finset.erase_right_comm]
    have hsum_nonneg : 0 ≤ ∑ z ∈ (Finset.univ.erase y).erase x, (f z - f x) -
        ∑ z ∈ (Finset.univ.erase y).erase x, (f z - f y) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun z _ ↦ by linarith
    have hinv_pos : 0 ≤ ((n - 1 : ℕ) : ℝ)⁻¹ := by positivity
    exact mul_nonneg hinv_pos (by linarith)

/-- **Remark 6.1**: although
`doubleStar 2 2 ⊑ completeGraph (Fin 6)`, `DN_LLY(K_6) = 1 < 2 = DN_LLY(ST_{2,2})`. -/
theorem llyDistortion_completeGraph_six_lt_doubleStar_two_two :
    llyDistortion (completeGraph (Fin 6)) < llyDistortion (doubleStar 2 2) := by
  rw [llyDistortion_completeGraph,
    llyDistortion_doubleStar (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)]
  have hsqrt : Real.sqrt (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  exact EReal.coe_lt_coe_iff.2 (by norm_num)

end NoGeneralSubgraphMonotonicity

/-! ### 3. Local Degree Bound Along Tree-Like Edges (Corollary 6.2) -/

section TreeLikeDegreeBound

variable {V : Type*}

/-- The local degree lower bound `√((d_x - 1)(d_y - 1))` on an unordered vertex pair `s(x, y)`. -/
noncomputable def edgeDegreeBound (G : SimpleGraph V) [G.LocallyFinite] (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y ↦ Real.sqrt (((G.degree x - 1 : ℕ) : ℝ) * ((G.degree y - 1 : ℕ) : ℝ)),
    fun x y ↦ by dsimp only; rw [mul_comm]⟩ e

lemma edgeDegreeBound_def (G : SimpleGraph V) [G.LocallyFinite] (e : Sym2 V) :
    edgeDegreeBound G e =
      Sym2.lift ⟨fun x y ↦ Real.sqrt (((G.degree x - 1 : ℕ) : ℝ) * ((G.degree y - 1 : ℕ) : ℝ)),
        fun x y ↦ by dsimp only; rw [mul_comm]⟩ e := by rfl

@[simp, grind =] lemma edgeDegreeBound_mk (G : SimpleGraph V) [G.LocallyFinite] (x y : V) :
    edgeDegreeBound G s(x, y) =
      Real.sqrt (((G.degree x - 1 : ℕ) : ℝ) * ((G.degree y - 1 : ℕ) : ℝ)) := by rfl

private lemma deg_sub_one_mul_inf_le_compLoad {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} {m : ℝ} (hm : ∀ e : G.edgeSet, m ≤ w e)
    {u v : V} (huv : G.Adj u v) :
    ((G.degree u - 1 : ℕ) : ℝ) * m ≤ G.edgeWeightedDegree w u - G.edgeWeightFun w u v := by
  classical
  have huv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 huv
  rw [edgeWeightedDegree_def, ← Finset.add_sum_erase _ _ huv_mem, add_sub_cancel_left]
  have hcard : ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
    rw [Finset.card_erase_of_mem huv_mem, G.card_neighborFinset_eq_degree]
  calc
    ((G.degree u - 1 : ℕ) : ℝ) * m
        = ∑ _z ∈ (G.neighborFinset u).erase v, m := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ z ∈ (G.neighborFinset u).erase v, G.edgeWeightFun w u z := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have huz : G.Adj u z := (G.mem_neighborFinset u z).1 (Finset.mem_of_mem_erase hz)
          rw [G.edgeWeightFun_of_adj w huz]
          exact hm _

/-- **Corollary 6.2**:
for every tree-like edge `x ∼ y` of a locally finite graph `G`,
`√((d_x - 1)(d_y - 1)) ≤ DN_LLY(G)`. -/
theorem sqrt_deg_sub_one_mul_le_llyDistortion {G : SimpleGraph V} [G.LocallyFinite]
    {x y : V} (htl : G.IsTreeLikeEdge x y) :
    ((Real.sqrt (((G.degree x - 1 : ℕ) : ℝ) * ((G.degree y - 1 : ℕ) : ℝ)) : ℝ) : EReal) ≤
      llyDistortion G := by
  have hxy : G.Adj x y := htl.adj
  have : Nonempty G.edgeSet := ⟨⟨s(x, y), hxy⟩⟩
  rw [le_llyDistortion_iff]
  intro w hw
  by_cases hfin : weightDistortion G w < ⊤
  · obtain ⟨hb, hinf⟩ := weightDistortion_lt_top_iff.1 hfin
    have hbb : BddBelow (Set.range w) := ⟨0, by rintro _ ⟨e, rfl⟩; exact hw.pos.nonneg e⟩
    set m : ℝ := sInf (Set.range w)
    set M : ℝ := sSup (Set.range w)
    have hm_le : ∀ e : G.edgeSet, m ≤ w e := fun e ↦ csInf_le hbb ⟨e, rfl⟩
    have hle_M : ∀ e : G.edgeSet, w e ≤ M := fun e ↦ le_csSup hb ⟨e, rfl⟩
    have hcurv : (G.edgeWeightedDegree w x - G.edgeWeightFun w x y) *
        (G.edgeWeightedDegree w y - G.edgeWeightFun w x y) ≤ (G.edgeWeightFun w x y) ^ 2 := by
      have h0 := hw.curv_nonneg ⟨s(x, y), hxy⟩
      rw [G.edgeWeightedLinLuYau_mk w hxy] at h0
      exact (treeLike_curvature_nonneg_iff hw.pos htl).1 h0
    have hdx : ((G.degree x - 1 : ℕ) : ℝ) * m ≤
        G.edgeWeightedDegree w x - G.edgeWeightFun w x y :=
      deg_sub_one_mul_inf_le_compLoad hm_le hxy
    have hdy : ((G.degree y - 1 : ℕ) : ℝ) * m ≤
        G.edgeWeightedDegree w y - G.edgeWeightFun w x y := by
      rw [G.edgeWeightFun_symm w x y]
      exact deg_sub_one_mul_inf_le_compLoad hm_le hxy.symm
    have hdx_nn : 0 ≤ ((G.degree x - 1 : ℕ) : ℝ) * m := by positivity
    have hdy_nn : 0 ≤ ((G.degree y - 1 : ℕ) : ℝ) * m := by positivity
    have hwxy_pos : 0 ≤ G.edgeWeightFun w x y := G.edgeWeightFun_nonneg hw.pos x y
    have hwxy_le : G.edgeWeightFun w x y ≤ M := by
      rw [G.edgeWeightFun_of_adj w hxy]
      exact hle_M _
    have hsq : ((G.degree x - 1 : ℕ) : ℝ) * ((G.degree y - 1 : ℕ) : ℝ) * m ^ 2 ≤ M ^ 2 := by
      calc
        ((G.degree x - 1 : ℕ) : ℝ) * ((G.degree y - 1 : ℕ) : ℝ) * m ^ 2
            = (((G.degree x - 1 : ℕ) : ℝ) * m) * (((G.degree y - 1 : ℕ) : ℝ) * m) := by ring
        _ ≤ (G.edgeWeightedDegree w x - G.edgeWeightFun w x y) *
              (G.edgeWeightedDegree w y - G.edgeWeightFun w x y) :=
            mul_le_mul hdx hdy hdy_nn (le_trans hdx_nn hdx)
        _ ≤ (G.edgeWeightFun w x y) ^ 2 := hcurv
        _ ≤ M ^ 2 := sq_le_sq' (by linarith) hwxy_le
    have hdiv : ((G.degree x - 1 : ℕ) : ℝ) * ((G.degree y - 1 : ℕ) : ℝ) ≤ (M / m) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hinf)]
      exact hsq
    have hM_nn : 0 ≤ M := le_trans hwxy_pos hwxy_le
    have hsqrt : Real.sqrt (((G.degree x - 1 : ℕ) : ℝ) * ((G.degree y - 1 : ℕ) : ℝ)) ≤
        M / m := by
      calc
        Real.sqrt (((G.degree x - 1 : ℕ) : ℝ) * ((G.degree y - 1 : ℕ) : ℝ))
            ≤ Real.sqrt ((M / m) ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = M / m := Real.sqrt_sq (div_nonneg hM_nn hinf.le)
    rw [weightDistortion_of_bddAbove_pos_sInf hb hinf]
    exact_mod_cast hsqrt
  · exact le_of_le_of_eq le_top (top_unique (not_lt.1 hfin)).symm

/-- **Corollary 6.2 (`\label{eq:tree-like-degree-global}`, `EReal` supremum form)**:
`⨆ e ∈ E_tl(G), √((d_x - 1)(d_y - 1)) ≤ DN_LLY(G)`. -/
theorem iSup_sqrt_deg_le_llyDistortion {G : SimpleGraph V} [G.LocallyFinite] :
    (⨆ e : (treeLikeSkeleton G).edgeSet, ((edgeDegreeBound G e.1 : ℝ) : EReal)) ≤
      llyDistortion G := by
  refine iSup_le fun ⟨e, he⟩ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    rw [edgeDegreeBound_mk]
    exact sqrt_deg_sub_one_mul_le_llyDistortion ((treeLikeSkeleton_adj G x y).1 he)

/-- **Corollary 6.2 (`\label{eq:tree-like-degree-global}`, finite-distortion `ℝ` supremum form)**:
when `E_tl(G) ≠ ∅` and `DN_LLY(G) < ∞`,
`⨆ e ∈ E_tl(G), √((d_x - 1)(d_y - 1)) ≤ (DN_LLY(G)).toReal`. -/
theorem iSup_real_sqrt_deg_le_toReal_llyDistortion {G : SimpleGraph V} [G.LocallyFinite]
    (hne : (treeLikeSkeleton G).edgeSet.Nonempty) (hfin : llyDistortion G < ⊤) :
    (⨆ e : (treeLikeSkeleton G).edgeSet, edgeDegreeBound G e.1) ≤
      (llyDistortion G).toReal := by
  have : Nonempty (treeLikeSkeleton G).edgeSet := ⟨⟨hne.some, hne.some_mem⟩⟩
  refine ciSup_le fun ⟨e, he⟩ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    rw [edgeDegreeBound_mk]
    have hle := sqrt_deg_sub_one_mul_le_llyDistortion ((treeLikeSkeleton_adj G x y).1 he)
    have htoReal := EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) hfin.ne
    simpa only [EReal.toReal_coe] using htoReal

end TreeLikeDegreeBound

/-! ### 4. Strictness Over the Local Degree Bound (Remark 6.4) -/

section SkeletonGlobalRemark

private lemma card_triple_le_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 := by
  have h1 := Finset.card_insert_le a ({b, c} : Finset α)
  have h2 := Finset.card_insert_le b ({c} : Finset α)
  rw [Finset.card_singleton] at h2
  omega

private lemma threeCenterTree_two_one_degree_le_three (v : ThreeCenterVertex 2 1) :
    (threeCenterTree 2 1).degree v ≤ 3 := by
  rw [← card_neighborFinset_eq_degree]
  cases v with
  | xCenter =>
    have hsub : (threeCenterTree 2 1).neighborFinset .xCenter ⊆
        {.yCenter, .xLeaf 0, .xLeaf 1} := fun z hz ↦ by
      rw [mem_neighborFinset, threeCenterTree_adj_iff] at hz
      cases z with
      | xLeaf i => fin_cases i <;> simp
      | _ => simp_all
    exact (Finset.card_le_card hsub).trans (card_triple_le_three _ _ _)
  | yCenter =>
    have hsub : (threeCenterTree 2 1).neighborFinset .yCenter ⊆
        {.xCenter, .zCenter, .yLeaf 0} := fun z hz ↦ by
      rw [mem_neighborFinset, threeCenterTree_adj_iff] at hz
      cases z with
      | yLeaf j => fin_cases j; simp
      | _ => simp_all
    exact (Finset.card_le_card hsub).trans (card_triple_le_three _ _ _)
  | zCenter =>
    have hsub : (threeCenterTree 2 1).neighborFinset .zCenter ⊆
        {.yCenter, .zLeaf 0, .zLeaf 1} := fun z hz ↦ by
      rw [mem_neighborFinset, threeCenterTree_adj_iff] at hz
      cases z with
      | zLeaf k => fin_cases k <;> simp
      | _ => simp_all
    exact (Finset.card_le_card hsub).trans (card_triple_le_three _ _ _)
  | xLeaf i =>
    have hsub : (threeCenterTree 2 1).neighborFinset (.xLeaf i) ⊆ {.xCenter} := fun z hz ↦ by
      rw [mem_neighborFinset, threeCenterTree_adj_iff] at hz
      cases z <;> simp_all
    exact (Finset.card_le_card hsub).trans (by decide)
  | yLeaf j =>
    have hsub : (threeCenterTree 2 1).neighborFinset (.yLeaf j) ⊆ {.yCenter} := fun z hz ↦ by
      rw [mem_neighborFinset, threeCenterTree_adj_iff] at hz
      cases z <;> simp_all
    exact (Finset.card_le_card hsub).trans (by decide)
  | zLeaf k =>
    have hsub : (threeCenterTree 2 1).neighborFinset (.zLeaf k) ⊆ {.zCenter} := fun z hz ↦ by
      rw [mem_neighborFinset, threeCenterTree_adj_iff] at hz
      cases z <;> simp_all
    exact (Finset.card_le_card hsub).trans (by decide)

/-- **Remark 6.4 (`\label{rem:skeleton-global}`, local bound)**: on `threeCenterTree 2 1`, every
edge `x ∼ y` satisfies `√((d_x - 1)(d_y - 1)) ≤ 2`. -/
theorem threeCenterTree_two_one_edge_sqrt_le {x y : ThreeCenterVertex 2 1}
    (hxy : (threeCenterTree 2 1).Adj x y) :
    Real.sqrt ((((threeCenterTree 2 1).degree x - 1 : ℕ) : ℝ) *
      (((threeCenterTree 2 1).degree y - 1 : ℕ) : ℝ)) ≤ 2 := by
  have hle : ∀ u v : ThreeCenterVertex 2 1,
      Real.sqrt ((((threeCenterTree 2 1).degree u - 1 : ℕ) : ℝ) *
        (((threeCenterTree 2 1).degree v - 1 : ℕ) : ℝ)) ≤ 2 := fun u v ↦ by
    have hu : (((threeCenterTree 2 1).degree u - 1 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.sub_le_of_le_add (threeCenterTree_two_one_degree_le_three u)
    have hv : (((threeCenterTree 2 1).degree v - 1 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.sub_le_of_le_add (threeCenterTree_two_one_degree_le_three v)
    have hmul : (((threeCenterTree 2 1).degree u - 1 : ℕ) : ℝ) *
        (((threeCenterTree 2 1).degree v - 1 : ℕ) : ℝ) ≤ 4 := by
      have hu_nn : 0 ≤ (((threeCenterTree 2 1).degree u - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hv_nn : 0 ≤ (((threeCenterTree 2 1).degree v - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      Real.sqrt ((((threeCenterTree 2 1).degree u - 1 : ℕ) : ℝ) *
          (((threeCenterTree 2 1).degree v - 1 : ℕ) : ℝ))
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hmul
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  cases x <;> cases y <;> first | (simp at hxy; done) | exact hle _ _

/-- **Remark 6.4 (`\label{rem:skeleton-global}`, strict gap)**: on `threeCenterTree 2 1`,
`2 < 1 + √3 = DN_LLY(threeCenterTree 2 1)`, so componentwise fixed-point distortion strictly
improves on the edgewise degree bound of Corollary 6.2. -/
theorem two_lt_llyDistortion_threeCenterTree_two_one :
    ((2 : ℝ) : EReal) < llyDistortion (threeCenterTree 2 1) := by
  rw [llyDistortion_threeCenterTree_two_one]
  refine EReal.coe_lt_coe_iff.2 ?_
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

end SkeletonGlobalRemark

/-! ### 5. Finite High-Girth Classification (Corollary 6.6) -/

section FiniteHighGirth

/-- **Corollary 6.6 (`\label{cor:girth6}`, cycle case)**: for every `n ≥ 6`,
`DN_LLY(C_n) = 1`. -/
theorem llyDistortion_cycleGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    llyDistortion (cycleGraph n) = 1 :=
  (llyDistortion_eq_one_iff_of_finite (G := cycleGraph n)).2 fun e ↦
    (edgeWeightedLinLuYau_cycleGraph_of_six_le hn e).ge

private lemma card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp_rw [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
  omega

private lemma card_edgeFinset_eq_card_of_iso_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {n : ℕ} (hn : 3 ≤ n) (φ : G ≃g cycleGraph n) :
    G.edgeFinset.card = Fintype.card V := by
  rw [φ.card_edgeFinset_eq, card_edgeFinset_cycleGraph hn,
    Fintype.card_congr φ.toEquiv, Fintype.card_fin]

/-- **Corollary 6.6 (`\label{cor:girth6}`, characterization)**: a finite connected graph `G` with
`6 ≤ G.egirth` has `DN_LLY(G) < ∞` if and only if `G` is a tree or isomorphic to `cycleGraph n`
for some `n ≥ 6`. -/
theorem finite_high_girth_llyDistortion_lt_top_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (hg : 6 ≤ G.egirth) :
    llyDistortion G < ⊤ ↔ G.IsTree ∨ ∃ n ≥ 6, Nonempty (G ≃g cycleGraph n) := by
  constructor
  · intro hfin
    rcases forest_or_cycle_of_llyDistortion_lt_top hG hfin with hcyc | hacyc
    · exact Or.inr hcyc
    · rw [treeLikeSkeleton_eq_self_of_six_le_egirth hg] at hacyc
      exact Or.inl ⟨hG, hacyc⟩
  · rintro (htree | ⟨n, hn, ⟨φ⟩⟩)
    · exact llyDistortion_lt_top_of_finite_isTree htree
    · rw [llyDistortion_eq_of_iso φ, llyDistortion_cycleGraph_of_six_le hn]
      exact EReal.coe_lt_top 1

/-- **Corollary 6.6 (`\label{cor:girth6}`, excess-edge obstruction)**: if `G` is finite and
connected with `6 ≤ G.egirth` and `|V| < |E(G)|`, then `DN_LLY(G) = ∞`. -/
theorem finite_high_girth_llyDistortion_eq_top_of_card_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [G.LocallyFinite]
    (hG : G.Connected) (hg : 6 ≤ G.egirth) (hcard : Fintype.card V < G.edgeFinset.card) :
    llyDistortion G = ⊤ := by
  by_contra hne
  have hfin : llyDistortion G < ⊤ := lt_top_iff_ne_top.2 hne
  rcases (finite_high_girth_llyDistortion_lt_top_iff hG hg).1 hfin with htree | ⟨n, hn, ⟨φ⟩⟩
  · have := htree.card_edgeFinset
    omega
  · have := card_edgeFinset_eq_card_of_iso_cycleGraph (by omega) φ
    omega

/-- **Corollary 6.6 (`\label{cor:girth6}`, unicyclic equality case)**: if `G` is finite and
connected with `6 ≤ G.egirth` and `|E(G)| = |V|`, then `DN_LLY(G) < ∞` if and only if
`G ≃g cycleGraph n` for some `n ≥ 6`. -/
theorem finite_high_girth_llyDistortion_lt_top_iff_of_card_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [G.LocallyFinite]
    (hG : G.Connected) (hg : 6 ≤ G.egirth) (hcard : G.edgeFinset.card = Fintype.card V) :
    llyDistortion G < ⊤ ↔ ∃ n ≥ 6, Nonempty (G ≃g cycleGraph n) := by
  rw [finite_high_girth_llyDistortion_lt_top_iff hG hg]
  refine ⟨fun h ↦ h.elim (fun htree ↦ ?_) id, Or.inr⟩
  have := htree.card_edgeFinset
  omega

end FiniteHighGirth

end Papers.arxiv_2609_12125
