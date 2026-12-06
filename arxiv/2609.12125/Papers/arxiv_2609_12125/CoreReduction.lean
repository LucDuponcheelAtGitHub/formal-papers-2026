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
public import PaperLib.Combinatorics.SimpleGraph.TwoCore
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 2-Core Reduction and Unicyclic Classification (Sections 3.2–3.3)

Formalization of Sections 3.2 and 3.3 of Qing Xia, *Curvature-Distortion Numbers of Graphs:
Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`), under standard Lean axioms:

* **Compressed 2-core `\widehat K_G`**: `coreHat G`, obtained from the induced `2`-core
  `G.induce G.twoCore.verts` by attaching a single pendant vertex to every boundary core vertex
  in `A_G = {x ∈ V(K) | ∃ u ∉ V(K), G.Adj x u}` (`coreAttachCount G x = 1`).
* **Lemma 3.4**: `weightedLinLuYau_coreHat_eq`, proving that
  aggregating the first-layer hanging weights `b_x = ∑_{u ∈ N_G(x) \ V(K)} w_{xu}` onto the
  pendant edges of `coreHat G` preserves weighted Lin–Lu–Yau curvature on every core edge.
* **Theorem 1.2**: `llyDistortion_lt_top_iff_coreHat`, proving
  `DN_LLY(G) < ∞ ↔ DN_LLY(\widehat K_G) < ∞` for finite connected graphs with nonempty `2`-core.
* **Corollary 3.5**: `llyDistortion_lt_top_of_core_pos_on_boundary`,
  showing `DN_LLY(G) < ∞` whenever the `2`-core admits an admissible weight with strictly positive
  curvature on every core edge meeting `A_G`.
* **Corollary 3.6**: `unicyclic_llyDistortion_lt_top_iff`,
  `unicyclic_llyDistortion_lt_top_iff_exists`, and `unicyclic_llyDistortion_eq_one_of_six_le`,
  classifying finite connected unicyclic graphs with `DN_LLY(G) < ∞`.

## Source correspondence

Corresponds to Sections 1, 3.2, and 3.3 of the staged source paper (`arXiv:2609.12125`,
`arXiv:2609.12125`):

* `\widehat K_G`, `A_G`: `coreAttachCount`, `boundaryNeighborFinset`, `coreHat`,
  `coreHat_connected`.
* `\label{lem:boundary-aggregation}`: `coreHatWeight`, `isPosEdgeSetWeight_coreHatWeight`,
  `weightedLinLuYau_coreHat_eq`.
* `\label{thm:core-reduction}`: `llyDistortion_lt_top_iff_coreHat`.
* `\label{cor:core-extension}`: `llyDistortion_lt_top_of_core_pos_on_boundary`.
* `\label{cor:unicyclic-classification}`: `unicyclic_llyDistortion_lt_top_iff`,
  `unicyclic_llyDistortion_lt_top_iff_exists`, `unicyclic_llyDistortion_eq_one_of_six_le`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 0. Local Finiteness Instances and Core-Hat Construction -/

section CoreHatConstruction

variable {V : Type*}

/-- Every induced subgraph of a locally finite simple graph is locally finite. -/
noncomputable scoped instance instLocallyFiniteInduceCore (G : SimpleGraph V)
    [G.LocallyFinite] (S : Set V) : (G.induce S).LocallyFinite := fun v ↦ by
  classical
  exact Set.Finite.fintype
    ((Set.toFinite (G.neighborSet v.1)).preimage Subtype.val_injective.injOn)

/-- Attaching finitely many pendants to each vertex of a locally finite graph yields a locally
finite graph. -/
noncomputable scoped instance instLocallyFiniteAttachPendants {W : Type*} (B : SimpleGraph W)
    [B.LocallyFinite] (count : W → ℕ) : (B.attachPendants count).LocallyFinite
  | Sum.inl w => by
    classical
    have hset : (B.attachPendants count).neighborSet (Sum.inl w) =
        (Sum.inl '' B.neighborSet w) ∪ Set.range (fun i : Fin (count w) ↦ Sum.inr ⟨w, i⟩) := by
      ext (u | ⟨u, i⟩)
      · simp [mem_neighborSet]
      · simp only [mem_neighborSet, attachPendants_adj_inl_inr, Set.mem_union, Set.mem_image,
          Set.mem_range, reduceCtorEq, and_false, exists_false, false_or]
        exact ⟨by rintro rfl; exact ⟨i, rfl⟩, by rintro ⟨j, h⟩; cases h; rfl⟩
    rw [hset]
    exact ((Set.toFinite (B.neighborSet w)).image Sum.inl |>.union
      (Set.finite_range _)).fintype
  | Sum.inr p => by
    classical
    have hset : (B.attachPendants count).neighborSet (Sum.inr p) = {Sum.inl p.1} := by
      ext (u | q) <;> simp [mem_neighborSet]
    rw [hset]; exact (Set.finite_singleton _).fintype

/-- Indicator function `1_{A_G}` on `G.twoCore.verts`: `1` if `x` has a neighbor outside
`G.twoCore.verts`, and `0` otherwise. -/
noncomputable def coreAttachCount (G : SimpleGraph V) (x : G.twoCore.verts) : ℕ :=
  @ite ℕ (∃ u ∉ G.twoCore.verts, G.Adj x.1 u) (Classical.propDecidable _) 1 0

lemma coreAttachCount_def (G : SimpleGraph V) (x : G.twoCore.verts) :
    coreAttachCount G x =
      @ite ℕ (∃ u ∉ G.twoCore.verts, G.Adj x.1 u) (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =] lemma coreAttachCount_eq_one_iff (G : SimpleGraph V) (x : G.twoCore.verts) :
    coreAttachCount G x = 1 ↔ ∃ u ∉ G.twoCore.verts, G.Adj x.1 u := by
  rw [coreAttachCount_def]; split_ifs with h <;> simp [h]

@[simp, grind =] lemma coreAttachCount_eq_zero_iff (G : SimpleGraph V) (x : G.twoCore.verts) :
    coreAttachCount G x = 0 ↔ ∀ u, G.Adj x.1 u → u ∈ G.twoCore.verts := by
  rw [coreAttachCount_def]; split_ifs with h
  · simp only [false_iff, not_forall]; obtain ⟨u, hu, hxu⟩ := h; exact ⟨u, hxu, hu⟩
  · exact ⟨fun _ u hxu ↦ by by_contra hu; exact h ⟨u, hu, hxu⟩, fun _ ↦ rfl⟩

lemma coreAttachCount_le_one (G : SimpleGraph V) (x : G.twoCore.verts) :
    coreAttachCount G x ≤ 1 := by
  rw [coreAttachCount_def]; split_ifs <;> omega

/-- The finite set of non-core neighbors `N_G(x) \ V(K)` of a core vertex `x`. -/
noncomputable def boundaryNeighborFinset (G : SimpleGraph V) [G.LocallyFinite]
    (x : G.twoCore.verts) : Finset V :=
  @Finset.filter V (· ∉ G.twoCore.verts) (fun _ ↦ Classical.propDecidable _)
    (G.neighborFinset x.1)

lemma boundaryNeighborFinset_def (G : SimpleGraph V) [G.LocallyFinite]
    (x : G.twoCore.verts) :
    boundaryNeighborFinset G x =
      @Finset.filter V (· ∉ G.twoCore.verts) (fun _ ↦ Classical.propDecidable _)
        (G.neighborFinset x.1) := by rfl

@[simp, grind =] lemma mem_boundaryNeighborFinset (G : SimpleGraph V) [G.LocallyFinite]
    (x : G.twoCore.verts) (u : V) :
    u ∈ boundaryNeighborFinset G x ↔ G.Adj x.1 u ∧ u ∉ G.twoCore.verts := by
  simp [boundaryNeighborFinset_def, G.mem_neighborFinset]

lemma boundaryNeighborFinset_nonempty_iff (G : SimpleGraph V) [G.LocallyFinite]
    (x : G.twoCore.verts) :
    (boundaryNeighborFinset G x).Nonempty ↔ coreAttachCount G x = 1 := by
  simp only [Finset.Nonempty, mem_boundaryNeighborFinset, coreAttachCount_eq_one_iff]
  exact ⟨fun ⟨u, hxu, hu⟩ ↦ ⟨u, hu, hxu⟩, fun ⟨u, hu, hxu⟩ ↦ ⟨u, hxu, hu⟩⟩

private lemma boundaryNeighborFinset_empty_of_zero {G : SimpleGraph V} [G.LocallyFinite]
    {z : G.twoCore.verts} (hz : coreAttachCount G z = 0) :
    boundaryNeighborFinset G z = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu; have hm := (mem_boundaryNeighborFinset G z u).1 hu
  exact hm.2 ((coreAttachCount_eq_zero_iff G z).1 hz u hm.1)

private lemma boundaryNeighborFinset_sum_pos {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w)
    {x : G.twoCore.verts} (hx : coreAttachCount G x = 1) :
    0 < ∑ u ∈ boundaryNeighborFinset G x, G.edgeWeightFun w x.1 u := by
  obtain ⟨u₀, hu₀⟩ := (boundaryNeighborFinset_nonempty_iff G x).2 hx
  exact Finset.sum_pos' (fun u _ ↦ G.edgeWeightFun_nonneg hw x.1 u)
    ⟨u₀, hu₀, G.edgeWeightFun_pos hw ((mem_boundaryNeighborFinset G x u₀).1 hu₀).1⟩

/-- The compressed `2`-core `\widehat K_G`, obtained by attaching one pendant vertex `x^∂` to
each boundary vertex `x ∈ A_G` of the `2`-core `G.induce G.twoCore.verts`. -/
noncomputable abbrev coreHat (G : SimpleGraph V) :
    SimpleGraph (G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) :=
  (G.induce G.twoCore.verts).attachPendants (coreAttachCount G)

/-- If `G` is connected and `G.twoCore.verts` is nonempty, then `coreHat G` is connected. -/
theorem coreHat_connected {G : SimpleGraph V} (hG : G.Connected)
    (hne : G.twoCore.verts.Nonempty) : (coreHat G).Connected := by
  rw [coreHat, connected_attachPendants_iff]
  exact (G.twoCoreCoeIsoInduce).connected_iff.mp (hG.twoCore_coe_connected hne)

private noncomputable def coreHatPairWeight (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) :
    (G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) →
    (G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) → ℝ
  | Sum.inl x, Sum.inl y => G.edgeWeightFun w x.1 y.1
  | Sum.inl x, Sum.inr _ => ∑ u ∈ boundaryNeighborFinset G x, G.edgeWeightFun w x.1 u
  | Sum.inr _, Sum.inl y => ∑ u ∈ boundaryNeighborFinset G y, G.edgeWeightFun w y.1 u
  | Sum.inr _, Sum.inr _ => 1

private lemma coreHatPairWeight_symm (G : SimpleGraph V) [G.LocallyFinite] (w : G.edgeSet → ℝ)
    (a b : G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) :
    coreHatPairWeight G w a b = coreHatPairWeight G w b a := by
  rcases a with x | _ <;> rcases b with y | _ <;> first | exact G.edgeWeightFun_symm w x.1 y.1 | rfl

/-- The aggregated edge weight `\widehat w` on `coreHat G` associated to an edge weight `w` on
`G`: equal to `w` on core edges and `b_x = ∑_{u ∈ N_G(x) \ V(K)} w_{xu}` on pendant edges. -/
noncomputable def coreHatWeight (G : SimpleGraph V) [G.LocallyFinite] (w : G.edgeSet → ℝ)
    (e : (coreHat G).edgeSet) : ℝ :=
  Sym2.lift ⟨coreHatPairWeight G w, coreHatPairWeight_symm G w⟩ e.1

@[simp, grind =] lemma coreHatWeight_inl_inl (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) {x y : G.twoCore.verts}
    (h : (coreHat G).Adj (Sum.inl x) (Sum.inl y)) :
    coreHatWeight G w ⟨s(Sum.inl x, Sum.inl y), h⟩ = G.edgeWeightFun w x.1 y.1 := by rfl

@[simp, grind =] lemma coreHatWeight_inl_inr (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) {x : G.twoCore.verts}
    {p : Σ z : G.twoCore.verts, Fin (coreAttachCount G z)}
    (h : (coreHat G).Adj (Sum.inl x) (Sum.inr p)) :
    coreHatWeight G w ⟨s(Sum.inl x, Sum.inr p), h⟩ =
      ∑ u ∈ boundaryNeighborFinset G x, G.edgeWeightFun w x.1 u := by rfl

@[simp, grind =] lemma coreHatWeight_inr_inl (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) {p : Σ z : G.twoCore.verts, Fin (coreAttachCount G z)}
    {y : G.twoCore.verts} (h : (coreHat G).Adj (Sum.inr p) (Sum.inl y)) :
    coreHatWeight G w ⟨s(Sum.inr p, Sum.inl y), h⟩ =
      ∑ u ∈ boundaryNeighborFinset G y, G.edgeWeightFun w y.1 u := by rfl

/-- If `w` is a strictly positive edge weight on `G`, then `coreHatWeight G w` is strictly
positive on every edge of `coreHat G`. -/
theorem isPosEdgeSetWeight_coreHatWeight {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) :
    (coreHat G).IsPosEdgeSetWeight (coreHatWeight G w) := by
  rw [(coreHat G).isPosEdgeSetWeight_iff]
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rcases a with x | ⟨x, i⟩ <;> rcases b with y | ⟨y, j⟩
    · exact G.edgeWeightFun_pos hw he
    · have hx : x = y := he
      subst hx
      have hc : coreAttachCount G x = 1 := by
        have := j.isLt; have := coreAttachCount_le_one G x; omega
      erw [coreHatWeight_inl_inr]; exact boundaryNeighborFinset_sum_pos hw hc
    · have hy : y = x := he
      subst hy
      have hc : coreAttachCount G y = 1 := by
        have := i.isLt; have := coreAttachCount_le_one G y; omega
      erw [coreHatWeight_inr_inl]; exact boundaryNeighborFinset_sum_pos hw hc
    · exact False.elim he

end CoreHatConstruction

/-! ### 1. Boundary Aggregation (Lemma 3.4) -/

section BoundaryAggregation

variable {V : Type*}

private lemma degree_coreHat_inr {G : SimpleGraph V} [(coreHat G).LocallyFinite]
    (p : Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) :
    (coreHat G).degree (Sum.inr p) = 1 := by
  have hnbr : (coreHat G).neighborFinset (Sum.inr p) = {Sum.inl p.1} := by
    ext (u | q) <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]

private lemma coreHat_weightedLinLuYau_inl_inr_nonneg {G : SimpleGraph V}
    [(coreHat G).LocallyFinite] {wHat : (coreHat G).edgeSet → ℝ}
    (hw : (coreHat G).IsPosEdgeSetWeight wHat) {x : G.twoCore.verts}
    {p : Σ z : G.twoCore.verts, Fin (coreAttachCount G z)}
    (h : (coreHat G).Adj (Sum.inl x) (Sum.inr p)) :
    0 ≤ (coreHat G).weightedLinLuYau wHat (Sum.inl x) (Sum.inr p) := by
  rw [(coreHat G).weightedLinLuYau_comm]
  exact ((coreHat G).weightedLinLuYau_pos_of_degree_eq_one hw
    (degree_coreHat_inr p) h.symm).le

private lemma sum_neighborFinset_coreHat_inl {G : SimpleGraph V}
    [(G.induce G.twoCore.verts).LocallyFinite] [(coreHat G).LocallyFinite]
    (z : G.twoCore.verts)
    (F : (G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) → ℝ) :
    ∑ a ∈ (coreHat G).neighborFinset (Sum.inl z), F a =
      (∑ u ∈ (G.induce G.twoCore.verts).neighborFinset z, F (Sum.inl u)) +
        ∑ i : Fin (coreAttachCount G z), F (Sum.inr ⟨z, i⟩) := by
  classical
  let VHat := G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)
  let eL : G.twoCore.verts ↪ VHat := ⟨Sum.inl, Sum.inl_injective⟩
  let eR : Fin (coreAttachCount G z) ↪ VHat :=
    ⟨fun i ↦ Sum.inr ⟨z, i⟩, fun _ _ h ↦ by cases h; rfl⟩
  have hdisj : Disjoint (((G.induce G.twoCore.verts).neighborFinset z).map eL)
      (Finset.univ.map eR) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, eL, eR]
      at ha hb
    obtain ⟨u, _, rfl⟩ := ha; obtain ⟨i, h⟩ := hb; cases h
  have hunion : (coreHat G).neighborFinset (Sum.inl z) =
      ((G.induce G.twoCore.verts).neighborFinset z).map eL ∪ Finset.univ.map eR := by
    ext (u | ⟨u, i⟩)
    · simp [mem_neighborFinset, eL, eR]
    · simp only [mem_neighborFinset, attachPendants_adj_inl_inr, Finset.mem_union,
        Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, false_or, eL, eR]
      exact ⟨by rintro rfl; exact ⟨i, rfl⟩, by rintro ⟨j, h⟩; cases h; rfl⟩
  rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl

private lemma sum_fin_coreAttachCount {G : SimpleGraph V} (z : G.twoCore.verts)
    (hz : coreAttachCount G z = 1) (F : Fin (coreAttachCount G z) → ℝ) :
    ∑ i : Fin (coreAttachCount G z), F i = F ⟨0, by omega⟩ := by
  have hsing : (Finset.univ : Finset (Fin (coreAttachCount G z))) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]; omega
  rw [hsing, Finset.sum_singleton]

private lemma sum_fin_coreAttachCount_zero {G : SimpleGraph V} {z : G.twoCore.verts}
    (hz : coreAttachCount G z = 0) (F : Fin (coreAttachCount G z) → ℝ) :
    ∑ i : Fin (coreAttachCount G z), F i = 0 :=
  Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim

private lemma sum_neighborFinset_split (G : SimpleGraph V) [G.LocallyFinite]
    [(G.induce G.twoCore.verts).LocallyFinite] (z : G.twoCore.verts) (g : V → ℝ) :
    ∑ u ∈ G.neighborFinset z.1, g u =
      (∑ u ∈ (G.induce G.twoCore.verts).neighborFinset z, g u.1) +
        ∑ u ∈ boundaryNeighborFinset G z, g u := by
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not (G.neighborFinset z.1)
    (· ∈ G.twoCore.verts) g
  have hc : (G.neighborFinset z.1).filter (· ∈ G.twoCore.verts) =
      ((G.induce G.twoCore.verts).neighborFinset z).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext v; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_map, mem_neighborFinset,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hzv, hv⟩ ↦ ⟨⟨v, hv⟩, hzv, rfl⟩, fun ⟨u, hzu, huv⟩ ↦ huv ▸ ⟨hzu, u.2⟩⟩
  have hb : (G.neighborFinset z.1).filter (· ∉ G.twoCore.verts) = boundaryNeighborFinset G z := by
    ext v; simp [mem_boundaryNeighborFinset, G.mem_neighborFinset]
  rw [← hpart, hc, hb, Finset.sum_map]; rfl

private lemma edgeWeightedDegree_coreHat_inl {G : SimpleGraph V} [G.LocallyFinite]
    [(coreHat G).LocallyFinite] (w : G.edgeSet → ℝ) (z : G.twoCore.verts) :
    (coreHat G).edgeWeightedDegree (coreHatWeight G w) (Sum.inl z) =
      G.edgeWeightedDegree w z.1 := by
  classical
  rw [edgeWeightedDegree_def, edgeWeightedDegree_def, sum_neighborFinset_coreHat_inl,
    sum_neighborFinset_split]
  congr 1
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hzu : (coreHat G).Adj (Sum.inl z) (Sum.inl u) :=
      ((G.induce G.twoCore.verts).mem_neighborFinset z u).1 hu
    rw [(coreHat G).edgeWeightFun_of_adj _ hzu, coreHatWeight_inl_inl]
  · by_cases hc : coreAttachCount G z = 1
    · rw [sum_fin_coreAttachCount z hc]
      have hzp : (coreHat G).Adj (Sum.inl z) (Sum.inr ⟨z, ⟨0, by omega⟩⟩) := rfl
      rw [(coreHat G).edgeWeightFun_of_adj _ hzp, coreHatWeight_inl_inr]
    · have hc0 : coreAttachCount G z = 0 := by have := coreAttachCount_le_one G z; omega
      rw [sum_fin_coreAttachCount_zero hc0, boundaryNeighborFinset_empty_of_zero hc0,
        Finset.sum_empty]

private lemma inr_eq_of_root_eq {G : SimpleGraph V} {z : G.twoCore.verts}
    {p : Σ x : G.twoCore.verts, Fin (coreAttachCount G x)} (hp : p.1 = z) :
    p = ⟨z, ⟨0, by have h := Fin.pos p.2; rwa [hp] at h⟩⟩ := by
  rcases p with ⟨x, i⟩; dsimp only at hp; subst hp
  congr 1; ext; have := coreAttachCount_le_one G x; omega

/-- **Lemma 3.4**: aggregating the boundary weights
`b_x = ∑_{u ∈ N_G(x) \ V(K)} w_{xu}` onto the pendant edges `x x^∂` of `coreHat G` preserves
the weighted Lin–Lu–Yau curvature of every `2`-core edge. -/
theorem weightedLinLuYau_coreHat_eq {G : SimpleGraph V} [G.LocallyFinite]
    [(coreHat G).LocallyFinite] (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : G.twoCore.verts}
    (hxy : G.Adj x.1 y.1) :
    G.weightedLinLuYau w x.1 y.1 =
      (coreHat G).weightedLinLuYau (coreHatWeight G w) (Sum.inl x) (Sum.inl y) := by
  classical
  have hwHat : (coreHat G).IsPosEdgeSetWeight (coreHatWeight G w) :=
    isPosEdgeSetWeight_coreHatWeight hw
  have hxyHat : (coreHat G).Adj (Sum.inl x) (Sum.inl y) := hxy
  refine le_antisymm ?_ ?_
  · obtain ⟨fHat, hfHat_lip, hfHat_diff, hfHat_eq⟩ :=
      (coreHat G).exists_optimal_potential_weightedLinLuYau hwHat hxyHat
    let gComp (C : G.ComponentCompl G.twoCore.verts) : ℝ :=
      have hrc : coreAttachCount G ⟨C.twoCoreRoot hG hne, C.twoCoreRoot_mem hG hne⟩ = 1 :=
        (coreAttachCount_eq_one_iff G _).2 ⟨C.twoCoreEntry hG hne,
          C.notMem_of_mem (C.twoCoreEntry_mem hG hne), C.adj_twoCoreRoot_twoCoreEntry hG hne⟩
      fHat (Sum.inr ⟨⟨C.twoCoreRoot hG hne, C.twoCoreRoot_mem hG hne⟩, ⟨0, by omega⟩⟩)
    let g : V → ℝ := fun v ↦
      if hv : v ∈ G.twoCore.verts then fHat (Sum.inl ⟨v, hv⟩)
      else gComp (G.componentComplMk hv)
    have hg_core (z : G.twoCore.verts) : g z.1 = fHat (Sum.inl z) := by simp [g, z.2]
    have hg_bdry {z : G.twoCore.verts} {u : V} (hu : u ∈ boundaryNeighborFinset G z)
        (hc : coreAttachCount G z = 1) : g u = fHat (Sum.inr ⟨z, ⟨0, by omega⟩⟩) := by
      obtain ⟨hzu, huK⟩ := (mem_boundaryNeighborFinset G z u).1 hu
      simp only [g, huK, ↓reduceDIte, gComp]
      have hroot := (twoCoreRoot_and_entry_componentComplMk_of_adj hG hne z.2 huK hzu).1
      congr 1; exact congrArg Sum.inr (inr_eq_of_root_eq (Subtype.ext hroot))
    have hg_lip : ∀ a b : V, G.Adj a b → |g a - g b| ≤ 1 := by
      have hadj_bdry {a b : V} (ha : a ∈ G.twoCore.verts) (hb : b ∉ G.twoCore.verts)
          (hab : G.Adj a b) : |g a - g b| ≤ 1 := by
        simp only [g, ha, hb, ↓reduceDIte, gComp]
        let C := G.componentComplMk hb
        have hroot := (C.eq_twoCoreRoot_and_eq_twoCoreEntry_of_adj hG hne ha
          (G.componentComplMk_mem hb) hab).1
        have hrc : coreAttachCount G ⟨C.twoCoreRoot hG hne, C.twoCoreRoot_mem hG hne⟩ = 1 :=
          (coreAttachCount_eq_one_iff G _).2 ⟨C.twoCoreEntry hG hne,
            C.notMem_of_mem (C.twoCoreEntry_mem hG hne), C.adj_twoCoreRoot_twoCoreEntry hG hne⟩
        have hadjHat : (coreHat G).Adj (Sum.inl ⟨a, ha⟩)
            (Sum.inr ⟨⟨C.twoCoreRoot hG hne, C.twoCoreRoot_mem hG hne⟩, ⟨0, by omega⟩⟩) := by
          rw [attachPendants_adj_inl_inr]; exact Subtype.ext hroot
        exact hfHat_lip _ _ hadjHat
      intro a b hab
      by_cases ha : a ∈ G.twoCore.verts <;> by_cases hb : b ∈ G.twoCore.verts
      · simpa only [g, ha, hb, ↓reduceDIte] using hfHat_lip (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) hab
      · exact hadj_bdry ha hb hab
      · rw [abs_sub_comm]; exact hadj_bdry hb ha hab.symm
      · have hC : G.componentComplMk ha = G.componentComplMk hb :=
          G.componentComplMk_eq_of_adj ha hb hab
        have hgeq : g a = g b := by
          simp only [g, ha, hb, ↓reduceDIte]
          exact congrArg gComp hC
        rw [hgeq, sub_self, abs_zero]; exact zero_le_one
    have hg_diff : g y.1 - g x.1 = 1 := by rw [hg_core y, hg_core x]; exact hfHat_diff
    have hlap (z : G.twoCore.verts) : G.normWeightedLaplacian w g z.1 =
        (coreHat G).normWeightedLaplacian (coreHatWeight G w) fHat (Sum.inl z) := by
      rw [normWeightedLaplacian_def, normWeightedLaplacian_def, edgeWeightedDegree_coreHat_inl]
      congr 1; rw [sum_neighborFinset_split, sum_neighborFinset_coreHat_inl]; congr 1
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hzu : (coreHat G).Adj (Sum.inl z) (Sum.inl u) :=
          ((G.induce G.twoCore.verts).mem_neighborFinset z u).1 hu
        rw [(coreHat G).edgeWeightFun_of_adj _ hzu, coreHatWeight_inl_inl, hg_core u, hg_core z]
      · by_cases hc : coreAttachCount G z = 1
        · rw [sum_fin_coreAttachCount z hc]
          have hzp : (coreHat G).Adj (Sum.inl z) (Sum.inr ⟨z, ⟨0, by omega⟩⟩) := rfl
          rw [(coreHat G).edgeWeightFun_of_adj _ hzp, coreHatWeight_inl_inr, hg_core z,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun u hu ↦ by rw [hg_bdry hu hc]
        · have hc0 : coreAttachCount G z = 0 := by have := coreAttachCount_le_one G z; omega
          rw [boundaryNeighborFinset_empty_of_zero hc0, Finset.sum_empty,
            sum_fin_coreAttachCount_zero hc0]
    rw [hfHat_eq, ← hlap x, ← hlap y]
    exact G.weightedLinLuYau_le_of_potential hw hxy hg_lip hg_diff
  · obtain ⟨f, hf_lip, hf_diff, hf_eq⟩ := G.exists_optimal_potential_weightedLinLuYau hw hxy
    let b (z : G.twoCore.verts) : ℝ := ∑ u ∈ boundaryNeighborFinset G z, G.edgeWeightFun w z.1 u
    let fHat : (G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) → ℝ
      | Sum.inl z => f z.1
      | Sum.inr p => (∑ u ∈ boundaryNeighborFinset G p.1, G.edgeWeightFun w p.1.1 u * f u) / b p.1
    have hfHat_lip : ∀ a c, (coreHat G).Adj a c → |fHat a - fHat c| ≤ 1 := by
      have hinl_inr (z : G.twoCore.verts)
          (p : Σ x : G.twoCore.verts, Fin (coreAttachCount G x))
          (hzp : (coreHat G).Adj (Sum.inl z) (Sum.inr p)) :
          |fHat (Sum.inl z) - fHat (Sum.inr p)| ≤ 1 := by
        have hp_root : p.1 = z := ((attachPendants_adj_inl_inr _ _ _ _).1 hzp).symm
        have hc : coreAttachCount G z = 1 := by
          have h1 := Fin.pos p.2; rw [hp_root] at h1; have := coreAttachCount_le_one G z; omega
        have hbpos := boundaryNeighborFinset_sum_pos hw hc
        rw [inr_eq_of_root_eq hp_root]
        have hnum : fHat (Sum.inl z) - fHat (Sum.inr ⟨z, ⟨0, by omega⟩⟩) =
            (∑ u ∈ boundaryNeighborFinset G z, G.edgeWeightFun w z.1 u * (f z.1 - f u)) / b z := by
          dsimp only [fHat, b]
          rw [Finset.sum_congr rfl fun u _ ↦ mul_sub (G.edgeWeightFun w z.1 u) (f z.1) (f u),
            Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div, mul_div_cancel_left₀ _ hbpos.ne']
        rw [hnum, abs_div, abs_of_pos hbpos, div_le_one hbpos]
        calc |∑ u ∈ boundaryNeighborFinset G z, G.edgeWeightFun w z.1 u * (f z.1 - f u)|
            ≤ ∑ u ∈ boundaryNeighborFinset G z, |G.edgeWeightFun w z.1 u * (f z.1 - f u)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u ∈ boundaryNeighborFinset G z, G.edgeWeightFun w z.1 u := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              rw [abs_mul, abs_of_nonneg (G.edgeWeightFun_nonneg hw z.1 u)]
              exact mul_le_of_le_one_right (G.edgeWeightFun_nonneg hw z.1 u)
                (hf_lip z.1 u ((mem_boundaryNeighborFinset G z u).1 hu).1)
      intro a c hac
      rcases a with z | p <;> rcases c with z' | q
      · exact hf_lip z.1 z'.1 hac
      · exact hinl_inr z q hac
      · rw [abs_sub_comm]; exact hinl_inr z' p hac.symm
      · exact False.elim hac
    have hlap (z : G.twoCore.verts) :
        (coreHat G).normWeightedLaplacian (coreHatWeight G w) fHat (Sum.inl z) =
          G.normWeightedLaplacian w f z.1 := by
      rw [normWeightedLaplacian_def, normWeightedLaplacian_def, edgeWeightedDegree_coreHat_inl]
      congr 1; rw [sum_neighborFinset_coreHat_inl, sum_neighborFinset_split]; congr 1
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hzu : (coreHat G).Adj (Sum.inl z) (Sum.inl u) :=
          ((G.induce G.twoCore.verts).mem_neighborFinset z u).1 hu
        rw [(coreHat G).edgeWeightFun_of_adj _ hzu, coreHatWeight_inl_inl]
      · by_cases hc : coreAttachCount G z = 1
        · rw [sum_fin_coreAttachCount z hc]
          have hzp : (coreHat G).Adj (Sum.inl z) (Sum.inr ⟨z, ⟨0, by omega⟩⟩) := rfl
          have hbpos := boundaryNeighborFinset_sum_pos hw hc
          rw [(coreHat G).edgeWeightFun_of_adj _ hzp, coreHatWeight_inl_inr]
          change b z * ((∑ u ∈ boundaryNeighborFinset G z,
              G.edgeWeightFun w z.1 u * f u) / b z - f z.1) =
            ∑ u ∈ boundaryNeighborFinset G z, G.edgeWeightFun w z.1 u * (f u - f z.1)
          rw [mul_sub, mul_div_cancel₀ _ hbpos.ne']
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
        · have hc0 : coreAttachCount G z = 0 := by have := coreAttachCount_le_one G z; omega
          rw [sum_fin_coreAttachCount_zero hc0, boundaryNeighborFinset_empty_of_zero hc0,
            Finset.sum_empty]
    rw [hf_eq, ← hlap x, ← hlap y]
    exact (coreHat G).weightedLinLuYau_le_of_potential hwHat hxyHat hfHat_lip hf_diff

end BoundaryAggregation

/-! ### 2. Exact 2-Core Reduction (Theorem 1.2) -/

section CoreReductionTheorem

variable {V : Type*}

private lemma exists_isAdmissibleWeight_iff_llyDistortion_lt_top {W : Type*} [Finite W]
    (H : SimpleGraph W) [H.LocallyFinite] :
    llyDistortion H < ⊤ ↔ ∃ w : H.edgeSet → ℝ, IsAdmissibleWeight H w := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite H.edgeSet
  refine ⟨fun hfin ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨w, hw, _⟩ := llyDistortion_lt_top_iff.1 hfin; exact ⟨w, hw⟩
  · exact (llyDistortion_le_of_admissible hw).trans_lt (weightDistortion_lt_top_of_finite hw.pos)

private lemma weightedLinLuYau_congr_incident {G : SimpleGraph V} [G.LocallyFinite]
    {w₁ w₂ : G.edgeSet → ℝ} (hw₁ : G.IsPosEdgeSetWeight w₁) (hw₂ : G.IsPosEdgeSetWeight w₂)
    {x y : V} (hxy : G.Adj x y)
    (hx : ∀ z, G.Adj x z → G.edgeWeightFun w₁ x z = G.edgeWeightFun w₂ x z)
    (hy : ∀ z, G.Adj y z → G.edgeWeightFun w₁ y z = G.edgeWeightFun w₂ y z) :
    G.weightedLinLuYau w₁ x y = G.weightedLinLuYau w₂ x y := by
  have hlap_eq {f : V → ℝ} {a : V}
      (ha : ∀ z, G.Adj a z → G.edgeWeightFun w₁ a z = G.edgeWeightFun w₂ a z) :
      G.normWeightedLaplacian w₁ f a = G.normWeightedLaplacian w₂ f a := by
    have hdeg : G.edgeWeightedDegree w₁ a = G.edgeWeightedDegree w₂ a := by
      rw [edgeWeightedDegree_def, edgeWeightedDegree_def]
      exact Finset.sum_congr rfl fun z hz ↦ ha z ((G.mem_neighborFinset a z).1 hz)
    rw [normWeightedLaplacian_def, normWeightedLaplacian_def, hdeg]
    congr 1; exact Finset.sum_congr rfl fun z hz ↦ by rw [ha z ((G.mem_neighborFinset a z).1 hz)]
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hlip, hdiff, heq⟩ := G.exists_optimal_potential_weightedLinLuYau hw₂ hxy
    rw [heq, ← hlap_eq hx, ← hlap_eq hy]
    exact G.weightedLinLuYau_le_of_potential hw₁ hxy hlip hdiff
  · obtain ⟨f, hlip, hdiff, heq⟩ := G.exists_optimal_potential_weightedLinLuYau hw₁ hxy
    rw [heq, hlap_eq hx, hlap_eq hy]
    exact G.weightedLinLuYau_le_of_potential hw₂ hxy hlip hdiff

private noncomputable def bdryEdgeShare {G : SimpleGraph V} [G.LocallyFinite]
    (wHat : (coreHat G).edgeSet → ℝ) (x : G.twoCore.verts) : ℝ :=
  @dite ℝ (coreAttachCount G x = 1) (Classical.propDecidable _)
    (fun hc ↦ wHat ⟨s(Sum.inl x, Sum.inr ⟨x, ⟨0, by omega⟩⟩), rfl⟩ /
      ((boundaryNeighborFinset G x).card : ℝ))
    (fun _ ↦ 1)

private lemma bdryEdgeShare_pos {G : SimpleGraph V} [G.LocallyFinite]
    {wHat : (coreHat G).edgeSet → ℝ} (hwHat : (coreHat G).IsPosEdgeSetWeight wHat)
    (x : G.twoCore.verts) : 0 < bdryEdgeShare wHat x := by
  dsimp only [bdryEdgeShare]; split_ifs with hc
  · obtain ⟨u₀, hu₀⟩ := (boundaryNeighborFinset_nonempty_iff G x).2 hc
    exact div_pos (hwHat.pos _) (Nat.cast_pos.2 (Finset.card_pos.2 ⟨u₀, hu₀⟩))
  · exact zero_lt_one

private noncomputable def baseWeightFromCoreHat {G : SimpleGraph V} [G.LocallyFinite]
    (wHat : (coreHat G).edgeSet → ℝ) (u v : V) : ℝ :=
  @dite ℝ (u ∈ G.twoCore.verts) (Classical.propDecidable _)
    (fun hu ↦ @dite ℝ (v ∈ G.twoCore.verts) (Classical.propDecidable _)
      (fun hv ↦ @dite ℝ (G.Adj u v) (Classical.propDecidable _)
        (fun huv ↦ wHat ⟨s(Sum.inl ⟨u, hu⟩, Sum.inl ⟨v, hv⟩), huv⟩)
        (fun _ ↦ 1))
      (fun _ ↦ bdryEdgeShare wHat ⟨u, hu⟩))
    (fun _ ↦ @dite ℝ (v ∈ G.twoCore.verts) (Classical.propDecidable _)
      (fun hv ↦ bdryEdgeShare wHat ⟨v, hv⟩)
      (fun _ ↦ 1))

private lemma baseWeightFromCoreHat_symm {G : SimpleGraph V} [G.LocallyFinite]
    (wHat : (coreHat G).edgeSet → ℝ) (u v : V) :
    baseWeightFromCoreHat wHat u v = baseWeightFromCoreHat wHat v u := by
  by_cases hu : u ∈ G.twoCore.verts <;> by_cases hv : v ∈ G.twoCore.verts <;>
    simp only [baseWeightFromCoreHat, hu, hv, ↓reduceDIte]
  by_cases huv : G.Adj u v
  · simp only [huv, huv.symm, ↓reduceDIte]; congr 1; ext1; exact Sym2.eq_swap
  · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
    simp only [huv, hvu, ↓reduceDIte]

/-- **Theorem 1.2**: for a finite connected graph `G` with nonempty
`2`-core, `DN_LLY(G) < ∞` if and only if `DN_LLY(\widehat K_G) < ∞`. -/
theorem llyDistortion_lt_top_iff_coreHat [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    [(coreHat G).LocallyFinite] (hG : G.Connected) (hne : G.twoCore.verts.Nonempty) :
    llyDistortion G < ⊤ ↔ llyDistortion (coreHat G) < ⊤ := by
  classical
  rw [exists_isAdmissibleWeight_iff_llyDistortion_lt_top G,
    exists_isAdmissibleWeight_iff_llyDistortion_lt_top (coreHat G)]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨coreHatWeight G w, (isAdmissibleWeight_iff _ _).2
      ⟨isPosEdgeSetWeight_coreHatWeight hw.pos, fun ⟨e, he⟩ ↦ ?_⟩⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases a with x | p <;> rcases b with y | q
      · have hxy : G.Adj x.1 y.1 := he
        have hxyHat : (coreHat G).Adj (Sum.inl x) (Sum.inl y) := he
        rw [(coreHat G).edgeWeightedLinLuYau_mk _ hxyHat,
          ← weightedLinLuYau_coreHat_eq hG hne hw.pos hxy, ← G.edgeWeightedLinLuYau_mk w hxy]
        exact hw.curv_nonneg ⟨s(x.1, y.1), hxy⟩
      · have hxq : (coreHat G).Adj (Sum.inl x) (Sum.inr q) := he
        rw [(coreHat G).edgeWeightedLinLuYau_mk _ hxq, (coreHat G).weightedLinLuYau_comm]
        exact ((coreHat G).weightedLinLuYau_pos_of_degree_eq_one
          (isPosEdgeSetWeight_coreHatWeight hw.pos) (degree_coreHat_inr q) hxq.symm).le
      · have hpy : (coreHat G).Adj (Sum.inr p) (Sum.inl y) := he
        rw [(coreHat G).edgeWeightedLinLuYau_mk _ hpy]
        exact ((coreHat G).weightedLinLuYau_pos_of_degree_eq_one
          (isPosEdgeSetWeight_coreHatWeight hw.pos) (degree_coreHat_inr p) hpy).le
      · exact False.elim he
  · rintro ⟨wHat, hwHat⟩
    let w₀ : G.edgeSet → ℝ := fun e ↦
      Sym2.lift ⟨baseWeightFromCoreHat wHat, baseWeightFromCoreHat_symm wHat⟩ e.1
    have hw₀_pos : G.IsPosEdgeSetWeight w₀ := by
      rw [G.isPosEdgeSetWeight_iff]
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        change 0 < baseWeightFromCoreHat wHat u v
        by_cases hu : u ∈ G.twoCore.verts <;> by_cases hv : v ∈ G.twoCore.verts <;>
          simp only [baseWeightFromCoreHat, hu, hv, huv, ↓reduceDIte]
        · exact hwHat.pos.pos _
        · exact bdryEdgeShare_pos hwHat.pos ⟨u, hu⟩
        · exact bdryEdgeShare_pos hwHat.pos ⟨v, hv⟩
        · exact zero_lt_one
    have hcomp_ext (C : G.ComponentCompl G.twoCore.verts) :
        ∃ wC : G.edgeSet → ℝ, G.IsPosEdgeSetWeight wC ∧
          (∀ e : G.edgeSet, (C.twoCoreRoot hG hne ∈ e.1 ∨
            ¬ ∀ z ∈ e.1, z ∈ insert (C.twoCoreRoot hG hne) (C : Set V)) → wC e = w₀ e) ∧
          (∀ u ∈ insert (C.twoCoreRoot hG hne) (C : Set V),
            ∀ v ∈ insert (C.twoCoreRoot hG hne) (C : Set V),
              G.Adj u v → 0 ≤ G.weightedLinLuYau wC u v) := by
      refine exists_rooted_tree_extension (Set.mem_insert _ _) (Set.toFinite _)
        (C.isTree_induce_insert_twoCoreRoot hG hne) ?_ hw₀_pos
      rintro v (rfl | hvC) hvr z hz
      · exact (hvr rfl).elim
      · exact C.adj_mem_insert_twoCoreRoot hG hne hvC hz
    let wC (C : G.ComponentCompl G.twoCore.verts) : G.edgeSet → ℝ := (hcomp_ext C).choose
    have hwC_spec (C : G.ComponentCompl G.twoCore.verts) := (hcomp_ext C).choose_spec
    let wFinal : G.edgeSet → ℝ := fun e ↦
      if hex : ∃ C : G.ComponentCompl G.twoCore.verts, ∀ z ∈ e.1, z ∈ (C : Set V) then
        wC hex.choose e
      else w₀ e
    have hwFinal_pos : G.IsPosEdgeSetWeight wFinal := by
      rw [G.isPosEdgeSetWeight_iff]; intro e; dsimp only [wFinal]
      split_ifs with hex
      · exact (hwC_spec hex.choose).1.pos e
      · exact hw₀_pos.pos e
    have hwFinal_core_eq (e : G.edgeSet) (hx : ∃ x ∈ e.1, x ∈ G.twoCore.verts) :
        wFinal e = w₀ e := by
      have hnot : ¬ ∃ C : G.ComponentCompl G.twoCore.verts, ∀ z ∈ e.1, z ∈ (C : Set V) := by
        rintro ⟨C, hC⟩; obtain ⟨x, hxe, hxK⟩ := hx; exact C.notMem_of_mem (hC x hxe) hxK
      simp only [wFinal, hnot, ↓reduceDIte]
    have hcoreHat_eq : coreHatWeight G wFinal = wHat := by
      have hbdry_eq (z : G.twoCore.verts)
          (p : Σ x : G.twoCore.verts, Fin (coreAttachCount G x))
          (hzp : z = p.1) (hadj : s(Sum.inl z, Sum.inr p) ∈ (coreHat G).edgeSet) :
          ∑ u ∈ boundaryNeighborFinset G z, G.edgeWeightFun wFinal z.1 u =
            wHat ⟨s(Sum.inl z, Sum.inr p), hadj⟩ := by
        rcases p with ⟨x₀, i⟩; dsimp only at hzp; subst hzp
        have hc : coreAttachCount G z = 1 := by
          have := Fin.pos i; have := coreAttachCount_le_one G z; omega
        have hi : i = ⟨0, by omega⟩ := by ext; omega
        subst hi
        have hsum_eq : ∑ u ∈ boundaryNeighborFinset G z, G.edgeWeightFun wFinal z.1 u =
            ∑ _u ∈ boundaryNeighborFinset G z,
              wHat ⟨s(Sum.inl z, Sum.inr ⟨z, ⟨0, by omega⟩⟩), rfl⟩ /
                ((boundaryNeighborFinset G z).card : ℝ) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          obtain ⟨hzu, huK⟩ := (mem_boundaryNeighborFinset G z u).1 hu
          rw [G.edgeWeightFun_of_adj wFinal hzu,
            hwFinal_core_eq _ ⟨z.1, Sym2.mem_mk_left _ _, z.2⟩]
          change baseWeightFromCoreHat wHat z.1 u = _
          simp only [baseWeightFromCoreHat, z.2, huK, ↓reduceDIte, bdryEdgeShare, hc]
        obtain ⟨u₀, hu₀⟩ := (boundaryNeighborFinset_nonempty_iff G z).2 hc
        have hne_card : ((boundaryNeighborFinset G z).card : ℝ) ≠ 0 :=
          (Nat.cast_pos.2 (Finset.card_pos.2 ⟨u₀, hu₀⟩)).ne'
        rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hne_card]
      ext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with x | p <;> rcases b with y | q
        · have hxy : G.Adj x.1 y.1 := he
          erw [coreHatWeight_inl_inl]
          rw [G.edgeWeightFun_of_adj wFinal hxy,
            hwFinal_core_eq _ ⟨x.1, Sym2.mem_mk_left _ _, x.2⟩]
          change baseWeightFromCoreHat wHat x.1 y.1 = _
          simp only [baseWeightFromCoreHat, x.2, y.2, hxy, ↓reduceDIte]
        · erw [coreHatWeight_inl_inr]; exact hbdry_eq x q he he
        · erw [coreHatWeight_inr_inl]
          have hpy : (coreHat G).Adj (Sum.inr p) (Sum.inl y) := he
          have hyp : y = p.1 := (attachPendants_adj_inl_inr _ _ _ _).1 hpy.symm
          simpa only [show s(Sum.inl y, Sum.inr p) = s(Sum.inr p, Sum.inl y) from Sym2.eq_swap]
            using hbdry_eq y p hyp (by simpa only [Sym2.eq_swap] using he)
        · exact False.elim he
    refine ⟨wFinal, (isAdmissibleWeight_iff _ _).2 ⟨hwFinal_pos, fun ⟨e, he⟩ ↦ ?_⟩⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      rw [G.edgeWeightedLinLuYau_mk wFinal huv]
      have hnoncore (C : G.ComponentCompl G.twoCore.verts)
          (huR : u ∈ insert (C.twoCoreRoot hG hne) (C : Set V))
          (hvR : v ∈ insert (C.twoCoreRoot hG hne) (C : Set V)) :
          0 ≤ G.weightedLinLuYau wFinal u v := by
        have hcongr (a : V) (haR : a ∈ insert (C.twoCoreRoot hG hne) (C : Set V))
            (b : V) (hab : G.Adj a b) :
            G.edgeWeightFun wFinal a b = G.edgeWeightFun (wC C) a b := by
          rw [G.edgeWeightFun_of_adj wFinal hab, G.edgeWeightFun_of_adj (wC C) hab]
          dsimp only [wFinal]
          split_ifs with hex
          · have hCeq : hex.choose = C := by
              have haC' : a ∈ (hex.choose : Set V) := hex.choose_spec a (Sym2.mem_mk_left _ _)
              rcases haR with rfl | haC
              · exact False.elim (hex.choose.notMem_of_mem haC' (C.twoCoreRoot_mem hG hne))
              · exact ((ComponentCompl.mem_supp_iff.1 haC').2.symm.trans
                  (ComponentCompl.mem_supp_iff.1 haC).2)
            rw [hCeq]
          · refine ((hwC_spec C).2.1 ⟨s(a, b), hab⟩ ?_).symm
            by_contra hnot; push Not at hnot; apply hex; refine ⟨C, fun z hz ↦ ?_⟩
            rcases hnot.2 z hz with rfl | hzC
            · exact (hnot.1 hz).elim
            · exact hzC
        rw [weightedLinLuYau_congr_incident hwFinal_pos (hwC_spec C).1 huv
          (hcongr u huR) (hcongr v hvR)]
        exact (hwC_spec C).2.2 u huR v hvR huv
      by_cases hu : u ∈ G.twoCore.verts <;> by_cases hv : v ∈ G.twoCore.verts
      · have hxy : G.Adj (⟨u, hu⟩ : G.twoCore.verts).1 (⟨v, hv⟩ : G.twoCore.verts).1 := huv
        have hxyHat : (coreHat G).Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) := huv
        rw [weightedLinLuYau_coreHat_eq hG hne hwFinal_pos hxy, hcoreHat_eq,
          ← (coreHat G).edgeWeightedLinLuYau_mk wHat hxyHat]
        exact hwHat.curv_nonneg ⟨s(Sum.inl ⟨u, hu⟩, Sum.inl ⟨v, hv⟩), hxyHat⟩
      · let C := G.componentComplMk hv
        have huR : u ∈ insert (C.twoCoreRoot hG hne) (C : Set V) :=
          ((C.eq_twoCoreRoot_and_eq_twoCoreEntry_of_adj hG hne hu
            (G.componentComplMk_mem hv) huv).1) ▸ Set.mem_insert _ _
        exact hnoncore C huR (Set.mem_insert_of_mem _ (G.componentComplMk_mem hv))
      · let C := G.componentComplMk hu
        have hvR : v ∈ insert (C.twoCoreRoot hG hne) (C : Set V) :=
          ((C.eq_twoCoreRoot_and_eq_twoCoreEntry_of_adj hG hne hv
            (G.componentComplMk_mem hu) huv.symm).1) ▸ Set.mem_insert _ _
        exact hnoncore C (Set.mem_insert_of_mem _ (G.componentComplMk_mem hu)) hvR
      · let C := G.componentComplMk hu
        exact hnoncore C (Set.mem_insert_of_mem _ (G.componentComplMk_mem hu))
          (C.adj_mem_insert_twoCoreRoot hG hne (G.componentComplMk_mem hu) huv)

end CoreReductionTheorem

/-! ### 3. Core Extension Criterion (Corollary 3.5) -/

section CoreExtension

variable {V : Type*}

private noncomputable def coreHatEpsPairWeight {G : SimpleGraph V}
    (w₀ : (G.induce G.twoCore.verts).edgeSet → ℝ) (ε : ℝ) :
    (G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) →
    (G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) → ℝ
  | Sum.inl x, Sum.inl y => (G.induce G.twoCore.verts).edgeWeightFun w₀ x y
  | Sum.inl _, Sum.inr _ => ε
  | Sum.inr _, Sum.inl _ => ε
  | Sum.inr _, Sum.inr _ => 1

private lemma coreHatEpsPairWeight_symm {G : SimpleGraph V}
    (w₀ : (G.induce G.twoCore.verts).edgeSet → ℝ) (ε : ℝ)
    (a b : G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) :
    coreHatEpsPairWeight w₀ ε a b = coreHatEpsPairWeight w₀ ε b a := by
  rcases a with x | _ <;> rcases b with y | _
  · exact (G.induce G.twoCore.verts).edgeWeightFun_symm w₀ x y
  · rfl
  · rfl
  · rfl

private noncomputable def coreHatEpsWeight {G : SimpleGraph V}
    (w₀ : (G.induce G.twoCore.verts).edgeSet → ℝ) (ε : ℝ)
    (e : (coreHat G).edgeSet) : ℝ :=
  Sym2.lift ⟨coreHatEpsPairWeight w₀ ε, coreHatEpsPairWeight_symm w₀ ε⟩ e.1

private lemma isPosEdgeSetWeight_coreHatEpsWeight {G : SimpleGraph V}
    {w₀ : (G.induce G.twoCore.verts).edgeSet → ℝ}
    (hw₀ : (G.induce G.twoCore.verts).IsPosEdgeSetWeight w₀) {ε : ℝ} (hε : 0 < ε) :
    (coreHat G).IsPosEdgeSetWeight (coreHatEpsWeight w₀ ε) := by
  rw [(coreHat G).isPosEdgeSetWeight_iff]
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rcases a with x | _ <;> rcases b with y | _
    · exact (G.induce G.twoCore.verts).edgeWeightFun_pos hw₀ he
    · exact hε
    · exact hε
    · exact False.elim he

private lemma coreHatEps_laplacian_zero_attach {G : SimpleGraph V}
    [(G.induce G.twoCore.verts).LocallyFinite] [(coreHat G).LocallyFinite]
    {w₀ : (G.induce G.twoCore.verts).edgeSet → ℝ} (ε : ℝ)
    (fHat : (G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) → ℝ)
    {z : G.twoCore.verts} (hz : coreAttachCount G z = 0) :
    (coreHat G).normWeightedLaplacian (coreHatEpsWeight w₀ ε) fHat (Sum.inl z) =
      (G.induce G.twoCore.verts).normWeightedLaplacian w₀ (fun a ↦ fHat (Sum.inl a)) z := by
  let K := G.induce G.twoCore.verts
  have hdeg : (coreHat G).edgeWeightedDegree (coreHatEpsWeight w₀ ε) (Sum.inl z) =
      K.edgeWeightedDegree w₀ z := by
    rw [edgeWeightedDegree_def, edgeWeightedDegree_def, sum_neighborFinset_coreHat_inl]
    have h0 : ∑ i : Fin (coreAttachCount G z),
        (coreHat G).edgeWeightFun (coreHatEpsWeight w₀ ε) (Sum.inl z) (Sum.inr ⟨z, i⟩) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hzu : (coreHat G).Adj (Sum.inl z) (Sum.inl u) := (K.mem_neighborFinset z u).1 hu
    rw [(coreHat G).edgeWeightFun_of_adj _ hzu]; rfl
  rw [normWeightedLaplacian_def, normWeightedLaplacian_def, hdeg]; congr 1
  rw [sum_neighborFinset_coreHat_inl]
  have h0 : ∑ i : Fin (coreAttachCount G z),
      (coreHat G).edgeWeightFun (coreHatEpsWeight w₀ ε) (Sum.inl z) (Sum.inr ⟨z, i⟩) *
        (fHat (Sum.inr ⟨z, i⟩) - fHat (Sum.inl z)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hzu : (coreHat G).Adj (Sum.inl z) (Sum.inl u) := (K.mem_neighborFinset z u).1 hu
  rw [(coreHat G).edgeWeightFun_of_adj _ hzu]; rfl

private lemma coreHatEps_laplacian_sub_bound {G : SimpleGraph V}
    [(G.induce G.twoCore.verts).LocallyFinite] [(coreHat G).LocallyFinite]
    {w₀ : (G.induce G.twoCore.verts).edgeSet → ℝ}
    (hw₀ : (G.induce G.twoCore.verts).IsPosEdgeSetWeight w₀) {ε : ℝ} (hε : 0 < ε)
    (fHat : (G.twoCore.verts ⊕ Σ x : G.twoCore.verts, Fin (coreAttachCount G x)) → ℝ)
    (hfHat : ∀ a b, (coreHat G).Adj a b → |fHat a - fHat b| ≤ 1)
    {z : G.twoCore.verts} (hd₀ : 0 < (G.induce G.twoCore.verts).edgeWeightedDegree w₀ z) :
    |(coreHat G).normWeightedLaplacian (coreHatEpsWeight w₀ ε) fHat (Sum.inl z) -
      (G.induce G.twoCore.verts).normWeightedLaplacian w₀ (fun a ↦ fHat (Sum.inl a)) z| ≤
      2 * ε / (G.induce G.twoCore.verts).edgeWeightedDegree w₀ z := by
  let K := G.induce G.twoCore.verts
  by_cases hc : coreAttachCount G z = 1
  · let p : Σ x : G.twoCore.verts, Fin (coreAttachCount G x) := ⟨z, ⟨0, by omega⟩⟩
    have hzp : (coreHat G).Adj (Sum.inl z) (Sum.inr p) := rfl
    let d₀ : ℝ := K.edgeWeightedDegree w₀ z
    let S : ℝ :=
      ∑ u ∈ K.neighborFinset z, K.edgeWeightFun w₀ z u * (fHat (Sum.inl u) - fHat (Sum.inl z))
    let δ : ℝ := fHat (Sum.inr p) - fHat (Sum.inl z)
    have hdeg_eq :
        (coreHat G).edgeWeightedDegree (coreHatEpsWeight w₀ ε) (Sum.inl z) = d₀ + ε := by
      rw [edgeWeightedDegree_def, sum_neighborFinset_coreHat_inl, sum_fin_coreAttachCount z hc]
      congr 1
      · dsimp only [d₀]; rw [edgeWeightedDegree_def]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hzu : (coreHat G).Adj (Sum.inl z) (Sum.inl u) := (K.mem_neighborFinset z u).1 hu
        rw [(coreHat G).edgeWeightFun_of_adj _ hzu]; rfl
      · rw [(coreHat G).edgeWeightFun_of_adj _ hzp]; rfl
    have hsum_eq : ∑ a ∈ (coreHat G).neighborFinset (Sum.inl z),
        (coreHat G).edgeWeightFun (coreHatEpsWeight w₀ ε) (Sum.inl z) a *
          (fHat a - fHat (Sum.inl z)) = S + ε * δ := by
      rw [sum_neighborFinset_coreHat_inl, sum_fin_coreAttachCount z hc]; congr 1
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hzu : (coreHat G).Adj (Sum.inl z) (Sum.inl u) := (K.mem_neighborFinset z u).1 hu
        rw [(coreHat G).edgeWeightFun_of_adj _ hzu]; rfl
      · rw [(coreHat G).edgeWeightFun_of_adj _ hzp]; rfl
    have hlap1 : (coreHat G).normWeightedLaplacian (coreHatEpsWeight w₀ ε) fHat (Sum.inl z) =
        (S + ε * δ) / (d₀ + ε) := by
      rw [normWeightedLaplacian_def, hdeg_eq, hsum_eq, inv_mul_eq_div]
    have hlap2 : K.normWeightedLaplacian w₀ (fun a ↦ fHat (Sum.inl a)) z = S / d₀ := by
      dsimp only [d₀, S]; rw [normWeightedLaplacian_def, inv_mul_eq_div]
    have hd₀_ne : d₀ ≠ 0 := hd₀.ne'
    have hden_ne : d₀ + ε ≠ 0 := by linarith
    have hdiff_eq : (S + ε * δ) / (d₀ + ε) - S / d₀ = ε * (δ * d₀ - S) / ((d₀ + ε) * d₀) := by
      field_simp; ring
    have hS_bd : |S| ≤ d₀ := by
      calc |S| ≤ ∑ u ∈ K.neighborFinset z,
            |K.edgeWeightFun w₀ z u * (fHat (Sum.inl u) - fHat (Sum.inl z))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ K.neighborFinset z, K.edgeWeightFun w₀ z u := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hzu : K.Adj z u := (K.mem_neighborFinset z u).1 hu
          rw [abs_mul, abs_of_nonneg (K.edgeWeightFun_nonneg hw₀ z u)]
          exact mul_le_of_le_one_right (K.edgeWeightFun_nonneg hw₀ z u)
            (hfHat (Sum.inl u) (Sum.inl z) hzu.symm)
        _ = d₀ := (edgeWeightedDegree_def K w₀ z).symm
    have hnum_bd : |δ * d₀ - S| ≤ 2 * d₀ := by
      have hδ_bd : |δ| ≤ 1 := hfHat (Sum.inr p) (Sum.inl z) hzp.symm
      calc |δ * d₀ - S| ≤ |δ * d₀| + |S| := abs_sub _ _
        _ = |δ| * d₀ + |S| := by rw [abs_mul, abs_of_pos hd₀]
        _ ≤ 1 * d₀ + d₀ := add_le_add (mul_le_mul_of_nonneg_right hδ_bd hd₀.le) hS_bd
        _ = 2 * d₀ := by ring
    have hden_pos : 0 < (d₀ + ε) * d₀ := mul_pos (add_pos hd₀ hε) hd₀
    rw [hlap1, hlap2, hdiff_eq, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos hε]
    calc ε * |δ * d₀ - S| / ((d₀ + ε) * d₀)
        ≤ ε * (2 * d₀) / ((d₀ + ε) * d₀) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_bd hε.le) hden_pos.le
      _ ≤ ε * (2 * d₀) / (d₀ * d₀) :=
          div_le_div_of_nonneg_left (mul_nonneg hε.le (by linarith))
            (mul_pos hd₀ hd₀) (by nlinarith)
      _ = 2 * ε / d₀ := by field_simp [hd₀_ne]
  · have hc0 : coreAttachCount G z = 0 := by have := coreAttachCount_le_one G z; omega
    rw [coreHatEps_laplacian_zero_attach ε fHat hc0, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg zero_le_two hε.le) hd₀.le

/-- **Corollary 3.5**: if `G` is finite and connected with nonempty
`2`-core `K = G.induce G.twoCore.verts`, and `K` carries an admissible positive edge weight `w₀`
whose curvature in `K` is strictly positive on every edge meeting `A_G`, then `DN_LLY(G) < ∞`. -/
theorem llyDistortion_lt_top_of_core_pos_on_boundary [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] [(G.induce G.twoCore.verts).LocallyFinite]
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    {w₀ : (G.induce G.twoCore.verts).edgeSet → ℝ}
    (hw₀ : IsAdmissibleWeight (G.induce G.twoCore.verts) w₀)
    (hpos : ∀ e : (G.induce G.twoCore.verts).edgeSet,
      (∃ x ∈ e.1, ∃ u ∉ G.twoCore.verts, G.Adj x.1 u) →
        0 < (G.induce G.twoCore.verts).edgeWeightedLinLuYau w₀ e) :
    llyDistortion G < ⊤ := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite G.twoCore.verts
  let K := G.induce G.twoCore.verts
  have := Fintype.ofFinite K.edgeSet
  have hd_pos : ∀ z : G.twoCore.verts, 0 < K.edgeWeightedDegree w₀ z := fun z ↦ by
    obtain ⟨u₁, hu₁, -, -, -, ha₁, -⟩ := G.hasMinDegreeTwo_twoCore z.1 z.2
    exact K.edgeWeightedDegree_pos_of_adj hw₀.pos (show K.Adj z ⟨u₁, hu₁⟩ from ha₁.adj_sub)
  let Ebdry : Finset K.edgeSet :=
    Finset.univ.filter fun e : K.edgeSet ↦ ∃ x ∈ e.1, ∃ u ∉ G.twoCore.verts, G.Adj x.1 u
  let M : ℝ := 1 + ∑ z : G.twoCore.verts, 4 / K.edgeWeightedDegree w₀ z
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ z : G.twoCore.verts, 4 / K.edgeWeightedDegree w₀ z :=
      Finset.sum_nonneg fun z _ ↦ div_nonneg (by norm_num) (hd_pos z).le
    linarith
  have hbound_xy (x y : G.twoCore.verts) :
      2 / K.edgeWeightedDegree w₀ x + 2 / K.edgeWeightedDegree w₀ y ≤ M := by
    have h1 : 2 / K.edgeWeightedDegree w₀ x ≤
        ∑ z : G.twoCore.verts, 2 / K.edgeWeightedDegree w₀ z :=
      Finset.single_le_sum (fun z _ ↦ div_nonneg zero_le_two (hd_pos z).le) (Finset.mem_univ x)
    have h2 : 2 / K.edgeWeightedDegree w₀ y ≤
        ∑ z : G.twoCore.verts, 2 / K.edgeWeightedDegree w₀ z :=
      Finset.single_le_sum (fun z _ ↦ div_nonneg zero_le_two (hd_pos z).le) (Finset.mem_univ y)
    have h4 : (∑ z : G.twoCore.verts, 2 / K.edgeWeightedDegree w₀ z) +
        ∑ z : G.twoCore.verts, 2 / K.edgeWeightedDegree w₀ z =
        ∑ z : G.twoCore.verts, 4 / K.edgeWeightedDegree w₀ z := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ ↦ by ring
    linarith
  obtain ⟨ε, hε_pos, hε_bdry⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ e ∈ Ebdry, ε * M < K.edgeWeightedLinLuYau w₀ e := by
    by_cases hneE : Ebdry.Nonempty
    · obtain ⟨e₀, he₀, hmin⟩ := Ebdry.exists_min_image (K.edgeWeightedLinLuYau w₀) hneE
      have hη : 0 < K.edgeWeightedLinLuYau w₀ e₀ := hpos e₀ (Finset.mem_filter.1 he₀).2
      refine ⟨K.edgeWeightedLinLuYau w₀ e₀ / (2 * M), div_pos hη (mul_pos two_pos hM_pos),
        fun e he ↦ ?_⟩
      have hle := hmin e he
      have hmul : K.edgeWeightedLinLuYau w₀ e₀ / (2 * M) * M =
          K.edgeWeightedLinLuYau w₀ e₀ / 2 := by field_simp [hM_pos.ne']
      rw [hmul]; linarith
    · exact ⟨1, zero_lt_one, fun e he ↦ (hneE ⟨e, he⟩).elim⟩
  let wEps := coreHatEpsWeight w₀ ε
  have hwEps_pos : (coreHat G).IsPosEdgeSetWeight wEps :=
    isPosEdgeSetWeight_coreHatEpsWeight hw₀.pos hε_pos
  have hwEps_adm : IsAdmissibleWeight (coreHat G) wEps := by
    rw [isAdmissibleWeight_iff]; refine ⟨hwEps_pos, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases a with x | p <;> rcases b with y | q
      · have hxy : K.Adj x y := he
        have hxyHat : (coreHat G).Adj (Sum.inl x) (Sum.inl y) := he
        rw [(coreHat G).edgeWeightedLinLuYau_mk _ hxyHat]
        let eK : K.edgeSet := ⟨s(x, y), hxy⟩
        by_cases heK : eK ∈ Ebdry
        · have hcurv_pos := hε_bdry eK heK
          rw [K.edgeWeightedLinLuYau_mk w₀ hxy] at hcurv_pos
          have hle : ε * (2 / K.edgeWeightedDegree w₀ x + 2 / K.edgeWeightedDegree w₀ y) ≤
              ε * M := mul_le_mul_of_nonneg_left (hbound_xy x y) hε_pos.le
          have hdiv_eq : ε * (2 / K.edgeWeightedDegree w₀ x + 2 / K.edgeWeightedDegree w₀ y) =
              2 * ε / K.edgeWeightedDegree w₀ x + 2 * ε / K.edgeWeightedDegree w₀ y := by ring
          refine (coreHat G).le_weightedLinLuYau_of_forall_potential
            hwEps_pos hxyHat fun fHat hfHat_lip hfHat_diff ↦ ?_
          have hf_lip : ∀ u v, K.Adj u v → |fHat (Sum.inl u) - fHat (Sum.inl v)| ≤ 1 :=
            fun u v huv ↦ hfHat_lip (Sum.inl u) (Sum.inl v) huv
          have hK_le := K.weightedLinLuYau_le_of_potential hw₀.pos hxy hf_lip hfHat_diff
          obtain ⟨_, hx2⟩ := abs_sub_le_iff.1
            (coreHatEps_laplacian_sub_bound hw₀.pos hε_pos fHat hfHat_lip (hd_pos x))
          obtain ⟨hy1, _⟩ := abs_sub_le_iff.1
            (coreHatEps_laplacian_sub_bound hw₀.pos hε_pos fHat hfHat_lip (hd_pos y))
          linarith
        · have hno : ¬ ∃ z ∈ eK.1, ∃ u ∉ G.twoCore.verts, G.Adj z.1 u :=
            fun h ↦ heK (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          push Not at hno
          have hcx := (coreAttachCount_eq_zero_iff G x).2
            (fun u hxu ↦ by_contra fun hu ↦ hno x (Sym2.mem_mk_left _ _) u hu hxu)
          have hcy := (coreAttachCount_eq_zero_iff G y).2
            (fun u hyu ↦ by_contra fun hu ↦ hno y (Sym2.mem_mk_right _ _) u hu hyu)
          refine (coreHat G).le_weightedLinLuYau_of_forall_potential
            hwEps_pos hxyHat fun fHat hfHat_lip hfHat_diff ↦ ?_
          have hf_lip : ∀ u v, K.Adj u v → |fHat (Sum.inl u) - fHat (Sum.inl v)| ≤ 1 :=
            fun u v huv ↦ hfHat_lip (Sum.inl u) (Sum.inl v) huv
          have hK_le := K.weightedLinLuYau_le_of_potential hw₀.pos hxy hf_lip hfHat_diff
          have hK_nn := hw₀.curv_nonneg eK
          rw [K.edgeWeightedLinLuYau_mk w₀ hxy] at hK_nn
          rw [coreHatEps_laplacian_zero_attach ε fHat hcx,
            coreHatEps_laplacian_zero_attach ε fHat hcy]
          linarith
      · have hxq : (coreHat G).Adj (Sum.inl x) (Sum.inr q) := he
        rw [(coreHat G).edgeWeightedLinLuYau_mk _ hxq, (coreHat G).weightedLinLuYau_comm]
        exact ((coreHat G).weightedLinLuYau_pos_of_degree_eq_one hwEps_pos
          (degree_coreHat_inr q) hxq.symm).le
      · have hpy : (coreHat G).Adj (Sum.inr p) (Sum.inl y) := he
        rw [(coreHat G).edgeWeightedLinLuYau_mk _ hpy]
        exact ((coreHat G).weightedLinLuYau_pos_of_degree_eq_one hwEps_pos
          (degree_coreHat_inr p) hpy).le
      · exact False.elim he
  rw [llyDistortion_lt_top_iff_coreHat hG hne]
  exact (exists_isAdmissibleWeight_iff_llyDistortion_lt_top (coreHat G)).2 ⟨wEps, hwEps_adm⟩

end CoreExtension

/-! ### 4. Unicyclic Classification (Corollary 3.6) -/

section UnicyclicClassification

variable {V : Type*}

private def liftWalkToSubgraph {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {a b : V} (w : G.Walk a b), (∀ e ∈ w.edges, e ∈ H.edgeSet) → H.Walk a b
  | _, _, .nil, _ => .nil
  | a, _, @Walk.cons _ _ _ v _ hab r, hw =>
    .cons (hw s(a, v) (by simp)) (liftWalkToSubgraph hle r fun e he ↦ hw e (by simp [he]))

private lemma map_liftWalkToSubgraph {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {a b : V} (w : G.Walk a b) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet),
      (liftWalkToSubgraph hle w hw).map (Hom.ofLE hle) = w
  | _, _, .nil, _ => rfl
  | a, _, @Walk.cons _ _ _ v _ hab r, hw => by
    change Walk.cons hab ((liftWalkToSubgraph hle r _).map (Hom.ofLE hle)) = Walk.cons hab r
    rw [map_liftWalkToSubgraph hle r]

private lemma isCycle_liftWalkToSubgraph {H G : SimpleGraph V} (hle : H ≤ G)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hmem : ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    (liftWalkToSubgraph hle c hmem).IsCycle := by
  let c' := liftWalkToSubgraph hle c hmem
  have hmap : c'.map (Hom.ofLE hle) = c := map_liftWalkToSubgraph hle c hmem
  rw [Walk.isCycle_def] at hc ⊢
  refine ⟨?_, ?_, ?_⟩
  · have htr := hc.1; rw [Walk.isTrail_def] at htr ⊢
    rwa [← hmap, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id] at htr
  · exact fun h0 ↦ hc.2.1 (by rw [← hmap, show c' = Walk.nil from h0, Walk.map_nil])
  · have hnod := hc.2.2; rwa [← hmap, Walk.support_map, Hom.coe_ofLE, List.map_id] at hnod

private lemma twoCore_natCard_eq_of_iso {G : SimpleGraph V} {n : ℕ}
    (e : G.twoCore.coe ≃g cycleGraph n) : Nat.card G.twoCore.verts = n := by
  simpa only [Nat.card_fin] using Nat.card_congr e.toEquiv

/-- **Corollary 3.6**: for a finite connected unicyclic
graph `G` whose `2`-core is isomorphic to `C_n`, `DN_LLY(G) < ∞` if and only if either
`3 ≤ n ≤ 5` or (`6 ≤ n` and `G ≃g C_n`). -/
theorem unicyclic_llyDistortion_lt_top_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {n : ℕ} (hiso : Nonempty (G.twoCore.coe ≃g cycleGraph n)) :
    llyDistortion G < ⊤ ↔ (3 ≤ n ∧ n ≤ 5) ∨ (6 ≤ n ∧ Nonempty (G ≃g cycleGraph n)) := by
  obtain ⟨e₀⟩ := hiso
  have hn3 : 3 ≤ n := by
    obtain ⟨m, hm3, ⟨em⟩⟩ := hG.exists_twoCore_iso_cycleGraph
    have h1 := twoCore_natCard_eq_of_iso e₀
    have h2 := twoCore_natCard_eq_of_iso em
    omega
  constructor
  · intro hfin
    by_cases hn5 : n ≤ 5
    · exact Or.inl ⟨hn3, hn5⟩
    · have hn6 : 6 ≤ n := by omega
      refine Or.inr ⟨hn6, ?_⟩
      rcases forest_or_cycle_of_llyDistortion_lt_top hG.1 hfin with ⟨m, hm6, ⟨ψ⟩⟩ | hacyc
      · have hmadd : (m - 3) + 3 = m := by omega
        have hverts : (cycleGraph m).twoCore.verts = Set.univ := by
          rw [← hmadd, twoCore_verts_cycleGraph_add_three]
        have himg := ψ.symm.image_twoCore_verts
        rw [hverts, Set.image_univ, Set.range_eq_univ.mpr ψ.symm.surjective] at himg
        exact (hG.twoCore_verts_eq_univ_iff_of_iso_cycleGraph ⟨e₀⟩).1 himg.symm
      · exfalso
        obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.1 hG.not_isAcyclic
        have htl : ∀ e ∈ c.edges, e ∈ (treeLikeSkeleton G).edgeSet := by
          intro e he
          obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
          have hab : G.Adj a b := c.edges_subset_edgeSet he
          rw [mem_edgeSet, treeLikeSkeleton_adj, G.isTreeLikeEdge_iff]
          refine ⟨hab, fun v q hq _ ↦ ?_⟩
          have hsub : G.twoCore = q.toSubgraph := hG.twoCore_eq_toSubgraph_of_isCycle hq
          have hcard_q : Nat.card q.toSubgraph.verts = q.length := by
            simpa only [Nat.card_fin] using Nat.card_congr hq.toSubgraphCoeIsoCycleGraph.toEquiv
          have hcard_G : Nat.card G.twoCore.verts = n := twoCore_natCard_eq_of_iso e₀
          rw [← congrArg Subgraph.verts hsub, hcard_G] at hcard_q
          omega
        exact hacyc (liftWalkToSubgraph (treeLikeSkeleton_le G) c htl)
          (isCycle_liftWalkToSubgraph (treeLikeSkeleton_le G) hc htl)
  · rintro (⟨h3, h5⟩ | ⟨hn6, ⟨ψ⟩⟩)
    · let K := G.induce G.twoCore.verts
      let φ : K ≃g cycleGraph n := (G.twoCoreCoeIsoInduce).symm.trans e₀
      have hcurv : ∀ e : K.edgeSet, 0 < K.edgeWeightedLinLuYau (fun _ ↦ 1) e := fun e ↦ by
        have heq := φ.edgeWeightedLinLuYau_eq (fun _ ↦ 1) e
        change K.edgeWeightedLinLuYau (fun _ ↦ 1) e =
          (cycleGraph n).edgeWeightedLinLuYau (fun _ ↦ 1) (φ.mapEdgeSet e) at heq
        rw [heq]
        rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl
        · rw [edgeWeightedLinLuYau_cycleGraph_three]; norm_num
        · rw [edgeWeightedLinLuYau_cycleGraph_four]; norm_num
        · rw [edgeWeightedLinLuYau_cycleGraph_five]; norm_num
      have hadm : IsAdmissibleWeight K (fun _ ↦ 1) :=
        (isAdmissibleWeight_iff K _).2 ⟨K.isPosEdgeSetWeight_const zero_lt_one,
          fun e ↦ (hcurv e).le⟩
      exact llyDistortion_lt_top_of_core_pos_on_boundary hG.1 hG.twoCore_verts_nonempty hadm
        fun e _ ↦ hcurv e
    · rw [llyDistortion_eq_of_iso ψ, llyDistortion_eq_one_iff_of_finite.2 fun e ↦ by
        rw [edgeWeightedLinLuYau_cycleGraph_of_six_le hn6 e]]
      exact EReal.coe_lt_top 1

/-- Existential form of Corollary 3.6 without an explicit cycle-length parameter `n`. -/
theorem unicyclic_llyDistortion_lt_top_iff_exists [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    llyDistortion G < ⊤ ↔
      ∃ n ≥ 3, Nonempty (G.twoCore.coe ≃g cycleGraph n) ∧
        ((3 ≤ n ∧ n ≤ 5) ∨ (6 ≤ n ∧ Nonempty (G ≃g cycleGraph n))) := by
  obtain ⟨n, hn3, hiso⟩ := hG.exists_twoCore_iso_cycleGraph
  rw [unicyclic_llyDistortion_lt_top_iff hG hiso]
  refine ⟨fun h ↦ ⟨n, hn3, hiso, h⟩, ?_⟩
  rintro ⟨m, _, hiso_m, hm⟩
  obtain ⟨e⟩ := hiso; obtain ⟨em⟩ := hiso_m
  have h1 := twoCore_natCard_eq_of_iso e
  have h2 := twoCore_natCard_eq_of_iso em
  have hmn : m = n := by omega
  exact hmn ▸ hm

/-- **Corollary 3.6 (`\label{cor:unicyclic-classification}`, distortion value in case (ii))**:
if a finite connected unicyclic graph `G` is isomorphic to `cycleGraph n` with `n ≥ 6`, then
`DN_LLY(G) = 1`. -/
theorem unicyclic_llyDistortion_eq_one_of_six_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (_hG : G.IsUnicyclic) {n : ℕ} (hn : 6 ≤ n)
    (hiso : Nonempty (G ≃g cycleGraph n)) :
    llyDistortion G = 1 := by
  obtain ⟨ψ⟩ := hiso
  rw [llyDistortion_eq_of_iso ψ]
  exact llyDistortion_eq_one_iff_of_finite.2 fun e ↦ by
    rw [edgeWeightedLinLuYau_cycleGraph_of_six_le hn e]

end UnicyclicClassification

end Papers.arxiv_2609_12125
