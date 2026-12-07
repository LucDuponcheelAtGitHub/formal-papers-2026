module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ton That Quoc Tan, "Independence
   Polynomials of graphs and degree of $h$-polynomials of edge ideals", arXiv:2602.12169v2,
   https://arxiv.org/abs/2602.12169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12169.MultipartiteTrees
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Section 4.2 (Part 2): Bipartite Edge Deletion from `K_{m, n}` (`arXiv:2602.12169v2`)

Formalizes the second half of Section 4.2 on iterative edge deletion from complete bipartite
graphs and the resulting degree criteria for `h`-polynomials.

## Source correspondence

`h-polynomialV5.tex:1052-1260`:
- Iterative edge deletion setup (`L1060-1065`): `graphAfterDeletes`, `graphAfterDeletes_perm`,
  `edgeDelResidual`.
- Equation `\eqref{plus1}` (`L1084-1087`): `independencePolynomial_graphAfterDeletes`,
  `independencePolynomial_graphAfterDeletes_eval_neg_one`.
- `Theorem \ref{degreeatleast2}` (`L1068-1091`): `natDegree_hPoly_graphAfterDeletes_eq_indepNum_iff`
  (generalizes the paper statement by omitting the unused minimum-degree `≥ 2` assumption).
- `Corollary \ref{degree21}` (`L1093-1132`): `IsBipartiteMatching`, `evenCycleEdges`,
  `sum_independencePolynomial_edgeDelResidual_evenCycle`,
  `natDegree_hPoly_graphAfterDeletes_matching`, `natDegree_hPoly_graphAfterDeletes_evenCycle`,
  `corollary_degree21` (omits the unused minimum-degree `≥ 2` assumption).
- Concrete `K_{4, 5}` TikZ examples (`L1133-1239`): `matchingExTikz`, `matchingExText`,
  `matchingEx_properties`, `cycleSixEx`, `cycleSixEx_properties`.
- Final `Corollary` (`L1243-1260`): `natDegree_hPoly_bipartite_of_elim_decomp_complete_or_deleted`
  (generalizes the paper statement by omitting the unused connectivity and bipartiteness
  assumptions).
-/

public section

namespace Papers.arxiv_2602_12169

open SimpleGraph

/-! ### Iterative Edge Deletion Setup -/

section EdgeDeletionSetup

/-- The bipartite graph obtained from `completeBipartiteGraph U V` by iteratively deleting the
edges `s(Sum.inl e.1, Sum.inr e.2)` for `e ∈ edges`. -/
def graphAfterDeletes (U V : Type*) (edges : List (U × V)) : SimpleGraph (U ⊕ V) :=
  edges.foldl (fun G e ↦ deleteEdge G (Sum.inl e.1) (Sum.inr e.2)) (completeBipartiteGraph U V)

/-- Definitional expansion of `graphAfterDeletes`. -/
lemma graphAfterDeletes_def (U V : Type*) (edges : List (U × V)) :
    graphAfterDeletes U V edges =
      edges.foldl (fun G e ↦ deleteEdge G (Sum.inl e.1) (Sum.inr e.2))
        (completeBipartiteGraph U V) := by rfl

/-- Deleting no edges from `K_{U, V}` leaves `K_{U, V}` unchanged. -/
@[simp]
lemma graphAfterDeletes_nil (U V : Type*) :
    graphAfterDeletes U V [] = completeBipartiteGraph U V := by
  rw [graphAfterDeletes_def]; rfl

/-- Appending one edge `e` deletes `s(Sum.inl e.1, Sum.inr e.2)` from `graphAfterDeletes`. -/
lemma graphAfterDeletes_append_singleton (U V : Type*) (es : List (U × V)) (e : U × V) :
    graphAfterDeletes U V (es ++ [e]) =
      deleteEdge (graphAfterDeletes U V es) (Sum.inl e.1) (Sum.inr e.2) := by
  simp [graphAfterDeletes_def, List.foldl_append]

/-- Full adjacency characterization of `graphAfterDeletes U V edges`. -/
lemma graphAfterDeletes_adj {U V : Type*} (edges : List (U × V)) (x y : U ⊕ V) :
    (graphAfterDeletes U V edges).Adj x y ↔
      (completeBipartiteGraph U V).Adj x y ∧
        ∀ e ∈ edges, s(x, y) ≠ s(Sum.inl e.1, Sum.inr e.2) := by
  induction edges using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [graphAfterDeletes_append_singleton, deleteEdge_adj, ih]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨⟨hcb, hprev⟩, hne⟩
      refine ⟨hcb, fun a ha ↦ ?_⟩
      rcases ha with ha | rfl
      · exact hprev a ha
      · exact hne
    · rintro ⟨hcb, hall⟩
      exact ⟨⟨hcb, fun a ha ↦ hall a (Or.inl ha)⟩, hall e (Or.inr rfl)⟩

/-- Left-to-right adjacency in `graphAfterDeletes U V edges`: `Sum.inl u ~ Sum.inr v` iff
`(u, v) ∉ edges`. -/
@[simp]
lemma graphAfterDeletes_adj_inl_inr {U V : Type*} (edges : List (U × V)) (u : U) (v : V) :
    (graphAfterDeletes U V edges).Adj (Sum.inl u) (Sum.inr v) ↔ (u, v) ∉ edges := by
  rw [graphAfterDeletes_adj]
  simp only [completeBipartiteGraph, Sum.isLeft_inl, Sum.isRight_inr, Sum.isRight_inl,
    Sum.isLeft_inr, and_self, or_false, true_and, ne_eq, Sym2.eq_iff, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq]
  constructor
  · intro h hmem
    exact h (u, v) hmem ⟨rfl, rfl⟩
  · rintro h ⟨a, b⟩ hmem ⟨rfl, rfl⟩
    exact h hmem

/-- Right-to-left adjacency in `graphAfterDeletes U V edges`: `Sum.inr v ~ Sum.inl u` iff
`(u, v) ∉ edges`. -/
@[simp]
lemma graphAfterDeletes_adj_inr_inl {U V : Type*} (edges : List (U × V)) (v : V) (u : U) :
    (graphAfterDeletes U V edges).Adj (Sum.inr v) (Sum.inl u) ↔ (u, v) ∉ edges := by
  rw [adj_comm, graphAfterDeletes_adj_inl_inr]

/-- No edge of `graphAfterDeletes U V edges` lies within the left part `U`. -/
@[simp]
lemma graphAfterDeletes_adj_inl_inl {U V : Type*} (edges : List (U × V)) (u₁ u₂ : U) :
    ¬ (graphAfterDeletes U V edges).Adj (Sum.inl u₁) (Sum.inl u₂) := by
  rw [graphAfterDeletes_adj]; simp [completeBipartiteGraph]

/-- No edge of `graphAfterDeletes U V edges` lies within the right part `V`. -/
@[simp]
lemma graphAfterDeletes_adj_inr_inr {U V : Type*} (edges : List (U × V)) (v₁ v₂ : V) :
    ¬ (graphAfterDeletes U V edges).Adj (Sum.inr v₁) (Sum.inr v₂) := by
  rw [graphAfterDeletes_adj]; simp [completeBipartiteGraph]

/-- `graphAfterDeletes` does not depend on the order in which edges are deleted. -/
lemma graphAfterDeletes_perm {U V : Type*} {l₁ l₂ : List (U × V)} (h : l₁.Perm l₂) :
    graphAfterDeletes U V l₁ = graphAfterDeletes U V l₂ := by
  ext x y
  simp only [graphAfterDeletes_adj]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h1 e he ↦ h1 e (h.mem_iff.mpr he), fun h2 e he ↦ h2 e (h.mem_iff.mp he)⟩

/-- `graphAfterDeletes U V edges` is bipartite with bipartition `(range Sum.inl, range Sum.inr)`. -/
lemma isBipartiteWith_graphAfterDeletes (U V : Type*) (edges : List (U × V)) :
    (graphAfterDeletes U V edges).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := (SimpleGraph.IsBipartiteWith.completeBipartiteGraph U V).disjoint
  mem_of_adj _ _ hadj :=
    (SimpleGraph.IsBipartiteWith.completeBipartiteGraph U V).mem_of_adj
      ((graphAfterDeletes_adj edges _ _).mp hadj).1

/-- `graphAfterDeletes U V edges` is bipartite. -/
lemma isBipartite_graphAfterDeletes (U V : Type*) (edges : List (U × V)) :
    (graphAfterDeletes U V edges).IsBipartite :=
  (isBipartiteWith_graphAfterDeletes U V edges).isBipartite

/-- The residual graph `G_{i - 1} - (N_{G_{i - 1}}(u_i) ∪ N_{G_{i - 1}}(v_i))` at deletion step
`i`. -/
abbrev edgeDelResidual (U V : Type*) (edges : List (U × V)) (i : Fin edges.length) :
    SimpleGraph {x : U ⊕ V //
      x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
          (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)} :=
  deleteVertices (graphAfterDeletes U V (edges.take i.1))
    ((graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
      (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2))

/-- A left vertex `Sum.inl x` survives in `edgeDelResidual U V edges i` iff `(x, v_i)` was
already deleted in `edges.take i`. -/
lemma mem_edgeDelResidual_inl_iff {U V : Type*} (edges : List (U × V)) (i : Fin edges.length)
    (x : U) :
    Sum.inl x ∉
        (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
        (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2) ↔
      (x, (edges[i]).2) ∈ edges.take i.1 := by
  simp only [Set.mem_union, mem_neighborSet, not_or, graphAfterDeletes_adj_inl_inl,
    not_false_eq_true, true_and, graphAfterDeletes_adj_inr_inl, not_not]

/-- A right vertex `Sum.inr y` survives in `edgeDelResidual U V edges i` iff `(u_i, y)` was
already deleted in `edges.take i`. -/
lemma mem_edgeDelResidual_inr_iff {U V : Type*} (edges : List (U × V)) (i : Fin edges.length)
    (y : V) :
    Sum.inr y ∉
        (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
        (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2) ↔
      ((edges[i]).1, y) ∈ edges.take i.1 := by
  simp only [Set.mem_union, mem_neighborSet, not_or, graphAfterDeletes_adj_inl_inr,
    graphAfterDeletes_adj_inr_inr, not_false_eq_true, and_true, not_not]

private def edgeDelResidualCongr {U V : Type*} {l₁ l₂ : List (U × V)} {e₁ e₂ : U × V}
    (hl : l₁ = l₂) (he : e₁ = e₂) :
    deleteVertices (graphAfterDeletes U V l₁)
        ((graphAfterDeletes U V l₁).neighborSet (Sum.inl e₁.1) ∪
          (graphAfterDeletes U V l₁).neighborSet (Sum.inr e₁.2)) ≃g
      deleteVertices (graphAfterDeletes U V l₂)
        ((graphAfterDeletes U V l₂).neighborSet (Sum.inl e₂.1) ∪
          (graphAfterDeletes U V l₂).neighborSet (Sum.inr e₂.2)) := by
  subst hl; subst he; exact SimpleGraph.Iso.refl

/-- For a duplicate-free list `edges` of edges removed from `K_{U, V}`,
`I(G, t) = I(K_{U, V}, t) + t^2 * ∑ i, I(G_{i-1} - (N(u_i) ∪ N(v_i)), t)`. -/
theorem independencePolynomial_graphAfterDeletes {U V : Type*} [Fintype U] [Fintype V]
    (edges : List (U × V)) (hnodup : edges.Nodup) :
    let : ∀ i : Fin edges.length, Fintype {x : U ⊕ V //
        x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
          (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)} :=
      fun _ ↦ Fintype.ofFinite _
    (graphAfterDeletes U V edges).independencePolynomial =
      (completeBipartiteGraph U V).independencePolynomial +
        Polynomial.X ^ 2 *
          ∑ i : Fin edges.length, (edgeDelResidual U V edges i).independencePolynomial := by
  classical
  induction edges using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    dsimp only at ih ⊢
    have hnd_es : es.Nodup := (List.nodup_append.mp hnodup).1
    have he_not : e ∉ es := fun hmem ↦ (List.nodup_append.mp hnodup).2.2 e hmem e
      (List.mem_singleton_self e) rfl
    have hadj : (graphAfterDeletes U V es).Adj (Sum.inl e.1) (Sum.inr e.2) :=
      (graphAfterDeletes_adj_inl_inr es e.1 e.2).mpr he_not
    have hstep := independencePolynomial_edge_deletion (graphAfterDeletes U V es) hadj
    have hrec : (graphAfterDeletes U V (es ++ [e])).independencePolynomial =
        (graphAfterDeletes U V es).independencePolynomial +
          Polynomial.X ^ 2 *
            (deleteVertices (graphAfterDeletes U V es)
              ((graphAfterDeletes U V es).neighborSet (Sum.inl e.1) ∪
                (graphAfterDeletes U V es).neighborSet (Sum.inr e.2))).independencePolynomial := by
      rw [graphAfterDeletes_append_singleton]
      exact (eq_sub_iff_add_eq.mp hstep).symm
    have hlen : (es ++ [e]).length = es.length + 1 := by simp
    let eFin : Fin (es.length + 1) ≃ Fin (es ++ [e]).length := finCongr hlen.symm
    have hsum_split :
        (∑ i : Fin (es ++ [e]).length,
            @SimpleGraph.independencePolynomial _ (Fintype.ofFinite _)
              (edgeDelResidual U V (es ++ [e]) i)) =
          (∑ i : Fin es.length,
              @SimpleGraph.independencePolynomial _ (Fintype.ofFinite _)
                (edgeDelResidual U V es i)) +
            (deleteVertices (graphAfterDeletes U V es)
              ((graphAfterDeletes U V es).neighborSet (Sum.inl e.1) ∪
                (graphAfterDeletes U V es).neighborSet (Sum.inr e.2))).independencePolynomial := by
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have htake : (es ++ [e]).take (eFin i.castSucc).1 = es.take i.1 := by
          change (es ++ [e]).take i.1 = es.take i.1
          exact List.take_append_of_le_length (Nat.le_of_lt i.2)
        have hget : (es ++ [e])[eFin i.castSucc] = es[i] := by
          change (es ++ [e])[i.1]'(Nat.lt_trans i.2 (by simp)) = es[i.1]
          exact List.getElem_append_left i.2
        convert (edgeDelResidualCongr htake hget).independencePolynomial_eq
      · have htake : (es ++ [e]).take (eFin (Fin.last es.length)).1 = es := by
          change (es ++ [e]).take es.length = es
          simp
        have hget : (es ++ [e])[eFin (Fin.last es.length)] = e := by
          change (es ++ [e])[es.length]'(by simp) = e
          simp
        convert (edgeDelResidualCongr htake hget).independencePolynomial_eq
    rw [hrec, ih hnd_es, hsum_split]
    ring

/-- Evaluating `I(graphAfterDeletes U V edges, -1)` yields `(∑_i I(res_i, -1)) - 1`. -/
theorem independencePolynomial_graphAfterDeletes_eval_neg_one {U V : Type*} [Fintype U]
    [Fintype V] [Nonempty U] [Nonempty V] (edges : List (U × V)) (hnodup : edges.Nodup) :
    let : ∀ i : Fin edges.length, Fintype {x : U ⊕ V //
        x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
          (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)} :=
      fun _ ↦ Fintype.ofFinite _
    (graphAfterDeletes U V edges).independencePolynomial.eval (-1) =
      (∑ i : Fin edges.length, (edgeDelResidual U V edges i).independencePolynomial.eval (-1)) -
        1 := by
  have hpoly := independencePolynomial_graphAfterDeletes edges hnodup
  dsimp only at hpoly ⊢
  rw [hpoly, Polynomial.eval_add, independencePolynomial_completeBipartiteGraph_eval_neg_one,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom,
    map_sum, Polynomial.coe_evalRingHom]
  ring

/-- For a bipartite graph obtained by deleting a duplicate-free list `edges` from `K_{U, V}`
with nonempty finite parts, `deg h_{R/I(G)}(t) = α(G)` iff
`∑ i, I(G_{i-1} - (N(u_i) ∪ N(v_i)), -1) ≠ 1`. -/
theorem natDegree_hPoly_graphAfterDeletes_eq_indepNum_iff {U V : Type*} [Finite U] [Finite V]
    [Nonempty U] [Nonempty V] (edges : List (U × V)) (hnodup : edges.Nodup) :
    let : ∀ i : Fin edges.length, Fintype {x : U ⊕ V //
        x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
          (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)} :=
      fun _ ↦ Fintype.ofFinite _
    (hPoly (graphAfterDeletes U V edges)).natDegree = (graphAfterDeletes U V edges).indepNum ↔
      (∑ i : Fin edges.length,
        (edgeDelResidual U V edges i).independencePolynomial.eval (-1)) ≠ 1 := by
  let : Fintype U := Fintype.ofFinite U
  let : Fintype V := Fintype.ofFinite V
  dsimp only
  rw [natDegree_hPoly_eq_indepNum_iff,
    independencePolynomial_graphAfterDeletes_eval_neg_one edges hnodup, sub_ne_zero]

end EdgeDeletionSetup

/-! ### Matchings and Even Cycles Deleted from `K_{U, V}` -/

section MatchingAndEvenCycle

/-- A list of bipartite edges `edges : List (U × V)` forms a **matching** if no two edges share
a left or right endpoint. -/
def IsBipartiteMatching {U V : Type*} (edges : List (U × V)) : Prop :=
  edges.Pairwise fun a b ↦ a.1 ≠ b.1 ∧ a.2 ≠ b.2

/-- Definitional expansion of `IsBipartiteMatching`. -/
lemma isBipartiteMatching_def {U V : Type*} (edges : List (U × V)) :
    IsBipartiteMatching edges = edges.Pairwise (fun a b ↦ a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by rfl

/-- Every bipartite matching is duplicate-free. -/
lemma IsBipartiteMatching.nodup {U V : Type*} {edges : List (U × V)}
    (hm : IsBipartiteMatching edges) : edges.Nodup := by
  rw [isBipartiteMatching_def] at hm
  exact hm.imp fun h heq ↦ h.1 (congrArg Prod.fst heq)

/-- In a matching `edges`, deleting `N(u_i) ∪ N(v_i)` from `G_{i-1}` leaves the empty graph, so
its independence polynomial equals `1`. -/
theorem independencePolynomial_edgeDelResidual_matching {U V : Type*}
    {edges : List (U × V)} (hm : IsBipartiteMatching edges) (i : Fin edges.length)
    [Fintype {x : U ⊕ V //
      x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
        (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)}] :
    (edgeDelResidual U V edges i).independencePolynomial = 1 := by
  rw [isBipartiteMatching_def] at hm
  have hemp : IsEmpty {x : U ⊕ V //
      x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
        (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    rcases x with u | v
    · rw [mem_edgeDelResidual_inl_iff] at hx
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
      have hj_lt : j < i.1 := by simp only [List.length_take] at hj; omega
      have hget' : edges[j]'(by omega) = (u, (edges[i]).2) := by
        rwa [List.getElem_take] at hget
      have hpair := List.pairwise_iff_getElem.mp hm j i.1 (by omega) i.2 hj_lt
      exact hpair.2 (by simpa using congrArg Prod.snd hget')
    · rw [mem_edgeDelResidual_inr_iff] at hx
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
      have hj_lt : j < i.1 := by simp only [List.length_take] at hj; omega
      have hget' : edges[j]'(by omega) = ((edges[i]).1, v) := by
        rwa [List.getElem_take] at hget
      have hpair := List.pairwise_iff_getElem.mp hm j i.1 (by omega) i.2 hj_lt
      exact hpair.1 (by simpa using congrArg Prod.fst hget')
  exact independencePolynomial_of_isEmpty _

/-- Deleting a matching of size `k ≠ 1` from `K_{U, V}` preserves `I(G, -1) ≠ 0`. -/
theorem eval_neg_one_graphAfterDeletes_matching_ne_zero {U V : Type*} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] {edges : List (U × V)} (hm : IsBipartiteMatching edges)
    (hlen : edges.length ≠ 1) :
    (graphAfterDeletes U V edges).independencePolynomial.eval (-1) ≠ 0 := by
  have hev := independencePolynomial_graphAfterDeletes_eval_neg_one edges hm.nodup
  dsimp only at hev
  rw [hev, sub_ne_zero]
  have hsum :
      (∑ i : Fin edges.length,
        Polynomial.eval (-1)
          (@SimpleGraph.independencePolynomial _ (Fintype.ofFinite _)
            (edgeDelResidual U V edges i))) = (edges.length : ℤ) := by
    have hterm : ∀ i : Fin edges.length,
        Polynomial.eval (-1)
          (@SimpleGraph.independencePolynomial _ (Fintype.ofFinite _)
            (edgeDelResidual U V edges i)) = 1 := fun i ↦ by
      rw [@independencePolynomial_edgeDelResidual_matching _ _ _ hm i (Fintype.ofFinite _),
        Polynomial.eval_one]
    simp [hterm]
  rw [hsum]
  exact_mod_cast hlen

/-- If `edges` is a matching of `K_{U, V}` of size `k ≠ 1`, then `deg h_{R/I(G)} = α(G)`. -/
theorem natDegree_hPoly_graphAfterDeletes_matching {U V : Type*} [Finite U] [Finite V]
    [Nonempty U] [Nonempty V] {edges : List (U × V)} (hm : IsBipartiteMatching edges)
    (hlen : edges.length ≠ 1) :
    (hPoly (graphAfterDeletes U V edges)).natDegree = (graphAfterDeletes U V edges).indepNum := by
  let : Fintype U := Fintype.ofFinite U
  let : Fintype V := Fintype.ofFinite V
  exact (natDegree_hPoly_eq_indepNum_iff _).mpr
    (eval_neg_one_graphAfterDeletes_matching_ne_zero hm hlen)

/-- The `2 * r` edges of a bipartite even cycle ordered as
`(u 0, v 0), (u 0, v 1), (u 1, v 1), (u 1, v 2), ..., (u (r-1), v (r-1)), (u (r-1), v 0)`. -/
def evenCycleEdges {U V : Type*} {r : ℕ} (u : Fin r → U) (v : Fin r → V) : List (U × V) :=
  List.ofFn fun i : Fin (2 * r) ↦
    if i.1 % 2 = 0 then
      (u ⟨i.1 / 2, by omega⟩, v ⟨i.1 / 2, by omega⟩)
    else
      (u ⟨i.1 / 2, by omega⟩, v ⟨(i.1 / 2 + 1) % r, Nat.mod_lt _ (by have := i.2; omega)⟩)

/-- Definitional expansion of `evenCycleEdges`. -/
lemma evenCycleEdges_def {U V : Type*} {r : ℕ} (u : Fin r → U) (v : Fin r → V) :
    evenCycleEdges u v = List.ofFn (fun i : Fin (2 * r) ↦
      if i.1 % 2 = 0 then
        (u ⟨i.1 / 2, by omega⟩, v ⟨i.1 / 2, by omega⟩)
      else
        (u ⟨i.1 / 2, by omega⟩,
          v ⟨(i.1 / 2 + 1) % r, Nat.mod_lt _ (by have := i.2; omega)⟩)) := by rfl

/-- The list `evenCycleEdges u v` has length `2 * r`. -/
@[simp]
lemma evenCycleEdges_length {U V : Type*} {r : ℕ} (u : Fin r → U) (v : Fin r → V) :
    (evenCycleEdges u v).length = 2 * r := by
  rw [evenCycleEdges_def, List.length_ofFn]

private lemma evenCycleEdges_getElem {U V : Type*} {r : ℕ} (u : Fin r → U) (v : Fin r → V)
    (j : ℕ) (hj : j < (evenCycleEdges u v).length) :
    (evenCycleEdges u v)[j] =
      if j % 2 = 0 then
        (u ⟨j / 2, by rw [evenCycleEdges_length] at hj; omega⟩,
          v ⟨j / 2, by rw [evenCycleEdges_length] at hj; omega⟩)
      else
        (u ⟨j / 2, by rw [evenCycleEdges_length] at hj; omega⟩,
          v ⟨(j / 2 + 1) % r, Nat.mod_lt _ (by rw [evenCycleEdges_length] at hj; omega)⟩) := by
  simp [evenCycleEdges_def]

/-- When `r ≥ 2` and `u, v` are injective, `evenCycleEdges u v` has no duplicate edges. -/
lemma evenCycleEdges_nodup {U V : Type*} {r : ℕ} (hr : 2 ≤ r) {u : Fin r → U} {v : Fin r → V}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (evenCycleEdges u v).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  have ha' : a < 2 * r := by rwa [evenCycleEdges_length] at ha
  have hb' : b < 2 * r := by rwa [evenCycleEdges_length] at hb
  simp only [evenCycleEdges_getElem] at heq
  have hfst : a / 2 = b / 2 := by
    split_ifs at heq <;>
      exact congrArg Fin.val (hu (congrArg Prod.fst heq))
  have hsnd : a % 2 = b % 2 := by
    by_cases ha2 : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0
    · omega
    · simp only [ha2, hb2, ↓reduceIte] at heq
      have hveq := congrArg Fin.val (hv (congrArg Prod.snd heq))
      dsimp only at hveq
      have hmod : (b / 2 + 1) % r = if b / 2 + 1 < r then b / 2 + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : b / 2 + 1 = r := by omega
          rw [this, Nat.mod_self]
      rw [hmod] at hveq
      split_ifs at hveq <;> omega
    · simp only [ha2, hb2, ↓reduceIte] at heq
      have hveq := congrArg Fin.val (hv (congrArg Prod.snd heq))
      dsimp only at hveq
      have hmod : (a / 2 + 1) % r = if a / 2 + 1 < r then a / 2 + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : a / 2 + 1 = r := by omega
          rw [this, Nat.mod_self]
      rw [hmod] at hveq
      split_ifs at hveq <;> omega
    · omega
  exact Fin.ext (by dsimp only; omega)

private lemma evenCycle_residual_zero {U V : Type*} {r : ℕ}
    {u : Fin r → U} {v : Fin r → V} (i : Fin (evenCycleEdges u v).length) (hi : i.1 = 0)
    [Fintype {x : U ⊕ V //
      x ∉ (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
          (Sum.inl ((evenCycleEdges u v)[i]).1) ∪
        (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
          (Sum.inr ((evenCycleEdges u v)[i]).2)}] :
    (edgeDelResidual U V (evenCycleEdges u v) i).independencePolynomial = 1 := by
  have hemp : IsEmpty {x : U ⊕ V //
      x ∉ (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
          (Sum.inl ((evenCycleEdges u v)[i]).1) ∪
        (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
          (Sum.inr ((evenCycleEdges u v)[i]).2)} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    rcases x with a | b
    · rw [mem_edgeDelResidual_inl_iff, hi, List.take_zero] at hx
      exact List.not_mem_nil hx
    · rw [mem_edgeDelResidual_inr_iff, hi, List.take_zero] at hx
      exact List.not_mem_nil hx
  exact independencePolynomial_of_isEmpty _

private lemma evenCycle_residual_mid {U V : Type*} {r : ℕ} (hr : 3 ≤ r)
    {u : Fin r → U} {v : Fin r → V} (hu : Function.Injective u) (hv : Function.Injective v)
    (i : Fin (evenCycleEdges u v).length) (hi0 : 0 < i.1) (hilast : i.1 < 2 * r - 1)
    [Fintype {x : U ⊕ V //
      x ∉ (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
          (Sum.inl ((evenCycleEdges u v)[i]).1) ∪
        (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
          (Sum.inr ((evenCycleEdges u v)[i]).2)}] :
    (edgeDelResidual U V (evenCycleEdges u v) i).independencePolynomial = 1 + Polynomial.X := by
  let edges := evenCycleEdges u v
  by_cases heven : i.1 % 2 = 0
  · let t : ℕ := i.1 / 2
    have ht1 : 1 ≤ t := by omega
    have htr : t < r := by omega
    have hi_eq : edges[i] = (u ⟨t, htr⟩, v ⟨t, htr⟩) := by
      change (evenCycleEdges u v)[i.1] = _
      simp [evenCycleEdges_getElem, heven, t]
    let w₀ : U ⊕ V := Sum.inl (u ⟨t - 1, by omega⟩)
    have hw₀ : w₀ ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
        (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2) := by
      rw [mem_edgeDelResidual_inl_iff, hi_eq]
      refine List.mem_iff_getElem.mpr ⟨i.1 - 1, by simp; omega, ?_⟩
      rw [List.getElem_take]
      change (evenCycleEdges u v)[i.1 - 1]'(by simp; omega) = _
      rw [evenCycleEdges_getElem]
      have hodd : (i.1 - 1) % 2 ≠ 0 := by omega
      have hdiv : (i.1 - 1) / 2 = t - 1 := by omega
      have hmod : (t - 1 + 1) % r = t := by
        rw [Nat.sub_add_cancel ht1, Nat.mod_eq_of_lt htr]
      simp [hodd, hdiv, hmod]
    have huniq : ∀ x : {x : U ⊕ V //
        x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
          (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)},
        x = ⟨w₀, hw₀⟩ := by
      rintro ⟨x, hx⟩
      apply Subtype.ext
      dsimp only
      rcases x with a | b
      · rw [mem_edgeDelResidual_inl_iff, hi_eq] at hx
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
        have hj_lt : j < i.1 := by simp at hj; omega
        rw [List.getElem_take] at hget
        change (evenCycleEdges u v)[j]'(by simp; omega) = _ at hget
        rw [evenCycleEdges_getElem] at hget
        split_ifs at hget with hj2
        · have hveq := congrArg Fin.val (hv (congrArg Prod.snd hget))
          dsimp only at hveq; omega
        · have hveq := congrArg Fin.val (hv (congrArg Prod.snd hget))
          dsimp only at hveq
          have hlt_r : j / 2 + 1 < r := by omega
          rw [Nat.mod_eq_of_lt hlt_r] at hveq
          have hjdiv : j / 2 = t - 1 := by omega
          have ha := congrArg Prod.fst hget
          dsimp only at ha
          rw [← ha]; congr 2; exact Fin.ext hjdiv
      · exfalso
        rw [mem_edgeDelResidual_inr_iff, hi_eq] at hx
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
        have hj_lt : j < i.1 := by simp at hj; omega
        rw [List.getElem_take] at hget
        change (evenCycleEdges u v)[j]'(by simp; omega) = _ at hget
        rw [evenCycleEdges_getElem] at hget
        split_ifs at hget <;>
          (have hueq := congrArg Fin.val (hu (congrArg Prod.fst hget)); dsimp only at hueq; omega)
    let : Unique {x : U ⊕ V //
        x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
          (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)} :=
      ⟨⟨⟨w₀, hw₀⟩⟩, huniq⟩
    exact independencePolynomial_of_unique _
  · let t : ℕ := i.1 / 2
    have htr1 : t + 1 < r := by omega
    have hi_eq : edges[i] = (u ⟨t, by omega⟩, v ⟨t + 1, htr1⟩) := by
      change (evenCycleEdges u v)[i.1] = _
      rw [evenCycleEdges_getElem]
      simp [heven, t, Nat.mod_eq_of_lt htr1]
    let w₀ : U ⊕ V := Sum.inr (v ⟨t, by omega⟩)
    have hw₀ : w₀ ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
        (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2) := by
      rw [mem_edgeDelResidual_inr_iff, hi_eq]
      refine List.mem_iff_getElem.mpr ⟨i.1 - 1, by simp; omega, ?_⟩
      rw [List.getElem_take]
      change (evenCycleEdges u v)[i.1 - 1]'(by simp; omega) = _
      rw [evenCycleEdges_getElem]
      have hev' : (i.1 - 1) % 2 = 0 := by omega
      have hdiv : (i.1 - 1) / 2 = t := by omega
      simp [hev', hdiv]
    have huniq : ∀ x : {x : U ⊕ V //
        x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
          (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)},
        x = ⟨w₀, hw₀⟩ := by
      rintro ⟨x, hx⟩
      apply Subtype.ext
      dsimp only
      rcases x with a | b
      · exfalso
        rw [mem_edgeDelResidual_inl_iff, hi_eq] at hx
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
        have hj_lt : j < i.1 := by simp at hj; omega
        rw [List.getElem_take] at hget
        change (evenCycleEdges u v)[j]'(by simp; omega) = _ at hget
        rw [evenCycleEdges_getElem] at hget
        split_ifs at hget with hj2
        · have hveq := congrArg Fin.val (hv (congrArg Prod.snd hget))
          dsimp only at hveq; omega
        · have hveq := congrArg Fin.val (hv (congrArg Prod.snd hget))
          dsimp only at hveq
          have hlt_r : j / 2 + 1 < r := by omega
          rw [Nat.mod_eq_of_lt hlt_r] at hveq; omega
      · rw [mem_edgeDelResidual_inr_iff, hi_eq] at hx
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
        have hj_lt : j < i.1 := by simp at hj; omega
        rw [List.getElem_take] at hget
        change (evenCycleEdges u v)[j]'(by simp; omega) = _ at hget
        rw [evenCycleEdges_getElem] at hget
        split_ifs at hget with hj2
        · have hueq := congrArg Fin.val (hu (congrArg Prod.fst hget))
          dsimp only at hueq
          have hb := congrArg Prod.snd hget
          dsimp only at hb
          rw [← hb]; congr 2; exact Fin.ext hueq
        · have hueq := congrArg Fin.val (hu (congrArg Prod.fst hget))
          dsimp only at hueq; omega
    let : Unique {x : U ⊕ V //
        x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
          (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2)} :=
      ⟨⟨⟨w₀, hw₀⟩⟩, huniq⟩
    exact independencePolynomial_of_unique _

private lemma evenCycle_residual_last {U V : Type*} {r : ℕ} (hr : 3 ≤ r)
    {u : Fin r → U} {v : Fin r → V} (hu : Function.Injective u) (hv : Function.Injective v)
    (i : Fin (evenCycleEdges u v).length) (hilast : i.1 = 2 * r - 1)
    [Fintype {x : U ⊕ V //
      x ∉ (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
          (Sum.inl ((evenCycleEdges u v)[i]).1) ∪
        (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
          (Sum.inr ((evenCycleEdges u v)[i]).2)}] :
    (edgeDelResidual U V (evenCycleEdges u v) i).independencePolynomial = 1 + 2 * Polynomial.X := by
  let edges := evenCycleEdges u v
  have hi_eq : edges[i] = (u ⟨r - 1, by omega⟩, v ⟨0, by omega⟩) := by
    change (evenCycleEdges u v)[i.1] = _
    rw [evenCycleEdges_getElem]
    have hodd : i.1 % 2 ≠ 0 := by omega
    have hdiv : i.1 / 2 = r - 1 := by omega
    have hmod : (r - 1 + 1) % r = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp [hodd, hdiv, hmod]
  let wL : U ⊕ V := Sum.inl (u ⟨0, by omega⟩)
  let wR : U ⊕ V := Sum.inr (v ⟨r - 1, by omega⟩)
  have hwL : wL ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
      (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2) := by
    rw [mem_edgeDelResidual_inl_iff, hi_eq]
    refine List.mem_iff_getElem.mpr ⟨0, by simp; omega, ?_⟩
    rw [List.getElem_take]
    change (evenCycleEdges u v)[0]'(by simp; omega) = _
    simp [evenCycleEdges_getElem]
  have hwR : wR ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
      (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2) := by
    rw [mem_edgeDelResidual_inr_iff, hi_eq]
    refine List.mem_iff_getElem.mpr ⟨2 * r - 2, by simp; omega, ?_⟩
    rw [List.getElem_take]
    change (evenCycleEdges u v)[2 * r - 2]'(by simp; omega) = _
    rw [evenCycleEdges_getElem]
    have hev : (2 * r - 2) % 2 = 0 := by omega
    have hdiv : (2 * r - 2) / 2 = r - 1 := by omega
    simp [hev, hdiv]
  have hmem_pair : ∀ x : U ⊕ V,
      x ∉ (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inl (edges[i]).1) ∪
        (graphAfterDeletes U V (edges.take i.1)).neighborSet (Sum.inr (edges[i]).2) →
      x = wL ∨ x = wR := by
    intro x hx
    rcases x with a | b
    · left
      rw [mem_edgeDelResidual_inl_iff, hi_eq] at hx
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
      have hj_lt : j < 2 * r - 1 := by simp at hj; omega
      rw [List.getElem_take] at hget
      change (evenCycleEdges u v)[j]'(by simp; omega) = _ at hget
      rw [evenCycleEdges_getElem] at hget
      split_ifs at hget with hj2
      · have hveq := congrArg Fin.val (hv (congrArg Prod.snd hget))
        dsimp only at hveq
        have ha := congrArg Prod.fst hget
        dsimp only at ha
        rw [← ha]; congr 2; exact Fin.ext hveq
      · exfalso
        have hveq := congrArg Fin.val (hv (congrArg Prod.snd hget))
        dsimp only at hveq
        have hlt_r : j / 2 + 1 < r := by omega
        rw [Nat.mod_eq_of_lt hlt_r] at hveq; omega
    · right
      rw [mem_edgeDelResidual_inr_iff, hi_eq] at hx
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
      have hj_lt : j < 2 * r - 1 := by simp at hj; omega
      rw [List.getElem_take] at hget
      change (evenCycleEdges u v)[j]'(by simp; omega) = _ at hget
      rw [evenCycleEdges_getElem] at hget
      split_ifs at hget with hj2
      · have hueq := congrArg Fin.val (hu (congrArg Prod.fst hget))
        dsimp only at hueq
        have hb := congrArg Prod.snd hget
        dsimp only at hb
        rw [← hb]; congr 2; exact Fin.ext hueq
      · exfalso
        have hueq := congrArg Fin.val (hu (congrArg Prod.fst hget))
        dsimp only at hueq; omega
  have hadj_LR : (graphAfterDeletes U V (edges.take i.1)).Adj wL wR := by
    rw [graphAfterDeletes_adj_inl_inr]
    intro hmem
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
    have hj_lt : j < 2 * r - 1 := by simp at hj; omega
    rw [List.getElem_take] at hget
    change (evenCycleEdges u v)[j]'(by simp; omega) = _ at hget
    rw [evenCycleEdges_getElem] at hget
    split_ifs at hget with hj2
    · have hueq := congrArg Fin.val (hu (congrArg Prod.fst hget))
      have hveq := congrArg Fin.val (hv (congrArg Prod.snd hget))
      dsimp only at hueq hveq; omega
    · have hueq := congrArg Fin.val (hu (congrArg Prod.fst hget))
      have hveq := congrArg Fin.val (hv (congrArg Prod.snd hget))
      dsimp only at hueq hveq
      have hlt_r : j / 2 + 1 < r := by omega
      rw [Nat.mod_eq_of_lt hlt_r] at hveq; omega
  classical
  let eK2 : edgeDelResidual U V (evenCycleEdges u v) i ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := fun x ↦ if x.1 = wL then 0 else 1
      invFun := fun
        | 0 => ⟨wL, hwL⟩
        | 1 => ⟨wR, hwR⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases hmem_pair x hx with rfl | rfl
        · simp
        · simp [wL, wR]
      right_inv := fun a ↦ by fin_cases a <;> simp [wL, wR]
      map_rel_iff' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        rw [deleteVertices_adj]
        dsimp only [Equiv.coe_fn_mk]
        rcases hmem_pair x hx with rfl | rfl <;> rcases hmem_pair y hy with rfl | rfl
        · simp
        · simp only [↓reduceIte, top_adj, ne_eq, show wR ≠ wL by simp [wL, wR]]
          exact ⟨fun _ ↦ hadj_LR, fun _ ↦ by decide⟩
        · simp only [↓reduceIte, top_adj, ne_eq, show wR ≠ wL by simp [wL, wR]]
          exact ⟨fun _ ↦ hadj_LR.symm, fun _ ↦ by decide⟩
        · simp [wL, wR] }
  rw [eK2.independencePolynomial_eq, independencePolynomial_top]
  norm_num

/-- For an even cycle of length `2 * r` (`r ≥ 3`), the sum of the residual independence
polynomials equals `1 + (2 * r - 2) * (1 + t) + (1 + 2 * t)`. -/
theorem sum_independencePolynomial_edgeDelResidual_evenCycle {U V : Type*} [Finite U] [Finite V]
    {r : ℕ} (hr : 3 ≤ r) {u : Fin r → U} {v : Fin r → V}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    let : ∀ i : Fin (evenCycleEdges u v).length, Fintype {x : U ⊕ V //
        x ∉ (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
            (Sum.inl ((evenCycleEdges u v)[i]).1) ∪
          (graphAfterDeletes U V ((evenCycleEdges u v).take i.1)).neighborSet
            (Sum.inr ((evenCycleEdges u v)[i]).2)} :=
      fun _ ↦ Fintype.ofFinite _
    (∑ i : Fin (evenCycleEdges u v).length,
        (edgeDelResidual U V (evenCycleEdges u v) i).independencePolynomial) =
      1 + ((2 * r - 2 : ℕ) : Polynomial ℤ) * (1 + Polynomial.X) + (1 + 2 * Polynomial.X) := by
  dsimp only
  let n := (evenCycleEdges u v).length
  have hn : n = 2 * r := evenCycleEdges_length u v
  let i0 : Fin n := ⟨0, by omega⟩
  let iLast : Fin n := ⟨2 * r - 1, by omega⟩
  have hne : i0 ≠ iLast := by intro h; have := congrArg Fin.val h; dsimp [i0, iLast] at this; omega
  have hsplit : (Finset.univ : Finset (Fin n)) =
      insert i0 (insert iLast ((Finset.univ.erase i0).erase iLast)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, and_true, true_iff]
    by_cases h1 : j = i0
    · exact Or.inl h1
    · by_cases h2 : j = iLast
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
  have hi0_not : i0 ∉ insert iLast ((Finset.univ.erase i0).erase iLast) := by
    simp [hne]
  have hil_not : iLast ∉ (Finset.univ.erase i0).erase iLast := by simp
  rw [hsplit, Finset.sum_insert hi0_not, Finset.sum_insert hil_not]
  have h0 : (@SimpleGraph.independencePolynomial _ (Fintype.ofFinite _)
      (edgeDelResidual U V (evenCycleEdges u v) i0)) = 1 :=
    @evenCycle_residual_zero _ _ _ _ _ i0 rfl (Fintype.ofFinite _)
  have hL : (@SimpleGraph.independencePolynomial _ (Fintype.ofFinite _)
      (edgeDelResidual U V (evenCycleEdges u v) iLast)) = 1 + 2 * Polynomial.X :=
    @evenCycle_residual_last _ _ _ hr _ _ hu hv iLast rfl (Fintype.ofFinite _)
  have hmid : ∀ j ∈ (Finset.univ.erase i0).erase iLast,
      (@SimpleGraph.independencePolynomial _ (Fintype.ofFinite _)
        (edgeDelResidual U V (evenCycleEdges u v) j)) = 1 + Polynomial.X := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    have hj0 : 0 < j.1 := by
      by_contra h; exact hj.2 (Fin.ext (by dsimp [i0]; omega))
    have hjL : j.1 < 2 * r - 1 := by
      have := j.2
      by_contra h; exact hj.1 (Fin.ext (by dsimp [iLast]; omega))
    exact @evenCycle_residual_mid _ _ _ hr _ _ hu hv j hj0 hjL (Fintype.ofFinite _)
  rw [h0, hL, Finset.sum_congr rfl hmid, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase i0).erase iLast).card = 2 * r - 2 := by
    have hmem : iLast ∈ (Finset.univ : Finset (Fin n)).erase i0 :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin, hn]
    omega
  rw [hcard]
  ring

/-- Deleting an even cycle of length `2 * r > 4` (`r ≥ 3`) from `K_{U, V}` gives
`I(G, -1) = -1 ≠ 0`. -/
theorem eval_neg_one_graphAfterDeletes_evenCycle_ne_zero {U V : Type*} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] {r : ℕ} (hr : 3 ≤ r) {u : Fin r → U} {v : Fin r → V}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (graphAfterDeletes U V (evenCycleEdges u v)).independencePolynomial.eval (-1) ≠ 0 := by
  have hev := independencePolynomial_graphAfterDeletes_eval_neg_one (evenCycleEdges u v)
    (evenCycleEdges_nodup (by omega) hu hv)
  dsimp only at hev
  rw [hev]
  have hsum := sum_independencePolynomial_edgeDelResidual_evenCycle hr hu hv
  dsimp only at hsum
  have heval_sum := congrArg (Polynomial.eval (-1)) hsum
  rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom] at heval_sum
  have h0 : (1 + ((2 * r - 2 : ℕ) : Polynomial ℤ) * (1 + Polynomial.X) +
      (1 + 2 * Polynomial.X)).eval (-1) = 0 := by
    simp
  rw [heval_sum, h0]
  norm_num

/-- If `edges` are the `2 * r` edges of an even cycle with `r ≥ 3` (`2 * r > 4`), then
`deg h_{R/I(G)}(t) = α(G)`. -/
theorem natDegree_hPoly_graphAfterDeletes_evenCycle {U V : Type*} [Finite U] [Finite V]
    [Nonempty U] [Nonempty V] {r : ℕ} (hr : 3 ≤ r) {u : Fin r → U} {v : Fin r → V}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (hPoly (graphAfterDeletes U V (evenCycleEdges u v))).natDegree =
      (graphAfterDeletes U V (evenCycleEdges u v)).indepNum := by
  let : Fintype U := Fintype.ofFinite U
  let : Fintype V := Fintype.ofFinite V
  exact (natDegree_hPoly_eq_indepNum_iff _).mpr
    (eval_neg_one_graphAfterDeletes_evenCycle_ne_zero hr hu hv)

/-- If `edges` is a matching of size `≠ 1` or (up to permutation) an even cycle of length
`2 * r > 4`, then deleting `edges` from `K_{U, V}` satisfies `deg h_{R/I(G)}(t) = α(G)`. -/
theorem corollary_degree21 {U V : Type*} [Finite U] [Finite V] [Nonempty U] [Nonempty V]
    (edges : List (U × V))
    (hcond : (IsBipartiteMatching edges ∧ edges.length ≠ 1) ∨
      ∃ (r : ℕ), 3 ≤ r ∧ ∃ (u : Fin r → U) (v : Fin r → V),
        Function.Injective u ∧ Function.Injective v ∧ edges.Perm (evenCycleEdges u v)) :
    (hPoly (graphAfterDeletes U V edges)).natDegree = (graphAfterDeletes U V edges).indepNum := by
  rcases hcond with ⟨hm, hlen⟩ | ⟨r, hr, u, v, hu, hv, hperm⟩
  · exact natDegree_hPoly_graphAfterDeletes_matching hm hlen
  · rw [graphAfterDeletes_perm hperm]
    exact natDegree_hPoly_graphAfterDeletes_evenCycle hr hu hv

end MatchingAndEvenCycle

/-! ### Concrete `K_{4, 5}` Examples -/

section ConcreteEdgeDeletionExamples

private lemma ncard_neighborSet_ge_two_of_two_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {x a b : V} (hab : a ≠ b) (ha : G.Adj x a) (hb : G.Adj x b) :
    2 ≤ (G.neighborSet x).ncard := by
  have hsub : ({a, b} : Set V) ⊆ G.neighborSet x := by
    intro y hy
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  have hcard : ({a, b} : Set V).ncard = 2 := Set.ncard_pair hab
  rw [← hcard]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- `K_{4, 5}` minus the 3-edge matching `{(u_2, v_1), (u_1, v_2), (u_4, v_3)}` (TikZ drawing). -/
def matchingExTikz : SimpleGraph (Fin 5 ⊕ Fin 4) :=
  graphAfterDeletes (Fin 5) (Fin 4) [(1, 0), (0, 1), (3, 2)]

/-- `K_{4, 5}` minus the 3-edge matching `{(u_2, v_1), (u_1, v_2), (u_3, v_3)}` (text labels). -/
def matchingExText : SimpleGraph (Fin 5 ⊕ Fin 4) :=
  graphAfterDeletes (Fin 5) (Fin 4) [(1, 0), (0, 1), (2, 2)]

/-- Both `matchingExTikz` and `matchingExText` have minimum degree `≥ 2` and satisfy
`deg h_{R/I(G)}(t) = α(G)`. -/
theorem matchingEx_properties :
    (∀ x, 2 ≤ (matchingExTikz.neighborSet x).ncard) ∧
      (hPoly matchingExTikz).natDegree = matchingExTikz.indepNum ∧
    (∀ x, 2 ≤ (matchingExText.neighborSet x).ncard) ∧
      (hPoly matchingExText).natDegree = matchingExText.indepNum := by
  have hm1 : IsBipartiteMatching ([(1, 0), (0, 1), (3, 2)] : List (Fin 5 × Fin 4)) := by
    rw [isBipartiteMatching_def]; decide
  have hm2 : IsBipartiteMatching ([(1, 0), (0, 1), (2, 2)] : List (Fin 5 × Fin 4)) := by
    rw [isBipartiteMatching_def]; decide
  have hdeg1 : ∀ x : Fin 5 ⊕ Fin 4, 2 ≤ (matchingExTikz.neighborSet x).ncard := by
    rintro (u | v)
    · fin_cases u
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 2)
          (by decide) (by simp [matchingExTikz]) (by simp [matchingExTikz])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 1) (b := Sum.inr 2)
          (by decide) (by simp [matchingExTikz]) (by simp [matchingExTikz])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 1)
          (by decide) (by simp [matchingExTikz]) (by simp [matchingExTikz])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 1)
          (by decide) (by simp [matchingExTikz]) (by simp [matchingExTikz])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 1)
          (by decide) (by simp [matchingExTikz]) (by simp [matchingExTikz])
    · fin_cases v
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 2)
          (by decide) (by simp [matchingExTikz]) (by simp [matchingExTikz])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 1) (b := Sum.inl 2)
          (by decide) (by simp [matchingExTikz]) (by simp [matchingExTikz])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 1)
          (by decide) (by simp [matchingExTikz]) (by simp [matchingExTikz])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 1)
          (by decide) (by simp [matchingExTikz]) (by simp [matchingExTikz])
  have hdeg2 : ∀ x : Fin 5 ⊕ Fin 4, 2 ≤ (matchingExText.neighborSet x).ncard := by
    rintro (u | v)
    · fin_cases u
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 2)
          (by decide) (by simp [matchingExText]) (by simp [matchingExText])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 1) (b := Sum.inr 2)
          (by decide) (by simp [matchingExText]) (by simp [matchingExText])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 1)
          (by decide) (by simp [matchingExText]) (by simp [matchingExText])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 1)
          (by decide) (by simp [matchingExText]) (by simp [matchingExText])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 1)
          (by decide) (by simp [matchingExText]) (by simp [matchingExText])
    · fin_cases v
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 2)
          (by decide) (by simp [matchingExText]) (by simp [matchingExText])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 1) (b := Sum.inl 2)
          (by decide) (by simp [matchingExText]) (by simp [matchingExText])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 1)
          (by decide) (by simp [matchingExText]) (by simp [matchingExText])
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 1)
          (by decide) (by simp [matchingExText]) (by simp [matchingExText])
  exact ⟨hdeg1, natDegree_hPoly_graphAfterDeletes_matching hm1 (by decide),
    hdeg2, natDegree_hPoly_graphAfterDeletes_matching hm2 (by decide)⟩

/-- `K_{4, 5}` minus the 6-cycle
`v_1 u_2, u_2 v_2, v_2 u_3, u_3 v_3, v_3 u_4, u_4 v_1`. -/
def cycleSixEx : SimpleGraph (Fin 5 ⊕ Fin 4) :=
  graphAfterDeletes (Fin 5) (Fin 4)
    (evenCycleEdges (r := 3) ![1, 2, 3] ![0, 1, 2])

/-- `cycleSixEx` deletes the exact 6-cycle `[(1, 0), (1, 1), (2, 1), (2, 2), (3, 2), (3, 0)]`,
has minimum degree `≥ 2`, and satisfies `deg h_{R/I(G)}(t) = α(G)`. -/
theorem cycleSixEx_properties :
    evenCycleEdges (r := 3) (![1, 2, 3] : Fin 3 → Fin 5) (![0, 1, 2] : Fin 3 → Fin 4) =
        [(1, 0), (1, 1), (2, 1), (2, 2), (3, 2), (3, 0)] ∧
      (∀ x, 2 ≤ (cycleSixEx.neighborSet x).ncard) ∧
      (hPoly cycleSixEx).natDegree = cycleSixEx.indepNum := by
  have hlist :
      evenCycleEdges (r := 3) (![1, 2, 3] : Fin 3 → Fin 5) (![0, 1, 2] : Fin 3 → Fin 4) =
        [(1, 0), (1, 1), (2, 1), (2, 2), (3, 2), (3, 0)] := by
    rw [evenCycleEdges_def]
    decide
  have hdeg : ∀ x : Fin 5 ⊕ Fin 4, 2 ≤ (cycleSixEx.neighborSet x).ncard := by
    have hG : cycleSixEx =
        graphAfterDeletes (Fin 5) (Fin 4) [(1, 0), (1, 1), (2, 1), (2, 2), (3, 2), (3, 0)] := by
      rw [cycleSixEx, hlist]
    rw [hG]
    rintro (u | v)
    · fin_cases u
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 1)
          (by decide) (by simp) (by simp)
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 2) (b := Sum.inr 3)
          (by decide) (by simp) (by simp)
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 3)
          (by decide) (by simp) (by simp)
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 1) (b := Sum.inr 3)
          (by decide) (by simp) (by simp)
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inr 0) (b := Sum.inr 1)
          (by decide) (by simp) (by simp)
    · fin_cases v
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 2)
          (by decide) (by simp) (by simp)
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 3)
          (by decide) (by simp) (by simp)
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 1)
          (by decide) (by simp) (by simp)
      · exact ncard_neighborSet_ge_two_of_two_adj (a := Sum.inl 0) (b := Sum.inl 1)
          (by decide) (by simp) (by simp)
  have hu : Function.Injective (![1, 2, 3] : Fin 3 → Fin 5) := by decide
  have hv : Function.Injective (![0, 1, 2] : Fin 3 → Fin 4) := by decide
  exact ⟨hlist, hdeg, natDegree_hPoly_graphAfterDeletes_evenCycle (r := 3) le_rfl hu hv⟩

end ConcreteEdgeDeletionExamples

/-! ### Elimination Decomposition into Stars and Complete/Edge-Deleted Bipartite Graphs -/

section FinalBipartiteCorollary

universe u in
/-- If a finite graph `G` decomposes under elimination at stage `m` into nontrivial stars `S_i`
and graphs `H_j`, where each `H_j` is isomorphic either to a complete bipartite graph (with
nonempty parts) or to a graph obtained from `K_{A, B}` by deleting a matching of size `≠ 1` or an
even cycle of length `> 4`, then `deg h_{R/I(G)}(t) = α(G)`. -/
theorem natDegree_hPoly_bipartite_of_elim_decomp_complete_or_deleted {V : Type u} [Fintype V]
    (G : SimpleGraph V)
    {m : ℕ} {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {VS : ι₁ → Type*} {VG : ι₂ → Type u} [∀ i, Finite (VS i)] [∀ j, Finite (VG j)]
    (S : ∀ i, SimpleGraph (VS i)) (H : ∀ j, SimpleGraph (VG j))
    (hS_star : ∀ i, IsStarGraph (S i)) (hS_nt : ∀ i, Nontrivial (VS i))
    (e : elimGraph G m ≃g SimpleGraph.disjointUnion S ⊕g SimpleGraph.disjointUnion H)
    (hH_class : ∀ j : ι₂,
      (∃ (A B : Type u) (_ : Finite A) (_ : Finite B) (_ : Nonempty A) (_ : Nonempty B),
          Nonempty (H j ≃g completeBipartiteGraph A B)) ∨
      (∃ (A B : Type u) (_ : Finite A) (_ : Finite B) (_ : Nonempty A) (_ : Nonempty B)
          (edges : List (A × B)),
          ((IsBipartiteMatching edges ∧ edges.length ≠ 1) ∨
            ∃ (r : ℕ), 3 ≤ r ∧ ∃ (u : Fin r → A) (v : Fin r → B),
              Function.Injective u ∧ Function.Injective v ∧ edges.Perm (evenCycleEdges u v)) ∧
          Nonempty (H j ≃g graphAfterDeletes A B edges))) :
    (hPoly G).natDegree = G.indepNum := by
  let : ∀ j, Fintype (VG j) := fun j ↦ Fintype.ofFinite (VG j)
  have hiff := natDegree_hPoly_eq_indepNum_iff_of_elim_decomp G S H hS_star hS_nt e
  refine hiff.mpr fun j ↦ ?_
  rcases hH_class j with
    ⟨A, B, _, _, _, _, ⟨eK⟩⟩ | ⟨A, B, _, _, _, _, edges, hcond, ⟨eD⟩⟩
  · let : Fintype A := Fintype.ofFinite A
    let : Fintype B := Fintype.ofFinite B
    rw [iso_independencePolynomial_eval_neg_one eK,
      independencePolynomial_completeBipartiteGraph_eval_neg_one]
    norm_num
  · let : Fintype A := Fintype.ofFinite A
    let : Fintype B := Fintype.ofFinite B
    rw [iso_independencePolynomial_eval_neg_one eD]
    rcases hcond with ⟨hm, hlen⟩ | ⟨r, hr, u, v, hu, hv, hperm⟩
    · exact eval_neg_one_graphAfterDeletes_matching_ne_zero hm hlen
    · rw [graphAfterDeletes_perm hperm]
      exact eval_neg_one_graphAfterDeletes_evenCycle_ne_zero hr hu hv

end FinalBipartiteCorollary

end Papers.arxiv_2602_12169
