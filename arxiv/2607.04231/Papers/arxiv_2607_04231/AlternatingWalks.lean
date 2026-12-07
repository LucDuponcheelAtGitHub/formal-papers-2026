module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thu Hang, Nguyen Thi Thanh Tam,
   Thanh Vu, "Ordered alternating paths and the depth of symbolic powers of cover ideals of
   graphs", arXiv:2607.04231v1, https://arxiv.org/abs/2607.04231v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.ENat.Lattice

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Ordered Matchings, Alternating Walks, and Alternating-Length Invariants

This module defines ordered matchings (`IsOrderedMatchingTuple`, `OrderedMatchingPresentation`,
`IsOrderedMatching`, `orderedMatchingNumber`), alternating walks (`IsAlternatingWalk`,
`IsLiteralAlternatingWalk`), and the alternating-length invariants `alternatingLength` and
`orderedAlternatingNumber`, from `Depth_Powers_Cover_Tree.tex`
(`arXiv:2607.04231v1`), in Lean with standard Lean axioms.

## Main declarations

- **Ordered matchings**: `IsOrderedMatchingTuple`, `OrderedMatchingPresentation`,
  `IsOrderedMatching`, `orderedMatchingNumber`, together with matching-set, empty, and singleton
  lemmas.
- **Alternating walks**: `IsLiteralAlternatingWalk`, `IsAlternatingWalk`,
  `isAlternatingWalk_iff_odd_length`, `IsAlternatingWalk.reverse`, `IsAlternatingWalk.toWalk`,
  `IsAlternatingWalk.cons_cons`, `IsAlternatingWalk.append_cons`, `IsAlternatingWalk.take_odd`,
  `IsAlternatingWalk.drop_even`.
- **Invariants**: `alternatingLength`, `alternatingLength_empty`, `alternatingLength_singleton`,
  `orderedAlternatingNumber`, `orderedAlternatingNumber_le_orderedMatchingNumber`,
  `orderedAlternatingNumber_mono`, `one_le_orderedAlternatingNumber_of_edgeSet_nonempty`,
  `one_add_orderedAlternatingNumber_le_card`.

## Source correspondence

Corresponds to `Depth_Powers_Cover_Tree.tex`
(`arXiv:2607.04231v1`):

- **Definition 1.1**: `IsOrderedMatchingTuple`, `OrderedMatchingPresentation`,
  `IsOrderedMatching`, `orderedMatchingNumber`.
- **Definition 1.2**: `IsAlternatingWalk`, `IsLiteralAlternatingWalk`, `alternatingLength`,
  `orderedAlternatingNumber`.

## Formalization Notes

In `Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`), Definition 1.2 describes an $M$-alternating
path as a path whose edges alternately belong to $M$ and $E(G) \setminus M$, omitting the
standard convention from `[BHHT, Lemma 1.11]` that the first and last edges belong to $M$. We
model the literal wording as `IsLiteralAlternatingWalk` and the intended notion requiring both
end-edges in $M$ as `IsAlternatingWalk`.
-/

public section

namespace Papers.arxiv_2607_04231

open SimpleGraph

/-! ### 1. Ordered Matchings -/

section OrderedMatchings

/-- Predicate stating that vertex tuples `u, v : Fin r → V` form an ordered matching
presentation in `G`: each `{u i, v i}` is an edge of `G`, `u` and `v` have disjoint ranges and
are injective, `Set.range u` is independent in `G`, and `G.Adj (u i) (v j)` implies `i ≤ j`. -/
@[expose] def IsOrderedMatchingTuple {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (u v : Fin r → V) : Prop :=
  (∀ i, G.Adj (u i) (v i)) ∧
    (∀ i j, u i ≠ v j) ∧
      Function.Injective u ∧
        Function.Injective v ∧
          G.IsIndepSet (Set.range u) ∧
            (∀ i j, G.Adj (u i) (v j) → i ≤ j)

lemma isOrderedMatchingTuple_def {V : Type*} (G : SimpleGraph V) {r : ℕ} (u v : Fin r → V) :
    IsOrderedMatchingTuple G u v =
      ((∀ i, G.Adj (u i) (v i)) ∧ (∀ i j, u i ≠ v j) ∧ Function.Injective u ∧
        Function.Injective v ∧ G.IsIndepSet (Set.range u) ∧
          (∀ i j, G.Adj (u i) (v j) → i ≤ j)) := rfl

@[grind =]
lemma isOrderedMatchingTuple_iff {V : Type*} (G : SimpleGraph V) {r : ℕ} (u v : Fin r → V) :
    IsOrderedMatchingTuple G u v ↔
      (∀ i, G.Adj (u i) (v i)) ∧ (∀ i j, u i ≠ v j) ∧ Function.Injective u ∧
        Function.Injective v ∧ G.IsIndepSet (Set.range u) ∧
          (∀ i j, G.Adj (u i) (v j) → i ≤ j) := Iff.rfl

/-- An explicit ordered presentation of an `r`-edge matching in `G`. -/
abbrev OrderedMatchingPresentation {V : Type*} (G : SimpleGraph V) (r : ℕ) :=
  { uv : (Fin r → V) × (Fin r → V) // IsOrderedMatchingTuple G uv.1 uv.2 }

namespace OrderedMatchingPresentation

variable {V : Type*} {G : SimpleGraph V} {r : ℕ}

/-- The free parameter map `Fin r → V` of an ordered matching presentation. -/
@[expose] def u (P : OrderedMatchingPresentation G r) : Fin r → V := P.1.1

/-- The partner map `Fin r → V` of an ordered matching presentation. -/
@[expose] def v (P : OrderedMatchingPresentation G r) : Fin r → V := P.1.2

lemma u_def (P : OrderedMatchingPresentation G r) : P.u = P.1.1 := rfl

lemma v_def (P : OrderedMatchingPresentation G r) : P.v = P.1.2 := rfl

lemma adj (P : OrderedMatchingPresentation G r) (i : Fin r) : G.Adj (P.u i) (P.v i) :=
  P.2.1 i

lemma disjoint_uv (P : OrderedMatchingPresentation G r) (i j : Fin r) : P.u i ≠ P.v j :=
  P.2.2.1 i j

lemma u_inj (P : OrderedMatchingPresentation G r) : Function.Injective P.u :=
  P.2.2.2.1

lemma v_inj (P : OrderedMatchingPresentation G r) : Function.Injective P.v :=
  P.2.2.2.2.1

lemma u_indep (P : OrderedMatchingPresentation G r) : G.IsIndepSet (Set.range P.u) :=
  P.2.2.2.2.2.1

lemma ordered_adj (P : OrderedMatchingPresentation G r) (i j : Fin r)
    (h : G.Adj (P.u i) (P.v j)) : i ≤ j :=
  P.2.2.2.2.2.2 i j h

/-- The free parameter set `A = Set.range P.u` of an ordered matching presentation. -/
@[expose] def freeSet (P : OrderedMatchingPresentation G r) : Set V := Set.range P.u

/-- The partner set `B = Set.range P.v` of an ordered matching presentation. -/
@[expose] def partnerSet (P : OrderedMatchingPresentation G r) : Set V := Set.range P.v

/-- The set of edges `{{u i, v i} | i : Fin r}` of an ordered matching presentation. -/
@[expose] def edgeSet (P : OrderedMatchingPresentation G r) : Set (Sym2 V) :=
  Set.range fun i ↦ s(P.u i, P.v i)

lemma edgeSet_def (P : OrderedMatchingPresentation G r) :
    P.edgeSet = Set.range fun i ↦ s(P.u i, P.v i) := rfl

lemma freeSet_def (P : OrderedMatchingPresentation G r) : P.freeSet = Set.range P.u := rfl

lemma partnerSet_def (P : OrderedMatchingPresentation G r) : P.partnerSet = Set.range P.v := rfl

@[simp, grind =]
lemma mem_edgeSet_iff (P : OrderedMatchingPresentation G r) {e : Sym2 V} :
    e ∈ P.edgeSet ↔ ∃ i, e = s(P.u i, P.v i) := by
  simp [edgeSet, eq_comm]

lemma edge_mem_edgeSet (P : OrderedMatchingPresentation G r) (i : Fin r) :
    s(P.u i, P.v i) ∈ P.edgeSet := ⟨i, rfl⟩

/-- The indexing map `i ↦ s(P.u i, P.v i)` on `Fin r` is injective. -/
lemma edge_inj (P : OrderedMatchingPresentation G r) :
    Function.Injective fun i ↦ s(P.u i, P.v i) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨hu, _⟩ | ⟨huv, _⟩
  · exact P.u_inj hu
  · exact absurd huv (P.disjoint_uv i j)

/-- The edge finset of an ordered matching presentation. -/
@[expose] def edgeFinset (P : OrderedMatchingPresentation G r) : Finset (Sym2 V) :=
  Finset.univ.map ⟨fun i ↦ s(P.u i, P.v i), P.edge_inj⟩

@[simp, norm_cast]
lemma coe_edgeFinset (P : OrderedMatchingPresentation G r) :
    (P.edgeFinset : Set (Sym2 V)) = P.edgeSet := by
  ext e; simp [edgeFinset, edgeSet]

@[simp]
lemma card_edgeFinset (P : OrderedMatchingPresentation G r) : P.edgeFinset.card = r := by
  simp [edgeFinset]

/-- Every ordered matching presentation defines a matching set in `G`. -/
lemma isMatchingSet (P : OrderedMatchingPresentation G r) : G.IsMatchingSet P.edgeSet := by
  refine ⟨?_, ?_⟩
  · rintro e ⟨i, rfl⟩; exact P.adj i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hne : i ≠ j := fun heq ↦ hij (congrArg (fun k ↦ s(P.u k, P.v k)) heq)
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases Sym2.mem_iff.mp (SetLike.mem_coe.mp hxi) with rfl | rfl <;>
      rcases Sym2.mem_iff.mp (SetLike.mem_coe.mp hxj) with heq | heq
    · exact hne (P.u_inj heq)
    · exact P.disjoint_uv i j heq
    · exact P.disjoint_uv j i heq.symm
    · exact hne (P.v_inj heq)

lemma edgeFinset_mem_matchingFinsets [Fintype V] (P : OrderedMatchingPresentation G r) :
    P.edgeFinset ∈ G.matchingFinsets := by
  rw [SimpleGraph.mem_matchingFinsets, P.coe_edgeFinset]
  exact P.isMatchingSet

/-- An endpoint in `Set.range P.u` determines the matching edge uniquely. -/
lemma u_mem_edgeSet_eq {P : OrderedMatchingPresentation G r} {i : Fin r} {e : Sym2 V}
    (he : e ∈ P.edgeSet) (hu : P.u i ∈ e) : e = s(P.u i, P.v i) := by
  obtain ⟨j, rfl⟩ := he
  rcases Sym2.mem_iff.mp hu with hij | hij
  · rw [P.u_inj hij]
  · exact absurd hij (P.disjoint_uv i j)

/-- An endpoint in `Set.range P.v` determines the matching edge uniquely. -/
lemma v_mem_edgeSet_eq {P : OrderedMatchingPresentation G r} {i : Fin r} {e : Sym2 V}
    (he : e ∈ P.edgeSet) (hv : P.v i ∈ e) : e = s(P.u i, P.v i) := by
  obtain ⟨j, rfl⟩ := he
  rcases Sym2.mem_iff.mp hv with hij | hij
  · exact absurd hij.symm (P.disjoint_uv j i)
  · rw [P.v_inj hij]

/-- No edge of `G` joins two vertices in `Set.range P.u`. -/
lemma not_adj_u_u (P : OrderedMatchingPresentation G r) (i j : Fin r) :
    ¬ G.Adj (P.u i) (P.u j) := fun hadj ↦ P.u_indep ⟨i, rfl⟩ ⟨j, rfl⟩ hadj.ne hadj

/-- A non-matching edge from `P.u i` to `P.v j` strictly increases the index. -/
lemma lt_of_adj_u_v_notMem {P : OrderedMatchingPresentation G r} {i j : Fin r}
    (hadj : G.Adj (P.u i) (P.v j)) (hnot : s(P.u i, P.v j) ∉ P.edgeSet) : i < j := by
  rcases eq_or_lt_of_le (P.ordered_adj i j hadj) with rfl | hlt
  · exact absurd (P.edge_mem_edgeSet i) hnot
  · exact hlt

/-- The empty ordered matching presentation on `Fin 0`. -/
@[expose] def empty (G : SimpleGraph V) : OrderedMatchingPresentation G 0 :=
  ⟨(Fin.elim0, Fin.elim0), fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by rintro _ ⟨i, _⟩; exact Fin.elim0 i,
    fun i ↦ Fin.elim0 i⟩

@[simp]
lemma edgeSet_empty (G : SimpleGraph V) : (empty G).edgeSet = ∅ := by
  ext e; simp [edgeSet]

end OrderedMatchingPresentation

variable {V : Type*}

/-- A set of edges `M` is an **ordered matching** of `G` if it admits an
`OrderedMatchingPresentation`. -/
@[expose] def IsOrderedMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  ∃ r : ℕ, ∃ P : OrderedMatchingPresentation G r, P.edgeSet = M

lemma isOrderedMatching_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    IsOrderedMatching G M = ∃ r : ℕ, ∃ P : OrderedMatchingPresentation G r, P.edgeSet = M := rfl

@[grind =]
lemma isOrderedMatching_iff (G : SimpleGraph V) (M : Set (Sym2 V)) :
    IsOrderedMatching G M ↔ ∃ r : ℕ, ∃ P : OrderedMatchingPresentation G r, P.edgeSet = M := Iff.rfl

/-- Every ordered matching of `G` is a matching set of `G`. -/
lemma IsOrderedMatching.isMatchingSet {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsOrderedMatching G M) : G.IsMatchingSet M := by
  obtain ⟨_, P, rfl⟩ := hM
  exact P.isMatchingSet

/-- The empty edge set is an ordered matching of any graph `G`. -/
@[simp]
lemma isOrderedMatching_empty (G : SimpleGraph V) : IsOrderedMatching G ∅ :=
  ⟨0, OrderedMatchingPresentation.empty G, OrderedMatchingPresentation.edgeSet_empty G⟩

/-- A singleton `{e}` is an ordered matching of `G` if and only if `e ∈ G.edgeSet`. -/
@[simp]
lemma isOrderedMatching_singleton_iff {G : SimpleGraph V} {e : Sym2 V} :
    IsOrderedMatching G {e} ↔ e ∈ G.edgeSet := by
  refine ⟨fun h ↦ h.isMatchingSet.1 (Set.mem_singleton e), fun he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := he
    refine ⟨1, ⟨(fun _ ↦ x, fun _ ↦ y), fun _ ↦ hxy, fun _ _ ↦ hxy.ne,
      fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _,
      ?_, fun i j _ ↦ Fin.le_def.mpr (by omega)⟩, ?_⟩
    · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne
      exact absurd rfl hne
    · ext e'; simp [OrderedMatchingPresentation.edgeSet, OrderedMatchingPresentation.u,
        OrderedMatchingPresentation.v]

/-- The **ordered matching number** $\nu_o(G)$ of a finite graph `G`: the maximum cardinality of an
ordered matching of `G`. -/
@[expose] noncomputable def orderedMatchingNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (G.matchingFinsets.filter fun (M : Finset (Sym2 V)) ↦
    IsOrderedMatching G (M : Set (Sym2 V))).sup Finset.card

lemma orderedMatchingNumber_def [Fintype V] (G : SimpleGraph V) :
    orderedMatchingNumber G =
      by
        classical
        exact (G.matchingFinsets.filter fun (M : Finset (Sym2 V)) ↦
          IsOrderedMatching G (M : Set (Sym2 V))).sup Finset.card := rfl

lemma le_orderedMatchingNumber [Fintype V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsOrderedMatching G (M : Set (Sym2 V))) : M.card ≤ orderedMatchingNumber G := by
  classical
  rw [orderedMatchingNumber_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨(G.mem_matchingFinsets M).mpr hM.isMatchingSet, hM⟩)

theorem exists_isOrderedMatching_card_eq_orderedMatchingNumber [Fintype V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V),
      IsOrderedMatching G (M : Set (Sym2 V)) ∧ M.card = orderedMatchingNumber G := by
  classical
  let s := G.matchingFinsets.filter fun (M : Finset (Sym2 V)) ↦
    IsOrderedMatching G (M : Set (Sym2 V))
  have hs : s.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨G.empty_mem_matchingFinsets, by simp⟩⟩
  obtain ⟨M, hMs, hmax⟩ := s.exists_max_image Finset.card hs
  refine ⟨M, (Finset.mem_filter.mp hMs).2, le_antisymm (Finset.le_sup (f := Finset.card) hMs) ?_⟩
  rw [orderedMatchingNumber_def]
  exact Finset.sup_le fun N hN ↦ hmax N hN

end OrderedMatchings

/-! ### 2. Alternating Walks, `alternatingLength`, and `alpha_t` -/

section AlternatingWalks

variable {V : Type*}

/-- Literal edge-alternation predicate for a nonempty walk `p`: consecutive edges alternately
belong to `M` and its complement. -/
@[expose] def IsLiteralAlternatingWalk (G : SimpleGraph V) (M : Set (Sym2 V)) {x y : V}
    (p : G.Walk x y) : Prop :=
  p.edges ≠ [] ∧ p.edges.IsChain (fun e₁ e₂ ↦ (e₁ ∈ M ↔ e₂ ∉ M))

lemma isLiteralAlternatingWalk_def (G : SimpleGraph V) (M : Set (Sym2 V)) {x y : V}
    (p : G.Walk x y) :
    IsLiteralAlternatingWalk G M p =
      (p.edges ≠ [] ∧ p.edges.IsChain (fun e₁ e₂ ↦ (e₁ ∈ M ↔ e₂ ∉ M))) := rfl

/-- An **$M$-alternating walk** in `G`: a nonempty walk whose first and last edges belong to `M`,
and whose consecutive edges alternate between `M` and `Mᶜ`. -/
@[expose]
def IsAlternatingWalk (G : SimpleGraph V) (M : Set (Sym2 V)) {x y : V} (p : G.Walk x y) : Prop :=
  ∃ hne : p.edges ≠ [],
    p.edges.head hne ∈ M ∧
      p.edges.getLast hne ∈ M ∧
        p.edges.IsChain (fun e₁ e₂ ↦ (e₁ ∈ M ↔ e₂ ∉ M))

lemma isAlternatingWalk_def (G : SimpleGraph V) (M : Set (Sym2 V)) {x y : V} (p : G.Walk x y) :
    IsAlternatingWalk G M p =
      (∃ hne : p.edges ≠ [],
        p.edges.head hne ∈ M ∧
          p.edges.getLast hne ∈ M ∧
            p.edges.IsChain (fun e₁ e₂ ↦ (e₁ ∈ M ↔ e₂ ∉ M))) := rfl

lemma IsAlternatingWalk.isLiteralAlternatingWalk {G : SimpleGraph V} {M : Set (Sym2 V)}
    {x y : V} {p : G.Walk x y} (hp : IsAlternatingWalk G M p) :
    IsLiteralAlternatingWalk G M p :=
  ⟨hp.1, hp.2.2.2⟩

private lemma getElem_mem_iff_of_isChain {α : Type*} (M : Set α) :
    ∀ {l : List α} (_ : l.IsChain (fun e₁ e₂ ↦ (e₁ ∈ M ↔ e₂ ∉ M)))
      (hne : l ≠ []) {i : ℕ} (hi : i < l.length),
      (l[i] ∈ M ↔ (Even i ↔ l.head hne ∈ M))
  | [], _, hne, _, _ => absurd rfl hne
  | [_], _, _, i, hi => by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    simp
  | e₀ :: e₁ :: rest, hc, _, i, hi => by
    have hcons := List.isChain_cons.mp hc
    have hrel : e₀ ∈ M ↔ e₁ ∉ M := hcons.1 e₁ (by simp)
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < (e₁ :: rest).length := by simpa using Nat.lt_of_succ_lt_succ hi
      have ih := getElem_mem_iff_of_isChain M hcons.2 (List.cons_ne_nil e₁ rest) hj
      simp only [List.getElem_cons_succ, List.head_cons] at ih ⊢
      rw [ih, Nat.even_add_one]
      tauto

private lemma isChain_of_getElem_mem_iff {α : Type*} (M : Set α) :
    ∀ {l : List α} (b : Prop),
      (∀ (i : ℕ) (hi : i < l.length), (l[i] ∈ M ↔ (Even i ↔ b))) →
      l.IsChain (fun e₁ e₂ ↦ (e₁ ∈ M ↔ e₂ ∉ M))
  | [], _, _ => List.IsChain.nil
  | [e], _, _ => List.IsChain.singleton e
  | e₀ :: e₁ :: rest, b, h => by
    rw [List.isChain_cons]
    refine ⟨fun x hx ↦ ?_, isChain_of_getElem_mem_iff M (¬ b) fun j hj ↦ ?_⟩
    · simp only [List.head?_cons, Option.mem_some_iff] at hx
      subst hx
      have h0 := h 0 (by simp)
      have h1 := h 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Even.zero, true_iff] at h0 h1
      rw [h0, h1, Nat.even_add_one]
      simp
    · have hsucc := h (j + 1) (by simpa using Nat.succ_lt_succ hj)
      rw [Nat.even_add_one] at hsucc
      simp only [List.getElem_cons_succ] at hsucc
      exact hsucc.trans (by tauto)

/-- An $M$-alternating walk is equivalently a walk of odd length whose even-indexed edges lie in
`M` and whose odd-indexed edges lie outside `M`. -/
theorem isAlternatingWalk_iff_odd_length {G : SimpleGraph V} {M : Set (Sym2 V)}
    {x y : V} (p : G.Walk x y) :
    IsAlternatingWalk G M p ↔
      Odd p.length ∧ ∀ (i : ℕ) (_ : i < p.edges.length), p.edges[i] ∈ M ↔ Even i := by
  constructor
  · rintro ⟨hne, hhead, hlast, hc⟩
    have hget : ∀ (i : ℕ) (hi : i < p.edges.length), p.edges[i] ∈ M ↔ Even i := fun i hi ↦ by
      have h0 := getElem_mem_iff_of_isChain M hc hne hi
      rw [iff_true_intro hhead, iff_true] at h0
      exact h0
    have hpos : 0 < p.edges.length := List.length_pos_of_ne_nil hne
    have hlast_idx : p.edges[p.edges.length - 1] ∈ M := by rwa [← List.getLast_eq_getElem]
    obtain ⟨k, hk⟩ := (hget (p.edges.length - 1) (by omega)).mp hlast_idx
    refine ⟨⟨k, ?_⟩, hget⟩
    rw [← p.length_edges]; omega
  · rintro ⟨hodd, hget⟩
    have hpos : 0 < p.edges.length := by
      rw [p.length_edges]
      exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
    have hne : p.edges ≠ [] := List.ne_nil_of_length_pos hpos
    refine ⟨hne, ?_, ?_, isChain_of_getElem_mem_iff M True fun i hi ↦ by simpa using hget i hi⟩
    · rw [List.head_eq_getElem]; exact (hget 0 hpos).mpr Even.zero
    · rw [List.getLast_eq_getElem]
      refine (hget (p.edges.length - 1) (by omega)).mpr ?_
      obtain ⟨k, hk⟩ := hodd
      rw [p.length_edges, hk]
      exact ⟨k, by omega⟩

@[simp]
lemma isAlternatingWalk_copy {G : SimpleGraph V} {M : Set (Sym2 V)} {x y x' y' : V}
    (p : G.Walk x y) (hx : x = x') (hy : y = y') :
    IsAlternatingWalk G M (p.copy hx hy) ↔ IsAlternatingWalk G M p := by
  subst hx hy; rfl

/-- The reversal of an $M$-alternating walk is $M$-alternating. -/
lemma IsAlternatingWalk.reverse {G : SimpleGraph V} {M : Set (Sym2 V)} {x y : V}
    {p : G.Walk x y} (hp : IsAlternatingWalk G M p) : IsAlternatingWalk G M p.reverse := by
  rw [isAlternatingWalk_iff_odd_length] at hp ⊢
  refine ⟨by simpa using hp.1, fun i hi ↦ ?_⟩
  rw [Walk.edges_reverse, List.length_reverse] at hi
  have hi' : p.edges.length - 1 - i < p.edges.length := by omega
  have hedge : p.reverse.edges[i] = p.edges[p.edges.length - 1 - i] := by
    simp [Walk.edges_reverse, List.getElem_reverse]
  rw [hedge, hp.2 (p.edges.length - 1 - i) hi']
  obtain ⟨k, hk⟩ := hp.1
  have hsub : p.edges.length - 1 - i = 2 * k - i := by rw [p.length_edges, hk]; omega
  have hle : i ≤ 2 * k := by rw [p.length_edges, hk] at hi; omega
  rw [hsub]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨k - m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨k - m, by omega⟩⟩

@[simp]
lemma isAlternatingWalk_reverse_iff {G : SimpleGraph V} {M : Set (Sym2 V)} {x y : V}
    (p : G.Walk x y) : IsAlternatingWalk G M p.reverse ↔ IsAlternatingWalk G M p :=
  ⟨fun h ↦ by simpa using h.reverse, IsAlternatingWalk.reverse⟩

/-- A single edge in `M` forms an $M$-alternating walk of length `1`. -/
lemma IsAlternatingWalk.toWalk {G : SimpleGraph V} {M : Set (Sym2 V)} {x y : V}
    (h : G.Adj x y) (hm : s(x, y) ∈ M) : IsAlternatingWalk G M h.toWalk := by
  rw [isAlternatingWalk_iff_odd_length]
  refine ⟨⟨0, by simp⟩, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
  subst hi0; simpa using hm

/-- Prepending a matching edge and a non-matching edge preserves `IsAlternatingWalk`. -/
lemma IsAlternatingWalk.cons_cons {G : SimpleGraph V} {M : Set (Sym2 V)} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (hm1 : s(a, b) ∈ M) (hm2 : s(b, c) ∉ M)
    {q : G.Walk c d} (hq : IsAlternatingWalk G M q) :
    IsAlternatingWalk G M (Walk.cons h1 (Walk.cons h2 q)) := by
  rw [isAlternatingWalk_iff_odd_length] at hq ⊢
  obtain ⟨k, hk⟩ := hq.1
  refine ⟨⟨k + 1, by simp [hk]; omega⟩, fun i hi ↦ ?_⟩
  cases i with
  | zero => simpa using hm1
  | succ i' =>
    cases i' with
    | zero =>
      simp only [Walk.edges_cons, List.getElem_cons_succ, List.getElem_cons_zero]
      exact ⟨fun h ↦ absurd h hm2, fun ⟨m, hm⟩ ↦ by omega⟩
    | succ j =>
      have hj : j < q.edges.length := by
        simpa using Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
      simp only [Walk.edges_cons, List.getElem_cons_succ]
      rw [hq.2 j hj, Nat.even_add_one, Nat.even_add_one, not_not]

/-- Concatenating two $M$-alternating walks across a non-matching edge yields an $M$-alternating
walk. -/
lemma IsAlternatingWalk.append_cons {G : SimpleGraph V} {M : Set (Sym2 V)} {a b c d : V}
    {p : G.Walk a b} (hp : IsAlternatingWalk G M p) (h : G.Adj b c) (hm : s(b, c) ∉ M)
    {q : G.Walk c d} (hq : IsAlternatingWalk G M q) :
    IsAlternatingWalk G M (p.append (Walk.cons h q)) := by
  rw [isAlternatingWalk_iff_odd_length] at hp hq ⊢
  obtain ⟨kp, hkp⟩ := hp.1
  obtain ⟨kq, hkq⟩ := hq.1
  refine ⟨⟨kp + kq + 1, by simp [hkp, hkq]; omega⟩, fun i hi ↦ ?_⟩
  rw [Walk.edges_append, List.length_append, Walk.edges_cons, List.length_cons] at hi
  rcases lt_trichotomy i p.edges.length with hltp | heqp | hgtp
  · have hedge : (p.append (Walk.cons h q)).edges[i] = p.edges[i] := by
      simp [Walk.edges_append, List.getElem_append_left hltp]
    rw [hedge]
    exact hp.2 i hltp
  · have hedge : (p.append (Walk.cons h q)).edges[i] = s(b, c) := by
      simp [Walk.edges_append, heqp]
    rw [hedge, heqp, p.length_edges, hkp]
    exact ⟨fun hmem ↦ absurd hmem hm, fun ⟨m, hm'⟩ ↦ by omega⟩
  · have hge : p.edges.length ≤ i := Nat.le_of_lt hgtp
    have hj : i - (p.edges.length + 1) < q.edges.length := by omega
    have hgt_len : p.length < i := by rwa [← p.length_edges]
    have hsub : i - p.length = (i - (p.length + 1)) + 1 := by omega
    have hedge : (p.append (Walk.cons h q)).edges[i] = q.edges[i - (p.edges.length + 1)] := by
      simp [Walk.edges_append, List.getElem_append_right hge, p.length_edges, hsub]
    rw [hedge, hq.2 _ hj]
    have hsplit : i = (p.length + 1) + (i - (p.edges.length + 1)) := by
      rw [p.length_edges]; omega
    have hev : Even (p.length + 1) := ⟨kp + 1, by omega⟩
    conv_rhs => rw [hsplit, Nat.even_add]
    simp [hev]

/-- Taking an odd-length prefix of an $M$-alternating walk yields an $M$-alternating walk. -/
lemma IsAlternatingWalk.take_odd {G : SimpleGraph V} {M : Set (Sym2 V)} {x y : V}
    {p : G.Walk x y} (hp : IsAlternatingWalk G M p) {k : ℕ} (hkodd : Odd k) (hle : k ≤ p.length) :
    IsAlternatingWalk G M (p.take k) := by
  rw [isAlternatingWalk_iff_odd_length] at hp ⊢
  refine ⟨by simpa [Walk.take_length, Nat.min_eq_left hle] using hkodd, fun i hi ↦ ?_⟩
  rw [Walk.edges_take, List.length_take, p.length_edges, Nat.min_eq_left hle] at hi
  have hi_p : i < p.edges.length := by rw [Walk.length_edges]; exact lt_of_lt_of_le hi hle
  have hedge : (p.take k).edges[i] = p.edges[i] := by
    simp [Walk.edges_take, List.getElem_take]
  rw [hedge]
  exact hp.2 i hi_p

/-- Dropping an even number of edges (strictly less than `p.length`) from an $M$-alternating walk
yields an $M$-alternating walk. -/
lemma IsAlternatingWalk.drop_even {G : SimpleGraph V} {M : Set (Sym2 V)} {x y : V}
    {p : G.Walk x y} (hp : IsAlternatingWalk G M p) {m : ℕ} (hmev : Even m) (hlt : m < p.length) :
    IsAlternatingWalk G M (p.drop m) := by
  rw [isAlternatingWalk_iff_odd_length] at hp ⊢
  obtain ⟨kp, hkp⟩ := hp.1
  obtain ⟨km, hkm⟩ := hmev
  refine ⟨⟨kp - km, by simp [Walk.drop_length]; omega⟩, fun i hi ↦ ?_⟩
  rw [Walk.edges_drop, List.length_drop, p.length_edges] at hi
  have hi_p : m + i < p.edges.length := by rw [Walk.length_edges]; omega
  have hedge : (p.drop m).edges[i] = p.edges[m + i] := by
    simp [Walk.edges_drop, List.getElem_drop]
  rw [hedge, hp.2 (m + i) hi_p, hkm, Nat.even_add]
  simp

/-- The maximum length $\ell(M)$ of an $M$-alternating walk in `G`, in `ℕ∞`. -/
@[expose] noncomputable def alternatingLength (G : SimpleGraph V) (M : Set (Sym2 V)) : ℕ∞ :=
  ⨆ (x : V) (y : V) (p : G.Walk x y) (_ : IsAlternatingWalk G M p), (p.length : ℕ∞)

lemma alternatingLength_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    alternatingLength G M =
      ⨆ (x : V) (y : V) (p : G.Walk x y) (_ : IsAlternatingWalk G M p), (p.length : ℕ∞) := rfl

lemma length_le_alternatingLength {G : SimpleGraph V} {M : Set (Sym2 V)} {x y : V}
    {p : G.Walk x y} (hp : IsAlternatingWalk G M p) :
    (p.length : ℕ∞) ≤ alternatingLength G M :=
  le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le p (le_iSup_of_le hp le_rfl)))

lemma alternatingLength_le_iff {G : SimpleGraph V} {M : Set (Sym2 V)} {n : ℕ∞} :
    alternatingLength G M ≤ n ↔
      ∀ ⦃x y : V⦄ (p : G.Walk x y), IsAlternatingWalk G M p → (p.length : ℕ∞) ≤ n := by
  simp only [alternatingLength, iSup_le_iff]

@[simp]
lemma alternatingLength_empty (G : SimpleGraph V) : alternatingLength G ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  rw [alternatingLength_le_iff]
  intro x y p hp
  exact absurd hp.2.1 (Set.notMem_empty _)

@[simp]
lemma alternatingLength_singleton {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    alternatingLength G {e} = 1 := by
  refine le_antisymm ?_ ?_
  · rw [alternatingLength_le_iff]
    intro x y p hp
    rw [isAlternatingWalk_iff_odd_length] at hp
    by_contra! hgt
    have h1 : 1 < p.length := by exact_mod_cast hgt
    have h3 : 3 ≤ p.length := by obtain ⟨k, hk⟩ := hp.1; omega
    have hlen_e : p.edges.length = p.length := p.length_edges
    have he0 : p.edges[0]'(by omega) = e := by simpa using (hp.2 0 (by omega)).mpr Even.zero
    have he1 : p.edges[1]'(by omega) ≠ e := by
      simpa using (hp.2 1 (by omega)).not.mpr (by decide : ¬ Even 1)
    have he2 : p.edges[2]'(by omega) = e := by
      simpa using (hp.2 2 (by omega)).mpr (by decide : Even 2)
    have h0' : s(p.getVert 0, p.getVert 1) = e := by
      rw [← p.getElem_edges (i := 0) (by omega), he0]
    have h1' : s(p.getVert 1, p.getVert 2) ≠ e := by
      rw [← p.getElem_edges (i := 1) (by omega)]; exact he1
    have h2' : s(p.getVert 2, p.getVert 3) = e := by
      rw [← p.getElem_edges (i := 2) (by omega), he2]
    have hadj12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
    have hmem1 : p.getVert 1 ∈ e := h0' ▸ Sym2.mem_mk_right _ _
    have hmem2 : p.getVert 2 ∈ e := h2' ▸ Sym2.mem_mk_left _ _
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hmem1 with h1a | h1b <;>
        rcases Sym2.mem_iff.mp hmem2 with h2a | h2b
      · exact hadj12.ne (h1a.trans h2a.symm)
      · exact h1' (by rw [h1a, h2b])
      · exact h1' (by rw [h1b, h2a, Sym2.eq_swap])
      · exact hadj12.ne (h1b.trans h2b.symm)
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he
      simpa using length_le_alternatingLength (IsAlternatingWalk.toWalk hab (Set.mem_singleton _))

/-- The invariant $\alpha_t(G)$: the maximum cardinality of an ordered matching `M` of `G` with
`alternatingLength G M ≤ 2 * t - 1`. -/
@[expose]
noncomputable def orderedAlternatingNumber [Fintype V] (G : SimpleGraph V) (t : ℕ) : ℕ := by
  classical
  exact (G.matchingFinsets.filter fun (M : Finset (Sym2 V)) ↦
    IsOrderedMatching G (M : Set (Sym2 V)) ∧
      alternatingLength G (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞)).sup Finset.card

lemma orderedAlternatingNumber_def [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    orderedAlternatingNumber G t =
      by
        classical
        exact (G.matchingFinsets.filter fun (M : Finset (Sym2 V)) ↦
          IsOrderedMatching G (M : Set (Sym2 V)) ∧
            alternatingLength G (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞)).sup
          Finset.card := rfl

lemma le_orderedAlternatingNumber [Fintype V] {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)}
    (hM : IsOrderedMatching G (M : Set (Sym2 V)))
    (hlen : alternatingLength G (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞)) :
    M.card ≤ orderedAlternatingNumber G t := by
  classical
  rw [orderedAlternatingNumber_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨(G.mem_matchingFinsets M).mpr hM.isMatchingSet, hM, hlen⟩)

/-- Every finite graph `G` admits an ordered matching `M` with `alternatingLength G M ≤ 2 * t - 1`
attaining `orderedAlternatingNumber G t`. -/
theorem exists_isOrderedMatching_card_eq_orderedAlternatingNumber [Fintype V]
    (G : SimpleGraph V) (t : ℕ) :
    ∃ M : Finset (Sym2 V),
      IsOrderedMatching G (M : Set (Sym2 V)) ∧
        alternatingLength G (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞) ∧
          M.card = orderedAlternatingNumber G t := by
  classical
  let s := G.matchingFinsets.filter fun (M : Finset (Sym2 V)) ↦
    IsOrderedMatching G (M : Set (Sym2 V)) ∧
      alternatingLength G (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞)
  have hempty : ∅ ∈ s := Finset.mem_filter.mpr
    ⟨G.empty_mem_matchingFinsets, by simp, by simp⟩
  obtain ⟨M, hMs, hmax⟩ := s.exists_max_image Finset.card ⟨∅, hempty⟩
  have hM := Finset.mem_filter.mp hMs
  refine ⟨M, hM.2.1, hM.2.2, le_antisymm (Finset.le_sup (f := Finset.card) hMs) ?_⟩
  rw [orderedAlternatingNumber_def]
  exact Finset.sup_le fun N hN ↦ hmax N hN

lemma orderedAlternatingNumber_le_orderedMatchingNumber [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    orderedAlternatingNumber G t ≤ orderedMatchingNumber G := by
  obtain ⟨M, hM, _, hcard⟩ := exists_isOrderedMatching_card_eq_orderedAlternatingNumber G t
  rw [← hcard]; exact le_orderedMatchingNumber hM

lemma orderedAlternatingNumber_mono [Fintype V] (G : SimpleGraph V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    orderedAlternatingNumber G t₁ ≤ orderedAlternatingNumber G t₂ := by
  obtain ⟨M, hM, hlen, hcard⟩ := exists_isOrderedMatching_card_eq_orderedAlternatingNumber G t₁
  rw [← hcard]
  refine le_orderedAlternatingNumber hM (hlen.trans ?_)
  exact_mod_cast Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 ht) 1

lemma one_le_orderedAlternatingNumber_of_edgeSet_nonempty [Fintype V] {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) (hne : G.edgeSet.Nonempty) :
    1 ≤ orderedAlternatingNumber G t := by
  obtain ⟨e, he⟩ := hne
  have hcard : ({e} : Finset (Sym2 V)).card = 1 := Finset.card_singleton e
  rw [← hcard]
  refine le_orderedAlternatingNumber (by simpa using isOrderedMatching_singleton_iff.mpr he) ?_
  simp only [Finset.coe_singleton, alternatingLength_singleton he]
  exact_mod_cast (by omega : 1 ≤ 2 * t - 1)

/-- Twice the ordered matching number is at most `Fintype.card V`. -/
lemma two_mul_orderedMatchingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    2 * orderedMatchingNumber G ≤ Fintype.card V := by
  obtain ⟨M, ⟨r, P, hP⟩, hcard⟩ := exists_isOrderedMatching_card_eq_orderedMatchingNumber G
  have hcard_r : M.card = r := by
    rw [← P.card_edgeFinset]
    congr 1
    exact Finset.coe_injective (by rw [P.coe_edgeFinset, hP])
  rw [← hcard, hcard_r]
  let f : Fin r ⊕ Fin r ↪ V :=
    { toFun := Sum.elim P.u P.v
      inj' := fun a b hab ↦ by
        cases a with
        | inl i =>
            cases b with
            | inl j => exact congrArg Sum.inl (P.u_inj hab)
            | inr j => exact absurd hab (P.disjoint_uv i j)
        | inr i =>
            cases b with
            | inl j => exact absurd hab.symm (P.disjoint_uv j i)
            | inr j => exact congrArg Sum.inr (P.v_inj hab) }
  have hle := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_sum, Fintype.card_fin] at hle
  omega

/-- Whenever `G.edgeSet.Nonempty`, `1 + orderedAlternatingNumber G t ≤ Fintype.card V`, ensuring
that `Fintype.card V - 1 - orderedAlternatingNumber G t` never underflows in `ℕ`. -/
lemma one_add_orderedAlternatingNumber_le_card [Fintype V] {G : SimpleGraph V}
    (hne : G.edgeSet.Nonempty) (t : ℕ) :
    1 + orderedAlternatingNumber G t ≤ Fintype.card V := by
  have h2 := (Nat.mul_le_mul_left 2 (orderedAlternatingNumber_le_orderedMatchingNumber G t)).trans
    (two_mul_orderedMatchingNumber_le_card G)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ x y =>
      have hxy : x ≠ y := G.ne_of_adj he
      have hcard2 : 2 ≤ Fintype.card V := by
        classical
        calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
          _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card V := Finset.card_univ
      omega

end AlternatingWalks

end Papers.arxiv_2607_04231
