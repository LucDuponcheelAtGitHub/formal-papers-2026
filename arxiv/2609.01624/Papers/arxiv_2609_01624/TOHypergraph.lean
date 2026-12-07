module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Multiset.Dedup
public import TauCeti.Combinatorics.Digraph.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Totally Ordered Hypergraphs, Degrees, and Subhypergraphs

This module formalizes finite totally ordered hypergraphs (TO-hypergraphs), simplicity, reducedness,
regularity, positional and tiered vertex degrees, strict and cropped vertex-induced subhypergraphs,
edge-induced subhypergraphs, and bridges with directed and undirected graphs.

## Main declarations

- `Papers.arxiv_2609_01624.TOHypergraph`: finite totally ordered hypergraphs `(V, E)` whose
  hyperedges are duplicate-free lists of vertices of length at least `2` in a finite vertex set `V`.
- `Papers.arxiv_2609_01624.TOHypergraph.kEdges`, `Papers.arxiv_2609_01624.TOHypergraph.smax`,
  `Papers.arxiv_2609_01624.TOHypergraph.listNodupEquivEmbedding`,
  `Papers.arxiv_2609_01624.TOHypergraph.kEdgeEquivEmbedding`: `k`-edge multisets, maximum edge
  size, and equivalences between `k`-edges and injective maps `Fin k ↪ V` / `Fin k ↪ H.verts`.
- `Papers.arxiv_2609_01624.TOHypergraph.IsSimple`,
  `Papers.arxiv_2609_01624.TOHypergraph.IsReduced`,
  `Papers.arxiv_2609_01624.TOHypergraph.IsKRegular`: structural classes of TO-hypergraphs, with
  `IsReduced.isSimple` and `IsSimple.isReduced_of_isKRegular`.
- `Papers.arxiv_2609_01624.TOHypergraph.posDegree`,
  `Papers.arxiv_2609_01624.TOHypergraph.kDegree`,
  `Papers.arxiv_2609_01624.TOHypergraph.iDegree`,
  `Papers.arxiv_2609_01624.TOHypergraph.combinedDegree`: positional `k`-degree `d_i^k(v)`,
  `k`-degree `d^k(v)`, `I`-degree `d^I(v)`, combined degree, and handshaking identities.
- `Papers.arxiv_2609_01624.TOHypergraph.strictSubhypergraph`,
  `Papers.arxiv_2609_01624.TOHypergraph.croppedSubhypergraph`,
  `Papers.arxiv_2609_01624.TOHypergraph.croppedSimpleSubhypergraph`,
  `Papers.arxiv_2609_01624.TOHypergraph.edgeInducedSubhypergraph`,
  `Papers.arxiv_2609_01624.TOHypergraph.kTierSubhypergraph`,
  `Papers.arxiv_2609_01624.TOHypergraph.iTierSubhypergraph`: strict, cropped, cropped-simple,
  edge-induced, and tier-filtered subhypergraphs.
- `Papers.arxiv_2609_01624.TOHypergraph.ofDigraph`,
  `Papers.arxiv_2609_01624.TOHypergraph.ofSimpleGraph`: canonical embeddings of loopless digraphs
  and simple graphs as `2`-regular TO-hypergraphs preserving degrees and induced subgraphs.

## Source correspondence

- Section 2.1: Definitions 2.2–2.11 and Remarks 2.4–2.10.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01624

open scoped BigOperators

/-- A finite *totally ordered hypergraph* (TO-hypergraph) on ambient vertex type `V` consists of
a finite vertex set `verts` and a multiset `edges` of hyperedges, where each hyperedge is a
duplicate-free list of distinct elements of `verts` of length at least `2`. -/
@[ext]
structure TOHypergraph (V : Type*) where
  /-- The finite vertex set of the TO-hypergraph. -/
  verts : Finset V
  /-- The multiset of totally ordered hyperedges, represented as duplicate-free lists. -/
  edges : Multiset (List V)
  /-- Every hyperedge has pairwise distinct vertices. -/
  nodup : ∀ e ∈ edges, e.Nodup
  /-- Every hyperedge has size at least `2`. -/
  two_le_length : ∀ e ∈ edges, 2 ≤ e.length
  /-- Every vertex appearing in a hyperedge belongs to `verts`. -/
  subset_verts : ∀ e ∈ edges, ∀ v ∈ e, v ∈ verts

namespace TOHypergraph

section Basic

variable {V : Type*}

/-- The empty TO-hypergraph with no vertices and no hyperedges. -/
def empty : TOHypergraph V where
  verts := ∅
  edges := 0
  nodup _ h := False.elim (Multiset.notMem_zero _ h)
  two_le_length _ h := False.elim (Multiset.notMem_zero _ h)
  subset_verts _ h := False.elim (Multiset.notMem_zero _ h)

/-- Definitional unfolding of `TOHypergraph.empty`. -/
lemma empty_def :
    (empty : TOHypergraph V) =
      ⟨∅, 0, fun _ h ↦ False.elim (Multiset.notMem_zero _ h),
        fun _ h ↦ False.elim (Multiset.notMem_zero _ h),
        fun _ h ↦ False.elim (Multiset.notMem_zero _ h)⟩ := rfl

instance : Bot (TOHypergraph V) := ⟨empty⟩

instance : Inhabited (TOHypergraph V) := ⟨⊥⟩

@[simp, grind =]
lemma bot_verts : (⊥ : TOHypergraph V).verts = ∅ := rfl

@[simp, grind =]
lemma bot_edges : (⊥ : TOHypergraph V).edges = 0 := rfl

/-- Subhypergraph inclusion `H₁ ≤ H₂` (`H₁ ⊆ H₂`): vertex inclusion and multiset sub-inclusion
of hyperedges. -/
instance : LE (TOHypergraph V) where
  le H₁ H₂ := H₁.verts ⊆ H₂.verts ∧ H₁.edges ≤ H₂.edges

/-- Characterization of subhypergraph inclusion `H₁ ≤ H₂`. -/
lemma le_iff (H₁ H₂ : TOHypergraph V) :
    H₁ ≤ H₂ ↔ H₁.verts ⊆ H₂.verts ∧ H₁.edges ≤ H₂.edges := Iff.rfl

instance : PartialOrder (TOHypergraph V) where
  le_refl H := ⟨Finset.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm H₁ H₂ h₁₂ h₂₁ := by
    ext1
    · exact Finset.Subset.antisymm h₁₂.1 h₂₁.1
    · exact le_antisymm h₁₂.2 h₂₁.2

/-- The multiset of `k`-edges (hyperedges of size `k`) of `H`. -/
def kEdges (H : TOHypergraph V) (k : ℕ) : Multiset (List V) :=
  H.edges.filter fun e ↦ e.length = k

/-- Definitional unfolding of `TOHypergraph.kEdges`. -/
lemma kEdges_def (H : TOHypergraph V) (k : ℕ) :
    H.kEdges k = H.edges.filter fun e ↦ e.length = k := rfl

@[simp, grind =]
lemma mem_kEdges {H : TOHypergraph V} {k : ℕ} {e : List V} :
    e ∈ H.kEdges k ↔ e ∈ H.edges ∧ e.length = k := by
  simp [kEdges_def]

@[simp, grind =]
lemma kEdges_bot (k : ℕ) : (⊥ : TOHypergraph V).kEdges k = 0 := by
  simp [kEdges_def]

lemma kEdges_zero (H : TOHypergraph V) : H.kEdges 0 = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro e he
  rw [mem_kEdges] at he
  have hlen := H.two_le_length e he.1
  omega

lemma kEdges_one (H : TOHypergraph V) : H.kEdges 1 = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro e he
  rw [mem_kEdges] at he
  have hlen := H.two_le_length e he.1
  omega

/-- The largest size of a hyperedge in `H` (`0` when `H` has no hyperedges). -/
def smax (H : TOHypergraph V) : ℕ :=
  (H.edges.map List.length).sup

/-- Definitional unfolding of `TOHypergraph.smax`. -/
lemma smax_def (H : TOHypergraph V) :
    H.smax = (H.edges.map List.length).sup := rfl

@[simp, grind =]
lemma smax_bot : (⊥ : TOHypergraph V).smax = 0 := by
  simp [smax_def]

lemma length_le_smax {H : TOHypergraph V} {e : List V} (he : e ∈ H.edges) :
    e.length ≤ H.smax := by
  rw [smax_def]
  exact Multiset.le_sup (Multiset.mem_map_of_mem List.length he)

lemma kEdges_eq_zero_of_smax_lt {H : TOHypergraph V} {k : ℕ} (hk : H.smax < k) :
    H.kEdges k = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro e he
  rw [mem_kEdges] at he
  have hle := length_le_smax he.1
  omega

lemma two_le_smax_of_edges_ne_zero {H : TOHypergraph V} (hE : H.edges ≠ 0) :
    2 ≤ H.smax := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hE
  exact (H.two_le_length e he).trans (length_le_smax he)

/-- Equivalence between duplicate-free lists of length `k` over `V` and injective maps
`Fin k ↪ V`. -/
def listNodupEquivEmbedding (V : Type*) (k : ℕ) :
    {e : List V // e.Nodup ∧ e.length = k} ≃ (Fin k ↪ V) where
  toFun e :=
    ⟨fun i ↦ e.1[i.1]'(by omega), fun i j hij ↦ by
      ext
      exact (List.Nodup.getElem_inj_iff e.2.1).mp hij⟩
  invFun f :=
    ⟨List.ofFn f, List.nodup_ofFn.mpr f.injective, List.length_ofFn⟩
  left_inv e := by
    rcases e with ⟨l, hnod, rfl⟩
    ext1
    exact List.ofFn_getElem
  right_inv f := by
    ext i
    simp

@[simp]
lemma listNodupEquivEmbedding_apply {V : Type*} {k : ℕ}
    (e : {e : List V // e.Nodup ∧ e.length = k}) (i : Fin k) :
    listNodupEquivEmbedding V k e i = e.1[i.1]'(by omega) := rfl

@[simp]
lemma listNodupEquivEmbedding_symm_apply {V : Type*} {k : ℕ} (f : Fin k ↪ V) :
    (listNodupEquivEmbedding V k).symm f =
      ⟨List.ofFn f, List.nodup_ofFn.mpr f.injective, List.length_ofFn⟩ :=
  Subtype.ext rfl

/-- Equivalence between duplicate-free `k`-tuples of vertices in `H.verts` and injective maps
`Fin k ↪ H.verts`. -/
def kEdgeEquivEmbedding (H : TOHypergraph V) (k : ℕ) :
    {e : List V // e.Nodup ∧ e.length = k ∧ ∀ v ∈ e, v ∈ H.verts} ≃ (Fin k ↪ H.verts) where
  toFun e :=
    ⟨fun i ↦ ⟨e.1[i.1]'(by omega), e.2.2.2 _ (List.getElem_mem _)⟩, fun i j hij ↦ by
      ext
      exact (List.Nodup.getElem_inj_iff e.2.1).mp (Subtype.ext_iff.mp hij)⟩
  invFun f :=
    ⟨List.ofFn (fun i ↦ (f i).1),
      List.nodup_ofFn.mpr (Subtype.val_injective.comp f.injective), List.length_ofFn,
      fun v hv ↦ by
        rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
        exact (f i).2⟩
  left_inv e := by
    rcases e with ⟨l, hnod, rfl, hsub⟩
    ext1
    exact List.ofFn_getElem
  right_inv f := by
    ext i
    simp

end Basic

/-! ### Structural properties: simple, reduced, and `k`-regular TO-hypergraphs -/

section Classes

variable {V : Type*}

/-- A TO-hypergraph is *simple* if it has no repeated hyperedges (its multiset of hyperedges is a
set). -/
def IsSimple (H : TOHypergraph V) : Prop :=
  H.edges.Nodup

/-- Definitional unfolding of `TOHypergraph.IsSimple`. -/
lemma isSimple_def (H : TOHypergraph V) : H.IsSimple ↔ H.edges.Nodup := Iff.rfl

/-- A TO-hypergraph is *reduced* if it is simple and no hyperedge is an ordered subedge
(`List.Sublist`) of another distinct hyperedge. -/
def IsReduced (H : TOHypergraph V) : Prop :=
  H.IsSimple ∧ ∀ ⦃e₁ e₂ : List V⦄, e₁ ∈ H.edges → e₂ ∈ H.edges → List.Sublist e₁ e₂ → e₁ = e₂

/-- Definitional unfolding of `TOHypergraph.IsReduced`. -/
lemma isReduced_def (H : TOHypergraph V) :
    H.IsReduced ↔
      H.IsSimple ∧
        ∀ ⦃e₁ e₂ : List V⦄, e₁ ∈ H.edges → e₂ ∈ H.edges → List.Sublist e₁ e₂ → e₁ = e₂ :=
  Iff.rfl

/-- A TO-hypergraph is *`k`-regular* if all of its hyperedges have size `k`. -/
def IsKRegular (H : TOHypergraph V) (k : ℕ) : Prop :=
  ∀ e ∈ H.edges, e.length = k

/-- Definitional unfolding of `TOHypergraph.IsKRegular`. -/
lemma isKRegular_def (H : TOHypergraph V) (k : ℕ) :
    H.IsKRegular k ↔ ∀ e ∈ H.edges, e.length = k := Iff.rfl

/-- Every reduced TO-hypergraph is simple. -/
theorem IsReduced.isSimple {H : TOHypergraph V} (h : H.IsReduced) : H.IsSimple :=
  h.1

/-- Every simple `k`-regular TO-hypergraph is reduced. -/
theorem IsSimple.isReduced_of_isKRegular {H : TOHypergraph V} {k : ℕ}
    (hs : H.IsSimple) (hk : H.IsKRegular k) : H.IsReduced := by
  refine ⟨hs, fun e₁ e₂ he₁ he₂ hsub ↦ ?_⟩
  exact hsub.eq_of_length ((hk e₁ he₁).trans (hk e₂ he₂).symm)

/-- Separation witness showing that a simple TO-hypergraph need not be reduced, and a non-simple
`k`-regular TO-hypergraph need not be simple or reduced. -/
theorem exists_simple_not_reduced_and_kRegular_not_simple :
    (∃ H : TOHypergraph (Fin 3), H.IsSimple ∧ ¬ H.IsReduced) ∧
    (∃ H : TOHypergraph (Fin 2), H.IsKRegular 2 ∧ ¬ H.IsSimple) := by
  let H₁ : TOHypergraph (Fin 3) :=
    { verts := Finset.univ
      edges := {[0, 1], [0, 1, 2]}
      nodup := by decide
      two_le_length := by decide
      subset_verts := fun _ _ v _ ↦ Finset.mem_univ v }
  let H₂ : TOHypergraph (Fin 2) :=
    { verts := Finset.univ
      edges := {[0, 1], [0, 1]}
      nodup := by decide
      two_le_length := by decide
      subset_verts := fun _ _ v _ ↦ Finset.mem_univ v }
  refine ⟨⟨H₁, ?_, ?_⟩, ⟨H₂, fun e he ↦ ?_, ?_⟩⟩
  · rw [isSimple_def]
    change ({[0, 1], [0, 1, 2]} : Multiset (List (Fin 3))).Nodup
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons]
    simp
  · intro hred
    have h1 : ([0, 1] : List (Fin 3)) ∈ H₁.edges := by simp [H₁]
    have h2 : ([0, 1, 2] : List (Fin 3)) ∈ H₁.edges := by simp [H₁]
    have hsub : List.Sublist ([0, 1] : List (Fin 3)) [0, 1, 2] := by decide
    have heq := hred.2 h1 h2 hsub
    simp at heq
  · simp only [H₂, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl
  · rw [isSimple_def]
    change ¬ ({[0, 1], [0, 1]} : Multiset (List (Fin 2))).Nodup
    simp

end Classes

/-! ### Positional, tiered, and combined vertex degrees -/

section Degrees

variable {V : Type*} [DecidableEq V]

/-- The *`k`-degree of `v` in position `i`* (`1 ≤ i ≤ k`), denoted `d_i^k(v)`, is the number of
`k`-edges of `H` containing `v` at `1`-based position `i` (`0` if `i = 0` or `k < i`). -/
def posDegree (H : TOHypergraph V) (k i : ℕ) (v : V) : ℕ :=
  if 1 ≤ i ∧ i ≤ k then
    ((H.kEdges k).filter fun e ↦
      ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v).card
  else 0

/-- Definitional unfolding of `TOHypergraph.posDegree`. -/
lemma posDegree_def (H : TOHypergraph V) (k i : ℕ) (v : V) :
    posDegree H k i v =
      if 1 ≤ i ∧ i ≤ k then
        ((H.kEdges k).filter fun e ↦
          ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v).card
      else 0 := rfl

lemma posDegree_eq_zero_of_notMem {H : TOHypergraph V} {k i : ℕ} {v : V}
    (hv : v ∉ H.verts) : posDegree H k i v = 0 := by
  rw [posDegree_def]
  split_ifs
  · rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
    intro e he
    rw [Multiset.mem_filter, mem_kEdges] at he
    rcases he with ⟨⟨heH, _⟩, _, _, rfl⟩
    exact hv (H.subset_verts e heH _ (List.getElem_mem _))
  · rfl

/-- The *`k`-degree* `d^k(v)` of a vertex `v`, counting the number of `k`-edges of `H` containing
`v` (with multiplicity). -/
def kDegree (H : TOHypergraph V) (k : ℕ) (v : V) : ℕ :=
  ((H.kEdges k).filter fun e ↦ v ∈ e).card

/-- Definitional unfolding of `TOHypergraph.kDegree`. -/
lemma kDegree_def (H : TOHypergraph V) (k : ℕ) (v : V) :
    kDegree H k v = ((H.kEdges k).filter fun e ↦ v ∈ e).card := rfl

lemma kDegree_eq_zero_of_notMem {H : TOHypergraph V} {k : ℕ} {v : V}
    (hv : v ∉ H.verts) : kDegree H k v = 0 := by
  rw [kDegree_def, Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro e he
  rw [Multiset.mem_filter, mem_kEdges] at he
  exact hv (H.subset_verts e he.1.1 v he.2)

private lemma card_singleton_filter_pos (e : List V) (hnodup : e.Nodup) (k : ℕ) (v : V) :
    (if v ∈ e ∧ e.length = k then (1 : ℕ) else 0) =
      ∑ i ∈ Finset.Icc 1 k,
        if ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v then 1 else 0 := by
  by_cases hve : v ∈ e
  · by_cases hlen : e.length = k
    · rw [ite_eq_left ⟨hve, hlen⟩]
      have hidx : e.idxOf v < e.length := List.idxOf_lt_length_iff.mpr hve
      have hget : e[e.idxOf v]'hidx = v := List.getElem_idxOf hidx
      have hi_mem : e.idxOf v + 1 ∈ Finset.Icc 1 k :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcongr : ∀ j ∈ Finset.Icc 1 k,
          (if ∃ hlt : j - 1 < e.length, e.length = k ∧ e[j - 1]'hlt = v
            then (1 : ℕ) else 0) =
            if j = e.idxOf v + 1 then 1 else 0 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        by_cases hjeq : j = e.idxOf v + 1
        · subst hjeq
          have h1 : ∃ hlt : e.idxOf v + 1 - 1 < e.length,
              e.length = k ∧ e[e.idxOf v + 1 - 1]'hlt = v :=
            ⟨by omega, hlen, by simp [hget]⟩
          rw [ite_eq_left h1, ite_eq_left rfl]
        · have hnot : ¬ ∃ hlt : j - 1 < e.length, e.length = k ∧ e[j - 1]'hlt = v := by
            rintro ⟨_, _, hjv⟩
            have hinj := (List.Nodup.getElem_inj_iff hnodup).mp (hjv.trans hget.symm)
            omega
          rw [ite_eq_right hnot, ite_eq_right hjeq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (Finset.Icc 1 k) (e.idxOf v + 1)
        (fun _ ↦ (1 : ℕ)), ite_eq_left hi_mem]
    · rw [ite_eq_right (fun h ↦ hlen h.2)]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ hlen h.2.1)
  · rw [ite_eq_right (fun h ↦ hve h.1)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right ?_
    rintro ⟨hlt, _, rfl⟩
    exact hve (List.getElem_mem hlt)

private lemma card_filter_eq_sum_ite {α : Type*} (s : Multiset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card = (s.map fun a ↦ if p a then (1 : ℕ) else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : p a
    · simp [ha, ih, add_comm]
    · simp [ha, ih]

private lemma sum_multiset_map_sum {α β : Type*} (s : Multiset α) (I : Finset β)
    (f : α → β → ℕ) :
    (s.map fun a ↦ ∑ i ∈ I, f a i).sum = ∑ i ∈ I, (s.map fun a ↦ f a i).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Finset.sum_add_distrib]

/-- Because every hyperedge has distinct vertices, a vertex belongs to a `k`-edge `e` iff it
appears at a unique `1`-based position `i ∈ Icc 1 k`; hence `d^k(v) = ∑ i ∈ Icc 1 k, d_i^k(v)`. -/
theorem kDegree_eq_sum_posDegree (H : TOHypergraph V) (k : ℕ) (v : V) :
    kDegree H k v = ∑ i ∈ Finset.Icc 1 k, posDegree H k i v := by
  rw [kDegree_def, card_filter_eq_sum_ite]
  have h1 :
      ((H.kEdges k).map fun e ↦ if v ∈ e then (1 : ℕ) else 0).sum =
        ((H.kEdges k).map fun e ↦
          ∑ i ∈ Finset.Icc 1 k,
            if ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v
              then (1 : ℕ) else 0).sum := by
    congr 1
    refine Multiset.map_congr rfl fun e he ↦ ?_
    rw [mem_kEdges] at he
    have hcard := card_singleton_filter_pos e (H.nodup e he.1) k v
    simpa [he.2] using hcard
  rw [h1, sum_multiset_map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [posDegree_def, ite_eq_left hi, card_filter_eq_sum_ite]

lemma posDegree_le_kDegree (H : TOHypergraph V) (k i : ℕ) (v : V) :
    posDegree H k i v ≤ kDegree H k v := by
  rw [kDegree_eq_sum_posDegree]
  by_cases hi : 1 ≤ i ∧ i ≤ k
  · exact Finset.single_le_sum (f := fun j ↦ posDegree H k j v)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr hi)
  · rw [posDegree_def, ite_eq_right hi]
    exact Nat.zero_le _

/-- Handshaking identity for positional `k`-degrees: for `1 ≤ i ≤ k`, summing `d_i^k(v)` over
all vertices `v ∈ H.verts` yields the number of `k`-edges of `H`. -/
theorem sum_posDegree_eq_card_kEdges (H : TOHypergraph V) {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∑ v ∈ H.verts, posDegree H k i v = (H.kEdges k).card := by
  have hi : 1 ≤ i ∧ i ≤ k := ⟨hi1, hik⟩
  simp_rw [posDegree_def, ite_eq_left hi, card_filter_eq_sum_ite]
  rw [← sum_multiset_map_sum]
  have hcongr : ∀ e ∈ H.kEdges k,
      (∑ v ∈ H.verts,
        if ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v
          then (1 : ℕ) else 0) = 1 := by
    intro e he
    rw [mem_kEdges] at he
    have hlt : i - 1 < e.length := by omega
    let u := e[i - 1]'hlt
    have hu : u ∈ H.verts := H.subset_verts e he.1 u (List.getElem_mem _)
    have hite : ∀ v ∈ H.verts,
        (if ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v
          then (1 : ℕ) else 0) =
          if v = u then 1 else 0 := by
      intro v _
      by_cases hvu : v = u
      · subst hvu
        rw [ite_eq_left ⟨hlt, he.2, rfl⟩, ite_eq_left rfl]
      · rw [ite_eq_right (fun ⟨_, _, h⟩ ↦ hvu h.symm), ite_eq_right hvu]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' H.verts u (fun _ ↦ (1 : ℕ)),
      ite_eq_left hu]
  have hmap :
      ((H.kEdges k).map fun e ↦
        ∑ v ∈ H.verts,
          if ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v
            then (1 : ℕ) else 0) =
        (H.kEdges k).map fun _ ↦ (1 : ℕ) :=
    Multiset.map_congr rfl hcongr
  rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]

/-- Handshaking identity for `k`-degrees: summing `d^k(v)` over `v ∈ H.verts` equals
`k * |E^k(H)|` (valid for all `k ≥ 2`, and also for `k = 0, 1` since `E^0 = E^1 = 0`). -/
theorem sum_kDegree_eq_mul_card_kEdges (H : TOHypergraph V) (k : ℕ) :
    ∑ v ∈ H.verts, kDegree H k v = k * (H.kEdges k).card := by
  simp_rw [kDegree_eq_sum_posDegree]
  rw [Finset.sum_comm]
  have hcongr : ∀ i ∈ Finset.Icc 1 k,
      ∑ v ∈ H.verts, posDegree H k i v = (H.kEdges k).card := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact sum_posDegree_eq_card_kEdges H hi.1 hi.2
  have hk : k + 1 - 1 = k := by omega
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, hk, smul_eq_mul]

/-- The *`I`-degree* `d^I(v)` of a vertex `v` for a finite set of edge sizes `I`, counting all
hyperedges containing `v` whose size belongs to `I`. -/
def iDegree (H : TOHypergraph V) (I : Finset ℕ) (v : V) : ℕ :=
  ∑ i ∈ I, kDegree H i v

/-- Definitional unfolding of `TOHypergraph.iDegree`. -/
lemma iDegree_def (H : TOHypergraph V) (I : Finset ℕ) (v : V) :
    iDegree H I v = ∑ i ∈ I, kDegree H i v := rfl

lemma iDegree_eq_zero_of_notMem {H : TOHypergraph V} {I : Finset ℕ} {v : V}
    (hv : v ∉ H.verts) : iDegree H I v = 0 := by
  rw [iDegree_def]
  exact Finset.sum_eq_zero fun i _ ↦ kDegree_eq_zero_of_notMem hv

lemma iDegree_eq_card_filter (H : TOHypergraph V) (I : Finset ℕ) (v : V) :
    iDegree H I v = (H.edges.filter fun e ↦ e.length ∈ I ∧ v ∈ e).card := by
  rw [iDegree_def]
  simp_rw [kDegree_def, kEdges_def, Multiset.filter_filter, card_filter_eq_sum_ite]
  rw [← sum_multiset_map_sum]
  congr 1
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  by_cases hve : v ∈ e
  · by_cases heI : e.length ∈ I
    · have hite : ∀ i ∈ I,
          (if v ∈ e ∧ e.length = i then (1 : ℕ) else 0) =
            if i = e.length then 1 else 0 := by
        intro i _
        by_cases hi : i = e.length
        · subst hi
          simp [hve]
        · rw [ite_eq_right (fun (h : v ∈ e ∧ e.length = i) ↦ hi h.2.symm), ite_eq_right hi]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' I e.length (fun _ ↦ (1 : ℕ)),
        ite_eq_left heI, ite_eq_left ⟨heI, hve⟩]
    · rw [ite_eq_right (fun (h : e.length ∈ I ∧ v ∈ e) ↦ heI h.1)]
      have h0 : (∑ i ∈ I, if v ∈ e ∧ e.length = i then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          ite_eq_right fun (h : v ∈ e ∧ e.length = i) ↦ heI (h.2 ▸ hi)
      exact h0
  · rw [ite_eq_right (fun (h : e.length ∈ I ∧ v ∈ e) ↦ hve h.2)]
    have h0 : (∑ i ∈ I, if v ∈ e ∧ e.length = i then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        ite_eq_right fun (h : v ∈ e ∧ e.length = i) ↦ hve h.1
    exact h0

/-- Handshaking identity for `I`-degrees: summing `d^I(v)` over `v ∈ H.verts` equals
`∑ i ∈ I, i * |E^i(H)|`. -/
theorem sum_iDegree_eq (H : TOHypergraph V) (I : Finset ℕ) :
    ∑ v ∈ H.verts, iDegree H I v = ∑ i ∈ I, i * (H.kEdges i).card := by
  simp_rw [iDegree_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_kDegree_eq_mul_card_kEdges H i

/-- The *combined degree* `d(v)` of a vertex `v`, equal to its `I`-degree for all possible edge
sizes `I = Finset.Icc 2 H.smax`. -/
def combinedDegree (H : TOHypergraph V) (v : V) : ℕ :=
  iDegree H (Finset.Icc 2 H.smax) v

/-- Definitional unfolding of `TOHypergraph.combinedDegree`. -/
lemma combinedDegree_def (H : TOHypergraph V) (v : V) :
    combinedDegree H v = iDegree H (Finset.Icc 2 H.smax) v := rfl

lemma combinedDegree_eq_card_filter (H : TOHypergraph V) (v : V) :
    combinedDegree H v = (H.edges.filter fun e ↦ v ∈ e).card := by
  rw [combinedDegree_def, iDegree_eq_card_filter]
  congr 1
  refine Multiset.filter_congr fun e he ↦ ?_
  have h1 := H.two_le_length e he
  have h2 := length_le_smax he
  simp [Finset.mem_Icc, h1, h2]

/-- Handshaking identity for combined degrees: summing `d(v)` over `v ∈ H.verts` equals the
sum of all hyperedge sizes. -/
theorem sum_combinedDegree_eq (H : TOHypergraph V) :
    ∑ v ∈ H.verts, combinedDegree H v = (H.edges.map List.length).sum := by
  simp_rw [combinedDegree_eq_card_filter, card_filter_eq_sum_ite]
  rw [← sum_multiset_map_sum]
  congr 1
  refine Multiset.map_congr rfl fun e he ↦ ?_
  have hcongr : ∀ v ∈ H.verts, (if v ∈ e then (1 : ℕ) else 0) = if v ∈ e.toFinset then 1 else 0 :=
    fun _ _ ↦ by simp
  rw [Finset.sum_congr rfl hcongr, ← Finset.card_filter]
  have hsub : H.verts.filter (· ∈ e.toFinset) = e.toFinset := by
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
    exact H.subset_verts e he v
  rw [hsub, List.toFinset_card_of_nodup (H.nodup e he)]

/-- The positional `k`-degree sequence `d_i^k(H) = (d_i^k(v))_{v ∈ H.verts}`. -/
def posDegreeSeq (H : TOHypergraph V) (k i : ℕ) : H.verts → ℕ :=
  fun v ↦ posDegree H k i v.1

/-- The `k`-degree sequence `d^k(H) = (d^k(v))_{v ∈ H.verts}`. -/
def kDegreeSeq (H : TOHypergraph V) (k : ℕ) : H.verts → ℕ :=
  fun v ↦ kDegree H k v.1

/-- The `I`-degree sequence `d^I(H) = (d^I(v))_{v ∈ H.verts}`. -/
def iDegreeSeq (H : TOHypergraph V) (I : Finset ℕ) : H.verts → ℕ :=
  fun v ↦ iDegree H I v.1

/-- The combined degree sequence `d(H) = (d(v))_{v ∈ H.verts}`. -/
def combinedDegreeSeq (H : TOHypergraph V) : H.verts → ℕ :=
  fun v ↦ combinedDegree H v.1

end Degrees

/-! ### Vertex-induced and edge-induced subhypergraphs -/

section Subhypergraphs

variable {V : Type*} [DecidableEq V]

/-- The *strict subhypergraph* `H|_W^s` induced by a vertex subset `W`, retaining only those
hyperedges of `H` whose vertices all belong to `W`. -/
def strictSubhypergraph (H : TOHypergraph V) (W : Finset V) : TOHypergraph V where
  verts := H.verts ∩ W
  edges := H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W
  nodup e he := H.nodup e (Multiset.mem_of_mem_filter he)
  two_le_length e he := H.two_le_length e (Multiset.mem_of_mem_filter he)
  subset_verts e he v hv := by
    rw [Multiset.mem_filter] at he
    exact Finset.mem_inter.mpr ⟨H.subset_verts e he.1 v hv, he.2 v hv⟩

/-- Definitional unfolding of `TOHypergraph.strictSubhypergraph`. -/
lemma strictSubhypergraph_def (H : TOHypergraph V) (W : Finset V) :
    strictSubhypergraph H W =
      ⟨H.verts ∩ W, H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W,
        fun e he ↦ H.nodup e (Multiset.mem_of_mem_filter he),
        fun e he ↦ H.two_le_length e (Multiset.mem_of_mem_filter he),
        fun e he v hv ↦ by
          rw [Multiset.mem_filter] at he
          exact Finset.mem_inter.mpr ⟨H.subset_verts e he.1 v hv, he.2 v hv⟩⟩ := rfl

@[simp, grind =]
lemma strictSubhypergraph_verts (H : TOHypergraph V) (W : Finset V) :
    (strictSubhypergraph H W).verts = H.verts ∩ W := rfl

lemma strictSubhypergraph_verts_of_subset {H : TOHypergraph V} {W : Finset V}
    (hW : W ⊆ H.verts) : (strictSubhypergraph H W).verts = W :=
  Finset.inter_eq_right.mpr hW

@[simp, grind =]
lemma mem_strictSubhypergraph_edges {H : TOHypergraph V} {W : Finset V} {e : List V} :
    e ∈ (strictSubhypergraph H W).edges ↔ e ∈ H.edges ∧ ∀ v ∈ e, v ∈ W := by
  simp [strictSubhypergraph]

theorem strictSubhypergraph_le (H : TOHypergraph V) (W : Finset V) :
    strictSubhypergraph H W ≤ H :=
  ⟨Finset.inter_subset_left, Multiset.filter_le _ _⟩

theorem IsSimple.strictSubhypergraph {H : TOHypergraph V} (h : H.IsSimple) (W : Finset V) :
    (strictSubhypergraph H W).IsSimple :=
  h.filter _

theorem IsReduced.strictSubhypergraph {H : TOHypergraph V} (h : H.IsReduced) (W : Finset V) :
    (strictSubhypergraph H W).IsReduced :=
  ⟨h.isSimple.strictSubhypergraph W, fun _ _ h₁ h₂ hsub ↦
    h.2 (Multiset.mem_of_mem_filter h₁) (Multiset.mem_of_mem_filter h₂) hsub⟩

theorem IsKRegular.strictSubhypergraph {H : TOHypergraph V} {k : ℕ} (h : H.IsKRegular k)
    (W : Finset V) : (strictSubhypergraph H W).IsKRegular k :=
  fun e he ↦ h e (Multiset.mem_of_mem_filter he)

/-- The *cropped subhypergraph* `H|_W^c` induced by a vertex subset `W`, obtained by filtering each
hyperedge of `H` to its vertices in `W` and keeping resulting lists of length at least `2` with
multiplicity. -/
def croppedSubhypergraph (H : TOHypergraph V) (W : Finset V) : TOHypergraph V where
  verts := H.verts ∩ W
  edges := (H.edges.map fun e ↦ e.filter (· ∈ W)).filter fun e ↦ 2 ≤ e.length
  nodup e he := by
    rw [Multiset.mem_filter, Multiset.mem_map] at he
    rcases he with ⟨⟨e₀, he₀, rfl⟩, _⟩
    exact (H.nodup e₀ he₀).filter _
  two_le_length e he := (Multiset.mem_filter.mp he).2
  subset_verts e he v hv := by
    rw [Multiset.mem_filter, Multiset.mem_map] at he
    rcases he with ⟨⟨e₀, he₀, rfl⟩, _⟩
    rw [List.mem_filter] at hv
    exact Finset.mem_inter.mpr ⟨H.subset_verts e₀ he₀ v hv.1, by simpa using hv.2⟩

/-- Definitional edge multiset of `TOHypergraph.croppedSubhypergraph`. -/
@[simp, grind =]
lemma croppedSubhypergraph_edges (H : TOHypergraph V) (W : Finset V) :
    (croppedSubhypergraph H W).edges =
      (H.edges.map fun e ↦ e.filter (· ∈ W)).filter fun e ↦ 2 ≤ e.length := rfl

@[simp, grind =]
lemma croppedSubhypergraph_verts (H : TOHypergraph V) (W : Finset V) :
    (croppedSubhypergraph H W).verts = H.verts ∩ W := rfl

lemma croppedSubhypergraph_verts_of_subset {H : TOHypergraph V} {W : Finset V}
    (hW : W ⊆ H.verts) : (croppedSubhypergraph H W).verts = W :=
  Finset.inter_eq_right.mpr hW

lemma mem_croppedSubhypergraph_edges {H : TOHypergraph V} {W : Finset V} {e : List V} :
    e ∈ (croppedSubhypergraph H W).edges ↔
      2 ≤ e.length ∧ ∃ e₀ ∈ H.edges, e₀.filter (· ∈ W) = e := by
  simp [croppedSubhypergraph, and_comm]

/-- Every hyperedge of the strict induced subhypergraph `H|_W^s` also belongs (with at least its
multiplicity) to the cropped induced subhypergraph `H|_W^c`. -/
theorem strictSubhypergraph_le_croppedSubhypergraph (H : TOHypergraph V) (W : Finset V) :
    strictSubhypergraph H W ≤ croppedSubhypergraph H W := by
  refine ⟨Finset.Subset.rfl, ?_⟩
  change (H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W) ≤
    (H.edges.map fun e ↦ e.filter (· ∈ W)).filter fun e ↦ 2 ≤ e.length
  have hmap :
      ((H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W).map fun e ↦ e.filter (· ∈ W)) =
        H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W := by
    conv_rhs => rw [← Multiset.map_id (H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W)]
    refine Multiset.map_congr rfl fun e he ↦ ?_
    exact List.filter_eq_self.mpr fun v hv ↦ by
      simpa using (Multiset.mem_filter.mp he).2 v hv
  have h1 :
      (H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W) =
        ((H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W).map fun e ↦ e.filter (· ∈ W)).filter
          fun e ↦ 2 ≤ e.length := by
    rw [hmap]
    symm
    rw [Multiset.filter_eq_self]
    intro e he
    exact H.two_le_length e (Multiset.mem_of_mem_filter he)
  rw [h1]
  exact Multiset.filter_le_filter _ (Multiset.map_le_map (Multiset.filter_le _ _))

/-- On a `2`-regular TO-hypergraph (such as a graph or digraph), the cropped and strict induced
subhypergraphs coincide. -/
theorem croppedSubhypergraph_eq_strictSubhypergraph_of_isKRegular_two {H : TOHypergraph V}
    (hk : H.IsKRegular 2) (W : Finset V) :
    croppedSubhypergraph H W = strictSubhypergraph H W := by
  ext1
  · rfl
  · change ((H.edges.map fun e ↦ e.filter (· ∈ W)).filter fun e ↦ 2 ≤ e.length) =
      H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W
    have hfilter_eq : ∀ E : Multiset (List V), (∀ e ∈ E, e.length = 2) →
        ((E.map fun e ↦ e.filter (· ∈ W)).filter fun e ↦ 2 ≤ e.length) =
          ((E.filter fun e ↦ ∀ v ∈ e, v ∈ W).map fun e ↦ e.filter (· ∈ W)) := by
      intro E
      induction E using Multiset.induction_on with
      | empty =>
        intro _
        simp
      | @cons e s ih =>
        intro hkE
        have hlen : e.length = 2 := hkE e (Multiset.mem_cons_self _ _)
        have ih' := ih fun e' he' ↦ hkE e' (Multiset.mem_cons_of_mem he')
        by_cases hall : ∀ v ∈ e, v ∈ W
        · have heq : e.filter (· ∈ W) = e :=
            List.filter_eq_self.mpr fun v hv ↦ by simpa using hall v hv
          have h2 : 2 ≤ e.length := by omega
          simp only [Multiset.map_cons, Multiset.filter_cons, ite_eq_left hall, heq,
            ite_eq_left h2]
          rw [Multiset.map_add, Multiset.map_singleton, heq, ih']
        · have hlt : (e.filter (· ∈ W)).length < e.length := by
            by_contra! hge
            have heq := List.filter_sublist.eq_of_length
              (le_antisymm (List.length_filter_le _ _) hge)
            refine hall fun v hv ↦ ?_
            rw [← heq] at hv
            exact of_decide_eq_true (List.mem_filter.mp hv).2
          have hnot2 : ¬ 2 ≤ (e.filter (· ∈ W)).length := by omega
          simp only [Multiset.map_cons, Multiset.filter_cons, ite_eq_right hnot2,
            ite_eq_right hall, Multiset.zero_add, ih']
    rw [hfilter_eq H.edges hk]
    conv_rhs => rw [← Multiset.map_id (H.edges.filter fun e ↦ ∀ v ∈ e, v ∈ W)]
    refine Multiset.map_congr rfl fun e he ↦ ?_
    exact List.filter_eq_self.mpr fun v hv ↦ by
      simpa using (Multiset.mem_filter.mp he).2 v hv

/-- The *cropped simple subhypergraph* `H|_W^{cs}` induced by a vertex subset `W`, obtained from
`H|_W^c` by deduplicating its multiset of hyperedges. -/
def croppedSimpleSubhypergraph (H : TOHypergraph V) (W : Finset V) : TOHypergraph V where
  verts := H.verts ∩ W
  edges := (croppedSubhypergraph H W).edges.dedup
  nodup e he := (croppedSubhypergraph H W).nodup e (Multiset.mem_dedup.mp he)
  two_le_length e he := (croppedSubhypergraph H W).two_le_length e (Multiset.mem_dedup.mp he)
  subset_verts e he := (croppedSubhypergraph H W).subset_verts e (Multiset.mem_dedup.mp he)

theorem isSimple_croppedSimpleSubhypergraph (H : TOHypergraph V) (W : Finset V) :
    (croppedSimpleSubhypergraph H W).IsSimple :=
  Multiset.nodup_dedup _

theorem croppedSimpleSubhypergraph_le_croppedSubhypergraph (H : TOHypergraph V) (W : Finset V) :
    croppedSimpleSubhypergraph H W ≤ croppedSubhypergraph H W :=
  ⟨Finset.Subset.rfl, Multiset.dedup_le _⟩

/-- `H|_W^{cs}` is the largest simple subhypergraph of `H|_W^c`. -/
theorem le_croppedSimpleSubhypergraph_iff {H' H : TOHypergraph V} {W : Finset V}
    (hs : H'.IsSimple) :
    H' ≤ croppedSimpleSubhypergraph H W ↔ H' ≤ croppedSubhypergraph H W := by
  simp only [le_iff, croppedSimpleSubhypergraph, croppedSubhypergraph_verts]
  exact and_congr_right fun _ ↦ Multiset.Nodup.le_dedup_iff_le hs

/-- Concrete witness from the paper's `3`-edge filtration showing that the cropped subhypergraph
of a simple TO-hypergraph need not be simple (two `3`-edges `[5, 6, 0]` and `[5, 7, 0]` both
crop to `[5, 0]` on `W = {0, 1, 5}`). -/
theorem exists_simple_not_isSimple_croppedSubhypergraph :
    ∃ (H : TOHypergraph (Fin 8)) (W : Finset (Fin 8)),
      H.IsSimple ∧ ¬ (croppedSubhypergraph H W).IsSimple := by
  let H : TOHypergraph (Fin 8) :=
    { verts := Finset.univ
      edges := {[0, 1, 5], [5, 6, 0], [5, 7, 0]}
      nodup := by decide
      two_le_length := by decide
      subset_verts := fun _ _ v _ ↦ Finset.mem_univ v }
  refine ⟨H, {0, 1, 5}, ?_, ?_⟩
  · rw [isSimple_def]
    change ({[0, 1, 5], [5, 6, 0], [5, 7, 0]} : Multiset (List (Fin 8))).Nodup
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons]
    refine ⟨by decide, ?_⟩
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons]
    exact ⟨by decide, Multiset.nodup_singleton _⟩
  · rw [isSimple_def]
    change ¬ (({[0, 1, 5], [5, 6, 0], [5, 7, 0]} : Multiset (List (Fin 8))).map
      (fun e ↦ e.filter (· ∈ ({0, 1, 5} : Finset (Fin 8)))) |>.filter
        fun e ↦ 2 ≤ e.length).Nodup
    have hsimp :
        ((({[0, 1, 5], [5, 6, 0], [5, 7, 0]} : Multiset (List (Fin 8))).map
          fun e ↦ e.filter (· ∈ ({0, 1, 5} : Finset (Fin 8)))).filter
            fun e ↦ 2 ≤ e.length) =
          ({[0, 1, 5], [5, 0], [5, 0]} : Multiset (List (Fin 8))) := by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.filter_cons, Multiset.filter_singleton]
      decide
    rw [hsimp, Multiset.insert_eq_cons, Multiset.nodup_cons]
    rintro ⟨_, hnod⟩
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons] at hnod
    exact hnod.1 (Multiset.mem_singleton_self _)

end Subhypergraphs

section EdgeSubhypergraphs

variable {V : Type*}

/-- The *edge-induced subhypergraph* `H' = (V', E')` determined by a sub-multiset `E' ≤ H.edges`,
whose vertex set is the union of all vertices occurring in hyperedges of `E'`. -/
noncomputable def edgeInducedSubhypergraph (H : TOHypergraph V) (E' : Multiset (List V))
    (hE' : E' ≤ H.edges) : TOHypergraph V := by
  classical
  exact
    { verts := H.verts.filter fun v ↦ ∃ e ∈ E', v ∈ e
      edges := E'
      nodup := fun e he ↦ H.nodup e (Multiset.mem_of_le hE' he)
      two_le_length := fun e he ↦ H.two_le_length e (Multiset.mem_of_le hE' he)
      subset_verts := fun e he v hv ↦
        Finset.mem_filter.mpr ⟨H.subset_verts e (Multiset.mem_of_le hE' he) v hv, e, he, hv⟩ }

@[simp, grind =]
lemma edgeInducedSubhypergraph_edges (H : TOHypergraph V) (E' : Multiset (List V))
    (hE' : E' ≤ H.edges) : (edgeInducedSubhypergraph H E' hE').edges = E' := by
  classical
  rfl

@[simp, grind =]
lemma mem_edgeInducedSubhypergraph_verts {H : TOHypergraph V} {E' : Multiset (List V)}
    {hE' : E' ≤ H.edges} {v : V} :
    v ∈ (edgeInducedSubhypergraph H E' hE').verts ↔ ∃ e ∈ E', v ∈ e := by
  classical
  change v ∈ H.verts.filter (fun v ↦ ∃ e ∈ E', v ∈ e) ↔ _
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨e, he, hv⟩
  exact H.subset_verts e (Multiset.mem_of_le hE' he) v hv

theorem edgeInducedSubhypergraph_le (H : TOHypergraph V) (E' : Multiset (List V))
    (hE' : E' ≤ H.edges) : edgeInducedSubhypergraph H E' hE' ≤ H := by
  classical
  exact ⟨Finset.filter_subset _ _, hE'⟩

/-- The *`k`-regular tier subhypergraph* `H^k = (V^k, E^k)` induced by the `k`-edges of `H`. -/
noncomputable def kTierSubhypergraph (H : TOHypergraph V) (k : ℕ) : TOHypergraph V :=
  edgeInducedSubhypergraph H (H.kEdges k) (Multiset.filter_le _ _)

/-- Definitional unfolding of `TOHypergraph.kTierSubhypergraph`. -/
lemma kTierSubhypergraph_def (H : TOHypergraph V) (k : ℕ) :
    kTierSubhypergraph H k =
      edgeInducedSubhypergraph H (H.kEdges k) (Multiset.filter_le _ _) := rfl

@[simp, grind =]
lemma kTierSubhypergraph_edges (H : TOHypergraph V) (k : ℕ) :
    (kTierSubhypergraph H k).edges = H.kEdges k :=
  edgeInducedSubhypergraph_edges H (H.kEdges k) (Multiset.filter_le _ _)

@[simp, grind =]
lemma mem_kTierSubhypergraph_verts {H : TOHypergraph V} {k : ℕ} {v : V} :
    v ∈ (kTierSubhypergraph H k).verts ↔ ∃ e ∈ H.kEdges k, v ∈ e :=
  mem_edgeInducedSubhypergraph_verts

theorem isKRegular_kTierSubhypergraph (H : TOHypergraph V) (k : ℕ) :
    (kTierSubhypergraph H k).IsKRegular k := by
  intro e he
  rw [kTierSubhypergraph_edges, mem_kEdges] at he
  exact he.2

@[simp]
lemma kEdges_kTierSubhypergraph_self (H : TOHypergraph V) (k : ℕ) :
    (kTierSubhypergraph H k).kEdges k = H.kEdges k := by
  rw [kEdges_def, kTierSubhypergraph_edges, Multiset.filter_eq_self]
  intro e he
  exact (mem_kEdges.mp he).2

lemma kEdges_kTierSubhypergraph_ne {H : TOHypergraph V} {k j : ℕ} (hkj : k ≠ j) :
    (kTierSubhypergraph H k).kEdges j = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro e he
  rw [mem_kEdges, kTierSubhypergraph_edges, mem_kEdges] at he
  exact hkj (he.1.2.symm.trans he.2)

@[simp]
lemma posDegree_kTierSubhypergraph [DecidableEq V] (H : TOHypergraph V) (k i : ℕ) (v : V) :
    (kTierSubhypergraph H k).posDegree k i v = H.posDegree k i v := by
  simp [posDegree_def]

@[simp]
lemma kDegree_kTierSubhypergraph [DecidableEq V] (H : TOHypergraph V) (k : ℕ) (v : V) :
    (kTierSubhypergraph H k).kDegree k v = H.kDegree k v := by
  simp [kDegree_def]

/-- The *`I`-tier subhypergraph* `H^I = (V^I, E^I)` induced by all hyperedges of `H` whose size
lies in `I`. -/
noncomputable def iTierSubhypergraph (H : TOHypergraph V) (I : Finset ℕ) : TOHypergraph V :=
  edgeInducedSubhypergraph H (H.edges.filter fun e ↦ e.length ∈ I) (Multiset.filter_le _ _)

/-- Definitional unfolding of `TOHypergraph.iTierSubhypergraph`. -/
lemma iTierSubhypergraph_def (H : TOHypergraph V) (I : Finset ℕ) :
    iTierSubhypergraph H I =
      edgeInducedSubhypergraph H (H.edges.filter fun e ↦ e.length ∈ I)
        (Multiset.filter_le _ _) := rfl

@[simp, grind =]
lemma iTierSubhypergraph_edges (H : TOHypergraph V) (I : Finset ℕ) :
    (iTierSubhypergraph H I).edges = H.edges.filter fun e ↦ e.length ∈ I := by
  rw [iTierSubhypergraph_def, edgeInducedSubhypergraph_edges]

@[simp, grind =]
lemma mem_iTierSubhypergraph_verts {H : TOHypergraph V} {I : Finset ℕ} {v : V} :
    v ∈ (iTierSubhypergraph H I).verts ↔
      ∃ e ∈ H.edges.filter fun e ↦ e.length ∈ I, v ∈ e :=
  mem_edgeInducedSubhypergraph_verts

@[simp]
lemma kEdges_iTierSubhypergraph_of_mem {H : TOHypergraph V} {I : Finset ℕ} {i : ℕ}
    (hi : i ∈ I) : (iTierSubhypergraph H I).kEdges i = H.kEdges i := by
  rw [kEdges_def, iTierSubhypergraph_edges, kEdges_def, Multiset.filter_filter]
  exact Multiset.filter_congr fun _ _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hi⟩⟩

@[simp]
lemma kEdges_iTierSubhypergraph_of_notMem {H : TOHypergraph V} {I : Finset ℕ} {i : ℕ}
    (hi : i ∉ I) : (iTierSubhypergraph H I).kEdges i = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro e he
  rw [mem_kEdges, iTierSubhypergraph_edges, Multiset.mem_filter] at he
  exact hi (he.2 ▸ he.1.2)

@[simp]
lemma iDegree_iTierSubhypergraph [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ) (v : V) :
    (iTierSubhypergraph H I).iDegree I v = H.iDegree I v := by
  rw [iDegree_def, iDegree_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [kDegree_def, kDegree_def, kEdges_iTierSubhypergraph_of_mem hi]

end EdgeSubhypergraphs

/-! ### Canonical embeddings of loopless digraphs and simple graphs -/

section GraphBridges

variable {V : Type*}

/-- Canonical `2`-regular simple TO-hypergraph associated to a directed graph `D` on a finite
vertex set `verts`, retaining all off-diagonal arcs `(u, v)` (`u ≠ v`) with `u, v ∈ verts`. -/
noncomputable def ofDigraph (verts : Finset V) (D : Digraph V) : TOHypergraph V := by
  classical
  exact
    { verts := verts
      edges := (verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).val.map fun p ↦ [p.1, p.2]
      nodup := fun e he ↦ by
        rw [Multiset.mem_map] at he
        rcases he with ⟨⟨u, v⟩, hp, rfl⟩
        rw [Finset.mem_val, Finset.mem_filter, Finset.mem_offDiag] at hp
        simp [hp.1.2.2]
      two_le_length := fun e he ↦ by
        rw [Multiset.mem_map] at he
        rcases he with ⟨_, _, rfl⟩
        simp
      subset_verts := fun e he v hv ↦ by
        rw [Multiset.mem_map] at he
        rcases he with ⟨⟨a, b⟩, hp, rfl⟩
        rw [Finset.mem_val, Finset.mem_filter, Finset.mem_offDiag] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hp.1.1
        · exact hp.1.2.1 }

@[simp, grind =]
lemma ofDigraph_verts (verts : Finset V) (D : Digraph V) :
    (ofDigraph verts D).verts = verts := by
  classical
  rfl

lemma mem_ofDigraph_edges {verts : Finset V} {D : Digraph V} {e : List V} :
    e ∈ (ofDigraph verts D).edges ↔
      ∃ u ∈ verts, ∃ v ∈ verts, u ≠ v ∧ D.Adj u v ∧ e = [u, v] := by
  classical
  change e ∈ ((verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).val.map fun p ↦ [p.1, p.2]) ↔ _
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨⟨u, v⟩, hp, rfl⟩
    rw [Finset.mem_val, Finset.mem_filter, Finset.mem_offDiag] at hp
    exact ⟨u, hp.1.1, v, hp.1.2.1, hp.1.2.2, hp.2, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, hadj, rfl⟩
    exact ⟨(u, v), Finset.mem_val.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, hadj⟩), rfl⟩

/-- `ofDigraph verts D` is always a simple TO-hypergraph. -/
theorem isSimple_ofDigraph (verts : Finset V) (D : Digraph V) :
    (ofDigraph verts D).IsSimple := by
  classical
  rw [isSimple_def]
  change ((verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).val.map fun p ↦ [p.1, p.2]).Nodup
  refine Multiset.Nodup.map ?_ (Finset.nodup _)
  intro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [List.cons.injEq, and_true] at h
  exact Prod.ext h.1 h.2

/-- `ofDigraph verts D` is always `2`-regular. -/
theorem isKRegular_ofDigraph (verts : Finset V) (D : Digraph V) :
    (ofDigraph verts D).IsKRegular 2 := by
  intro e he
  rcases mem_ofDigraph_edges.mp he with ⟨_, _, _, _, _, _, rfl⟩
  rfl

/-- `ofDigraph verts D` is always reduced. -/
theorem isReduced_ofDigraph (verts : Finset V) (D : Digraph V) :
    (ofDigraph verts D).IsReduced :=
  (isSimple_ofDigraph verts D).isReduced_of_isKRegular (isKRegular_ofDigraph verts D)

/-- On `[Fintype V]` with `verts = Finset.univ`, the `2`-degree in position `1` of `ofDigraph`
recovers the digraph out-degree `D.outDegree v` for any loopless digraph `D`. -/
theorem posDegree_one_ofDigraph [DecidableEq V] [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) (v : V) :
    (ofDigraph Finset.univ D).posDegree 2 1 v = D.outDegree v := by
  classical
  have h12 : 1 ≤ 1 ∧ 1 ≤ 2 := ⟨le_rfl, by omega⟩
  rw [posDegree_def, ite_eq_left h12, Digraph.outDegree_eq_card_filter]
  have hk : (ofDigraph Finset.univ D).kEdges 2 = (ofDigraph Finset.univ D).edges := by
    rw [kEdges_def, Multiset.filter_eq_self]
    exact isKRegular_ofDigraph Finset.univ D
  rw [hk]
  have hnodup :
      ((ofDigraph Finset.univ D).edges.filter fun e ↦
        ∃ hlt : 1 - 1 < e.length, e.length = 2 ∧ e[1 - 1]'hlt = v).Nodup :=
    (isSimple_ofDigraph Finset.univ D).filter _
  rw [← Multiset.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij
    (fun e he ↦ e[1]'(by
      have hmem := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he)
      have hlen := isKRegular_ofDigraph Finset.univ D e hmem.1
      omega))
    (fun e he ↦ by
      have hmem := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he)
      rcases mem_ofDigraph_edges.mp hmem.1 with ⟨a, _, b, _, _, hab, rfl⟩
      rcases hmem.2 with ⟨_, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    (fun e₁ he₁ e₂ he₂ h ↦ by
      have hmem₁ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he₁)
      have hmem₂ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he₂)
      rcases mem_ofDigraph_edges.mp hmem₁.1 with ⟨a₁, _, b₁, _, _, _, rfl⟩
      rcases mem_ofDigraph_edges.mp hmem₂.1 with ⟨a₂, _, b₂, _, _, _, rfl⟩
      rcases hmem₁.2 with ⟨_, _, hv1⟩
      rcases hmem₂.2 with ⟨_, _, hv2⟩
      have ha : a₁ = a₂ := by
        simpa using hv1.trans hv2.symm
      have hb : b₁ = b₂ := h
      rw [ha, hb])
    (fun w hw ↦ by
      rw [Finset.mem_filter] at hw
      have hvw : v ≠ w := hloop.ne_of_adj hw.2
      have hmem : [v, w] ∈ (ofDigraph Finset.univ D).edges :=
        mem_ofDigraph_edges.mpr ⟨v, Finset.mem_univ _, w, Finset.mem_univ _, hvw, hw.2, rfl⟩
      refine ⟨[v, w], Multiset.mem_toFinset.mpr
        (Multiset.mem_filter.mpr ⟨hmem, by simp, rfl, rfl⟩), rfl⟩)

/-- On `[Fintype V]` with `verts = Finset.univ`, the `2`-degree in position `2` of `ofDigraph`
recovers the digraph in-degree `D.inDegree v` for any loopless digraph `D`. -/
theorem posDegree_two_ofDigraph [DecidableEq V] [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) (v : V) :
    (ofDigraph Finset.univ D).posDegree 2 2 v = D.inDegree v := by
  classical
  have h22 : 1 ≤ 2 ∧ 2 ≤ 2 := ⟨by omega, le_rfl⟩
  rw [posDegree_def, ite_eq_left h22, Digraph.inDegree_eq_card_filter]
  have hk : (ofDigraph Finset.univ D).kEdges 2 = (ofDigraph Finset.univ D).edges := by
    rw [kEdges_def, Multiset.filter_eq_self]
    exact isKRegular_ofDigraph Finset.univ D
  rw [hk]
  have hnodup :
      ((ofDigraph Finset.univ D).edges.filter fun e ↦
        ∃ hlt : 2 - 1 < e.length, e.length = 2 ∧ e[2 - 1]'hlt = v).Nodup :=
    (isSimple_ofDigraph Finset.univ D).filter _
  rw [← Multiset.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij
    (fun e he ↦ e[0]'(by
      have hmem := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he)
      have hlen := isKRegular_ofDigraph Finset.univ D e hmem.1
      omega))
    (fun e he ↦ by
      have hmem := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he)
      rcases mem_ofDigraph_edges.mp hmem.1 with ⟨a, _, b, _, _, hab, rfl⟩
      rcases hmem.2 with ⟨_, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    (fun e₁ he₁ e₂ he₂ h ↦ by
      have hmem₁ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he₁)
      have hmem₂ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he₂)
      rcases mem_ofDigraph_edges.mp hmem₁.1 with ⟨a₁, _, b₁, _, _, _, rfl⟩
      rcases mem_ofDigraph_edges.mp hmem₂.1 with ⟨a₂, _, b₂, _, _, _, rfl⟩
      rcases hmem₁.2 with ⟨_, _, hv1⟩
      rcases hmem₂.2 with ⟨_, _, hv2⟩
      have hb : b₁ = b₂ := by
        simpa using hv1.trans hv2.symm
      have ha : a₁ = a₂ := h
      rw [ha, hb])
    (fun u hu ↦ by
      rw [Finset.mem_filter] at hu
      have huv : u ≠ v := hloop.ne_of_adj hu.2
      have hmem : [u, v] ∈ (ofDigraph Finset.univ D).edges :=
        mem_ofDigraph_edges.mpr ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, huv, hu.2, rfl⟩
      refine ⟨[u, v], Multiset.mem_toFinset.mpr
        (Multiset.mem_filter.mpr ⟨hmem, by simp, rfl, rfl⟩), rfl⟩)

/-- On `[Fintype V]` with `verts = Finset.univ`, the `2`-degree of `ofDigraph` recovers the total
degree `D.outDegree v + D.inDegree v` for any loopless digraph `D`. -/
theorem kDegree_two_ofDigraph [DecidableEq V] [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) (v : V) :
    (ofDigraph Finset.univ D).kDegree 2 v = D.outDegree v + D.inDegree v := by
  rw [kDegree_eq_sum_posDegree]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), posDegree_one_ofDigraph D hloop,
    posDegree_two_ofDigraph D hloop]

/-- The strict vertex-induced subhypergraph of `ofDigraph verts D` coincides with
`ofDigraph (verts ∩ W) D`. -/
theorem strictSubhypergraph_ofDigraph [DecidableEq V] (verts W : Finset V) (D : Digraph V) :
    (ofDigraph verts D).strictSubhypergraph W = ofDigraph (verts ∩ W) D := by
  have hs1 := (isSimple_ofDigraph verts D).strictSubhypergraph W
  have hs2 := isSimple_ofDigraph (verts ∩ W) D
  ext1
  · rfl
  · rw [Multiset.Nodup.ext hs1 hs2]
    intro e
    simp only [mem_strictSubhypergraph_edges, mem_ofDigraph_edges, Finset.mem_inter]
    constructor
    · rintro ⟨⟨u, hu, v, hv, huv, hadj, rfl⟩, hall⟩
      exact ⟨u, ⟨hu, hall u (by simp)⟩, v, ⟨hv, hall v (by simp)⟩, huv, hadj, rfl⟩
    · rintro ⟨u, ⟨hu, huW⟩, v, ⟨hv, hvW⟩, huv, hadj, rfl⟩
      refine ⟨⟨u, hu, v, hv, huv, hadj, rfl⟩, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact huW
      · rcases List.mem_singleton.mp hx with rfl
        exact hvW

/-- The cropped vertex-induced subhypergraph of `ofDigraph verts D` coincides with
`ofDigraph (verts ∩ W) D`. -/
theorem croppedSubhypergraph_ofDigraph [DecidableEq V] (verts W : Finset V) (D : Digraph V) :
    (ofDigraph verts D).croppedSubhypergraph W = ofDigraph (verts ∩ W) D := by
  rw [croppedSubhypergraph_eq_strictSubhypergraph_of_isKRegular_two
    (isKRegular_ofDigraph verts D), strictSubhypergraph_ofDigraph]

/-- Canonical `2`-regular simple TO-hypergraph associated to a simple undirected graph `G` on a
finite vertex set `verts`, via its bidirected digraph `G.toDigraph`. -/
noncomputable def ofSimpleGraph (verts : Finset V) (G : SimpleGraph V) : TOHypergraph V :=
  ofDigraph verts G.toDigraph

/-- `ofSimpleGraph verts G` is always simple. -/
theorem isSimple_ofSimpleGraph (verts : Finset V) (G : SimpleGraph V) :
    (ofSimpleGraph verts G).IsSimple :=
  isSimple_ofDigraph verts G.toDigraph

/-- `ofSimpleGraph verts G` is always `2`-regular. -/
theorem isKRegular_ofSimpleGraph (verts : Finset V) (G : SimpleGraph V) :
    (ofSimpleGraph verts G).IsKRegular 2 :=
  isKRegular_ofDigraph verts G.toDigraph

/-- `ofSimpleGraph verts G` is always reduced. -/
theorem isReduced_ofSimpleGraph (verts : Finset V) (G : SimpleGraph V) :
    (ofSimpleGraph verts G).IsReduced :=
  isReduced_ofDigraph verts G.toDigraph

/-- On `[Fintype V]` with `verts = Finset.univ`, both positional `2`-degrees of `ofSimpleGraph`
equal `G.degree v`, and the `2`-degree equals `2 * G.degree v`. -/
theorem posDegree_ofSimpleGraph [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (ofSimpleGraph Finset.univ G).posDegree 2 1 v = G.degree v ∧
      (ofSimpleGraph Finset.univ G).posDegree 2 2 v = G.degree v ∧
      (ofSimpleGraph Finset.univ G).kDegree 2 v = 2 * G.degree v := by
  classical
  have hout : G.toDigraph.outDegree v = G.degree v := by
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hin : G.toDigraph.inDegree v = G.degree v := by
    rw [Digraph.inDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [ofSimpleGraph, posDegree_one_ofDigraph G.toDigraph G.isLoopless_toDigraph,
    posDegree_two_ofDigraph G.toDigraph G.isLoopless_toDigraph,
    kDegree_two_ofDigraph G.toDigraph G.isLoopless_toDigraph,
    hout, hin, two_mul]
  exact ⟨rfl, rfl, rfl⟩

end GraphBridges

end TOHypergraph

end Papers.arxiv_2609_01624
