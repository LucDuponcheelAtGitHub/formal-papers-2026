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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2609_01624.Density
public import Papers.arxiv_2609_01624.SimplicialBridge
public import Papers.arxiv_2609_01624.TOHypergraph

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Directed Hypergraphs, Specializations, and Multinomial Densities

This module formalizes finite general directed hypergraphs, ordered-partition hyperedges,
head-tails hypergraphs (`HTHypergraph`), the specialization diagram relating general directed
hypergraphs to head-tails, undirected, and totally ordered hypergraphs as well as digraphs and
simple graphs, positional and breadth-tiered vertex degrees, cropped and strict subhypergraphs,
multinomial breadth-`k` edge counts, and generalized hypergraph density metrics.

## Main declarations

- `Papers.arxiv_2609_01624.GeneralDirectedHypergraph`,
  `Papers.arxiv_2609_01624.OrderedSetPartition`,
  `Papers.arxiv_2609_01624.validSimpleGenEdgeEquivOrderedPartition`: general directed
  hypergraphs and ordered-partition characterization of part-disjoint hyperedges.
- `Papers.arxiv_2609_01624.HTHypergraph`,
  `Papers.arxiv_2609_01624.htHypergraphEquivBreadthTwo`,
  `Papers.arxiv_2609_01624.undirectedHypergraphEquivBreadthOne`,
  `Papers.arxiv_2609_01624.simpleGraphEquivBreadthOneSizeTwo`,
  `Papers.arxiv_2609_01624.toHypergraphEquivSingletonParts`,
  `Papers.arxiv_2609_01624.HTHypergraph.toGeneral_ofDigraph`: head-tails hypergraphs,
  specialization equivalences, and the commuting digraph diamond.
- `Papers.arxiv_2609_01624.GeneralDirectedHypergraph.posDegree`,
  `Papers.arxiv_2609_01624.GeneralDirectedHypergraph.kDegree`,
  `Papers.arxiv_2609_01624.GeneralDirectedHypergraph.iDegree`,
  `Papers.arxiv_2609_01624.GeneralDirectedHypergraph.croppedSubhypergraph`,
  `Papers.arxiv_2609_01624.GeneralDirectedHypergraph.strictSubhypergraph`: positional and
  tiered breadth degrees, degree compatibility, and cropped/strict/tier subhypergraphs.
- `Papers.arxiv_2609_01624.validPartSizes`, `Papers.arxiv_2609_01624.maxGenKEdgesCard`,
  `Papers.arxiv_2609_01624.maxGenKEdges`,
  `Papers.arxiv_2609_01624.prod_choose_partSizes_eq_div_factorial`,
  `Papers.arxiv_2609_01624.card_validSimpleGenKEdges`,
  `Papers.arxiv_2609_01624.genIDensity`, `Papers.arxiv_2609_01624.genCombinedDensity`,
  `Papers.arxiv_2609_01624.genReducedKDensity`,
  `Papers.arxiv_2609_01624.genSimpleKDensity`: multinomial edge counts and general densities.

## Source correspondence

- `arXiv:2609.01624v2`, Section 5.1 (`generalized_richclub.tex:1-98`).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2609_01624
open scoped BigOperators

/-! ### Section 1: General directed hypergraphs and ordered set partitions -/

section GeneralHypergraphDefs
variable {V : Type*}

/-- The total *size* of a general hyperedge `e = [e₁, ..., eᵢ]`, equal to `∑ x, |eₓ|`. -/
def edgeSize (e : List (Finset V)) : ℕ := (e.map Finset.card).sum
/-- Definitional unfolding of `edgeSize`. -/
lemma edgeSize_def (e : List (Finset V)) : edgeSize e = (e.map Finset.card).sum := rfl
/-- The empty part list has size `0`. -/
@[simp, grind =] lemma edgeSize_nil : edgeSize ([] : List (Finset V)) = 0 := rfl
/-- Size of a consed part `p :: ps`. -/
@[simp, grind =] lemma edgeSize_cons (p : Finset V) (ps : List (Finset V)) :
    edgeSize (p :: ps) = p.card + edgeSize ps := rfl
/-- Size of a single-part hyperedge `[p]`. -/
@[grind =] lemma edgeSize_singleton (p : Finset V) : edgeSize [p] = p.card := Nat.add_zero p.card
/-- Size of a two-part hyperedge `[p, q]`. -/
lemma edgeSize_pair (p q : Finset V) : edgeSize [p, q] = p.card + q.card := by simp [edgeSize_def]
/-- The *breadth* of a general hyperedge `e = [e₁, ..., eᵢ]`, equal to the number `i` of parts. -/
def edgeBreadth (e : List (Finset V)) : ℕ := e.length
/-- Definitional unfolding of `edgeBreadth`. -/
lemma edgeBreadth_def (e : List (Finset V)) : edgeBreadth e = e.length := rfl
/-- If every part of `e` is non-empty, its breadth is at most its size. -/
theorem edgeBreadth_le_edgeSize_of_nonempty {e : List (Finset V)} (hne : ∀ p ∈ e, p.Nonempty) :
    edgeBreadth e ≤ edgeSize e := by
  induction e with
  | nil => simp [edgeBreadth_def]
  | cons p ps ih =>
    have hp := Finset.Nonempty.card_pos (hne p List.mem_cons_self)
    have hps := ih fun q hq ↦ hne q (List.mem_cons_of_mem p hq)
    simp only [edgeBreadth_def, List.length_cons, edgeSize_cons] at hps ⊢; omega
/-- For a hyperedge of non-empty parts, breadth equals size iff every part is a singleton. -/
theorem edgeBreadth_eq_edgeSize_iff_forall_card_eq_one {e : List (Finset V)}
    (hne : ∀ p ∈ e, p.Nonempty) : edgeBreadth e = edgeSize e ↔ ∀ p ∈ e, p.card = 1 := by
  induction e with
  | nil => simp [edgeBreadth_def]
  | cons p ps ih =>
    have hp := Finset.Nonempty.card_pos (hne p List.mem_cons_self)
    have hps_ne : ∀ q ∈ ps, q.Nonempty := fun q hq ↦ hne q (List.mem_cons_of_mem p hq)
    have hps_le := edgeBreadth_le_edgeSize_of_nonempty hps_ne
    simp only [edgeBreadth_def, List.length_cons, edgeSize_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih hps_ne]; simp only [edgeBreadth_def] at hps_le ⊢; omega
/-- A general hyperedge `e` is *part-disjoint* if distinct parts in `e` are disjoint sets. -/
def IsPartDisjoint (e : List (Finset V)) : Prop := e.Pairwise Disjoint
/-- Definitional unfolding of `IsPartDisjoint`. -/
lemma isPartDisjoint_def (e : List (Finset V)) : IsPartDisjoint e ↔ e.Pairwise Disjoint := Iff.rfl
/-- `IsPartDisjoint e` holds iff no vertex belongs to two distinct positional parts of `e`. -/
theorem isPartDisjoint_iff_forall_getElem (e : List (Finset V)) :
    IsPartDisjoint e ↔ ∀ (x y : ℕ) (hx : x < e.length) (hy : y < e.length),
      x ≠ y → ∀ v : V, ¬ (v ∈ e[x] ∧ v ∈ e[y]) := by
  rw [isPartDisjoint_def, List.pairwise_iff_getElem]
  refine ⟨fun h x y hx hy hxy v ⟨hvx, hvy⟩ ↦ ?_, fun h x y hx hy hlt ↦
    Finset.disjoint_left.mpr fun v hvx hvy ↦ h x y hx hy (ne_of_lt hlt) v ⟨hvx, hvy⟩⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  exacts [Finset.disjoint_left.mp (h x y hx hy hlt) hvx hvy,
    Finset.disjoint_left.mp (h y x hy hx hgt) hvy hvx]

/-- A finite *general directed hypergraph* `(V, E)` consists of a finite vertex set `verts` and a
multiset `edges` of ordered lists of non-empty subsets of `verts` of breadth `≥ 1` and size `≥ 2`.
-/
@[ext] structure GeneralDirectedHypergraph (V : Type*) where
  /-- The finite vertex set of the general directed hypergraph. -/
  verts : Finset V
  /-- The multiset of general directed hyperedges, represented as lists of finite vertex parts. -/
  edges : Multiset (List (Finset V))
  /-- Every hyperedge has breadth at least `1`. -/
  one_le_breadth : ∀ e ∈ edges, 1 ≤ e.length
  /-- Every part of every hyperedge is non-empty. -/
  parts_nonempty : ∀ e ∈ edges, ∀ p ∈ e, p.Nonempty
  /-- Every part of every hyperedge is a subset of `verts`. -/
  parts_subset_verts : ∀ e ∈ edges, ∀ p ∈ e, p ⊆ verts
  /-- Every hyperedge has total size at least `2`. -/
  two_le_size : ∀ e ∈ edges, 2 ≤ edgeSize e

namespace GeneralDirectedHypergraph
/-- The empty general directed hypergraph with no vertices and no hyperedges. -/
def empty : GeneralDirectedHypergraph V :=
  ⟨∅, 0, by simp, by simp, by simp, by simp⟩
/-- The empty general directed hypergraph as `⊥`. -/
instance : Bot (GeneralDirectedHypergraph V) := ⟨empty⟩
/-- `GeneralDirectedHypergraph V` is inhabited by `⊥`. -/
instance : Inhabited (GeneralDirectedHypergraph V) := ⟨⊥⟩
/-- Vertex set of `⊥`. -/
@[simp, grind =] lemma bot_verts : (⊥ : GeneralDirectedHypergraph V).verts = ∅ := rfl
/-- Hyperedge multiset of `⊥`. -/
@[simp, grind =] lemma bot_edges : (⊥ : GeneralDirectedHypergraph V).edges = 0 := rfl
/-- Subhypergraph inclusion on `GeneralDirectedHypergraph V`. -/
instance : LE (GeneralDirectedHypergraph V) :=
  ⟨fun H₁ H₂ ↦ H₁.verts ⊆ H₂.verts ∧ H₁.edges ≤ H₂.edges⟩
/-- Characterization of subhypergraph inclusion `H₁ ≤ H₂`. -/
lemma le_iff (H₁ H₂ : GeneralDirectedHypergraph V) :
    H₁ ≤ H₂ ↔ H₁.verts ⊆ H₂.verts ∧ H₁.edges ≤ H₂.edges := Iff.rfl
/-- Partial order on `GeneralDirectedHypergraph V` by vertex and multiset edge inclusion. -/
instance : PartialOrder (GeneralDirectedHypergraph V) where
  le_refl _ := ⟨Finset.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext1; exacts [Finset.Subset.antisymm h₁₂.1 h₂₁.1, le_antisymm h₁₂.2 h₂₁.2]
/-- The multiset `E^k` of breadth-`k` hyperedges of `H`. -/
def kEdges (H : GeneralDirectedHypergraph V) (k : ℕ) : Multiset (List (Finset V)) :=
  H.edges.filter fun e ↦ e.length = k
/-- Definitional unfolding of `GeneralDirectedHypergraph.kEdges`. -/
lemma kEdges_def (H : GeneralDirectedHypergraph V) (k : ℕ) :
    H.kEdges k = H.edges.filter fun e ↦ e.length = k := rfl
/-- Membership in `H.kEdges k`. -/
@[simp, grind =] lemma mem_kEdges {H : GeneralDirectedHypergraph V} {k : ℕ} {e : List (Finset V)} :
    e ∈ H.kEdges k ↔ e ∈ H.edges ∧ e.length = k := by simp [kEdges_def]
/-- `⊥` has no breadth-`k` hyperedges. -/
@[simp, grind =] lemma kEdges_bot (k : ℕ) : (⊥ : GeneralDirectedHypergraph V).kEdges k = 0 := by
  simp [kEdges_def]
/-- Every general directed hypergraph has no breadth-`0` hyperedges. -/
lemma kEdges_zero (H : GeneralDirectedHypergraph V) : H.kEdges 0 = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]; intro e he
  have h1 := H.one_le_breadth e (mem_kEdges.mp he).1; have h0 := (mem_kEdges.mp he).2; omega
/-- The maximum hyperedge breadth `bmax(H)` (`0` when `H` has no hyperedges). -/
def bmax (H : GeneralDirectedHypergraph V) : ℕ := (H.edges.map List.length).sup
/-- Definitional unfolding of `GeneralDirectedHypergraph.bmax`. -/
lemma bmax_def (H : GeneralDirectedHypergraph V) : H.bmax = (H.edges.map List.length).sup := rfl
/-- `bmax` of `⊥` is `0`. -/
@[simp, grind =] lemma bmax_bot : (⊥ : GeneralDirectedHypergraph V).bmax = 0 := by simp [bmax_def]
/-- Every hyperedge of `H` has breadth at most `H.bmax`. -/
lemma length_le_bmax {H : GeneralDirectedHypergraph V} {e : List (Finset V)} (he : e ∈ H.edges) :
    e.length ≤ H.bmax := Multiset.le_sup (Multiset.mem_map_of_mem List.length he)
/-- Above `H.bmax`, `H.kEdges k` is empty. -/
lemma kEdges_eq_zero_of_bmax_lt {H : GeneralDirectedHypergraph V} {k : ℕ} (hk : H.bmax < k) :
    H.kEdges k = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]; intro e he
  have hle := length_le_bmax (mem_kEdges.mp he).1; have heq := (mem_kEdges.mp he).2; omega
/-- A general directed hypergraph `H` is *simple* if it has no duplicate hyperedges and every
hyperedge has pairwise disjoint parts. -/
def IsSimple (H : GeneralDirectedHypergraph V) : Prop :=
  H.edges.Nodup ∧ ∀ e ∈ H.edges, IsPartDisjoint e
/-- Definitional unfolding of `GeneralDirectedHypergraph.IsSimple`. -/
lemma isSimple_def (H : GeneralDirectedHypergraph V) :
    H.IsSimple ↔ H.edges.Nodup ∧ ∀ e ∈ H.edges, IsPartDisjoint e := Iff.rfl
/-- A general directed hypergraph `H` is *`k`-breadth-regular* if every hyperedge has
breadth `k`. -/
def IsKBreadthRegular (H : GeneralDirectedHypergraph V) (k : ℕ) : Prop :=
  ∀ e ∈ H.edges, e.length = k
/-- Definitional unfolding of `GeneralDirectedHypergraph.IsKBreadthRegular`. -/
lemma isKBreadthRegular_def (H : GeneralDirectedHypergraph V) (k : ℕ) :
    H.IsKBreadthRegular k ↔ ∀ e ∈ H.edges, e.length = k := Iff.rfl
end GeneralDirectedHypergraph
end GeneralHypergraphDefs

section OrderedPartitions
/-- Union of all parts of a general hyperedge `e`. -/
def edgeSupport {V : Type*} [DecidableEq V] (e : List (Finset V)) : Finset V := e.foldr (· ∪ ·) ∅
/-- Definitional unfolding of `edgeSupport`. -/
lemma edgeSupport_def {V : Type*} [DecidableEq V] (e : List (Finset V)) :
    edgeSupport e = e.foldr (· ∪ ·) ∅ := rfl
/-- Membership in `edgeSupport e` is membership in one of the parts of `e`. -/
@[simp, grind =] lemma mem_edgeSupport {V : Type*} [DecidableEq V] {e : List (Finset V)} {v : V} :
    v ∈ edgeSupport e ↔ ∃ p ∈ e, v ∈ p := by
  induction e with
  | nil => simp [edgeSupport_def]
  | cons p ps ih =>
    simp only [edgeSupport_def, List.foldr_cons, Finset.mem_union, List.mem_cons]
    rw [← edgeSupport_def, ih]; aesop
/-- For a part-disjoint hyperedge `e`, the cardinality of `edgeSupport e` equals `edgeSize e`. -/
lemma card_edgeSupport_of_isPartDisjoint {V : Type*} [DecidableEq V] {e : List (Finset V)}
    (hd : IsPartDisjoint e) : (edgeSupport e).card = edgeSize e := by
  induction e with
  | nil => rfl
  | cons p ps ih =>
    rw [isPartDisjoint_def, List.pairwise_cons] at hd
    have hdisj : Disjoint p (edgeSupport ps) := Finset.disjoint_left.mpr fun v hvp hvps ↦
      let ⟨q, hq, hvq⟩ := mem_edgeSupport.mp hvps; Finset.disjoint_left.mp (hd.1 q hq) hvp hvq
    simp only [edgeSupport_def, List.foldr_cons, edgeSize_cons]
    rw [← edgeSupport_def, Finset.card_union_of_disjoint hdisj, ih hd.2]

/-- An *ordered partition* of a finite set `S` into a non-empty list of non-empty pairwise
disjoint subsets whose union equals `S`. -/
@[ext] structure OrderedSetPartition {V : Type*} [DecidableEq V] (S : Finset V) where
  /-- The ordered list of non-empty disjoint blocks of the partition. -/
  parts : List (Finset V)
  /-- The partition has at least one block. -/
  one_le_length : 1 ≤ parts.length
  /-- Every block in `parts` is non-empty. -/
  parts_nonempty : ∀ p ∈ parts, p.Nonempty
  /-- Blocks in `parts` are pairwise disjoint. -/
  parts_disjoint : IsPartDisjoint parts
  /-- The union of all blocks in `parts` equals `S`. -/
  sup_parts : parts.foldr (· ∪ ·) ∅ = S

/-- Explicit equivalence between valid part-disjoint general hyperedges on `verts` and pairs
`(S, P)` where `S ⊆ verts`, `2 ≤ S.card`, and `P : OrderedSetPartition S`. -/
def validSimpleGenEdgeEquivOrderedPartition {V : Type*} [DecidableEq V] (verts : Finset V) :
    {e : List (Finset V) // 1 ≤ e.length ∧ (∀ p ∈ e, p.Nonempty) ∧ (∀ p ∈ e, p ⊆ verts) ∧
      2 ≤ edgeSize e ∧ IsPartDisjoint e} ≃
      Σ S : {S : Finset V // S ⊆ verts ∧ 2 ≤ S.card}, OrderedSetPartition S.1 where
  toFun e := ⟨⟨edgeSupport e.1,
    fun v hv ↦ let ⟨p, hp, hvp⟩ := mem_edgeSupport.mp hv; e.2.2.2.1 p hp hvp,
    by rw [card_edgeSupport_of_isPartDisjoint e.2.2.2.2.2]; exact e.2.2.2.2.1⟩,
    ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2.2, rfl⟩⟩
  invFun sp := ⟨sp.2.parts, sp.2.one_le_length, sp.2.parts_nonempty,
    fun p hp v hvp ↦ sp.1.2.1 (sp.2.sup_parts ▸ mem_edgeSupport.mpr ⟨p, hp, hvp⟩),
    by rw [← card_edgeSupport_of_isPartDisjoint sp.2.parts_disjoint, edgeSupport_def,
        sp.2.sup_parts]; exact sp.1.2.2, sp.2.parts_disjoint⟩
  left_inv _ := Subtype.ext rfl
  right_inv := by rintro ⟨⟨S, _, _⟩, ⟨parts, _, _, _, hsup⟩⟩; dsimp only at hsup; subst hsup; rfl
end OrderedPartitions

/-! ### Section 2: Head-tails hypergraphs and the hypergraph specialization diagram -/

/-- A finite *head-tails hypergraph* (`HTHypergraph`) `(V, E)` consists of a finite vertex set
`verts` and a multiset `edges` of pairs `(head, tail)` of disjoint non-empty subsets of `verts`. -/
@[ext] structure HTHypergraph (V : Type*) where
  /-- The finite vertex set of the head-tails hypergraph. -/
  verts : Finset V
  /-- The multiset of directed `(head, tail)` hyperedges. -/
  edges : Multiset (Finset V × Finset V)
  /-- Every head set is non-empty. -/
  head_nonempty : ∀ e ∈ edges, e.1.Nonempty
  /-- Every tail set is non-empty. -/
  tail_nonempty : ∀ e ∈ edges, e.2.Nonempty
  /-- Every head set is contained in `verts`. -/
  head_subset : ∀ e ∈ edges, e.1 ⊆ verts
  /-- Every tail set is contained in `verts`. -/
  tail_subset : ∀ e ∈ edges, e.2 ⊆ verts
  /-- The head and tail sets of each hyperedge are disjoint. -/
  disjoint : ∀ e ∈ edges, Disjoint e.1 e.2

namespace HTHypergraph
variable {V : Type*}
/-- The empty head-tails hypergraph. -/
def empty : HTHypergraph V := ⟨∅, 0, by simp, by simp, by simp, by simp, by simp⟩
/-- `⊥` on `HTHypergraph V`. -/
instance : Bot (HTHypergraph V) := ⟨empty⟩
/-- `HTHypergraph V` is inhabited by `⊥`. -/
instance : Inhabited (HTHypergraph V) := ⟨⊥⟩
/-- Subhypergraph inclusion on `HTHypergraph V`. -/
instance : LE (HTHypergraph V) := ⟨fun H₁ H₂ ↦ H₁.verts ⊆ H₂.verts ∧ H₁.edges ≤ H₂.edges⟩
/-- Partial order on `HTHypergraph V`. -/
instance : PartialOrder (HTHypergraph V) where
  le_refl _ := ⟨Finset.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext1; exacts [Finset.Subset.antisymm h₁₂.1 h₂₁.1, le_antisymm h₁₂.2 h₂₁.2]
/-- An `HTHypergraph` is *simple* if it has no repeated hyperedges. -/
def IsSimple (H : HTHypergraph V) : Prop := H.edges.Nodup
/-- Definitional unfolding of `HTHypergraph.IsSimple`. -/
lemma isSimple_def (H : HTHypergraph V) : H.IsSimple ↔ H.edges.Nodup := Iff.rfl
/-- Canonical embedding of `HTHypergraph V` into `GeneralDirectedHypergraph V` (`(a, b) ↦ [a, b]`).
-/
def toGeneral (H : HTHypergraph V) : GeneralDirectedHypergraph V where
  verts := H.verts
  edges := H.edges.map fun e ↦ [e.1, e.2]
  one_le_breadth e he := by rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩; simp
  parts_nonempty e he p hp := by
    rcases Multiset.mem_map.mp he with ⟨ab, hab, rfl⟩
    rcases (by simpa using hp : p = ab.1 ∨ p = ab.2) with rfl | rfl
    exacts [H.head_nonempty ab hab, H.tail_nonempty ab hab]
  parts_subset_verts e he p hp := by
    rcases Multiset.mem_map.mp he with ⟨ab, hab, rfl⟩
    rcases (by simpa using hp : p = ab.1 ∨ p = ab.2) with rfl | rfl
    exacts [H.head_subset ab hab, H.tail_subset ab hab]
  two_le_size e he := by
    rcases Multiset.mem_map.mp he with ⟨ab, hab, rfl⟩
    have h1 := Finset.Nonempty.card_pos (H.head_nonempty ab hab)
    have h2 := Finset.Nonempty.card_pos (H.tail_nonempty ab hab)
    simp only [edgeSize_pair]; omega
/-- Vertex set of `HTHypergraph.toGeneral`. -/
@[simp, grind =] lemma toGeneral_verts (H : HTHypergraph V) : H.toGeneral.verts = H.verts := rfl
/-- Hyperedge multiset of `HTHypergraph.toGeneral`. -/
@[simp, grind =] lemma toGeneral_edges (H : HTHypergraph V) :
    H.toGeneral.edges = H.edges.map fun e ↦ [e.1, e.2] := rfl
/-- Every hyperedge of `H.toGeneral` has breadth `2`. -/
theorem isKBreadthRegular_two_toGeneral (H : HTHypergraph V) :
    H.toGeneral.IsKBreadthRegular 2 := fun e he ↦ by
  rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩; rfl
/-- Every hyperedge of `H.toGeneral` is part-disjoint. -/
theorem isPartDisjoint_of_mem_toGeneral {H : HTHypergraph V} {e : List (Finset V)}
    (he : e ∈ H.toGeneral.edges) : IsPartDisjoint e := by
  rcases Multiset.mem_map.mp he with ⟨ab, hab, rfl⟩
  exact List.pairwise_pair.mpr (H.disjoint ab hab)
/-- `H.toGeneral` is simple if and only if `H` is simple. -/
@[simp] theorem isSimple_toGeneral_iff (H : HTHypergraph V) :
    H.toGeneral.IsSimple ↔ H.IsSimple := by
  rw [GeneralDirectedHypergraph.isSimple_def, isSimple_def, toGeneral_edges]
  have hinj : Function.Injective (fun e : Finset V × Finset V ↦ [e.1, e.2]) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [List.cons.injEq, and_true] at h; exact Prod.ext h.1 h.2
  rw [Multiset.nodup_map_iff_of_injective hinj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ he ↦ isPartDisjoint_of_mem_toGeneral he⟩⟩
/-- Canonical `HTHypergraph` associated to a digraph `D` on `verts` via off-diagonal arcs. -/
noncomputable def ofDigraph (verts : Finset V) (D : Digraph V) : HTHypergraph V := by
  classical exact
    { verts := verts
      edges := (verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).val.map fun p ↦ ({p.1}, {p.2})
      head_nonempty := fun e he ↦ by
        rcases Multiset.mem_map.mp he with ⟨p, _, rfl⟩; exact Finset.singleton_nonempty p.1
      tail_nonempty := fun e he ↦ by
        rcases Multiset.mem_map.mp he with ⟨p, _, rfl⟩; exact Finset.singleton_nonempty p.2
      head_subset := fun e he ↦ by
        rcases Multiset.mem_map.mp he with ⟨⟨u, v⟩, hp, rfl⟩
        exact Finset.singleton_subset_iff.mpr (Finset.mem_offDiag.mp (Finset.mem_of_mem_filter _
          (Finset.mem_val.mp hp))).1
      tail_subset := fun e he ↦ by
        rcases Multiset.mem_map.mp he with ⟨⟨u, v⟩, hp, rfl⟩
        exact Finset.singleton_subset_iff.mpr (Finset.mem_offDiag.mp (Finset.mem_of_mem_filter _
          (Finset.mem_val.mp hp))).2.1
      disjoint := fun e he ↦ by
        rcases Multiset.mem_map.mp he with ⟨⟨u, v⟩, hp, rfl⟩
        exact Finset.disjoint_singleton.mpr (Finset.mem_offDiag.mp (Finset.mem_of_mem_filter _
          (Finset.mem_val.mp hp))).2.2 }
/-- Vertex set of `HTHypergraph.ofDigraph`. -/
@[simp, grind =] lemma ofDigraph_verts (verts : Finset V) (D : Digraph V) :
    (ofDigraph verts D).verts = verts := by classical rfl
/-- `HTHypergraph.ofDigraph verts D` is always simple. -/
theorem isSimple_ofDigraph (verts : Finset V) (D : Digraph V) :
    (ofDigraph verts D).IsSimple := by
  classical
  rw [isSimple_def]
  change ((verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).val.map fun p ↦ ({p.1}, {p.2})).Nodup
  refine Multiset.Nodup.map ?_ (Finset.nodup _)
  intro ⟨a, b⟩ ⟨c, d⟩ h
  rw [Prod.mk.injEq, Finset.singleton_inj, Finset.singleton_inj] at h; exact Prod.ext h.1 h.2
end HTHypergraph

section SpecializationEquivalences
variable {V : Type*}

private lemma eq_pair_of_length_two {e : List (Finset V)} (he : e.length = 2) :
    ∃ a b : Finset V, e = [a, b] := by
  rcases e with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at he; exact ⟨a, b, rfl⟩

private lemma mem_htInv_edges {G : GeneralDirectedHypergraph V}
    (h2 : ∀ e ∈ G.edges, e.length = 2) {ab : Finset V × Finset V}
    (hab : ab ∈ G.edges.map fun e ↦ (e.headD ∅, (e.drop 1).headD ∅)) :
    [ab.1, ab.2] ∈ G.edges := by
  rcases Multiset.mem_map.mp hab with ⟨e, he, rfl⟩
  rcases eq_pair_of_length_two (h2 e he) with ⟨a, b, rfl⟩; exact he

/-- Equivalence between `HTHypergraph V` and part-disjoint breadth-`2` general directed
hypergraphs on `V`. -/
def htHypergraphEquivBreadthTwo (V : Type*) :
    HTHypergraph V ≃ {H : GeneralDirectedHypergraph V //
      (∀ e ∈ H.edges, e.length = 2) ∧ (∀ e ∈ H.edges, IsPartDisjoint e)} where
  toFun H := ⟨H.toGeneral, H.isKBreadthRegular_two_toGeneral,
    fun _ he ↦ H.isPartDisjoint_of_mem_toGeneral he⟩
  invFun G :=
    { verts := G.1.verts
      edges := G.1.edges.map fun e ↦ (e.headD ∅, (e.drop 1).headD ∅)
      head_nonempty := by
        intro ab hab; exact G.1.parts_nonempty _ (mem_htInv_edges G.2.1 hab) _ List.mem_cons_self
      tail_nonempty := by
        intro ab hab; exact G.1.parts_nonempty _ (mem_htInv_edges G.2.1 hab) _
          (List.mem_cons_of_mem _ List.mem_cons_self)
      head_subset := by
        intro _ hab; exact G.1.parts_subset_verts _ (mem_htInv_edges G.2.1 hab) _ List.mem_cons_self
      tail_subset := by
        intro _ hab; exact G.1.parts_subset_verts _ (mem_htInv_edges G.2.1 hab) _
          (List.mem_cons_of_mem _ List.mem_cons_self)
      disjoint := by
        intro _ hab; exact List.pairwise_pair.mp (G.2.2 _ (mem_htInv_edges G.2.1 hab)) }
  left_inv H := by dsimp only; ext1 <;> simp [Multiset.map_map, Function.comp_def]
  right_inv G := by
    apply Subtype.ext; dsimp only; ext1; · rfl
    simp only [HTHypergraph.toGeneral_edges, Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id G.1.edges]
    exact Multiset.map_congr rfl fun e he ↦ by
      rcases eq_pair_of_length_two (G.2.1 e he) with ⟨a, b, rfl⟩; rfl

/-- Canonical embedding of `UndirectedHypergraph V` into `GeneralDirectedHypergraph V` (`e ↦ [e]`).
-/
def UndirectedHypergraph.toGeneral (H : UndirectedHypergraph V) :
    GeneralDirectedHypergraph V where
  verts := H.verts
  edges := H.edges.val.map fun e ↦ [e]
  one_le_breadth e he := by rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩; simp
  parts_nonempty e he p hp := by
    rcases Multiset.mem_map.mp he with ⟨s, hs, rfl⟩; rw [List.mem_singleton.mp hp]
    have hcard := H.two_le_card s (Finset.mem_val.mp hs); exact Finset.card_pos.mp (by omega)
  parts_subset_verts e he p hp := by
    rcases Multiset.mem_map.mp he with ⟨s, hs, rfl⟩; rw [List.mem_singleton.mp hp]
    exact H.subset_verts s (Finset.mem_val.mp hs)
  two_le_size e he := by
    rcases Multiset.mem_map.mp he with ⟨s, hs, rfl⟩
    simpa using H.two_le_card s (Finset.mem_val.mp hs)
/-- Vertex set of `UndirectedHypergraph.toGeneral`. -/
@[simp, grind =] lemma UndirectedHypergraph.toGeneral_verts (H : UndirectedHypergraph V) :
    H.toGeneral.verts = H.verts := rfl
/-- Hyperedge multiset of `UndirectedHypergraph.toGeneral`. -/
@[simp, grind =] lemma UndirectedHypergraph.toGeneral_edges (H : UndirectedHypergraph V) :
    H.toGeneral.edges = H.edges.val.map fun e ↦ [e] := rfl
/-- `UndirectedHypergraph.toGeneral` is always simple. -/
theorem UndirectedHypergraph.isSimple_toGeneral (H : UndirectedHypergraph V) :
    H.toGeneral.IsSimple := by
  rw [GeneralDirectedHypergraph.isSimple_def, toGeneral_edges]
  refine ⟨Multiset.Nodup.map (fun _ _ h ↦ List.singleton_inj.mp h) H.edges.nodup, fun e he ↦ ?_⟩
  rcases Multiset.mem_map.mp he with ⟨s, _, rfl⟩; exact List.pairwise_singleton Disjoint s
/-- Every hyperedge of `UndirectedHypergraph.toGeneral` has breadth `1`. -/
theorem UndirectedHypergraph.isKBreadthRegular_one_toGeneral (H : UndirectedHypergraph V) :
    H.toGeneral.IsKBreadthRegular 1 := fun e he ↦ by
  rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩; rfl

/-- Equivalence between `UndirectedHypergraph V` and simple breadth-`1` general directed
hypergraphs on `V`. -/
def undirectedHypergraphEquivBreadthOne (V : Type*) :
    UndirectedHypergraph V ≃
      {H : GeneralDirectedHypergraph V // H.IsSimple ∧ ∀ e ∈ H.edges, e.length = 1} where
  toFun H := ⟨H.toGeneral, H.isSimple_toGeneral, H.isKBreadthRegular_one_toGeneral⟩
  invFun G :=
    { verts := G.1.verts
      edges := ⟨G.1.edges.map fun e ↦ e.headD ∅, G.2.1.1.map_on fun e₁ he₁ e₂ he₂ h ↦ by
        obtain ⟨a₁, rfl⟩ := List.length_eq_one_iff.mp (G.2.2 e₁ he₁)
        obtain ⟨a₂, rfl⟩ := List.length_eq_one_iff.mp (G.2.2 e₂ he₂)
        exact congrArg (· :: []) h⟩
      two_le_card := fun s hs ↦ by
        rcases Multiset.mem_map.mp (Finset.mem_val.mp hs) with ⟨e, he, rfl⟩
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (G.2.2 e he)
        simpa using G.1.two_le_size [a] he
      subset_verts := fun s hs ↦ by
        rcases Multiset.mem_map.mp (Finset.mem_val.mp hs) with ⟨e, he, rfl⟩
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (G.2.2 e he)
        exact G.1.parts_subset_verts [a] he a List.mem_cons_self }
  left_inv H := by
    dsimp only; ext1; · rfl
    · apply Finset.val_inj.mp; simp [Multiset.map_map, Function.comp_def]
  right_inv G := by
    apply Subtype.ext; dsimp only; ext1; · rfl
    simp only [UndirectedHypergraph.toGeneral_edges, Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id G.1.edges]
    exact Multiset.map_congr rfl fun e he ↦ by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (G.2.2 e he); rfl

/-- Equivalence between finite simple graphs `SimpleGraph V` on `[Fintype V]` and simple general
directed hypergraphs on `Finset.univ` whose hyperedges all have breadth `1` and size `2`. -/
noncomputable def simpleGraphEquivBreadthOneSizeTwo (V : Type*) [Fintype V] :
    SimpleGraph V ≃ {H : GeneralDirectedHypergraph V //
      H.verts = Finset.univ ∧ H.IsSimple ∧ ∀ e ∈ H.edges, e.length = 1 ∧ edgeSize e = 2} := by
  classical
  refine ⟨fun G ↦ ⟨(UndirectedHypergraph.ofSimpleGraph Finset.univ G).toGeneral,
      (UndirectedHypergraph.toGeneral_verts _).trans (UndirectedHypergraph.ofSimpleGraph_verts G),
      (UndirectedHypergraph.ofSimpleGraph Finset.univ G).isSimple_toGeneral, fun e he ↦ ?_⟩,
    fun H ↦ SimpleGraph.fromRel fun u v ↦ ([{u, v}] : List (Finset V)) ∈ H.1.edges,
    fun G ↦ ?_, fun H ↦ ?_⟩
  · rcases Multiset.mem_map.mp he with ⟨s, hs, rfl⟩
    exact ⟨rfl, by simpa using (UndirectedHypergraph.mem_ofSimpleGraph_edges.mp
      (Finset.mem_val.mp hs)).2.1⟩
  · ext u v
    simp only [SimpleGraph.fromRel_adj, UndirectedHypergraph.toGeneral_edges, Multiset.mem_map,
      List.singleton_inj, exists_eq_right, Finset.mem_val,
      UndirectedHypergraph.mem_ofSimpleGraph_edges, Finset.subset_univ, true_and]
    refine ⟨fun ⟨huv, h⟩ ↦ ?_, fun hadj ↦ ⟨G.ne_of_adj hadj, Or.inl ⟨Finset.card_pair
      (G.ne_of_adj hadj), fun x hx y hy hxy ↦ ?_⟩⟩⟩
    · rcases h with ⟨_, hc⟩ | ⟨_, hc⟩
      exacts [hc (by simp) (by simp) huv, (hc (by simp) (by simp) huv.symm).symm]
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [False.elim (hxy rfl), hadj, hadj.symm, False.elim (hxy rfl)]
  · apply Subtype.ext
    let G₀ := SimpleGraph.fromRel fun u v ↦ ([{u, v}] : List (Finset V)) ∈ H.1.edges
    have hs₁ := (UndirectedHypergraph.ofSimpleGraph Finset.univ G₀).isSimple_toGeneral
    dsimp only; ext1; · simp [H.2.1]
    rw [Multiset.Nodup.ext hs₁.1 H.2.2.1.1]; intro e
    simp only [UndirectedHypergraph.toGeneral_edges, Multiset.mem_map, Finset.mem_val,
      UndirectedHypergraph.mem_ofSimpleGraph_edges, Finset.subset_univ, true_and]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨s, ⟨hcard, hcliq⟩, rfl⟩
      rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
      have hadj := (SimpleGraph.fromRel_adj _ _ _).mp (hcliq (by simp) (by simp) huv)
      rcases hadj.2 with h | h; exacts [h, by rwa [Finset.pair_comm] at h]
    · obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp (H.2.2.2 e he).1
      have hcard : s.card = 2 := by simpa using (H.2.2.2 [s] he).2
      refine ⟨s, ⟨hcard, fun x hx y hy hxy ↦ (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hxy, ?_⟩⟩, rfl⟩
      rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [False.elim (hxy rfl), Or.inl he, Or.inr he, False.elim (hxy rfl)]

/-- Size of a singleton-part hyperedge `e.map singleton` equals `e.length`. -/
@[simp, grind =] lemma edgeSize_map_singleton (e : List V) :
    edgeSize (e.map fun v ↦ ({v} : Finset V)) = e.length := by
  induction e with | nil => rfl | cons _ _ ih => simp [edgeSize_cons, ih, Nat.add_comm]
/-- `e.map singleton` is part-disjoint iff `e` is duplicate-free. -/
@[simp] lemma isPartDisjoint_map_singleton_iff (e : List V) :
    IsPartDisjoint (e.map fun v ↦ ({v} : Finset V)) ↔ e.Nodup := by
  rw [isPartDisjoint_def, List.pairwise_map, List.Nodup]
  exact List.Pairwise.iff (by intro u v; exact Finset.disjoint_singleton)
/-- Canonical embedding of `TOHypergraph V` into `GeneralDirectedHypergraph V` via singletons. -/
def TOHypergraph.toGeneral (H : TOHypergraph V) : GeneralDirectedHypergraph V where
  verts := H.verts
  edges := H.edges.map fun e ↦ e.map fun v ↦ ({v} : Finset V)
  one_le_breadth e he := by
    rcases Multiset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have h2 := H.two_le_length e₀ he₀; simp only [List.length_map]; omega
  parts_nonempty e he p hp := by
    rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp with ⟨v, _, rfl⟩; exact Finset.singleton_nonempty v
  parts_subset_verts e he p hp := by
    rcases Multiset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    exact Finset.singleton_subset_iff.mpr (H.subset_verts e₀ he₀ v hv)
  two_le_size e he := by
    rcases Multiset.mem_map.mp he with ⟨e₀, he₀, rfl⟩; simpa using H.two_le_length e₀ he₀
/-- Vertex set of `TOHypergraph.toGeneral`. -/
@[simp, grind =] lemma TOHypergraph.toGeneral_verts (H : TOHypergraph V) :
    H.toGeneral.verts = H.verts := rfl
/-- Hyperedge multiset of `TOHypergraph.toGeneral`. -/
@[simp, grind =] lemma TOHypergraph.toGeneral_edges (H : TOHypergraph V) :
    H.toGeneral.edges = H.edges.map fun e ↦ e.map fun v ↦ ({v} : Finset V) := rfl
/-- On every hyperedge of `H.toGeneral`, hyperedge size and hyperedge breadth coincide. -/
theorem TOHypergraph.edgeSize_eq_edgeBreadth_of_mem_toGeneral {H : TOHypergraph V}
    {e : List (Finset V)} (he : e ∈ H.toGeneral.edges) : edgeSize e = edgeBreadth e := by
  rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩; simp [edgeBreadth_def]
/-- `H.toGeneral.kEdges k` is the singleton-part image of `H.kEdges k`. -/
@[simp] lemma TOHypergraph.kEdges_toGeneral (H : TOHypergraph V) (k : ℕ) :
    H.toGeneral.kEdges k = (H.kEdges k).map fun e ↦ e.map fun v ↦ ({v} : Finset V) := by
  rw [GeneralDirectedHypergraph.kEdges_def, TOHypergraph.kEdges_def, toGeneral_edges,
    Multiset.filter_map]; simp
/-- Cardinality of `kEdges` is preserved under `TOHypergraph.toGeneral`. -/
@[grind =] theorem TOHypergraph.card_kEdges_toGeneral (H : TOHypergraph V) (k : ℕ) :
    (H.toGeneral.kEdges k).card = (H.kEdges k).card := by rw [kEdges_toGeneral, Multiset.card_map]
/-- Maximum breadth `bmax` of `H.toGeneral` equals maximum size `smax` of `H`. -/
@[simp, grind =] theorem TOHypergraph.bmax_toGeneral (H : TOHypergraph V) :
    H.toGeneral.bmax = H.smax := by
  simp [GeneralDirectedHypergraph.bmax_def, TOHypergraph.smax_def, Multiset.map_map]
/-- Simplicity is preserved and reflected by `TOHypergraph.toGeneral`. -/
@[simp] theorem TOHypergraph.isSimple_toGeneral_iff (H : TOHypergraph V) :
    H.toGeneral.IsSimple ↔ H.IsSimple := by
  rw [GeneralDirectedHypergraph.isSimple_def, TOHypergraph.isSimple_def, toGeneral_edges,
    Multiset.nodup_map_iff_of_injective (List.map_injective_iff.mpr Finset.singleton_injective)]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun e he ↦ ?_⟩⟩
  rcases Multiset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
  exact (isPartDisjoint_map_singleton_iff e₀).mpr (H.nodup e₀ he₀)

private lemma map_singleton_pmap_choose {e : List (Finset V)} (he : ∀ p ∈ e, p.card = 1) :
    (e.pmap (fun p (hp : p.card = 1) ↦ (Finset.card_eq_one.mp hp).choose) he).map
        (fun v ↦ ({v} : Finset V)) = e :=
  List.ext_getElem (by simp) fun i _ h₂ ↦ by
    simpa using (Finset.card_eq_one.mp (he e[i] (List.getElem_mem h₂))).choose_spec.symm
private lemma pmap_choose_map_singleton (e : List V)
    (he : ∀ p ∈ e.map (fun v ↦ ({v} : Finset V)), p.card = 1) :
    (e.map fun v ↦ ({v} : Finset V)).pmap
        (fun p (hp : p.card = 1) ↦ (Finset.card_eq_one.mp hp).choose) he = e :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp
private lemma multiset_pmap_eq_self {α : Type*} {s : Multiset α} {p : α → Prop}
    {f : ∀ a, p a → α} (hp : ∀ a ∈ s, p a) (hf : ∀ a (ha : p a), f a ha = a) : s.pmap f hp = s := by
  induction s using Multiset.induction_on with | empty => rfl | @cons a s ih => simp [hf, ih]
private lemma multiset_pmap_map {α β : Type*} {s : Multiset α} {g : α → β} {p : β → Prop}
    {f : ∀ b, p b → α} (hp : ∀ b ∈ s.map g, p b) (hfg : ∀ a (ha : p (g a)), f (g a) ha = a) :
    (s.map g).pmap f hp = s := by
  induction s using Multiset.induction_on with | empty => rfl | @cons a s ih => simp [hfg, ih]
/-- Equivalence between `TOHypergraph V` and part-disjoint general directed hypergraphs whose
hyperedges have breadth at least `2` and singleton parts. -/
noncomputable def toHypergraphEquivSingletonParts (V : Type*) :
    TOHypergraph V ≃ {H : GeneralDirectedHypergraph V //
      (∀ e ∈ H.edges, 2 ≤ e.length) ∧ (∀ e ∈ H.edges, ∀ p ∈ e, p.card = 1) ∧
        (∀ e ∈ H.edges, IsPartDisjoint e)} where
  toFun H := ⟨H.toGeneral,
    fun e he ↦ by
      rcases Multiset.mem_map.mp he with ⟨e₀, he₀, rfl⟩; simpa using H.two_le_length e₀ he₀,
    fun e he p hp ↦ by
      rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp with ⟨v, _, rfl⟩; exact Finset.card_singleton v,
    fun e he ↦ by
      rcases Multiset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
      exact (isPartDisjoint_map_singleton_iff e₀).mpr (H.nodup e₀ he₀)⟩
  invFun G :=
    { verts := G.1.verts
      edges := G.1.edges.pmap
        (fun e he ↦ e.pmap (fun p (hp : p.card = 1) ↦ (Finset.card_eq_one.mp hp).choose) he)
        G.2.2.1
      nodup := fun e he ↦ by
        rcases Multiset.mem_pmap.mp he with ⟨e₀, he₀, rfl⟩
        rw [← isPartDisjoint_map_singleton_iff, map_singleton_pmap_choose]; exact G.2.2.2 e₀ he₀
      two_le_length := fun e he ↦ by
        rcases Multiset.mem_pmap.mp he with ⟨e₀, he₀, rfl⟩; simpa using G.2.1 e₀ he₀
      subset_verts := fun e he v hv ↦ by
        rcases Multiset.mem_pmap.mp he with ⟨e₀, he₀, rfl⟩
        have hmem : ({v} : Finset V) ∈ e₀ :=
          map_singleton_pmap_choose (G.2.2.1 e₀ he₀) ▸ List.mem_map_of_mem hv
        exact Finset.singleton_subset_iff.mp (G.1.parts_subset_verts e₀ he₀ {v} hmem) }
  left_inv H := by
    dsimp only; ext1; · rfl
    · exact multiset_pmap_map _ pmap_choose_map_singleton
  right_inv G := by
    apply Subtype.ext; dsimp only; ext1; · rfl
    rw [TOHypergraph.toGeneral_edges, Multiset.map_pmap]
    exact multiset_pmap_eq_self G.2.2.1 fun _ he ↦ map_singleton_pmap_choose he
/-- **Commuting Digraph Diamond**: embedding `D` into `GeneralDirectedHypergraph` via
`HTHypergraph.ofDigraph` agrees identically with embedding `D` via `TOHypergraph.ofDigraph`. -/
theorem HTHypergraph.toGeneral_ofDigraph (verts : Finset V) (D : Digraph V) :
    (HTHypergraph.ofDigraph verts D).toGeneral = (TOHypergraph.ofDigraph verts D).toGeneral := by
  classical
  ext1; · rfl
  change (((verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).val.map
      fun p ↦ ({p.1}, {p.2})).map fun e ↦ [e.1, e.2]) =
    (((verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).val.map
      fun p ↦ [p.1, p.2]).map fun e ↦ e.map fun v ↦ ({v} : Finset V))
  simp [Multiset.map_map]
end SpecializationEquivalences

/-! ### Section 3: Positional/breadth degrees and cropped/strict/tier subhypergraphs -/

section DegreesAndSubhypergraphs
namespace GeneralDirectedHypergraph
section Degrees
variable {V : Type*} [DecidableEq V]

/-- The *breadth-`k` positional degree* `d_i^k(v)` (`1 ≤ i ≤ k`). -/
def posDegree (H : GeneralDirectedHypergraph V) (k i : ℕ) (v : V) : ℕ :=
  if 1 ≤ i ∧ i ≤ k then
    ((H.kEdges k).filter fun e ↦ ∃ hlt : i - 1 < e.length, v ∈ e[i - 1]'hlt).card else 0
/-- Definitional unfolding of `GeneralDirectedHypergraph.posDegree`. -/
lemma posDegree_def (H : GeneralDirectedHypergraph V) (k i : ℕ) (v : V) :
    H.posDegree k i v = if 1 ≤ i ∧ i ≤ k then
      ((H.kEdges k).filter fun e ↦ ∃ hlt : i - 1 < e.length, v ∈ e[i - 1]'hlt).card else 0 := rfl
/-- Vertices outside `H.verts` have positional degree `0`. -/
lemma posDegree_eq_zero_of_notMem {H : GeneralDirectedHypergraph V} {k i : ℕ} {v : V}
    (hv : v ∉ H.verts) : H.posDegree k i v = 0 := by
  rw [posDegree_def]; split_ifs
  · rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]; intro e he
    rcases Multiset.mem_filter.mp he with ⟨heK, hlt, hvp⟩
    exact hv (H.parts_subset_verts e (mem_kEdges.mp heK).1 _ (List.getElem_mem hlt) hvp)
  · rfl
/-- The *breadth-`k` degree* `d^k(v)`, counting breadth-`k` hyperedges containing `v`. -/
def kDegree (H : GeneralDirectedHypergraph V) (k : ℕ) (v : V) : ℕ :=
  ((H.kEdges k).filter fun e ↦ ∃ p ∈ e, v ∈ p).card
/-- Definitional unfolding of `GeneralDirectedHypergraph.kDegree`. -/
lemma kDegree_def (H : GeneralDirectedHypergraph V) (k : ℕ) (v : V) :
    H.kDegree k v = ((H.kEdges k).filter fun e ↦ ∃ p ∈ e, v ∈ p).card := rfl
/-- Vertices outside `H.verts` have breadth-`k` degree `0`. -/
lemma kDegree_eq_zero_of_notMem {H : GeneralDirectedHypergraph V} {k : ℕ} {v : V}
    (hv : v ∉ H.verts) : H.kDegree k v = 0 := by
  rw [kDegree_def, Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]; intro e he
  rcases Multiset.mem_filter.mp he with ⟨heK, p, hp, hvp⟩
  exact hv (H.parts_subset_verts e (mem_kEdges.mp heK).1 p hp hvp)
/-- The *`I`-degree* `d^I(v)` for a finite set of breadths `I`. -/
def iDegree (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (v : V) : ℕ := ∑ k ∈ I, H.kDegree k v
/-- Definitional unfolding of `GeneralDirectedHypergraph.iDegree`. -/
lemma iDegree_def (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (v : V) :
    H.iDegree I v = ∑ k ∈ I, H.kDegree k v := rfl
/-- The *combined degree* `d(v)` across all hyperedge breadths `1 ≤ k ≤ H.bmax`. -/
def combinedDegree (H : GeneralDirectedHypergraph V) (v : V) : ℕ :=
  H.iDegree (Finset.Icc 1 H.bmax) v
/-- Definitional unfolding of `GeneralDirectedHypergraph.combinedDegree`. -/
lemma combinedDegree_def (H : GeneralDirectedHypergraph V) (v : V) :
    H.combinedDegree v = H.iDegree (Finset.Icc 1 H.bmax) v := rfl

private lemma card_filter_eq_sum_ite {α : Type*} (s : Multiset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card = (s.map fun a ↦ if p a then (1 : ℕ) else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp | @cons a s ih => by_cases ha : p a <;> simp [ha, ih, add_comm]

private lemma sum_multiset_map_sum {α β : Type*} (s : Multiset α) (I : Finset β) (f : α → β → ℕ) :
    (s.map fun a ↦ ∑ i ∈ I, f a i).sum = ∑ i ∈ I, (s.map fun a ↦ f a i).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Finset.sum_add_distrib]

/-- Filter-cardinality expression for `GeneralDirectedHypergraph.iDegree`. -/
lemma iDegree_eq_card_filter (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (v : V) :
    H.iDegree I v = (H.edges.filter fun e ↦ e.length ∈ I ∧ ∃ p ∈ e, v ∈ p).card := by
  rw [iDegree_def]
  simp_rw [kDegree_def, kEdges_def, Multiset.filter_filter, card_filter_eq_sum_ite]
  rw [← sum_multiset_map_sum]; congr 1; refine Multiset.map_congr rfl fun e _ ↦ ?_
  by_cases hve : ∃ p ∈ e, v ∈ p
  · by_cases heI : e.length ∈ I
    · have hite : ∀ k ∈ I, (if (∃ p ∈ e, v ∈ p) ∧ e.length = k then (1 : ℕ) else 0) =
          if k = e.length then 1 else 0 := fun k _ ↦ by
        by_cases hk : k = e.length; exacts [by subst hk; simp [hve], by simp [hk, Ne.symm hk]]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' I e.length (fun _ ↦ (1 : ℕ))]
      simp [heI, hve]
    · simp only [heI, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        split_ifs with h; exacts [False.elim (heI (h.2 ▸ hk)), rfl]
  · simp [hve]

/-- Filter-cardinality expression for `GeneralDirectedHypergraph.combinedDegree`. -/
lemma combinedDegree_eq_card_filter (H : GeneralDirectedHypergraph V) (v : V) :
    H.combinedDegree v = (H.edges.filter fun e ↦ ∃ p ∈ e, v ∈ p).card := by
  rw [combinedDegree_def, iDegree_eq_card_filter]; congr 1
  exact Multiset.filter_congr fun e he ↦ by
    simp [Finset.mem_Icc, H.one_le_breadth e he, length_le_bmax he]

/-- When all breadth-`k` hyperedges of `H` are part-disjoint, `d^k(v)` equals the sum of the
positional degrees `d_i^k(v)` over `1 ≤ i ≤ k`. -/
theorem kDegree_eq_sum_posDegree_of_partDisjoint {H : GeneralDirectedHypergraph V} {k : ℕ}
    (hdisj : ∀ e ∈ H.kEdges k, IsPartDisjoint e) (v : V) :
    H.kDegree k v = ∑ i ∈ Finset.Icc 1 k, H.posDegree k i v := by
  rw [kDegree_def, card_filter_eq_sum_ite]
  have hterm : ∀ e ∈ H.kEdges k, (if ∃ p ∈ e, v ∈ p then (1 : ℕ) else 0) =
      ∑ i ∈ Finset.Icc 1 k, if ∃ hlt : i - 1 < e.length, v ∈ e[i - 1]'hlt then 1 else 0 := by
    intro e he
    have hpd := (isPartDisjoint_iff_forall_getElem e).mp (hdisj e he)
    have hlen : e.length = k := (mem_kEdges.mp he).2
    by_cases hve : ∃ p ∈ e, v ∈ p
    · rcases hve with ⟨p, hp, hvp⟩; rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
      have hcongr : ∀ j ∈ Finset.Icc 1 k,
          (if ∃ hlt : j - 1 < e.length, v ∈ e[j - 1]'hlt then (1 : ℕ) else 0) =
            if j = idx + 1 then 1 else 0 := fun j hj ↦ by
        by_cases hj_eq : j = idx + 1
        · subst hj_eq; simp only [Nat.add_sub_cancel]
          rw [ite_eq_left (⟨hidx, hvp⟩ : ∃ hlt : idx < e.length, v ∈ e[idx]'hlt)]; simp
        · rw [Finset.mem_Icc] at hj
          rw [ite_eq_right fun ⟨hlt, hvj⟩ ↦ hpd (j - 1) idx hlt hidx (by omega) v ⟨hvj, hvp⟩,
            ite_eq_right hj_eq]
      rw [ite_eq_left ⟨e[idx], List.getElem_mem hidx, hvp⟩, Finset.sum_congr rfl hcongr,
        Finset.sum_ite_eq' (Finset.Icc 1 k) (idx + 1) (fun _ ↦ (1 : ℕ)),
        ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    · rw [ite_eq_right hve]; symm
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun ⟨hlt, hvj⟩ ↦
        hve ⟨_, List.getElem_mem hlt, hvj⟩
  rw [Multiset.map_congr rfl hterm, sum_multiset_map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; rw [posDegree_def, ite_eq_left hi, card_filter_eq_sum_ite]

/-- In any simple general directed hypergraph `H`, `d^k(v) = ∑ i ∈ Icc 1 k, d_i^k(v)`. -/
theorem IsSimple.kDegree_eq_sum_posDegree {H : GeneralDirectedHypergraph V} (hs : H.IsSimple)
    (k : ℕ) (v : V) : H.kDegree k v = ∑ i ∈ Finset.Icc 1 k, H.posDegree k i v :=
  kDegree_eq_sum_posDegree_of_partDisjoint (fun e he ↦ hs.2 e (mem_kEdges.mp he).1) v
/-- Positional `k`-degree sequence `(d_i^k(v))_{v ∈ H.verts}`. -/
def posDegreeSeq (H : GeneralDirectedHypergraph V) (k i : ℕ) : H.verts → ℕ :=
  fun v ↦ H.posDegree k i v.1
/-- Breadth-`k` degree sequence `(d^k(v))_{v ∈ H.verts}`. -/
def kDegreeSeq (H : GeneralDirectedHypergraph V) (k : ℕ) : H.verts → ℕ := fun v ↦ H.kDegree k v.1
/-- `I`-degree sequence `(d^I(v))_{v ∈ H.verts}`. -/
def iDegreeSeq (H : GeneralDirectedHypergraph V) (I : Finset ℕ) : H.verts → ℕ :=
  fun v ↦ H.iDegree I v.1
/-- Combined degree sequence `(d(v))_{v ∈ H.verts}`. -/
def combinedDegreeSeq (H : GeneralDirectedHypergraph V) : H.verts → ℕ :=
  fun v ↦ H.combinedDegree v.1
end Degrees
end GeneralDirectedHypergraph

section DegreeCompatibility
variable {V : Type*} [DecidableEq V]
/-- Positional degree is preserved under `TOHypergraph.toGeneral`. -/
@[simp] theorem TOHypergraph.posDegree_toGeneral (H : TOHypergraph V) (k i : ℕ) (v : V) :
    H.toGeneral.posDegree k i v = H.posDegree k i v := by
  rw [GeneralDirectedHypergraph.posDegree_def, TOHypergraph.posDegree_def]; split_ifs
  · rw [TOHypergraph.kEdges_toGeneral, Multiset.filter_map, Multiset.card_map]
    exact congrArg _ (Multiset.filter_congr fun e he ↦ by
      simp [(TOHypergraph.mem_kEdges.mp he).2, eq_comm])
  · rfl
/-- Breadth-`k` degree on `H.toGeneral` coincides with `k`-degree on `H : TOHypergraph V`. -/
@[simp] theorem TOHypergraph.kDegree_toGeneral (H : TOHypergraph V) (k : ℕ) (v : V) :
    H.toGeneral.kDegree k v = H.kDegree k v := by
  rw [GeneralDirectedHypergraph.kDegree_def, TOHypergraph.kDegree_def,
    TOHypergraph.kEdges_toGeneral, Multiset.filter_map, Multiset.card_map]
  exact congrArg _ (Multiset.filter_congr fun _ _ ↦ by simp [eq_comm])
/-- `I`-degree is preserved under `TOHypergraph.toGeneral`. -/
@[simp] theorem TOHypergraph.iDegree_toGeneral (H : TOHypergraph V) (I : Finset ℕ) (v : V) :
    H.toGeneral.iDegree I v = H.iDegree I v := by
  simp [GeneralDirectedHypergraph.iDegree_def, TOHypergraph.iDegree_def]
/-- Combined degree is preserved under `TOHypergraph.toGeneral`. -/
@[simp] theorem TOHypergraph.combinedDegree_toGeneral (H : TOHypergraph V) (v : V) :
    H.toGeneral.combinedDegree v = H.combinedDegree v := by
  rw [GeneralDirectedHypergraph.combinedDegree_eq_card_filter,
    TOHypergraph.combinedDegree_eq_card_filter, TOHypergraph.toGeneral_edges,
    Multiset.filter_map, Multiset.card_map]
  exact congrArg _ (Multiset.filter_congr fun _ _ ↦ by simp [eq_comm])
/-- Head degree of a vertex `v` in an `HTHypergraph V`. -/
def HTHypergraph.headDegree (H : HTHypergraph V) (v : V) : ℕ :=
  (H.edges.filter fun e ↦ v ∈ e.1).card
/-- Tail degree of a vertex `v` in an `HTHypergraph V`. -/
def HTHypergraph.tailDegree (H : HTHypergraph V) (v : V) : ℕ :=
  (H.edges.filter fun e ↦ v ∈ e.2).card
/-- Total degree of a vertex `v` in an `HTHypergraph V`. -/
def HTHypergraph.degree (H : HTHypergraph V) (v : V) : ℕ :=
  (H.edges.filter fun e ↦ v ∈ e.1 ∨ v ∈ e.2).card
/-- Under `HTHypergraph.toGeneral`, positional degrees at `1` and `2` and `2`-degree recover
head, tail, and total HT-degrees. -/
theorem HTHypergraph.degree_toGeneral (H : HTHypergraph V) (v : V) :
    H.toGeneral.posDegree 2 1 v = H.headDegree v ∧
      H.toGeneral.posDegree 2 2 v = H.tailDegree v ∧
      H.toGeneral.kDegree 2 v = H.degree v ∧ H.degree v = H.headDegree v + H.tailDegree v := by
  have hk2 : H.toGeneral.kEdges 2 = H.toGeneral.edges :=
    Multiset.filter_eq_self.mpr H.isKBreadthRegular_two_toGeneral
  have hp1 : H.toGeneral.posDegree 2 1 v = H.headDegree v := by
    rw [GeneralDirectedHypergraph.posDegree_def, ite_eq_left ⟨le_rfl, by omega⟩, hk2,
      toGeneral_edges, Multiset.filter_map, Multiset.card_map, headDegree]
    exact congrArg _ (Multiset.filter_congr fun _ _ ↦ by simp)
  have hp2 : H.toGeneral.posDegree 2 2 v = H.tailDegree v := by
    rw [GeneralDirectedHypergraph.posDegree_def, ite_eq_left ⟨by omega, le_rfl⟩, hk2,
      toGeneral_edges, Multiset.filter_map, Multiset.card_map, tailDegree]
    exact congrArg _ (Multiset.filter_congr fun _ _ ↦ by simp)
  have hk : H.toGeneral.kDegree 2 v = H.degree v := by
    rw [GeneralDirectedHypergraph.kDegree_def, hk2, toGeneral_edges, Multiset.filter_map,
      Multiset.card_map, degree]
    exact congrArg _ (Multiset.filter_congr fun _ _ ↦ by simp)
  have hsum := H.toGeneral.kDegree_eq_sum_posDegree_of_partDisjoint (k := 2)
    (fun _ he ↦ H.isPartDisjoint_of_mem_toGeneral (GeneralDirectedHypergraph.mem_kEdges.mp he).1) v
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hsum
  exact ⟨hp1, hp2, hk, by omega⟩
/-- Vertex degree of an `UndirectedHypergraph V`, counting hyperedges containing `v`. -/
def UndirectedHypergraph.degree (H : UndirectedHypergraph V) (v : V) : ℕ :=
  (H.edges.filter fun e ↦ v ∈ e).card
/-- Under `UndirectedHypergraph.toGeneral`, breadth-`1` and combined degrees recover `H.degree v`.
-/
theorem UndirectedHypergraph.degree_toGeneral (H : UndirectedHypergraph V) (v : V) :
    H.toGeneral.posDegree 1 1 v = H.degree v ∧ H.toGeneral.kDegree 1 v = H.degree v ∧
      H.toGeneral.combinedDegree v = H.degree v := by
  have hk1 : H.toGeneral.kEdges 1 = H.toGeneral.edges :=
    Multiset.filter_eq_self.mpr H.isKBreadthRegular_one_toGeneral
  have hdeg : H.toGeneral.kDegree 1 v = H.degree v := by
    rw [GeneralDirectedHypergraph.kDegree_def, hk1, toGeneral_edges, Multiset.filter_map,
      Multiset.card_map, degree, Finset.card_def, Finset.filter_val]
    exact congrArg _ (Multiset.filter_congr fun _ _ ↦ by simp)
  have hsum := H.isSimple_toGeneral.kDegree_eq_sum_posDegree 1 v
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at hsum
  have hcomb : H.toGeneral.combinedDegree v = H.degree v := by
    rw [GeneralDirectedHypergraph.combinedDegree_eq_card_filter, toGeneral_edges,
      Multiset.filter_map, Multiset.card_map, degree, Finset.card_def, Finset.filter_val]
    exact congrArg _ (Multiset.filter_congr fun _ _ ↦ by simp)
  exact ⟨hsum.symm.trans hdeg, hdeg, hcomb⟩
end DegreeCompatibility

section Subhypergraphs
/-- Restrict a general hyperedge `e` to `W` by intersecting parts with `W` and dropping `∅`. -/
def cropGenEdge {V : Type*} [DecidableEq V] (W : Finset V) (e : List (Finset V)) :
    List (Finset V) := (e.map (· ∩ W)).filter fun p ↦ p.Nonempty
/-- Definitional unfolding of `cropGenEdge`. -/
lemma cropGenEdge_def {V : Type*} [DecidableEq V] (W : Finset V) (e : List (Finset V)) :
    cropGenEdge W e = (e.map (· ∩ W)).filter fun p ↦ p.Nonempty := rfl
/-- Cropping `[]` yields `[]`. -/
@[simp, grind =] lemma cropGenEdge_nil {V : Type*} [DecidableEq V] (W : Finset V) :
    cropGenEdge W ([] : List (Finset V)) = [] := rfl
/-- Stepwise recursion for `cropGenEdge` on `p :: ps`. -/
lemma cropGenEdge_cons {V : Type*} [DecidableEq V] (W p : Finset V) (ps : List (Finset V)) :
    cropGenEdge W (p :: ps) =
      if (p ∩ W).Nonempty then (p ∩ W) :: cropGenEdge W ps else cropGenEdge W ps := by
  rw [cropGenEdge_def, List.map_cons, List.filter_cons]
  by_cases h : (p ∩ W).Nonempty <;> simp [h, cropGenEdge_def]
/-- Membership in `cropGenEdge W e`. -/
lemma mem_cropGenEdge_iff {V : Type*} [DecidableEq V] {W : Finset V} {e : List (Finset V)}
    {q : Finset V} : q ∈ cropGenEdge W e ↔ q.Nonempty ∧ ∃ p ∈ e, p ∩ W = q := by
  simp [cropGenEdge_def, and_comm]
/-- Cropping never increases hyperedge breadth. -/
theorem length_cropGenEdge_le {V : Type*} [DecidableEq V] (W : Finset V) (e : List (Finset V)) :
    (cropGenEdge W e).length ≤ e.length := (List.length_filter_le _ _).trans (by simp)
/-- Cropping preserves part-disjointness. -/
theorem IsPartDisjoint.cropGenEdge {V : Type*} [DecidableEq V] {e : List (Finset V)}
    (hd : IsPartDisjoint e) (W : Finset V) : IsPartDisjoint (cropGenEdge W e) := by
  rw [isPartDisjoint_def] at hd ⊢; refine List.Pairwise.filter _ (List.pairwise_map.mpr ?_)
  exact hd.imp fun hdisj ↦ hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
/-- On singleton-part hyperedges, `cropGenEdge` agrees with list vertex filtering. -/
lemma cropGenEdge_map_singleton {V : Type*} [DecidableEq V] (W : Finset V) (e : List V) :
    cropGenEdge W (e.map fun v ↦ ({v} : Finset V)) =
      (e.filter (· ∈ W)).map fun v ↦ ({v} : Finset V) := by
  induction e with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, cropGenEdge_cons, List.filter_cons, ih]
    by_cases hv : v ∈ W
    · rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv)]
      simp [hv, Finset.singleton_nonempty]
    · rw [Finset.singleton_inter_of_notMem hv]; simp [hv]

namespace GeneralDirectedHypergraph
section VertexInduced
variable {V : Type*} [DecidableEq V]
/-- The *cropped subhypergraph* `H|_W^c` induced by `W`, keeping cropped edges of size `≥ 2`. -/
def croppedSubhypergraph (H : GeneralDirectedHypergraph V) (W : Finset V) :
    GeneralDirectedHypergraph V where
  verts := H.verts ∩ W
  edges := (H.edges.map (cropGenEdge W)).filter fun e ↦ 2 ≤ edgeSize e
  one_le_breadth e he := by
    have h2 := (Multiset.mem_filter.mp he).2; rcases e with _ | _ <;> simp at h2 ⊢
  parts_nonempty e he _ hq := by
    rcases Multiset.mem_map.mp (Multiset.mem_filter.mp he).1 with ⟨_, _, rfl⟩
    exact (mem_cropGenEdge_iff.mp hq).1
  parts_subset_verts e he _ hq := by
    rcases Multiset.mem_map.mp (Multiset.mem_filter.mp he).1 with ⟨e₀, he₀, rfl⟩
    rcases (mem_cropGenEdge_iff.mp hq).2 with ⟨p, hp, rfl⟩
    exact Finset.inter_subset_inter_right (H.parts_subset_verts e₀ he₀ p hp)
  two_le_size _ he := (Multiset.mem_filter.mp he).2
/-- Vertex set of `croppedSubhypergraph`. -/
@[simp, grind =] lemma croppedSubhypergraph_verts (H : GeneralDirectedHypergraph V)
    (W : Finset V) : (H.croppedSubhypergraph W).verts = H.verts ∩ W := rfl
/-- Hyperedge multiset of `croppedSubhypergraph`. -/
@[simp, grind =] lemma croppedSubhypergraph_edges (H : GeneralDirectedHypergraph V)
    (W : Finset V) : (H.croppedSubhypergraph W).edges =
      (H.edges.map (cropGenEdge W)).filter fun e ↦ 2 ≤ edgeSize e := rfl
/-- The *strict subhypergraph* `H|_W^s` induced by `W`, keeping hyperedges wholly inside `W`. -/
def strictSubhypergraph (H : GeneralDirectedHypergraph V) (W : Finset V) :
    GeneralDirectedHypergraph V where
  verts := H.verts ∩ W
  edges := H.edges.filter fun e ↦ ∀ p ∈ e, p ⊆ W
  one_le_breadth e he := H.one_le_breadth e (Multiset.mem_of_mem_filter he)
  parts_nonempty e he := H.parts_nonempty e (Multiset.mem_of_mem_filter he)
  parts_subset_verts e he p hp := Finset.subset_inter
    (H.parts_subset_verts e (Multiset.mem_of_mem_filter he) p hp)
    ((Multiset.mem_filter.mp he).2 p hp)
  two_le_size e he := H.two_le_size e (Multiset.mem_of_mem_filter he)
/-- Vertex set of `strictSubhypergraph`. -/
@[simp, grind =] lemma strictSubhypergraph_verts (H : GeneralDirectedHypergraph V)
    (W : Finset V) : (H.strictSubhypergraph W).verts = H.verts ∩ W := rfl
/-- Hyperedge membership in `strictSubhypergraph`. -/
@[simp, grind =] lemma mem_strictSubhypergraph_edges {H : GeneralDirectedHypergraph V}
    {W : Finset V} {e : List (Finset V)} :
    e ∈ (H.strictSubhypergraph W).edges ↔ e ∈ H.edges ∧ ∀ p ∈ e, p ⊆ W := by
  simp [strictSubhypergraph]
/-- `H.strictSubhypergraph W` is a subhypergraph of `H`. -/
theorem strictSubhypergraph_le (H : GeneralDirectedHypergraph V) (W : Finset V) :
    H.strictSubhypergraph W ≤ H := ⟨Finset.inter_subset_left, Multiset.filter_le _ _⟩
end VertexInduced

section TierSubhypergraphs
variable {V : Type*}
/-- Edge-induced subhypergraph of `H : GeneralDirectedHypergraph V` for `E' ≤ H.edges`. -/
noncomputable def edgeInducedSubhypergraph (H : GeneralDirectedHypergraph V)
    (E' : Multiset (List (Finset V))) (hE' : E' ≤ H.edges) : GeneralDirectedHypergraph V := by
  classical exact
    { verts := H.verts.filter fun v ↦ ∃ e ∈ E', ∃ p ∈ e, v ∈ p
      edges := E'
      one_le_breadth := fun e he ↦ H.one_le_breadth e (Multiset.mem_of_le hE' he)
      parts_nonempty := fun e he ↦ H.parts_nonempty e (Multiset.mem_of_le hE' he)
      parts_subset_verts := fun e he p hp v hvp ↦ Finset.mem_filter.mpr
        ⟨H.parts_subset_verts e (Multiset.mem_of_le hE' he) p hp hvp, e, he, p, hp, hvp⟩
      two_le_size := fun e he ↦ H.two_le_size e (Multiset.mem_of_le hE' he) }
/-- Hyperedges of `edgeInducedSubhypergraph`. -/
@[simp, grind =] lemma edgeInducedSubhypergraph_edges (H : GeneralDirectedHypergraph V)
    (E' : Multiset (List (Finset V))) (hE' : E' ≤ H.edges) :
    (H.edgeInducedSubhypergraph E' hE').edges = E' := by classical rfl
/-- Vertex membership in `edgeInducedSubhypergraph`. -/
@[simp, grind =] lemma mem_edgeInducedSubhypergraph_verts {H : GeneralDirectedHypergraph V}
    {E' : Multiset (List (Finset V))} {hE' : E' ≤ H.edges} {v : V} :
    v ∈ (H.edgeInducedSubhypergraph E' hE').verts ↔ ∃ e ∈ E', ∃ p ∈ e, v ∈ p := by
  classical
  change v ∈ H.verts.filter (fun v ↦ ∃ e ∈ E', ∃ p ∈ e, v ∈ p) ↔ _
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨e, he, p, hp, hvp⟩; exact H.parts_subset_verts e (Multiset.mem_of_le hE' he) p hp hvp
/-- The *breadth-`k` tier subhypergraph* `H^k` induced by `H.kEdges k`. -/
noncomputable def kTierSubhypergraph (H : GeneralDirectedHypergraph V) (k : ℕ) :
    GeneralDirectedHypergraph V := H.edgeInducedSubhypergraph (H.kEdges k) (Multiset.filter_le _ _)
/-- Hyperedges of `kTierSubhypergraph`. -/
@[simp, grind =] lemma kTierSubhypergraph_edges (H : GeneralDirectedHypergraph V) (k : ℕ) :
    (H.kTierSubhypergraph k).edges = H.kEdges k :=
  edgeInducedSubhypergraph_edges H (H.kEdges k) (Multiset.filter_le _ _)
/-- `H.kTierSubhypergraph k` is `k`-breadth-regular. -/
theorem isKBreadthRegular_kTierSubhypergraph (H : GeneralDirectedHypergraph V) (k : ℕ) :
    (H.kTierSubhypergraph k).IsKBreadthRegular k :=
  fun _ he ↦ (mem_kEdges.mp (kTierSubhypergraph_edges H k ▸ he)).2
/-- Breadth-`k` hyperedges of `H.kTierSubhypergraph k` equal `H.kEdges k`. -/
@[simp] lemma kEdges_kTierSubhypergraph_self (H : GeneralDirectedHypergraph V) (k : ℕ) :
    (H.kTierSubhypergraph k).kEdges k = H.kEdges k := by
  rw [kEdges_def, kTierSubhypergraph_edges, Multiset.filter_eq_self]
  exact fun _ he ↦ (mem_kEdges.mp he).2
/-- The *`I`-tier subhypergraph* `H^I` induced by hyperedges of `H` whose breadth belongs to `I`. -/
noncomputable def iTierSubhypergraph (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    GeneralDirectedHypergraph V :=
  H.edgeInducedSubhypergraph (H.edges.filter fun e ↦ e.length ∈ I) (Multiset.filter_le _ _)
/-- Hyperedges of `iTierSubhypergraph`. -/
@[simp, grind =] lemma iTierSubhypergraph_edges (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    (H.iTierSubhypergraph I).edges = H.edges.filter fun e ↦ e.length ∈ I :=
  edgeInducedSubhypergraph_edges H _ (Multiset.filter_le _ _)
end TierSubhypergraphs
end GeneralDirectedHypergraph

/-- Cropping commutes with `TOHypergraph.toGeneral`. -/
theorem TOHypergraph.croppedSubhypergraph_toGeneral {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (W : Finset V) :
    (H.croppedSubhypergraph W).toGeneral = H.toGeneral.croppedSubhypergraph W := by
  ext1; · rfl
  simp only [TOHypergraph.toGeneral_edges, TOHypergraph.croppedSubhypergraph_edges,
    GeneralDirectedHypergraph.croppedSubhypergraph_edges, Multiset.map_map,
    Multiset.filter_map, Function.comp_def]
  simp_rw [cropGenEdge_map_singleton, edgeSize_map_singleton]
/-- Strict vertex restriction commutes with `TOHypergraph.toGeneral`. -/
theorem TOHypergraph.strictSubhypergraph_toGeneral {V : Type*} [DecidableEq V]
    (H : TOHypergraph V) (W : Finset V) :
    (H.strictSubhypergraph W).toGeneral = H.toGeneral.strictSubhypergraph W := by
  ext1; · rfl
  simp only [TOHypergraph.toGeneral_edges, TOHypergraph.strictSubhypergraph_def,
    GeneralDirectedHypergraph.strictSubhypergraph, Multiset.filter_map]
  exact congrArg _ (Multiset.filter_congr fun _ _ ↦ by simp [Finset.singleton_subset_iff])
/-- Concrete witness on `Fin 4` showing that `cropGenEdge` and `croppedSubhypergraph` can strictly
reduce hyperedge breadth both from `3` to `2` and from `2` to `1` while keeping size `≥ 2`. -/
theorem exists_croppedSubhypergraph_breadth_decrease :
    ∃ (H : GeneralDirectedHypergraph (Fin 4)) (W : Finset (Fin 4))
      (e₃ e₂ : List (Finset (Fin 4))), H.IsSimple ∧ e₃ ∈ H.edges ∧ e₂ ∈ H.edges ∧
      edgeBreadth e₃ = 3 ∧ edgeBreadth (cropGenEdge W e₃) = 2 ∧
      cropGenEdge W e₃ ∈ (H.croppedSubhypergraph W).edges ∧
      edgeBreadth e₂ = 2 ∧ edgeBreadth (cropGenEdge W e₂) = 1 ∧
      cropGenEdge W e₂ ∈ (H.croppedSubhypergraph W).edges := by
  let e₃ : List (Finset (Fin 4)) := [{0}, {1}, {2}]
  let e₂ : List (Finset (Fin 4)) := [{0, 1}, {3}]
  let W : Finset (Fin 4) := {0, 1}
  let H : GeneralDirectedHypergraph (Fin 4) :=
    { verts := Finset.univ, edges := {e₃, e₂}
      one_le_breadth := by decide, parts_nonempty := by decide
      parts_subset_verts := fun _ _ _ _ _ _ ↦ Finset.mem_univ _, two_le_size := by decide }
  refine ⟨H, W, e₃, e₂, ⟨by decide, fun e _ ↦ by rw [isPartDisjoint_def]; revert e; decide⟩,
    by simp [H], by simp [H], by decide, by decide, ?_, by decide, by decide, ?_⟩ <;>
    { rw [GeneralDirectedHypergraph.croppedSubhypergraph_edges, Multiset.mem_filter]
      exact ⟨Multiset.mem_map_of_mem _ (by simp [H]), by decide⟩ }
end Subhypergraphs
end DegreesAndSubhypergraphs

/-! ### Section 4: Multinomial breadth-`k` edge counts and generalized densities -/

section MultinomialCountsAndDensities
/-- All valid `k`-tuples of positive part sizes `(p₁, ..., pₖ)` on `n` vertices (`1 < ∑ p ≤ n`). -/
def validPartSizes (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun p ↦
    1 < (∑ x : Fin k, p x) ∧ (∑ x : Fin k, p x) ≤ n
/-- Definitional unfolding of `validPartSizes`. -/
lemma validPartSizes_def (n k : ℕ) : validPartSizes n k =
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun p ↦
      1 < (∑ x : Fin k, p x) ∧ (∑ x : Fin k, p x) ≤ n := rfl
/-- Membership characterization for `validPartSizes n k`. -/
@[simp, grind =] lemma mem_validPartSizes {n k : ℕ} {p : Fin k → ℕ} :
    p ∈ validPartSizes n k ↔
      (∀ x : Fin k, 1 ≤ p x) ∧ 1 < (∑ x : Fin k, p x) ∧ (∑ x : Fin k, p x) ≤ n := by
  rw [validPartSizes_def, Finset.mem_filter, Fintype.mem_piFinset]; simp only [Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ (h1 x).1, h2⟩, fun ⟨hpos, hgt, hle⟩ ↦ ⟨fun x ↦ ⟨hpos x,
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans hle⟩, hgt, hle⟩⟩
/-- Maximum number of breadth-`k` hyperedges in a simple general directed hypergraph on `n`
vertices. -/
def maxGenKEdgesCard (n k : ℕ) : ℕ := ∑ p ∈ validPartSizes n k,
  n.factorial / ((∏ x : Fin k, (p x).factorial) * (n - ∑ x : Fin k, p x).factorial)
/-- Definitional unfolding of `maxGenKEdgesCard`. -/
lemma maxGenKEdgesCard_def (n k : ℕ) : maxGenKEdgesCard n k = ∑ p ∈ validPartSizes n k,
    n.factorial / ((∏ x : Fin k, (p x).factorial) * (n - ∑ x : Fin k, p x).factorial) := rfl
/-- Maximum number of breadth-`k` hyperedges in a simple general directed hypergraph on `verts`. -/
def maxGenKEdges (V : Type*) (verts : Finset V) (k : ℕ) : ℕ := maxGenKEdgesCard verts.card k
/-- Definitional unfolding of `maxGenKEdges`. -/
lemma maxGenKEdges_def (V : Type*) (verts : Finset V) (k : ℕ) :
    maxGenKEdges V verts k = maxGenKEdgesCard verts.card k := rfl

private lemma sum_lt_castSucc {k : ℕ} (p : Fin (k + 1) → ℕ) (x : Fin k) :
    (∑ y ∈ Finset.univ.filter (· < x.castSucc), p y) =
      ∑ z ∈ Finset.univ.filter (· < x), p z.castSucc := by
  rw [show Finset.univ.filter (· < x.castSucc) = (Finset.univ.filter (· < x)).map Fin.castSuccEmb by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castSuccEmb_apply]
    exact ⟨fun hy ↦ ⟨⟨y.1, lt_trans hy x.2⟩, hy, rfl⟩,
      fun ⟨z, hz, hy⟩ ↦ hy ▸ Fin.castSucc_lt_castSucc_iff.mpr hz⟩, Finset.sum_map]; rfl

private lemma sum_lt_last {k : ℕ} (p : Fin (k + 1) → ℕ) :
    (∑ y ∈ Finset.univ.filter (· < Fin.last k), p y) = ∑ z : Fin k, p z.castSucc := by
  rw [show Finset.univ.filter (· < Fin.last k) = Finset.univ.map Fin.castSuccEmb by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castSuccEmb_apply]
    exact ⟨fun hy ↦ ⟨⟨y.1, hy⟩, rfl⟩, fun ⟨z, hy⟩ ↦ hy ▸ Fin.castSucc_lt_last z⟩,
    Finset.sum_map]; rfl

private lemma prod_choose_mul_factorials {n k : ℕ} {p : Fin k → ℕ}
    (hle : (∑ x : Fin k, p x) ≤ n) :
    (∏ x : Fin k, (n - ∑ y ∈ Finset.univ.filter (· < x), p y).choose (p x)) *
      ((∏ x : Fin k, (p x).factorial) * (n - ∑ x : Fin k, p x).factorial) = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc] at hle ⊢; rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp_rw [sum_lt_castSucc, sum_lt_last]
    set S := ∑ x : Fin k, p x.castSucc
    set P := ∏ x : Fin k, (n - ∑ z ∈ Finset.univ.filter (· < x), p z.castSucc).choose (p x.castSucc)
    set F := ∏ x : Fin k, (p x.castSucc).factorial
    have hsub : n - (S + p (Fin.last k)) = (n - S) - p (Fin.last k) := by omega
    have hchoose := Nat.choose_mul_factorial_mul_factorial (show p (Fin.last k) ≤ n - S by omega)
    rw [hsub]
    calc (P * (n - S).choose (p (Fin.last k))) *
          ((F * (p (Fin.last k)).factorial) * ((n - S) - p (Fin.last k)).factorial)
        = P * (F * ((n - S).choose (p (Fin.last k)) * (p (Fin.last k)).factorial *
            ((n - S) - p (Fin.last k)).factorial)) := by ring
      _ = P * (F * (n - S).factorial) := by rw [hchoose]
      _ = n.factorial := ih (by omega)

/-- **Telescoping binomial product identity**: for `p : Fin k → ℕ` with `∑ x, p x ≤ n`, choosing
`p₀, ..., pₖ₋₁` disjoint vertices sequentially equals `n! / ((∏ x, (p x)!) * (n - ∑ x, p x)!)`. -/
theorem prod_choose_partSizes_eq_div_factorial {n k : ℕ} {p : Fin k → ℕ}
    (hle : (∑ x : Fin k, p x) ≤ n) :
    (∏ x : Fin k, (n - ∑ y ∈ Finset.univ.filter (· < x), p y).choose (p x)) =
      n.factorial / ((∏ x : Fin k, (p x).factorial) * (n - ∑ x : Fin k, p x).factorial) := by
  have hden_pos : 0 < (∏ x : Fin k, (p x).factorial) * (n - ∑ x : Fin k, p x).factorial :=
    Nat.mul_pos (Finset.prod_pos fun x _ ↦ Nat.factorial_pos (p x)) (Nat.factorial_pos _)
  rw [← prod_choose_mul_factorials hle, Nat.mul_div_cancel _ hden_pos]

/-- Specialization of the telescoping binomial product identity to `p ∈ validPartSizes n k`, and
bridge to `Nat.multinomial` via `Fin.snoc`. -/
theorem prod_choose_eq_multinomial_of_mem_validPartSizes {n k : ℕ} {p : Fin k → ℕ}
    (hp : p ∈ validPartSizes n k) :
    (∏ x : Fin k, (n - ∑ y ∈ Finset.univ.filter (· < x), p y).choose (p x)) =
      n.factorial / ((∏ x : Fin k, (p x).factorial) * (n - ∑ x : Fin k, p x).factorial) ∧
    n.factorial / ((∏ x : Fin k, (p x).factorial) * (n - ∑ x : Fin k, p x).factorial) =
      Nat.multinomial Finset.univ (Fin.snoc p (n - ∑ x : Fin k, p x)) := by
  have hle : (∑ x : Fin k, p x) ≤ n := (mem_validPartSizes.mp hp).2.2
  refine ⟨prod_choose_partSizes_eq_div_factorial hle, ?_⟩
  rw [Nat.multinomial, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [Nat.add_sub_of_le hle]

/-- All part-disjoint lists of `k` subsets of `S` with prescribed part sizes `p`. -/
noncomputable def partListsOfSizes {V : Type*} :
    ∀ (k : ℕ), Finset V → (Fin k → ℕ) → Finset (List (Finset V))
  | 0, _, _ => {[]}
  | k + 1, S, p => by
      classical exact (S.powersetCard (p 0)).biUnion fun q ↦
        (partListsOfSizes k (S \ q) (p ∘ Fin.succ)).image (q :: ·)

private lemma mem_partListsOfSizes {V : Type*} {k : ℕ} {S : Finset V} {p : Fin k → ℕ}
    {e : List (Finset V)} : e ∈ partListsOfSizes k S p ↔
      e.length = k ∧ (∀ i : Fin k, ∀ hlt : i.1 < e.length, (e[i.1]'hlt).card = p i) ∧
        (∀ q ∈ e, q ⊆ S) ∧ IsPartDisjoint e := by
  induction k generalizing S e with
  | zero =>
    rw [partListsOfSizes, Finset.mem_singleton]
    refine ⟨?_, fun ⟨hlen, _, _, _⟩ ↦ List.length_eq_zero_iff.mp hlen⟩
    rintro rfl
    exact ⟨rfl, fun i ↦ Fin.elim0 i, fun _ h ↦ False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
  | succ k ih =>
    classical
    change e ∈ (S.powersetCard (p 0)).biUnion (fun q ↦
      (partListsOfSizes k (S \ q) (p ∘ Fin.succ)).image (q :: ·)) ↔ _
    rw [Finset.mem_biUnion]; constructor
    · rintro ⟨q, hq, hmem⟩; rw [Finset.mem_powersetCard] at hq
      rcases Finset.mem_image.mp hmem with ⟨rest, hrest, rfl⟩
      rcases ih.mp hrest with ⟨hlen, hcards, hsub, hdisj⟩
      refine ⟨by simp [hlen], fun i hlt ↦ ?_, fun r hr ↦ ?_, ?_⟩
      · rcases i with ⟨_ | j, hi⟩
        exacts [hq.2, hcards ⟨j, Nat.lt_of_succ_lt_succ hi⟩ (Nat.lt_of_succ_lt_succ hlt)]
      · rcases List.mem_cons.mp hr with rfl | hr
        exacts [hq.1, (hsub r hr).trans Finset.sdiff_subset]
      · rw [isPartDisjoint_def, List.pairwise_cons]
        exact ⟨fun r hr ↦ Finset.disjoint_sdiff.mono_right (hsub r hr), hdisj⟩
    · rintro ⟨hlen, hcards, hsub, hdisj⟩; rcases e with _ | ⟨q, rest⟩; · simp at hlen
      rw [isPartDisjoint_def, List.pairwise_cons] at hdisj
      refine ⟨q, Finset.mem_powersetCard.mpr ⟨hsub q List.mem_cons_self,
          hcards 0 (Nat.zero_lt_succ _)⟩,
        Finset.mem_image.mpr ⟨rest, ih.mpr ⟨Nat.succ.inj hlen,
          fun j hj ↦ hcards j.succ (Nat.succ_lt_succ hj), fun r hr ↦
            Finset.subset_sdiff.mpr ⟨hsub r (List.mem_cons_of_mem q hr), (hdisj.1 r hr).symm⟩,
          hdisj.2⟩, rfl⟩⟩

private lemma sum_lt_succ {k : ℕ} (p : Fin (k + 1) → ℕ) (j : Fin k) :
    (∑ y ∈ Finset.univ.filter (· < j.succ), p y) =
      p 0 + ∑ w ∈ Finset.univ.filter (· < j), p w.succ := by
  have h0lt : (0 : Fin (k + 1)) < j.succ := Fin.succ_pos j
  simp only [Finset.sum_filter, Fin.sum_univ_succ, h0lt, ↓reduceIte, Fin.succ_lt_succ_iff]

private lemma card_partListsOfSizes {V : Type*} (k : ℕ) (S : Finset V) (p : Fin k → ℕ) :
    (partListsOfSizes k S p).card =
      ∏ x : Fin k, (S.card - ∑ y ∈ Finset.univ.filter (· < x), p y).choose (p x) := by
  induction k generalizing S with
  | zero => simp [partListsOfSizes]
  | succ k ih =>
    classical
    change ((S.powersetCard (p 0)).biUnion fun q ↦
      (partListsOfSizes k (S \ q) (p ∘ Fin.succ)).image (q :: ·)).card = _
    have hdisj : ((S.powersetCard (p 0) : Set (Finset V)).PairwiseDisjoint fun q ↦
        (partListsOfSizes k (S \ q) (p ∘ Fin.succ)).image (q :: ·)) := by
      intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro e he₁ he₂; rcases Finset.mem_image.mp he₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨_, _, heq⟩; exact hne (List.cons.inj heq).1.symm
    rw [Finset.card_biUnion hdisj, Fin.prod_univ_succ]
    have h0 : Finset.univ.filter (· < (0 : Fin (k + 1))) = ∅ := by ext; simp
    rw [h0, Finset.sum_empty, Nat.sub_zero]; simp_rw [sum_lt_succ]
    by_cases hp0 : p 0 ≤ S.card
    · have hcongr : ∀ q ∈ S.powersetCard (p 0),
          ((partListsOfSizes k (S \ q) (p ∘ Fin.succ)).image (q :: ·)).card =
            ∏ j : Fin k,
              (S.card - (p 0 + ∑ w ∈ Finset.univ.filter (· < j), p w.succ)).choose (p j.succ) := by
        intro q hq; rw [Finset.mem_powersetCard] at hq
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih,
          Finset.card_sdiff_of_subset hq.1, hq.2]
        exact Finset.prod_congr rfl fun _ _ ↦ by dsimp only [Function.comp_apply]; rw [Nat.sub_sub]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    · rw [Finset.powersetCard_eq_empty.mpr (Nat.lt_of_not_ge hp0), Finset.sum_empty,
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hp0), zero_mul]

private lemma edgeSize_eq_sum_fin {V : Type*} :
    ∀ (e : List (Finset V)) (k : ℕ) (p : Fin k → ℕ),
      e.length = k → (∀ i : Fin k, ∀ hlt : i.1 < e.length, (e[i.1]'hlt).card = p i) →
      edgeSize e = ∑ i : Fin k, p i
  | [], 0, _, _, _ => by simp
  | [], _ + 1, _, hlen, _ | _ :: _, 0, _, hlen, _ => by simp at hlen
  | q :: rest, k + 1, p, hlen, hc => by
      have h0 : q.card = p 0 := hc ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ _)
      rw [edgeSize_cons, Fin.sum_univ_succ, h0, add_right_inj]
      exact edgeSize_eq_sum_fin rest k (p ∘ Fin.succ) (Nat.succ.inj hlen)
        fun j hj ↦ hc j.succ (Nat.succ_lt_succ hj)

/-- The finite set of all valid part-disjoint breadth-`k` hyperedges supported on `verts`. -/
noncomputable def validSimpleGenKEdges {V : Type*} (verts : Finset V) (k : ℕ) :
    Finset (List (Finset V)) := by
  classical exact (validPartSizes verts.card k).biUnion (partListsOfSizes k verts)
/-- Characterization of membership in `validSimpleGenKEdges verts k`. -/
theorem mem_validSimpleGenKEdges {V : Type*} {verts : Finset V} {k : ℕ} {e : List (Finset V)} :
    e ∈ validSimpleGenKEdges verts k ↔ e.length = k ∧ (∀ q ∈ e, q.Nonempty) ∧
      (∀ q ∈ e, q ⊆ verts) ∧ 2 ≤ edgeSize e ∧ IsPartDisjoint e := by
  classical
  change e ∈ (validPartSizes verts.card k).biUnion (partListsOfSizes k verts) ↔ _
  rw [Finset.mem_biUnion]; constructor
  · rintro ⟨p, hp, he⟩; rw [mem_validPartSizes] at hp; rw [mem_partListsOfSizes] at he
    rcases he with ⟨hlen, hcards, hsub, hdisj⟩
    have hsize := edgeSize_eq_sum_fin e k p hlen hcards
    refine ⟨hlen, fun q hq ↦ ?_, hsub, by omega, hdisj⟩
    rcases List.mem_iff_getElem.mp hq with ⟨idx, hidx, rfl⟩
    have hc : e[idx].card = p ⟨idx, hlen ▸ hidx⟩ := hcards ⟨idx, hlen ▸ hidx⟩ hidx
    exact Finset.card_pos.mp ((hp.1 ⟨idx, hlen ▸ hidx⟩).trans_eq hc.symm)
  · rintro ⟨hlen, hne, hsub, hsize, hdisj⟩
    let p : Fin k → ℕ := fun i ↦ (e[i.1]'(hlen ▸ i.2)).card
    have hsum_p : edgeSize e = ∑ i : Fin k, p i := edgeSize_eq_sum_fin e k p hlen fun _ _ ↦ rfl
    have hle_verts : edgeSize e ≤ verts.card := by
      rw [← card_edgeSupport_of_isPartDisjoint hdisj]
      exact Finset.card_le_card fun v hv ↦
        let ⟨q, hq, hvq⟩ := mem_edgeSupport.mp hv; hsub q hq hvq
    refine ⟨p, mem_validPartSizes.mpr ⟨fun i ↦ Finset.Nonempty.card_pos
      (hne _ (List.getElem_mem (hlen ▸ i.2))), by omega, by omega⟩,
      mem_partListsOfSizes.mpr ⟨hlen, fun _ _ ↦ rfl, hsub, hdisj⟩⟩

/-- **Main Counting Theorem**: the number of valid part-disjoint breadth-`k` hyperedges on a
finite vertex set `verts` equals `maxGenKEdges V verts k`. -/
theorem card_validSimpleGenKEdges {V : Type*} (verts : Finset V) (k : ℕ) :
    (validSimpleGenKEdges verts k).card = maxGenKEdges V verts k := by
  classical
  change ((validPartSizes verts.card k).biUnion (partListsOfSizes k verts)).card = _
  have hdisj : ((validPartSizes verts.card k : Set (Fin k → ℕ)).PairwiseDisjoint
      (partListsOfSizes k verts)) := by
    intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro e he₁ he₂; rw [mem_partListsOfSizes] at he₁ he₂; refine hne (funext fun i ↦ ?_)
    have hlt : i.1 < e.length := he₁.1 ▸ i.2; exact (he₁.2.1 i hlt).symm.trans (he₂.2.1 i hlt)
  rw [Finset.card_biUnion hdisj, maxGenKEdges_def, maxGenKEdgesCard_def]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [card_partListsOfSizes,
      prod_choose_partSizes_eq_div_factorial (mem_validPartSizes.mp hp).2.2]

private lemma toFinset_kEdges_subset {V : Type*} [DecidableEq V] {H : GeneralDirectedHypergraph V}
    (hs : H.IsSimple) (k : ℕ) : (H.kEdges k).toFinset ⊆ validSimpleGenKEdges H.verts k := by
  intro e he; rw [Multiset.mem_toFinset, GeneralDirectedHypergraph.mem_kEdges] at he
  exact mem_validSimpleGenKEdges.mpr ⟨he.2, H.parts_nonempty e he.1, H.parts_subset_verts e he.1,
    H.two_le_size e he.1, hs.2 e he.1⟩
/-- In any simple `GeneralDirectedHypergraph V`, the number of breadth-`k` hyperedges is at most
`maxGenKEdges V H.verts k`. -/
theorem card_kEdges_le_maxGenKEdges {V : Type*} {H : GeneralDirectedHypergraph V}
    (hs : H.IsSimple) (k : ℕ) : (H.kEdges k).card ≤ maxGenKEdges V H.verts k := by
  classical
  rw [← Multiset.toFinset_card_of_nodup (show (H.kEdges k).Nodup from hs.1.filter _),
    ← card_validSimpleGenKEdges H.verts k]
  exact Finset.card_le_card (toFinset_kEdges_subset hs k)
/-- A simple `GeneralDirectedHypergraph V` attains `(H.kEdges k).card = maxGenKEdges V H.verts k`
iff `H` contains every valid part-disjoint breadth-`k` hyperedge on `H.verts`. -/
theorem card_kEdges_eq_maxGenKEdges_iff {V : Type*} {H : GeneralDirectedHypergraph V}
    (hs : H.IsSimple) (k : ℕ) : (H.kEdges k).card = maxGenKEdges V H.verts k ↔
      ∀ e : List (Finset V), e.length = k → (∀ q ∈ e, q.Nonempty) → (∀ q ∈ e, q ⊆ H.verts) →
        2 ≤ edgeSize e → IsPartDisjoint e → e ∈ H.edges := by
  classical
  rw [← Multiset.toFinset_card_of_nodup (show (H.kEdges k).Nodup from hs.1.filter _),
    ← card_validSimpleGenKEdges H.verts k]
  have hsub := toFinset_kEdges_subset hs k
  refine ⟨fun heq e hlen hne hverts hsize hdisj ↦ ?_, fun hall ↦ ?_⟩
  · have hmem : e ∈ (H.kEdges k).toFinset := by
      rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm), mem_validSimpleGenKEdges]
      exact ⟨hlen, hne, hverts, hsize, hdisj⟩
    exact (GeneralDirectedHypergraph.mem_kEdges.mp (Multiset.mem_toFinset.mp hmem)).1
  · refine congrArg Finset.card (Finset.Subset.antisymm hsub fun e he ↦ ?_)
    rcases mem_validSimpleGenKEdges.mp he with ⟨hlen, hne, hverts, hsize, hdisj⟩
    exact Multiset.mem_toFinset.mpr (GeneralDirectedHypergraph.mem_kEdges.mpr
      ⟨hall e hlen hne hverts hsize hdisj, hlen⟩)
/-- At breadth `k = 1`, `maxGenKEdgesCard n 1` equals `subedgeCount n = 2 ^ n - n - 1`. -/
@[simp] theorem maxGenKEdgesCard_one (n : ℕ) : maxGenKEdgesCard n 1 = subedgeCount n := by
  rw [maxGenKEdgesCard_def, subedgeCount_eq_sum_choose]
  refine Finset.sum_bij (fun p _ ↦ p 0) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun x ↦ (Subsingleton.elim x 0) ▸ h) (fun m hm ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_validPartSizes, Fin.sum_univ_one] at hp; exact Finset.mem_Icc.mpr ⟨hp.2.1, hp.2.2⟩
  · rw [Finset.mem_Icc] at hm
    exact ⟨fun _ ↦ m, mem_validPartSizes.mpr
      ⟨fun _ ↦ by omega, by rw [Fin.sum_univ_one]; omega⟩, rfl⟩
  · rw [mem_validPartSizes, Fin.sum_univ_one] at hp
    rw [Fin.prod_univ_one, Fin.sum_univ_one, ← Nat.choose_eq_factorial_div_factorial hp.2.2]

/-- For `2 ≤ k` and `k ≤ n`, `maxKEdgesCard n k ≤ maxGenKEdgesCard n k`. -/
theorem maxKEdgesCard_le_maxGenKEdgesCard {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    maxKEdgesCard n k ≤ maxGenKEdgesCard n k := by
  rw [maxGenKEdgesCard_def]; let p₁ : Fin k → ℕ := fun _ ↦ 1
  have hp₁ : p₁ ∈ validPartSizes n k := by
    rw [mem_validPartSizes]; simp only [p₁, le_rfl, implies_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, true_and]; omega
  have hterm : n.factorial / ((∏ x : Fin k, (p₁ x).factorial) * (n - ∑ x : Fin k, p₁ x).factorial) =
      maxKEdgesCard n k := by
    simp only [p₁, Nat.factorial_one, Finset.prod_const_one, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [← maxKEdgesCard_mul_factorial_sub hkn, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
  exact hterm ▸ Finset.single_le_sum (f := fun p : Fin k → ℕ ↦
    n.factorial / ((∏ x : Fin k, (p x).factorial) * (n - ∑ x : Fin k, p x).factorial))
    (fun _ _ ↦ Nat.zero_le _) hp₁
/-- For `2 ≤ k` and `k ≤ n`, `maxGenKEdgesCard n k` is strictly positive. -/
theorem maxGenKEdgesCard_pos {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) : 0 < maxGenKEdgesCard n k :=
  lt_of_lt_of_le (maxKEdgesCard_pos n k) (maxKEdgesCard_le_maxGenKEdgesCard hk2 hkn)
/-- Concrete evaluation on `3` vertices at breadth `2`: `maxGenKEdgesCard 3 2 = 12` vs `6`. -/
theorem maxGenKEdgesCard_three_two : maxGenKEdgesCard 3 2 = 12 ∧ maxKEdgesCard 3 2 = 6 :=
  ⟨by decide, by decide⟩

section GeneralDensities
variable {V : Type*}
/-- Generalized `I`-density of a `GeneralDirectedHypergraph V` for a finite breadth set `I`. -/
noncomputable def genIDensity (H : GeneralDirectedHypergraph V) (I : Finset ℕ) : ℝ :=
  (∑ i ∈ I, ((H.kEdges i).card : ℝ)) / (∑ i ∈ I, (maxGenKEdges V H.verts i : ℝ))
/-- Definitional unfolding of `genIDensity`. -/
lemma genIDensity_def (H : GeneralDirectedHypergraph V) (I : Finset ℕ) : genIDensity H I =
    (∑ i ∈ I, ((H.kEdges i).card : ℝ)) / (∑ i ∈ I, (maxGenKEdges V H.verts i : ℝ)) := rfl
/-- Generalized combined density on breadths `Finset.Icc 2 H.bmax`. -/
noncomputable def genCombinedDensity (H : GeneralDirectedHypergraph V) : ℝ :=
  genIDensity H (Finset.Icc 2 H.bmax)
/-- Definitional unfolding of `genCombinedDensity`. -/
lemma genCombinedDensity_def (H : GeneralDirectedHypergraph V) :
    genCombinedDensity H = genIDensity H (Finset.Icc 2 H.bmax) := rfl
/-- Full generalized combined density on all breadths `Finset.Icc 1 H.bmax`. -/
noncomputable def genFullCombinedDensity (H : GeneralDirectedHypergraph V) : ℝ :=
  genIDensity H (Finset.Icc 1 H.bmax)
/-- Definitional unfolding of `genFullCombinedDensity`. -/
lemma genFullCombinedDensity_def (H : GeneralDirectedHypergraph V) :
    genFullCombinedDensity H = genIDensity H (Finset.Icc 1 H.bmax) := rfl
/-- Generalized reduced `k`-density of a `GeneralDirectedHypergraph V`. -/
noncomputable def genReducedKDensity (H : GeneralDirectedHypergraph V) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
    ((subedgeCount k : ℝ) * (maxGenKEdges V H.verts k : ℝ))
/-- Definitional unfolding of `genReducedKDensity`. -/
lemma genReducedKDensity_def (H : GeneralDirectedHypergraph V) (k : ℕ) : genReducedKDensity H k =
    (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
      ((subedgeCount k : ℝ) * (maxGenKEdges V H.verts k : ℝ)) := rfl
/-- Generalized simple `k`-density of a `GeneralDirectedHypergraph V`. -/
noncomputable def genSimpleKDensity (H : GeneralDirectedHypergraph V) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
    (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxGenKEdges V H.verts i : ℝ))
/-- Definitional unfolding of `genSimpleKDensity`. -/
lemma genSimpleKDensity_def (H : GeneralDirectedHypergraph V) (k : ℕ) : genSimpleKDensity H k =
    (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) /
      (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxGenKEdges V H.verts i : ℝ)) := rfl
/-- `genIDensity H I` is always non-negative. -/
theorem genIDensity_nonneg (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    0 ≤ genIDensity H I := div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
/-- For any simple `GeneralDirectedHypergraph V`, `genIDensity H I` lies in `[0, 1]`. -/
theorem genIDensity_mem_Icc_of_isSimple {H : GeneralDirectedHypergraph V} (hs : H.IsSimple)
    (I : Finset ℕ) : 0 ≤ genIDensity H I ∧ genIDensity H I ≤ 1 :=
  ⟨genIDensity_nonneg H I, div_le_one_of_le₀
    (Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (card_kEdges_le_maxGenKEdges hs i))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)⟩
/-- For a simple `GeneralDirectedHypergraph V`, `genCombinedDensity H` lies in `[0, 1]`. -/
theorem genCombinedDensity_mem_Icc_of_isSimple {H : GeneralDirectedHypergraph V} (hs : H.IsSimple) :
    0 ≤ genCombinedDensity H ∧ genCombinedDensity H ≤ 1 :=
  genIDensity_mem_Icc_of_isSimple hs (Finset.Icc 2 H.bmax)
/-- For a simple `GeneralDirectedHypergraph V`, `genFullCombinedDensity H` lies in `[0, 1]`. -/
theorem genFullCombinedDensity_mem_Icc_of_isSimple {H : GeneralDirectedHypergraph V}
    (hs : H.IsSimple) : 0 ≤ genFullCombinedDensity H ∧ genFullCombinedDensity H ≤ 1 :=
  genIDensity_mem_Icc_of_isSimple hs (Finset.Icc 1 H.bmax)
/-- `genReducedKDensity H k` is always non-negative. -/
theorem genReducedKDensity_nonneg (H : GeneralDirectedHypergraph V) (k : ℕ) :
    0 ≤ genReducedKDensity H k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
/-- `genSimpleKDensity H k` is always non-negative. -/
theorem genSimpleKDensity_nonneg (H : GeneralDirectedHypergraph V) (k : ℕ) :
    0 ≤ genSimpleKDensity H k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
/-- For any simple `GeneralDirectedHypergraph V` with `2 ≤ k ≤ H.verts.card`,
`genSimpleKDensity H k` lies in `[0, 1]` with strictly positive normalizing denominator. -/
theorem genSimpleKDensity_mem_Icc_of_isSimple {H : GeneralDirectedHypergraph V} (hs : H.IsSimple)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ H.verts.card) :
    0 ≤ genSimpleKDensity H k ∧ genSimpleKDensity H k ≤ 1 := by
  refine ⟨genSimpleKDensity_nonneg H k, (div_le_one ?_).mpr (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_kEdges_le_maxGenKEdges hs i))
      (Nat.cast_nonneg _))⟩
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨k, Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩⟩
  rw [Finset.mem_Icc] at hi
  exact mul_pos (Nat.cast_pos.mpr (subedgeCount_pos hi.1))
    (Nat.cast_pos.mpr (maxGenKEdgesCard_pos hi.1 (hi.2.trans hkn)))
/-- On a `k`-breadth-regular `GeneralDirectedHypergraph V`, `genReducedKDensity H k` reduces to
`|(H.kEdges k)| / maxGenKEdges V H.verts k`. -/
theorem genReducedKDensity_eq_of_isKBreadthRegular {H : GeneralDirectedHypergraph V} {k : ℕ}
    (hreg : H.IsKBreadthRegular k) (hk2 : 2 ≤ k) :
    genReducedKDensity H k = ((H.kEdges k).card : ℝ) / (maxGenKEdges V H.verts k : ℝ) := by
  rw [genReducedKDensity_def]
  have hsum : (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)) =
      (subedgeCount k : ℝ) * ((H.kEdges k).card : ℝ) := by
    refine Finset.sum_eq_single k (fun i _ hik ↦ ?_)
      (fun hk_not ↦ False.elim (hk_not (Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩)))
    have hzero : H.kEdges i = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦
      hik ((GeneralDirectedHypergraph.mem_kEdges.mp he).2.symm.trans
        (hreg e (GeneralDirectedHypergraph.mem_kEdges.mp he).1))
    simp [hzero]
  rw [hsum]; exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (subedgeCount_pos hk2)))
/-- For a simple `k`-breadth-regular `GeneralDirectedHypergraph V` (`2 ≤ k`),
`genReducedKDensity H k` lies in `[0, 1]`. -/
theorem genReducedKDensity_mem_Icc_of_isSimple_isKBreadthRegular
    {H : GeneralDirectedHypergraph V} (hs : H.IsSimple) {k : ℕ}
    (hreg : H.IsKBreadthRegular k) (hk2 : 2 ≤ k) :
    0 ≤ genReducedKDensity H k ∧ genReducedKDensity H k ≤ 1 := by
  refine ⟨genReducedKDensity_nonneg H k, ?_⟩
  rw [genReducedKDensity_eq_of_isKBreadthRegular hreg hk2]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_kEdges_le_maxGenKEdges hs k)) (Nat.cast_nonneg _)
end GeneralDensities
end MultinomialCountsAndDensities
end Papers.arxiv_2609_01624
