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

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Sublists
public import Papers.arxiv_2609_01624.TOHypergraph
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Basic

/-!
# Simplicial Bridges, Closure and Core Adjunctions, and Directed Flag Complexes

This module formalizes finite simple undirected hypergraphs, hereditary hypergraphs, closure and
core complexes, correspondence with `AbstractSimplicialComplex`, directed simplicial complexes,
closure and core Galois adjunctions with totally ordered hypergraphs, and directed flag complexes
`dFlag(D)`.

## Main declarations

- `Papers.arxiv_2609_01624.UndirectedHypergraph`,
  `Papers.arxiv_2609_01624.UndirectedHypergraph.closure`,
  `Papers.arxiv_2609_01624.UndirectedHypergraph.core`: finite simple undirected hypergraphs,
  hereditary closure and core complexes, Galois adjunctions, and bridge `toHypergraph`.
- `Papers.arxiv_2609_01624.hereditaryUndirectedEquivSimplicialComplex`: equivalence between
  hereditary undirected hypergraphs on `verts` and supported `AbstractSimplicialComplex`.
- `Papers.arxiv_2609_01624.DirectedSimplicialComplex`,
  `Papers.arxiv_2609_01624.DirectedSimplicialComplex.ofTOHypergraphClosure`,
  `Papers.arxiv_2609_01624.DirectedSimplicialComplex.ofTOHypergraphCore`: finite directed
  simplicial complexes and closure/core Galois adjunctions with `TOHypergraph`.
- `Papers.arxiv_2609_01624.directedFlagComplex`: directed flag complex `dFlag(D)` of a digraph,
  monotonicity, and vertex-restriction commutation (`directedFlagComplex_restrict`).

## Source correspondence

- `arXiv:2609.01624v2`, Section 2.2 (`preliminaries.tex`, lines 164–183).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2609_01624
open scoped BigOperators

section ListUniverse
variable {V : Type*}

/-- All lists of length `k` with entries in `verts`. -/
noncomputable def listsOfLength (verts : Finset V) : ℕ → Finset (List V)
  | 0 => {[]}
  | k + 1 => by classical exact verts.biUnion fun v ↦ (listsOfLength verts k).image (v :: ·)

lemma mem_listsOfLength {verts : Finset V} {k : ℕ} {σ : List V} :
    σ ∈ listsOfLength verts k ↔ σ.length = k ∧ ∀ v ∈ σ, v ∈ verts := by
  induction k generalizing σ with
  | zero =>
    rw [listsOfLength, Finset.mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun ⟨h, _⟩ ↦ List.length_eq_zero_iff.mp h⟩
  | succ k ih =>
    classical
    change σ ∈ verts.biUnion (fun v ↦ (listsOfLength verts k).image (v :: ·)) ↔ _
    rw [Finset.mem_biUnion]; refine ⟨?_, fun ⟨hlen, hsub⟩ ↦ ?_⟩
    · rintro ⟨v, hv, hmem⟩; rcases Finset.mem_image.mp hmem with ⟨τ, hτ, rfl⟩; rw [ih] at hτ
      exact ⟨by simp [hτ.1], fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx; exacts [hv, hτ.2 x hx]⟩
    · rcases σ with _ | ⟨v, τ⟩; · simp at hlen
      refine ⟨v, hsub v List.mem_cons_self, Finset.mem_image.mpr ⟨τ, ih.mpr ⟨?_, ?_⟩, rfl⟩⟩
      · simp only [List.length_cons, Nat.succ.injEq] at hlen; exact hlen
      · exact fun x hx ↦ hsub x (List.mem_cons_of_mem v hx)

/-- Finite bounding set containing all duplicate-free lists over `verts`. -/
noncomputable def nodupLists (verts : Finset V) : Finset (List V) := by
  classical exact (Finset.range (verts.card + 1)).biUnion (listsOfLength verts)

lemma mem_nodupLists_of_nodup {verts : Finset V} {σ : List V}
    (hnod : σ.Nodup) (hsub : ∀ v ∈ σ, v ∈ verts) : σ ∈ nodupLists verts := by
  classical
  change σ ∈ (Finset.range (verts.card + 1)).biUnion (listsOfLength verts)
  rw [Finset.mem_biUnion]
  have hcard : σ.length < verts.card + 1 := by
    have hle : σ.toFinset.card ≤ verts.card :=
      Finset.card_le_card fun v hv ↦ hsub v (List.mem_toFinset.mp hv)
    rw [List.toFinset_card_of_nodup hnod] at hle; omega
  exact ⟨σ.length, Finset.mem_range.mpr hcard, mem_listsOfLength.mpr ⟨rfl, hsub⟩⟩
end ListUniverse

/-! ### Section 1: Finite simple undirected hypergraphs, closure, core, and simplicial complexes -/

/-- A finite simple undirected hypergraph `(V, E)` on ambient vertex type `V`, whose hyperedges
are subsets of `verts` of cardinality at least `2`. -/
@[ext] structure UndirectedHypergraph (V : Type*) where
  /-- The finite vertex set of the undirected hypergraph. -/
  verts : Finset V
  /-- The finite set of unordered hyperedges. -/
  edges : Finset (Finset V)
  /-- Every hyperedge has cardinality at least `2`. -/
  two_le_card : ∀ e ∈ edges, 2 ≤ e.card
  /-- Every hyperedge is a subset of `verts`. -/
  subset_verts : ∀ e ∈ edges, e ⊆ verts

namespace UndirectedHypergraph
section Basic
variable {V : Type*} {H : UndirectedHypergraph V} {verts W e : Finset V} {v : V}
instance : Bot (UndirectedHypergraph V) :=
  ⟨⟨∅, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩
instance : Inhabited (UndirectedHypergraph V) := ⟨⊥⟩
instance : LE (UndirectedHypergraph V) := ⟨fun H₁ H₂ ↦ H₁.verts ⊆ H₂.verts ∧ H₁.edges ⊆ H₂.edges⟩
instance : PartialOrder (UndirectedHypergraph V) where
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext1; exacts [Finset.Subset.antisymm h₁₂.1 h₂₁.1, Finset.Subset.antisymm h₁₂.2 h₂₁.2]
/-- Bridge from `UndirectedHypergraph V` to Mathlib's set-based `Hypergraph V`. -/
def toHypergraph (H : UndirectedHypergraph V) : Hypergraph V where
  vertexSet := (H.verts : Set V); edgeSet := {s : Set V | ∃ e ∈ H.edges, (e : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩; exact Finset.coe_subset.mpr (H.subset_verts e he)
@[simp, grind =] lemma coe_mem_toHypergraph_edgeSet :
    (e : Set V) ∈ H.toHypergraph.edgeSet ↔ e ∈ H.edges :=
  ⟨fun ⟨_f, hf, hfe⟩ ↦ (Finset.coe_inj.mp hfe) ▸ hf, fun he ↦ ⟨e, he, rfl⟩⟩
/-- Canonical `2`-uniform undirected hypergraph associated to a simple graph `G` on `verts`. -/
noncomputable def ofSimpleGraph (verts : Finset V) (G : SimpleGraph V) :
    UndirectedHypergraph V := by
  classical
  exact ⟨verts, (verts.powersetCard 2).filter fun e : Finset V ↦ G.IsClique (e : Set V),
    fun e he ↦ by rw [Finset.mem_filter, Finset.mem_powersetCard] at he; omega,
    fun e he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1⟩
@[simp, grind =] lemma ofSimpleGraph_verts (G : SimpleGraph V) :
    (ofSimpleGraph verts G).verts = verts := by classical exact rfl
@[simp, grind =] lemma mem_ofSimpleGraph_edges {G : SimpleGraph V} :
    e ∈ (ofSimpleGraph verts G).edges ↔ e ⊆ verts ∧ e.card = 2 ∧ G.IsClique (e : Set V) := by
  classical
  change e ∈ (verts.powersetCard 2).filter (fun e : Finset V ↦ G.IsClique (e : Set V)) ↔ _
  rw [Finset.mem_filter, Finset.mem_powersetCard, and_assoc]
/-- Vertex-induced subhypergraph of `H : UndirectedHypergraph V` on `W : Finset V`. -/
noncomputable def induce (H : UndirectedHypergraph V) (W : Finset V) :
    UndirectedHypergraph V := by
  classical
  exact ⟨H.verts.filter (· ∈ W), H.edges.filter fun e ↦ e ⊆ W,
    fun e he ↦ H.two_le_card e (Finset.mem_filter.mp he).1, fun e he v hv ↦ by
      rw [Finset.mem_filter] at he; exact Finset.mem_filter.mpr ⟨H.subset_verts e he.1 hv, he.2 hv⟩⟩
@[simp, grind =] lemma mem_induce_verts : v ∈ (H.induce W).verts ↔ v ∈ H.verts ∧ v ∈ W := by
  classical change v ∈ H.verts.filter (· ∈ W) ↔ _; rw [Finset.mem_filter]
@[simp, grind =] lemma mem_induce_edges : e ∈ (H.induce W).edges ↔ e ∈ H.edges ∧ e ⊆ W := by
  classical change e ∈ H.edges.filter (fun e ↦ e ⊆ W) ↔ _; rw [Finset.mem_filter]
end Basic

section HereditaryClosureCore
variable {V : Type*} {H K : UndirectedHypergraph V} {e : Finset V}
/-- An undirected hypergraph `H` is hereditary if every subset of cardinality at least `2`
of a hyperedge of `H` is again a hyperedge of `H`. -/
def IsHereditary (H : UndirectedHypergraph V) : Prop :=
  ∀ ⦃e₁ e₂ : Finset V⦄, e₂ ∈ H.edges → e₁ ⊆ e₂ → 2 ≤ e₁.card → e₁ ∈ H.edges
lemma isHereditary_def : H.IsHereditary =
    (∀ ⦃e₁ e₂ : Finset V⦄, e₂ ∈ H.edges → e₁ ⊆ e₂ → 2 ≤ e₁.card → e₁ ∈ H.edges) := rfl
/-- The closure complex `H.closure` ($\overline{H}$). -/
noncomputable def closure (H : UndirectedHypergraph V) : UndirectedHypergraph V := by
  classical
  exact ⟨H.verts, H.verts.powerset.filter fun e₁ ↦ 2 ≤ e₁.card ∧ ∃ e₂ ∈ H.edges, e₁ ⊆ e₂,
    fun _ he ↦ (Finset.mem_filter.mp he).2.1,
    fun _ he ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp he).1⟩
@[simp, grind =] lemma mem_closure_edges :
    e ∈ H.closure.edges ↔ 2 ≤ e.card ∧ ∃ e₂ ∈ H.edges, e ⊆ e₂ := by
  classical
  change e ∈ H.verts.powerset.filter (fun e₁ ↦ 2 ≤ e₁.card ∧ ∃ e₂ ∈ H.edges, e₁ ⊆ e₂) ↔ _
  rw [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, e₂, he₂, hee₂⟩; exact hee₂.trans (H.subset_verts e₂ he₂)
theorem isHereditary_closure (H : UndirectedHypergraph V) : H.closure.IsHereditary := by
  intro e₁ e₂ he₂ h12 hcard; rw [mem_closure_edges] at he₂ ⊢
  rcases he₂ with ⟨_, e₃, he₃, h23⟩; exact ⟨hcard, e₃, he₃, h12.trans h23⟩
theorem le_closure (H : UndirectedHypergraph V) : H ≤ H.closure :=
  ⟨Finset.Subset.rfl, fun e he ↦
    mem_closure_edges.mpr ⟨H.two_le_card e he, e, he, Finset.Subset.rfl⟩⟩
theorem closure_le_iff (hK : K.IsHereditary) : H.closure ≤ K ↔ H ≤ K := by
  refine ⟨fun h ↦ (le_closure H).trans h, fun ⟨hv, he⟩ ↦ ⟨hv, fun e₁ he₁ ↦ ?_⟩⟩
  rcases mem_closure_edges.mp he₁ with ⟨hcard, e₂, he₂, h12⟩; exact hK (he he₂) h12 hcard
/-- The core complex `H.core` ($\underline{H}$). -/
noncomputable def core (H : UndirectedHypergraph V) : UndirectedHypergraph V := by
  classical
  exact ⟨H.verts,
    H.edges.filter fun e ↦ ∀ ⦃e₁ : Finset V⦄, e₁ ⊆ e → 2 ≤ e₁.card → e₁ ∈ H.edges,
    fun e he ↦ H.two_le_card e (Finset.mem_filter.mp he).1,
    fun e he ↦ H.subset_verts e (Finset.mem_filter.mp he).1⟩
@[simp, grind =] lemma mem_core_edges :
    e ∈ H.core.edges ↔ e ∈ H.edges ∧ ∀ ⦃e₁ : Finset V⦄, e₁ ⊆ e → 2 ≤ e₁.card → e₁ ∈ H.edges := by
  classical
  change e ∈ H.edges.filter (fun e ↦ ∀ ⦃e₁ : Finset V⦄, e₁ ⊆ e → 2 ≤ e₁.card → e₁ ∈ H.edges) ↔ _
  rw [Finset.mem_filter]
theorem isHereditary_core (H : UndirectedHypergraph V) : H.core.IsHereditary := by
  intro e₁ e₂ he₂ h12 hcard; rw [mem_core_edges] at he₂ ⊢
  exact ⟨he₂.2 h12 hcard, fun e₀ h01 h0card ↦ he₂.2 (h01.trans h12) h0card⟩
theorem core_le (H : UndirectedHypergraph V) : H.core ≤ H :=
  ⟨Finset.Subset.rfl, fun _ he ↦ (mem_core_edges.mp he).1⟩
theorem le_core_iff (hK : K.IsHereditary) : K ≤ H.core ↔ K ≤ H := by
  refine ⟨fun h ↦ h.trans (core_le H), fun ⟨hv, he⟩ ↦ ⟨hv, fun e heK ↦ ?_⟩⟩
  exact mem_core_edges.mpr ⟨he heK, fun e₁ h1e hcard ↦ he (hK heK h1e hcard)⟩
theorem core_le_self_le_closure (H : UndirectedHypergraph V) : H.core ≤ H ∧ H ≤ H.closure :=
  ⟨core_le H, le_closure H⟩
theorem core_eq_self_of_isHereditary (hK : K.IsHereditary) :
    K.core = K := le_antisymm (core_le K) ((le_core_iff hK).mpr le_rfl)
theorem closure_eq_self_of_isHereditary (hK : K.IsHereditary) :
    K.closure = K := le_antisymm ((closure_le_iff hK).mpr le_rfl) (le_closure K)
end HereditaryClosureCore
end UndirectedHypergraph

section SimplicialCorrespondence
variable {V : Type*} {verts σ : Finset V} {K : AbstractSimplicialComplex V}
/-- Hereditary undirected hypergraph on `verts` retaining all simplices of `K` of size `≥ 2`. -/
noncomputable def undirectedOfSimplicialComplex (verts : Finset V)
    (K : AbstractSimplicialComplex V) : UndirectedHypergraph V := by
  classical
  exact ⟨verts, verts.powerset.filter fun σ ↦ σ ∈ K ∧ 2 ≤ σ.card,
    fun _ hσ ↦ (Finset.mem_filter.mp hσ).2.2,
    fun _ hσ ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1⟩
@[simp, grind =] lemma undirectedOfSimplicialComplex_verts :
    (undirectedOfSimplicialComplex verts K).verts = verts := by classical exact rfl
@[simp, grind =] lemma mem_undirectedOfSimplicialComplex_edges :
    σ ∈ (undirectedOfSimplicialComplex verts K).edges ↔ σ ⊆ verts ∧ σ ∈ K ∧ 2 ≤ σ.card := by
  classical
  change σ ∈ verts.powerset.filter (fun σ ↦ σ ∈ K ∧ 2 ≤ σ.card) ↔ _
  rw [Finset.mem_filter, Finset.mem_powerset]
theorem isHereditary_undirectedOfSimplicialComplex (verts : Finset V)
    (K : AbstractSimplicialComplex V) : (undirectedOfSimplicialComplex verts K).IsHereditary := by
  intro σ₁ σ₂ hσ₂ h12 hcard; rw [mem_undirectedOfSimplicialComplex_edges] at hσ₂ ⊢
  exact ⟨h12.trans hσ₂.1, (K.isRelLowerSet_faces hσ₂.2.1).2 h12 (Finset.card_pos.mp (by omega)),
    hcard⟩
/-- The `AbstractSimplicialComplex V` generated by a hereditary `UndirectedHypergraph V`. -/
def simplicialComplexOfUndirected {H : UndirectedHypergraph V} (hH : H.IsHereditary) :
    AbstractSimplicialComplex V where
  faces := {σ : Finset V | (∃ v : V, σ = {v}) ∨ σ ∈ H.edges}
  isRelLowerSet_faces := by
    rintro σ (⟨v, rfl⟩ | hσ)
    · refine ⟨Finset.singleton_nonempty v, fun τ hτσ hτ ↦ Or.inl ?_⟩
      rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
      · exact False.elim (hτ.ne_empty rfl)
      · exact ⟨v, rfl⟩
    · refine ⟨Finset.card_pos.mp (by have := H.two_le_card σ hσ; omega), fun τ hτσ hτ ↦ ?_⟩
      rcases (by have := Finset.card_pos.mpr hτ; omega : τ.card = 1 ∨ 2 ≤ τ.card) with h1 | h2
      · exact Or.inl (Finset.card_eq_one.mp h1)
      · exact Or.inr (hH hσ hτσ h2)
  singleton_mem v := Or.inl ⟨v, rfl⟩
@[simp, grind =] lemma mem_simplicialComplexOfUndirected {H : UndirectedHypergraph V}
    (hH : H.IsHereditary) :
    σ ∈ simplicialComplexOfUndirected hH ↔ (∃ v : V, σ = {v}) ∨ σ ∈ H.edges := Iff.rfl
theorem undirectedOfSimplicialComplex_simplicialComplexOfUndirected
    {H : UndirectedHypergraph V} (hH : H.IsHereditary) :
    undirectedOfSimplicialComplex H.verts (simplicialComplexOfUndirected hH) = H := by
  ext1; · rfl
  ext σ; rw [mem_undirectedOfSimplicialComplex_edges, mem_simplicialComplexOfUndirected]
  refine ⟨?_, fun hσ ↦ ⟨H.subset_verts σ hσ, Or.inr hσ, H.two_le_card σ hσ⟩⟩
  rintro ⟨_, ⟨v, rfl⟩ | hσ, hcard⟩; · simp at hcard
  · exact hσ
theorem simplicialComplexOfUndirected_undirectedOfSimplicialComplex
    (hsupp : ∀ ⦃σ : Finset V⦄, σ ∈ K → 2 ≤ σ.card → σ ⊆ verts) :
    simplicialComplexOfUndirected (isHereditary_undirectedOfSimplicialComplex verts K) = K := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_simplicialComplexOfUndirected, mem_undirectedOfSimplicialComplex_edges]
  refine ⟨?_, fun hσ ↦ ?_⟩
  · rintro (⟨v, rfl⟩ | ⟨_, hσ, _⟩); · exact K.singleton_mem v
    · exact hσ
  · rcases (by have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1; omega :
      σ.card = 1 ∨ 2 ≤ σ.card) with h1 | h2
    · exact Or.inl (Finset.card_eq_one.mp h1)
    · exact Or.inr ⟨hsupp hσ h2, hσ, h2⟩
/-- Equivalence between hereditary undirected hypergraphs on `verts` and abstract simplicial
complexes whose faces of size at least `2` are supported on `verts`. -/
noncomputable def hereditaryUndirectedEquivSimplicialComplex (verts : Finset V) :
    {H : UndirectedHypergraph V // H.verts = verts ∧ H.IsHereditary} ≃
      {K : AbstractSimplicialComplex V // ∀ ⦃σ : Finset V⦄, σ ∈ K → 2 ≤ σ.card → σ ⊆ verts}
    where
  toFun H := ⟨simplicialComplexOfUndirected H.2.2, fun σ hσ hcard ↦ by
    rcases (mem_simplicialComplexOfUndirected H.2.2).mp hσ with ⟨v, rfl⟩ | hσE
    · simp at hcard
    · exact H.2.1 ▸ H.1.subset_verts σ hσE⟩
  invFun K := ⟨undirectedOfSimplicialComplex verts K.1, rfl,
    isHereditary_undirectedOfSimplicialComplex verts K.1⟩
  left_inv H := by
    rcases H with ⟨H, rfl, hH⟩
    exact Subtype.ext (undirectedOfSimplicialComplex_simplicialComplexOfUndirected hH)
  right_inv K := Subtype.ext (simplicialComplexOfUndirected_undirectedOfSimplicialComplex K.2)
end SimplicialCorrespondence

/-! ### Section 2: Directed simplicial complexes and TO-hypergraph adjunctions -/

/-- A finite directed simplicial complex `(V, S)` on ambient vertex type `V`. -/
@[ext] structure DirectedSimplicialComplex (V : Type*) where
  /-- The finite vertex set of the directed simplicial complex. -/
  verts : Finset V
  /-- The finite set of non-empty ordered simplices. -/
  simplices : Finset (List V)
  /-- Every directed simplex has pairwise distinct vertices. -/
  nodup : ∀ σ ∈ simplices, σ.Nodup
  /-- Every directed simplex is non-empty (`length ≥ 1`). -/
  one_le_length : ∀ σ ∈ simplices, 1 ≤ σ.length
  /-- Every vertex of every simplex belongs to `verts`. -/
  subset_verts : ∀ σ ∈ simplices, ∀ v ∈ σ, v ∈ verts
  /-- Every vertex in `verts` forms a `0`-simplex `[v]`. -/
  singleton_mem : ∀ v ∈ verts, [v] ∈ simplices
  /-- Downward closure under non-empty ordered sublists. -/
  lower_closed : ∀ ⦃τ σ : List V⦄, σ ∈ simplices → τ.Sublist σ → τ ≠ [] → τ ∈ simplices

namespace DirectedSimplicialComplex
section Basic
variable {V : Type*} {K : DirectedSimplicialComplex V} {W : Finset V} {v : V} {σ : List V}
instance : Bot (DirectedSimplicialComplex V) :=
  ⟨⟨∅, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩
instance : Inhabited (DirectedSimplicialComplex V) := ⟨⊥⟩
instance : LE (DirectedSimplicialComplex V) :=
  ⟨fun K₁ K₂ ↦ K₁.verts ⊆ K₂.verts ∧ K₁.simplices ⊆ K₂.simplices⟩
instance : PartialOrder (DirectedSimplicialComplex V) where
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext1; exacts [Finset.Subset.antisymm h₁₂.1 h₂₁.1, Finset.Subset.antisymm h₁₂.2 h₂₁.2]
/-- Vertex-induced subcomplex of `K : DirectedSimplicialComplex V` on `W : Finset V`. -/
noncomputable def restrict (K : DirectedSimplicialComplex V) (W : Finset V) :
    DirectedSimplicialComplex V := by
  classical
  exact ⟨K.verts.filter (· ∈ W), K.simplices.filter fun σ ↦ ∀ v ∈ σ, v ∈ W,
    fun σ hσ ↦ K.nodup σ (Finset.mem_filter.mp hσ).1,
    fun σ hσ ↦ K.one_le_length σ (Finset.mem_filter.mp hσ).1,
    fun σ hσ v hv ↦ by
      rw [Finset.mem_filter] at hσ
      exact Finset.mem_filter.mpr ⟨K.subset_verts σ hσ.1 v hv, hσ.2 v hv⟩,
    fun v hv ↦ by
      rw [Finset.mem_filter] at hv
      refine Finset.mem_filter.mpr ⟨K.singleton_mem v hv.1, fun x hx ↦ ?_⟩
      rcases List.mem_singleton.mp hx with rfl; exact hv.2,
    fun τ σ hσ hsub hne ↦ by
      rw [Finset.mem_filter] at hσ
      exact Finset.mem_filter.mpr ⟨K.lower_closed hσ.1 hsub hne, fun v hv ↦ hσ.2 v (hsub.mem hv)⟩⟩
@[simp, grind =] lemma mem_restrict_verts : v ∈ (K.restrict W).verts ↔ v ∈ K.verts ∧ v ∈ W := by
  classical change v ∈ K.verts.filter (· ∈ W) ↔ _; rw [Finset.mem_filter]
@[simp, grind =] lemma mem_restrict_simplices :
    σ ∈ (K.restrict W).simplices ↔ σ ∈ K.simplices ∧ ∀ v ∈ σ, v ∈ W := by
  classical change σ ∈ K.simplices.filter (fun σ ↦ ∀ v ∈ σ, v ∈ W) ↔ _; rw [Finset.mem_filter]
end Basic

section TOHypergraphAdjunction
variable {V : Type*} {K : DirectedSimplicialComplex V} {H : TOHypergraph V} {e τ σ : List V}
/-- View a directed simplicial complex `K` as a simple TO-hypergraph. -/
noncomputable def toTOHypergraph (K : DirectedSimplicialComplex V) : TOHypergraph V := by
  classical
  exact ⟨K.verts, (K.simplices.filter fun σ ↦ 2 ≤ σ.length).val,
    fun σ hσ ↦ K.nodup σ (Finset.mem_filter.mp (Finset.mem_val.mp hσ)).1,
    fun σ hσ ↦ (Finset.mem_filter.mp (Finset.mem_val.mp hσ)).2,
    fun σ hσ v hv ↦ K.subset_verts σ (Finset.mem_filter.mp (Finset.mem_val.mp hσ)).1 v hv⟩
@[simp, grind =] lemma toTOHypergraph_verts :
    K.toTOHypergraph.verts = K.verts := by classical exact rfl
@[simp, grind =] lemma mem_toTOHypergraph_edges :
    e ∈ K.toTOHypergraph.edges ↔ e ∈ K.simplices ∧ 2 ≤ e.length := by
  classical
  change e ∈ (K.simplices.filter fun σ ↦ 2 ≤ σ.length).val ↔ _
  rw [Finset.mem_val, Finset.mem_filter]
theorem isSimple_toTOHypergraph (K : DirectedSimplicialComplex V) :
    K.toTOHypergraph.IsSimple := by classical exact Finset.nodup _
theorem toTOHypergraph_mono {K₁ K₂ : DirectedSimplicialComplex V} (h : K₁ ≤ K₂) :
    K₁.toTOHypergraph ≤ K₂.toTOHypergraph := by
  refine ⟨h.1, (Multiset.le_iff_subset (isSimple_toTOHypergraph K₁)).mpr fun e he ↦ ?_⟩
  rw [mem_toTOHypergraph_edges] at he ⊢; exact ⟨h.2 he.1, he.2⟩
lemma closure_pred_nodup_verts {H : TOHypergraph V} {τ : List V}
    (h : τ ≠ [] ∧ ((∃ v ∈ H.verts, τ = [v]) ∨ (∃ σ ∈ H.edges, τ.Sublist σ))) :
    τ.Nodup ∧ ∀ x ∈ τ, x ∈ H.verts := by
  rcases h with ⟨_, ⟨v, hv, rfl⟩ | ⟨σ, hσ, hsub⟩⟩
  · exact ⟨List.nodup_singleton v, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hv⟩
  · exact ⟨(H.nodup σ hσ).sublist hsub, fun x hx ↦ H.subset_verts σ hσ x (hsub.mem hx)⟩
/-- The closure directed simplicial complex `ofTOHypergraphClosure H` ($\overline{H}$). -/
noncomputable def ofTOHypergraphClosure (H : TOHypergraph V) :
    DirectedSimplicialComplex V := by
  classical
  exact ⟨H.verts, (nodupLists H.verts).filter fun τ ↦
      τ ≠ [] ∧ ((∃ v ∈ H.verts, τ = [v]) ∨ (∃ σ ∈ H.edges, τ.Sublist σ)),
    fun _ hτ ↦ (closure_pred_nodup_verts (Finset.mem_filter.mp hτ).2).1,
    fun _ hτ ↦ List.length_pos_of_ne_nil (Finset.mem_filter.mp hτ).2.1,
    fun _ hτ ↦ (closure_pred_nodup_verts (Finset.mem_filter.mp hτ).2).2,
    fun v hv ↦ Finset.mem_filter.mpr ⟨mem_nodupLists_of_nodup (List.nodup_singleton v)
      (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hv), by simp, Or.inl ⟨v, hv, rfl⟩⟩,
    fun τ σ hσ hsub hne ↦ by
      have hpred : τ ≠ [] ∧ ((∃ v ∈ H.verts, τ = [v]) ∨ (∃ σ₀ ∈ H.edges, τ.Sublist σ₀)) := by
        rcases (Finset.mem_filter.mp hσ).2 with ⟨_, ⟨v, hv, rfl⟩ | ⟨σ₀, hσ₀, hσsub⟩⟩
        · rcases List.sublist_singleton.mp hsub with rfl | rfl
          · exact False.elim (hne rfl)
          · exact ⟨hne, Or.inl ⟨v, hv, rfl⟩⟩
        · exact ⟨hne, Or.inr ⟨σ₀, hσ₀, hsub.trans hσsub⟩⟩
      have hnv := closure_pred_nodup_verts hpred
      exact Finset.mem_filter.mpr ⟨mem_nodupLists_of_nodup hnv.1 hnv.2, hpred⟩⟩
@[simp, grind =] lemma mem_ofTOHypergraphClosure_simplices :
    τ ∈ (ofTOHypergraphClosure H).simplices ↔
      τ ≠ [] ∧ ((∃ v ∈ H.verts, τ = [v]) ∨ (∃ σ ∈ H.edges, τ.Sublist σ)) := by
  classical
  change τ ∈ (nodupLists H.verts).filter
    (fun τ ↦ τ ≠ [] ∧ ((∃ v ∈ H.verts, τ = [v]) ∨ (∃ σ ∈ H.edges, τ.Sublist σ))) ↔ _
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h; have hnv := closure_pred_nodup_verts h; exact mem_nodupLists_of_nodup hnv.1 hnv.2
theorem ofTOHypergraphClosure_le_iff (hH : H.IsSimple) :
    ofTOHypergraphClosure H ≤ K ↔ H ≤ K.toTOHypergraph := by
  refine ⟨fun ⟨hv, hs⟩ ↦ ⟨hv, (Multiset.le_iff_subset hH).mpr fun e he ↦ ?_⟩,
    fun ⟨hv, he⟩ ↦ ⟨hv, fun τ hτ ↦ ?_⟩⟩
  · have hlen := H.two_le_length e he
    have hmem : e ∈ (ofTOHypergraphClosure H).simplices := mem_ofTOHypergraphClosure_simplices.mpr
      ⟨List.ne_nil_of_length_pos (by omega), Or.inr ⟨e, he, List.Sublist.refl e⟩⟩
    exact mem_toTOHypergraph_edges.mpr ⟨hs hmem, hlen⟩
  · rcases mem_ofTOHypergraphClosure_simplices.mp hτ with ⟨hne, ⟨v, hv', rfl⟩ | ⟨σ, hσ, hsub⟩⟩
    · exact K.singleton_mem v (hv hv')
    · exact K.lower_closed (mem_toTOHypergraph_edges.mp (Multiset.mem_of_le he hσ)).1 hsub hne
theorem le_toTOHypergraph_ofTOHypergraphClosure (hH : H.IsSimple) :
    H ≤ (ofTOHypergraphClosure H).toTOHypergraph := (ofTOHypergraphClosure_le_iff hH).mp le_rfl
theorem ofTOHypergraphClosure_toTOHypergraph (K : DirectedSimplicialComplex V) :
    ofTOHypergraphClosure K.toTOHypergraph = K := by
  ext1; · rfl
  ext τ; rw [mem_ofTOHypergraphClosure_simplices]; refine ⟨?_, fun hτ ↦ ?_⟩
  · rintro ⟨hne, ⟨v, hv, rfl⟩ | ⟨σ, hσ, hsub⟩⟩; · exact K.singleton_mem v hv
    · exact K.lower_closed (mem_toTOHypergraph_edges.mp hσ).1 hsub hne
  · have hlen := K.one_le_length τ hτ; refine ⟨List.ne_nil_of_length_pos (by omega), ?_⟩
    rcases (by omega : τ.length = 1 ∨ 2 ≤ τ.length) with h1 | h2
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
      exact Or.inl ⟨v, K.subset_verts [v] hτ v List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨τ, mem_toTOHypergraph_edges.mpr ⟨hτ, h2⟩, List.Sublist.refl τ⟩
lemma core_pred_props {H : TOHypergraph V} {σ : List V}
    (h : (∃ v ∈ H.verts, σ = [v]) ∨
      (σ ∈ H.edges ∧ ∀ ⦃τ : List V⦄, τ.Sublist σ → 2 ≤ τ.length → τ ∈ H.edges)) :
    σ.Nodup ∧ 1 ≤ σ.length ∧ ∀ v ∈ σ, v ∈ H.verts := by
  rcases h with ⟨v, hv, rfl⟩ | ⟨hσE, _⟩
  · exact ⟨List.nodup_singleton v, by simp, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hv⟩
  · have := H.two_le_length σ hσE; exact ⟨H.nodup σ hσE, by omega, H.subset_verts σ hσE⟩
/-- The core directed simplicial complex `ofTOHypergraphCore H` ($\underline{H}$). -/
noncomputable def ofTOHypergraphCore (H : TOHypergraph V) :
    DirectedSimplicialComplex V := by
  classical
  exact ⟨H.verts, (nodupLists H.verts).filter fun σ ↦
      (∃ v ∈ H.verts, σ = [v]) ∨
        (σ ∈ H.edges ∧ ∀ ⦃τ : List V⦄, τ.Sublist σ → 2 ≤ τ.length → τ ∈ H.edges),
    fun _ hσ ↦ (core_pred_props (Finset.mem_filter.mp hσ).2).1,
    fun _ hσ ↦ (core_pred_props (Finset.mem_filter.mp hσ).2).2.1,
    fun _ hσ ↦ (core_pred_props (Finset.mem_filter.mp hσ).2).2.2,
    fun v hv ↦ Finset.mem_filter.mpr ⟨mem_nodupLists_of_nodup (List.nodup_singleton v)
      (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hv), Or.inl ⟨v, hv, rfl⟩⟩,
    fun τ σ hσ hsub hne ↦ by
      have hpred : (∃ v ∈ H.verts, τ = [v]) ∨
          (τ ∈ H.edges ∧ ∀ ⦃τ' : List V⦄, τ'.Sublist τ → 2 ≤ τ'.length → τ' ∈ H.edges) := by
        rcases (Finset.mem_filter.mp hσ).2 with ⟨v, hv, rfl⟩ | ⟨hσE, hclosed⟩
        · rcases List.sublist_singleton.mp hsub with rfl | rfl
          · exact False.elim (hne rfl)
          · exact Or.inl ⟨v, hv, rfl⟩
        · rcases (by have := List.length_pos_of_ne_nil hne; omega :
            τ.length = 1 ∨ 2 ≤ τ.length) with h1 | h2
          · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
            exact Or.inl ⟨v, H.subset_verts σ hσE v (hsub.mem List.mem_cons_self), rfl⟩
          · exact Or.inr ⟨hclosed hsub h2, fun τ' hτ' h2' ↦ hclosed (hτ'.trans hsub) h2'⟩
      have hp := core_pred_props hpred
      exact Finset.mem_filter.mpr ⟨mem_nodupLists_of_nodup hp.1 hp.2.2, hpred⟩⟩
@[simp, grind =] lemma mem_ofTOHypergraphCore_simplices :
    σ ∈ (ofTOHypergraphCore H).simplices ↔
      (∃ v ∈ H.verts, σ = [v]) ∨
        (σ ∈ H.edges ∧ ∀ ⦃τ : List V⦄, τ.Sublist σ → 2 ≤ τ.length → τ ∈ H.edges) := by
  classical
  change σ ∈ (nodupLists H.verts).filter (fun σ ↦ (∃ v ∈ H.verts, σ = [v]) ∨
    (σ ∈ H.edges ∧ ∀ ⦃τ : List V⦄, τ.Sublist σ → 2 ≤ τ.length → τ ∈ H.edges)) ↔ _
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h; have hp := core_pred_props h; exact mem_nodupLists_of_nodup hp.1 hp.2.2
theorem toTOHypergraph_ofTOHypergraphCore_le (H : TOHypergraph V) :
    (ofTOHypergraphCore H).toTOHypergraph ≤ H := by
  refine ⟨Finset.Subset.rfl, (Multiset.le_iff_subset
    (isSimple_toTOHypergraph (ofTOHypergraphCore H))).mpr fun σ hσ ↦ ?_⟩
  rw [mem_toTOHypergraph_edges, mem_ofTOHypergraphCore_simplices] at hσ
  rcases hσ with ⟨⟨v, _, rfl⟩ | ⟨hσE, _⟩, hlen⟩; · simp at hlen
  · exact hσE
theorem le_ofTOHypergraphCore_iff : K ≤ ofTOHypergraphCore H ↔ K.toTOHypergraph ≤ H := by
  refine ⟨fun h ↦ (toTOHypergraph_mono h).trans (toTOHypergraph_ofTOHypergraphCore_le H),
    fun ⟨hv, he⟩ ↦ ⟨hv, fun σ hσ ↦ ?_⟩⟩
  rw [mem_ofTOHypergraphCore_simplices]; have hlen := K.one_le_length σ hσ
  rcases (by omega : σ.length = 1 ∨ 2 ≤ σ.length) with h1 | h2
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    exact Or.inl ⟨v, hv (K.subset_verts [v] hσ v List.mem_cons_self), rfl⟩
  · exact Or.inr ⟨Multiset.mem_of_le he (mem_toTOHypergraph_edges.mpr ⟨hσ, h2⟩),
      fun τ hsub hτ2 ↦ Multiset.mem_of_le he (mem_toTOHypergraph_edges.mpr
        ⟨K.lower_closed hσ hsub (List.ne_nil_of_length_pos (by omega)), hτ2⟩)⟩
theorem ofTOHypergraphCore_toTOHypergraph (K : DirectedSimplicialComplex V) :
    ofTOHypergraphCore K.toTOHypergraph = K := by
  ext1; · rfl
  ext σ; rw [mem_ofTOHypergraphCore_simplices]; refine ⟨?_, fun hσ ↦ ?_⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨hσ, _⟩); · exact K.singleton_mem v hv
    · exact (mem_toTOHypergraph_edges.mp hσ).1
  · have hlen := K.one_le_length σ hσ
    rcases (by omega : σ.length = 1 ∨ 2 ≤ σ.length) with h1 | h2
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
      exact Or.inl ⟨v, K.subset_verts [v] hσ v List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨mem_toTOHypergraph_edges.mpr ⟨hσ, h2⟩, fun τ hsub hτ2 ↦
        mem_toTOHypergraph_edges.mpr
          ⟨K.lower_closed hσ hsub (List.ne_nil_of_length_pos (by omega)), hτ2⟩⟩
end TOHypergraphAdjunction
end DirectedSimplicialComplex

/-! ### Section 3: Directed flag complex `dFlag(D)` -/

section DirectedFlagComplex
variable {V : Type*} {verts : Finset V} {D : Digraph V} {σ : List V}
/-- The directed flag complex `directedFlagComplex verts D` (`dFlag(D)`) of a digraph `D`. -/
noncomputable def directedFlagComplex (verts : Finset V) (D : Digraph V) :
    DirectedSimplicialComplex V := by
  classical
  exact ⟨verts, (nodupLists verts).filter fun σ ↦
      σ.Nodup ∧ 1 ≤ σ.length ∧ (∀ v ∈ σ, v ∈ verts) ∧ σ.Pairwise D.Adj,
    fun _ hσ ↦ (Finset.mem_filter.mp hσ).2.1,
    fun _ hσ ↦ (Finset.mem_filter.mp hσ).2.2.1,
    fun _ hσ ↦ (Finset.mem_filter.mp hσ).2.2.2.1,
    fun v hv ↦ Finset.mem_filter.mpr ⟨mem_nodupLists_of_nodup (List.nodup_singleton v)
      (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hv),
      List.nodup_singleton v, by simp, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hv,
      List.pairwise_singleton D.Adj v⟩,
    fun τ σ hσ hsub hne ↦ by
      rw [Finset.mem_filter] at hσ ⊢; rcases hσ with ⟨_, hnod, _, hverts, hpair⟩
      exact ⟨mem_nodupLists_of_nodup (hnod.sublist hsub) fun v hv ↦ hverts v (hsub.mem hv),
        hnod.sublist hsub, List.length_pos_of_ne_nil hne,
        fun v hv ↦ hverts v (hsub.mem hv), hpair.sublist hsub⟩⟩
@[simp, grind =] lemma directedFlagComplex_verts :
    (directedFlagComplex verts D).verts = verts := by classical exact rfl
lemma mem_directedFlagComplex_iff_pairwise :
    σ ∈ (directedFlagComplex verts D).simplices ↔
      σ.Nodup ∧ 1 ≤ σ.length ∧ (∀ v ∈ σ, v ∈ verts) ∧ σ.Pairwise D.Adj := by
  classical
  change σ ∈ (nodupLists verts).filter
    (fun σ ↦ σ.Nodup ∧ 1 ≤ σ.length ∧ (∀ v ∈ σ, v ∈ verts) ∧ σ.Pairwise D.Adj) ↔ _
  rw [Finset.mem_filter]
  exact and_iff_right_of_imp fun ⟨hnod, _, hverts, _⟩ ↦ mem_nodupLists_of_nodup hnod hverts
theorem mem_directedFlagComplex_iff :
    σ ∈ (directedFlagComplex verts D).simplices ↔
      σ.Nodup ∧ 1 ≤ σ.length ∧ (∀ v ∈ σ, v ∈ verts) ∧
        ∀ ⦃i j : ℕ⦄ (hi : i < σ.length) (hj : j < σ.length), i < j → D.Adj σ[i] σ[j] := by
  rw [mem_directedFlagComplex_iff_pairwise, List.pairwise_iff_getElem]
theorem directedFlagComplex_mono {verts₁ verts₂ : Finset V} {D₁ D₂ : Digraph V}
    (hv : verts₁ ⊆ verts₂) (hD : D₁ ≤ D₂) :
    directedFlagComplex verts₁ D₁ ≤ directedFlagComplex verts₂ D₂ := by
  refine ⟨hv, fun σ hσ ↦ ?_⟩; rw [mem_directedFlagComplex_iff] at hσ ⊢
  exact ⟨hσ.1, hσ.2.1, fun v hm ↦ hv (hσ.2.2.1 v hm), fun _ _ hi hj hij ↦ hD (hσ.2.2.2 hi hj hij)⟩
theorem directedFlagComplex_restrict (verts W : Finset V) (D : Digraph V) :
    (directedFlagComplex verts D).restrict W =
      directedFlagComplex (by classical exact verts.filter (· ∈ W)) D := by
  classical
  ext1; · rfl
  ext σ; rw [DirectedSimplicialComplex.mem_restrict_simplices, mem_directedFlagComplex_iff,
    mem_directedFlagComplex_iff]; simp only [Finset.mem_filter]; grind
end DirectedFlagComplex

end Papers.arxiv_2609_01624
