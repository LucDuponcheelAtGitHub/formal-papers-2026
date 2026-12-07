module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Graphs with Long
   Pseudosimilarity Chains under Consecutive Vertex Deletions", arXiv:2609.00394 (v1),
   https://arxiv.org/abs/2609.00394v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Pseudosimilarity.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.Pseudosimilarity.SmallGraphs

/-!
# Active Pseudosimilarity Deletion Chains and Pseudosimilarity Depth

Formalization of Section 2 (Definition 2.1 and Equation (1)) of Sergey Ivanov's paper *Graphs with
Long Pseudosimilarity Chains under Consecutive Vertex Deletions* (`arXiv:2609.00394v1`), proved
under standard Lean axioms:

1. **Active pseudosimilarity chains and depth (`IsActivePseudosimilarChain`,
   `pseudosimilarityDepth`, `maxPseudosimilarityDepth`)**: recursive vertex-deletion sequences
   $v_1, \ldots, v_k$ in which $v_{j+1}$ has a pseudosimilar mate in
   $G_j = G - \{v_1, \ldots, v_j\}$ at every step, the graph parameter $\mathrm{psd}(G)$, and the
   extremal function $\mathrm{PS}(n) = \max_{|V(G)| = n} \mathrm{psd}(G)$.
2. **Elementary upper bound $\mathrm{PS}(n) \le n - 7$ (`maxPseudosimilarityDepth_le_sub_seven`,
   `maxPseudosimilarityDepth_coe_le_sub_seven`)**: deduced from the Harary--Palmer /
   Kimble--Schwenk--Stockmeyer eight-vertex lower bound, together with $\mathrm{PS}(n) = 0$ for
   $n \le 7$ and $\mathrm{PS}(8) = 1$.

## Main declarations

- **Active chains and depth**: `deletedPrefix`, `deletedPrefix_def`, `mem_deletedPrefix_iff`,
  `deletedPrefix_notMem_of_injective`, `deletedFirst`, `deletedFirst_def`, `mem_deletedFirst_iff`,
  `deletedFirst_zero`, `deletedFirst_eq_deletedPrefix`, `IsActivePseudosimilarChain`,
  `isActivePseudosimilarChain_def`, `isActivePseudosimilarChain_iff`,
  `IsActivePseudosimilarChain.mk'`, `IsActivePseudosimilarChain.injective`,
  `IsActivePseudosimilarChain.hasPseudosimilarMate`, `isActivePseudosimilarChain_zero`,
  `isoInduceComplDeletedPrefix`, `isoInduceComplDeletedFirst`, `iso_isActivePseudosimilarChain_iff`,
  `isActivePseudosimilarChain_compl_iff`, `pseudosimilarityDepth`, `pseudosimilarityDepth_def`,
  `bddAbove_activePseudosimilarChain_length`, `le_pseudosimilarityDepth`,
  `exists_isActivePseudosimilarChain_pseudosimilarityDepth`, `iso_pseudosimilarityDepth_eq`,
  `pseudosimilarityDepth_compl`, `pseudosimilarityDepth_le_natCard`,
  `pseudosimilarityDepth_le_card`, `pseudosimilarityDepth_top`, `pseudosimilarityDepth_bot`,
  `pseudosimilarityDepth_eq_zero_of_subsingleton`, `maxPseudosimilarityDepth`,
  `maxPseudosimilarityDepth_def`, `le_maxPseudosimilarityDepth`,
  `le_maxPseudosimilarityDepth_of_natCard`, `exists_graph_pseudosimilarityDepth_eq_max`,
  `maxPseudosimilarityDepth_le_self`, `maxPseudosimilarityDepth_zero`,
  `maxPseudosimilarityDepth_one`.
- **Elementary upper bound**: `pseudosimilarityDepth_add_seven_le_card`,
  `pseudosimilarityDepth_eq_zero_of_card_le_seven`, `pseudosimilarityDepth_le_sub_seven`,
  `pseudosimilarityDepth_coe_int_le_sub_seven`, `maxPseudosimilarityDepth_eq_zero_of_le_seven`,
  `maxPseudosimilarityDepth_le_sub_seven`, `maxPseudosimilarityDepth_coe_int_le_sub_seven`,
  `maxPseudosimilarityDepth_coe_le_sub_seven`, `maxPseudosimilarityDepth_eight`.

## Source correspondence

- `Long_Pseudosimilarity_Chains_Ivanov_v2.tex`
  (`arXiv:2609.00394v1`):
  - Definition 2.1 (lines 74–87): `deletedPrefix`, `deletedFirst`, `IsActivePseudosimilarChain`,
    `pseudosimilarityDepth`, `maxPseudosimilarityDepth`.
  - Equation (1) (`\label{eq:trivial-upper}`, lines 91–95) and Appendix A.1
    (`\label{app:upper-bound}`, lines 434–438): `pseudosimilarityDepth_add_seven_le_card`,
    `pseudosimilarityDepth_eq_zero_of_card_le_seven`, `pseudosimilarityDepth_le_sub_seven`,
    `pseudosimilarityDepth_coe_int_le_sub_seven`, `maxPseudosimilarityDepth_eq_zero_of_le_seven`,
    `maxPseudosimilarityDepth_le_sub_seven`, `maxPseudosimilarityDepth_coe_int_le_sub_seven`,
    `maxPseudosimilarityDepth_coe_le_sub_seven`, `maxPseudosimilarityDepth_eight`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (IsAsymmetric)
end SimpleGraph

namespace Papers.arxiv_2609_00394

/-! ### 1. Active Pseudosimilarity Deletion Chains and Pseudosimilarity Depth -/

section ActiveChainsAndDepth

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma induce_compl_eq (G : SimpleGraph V) (s : Set V) :
    Gᶜ.induce s = (G.induce s)ᶜ := by
  ext u v
  simp [Subtype.coe_inj]

private noncomputable def sumComplEquiv {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    α ⊕ ↥(Set.range f)ᶜ ≃ β where
  toFun
    | Sum.inl a => f a
    | Sum.inr b => b.1
  invFun b := by
    classical
    exact if hb : ∃ a, f a = b then Sum.inl hb.choose else Sum.inr ⟨b, fun h ↦ hb h⟩
  left_inv x := by
    classical
    rcases x with a | ⟨b, hb⟩
    · dsimp only
      split_ifs with ha
      · exact congrArg Sum.inl (hf ha.choose_spec)
      · exact absurd ⟨a, rfl⟩ ha
    · dsimp only
      split_ifs with ha
      · exact absurd ha hb
      · rfl
  right_inv b := by
    classical
    dsimp only
    split_ifs with hb
    · exact hb.choose_spec
    · rfl

/-- The set of vertices `{v_0, ..., v_{j-1}}` appearing strictly before index `j` in `v`. -/
def deletedPrefix {V : Type*} {k : ℕ} (v : Fin k → V) (j : Fin k) : Set V :=
  {w : V | ∃ i : Fin k, i < j ∧ v i = w}

/-- Definitional unfolding of `deletedPrefix`. -/
lemma deletedPrefix_def {V : Type*} {k : ℕ} (v : Fin k → V) (j : Fin k) :
    deletedPrefix v j = {w : V | ∃ i : Fin k, i < j ∧ v i = w} := by rfl

/-- Membership characterization for `deletedPrefix`. -/
@[simp, grind =]
theorem mem_deletedPrefix_iff {V : Type*} {k : ℕ} (v : Fin k → V) (j : Fin k) (w : V) :
    w ∈ deletedPrefix v j ↔ ∃ i : Fin k, i < j ∧ v i = w := by
  rw [deletedPrefix_def]
  rfl

/-- In an injective sequence `v : Fin k → V`, the vertex `v j` is never in `deletedPrefix v j`. -/
theorem deletedPrefix_notMem_of_injective {V : Type*} {k : ℕ} {v : Fin k → V}
    (hv : Function.Injective v) (j : Fin k) : v j ∉ deletedPrefix v j := by
  rintro ⟨i, hij, hi⟩
  exact hij.ne (hv hi)

/-- The set of the first `s` vertices `{v_0, ..., v_{s-1}}` of `v : Fin k → V` (`0 ≤ s ≤ k`). -/
def deletedFirst {V : Type*} {k : ℕ} (v : Fin k → V) (s : ℕ) : Set V :=
  {w : V | ∃ i : Fin k, i.1 < s ∧ v i = w}

/-- Definitional unfolding of `deletedFirst`. -/
lemma deletedFirst_def {V : Type*} {k : ℕ} (v : Fin k → V) (s : ℕ) :
    deletedFirst v s = {w : V | ∃ i : Fin k, i.1 < s ∧ v i = w} := by rfl

/-- Membership characterization for `deletedFirst`. -/
@[simp, grind =]
theorem mem_deletedFirst_iff {V : Type*} {k : ℕ} (v : Fin k → V) (s : ℕ) (w : V) :
    w ∈ deletedFirst v s ↔ ∃ i : Fin k, i.1 < s ∧ v i = w := by
  rw [deletedFirst_def]
  rfl

/-- Deleting the first `0` vertices of `v` removes the empty set. -/
@[simp]
theorem deletedFirst_zero {V : Type*} {k : ℕ} (v : Fin k → V) :
    deletedFirst v 0 = ∅ := by
  ext w
  simp

/-- At `s = j.1` for `j : Fin k`, `deletedFirst v j.1` agrees with `deletedPrefix v j`. -/
theorem deletedFirst_eq_deletedPrefix {V : Type*} {k : ℕ} (v : Fin k → V) (j : Fin k) :
    deletedFirst v j.1 = deletedPrefix v j := by
  ext w
  simp

/-- A sequence of `k` distinct vertices `v : Fin k → V` is an *active pseudosimilarity chain* in
`G` if at every step `j`, after deleting `deletedPrefix v j`, the vertex `v j` has a pseudosimilar
mate in `G.induce (deletedPrefix v j)ᶜ`. -/
def IsActivePseudosimilarChain (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) : Prop :=
  Function.Injective v ∧
    ∀ j : Fin k, ∃ hj : v j ∉ deletedPrefix v j,
      (G.induce (deletedPrefix v j)ᶜ).HasPseudosimilarMate ⟨v j, hj⟩

/-- Definitional unfolding of `IsActivePseudosimilarChain`. -/
lemma isActivePseudosimilarChain_def (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) :
    IsActivePseudosimilarChain G v =
      (Function.Injective v ∧
        ∀ j : Fin k, ∃ hj : v j ∉ deletedPrefix v j,
          (G.induce (deletedPrefix v j)ᶜ).HasPseudosimilarMate ⟨v j, hj⟩) := by rfl

/-- Characterization of `IsActivePseudosimilarChain`. -/
@[grind =]
theorem isActivePseudosimilarChain_iff {G : SimpleGraph V} {k : ℕ} (v : Fin k → V) :
    IsActivePseudosimilarChain G v ↔
      Function.Injective v ∧
        ∀ j : Fin k, ∃ hj : v j ∉ deletedPrefix v j,
          (G.induce (deletedPrefix v j)ᶜ).HasPseudosimilarMate ⟨v j, hj⟩ := by
  rw [isActivePseudosimilarChain_def]

/-- Constructor for `IsActivePseudosimilarChain` from injectivity and mate existence. -/
theorem IsActivePseudosimilarChain.mk' {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hinj : Function.Injective v)
    (hmate : ∀ j : Fin k,
      (G.induce (deletedPrefix v j)ᶜ).HasPseudosimilarMate
        ⟨v j, deletedPrefix_notMem_of_injective hinj j⟩) :
    IsActivePseudosimilarChain G v :=
  ⟨hinj, fun j ↦ ⟨deletedPrefix_notMem_of_injective hinj j, hmate j⟩⟩

/-- Every active pseudosimilarity chain `v` is injective. -/
theorem IsActivePseudosimilarChain.injective {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hv : IsActivePseudosimilarChain G v) : Function.Injective v :=
  hv.1

/-- At each index `j` of an active pseudosimilarity chain `v`, the vertex `v j` has a
pseudosimilar mate in `G.induce (deletedPrefix v j)ᶜ`. -/
theorem IsActivePseudosimilarChain.hasPseudosimilarMate {G : SimpleGraph V} {k : ℕ}
    {v : Fin k → V} (hv : IsActivePseudosimilarChain G v) (j : Fin k) :
    (G.induce (deletedPrefix v j)ᶜ).HasPseudosimilarMate
      ⟨v j, deletedPrefix_notMem_of_injective hv.injective j⟩ := by
  obtain ⟨_, hmate⟩ := hv.2 j
  exact hmate

/-- Every empty sequence `Fin 0 → V` is an active pseudosimilarity chain. -/
@[simp]
theorem isActivePseudosimilarChain_zero (G : SimpleGraph V) (v : Fin 0 → V) :
    IsActivePseudosimilarChain G v :=
  ⟨Function.injective_of_subsingleton v, fun j ↦ Fin.elim0 j⟩

/-- Induced isomorphism between stage-`j` subgraphs along `v` and `e ∘ v`. -/
def isoInduceComplDeletedPrefix (e : G ≃g H) {k : ℕ} (v : Fin k → V) (j : Fin k) :
    G.induce (deletedPrefix v j)ᶜ ≃g H.induce (deletedPrefix (e ∘ v) j)ᶜ :=
  e.induce
    ⟨fun _ hx ⟨i, hij, hi⟩ ↦ hx ⟨i, hij, e.injective hi⟩,
      e.injective.injOn,
      fun y hy ↦ ⟨e.symm y, fun ⟨i, hij, hi⟩ ↦ hy ⟨i, hij, by simpa using congrArg e hi⟩,
        e.apply_symm_apply y⟩⟩

/-- Induced isomorphism between `deletedFirst` subgraphs along `v` and `e ∘ v`. -/
def isoInduceComplDeletedFirst (e : G ≃g H) {k : ℕ} (v : Fin k → V) (s : ℕ) :
    G.induce (deletedFirst v s)ᶜ ≃g H.induce (deletedFirst (e ∘ v) s)ᶜ :=
  e.induce
    ⟨fun _ hx ⟨i, his, hi⟩ ↦ hx ⟨i, his, e.injective hi⟩,
      e.injective.injOn,
      fun y hy ↦ ⟨e.symm y, fun ⟨i, his, hi⟩ ↦ hy ⟨i, his, by simpa using congrArg e hi⟩,
        e.apply_symm_apply y⟩⟩

/-- Graph isomorphisms preserve and reflect active pseudosimilarity chains. -/
theorem iso_isActivePseudosimilarChain_iff (e : G ≃g H) {k : ℕ} (v : Fin k → V) :
    IsActivePseudosimilarChain G v ↔ IsActivePseudosimilarChain H (e ∘ v) := by
  rw [isActivePseudosimilarChain_iff, isActivePseudosimilarChain_iff,
    e.injective.of_comp_iff v]
  refine and_congr_right fun hinj ↦ forall_congr' fun j ↦ ?_
  have hj₁ : v j ∉ deletedPrefix v j := deletedPrefix_notMem_of_injective hinj j
  have hj₂ : (e ∘ v) j ∉ deletedPrefix (e ∘ v) j :=
    deletedPrefix_notMem_of_injective (e.injective.comp hinj) j
  refine ⟨fun ⟨_, hmate⟩ ↦ ⟨hj₂, ?_⟩, fun ⟨_, hmate⟩ ↦ ⟨hj₁, ?_⟩⟩
  · exact ((isoInduceComplDeletedPrefix e v j).hasPseudosimilarMate_iff ⟨v j, hj₁⟩).mp hmate
  · exact ((isoInduceComplDeletedPrefix e v j).hasPseudosimilarMate_iff ⟨v j, hj₁⟩).mpr hmate

/-- Active pseudosimilarity chains are invariant under taking the graph complement. -/
@[simp]
theorem isActivePseudosimilarChain_compl_iff (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) :
    IsActivePseudosimilarChain Gᶜ v ↔ IsActivePseudosimilarChain G v := by
  simp only [isActivePseudosimilarChain_iff, induce_compl_eq,
    SimpleGraph.hasPseudosimilarMate_compl_iff]

/-- The *pseudosimilarity depth* $\mathrm{psd}(G)$ of a simple graph `G` is the maximum length `k`
of an active pseudosimilarity chain in `G`. -/
noncomputable def pseudosimilarityDepth (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ v : Fin k → V, IsActivePseudosimilarChain G v}

/-- Definitional unfolding of `pseudosimilarityDepth`. -/
lemma pseudosimilarityDepth_def (G : SimpleGraph V) :
    pseudosimilarityDepth G =
      sSup {k : ℕ | ∃ v : Fin k → V, IsActivePseudosimilarChain G v} := by rfl

/-- On a finite vertex type, the set of active pseudosimilarity chain lengths is bounded above. -/
theorem bddAbove_activePseudosimilarChain_length [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ v : Fin k → V, IsActivePseudosimilarChain G v} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  refine ⟨n, fun k ⟨v, hv⟩ ↦ ?_⟩
  simpa using Fintype.card_le_of_injective (e ∘ v) (e.injective.comp hv.injective)

/-- On a finite vertex type, the length of any active pseudosimilarity chain in `G` is at most
`pseudosimilarityDepth G`. -/
theorem le_pseudosimilarityDepth [Finite V] {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hv : IsActivePseudosimilarChain G v) : k ≤ pseudosimilarityDepth G := by
  rw [pseudosimilarityDepth_def]
  exact le_csSup (bddAbove_activePseudosimilarChain_length G) ⟨v, hv⟩

/-- Every graph on a finite vertex type admits an active pseudosimilarity chain of length
`pseudosimilarityDepth G`. -/
theorem exists_isActivePseudosimilarChain_pseudosimilarityDepth [Finite V]
    (G : SimpleGraph V) :
    ∃ v : Fin (pseudosimilarityDepth G) → V, IsActivePseudosimilarChain G v := by
  rw [pseudosimilarityDepth_def]
  refine Nat.sSup_mem ?_ (bddAbove_activePseudosimilarChain_length G)
  exact ⟨0, Fin.elim0, isActivePseudosimilarChain_zero G Fin.elim0⟩

/-- Isomorphic graphs have equal pseudosimilarity depth. -/
theorem iso_pseudosimilarityDepth_eq (e : G ≃g H) :
    pseudosimilarityDepth G = pseudosimilarityDepth H := by
  rw [pseudosimilarityDepth_def, pseudosimilarityDepth_def]
  congr 1
  ext k
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨e ∘ v, (iso_isActivePseudosimilarChain_iff e v).mp hv⟩,
    fun ⟨w, hw⟩ ↦ ⟨e.symm ∘ w, (iso_isActivePseudosimilarChain_iff e.symm w).mp hw⟩⟩

/-- Pseudosimilarity depth is invariant under taking the graph complement. -/
@[simp]
theorem pseudosimilarityDepth_compl (G : SimpleGraph V) :
    pseudosimilarityDepth Gᶜ = pseudosimilarityDepth G := by
  simp only [pseudosimilarityDepth_def, isActivePseudosimilarChain_compl_iff]

/-- On a finite vertex type `V`, `pseudosimilarityDepth G ≤ Nat.card V`. -/
theorem pseudosimilarityDepth_le_natCard [Finite V] (G : SimpleGraph V) :
    pseudosimilarityDepth G ≤ Nat.card V := by
  let instFin : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := exists_isActivePseudosimilarChain_pseudosimilarityDepth G
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective v hv.injective

/-- On a `Fintype` vertex type `V`, `pseudosimilarityDepth G ≤ Fintype.card V`. -/
theorem pseudosimilarityDepth_le_card [Fintype V] (G : SimpleGraph V) :
    pseudosimilarityDepth G ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact pseudosimilarityDepth_le_natCard G

/-- The complete graph on any vertex type has pseudosimilarity depth `0`. -/
@[simp]
theorem pseudosimilarityDepth_top :
    pseudosimilarityDepth (⊤ : SimpleGraph V) = 0 := by
  rw [pseudosimilarityDepth_def]
  apply Nat.eq_zero_of_le_zero
  refine csSup_le ⟨0, Fin.elim0, isActivePseudosimilarChain_zero _ Fin.elim0⟩ ?_
  rintro k ⟨v, hv⟩
  by_contra! hk
  have hmate := hv.hasPseudosimilarMate ⟨0, hk⟩
  rw [SimpleGraph.induce_top] at hmate
  exact SimpleGraph.not_hasPseudosimilarMate_top _ hmate

/-- The empty graph on any vertex type has pseudosimilarity depth `0`. -/
@[simp]
theorem pseudosimilarityDepth_bot :
    pseudosimilarityDepth (⊥ : SimpleGraph V) = 0 := by
  rw [← pseudosimilarityDepth_compl, compl_bot, pseudosimilarityDepth_top]

/-- Any graph on a subsingleton vertex type has pseudosimilarity depth `0`. -/
theorem pseudosimilarityDepth_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    pseudosimilarityDepth G = 0 := by
  rw [pseudosimilarityDepth_def]
  apply Nat.eq_zero_of_le_zero
  refine csSup_le ⟨0, Fin.elim0, isActivePseudosimilarChain_zero G Fin.elim0⟩ ?_
  rintro k ⟨v, hv⟩
  by_contra! hk
  obtain ⟨⟨u, _⟩, hu⟩ := SimpleGraph.hasPseudosimilarMate_iff.mp (hv.hasPseudosimilarMate ⟨0, hk⟩)
  exact hu.ne (Subsingleton.elim _ _)

/-- The maximum pseudosimilarity depth $\mathrm{PS}(n)$ over all simple graphs on `n` vertices. -/
noncomputable def maxPseudosimilarityDepth (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ G : SimpleGraph (Fin n), pseudosimilarityDepth G = d}

/-- Definitional unfolding of `maxPseudosimilarityDepth`. -/
lemma maxPseudosimilarityDepth_def (n : ℕ) :
    maxPseudosimilarityDepth n =
      sSup {d : ℕ | ∃ G : SimpleGraph (Fin n), pseudosimilarityDepth G = d} := by rfl

private lemma bddAbove_maxPseudosimilarityDepth (n : ℕ) :
    BddAbove {d : ℕ | ∃ G : SimpleGraph (Fin n), pseudosimilarityDepth G = d} :=
  ⟨n, fun _ ⟨G, hG⟩ ↦ hG ▸ by simpa using pseudosimilarityDepth_le_card G⟩

/-- Every graph `G` on a `Fintype` vertex set of cardinality `n` has
`pseudosimilarityDepth G ≤ maxPseudosimilarityDepth n`. -/
theorem le_maxPseudosimilarityDepth {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (G : SimpleGraph V) :
    pseudosimilarityDepth G ≤ maxPseudosimilarityDepth n := by
  rw [maxPseudosimilarityDepth_def]
  refine le_csSup (bddAbove_maxPseudosimilarityDepth n) ?_
  exact ⟨G.overFin hcard, (iso_pseudosimilarityDepth_eq (G.overFinIso hcard)).symm⟩

/-- Every graph `G` on a finite vertex type `V` with `Nat.card V = n` has
`pseudosimilarityDepth G ≤ maxPseudosimilarityDepth n`. -/
theorem le_maxPseudosimilarityDepth_of_natCard {V : Type*} [Finite V] {n : ℕ}
    (hcard : Nat.card V = n) (G : SimpleGraph V) :
    pseudosimilarityDepth G ≤ maxPseudosimilarityDepth n := by
  let instFin : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  exact le_maxPseudosimilarityDepth hcard G

/-- For every `n : ℕ`, there exists a simple graph on `Fin n` attaining
`maxPseudosimilarityDepth n`. -/
theorem exists_graph_pseudosimilarityDepth_eq_max (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), pseudosimilarityDepth G = maxPseudosimilarityDepth n := by
  rw [maxPseudosimilarityDepth_def]
  refine Nat.sSup_mem ?_ (bddAbove_maxPseudosimilarityDepth n)
  exact ⟨pseudosimilarityDepth (⊥ : SimpleGraph (Fin n)), ⊥, rfl⟩

/-- The maximum pseudosimilarity depth of an `n`-vertex graph is at most `n`. -/
theorem maxPseudosimilarityDepth_le_self (n : ℕ) : maxPseudosimilarityDepth n ≤ n := by
  obtain ⟨G, hG⟩ := exists_graph_pseudosimilarityDepth_eq_max n
  simpa [hG] using pseudosimilarityDepth_le_card G

/-- The maximum pseudosimilarity depth on `0` vertices is `0`. -/
@[simp]
theorem maxPseudosimilarityDepth_zero : maxPseudosimilarityDepth 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxPseudosimilarityDepth_le_self 0)

/-- The maximum pseudosimilarity depth on `1` vertex is `0`. -/
@[simp]
theorem maxPseudosimilarityDepth_one : maxPseudosimilarityDepth 1 = 0 := by
  obtain ⟨G, hG⟩ := exists_graph_pseudosimilarityDepth_eq_max 1
  rw [← hG]
  exact pseudosimilarityDepth_eq_zero_of_subsingleton G

end ActiveChainsAndDepth

/-! ### 2. Elementary Upper Bound $\mathrm{PS}(n) \le n - 7$ -/

section ElementaryUpperBound

/-- Whenever `0 < pseudosimilarityDepth G` on a finite vertex type `V`, we have
`pseudosimilarityDepth G + 7 ≤ Nat.card V`. -/
theorem pseudosimilarityDepth_add_seven_le_card {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpos : 0 < pseudosimilarityDepth G) :
    pseudosimilarityDepth G + 7 ≤ Nat.card V := by
  classical
  let instFin : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := exists_isActivePseudosimilarChain_pseudosimilarityDepth G
  let k := pseudosimilarityDepth G
  let j : Fin k := ⟨k - 1, Nat.sub_lt hpos Nat.one_pos⟩
  obtain ⟨u, hpseudo⟩ := SimpleGraph.hasPseudosimilarMate_iff.mp (hv.hasPseudosimilarMate j)
  have hcard_gt : ¬ Nat.card ↥(deletedPrefix v j)ᶜ ≤ 7 := fun hle ↦
    SimpleGraph.not_isPseudosimilar_of_card_le_seven hle (G.induce (deletedPrefix v j)ᶜ)
      u ⟨v j, deletedPrefix_notMem_of_injective hv.injective j⟩ hpseudo
  have hsub_eq : deletedPrefix v j =
      Set.range (fun t : Fin (k - 1) ↦ v ⟨t.1, by omega⟩) := by
    ext w
    simp only [mem_deletedPrefix_iff, Set.mem_range]
    exact ⟨fun ⟨i, hij, hi⟩ ↦ ⟨⟨i.1, hij⟩, hi⟩,
      fun ⟨t, ht⟩ ↦ ⟨⟨t.1, by omega⟩, t.2, ht⟩⟩
  have hinj_pre : Function.Injective (fun t : Fin (k - 1) ↦ v ⟨t.1, by omega⟩) := by
    intro t₁ t₂ ht
    have ht_eq : (⟨t₁.1, by omega⟩ : Fin k) = ⟨t₂.1, by omega⟩ := hv.injective ht
    exact Fin.ext (Fin.mk.inj ht_eq)
  have hcard_c : Nat.card ↥(deletedPrefix v j)ᶜ = Nat.card V - (k - 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsum := Fintype.card_congr
      (sumComplEquiv (fun t : Fin (k - 1) ↦ v ⟨t.1, by omega⟩) hinj_pre)
    rw [Fintype.card_sum, Fintype.card_fin] at hsum
    have hcongr : ↥(Set.range (fun t : Fin (k - 1) ↦ v ⟨t.1, by omega⟩))ᶜ ≃
        ↥(deletedPrefix v j)ᶜ :=
      Equiv.subtypeEquivRight (fun x ↦ by rw [hsub_eq])
    rw [← Fintype.card_congr hcongr]
    omega
  change k + 7 ≤ Nat.card V
  omega

/-- Every simple graph on at most `7` vertices has pseudosimilarity depth `0`. -/
theorem pseudosimilarityDepth_eq_zero_of_card_le_seven {V : Type*} [Finite V]
    (hV : Nat.card V ≤ 7) (G : SimpleGraph V) :
    pseudosimilarityDepth G = 0 := by
  rcases Nat.eq_zero_or_pos (pseudosimilarityDepth G) with h0 | hpos
  · exact h0
  · have h := pseudosimilarityDepth_add_seven_le_card hpos
    omega

/-- For every finite simple graph `G`, `pseudosimilarityDepth G ≤ Nat.card V - 7`. -/
theorem pseudosimilarityDepth_le_sub_seven {V : Type*} [Finite V] (G : SimpleGraph V) :
    pseudosimilarityDepth G ≤ Nat.card V - 7 := by
  rcases Nat.eq_zero_or_pos (pseudosimilarityDepth G) with h0 | hpos
  · omega
  · have h := pseudosimilarityDepth_add_seven_le_card hpos
    omega

/-- Integer-valued upper bound `(pseudosimilarityDepth G : ℤ) ≤ (Nat.card V : ℤ) - 7` for
finite graphs on at least `7` vertices. -/
theorem pseudosimilarityDepth_coe_int_le_sub_seven {V : Type*} [Finite V]
    (hV : 7 ≤ Nat.card V) (G : SimpleGraph V) :
    (pseudosimilarityDepth G : ℤ) ≤ (Nat.card V : ℤ) - 7 := by
  have h := pseudosimilarityDepth_le_sub_seven G
  omega

/-- For every `n ≤ 7`, `maxPseudosimilarityDepth n = 0`. -/
theorem maxPseudosimilarityDepth_eq_zero_of_le_seven {n : ℕ} (hn : n ≤ 7) :
    maxPseudosimilarityDepth n = 0 := by
  obtain ⟨G, hG⟩ := exists_graph_pseudosimilarityDepth_eq_max n
  rw [← hG]
  exact pseudosimilarityDepth_eq_zero_of_card_le_seven (by simp [hn]) G

/-- For every `n : ℕ`, `maxPseudosimilarityDepth n ≤ n - 7`. -/
theorem maxPseudosimilarityDepth_le_sub_seven (n : ℕ) :
    maxPseudosimilarityDepth n ≤ n - 7 := by
  obtain ⟨G, hG⟩ := exists_graph_pseudosimilarityDepth_eq_max n
  simpa [hG] using pseudosimilarityDepth_le_sub_seven G

/-- Integer-valued upper bound `(maxPseudosimilarityDepth n : ℤ) ≤ (n : ℤ) - 7` for `n ≥ 7`. -/
theorem maxPseudosimilarityDepth_coe_int_le_sub_seven {n : ℕ} (hn : 7 ≤ n) :
    (maxPseudosimilarityDepth n : ℤ) ≤ (n : ℤ) - 7 := by
  have h := maxPseudosimilarityDepth_le_sub_seven n
  omega

/-- Real-valued upper bound `(maxPseudosimilarityDepth n : ℝ) ≤ (n : ℝ) - 7` for `n ≥ 7`. -/
theorem maxPseudosimilarityDepth_coe_le_sub_seven {n : ℕ} (hn : 7 ≤ n) :
    (maxPseudosimilarityDepth n : ℝ) ≤ (n : ℝ) - 7 := by
  have hle : (maxPseudosimilarityDepth n : ℝ) ≤ ((n - 7 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (maxPseudosimilarityDepth_le_sub_seven n)
  rwa [Nat.cast_sub hn] at hle

/-- The maximum pseudosimilarity depth on `8` vertices is `1`. -/
theorem maxPseudosimilarityDepth_eight : maxPseudosimilarityDepth 8 = 1 := by
  have hle : maxPseudosimilarityDepth 8 ≤ 1 := maxPseudosimilarityDepth_le_sub_seven 8
  let v : Fin 1 → Fin 8 := fun _ ↦ 0
  have hinj : Function.Injective v := Function.injective_of_subsingleton v
  have hchain : IsActivePseudosimilarChain SimpleGraph.hararyPalmerEightGraph v := by
    refine IsActivePseudosimilarChain.mk' hinj fun j ↦ ?_
    have hj0 : j = 0 := Fin.eq_zero j
    have hnotmem : ∀ x : Fin 8, x ∉ deletedPrefix v j := by
      intro x ⟨i, hij, _⟩
      subst hj0
      exact Fin.not_lt_zero i hij
    let e : SimpleGraph.hararyPalmerEightGraph ≃g
        SimpleGraph.hararyPalmerEightGraph.induce (deletedPrefix v j)ᶜ :=
      { toFun := fun x ↦ ⟨x, hnotmem x⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    refine (e.hasPseudosimilarMate_iff 0).mp ?_
    exact SimpleGraph.HasPseudosimilarMate.mk
      SimpleGraph.hararyPalmerEightGraph_isPseudosimilar.symm
  have hdepth : 1 ≤ pseudosimilarityDepth SimpleGraph.hararyPalmerEightGraph :=
    le_pseudosimilarityDepth hchain
  have hmax : pseudosimilarityDepth SimpleGraph.hararyPalmerEightGraph ≤
      maxPseudosimilarityDepth 8 :=
    le_maxPseudosimilarityDepth (Fintype.card_fin 8) SimpleGraph.hararyPalmerEightGraph
  omega

end ElementaryUpperBound

end Papers.arxiv_2609_00394
