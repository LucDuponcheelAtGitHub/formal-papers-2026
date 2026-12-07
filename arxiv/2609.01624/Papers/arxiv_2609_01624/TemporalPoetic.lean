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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Multiset.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2609_01624.SimplicialBridge
public import Papers.arxiv_2609_01624.Symmetrization
public import Papers.arxiv_2609_01624.TOHypergraph

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Connectome, Poetic, and Temporal Hypergraph Constructions

This module formalizes the three domain constructions of totally ordered and walk hypergraphs
together with their structural properties, similarity metrics, and benchmark witnesses:

1. **Connectome maximal-clique TO-hypergraphs and Jaccard similarity**: conversion of a directed
   graph into a reduced TO-hypergraph via maximal simplices of its directed flag complex, a
   parameterized witness separating cropped higher-order edge multiplicity from sparse pairwise
   connectivity, and the Jaccard similarity index on finite vertex ensembles.
2. **Poetic / walk hypergraphs with repeated vertices**: finite hypergraphs allowing repeated
   vertices within an edge and repeated edges, embedding of `TOHypergraph`, `k`-edges, `k`-degrees,
   positional degrees, cropped subhypergraphs, degenerate-retaining column-shuffled configuration
   models preserving edge counts and positional occurrence counts unconditionally, and the six-word
   cropped multiplicity benchmark.
3. **Temporal causal-chain TO-hypergraphs**: loopless timestamped directed edges and temporal
   graphs (with symmetric embedding of undirected timestamped interactions), causal chains at time
   gap `t`, simple temporal and maximal-chain TO-hypergraphs, time-gap monotonicity, contiguous
   subchain closure, maximal extension on finite temporal graphs, and non-monotonicity of maximal
   temporal chains.

## Main declarations

- `Papers.arxiv_2609_01624.connectomeTOHypergraph`,
  `Papers.arxiv_2609_01624.connectomeCroppedWitnessDigraph`,
  `Papers.arxiv_2609_01624.jaccardIndex`: maximal-clique connectome TO-hypergraphs, cropped
  higher-order multiplicity vs. pairwise sparsity witness, and Jaccard similarity index.
- `Papers.arxiv_2609_01624.WalkHypergraph`,
  `Papers.arxiv_2609_01624.TOHypergraph.toWalkHypergraph`,
  `Papers.arxiv_2609_01624.WalkHypergraph.croppedSubhypergraph`,
  `Papers.arxiv_2609_01624.WalkHypergraph.shuffleColumnsKeepDegenerates`,
  `Papers.arxiv_2609_01624.whitmanWalkHypergraph`: walk hypergraphs with repeated vertices,
  degenerate-retaining column shuffling, and the cropped poetic multiplicity benchmark.
- `Papers.arxiv_2609_01624.TemporalEdge`,
  `Papers.arxiv_2609_01624.TemporalGraph`,
  `Papers.arxiv_2609_01624.IsTemporalChain`,
  `Papers.arxiv_2609_01624.temporalTOHypergraph`,
  `Papers.arxiv_2609_01624.IsMaximalTemporalChain`,
  `Papers.arxiv_2609_01624.maximalTemporalTOHypergraph`: temporal causal-chain TO-hypergraphs,
  time-gap monotonicity, subchain closure, and maximal-chain non-monotonicity.

## Source correspondence

- `arXiv:2609.01624v2`, Section 2.1 (`preliminaries.tex:34`): hypergraphs allowing repeated
  vertices within an edge (`WalkHypergraph`).
- `arXiv:2609.01624v2`, Section 4.7 (`to_richclub.tex:499-592`):
  - `\label{sec:connectomes}` (`to_richclub.tex:503-540`): `connectomeTOHypergraph`,
    `connectomeCroppedWitnessDigraph`, `connectomeCroppedWitness_properties`, and `jaccardIndex`.
  - `\label{sec:poetic}` (`to_richclub.tex:550-564`): `WalkHypergraph`,
    `WalkHypergraph.shuffleColumnsKeepDegenerates`, `WhitmanWord`, `whitmanWalkHypergraph`, and
    `whitman_cropped_multiplicities`.
  - `\label{sec:temporal}` and eq. `\label{eq:temporal}` (`to_richclub.tex:569-592`):
    `TemporalEdge`, `TemporalGraph`, `IsTemporalChain`, `temporalTOHypergraph`,
    `IsMaximalTemporalChain`, `maximalTemporalTOHypergraph`, `temporalTOHypergraph_mono`,
    `IsTemporalChain.subchain_of_infix`, and `not_mono_maximalTemporalTOHypergraph`.
-/

public section

namespace Papers.arxiv_2609_01624

open scoped BigOperators

private lemma multiset_filter_replicate {α : Type*} (n : ℕ) (a : α) (p : α → Prop)
    [DecidablePred p] :
    (Multiset.replicate n a).filter p = if p a then Multiset.replicate n a else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons, ih]; split_ifs <;> simp

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β] (s : Multiset α)
    (f : α → β) (b : β) :
    Multiset.count b (s.map f) = (s.filter fun a ↦ b = f a).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases h : b = f a
    · subst h; simp [ih]
    · simp [h, ih]

/-! ### Connectome Maximal-Clique TO-Hypergraphs and Jaccard Similarity -/

section ConnectomesAndJaccard

/-- The TO-hypergraph of a connectome digraph `D` on `verts`, whose hyperedges are the maximal
simplices of size at least `2` in the directed flag complex of `D`. -/
noncomputable def connectomeTOHypergraph {V : Type*} (verts : Finset V) (D : Digraph V) :
    TOHypergraph V :=
  maximalSimplicesTOHypergraph (directedFlagComplex verts D)

/-- Definitional unfolding of `connectomeTOHypergraph`. -/
lemma connectomeTOHypergraph_def {V : Type*} (verts : Finset V) (D : Digraph V) :
    connectomeTOHypergraph verts D =
      maximalSimplicesTOHypergraph (directedFlagComplex verts D) := by rfl

/-- Vertex set of `connectomeTOHypergraph verts D`. -/
@[simp, grind =]
lemma connectomeTOHypergraph_verts {V : Type*} (verts : Finset V) (D : Digraph V) :
    (connectomeTOHypergraph verts D).verts = verts := by simp [connectomeTOHypergraph_def]

/-- Every connectome TO-hypergraph is reduced. -/
theorem isReduced_connectomeTOHypergraph {V : Type*} (verts : Finset V) (D : Digraph V) :
    (connectomeTOHypergraph verts D).IsReduced := by
  rw [connectomeTOHypergraph_def]
  exact isReduced_maximalSimplicesTOHypergraph (directedFlagComplex verts D)

/-- Every connectome TO-hypergraph is simple. -/
theorem isSimple_connectomeTOHypergraph {V : Type*} (verts : Finset V) (D : Digraph V) :
    (connectomeTOHypergraph verts D).IsSimple :=
  (isReduced_connectomeTOHypergraph verts D).isSimple

/-- Hyperedges of `connectomeTOHypergraph verts D` are precisely the maximal directed cliques of
size at least `2` supported in `verts`. -/
@[simp]
theorem mem_connectomeTOHypergraph_edges_iff {V : Type*} {verts : Finset V} {D : Digraph V}
    {e : List V} :
    e ∈ (connectomeTOHypergraph verts D).edges ↔
      e.Nodup ∧ 2 ≤ e.length ∧ (∀ v ∈ e, v ∈ verts) ∧ e.Pairwise D.Adj ∧
        ∀ τ : List V, τ.Nodup → (∀ v ∈ τ, v ∈ verts) → τ.Pairwise D.Adj → e.Sublist τ → e = τ := by
  rw [connectomeTOHypergraph_def, mem_maximalSimplicesTOHypergraph_edges,
    mem_directedFlagComplex_iff_pairwise]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hnod, _, hverts, hpair⟩, hlen2, hmax⟩
    refine ⟨hnod, hlen2, hverts, hpair, fun τ hτnod hτverts hτpair hsub ↦ ?_⟩
    have hτlen : 1 ≤ τ.length := by have := hsub.length_le; omega
    exact hmax τ (mem_directedFlagComplex_iff_pairwise.mpr ⟨hτnod, hτlen, hτverts, hτpair⟩) hsub
  · rintro ⟨hnod, hlen2, hverts, hpair, hmax⟩
    refine ⟨⟨hnod, by omega, hverts, hpair⟩, hlen2, fun τ hτ hsub ↦ ?_⟩
    rcases mem_directedFlagComplex_iff_pairwise.mp hτ with ⟨hτnod, _, hτverts, hτpair⟩
    exact hmax τ hτnod hτverts hτpair hsub

/-- Characterization of `k`-edges of `connectomeTOHypergraph verts D` as maximal directed cliques
of length `k`. -/
theorem mem_connectomeTOHypergraph_kEdges_iff {V : Type*} {verts : Finset V} {D : Digraph V}
    {k : ℕ} {e : List V} :
    e ∈ (connectomeTOHypergraph verts D).kEdges k ↔
      e.Nodup ∧ e.length = k ∧ 2 ≤ k ∧ (∀ v ∈ e, v ∈ verts) ∧ e.Pairwise D.Adj ∧
        ∀ τ : List V, τ.Nodup → (∀ v ∈ τ, v ∈ verts) → τ.Pairwise D.Adj → e.Sublist τ → e = τ := by
  rw [TOHypergraph.mem_kEdges, mem_connectomeTOHypergraph_edges_iff]
  exact ⟨fun ⟨⟨h1, h2, h3, h4, h5⟩, rfl⟩ ↦ ⟨h1, rfl, h2, h3, h4, h5⟩,
    fun ⟨h1, rfl, h2, h3, h4, h5⟩ ↦ ⟨⟨h1, h2, h3, h4, h5⟩, rfl⟩⟩

/-- Loopless digraph on `Fin (m + 3)` with a single edge `0 → 1` inside `{0, 1, 2}` (leaving `2`
isolated) together with feedforward fans `0 → 3 + j` and `1 → 3 + j` for `0 ≤ j < m`. -/
def connectomeCroppedWitnessDigraph (m : ℕ) : Digraph (Fin (m + 3)) where
  Adj u v := (u.1 = 0 ∧ v.1 = 1) ∨ ((u.1 = 0 ∨ u.1 = 1) ∧ 3 ≤ v.1)

/-- `connectomeCroppedWitnessDigraph m` has no self-loops. -/
theorem isLoopless_connectomeCroppedWitnessDigraph (m : ℕ) :
    (connectomeCroppedWitnessDigraph m).IsLoopless := by
  intro u hu
  change (u.1 = 0 ∧ u.1 = 1) ∨ ((u.1 = 0 ∨ u.1 = 1) ∧ 3 ≤ u.1) at hu
  rcases hu with ⟨h0, h1⟩ | ⟨h01, h3⟩ <;> omega

private lemma length_le_three_of_clique_witness {m : ℕ} {σ : List (Fin (m + 3))}
    (hnod : σ.Nodup) (hpair : σ.Pairwise (connectomeCroppedWitnessDigraph m).Adj) :
    σ.length ≤ 3 := by
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp
  · simp
  · simp
  · simp
  · exfalso
    rcases List.nodup_cons.mp hnod with ⟨ha_mem, hnod1⟩
    rcases List.nodup_cons.mp hnod1 with ⟨hb_mem, _⟩
    have hab : a.1 ≠ b.1 := Fin.val_ne_of_ne fun h ↦ ha_mem (h ▸ List.mem_cons_self)
    have hac : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h ↦
      ha_mem (List.mem_cons_of_mem b (h ▸ List.mem_cons_self))
    have hbc : b.1 ≠ c.1 := Fin.val_ne_of_ne fun h ↦ hb_mem (h ▸ List.mem_cons_self)
    rcases List.pairwise_cons.mp hpair with ⟨had_all, hp1⟩
    rcases List.pairwise_cons.mp hp1 with ⟨hbd_all, hp2⟩
    rcases List.pairwise_cons.mp hp2 with ⟨hcd_all, _⟩
    have had := had_all d (by simp)
    have hbd := hbd_all d (by simp)
    have hcd := hcd_all d (by simp)
    have ha01 : a.1 = 0 ∨ a.1 = 1 := had.elim (fun h ↦ Or.inl h.1) And.left
    have hb01 : b.1 = 0 ∨ b.1 = 1 := hbd.elim (fun h ↦ Or.inl h.1) And.left
    have hc01 : c.1 = 0 ∨ c.1 = 1 := hcd.elim (fun h ↦ Or.inl h.1) And.left
    omega

private lemma kEdges_three_connectomeCroppedWitnessDigraph (m : ℕ) :
    (connectomeTOHypergraph Finset.univ (connectomeCroppedWitnessDigraph m)).kEdges 3 =
      (Finset.univ : Finset (Fin m)).val.map fun j ↦
        [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3 + j.1, by omega⟩] := by
  let D := connectomeCroppedWitnessDigraph m
  let f : Fin m → List (Fin (m + 3)) :=
    fun j ↦ [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3 + j.1, by omega⟩]
  have hnodL : ((connectomeTOHypergraph Finset.univ D).kEdges 3).Nodup :=
    (isSimple_connectomeTOHypergraph Finset.univ D).filter _
  have hnodR : ((Finset.univ : Finset (Fin m)).val.map f).Nodup := by
    refine Multiset.Nodup.map (fun i j hij ↦ ?_) (Finset.nodup _)
    simp only [f, List.cons.injEq, Fin.mk.injEq] at hij; ext; omega
  rw [Multiset.Nodup.ext hnodL hnodR]
  intro e; rw [mem_connectomeTOHypergraph_kEdges_iff, Multiset.mem_map]
  constructor
  · rintro ⟨_, hlen, _, _, hpair, _⟩
    rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    rcases List.pairwise_cons.mp hpair with ⟨habc, hpbc⟩
    rcases List.pairwise_cons.mp hpbc with ⟨hbc_list, _⟩
    have hab : D.Adj a b := habc b List.mem_cons_self
    have hbc : D.Adj b c := hbc_list c List.mem_cons_self
    have hb01 : b.1 = 0 ∨ b.1 = 1 := hbc.elim (fun h ↦ Or.inl h.1) And.left
    have ha0b1 : a.1 = 0 ∧ b.1 = 1 := hab.elim id fun ⟨_, h3⟩ ↦ by omega
    have hc3 : 3 ≤ c.1 := hbc.elim (fun ⟨_, _⟩ ↦ by omega) And.right
    refine ⟨⟨c.1 - 3, by omega⟩, Finset.mem_val.mpr (Finset.mem_univ _), ?_⟩
    simp only [f, List.cons.injEq, and_true]
    exact ⟨Fin.ext ha0b1.1.symm, Fin.ext ha0b1.2.symm, Fin.ext (by dsimp; omega)⟩
  · rintro ⟨j, _, rfl⟩
    have hnod_f : (f j).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, List.nodup_singleton _⟩
      · rcases List.mem_cons.mp h with h1 | h2
        · exact absurd (Fin.mk.inj h1) (by omega)
        · exact absurd (Fin.mk.inj (List.mem_singleton.mp h2)) (by omega)
      · exact absurd (Fin.mk.inj (List.mem_singleton.mp h)) (by omega)
    have hpair_f : (f j).Pairwise D.Adj := by
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl ⟨rfl, rfl⟩
        · rcases List.mem_singleton.mp hx with rfl
          exact Or.inr ⟨Or.inl rfl, by dsimp; omega⟩
      · intro x hx
        rcases List.mem_singleton.mp hx with rfl
        exact Or.inr ⟨Or.inr rfl, by dsimp; omega⟩
      · intro _ hx; exact False.elim (List.not_mem_nil hx)
    refine ⟨hnod_f, rfl, by decide, fun _ _ ↦ Finset.mem_univ _, hpair_f,
      fun τ hτnod _ hτpair hsub ↦ ?_⟩
    have hle := length_le_three_of_clique_witness hτnod hτpair
    exact hsub.eq_of_length (le_antisymm hsub.length_le (by simpa [f] using hle))

/-- On `connectomeCroppedWitnessDigraph m` (`1 ≤ m`) and the `3`-vertex subset `W = {0, 1, 2}`,
the pairwise subgraph `TOHypergraph.ofDigraph W D` has the single directed edge `[0, 1]` with
vertex `2` isolated, whereas the cropped `3`-tier connectome subhypergraph on `W` contains `[0, 1]`
with multiplicity `m` and `connectomeTOHypergraph Finset.univ D` has no `2`-edges. -/
theorem connectomeCroppedWitness_properties (m : ℕ) (hm : 1 ≤ m) :
    let D := connectomeCroppedWitnessDigraph m
    let v₀ : Fin (m + 3) := ⟨0, by omega⟩
    let v₁ : Fin (m + 3) := ⟨1, by omega⟩
    let v₂ : Fin (m + 3) := ⟨2, by omega⟩
    let W : Finset (Fin (m + 3)) := {v₀, v₁, v₂}
    D.IsLoopless ∧
      W.card = 3 ∧
      (TOHypergraph.ofDigraph W D).edges = {[v₀, v₁]} ∧
      (TOHypergraph.ofDigraph W D).kDegree 2 v₂ = 0 ∧
      (connectomeTOHypergraph Finset.univ D).kEdges 2 = 0 ∧
      (((connectomeTOHypergraph Finset.univ D).kTierSubhypergraph 3).croppedSubhypergraph W).edges =
        Multiset.replicate m [v₀, v₁] ∧
      Multiset.count [v₀, v₁]
        (((connectomeTOHypergraph Finset.univ D).kTierSubhypergraph 3).croppedSubhypergraph
          W).edges = m := by
  intro D v₀ v₁ v₂ W
  have hv01 : v₀ ≠ v₁ := by simp [v₀, v₁]
  have hv02 : v₀ ≠ v₂ := by simp [v₀, v₂]
  have hv12 : v₁ ≠ v₂ := by simp [v₁, v₂]
  have hWcard : W.card = 3 := by simp [W, hv01, hv02, hv12]
  have hpair_edges : (TOHypergraph.ofDigraph W D).edges = {[v₀, v₁]} := by
    rw [Multiset.Nodup.ext (TOHypergraph.isSimple_ofDigraph W D) (Multiset.nodup_singleton _)]
    intro e; rw [TOHypergraph.mem_ofDigraph_edges, Multiset.mem_singleton]
    constructor
    · rintro ⟨u, hu, v, hv, _, hadj, rfl⟩
      have hv_lt : v.1 < 3 := by
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [v₀, v₁, v₂]
      rcases hadj with ⟨hu0, hv1⟩ | ⟨_, hv3⟩
      · simp only [List.cons.injEq, and_true]; exact ⟨Fin.ext hu0, Fin.ext hv1⟩
      · omega
    · rintro rfl
      exact ⟨v₀, by simp [W], v₁, by simp [W], hv01, Or.inl ⟨rfl, rfl⟩, rfl⟩
  have hkdeg2 : (TOHypergraph.ofDigraph W D).kDegree 2 v₂ = 0 := by
    rw [TOHypergraph.kDegree_def, TOHypergraph.kEdges_def, hpair_edges]
    simp [hv02.symm, hv12.symm]
  have hkEdges2 : (connectomeTOHypergraph Finset.univ D).kEdges 2 = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]; intro e he
    rcases mem_connectomeTOHypergraph_kEdges_iff.mp he with ⟨_, hlen, _, _, hpair, hmax⟩
    rcases e with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
    have hab : D.Adj a b := (List.pairwise_cons.mp hpair).1 b List.mem_cons_self
    let w₀ : Fin (m + 3) := ⟨3, by omega⟩
    rcases hab with ⟨ha0, hb1⟩ | ⟨ha01, hb3⟩
    · have ha : a = v₀ := Fin.ext ha0
      have hb : b = v₁ := Fin.ext hb1
      subst ha hb
      have h3nod : ([v₀, v₁, w₀] : List (Fin (m + 3))).Nodup := by simp [v₀, v₁, w₀]
      have h3pair : ([v₀, v₁, w₀] : List (Fin (m + 3))).Pairwise D.Adj := by
        refine List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl ⟨rfl, rfl⟩
          · rcases List.mem_singleton.mp hx with rfl; exact Or.inr ⟨Or.inl rfl, by simp [w₀]⟩
        · intro x hx
          rcases List.mem_singleton.mp hx with rfl; exact Or.inr ⟨Or.inr rfl, by simp [w₀]⟩
        · intro _ hx; exact False.elim (List.not_mem_nil hx)
      have hbad := congrArg List.length (hmax [v₀, v₁, w₀] h3nod (fun _ _ ↦ Finset.mem_univ _)
        h3pair (List.Sublist.cons_cons v₀ (List.Sublist.cons_cons v₁ (List.nil_sublist _))))
      simp at hbad
    · have h3nod : ([v₀, v₁, b] : List (Fin (m + 3))).Nodup := by
        have hv0_val : v₀.1 = 0 := rfl
        have hv1_val : v₁.1 = 1 := rfl
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, List.nodup_singleton _⟩
        · rcases List.mem_cons.mp h with h1 | h2
          · exact hv01 h1
          · have hv := congrArg Fin.val (List.mem_singleton.mp h2); omega
        · have hv := congrArg Fin.val (List.mem_singleton.mp h); omega
      have h3pair : ([v₀, v₁, b] : List (Fin (m + 3))).Pairwise D.Adj := by
        refine List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl ⟨rfl, rfl⟩
          · rcases List.mem_singleton.mp hx with rfl; exact Or.inr ⟨Or.inl rfl, hb3⟩
        · intro x hx
          rcases List.mem_singleton.mp hx with rfl; exact Or.inr ⟨Or.inr rfl, hb3⟩
        · intro _ hx; exact False.elim (List.not_mem_nil hx)
      have hsub : [a, b].Sublist [v₀, v₁, b] := by
        rcases ha01 with ha0 | ha1
        · rw [show a = v₀ from Fin.ext ha0]
          exact List.Sublist.cons_cons v₀ (List.Sublist.cons v₁ (List.Sublist.refl [b]))
        · rw [show a = v₁ from Fin.ext ha1]
          exact List.Sublist.cons v₀ (List.Sublist.refl [v₁, b])
      have hbad := congrArg List.length
        (hmax [v₀, v₁, b] h3nod (fun _ _ ↦ Finset.mem_univ _) h3pair hsub)
      simp at hbad
  have hcrop :
      (((connectomeTOHypergraph Finset.univ D).kTierSubhypergraph 3).croppedSubhypergraph W).edges =
        Multiset.replicate m [v₀, v₁] := by
    rw [TOHypergraph.croppedSubhypergraph_edges, TOHypergraph.kTierSubhypergraph_edges,
      kEdges_three_connectomeCroppedWitnessDigraph m, Multiset.map_map]
    let g : Fin m → List (Fin (m + 3)) :=
      (fun e : List (Fin (m + 3)) ↦ e.filter (· ∈ W)) ∘
        fun j : Fin m ↦ [v₀, v₁, ⟨3 + j.1, by omega⟩]
    have hmap_const : (Finset.univ : Finset (Fin m)).val.map g = Multiset.replicate m [v₀, v₁] := by
      have hpt : ∀ j ∈ (Finset.univ : Finset (Fin m)).val, g j = [v₀, v₁] := by
        intro j _
        have hv0W : v₀ ∈ W := by simp [W]
        have hv1W : v₁ ∈ W := by simp [W]
        have hwW : (⟨3 + j.1, by omega⟩ : Fin (m + 3)) ∉ W := by
          simp only [W, Finset.mem_insert, Finset.mem_singleton, v₀, v₁, v₂, Fin.ext_iff]
          omega
        simp [g, Function.comp_apply, hv0W, hv1W, hwW]
      rw [Multiset.map_congr rfl hpt, Multiset.map_const']; simp
    rw [hmap_const, multiset_filter_replicate]; simp
  refine ⟨isLoopless_connectomeCroppedWitnessDigraph m, hWcard, hpair_edges, hkdeg2, hkEdges2,
    hcrop, ?_⟩
  rw [hcrop, Multiset.count_replicate_self]

/-- The Jaccard similarity index `|A ∩ B| / |A ∪ B|` of two finite vertex ensembles `A` and `B`
(`0` when `A` and `B` are both empty). -/
noncomputable def jaccardIndex {V : Type*} (A B : Finset V) : ℝ := by
  classical exact ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)

/-- Pointwise formula for `jaccardIndex` under `[DecidableEq V]`. -/
@[simp, grind =]
lemma jaccardIndex_apply {V : Type*} [DecidableEq V] (A B : Finset V) :
    jaccardIndex A B = ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) := by
  classical
  obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›
  rfl

/-- Symmetry of the Jaccard similarity index. -/
theorem jaccardIndex_comm {V : Type*} (A B : Finset V) :
    jaccardIndex A B = jaccardIndex B A := by
  classical simp [jaccardIndex_apply, Finset.inter_comm, Finset.union_comm]

/-- Non-negativity of the Jaccard similarity index. -/
theorem jaccardIndex_nonneg {V : Type*} (A B : Finset V) : 0 ≤ jaccardIndex A B := by
  classical rw [jaccardIndex_apply]; positivity

/-- The Jaccard similarity index is bounded above by `1`. -/
theorem jaccardIndex_le_one {V : Type*} (A B : Finset V) : jaccardIndex A B ≤ 1 := by
  classical
  rw [jaccardIndex_apply]
  have hle : ((A ∩ B).card : ℝ) ≤ ((A ∪ B).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

/-- On empty sets, `jaccardIndex ∅ ∅ = 0`. -/
@[simp]
theorem jaccardIndex_empty_empty {V : Type*} : jaccardIndex (∅ : Finset V) ∅ = 0 := by
  classical simp [jaccardIndex_apply]

/-- When `A ∪ B` is non-empty, the Jaccard similarity index vanishes if and only if `A` and `B`
are disjoint. -/
theorem jaccardIndex_eq_zero_iff {V : Type*} [DecidableEq V] {A B : Finset V}
    (hne : (A ∪ B).Nonempty) : jaccardIndex A B = 0 ↔ Disjoint A B := by
  have hpos : (0 : ℝ) < ((A ∪ B).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  rw [jaccardIndex_apply, div_eq_zero_iff]
  simp [ne_of_gt hpos, Finset.disjoint_iff_inter_eq_empty]

/-- When `A ∪ B` is non-empty, the Jaccard similarity index equals `1` if and only if `A = B`. -/
theorem jaccardIndex_eq_one_iff {V : Type*} [DecidableEq V] {A B : Finset V}
    (hne : (A ∪ B).Nonempty) : jaccardIndex A B = 1 ↔ A = B := by
  have hpos : (0 : ℝ) < ((A ∪ B).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  rw [jaccardIndex_apply, div_eq_iff (ne_of_gt hpos), one_mul, Nat.cast_inj]
  have hsub : A ∩ B ⊆ A ∪ B := Finset.inter_subset_left.trans Finset.subset_union_left
  refine ⟨fun hcard ↦ ?_, fun h ↦ by subst h; simp⟩
  have heq : A ∩ B = A ∪ B := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  exact Finset.Subset.antisymm
    (fun x hx ↦ (Finset.mem_inter.mp (heq ▸ Finset.mem_union_left B hx)).2)
    (fun x hx ↦ (Finset.mem_inter.mp (heq ▸ Finset.mem_union_right A hx)).1)

end ConnectomesAndJaccard

/-! ### Poetic / Walk Hypergraphs with Repeated Vertices -/

/-- A finite *walk hypergraph* (or poetic hypergraph) on ambient vertex type `V` consists of a
finite vertex set `verts` and a multiset `edges` of ordered lists of length at least `2` in
`verts`, permitting repeated vertices within an edge as well as repeated edges. -/
@[ext]
structure WalkHypergraph (V : Type*) where
  /-- The finite vertex set of the walk hypergraph. -/
  verts : Finset V
  /-- The multiset of ordered hyperedges, allowing repeated vertices within a list. -/
  edges : Multiset (List V)
  /-- Every hyperedge has length at least `2`. -/
  two_le_length : ∀ e ∈ edges, 2 ≤ e.length
  /-- Every vertex occurring in a hyperedge belongs to `verts`. -/
  subset_verts : ∀ e ∈ edges, ∀ v ∈ e, v ∈ verts

/-- Canonical embedding of a duplicate-free `TOHypergraph V` as a `WalkHypergraph V`. -/
def TOHypergraph.toWalkHypergraph {V : Type*} (H : TOHypergraph V) : WalkHypergraph V where
  verts := H.verts
  edges := H.edges
  two_le_length := H.two_le_length
  subset_verts := H.subset_verts

/-- Definitional unfolding of `TOHypergraph.toWalkHypergraph`. -/
lemma TOHypergraph.toWalkHypergraph_def {V : Type*} (H : TOHypergraph V) :
    H.toWalkHypergraph = ⟨H.verts, H.edges, H.two_le_length, H.subset_verts⟩ := by rfl

/-- Vertex set of `H.toWalkHypergraph`. -/
@[simp, grind =]
lemma TOHypergraph.toWalkHypergraph_verts {V : Type*} (H : TOHypergraph V) :
    H.toWalkHypergraph.verts = H.verts := by rfl

/-- Edge multiset of `H.toWalkHypergraph`. -/
@[simp, grind =]
lemma TOHypergraph.toWalkHypergraph_edges {V : Type*} (H : TOHypergraph V) :
    H.toWalkHypergraph.edges = H.edges := by rfl

/-- `TOHypergraph.toWalkHypergraph` is injective. -/
theorem TOHypergraph.toWalkHypergraph_injective {V : Type*} :
    Function.Injective (TOHypergraph.toWalkHypergraph (V := V)) := by
  intro H₁ H₂ h; ext1
  · simpa using congrArg WalkHypergraph.verts h
  · simpa using congrArg WalkHypergraph.edges h

namespace WalkHypergraph

section Basic

variable {V : Type*}

/-- Empty walk hypergraph with no vertices and no hyperedges. -/
instance instBot : Bot (WalkHypergraph V) where
  bot := ⟨∅, 0, fun _ h ↦ False.elim (Multiset.notMem_zero _ h),
    fun _ h ↦ False.elim (Multiset.notMem_zero _ h)⟩

/-- Default inhabited instance on `WalkHypergraph V`. -/
instance instInhabited : Inhabited (WalkHypergraph V) := ⟨⊥⟩

/-- Subhypergraph inclusion on `WalkHypergraph V`. -/
instance instLE : LE (WalkHypergraph V) where
  le H₁ H₂ := H₁.verts ⊆ H₂.verts ∧ H₁.edges ≤ H₂.edges

/-- Partial order on `WalkHypergraph V` by vertex and multiset edge inclusion. -/
instance instPartialOrder : PartialOrder (WalkHypergraph V) where
  le_refl _ := ⟨Finset.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext1; exacts [Finset.Subset.antisymm h₁₂.1 h₂₁.1, le_antisymm h₁₂.2 h₂₁.2]

/-- The multiset of `k`-edges (hyperedges of length `k`) of a walk hypergraph `H`. -/
def kEdges (H : WalkHypergraph V) (k : ℕ) : Multiset (List V) :=
  H.edges.filter fun e ↦ e.length = k

/-- Definitional unfolding of `WalkHypergraph.kEdges`. -/
lemma kEdges_def (H : WalkHypergraph V) (k : ℕ) :
    H.kEdges k = H.edges.filter fun e ↦ e.length = k := by rfl

/-- Membership in `H.kEdges k`. -/
@[simp, grind =]
lemma mem_kEdges {H : WalkHypergraph V} {k : ℕ} {e : List V} :
    e ∈ H.kEdges k ↔ e ∈ H.edges ∧ e.length = k := by simp [kEdges_def]

/-- Compatibility of `kEdges` with `TOHypergraph.toWalkHypergraph`. -/
@[simp]
lemma kEdges_toWalkHypergraph (H : TOHypergraph V) (k : ℕ) :
    H.toWalkHypergraph.kEdges k = H.kEdges k := by
  rw [kEdges_def, TOHypergraph.kEdges_def, TOHypergraph.toWalkHypergraph_edges]

/-- The `k`-degree of a vertex `v` in a walk hypergraph `H`, counting `k`-edges containing `v`
with edge multiplicity. -/
def kDegree [DecidableEq V] (H : WalkHypergraph V) (k : ℕ) (v : V) : ℕ :=
  ((H.kEdges k).filter fun e ↦ v ∈ e).card

/-- Definitional unfolding of `WalkHypergraph.kDegree`. -/
lemma kDegree_def [DecidableEq V] (H : WalkHypergraph V) (k : ℕ) (v : V) :
    H.kDegree k v = ((H.kEdges k).filter fun e ↦ v ∈ e).card := by rfl

/-- Compatibility of `kDegree` with `TOHypergraph.toWalkHypergraph`. -/
@[simp]
lemma kDegree_toWalkHypergraph [DecidableEq V] (H : TOHypergraph V) (k : ℕ) (v : V) :
    H.toWalkHypergraph.kDegree k v = H.kDegree k v := by
  rw [kDegree_def, TOHypergraph.kDegree_def, kEdges_toWalkHypergraph]

/-- Positional `k`-degree of `v` at `1`-based position `i` (`1 ≤ i ≤ k`) in a walk hypergraph `H`,
counting `k`-edges whose `i`-th entry equals `v`. -/
def posDegree [DecidableEq V] (H : WalkHypergraph V) (k i : ℕ) (v : V) : ℕ :=
  if 1 ≤ i ∧ i ≤ k then
    ((H.kEdges k).filter fun e ↦
      ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v).card
  else 0

/-- Definitional unfolding of `WalkHypergraph.posDegree`. -/
lemma posDegree_def [DecidableEq V] (H : WalkHypergraph V) (k i : ℕ) (v : V) :
    H.posDegree k i v =
      if 1 ≤ i ∧ i ≤ k then
        ((H.kEdges k).filter fun e ↦
          ∃ hlt : i - 1 < e.length, e.length = k ∧ e[i - 1]'hlt = v).card
      else 0 := by rfl

/-- Compatibility of `posDegree` with `TOHypergraph.toWalkHypergraph`. -/
@[simp]
lemma posDegree_toWalkHypergraph [DecidableEq V] (H : TOHypergraph V) (k i : ℕ) (v : V) :
    H.toWalkHypergraph.posDegree k i v = H.posDegree k i v := by
  rw [posDegree_def, TOHypergraph.posDegree_def, kEdges_toWalkHypergraph]

/-- Cropped vertex-induced subhypergraph of a walk hypergraph `H` on `W`, filtering each hyperedge
to its entries in `W` (preserving repeated entries and edge multiplicity) and keeping resulting
lists of length at least `2`. -/
def croppedSubhypergraph [DecidableEq V] (H : WalkHypergraph V) (W : Finset V) :
    WalkHypergraph V where
  verts := H.verts ∩ W
  edges := (H.edges.map fun e ↦ e.filter (· ∈ W)).filter fun e ↦ 2 ≤ e.length
  two_le_length _ he := (Multiset.mem_filter.mp he).2
  subset_verts e he v hv := by
    rw [Multiset.mem_filter, Multiset.mem_map] at he
    rcases he with ⟨⟨e₀, he₀, rfl⟩, _⟩; rw [List.mem_filter] at hv
    exact Finset.mem_inter.mpr ⟨H.subset_verts e₀ he₀ v hv.1, by simpa using hv.2⟩

/-- Vertex set of `H.croppedSubhypergraph W`. -/
@[simp, grind =]
lemma croppedSubhypergraph_verts [DecidableEq V] (H : WalkHypergraph V) (W : Finset V) :
    (H.croppedSubhypergraph W).verts = H.verts ∩ W := by rfl

/-- Edge multiset of `H.croppedSubhypergraph W`. -/
@[simp, grind =]
lemma croppedSubhypergraph_edges [DecidableEq V] (H : WalkHypergraph V) (W : Finset V) :
    (H.croppedSubhypergraph W).edges =
      (H.edges.map fun e ↦ e.filter (· ∈ W)).filter fun e ↦ 2 ≤ e.length := by rfl

/-- Compatibility of `croppedSubhypergraph` with `TOHypergraph.toWalkHypergraph`. -/
@[simp]
theorem toWalkHypergraph_croppedSubhypergraph [DecidableEq V] (H : TOHypergraph V)
    (W : Finset V) :
    (H.croppedSubhypergraph W).toWalkHypergraph = H.toWalkHypergraph.croppedSubhypergraph W := by
  ext1 <;> simp

/-- Column-shuffled `k`-regular walk hypergraph constructed from an `m × k` table of vertices in
`verts` (`2 ≤ k`) and column permutations `perms : Fin k → Equiv.Perm (Fin m)` without discarding
repeated-vertex or duplicate rows. -/
def shuffleColumnsKeepDegenerates (verts : Finset V) {m k : ℕ} (hk : 2 ≤ k)
    (table : Fin m → Fin k → V) (htable : ∀ r i, table r i ∈ verts)
    (perms : Fin k → Equiv.Perm (Fin m)) : WalkHypergraph V where
  verts := verts
  edges := (Finset.univ : Finset (Fin m)).val.map fun r ↦
    List.ofFn fun i : Fin k ↦ table (perms i r) i
  two_le_length e he := by rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩; simpa using hk
  subset_verts e he v hv := by
    rcases Multiset.mem_map.mp he with ⟨r, _, rfl⟩
    rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
    exact htable (perms i r) i

/-- Vertex set of `shuffleColumnsKeepDegenerates`. -/
@[simp, grind =]
lemma shuffleColumnsKeepDegenerates_verts (verts : Finset V) {m k : ℕ} (hk : 2 ≤ k)
    (table : Fin m → Fin k → V) (htable : ∀ r i, table r i ∈ verts)
    (perms : Fin k → Equiv.Perm (Fin m)) :
    (shuffleColumnsKeepDegenerates verts hk table htable perms).verts = verts := by rfl

/-- Edge multiset of `shuffleColumnsKeepDegenerates`. -/
@[simp, grind =]
lemma shuffleColumnsKeepDegenerates_edges (verts : Finset V) {m k : ℕ} (hk : 2 ≤ k)
    (table : Fin m → Fin k → V) (htable : ∀ r i, table r i ∈ verts)
    (perms : Fin k → Equiv.Perm (Fin m)) :
    (shuffleColumnsKeepDegenerates verts hk table htable perms).edges =
      (Finset.univ : Finset (Fin m)).val.map fun r ↦
        List.ofFn fun i : Fin k ↦ table (perms i r) i := by rfl

/-- `shuffleColumnsKeepDegenerates` retains all `m` `k`-edges unconditionally. -/
@[simp]
theorem card_kEdges_shuffleColumnsKeepDegenerates (verts : Finset V) {m k : ℕ} (hk : 2 ≤ k)
    (table : Fin m → Fin k → V) (htable : ∀ r i, table r i ∈ verts)
    (perms : Fin k → Equiv.Perm (Fin m)) :
    ((shuffleColumnsKeepDegenerates verts hk table htable perms).kEdges k).card = m := by
  have hkE : (shuffleColumnsKeepDegenerates verts hk table htable perms).kEdges k =
      (shuffleColumnsKeepDegenerates verts hk table htable perms).edges := by
    rw [kEdges_def, Multiset.filter_eq_self]; intro e he
    rw [shuffleColumnsKeepDegenerates_edges] at he
    rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩; exact List.length_ofFn
  rw [hkE, shuffleColumnsKeepDegenerates_edges, Multiset.card_map]; simp

private lemma univ_val_map_perm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (Finset.univ : Finset (Fin m)).val.map π = (Finset.univ : Finset (Fin m)).val := by
  rw [Multiset.Nodup.ext (Multiset.Nodup.map π.injective (Finset.nodup _)) (Finset.nodup _)]
  intro r; rw [Multiset.mem_map]
  exact ⟨fun _ ↦ Finset.mem_val.mpr (Finset.mem_univ r),
    fun _ ↦ ⟨π.symm r, Finset.mem_val.mpr (Finset.mem_univ _), π.apply_symm_apply r⟩⟩

/-- Column shuffling without deleting degenerates preserves the multiset of entries in each column
`j : Fin k` (and hence `Multiset.count v` for every vertex `v`) unconditionally. -/
theorem column_multiset_shuffleColumnsKeepDegenerates (verts : Finset V) {m k : ℕ} (hk : 2 ≤ k)
    (table : Fin m → Fin k → V) (htable : ∀ r i, table r i ∈ verts)
    (perms : Fin k → Equiv.Perm (Fin m)) (j : Fin k) :
    ((shuffleColumnsKeepDegenerates verts hk table htable perms).edges.map fun e ↦ e[j.1]?) =
      (Finset.univ : Finset (Fin m)).val.map fun r ↦ some (table r j) := by
  rw [shuffleColumnsKeepDegenerates_edges, Multiset.map_map]
  have hcomp :
      ((fun e : List V ↦ e[j.1]?) ∘ fun r : Fin m ↦
          List.ofFn fun i : Fin k ↦ table (perms i r) i) =
        (fun r : Fin m ↦ some (table r j)) ∘ perms j := by
    ext r; simp [Function.comp_apply, j.isLt]
  rw [hcomp, ← Multiset.map_map, univ_val_map_perm (perms j)]

/-- Column shuffling without deleting degenerates preserves positional occurrence counts
(`Multiset.count` in every column `j : Fin k`) and positional `k`-degrees unconditionally. -/
theorem count_and_posDegree_shuffleColumnsKeepDegenerates [DecidableEq V] (verts : Finset V)
    {m k : ℕ} (hk : 2 ≤ k) (table : Fin m → Fin k → V) (htable : ∀ r i, table r i ∈ verts)
    (perms : Fin k → Equiv.Perm (Fin m)) (j : Fin k) (v : V) :
    Multiset.count (some v)
        ((shuffleColumnsKeepDegenerates verts hk table htable perms).edges.map fun e ↦ e[j.1]?) =
      Multiset.count v ((Finset.univ : Finset (Fin m)).val.map fun r ↦ table r j) ∧
    (shuffleColumnsKeepDegenerates verts hk table htable perms).posDegree k (j.1 + 1) v =
      Multiset.count v ((Finset.univ : Finset (Fin m)).val.map fun r ↦ table r j) := by
  have hcol := column_multiset_shuffleColumnsKeepDegenerates verts hk table htable perms j
  have h1 :
      Multiset.count (some v) ((Finset.univ : Finset (Fin m)).val.map fun r ↦ some (table r j)) =
        Multiset.count v ((Finset.univ : Finset (Fin m)).val.map fun r ↦ table r j) := by
    have hmap_some :
        ((Finset.univ : Finset (Fin m)).val.map fun r ↦ some (table r j)) =
          ((Finset.univ : Finset (Fin m)).val.map fun r ↦ table r j).map Option.some := by
      rw [Multiset.map_map]; rfl
    rw [hmap_some]
    exact Multiset.count_map_eq_count' Option.some _ (Option.some_injective V) v
  refine ⟨hcol ▸ h1, ?_⟩
  have hij : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ k := ⟨by omega, by omega⟩
  rw [posDegree_def, ite_eq_left hij]
  have hkE : (shuffleColumnsKeepDegenerates verts hk table htable perms).kEdges k =
      (shuffleColumnsKeepDegenerates verts hk table htable perms).edges := by
    rw [kEdges_def, Multiset.filter_eq_self]; intro e he
    rw [shuffleColumnsKeepDegenerates_edges] at he
    rcases Multiset.mem_map.mp he with ⟨_, _, rfl⟩; exact List.length_ofFn
  rw [hkE, shuffleColumnsKeepDegenerates_edges, Multiset.filter_map, Multiset.card_map]
  have hpred :
      ((fun e : List V ↦
          ∃ hlt : j.1 + 1 - 1 < e.length, e.length = k ∧ e[j.1 + 1 - 1]'hlt = v) ∘
        fun r : Fin m ↦ List.ofFn fun i : Fin k ↦ table (perms i r) i) =
        fun r : Fin m ↦ v = table (perms j r) j := by
    ext r; simp only [Function.comp_apply, Nat.add_sub_cancel, List.length_ofFn, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ by rw [List.getElem_ofFn] at h; exact h.symm,
      fun h ↦ ⟨j.isLt, by rw [List.getElem_ofFn]; exact h.symm⟩⟩
  have hfilt :
      Multiset.filter
        ((fun e : List V ↦
            ∃ hlt : j.1 + 1 - 1 < e.length, e.length = k ∧ e[j.1 + 1 - 1]'hlt = v) ∘
          fun r : Fin m ↦ List.ofFn fun i : Fin k ↦ table (perms i r) i)
        (Finset.univ : Finset (Fin m)).val =
        Multiset.filter (fun r : Fin m ↦ v = table (perms j r) j)
          (Finset.univ : Finset (Fin m)).val :=
    Multiset.filter_congr fun r _ ↦ iff_of_eq (congrFun hpred r)
  have hmap_eq :
      ((Finset.univ : Finset (Fin m)).val.map fun r ↦ table (perms j r) j) =
        (Finset.univ : Finset (Fin m)).val.map fun r ↦ table r j := by
    calc ((Finset.univ : Finset (Fin m)).val.map fun r ↦ table (perms j r) j)
        = ((Finset.univ : Finset (Fin m)).val.map (perms j)).map fun r ↦ table r j := by
            rw [Multiset.map_map]; rfl
      _ = (Finset.univ : Finset (Fin m)).val.map fun r ↦ table r j := by rw [univ_val_map_perm]
  rw [hfilt, ← multiset_count_map_eq_card_filter, hmap_eq]

end Basic

end WalkHypergraph

section WhitmanBenchmark

/-- Six-word vocabulary for the cropped poetic walk-hypergraph benchmark. -/
inductive WhitmanWord : Type
  /-- The word `the`. -/
  | the
  /-- The word `and`. -/
  | and
  /-- The word `pioneers`. -/
  | pioneers
  /-- The word `o`. -/
  | o
  /-- The word `of`. -/
  | of
  /-- The word `other`. -/
  | other

/-- Decidable equality on `WhitmanWord`. -/
instance instDecidableEqWhitmanWord : DecidableEq WhitmanWord := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-- The six-word vocabulary finset for `whitmanWalkHypergraph`. -/
def whitmanVocab : Finset WhitmanWord := {.the, .and, .pioneers, .o, .of, .other}

/-- The five-word rich-club subset `{the, and, pioneers, o, of}`. -/
def whitmanRichClubWords : Finset WhitmanWord := {.the, .and, .pioneers, .o, .of}

/-- The `3`-regular poetic walk hypergraph consisting of `4` lines `[and, other, the]`, `11` lines
`[of, other, the]`, and `27` repeated-word lines `[pioneers, o, pioneers]`. -/
def whitmanWalkHypergraph : WalkHypergraph WhitmanWord where
  verts := whitmanVocab
  edges :=
    Multiset.replicate 4 ([.and, .other, .the] : List WhitmanWord) +
      Multiset.replicate 11 ([.of, .other, .the] : List WhitmanWord) +
      Multiset.replicate 27 ([.pioneers, .o, .pioneers] : List WhitmanWord)
  two_le_length e he := by
    simp only [Multiset.mem_add, Multiset.mem_replicate] at he
    rcases he with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
  subset_verts _ _ v _ := by cases v <;> decide

/-- Edge multiset of `whitmanWalkHypergraph`. -/
@[simp]
lemma whitmanWalkHypergraph_edges :
    whitmanWalkHypergraph.edges =
      Multiset.replicate 4 ([.and, .other, .the] : List WhitmanWord) +
        Multiset.replicate 11 ([.of, .other, .the] : List WhitmanWord) +
        Multiset.replicate 27 ([.pioneers, .o, .pioneers] : List WhitmanWord) := by rfl

/-- Cropping `whitmanWalkHypergraph` to the `5` rich-club words `{the, and, pioneers, o, of}`
produces `[and, the]` with multiplicity `4`, `[of, the]` with multiplicity `11`, and the
repeated-word `3`-edge `[pioneers, o, pioneers]` with multiplicity `27` (and demonstrates that
`kDegree` strictly differs from the sum of positional degrees on repeated-word edges). -/
theorem whitman_cropped_multiplicities :
    whitmanRichClubWords.card = 5 ∧
      (∀ e ∈ whitmanWalkHypergraph.edges, e.length = 3) ∧
      ¬ ([WhitmanWord.pioneers, .o, .pioneers] : List WhitmanWord).Nodup ∧
      (whitmanWalkHypergraph.croppedSubhypergraph whitmanRichClubWords).edges =
        Multiset.replicate 4 ([.and, .the] : List WhitmanWord) +
          Multiset.replicate 11 ([.of, .the] : List WhitmanWord) +
          Multiset.replicate 27 ([.pioneers, .o, .pioneers] : List WhitmanWord) ∧
      Multiset.count [.and, .the]
        (whitmanWalkHypergraph.croppedSubhypergraph whitmanRichClubWords).edges = 4 ∧
      Multiset.count [.of, .the]
        (whitmanWalkHypergraph.croppedSubhypergraph whitmanRichClubWords).edges = 11 ∧
      Multiset.count [.pioneers, .o, .pioneers]
        (whitmanWalkHypergraph.croppedSubhypergraph whitmanRichClubWords).edges = 27 ∧
      whitmanWalkHypergraph.kDegree 3 .pioneers = 27 ∧
      (∑ i ∈ Finset.Icc 1 3, whitmanWalkHypergraph.posDegree 3 i .pioneers) = 54 := by
  have hcrop :
      (whitmanWalkHypergraph.croppedSubhypergraph whitmanRichClubWords).edges =
        Multiset.replicate 4 ([.and, .the] : List WhitmanWord) +
          Multiset.replicate 11 ([.of, .the] : List WhitmanWord) +
          Multiset.replicate 27 ([.pioneers, .o, .pioneers] : List WhitmanWord) := by
    rw [WalkHypergraph.croppedSubhypergraph_edges, whitmanWalkHypergraph_edges,
      Multiset.map_add, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
      Multiset.map_replicate, Multiset.filter_add, Multiset.filter_add,
      multiset_filter_replicate, multiset_filter_replicate, multiset_filter_replicate]
    have hw : whitmanRichClubWords = {.the, .and, .pioneers, .o, .of} := by rfl
    rw [hw]; decide
  have hreg : ∀ e ∈ whitmanWalkHypergraph.edges, e.length = 3 := by
    intro e he; rw [whitmanWalkHypergraph_edges] at he
    simp only [Multiset.mem_add, Multiset.mem_replicate] at he
    rcases he with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> rfl
  have hkEdges3 : whitmanWalkHypergraph.kEdges 3 = whitmanWalkHypergraph.edges :=
    (WalkHypergraph.kEdges_def _ _).trans (Multiset.filter_eq_self.mpr hreg)
  have hkdeg : whitmanWalkHypergraph.kDegree 3 .pioneers = 27 := by
    rw [WalkHypergraph.kDegree_def, hkEdges3, whitmanWalkHypergraph_edges,
      Multiset.filter_add, Multiset.filter_add, multiset_filter_replicate,
      multiset_filter_replicate, multiset_filter_replicate]; decide
  have hpos1 : whitmanWalkHypergraph.posDegree 3 1 .pioneers = 27 := by
    rw [WalkHypergraph.posDegree_def, ite_eq_left (by decide), hkEdges3,
      whitmanWalkHypergraph_edges, Multiset.filter_add, Multiset.filter_add,
      multiset_filter_replicate, multiset_filter_replicate, multiset_filter_replicate]; decide
  have hpos2 : whitmanWalkHypergraph.posDegree 3 2 .pioneers = 0 := by
    rw [WalkHypergraph.posDegree_def, ite_eq_left (by decide), hkEdges3,
      whitmanWalkHypergraph_edges, Multiset.filter_add, Multiset.filter_add,
      multiset_filter_replicate, multiset_filter_replicate, multiset_filter_replicate]; decide
  have hpos3 : whitmanWalkHypergraph.posDegree 3 3 .pioneers = 27 := by
    rw [WalkHypergraph.posDegree_def, ite_eq_left (by decide), hkEdges3,
      whitmanWalkHypergraph_edges, Multiset.filter_add, Multiset.filter_add,
      multiset_filter_replicate, multiset_filter_replicate, multiset_filter_replicate]; decide
  have hpos_sum : (∑ i ∈ Finset.Icc 1 3, whitmanWalkHypergraph.posDegree 3 i .pioneers) = 54 := by
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]; simp [hpos1, hpos2, hpos3]
  have hw_card : whitmanRichClubWords.card = 5 := by
    have hw : whitmanRichClubWords = {.the, .and, .pioneers, .o, .of} := by rfl
    rw [hw]; decide
  refine ⟨hw_card, hreg, by decide, hcrop, ?_, ?_, ?_, hkdeg, hpos_sum⟩ <;>
    · rw [hcrop, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_replicate, Multiset.count_replicate]; decide

end WhitmanBenchmark

/-! ### Temporal Causal-Chain TO-Hypergraphs -/

/-- A loopless directed interaction in a temporal network carrying a real-valued timestamp. -/
@[ext]
structure TemporalEdge (V : Type*) where
  /-- Source vertex of the interaction. -/
  src : V
  /-- Target vertex of the interaction. -/
  dst : V
  /-- Self-loops are excluded (`src ≠ dst`). -/
  ne : src ≠ dst
  /-- Real-valued timestamp of the interaction. -/
  timestamp : ℝ

/-- Reverses the direction of a temporal edge while preserving its timestamp. -/
def TemporalEdge.reverse {V : Type*} (e : TemporalEdge V) : TemporalEdge V :=
  ⟨e.dst, e.src, e.ne.symm, e.timestamp⟩

/-- Source of `e.reverse`. -/
@[simp, grind =]
lemma TemporalEdge.reverse_src {V : Type*} (e : TemporalEdge V) :
    e.reverse.src = e.dst := by rfl

/-- Target of `e.reverse`. -/
@[simp, grind =]
lemma TemporalEdge.reverse_dst {V : Type*} (e : TemporalEdge V) :
    e.reverse.dst = e.src := by rfl

/-- Timestamp of `e.reverse`. -/
@[simp, grind =]
lemma TemporalEdge.reverse_timestamp {V : Type*} (e : TemporalEdge V) :
    e.reverse.timestamp = e.timestamp := by rfl

/-- `TemporalEdge.reverse` is an involution. -/
@[simp]
lemma TemporalEdge.reverse_reverse {V : Type*} (e : TemporalEdge V) :
    e.reverse.reverse = e := by ext <;> simp

/-- Symmetric pair of opposite `TemporalEdge`s sharing timestamp `w`, representing an undirected
timestamped interaction between distinct vertices `u` and `v`. -/
noncomputable def TemporalEdge.symmPair {V : Type*} {u v : V} (huv : u ≠ v) (w : ℝ) :
    Finset (TemporalEdge V) := by
  classical exact {⟨u, v, huv, w⟩, ⟨v, u, huv.symm, w⟩}

/-- Membership in `TemporalEdge.symmPair huv w`. -/
@[simp]
lemma TemporalEdge.mem_symmPair_iff {V : Type*} {u v : V} (huv : u ≠ v) (w : ℝ)
    (e : TemporalEdge V) :
    e ∈ TemporalEdge.symmPair huv w ↔
      e = ⟨u, v, huv, w⟩ ∨ e = ⟨v, u, huv.symm, w⟩ := by
  classical
  change e ∈ ({⟨u, v, huv, w⟩, ⟨v, u, huv.symm, w⟩} : Finset (TemporalEdge V)) ↔ _
  simp

/-- A finite temporal graph on ambient vertex type `V`, allowing multiedges (including parallel
timestamped interactions with identical endpoints and timestamp) while excluding self-loops. -/
@[ext]
structure TemporalGraph (V : Type*) where
  /-- The finite vertex set of the temporal graph. -/
  verts : Finset V
  /-- The finite multiset of timestamped directed edges. -/
  edges : Multiset (TemporalEdge V)
  /-- Every temporal edge has its source in `verts`. -/
  src_mem : ∀ e ∈ edges, e.src ∈ verts
  /-- Every temporal edge has its target in `verts`. -/
  dst_mem : ∀ e ∈ edges, e.dst ∈ verts

/-- A temporal graph is symmetric (representing an undirected temporal network) if reversing
every timestamped edge preserves the edge multiset, so opposite-direction edges appear with
matching multiplicities at the same timestamp. -/
def TemporalGraph.IsSymmetric {V : Type*} (G : TemporalGraph V) : Prop :=
  G.edges.map TemporalEdge.reverse = G.edges

/-- Definitional unfolding of `TemporalGraph.IsSymmetric`. -/
lemma TemporalGraph.isSymmetric_def {V : Type*} (G : TemporalGraph V) :
    G.IsSymmetric ↔ G.edges.map TemporalEdge.reverse = G.edges := by rfl

/-- In a symmetric temporal graph, the reverse of every edge also belongs to `G.edges`. -/
lemma TemporalGraph.reverse_mem_of_isSymmetric {V : Type*} {G : TemporalGraph V}
    (hG : G.IsSymmetric) {e : TemporalEdge V} (he : e ∈ G.edges) :
    e.reverse ∈ G.edges := by
  rw [← (TemporalGraph.isSymmetric_def G).mp hG]
  exact Multiset.mem_map_of_mem TemporalEdge.reverse he

/-- Symmetric closure of a temporal graph, embedding undirected timestamped interactions as
opposite `TemporalEdge` pairs sharing the same timestamp while preserving edge multiplicities. -/
def TemporalGraph.symmetrize {V : Type*} (G : TemporalGraph V) :
    TemporalGraph V :=
  ⟨G.verts, G.edges + G.edges.map TemporalEdge.reverse,
    fun e he ↦ (Multiset.mem_add.mp he).elim (G.src_mem e) fun hmap ↦ by
      rcases Multiset.mem_map.mp hmap with ⟨e₀, he₀, rfl⟩; exact G.dst_mem e₀ he₀,
    fun e he ↦ (Multiset.mem_add.mp he).elim (G.dst_mem e) fun hmap ↦ by
      rcases Multiset.mem_map.mp hmap with ⟨e₀, he₀, rfl⟩; exact G.src_mem e₀ he₀⟩

/-- Vertex set of `G.symmetrize`. -/
@[simp, grind =]
lemma TemporalGraph.symmetrize_verts {V : Type*} (G : TemporalGraph V) :
    G.symmetrize.verts = G.verts := by rfl

/-- Membership in `G.symmetrize.edges`. -/
@[simp]
lemma TemporalGraph.mem_symmetrize_edges {V : Type*} {G : TemporalGraph V}
    {e : TemporalEdge V} :
    e ∈ G.symmetrize.edges ↔ e ∈ G.edges ∨ e.reverse ∈ G.edges := by
  change e ∈ G.edges + G.edges.map TemporalEdge.reverse ↔ _
  rw [Multiset.mem_add, Multiset.mem_map]
  refine or_congr_right ⟨?_, fun h ↦ ⟨e.reverse, h, e.reverse_reverse⟩⟩
  rintro ⟨e₀, he₀, rfl⟩; simpa using he₀

/-- `G.symmetrize` is always a symmetric temporal graph. -/
theorem TemporalGraph.isSymmetric_symmetrize {V : Type*} (G : TemporalGraph V) :
    G.symmetrize.IsSymmetric := by
  rw [TemporalGraph.isSymmetric_def]
  change (G.edges + G.edges.map TemporalEdge.reverse).map TemporalEdge.reverse =
    G.edges + G.edges.map TemporalEdge.reverse
  rw [Multiset.map_add, Multiset.map_map,
    show TemporalEdge.reverse ∘ TemporalEdge.reverse = id by
      funext e; exact e.reverse_reverse,
    Multiset.map_id, add_comm]

/-- `TemporalGraph` preserves parallel multiedges sharing identical endpoints and timestamp:
for distinct vertices `u ≠ v` and timestamp `w`, there exists a temporal graph on `{u, v}`
whose edge multiset consists of two copies of `⟨u, v, huv, w⟩`. -/
theorem temporalGraph_same_timestamp_multiedge {V : Type*} [DecidableEq V]
    {u v : V} (huv : u ≠ v) (w : ℝ) :
    ∃ G : TemporalGraph V,
      G.verts = {u, v} ∧
      G.edges = Multiset.replicate 2 (⟨u, v, huv, w⟩ : TemporalEdge V) ∧
      G.edges.card = 2 := by
  let e : TemporalEdge V := ⟨u, v, huv, w⟩
  refine ⟨⟨{u, v}, Multiset.replicate 2 e,
    fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; simp [e],
    fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; simp [e]⟩, rfl, rfl, ?_⟩
  simp

section TemporalChains

variable {V : Type*}

/-- Vertex sequence `e₁.src :: es.map TemporalEdge.dst` traced by a list of temporal edges
(`[]` on the empty edge list). -/
def chainVerts : List (TemporalEdge V) → List V
  | [] => []
  | e :: rest => e.src :: (e :: rest).map TemporalEdge.dst

/-- `chainVerts` on the empty list. -/
@[simp, grind =]
lemma chainVerts_nil : chainVerts ([] : List (TemporalEdge V)) = [] := by rfl

/-- `chainVerts` on a non-empty list `e :: rest`. -/
@[simp, grind =]
lemma chainVerts_cons (e : TemporalEdge V) (rest : List (TemporalEdge V)) :
    chainVerts (e :: rest) = e.src :: (e :: rest).map TemporalEdge.dst := by rfl

/-- For a non-empty list `es`, `(chainVerts es).length = es.length + 1`. -/
lemma length_chainVerts_of_ne_nil {es : List (TemporalEdge V)} (hes : es ≠ []) :
    (chainVerts es).length = es.length + 1 := by
  rcases es with _ | ⟨_, _⟩; exacts [False.elim (hes rfl), by simp]

/-- Appending an edge on the right of a non-empty chain appends its target vertex to
`chainVerts`. -/
lemma chainVerts_append_singleton {es : List (TemporalEdge V)} (hes : es ≠ [])
    (eLast : TemporalEdge V) :
    chainVerts (es ++ [eLast]) = chainVerts es ++ [eLast.dst] := by
  rcases es with _ | ⟨_, _⟩; exacts [False.elim (hes rfl), by simp]

/-- Prepending `e₀` onto `e₁ :: rest` with matching endpoint `e₀.dst = e₁.src` prepends `e₀.src`
to `chainVerts (e₁ :: rest)`. -/
lemma chainVerts_cons_cons_of_dst_eq {e₀ e₁ : TemporalEdge V} (h : e₀.dst = e₁.src)
    (rest : List (TemporalEdge V)) :
    chainVerts (e₀ :: e₁ :: rest) = e₀.src :: chainVerts (e₁ :: rest) := by simp [h]

/-- A list of temporal edges `es` is a valid *temporal causal chain* in `G` at maximum time gap `t`
if `es` is non-empty, consists of edges in `G.edges`, has duplicate-free vertex tuple
`chainVerts es`, has consecutive matching endpoints (`e_r.dst = e_{r+1}.src`), and satisfies
`e_{r+1}.timestamp - t ≤ e_r.timestamp ≤ e_{r+1}.timestamp` for all consecutive pairs. -/
def IsTemporalChain (G : TemporalGraph V) (t : ℝ) (es : List (TemporalEdge V)) : Prop :=
  1 ≤ es.length ∧
    (∀ e ∈ es, e ∈ G.edges) ∧
    (chainVerts es).Nodup ∧
    (∀ (r : ℕ) (hr : r + 1 < es.length), (es[r]'(by omega)).dst = (es[r + 1]'hr).src) ∧
    (∀ (r : ℕ) (hr : r + 1 < es.length),
      (es[r + 1]'hr).timestamp - t ≤ (es[r]'(by omega)).timestamp ∧
        (es[r]'(by omega)).timestamp ≤ (es[r + 1]'hr).timestamp)

/-- Definitional unfolding of `IsTemporalChain`. -/
lemma isTemporalChain_def (G : TemporalGraph V) (t : ℝ) (es : List (TemporalEdge V)) :
    IsTemporalChain G t es ↔
      1 ≤ es.length ∧
        (∀ e ∈ es, e ∈ G.edges) ∧
        (chainVerts es).Nodup ∧
        (∀ (r : ℕ) (hr : r + 1 < es.length), (es[r]'(by omega)).dst = (es[r + 1]'hr).src) ∧
        (∀ (r : ℕ) (hr : r + 1 < es.length),
          (es[r + 1]'hr).timestamp - t ≤ (es[r]'(by omega)).timestamp ∧
            (es[r]'(by omega)).timestamp ≤ (es[r + 1]'hr).timestamp) := by rfl

/-- Every single edge of `G` forms a `1`-step temporal chain (`2`-vertex tuple `[e.src, e.dst]`). -/
@[simp]
theorem isTemporalChain_singleton_iff {G : TemporalGraph V} {t : ℝ} {e : TemporalEdge V} :
    IsTemporalChain G t [e] ↔ e ∈ G.edges := by
  rw [isTemporalChain_def]
  refine ⟨fun h ↦ h.2.1 e List.mem_cons_self, fun he ↦ ⟨by simp,
    fun x hx ↦ (List.mem_singleton.mp hx) ▸ he, by simp [e.ne],
    fun r hr ↦ by simp at hr, fun r hr ↦ by simp at hr⟩⟩

/-- Every vertex appearing in `chainVerts es` of a valid temporal chain belongs to `G.verts`. -/
lemma IsTemporalChain.subset_verts {G : TemporalGraph V} {t : ℝ} {es : List (TemporalEdge V)}
    (h : IsTemporalChain G t es) : ∀ v ∈ chainVerts es, v ∈ G.verts := by
  rw [isTemporalChain_def] at h
  rcases es with _ | ⟨e₀, rest⟩
  · have hlen := h.1; simp at hlen
  · intro v hv; rw [chainVerts_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact G.src_mem e₀ (h.2.1 e₀ List.mem_cons_self)
    · rcases List.mem_map.mp hv' with ⟨e, he, rfl⟩; exact G.dst_mem e (h.2.1 e he)

/-- Monotonicity of `IsTemporalChain` with respect to the allowed time gap `t₁ ≤ t₂`. -/
theorem IsTemporalChain.mono {G : TemporalGraph V} {t₁ t₂ : ℝ} {es : List (TemporalEdge V)}
    (ht : t₁ ≤ t₂) (h : IsTemporalChain G t₁ es) : IsTemporalChain G t₂ es := by
  rw [isTemporalChain_def] at h ⊢
  rcases h with ⟨hlen, hedges, hnod, hcons, hgap⟩
  exact ⟨hlen, hedges, hnod, hcons, fun r hr ↦ ⟨by linarith [(hgap r hr).1], (hgap r hr).2⟩⟩

private lemma isTemporalChain_tail {G : TemporalGraph V} {t : ℝ} {e₀ : TemporalEdge V}
    {es : List (TemporalEdge V)} (hes : es ≠ []) (h : IsTemporalChain G t (e₀ :: es)) :
    IsTemporalChain G t es := by
  rw [isTemporalChain_def] at h ⊢
  rcases es with _ | ⟨e₁, rest⟩
  · exact False.elim (hes rfl)
  · rcases h with ⟨_, hedges, hnod, hcons, hgap⟩
    have h01 : e₀.dst = e₁.src := hcons 0 (by simp)
    rw [chainVerts_cons_cons_of_dst_eq h01 rest, List.nodup_cons] at hnod
    exact ⟨by simp, fun e he ↦ hedges e (List.mem_cons_of_mem e₀ he), hnod.2,
      fun r hr ↦ hcons (r + 1) (Nat.succ_lt_succ hr),
      fun r hr ↦ hgap (r + 1) (Nat.succ_lt_succ hr)⟩

private lemma isTemporalChain_dropLast_append {G : TemporalGraph V} {t : ℝ}
    {es : List (TemporalEdge V)} {eLast : TemporalEdge V} (hes : es ≠ [])
    (h : IsTemporalChain G t (es ++ [eLast])) : IsTemporalChain G t es := by
  rw [isTemporalChain_def] at h ⊢
  rcases h with ⟨_, hedges, hnod, hcons, hgap⟩
  rw [chainVerts_append_singleton hes eLast] at hnod
  refine ⟨List.length_pos_of_ne_nil hes,
    fun e he ↦ hedges e (List.mem_append_left [eLast] he),
    hnod.sublist (List.sublist_append_left _ _), fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have h1 := hcons r (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left (by omega), List.getElem_append_left hr] at h1
  · have h1 := hgap r (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hr, List.getElem_append_left (by omega)] at h1

private lemma isTemporalChain_drop_prefix {G : TemporalGraph V} {t : ℝ}
    (pre mid : List (TemporalEdge V)) (hmid : mid ≠ [])
    (h : IsTemporalChain G t (pre ++ mid)) : IsTemporalChain G t mid := by
  induction pre with
  | nil => simpa using h
  | cons e₀ pre ih =>
    exact ih (isTemporalChain_tail (fun hnil ↦ hmid (List.append_eq_nil_iff.mp hnil).2) h)

private lemma isTemporalChain_drop_suffix {G : TemporalGraph V} {t : ℝ}
    (base suf : List (TemporalEdge V)) (hbase : base ≠ [])
    (h : IsTemporalChain G t (base ++ suf)) : IsTemporalChain G t base := by
  induction suf using List.reverseRecOn with
  | nil => rwa [List.append_nil] at h
  | append_singleton s eLast ih =>
    rw [← List.append_assoc] at h
    exact ih (isTemporalChain_dropLast_append
      (fun hnil ↦ hbase (List.append_eq_nil_iff.mp hnil).1) h)

/-- Contiguous subchain closure (infix form): any non-empty contiguous factor `mid` of a valid
temporal chain `pre ++ mid ++ suf` is again a valid temporal chain. -/
theorem IsTemporalChain.subchain_of_infix {G : TemporalGraph V} {t : ℝ}
    {pre mid suf : List (TemporalEdge V)} (h : IsTemporalChain G t (pre ++ mid ++ suf))
    (hmid : mid ≠ []) : IsTemporalChain G t mid :=
  isTemporalChain_drop_prefix pre mid hmid
    (isTemporalChain_drop_suffix (pre ++ mid) suf
      (fun hnil ↦ hmid (List.append_eq_nil_iff.mp hnil).2) h)

/-- Contiguous subchain closure (slice form): any contiguous slice `(es.drop a).take m` of length
at least `1` of a valid temporal chain `es` is again a valid temporal chain. -/
theorem IsTemporalChain.slice {G : TemporalGraph V} {t : ℝ} {es : List (TemporalEdge V)}
    (h : IsTemporalChain G t es) {a m : ℕ} (hlen : 1 ≤ ((es.drop a).take m).length) :
    IsTemporalChain G t ((es.drop a).take m) := by
  have heq : es.take a ++ (es.drop a).take m ++ (es.drop a).drop m = es := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  rw [← heq] at h
  exact h.subchain_of_infix (List.ne_nil_of_length_pos (by omega))

/-- The simple TO-hypergraph associated to a temporal graph `G` at maximum time gap `t`, whose
hyperedges are the duplicate-free vertex tuples `vs` traced by valid causal chains in `G`.
Per the standing convention for simple TO-hypergraphs, distinct timestamped chains (or parallel
multiedges) tracing the same duplicate-free vertex sequence are deduplicated. -/
noncomputable def temporalTOHypergraph (G : TemporalGraph V) (t : ℝ) : TOHypergraph V := by
  classical
  exact ⟨G.verts,
    ((nodupLists G.verts).filter fun vs ↦
      ∃ es : List (TemporalEdge V), IsTemporalChain G t es ∧ chainVerts es = vs).val,
    fun vs hvs ↦ by
      rcases (Finset.mem_filter.mp (Finset.mem_val.mp hvs)).2 with ⟨es, hch, rfl⟩
      exact (isTemporalChain_def G t es |>.mp hch).2.2.1,
    fun vs hvs ↦ by
      rcases (Finset.mem_filter.mp (Finset.mem_val.mp hvs)).2 with ⟨es, hch, rfl⟩
      have h1 := (isTemporalChain_def G t es |>.mp hch).1
      have hlen := length_chainVerts_of_ne_nil (List.ne_nil_of_length_pos h1); omega,
    fun vs hvs v hv ↦ by
      rcases (Finset.mem_filter.mp (Finset.mem_val.mp hvs)).2 with ⟨es, hch, rfl⟩
      exact hch.subset_verts v hv⟩

/-- Vertex set of `temporalTOHypergraph G t`. -/
@[simp, grind =]
lemma temporalTOHypergraph_verts (G : TemporalGraph V) (t : ℝ) :
    (temporalTOHypergraph G t).verts = G.verts := by classical rfl

/-- Membership in `(temporalTOHypergraph G t).edges`. -/
@[simp, grind =]
lemma mem_temporalTOHypergraph_edges {G : TemporalGraph V} {t : ℝ} {vs : List V} :
    vs ∈ (temporalTOHypergraph G t).edges ↔
      ∃ es : List (TemporalEdge V), IsTemporalChain G t es ∧ chainVerts es = vs := by
  classical
  change vs ∈ ((nodupLists G.verts).filter fun vs ↦
    ∃ es : List (TemporalEdge V), IsTemporalChain G t es ∧ chainVerts es = vs).val ↔ _
  rw [Finset.mem_val, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨es, hch, rfl⟩
  exact mem_nodupLists_of_nodup (isTemporalChain_def G t es |>.mp hch).2.2.1 hch.subset_verts

/-- `temporalTOHypergraph G t` is always a simple TO-hypergraph. -/
theorem isSimple_temporalTOHypergraph (G : TemporalGraph V) (t : ℝ) :
    (temporalTOHypergraph G t).IsSimple := by classical exact Finset.nodup _

/-- Monotonicity of `temporalTOHypergraph G t` with respect to the time gap `t₁ ≤ t₂`. -/
theorem temporalTOHypergraph_mono {G : TemporalGraph V} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    temporalTOHypergraph G t₁ ≤ temporalTOHypergraph G t₂ := by
  refine ⟨Finset.Subset.rfl, (Multiset.le_iff_subset
    (isSimple_temporalTOHypergraph G t₁)).mpr fun vs hvs ↦ ?_⟩
  rw [mem_temporalTOHypergraph_edges] at hvs ⊢
  rcases hvs with ⟨es, hch, rfl⟩; exact ⟨es, hch.mono ht, rfl⟩

/-- A temporal causal chain `es` is *maximal* at time gap `t` if it is a valid `IsTemporalChain`
and admits neither a valid left-extension `e₀ :: es` nor a valid right-extension
`es ++ [eLast]`. -/
def IsMaximalTemporalChain (G : TemporalGraph V) (t : ℝ) (es : List (TemporalEdge V)) : Prop :=
  IsTemporalChain G t es ∧
    (∀ e₀ : TemporalEdge V, ¬ IsTemporalChain G t (e₀ :: es)) ∧
    (∀ eLast : TemporalEdge V, ¬ IsTemporalChain G t (es ++ [eLast]))

/-- Definitional unfolding of `IsMaximalTemporalChain`. -/
lemma isMaximalTemporalChain_def (G : TemporalGraph V) (t : ℝ) (es : List (TemporalEdge V)) :
    IsMaximalTemporalChain G t es ↔
      IsTemporalChain G t es ∧
        (∀ e₀ : TemporalEdge V, ¬ IsTemporalChain G t (e₀ :: es)) ∧
        (∀ eLast : TemporalEdge V, ¬ IsTemporalChain G t (es ++ [eLast])) := by rfl

/-- Every valid temporal chain in a finite temporal graph `G` extends on the left and right to a
maximal temporal chain. -/
theorem IsTemporalChain.exists_maximal_extension {G : TemporalGraph V} {t : ℝ}
    {es : List (TemporalEdge V)} (h : IsTemporalChain G t es) :
    ∃ pre suf : List (TemporalEdge V), IsMaximalTemporalChain G t (pre ++ es ++ suf) := by
  classical
  have hbound : ∀ {cs : List (TemporalEdge V)}, IsTemporalChain G t cs →
      cs.length + 1 ≤ G.verts.card := by
    intro cs hcs
    have hcs_def := (isTemporalChain_def G t cs).mp hcs
    have hcard := Finset.card_le_card (s := (chainVerts cs).toFinset) (t := G.verts)
      fun v hv ↦ hcs.subset_verts v (List.mem_toFinset.mp hv)
    rwa [List.toFinset_card_of_nodup hcs_def.2.2.1,
      length_chainVerts_of_ne_nil (List.ne_nil_of_length_pos hcs_def.1)] at hcard
  have hex : ∀ (rem : ℕ) (cs : List (TemporalEdge V)),
      IsTemporalChain G t cs → G.verts.card - (cs.length + 1) ≤ rem →
      ∃ pre suf : List (TemporalEdge V), IsMaximalTemporalChain G t (pre ++ cs ++ suf) := by
    intro rem; induction rem with
    | zero =>
      intro cs hcs hrem
      refine ⟨[], [], ?_⟩; rw [List.nil_append, List.append_nil, isMaximalTemporalChain_def]
      refine ⟨hcs, fun e₀ he₀ ↦ ?_, fun eLast heLast ↦ ?_⟩
      · have hb := hbound he₀; simp at hb; omega
      · have hb := hbound heLast; simp at hb; omega
    | succ rem ih =>
      intro cs hcs hrem
      by_cases hleft : ∃ e₀, IsTemporalChain G t (e₀ :: cs)
      · obtain ⟨e₀, he₀⟩ := hleft; have hb := hbound he₀
        obtain ⟨pre, suf, hmax⟩ := ih (e₀ :: cs) he₀ (by simp at hb ⊢; omega)
        exact ⟨pre ++ [e₀], suf, by simpa [List.append_assoc] using hmax⟩
      · by_cases hright : ∃ eLast, IsTemporalChain G t (cs ++ [eLast])
        · obtain ⟨eLast, heLast⟩ := hright; have hb := hbound heLast
          obtain ⟨pre, suf, hmax⟩ := ih (cs ++ [eLast]) heLast (by simp at hb ⊢; omega)
          exact ⟨pre, eLast :: suf, by simpa [List.append_assoc] using hmax⟩
        · push Not at hleft hright; refine ⟨[], [], ?_⟩
          rw [List.nil_append, List.append_nil, isMaximalTemporalChain_def]
          exact ⟨hcs, hleft, hright⟩
  exact hex (G.verts.card - (es.length + 1)) es h le_rfl

/-- The simple TO-hypergraph of maximal temporal causal chains in `G` at maximum time gap `t`.
Per the standing convention for simple TO-hypergraphs, distinct maximal timestamped chains
tracing the same duplicate-free vertex sequence are deduplicated. -/
noncomputable def maximalTemporalTOHypergraph (G : TemporalGraph V) (t : ℝ) :
    TOHypergraph V := by
  classical
  exact ⟨G.verts,
    ((nodupLists G.verts).filter fun vs ↦
      ∃ es : List (TemporalEdge V), IsMaximalTemporalChain G t es ∧ chainVerts es = vs).val,
    fun vs hvs ↦ by
      rcases (Finset.mem_filter.mp (Finset.mem_val.mp hvs)).2 with ⟨es, hch, rfl⟩
      exact (isTemporalChain_def G t es |>.mp
        (isMaximalTemporalChain_def G t es |>.mp hch).1).2.2.1,
    fun vs hvs ↦ by
      rcases (Finset.mem_filter.mp (Finset.mem_val.mp hvs)).2 with ⟨es, hch, rfl⟩
      have h1 := (isTemporalChain_def G t es |>.mp
        (isMaximalTemporalChain_def G t es |>.mp hch).1).1
      have hlen := length_chainVerts_of_ne_nil (List.ne_nil_of_length_pos h1); omega,
    fun vs hvs v hv ↦ by
      rcases (Finset.mem_filter.mp (Finset.mem_val.mp hvs)).2 with ⟨es, hch, rfl⟩
      exact (isMaximalTemporalChain_def G t es |>.mp hch).1.subset_verts v hv⟩

/-- Vertex set of `maximalTemporalTOHypergraph G t`. -/
@[simp, grind =]
lemma maximalTemporalTOHypergraph_verts (G : TemporalGraph V) (t : ℝ) :
    (maximalTemporalTOHypergraph G t).verts = G.verts := by classical rfl

/-- Membership in `(maximalTemporalTOHypergraph G t).edges`. -/
@[simp, grind =]
lemma mem_maximalTemporalTOHypergraph_edges {G : TemporalGraph V} {t : ℝ} {vs : List V} :
    vs ∈ (maximalTemporalTOHypergraph G t).edges ↔
      ∃ es : List (TemporalEdge V), IsMaximalTemporalChain G t es ∧ chainVerts es = vs := by
  classical
  change vs ∈ ((nodupLists G.verts).filter fun vs ↦
    ∃ es : List (TemporalEdge V), IsMaximalTemporalChain G t es ∧ chainVerts es = vs).val ↔ _
  rw [Finset.mem_val, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨es, hch, rfl⟩
  have htc := (isMaximalTemporalChain_def G t es).mp hch |>.1
  exact mem_nodupLists_of_nodup ((isTemporalChain_def G t es).mp htc).2.2.1 htc.subset_verts

/-- `maximalTemporalTOHypergraph G t` is always a simple TO-hypergraph. -/
theorem isSimple_maximalTemporalTOHypergraph (G : TemporalGraph V) (t : ℝ) :
    (maximalTemporalTOHypergraph G t).IsSimple := by classical exact Finset.nodup _

/-- `maximalTemporalTOHypergraph G t` is always a subhypergraph of `temporalTOHypergraph G t`. -/
theorem maximalTemporalTOHypergraph_le_temporalTOHypergraph (G : TemporalGraph V) (t : ℝ) :
    maximalTemporalTOHypergraph G t ≤ temporalTOHypergraph G t := by
  refine ⟨Finset.Subset.rfl, (Multiset.le_iff_subset
    (isSimple_maximalTemporalTOHypergraph G t)).mpr fun vs hvs ↦ ?_⟩
  rw [mem_maximalTemporalTOHypergraph_edges] at hvs
  rcases hvs with ⟨es, hmax, rfl⟩
  exact mem_temporalTOHypergraph_edges.mpr
    ⟨es, ((isMaximalTemporalChain_def G t es).mp hmax).1, rfl⟩

end TemporalChains

section TemporalNonMonotonicity

/-- Concrete `3`-vertex temporal graph with edge `0 → 1` at timestamp `0` and edge `1 → 2` at
timestamp `2`. -/
def temporalMergeWitnessGraph : TemporalGraph (Fin 3) :=
  ⟨Finset.univ, ({⟨0, 1, by decide, 0⟩, ⟨1, 2, by decide, 2⟩} : Multiset (TemporalEdge (Fin 3))),
    fun _ _ ↦ Finset.mem_univ _, fun _ _ ↦ Finset.mem_univ _⟩

/-- Non-monotonicity of `maximalTemporalTOHypergraph` in the time gap `t`: on
`temporalMergeWitnessGraph`, at `t = 1` both `[0, 1]` and `[1, 2]` are maximal `2`-edges, whereas
at `t = 2` they merge into the maximal `3`-edge `[0, 1, 2]`, so
`¬ (maximalTemporalTOHypergraph G 1 ≤ maximalTemporalTOHypergraph G 2)`. -/
theorem not_mono_maximalTemporalTOHypergraph :
    ([0, 1] : List (Fin 3)) ∈ (maximalTemporalTOHypergraph temporalMergeWitnessGraph 1).edges ∧
      ([1, 2] : List (Fin 3)) ∈ (maximalTemporalTOHypergraph temporalMergeWitnessGraph 1).edges ∧
      ([0, 1, 2] : List (Fin 3)) ∈
        (maximalTemporalTOHypergraph temporalMergeWitnessGraph 2).edges ∧
      ([0, 1] : List (Fin 3)) ∉
        (maximalTemporalTOHypergraph temporalMergeWitnessGraph 2).edges ∧
      ¬ (maximalTemporalTOHypergraph temporalMergeWitnessGraph 1 ≤
          maximalTemporalTOHypergraph temporalMergeWitnessGraph 2) := by
  let e₀₁ : TemporalEdge (Fin 3) := ⟨0, 1, by decide, 0⟩
  let e₁₂ : TemporalEdge (Fin 3) := ⟨1, 2, by decide, 2⟩
  let G := temporalMergeWitnessGraph
  have hmem_edges : ∀ e : TemporalEdge (Fin 3), e ∈ G.edges ↔ e = e₀₁ ∨ e = e₁₂ := fun e ↦ by
    change e ∈ ({e₀₁, e₁₂} : Multiset (TemporalEdge (Fin 3))) ↔ _; simp
  have he01_G : e₀₁ ∈ G.edges := (hmem_edges e₀₁).mpr (Or.inl rfl)
  have he12_G : e₁₂ ∈ G.edges := (hmem_edges e₁₂).mpr (Or.inr rfl)
  have hno_dst0 : ∀ e ∈ G.edges, e.dst ≠ 0 := fun e he ↦ by
    rcases (hmem_edges e).mp he with rfl | rfl <;> decide
  have hno_src2 : ∀ e ∈ G.edges, e.src ≠ 2 := fun e he ↦ by
    rcases (hmem_edges e).mp he with rfl | rfl <;> decide
  have h01_t1 : ([0, 1] : List (Fin 3)) ∈ (maximalTemporalTOHypergraph G 1).edges := by
    rw [mem_maximalTemporalTOHypergraph_edges]; refine ⟨[e₀₁], ?_, rfl⟩
    rw [isMaximalTemporalChain_def]
    refine ⟨isTemporalChain_singleton_iff.mpr he01_G, fun e₀ hch ↦ ?_, fun eLast hch ↦ ?_⟩
    · rw [isTemporalChain_def] at hch
      exact hno_dst0 e₀ (hch.2.1 e₀ List.mem_cons_self) (hch.2.2.2.1 0 (by simp))
    · rw [isTemporalChain_def] at hch
      have heLast := hch.2.1 eLast (by simp)
      have hsrc : (1 : Fin 3) = eLast.src := hch.2.2.2.1 0 (by simp)
      rcases (hmem_edges eLast).mp heLast with rfl | rfl
      · simp [e₀₁] at hsrc
      · have hgap := (hch.2.2.2.2 0 (by simp)).1; simp [e₀₁, e₁₂] at hgap
  have h12_t1 : ([1, 2] : List (Fin 3)) ∈ (maximalTemporalTOHypergraph G 1).edges := by
    rw [mem_maximalTemporalTOHypergraph_edges]; refine ⟨[e₁₂], ?_, rfl⟩
    rw [isMaximalTemporalChain_def]
    refine ⟨isTemporalChain_singleton_iff.mpr he12_G, fun e₀ hch ↦ ?_, fun eLast hch ↦ ?_⟩
    · rw [isTemporalChain_def] at hch
      have he₀ := hch.2.1 e₀ List.mem_cons_self
      have hdst : e₀.dst = 1 := hch.2.2.2.1 0 (by simp)
      rcases (hmem_edges e₀).mp he₀ with rfl | rfl
      · have hgap := (hch.2.2.2.2 0 (by simp)).1; simp [e₀₁, e₁₂] at hgap
      · simp [e₁₂] at hdst
    · rw [isTemporalChain_def] at hch
      exact hno_src2 eLast (hch.2.1 eLast (by simp)) (hch.2.2.2.1 0 (by simp)).symm
  have hchain_012 : IsTemporalChain G 2 [e₀₁, e₁₂] := by
    rw [isTemporalChain_def]
    refine ⟨by simp, fun e he ↦ ?_, by rw [chainVerts_cons]; decide,
      fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rcases List.mem_cons.mp he with rfl | he'
      · exact he01_G
      · rcases List.mem_singleton.mp he' with rfl; exact he12_G
    · have hr0 : r = 0 := by simp at hr; omega
      subst hr0; rfl
    · have hr0 : r = 0 := by simp at hr; omega
      subst hr0; simp [e₀₁, e₁₂]
  have h012_t2 : ([0, 1, 2] : List (Fin 3)) ∈ (maximalTemporalTOHypergraph G 2).edges := by
    rw [mem_maximalTemporalTOHypergraph_edges]; refine ⟨[e₀₁, e₁₂], ?_, by simp [e₀₁, e₁₂]⟩
    rw [isMaximalTemporalChain_def]
    refine ⟨hchain_012, fun e₀ hch ↦ ?_, fun eLast hch ↦ ?_⟩
    · rw [isTemporalChain_def] at hch
      exact hno_dst0 e₀ (hch.2.1 e₀ List.mem_cons_self) (hch.2.2.2.1 0 (by simp))
    · rw [isTemporalChain_def] at hch
      exact hno_src2 eLast (hch.2.1 eLast (by simp)) (hch.2.2.2.1 1 (by simp)).symm
  have hnot_01_t2 : ([0, 1] : List (Fin 3)) ∉ (maximalTemporalTOHypergraph G 2).edges := by
    rw [mem_maximalTemporalTOHypergraph_edges]; rintro ⟨es, hmax, hvs⟩
    rw [isMaximalTemporalChain_def] at hmax
    have htc := (isTemporalChain_def G 2 es).mp hmax.1
    have hlen_vs : (chainVerts es).length = 2 := by rw [hvs]; rfl
    have hlen_es : es.length = 1 := by
      have h1 := length_chainVerts_of_ne_nil (List.ne_nil_of_length_pos htc.1); omega
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp hlen_es
    rcases (hmem_edges e).mp (htc.2.1 e List.mem_cons_self) with rfl | rfl
    · exact hmax.2.2 e₁₂ hchain_012
    · simp [e₁₂] at hvs
  exact ⟨h01_t1, h12_t1, h012_t2, hnot_01_t2, fun hle ↦
    hnot_01_t2 (Multiset.mem_of_le hle.2 h01_t1)⟩

end TemporalNonMonotonicity

end Papers.arxiv_2609_01624
