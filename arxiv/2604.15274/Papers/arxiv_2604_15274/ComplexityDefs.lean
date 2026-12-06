module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2604_15274.Defs

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity-Theoretic Definitions for Coloring Mixed Graphs (`arXiv:2604.15274`)

This module defines the encoded decision problems, structural parameters, `para-NP` /
`para-NP`-hardness notions, polynomial-time acyclicity recognition, and the `colors → χ`
parameter-conversion theorems from Section 3 (`paper.tex:730–745`) of Antonio Lauerbach,
Konstanty Junosza-Szaniawski, Marie Diana Sieper, and Alexander Wolff, *"The Parameterized
Complexity of Coloring Mixed Graphs"* (`arXiv:2604.15274`), under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».MixedGraphInstance`, `encMixedGraphInstance`,
  `MixedGraphInstance.toMixedGraph`, `MixedGraphInstance.toDigraphGraph`,
  `MixedGraphInstance.isAcyclicBool`: encoded finite mixed graphs, their mathematical
  `MixedGraph` interpretation, digraph encoding `D(G)`, and polynomial-time acyclicity test.
* `Papers.«arxiv-2604.15274».MixedColoringInstance`, `encMixedColoringInstance`,
  `MixedColoring`: the encoded mixed-graph coloring decision problem (`paper.tex:376, 460`).
* `Papers.«arxiv-2604.15274».ListColoringInstance`, `encListColoringInstance`,
  `ListColoring`: the encoded list-coloring decision problem (`paper.tex:776–778`).
* `Papers.«arxiv-2604.15274».ParaNP`, `ParaNPHard`: parameterized nondeterministic polynomial time
  and constant-slice `para-NP`-hardness.
* `mcwInstParam`, `dcwInstParam`, `twInstParam`, `pwInstParam`, `fvsInstParam`, `vcInstParam`,
  `ndInstParam`, `ndTcInstParam`, `mndInstParam`, `maxrankInstParam`, `chiInstParam`,
  `colorsInstParam`: structural parameters evaluated on encoded `MixedColoringInstance`s.

## Main results

* `Papers.«arxiv-2604.15274».MixedGraphInstance.isAcyclicBool_eq_true_iff` and
  `computableInPolyTime_isAcyclicBool`: polynomial-time acyclicity recognition.
* `Papers.«arxiv-2604.15274».MixedGraph.colorable_of_isAcyclic_card_le`: every acyclic finite
  mixed graph on `n` vertices is `n`-colorable.
* `Papers.«arxiv-2604.15274».mixedColoring_fpt_of_fpt_colors` and
  `mixedColoring_xp_of_xp_colors`: `FPT(α + k) → FPT(α + χ)` and `XP(α + k) → XP(α + χ)`
  (`paper.tex:735–741`).
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib PaperLib.Digraph Turing.MultiTapeTM

/-! ### 1. Encoded Mixed Graphs and Acyclicity -/

/-- An encoded finite mixed graph on natural-number vertex identifiers, given by lists of declared
vertices, undirected edges, and directed arcs. -/
@[ext]
structure MixedGraphInstance where
  /-- Declared vertices of the mixed graph (possibly with duplicates). -/
  vertices : List ℕ
  /-- Undirected edges listed as pairs of vertex identifiers. -/
  edges : List (ℕ × ℕ)
  /-- Directed arcs listed as ordered pairs of vertex identifiers. -/
  arcs : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `MixedGraphInstance`. -/
enc_structure encMixedGraphInstance : MixedGraphInstance where
  vertices : (encList encNat),
  edges : (encList (encPair encNat encNat)),
  arcs : (encList (encPair encNat encNat))

attribute [scoped fun_prop] encMixedGraphInstance_vertices_polyTime
  encMixedGraphInstance_edges_polyTime encMixedGraphInstance_arcs_polyTime
  encMixedGraphInstance_mk_polyTime

namespace MixedGraphInstance

/-- Mathematical `MixedGraph` induced on the subtype of declared vertices `{v // v ∈ G.vertices}`.
Self-loops and edges parallel to a listed arc are ignored so the structure is unconditionally a
valid simple mixed graph; on simple inputs without parallel edge/arc pairs it preserves `E` and
`A` verbatim. -/
def toMixedGraph (G : MixedGraphInstance) : MixedGraph {v // v ∈ G.vertices} where
  edgeGraph := SimpleGraph.fromRel fun u v ↦
    (u.1, v.1) ∈ G.edges ∧ (u.1, v.1) ∉ G.arcs ∧ (v.1, u.1) ∉ G.arcs
  arcGraph := { Adj := fun u v ↦ u ≠ v ∧ (u.1, v.1) ∈ G.arcs }
  arc_loopless := isLoopless_iff.mpr fun _ ⟨hne, _⟩ ↦ hne rfl
  disjoint_edge_arc := fun {u v} he ⟨_, ha⟩ ↦ by
    obtain ⟨_, ⟨_, hna, _⟩ | ⟨_, _, hna⟩⟩ := (SimpleGraph.fromRel_adj _ u v).mp he <;>
      exact hna ha

theorem toMixedGraph_edge_iff (G : MixedGraphInstance) (u v : {w // w ∈ G.vertices}) :
    G.toMixedGraph.Edge u v ↔
      u ≠ v ∧ ((u.1, v.1) ∈ G.edges ∨ (v.1, u.1) ∈ G.edges) ∧
        (u.1, v.1) ∉ G.arcs ∧ (v.1, u.1) ∉ G.arcs := by
  change (SimpleGraph.fromRel _).Adj u v ↔ _
  rw [SimpleGraph.fromRel_adj]
  tauto

theorem toMixedGraph_arc_iff (G : MixedGraphInstance) (u v : {w // w ∈ G.vertices}) :
    G.toMixedGraph.Arc u v ↔ u ≠ v ∧ (u.1, v.1) ∈ G.arcs := Iff.rfl

/-- Encoded directed graph corresponding to `D(G)` (`paper.tex:518`): each undirected edge without a
parallel arc is replaced by both opposite directed pairs, together with all listed arcs. -/
def toDigraphGraph (G : MixedGraphInstance) : Graph :=
  let cleanEdges := G.edges.filter fun e ↦
    decide (e.1 ≠ e.2) && decide (e ∉ G.arcs) && decide ((e.2, e.1) ∉ G.arcs)
  ⟨G.vertices, G.arcs ++ cleanEdges ++ cleanEdges.map fun e ↦ (e.2, e.1)⟩

theorem toDigraphGraph_vertices (G : MixedGraphInstance) :
    G.toDigraphGraph.vertices = G.vertices := by rfl

theorem toDigraphGraph_adj_iff (G : MixedGraphInstance) (u v : {w // w ∈ G.vertices}) :
    (u ≠ v ∧ (u.1, v.1) ∈ G.toDigraphGraph.edges) ↔ G.toMixedGraph.toDigraph.Adj u v := by
  simp only [toDigraphGraph, List.mem_append, List.mem_filter, List.mem_map, Bool.and_eq_true,
    decide_eq_true_eq, Prod.exists, Prod.mk.injEq, MixedGraph.toDigraph_adj,
    toMixedGraph_edge_iff, toMixedGraph_arc_iff]
  constructor
  · rintro ⟨hne, (ha | ⟨he, ⟨_, hna1⟩, hna2⟩) | ⟨a, b, ⟨he, ⟨_, hna1⟩, hna2⟩, rfl, rfl⟩⟩
    · exact Or.inr ⟨hne, ha⟩
    · exact Or.inl ⟨hne, Or.inl he, hna1, hna2⟩
    · exact Or.inl ⟨hne, Or.inr he, hna2, hna1⟩
  · rintro (⟨hne, he | he, hna1, hna2⟩ | ⟨hne, ha⟩)
    · exact ⟨hne, Or.inl (Or.inr ⟨he, ⟨Subtype.coe_ne_coe.mpr hne, hna1⟩, hna2⟩)⟩
    · exact ⟨hne, Or.inr ⟨v.1, u.1, ⟨he, ⟨(Subtype.coe_ne_coe.mpr hne).symm, hna2⟩, hna1⟩,
        rfl, rfl⟩⟩
    · exact ⟨hne, Or.inl (Or.inl ha)⟩

/-- Polynomial-time computability of `toDigraphGraph`. -/
@[fun_prop]
theorem computableInPolyTime_toDigraphGraph :
    ComputableInPolyTime toDigraphGraph encMixedGraphInstance encGraph := by
  unfold toDigraphGraph
  fun_prop

/-- Number of declared vertex entries is bounded by the encoding length. -/
theorem length_vertices_le_enc (G : MixedGraphInstance) :
    G.vertices.length ≤ (encMixedGraphInstance G).length := by
  calc G.vertices.length ≤ (encList encNat G.vertices).length :=
        length_le_length_encList encNat G.vertices
    _ ≤ (encMixedGraphInstance G).length := by enc_len [encMixedGraphInstance_apply]

/-- Tests whether vertex `v` has an incoming arc from some distinct vertex in `rem`. -/
def hasIncomingIn (arcs : List (ℕ × ℕ)) (rem : List ℕ) (v : ℕ) : Bool :=
  rem.any fun u ↦ decide (u ≠ v) && decide ((u, v) ∈ arcs)

/-- Removes all current sources (vertices with no incoming arc from `rem`). -/
def peelStep (arcs : List (ℕ × ℕ)) (rem : List ℕ) : List ℕ :=
  rem.filter (hasIncomingIn arcs rem)

/-- Polynomial-time acyclicity test via iterative source peeling. -/
def isAcyclicBool (G : MixedGraphInstance) : Bool :=
  ((peelStep G.arcs)^[G.vertices.length] G.vertices).isEmpty

private theorem peelStep_subset (arcs : List (ℕ × ℕ)) (rem : List ℕ) :
    ∀ v ∈ peelStep arcs rem, v ∈ rem :=
  fun _ hv ↦ (List.mem_filter.mp hv).1

private theorem peelStep_iter_subset (arcs : List (ℕ × ℕ)) (V : List ℕ) :
    ∀ t v, v ∈ (peelStep arcs)^[t] V → v ∈ V
  | 0, _, hv => hv
  | t + 1, v, hv => by
      rw [Function.iterate_succ_apply'] at hv
      exact peelStep_iter_subset arcs V t v (peelStep_subset _ _ v hv)

private theorem mem_peelStep_iff (arcs : List (ℕ × ℕ)) (rem : List ℕ) (v : ℕ) :
    v ∈ peelStep arcs rem ↔ v ∈ rem ∧ ∃ u ∈ rem, u ≠ v ∧ (u, v) ∈ arcs := by
  simp [peelStep, hasIncomingIn, List.mem_filter, List.any_eq_true]

/-- Correctness of `isAcyclicBool`: returns `true` iff `G.toMixedGraph` is directed-acyclic. -/
theorem isAcyclicBool_eq_true_iff (G : MixedGraphInstance) :
    G.isAcyclicBool = true ↔ G.toMixedGraph.IsAcyclic := by
  rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
  constructor
  · intro htrue v hv
    -- Every vertex reachable along a cycle stays in `(peelStep G.arcs)^[t] G.vertices`.
    have hcycle : ∀ t, ∀ u : {w // w ∈ G.vertices},
        Relation.TransGen G.toMixedGraph.Arc u u →
        u.1 ∈ (peelStep G.arcs)^[t] G.vertices := by
      intro t
      induction t with
      | zero => intro u _; exact u.2
      | succ t ih =>
          intro u hu
          rw [Function.iterate_succ_apply', mem_peelStep_iff]
          refine ⟨ih u hu, ?_⟩
          cases hu with
          | single ha => exact (ha.1 rfl).elim
          | @tail w _ huw hwu =>
              have hw_cyc : Relation.TransGen G.toMixedGraph.Arc w w :=
                Relation.TransGen.head hwu huw
              exact ⟨w.1, ih w hw_cyc, Subtype.coe_ne_coe.mpr hwu.1, hwu.2⟩
    have hv_in := hcycle G.vertices.length v hv
    have hempty : (peelStep G.arcs)^[G.vertices.length] G.vertices = [] :=
      List.isEmpty_iff.mp htrue
    rw [hempty] at hv_in
    cases hv_in
  · intro hacyc
    -- If `rem ⊆ G.vertices` is nonempty, it contains a vertex with no incoming arc from `rem`.
    have hex_source : ∀ rem : List ℕ, (∀ w ∈ rem, w ∈ G.vertices) → rem ≠ [] →
        ∃ s ∈ rem, ∀ u ∈ rem, u ≠ s → (u, s) ∉ G.arcs := by
      intro rem hsub hne
      by_contra hno
      push Not at hno
      -- Build an infinite chain of predecessors in `rem` and derive a cycle by pigeonhole.
      obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil rem hne
      have hpred : ∀ x : {w // w ∈ rem}, ∃ y : {w // w ∈ rem},
          y.1 ≠ x.1 ∧ (y.1, x.1) ∈ G.arcs := by
        intro x
        obtain ⟨u, hu, hne_u, harc⟩ := hno x.1 x.2
        exact ⟨⟨u, hu⟩, hne_u, harc⟩
      choose f hf using hpred
      let seq : ℕ → {w // w ∈ rem} := fun n ↦ f^[n] ⟨v0, hv0⟩
      have hfin : Finite {w // w ∈ rem} := Finite.of_fintype _
      obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm heq.symm (by omega)
      -- From `seq j = seq i` with `i < j`, trace the path `seq j → ... → seq i`.
      have hpath : ∀ d : ℕ, 0 < d → ∀ m : ℕ,
          Relation.TransGen G.toMixedGraph.Arc
            ⟨(seq (m + d)).1, hsub _ (seq (m + d)).2⟩ ⟨(seq m).1, hsub _ (seq m).2⟩ := by
        intro d hd
        induction d with
        | zero => omega
        | succ d ih =>
            intro m
            have hstep : G.toMixedGraph.Arc
                ⟨(seq (m + d + 1)).1, hsub _ (seq (m + d + 1)).2⟩
                ⟨(seq (m + d)).1, hsub _ (seq (m + d)).2⟩ := by
              have hstep' := hf (seq (m + d))
              have hseq_succ : seq (m + d + 1) = f (seq (m + d)) :=
                Function.iterate_succ_apply' f (m + d) ⟨v0, hv0⟩
              refine ⟨fun h ↦ hstep'.1 ?_, by rw [hseq_succ]; exact hstep'.2⟩
              have hv := congrArg Subtype.val h
              dsimp only at hv
              rwa [hseq_succ] at hv
            rcases Nat.eq_zero_or_pos d with rfl | hdpos
            · exact .single hstep
            · exact Relation.TransGen.head hstep (ih hdpos m)
      have hcyc := hpath (j - i) (by omega) i
      have hji : i + (j - i) = j := by omega
      have hsub_eq : (⟨(seq (i + (j - i))).1, hsub _ (seq (i + (j - i))).2⟩ :
          {w // w ∈ G.vertices}) = ⟨(seq i).1, hsub _ (seq i).2⟩ := by
        ext; rw [hji, heq]
      rw [hsub_eq] at hcyc
      exact hacyc _ hcyc
    -- Therefore `((peelStep G.arcs)^[t] G.vertices).toFinset.card` drops while nonempty.
    have hcard_drop : ∀ t,
        ((peelStep G.arcs)^[t] G.vertices).toFinset.card ≤ G.vertices.toFinset.card - t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          rw [Function.iterate_succ_apply']
          set rem := (peelStep G.arcs)^[t] G.vertices
          by_cases hrem : rem = []
          · rw [hrem]; simp [peelStep]
          · obtain ⟨s, hs_mem, hs_src⟩ :=
              hex_source rem (peelStep_iter_subset G.arcs G.vertices t) hrem
            have hsub_fs : (peelStep G.arcs rem).toFinset ⊂ rem.toFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun v hv ↦ List.mem_toFinset.mpr
                (peelStep_subset _ _ v (List.mem_toFinset.mp hv)), fun heq ↦ ?_⟩
              have hs_in : s ∈ peelStep G.arcs rem := by
                rw [← List.mem_toFinset, heq, List.mem_toFinset]; exact hs_mem
              obtain ⟨_, u, hu, hne_u, ha⟩ := (mem_peelStep_iff _ _ _).mp hs_in
              exact hs_src u hu hne_u ha
            have hlt_card := Finset.card_lt_card hsub_fs
            omega
    have hle0 : ((peelStep G.arcs)^[G.vertices.length] G.vertices).toFinset.card = 0 := by
      have h1 := hcard_drop G.vertices.length
      have h2 := G.vertices.toFinset_card_le
      omega
    unfold isAcyclicBool
    rw [List.isEmpty_iff]
    by_contra hne
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    have hpos : 0 < ((peelStep G.arcs)^[G.vertices.length] G.vertices).toFinset.card :=
      Finset.card_pos.mpr ⟨v, List.mem_toFinset.mpr hv⟩
    omega

private theorem length_encList_filter_le {α : Type} (enc : α ↪ List Bool) (p : α → Bool) :
    ∀ l : List α, (encList enc (l.filter p)).length ≤ (encList enc l).length
  | [] => le_rfl
  | a :: rest => by
      have ih := length_encList_filter_le enc p rest
      by_cases hp : p a = true
      · simp only [List.filter_cons, hp, ↓reduceIte, encList_cons, List.length_append]
        omega
      · have hpf : p a = false := Bool.eq_false_iff.mpr hp
        simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, encList_cons,
          List.length_append]
        omega

/-- `isAcyclicBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isAcyclicBool :
    ComputableInPolyTime isAcyclicBool encMixedGraphInstance encBool := by
  have hhasIn : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ hasIncomingIn p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat) encBool := by
    unfold hasIncomingIn
    fun_prop
  have hpeel : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List ℕ ↦ peelStep p.1 p.2)
      (encPair (encList (encPair encNat encNat)) (encList encNat)) (encList encNat) := by
    unfold peelStep
    exact ComputableInPolyTime.filterWithInput (ComputableInPolyTime.snd _ _) hhasIn
  have hiter : ComputableInPolyTime
      (fun G : MixedGraphInstance ↦ (peelStep G.arcs)^[G.vertices.length] G.vertices)
      encMixedGraphInstance (encList encNat) :=
    ComputableInPolyTime.iterateWith_of_bounded_growth
      (par := fun G : MixedGraphInstance ↦ G.arcs)
      (count := fun G : MixedGraphInstance ↦ G.vertices.length)
      (init := fun G : MixedGraphInstance ↦ G.vertices)
      (step := peelStep)
      (by fun_prop) (by fun_prop) (by fun_prop) hpeel
      (growth := fun _ ↦ 0) (PolyBounded.const 0)
      (fun G state ↦ by
        simpa [peelStep] using length_encList_filter_le encNat (hasIncomingIn G.arcs state) state)
  unfold isAcyclicBool
  fun_prop

end MixedGraphInstance

/-! ### 2. Mixed Coloring, Acyclicity, and Upper Bound `χ(G) ≤ |V|` -/

/-- Every finite directed-acyclic mixed graph on `|V| ≤ k` vertices is `k`-colorable. -/
theorem MixedGraph.colorable_of_isAcyclic_card_le {V : Type*} [Fintype V]
    (G : MixedGraph V) (hG : G.IsAcyclic) {k : ℕ} (hk : Fintype.card V ≤ k) :
    G.Colorable k := by
  have h1 : G.Colorable (Nat.card V) := hG.colorable_card
  rw [Nat.card_eq_fintype_card] at h1
  exact h1.mono hk

/-- Every finite directed-acyclic mixed graph has `χ(G) ≤ |V|`. -/
theorem MixedGraph.chromaticNumber_le_card_of_isAcyclic {V : Type*} [Fintype V]
    (G : MixedGraph V) (hG : G.IsAcyclic) : G.chromaticNumber ≤ Fintype.card V :=
  hG.chromaticNumber_le_iff.mpr (G.colorable_of_isAcyclic_card_le hG le_rfl)

/-- For a finite directed-acyclic mixed graph `G`, `G.Colorable k ↔ G.chromaticNumber ≤ k`. -/
theorem MixedGraph.colorable_iff_chromaticNumber_le {V : Type*} [Finite V]
    (G : MixedGraph V) (hG : G.IsAcyclic) (k : ℕ) :
    G.Colorable k ↔ G.chromaticNumber ≤ k :=
  hG.chromaticNumber_le_iff.symm

/-- An instance `(G, k)` of the **Mixed Coloring** decision problem (`paper.tex:376, 460`). -/
@[ext]
structure MixedColoringInstance where
  /-- Input mixed graph `G`. -/
  graph : MixedGraphInstance
  /-- Target number of colors `k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `MixedColoringInstance`. -/
enc_structure encMixedColoringInstance : MixedColoringInstance where
  graph : encMixedGraphInstance,
  k : encNat

attribute [scoped fun_prop] encMixedColoringInstance_graph_polyTime
  encMixedColoringInstance_k_polyTime encMixedColoringInstance_mk_polyTime

/-- **Mixed Coloring**: the set of encoded instances `(G, k)` admitting a proper mixed
`k`-coloring (`paper.tex:376, 460`). -/
def MixedColoring : Set MixedColoringInstance :=
  {x | x.graph.toMixedGraph.Colorable x.k}

theorem mem_MixedColoring_iff {x : MixedColoringInstance} :
    x ∈ MixedColoring ↔ x.graph.toMixedGraph.Colorable x.k := Iff.rfl

/-! ### 3. Structural Parameters on `MixedColoringInstance` -/

/-- Mixed clique-width `mcw(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def mcwInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.mixedCliqueWidth

theorem mcwInstParam_eq (x : MixedColoringInstance) :
    mcwInstParam x = x.graph.toMixedGraph.mixedCliqueWidth := rfl

/-- Directed clique-width `dcw(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def dcwInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.directedCliqueWidth

/-- Treewidth `tw(G)` of the underlying graph `U(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def twInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.treewidth

theorem twInstParam_eq (x : MixedColoringInstance) :
    twInstParam x = x.graph.toMixedGraph.treewidth := rfl

/-- Pathwidth `pw(G)` of the underlying graph `U(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def pwInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.pathwidth

theorem pwInstParam_eq (x : MixedColoringInstance) :
    pwInstParam x = x.graph.toMixedGraph.pathwidth := rfl

/-- Feedback vertex number `fvs(G)` of the underlying graph `U(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def fvsInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.feedbackVertexNum

theorem fvsInstParam_eq (x : MixedColoringInstance) :
    fvsInstParam x = x.graph.toMixedGraph.feedbackVertexNum := rfl

/-- Vertex cover number `vc(G)` of the underlying graph `U(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def vcInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.vertexCoverNum

/-- Neighborhood diversity `nd(G)` of the underlying graph `U(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def ndInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.neighborhoodDiversity

theorem ndInstParam_eq (x : MixedColoringInstance) :
    ndInstParam x = x.graph.toMixedGraph.neighborhoodDiversity := rfl

/-- Neighborhood diversity `nd(G⁺)` of the transitive closure on `MixedColoringInstance`. -/
@[expose] noncomputable def ndTcInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.transitiveClosure.neighborhoodDiversity

theorem ndTcInstParam_eq (x : MixedColoringInstance) :
    ndTcInstParam x = x.graph.toMixedGraph.transitiveClosure.neighborhoodDiversity := rfl

/-- Mixed neighborhood diversity `mnd(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def mndInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.mixedNeighborhoodDiversity

/-- Maximum inrank `Λ(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def maxrankInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.maxrank

theorem maxrankInstParam_eq (x : MixedColoringInstance) :
    maxrankInstParam x = x.graph.toMixedGraph.maxrank := rfl

/-- Mixed chromatic number `χ(G)` on `MixedColoringInstance`. -/
@[expose] noncomputable def chiInstParam (x : MixedColoringInstance) : ℕ :=
  x.graph.toMixedGraph.chromaticNumber

/-- Input color budget `k` on `MixedColoringInstance`. -/
@[expose] def colorsInstParam (x : MixedColoringInstance) : ℕ := x.k

/-! ### 4. List Coloring Decision Problem (`paper.tex:776–778`) -/

/-- An instance `(G, L)` of **List Coloring**: an undirected simple graph `G` and an association
list mapping vertices to their allowed finite color lists (`paper.tex:776–778`). -/
@[ext]
structure ListColoringInstance where
  /-- Underlying undirected graph `G`. -/
  graph : Graph
  /-- Color lists specified as pairs `(v, L(v))`. -/
  lists : List (ℕ × List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `ListColoringInstance`. -/
enc_structure encListColoringInstance : ListColoringInstance where
  graph : encGraph,
  lists : (encList (encPair encNat (encList encNat)))

attribute [scoped fun_prop] encListColoringInstance_graph_polyTime
  encListColoringInstance_lists_polyTime encListColoringInstance_mk_polyTime

/-- Color list `L(v)` assigned to vertex `v` by `x.lists` (empty list if `v` is absent). -/
@[expose] def ListColoringInstance.colorListOf (x : ListColoringInstance) (v : ℕ) : List ℕ :=
  ((x.lists.find? fun p ↦ p.1 == v).map Prod.snd).getD []

theorem ListColoringInstance.colorListOf_eq (x : ListColoringInstance) (v : ℕ) :
    x.colorListOf v = ((x.lists.find? fun p ↦ p.1 == v).map Prod.snd).getD [] := rfl

/-- **List Coloring**: the set of instances `(G, L)` admitting a proper vertex coloring `c` of
`G.induced` with `c v ∈ L(v)` for every declared vertex `v` (`paper.tex:776–778`). -/
def ListColoring : Set ListColoringInstance :=
  {x | ∃ c : {v // v ∈ x.graph.vertices} → ℕ,
    (∀ v, c v ∈ x.colorListOf v.1) ∧
    ∀ u v, x.graph.induced.Adj u v → c u ≠ c v}

theorem mem_ListColoring_iff {x : ListColoringInstance} :
    x ∈ ListColoring ↔
      ∃ c : {v // v ∈ x.graph.vertices} → ℕ,
        (∀ v, c v ∈ x.colorListOf v.1) ∧
        ∀ u v, x.graph.induced.Adj u v → c u ≠ c v := Iff.rfl

/-- Vertex cover number of `x.graph.induced` on `ListColoringInstance`. -/
@[expose] noncomputable def vcListParam (x : ListColoringInstance) : ℕ :=
  x.graph.induced.vertexCoverNum.toNat

theorem vcListParam_eq (x : ListColoringInstance) :
    vcListParam x = x.graph.induced.vertexCoverNum.toNat := rfl

/-- Feedback vertex number of `x.graph.induced` on `ListColoringInstance`. -/
@[expose] noncomputable def fvsListParam (x : ListColoringInstance) : ℕ :=
  x.graph.induced.feedbackVertexNum.toNat

theorem fvsListParam_eq (x : ListColoringInstance) :
    fvsListParam x = x.graph.induced.feedbackVertexNum.toNat := rfl

/-- Pathwidth of `x.graph.induced` on `ListColoringInstance`. -/
@[expose] noncomputable def pwListParam (x : ListColoringInstance) : ℕ :=
  x.graph.induced.pathwidth

theorem pwListParam_eq (x : ListColoringInstance) :
    pwListParam x = x.graph.induced.pathwidth := rfl

/-! ### 5. Parameterized Nondeterministic Polynomial Time (`para-NP`) and `para-NP`-Hardness -/

/-- **Parameterized nondeterministic polynomial time (`para-NP`)**: `A ∈ ParaNP enc κ` when there
exist `f : ℕ → ℕ`, `c : ℕ`, and a sound verifier `V : α × List Bool → Bool` computable in fpt time
with respect to `κ` on the first coordinate such that every `a ∈ A` admits a witness of length at
most `f (κ a) * (|enc a| + 1) ^ c`. -/
def ParaNP {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ (f : ℕ → ℕ) (c : ℕ) (V : α × List Bool → Bool),
    ComputableInFPTTime V (encPair enc encBits) encBool (fun p ↦ κ p.1) ∧
    (∀ a w, V (a, w) = true → a ∈ A) ∧
    (∀ a ∈ A, ∃ w : List Bool, w.length ≤ f (κ a) * ((enc a).length + 1) ^ c ∧
      V (a, w) = true)}

/-- **Constant-slice `para-NP`-hardness**: `A` is `para-NP`-hard with respect to `κ` when there
exists a constant `K : ℕ` such that every problem in `NP` polynomial-time many-one reduces into
`A` with image parameter bounded by `K`. -/
def ParaNPHard {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) (A : Set α) : Prop :=
  ∃ K : ℕ, ∀ ⦃β : Type⦄ (encB : β ↪ List Bool) (B : Set β), B ∈ NP encB →
    ∃ f : β → α, ComputableInPolyTime f encB enc ∧ (∀ b, κ (f b) ≤ K) ∧ ∀ b, b ∈ B ↔ f b ∈ A

/-- Proving `ParaNPHard` from any `NP`-hard problem `B` via a polynomial-time reduction into a
constant-parameter slice. -/
theorem ParaNPHard.of_polyTimeReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κA : α → ℕ} {A : Set α} {B : Set β}
    (hB : NPHard encB B) {f : β → α} (hf : ComputableInPolyTime f encB encA)
    {K : ℕ} (hκ : ∀ b, κA (f b) ≤ K) (hmem : ∀ b, b ∈ B ↔ f b ∈ A) :
    ParaNPHard encA κA A := by
  refine ⟨K, fun γ encC C hC ↦ ?_⟩
  obtain ⟨g, hg, hCB⟩ := hB encC C hC
  exact ⟨f ∘ g, hf.comp hg, fun c ↦ hκ (g c), fun c ↦ (hCB c).trans (hmem (g c))⟩

/-- Parameter monotonicity for `ParaNPHard`. -/
theorem ParaNPHard.mono_param {α : Type} {encA : α ↪ List Bool} {κ κ' : α → ℕ} {A : Set α}
    {h : ℕ → ℕ} (hκ : ∀ a, κ' a ≤ h (κ a)) (hA : ParaNPHard encA κ A) :
    ParaNPHard encA κ' A := by
  obtain ⟨K, hK⟩ := hA
  refine ⟨∑ j ∈ Finset.range (K + 1), h j, fun γ encC C hC ↦ ?_⟩
  obtain ⟨f, hf, hfK, hfC⟩ := hK encC C hC
  refine ⟨f, hf, fun c ↦ (hκ (f c)).trans ?_, hfC⟩
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hfK c)))

/-- Any `para-NP`-hard problem in `XP` collapses `NP` into `P`. -/
theorem ParaNPHard.NP_subset_P_of_mem_XP {α : Type} {encA : α ↪ List Bool} {κA : α → ℕ}
    {A : Set α} (hA : ParaNPHard encA κA A) (hXP : A ∈ XP encA κA) :
    ∀ ⦃γ : Type⦄ (encC : γ ↪ List Bool), NP encC ⊆ P encC := by
  obtain ⟨K, hK⟩ := hA
  intro γ encC C hC
  obtain ⟨f, hf, hfK, hfC⟩ := hK encC C hC
  have hred : FPTReducible encC encA (fun _ ↦ 0) κA C A :=
    FPTReducible.of_computableInPolyTime hf (h := fun _ ↦ K) hfK hfC
  have hCXP : C ∈ XP encC (fun _ ↦ 0) := hred.mem_XP hXP
  rwa [XP_eq_P_of_le (K := 0) (fun _ ↦ le_rfl)] at hCXP

/-! ### 6. Converting Parameter `α + k` to `α + χ` (`paper.tex:735–741`) -/

private abbrev SearchState : Type := MixedGraphInstance × ℕ × Bool

private abbrev encSearchState : SearchState ↪ List Bool :=
  encPair encMixedGraphInstance (encPair encNat encBool)

private def searchStep (dec : MixedColoringInstance → Bool) (s : SearchState) : SearchState :=
  if s.2.2 then s
  else if dec ⟨s.1, s.2.1⟩ then (s.1, s.2.1, true)
  else (s.1, s.2.1 + 1, false)

private theorem searchStep_iter_spec (dec : MixedColoringInstance → Bool)
    (hdec : ∀ x, x ∈ MixedColoring ↔ dec x = true)
    (G : MixedGraphInstance) (hacyc : G.toMixedGraph.IsAcyclic) :
    ∀ r : ℕ,
      (searchStep dec)^[r] (G, 0, false) =
        if r ≤ G.toMixedGraph.chromaticNumber then (G, r, false)
        else (G, G.toMixedGraph.chromaticNumber, true) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hr : r ≤ G.toMixedGraph.chromaticNumber
      · simp only [hr, ↓reduceIte, searchStep]
        by_cases hlt : r < G.toMixedGraph.chromaticNumber
        · have hfalse : dec ⟨G, r⟩ = false := by
            by_contra hne
            have htrue : dec ⟨G, r⟩ = true := Bool.eq_true_of_not_eq_false hne
            have hcol : G.toMixedGraph.Colorable r := (hdec ⟨G, r⟩).mpr htrue
            have hle := (G.toMixedGraph.colorable_iff_chromaticNumber_le hacyc r).mp hcol
            omega
          have hr1 : r + 1 ≤ G.toMixedGraph.chromaticNumber := by omega
          simp [hfalse, hr1]
        · have heq : r = G.toMixedGraph.chromaticNumber := by omega
          have htrue : dec ⟨G, r⟩ = true := (hdec ⟨G, r⟩).mp
            ((G.toMixedGraph.colorable_iff_chromaticNumber_le hacyc r).mpr (by omega))
          have hr1 : ¬ (r + 1 ≤ G.toMixedGraph.chromaticNumber) := by omega
          rw [heq] at htrue ⊢
          simp [htrue]
      · have hr1 : ¬ (r + 1 ≤ G.toMixedGraph.chromaticNumber) := by omega
        simp [hr, hr1, searchStep]

private def cappedBudget (x : MixedColoringInstance) : ℕ :=
  Cslib.BitString.boundedBinaryValue (x.graph.vertices.length + 1) (encNat x.k).reverse

private theorem cappedBudget_eq (x : MixedColoringInstance) :
    cappedBudget x = min (x.graph.vertices.length + 1) x.k := by
  simp [cappedBudget, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, encNat_apply]

private theorem computableInPolyTime_cappedBudget :
    ComputableInPolyTime cappedBudget encMixedColoringInstance encUnary := by
  have hcap : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.vertices.length + 1)
      encMixedColoringInstance encUnary := by
    have hlen : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.vertices.length)
        encMixedColoringInstance encUnary := by fun_prop
    exact ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)
  have hbits : ComputableInPolyTime (fun x : MixedColoringInstance ↦ (encNat x.k).reverse)
      encMixedColoringInstance encBits :=
    ComputableInPolyTime.bitsReverse.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp
        (by fun_prop))
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hbits

private def searchDecider (dec : MixedColoringInstance → Bool)
    (x : MixedColoringInstance) : Bool :=
  if x.graph.isAcyclicBool then
    if x.graph.vertices.length ≤ cappedBudget x then true
    else ((searchStep dec)^[cappedBudget x + 1] (x.graph, 0, false)).2.2
  else false

private theorem card_mem_list_le_length (l : List ℕ) :
    Fintype.card {v // v ∈ l} ≤ l.length := by
  have heq : {v // v ∈ l} ≃ {v // v ∈ l.toFinset} :=
    Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm
  rw [Fintype.card_congr heq, Fintype.card_coe]
  exact l.toFinset_card_le

private theorem searchDecider_eq_true_iff (dec : MixedColoringInstance → Bool)
    (hdec : ∀ x, x ∈ MixedColoring ↔ dec x = true) (x : MixedColoringInstance) :
    x ∈ MixedColoring ↔ searchDecider dec x = true := by
  by_cases hacyc : x.graph.toMixedGraph.IsAcyclic
  · have hbool : x.graph.isAcyclicBool = true :=
      (MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mpr hacyc
    simp only [searchDecider, hbool, ↓reduceIte, cappedBudget_eq]
    by_cases hbig : x.graph.vertices.length ≤ min (x.graph.vertices.length + 1) x.k
    · simp only [hbig, ↓reduceIte, iff_true]
      have hcard := card_mem_list_le_length x.graph.vertices
      exact x.graph.toMixedGraph.colorable_of_isAcyclic_card_le hacyc (by omega)
    · simp only [hbig, ↓reduceIte]
      have hkx : x.k < x.graph.vertices.length := by omega
      have hmin : min (x.graph.vertices.length + 1) x.k = x.k := Nat.min_eq_right (by omega)
      rw [hmin, searchStep_iter_spec dec hdec x.graph hacyc (x.k + 1)]
      rw [mem_MixedColoring_iff, x.graph.toMixedGraph.colorable_iff_chromaticNumber_le hacyc x.k]
      split_ifs with hle <;> simp <;> omega
  · have hbool : x.graph.isAcyclicBool = false :=
      Bool.eq_false_iff.mpr fun h ↦ hacyc ((MixedGraphInstance.isAcyclicBool_eq_true_iff _).mp h)
    simp only [searchDecider, hbool, Bool.false_eq_true, ↓reduceIte, iff_false]
    intro hcol
    exact hacyc hcol.isAcyclic

private theorem computableInO_searchStep {dec : MixedColoringInstance → Bool}
    {T S : MixedColoringInstance → ℕ}
    (hdec : ComputableInO dec encMixedColoringInstance encBool T S) :
    ∃ C : ℕ,
      ComputableInO (searchStep dec) encSearchState encSearchState
        (fun s ↦ C * ((encSearchState s).length + 1) ^ 2 +
          if s.2.2 then 0 else T ⟨s.1, s.2.1⟩)
        (fun s ↦ C * ((encSearchState s).length + 1) +
          if s.2.2 then 0 else S ⟨s.1, s.2.1⟩) := by
  have hflag : ComputableInPolyTime (fun s : SearchState ↦ s.2.2) encSearchState encBool := by
    fun_prop
  have hG : ComputableInPolyTime (fun s : SearchState ↦ s.1)
      encSearchState encMixedGraphInstance := by fun_prop
  have hk : ComputableInPolyTime (fun s : SearchState ↦ s.2.1) encSearchState encNat := by
    fun_prop
  have hinst : ComputableInPolyTime (fun s : SearchState ↦ (⟨s.1, s.2.1⟩ : MixedColoringInstance))
      encSearchState encMixedColoringInstance := by fun_prop
  have htrueBranch : ComputableInPolyTime (fun s : SearchState ↦ (s.1, s.2.1, true))
      encSearchState encSearchState := by fun_prop
  have hsucc_k : ComputableInO (fun s : SearchState ↦ s.2.1 + 1) encSearchState encNat
      (fun s ↦ ((encSearchState s).length + 1) ^ 2 + ((encNat s.2.1).length + 1) ^ 2)
      (fun s ↦ (encSearchState s).length + ((encNat s.2.1).length + 1)) := by
    have hproj := (ComputableInDegree.fst' (ComputableInDegree.snd'
      (ComputableInDegree.id' (enc := encSearchState)))).inO_one
    exact (ComputableInO.natSucc.comp hproj).mono_le
      (fun _ ↦ by nlinarith)
      (fun _ ↦ by omega)
  have hG_lin := (ComputableInDegree.fst' (ComputableInDegree.id' (enc := encSearchState))).inO_one
  have hfalseBranch : ComputableInO (fun s : SearchState ↦ (s.1, s.2.1 + 1, false))
      encSearchState encSearchState
      (fun s ↦ 4 * (encSearchState s).length + 4 + ((encSearchState s).length + 1) ^ 2 +
        ((encNat s.2.1).length + 1) ^ 2)
      (fun s ↦ 4 * (encSearchState s).length + 4 + ((encNat s.2.1).length + 1)) := by
    have hpair := hG_lin.prod (hsucc_k.prod
      (ComputableInO.const (encIn := encSearchState) (encMid := encBool) false))
    exact hpair.mono_le (fun _ ↦ by omega) (fun _ ↦ by omega)
  have hinst_lin : ComputableInO (fun s : SearchState ↦ (⟨s.1, s.2.1⟩ : MixedColoringInstance))
      encSearchState encMixedColoringInstance
      (fun s ↦ 4 * (encSearchState s).length + 4)
      (fun s ↦ 4 * (encSearchState s).length + 4) := by
    have hp := hG_lin.prod
      (ComputableInDegree.fst' (ComputableInDegree.snd'
        (ComputableInDegree.id' (enc := encSearchState)))).inO_one
    exact ((ComputableInDegree.of_eq (f := fun p : MixedGraphInstance × ℕ ↦
        (⟨p.1, p.2⟩ : MixedColoringInstance))
        (encIn := encPair encMixedGraphInstance encNat)
        (encMid := encMixedColoringInstance) fun _ ↦ rfl).inO_one.comp hp).mono_le
      (fun s ↦ by
        have : (encPair encMixedGraphInstance encNat (s.1, s.2.1)).length ≤
            (encSearchState s).length := by enc_len [encSearchState]
        omega)
      (fun s ↦ by
        have : (encPair encMixedGraphInstance encNat (s.1, s.2.1)).length ≤
            (encSearchState s).length := by enc_len [encSearchState]
        omega)
  have hdec_s := hdec.comp hinst_lin
  have hflag_lin := (ComputableInDegree.snd' (ComputableInDegree.snd'
    (ComputableInDegree.id' (enc := encSearchState)))).inO_one
  have hid_lin := (ComputableInDegree.id' (enc := encSearchState)).inO_one
  have htrue_lin : ComputableInO (fun s : SearchState ↦ (s.1, s.2.1, true))
      encSearchState encSearchState
      (fun s ↦ 4 * (encSearchState s).length + 4)
      (fun s ↦ 4 * (encSearchState s).length + 4) :=
    (hG_lin.prod ((ComputableInDegree.fst' (ComputableInDegree.snd'
      (ComputableInDegree.id' (enc := encSearchState)))).inO_one.prod
        (ComputableInO.const true))).mono_le
      (fun _ ↦ by omega) (fun _ ↦ by omega)
  have hinner := hdec_s.ite htrue_lin hfalseBranch
  have houter := hflag_lin.ite hid_lin hinner
  refine ⟨20, houter.mono_le (fun s ↦ ?_) (fun s ↦ ?_)⟩
  · have hnat_le : (encNat s.2.1).length ≤ (encSearchState s).length := by enc_len [encSearchState]
    have hsq : ((encNat s.2.1).length + 1) ^ 2 ≤ ((encSearchState s).length + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    by_cases hf : s.2.2 = true
    · simp only [hf, ↓reduceIte]; nlinarith
    · have hff : s.2.2 = false := Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> nlinarith
  · have hnat_le : (encNat s.2.1).length ≤ (encSearchState s).length := by enc_len [encSearchState]
    by_cases hf : s.2.2 = true
    · simp only [hf, ↓reduceIte]; omega
    · have hff : s.2.2 = false := Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega

private theorem length_encNat_le_of_le (a b : ℕ) (h : a ≤ b) :
    (encNat a).length ≤ b + 1 := by
  have aux : ∀ n : ℕ, n.bits.length ≤ n := by
    intro n
    induction n using Nat.binaryRec with
    | zero => simp
    | bit bit m ih =>
        by_cases hm : m = 0 ∧ bit = false
        · obtain ⟨rfl, rfl⟩ := hm; simp
        · rw [Nat.bits_append_bit _ _ (fun h0 ↦ by cases bit <;> simp_all)]
          simp only [List.length_cons, Nat.bit]
          cases bit
          · simp only [Bool.cond_false]
            have hm0 : m ≠ 0 := fun h0 ↦ hm ⟨h0, rfl⟩
            omega
          · simp only [Bool.cond_true]; omega
  rw [encNat_apply]
  exact (aux a).trans (by omega)

private theorem length_encSearchState (G : MixedGraphInstance) (m : ℕ) (b : Bool) :
    (encSearchState (G, m, b)).length =
      2 * (encMixedGraphInstance G).length + 1 +
        (2 * (encNat m).length + 1 + (encBool b).length) := by
  dsimp only [encSearchState]
  rw [length_encPair, length_encPair]

private theorem length_encMixedColoringInstance (G : MixedGraphInstance) (m : ℕ) :
    (encMixedColoringInstance ⟨G, m⟩).length =
      2 * (encMixedGraphInstance G).length + 1 + (encNat m).length := by
  rw [encMixedColoringInstance_apply, length_encPair]

/-- **Parameter conversion `FPT(α + k) → FPT(α + χ)` (`paper.tex:735–741`)**: if `MixedColoring`
is `FPT` parameterized by `α(G) + k`, then it is `FPT` parameterized by `α(G) + χ(G)`. -/
theorem mixedColoring_fpt_of_fpt_colors (α : MixedGraphInstance → ℕ)
    (h : MixedColoring ∈ FPT encMixedColoringInstance (fun x ↦ α x.graph + x.k)) :
    MixedColoring ∈ FPT encMixedColoringInstance (fun x ↦ α x.graph + chiInstParam x) := by
  obtain ⟨dec, ⟨F, c, hdecO⟩, hdec_iff⟩ := mem_FPT_iff_computableInFPTTime.mp h
  -- Make `F` monotone via prefix sum `FM m := ∑ j ≤ m, F j + 1`.
  let FM : ℕ → ℕ := fun m ↦ (∑ j ∈ Finset.range (m + 1), F j) + 1
  have hF_le : ∀ m, F m ≤ FM m := fun m ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (Nat.le_succ _)
  have hFM_mono : Monotone FM := fun a b hab ↦
    Nat.add_le_add_right (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))) 1
  have hdecInO : ComputableInO dec encMixedColoringInstance encBool
      (fun a ↦ F (α a.graph + a.k) * ((encMixedColoringInstance a).length + 1) ^ c)
      (fun a ↦ F (α a.graph + a.k) * ((encMixedColoringInstance a).length + 1) ^ c) :=
    ComputableInO.of_bounds hdecO 1 (fun _ ↦ by dsimp only; omega)
      (fun _ ↦ by dsimp only; omega) fun a ↦ by
      have : (encBool (dec a)).length = 1 := by cases dec a <;> rfl
      omega
  obtain ⟨C, hstepO⟩ := computableInO_searchStep hdecInO
  let L : MixedColoringInstance → ℕ := fun x ↦ (encMixedColoringInstance x).length
  have hG_le_L : ∀ x, (encMixedGraphInstance x.graph).length ≤ L x := fun x ↦ by
    dsimp [L]; enc_len [encMixedColoringInstance_apply]
  have hV_le_L : ∀ x, x.graph.vertices.length ≤ L x := fun x ↦
    x.graph.length_vertices_le_enc.trans (hG_le_L x)
  -- Run the iteration only on valid acyclic instances with `k < |V|`; otherwise iterate 0 times.
  let nIter : MixedColoringInstance → ℕ := fun x ↦
    if x.graph.isAcyclicBool && decide (cappedBudget x < x.graph.vertices.length)
    then cappedBudget x + 1 else 0
  have hnIter_le : ∀ x, nIter x ≤ L x := fun x ↦ by
    dsimp [nIter]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact (Nat.succ_le_of_lt hc.2).trans (hV_le_L x)
    · exact Nat.zero_le _
  have hnIter_poly : ComputableInPolyTime nIter encMixedColoringInstance encNat := by
    have hcond : ComputableInPolyTime
        (fun x : MixedColoringInstance ↦
          x.graph.isAcyclicBool && decide (cappedBudget x < x.graph.vertices.length))
        encMixedColoringInstance encBool := by
      have h1 : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.isAcyclicBool)
          encMixedColoringInstance encBool :=
        MixedGraphInstance.computableInPolyTime_isAcyclicBool.comp (by fun_prop)
      have h2 : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.vertices.length)
          encMixedColoringInstance encUnary := by fun_prop
      exact ComputableInPolyTime.bool_and' h1
        (ComputableInPolyTime.unary_lt' computableInPolyTime_cappedBudget h2)
    have hpos : ComputableInPolyTime (fun x : MixedColoringInstance ↦ cappedBudget x + 1)
        encMixedColoringInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' computableInPolyTime_cappedBudget
          (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.ite' hcond hpos (ComputableInPolyTime.const 0)
  have hinit_poly : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ (x.graph, 0, false))
      encMixedColoringInstance encSearchState := by fun_prop
  obtain ⟨tn, sn, htn, hsn, hnO⟩ := hnIter_poly
  obtain ⟨cn, dn, htn_le⟩ := Cslib.polynomiallyBounded_iff_le.mp htn
  obtain ⟨csn, dsn, hsn_le⟩ := Cslib.polynomiallyBounded_iff_le.mp hsn
  obtain ⟨ti, si, hti, hsi, hiO⟩ := hinit_poly
  obtain ⟨ci, di, hti_le⟩ := Cslib.polynomiallyBounded_iff_le.mp hti
  obtain ⟨csi, dsi, hsi_le⟩ := Cslib.polynomiallyBounded_iff_le.mp hsi
  -- Bound state size, step time, and step space along every trajectory step `r ≤ nIter x`.
  let B : MixedColoringInstance → ℕ := fun x ↦ 4 * (L x + 1) + 20
  let R : MixedColoringInstance → ℕ := fun x ↦
    C * (B x + 1) ^ 2 + FM (α x.graph + chiInstParam x) * (B x + 1) ^ c
  have htraj : ∀ x, ∀ r ≤ nIter x,
      (encSearchState ((searchStep dec)^[r] (x.graph, 0, false))).length ≤ B x ∧
      (C * ((encSearchState ((searchStep dec)^[r] (x.graph, 0, false))).length + 1) ^ 2 +
        if ((searchStep dec)^[r] (x.graph, 0, false)).2.2 then 0
        else F (α ((searchStep dec)^[r] (x.graph, 0, false)).1 +
            ((searchStep dec)^[r] (x.graph, 0, false)).2.1) *
          ((encMixedColoringInstance ⟨((searchStep dec)^[r] (x.graph, 0, false)).1,
            ((searchStep dec)^[r] (x.graph, 0, false)).2.1⟩).length + 1) ^ c) ≤ R x := by
    intro x r hr
    by_cases hrun : x.graph.isAcyclicBool = true ∧ cappedBudget x < x.graph.vertices.length
    · have hacyc : x.graph.toMixedGraph.IsAcyclic :=
        (MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mp hrun.1
      have hspec := searchStep_iter_spec dec hdec_iff x.graph hacyc r
      have hr_le_L : r ≤ L x := hr.trans (hnIter_le x)
      have hchi_le_L : x.graph.toMixedGraph.chromaticNumber ≤ L x := by
        have h1 := x.graph.toMixedGraph.chromaticNumber_le_card_of_isAcyclic hacyc
        have h2 := card_mem_list_le_length x.graph.vertices
        exact (h1.trans h2).trans (hV_le_L x)
      have hB_bound : ∀ m ≤ L x, ∀ b : Bool,
          (encSearchState (x.graph, m, b)).length ≤ B x := by
        intro m hm b
        have hm_len : (encNat m).length ≤ L x + 1 := length_encNat_le_of_le m (L x) hm
        have hG_len := hG_le_L x
        have hb_len : (encBool b).length = 1 := by cases b <;> rfl
        rw [length_encSearchState]
        dsimp only [B]; omega
      rw [hspec]
      by_cases hrchi : r ≤ x.graph.toMixedGraph.chromaticNumber
      · simp only [hrchi, ↓reduceIte]
        have hst := hB_bound r hr_le_L false
        refine ⟨hst, ?_⟩
        have hinst_le : (encMixedColoringInstance ⟨x.graph, r⟩).length ≤ B x := by
          have hr_len : (encNat r).length ≤ L x + 1 := length_encNat_le_of_le r (L x) hr_le_L
          have hG_len := hG_le_L x
          rw [length_encMixedColoringInstance]
          dsimp only [B]; omega
        have hF_bound : F (α x.graph + r) ≤ FM (α x.graph + chiInstParam x) :=
          (hF_le _).trans (hFM_mono (Nat.add_le_add_left hrchi _))
        have hpow_le : ((encMixedColoringInstance ⟨x.graph, r⟩).length + 1) ^ c ≤ (B x + 1) ^ c :=
          Nat.pow_le_pow_left (by omega) c
        have hsq_le : ((encSearchState (x.graph, r, false)).length + 1) ^ 2 ≤ (B x + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        dsimp only [R]
        exact Nat.add_le_add (Nat.mul_le_mul_left C hsq_le) (Nat.mul_le_mul hF_bound hpow_le)
      · simp only [hrchi, ↓reduceIte, add_zero]
        have hst := hB_bound _ hchi_le_L true
        refine ⟨hst, ?_⟩
        have hsq_le : ((encSearchState (x.graph, x.graph.toMixedGraph.chromaticNumber, true)).length
            + 1) ^ 2 ≤ (B x + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        dsimp only [R]
        exact (Nat.mul_le_mul_left C hsq_le).trans (Nat.le_add_right _ _)
    · have hn0 : nIter x = 0 := by
        dsimp [nIter]; split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact (hrun hc).elim
        · rfl
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [Function.iterate_zero_apply]
      have hst : (encSearchState (x.graph, 0, false)).length ≤ B x := by
        have hG_len := hG_le_L x
        have h0_len : (encNat 0).length ≤ 1 := by simp [encNat_apply]
        have hb_len : (encBool false).length = 1 := rfl
        rw [length_encSearchState]
        dsimp only [B]; omega
      refine ⟨hst, ?_⟩
      have hinst_le : (encMixedColoringInstance ⟨x.graph, 0⟩).length ≤ B x := by
        have hG_len := hG_le_L x
        have h0_len : (encNat 0).length ≤ 1 := by simp [encNat_apply]
        rw [length_encMixedColoringInstance]
        dsimp only [B]; omega
      have hF_bound : F (α x.graph + 0) ≤ FM (α x.graph + chiInstParam x) :=
        (hF_le _).trans (hFM_mono (Nat.add_le_add_left (Nat.zero_le _) _))
      have hpow_le : ((encMixedColoringInstance ⟨x.graph, 0⟩).length + 1) ^ c ≤ (B x + 1) ^ c :=
        Nat.pow_le_pow_left (by omega) c
      have hsq_le : ((encSearchState (x.graph, 0, false)).length + 1) ^ 2 ≤ (B x + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      dsimp only [R]
      exact Nat.add_le_add (Nat.mul_le_mul_left C hsq_le) (Nat.mul_le_mul hF_bound hpow_le)
  have hnInO : ComputableInO nIter encMixedColoringInstance encNat
      (fun x ↦ tn (L x)) (fun x ↦ sn (L x) + L x + 1) :=
    ComputableInO.of_bounds hnO 1 (fun _ ↦ by dsimp only [L]; omega)
      (fun _ ↦ by dsimp only [L]; omega) fun x ↦ by
      have := length_encNat_le_of_le (nIter x) (L x) (hnIter_le x); dsimp only [L] at this ⊢; omega
  have hiInO : ComputableInO (fun x : MixedColoringInstance ↦ (x.graph, 0, false))
      encMixedColoringInstance encSearchState
      (fun x ↦ ti (L x)) (fun x ↦ si (L x) + B x) :=
    ComputableInO.of_bounds hiO 1 (fun _ ↦ by dsimp only [L]; omega)
      (fun _ ↦ by dsimp only [L]; omega) fun x ↦ by
      have h0 := (htraj x 0 (Nat.zero_le _)).1
      simp only [Function.iterate_zero_apply] at h0
      omega
  have hiterO := ComputableInO.iterate (R := R) (Q := R) (B := B) hnInO hiInO hstepO
    (fun x r hr ↦ (htraj x r hr).2)
    (fun x r hr ↦ by
      have h2 := (htraj x r hr).2
      have hle : C * ((encSearchState ((searchStep dec)^[r] (x.graph, 0, false))).length + 1) ≤
          C * ((encSearchState ((searchStep dec)^[r] (x.graph, 0, false))).length + 1) ^ 2 :=
        Nat.mul_le_mul_left C (Nat.le_self_pow (by decide) _)
      dsimp only at h2 ⊢
      split_ifs at h2 ⊢ <;> omega)
    (fun x r hr ↦ (htraj x r hr).1)
  -- Wrap `hiterO` with the two polynomial-time guards to match `searchDecider dec`.
  have hflag_out : ComputableInO
      (fun x ↦ ((searchStep dec)^[nIter x] (x.graph, 0, false)).2.2)
      encMixedColoringInstance encBool
      (fun x ↦ (tn (L x) + ti (L x) + (nIter x + 1) * (R x + B x + ((encNat (nIter x)).length +
        1) ^ 2)) +
        (encSearchState ((searchStep dec)^[nIter x] (x.graph, 0, false))).length)
      (fun x ↦ (sn (L x) + L x + 1 + (si (L x) + B x) + R x + B x + (encNat (nIter x)).length) +
        (encSearchState ((searchStep dec)^[nIter x] (x.graph, 0, false))).length) :=
    ((ComputableInDegree.snd' (ComputableInDegree.snd'
      (ComputableInDegree.id' (enc := encSearchState)))).inO_one.comp hiterO).mono_le
      (fun _ ↦ by omega)
      (fun _ ↦ by omega)
  -- Polynomial-time bound to FPT bound for `hflag_out`:
  let deg : ℕ := max (max (max dn dsn) (max di dsi)) (max c 3) + 1
  have hB_le : ∀ x, B x + 1 ≤ 25 * (L x + 1) := fun x ↦ by dsimp [B]; omega
  have hFPT_iter : ComputableInFPTTime
      (fun x ↦ ((searchStep dec)^[nIter x] (x.graph, 0, false)).2.2)
      encMixedColoringInstance encBool (fun x ↦ α x.graph + chiInstParam x) := by
    let Fout : ℕ → ℕ := fun k ↦
      (cn + csn + ci + csi + 100 * C + 200) * 25 ^ (max c 3) * (FM k + 1)
    refine (hflag_out.mono_le (T' := fun x ↦ Fout (α x.graph + chiInstParam x) * (L x + 1) ^ deg)
      (S' := fun x ↦ Fout (α x.graph + chiInstParam x) * (L x + 1) ^ deg)
      (fun x ↦ ?_) (fun x ↦ ?_)).computableInFPTTime
    · have hnL := hnIter_le x
      have hnl : (encNat (nIter x)).length ≤ L x + 1 := length_encNat_le_of_le _ _ hnL
      have hst_end := (htraj x (nIter x) le_rfl).1
      have h1 : tn (L x) ≤ cn * (L x + 1) ^ deg :=
        (htn_le (L x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : ti (L x) ≤ ci * (L x + 1) ^ deg :=
        (hti_le (L x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      have hpow_c : (B x + 1) ^ c ≤ 25 ^ (max c 3) * (L x + 1) ^ (max c 3) := by
        calc (B x + 1) ^ c ≤ (25 * (L x + 1)) ^ c := Nat.pow_le_pow_left (hB_le x) c
          _ = 25 ^ c * (L x + 1) ^ c := mul_pow _ _ _
          _ ≤ 25 ^ (max c 3) * (L x + 1) ^ (max c 3) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (le_max_left c 3))
              (Nat.pow_le_pow_right (by omega) (le_max_left c 3))
      have hpow_2 : (B x + 1) ^ 2 ≤ 25 ^ (max c 3) * (L x + 1) ^ (max c 3) := by
        calc (B x + 1) ^ 2 ≤ (25 * (L x + 1)) ^ 2 := Nat.pow_le_pow_left (hB_le x) 2
          _ = 25 ^ 2 * (L x + 1) ^ 2 := mul_pow _ _ _
          _ ≤ 25 ^ (max c 3) * (L x + 1) ^ (max c 3) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
              (Nat.pow_le_pow_right (by omega) (by omega))
      have hR_le : R x ≤ (C + FM (α x.graph + chiInstParam x)) *
          (25 ^ (max c 3) * (L x + 1) ^ (max c 3)) := by
        dsimp only [R]
        exact (Nat.add_le_add (Nat.mul_le_mul_left C hpow_2)
          (Nat.mul_le_mul_left (FM (α x.graph + chiInstParam x)) hpow_c)).trans_eq
            (add_mul C (FM (α x.graph + chiInstParam x)) _).symm
      have hsq_nl : ((encNat (nIter x)).length + 1) ^ 2 ≤ 4 * (L x + 1) ^ (max c 3) := by
        calc ((encNat (nIter x)).length + 1) ^ 2 ≤ (2 * (L x + 1)) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
          _ = 4 * (L x + 1) ^ 2 := by ring
          _ ≤ 4 * (L x + 1) ^ (max c 3) :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) (by omega))
      have hB_pow : B x ≤ 25 * (L x + 1) ^ (max c 3) := by
        have : L x + 1 ≤ (L x + 1) ^ (max c 3) := Nat.le_self_pow (by omega) _
        have := hB_le x; nlinarith
      have hdeg_split : (L x + 1) * (L x + 1) ^ (max c 3) ≤ (L x + 1) ^ deg := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have h25_pos : 1 ≤ 25 ^ (max c 3) := Nat.one_le_pow _ _ (by omega)
      have hloop : (nIter x + 1) * (R x + B x + ((encNat (nIter x)).length + 1) ^ 2) ≤
          (C + FM (α x.graph + chiInstParam x) + 30) * 25 ^ (max c 3) * (L x + 1) ^ deg := by
        have hsum : R x + B x + ((encNat (nIter x)).length + 1) ^ 2 ≤
            (C + FM (α x.graph + chiInstParam x) + 30) * 25 ^ (max c 3) * (L x +
              1) ^ (max c 3) := by
          have : (25 + 4) * (L x + 1) ^ (max c 3) ≤
            30 * 25 ^ (max c 3) * (L x + 1) ^ (max c 3) := by
            nlinarith
          nlinarith
        calc (nIter x + 1) * (R x + B x + ((encNat (nIter x)).length + 1) ^ 2)
            ≤ (L x + 1) * ((C + FM (α x.graph + chiInstParam x) + 30) * 25 ^ (max c 3) *
                (L x + 1) ^ (max c 3)) := Nat.mul_le_mul (by omega) hsum
          _ = (C + FM (α x.graph + chiInstParam x) + 30) * 25 ^ (max c 3) *
                ((L x + 1) * (L x + 1) ^ (max c 3)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hdeg_split
      have h1L : (L x + 1) ^ (max c 3) ≤ (L x + 1) ^ deg :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hst_deg : (encSearchState ((searchStep dec)^[nIter x] (x.graph, 0, false))).length ≤
          25 * (L x + 1) ^ deg := hst_end.trans (hB_pow.trans (Nat.mul_le_mul_left 25 h1L))
      have hcoeff : cn + ci + (C + FM (α x.graph + chiInstParam x) + 30) * 25 ^ (max c 3) + 25 ≤
          Fout (α x.graph + chiInstParam x) := by
        dsimp only [Fout]
        have hFm1 : 1 ≤ FM (α x.graph + chiInstParam x) + 1 := Nat.succ_pos _
        have hP25_Fm : 1 ≤ 25 ^ (max c 3) * (FM (α x.graph + chiInstParam x) + 1) :=
          Nat.mul_pos h25_pos hFm1
        have hA : cn + ci + 25 ≤
            (cn + ci + 25) * (25 ^ (max c 3) * (FM (α x.graph + chiInstParam x) + 1)) :=
          Nat.le_mul_of_pos_right _ hP25_Fm
        have hB : (C + FM (α x.graph + chiInstParam x) + 30) * 25 ^ (max c 3) ≤
            (C + 31) * 25 ^ (max c 3) * (FM (α x.graph + chiInstParam x) + 1) := by
          rw [mul_right_comm]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        nlinarith
      calc tn (L x) + ti (L x) + (nIter x + 1) * (R x + B x + ((encNat (nIter x)).length + 1) ^ 2) +
            (encSearchState ((searchStep dec)^[nIter x] (x.graph, 0, false))).length
          ≤ cn * (L x + 1) ^ deg + ci * (L x + 1) ^ deg +
              (C + FM (α x.graph + chiInstParam x) + 30) * 25 ^ (max c 3) * (L x + 1) ^ deg +
              25 * (L x + 1) ^ deg := by omega
        _ = (cn + ci + (C + FM (α x.graph + chiInstParam x) + 30) * 25 ^ (max c 3) + 25) *
              (L x + 1) ^ deg := by ring
        _ ≤ Fout (α x.graph + chiInstParam x) * (L x + 1) ^ deg :=
              Nat.mul_le_mul_right _ hcoeff
    · have hnL := hnIter_le x
      have hnl : (encNat (nIter x)).length ≤ L x + 1 := length_encNat_le_of_le _ _ hnL
      have hst_end := (htraj x (nIter x) le_rfl).1
      have h1 : sn (L x) ≤ csn * (L x + 1) ^ deg :=
        (hsn_le (L x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : si (L x) ≤ csi * (L x + 1) ^ deg :=
        (hsi_le (L x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      have hpow_c : (B x + 1) ^ c ≤ 25 ^ (max c 3) * (L x + 1) ^ (max c 3) := by
        calc (B x + 1) ^ c ≤ (25 * (L x + 1)) ^ c := Nat.pow_le_pow_left (hB_le x) c
          _ = 25 ^ c * (L x + 1) ^ c := mul_pow _ _ _
          _ ≤ 25 ^ (max c 3) * (L x + 1) ^ (max c 3) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (le_max_left c 3))
              (Nat.pow_le_pow_right (by omega) (le_max_left c 3))
      have hpow_2 : (B x + 1) ^ 2 ≤ 25 ^ (max c 3) * (L x + 1) ^ (max c 3) := by
        calc (B x + 1) ^ 2 ≤ (25 * (L x + 1)) ^ 2 := Nat.pow_le_pow_left (hB_le x) 2
          _ = 25 ^ 2 * (L x + 1) ^ 2 := mul_pow _ _ _
          _ ≤ 25 ^ (max c 3) * (L x + 1) ^ (max c 3) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
              (Nat.pow_le_pow_right (by omega) (by omega))
      have hR_le : R x ≤ (C + FM (α x.graph + chiInstParam x)) * 25 ^ (max c 3) *
          (L x + 1) ^ deg := by
        have h1L : (L x + 1) ^ (max c 3) ≤ (L x + 1) ^ deg :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hR0 : R x ≤ (C + FM (α x.graph + chiInstParam x)) *
            (25 ^ (max c 3) * (L x + 1) ^ (max c 3)) := by
          dsimp only [R]
          exact (Nat.add_le_add (Nat.mul_le_mul_left C hpow_2)
            (Nat.mul_le_mul_left (FM (α x.graph + chiInstParam x)) hpow_c)).trans_eq
              (add_mul C (FM (α x.graph + chiInstParam x)) _).symm
        exact hR0.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ h1L)
      have hL_pow : L x + 1 ≤ (L x + 1) ^ deg := Nat.le_self_pow (by omega) _
      have h25_pos : 1 ≤ 25 ^ (max c 3) := Nat.one_le_pow _ _ (by omega)
      have hB_deg : B x ≤ 25 * (L x + 1) ^ deg := by
        have := hB_le x; nlinarith
      have hcoeff : csn + csi + (C + FM (α x.graph + chiInstParam x)) * 25 ^ (max c 3) + 80 ≤
          Fout (α x.graph + chiInstParam x) := by
        dsimp only [Fout]
        have hFm1 : 1 ≤ FM (α x.graph + chiInstParam x) + 1 := Nat.succ_pos _
        have hP25_Fm : 1 ≤ 25 ^ (max c 3) * (FM (α x.graph + chiInstParam x) + 1) :=
          Nat.mul_pos h25_pos hFm1
        have hA : csn + csi + 80 ≤
            (csn + csi + 80) * (25 ^ (max c 3) * (FM (α x.graph + chiInstParam x) + 1)) :=
          Nat.le_mul_of_pos_right _ hP25_Fm
        have hB : (C + FM (α x.graph + chiInstParam x)) * 25 ^ (max c 3) ≤
            (C + 1) * 25 ^ (max c 3) * (FM (α x.graph + chiInstParam x) + 1) := by
          rw [mul_right_comm]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        nlinarith
      calc sn (L x) + L x + 1 + (si (L x) + B x) + R x + B x + (encNat (nIter x)).length +
            (encSearchState ((searchStep dec)^[nIter x] (x.graph, 0, false))).length
          ≤ csn * (L x + 1) ^ deg + (L x + 1) ^ deg + (csi * (L x + 1) ^ deg + 25 * (L x +
            1) ^ deg) +
              (C + FM (α x.graph + chiInstParam x)) * 25 ^ (max c 3) * (L x + 1) ^ deg +
              25 * (L x + 1) ^ deg + (L x + 1) ^ deg + 25 * (L x + 1) ^ deg := by omega
        _ = (csn + csi + (C + FM (α x.graph + chiInstParam x)) * 25 ^ (max c 3) + 77) *
              (L x + 1) ^ deg := by ring
        _ ≤ Fout (α x.graph + chiInstParam x) * (L x + 1) ^ deg :=
              Nat.mul_le_mul_right _ (by omega)
  -- Combine `hFPT_iter` with the two polynomial-time guards.
  have hacyc_fpt : ComputableInFPTTime (fun x : MixedColoringInstance ↦ x.graph.isAcyclicBool)
      encMixedColoringInstance encBool (fun x ↦ α x.graph + chiInstParam x) :=
    (MixedGraphInstance.computableInPolyTime_isAcyclicBool.comp (by fun_prop)).computableInFPTTime _
  have hbig_fpt : ComputableInFPTTime
      (fun x : MixedColoringInstance ↦ decide (x.graph.vertices.length ≤ cappedBudget x))
      encMixedColoringInstance encBool (fun x ↦ α x.graph + chiInstParam x) :=
    (ComputableInPolyTime.unary_le' (by fun_prop)
      computableInPolyTime_cappedBudget).computableInFPTTime _
  have hconst_true : ComputableInFPTTime (fun _ : MixedColoringInstance ↦ true)
      encMixedColoringInstance encBool (fun x ↦ α x.graph + chiInstParam x) :=
    (ComputableInPolyTime.const true).computableInFPTTime _
  have hconst_false : ComputableInFPTTime (fun _ : MixedColoringInstance ↦ false)
      encMixedColoringInstance encBool (fun x ↦ α x.graph + chiInstParam x) :=
    (ComputableInPolyTime.const false).computableInFPTTime _
  have hdec_eq : (fun x ↦ if x.graph.isAcyclicBool then
      if decide (x.graph.vertices.length ≤ cappedBudget x) then true
      else ((searchStep dec)^[nIter x] (x.graph, 0, false)).2.2 else false) =
      searchDecider dec := by
    funext x
    simp only [searchDecider, nIter]
    by_cases ha : x.graph.isAcyclicBool = true
    · simp only [ha, ↓reduceIte, Bool.true_and]
      by_cases hb : x.graph.vertices.length ≤ cappedBudget x
      · simp [hb]
      · have hlt : cappedBudget x < x.graph.vertices.length := by omega
        simp [hb, hlt]
    · have haf : x.graph.isAcyclicBool = false := Bool.eq_false_iff.mpr ha
      simp [haf]
  have hfpt_res : ComputableInFPTTime (searchDecider dec) encMixedColoringInstance encBool
      (fun x ↦ α x.graph + chiInstParam x) := by
    rw [← hdec_eq]
    exact hacyc_fpt.ite (hbig_fpt.ite hconst_true hFPT_iter) hconst_false
  exact mem_FPT_iff_computableInFPTTime.mpr
    ⟨searchDecider dec, hfpt_res, searchDecider_eq_true_iff dec hdec_iff⟩

end Papers.arxiv_2604_15274
