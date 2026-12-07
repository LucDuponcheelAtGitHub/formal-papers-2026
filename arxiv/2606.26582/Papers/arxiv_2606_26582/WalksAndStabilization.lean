module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26582.TransitiveReduction
public import Papers.arxiv_2606_26582.QuotientTimeStructure

/-!
# Bounded Walks, Countable Topological Sorting, and Stabilization Algorithms

Formalization of Section 4 (`\label{sec:finite}` corrected weak time-structure and unique quotient
transitive-reduction characterization), Section 5 (`\label{sec:countable_alg}` maximal chains on
interval-finite quotients and algorithmic construction), Section 6.2
(`cor_intervalFinite_countable_characterization`), and the Appendix bounded-walk-length maximal
walks, countable rational topological sorting, and finite-stage stabilization theorems from
Shravan Luckraz, "Time Structure in Infinite Extensive Games" (`arXiv:2606.26582v3`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Section 4: `finite_corrected_characterization`.
- Section 5.1 & Appendix (Maximal chains and bounded-walk-length minimal edges):
  `exists_maximal_covBy_chain_of_isIntervalFinite`,
  `SymQuot.exists_maximal_covBy_chain_of_isIntervalFinite`, `IsBoundedWalkLength`,
  `isAcyclic_of_isBoundedWalkLength`, `exists_maximal_arrowWalk_of_boundedWalkLength`,
  `minimalEdges`, `minimalEdges_le_of_reachable_iff`,
  `minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength`,
  `eq_minimalEdges_of_isDigraphTransitiveReduction_of_boundedWalkLength`,
  `existsUnique_isDigraphTransitiveReduction_of_boundedWalkLength`,
  `reachable_iSup_iff_exists`,
  `existsUnique_isDigraphTransitiveReduction_of_iSup_of_boundedWalkLength`,
  `adj_minimalEdges_iff_eventually_of_iSup`.
- Countable topological sorting & Section 6.2 corollary:
  `exists_rat_labeling_of_isAcyclic`, `SymQuot.exists_weakTimeStructure_of_isAcyclic_of_countable`,
  `SymQuot.exists_weakTimeStructure_of_countable_of_isAcyclic`,
  `SymQuot.cor_intervalFinite_countable_characterization`.
- Section 5.2 & Appendix stabilization algorithms:
  `reachBool`, `reachBool_zero`, `reachBool_succ`, `reachBool_card_iff_reachable`,
  `finiteCandidateReduction`, `finiteCandidateReduction_eq_minimalEdges`,
  `isBoundedWalkLength_card_of_finite_of_isAcyclic`,
  `finiteCandidateReduction_isDigraphTransitiveReduction`,
  `finiteCandidateReduction_quotient_eq_covBy`,
  `arcSet_finite_of_isDigraphTransitiveReduction_of_arcSet_finite`,
  `stabilization_of_iSup_of_finite_transitiveReduction`,
  `stabilization_finiteCandidateReduction_of_exhaustion`, `SymQuot.quotient_stabilization_of_iSup`.
-/

public section

namespace Papers.arxiv_2606_26582

open Function Relation

section FiniteCorrectedCharacterization

variable {V : Type*}

/-- **Theorem (Finite corrected characterization)** (Sec. 4): for a finite
digraph `D`, `D` admits a weak time structure if and only if the symmetric quotient `SymQuot D`
is acyclic and `SymQuot.strictRel D` admits a unique transitive reduction (which equals `CovBy` on
`SymQuot.partialOrder D hacyc` and lifts via `SymQuot.liftedCoverSubdigraph D`). -/
theorem finite_corrected_characterization [Finite V] (D : Digraph V) :
    (∃ f : V → ℝ, IsWeakTimeStructure D f) ↔
      SymQuot.IsAcyclic D ∧
        ∃! F : SymQuot D → SymQuot D → Prop, IsTransitiveReduction (SymQuot.strictRel D) F := by
  rw [exists_isWeakTimeStructure_iff_symQuot_isAcyclic]
  refine ⟨fun hacyc ↦ ⟨hacyc, ?_⟩, fun ⟨hacyc, _⟩ ↦ hacyc⟩
  have hfin : Finite (SymQuot D) :=
    Finite.of_surjective (SymQuot.mk D) (SymQuot.mk_surjective D)
  let _ := SymQuot.partialOrderOfIsAcyclic D hacyc
  have hTR := SymQuot.covBy_isTransitiveReduction_of_finite D hacyc
  exact ⟨(· ⋖ ·), hTR.1, hTR.2⟩

end FiniteCorrectedCharacterization

section BoundedWalkAndMaximalChains

variable {X V : Type*}

/-- Repaired Lemma 5.1 (interval-finite poset form): for any `x < y` in an interval-finite
partial order `X`, there exists a finite cover chain from `x` to `y` that is maximal among all
strictly increasing chains from `x` to `y` under subsequence inclusion (`List.Sublist`). -/
theorem exists_maximal_covBy_chain_of_isIntervalFinite [PartialOrder X]
    (hfin : IsIntervalFinite X) {x y : X} (hxy : x < y) :
    ∃ l : List X, l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (· ⋖ ·) ∧
      ∀ l' : List X, l'.IsChain (· < ·) → l'.head? = some x → l'.getLast? = some y →
        List.Sublist l l' → l = l' :=
  Order.exists_maximal_covBy_chain_of_isIntervalFinite hfin hxy.le

/-- **Lemma (Maximal chains on the quotient)** (Sec. 5.1, repaired under interval-finiteness):
when `SymQuot.IsAcyclic D` holds and the quotient partial order is interval-finite, for any
`SymQuot.le D x y` there exists a finite cover chain from `x` to `y` in `SymQuot D` maximal
among all strictly increasing quotient chains from `x` to `y` under `List.Sublist`. -/
theorem SymQuot.exists_maximal_covBy_chain_of_isIntervalFinite {D : Digraph V}
    (hacyc : SymQuot.IsAcyclic D)
    (hfin : @IsIntervalFinite (SymQuot D) (SymQuot.partialOrderOfIsAcyclic D hacyc))
    {x y : SymQuot D} (hxy : SymQuot.le D x y) :
    let _ := SymQuot.partialOrderOfIsAcyclic D hacyc
    ∃ l : List (SymQuot D), l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (· ⋖ ·) ∧
      ∀ l' : List (SymQuot D), l'.IsChain (· < ·) → l'.head? = some x → l'.getLast? = some y →
        List.Sublist l l' → l = l' := by
  let _ := SymQuot.partialOrderOfIsAcyclic D hacyc
  exact Order.exists_maximal_covBy_chain_of_isIntervalFinite hfin
    ((SymQuot.partialOrderOfIsAcyclic_le D hacyc x y).mpr hxy)

/-- A digraph `D` has walk length bounded by `L` if every directed walk in `D` has length at
most `L`. -/
abbrev IsBoundedWalkLength (D : Digraph V) (L : ℕ) : Prop :=
  Digraph.IsBoundedWalkLength D L

/-- Definitional expansion of `IsBoundedWalkLength`. -/
lemma isBoundedWalkLength_def (D : Digraph V) (L : ℕ) :
    IsBoundedWalkLength D L =
      ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length ≤ L :=
  Digraph.isBoundedWalkLength_def D L

/-- Characterization of `IsBoundedWalkLength`. -/
@[grind =]
lemma isBoundedWalkLength_iff {D : Digraph V} {L : ℕ} :
    IsBoundedWalkLength D L ↔
      ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length ≤ L :=
  Digraph.isBoundedWalkLength_iff

/-- Every digraph with uniformly bounded walk length is acyclic. -/
theorem isAcyclic_of_isBoundedWalkLength {D : Digraph V} {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) : D.IsAcyclic :=
  Digraph.isAcyclic_of_isBoundedWalkLength hbdd

/-- Repaired Appendix Lemma (Maximal walks under bounded walk length): if `D` has walk length
bounded by `L` and `Reachable D u v`, then there exists a walk `p` from `u` to `v` of maximum
length, maximal under vertex-subsequence inclusion, with no intermediate reachable vertex between
any consecutive endpoints of `p`. -/
theorem exists_maximal_arrowWalk_of_boundedWalkLength {D : Digraph V} {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) {u v : V} (huv : Reachable D u v) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom u v,
      (∀ q : TauCeti.ArrowWalk D.AdjHom u v, q.length ≤ p.length) ∧
      (∀ q : TauCeti.ArrowWalk D.AdjHom u v,
        List.Sublist p.vertices q.vertices → p.vertices = q.vertices) ∧
      (∀ a ∈ p.arrows,
        ¬ ∃ w : V, w ≠ a.1 ∧ w ≠ a.2.1 ∧ Reachable D a.1 w ∧ Reachable D w a.2.1) :=
  Digraph.exists_maximal_arrowWalk_of_boundedWalkLength hbdd huv

/-- The non-bypassable (minimal) arc subdigraph `minimalEdges D` of `D`, retaining arcs `(u, v)`
for which no intermediate vertex `w ≠ u, v` satisfies `Reachable D u w` and `Reachable D w v`. -/
abbrev minimalEdges (D : Digraph V) : Digraph V :=
  Digraph.minimalEdges D

/-- Definitional expansion of `minimalEdges`. -/
lemma minimalEdges_def (D : Digraph V) :
    minimalEdges D =
      ⟨fun u v ↦ D.Adj u v ∧
        ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧ Reachable D u w ∧ Reachable D w v⟩ :=
  Digraph.minimalEdges_def D

/-- Adjacency characterization for `minimalEdges`. -/
@[grind =]
lemma minimalEdges_adj (D : Digraph V) (u v : V) :
    (minimalEdges D).Adj u v ↔
      D.Adj u v ∧ ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧ Reachable D u w ∧ Reachable D w v :=
  Digraph.minimalEdges_adj D u v

/-- `minimalEdges D` is a spanning subdigraph of `D`. -/
lemma minimalEdges_le (D : Digraph V) : minimalEdges D ≤ D :=
  Digraph.minimalEdges_le D

/-- In any acyclic digraph `D`, every reachability-preserving subdigraph `H ≤ D` contains
`minimalEdges D`. -/
theorem minimalEdges_le_of_reachable_iff {D H : Digraph V} (hacyc : D.IsAcyclic) (hle : H ≤ D)
    (hreach : ∀ u v : V, Reachable H u v ↔ Reachable D u v) :
    minimalEdges D ≤ H :=
  Digraph.minimalEdges_le_of_reachable_iff hacyc hle hreach

/-- Under uniformly bounded walk length, `minimalEdges D` is a digraph transitive reduction of
`D`. -/
theorem minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength {D : Digraph V} {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) :
    IsDigraphTransitiveReduction D (minimalEdges D) :=
  Digraph.minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength hbdd

/-- Under uniformly bounded walk length, `minimalEdges D` is the unique digraph transitive
reduction of `D`. -/
theorem eq_minimalEdges_of_isDigraphTransitiveReduction_of_boundedWalkLength {D H : Digraph V}
    {L : ℕ} (hbdd : IsBoundedWalkLength D L) (hH : IsDigraphTransitiveReduction D H) :
    H = minimalEdges D :=
  Digraph.eq_minimalEdges_of_isDigraphTransitiveReduction_of_boundedWalkLength hbdd hH

/-- Uniqueness of digraph transitive reduction under bounded walk length. -/
theorem existsUnique_isDigraphTransitiveReduction_of_boundedWalkLength {D : Digraph V} {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) :
    ∃! H : Digraph V, IsDigraphTransitiveReduction D H :=
  Digraph.existsUnique_isDigraphTransitiveReduction_of_boundedWalkLength hbdd

/-- In an increasing exhaustion `⨆ n, D_seq n`, reachability in the supremum holds iff
reachability holds at some finite stage `n`. -/
theorem reachable_iSup_iff_exists (D_seq : ℕ → Digraph V)
    (hmono : ∀ n, D_seq n ≤ D_seq (n + 1)) {u v : V} :
    Reachable (⨆ n, D_seq n) u v ↔ ∃ n : ℕ, Reachable (D_seq n) u v :=
  Digraph.reachable_iSup_iff_exists D_seq hmono

/-- Finite approximation and limit uniqueness (Appendix Prop.): for an exhaustion
`D = ⨆ n, D_seq n` with walk lengths bounded by `L`, every stage `D_seq n` and the limit `D`
admit unique digraph transitive reductions, given by `minimalEdges`. -/
theorem existsUnique_isDigraphTransitiveReduction_of_iSup_of_boundedWalkLength {D : Digraph V}
    (D_seq : ℕ → Digraph V) (hsup : D = ⨆ n, D_seq n) {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) :
    (∀ n, ∃! H : Digraph V, IsDigraphTransitiveReduction (D_seq n) H) ∧
      (∃! H : Digraph V, IsDigraphTransitiveReduction D H) ∧
      IsDigraphTransitiveReduction D (minimalEdges D) :=
  Digraph.existsUnique_isDigraphTransitiveReduction_of_iSup_of_boundedWalkLength D_seq hsup hbdd

/-- Pointwise stabilization of finite-stage minimal edge sets along a monotone exhaustion
`D = ⨆ n, D_seq n` with bounded walk length. -/
theorem adj_minimalEdges_iff_eventually_of_iSup {D : Digraph V} (D_seq H_seq : ℕ → Digraph V)
    (hmono : ∀ n, D_seq n ≤ D_seq (n + 1)) (hsup : D = ⨆ n, D_seq n)
    (hTR : ∀ n, IsDigraphTransitiveReduction (D_seq n) (H_seq n))
    {L : ℕ} (hbdd : IsBoundedWalkLength D L) (u v : V) :
    (minimalEdges D).Adj u v ↔ ∃ N : ℕ, ∀ n ≥ N, (H_seq n).Adj u v :=
  Digraph.adj_minimalEdges_iff_eventually_of_iSup D_seq H_seq hmono hsup hTR hbdd u v

end BoundedWalkAndMaximalChains

section TopologicalSorting

variable {V : Type*}

/-- Topological sorting into `ℚ`: every countable acyclic digraph admits a strictly increasing
labeling `f : V → ℚ`. -/
theorem exists_rat_labeling_of_isAcyclic [Countable V] {D : Digraph V} (h : D.IsAcyclic) :
    ∃ f : V → ℚ, ∀ u v : V, D.Adj u v → f u < f v :=
  Digraph.exists_rat_labeling_of_isAcyclic h

namespace SymQuot

/-- Lifting theorem (Cor. 6.2): if `SymQuot D` is countable and `SymQuot.IsAcyclic D` holds, then
`D` admits a weak time structure `f : V → ℝ`. -/
theorem exists_weakTimeStructure_of_isAcyclic_of_countable (D : Digraph V)
    [Countable (SymQuot D)] (h : IsAcyclic D) :
    ∃ f : V → ℝ, IsWeakTimeStructure D f := by
  obtain ⟨g, hg⟩ := exists_rat_labeling_of_isAcyclic (isAcyclic_iff.mp h)
  refine ⟨fun u ↦ ((g (mk D u) : ℚ) : ℝ), ?_⟩
  rw [isWeakTimeStructure_iff]
  refine ⟨fun u v huv ↦ ?_, fun u v hne huv ↦ ?_⟩
  · by_cases heq : mk D u = mk D v
    · rw [heq]
    · exact (Rat.cast_lt.mpr (hg _ _ (toDigraph_adj.mpr (strictRel_of_adj heq huv)))).le
  · exact Rat.cast_lt.mpr (hg _ _ (toDigraph_adj.mpr (strictRel_of_adj hne huv)))

/-- Lifting theorem for countable vertex types: if `V` is countable and `SymQuot.IsAcyclic D`,
then `D` admits a weak time structure `f : V → ℝ`. -/
theorem exists_weakTimeStructure_of_countable_of_isAcyclic [Countable V] {D : Digraph V}
    (h : IsAcyclic D) :
    ∃ f : V → ℝ, IsWeakTimeStructure D f :=
  let _ : Countable (SymQuot D) := (mk_surjective D).countable
  exists_weakTimeStructure_of_isAcyclic_of_countable D h

/-- Corollary 6.2 (forward direction): if `SymQuot D` is countable, `SymQuot.IsAcyclic D` holds,
and the quotient partial order is interval-finite, then the transitive reduction of
`SymQuot.strictRel D` exists, is unique, equals `CovBy`, and `D` admits a weak time structure. -/
theorem cor_intervalFinite_countable_characterization (D : Digraph V)
    [Countable (SymQuot D)] (hacyc : IsAcyclic D)
    (hfin : @IsIntervalFinite (SymQuot D) (partialOrderOfIsAcyclic D hacyc)) :
    (IsTransitiveReduction (strictRel D)
        (@CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT) ∧
      ∀ F : SymQuot D → SymQuot D → Prop,
        IsTransitiveReduction (strictRel D) F →
          F = @CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT) ∧
      ∃ f : V → ℝ, IsWeakTimeStructure D f :=
  ⟨covBy_isTransitiveReduction_of_isIntervalFinite hacyc hfin,
    exists_weakTimeStructure_of_isAcyclic_of_countable D hacyc⟩

end SymQuot

end TopologicalSorting

section AlgorithmAndStabilization

variable {V : Type*}

/-- Computable bounded-step Boolean reachability in a finite digraph `D`. -/
abbrev reachBool [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] :
    ℕ → V → V → Bool :=
  Digraph.reachBool D

/-- Base case `k = 0` for `reachBool`. -/
lemma reachBool_zero [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (u v : V) : reachBool D 0 u v = decide (u = v) :=
  Digraph.reachBool_zero D u v

/-- Recursive step for `reachBool`. -/
lemma reachBool_succ [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) (u v : V) :
    reachBool D (k + 1) u v =
      (reachBool D k u v || decide (∃ z : V, reachBool D k u z = true ∧ D.Adj z v)) :=
  Digraph.reachBool_succ D k u v

/-- Computable reachability equivalence: `reachBool D (Fintype.card V) u v = true` iff
`Reachable D u v`. -/
theorem reachBool_card_iff_reachable [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (u v : V) :
    reachBool D (Fintype.card V) u v = true ↔ Reachable D u v :=
  Digraph.reachBool_card_iff_reachable D u v

/-- Computable transitive-reduction candidate digraph on a finite vertex type, retaining edges
`(u, v)` of `D` with no intermediate reachable vertex `w ≠ u, v`. -/
abbrev finiteCandidateReduction [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Digraph V :=
  Digraph.finiteCandidateReduction D

/-- Definitional expansion of `finiteCandidateReduction`. -/
lemma finiteCandidateReduction_def [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    finiteCandidateReduction D =
      ⟨fun u v ↦ D.Adj u v ∧
        ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧
          reachBool D (Fintype.card V) u w = true ∧
          reachBool D (Fintype.card V) w v = true⟩ :=
  Digraph.finiteCandidateReduction_def D

/-- Adjacency characterization for `finiteCandidateReduction`. -/
@[grind =]
lemma finiteCandidateReduction_adj [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (u v : V) :
    (finiteCandidateReduction D).Adj u v ↔
      D.Adj u v ∧
        ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧
          reachBool D (Fintype.card V) u w = true ∧
          reachBool D (Fintype.card V) w v = true :=
  Digraph.finiteCandidateReduction_adj D u v

/-- Computable decidability instance for adjacency in `finiteCandidateReduction D`. -/
instance instDecidableRelFiniteCandidateReduction [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel (finiteCandidateReduction D).Adj :=
  Digraph.instDecidableRelFiniteCandidateReduction D

/-- The computable candidate `finiteCandidateReduction D` coincides identically with
`minimalEdges D`. -/
theorem finiteCandidateReduction_eq_minimalEdges [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    finiteCandidateReduction D = minimalEdges D :=
  Digraph.finiteCandidateReduction_eq_minimalEdges D

/-- Every walk in a finite acyclic digraph has length at most `Fintype.card V`. -/
theorem isBoundedWalkLength_card_of_finite_of_isAcyclic [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) :
    IsBoundedWalkLength D (Fintype.card V) :=
  Digraph.isBoundedWalkLength_card_of_finite_of_isAcyclic hacyc

/-- Finite algorithm correctness (Sec. 5.2 & App.): for any finite acyclic digraph `D`,
`finiteCandidateReduction D` is the unique digraph transitive reduction of `D`. -/
theorem finiteCandidateReduction_isDigraphTransitiveReduction [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hacyc : D.IsAcyclic) :
    IsDigraphTransitiveReduction D (finiteCandidateReduction D) ∧
      ∀ H : Digraph V, IsDigraphTransitiveReduction D H → H = finiteCandidateReduction D :=
  Digraph.finiteCandidateReduction_isDigraphTransitiveReduction hacyc

/-- Quotient finite algorithm correctness (Sec. 5.2): when `SymQuot D` is finite and
`SymQuot.IsAcyclic D` holds, `finiteCandidateReduction (SymQuot.toDigraph D)` coincides with the
cover relation `CovBy` on the quotient partial order. -/
theorem finiteCandidateReduction_quotient_eq_covBy (D : Digraph V) [Fintype (SymQuot D)]
    [DecidableEq (SymQuot D)] [DecidableRel (SymQuot.toDigraph D).Adj]
    (hacyc : SymQuot.IsAcyclic D) (x y : SymQuot D) :
    (finiteCandidateReduction (SymQuot.toDigraph D)).Adj x y ↔
      @CovBy (SymQuot D) (SymQuot.partialOrderOfIsAcyclic D hacyc).toLT x y := by
  let _ := SymQuot.partialOrderOfIsAcyclic D hacyc
  rw [finiteCandidateReduction_eq_minimalEdges, minimalEdges_adj, SymQuot.toDigraph_adj]
  have hreach_iff :
      ∀ a b : SymQuot D, Reachable (SymQuot.toDigraph D) a b ↔ SymQuot.le D a b := by
    intro a b
    rw [reachable_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => exact SymQuot.le_refl D a
      | tail _ hbc ih =>
        exact SymQuot.le_trans ih (SymQuot.strictRel_iff.mp (SymQuot.toDigraph_adj.mp hbc)).1
    · rcases eq_or_ne a b with rfl | hne
      · exact ReflTransGen.refl
      · exact ReflTransGen.single
          (SymQuot.toDigraph_adj.mpr (SymQuot.strictRel_iff.mpr ⟨h, hne⟩))
  simp only [hreach_iff]
  change (SymQuot.strictRel D x y ∧
      ¬ ∃ z, z ≠ x ∧ z ≠ y ∧ SymQuot.le D x z ∧ SymQuot.le D z y) ↔ x ⋖ y
  rw [CovBy]
  constructor
  · rintro ⟨hxy, hnot⟩
    refine ⟨(SymQuot.partialOrderOfIsAcyclic_lt D hacyc x y).mpr hxy, fun z hxz hzy ↦ ?_⟩
    rw [SymQuot.partialOrderOfIsAcyclic_lt, SymQuot.strictRel_iff] at hxz hzy
    exact hnot ⟨z, hxz.2.symm, hzy.2, hxz.1, hzy.1⟩
  · intro hcov
    refine ⟨(SymQuot.partialOrderOfIsAcyclic_lt D hacyc x y).mp hcov.1,
      fun ⟨z, hzx, hzy, hxz, hzy_le⟩ ↦ ?_⟩
    exact hcov.2
      ((SymQuot.partialOrderOfIsAcyclic_lt D hacyc x z).mpr
        (SymQuot.strictRel_iff.mpr ⟨hxz, hzx.symm⟩))
      ((SymQuot.partialOrderOfIsAcyclic_lt D hacyc z y).mpr
        (SymQuot.strictRel_iff.mpr ⟨hzy_le, hzy⟩))

/-- If an acyclic digraph `D` admits a digraph transitive reduction `H` with finite arc set, then
`D.arcSet` itself is finite, `D` has uniformly bounded walk length, and `H = minimalEdges D`. -/
theorem arcSet_finite_of_isDigraphTransitiveReduction_of_arcSet_finite
    {D H : Digraph V} (hacyc : D.IsAcyclic) (hTR : IsDigraphTransitiveReduction D H)
    (hfin : H.arcSet.Finite) :
    D.arcSet.Finite ∧ H = minimalEdges D :=
  Digraph.arcSet_finite_of_isDigraphTransitiveReduction_of_arcSet_finite hacyc hTR hfin

/-- Stabilization on monotone exhaustions (Sec. 5.2 & App.): if `D` is acyclic and admits a
digraph transitive reduction `H` with finite arc set, then any increasing exhaustion
`D_seq n ↑ D` stabilizes to `D` and `minimalEdges (D_seq n) = H` for all sufficiently large `n`.
-/
theorem stabilization_of_iSup_of_finite_transitiveReduction {D H : Digraph V}
    (D_seq : ℕ → Digraph V) (hmono : ∀ n, D_seq n ≤ D_seq (n + 1)) (hsup : D = ⨆ n, D_seq n)
    (hacyc : D.IsAcyclic) (hTR : IsDigraphTransitiveReduction D H) (hfin : H.arcSet.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, D_seq n = D ∧ minimalEdges (D_seq n) = H :=
  Digraph.stabilization_of_iSup_of_finite_transitiveReduction D_seq hmono hsup hacyc hTR hfin

/-- Computable finite-stage candidate stabilization along an increasing exhaustion
`V_seq n ↑ univ` of finite vertex subsets when `D` is acyclic and has a finite digraph
transitive reduction `H`. -/
theorem stabilization_finiteCandidateReduction_of_exhaustion [DecidableEq V]
    {D H : Digraph V} [DecidableRel D.Adj] (V_seq : ℕ → Finset V)
    (hmono : Monotone V_seq) (hcov : (⋃ n, (V_seq n : Set V)) = Set.univ)
    (hacyc : D.IsAcyclic) (hTR : IsDigraphTransitiveReduction D H) (hfin : H.arcSet.Finite) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ u v : V_seq n,
        @Digraph.Adj (V_seq n)
          (@finiteCandidateReduction (V_seq n) _ _ (D.induce (V_seq n : Set V))
            (fun a b ↦ decidable_of_iff (D.Adj a.1 b.1) Digraph.induce_adj.symm)) u v ↔
          (minimalEdges D).Adj u.1 v.1) ∧
      (∀ u v : V, (u ∉ V_seq n ∨ v ∉ V_seq n) → ¬ (minimalEdges D).Adj u v) :=
  Digraph.stabilization_finiteCandidateReduction_of_exhaustion V_seq hmono hcov hacyc hTR hfin

namespace SymQuot

/-- Quotient stabilization (Sec. 5.2): if `SymQuot.IsAcyclic D` holds and `SymQuot.strictRel D`
admits a finite transitive reduction `F`, then any monotone quotient exhaustion
`Q_seq n ↑ SymQuot.toDigraph D` stabilizes to `SymQuot.toDigraph D` and its minimal edge
relation stabilizes to `CovBy`. -/
theorem quotient_stabilization_of_iSup {D : Digraph V}
    (hacyc : IsAcyclic D) (Q_seq : ℕ → Digraph (SymQuot D))
    (hmono : ∀ n, Q_seq n ≤ Q_seq (n + 1)) (hsup : toDigraph D = ⨆ n, Q_seq n)
    {F : SymQuot D → SymQuot D → Prop} (hTR : IsTransitiveReduction (strictRel D) F)
    (hfin : {p : SymQuot D × SymQuot D | F p.1 p.2}.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, Q_seq n = toDigraph D ∧
      (minimalEdges (Q_seq n)).Adj =
        @CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT := by
  let _ := partialOrderOfIsAcyclic D hacyc
  have hlt : (· < · : SymQuot D → SymQuot D → Prop) = strictRel D :=
    funext fun a ↦ funext fun b ↦ propext (partialOrderOfIsAcyclic_lt D hacyc a b)
  have heq_cov : F = (· ⋖ ·) := eq_covBy_of_isTransitiveReduction (hlt ▸ hTR)
  have hcov_tr : TransGen (· ⋖ · : SymQuot D → SymQuot D → Prop) = strictRel D :=
    heq_cov ▸ (isTransitiveReduction_iff.mp hTR).1
  let C_dig : Digraph (SymQuot D) := ⟨(· ⋖ ·)⟩
  have hCD : C_dig ≤ toDigraph D := fun a b hab ↦
    toDigraph_adj.mpr (hcov_tr ▸ TransGen.single hab)
  have hreach_C : ∀ a b : SymQuot D, Reachable C_dig a b ↔ Reachable (toDigraph D) a b := by
    intro a b
    refine ⟨Digraph.Reachable.mono hCD, fun hab ↦ ?_⟩
    rw [reachable_iff] at hab ⊢
    induction hab with
    | refl => exact ReflTransGen.refl
    | @tail x y _ hxy ih =>
      exact ih.trans (hcov_tr ▸ (toDigraph_adj.mp hxy) : TransGen (· ⋖ ·) x y).to_reflTransGen
  have hle_of_refl : ∀ {x y : SymQuot D}, ReflTransGen C_dig.Adj x y → x ≤ y := by
    intro x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail _ hcd ih => exact ih.trans hcd.le
  have hC_TR : IsDigraphTransitiveReduction (toDigraph D) C_dig := by
    rw [isDigraphTransitiveReduction_iff]
    refine ⟨hCD, hreach_C, fun H' hH' hreach' ↦ le_antisymm hH' fun a b hab ↦ ?_⟩
    have hr' := (hreach' a b).mpr (Reachable.single (hCD hab))
    rcases ReflTransGen.cases_head (reachable_iff.mp hr') with rfl | ⟨z, haz, hzb⟩
    · exact (hab.ne rfl).elim
    · have hza : a ⋖ z := hH' haz
      rcases eq_or_lt_of_le (hle_of_refl (ReflTransGen.mono hH' _ _ hzb)) with rfl | hlt
      · exact haz
      · exact (hab.2 hza.lt hlt).elim
  have hCfin : C_dig.arcSet.Finite := by
    convert hfin using 1
    ext ⟨a, b⟩
    simp [C_dig, heq_cov]
  obtain ⟨N, hN⟩ :=
    Digraph.stabilization_of_iSup_of_finite_transitiveReduction
      Q_seq hmono hsup (isAcyclic_iff.mp hacyc) hC_TR hCfin
  exact ⟨N, fun n hn ↦ ⟨(hN n hn).1, congrArg Digraph.Adj (hN n hn).2⟩⟩

end SymQuot

end AlgorithmAndStabilization

section NonVacuityWitnesses

/-- Sample digraph on `Fin 3` with a bidirectional cycle `{0, 1}` reaching `2`, used as a
non-vacuous witness with a non-trivial acyclic symmetric quotient and no strong time structure. -/
def sampleQuotDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)

/-- Definitional expansion of `sampleQuotDigraph`. -/
lemma sampleQuotDigraph_def : sampleQuotDigraph = ⟨fun u v : Fin 3 ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)⟩ := by
  unfold sampleQuotDigraph; rfl

/-- Adjacency characterization for `sampleQuotDigraph`. -/
@[simp, grind =]
lemma sampleQuotDigraph_adj_iff (u v : Fin 3) : sampleQuotDigraph.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
  unfold sampleQuotDigraph; rfl

/-- Transitive triangle digraph `0 < 1 < 2` on `Fin 3` (`u < v`), used as a non-vacuous witness
whose digraph transitive reduction `minimalEdges` is strictly proper and non-empty. -/
def sampleTransTriangle : Digraph (Fin 3) where
  Adj u v := u < v

/-- Definitional expansion of `sampleTransTriangle`. -/
lemma sampleTransTriangle_def : sampleTransTriangle = ⟨fun u v : Fin 3 ↦ u < v⟩ := by
  unfold sampleTransTriangle; rfl

/-- Adjacency characterization for `sampleTransTriangle`. -/
@[simp, grind =]
lemma sampleTransTriangle_adj_iff (u v : Fin 3) : sampleTransTriangle.Adj u v ↔ u < v := by
  unfold sampleTransTriangle; rfl

private lemma sampleTransTriangle_le_of_reachable {u v : Fin 3}
    (h : Reachable sampleTransTriangle u v) : u ≤ v := by
  rw [reachable_iff] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (le_of_lt ((sampleTransTriangle_adj_iff _ _).mp hbc))

/-- Unconditional joint-hypothesis witness on `Fin 3` inhabiting `SymQuot.IsAcyclic`, existence of a
weak time structure without a strong time structure, `¬ ContainsRedundantInfo`, and the minimal
class-level cover lifting on a non-trivial quotient. -/
theorem nonvacuous_quotient_characterizations :
    Nontrivial (SymQuot sampleQuotDigraph) ∧
      SymQuot.IsAcyclic sampleQuotDigraph ∧
      (∃ f : Fin 3 → ℝ, IsWeakTimeStructure sampleQuotDigraph f) ∧
      (¬ ∃ f : Fin 3 → ℝ, IsStrongTimeStructure sampleQuotDigraph f) ∧
      ¬ ContainsRedundantInfo sampleQuotDigraph ∧
      ∃ H : Digraph (Fin 3),
        H ≤ sampleQuotDigraph ∧
        H.IsAcyclic ∧
        SymQuot.projDigraph sampleQuotDigraph H = SymQuot.coverDigraph sampleQuotDigraph := by
  let f₀ : Fin 3 → ℝ := fun u ↦ if u = 2 then 1 else 0
  have h01 : sampleQuotDigraph.Adj 0 1 := by simp
  have h10 : sampleQuotDigraph.Adj 1 0 := by simp
  have hmk01 : SymQuot.mk sampleQuotDigraph 0 = SymQuot.mk sampleQuotDigraph 1 :=
    SymQuot.sound (symRel_of_adj_symm h01 h10)
  have hf₀ : IsWeakTimeStructure sampleQuotDigraph f₀ := by
    rw [isWeakTimeStructure_iff]
    refine ⟨fun u v huv ↦ ?_, fun u v hne huv ↦ ?_⟩
    · rcases (sampleQuotDigraph_adj_iff u v).mp huv with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [f₀]
    · rcases (sampleQuotDigraph_adj_iff u v).mp huv with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hne hmk01).elim
      · exact (hne hmk01.symm).elim
      · norm_num [f₀]
      · norm_num [f₀]
  have hacyc : SymQuot.IsAcyclic sampleQuotDigraph :=
    ((finite_corrected_characterization sampleQuotDigraph).mp ⟨f₀, hf₀⟩).1
  have hnontriv : Nontrivial (SymQuot sampleQuotDigraph) :=
    ⟨⟨SymQuot.mk _ 0, SymQuot.mk _ 2, fun heq ↦ by
      have hval := hf₀.eq_of_symRel (SymQuot.mk_eq_mk_iff.mp heq); norm_num [f₀] at hval⟩⟩
  have hnostrong : ¬ ∃ f : Fin 3 → ℝ, IsStrongTimeStructure sampleQuotDigraph f :=
    fun ⟨f, hf⟩ ↦ lt_asymm ((isStrongTimeStructure_iff.mp hf) h01)
      ((isStrongTimeStructure_iff.mp hf) h10)
  have _ : Finite (SymQuot sampleQuotDigraph) :=
    Finite.of_surjective _ (SymQuot.mk_surjective sampleQuotDigraph)
  have hnored := (not_containsRedundantInfo_iff_of_finite sampleQuotDigraph).mpr hacyc
  obtain ⟨H, hHle, hHacyc, hHproj, _⟩ := exists_minimal_classLevel_subdigraph hacyc
  exact ⟨hnontriv, hacyc, ⟨f₀, hf₀⟩, hnostrong, hnored, H, hHle, hHacyc, hHproj⟩

/-- Unconditional joint-hypothesis witness on `Fin 3` inhabiting acyclicity, bounded walk length,
strictly proper non-empty digraph transitive reduction `minimalEdges`, and finite-stage
stabilization along a constant exhaustion. -/
theorem nonvacuous_boundedWalk_and_stabilization :
    sampleTransTriangle.IsAcyclic ∧
      IsBoundedWalkLength sampleTransTriangle 3 ∧
      IsDigraphTransitiveReduction sampleTransTriangle (minimalEdges sampleTransTriangle) ∧
      minimalEdges sampleTransTriangle ≠ sampleTransTriangle ∧
      minimalEdges sampleTransTriangle ≠ ⊥ ∧
      ∃ N : ℕ, ∀ n ≥ N,
        (fun _ : ℕ ↦ sampleTransTriangle) n = sampleTransTriangle ∧
        minimalEdges ((fun _ : ℕ ↦ sampleTransTriangle) n) = minimalEdges sampleTransTriangle := by
  have hacyc : sampleTransTriangle.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 3), fun _ _ h ↦ h⟩
  have hbdd := isBoundedWalkLength_card_of_finite_of_isAcyclic hacyc
  have hTR := minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength hbdd
  have hne_top : minimalEdges sampleTransTriangle ≠ sampleTransTriangle := fun heq ↦ by
    have hadj : (minimalEdges sampleTransTriangle).Adj 0 2 := by
      rw [heq]; exact (sampleTransTriangle_adj_iff 0 2).mpr (by decide)
    exact ((minimalEdges_adj sampleTransTriangle 0 2).mp hadj).2
      ⟨1, by decide, by decide,
        Reachable.single ((sampleTransTriangle_adj_iff 0 1).mpr (by decide)),
        Reachable.single ((sampleTransTriangle_adj_iff 1 2).mpr (by decide))⟩
  have hne_bot : minimalEdges sampleTransTriangle ≠ ⊥ := fun heq ↦ by
    have hadj : (minimalEdges sampleTransTriangle).Adj 0 1 :=
      (minimalEdges_adj sampleTransTriangle 0 1).mpr
        ⟨(sampleTransTriangle_adj_iff 0 1).mpr (by decide), fun ⟨w, hw0, hw1, h0w, hw1r⟩ ↦ by
          have := sampleTransTriangle_le_of_reachable h0w
          have := sampleTransTriangle_le_of_reachable hw1r
          fin_cases w <;> simp_all⟩
    rw [heq] at hadj; exact hadj
  have hstab := stabilization_of_iSup_of_finite_transitiveReduction
    (fun _ : ℕ ↦ sampleTransTriangle) (fun _ ↦ le_rfl) iSup_const.symm hacyc hTR (Set.toFinite _)
  exact ⟨hacyc, hbdd, hTR, hne_top, hne_bot, hstab⟩

end NonVacuityWitnesses

end Papers.arxiv_2606_26582
