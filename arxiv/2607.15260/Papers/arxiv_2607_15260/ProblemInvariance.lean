module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prantar Ghosh, Sahil Kuchlous, Shravan
   Mehra, Sagnik Mukhopadhyay, "The Power of the Score Sequence of a Tournament",
   arXiv:2607.15260v1, https://arxiv.org/abs/2607.15260v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2607_15260.Defs
public import Papers.arxiv_2607_15260.Problems
public import Papers.arxiv_2607_15260.SublinearModels
import Batteries.Tactic.Lint
import Papers.arxiv_2607_15260.Characterization
import Papers.arxiv_2607_15260.Reconstruction

/-!
# Cycle-Reversal Invariance and Sublinear Upper Bounds for Digraph Problems

This module proves cycle-reversal invariance for all nine classical digraph problems defined in
`Papers.arxiv_2607_15260.Problems` (Section 2.3, `sec:probs` of Prantar Ghosh, Sahil Kuchlous,
Shravan Mehra, and Sagnik Mukhopadhyay, *The Power of the Score Sequence of a Tournament*,
`arXiv:2607.15260v1`), and combines these invariance theorems with `SublinearModels` and
`Reconstruction` to establish **Corollary 1.6** (`cor:quadcutq`) and the upper bounds of
**Corollary 1.4** (`cor:algs`).

## Main definitions

* `topologicalSortOpt`, `tournamentOptOrdering`: cycle-reversal-invariant canonical functions
  returning a topological ordering (when acyclic) and the indegree-sorted ordering on tournaments.
* `quadCutQueryStMinCutAlg`, `quadCutQueryGlobalMinCutAlg`: `O(n²)` directed cut-query algorithms
  for directed `s,t`-minimum cut and global minimum cut (**Corollary 1.6**).
* `HasTournamentSublinearUpper`: bundled deterministic `O(n log n)`-bit streaming, `n`-query
  directed cut-query, and `O(n log n)`-bit one-way communication upper-bound certificate.

## Main results

* Cycle-reversal invariance for all nine problems: `stReachable_cycleReversalInvariant`,
  `isStronglyConnected_cycleReversalInvariant`, `sccPartition_cycleReversalInvariant`,
  `isAcyclic_cycleReversalInvariant`, `topologicalSortOpt_cycleReversalInvariant`,
  `stMinCut_cycleReversalInvariant`, `globalMinCut_cycleReversalInvariant`,
  `cutwidth_cycleReversalInvariant`, `olaValue_cycleReversalInvariant`,
  `tournamentOptOrdering_cycleReversalInvariant`.
* `cor_quadcutq_stMinCut`, `cor_quadcutq_globalMinCut`: **Corollary 1.6** (`cor:quadcutq`),
  solving directed `s,t`-minimum cut and global minimum cut in at most `2 * n + 2 * n²` directed
  cut queries with polynomial-time post-processing (`edmondsKarpDense`).
* `cor_algs_upper_bundle`, `cor_algs_upper_cutQuery_and_comm`: upper bounds of **Corollary 1.4**
  (`cor:algs`) for all nine problems (including value and ordering versions of cutwidth and OLA) in
  the streaming, cut-query, and one-way communication models.
-/

public section

namespace Papers.arxiv_2607_15260

open Finset
open Cslib Cslib.Query Cslib.Streaming

section CycleReversalInvariance

variable {n : ℕ}

private theorem reverseArcs_invol {V : Type*} [DecidableEq V] (R : Finset (V × V)) :
    reverseArcs (reverseArcs R) = R := by
  ext ⟨u, v⟩
  simp [mem_reverseArcs]

private theorem mem_cycleArcs_iff_getElem {V : Type*} (a : V) (l : List V) (u v : V) :
    (u, v) ∈ cycleArcs (a :: l) ↔
      ∃ (i : ℕ) (hi : i < (a :: l).length),
        (a :: l)[i]'hi = u ∧
        (a :: l)[(i + 1) % (a :: l).length]'(Nat.mod_lt _ (by simp)) = v := by
  rw [cycleArcs_cons, List.mem_iff_getElem]
  have hlen : ((a :: l).zip (l ++ [a])).length = (a :: l).length := by simp
  constructor
  · rintro ⟨i, hi, hpair⟩
    have hi' : i < (a :: l).length := hlen ▸ hi
    refine ⟨i, hi', ?_, ?_⟩
    · simpa [List.getElem_zip] using congrArg Prod.fst hpair
    · have h2 : (l ++ [a])[i]'(by simp at hi' ⊢; omega) = v := by
        simpa [List.getElem_zip] using congrArg Prod.snd hpair
      rw [← h2]
      by_cases hil : i < l.length
      · have hmod : (i + 1) % (a :: l).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hmod, List.getElem_append_left hil, List.getElem_cons_succ]
      · have hieq : i = l.length := by simp at hi'; omega
        simp [hieq]
  · rintro ⟨i, hi, hu, hv⟩
    refine ⟨i, by rw [hlen]; exact hi, ?_⟩
    simp only [List.getElem_zip, Prod.mk.injEq]
    refine ⟨hu, ?_⟩
    rw [← hv]
    by_cases hil : i < l.length
    · have hmod : (i + 1) % (a :: l).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
      simp only [hmod, List.getElem_append_left hil, List.getElem_cons_succ]
    · have hieq : i = l.length := by simp at hi; omega
      simp [hieq]

private theorem mem_cycleArcs_reverse_path {G' : Digraph (Fin n)} {c : List (Fin n)}
    (hc_len : 2 ≤ c.length)
    (hrev_adj : ∀ e ∈ cycleArcs c, G'.Adj e.2 e.1)
    {u v : Fin n} (huv : (u, v) ∈ cycleArcs c) :
    Relation.ReflTransGen G'.Adj u v := by
  cases c with
  | nil => simp at hc_len
  | cons a l =>
    have hstep : ∀ i : ℕ, (hi : i < (a :: l).length) →
        G'.Adj ((a :: l)[(i + 1) % (a :: l).length]'(Nat.mod_lt _ (by simp))) ((a :: l)[i]'hi) := by
      intro i hi
      exact hrev_adj _ ((mem_cycleArcs_iff_getElem a l _ _).mpr ⟨i, hi, rfl, rfl⟩)
    have hback : ∀ d i : ℕ, (hi : i < (a :: l).length) →
        Relation.ReflTransGen G'.Adj
          ((a :: l)[(i + d) % (a :: l).length]'(Nat.mod_lt _ (by simp))) ((a :: l)[i]'hi) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have h0 : (i + 0) % (a :: l).length = i := by
          rw [Nat.add_zero]
          exact Nat.mod_eq_of_lt hi
        simp only [h0]
        exact .refl
      | succ d ih =>
        intro i hi
        have h1 := hstep ((i + d) % (a :: l).length) (Nat.mod_lt _ (by simp))
        have hmod : ((i + d) % (a :: l).length + 1) % (a :: l).length =
            (i + (d + 1)) % (a :: l).length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have h1' : G'.Adj
            ((a :: l)[(i + (d + 1)) % (a :: l).length]'(Nat.mod_lt _ (by simp)))
            ((a :: l)[(i + d) % (a :: l).length]'(Nat.mod_lt _ (by simp))) := by
          convert h1 using 2
          exact hmod.symm
        exact Relation.ReflTransGen.head h1' (ih i hi)
    rcases (mem_cycleArcs_iff_getElem a l u v).mp huv with ⟨i, hi_len, rfl, rfl⟩
    have hfull := hback ((a :: l).length - 1) ((i + 1) % (a :: l).length)
      (Nat.mod_lt _ (by simp))
    have hwrap : ((i + 1) % (a :: l).length + ((a :: l).length - 1)) % (a :: l).length = i := by
      calc ((i + 1) % (a :: l).length + ((a :: l).length - 1)) % (a :: l).length
          = ((i + 1) + ((a :: l).length - 1)) % (a :: l).length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (i + (a :: l).length) % (a :: l).length := by congr 1; omega
        _ = i % (a :: l).length := Nat.add_mod_right i _
        _ = i := Nat.mod_eq_of_lt hi_len
    convert hfull using 2
    exact hwrap.symm

private theorem stReachable_of_reversesCycle {G₁ G₂ : Digraph (Fin n)}
    (hrev : ReversesCycle G₁ G₂) {u v : Fin n} (h : stReachable G₁ u v) :
    stReachable G₂ u v := by
  rcases reversesCycle_iff.mp hrev with ⟨d₁, d₂, c, hc, harc⟩
  have hrev_adj : ∀ e ∈ cycleArcs c, G₂.Adj e.2 e.1 := by
    intro e he
    have hmem : (e.2, e.1) ∈ arcFinset G₂ := by
      rw [harc.arcFinset_eq]
      exact mem_union_right _ (mem_reverseArcs.mpr (List.mem_toFinset.mpr he))
    exact mem_arcFinset.mp hmem
  have hedge : ∀ a b : Fin n, G₁.Adj a b → Relation.ReflTransGen G₂.Adj a b := by
    intro a b hab
    by_cases hmem : (a, b) ∈ cycleArcs c
    · exact mem_cycleArcs_reverse_path hc.two_le_length hrev_adj hmem
    · have hmem2 : (a, b) ∈ arcFinset G₂ := by
        rw [harc.arcFinset_eq]
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_arcFinset.mpr hab, by simp [hmem]⟩)
      exact Relation.ReflTransGen.single (mem_arcFinset.mp hmem2)
  rw [stReachable_iff] at h ⊢
  exact h.trans_induction_on
    (fun _ => Relation.ReflTransGen.refl)
    (fun hab => hedge _ _ hab)
    (fun _ _ ih1 ih2 => ih1.trans ih2)

private theorem reversesCycle_symm_local {G₁ G₂ : Digraph (Fin n)}
    (hrev : ReversesCycle G₁ G₂) : ReversesCycle G₂ G₁ := by
  rcases reversesCycle_iff.mp hrev with ⟨d₁, d₂, c, hc, harc⟩
  have hR_rev : (cycleArcs c.reverse).toFinset = reverseArcs (cycleArcs c).toFinset := by
    ext ⟨u, v⟩
    simp only [List.mem_toFinset, mem_reverseArcs]
    cases c with
    | nil => simp [cycleArcs_nil]
    | cons a l =>
      have hlen : 2 ≤ (a :: l).length := hc.two_le_length
      have hrev_ne : (a :: l).reverse ≠ [] := by simp
      obtain ⟨b, r, hrev_eq⟩ := List.exists_cons_of_ne_nil hrev_ne
      rw [hrev_eq, mem_cycleArcs_iff_getElem, mem_cycleArcs_iff_getElem]
      set m := (a :: l).length
      have hblen : (b :: r).length = m := by rw [← hrev_eq, List.length_reverse]
      have hbget : ∀ (k : ℕ) (hk : k < (b :: r).length),
          (b :: r)[k]'hk = (a :: l)[m - 1 - k]'(by omega) := by
        intro k hk
        have h1 : (b :: r)[k]'hk = (a :: l).reverse[k]'(by rw [hrev_eq]; exact hk) := by
          simp [hrev_eq]
        rw [h1, List.getElem_reverse]
      constructor
      · rintro ⟨i, hi, hu, hv⟩
        rw [hbget] at hu
        rw [hbget] at hv
        let j := m - 1 - (i + 1) % m
        have hj_lt : j < m := by dsimp [j]; omega
        refine ⟨j, hj_lt, ?_, ?_⟩
        · convert hv using 2
          rw [hblen]
        · have hmod : (j + 1) % m = m - 1 - i := by
            have hi_m : i < m := by omega
            by_cases hi1 : i + 1 < m
            · have h1 : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt hi1
              have hjv : j + 1 = m - 1 - i := by dsimp [j]; omega
              rw [hjv, Nat.mod_eq_of_lt (by omega)]
            · have him : i + 1 = m := by omega
              have h0 : (i + 1) % m = 0 := by rw [him, Nat.mod_self]
              have hjv : j + 1 = m := by dsimp [j]; omega
              rw [hjv, Nat.mod_self]; omega
          convert hu using 2
      · rintro ⟨j, hj, hv, hu⟩
        let i := m - 1 - (j + 1) % m
        have hi_lt : i < (b :: r).length := by rw [hblen]; dsimp [i]; omega
        refine ⟨i, hi_lt, ?_, ?_⟩
        · rw [hbget]
          have hmod : m - 1 - i = (j + 1) % m := by
            have hlt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
            dsimp [i]; omega
          convert hu using 2
        · rw [hbget]
          have hmod : m - 1 - (i + 1) % (b :: r).length = j := by
            rw [hblen]
            by_cases hj1 : j + 1 < m
            · have h1 : (j + 1) % m = j + 1 := Nat.mod_eq_of_lt hj1
              have hi1 : i + 1 < m := by dsimp [i]; omega
              rw [Nat.mod_eq_of_lt hi1]; dsimp [i]; omega
            · have hjm : j + 1 = m := by omega
              have h0 : (j + 1) % m = 0 := by rw [hjm, Nat.mod_self]
              have hi_eq : i + 1 = m := by dsimp [i]; omega
              rw [hi_eq, Nat.mod_self]; omega
          convert hv using 2
  have hc_rev : IsDirectedCycle G₂ c.reverse := by
    refine ⟨by simpa using hc.two_le_length, List.nodup_reverse.mpr hc.nodup, fun e he => ?_⟩
    have he' : e ∈ reverseArcs (cycleArcs c).toFinset := by
      rw [← hR_rev]; exact List.mem_toFinset.mpr he
    have hmem2 : e ∈ arcFinset G₂ := by
      rw [harc.arcFinset_eq]; exact mem_union_right _ he'
    exact mem_arcFinset.mp hmem2
  have harc_rev : IsArcSetReversal G₂ G₁ (cycleArcs c.reverse).toFinset := by
    rw [hR_rev]
    refine ⟨?_, ?_, ?_⟩
    · rw [harc.arcFinset_eq]; exact subset_union_right
    · rw [harc.arcFinset_eq, union_sdiff_cancel_right harc.disjoint_rev, reverseArcs_invol]
      exact sdiff_disjoint
    · rw [harc.arcFinset_eq, union_sdiff_cancel_right harc.disjoint_rev, reverseArcs_invol,
        sdiff_union_of_subset harc.subset]
  exact reversesCycle_iff.mpr ⟨d₂, d₁, c.reverse, hc_rev, harc_rev⟩

theorem stReachable_iff_of_reversesCycle {G₁ G₂ : Digraph (Fin n)}
    (hrev : ReversesCycle G₁ G₂) (s t : Fin n) :
    stReachable G₁ s t ↔ stReachable G₂ s t :=
  ⟨stReachable_of_reversesCycle hrev, stReachable_of_reversesCycle (reversesCycle_symm_local hrev)⟩

/-- `s,t`-reachability is invariant under cycle reversal. -/
theorem stReachable_cycleReversalInvariant (s t : Fin n) :
    IsCycleReversalInvariant (fun G : Digraph (Fin n) =>
      @decide (stReachable G s t) (Classical.propDecidable _)) := by
  rw [isCycleReversalInvariant_iff]
  intro G₁ G₂ _ _ hrev
  exact decide_eq_decide.mpr (stReachable_iff_of_reversesCycle hrev s t)

/-- Strong connectivity is invariant under cycle reversal. -/
theorem isStronglyConnected_cycleReversalInvariant :
    IsCycleReversalInvariant (fun G : Digraph (Fin n) =>
      @decide (IsStronglyConnected G) (Classical.propDecidable _)) := by
  rw [isCycleReversalInvariant_iff]
  intro G₁ G₂ _ _ hrev
  refine decide_eq_decide.mpr ?_
  simp only [isStronglyConnected_iff]
  exact forall₂_congr fun u v => stReachable_iff_of_reversesCycle hrev u v

/-- SCC partition is invariant under cycle reversal. -/
theorem sccPartition_cycleReversalInvariant :
    IsCycleReversalInvariant (sccPartition (n := n)) := by
  rw [isCycleReversalInvariant_iff]
  intro G₁ G₂ _ _ hrev
  apply sccPartition_congr
  funext u v
  refine propext ?_
  simp only [sccRel_iff]
  exact and_congr (stReachable_iff_of_reversesCycle hrev u v)
    (stReachable_iff_of_reversesCycle hrev v u)

private theorem not_reversesCycle_of_isAcyclic {G₁ G₂ : Digraph (Fin n)}
    (hacyc : IsAcyclic G₁) (hrev : ReversesCycle G₁ G₂) : False := by
  rcases reversesCycle_iff.mp hrev with ⟨_, _, c, hc, _⟩
  cases c with
  | nil => have := hc.two_le_length; simp at this
  | cons a l =>
    have hstep : ∀ i : ℕ, (hi : i < (a :: l).length) →
        G₁.Adj ((a :: l)[i]'hi)
          ((a :: l)[(i + 1) % (a :: l).length]'(Nat.mod_lt _ (by simp))) := by
      intro i hi
      exact hc.adj _ ((mem_cycleArcs_iff_getElem a l _ _).mpr ⟨i, hi, rfl, rfl⟩)
    have hwalk : ∀ d : ℕ, 1 ≤ d →
        Relation.TransGen G₁.Adj ((a :: l)[0]'(by simp))
          ((a :: l)[d % (a :: l).length]'(Nat.mod_lt _ (by simp))) := by
      intro d hd
      induction d with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          exact Relation.TransGen.single (hstep 0 (by simp))
        | succ k' =>
          have hprev := ih (by omega)
          have hnext := hstep ((k' + 1) % (a :: l).length) (Nat.mod_lt _ (by simp))
          have hmod : ((k' + 1) % (a :: l).length + 1) % (a :: l).length =
              (k' + 1 + 1) % (a :: l).length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact hprev.tail (by simpa [hmod] using hnext)
    have hloop := hwalk (a :: l).length (by have := hc.two_le_length; omega)
    have h0 : (a :: l)[(a :: l).length % (a :: l).length]'(Nat.mod_lt _ (by simp)) =
        (a :: l)[0]'(by simp) := by simp
    rw [h0] at hloop
    exact (isAcyclic_iff.mp hacyc) _ hloop

/-- Acyclicity is invariant under cycle reversal. -/
theorem isAcyclic_cycleReversalInvariant :
    IsCycleReversalInvariant (fun G : Digraph (Fin n) =>
      @decide (IsAcyclic G) (Classical.propDecidable _)) := by
  rw [isCycleReversalInvariant_iff]
  intro G₁ G₂ _ _ hrev
  have h1 : ¬ IsAcyclic G₁ := fun h => not_reversesCycle_of_isAcyclic h hrev
  have h2 : ¬ IsAcyclic G₂ :=
    fun h => not_reversesCycle_of_isAcyclic h (reversesCycle_symm_local hrev)
  simp [h1, h2]

/-- Topological sort (returning `some σ` on DAGs and `none` otherwise) is invariant under cycle
reversal on all loopless digraphs. -/
noncomputable def topologicalSortOpt (G : Digraph (Fin n)) : Option (Equiv.Perm (Fin n)) :=
  @topologicalSortAlg n G (Classical.decRel G.Adj)

theorem topologicalSortOpt_cycleReversalInvariant :
    IsCycleReversalInvariant (topologicalSortOpt (n := n)) := by
  rw [isCycleReversalInvariant_iff]
  intro G₁ G₂ _ _ hrev
  have h1 : ¬ IsAcyclic G₁ := fun h => not_reversesCycle_of_isAcyclic h hrev
  have h2 : ¬ IsAcyclic G₂ :=
    fun h => not_reversesCycle_of_isAcyclic h (reversesCycle_symm_local hrev)
  have hn1 : topologicalSortOpt G₁ = none :=
    Option.not_isSome_iff_eq_none.mp fun hs =>
      h1 ((@topologicalSortAlg_spec n G₁ (Classical.decRel G₁.Adj)).2.mp hs)
  have hn2 : topologicalSortOpt G₂ = none :=
    Option.not_isSome_iff_eq_none.mp fun hs =>
      h2 ((@topologicalSortAlg_spec n G₂ (Classical.decRel G₂.Adj)).2.mp hs)
  rw [hn1, hn2]

private theorem inCut_eq_of_reversesCycle {G₁ G₂ : Digraph (Fin n)}
    (hL₁ : IsLoopless G₁) (hrev : ReversesCycle G₁ G₂) :
    @inCut (Fin n) _ _ G₁ (Classical.decRel G₁.Adj) =
      @inCut (Fin n) _ _ G₂ (Classical.decRel G₂.Adj) := by
  classical
  have heq := reversesCycle_skelIndegEquiv hL₁ hrev
  funext U
  simpa [cutProfile_apply] using congrFun (cutProfile_eq_of_skelIndegEquiv heq) U

/-- `s,t`-minimum cut is invariant under cycle reversal. -/
theorem stMinCut_cycleReversalInvariant (s t : Fin n) :
    IsCycleReversalInvariant (fun G : Digraph (Fin n) => stMinCut G s t) := by
  rw [isCycleReversalInvariant_iff]
  intro G₁ G₂ hL₁ _ hrev
  exact stMinCut_congr (inCut_eq_of_reversesCycle hL₁ hrev) s t

/-- Global minimum cut is invariant under cycle reversal. -/
theorem globalMinCut_cycleReversalInvariant :
    IsCycleReversalInvariant (globalMinCut (n := n)) := by
  rw [isCycleReversalInvariant_iff]
  intro G₁ G₂ hL₁ _ hrev
  exact globalMinCut_congr (inCut_eq_of_reversesCycle hL₁ hrev)

/-- Cutwidth value is invariant under cycle reversal. -/
theorem cutwidth_cycleReversalInvariant :
    IsCycleReversalInvariant (cutwidth (n := n)) := by
  rw [isCycleReversalInvariant_iff]
  intro G₁ G₂ hL₁ _ hrev
  exact cutwidth_congr (inCut_eq_of_reversesCycle hL₁ hrev)

/-- OLA value is invariant under cycle reversal. -/
theorem olaValue_cycleReversalInvariant :
    IsCycleReversalInvariant (olaValue (n := n)) := by
  rw [isCycleReversalInvariant_iff]
  intro G₁ G₂ hL₁ _ hrev
  exact olaValue_congr (inCut_eq_of_reversesCycle hL₁ hrev)

/-- Tournament indegree-sorting ordering (`sortByInDeg`) is invariant under cycle reversal on
tournaments. -/
noncomputable def tournamentOptOrdering (T : Digraph (Fin n)) : Equiv.Perm (Fin n) :=
  @sortByInDeg n T (Classical.decRel T.Adj)

theorem tournamentOptOrdering_cycleReversalInvariant :
    IsCycleReversalInvariantOn {T : Digraph (Fin n) | IsTournament T}
      (tournamentOptOrdering (n := n)) := by
  rw [isCycleReversalInvariantOn_iff]
  intro T₁ T₂ hT₁ _ hrev
  classical
  have heq := reversesCycle_skelIndegEquiv hT₁.loopless hrev
  exact @sortByInDeg_congr n T₁ T₂ (Classical.decRel T₁.Adj) (Classical.decRel T₂.Adj) heq.inDeg_eq

end CycleReversalInvariance

section Corollary1_6

/-- Parametric `O(n²)` directed cut-query algorithm for **Corollary 1.6** (`cor:quadcutq`,
`s,t`-minimum cut): recovers `(skeleton G, inDeg G)` in `≤ 2 * n + 2 * n²` cut queries,
reconstructs `G' ~ G` via `reconstructDigraphWith flowSolver`, and computes `stMinCutAlg G' s t`
in polynomial time via `edmondsKarpDense`. -/
noncomputable def quadCutQueryStMinCutAlgWith (n : ℕ)
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (s t : Fin n) : FreeM (ValueQuery (Fin n) ℕ) ℕ := do
  let (S, d) ← recoverSkeletonAndInDeg n
  pure (match reconstructDigraphWith flowSolver S d with
    | some G' => @stMinCutAlg n G' (Classical.decRel G'.Adj) s t
    | none => 0)

/-- Executable `O(n²)` directed cut-query algorithm for **Corollary 1.6** (`cor:quadcutq`,
`s,t`-minimum cut): recovers `(skeleton G, inDeg G)` in `≤ 2 * n + 2 * n²` cut queries,
reconstructs `G' ~ G` in polynomial time via `reconstructDigraph`, and computes `stMinCutAlg G' s t`
in polynomial time via `edmondsKarpDense`. -/
noncomputable def quadCutQueryStMinCutAlg (n : ℕ) (s t : Fin n) :
    FreeM (ValueQuery (Fin n) ℕ) ℕ :=
  quadCutQueryStMinCutAlgWith n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) s t

/-- **Corollary 1.6 (`cor:quadcutq`, `s,t`-Minimum Cut, parametric max-flow form)**: for any
loopless digraph `G` on `Fin n` and any exact max-flow solver `flowSolver` on
`demandNetwork (skeleton G) (inDeg G)`, solves directed `s,t`-minimum cut in `≤ 2 * n + 2 * n²`
directed cut queries. -/
theorem cor_quadcutq_stMinCut_with {n : ℕ}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (s t : Fin n)
    (hmax : (flowSolver (demandNetwork (skeleton G) (inDeg G))).IsMaxFlow) :
    (quadCutQueryStMinCutAlgWith n flowSolver s t).eval (ValueQuery.oracleOf (inCut G)) =
      stMinCut G s t ∧
    (quadCutQueryStMinCutAlgWith n flowSolver s t).countQueries (ValueQuery.oracleOf (inCut G)) ≤
      2 * n + 2 * n * n := by
  have hrec := recoverSkeletonAndInDeg_spec G hG
  simp only [quadCutQueryStMinCutAlgWith, FreeM.eval_bind, FreeM.eval_pure,
    FreeM.countQueries_bind, FreeM.countQueries_pure, hrec.1, add_zero]
  refine ⟨?_, hrec.2⟩
  obtain ⟨G', hG', hEq⟩ :=
    solve_from_skel_inDeg_with flowSolver (stMinCut_cycleReversalInvariant s t) hG hmax
  simp only [hG']
  rw [stMinCutAlg_eq]
  exact hEq

/-- **Corollary 1.6 (`cor:quadcutq`, `s,t`-Minimum Cut)**: for any loopless digraph `G` on `Fin n`,
`quadCutQueryStMinCutAlg n s t` solves directed `s,t`-minimum cut exactly in at most
`2 * n + 2 * n²` directed cut queries with polynomial-time post-processing (`edmondsKarpDense`). -/
theorem cor_quadcutq_stMinCut {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (s t : Fin n) :
    (quadCutQueryStMinCutAlg n s t).eval (ValueQuery.oracleOf (inCut G)) = stMinCut G s t ∧
    (quadCutQueryStMinCutAlg n s t).countQueries (ValueQuery.oracleOf (inCut G)) ≤
      2 * n + 2 * n * n :=
  cor_quadcutq_stMinCut_with
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) G hG s t
    (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
      (demandNetwork_s_ne_t (skeleton G) (inDeg G))).1

/-- Parametric `O(n²)` directed cut-query algorithm for **Corollary 1.6** (`cor:quadcutq`,
global minimum cut): recovers `(skeleton G, inDeg G)` in `≤ 2 * n + 2 * n²` cut queries,
reconstructs `G' ~ G` via `reconstructDigraphWith flowSolver`, and computes `globalMinCutAlg G'`. -/
noncomputable def quadCutQueryGlobalMinCutAlgWith (n : ℕ)
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow) :
    FreeM (ValueQuery (Fin n) ℕ) ℕ := do
  let (S, d) ← recoverSkeletonAndInDeg n
  pure (match reconstructDigraphWith flowSolver S d with
    | some G' => @globalMinCutAlg n G' (Classical.decRel G'.Adj)
    | none => 0)

/-- Executable `O(n²)` directed cut-query algorithm for **Corollary 1.6** (`cor:quadcutq`,
global minimum cut): recovers `(skeleton G, inDeg G)` in `≤ 2 * n + 2 * n²` cut queries,
reconstructs `G' ~ G` in polynomial time via `reconstructDigraph`, and computes `globalMinCutAlg G'`
in polynomial time via `2 * (n - 1)` calls to `edmondsKarpDense`. -/
noncomputable def quadCutQueryGlobalMinCutAlg (n : ℕ) : FreeM (ValueQuery (Fin n) ℕ) ℕ :=
  quadCutQueryGlobalMinCutAlgWith n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow)

/-- **Corollary 1.6 (`cor:quadcutq`, Global Minimum Cut, parametric max-flow form)**: for any
loopless digraph `G` on `Fin n` and any exact max-flow solver `flowSolver` on
`demandNetwork (skeleton G) (inDeg G)`, solves directed global minimum cut in `≤ 2 * n + 2 * n²`
directed cut queries. -/
theorem cor_quadcutq_globalMinCut_with {n : ℕ}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (hG : IsLoopless G)
    (hmax : (flowSolver (demandNetwork (skeleton G) (inDeg G))).IsMaxFlow) :
    (quadCutQueryGlobalMinCutAlgWith n flowSolver).eval (ValueQuery.oracleOf (inCut G)) =
      globalMinCut G ∧
    (quadCutQueryGlobalMinCutAlgWith n flowSolver).countQueries (ValueQuery.oracleOf (inCut G)) ≤
      2 * n + 2 * n * n := by
  have hrec := recoverSkeletonAndInDeg_spec G hG
  simp only [quadCutQueryGlobalMinCutAlgWith, FreeM.eval_bind, FreeM.eval_pure,
    FreeM.countQueries_bind, FreeM.countQueries_pure, hrec.1, add_zero]
  refine ⟨?_, hrec.2⟩
  obtain ⟨G', hG', hEq⟩ :=
    solve_from_skel_inDeg_with flowSolver (globalMinCut_cycleReversalInvariant (n := n)) hG hmax
  simp only [hG']
  rw [globalMinCutAlg_eq]
  exact hEq

/-- **Corollary 1.6 (`cor:quadcutq`, Global Minimum Cut)**: for any loopless digraph `G` on `Fin n`,
`quadCutQueryGlobalMinCutAlg n` solves directed global minimum cut exactly in at most
`2 * n + 2 * n²` directed cut queries with polynomial-time post-processing (`edmondsKarpDense`). -/
theorem cor_quadcutq_globalMinCut {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) :
    (quadCutQueryGlobalMinCutAlg n).eval (ValueQuery.oracleOf (inCut G)) = globalMinCut G ∧
    (quadCutQueryGlobalMinCutAlg n).countQueries (ValueQuery.oracleOf (inCut G)) ≤
      2 * n + 2 * n * n :=
  cor_quadcutq_globalMinCut_with
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) G hG
    (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
      (demandNetwork_s_ne_t (skeleton G) (inDeg G))).1

end Corollary1_6

section Corollary1_4Upper

private theorem inv_to_tournaments {n : ℕ} {β : Type*} {P : Digraph (Fin n) → β}
    (hP : IsCycleReversalInvariant P) :
    IsCycleReversalInvariantOn {T : Digraph (Fin n) | IsTournament T} P := by
  rw [isCycleReversalInvariantOn_iff]
  intro T₁ T₂ hT₁ hT₂ hrev
  exact (isCycleReversalInvariantOn_iff.mp hP) hT₁.loopless hT₂.loopless hrev

/-- Combined upper-bound certificate for **Corollary 1.4** (`cor:algs`): on `n`-node tournaments,
a problem specification `R T y` is solved deterministically by:
1. a single-pass streaming algorithm using `n * (Nat.log 2 n + 1)` bits (`O(n log n)`),
2. a directed cut-query algorithm making `n` queries, and
3. a single-round one-way communication protocol using `n * (Nat.log 2 n + 1)` bits. -/
def HasTournamentSublinearUpper (n : ℕ) {β : Type}
    (R : (T : Digraph (Fin n)) → [DecidableRel T.Adj] → β → Prop) : Prop :=
  let b := n * (Nat.log 2 n + 1)
  (∃ A : Streaming.Algorithm (Fin n → Fin (n + 1)) (Fin n × Fin n) β,
    (∀ m, A.SpaceLE m b) ∧ ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj] stream,
      IsTournament T → IsEdgeStream T stream → R T (A.run stream)) ∧
  (∃ alg : FreeM (ValueQuery (Fin n) ℕ) β,
    ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj], IsTournament T →
      R T (alg.eval (ValueQuery.oracleOf (inCut T))) ∧
      alg.countQueries (ValueQuery.oracleOf (inCut T)) = n) ∧
  (∃ prot : OneWayProtocol (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β b,
    ∀ (E_A E_B : Finset (Fin n × Fin n)), Disjoint E_A E_B →
      IsTournament (digraphOfArcs (E_A ∪ E_B)) →
      R (digraphOfArcs (E_A ∪ E_B)) (prot.run E_A E_B))

private theorem hasTournamentSublinearUpper_of_inv {n : ℕ} {β : Type}
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariantOn {T : Digraph (Fin n) | IsTournament T} P)
    (R : (T : Digraph (Fin n)) → [DecidableRel T.Adj] → β → Prop)
    (hR : ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj], IsTournament T → R T (P T)) :
    HasTournamentSublinearUpper n R := by
  have hs := thm_cycinv_streaming n P default hinv
  refine ⟨⟨tournamentStreamAlg n P default, hs.1, fun T _ stream hT hst => ?_⟩,
    ⟨tournamentCutQueryAlg n P default, fun T _ hT => ?_⟩,
    ⟨tournamentOneWayProtocol n P default, fun E_A E_B hdisj hT => ?_⟩⟩
  · rw [hs.2 T stream hT hst]
    exact hR T hT
  · have hq := thm_cycinv_cutQuery n P default hinv T hT
    exact ⟨hq.1 ▸ hR T hT, hq.2⟩
  · rw [thm_cycinv_communication n P default hinv E_A E_B hdisj hT]
    exact hR (digraphOfArcs (E_A ∪ E_B)) hT

/-- Cycle-reversal-invariant SCC decomposition on tournaments: reconstructs a tournament `T'` with
the same score sequence as `T` and runs Kosaraju's algorithm `sccDecompAlg T'`. -/
noncomputable def tournamentSCCDecomp {n : ℕ} (T : Digraph (Fin n)) : List (List (Fin n)) :=
  let _ := Classical.decRel T.Adj
  match reconstructTournament (inDeg T) with
  | some T' => @sccDecompAlg n T' (Classical.decRel T'.Adj)
  | none => @sccDecompAlg n T (Classical.decRel T.Adj)

private theorem tournamentSCCDecomp_cycleReversalInvariant {n : ℕ} :
    IsCycleReversalInvariantOn {T : Digraph (Fin n) | IsTournament T}
      (tournamentSCCDecomp (n := n)) := by
  rw [isCycleReversalInvariantOn_iff]
  intro T₁ T₂ hT₁ _ hrev
  classical
  have hind :
      @inDeg (Fin n) _ T₁ (Classical.decRel T₁.Adj) =
      @inDeg (Fin n) _ T₂ (Classical.decRel T₂.Adj) :=
    (reversesCycle_skelIndegEquiv hT₁.loopless hrev).inDeg_eq
  obtain ⟨T', _, hrec, _, _⟩ := reconstructTournament_of_tournament T₁ hT₁
  have hrec2 : reconstructTournament (@inDeg (Fin n) _ T₂ (Classical.decRel T₂.Adj)) = some T' := by
    rw [← hind]
    exact hrec
  simp only [tournamentSCCDecomp, hrec, hrec2]

private theorem stReachable_iff_of_cycleReversible {n : ℕ} {G₁ G₂ : Digraph (Fin n)}
    (hrev : CycleReversible G₁ G₂) (u v : Fin n) :
    stReachable G₁ u v ↔ stReachable G₂ u v := by
  induction hrev with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (stReachable_iff_of_reversesCycle hstep u v)

private theorem tournamentSCCDecomp_spec {n : ℕ} (T : Digraph (Fin n)) [dT : DecidableRel T.Adj]
    (hT : IsTournament T) :
    let L := tournamentSCCDecomp T
    (L.map List.toFinset).toFinset = sccPartition T ∧
    Cslib.Algorithms.Lean.DFS.IsSCCCondensation (adjList T) L ∧
    ∀ i j : Fin L.length, (sccCondensationGraph T L).Adj i j ↔ i.1 < j.1 := by
  have hsub : dT = Classical.decRel T.Adj := Subsingleton.elim _ _
  subst hsub
  classical
  obtain ⟨T', dT', hrec, hT', hind'⟩ :=
    @reconstructTournament_of_tournament n T (Classical.decRel T.Adj) hT
  have hsub' : dT' = Classical.decRel T'.Adj := Subsingleton.elim _ _
  subst hsub'
  have hcrev : CycleReversible T' T :=
    (tournament_inDeg_eq_iff_cycleReversible hT' hT).mp hind'
  have hreach_eq : ∀ u v, stReachable T' u v ↔ stReachable T u v :=
    stReachable_iff_of_cycleReversible hcrev
  have hL_eq : tournamentSCCDecomp T = @sccDecompAlg n T' (Classical.decRel T'.Adj) := by
    simp [tournamentSCCDecomp, hrec]
  rw [hL_eq]
  set L := @sccDecompAlg n T' (Classical.decRel T'.Adj)
  have hL' :
      Cslib.Algorithms.Lean.DFS.IsSCCCondensation (@adjList n T' (Classical.decRel T'.Adj)) L :=
    @sccDecompAlg_isSCCCondensation n T' (Classical.decRel T'.Adj)
  have hpart : (L.map List.toFinset).toFinset = sccPartition T := by
    rw [@sccDecompAlg_toFinset_eq n T' (Classical.decRel T'.Adj)]
    apply sccPartition_congr
    ext u v
    simp only [sccRel_iff, hreach_eq u v, hreach_eq v u]
  have hcond : Cslib.Algorithms.Lean.DFS.IsSCCCondensation (adjList T) L :=
    { ne_nil := hL'.ne_nil
      nodup_flatten := hL'.nodup_flatten
      mem_flatten := hL'.mem_flatten
      same_comp_iff := fun u v => by
        rw [hL'.same_comp_iff u v]
        simp only [Cslib.Algorithms.Lean.DFS.StronglyConnected,
          reflTransGen_edge_adjList_iff]
        rw [← stReachable_iff, ← stReachable_iff, hreach_eq u v, hreach_eq v u,
          stReachable_iff, stReachable_iff]
      condensation_le := fun {i j} hi hj {u v} hu hv huv => by
        have huv_adj : T.Adj u v := (edge_adjList_iff T u v).mp huv
        have hreach : stReachable T' u v :=
          (hreach_eq u v).mpr (stReachable_iff.mpr (Relation.ReflTransGen.single huv_adj))
        have hreach' :
            Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge
              (@adjList n T' (Classical.decRel T'.Adj))) u v :=
          (@reflTransGen_edge_adjList_iff n T' (Classical.decRel T'.Adj) u v).mpr
            (stReachable_iff.mp hreach)
        have hle := hL'.indexComponents_le_of_reach hreach'
        rwa [Cslib.Algorithms.Lean.DFS.indexComponents_eq_of_mem hL'.nodup_flatten hi hu,
          Cslib.Algorithms.Lean.DFS.indexComponents_eq_of_mem hL'.nodup_flatten hj hv] at hle }
  exact ⟨hpart, hcond, sccCondensationGraph_eq_lt_of_tournament T hT hcond⟩

/-- **Corollary 1.4 (`cor:algs`, Upper Bounds in All Three Sublinear Models)**:
every one of the nine classical digraph problems from Section 2.3 (`s,t`-reachability, strong
connectivity, SCC decomposition & condensation SCC-graph, acyclicity testing, topological sorting,
global minimum cut, `s,t`-minimum cut, cutwidth value & ordering, and OLA value & ordering) admits
on `n`-node tournaments (for every `n : ℕ`):
1. a deterministic single-pass `n * (Nat.log 2 n + 1)`-bit (`O(n log n)`) streaming algorithm,
2. a deterministic `n`-query directed cut-query algorithm, and
3. a deterministic single-round `n * (Nat.log 2 n + 1)`-bit (`O(n log n)`) one-way communication
   protocol, each with polynomial-time classical post-processing. -/
theorem cor_algs_upper_bundle (n : ℕ) :
    -- (1) `s,t`-reachability
    (∀ s t : Fin n,
      HasTournamentSublinearUpper n (fun T _ b => b = true ↔ stReachable T s t)) ∧
    -- (2) Strong connectivity
    HasTournamentSublinearUpper n (fun T _ b => b = true ↔ IsStronglyConnected T) ∧
    -- (3) SCC decomposition and condensation SCC-graph
    HasTournamentSublinearUpper n (fun T _ (L : List (List (Fin n))) =>
      (L.map List.toFinset).toFinset = sccPartition T ∧
      Cslib.Algorithms.Lean.DFS.IsSCCCondensation (adjList T) L ∧
      ∀ i j : Fin L.length, (sccCondensationGraph T L).Adj i j ↔ i.1 < j.1) ∧
    -- (4) Acyclicity testing
    HasTournamentSublinearUpper n (fun T _ b => b = true ↔ IsAcyclic T) ∧
    -- (5) Topological sorting (outputs valid topological ordering iff acyclic)
    HasTournamentSublinearUpper n (fun T _ (o : Option (Equiv.Perm (Fin n))) =>
      (∀ σ, o = some σ → IsAcyclic T ∧ IsTopologicalOrdering T σ) ∧
      (o.isSome ↔ IsAcyclic T)) ∧
    -- (6) Global minimum cut
    HasTournamentSublinearUpper n (fun T _ v => v = globalMinCut T) ∧
    -- (7) `s,t`-minimum cut
    (∀ s t : Fin n,
      HasTournamentSublinearUpper n (fun T _ v => v = stMinCut T s t)) ∧
    -- (8) Cutwidth value & optimal ordering
    HasTournamentSublinearUpper n (fun T _ (p : ℕ × Equiv.Perm (Fin n)) =>
      p.1 = cutwidth T ∧ IsOptimalCutwidthOrdering T p.2) ∧
    -- (9) OLA value & optimal ordering
    HasTournamentSublinearUpper n (fun T _ (p : ℕ × Equiv.Perm (Fin n)) =>
      p.1 = olaValue T ∧ IsOLA T p.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `s,t`-reachability
    intro s t
    let P : Digraph (Fin n) → Bool := fun G =>
      @decide (stReachable G s t) (Classical.propDecidable _)
    exact hasTournamentSublinearUpper_of_inv P false
      (inv_to_tournaments (stReachable_cycleReversalInvariant s t))
      (fun T _ b => b = true ↔ stReachable T s t) (fun T _ _ => by simp [P])
  · -- (2) Strong connectivity
    let P : Digraph (Fin n) → Bool := fun G =>
      @decide (IsStronglyConnected G) (Classical.propDecidable _)
    exact hasTournamentSublinearUpper_of_inv P false
      (inv_to_tournaments isStronglyConnected_cycleReversalInvariant)
      (fun T _ b => b = true ↔ IsStronglyConnected T) (fun T _ _ => by simp [P])
  · -- (3) SCC decomposition and condensation SCC-graph
    exact hasTournamentSublinearUpper_of_inv (tournamentSCCDecomp (n := n)) []
      tournamentSCCDecomp_cycleReversalInvariant
      (fun T _ L =>
        (L.map List.toFinset).toFinset = sccPartition T ∧
        Cslib.Algorithms.Lean.DFS.IsSCCCondensation (adjList T) L ∧
        ∀ i j : Fin L.length, (sccCondensationGraph T L).Adj i j ↔ i.1 < j.1)
      (fun T _ hT => tournamentSCCDecomp_spec T hT)
  · -- (4) Acyclicity
    let P : Digraph (Fin n) → Bool := fun G => @decide (IsAcyclic G) (Classical.propDecidable _)
    exact hasTournamentSublinearUpper_of_inv P false
      (inv_to_tournaments isAcyclic_cycleReversalInvariant)
      (fun T _ b => b = true ↔ IsAcyclic T) (fun T _ _ => by simp [P])
  · -- (5) Topological sorting
    exact hasTournamentSublinearUpper_of_inv (topologicalSortOpt (n := n)) none
      (inv_to_tournaments topologicalSortOpt_cycleReversalInvariant)
      (fun T _ o => (∀ σ, o = some σ → IsAcyclic T ∧ IsTopologicalOrdering T σ) ∧
        (o.isSome ↔ IsAcyclic T))
      (fun T _ _ => @topologicalSortAlg_spec n T (Classical.decRel T.Adj))
  · -- (6) Global minimum cut
    exact hasTournamentSublinearUpper_of_inv (globalMinCut (n := n)) 0
      (inv_to_tournaments globalMinCut_cycleReversalInvariant)
      (fun T _ v => v = globalMinCut T) (fun _ _ _ => rfl)
  · -- (7) `s,t`-minimum cut
    intro s t
    exact hasTournamentSublinearUpper_of_inv (fun G => stMinCut G s t) 0
      (inv_to_tournaments (stMinCut_cycleReversalInvariant s t))
      (fun T _ v => v = stMinCut T s t) (fun _ _ _ => rfl)
  · -- (8) Cutwidth value & ordering
    let P : Digraph (Fin n) → ℕ × Equiv.Perm (Fin n) :=
      fun T => (cutwidth T, tournamentOptOrdering T)
    have hinv : IsCycleReversalInvariantOn {T : Digraph (Fin n) | IsTournament T} P := by
      rw [isCycleReversalInvariantOn_iff]
      intro T₁ T₂ hT₁ hT₂ hrev
      exact Prod.ext
        ((isCycleReversalInvariantOn_iff.mp (inv_to_tournaments cutwidth_cycleReversalInvariant))
          hT₁ hT₂ hrev)
        ((isCycleReversalInvariantOn_iff.mp tournamentOptOrdering_cycleReversalInvariant)
          hT₁ hT₂ hrev)
    exact hasTournamentSublinearUpper_of_inv P (0, Equiv.refl _) hinv
      (fun T _ p => p.1 = cutwidth T ∧ IsOptimalCutwidthOrdering T p.2)
      (fun T dT hT => by
        refine ⟨rfl, ?_⟩
        have hsub : dT = Classical.decRel T.Adj := Subsingleton.elim _ _
        subst hsub
        exact @sortByInDeg_isOptimalCutwidthOrdering n T (Classical.decRel T.Adj) hT)
  · -- (9) OLA value & ordering
    let P : Digraph (Fin n) → ℕ × Equiv.Perm (Fin n) :=
      fun T => (olaValue T, tournamentOptOrdering T)
    have hinv : IsCycleReversalInvariantOn {T : Digraph (Fin n) | IsTournament T} P := by
      rw [isCycleReversalInvariantOn_iff]
      intro T₁ T₂ hT₁ hT₂ hrev
      exact Prod.ext
        ((isCycleReversalInvariantOn_iff.mp (inv_to_tournaments olaValue_cycleReversalInvariant))
          hT₁ hT₂ hrev)
        ((isCycleReversalInvariantOn_iff.mp tournamentOptOrdering_cycleReversalInvariant)
          hT₁ hT₂ hrev)
    exact hasTournamentSublinearUpper_of_inv P (0, Equiv.refl _) hinv
      (fun T _ p => p.1 = olaValue T ∧ IsOLA T p.2)
      (fun T dT hT => by
        refine ⟨rfl, ?_⟩
        have hsub : dT = Classical.decRel T.Adj := Subsingleton.elim _ _
        subst hsub
        exact @sortByInDeg_isOLA n T (Classical.decRel T.Adj) hT)

/-- **Corollary 1.4 (`cor:algs`, Cut-Query & One-Way Communication Upper Bounds)**:
every problem in `cor_algs_upper_bundle` also admits a deterministic `n`-query directed cut-query
algorithm and a deterministic single-round `n * (Nat.log 2 n + 1)`-bit one-way communication
protocol on tournaments (direct instantiations of `thm_cycinv_cutQuery` and
`thm_cycinv_communication`). -/
theorem cor_algs_upper_cutQuery_and_comm {n : ℕ} {β : Type} (P : Digraph (Fin n) → β)
    (default : β) (hinv : IsCycleReversalInvariantOn {T : Digraph (Fin n) | IsTournament T} P) :
    (∀ (T : Digraph (Fin n)) [DecidableRel T.Adj], IsTournament T →
      (tournamentCutQueryAlg n P default).eval (ValueQuery.oracleOf (inCut T)) = P T ∧
      (tournamentCutQueryAlg n P default).countQueries (ValueQuery.oracleOf (inCut T)) = n) ∧
    (∀ E_A E_B : Finset (Fin n × Fin n), Disjoint E_A E_B →
      IsTournament (digraphOfArcs (E_A ∪ E_B)) →
      (tournamentOneWayProtocol n P default).run E_A E_B = P (digraphOfArcs (E_A ∪ E_B))) :=
  ⟨fun T _ hT => thm_cycinv_cutQuery n P default hinv T hT,
   fun E_A E_B hdisj hT => thm_cycinv_communication n P default hinv E_A E_B hdisj hT⟩

end Corollary1_4Upper

attribute [nolint defsWithUnderscore] HasTournamentSublinearUpper quadCutQueryGlobalMinCutAlg
  quadCutQueryGlobalMinCutAlgWith quadCutQueryStMinCutAlg quadCutQueryStMinCutAlgWith
  topologicalSortOpt tournamentOptOrdering tournamentSCCDecomp

end Papers.arxiv_2607_15260
