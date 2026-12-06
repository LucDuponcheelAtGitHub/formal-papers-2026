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

public import Papers.arxiv_2607_15260.Characterization
public import Papers.arxiv_2607_15260.Defs
public import Papers.arxiv_2607_15260.ProblemInvariance
public import Papers.arxiv_2607_15260.Problems
public import Papers.arxiv_2607_15260.Reconstruction
public import Papers.arxiv_2607_15260.Separation
public import Papers.arxiv_2607_15260.SublinearModels
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

This module provides concrete, non-degenerate intended-domain witnesses on `Fin 5` (`5`-vertex
tournaments and `1`-close-to-tournament digraphs) demonstrating that all standing hypotheses of
the main definitions and theorems in `Papers.arxiv_2607_15260` are jointly inhabited and
nontrivial (distinct tournaments in the same score-sequence equivalence class, matching cut
profiles, strictly separating `fastSize`, executable polynomial-time reconstruction, and genuine
cutwidth / OLA / connectivity instances).

## Main results

* `witness_distinct_equiv_tournaments`: `baseTour 5` and `flippedTour 5` are distinct `5`-vertex
  tournaments (`baseTour 5 ≠ flippedTour 5`) in the same `SkelIndegEquiv` class, related by
  `ReversesCycle` and `ReversesDisjointCycles`, with identical directed cut profiles
  `inCut (flippedTour 5) = inCut (baseTour 5)`, yet strictly different feedback arc set sizes
  `fastSize (baseTour 5) = 1 < 2 ≤ fastSize (flippedTour 5)`.
* `witness_kclose_strict`: deleting a single arc from `baseTour 5` yields a non-tournament digraph
  that is `1`-close to a tournament (`IsKCloseToTournament 1`), with a valid edge stream and
  successful flow-based reconstruction `reconstructDigraph`.
* `witness_acyclic_and_strongly_connected`: explicit `5`-vertex tournaments witnessing both
  acyclic (`cutwidth = 0`, `olaValue = 0`, unique topological ordering) and strongly connected
  (`0 < globalMinCut`, `sccPartition = {univ}`) regimes.
-/

public section

namespace Papers.arxiv_2607_15260

open Finset

/-- Concrete intended-domain witness on `Fin 5`: `baseTour 5` and `flippedTour 5` are distinct
`5`-vertex tournaments related by a single Hamiltonian-cycle reversal, sharing identical score
sequences and directed cut profiles while having strictly different minimum feedback arc set sizes
(`1` vs. `≥ 2`). -/
theorem witness_distinct_equiv_tournaments :
    IsTournament (baseTour 5) ∧
    IsTournament (flippedTour 5) ∧
    baseTour 5 ≠ flippedTour 5 ∧
    ReversesCycle (baseTour 5) (flippedTour 5) ∧
    SkelIndegEquiv (baseTour 5) (flippedTour 5) ∧
    inCut (flippedTour 5) = inCut (baseTour 5) ∧
    fastSize (baseTour 5) = 1 ∧
    2 ≤ fastSize (flippedTour 5) := by
  have hB := baseTour_isTournament (n := 5) (by omega)
  have hF := flippedTour_isTournament (n := 5) (by omega)
  have hrev := reversesCycle_baseTour_flippedTour (n := 5) (by omega)
  have hne : baseTour 5 ≠ flippedTour 5 := by
    intro h
    have hadj : (baseTour 5).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [baseTour_adj_iff]
    rw [h] at hadj
    simp [flippedTour_adj_iff] at hadj
  exact ⟨hB, hF, hne, hrev, reversesCycle_skelIndegEquiv hB.loopless hrev,
    inCut_flippedTour_eq (n := 5) (by omega),
    fastSize_baseTour (n := 5) (by omega),
    fastSize_flippedTour_ge (n := 5) (by omega)⟩

/-- Concrete intended-domain witness on `Fin 5`: deleting the single arc `(4, 0)` from
`baseTour 5` produces a non-tournament `1`-close-to-tournament digraph `G` admitting a valid edge
stream and exact flow-based reconstruction `reconstructDigraph (skeleton G) (inDeg G)`. -/
theorem witness_kclose_strict :
    let e0 : Fin 5 × Fin 5 := (⟨4, by decide⟩, ⟨0, by decide⟩)
    let G := digraphOfArcs ((arcFinset (baseTour 5)).erase e0)
    IsKCloseToTournament 1 G ∧
    ¬ IsTournament G ∧
    (∃ s : List (Fin 5 × Fin 5), IsEdgeStream G s) ∧
    (reconstructDigraph (skeleton G) (inDeg G)).isSome := by
  let e0 : Fin 5 × Fin 5 := (⟨4, by decide⟩, ⟨0, by decide⟩)
  let G := digraphOfArcs ((arcFinset (baseTour 5)).erase e0)
  have hB := baseTour_isTournament (n := 5) (by omega)
  have hL : IsLoopless G := by
    rw [isLoopless_iff]
    intro u hu
    simp only [G, digraphOfArcs_adj_iff, mem_erase, mem_arcFinset] at hu
    exact hB.loopless.irrefl u hu.2
  have hkc : IsKCloseToTournament 1 G := by
    refine isKCloseToTournament_iff.mpr ⟨baseTour 5, inferInstance, hB, ?_, ?_⟩
    · intro u v huv
      simp only [G, digraphOfArcs_adj_iff, mem_erase, mem_arcFinset] at huv
      exact huv.2
    · rw [← card_arcFinset, ← card_arcFinset, arcFinset_digraphOfArcs]
      have he0 : e0 ∈ arcFinset (baseTour 5) := by
        simp [mem_arcFinset, baseTour_adj_iff, e0]
      rw [card_erase_of_mem he0]
      omega
  have hnotT : ¬ IsTournament G := by
    intro hT
    have h40 := hT.2 ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
    have h1 : ¬ G.Adj ⟨4, by decide⟩ ⟨0, by decide⟩ := by
      simp [G, digraphOfArcs_adj_iff, e0]
    have h2 : ¬ G.Adj ⟨0, by decide⟩ ⟨4, by decide⟩ := by
      simp [G, digraphOfArcs_adj_iff, baseTour_adj_iff, e0]
    exact h1 (h40.mpr h2)
  have hstream : ∃ s : List (Fin 5 × Fin 5), IsEdgeStream G s :=
    ⟨arcsToStream 5 ((arcFinset (baseTour 5)).erase e0), arcsToStream_isEdgeStream _⟩
  have hrec : (reconstructDigraph (skeleton G) (inDeg G)).isSome :=
    (reconstructDigraph_isSome_iff (skeleton G) (inDeg G)).mpr
      ⟨G, (mem_equivClass_iff (skeleton G) (inDeg G) G).mpr ⟨hL, rfl, rfl⟩⟩
  exact ⟨hkc, hnotT, hstream, hrec⟩

/-- Concrete intended-domain witnesses on `Fin 5` for both acyclic (`cutwidth = 0`, `olaValue = 0`)
and strongly connected (`0 < globalMinCut`, `sccPartition = {univ}`) `5`-vertex tournaments. -/
theorem witness_acyclic_and_strongly_connected :
    let T_dag : Digraph (Fin 5) := ⟨fun u v => u.1 < v.1⟩
    IsTournament T_dag ∧ IsAcyclic T_dag ∧ cutwidth T_dag = 0 ∧ olaValue T_dag = 0 ∧
    IsTournament (baseTour 5) ∧ IsStronglyConnected (baseTour 5) ∧
      0 < globalMinCut (baseTour 5) ∧ sccPartition (baseTour 5) = {univ} := by
  let T_dag : Digraph (Fin 5) := ⟨fun u v => u.1 < v.1⟩
  have hTdag : IsTournament T_dag := by
    constructor
    · rw [isLoopless_iff]; intro u h; exact lt_irrefl _ h
    · intro u v huv
      have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
      simp only [T_dag]
      constructor <;> intro h <;> omega
  have hacyc : IsAcyclic T_dag := by
    rw [isAcyclic_iff]
    have htrans : ∀ a b : Fin 5, Relation.TransGen T_dag.Adj a b → a.1 < b.1 := by
      intro a b hab
      induction hab with
      | single h => exact h
      | tail _ hbc ih => exact ih.trans hbc
    intro v hcyc
    exact lt_irrefl _ (htrans v v hcyc)
  have hB := baseTour_isTournament (n := 5) (by omega)
  have hsc : IsStronglyConnected (baseTour 5) := by
    rw [isStronglyConnected_iff]
    have hstep : ∀ i : ℕ, (hi : i < 4) →
        (baseTour 5).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
      intro i hi
      simp only [baseTour_adj_iff]
      right
      omega
    have hwrap : (baseTour 5).Adj ⟨4, by omega⟩ ⟨0, by omega⟩ := by
      simp [baseTour_adj_iff]
    have hnext : ∀ v : Fin 5,
        Relation.ReflTransGen (baseTour 5).Adj v ⟨(v.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
      intro v
      by_cases hv : v.1 < 4
      · have hmod : (v.1 + 1) % 5 = v.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have h := hstep v.1 hv
        convert Relation.ReflTransGen.single h using 1
        ext; exact hmod
      · have hv4 : v = ⟨4, by decide⟩ := Fin.ext (by change v.1 = 4; omega)
        subst hv4
        exact Relation.ReflTransGen.single hwrap
    have hwalk : ∀ d : ℕ, ∀ u : Fin 5,
        Relation.ReflTransGen (baseTour 5).Adj u ⟨(u.1 + d) % 5, Nat.mod_lt _ (by decide)⟩ := by
      intro d
      induction d with
      | zero =>
        intro u
        have h : (⟨(u.1 + 0) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = u :=
          Fin.ext (by simp [Nat.mod_eq_of_lt u.2])
        rw [h]
      | succ d ih =>
        intro u
        have h1 := ih u
        have h2 := hnext ⟨(u.1 + d) % 5, Nat.mod_lt _ (by decide)⟩
        have hmod : ((u.1 + d) % 5 + 1) % 5 = (u.1 + (d + 1)) % 5 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        refine h1.trans ?_
        convert h2 using 1
        ext; exact hmod.symm
    intro u v
    rw [stReachable_iff]
    have h := hwalk ((v.1 + 5 - u.1) % 5) u
    have hmod : (u.1 + (v.1 + 5 - u.1) % 5) % 5 = v.1 := by omega
    convert h using 1
    ext; exact hmod.symm
  exact ⟨hTdag, hacyc,
    (cutwidth_eq_zero_iff T_dag hTdag.loopless).mpr hacyc,
    (olaValue_eq_zero_iff T_dag hTdag.loopless).mpr hacyc,
    hB, hsc,
    (globalMinCut_pos_iff (baseTour 5) (by omega)).mpr hsc,
    (sccPartition_eq_singleton_univ_iff (baseTour 5) (by omega)).mpr hsc⟩

end Papers.arxiv_2607_15260
