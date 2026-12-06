module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Cao, Peng Li, "Cluster Vertex
   Deletion on Chordal Graphs", arXiv:2604.20457, https://arxiv.org/abs/2604.20457. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Papers.arxiv_2604_20457.Algorithm
public import Papers.arxiv_2604_20457.ChordalDP
public import Papers.arxiv_2604_20457.CliqueTreeAlg
public import Papers.arxiv_2604_20457.Defs
public import Papers.arxiv_2604_20457.Interval
public import Papers.arxiv_2604_20457.Supermodularity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Concrete Intended-Domain Witnesses and Sharpness Counterexample

This module provides unconditional, non-degenerate intended-domain joint non-vacuity witnesses for
all headline results of Cao–Li (*Cluster Vertex Deletion on Chordal Graphs*, `arXiv:2604.20457`),
together with a sharpness counterexample proving that the chordality hypothesis of Theorem 1.2
cannot be dropped:

1. **Signed rational diamond (`K₄ - e`, `n = 4`)** (`diamondInst`): certifies `IsWellFormed`,
   `IsChordal`, exact `ψ = 9/2`, exact `cvd = 1`, `chordalCVDWeight = 1`, positive and negative
   membership in `chordalCVDLanguage` (Theorem 1.1), and `theorem_supermodular` on its 3-clique
   `{0, 1, 2}` (Theorem 1.2).
2. **3-bag clique-path interval graph (`n = 5`)** (`intervalGraph`): certifies `IsCliquePath` on
   `pathGraph 3` and jointly instantiates Proposition 2.1 (`prop_interval_clusters`) and
   Equation (1) (`interval_dp_recurrence`).
3. **4-bag branching star clique-tree chordal graph (3-sun `S₃`, `n = 6`)** (`sunGraph`):
   certifies `IsJunctionTree` on a genuine branching star tree `K_{1,3}` (non-interval chordal
   graph) and jointly instantiates Proposition 3.1 (`prop_chordal_clusters`), Lemma 3.2
   (`lemma_subproblem`), `isSupermodular_dpObjective`, and Equation (2) (`chordal_dp_recurrence`).
4. **Sharpness counterexample (`cycleGraph 5`, `n = 5`)**: proves `¬ (cycleGraph 5).IsChordal` and
   constructs a clique `K = {0, 1}` with weights `![0, 0, 10, 1, 10]` on which
   `g(∅) + g({0, 1}) = 21 < 22 = g({0}) + g({1})`, proving `¬ IsSupermodular` and showing that
   chordality in Theorem 1.2 is strictly necessary.

## Main definitions

* `diamondInst`: signed rational-weighted diamond instance (`n = 4`, weights `[3/2, -1/2, 2, 5/2]`).
* `intervalGraph`, `intervalBag`: 5-vertex interval graph with 3-bag clique path.
* `sunGraph`, `sunTree`, `sunBag`: 6-vertex 3-sun chordal graph with 4-bag star clique tree.
* `cycle5Weights`, `cycle5Clique`: weighted 5-cycle counterexample for Theorem 1.2 sharpness.

## Main results

* `diamondInst_alg_witness`, `diamondInst_supermodular_witness`: joint witnesses for Theorems 1.1
  and 1.2.
* `intervalGraph_witness`: joint witness for Proposition 2.1 and Equation (1).
* `sunGraph_chordal_dp_witness`: joint witness for Proposition 3.1, Lemma 3.2, and Equation (2).
* `not_isSupermodular_cycle5`: strict failure of supermodularity on the non-chordal graph `C₅`.
-/

public section

namespace Papers.arxiv_2604_20457

open SimpleGraph

section DiamondWitness

/-- Signed rational-weighted diamond (`K₄ - e`) instance with `n = 4` vertices and vertex weights
`[3/2, -1/2, 2, 5/2]`. -/
abbrev diamondInst : WeightedGraphInstance :=
  { adj :=
      [ [false, true, true, false],
        [true, false, true, true],
        [true, true, false, true],
        [false, true, true, false] ]
    weights := [3 / 2, -1 / 2, 2, 5 / 2] }

theorem diamondInst_wellFormed : diamondInst.IsWellFormed := by
  rw [WeightedGraphInstance.isWellFormed_iff, isValidAdjMatrix_iff]
  refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
  · intro row hrow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl <;> rfl
  · intro u hu
    rw [adjEntry_eq]
    have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simp at hu; omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  · intro u hu v hv
    rw [adjEntry_eq, adjEntry_eq]
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simp at hu; omega
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simp at hv; omega
    rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;> rfl

theorem diamondInst_toSimpleGraph_eq : diamondInst.toSimpleGraph = diamondGraph := by
  have hvalid : IsValidAdjMatrix diamondInst.adj :=
    ((WeightedGraphInstance.isWellFormed_iff _).mp diamondInst_wellFormed).1
  ext u v
  rw [WeightedGraphInstance.toSimpleGraph_eq, graphOfAdj_adj_iff hvalid, adjEntry_eq,
    diamondGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

theorem diamondInst_chordal : diamondInst.toSimpleGraph.IsChordal := by
  rw [diamondInst_toSimpleGraph_eq]
  exact isChordal_diamondGraph

private lemma diamondInst_setWeight_expand (S : Finset (Fin 4)) :
    setWeight (diamondInst.weightFun : Fin 4 → ℚ) S =
      (if (0 : Fin 4) ∈ S then (3 / 2 : ℚ) else 0) +
      (if (1 : Fin 4) ∈ S then (-1 / 2 : ℚ) else 0) +
      (if (2 : Fin 4) ∈ S then (2 : ℚ) else 0) +
      (if (3 : Fin 4) ∈ S then (5 / 2 : ℚ) else 0) := by
  have hsum : (∑ v ∈ (Finset.univ : Finset (Fin 4)),
      if v ∈ S then (diamondInst.weightFun : Fin 4 → ℚ) v else 0) =
      setWeight (diamondInst.weightFun : Fin 4 → ℚ) S := by
    rw [setWeight_eq, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp
  rw [← hsum, Fin.sum_univ_four]
  have hw0 : (diamondInst.weightFun : Fin 4 → ℚ) 0 = 3 / 2 := by
    rw [WeightedGraphInstance.weightFun_eq]; rfl
  have hw1 : (diamondInst.weightFun : Fin 4 → ℚ) 1 = -1 / 2 := by
    rw [WeightedGraphInstance.weightFun_eq]; rfl
  have hw2 : (diamondInst.weightFun : Fin 4 → ℚ) 2 = 2 := by
    rw [WeightedGraphInstance.weightFun_eq]; rfl
  have hw3 : (diamondInst.weightFun : Fin 4 → ℚ) 3 = 5 / 2 := by
    rw [WeightedGraphInstance.weightFun_eq]; rfl
  rw [hw0, hw1, hw2, hw3]

theorem diamondInst_maxClusterWeight :
    maxClusterWeight diamondInst.toSimpleGraph diamondInst.weightFun = 9 / 2 := by
  have hS_cl : diamondInst.toSimpleGraph.IsClique (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [diamondInst_toSimpleGraph_eq]
    intro a ha b hb hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · rw [diamondGraph_adj]; decide
    · rw [diamondGraph_adj]; decide
    · exact (hne rfl).elim
  have hge : (9 / 2 : ℚ) ≤ maxClusterWeight diamondInst.toSimpleGraph diamondInst.weightFun := by
    have hle := setWeight_le_maxClusterWeight (w := (diamondInst.weightFun : Fin 4 → ℚ))
      (G := (diamondInst.toSimpleGraph : SimpleGraph (Fin 4)))
      (IsClusterSolution.of_isClique hS_cl)
    have hwt : setWeight (diamondInst.weightFun : Fin 4 → ℚ) ({2, 3} : Finset (Fin 4)) = 9 / 2 := by
      rw [diamondInst_setWeight_expand]; norm_num
    linarith
  have hle : maxClusterWeight diamondInst.toSimpleGraph diamondInst.weightFun ≤ 9 / 2 := by
    obtain ⟨S, hS_sol, hS_wt⟩ :=
      exists_optimal_clusterSolution (diamondInst.toSimpleGraph : SimpleGraph (Fin 4))
        (diamondInst.weightFun : Fin 4 → ℚ)
    rw [← hS_wt, diamondInst_setWeight_expand]
    rw [isClusterSolution_iff, diamondInst_toSimpleGraph_eq] at hS_sol
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
    all_goals try (simp only [h0, h1, h2, h3, ↓reduceIte]; norm_num; done)
    all_goals
      exfalso
      have h02 : diamondGraph.Adj 0 2 := by rw [diamondGraph_adj]; decide
      have h23 : diamondGraph.Adj 2 3 := by rw [diamondGraph_adj]; decide
      rcases hS_sol h0 h2 h3 h02 h23 with heq | hadj
      · exact absurd heq (by decide)
      · rw [diamondGraph_adj] at hadj; exact hadj.2 (.inl ⟨rfl, rfl⟩)
  exact le_antisymm hle hge

theorem diamondInst_minClusterDeletionWeight :
    minClusterDeletionWeight diamondInst.toSimpleGraph diamondInst.weightFun = 1 := by
  have hdual := minClusterDeletionWeight_add_maxClusterWeight
    (diamondInst.toSimpleGraph : SimpleGraph (Fin 4)) (diamondInst.weightFun : Fin 4 → ℚ)
  have huniv : setWeight (diamondInst.weightFun : Fin 4 → ℚ) (Finset.univ : Finset (Fin 4)) =
      11 / 2 := by
    rw [diamondInst_setWeight_expand]; norm_num
  have hmax : maxClusterWeight (diamondInst.toSimpleGraph : SimpleGraph (Fin 4))
      (diamondInst.weightFun : Fin 4 → ℚ) = 9 / 2 := diamondInst_maxClusterWeight
  rw [hmax, huniv] at hdual
  change minClusterDeletionWeight (diamondInst.toSimpleGraph : SimpleGraph (Fin 4))
    (diamondInst.weightFun : Fin 4 → ℚ) = 1
  linarith

/-- Joint intended-domain witness for **Theorem 1.1 (`thm:alg`)** on the signed rational diamond
instance `diamondInst`. -/
theorem diamondInst_alg_witness :
    let delBits := chordalCVDSolve diamondInst
    let D : Finset (Fin 4) := Finset.univ.filter fun v ↦ delBits.getD v.1 false = true
    delBits.length = 4 ∧
      IsClusterGraph (diamondInst.toSimpleGraph.induce (D : Set (Fin 4))ᶜ) ∧
      setWeight diamondInst.weightFun D = 1 ∧
      chordalCVDWeight diamondInst = 1 ∧
      (diamondInst, (1 : ℚ)) ∈ chordalCVDLanguage ∧
      (diamondInst, (1 / 2 : ℚ)) ∉ chordalCVDLanguage := by
  obtain ⟨hlen, hcl, hwt⟩ := chordalCVDSolve_correct diamondInst_wellFormed diamondInst_chordal
  have hcvd := chordalCVDWeight_eq diamondInst_wellFormed diamondInst_chordal
  rw [diamondInst_minClusterDeletionWeight] at hwt hcvd
  refine ⟨hlen, hcl, hwt, hcvd, ?_, ?_⟩
  · rw [mem_chordalCVDLanguage_iff, diamondInst_minClusterDeletionWeight]
    exact ⟨diamondInst_wellFormed, diamondInst_chordal, le_rfl⟩
  · rw [mem_chordalCVDLanguage_iff, diamondInst_minClusterDeletionWeight]
    rintro ⟨_, _, hle⟩
    norm_num at hle

/-- Joint intended-domain witness for **Theorem 1.2 (`thm:submodular`)** on the signed rational
diamond graph with its 3-clique `K = {0, 1, 2}`. -/
theorem diamondInst_supermodular_witness :
    let K : Finset (Fin 4) := {0, 1, 2}
    IsSupermodular (fun X : Finset K ↦
      clusterWeightWith diamondGraph diamondInst.weightFun
        (X.map ⟨Subtype.val, Subtype.val_injective⟩)) ∧
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun X : Finset K ↦
      -clusterWeightWith diamondGraph diamondInst.weightFun
        (X.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  have hK : diamondGraph.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb hne
    rw [diamondGraph_adj]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  exact ⟨theorem_supermodular isChordal_diamondGraph (diamondInst.weightFun : Fin 4 → ℚ) hK,
    isSubmodular_neg_clusterWeightWith isChordal_diamondGraph (diamondInst.weightFun : Fin 4 → ℚ)
      hK⟩

end DiamondWitness

section IntervalWitness

/-- 5-vertex interval graph formed by 3 overlapping triangles `{0,1,2}`, `{1,2,3}`, `{2,3,4}`
(`u ~ v` iff `0 < |u - v| ≤ 2`). -/
def intervalGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ u.1 ≤ v.1 + 2 ∧ v.1 ≤ u.1 + 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The 3-bag clique path `K₁ = {0,1,2}`, `K₂ = {1,2,3}`, `K₃ = {2,3,4}` of `intervalGraph`. -/
def intervalBag (i : Fin 3) : Set (Fin 5) :=
  {v | i.1 ≤ v.1 ∧ v.1 ≤ i.1 + 2}

theorem intervalGraph_isCliquePath : IsCliquePath intervalGraph 3 intervalBag := by
  rw [isCliquePath_iff, SimpleGraph.isJunctionTree_iff]
  have hpar3 : IsValidParentList ([none, some 0, some 1] : List (Option ℕ)) :=
    ⟨by decide, rfl, fun i h0 hlt ↦ by
      have : i = 1 ∨ i = 2 := by simp at hlt; omega
      rcases this with rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩⟩
  have hpath3_eq : treeOfParents ([none, some 0, some 1] : List (Option ℕ)) = pathGraph 3 := by
    ext i j
    rw [treeOfParents_adj_iff, pathGraph_adj]
    fin_cases i <;> fin_cases j <;> decide
  have hpath3_tree : (pathGraph 3).IsTree := hpath3_eq ▸ treeOfParents_isTree hpar3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨hpath3_tree, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases v
      · exact ⟨0, by dsimp [intervalBag]; omega⟩
      · exact ⟨0, by dsimp [intervalBag]; omega⟩
      · exact ⟨0, by dsimp [intervalBag]; omega⟩
      · exact ⟨1, by dsimp [intervalBag]; omega⟩
      · exact ⟨2, by dsimp [intervalBag]; omega⟩
    · intro u v huv
      fin_cases u <;> fin_cases v
      all_goals
        dsimp only at huv ⊢
        first
        | exact ⟨0, by dsimp [intervalBag]; omega, by dsimp [intervalBag]; omega⟩
        | exact ⟨1, by dsimp [intervalBag]; omega, by dsimp [intervalBag]; omega⟩
        | exact ⟨2, by dsimp [intervalBag]; omega, by dsimp [intervalBag]; omega⟩
        | (exfalso; dsimp [intervalGraph] at huv; omega)
    · intro v
      have h01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (.inl rfl)
      have h12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (.inl rfl)
      intro ⟨i, hi⟩ ⟨j, hj⟩
      fin_cases v <;> fin_cases i <;> fin_cases j
      all_goals
        dsimp only at hi hj ⊢
        first
        | exact SimpleGraph.Reachable.refl _
        | exact SimpleGraph.Adj.reachable h01
        | exact SimpleGraph.Adj.reachable h01.symm
        | exact SimpleGraph.Adj.reachable h12
        | exact SimpleGraph.Adj.reachable h12.symm
        | exact (SimpleGraph.Adj.reachable
            (v := (⟨1, by dsimp [intervalBag]; omega⟩ : {t : Fin 3 // _})) h01).trans
            (SimpleGraph.Adj.reachable h12)
        | exact (SimpleGraph.Adj.reachable
            (v := (⟨1, by dsimp [intervalBag]; omega⟩ : {t : Fin 3 // _})) h12.symm).trans
            (SimpleGraph.Adj.reachable h01.symm)
        | (exfalso; dsimp [intervalBag] at hi; omega)
        | (exfalso; dsimp [intervalBag] at hj; omega)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; have h0 := (Set.ext_iff.mp hij 0).mp (by dsimp [intervalBag]; omega)
      dsimp [intervalBag] at h0; omega
    · exfalso; have h0 := (Set.ext_iff.mp hij 0).mp (by dsimp [intervalBag]; omega)
      dsimp [intervalBag] at h0; omega
    · exfalso; have h0 := (Set.ext_iff.mp hij 0).mpr (by dsimp [intervalBag]; omega)
      dsimp [intervalBag] at h0; omega
    · rfl
    · exfalso; have h1 := (Set.ext_iff.mp hij 1).mp (by dsimp [intervalBag]; omega)
      dsimp [intervalBag] at h1; omega
    · exfalso; have h0 := (Set.ext_iff.mp hij 0).mpr (by dsimp [intervalBag]; omega)
      dsimp [intervalBag] at h0; omega
    · exfalso; have h1 := (Set.ext_iff.mp hij 1).mpr (by dsimp [intervalBag]; omega)
      dsimp [intervalBag] at h1; omega
    · rfl
  · intro i
    rw [SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨fun a ha b hb hne ↦ ⟨hne, by dsimp [intervalBag] at ha hb; omega,
      by dsimp [intervalBag] at ha hb; omega⟩, fun x hx ↦ ?_⟩
    fin_cases i <;> fin_cases x
    all_goals
      dsimp only at hx ⊢
      first
      | exact ⟨0, by dsimp [intervalBag]; omega, fun h ↦ by dsimp [intervalGraph] at h; omega⟩
      | exact ⟨1, by dsimp [intervalBag]; omega, fun h ↦ by dsimp [intervalGraph] at h; omega⟩
      | exact ⟨2, by dsimp [intervalBag]; omega, fun h ↦ by dsimp [intervalGraph] at h; omega⟩
      | exact ⟨3, by dsimp [intervalBag]; omega, fun h ↦ by dsimp [intervalGraph] at h; omega⟩
      | exact ⟨4, by dsimp [intervalBag]; omega, fun h ↦ by dsimp [intervalGraph] at h; omega⟩
  · intro C hC
    have hcl := hC.prop
    by_cases h0 : (0 : Fin 5) ∈ C
    · refine ⟨0, (hC.eq_of_le (fun a ha b hb hne ↦ ⟨hne, by dsimp [intervalBag] at ha hb; omega,
          by dsimp [intervalBag] at ha hb; omega⟩) ?_).symm⟩
      intro v hv
      rcases eq_or_ne v 0 with rfl | hne
      · dsimp [intervalBag]; omega
      · have hadj := hcl hv h0 hne
        dsimp [intervalGraph, intervalBag] at hadj ⊢
        omega
    · by_cases h4 : (4 : Fin 5) ∈ C
      · refine ⟨2, (hC.eq_of_le (fun a ha b hb hne ↦ ⟨hne, by dsimp [intervalBag] at ha hb; omega,
            by dsimp [intervalBag] at ha hb; omega⟩) ?_).symm⟩
        intro v hv
        rcases eq_or_ne v 4 with rfl | hne
        · dsimp [intervalBag]; omega
        · have hadj := hcl hv h4 hne
          dsimp [intervalGraph, intervalBag] at hadj ⊢
          omega
      · refine ⟨1, (hC.eq_of_le (fun a ha b hb hne ↦ ⟨hne, by dsimp [intervalBag] at ha hb; omega,
            by dsimp [intervalBag] at ha hb; omega⟩) ?_).symm⟩
        intro v hv
        fin_cases v
        · exact (h0 hv).elim
        · dsimp [intervalBag]; omega
        · dsimp [intervalBag]; omega
        · dsimp [intervalBag]; omega
        · exact (h4 hv).elim

/-- Joint intended-domain witness for **Proposition 2.1 (`lem:clusters`)** and **Equation (1)
(`eq:dp-cvd-interval`)** on the 5-vertex, 3-bag interval graph `intervalGraph`. -/
theorem intervalGraph_witness :
    let w : Fin 5 → ℚ := ![1, 2, 3, 2, 1]
    (∃ q ∈ Finset.Icc 1 3,
      ({0, 1} : Finset (Fin 5)) ⊆ cliquePathBag intervalBag q \ cliquePathBag intervalBag 4) ∧
    maxClusterWeightOn intervalGraph w (intervalSubVerts intervalBag 3) =
      ((Finset.range 3).attach.image fun i ↦
        maxClusterWeightOn intervalGraph w (intervalSubVerts intervalBag i.1) +
          ((Finset.Icc (i.1 + 1) 3).image fun j ↦
            maxCliqueWeightOn intervalGraph w
              (cliquePathBag intervalBag j \
                (cliquePathBag intervalBag i.1 ∪ cliquePathBag intervalBag 4))).max'
            (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr (by
              have := Finset.mem_range.mp i.2; omega)))).max'
        (Finset.image_nonempty.mpr (Finset.attach_nonempty_iff.mpr
          (Finset.nonempty_range_iff.mpr (by omega)))) := by
  have hS_sub : ({0, 1, 4} : Finset (Fin 5)) ⊆ intervalSubVerts intervalBag 3 := by
    rw [intervalSubVerts_full intervalGraph_isCliquePath]
    exact Finset.subset_univ _
  have hC_cl : IsClusterOf intervalGraph ({0, 1, 4} : Finset (Fin 5)) {0, 1} := by
    rw [isClusterOf_iff]
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro a ha b hb hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨hne, by omega, by omega⟩
      · exact ⟨hne, by omega, by omega⟩
      · exact (hne rfl).elim
    · intro u hu v hv hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
      · exfalso; dsimp [intervalGraph] at hadj; omega
      · exact .inl rfl
      · exact .inr rfl
      · exfalso; dsimp [intervalGraph] at hadj; omega
  exact ⟨prop_interval_clusters intervalGraph_isCliquePath (by omega) hS_sub hC_cl,
    interval_dp_recurrence (![1, 2, 3, 2, 1]) intervalGraph_isCliquePath (by omega)⟩

end IntervalWitness

section BranchingChordalWitness

/-- 6-vertex 3-sun (`S₃`) chordal graph: central triangle `{0, 1, 2}` plus three degree-2
vertices `3 ~ {0, 1}`, `4 ~ {1, 2}`, `5 ~ {0, 2}`. Its clique tree is the branching star `K_{1,3}`,
making it a genuine non-interval chordal graph. -/
def sunGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 5 ∧ (v = 0 ∨ v = 2))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- The branching star tree `K_{1,3}` on `Fin 4` rooted at `0` with leaves `1, 2, 3`. -/
def sunTree : SimpleGraph (Fin 4) :=
  treeOfParents ([none, some 0, some 0, some 0] : List (Option ℕ))

/-- The 4 maximal cliques of `sunGraph`: root bag `0 = {0,1,2}` and leaf bags `1 = {0,1,3}`,
`2 = {1,2,4}`, `3 = {0,2,5}`. -/
def sunBag (i : Fin 4) : Set (Fin 6) :=
  match i with
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {0, 1, 3}
  | ⟨2, _⟩ => {1, 2, 4}
  | ⟨3, _⟩ => {0, 2, 5}

theorem sunGraph_isJunctionTree : sunGraph.IsJunctionTree sunTree sunBag := by
  rw [SimpleGraph.isJunctionTree_iff]
  have hpar4 : IsValidParentList ([none, some 0, some 0, some 0] : List (Option ℕ)) :=
    ⟨by decide, rfl, fun i h0 hlt ↦ by
      have : i = 1 ∨ i = 2 ∨ i = 3 := by simp at hlt; omega
      rcases this with rfl | rfl | rfl <;> exact ⟨0, by omega, rfl⟩⟩
  have htree : sunTree.IsTree := treeOfParents_isTree hpar4
  have h01 : sunTree.Adj 0 1 := by
    rw [sunTree, treeOfParents_adj_iff]; exact ⟨by decide, .inr rfl⟩
  have h02 : sunTree.Adj 0 2 := by
    rw [sunTree, treeOfParents_adj_iff]; exact ⟨by decide, .inr rfl⟩
  have h03 : sunTree.Adj 0 3 := by
    rw [sunTree, treeOfParents_adj_iff]; exact ⟨by decide, .inr rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨htree, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases v
      · exact ⟨0, by simp [sunBag]⟩
      · exact ⟨0, by simp [sunBag]⟩
      · exact ⟨0, by simp [sunBag]⟩
      · exact ⟨1, by simp [sunBag]⟩
      · exact ⟨2, by simp [sunBag]⟩
      · exact ⟨3, by simp [sunBag]⟩
    · intro u v huv
      fin_cases u <;> fin_cases v
      all_goals
        dsimp only at huv ⊢
        first
        | exact ⟨0, by dsimp [sunBag]; decide, by dsimp [sunBag]; decide⟩
        | exact ⟨1, by dsimp [sunBag]; decide, by dsimp [sunBag]; decide⟩
        | exact ⟨2, by dsimp [sunBag]; decide, by dsimp [sunBag]; decide⟩
        | exact ⟨3, by dsimp [sunBag]; decide, by dsimp [sunBag]; decide⟩
        | (exfalso; exact absurd huv (by dsimp [sunGraph]; decide))
    · intro v ⟨i, hi⟩ ⟨j, hj⟩
      fin_cases v <;> fin_cases i <;> fin_cases j
      all_goals
        dsimp only at hi hj ⊢
        first
        | exact SimpleGraph.Reachable.refl _
        | exact SimpleGraph.Adj.reachable h01
        | exact SimpleGraph.Adj.reachable h01.symm
        | exact SimpleGraph.Adj.reachable h02
        | exact SimpleGraph.Adj.reachable h02.symm
        | exact SimpleGraph.Adj.reachable h03
        | exact SimpleGraph.Adj.reachable h03.symm
        | exact (SimpleGraph.Adj.reachable
            (v := (⟨0, by dsimp [sunBag]; decide⟩ : {t : Fin 4 // _})) h01.symm).trans
            (SimpleGraph.Adj.reachable h02)
        | exact (SimpleGraph.Adj.reachable
            (v := (⟨0, by dsimp [sunBag]; decide⟩ : {t : Fin 4 // _})) h02.symm).trans
            (SimpleGraph.Adj.reachable h01)
        | exact (SimpleGraph.Adj.reachable
            (v := (⟨0, by dsimp [sunBag]; decide⟩ : {t : Fin 4 // _})) h01.symm).trans
            (SimpleGraph.Adj.reachable h03)
        | exact (SimpleGraph.Adj.reachable
            (v := (⟨0, by dsimp [sunBag]; decide⟩ : {t : Fin 4 // _})) h03.symm).trans
            (SimpleGraph.Adj.reachable h01)
        | exact (SimpleGraph.Adj.reachable
            (v := (⟨0, by dsimp [sunBag]; decide⟩ : {t : Fin 4 // _})) h02.symm).trans
            (SimpleGraph.Adj.reachable h03)
        | exact (SimpleGraph.Adj.reachable
            (v := (⟨0, by dsimp [sunBag]; decide⟩ : {t : Fin 4 // _})) h03.symm).trans
            (SimpleGraph.Adj.reachable h02)
        | (exfalso; exact absurd hi (by dsimp [sunBag]; decide))
        | (exfalso; exact absurd hj (by dsimp [sunBag]; decide))
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | rfl | (
      exfalso
      first
      | (have h := Set.ext_iff.mp hij 3; dsimp [sunBag] at h
         exact absurd (h.mp (by decide)) (by decide))
      | (have h := Set.ext_iff.mp hij 3; dsimp [sunBag] at h
         exact absurd (h.mpr (by decide)) (by decide))
      | (have h := Set.ext_iff.mp hij 4; dsimp [sunBag] at h
         exact absurd (h.mp (by decide)) (by decide))
      | (have h := Set.ext_iff.mp hij 4; dsimp [sunBag] at h
         exact absurd (h.mpr (by decide)) (by decide))
      | (have h := Set.ext_iff.mp hij 5; dsimp [sunBag] at h
         exact absurd (h.mp (by decide)) (by decide))
      | (have h := Set.ext_iff.mp hij 5; dsimp [sunBag] at h
         exact absurd (h.mpr (by decide)) (by decide)))
  · intro i
    rw [SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨fun a ha b hb hne ↦ ?_, fun x hx ↦ ?_⟩
    · fin_cases i <;> fin_cases a <;> fin_cases b <;>
        (dsimp only [sunBag, sunGraph] at ha hb hne ⊢; revert ha hb hne; decide)
    · fin_cases i <;> fin_cases x
      all_goals
        dsimp only at hx ⊢
        first
        | exact ⟨0, by dsimp [sunBag]; decide, by dsimp [sunGraph]; decide⟩
        | exact ⟨1, by dsimp [sunBag]; decide, by dsimp [sunGraph]; decide⟩
        | exact ⟨2, by dsimp [sunBag]; decide, by dsimp [sunGraph]; decide⟩
        | exact ⟨3, by dsimp [sunBag]; decide, by dsimp [sunGraph]; decide⟩
        | exact ⟨4, by dsimp [sunBag]; decide, by dsimp [sunGraph]; decide⟩
        | exact ⟨5, by dsimp [sunBag]; decide, by dsimp [sunGraph]; decide⟩
  · intro C hC
    have hcl := hC.prop
    have hbag_cl : ∀ i : Fin 4, sunGraph.IsClique (sunBag i) := fun i a ha b hb hne ↦ by
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        (dsimp only at ha hb hne ⊢; simp [sunBag, sunGraph] at ha hb hne ⊢)
    by_cases h3 : (3 : Fin 6) ∈ C
    · refine ⟨1, (hC.eq_of_le (hbag_cl 1) ?_).symm⟩
      intro v hv
      rcases eq_or_ne v 3 with rfl | hne
      · simp [sunBag]
      · have hadj := hcl hv h3 hne; fin_cases v <;> simp [sunGraph, sunBag] at hadj ⊢
    · by_cases h4 : (4 : Fin 6) ∈ C
      · refine ⟨2, (hC.eq_of_le (hbag_cl 2) ?_).symm⟩
        intro v hv
        rcases eq_or_ne v 4 with rfl | hne
        · simp [sunBag]
        · have hadj := hcl hv h4 hne; fin_cases v <;> simp [sunGraph, sunBag] at hadj ⊢
      · by_cases h5 : (5 : Fin 6) ∈ C
        · refine ⟨3, (hC.eq_of_le (hbag_cl 3) ?_).symm⟩
          intro v hv
          rcases eq_or_ne v 5 with rfl | hne
          · simp [sunBag]
          · have hadj := hcl hv h5 hne; fin_cases v <;> simp [sunGraph, sunBag] at hadj ⊢
        · refine ⟨0, (hC.eq_of_le (hbag_cl 0) ?_).symm⟩
          intro v hv
          fin_cases v
          · simp [sunBag]
          · simp [sunBag]
          · simp [sunBag]
          · exact (h3 hv).elim
          · exact (h4 hv).elim
          · exact (h5 hv).elim

/-- Joint intended-domain witness for **Proposition 3.1 (`lem:chordal-clusters`)**, **Lemma 3.2
(`lem:subproblem`)**, `isSupermodular_dpObjective`, and **Equation (2) (`eq:2`)** on the
non-interval branching 3-sun chordal graph `sunGraph` with star clique tree `K_{1,3}`. -/
theorem sunGraph_chordal_dp_witness :
    let w : Fin 6 → ℚ := ![2, 1, 2, 3, 3, 3]
    let R : Fin 4 := 0
    let Q : Fin 4 := 1
    let C₀ : Finset (Fin 6) := {0, 3}
    (∃ Q' ∈ subtreeNodes sunGraph_isJunctionTree R R,
      C₀ ⊆ bagFinset sunBag Q' \ parentBag sunGraph_isJunctionTree R R) ∧
    (∀ A : (sunGraph.induce
        ((subVerts sunGraph_isJunctionTree R R \
          closedNeighborFinset sunGraph C₀ : Finset (Fin 6)) : Set (Fin 6))).ConnectedComponent,
      ∃ Q' ∈ subtreeNodes sunGraph_isJunctionTree R R, Q' ≠ R ∧
        ∃ A' : (sunGraph.induce
          (subVerts sunGraph_isJunctionTree R Q' : Set (Fin 6))).ConnectedComponent,
          Subtype.val '' A.supp = Subtype.val '' A'.supp) ∧
    IsSupermodular (fun X : Finset ((bagFinset sunBag Q \
        parentBag sunGraph_isJunctionTree R R).erase 0) ↦
      dpObjective sunGraph_isJunctionTree w R R 0
        (X.map ⟨Subtype.val, Subtype.val_injective⟩)) ∧
    ((∑ Z ∈ childrenNodes sunGraph_isJunctionTree R R, subVal sunGraph_isJunctionTree w R Z) ≤
        subVal sunGraph_isJunctionTree w R R ∧
      (subVal sunGraph_isJunctionTree w R R =
          ∑ Z ∈ childrenNodes sunGraph_isJunctionTree R R, subVal sunGraph_isJunctionTree w R Z ∨
        ∃ Q' ∈ subtreeNodes sunGraph_isJunctionTree R R,
          ∃ v ∈ (bagFinset sunBag Q' ∩ bagFinset sunBag R) \ parentBag sunGraph_isJunctionTree R R,
            ∃ X ⊆ (bagFinset sunBag Q' \ parentBag sunGraph_isJunctionTree R R).erase v,
              subVal sunGraph_isJunctionTree w R R =
                dpObjective sunGraph_isJunctionTree w R R v X)) := by
  let w : Fin 6 → ℚ := ![2, 1, 2, 3, 3, 3]
  let R : Fin 4 := 0
  let Q : Fin 4 := 1
  let C₀ : Finset (Fin 6) := {0, 3}
  let S₀ : Finset (Fin 6) := {0, 3, 4}
  have hS₀_sub : S₀ ⊆ subVerts sunGraph_isJunctionTree R R := by
    rw [subVerts_root]; exact Finset.subset_univ _
  have hC₀_cl : sunGraph.IsClique (C₀ : Set (Fin 6)) := by
    intro a ha b hb hne
    simp only [C₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact (hne rfl).elim | simp [sunGraph]
  have hC₀_of : IsClusterOf sunGraph S₀ C₀ := by
    rw [isClusterOf_iff]
    refine ⟨by decide, by decide, hC₀_cl, fun u hu v hv hadj ↦ ?_⟩
    simp only [C₀, S₀, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [sunGraph] at hadj ⊢
  have hC₀_R : (C₀ ∩ bagFinset sunBag R).Nonempty :=
    ⟨0, Finset.mem_inter.mpr ⟨by simp [C₀], mem_bagFinset.mpr (by simp [R, sunBag])⟩⟩
  have hQ_sub : Q ∈ subtreeNodes sunGraph_isJunctionTree R R :=
    mem_subtreeNodes.mpr (sunGraph_isJunctionTree.isTree.isAncestor_root R Q)
  have h0_in : (0 : Fin 6) ∈ (bagFinset sunBag Q ∩ bagFinset sunBag R) \
      parentBag sunGraph_isJunctionTree R R := by
    rw [parentBag_root, Finset.sdiff_empty, Finset.mem_inter, mem_bagFinset, mem_bagFinset]
    exact ⟨by simp [Q, sunBag], by simp [R, sunBag]⟩
  have hrec := chordal_dp_recurrence sunGraph_isJunctionTree w R R
  exact ⟨prop_chordal_clusters sunGraph_isJunctionTree R R hS₀_sub hC₀_of,
    fun A ↦ by
      obtain ⟨Q', hQ', hne, A', hA'⟩ := lemma_subproblem sunGraph_isJunctionTree R R hC₀_cl hC₀_R A
      exact ⟨Q', hQ', hne, A', hA'⟩,
    isSupermodular_dpObjective sunGraph_isJunctionTree w R R Q hQ_sub h0_in,
    ⟨hrec.1, hrec.2.2⟩⟩

end BranchingChordalWitness

section SharpnessCounterexample

/-- Vertex weights `w = ![0, 0, 10, 1, 10]` on `cycleGraph 5` breaking supermodularity on the
clique `K = {0, 1}`. -/
def cycle5Weights : Fin 5 → ℚ := ![0, 0, 10, 1, 10]

/-- Edge clique `K = {0, 1}` of `cycleGraph 5`. -/
def cycle5Clique : Finset (Fin 5) := {0, 1}

theorem cycle5_not_chordal : ¬ (cycleGraph 5).IsChordal :=
  not_isChordal_cycleGraph_five

theorem cycle5Clique_isClique : (cycleGraph 5).IsClique (cycle5Clique : Set (Fin 5)) := by
  intro a ha b hb hne
  simp only [cycle5Clique, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hne rfl).elim
  · rw [cycleGraph_adj]; decide
  · rw [cycleGraph_adj]; decide
  · exact (hne rfl).elim

private lemma cycle5_setWeight_expand (S : Finset (Fin 5)) :
    setWeight cycle5Weights S =
      (if (2 : Fin 5) ∈ S then (10 : ℚ) else 0) +
      (if (3 : Fin 5) ∈ S then (1 : ℚ) else 0) +
      (if (4 : Fin 5) ∈ S then (10 : ℚ) else 0) := by
  have hsum : ∑ x ∈ Finset.univ, (if x ∈ S then cycle5Weights x else 0) =
      ∑ x ∈ S, cycle5Weights x := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [setWeight_eq, ← hsum, Fin.sum_univ_five]
  have hw0 : cycle5Weights 0 = 0 := rfl
  have hw1 : cycle5Weights 1 = 0 := rfl
  have hw2 : cycle5Weights 2 = 10 := rfl
  have hw3 : cycle5Weights 3 = 1 := rfl
  have hw4 : cycle5Weights 4 = 10 := rfl
  rw [hw0, hw1, hw2, hw3, hw4]
  simp only [ite_self, zero_add]

private lemma cycle5_g_empty : clusterWeightWith (cycleGraph 5) cycle5Weights ∅ = 20 := by
  have hge : (20 : ℚ) ≤ clusterWeightWith (cycleGraph 5) cycle5Weights ∅ := by
    have hsol : IsClusterSolutionWith (cycleGraph 5) ∅ {2, 4} := by
      rw [isClusterSolutionWith_iff]
      refine ⟨?_, Finset.empty_subset _, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      rw [isClusterSolution_iff]
      intro a b c ha hb hc hab hbc
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        (rw [cycleGraph_adj] at hab; simp at hab)
    have hle := setWeight_le_clusterWeightWith (w := cycle5Weights) hsol
    have hwt : setWeight cycle5Weights ({2, 4} : Finset (Fin 5)) = 20 := by
      rw [cycle5_setWeight_expand]; norm_num
    linarith
  have hle : clusterWeightWith (cycleGraph 5) cycle5Weights ∅ ≤ 20 := by
    obtain ⟨S, hS_valid, hS_wt⟩ :=
      exists_optimal_clusterSolutionWith cycle5Weights (G := cycleGraph 5)
        (X := (∅ : Finset (Fin 5))) (by simp)
    rw [isClusterSolutionWith_iff] at hS_valid
    rw [← hS_wt, cycle5_setWeight_expand]
    have hS_sol := hS_valid.1
    rw [isClusterSolution_iff] at hS_sol
    by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S <;>
      by_cases h4 : (4 : Fin 5) ∈ S
    · exfalso
      have h23 : (cycleGraph 5).Adj 2 3 := by rw [cycleGraph_adj]; decide
      have h34 : (cycleGraph 5).Adj 3 4 := by rw [cycleGraph_adj]; decide
      rcases hS_sol h2 h3 h4 h23 h34 with heq | hadj
      · exact absurd heq (by decide)
      · rw [cycleGraph_adj] at hadj; simp at hadj
    all_goals (simp only [h2, h3, h4, ↓reduceIte]; norm_num)
  exact le_antisymm hle hge

private lemma cycle5_isClusterSolution_edge_iso {a b c : Fin 5}
    (hac : ¬ (cycleGraph 5).Adj a c) (hbc : ¬ (cycleGraph 5).Adj b c) :
    IsClusterSolution (cycleGraph 5) {a, b, c} := by
  have hca : ¬ (cycleGraph 5).Adj c a := fun h ↦ hac h.symm
  have hcb : ¬ (cycleGraph 5).Adj c b := fun h ↦ hbc h.symm
  rw [isClusterSolution_iff]
  intro x y z hx hy hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact .inl rfl
    | exact absurd hxy (SimpleGraph.irrefl _)
    | exact absurd hyz (SimpleGraph.irrefl _)
    | exact absurd hxy hac
    | exact absurd hxy hca
    | exact absurd hxy hbc
    | exact absurd hxy hcb
    | exact absurd hyz hac
    | exact absurd hyz hbc

private lemma cycle5_isClusterSolutionWith_iso {a b c : Fin 5}
    (hac : ¬ (cycleGraph 5).Adj a c) (hbc : ¬ (cycleGraph 5).Adj b c) :
    IsClusterSolutionWith (cycleGraph 5) {c} {a, b, c} := by
  rw [isClusterSolutionWith_iff]
  refine ⟨cycle5_isClusterSolution_edge_iso hac hbc, by simp, fun u hu v hv hadj ↦ ?_⟩
  simp only [Finset.mem_singleton] at hu; subst hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact absurd hadj.symm hac
  · exact absurd hadj.symm hbc
  · exact Finset.mem_singleton_self _

private lemma cycle5_isClusterSolutionWith_edge {a b c : Fin 5}
    (hac : ¬ (cycleGraph 5).Adj a c) (hbc : ¬ (cycleGraph 5).Adj b c) :
    IsClusterSolutionWith (cycleGraph 5) {a, b} {a, b, c} := by
  rw [isClusterSolutionWith_iff]
  refine ⟨cycle5_isClusterSolution_edge_iso hac hbc, ?_, fun u hu v hv hadj ↦ ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd hadj hac
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd hadj hbc

private lemma cycle5_g_zero : clusterWeightWith (cycleGraph 5) cycle5Weights {0} = 11 := by
  have hge : (11 : ℚ) ≤ clusterWeightWith (cycleGraph 5) cycle5Weights {0} := by
    have hsol : IsClusterSolutionWith (cycleGraph 5) {0} {2, 3, 0} :=
      cycle5_isClusterSolutionWith_iso
        (by rw [cycleGraph_adj]; decide) (by rw [cycleGraph_adj]; decide)
    have hle := setWeight_le_clusterWeightWith (w := cycle5Weights) hsol
    have hwt : setWeight cycle5Weights ({2, 3, 0} : Finset (Fin 5)) = 11 := by
      rw [cycle5_setWeight_expand]; norm_num
    linarith
  have hle : clusterWeightWith (cycleGraph 5) cycle5Weights {0} ≤ 11 := by
    obtain ⟨S, hS_valid, hS_wt⟩ :=
      exists_optimal_clusterSolutionWith cycle5Weights (G := cycleGraph 5)
        (X := ({0} : Finset (Fin 5))) (by simp)
    rw [isClusterSolutionWith_iff] at hS_valid
    rw [← hS_wt, cycle5_setWeight_expand]
    have h4 : (4 : Fin 5) ∉ S := fun h4S ↦ by
      have h40 := hS_valid.2.2 0 (by simp) 4 h4S (by rw [cycleGraph_adj]; decide)
      simp at h40
    by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S <;>
      (simp only [h2, h3, h4, ↓reduceIte]; norm_num)
  exact le_antisymm hle hge

private lemma cycle5_g_one : clusterWeightWith (cycleGraph 5) cycle5Weights {1} = 11 := by
  have hge : (11 : ℚ) ≤ clusterWeightWith (cycleGraph 5) cycle5Weights {1} := by
    have hsol : IsClusterSolutionWith (cycleGraph 5) {1} {3, 4, 1} :=
      cycle5_isClusterSolutionWith_iso
        (by rw [cycleGraph_adj]; decide) (by rw [cycleGraph_adj]; decide)
    have hle := setWeight_le_clusterWeightWith (w := cycle5Weights) hsol
    have hwt : setWeight cycle5Weights ({3, 4, 1} : Finset (Fin 5)) = 11 := by
      rw [cycle5_setWeight_expand]; norm_num
    linarith
  have hle : clusterWeightWith (cycleGraph 5) cycle5Weights {1} ≤ 11 := by
    obtain ⟨S, hS_valid, hS_wt⟩ :=
      exists_optimal_clusterSolutionWith cycle5Weights (G := cycleGraph 5)
        (X := ({1} : Finset (Fin 5))) (by simp)
    rw [isClusterSolutionWith_iff] at hS_valid
    rw [← hS_wt, cycle5_setWeight_expand]
    have h2 : (2 : Fin 5) ∉ S := fun h2S ↦ by
      have h21 := hS_valid.2.2 1 (by simp) 2 h2S (by rw [cycleGraph_adj]; decide)
      simp at h21
    by_cases h3 : (3 : Fin 5) ∈ S <;> by_cases h4 : (4 : Fin 5) ∈ S <;>
      (simp only [h2, h3, h4, ↓reduceIte]; norm_num)
  exact le_antisymm hle hge

private lemma cycle5_g_pair : clusterWeightWith (cycleGraph 5) cycle5Weights {0, 1} = 1 := by
  have hge : (1 : ℚ) ≤ clusterWeightWith (cycleGraph 5) cycle5Weights {0, 1} := by
    have hsol : IsClusterSolutionWith (cycleGraph 5) {0, 1} {0, 1, 3} :=
      cycle5_isClusterSolutionWith_edge
        (by rw [cycleGraph_adj]; decide) (by rw [cycleGraph_adj]; decide)
    have hle := setWeight_le_clusterWeightWith (w := cycle5Weights) hsol
    have hwt : setWeight cycle5Weights ({0, 1, 3} : Finset (Fin 5)) = 1 := by
      rw [cycle5_setWeight_expand]; norm_num
    linarith
  have hle : clusterWeightWith (cycleGraph 5) cycle5Weights {0, 1} ≤ 1 := by
    obtain ⟨S, hS_valid, hS_wt⟩ :=
      exists_optimal_clusterSolutionWith cycle5Weights (G := cycleGraph 5)
        (X := cycle5Clique) cycle5Clique_isClique
    rw [isClusterSolutionWith_iff] at hS_valid
    change clusterWeightWith (cycleGraph 5) cycle5Weights cycle5Clique ≤ 1
    rw [← hS_wt, cycle5_setWeight_expand]
    have h2 : (2 : Fin 5) ∉ S := fun h2S ↦ by
      have h21 := hS_valid.2.2 1 (by decide) 2 h2S (by rw [cycleGraph_adj]; decide)
      simp [cycle5Clique] at h21
    have h4 : (4 : Fin 5) ∉ S := fun h4S ↦ by
      have h40 := hS_valid.2.2 0 (by decide) 4 h4S (by rw [cycleGraph_adj]; decide)
      simp [cycle5Clique] at h40
    by_cases h3 : (3 : Fin 5) ∈ S <;> (simp only [h2, h3, h4, ↓reduceIte]; norm_num)
  exact le_antisymm hle hge

/-- **Sharpness of chordality in Theorem 1.2 (`thm:submodular`)**: on the non-chordal 5-cycle
`cycleGraph 5` with weights `![0, 0, 10, 1, 10]` and clique `K = {0, 1}`, the cluster-weight
function `g` strictly fails supermodularity (`g(∅) + g({0, 1}) = 21 < 22 = g({0}) + g({1})`). -/
theorem not_isSupermodular_cycle5 :
    ¬ IsSupermodular (fun X : Finset cycle5Clique ↦
      clusterWeightWith (cycleGraph 5) cycle5Weights
        (X.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  rw [isSupermodular_iff]
  intro hsup
  let e0 : cycle5Clique := ⟨0, by decide⟩
  let e1 : cycle5Clique := ⟨1, by decide⟩
  have hspec := hsup ({e0} : Finset cycle5Clique) ({e1} : Finset cycle5Clique)
  have hm0 : ({e0} : Finset cycle5Clique).map ⟨Subtype.val, Subtype.val_injective⟩ = {0} := by
    ext x; simp [e0]
  have hm1 : ({e1} : Finset cycle5Clique).map ⟨Subtype.val, Subtype.val_injective⟩ = {1} := by
    ext x; simp [e1]
  have hmu : ({e0} ∪ {e1} : Finset cycle5Clique).map ⟨Subtype.val, Subtype.val_injective⟩ =
      {0, 1} := by
    ext x; simp [e0, e1]
  have hmi : ({e0} ∩ {e1} : Finset cycle5Clique).map ⟨Subtype.val, Subtype.val_injective⟩ = ∅ := by
    ext x; simp [e0, e1]
  rw [hm0, hm1, hmu, hmi, cycle5_g_zero, cycle5_g_one, cycle5_g_pair, cycle5_g_empty] at hspec
  norm_num at hspec

end SharpnessCounterexample

end Papers.arxiv_2604_20457
