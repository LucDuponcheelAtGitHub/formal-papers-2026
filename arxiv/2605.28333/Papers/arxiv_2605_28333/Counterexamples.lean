module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Maas, "High-Quality
   Multi-Constraint Hypergraph Partitioning via Greedy Rebalancing", arXiv:2605.28333,
   https://arxiv.org/abs/2605.28333. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28333.Rebalancing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity, 2D Rebalancing Example, and Higher-Dimensional Obstruction

Concrete intended-domain witnesses and counterexamples accompanying Nikolai Maas,
*High-Quality Multi-Constraint Hypergraph Partitioning via Greedy Rebalancing* (`arXiv:2605.28333`):

- `theorem_2d_nonvacuity`: unconditional non-degenerate joint-hypothesis witness showing that the
  hypotheses of Theorem 1 (`exists_imbalance_reducing_move_twoDim`) and Corollary 1
  (`greedy_rebalancing_twoDim_terminates`) are jointly satisfied on a `9`-vertex, `3`-block,
  `2`-dimensional weighted hypergraph with unit-bounded weights and multi-pin hyperedges.
- `exists_twoDim_naive_stuck_l1_rebalanced`: formalization of the Section 4.1 / Figure 1
  obstruction (`main.tex:384-386, 401-402`): an `8`-vertex, `3`-block, `2`-dimensional normalized
  hypergraph with an overloaded block `V_0` where every single-vertex move away from `V_0`
  overloads the target block, yet a sequence of two `L_1^{1+ε}`-decreasing moves reaches an
  `ε`-balanced partition.
- `exists_imbalanced_local_minimum_of_three_le`: formalization of the higher-dimensional
  obstruction (`main.tex:448, 504-505`): for every `d ≥ 3`, there exists a normalized weighted
  hypergraph with unit-bounded weights (`c(v)_j ∈ [0, 1]`) and a `3`-way partition `π` having a
  block `V_0` with `‖c(V_0)‖_∞ > (1 + δ) + δ = 1 + 2δ`, yet admitting no single-vertex move that
  reduces the `L_1^{1 + δ}` imbalance.
- `exists_imbalanced_local_minimum_parametric`,
  `exists_imbalanced_local_minimum_parametric_one_plus_delta`:
  full parametric `(2n + 1)`-block lower-bound construction for all `d ≥ 3`, `n ≥ 1`,
  `0 ≤ τ ≤ 1 - 1 / (n + 1) - ε`, `1 ≤ u ≤ 1 + τ`, and arbitrarily small `δ > 0`.
-/

public section

namespace Papers.arxiv_2605_28333

open Finset

section NonVacuity

private noncomputable def witness2DWeight (v : Fin 9) (j : Fin 2) : ℝ :=
  if v.1 < 5 then
    if j = 0 then 2 / 5 else 3 / 10
  else if v.1 < 7 then
    if j = 0 then 1 / 5 else 2 / 5
  else
    if j = 0 then 3 / 10 else 7 / 20

private noncomputable def witness2DHypergraph : WeightedHypergraph (Fin 9) 2 where
  toHypergraph :=
    { vertexSet := Set.univ
      edgeSet := {({0, 5, 7} : Set (Fin 9)), {1, 2, 6}, {3, 4, 8}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ Set.mem_univ _ }
  vertexSet_eq_univ := rfl
  vertexWeight := witness2DWeight
  vertexWeight_nonneg := by
    intro v j
    fin_cases v <;> fin_cases j <;> simp only [witness2DWeight] <;> norm_num
  edgeWeight := fun _ ↦ 1
  edgeWeight_pos := fun _ _ ↦ zero_lt_one

private def witness2DPartition (v : Fin 9) : Fin 3 :=
  if v.1 < 5 then 0 else if v.1 < 7 then 1 else 2

private lemma witness2D_maxVertexWeight : witness2DHypergraph.maxVertexWeight = 2 / 5 := by
  apply le_antisymm
  · rw [witness2DHypergraph.maxVertexWeight_le_iff (by norm_num)]
    intro v j
    fin_cases v <;> fin_cases j <;>
      simp only [witness2DHypergraph, witness2DWeight] <;> norm_num
  · have h0 := witness2DHypergraph.vertexWeight_le_maxVertexWeight 0 0
    simp only [witness2DHypergraph, witness2DWeight] at h0
    norm_num at h0 ⊢
    exact h0

private lemma witness2D_block0_dim0 :
    witness2DHypergraph.blockWeight witness2DPartition 0 0 = 2 := by
  rw [WeightedHypergraph.blockWeight_eq_sum_ite]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, witness2DPartition,
    witness2DHypergraph, witness2DWeight]
  norm_num

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1** (`theorem:2d`) and
**Corollary 1** (`corollary:2d`): there exists a `2`-dimensional weighted hypergraph on `Fin 9`
with nonempty multi-pin hyperedges, unit-bounded normalized weights for `k = 3` nonempty blocks,
and an initial partition `π` satisfying `u = 1 + δ` and `u + δ < ‖c(V_0)‖_∞`. -/
theorem theorem_2d_nonvacuity :
    ∃ (H : WeightedHypergraph (Fin 9) 2) (π : Fin 9 → Fin 3),
      H.toHypergraph.edgeSet.Nonempty ∧
      (∀ e ∈ H.toHypergraph.edgeSet, e.Nonempty) ∧
      H.HasUnitBoundedWeights ∧
      H.IsNormalized 3 ∧
      (∀ i : Fin 3, (block π i).Nonempty) ∧
      H.maxVertexWeight = 2 / 5 ∧
      (1 + H.maxVertexWeight) + H.maxVertexWeight < ‖H.blockWeight π 0‖ ∧
      ¬ H.IsBalanced (2 * H.maxVertexWeight) π := by
  refine ⟨witness2DHypergraph, witness2DPartition, ?_, ?_, ?_, ?_, ?_,
    witness2D_maxVertexWeight, ?_, ?_⟩
  · exact ⟨{0, 5, 7}, by simp [witness2DHypergraph]⟩
  · intro e he
    simp only [witness2DHypergraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨3, by simp⟩
  · rw [WeightedHypergraph.hasUnitBoundedWeights_iff]
    intro v j
    fin_cases v <;> fin_cases j <;> simp only [witness2DHypergraph, witness2DWeight] <;> norm_num
  · rw [WeightedHypergraph.isNormalized_iff_totalWeight_eq]
    refine ⟨by decide, fun j ↦ ?_⟩
    fin_cases j <;>
      simp only [WeightedHypergraph.totalWeight_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
        witness2DHypergraph, witness2DWeight] <;> norm_num
  · intro i
    fin_cases i
    · exact ⟨0, by simp [witness2DPartition]⟩
    · exact ⟨5, by simp [witness2DPartition]⟩
    · exact ⟨7, by simp [witness2DPartition]⟩
  · have hnorm : witness2DHypergraph.blockWeight witness2DPartition 0 0 ≤
        ‖witness2DHypergraph.blockWeight witness2DPartition 0‖ := by
      have h1 := norm_le_pi_norm (witness2DHypergraph.blockWeight witness2DPartition 0) 0
      rwa [Real.norm_of_nonneg (witness2DHypergraph.blockWeight_nonneg _ 0 0)] at h1
    linarith [witness2D_maxVertexWeight, witness2D_block0_dim0]
  · rw [witness2DHypergraph.isBalanced_iff]
    intro hbal
    have hle := hbal 0 0
    linarith [witness2D_maxVertexWeight, witness2D_block0_dim0]

end NonVacuity

section FigureOneExample

private noncomputable def fig1Weight (v : Fin 8) (j : Fin 2) : ℝ :=
  match v.1 with
  | 0 => if j = 0 then 3 / 10 else 1 / 10
  | 1 => if j = 0 then 3 / 10 else 1 / 10
  | 2 => if j = 0 then 4 / 10 else 3 / 10
  | 3 => if j = 0 then 4 / 10 else 3 / 10
  | 4 => if j = 0 then 0 else 2 / 10
  | 5 => if j = 0 then 8 / 10 else 9 / 10
  | 6 => if j = 0 then 4 / 10 else 5 / 10
  | _ => if j = 0 then 4 / 10 else 6 / 10

private noncomputable def fig1Hypergraph : WeightedHypergraph (Fin 8) 2 where
  toHypergraph :=
    { vertexSet := Set.univ
      edgeSet := {({0, 4, 6} : Set (Fin 8)), {2, 5, 7}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ Set.mem_univ _ }
  vertexSet_eq_univ := rfl
  vertexWeight := fig1Weight
  vertexWeight_nonneg := by
    intro v j
    fin_cases v <;> fin_cases j <;> simp only [fig1Weight] <;> norm_num
  edgeWeight := fun _ ↦ 1
  edgeWeight_pos := fun _ _ ↦ zero_lt_one

private def fig1Partition (v : Fin 8) : Fin 3 :=
  if v.1 < 4 then 0 else if v.1 < 6 then 1 else 2

private lemma fig1_blockWeight_vals (i : Fin 3) (j : Fin 2) :
    fig1Hypergraph.blockWeight fig1Partition i j =
      match i.1, j.1 with
      | 0, 0 => 14 / 10
      | 0, _ => 8 / 10
      | 1, 0 => 8 / 10
      | 1, _ => 11 / 10
      | _, 0 => 8 / 10
      | _, _ => 11 / 10 := by
  fin_cases i <;> fin_cases j <;>
    (rw [WeightedHypergraph.blockWeight_eq_sum_ite]
     simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fig1Partition, fig1Hypergraph, fig1Weight]
     norm_num)

private lemma fig1_pi1_blockWeight (i : Fin 3) (j : Fin 2) :
    fig1Hypergraph.blockWeight (moveVertex fig1Partition 0 1) i j =
      match i.1, j.1 with
      | 0, 0 => 11 / 10
      | 0, _ => 7 / 10
      | 1, 0 => 11 / 10
      | 1, _ => 12 / 10
      | _, 0 => 8 / 10
      | _, _ => 11 / 10 := by
  have ht1 : (1 : Fin 3) ≠ fig1Partition 0 := by decide
  have hp0 : fig1Partition 0 = 0 := rfl
  fin_cases i <;> fin_cases j
  · have h := fig1Hypergraph.blockWeight_moveVertex_source fig1Partition 0 ht1 0
    rw [hp0, fig1_blockWeight_vals 0 0] at h
    simp only [fig1Hypergraph, fig1Weight] at h; norm_num at h ⊢; exact h
  · have h := fig1Hypergraph.blockWeight_moveVertex_source fig1Partition 0 ht1 1
    rw [hp0, fig1_blockWeight_vals 0 1] at h
    simp only [fig1Hypergraph, fig1Weight] at h; norm_num at h ⊢; exact h
  · have h := fig1Hypergraph.blockWeight_moveVertex_target fig1Partition 0 ht1 0
    rw [fig1_blockWeight_vals 1 0] at h
    simp only [fig1Hypergraph, fig1Weight] at h; norm_num at h ⊢; exact h
  · have h := fig1Hypergraph.blockWeight_moveVertex_target fig1Partition 0 ht1 1
    rw [fig1_blockWeight_vals 1 1] at h
    simp only [fig1Hypergraph, fig1Weight] at h; norm_num at h ⊢; exact h
  · have h := fig1Hypergraph.blockWeight_moveVertex_other fig1Partition 0 (target := 1) (i := 2)
      (by rw [hp0]; decide) (by decide) 0
    rw [fig1_blockWeight_vals 2 0] at h; exact h
  · have h := fig1Hypergraph.blockWeight_moveVertex_other fig1Partition 0 (target := 1) (i := 2)
      (by rw [hp0]; decide) (by decide) 1
    rw [fig1_blockWeight_vals 2 1] at h; exact h

/-- Section 4.1 & Figure 1 (`main.tex:384-386, 401-402`): in `d = 2` dimensions with `ε = 1 / 10`
and `u = 1 + ε = 11 / 10`, there exists a normalized `3`-way partition with an overloaded block
`V_0` such that:
1. every single-vertex move away from `V_0` overloads its target block
   (`∃ j, c(V'_{target})_j > u`);
2. yet there is a sequence of two single-vertex moves that monotonically decreases `L_1^u`
   imbalance and produces an `ε`-balanced partition. -/
theorem exists_twoDim_naive_stuck_l1_rebalanced :
    ∃ (H : WeightedHypergraph (Fin 8) 2) (π₀ : Fin 8 → Fin 3),
      H.HasUnitBoundedWeights ∧
      H.IsNormalized 3 ∧
      1 + (1 / 10 : ℝ) < ‖H.blockWeight π₀ 0‖ ∧
      ¬ H.IsBalanced (1 / 10) π₀ ∧
      (∀ i : Fin 3, (∃ j : Fin 2, 1 + (1 / 10 : ℝ) < H.blockWeight π₀ i j) →
        ∀ v : Fin 8, π₀ v = i → ∀ target : Fin 3, target ≠ i →
          ∃ j : Fin 2, 1 + (1 / 10 : ℝ) < H.blockWeight (moveVertex π₀ v target) target j) ∧
      ∃ (π₁ π₂ : Fin 8 → Fin 3),
        H.IsImbalanceReducingMove (1 + 1 / 10) π₀ π₁ ∧
        H.IsImbalanceReducingMove (1 + 1 / 10) π₁ π₂ ∧
        H.IsBalanced (1 / 10) π₂ := by
  let u : ℝ := 1 + 1 / 10
  let π₁ := moveVertex fig1Partition 0 1
  let π₂ := moveVertex π₁ 4 0
  have hp1_4 : π₁ 4 = 1 := by
    simp [π₁, fig1Partition]
  have ht2 : (0 : Fin 3) ≠ π₁ 4 := by rw [hp1_4]; decide
  refine ⟨fig1Hypergraph, fig1Partition, ?_, ?_, ?_, ?_, ?_, π₁, π₂, ?_, ?_, ?_⟩
  · rw [WeightedHypergraph.hasUnitBoundedWeights_iff]
    intro v j
    fin_cases v <;> fin_cases j <;> simp only [fig1Hypergraph, fig1Weight] <;> norm_num
  · rw [WeightedHypergraph.isNormalized_iff_totalWeight_eq]
    refine ⟨by decide, fun j ↦ ?_⟩
    fin_cases j <;>
      simp only [WeightedHypergraph.totalWeight_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
        fig1Hypergraph, fig1Weight] <;> norm_num
  · have hnorm : fig1Hypergraph.blockWeight fig1Partition 0 0 ≤
        ‖fig1Hypergraph.blockWeight fig1Partition 0‖ := by
      have h1 := norm_le_pi_norm (fig1Hypergraph.blockWeight fig1Partition 0) 0
      rwa [Real.norm_of_nonneg (fig1Hypergraph.blockWeight_nonneg _ 0 0)] at h1
    have hbw00 : fig1Hypergraph.blockWeight fig1Partition 0 0 = 14 / 10 :=
      fig1_blockWeight_vals 0 0
    linarith
  · rw [fig1Hypergraph.isBalanced_iff]
    intro hbal
    have h0 := hbal 0 0
    rw [fig1_blockWeight_vals 0 0] at h0
    norm_num at h0
  · intro i ⟨j, hj⟩ v hv target ht
    fin_cases i
    · refine ⟨1, ?_⟩
      have ht' : target ≠ fig1Partition v := by rwa [hv]
      rw [fig1Hypergraph.blockWeight_moveVertex_target fig1Partition v ht' 1]
      have htgt : fig1Hypergraph.blockWeight fig1Partition target 1 = 11 / 10 := by
        fin_cases target
        · exact absurd rfl ht
        · exact fig1_blockWeight_vals 1 1
        · exact fig1_blockWeight_vals 2 1
      have hv_pos : 0 < fig1Hypergraph.vertexWeight v 1 := by
        fin_cases v <;> simp [fig1Partition] at hv <;> simp [fig1Hypergraph, fig1Weight]
      linarith
    · fin_cases j <;> (rw [fig1_blockWeight_vals] at hj; dsimp at hj; norm_num at hj)
    · fin_cases j <;> (rw [fig1_blockWeight_vals] at hj; dsimp at hj; norm_num at hj)
  · -- Move 1: moving vertex `0` from block `0` to `1` reduces `L_1^{11/10}` from `3/10` to `1/10`.
    rw [fig1Hypergraph.isImbalanceReducingMove_iff]
    refine ⟨0, 1, rfl, ?_⟩
    have ht : (1 : Fin 3) ≠ fig1Partition 0 := by decide
    have hdiff := fig1Hypergraph.l1Imbalance_moveVertex_sub u fig1Partition 0 ht
    simp only [WeightedHypergraph.blockL1Imbalance_eq_sum, Fin.sum_univ_two] at hdiff
    rw [fig1Hypergraph.blockWeight_moveVertex_source fig1Partition 0 ht 0,
      fig1Hypergraph.blockWeight_moveVertex_source fig1Partition 0 ht 1,
      fig1Hypergraph.blockWeight_moveVertex_target fig1Partition 0 ht 0,
      fig1Hypergraph.blockWeight_moveVertex_target fig1Partition 0 ht 1] at hdiff
    have hp0 : fig1Partition 0 = 0 := rfl
    have hw00 : fig1Hypergraph.vertexWeight 0 0 = 3 / 10 := by
      simp [fig1Hypergraph, fig1Weight]
    have hw01 : fig1Hypergraph.vertexWeight 0 1 = 1 / 10 := by
      simp [fig1Hypergraph, fig1Weight]
    rw [hp0, fig1_blockWeight_vals 0 0, fig1_blockWeight_vals 0 1,
      fig1_blockWeight_vals 1 0, fig1_blockWeight_vals 1 1, hw00, hw01] at hdiff
    simp only [Fin.val_zero, Fin.val_one] at hdiff
    have hrhs :
        (max (14 / 10 - 3 / 10 - u) 0 + max (8 / 10 - 1 / 10 - u) 0 -
          (max (14 / 10 - u) 0 + max (8 / 10 - u) 0)) +
        (max (8 / 10 + 3 / 10 - u) 0 + max (11 / 10 + 1 / 10 - u) 0 -
          (max (8 / 10 - u) 0 + max (11 / 10 - u) 0)) = -(1 / 5 : ℝ) := by
      simp only [u]; norm_num
    have hsub : fig1Hypergraph.l1Imbalance u (moveVertex fig1Partition 0 1) -
        fig1Hypergraph.l1Imbalance u fig1Partition = -(1 / 5 : ℝ) := by
      rw [hdiff, hrhs]
    exact sub_neg.mp (by rw [hsub]; norm_num)
  · -- Move 2: moving vertex `4` from block `1` to `0` reduces `L_1^{11/10}` from `1/10` to `0`.
    rw [fig1Hypergraph.isImbalanceReducingMove_iff]
    refine ⟨4, 0, rfl, ?_⟩
    have hdiff := fig1Hypergraph.l1Imbalance_moveVertex_sub u π₁ 4 ht2
    simp only [WeightedHypergraph.blockL1Imbalance_eq_sum, Fin.sum_univ_two] at hdiff
    rw [fig1Hypergraph.blockWeight_moveVertex_source π₁ 4 ht2 0,
      fig1Hypergraph.blockWeight_moveVertex_source π₁ 4 ht2 1,
      fig1Hypergraph.blockWeight_moveVertex_target π₁ 4 ht2 0,
      fig1Hypergraph.blockWeight_moveVertex_target π₁ 4 ht2 1, hp1_4] at hdiff
    have hw40 : fig1Hypergraph.vertexWeight 4 0 = 0 := by
      simp [fig1Hypergraph, fig1Weight]
    have hw41 : fig1Hypergraph.vertexWeight 4 1 = 2 / 10 := by
      simp [fig1Hypergraph, fig1Weight]
    rw [fig1_pi1_blockWeight 0 0, fig1_pi1_blockWeight 0 1,
      fig1_pi1_blockWeight 1 0, fig1_pi1_blockWeight 1 1, hw40, hw41] at hdiff
    simp only [Fin.val_zero, Fin.val_one] at hdiff
    have hrhs :
        (max (11 / 10 - 0 - u) 0 + max (12 / 10 - 2 / 10 - u) 0 -
          (max (11 / 10 - u) 0 + max (12 / 10 - u) 0)) +
        (max (11 / 10 + 0 - u) 0 + max (7 / 10 + 2 / 10 - u) 0 -
          (max (11 / 10 - u) 0 + max (7 / 10 - u) 0)) = -(1 / 10 : ℝ) := by
      simp only [u]; norm_num
    have hsub : fig1Hypergraph.l1Imbalance u (moveVertex π₁ 4 0) -
        fig1Hypergraph.l1Imbalance u π₁ = -(1 / 10 : ℝ) := by
      rw [hdiff, hrhs]
    exact sub_neg.mp (by rw [hsub]; norm_num)
  · -- Verify `π₂` is `1/10`-balanced.
    rw [fig1Hypergraph.isBalanced_iff]
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      change fig1Hypergraph.blockWeight (moveVertex π₁ 4 0) 0 0 ≤ 1 + 1 / 10
      rw [fig1Hypergraph.blockWeight_moveVertex_target π₁ 4 ht2 0, fig1_pi1_blockWeight 0 0]
      simp only [Fin.val_zero, fig1Hypergraph, fig1Weight]; norm_num
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change fig1Hypergraph.blockWeight (moveVertex π₁ 4 0) 0 1 ≤ 1 + 1 / 10
      rw [fig1Hypergraph.blockWeight_moveVertex_target π₁ 4 ht2 1, fig1_pi1_blockWeight 0 1]
      simp only [Fin.val_zero, Fin.val_one, fig1Hypergraph, fig1Weight]; norm_num
    | ⟨1, _⟩, ⟨0, _⟩ =>
      change fig1Hypergraph.blockWeight (moveVertex π₁ 4 0) 1 0 ≤ 1 + 1 / 10
      rw [← hp1_4, fig1Hypergraph.blockWeight_moveVertex_source π₁ 4 ht2 0, hp1_4,
        fig1_pi1_blockWeight 1 0]
      simp only [Fin.val_zero, Fin.val_one, fig1Hypergraph, fig1Weight]; norm_num
    | ⟨1, _⟩, ⟨1, _⟩ =>
      change fig1Hypergraph.blockWeight (moveVertex π₁ 4 0) 1 1 ≤ 1 + 1 / 10
      rw [← hp1_4, fig1Hypergraph.blockWeight_moveVertex_source π₁ 4 ht2 1, hp1_4,
        fig1_pi1_blockWeight 1 1]
      simp only [Fin.val_one, fig1Hypergraph, fig1Weight]; norm_num
    | ⟨2, _⟩, ⟨0, _⟩ =>
      change fig1Hypergraph.blockWeight (moveVertex π₁ 4 0) 2 0 ≤ 1 + 1 / 10
      rw [fig1Hypergraph.blockWeight_moveVertex_other π₁ 4 (target := 0) (i := 2)
        (by rw [hp1_4]; decide) (by decide) 0, fig1_pi1_blockWeight 2 0]
      simp only [Fin.val_zero, Fin.val_two]; norm_num
    | ⟨2, _⟩, ⟨1, _⟩ =>
      change fig1Hypergraph.blockWeight (moveVertex π₁ 4 0) 2 1 ≤ 1 + 1 / 10
      rw [fig1Hypergraph.blockWeight_moveVertex_other π₁ 4 (target := 0) (i := 2)
        (by rw [hp1_4]; decide) (by decide) 1, fig1_pi1_blockWeight 2 1]
      simp only [Fin.val_one, Fin.val_two]; norm_num

end FigureOneExample

section HigherDimObstruction

/-- Vertex type `Fin 14 ⊕ (Fin 11 ⊕ Fin 11)` used for the `d ≥ 3` local-minimum obstruction
(`main.tex:448, 504-505`). -/
abbrev HighDimVertex := Fin 14 ⊕ (Fin 11 ⊕ Fin 11)

private noncomputable def highDimWeight (d : ℕ) (v : HighDimVertex) (j : Fin d) : ℝ :=
  match v with
  | Sum.inl _ =>
    if j.1 = 0 then 1 / 10
    else if j.1 = 1 then 2 / 35
    else if j.1 = 2 then 2 / 35
    else 1 / 14
  | Sum.inr _ =>
    if j.1 = 0 then 4 / 55
    else if j.1 = 1 then 1 / 10
    else if j.1 = 2 then 1 / 10
    else 1 / 11

private noncomputable def highDimHypergraph (d : ℕ) : WeightedHypergraph HighDimVertex d where
  toHypergraph :=
    { vertexSet := Set.univ
      edgeSet := {({Sum.inl 0, Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0)} : Set HighDimVertex)}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ Set.mem_univ _ }
  vertexSet_eq_univ := rfl
  vertexWeight := highDimWeight d
  vertexWeight_nonneg := by
    intro v j
    cases v with
    | inl _ => simp only [highDimWeight]; split_ifs <;> norm_num
    | inr _ => simp only [highDimWeight]; split_ifs <;> norm_num
  edgeWeight := fun _ ↦ 1
  edgeWeight_pos := fun _ _ ↦ zero_lt_one

private def highDimPartition : HighDimVertex → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

private lemma highDim_blockWeight_eq (d : ℕ) (i : Fin 3) (j : Fin d) :
    (highDimHypergraph d).blockWeight highDimPartition i j =
      match i.1 with
      | 0 =>
        if j.1 = 0 then 7 / 5
        else if j.1 = 1 then 4 / 5
        else if j.1 = 2 then 4 / 5
        else 1
      | _ =>
        if j.1 = 0 then 4 / 5
        else if j.1 = 1 then 11 / 10
        else if j.1 = 2 then 11 / 10
        else 1 := by
  rw [WeightedHypergraph.blockWeight_eq_sum_ite]
  simp only [Fintype.sum_sum_type, highDimPartition, highDimHypergraph, highDimWeight]
  match i with
  | ⟨0, _⟩ =>
    change (∑ _ : Fin 14, if (0 : Fin 3) = 0 then _ else 0) +
      ((∑ _ : Fin 11, if (1 : Fin 3) = 0 then _ else 0) +
        ∑ _ : Fin 11, if (2 : Fin 3) = 0 then _ else 0) = _
    simp only [↓reduceIte, Fin.reduceEq, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> norm_num
  | ⟨1, _⟩ =>
    change (∑ _ : Fin 14, if (0 : Fin 3) = 1 then _ else 0) +
      ((∑ _ : Fin 11, if (1 : Fin 3) = 1 then _ else 0) +
        ∑ _ : Fin 11, if (2 : Fin 3) = 1 then _ else 0) = _
    simp only [Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> norm_num
  | ⟨2, _⟩ =>
    change (∑ _ : Fin 14, if (0 : Fin 3) = 2 then _ else 0) +
      ((∑ _ : Fin 11, if (1 : Fin 3) = 2 then _ else 0) +
        ∑ _ : Fin 11, if (2 : Fin 3) = 2 then _ else 0) = _
    simp only [Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> norm_num

private lemma highDim_maxVertexWeight {d : ℕ} (hd : 3 ≤ d) :
    (highDimHypergraph d).maxVertexWeight = 1 / 10 := by
  apply le_antisymm
  · rw [(highDimHypergraph d).maxVertexWeight_le_iff (by norm_num)]
    intro v j
    cases v with
    | inl _ => simp only [highDimHypergraph, highDimWeight]; split_ifs <;> norm_num
    | inr _ => simp only [highDimHypergraph, highDimWeight]; split_ifs <;> norm_num
  · have h0 := (highDimHypergraph d).vertexWeight_le_maxVertexWeight (Sum.inl 0) ⟨0, by omega⟩
    simp only [highDimHypergraph, highDimWeight, ↓reduceIte] at h0
    exact h0

/-- Section 4.1 (`main.tex:448`) & Section 4.3 (`main.tex:504-505`): no guarantee analogous to
Theorem 1 or Corollary 1 holds for `d > 2`. For every `d ≥ 3`, there exists a normalized
`d`-dimensional weighted hypergraph `H` (with unit-bounded vertex weights `c(v)_j ∈ [0, 1]` and
`δ = 1 / 10`) and a `3`-way partition `π` such that block `V_0` violates `2δ`-balance
(`(1 + δ) + δ < ‖c(V_0)‖_∞`), yet **no** single-vertex move from any block reduces the
`L_1^{1 + δ}` imbalance. -/
theorem exists_imbalanced_local_minimum_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ (H : WeightedHypergraph HighDimVertex d) (π : HighDimVertex → Fin 3),
      H.HasUnitBoundedWeights ∧
      H.IsNormalized 3 ∧
      H.maxVertexWeight = 1 / 10 ∧
      (1 + H.maxVertexWeight) + H.maxVertexWeight < ‖H.blockWeight π 0‖ ∧
      ¬ H.IsBalanced (2 * H.maxVertexWeight) π ∧
      ∀ π' : HighDimVertex → Fin 3, ¬ H.IsImbalanceReducingMove (1 + H.maxVertexWeight) π π' := by
  let H := highDimHypergraph d
  let π := highDimPartition
  have hδ : H.maxVertexWeight = 1 / 10 := highDim_maxVertexWeight hd
  let u : ℝ := 1 + H.maxVertexWeight
  have hu_val : u = 11 / 10 := by simp only [u, hδ]; norm_num
  have hbw00 : H.blockWeight π 0 ⟨0, by omega⟩ = 7 / 5 := by
    have h := highDim_blockWeight_eq d 0 ⟨0, by omega⟩
    simpa only [Fin.val_zero, ↓reduceIte] using h
  refine ⟨H, π, ?_, ?_, hδ, ?_, ?_, ?_⟩
  · rw [WeightedHypergraph.hasUnitBoundedWeights_iff]
    intro v j
    cases v with
    | inl _ => simp only [H, highDimHypergraph, highDimWeight]; split_ifs <;> norm_num
    | inr _ => simp only [H, highDimHypergraph, highDimWeight]; split_ifs <;> norm_num
  · rw [WeightedHypergraph.isNormalized_iff_totalWeight_eq]
    refine ⟨by decide, fun j ↦ ?_⟩
    rw [← H.sum_blockWeight π j, Fin.sum_univ_three]
    rw [highDim_blockWeight_eq d 0 j, highDim_blockWeight_eq d 1 j, highDim_blockWeight_eq d 2 j]
    split_ifs <;> norm_num
  · have hnorm : H.blockWeight π 0 ⟨0, by omega⟩ ≤ ‖H.blockWeight π 0‖ := by
      have h1 := norm_le_pi_norm (H.blockWeight π 0) ⟨0, by omega⟩
      rwa [Real.norm_of_nonneg (H.blockWeight_nonneg π 0 ⟨0, by omega⟩)] at h1
    linarith
  · rw [H.isBalanced_iff]
    intro hbal
    have h0 := hbal 0 ⟨0, by omega⟩
    linarith
  · intro π' hmove
    rw [H.isImbalanceReducingMove_iff] at hmove
    obtain ⟨v, target, rfl, hlt⟩ := hmove
    by_cases ht : target = π v
    · rw [ht, moveVertex_same] at hlt
      exact lt_irrefl _ hlt
    · have hdiff := H.l1Imbalance_moveVertex_sub u π v ht
      cases v with
      | inl x =>
        -- Moving a vertex from overloaded block `0` to block `1` or `2` increases `L_1^{11/10}`
        -- by `-1/10 + 2/35 + 2/35 = +1/70 > 0`.
        have hpv : π (Sum.inl x) = 0 := rfl
        have ht_ne0 : target ≠ 0 := by rwa [hpv] at ht
        have hterm : ∀ j : Fin d,
            (max (H.blockWeight (moveVertex π (Sum.inl x) target) 0 j - u) 0 -
              max (H.blockWeight π 0 j - u) 0) +
            (max (H.blockWeight (moveVertex π (Sum.inl x) target) target j - u) 0 -
              max (H.blockWeight π target j - u) 0) =
              if j.1 = 0 then -(1 / 10 : ℝ)
              else if j.1 = 1 then 2 / 35
              else if j.1 = 2 then 2 / 35
              else 0 := by
          intro j
          rw [← hpv, H.blockWeight_moveVertex_source π (Sum.inl x) ht j, hpv,
            H.blockWeight_moveVertex_target π (Sum.inl x) ht j,
            highDim_blockWeight_eq d 0 j, highDim_blockWeight_eq d target j, hu_val]
          have htg_val : target.1 ≠ 0 := fun h0 ↦ ht_ne0 (Fin.ext h0)
          have htg_bw : (match target.1 with
              | 0 => if j.1 = 0 then (7 / 5 : ℝ) else if j.1 = 1 then 4 / 5
                else if j.1 = 2 then 4 / 5 else 1
              | _ => if j.1 = 0 then 4 / 5 else if j.1 = 1 then 11 / 10
                else if j.1 = 2 then 11 / 10 else 1) =
              if j.1 = 0 then 4 / 5 else if j.1 = 1 then 11 / 10
              else if j.1 = 2 then 11 / 10 else 1 := by
            cases htv : target.1 with
            | zero => exact absurd htv htg_val
            | succ _ => rfl
          rw [htg_bw]
          simp only [H, highDimHypergraph, highDimWeight]
          split_ifs <;> norm_num
        have hsum_eq : H.l1Imbalance u (moveVertex π (Sum.inl x) target) - H.l1Imbalance u π =
            ∑ j : Fin d,
              (if j.1 = 0 then -(1 / 10 : ℝ)
              else if j.1 = 1 then 2 / 35
              else if j.1 = 2 then 2 / 35
              else 0) := by
          rw [hdiff, hpv]
          simp only [WeightedHypergraph.blockL1Imbalance_eq_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ hterm j
        let j0 : Fin d := ⟨0, by omega⟩
        let j1 : Fin d := ⟨1, by omega⟩
        let j2 : Fin d := ⟨2, by omega⟩
        have h01 : j0 ≠ j1 := by intro h; have hv := congrArg Fin.val h; simp [j0, j1] at hv
        have h02 : j0 ≠ j2 := by intro h; have hv := congrArg Fin.val h; simp [j0, j2] at hv
        have h12 : j1 ≠ j2 := by intro h; have hv := congrArg Fin.val h; simp [j1, j2] at hv
        have hsum_val :
            ∑ j : Fin d,
              (if j.1 = 0 then -(1 / 10 : ℝ)
              else if j.1 = 1 then 2 / 35
              else if j.1 = 2 then 2 / 35
              else 0) = 1 / 70 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
              ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ j2⟩⟩)]
          have hrest :
              ∑ j ∈ ((Finset.univ.erase j0).erase j1).erase j2,
                (if j.1 = 0 then -(1 / 10 : ℝ)
                else if j.1 = 1 then 2 / 35
                else if j.1 = 2 then 2 / 35
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj2 : j ≠ j2 := (Finset.mem_erase.mp hj).1
            have hj1 : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hj0 : j ≠ j0 :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
            have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hne1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            have hne2 : j.1 ≠ 2 := fun h ↦ hj2 (Fin.ext h)
            simp [hne0, hne1, hne2]
          rw [hrest]
          simp only [j0, j1, j2]
          norm_num
        linarith
      | inr y =>
        -- Blocks `1` and `2` have zero `L_1^{11/10}` imbalance, so removing a vertex from them
        -- cannot decrease `L_1^{11/10}` while adding it to `target` cannot decrease `L_1^{11/10}`.
        have hsrc_zero : H.blockL1Imbalance u π (π (Sum.inr y)) = 0 := by
          rw [WeightedHypergraph.blockL1Imbalance_eq_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [highDim_blockWeight_eq d (π (Sum.inr y)) j, hu_val]
          have hne0 : (π (Sum.inr y)).1 ≠ 0 := by
            cases y <;> simp [π, highDimPartition]
          cases hpy : (π (Sum.inr y)).1 with
          | zero => exact absurd hpy hne0
          | succ _ =>
            simp only
            split_ifs <;> norm_num
        have hsrc_nn :
            0 ≤ H.blockL1Imbalance u (moveVertex π (Sum.inr y) target) (π (Sum.inr y)) :=
          H.blockL1Imbalance_nonneg u _ _
        have htgt_ge : H.blockL1Imbalance u π target ≤
            H.blockL1Imbalance u (moveVertex π (Sum.inr y) target) target := by
          simp only [WeightedHypergraph.blockL1Imbalance_eq_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [H.blockWeight_moveVertex_target π (Sum.inr y) ht j]
          have hnn := H.vertexWeight_nonneg (Sum.inr y) j
          exact max_le_max_right 0 (by linarith)
        linarith

end HigherDimObstruction

section ParametricHigherDimObstruction

/-- Parametric vertex type `(Fin M ⊕ Fin M) ⊕ ((Fin n × Fin M) ⊕ (Fin n × Fin M))` for the
`(2n + 1)`-block `d ≥ 3` local-minimum construction (`main.tex:448, 504-505`). -/
abbrev ParamHighDimVertex (n M : ℕ) :=
  (Fin M ⊕ Fin M) ⊕ ((Fin n × Fin M) ⊕ (Fin n × Fin M))

private noncomputable def paramWeight (n d M : ℕ) (W₀ u r₀ r₁ : ℝ)
    (v : ParamHighDimVertex n M) (j : Fin d) : ℝ :=
  match v with
  | Sum.inl (Sum.inl _) =>
    if j.1 = 0 then W₀ / (M : ℝ)
    else if j.1 = 1 then W₀ / (2 * (M : ℝ))
    else if j.1 = 2 then W₀ / (2 * (M : ℝ))
    else 1 / (2 * (M : ℝ))
  | Sum.inl (Sum.inr _) =>
    if j.1 = 0 then 0
    else if j.1 = 1 then (u - W₀ / 2) / (M : ℝ)
    else if j.1 = 2 then (u - W₀ / 2) / (M : ℝ)
    else 1 / (2 * (M : ℝ))
  | Sum.inr (Sum.inl _) =>
    if j.1 = 0 then u / (M : ℝ)
    else if j.1 = 1 then r₁ / (M : ℝ)
    else if j.1 = 2 then r₁ / (M : ℝ)
    else 1 / (M : ℝ)
  | Sum.inr (Sum.inr _) =>
    if j.1 = 0 then r₀ / (M : ℝ)
    else if j.1 = 1 then u / (M : ℝ)
    else if j.1 = 2 then u / (M : ℝ)
    else 1 / (M : ℝ)

private noncomputable def paramHypergraph {n d M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (W₀ u r₀ r₁ : ℝ) (hW₀ : 0 ≤ W₀) (hu : W₀ / 2 ≤ u) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    WeightedHypergraph (ParamHighDimVertex n M) d where
  toHypergraph :=
    { vertexSet := Set.univ
      edgeSet := {({Sum.inl (Sum.inl ⟨0, by omega⟩),
        Sum.inr (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)),
        Sum.inr (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩))} : Set (ParamHighDimVertex n M))}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ Set.mem_univ _ }
  vertexSet_eq_univ := rfl
  vertexWeight := paramWeight n d M W₀ u r₀ r₁
  vertexWeight_nonneg := by
    intro v j
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    rcases v with x | y
    · rcases x with _ | _
      · simp only [paramWeight]
        split_ifs <;> positivity
      · simp only [paramWeight]
        have hsub : 0 ≤ u - W₀ / 2 := sub_nonneg.mpr hu
        split_ifs <;> positivity
    · rcases y with _ | _
      · simp only [paramWeight]
        have hu_nn : 0 ≤ u := le_trans (by positivity) hu
        split_ifs <;> positivity
      · simp only [paramWeight]
        have hu_nn : 0 ≤ u := le_trans (by positivity) hu
        split_ifs <;> positivity
  edgeWeight := fun _ ↦ 1
  edgeWeight_pos := fun _ _ ↦ zero_lt_one

private def paramPartition (n M : ℕ) : ParamHighDimVertex n M → Fin (2 * n + 1)
  | Sum.inl _ => ⟨0, by omega⟩
  | Sum.inr (Sum.inl (i, _)) => ⟨i.1 + 1, by omega⟩
  | Sum.inr (Sum.inr (i, _)) => ⟨n + 1 + i.1, by omega⟩

private lemma param_blockWeight_eq {n d M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (W₀ u r₀ r₁ : ℝ) (hW₀ : 0 ≤ W₀) (hu : W₀ / 2 ≤ u) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (b : Fin (2 * n + 1)) (j : Fin d) :
    (paramHypergraph hn hM W₀ u r₀ r₁ hW₀ hu hr₀ hr₁).blockWeight (paramPartition n M) b j =
      if b.1 = 0 then
        if j.1 = 0 then W₀ else if j.1 = 1 then u else if j.1 = 2 then u else 1
      else if b.1 ≤ n then
        if j.1 = 0 then u else if j.1 = 1 then r₁ else if j.1 = 2 then r₁ else 1
      else
        if j.1 = 0 then r₀ else if j.1 = 1 then u else if j.1 = 2 then u else 1 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [WeightedHypergraph.blockWeight_eq_sum_ite]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, paramPartition, paramHypergraph,
    paramWeight]
  by_cases hb0 : b.1 = 0
  · have hb_le : b.1 ≤ n := by omega
    have h1 : ∀ i : Fin n, (⟨i.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠ b := by
      intro i h; have hv := congrArg Fin.val h; simp at hv; omega
    have h2 : ∀ i : Fin n, (⟨n + 1 + i.1, by omega⟩ : Fin (2 * n + 1)) ≠ b := by
      intro i h; have hv := congrArg Fin.val h; simp at hv; omega
    have h0 : (⟨0, by omega⟩ : Fin (2 * n + 1)) = b := Fin.ext hb0.symm
    simp only [hb0, ↓reduceIte, h0, h1, h2, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> field_simp <;> ring
  · by_cases hbn : b.1 ≤ n
    · have h0 : (⟨0, by omega⟩ : Fin (2 * n + 1)) ≠ b := by
        intro h; have hv := congrArg Fin.val h; simp at hv; exact hb0 hv.symm
      have h2 : ∀ i : Fin n, (⟨n + 1 + i.1, by omega⟩ : Fin (2 * n + 1)) ≠ b := by
        intro i h; have hv := congrArg Fin.val h; simp at hv; omega
      let i₀ : Fin n := ⟨b.1 - 1, by omega⟩
      have hi₀_eq : (⟨i₀.1 + 1, by omega⟩ : Fin (2 * n + 1)) = b := by
        ext; simp only [i₀]; omega
      have hsumA :
          (∑ x : Fin n, ∑ y : Fin M,
            if (⟨x.1 + 1, by omega⟩ : Fin (2 * n + 1)) = b then
              (if j.1 = 0 then u / (M : ℝ)
              else if j.1 = 1 then r₁ / (M : ℝ)
              else if j.1 = 2 then r₁ / (M : ℝ)
              else 1 / (M : ℝ))
            else 0) =
            if j.1 = 0 then u else if j.1 = 1 then r₁ else if j.1 = 2 then r₁ else 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp only [hi₀_eq, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          split_ifs <;> field_simp
        · intro x _ hne
          have hne_b : (⟨x.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠ b := by
            intro h
            apply hne
            ext
            have hv := congrArg Fin.val h
            simp only [i₀] at hv ⊢
            omega
          simp [hne_b]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      simp only [hb0, hbn, ↓reduceIte, h0, h2, Finset.sum_const_zero, zero_add, add_zero]
      exact hsumA
    · have h0 : (⟨0, by omega⟩ : Fin (2 * n + 1)) ≠ b := by
        intro h; have hv := congrArg Fin.val h; simp at hv; exact hb0 hv.symm
      have h1 : ∀ i : Fin n, (⟨i.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠ b := by
        intro i h; have hv := congrArg Fin.val h; simp at hv; omega
      let i₀ : Fin n := ⟨b.1 - (n + 1), by omega⟩
      have hi₀_eq : (⟨n + 1 + i₀.1, by omega⟩ : Fin (2 * n + 1)) = b := by
        ext; simp only [i₀]; omega
      have hsumB :
          (∑ x : Fin n, ∑ y : Fin M,
            if (⟨n + 1 + x.1, by omega⟩ : Fin (2 * n + 1)) = b then
              (if j.1 = 0 then r₀ / (M : ℝ)
              else if j.1 = 1 then u / (M : ℝ)
              else if j.1 = 2 then u / (M : ℝ)
              else 1 / (M : ℝ))
            else 0) =
            if j.1 = 0 then r₀ else if j.1 = 1 then u else if j.1 = 2 then u else 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp only [hi₀_eq, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          split_ifs <;> field_simp
        · intro x _ hne
          have hne_b : (⟨n + 1 + x.1, by omega⟩ : Fin (2 * n + 1)) ≠ b := by
            intro h
            apply hne
            ext
            have hv := congrArg Fin.val h
            simp only [i₀] at hv ⊢
            omega
          simp [hne_b]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      simp only [hb0, hbn, ↓reduceIte, h0, h1, Finset.sum_const_zero, zero_add, add_zero]
      exact hsumB

private lemma param_maxVertexWeight {n d M : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d) (hM : 1 ≤ M)
    {W₀ u r₀ r₁ : ℝ} (hW₀_gt1 : 1 < W₀) (hW₀_lt2 : W₀ < 2)
    (hu_lo : 1 ≤ u) (hu_lt : u < W₀)
    (hr₀_nn : 0 ≤ r₀) (hr₀_le : r₀ ≤ u) (hr₁_nn : 0 ≤ r₁) (hr₁_le : r₁ ≤ u) :
    (paramHypergraph (d := d) hn hM W₀ u r₀ r₁ (by linarith) (by linarith) hr₀_nn
      hr₁_nn).maxVertexWeight = W₀ / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hW₀_nn : 0 ≤ W₀ := by linarith
  have hu_half : W₀ / 2 ≤ u := by linarith
  let H := paramHypergraph (d := d) hn hM W₀ u r₀ r₁ hW₀_nn hu_half hr₀_nn hr₁_nn
  apply le_antisymm
  · rw [H.maxVertexWeight_le_iff (by positivity)]
    intro v j
    rcases v with x | y
    · rcases x with _ | _
      · simp only [H, paramHypergraph, paramWeight]
        split_ifs
        · exact le_rfl
        · calc W₀ / (2 * (M : ℝ)) = (W₀ / 2) / (M : ℝ) := by ring
            _ ≤ W₀ / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · calc W₀ / (2 * (M : ℝ)) = (W₀ / 2) / (M : ℝ) := by ring
            _ ≤ W₀ / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · calc 1 / (2 * (M : ℝ)) = (1 / 2) / (M : ℝ) := by ring
            _ ≤ W₀ / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hM_pos.le
      · simp only [H, paramHypergraph, paramWeight]
        split_ifs
        · positivity
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · calc 1 / (2 * (M : ℝ)) = (1 / 2) / (M : ℝ) := by ring
            _ ≤ W₀ / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hM_pos.le
    · rcases y with _ | _
      · simp only [H, paramHypergraph, paramWeight]
        split_ifs
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
      · simp only [H, paramHypergraph, paramWeight]
        split_ifs
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
        · exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
  · have h0 := H.vertexWeight_le_maxVertexWeight (Sum.inl (Sum.inl ⟨0, by omega⟩)) ⟨0, by omega⟩
    simpa only [H, paramHypergraph, paramWeight, Fin.val_zero, ↓reduceIte] using h0

private lemma param_isNormalized {n d M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {W₀ u r₀ r₁ : ℝ} (hW₀ : 0 ≤ W₀) (hu : W₀ / 2 ≤ u) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hr₀_eq : W₀ + (n : ℝ) * u + (n : ℝ) * r₀ = 2 * (n : ℝ) + 1)
    (hr₁_eq : u + (n : ℝ) * r₁ + (n : ℝ) * u = 2 * (n : ℝ) + 1) :
    (paramHypergraph (d := d) hn hM W₀ u r₀ r₁ hW₀ hu hr₀ hr₁).IsNormalized (2 * n + 1) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [WeightedHypergraph.isNormalized_iff_totalWeight_eq]
  refine ⟨by omega, fun j ↦ ?_⟩
  simp only [WeightedHypergraph.totalWeight_apply, Fintype.sum_sum_type, paramHypergraph,
    paramWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  split_ifs
  · calc (M : ℝ) * (W₀ / (M : ℝ)) + (M : ℝ) * 0 +
        ((n : ℝ) * (M : ℝ) * (u / (M : ℝ)) + (n : ℝ) * (M : ℝ) * (r₀ / (M : ℝ)))
      = W₀ + (n : ℝ) * u + (n : ℝ) * r₀ := by field_simp; ring
    _ = 2 * (n : ℝ) + 1 := hr₀_eq
  · calc (M : ℝ) * (W₀ / (2 * (M : ℝ))) + (M : ℝ) * ((u - W₀ / 2) / (M : ℝ)) +
        ((n : ℝ) * (M : ℝ) * (r₁ / (M : ℝ)) + (n : ℝ) * (M : ℝ) * (u / (M : ℝ)))
      = u + (n : ℝ) * r₁ + (n : ℝ) * u := by field_simp; ring
    _ = 2 * (n : ℝ) + 1 := hr₁_eq
  · calc (M : ℝ) * (W₀ / (2 * (M : ℝ))) + (M : ℝ) * ((u - W₀ / 2) / (M : ℝ)) +
        ((n : ℝ) * (M : ℝ) * (r₁ / (M : ℝ)) + (n : ℝ) * (M : ℝ) * (u / (M : ℝ)))
      = u + (n : ℝ) * r₁ + (n : ℝ) * u := by field_simp; ring
    _ = 2 * (n : ℝ) + 1 := hr₁_eq
  · calc (M : ℝ) * (1 / (2 * (M : ℝ))) + (M : ℝ) * (1 / (2 * (M : ℝ))) +
        ((n : ℝ) * (M : ℝ) * (1 / (M : ℝ)) + (n : ℝ) * (M : ℝ) * (1 / (M : ℝ)))
      = 2 * (n : ℝ) + 1 := by field_simp; ring

private lemma param_not_reducing_type1 {n d M : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d) (hM : 1 ≤ M)
    {W₀ u r₀ r₁ : ℝ} (hW₀ : 0 ≤ W₀) (hu_half : W₀ / 2 ≤ u) (hu_lo : 1 ≤ u)
    (hr₀_nn : 0 ≤ r₀) (hr₁_nn : 0 ≤ r₁) (x : Fin M) {target : Fin (2 * n + 1)}
    (ht : target ≠ paramPartition n M (Sum.inl (Sum.inl x))) :
    let H := paramHypergraph (d := d) hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn
    let π := paramPartition n M
    ¬ H.l1Imbalance u (moveVertex π (Sum.inl (Sum.inl x)) target) < H.l1Imbalance u π := by
  intro H π hlt
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpv : π (Sum.inl (Sum.inl x)) = 0 := rfl
  have ht_ne0 : target ≠ 0 := ht
  have htg0 : target.1 ≠ 0 := fun h0 ↦ ht_ne0 (Fin.ext h0)
  have hdiff := H.l1Imbalance_moveVertex_sub u π (Sum.inl (Sum.inl x)) ht
  have hsrc_term : ∀ j : Fin d,
      -(H.vertexWeight (Sum.inl (Sum.inl x)) j) ≤
        max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) 0 j - u) 0 -
          max (H.blockWeight π 0 j - u) 0 := by
    intro j
    rw [← hpv, H.blockWeight_moveVertex_source π (Sum.inl (Sum.inl x)) ht j, hpv]
    have h1 : H.blockWeight π 0 j - u ≤
        max (H.blockWeight π 0 j - H.vertexWeight (Sum.inl (Sum.inl x)) j - u) 0 +
          H.vertexWeight (Sum.inl (Sum.inl x)) j := by
      linarith [le_max_left (H.blockWeight π 0 j -
        H.vertexWeight (Sum.inl (Sum.inl x)) j - u) 0]
    have h2 : (0 : ℝ) ≤
        max (H.blockWeight π 0 j - H.vertexWeight (Sum.inl (Sum.inl x)) j - u) 0 +
          H.vertexWeight (Sum.inl (Sum.inl x)) j := by
      linarith [le_max_right (H.blockWeight π 0 j -
        H.vertexWeight (Sum.inl (Sum.inl x)) j - u) 0,
        H.vertexWeight_nonneg (Sum.inl (Sum.inl x)) j]
    linarith [max_le h1 h2]
  have hsrc_ge_j1 : ∀ j : Fin d, j.1 ≠ 0 →
      0 ≤ max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) 0 j - u) 0 -
        max (H.blockWeight π 0 j - u) 0 := by
    intro j hj0
    have hbw : H.blockWeight π 0 j ≤ u := by
      have h := param_blockWeight_eq hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn 0 j
      simp only [Fin.val_zero, ↓reduceIte, hj0] at h
      change H.blockWeight π 0 j = _ at h
      rw [h]
      split_ifs <;> linarith
    rw [max_eq_right (sub_nonpos.mpr hbw), sub_zero]
    exact le_max_right _ _
  have htgt_ge : ∀ j : Fin d,
      0 ≤ max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) target j - u) 0 -
        max (H.blockWeight π target j - u) 0 := by
    intro j
    rw [H.blockWeight_moveVertex_target π (Sum.inl (Sum.inl x)) ht j]
    have hc_nn := H.vertexWeight_nonneg (Sum.inl (Sum.inl x)) j
    exact sub_nonneg.mpr (max_le_max_right 0 (by linarith))
  by_cases htn : target.1 ≤ n
  · let j0 : Fin d := ⟨0, by omega⟩
    have hbw_t0 : H.blockWeight π target j0 = u := by
      have h := param_blockWeight_eq hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn target j0
      simp only [htg0, htn, ↓reduceIte, j0] at h
      exact h
    have hterm0 :
        0 ≤ (max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) 0 j0 - u) 0 -
              max (H.blockWeight π 0 j0 - u) 0) +
            (max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) target j0 - u) 0 -
              max (H.blockWeight π target j0 - u) 0) := by
      have hs0 := hsrc_term j0
      have hw0 : H.vertexWeight (Sum.inl (Sum.inl x)) j0 = W₀ / (M : ℝ) := by
        simp [H, paramHypergraph, paramWeight, j0]
      have hmax1 : max (u + W₀ / (M : ℝ) - u) 0 = W₀ / (M : ℝ) := by
        rw [add_sub_cancel_left]
        exact max_eq_left (by positivity)
      have hmax2 : max (u - u) 0 = 0 := by simp
      rw [H.blockWeight_moveVertex_target π (Sum.inl (Sum.inl x)) ht j0, hbw_t0, hw0, hmax1, hmax2]
      rw [hw0] at hs0
      linarith
    have hnonneg :
        0 ≤ H.l1Imbalance u (moveVertex π (Sum.inl (Sum.inl x)) target) - H.l1Imbalance u π := by
      rw [hdiff, hpv]
      simp only [WeightedHypergraph.blockL1Imbalance_eq_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      refine add_nonneg hterm0 (Finset.sum_nonneg fun j hj ↦ ?_)
      have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      exact add_nonneg (hsrc_ge_j1 j hj0) (htgt_ge j)
    linarith
  · let j0 : Fin d := ⟨0, by omega⟩
    let j1 : Fin d := ⟨1, by omega⟩
    let j2 : Fin d := ⟨2, by omega⟩
    have hbw_t1 : H.blockWeight π target j1 = u := by
      have h := param_blockWeight_eq hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn target j1
      simp only [htg0, htn, ↓reduceIte, j1] at h
      exact h
    have hbw_t2 : H.blockWeight π target j2 = u := by
      have h := param_blockWeight_eq hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn target j2
      simp only [htg0, htn, ↓reduceIte, j2] at h
      exact h
    have h01 : j0 ≠ j1 := by intro h; have hv := congrArg Fin.val h; simp [j0, j1] at hv
    have h02 : j0 ≠ j2 := by intro h; have hv := congrArg Fin.val h; simp [j0, j2] at hv
    have h12 : j1 ≠ j2 := by intro h; have hv := congrArg Fin.val h; simp [j1, j2] at hv
    have hs0 : -(W₀ / (M : ℝ)) ≤
        max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) 0 j0 - u) 0 -
          max (H.blockWeight π 0 j0 - u) 0 := by
      have h := hsrc_term j0
      have hw0 : H.vertexWeight (Sum.inl (Sum.inl x)) j0 = W₀ / (M : ℝ) := by
        simp [H, paramHypergraph, paramWeight, j0]
      linarith
    have ht1 : W₀ / (2 * (M : ℝ)) ≤
        max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) target j1 - u) 0 -
          max (H.blockWeight π target j1 - u) 0 := by
      rw [H.blockWeight_moveVertex_target π (Sum.inl (Sum.inl x)) ht j1, hbw_t1]
      have hw1 : H.vertexWeight (Sum.inl (Sum.inl x)) j1 = W₀ / (2 * (M : ℝ)) := by
        simp [H, paramHypergraph, paramWeight, j1]
      rw [hw1, add_sub_cancel_left, sub_self, max_eq_left (by positivity),
        max_eq_right (le_refl 0), sub_zero]
    have ht2 : W₀ / (2 * (M : ℝ)) ≤
        max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) target j2 - u) 0 -
          max (H.blockWeight π target j2 - u) 0 := by
      rw [H.blockWeight_moveVertex_target π (Sum.inl (Sum.inl x)) ht j2, hbw_t2]
      have hw2 : H.vertexWeight (Sum.inl (Sum.inl x)) j2 = W₀ / (2 * (M : ℝ)) := by
        simp [H, paramHypergraph, paramWeight, j2]
      rw [hw2, add_sub_cancel_left, sub_self, max_eq_left (by positivity),
        max_eq_right (le_refl 0), sub_zero]
    have hnonneg :
        0 ≤ H.l1Imbalance u (moveVertex π (Sum.inl (Sum.inl x)) target) - H.l1Imbalance u π := by
      rw [hdiff, hpv]
      simp only [WeightedHypergraph.blockL1Imbalance_eq_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ j2⟩⟩)]
      have hrest :
          0 ≤ ∑ j ∈ ((Finset.univ.erase j0).erase j1).erase j2,
            ((max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) 0 j - u) 0 -
              max (H.blockWeight π 0 j - u) 0) +
             (max (H.blockWeight (moveVertex π (Sum.inl (Sum.inl x)) target) target j - u) 0 -
              max (H.blockWeight π target j - u) 0)) := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj2 : j ≠ j2 := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj0 : j ≠ j0 :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        exact add_nonneg (hsrc_ge_j1 j (fun h ↦ hj0 (Fin.ext h))) (htgt_ge j)
      have hs1 := hsrc_ge_j1 j1 (by simp [j1])
      have hs2 := hsrc_ge_j1 j2 (by simp [j2])
      have ht0 := htgt_ge j0
      have hbal_id : -(W₀ / (M : ℝ)) + W₀ / (2 * (M : ℝ)) + W₀ / (2 * (M : ℝ)) = 0 := by ring
      linarith
    linarith

private lemma param_not_reducing_type2 {n d M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {W₀ u r₀ r₁ : ℝ} (hW₀ : 0 ≤ W₀) (hu_half : W₀ / 2 ≤ u) (hu_lo : 1 ≤ u)
    (hr₀_nn : 0 ≤ r₀) (hr₁_nn : 0 ≤ r₁) (x : Fin M) {target : Fin (2 * n + 1)}
    (ht : target ≠ paramPartition n M (Sum.inl (Sum.inr x))) :
    let H := paramHypergraph (d := d) hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn
    let π := paramPartition n M
    ¬ H.l1Imbalance u (moveVertex π (Sum.inl (Sum.inr x)) target) < H.l1Imbalance u π := by
  intro H π hlt
  have hdiff := H.l1Imbalance_moveVertex_sub u π (Sum.inl (Sum.inr x)) ht
  have hpv : π (Sum.inl (Sum.inr x)) = 0 := rfl
  have hsrc_ge : H.blockL1Imbalance u π 0 ≤
      H.blockL1Imbalance u (moveVertex π (Sum.inl (Sum.inr x)) target) 0 := by
    simp only [WeightedHypergraph.blockL1Imbalance_eq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← hpv, H.blockWeight_moveVertex_source π (Sum.inl (Sum.inr x)) ht j, hpv]
    by_cases hj0 : j.1 = 0
    · have hw0 : H.vertexWeight (Sum.inl (Sum.inr x)) j = 0 := by
        simp [H, paramHypergraph, paramWeight, hj0]
      rw [hw0, sub_zero]
    · have hbw : H.blockWeight π 0 j ≤ u := by
        have h := param_blockWeight_eq hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn 0 j
        simp only [Fin.val_zero, ↓reduceIte, hj0] at h
        change H.blockWeight π 0 j = _ at h
        rw [h]
        split_ifs <;> linarith
      rw [max_eq_right (sub_nonpos.mpr hbw)]
      exact le_max_right _ _
  have htgt_ge : H.blockL1Imbalance u π target ≤
      H.blockL1Imbalance u (moveVertex π (Sum.inl (Sum.inr x)) target) target := by
    simp only [WeightedHypergraph.blockL1Imbalance_eq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [H.blockWeight_moveVertex_target π (Sum.inl (Sum.inr x)) ht j]
    have hnn := H.vertexWeight_nonneg (Sum.inl (Sum.inr x)) j
    exact max_le_max_right 0 (by linarith)
  rw [hpv] at hdiff
  linarith

private lemma param_not_reducing_aux {n d M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {W₀ u r₀ r₁ : ℝ} (hW₀ : 0 ≤ W₀) (hu_half : W₀ / 2 ≤ u) (hu_lo : 1 ≤ u)
    (hr₀_nn : 0 ≤ r₀) (hr₀_le : r₀ ≤ u) (hr₁_nn : 0 ≤ r₁) (hr₁_le : r₁ ≤ u)
    (v : (Fin n × Fin M) ⊕ (Fin n × Fin M)) {target : Fin (2 * n + 1)}
    (ht : target ≠ paramPartition n M (Sum.inr v)) :
    let H := paramHypergraph (d := d) hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn
    let π := paramPartition n M
    ¬ H.l1Imbalance u (moveVertex π (Sum.inr v) target) < H.l1Imbalance u π := by
  intro H π hlt
  have hdiff := H.l1Imbalance_moveVertex_sub u π (Sum.inr v) ht
  have hsrc_zero : H.blockL1Imbalance u π (π (Sum.inr v)) = 0 := by
    rw [WeightedHypergraph.blockL1Imbalance_eq_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases v with p | p
    · have hpv0 : (π (Sum.inr (Sum.inl p))).1 ≠ 0 := by simp [π, paramPartition]
      have hpvn : (π (Sum.inr (Sum.inl p))).1 ≤ n := by
        simp only [π, paramPartition]
        exact p.1.isLt
      have h := param_blockWeight_eq hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn
        (π (Sum.inr (Sum.inl p))) j
      simp only [hpv0, hpvn, ↓reduceIte] at h
      change H.blockWeight π (π (Sum.inr (Sum.inl p))) j = _ at h
      rw [h]
      apply max_eq_right
      split_ifs <;> linarith
    · have hpv0 : (π (Sum.inr (Sum.inr p))).1 ≠ 0 := by simp [π, paramPartition]
      have hpvn : ¬ (π (Sum.inr (Sum.inr p))).1 ≤ n := by
        simp only [π, paramPartition]
        omega
      have h := param_blockWeight_eq hn hM W₀ u r₀ r₁ hW₀ hu_half hr₀_nn hr₁_nn
        (π (Sum.inr (Sum.inr p))) j
      simp only [hpv0, hpvn, ↓reduceIte] at h
      change H.blockWeight π (π (Sum.inr (Sum.inr p))) j = _ at h
      rw [h]
      apply max_eq_right
      split_ifs <;> linarith
  have hsrc_nn : 0 ≤ H.blockL1Imbalance u (moveVertex π (Sum.inr v) target) (π (Sum.inr v)) :=
    H.blockL1Imbalance_nonneg u _ _
  have htgt_ge : H.blockL1Imbalance u π target ≤
      H.blockL1Imbalance u (moveVertex π (Sum.inr v) target) target := by
    simp only [WeightedHypergraph.blockL1Imbalance_eq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [H.blockWeight_moveVertex_target π (Sum.inr v) ht j]
    have hnn := H.vertexWeight_nonneg (Sum.inr v) j
    exact max_le_max_right 0 (by linarith)
  linarith

/-- Core parametric `(2n + 1)`-block local-minimum witness for fixed `M ≥ 1` and
`W₀ = 1 + τ + ε`. -/
private lemma param_witness_props {n d M : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d) (hM : 1 ≤ M)
    {ε τ u δ : ℝ} (hε : 0 < ε) (hτ_nn : 0 ≤ τ)
    (hτ_le : τ ≤ 1 - 1 / ((n : ℝ) + 1) - ε)
    (hu_lo : 1 ≤ u) (hu_hi : u ≤ 1 + τ) (hWM_le_δ : (1 + τ + ε) / (M : ℝ) ≤ δ)
    (hWM_le_one : (1 + τ + ε) / (M : ℝ) ≤ 1) :
    ∃ (H : WeightedHypergraph (ParamHighDimVertex n M) d),
      H.toHypergraph.edgeSet.Nonempty ∧
      (∀ e ∈ H.toHypergraph.edgeSet, e.Nonempty) ∧
      H.HasUnitBoundedWeights ∧
      H.IsNormalized (2 * n + 1) ∧
      H.maxVertexWeight = (1 + τ + ε) / (M : ℝ) ∧
      0 < H.maxVertexWeight ∧
      H.maxVertexWeight ≤ δ ∧
      1 + τ < ‖H.blockWeight (paramPartition n M) 0‖ ∧
      ¬ H.IsBalanced τ (paramPartition n M) ∧
      ∀ π' : ParamHighDimVertex n M → Fin (2 * n + 1),
        ¬ H.IsImbalanceReducingMove u (paramPartition n M) π' := by
  let W₀ : ℝ := 1 + τ + ε
  let r₀ : ℝ := ((2 * (n : ℝ) + 1) - W₀ - (n : ℝ) * u) / (n : ℝ)
  let r₁ : ℝ := ((2 * (n : ℝ) + 1) - ((n : ℝ) + 1) * u) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hW₀_gt1 : 1 < W₀ := by dsimp [W₀]; linarith
  have hW₀_lt2 : W₀ < 2 := by
    have hinv : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hn1_pos
    dsimp [W₀]
    linarith
  have hu_lt_W₀ : u < W₀ := by dsimp [W₀]; linarith
  have hu_half : W₀ / 2 ≤ u := by linarith
  have h_np1_u : ((n : ℝ) + 1) * u ≤ 2 * (n : ℝ) + 1 - ((n : ℝ) + 1) * ε := by
    have h1 : u ≤ 2 - 1 / ((n : ℝ) + 1) - ε := by linarith
    have h2 : ((n : ℝ) + 1) * u ≤ ((n : ℝ) + 1) * (2 - 1 / ((n : ℝ) + 1) - ε) :=
      mul_le_mul_of_nonneg_left h1 hn1_pos.le
    have h3 : ((n : ℝ) + 1) * (2 - 1 / ((n : ℝ) + 1) - ε) =
        2 * (n : ℝ) + 1 - ((n : ℝ) + 1) * ε := by
      field_simp
      ring
    linarith
  have hr₁_nn : 0 ≤ r₁ := by
    dsimp [r₁]
    exact div_nonneg (by linarith [mul_pos hn1_pos hε]) hn_pos.le
  have hr₁_le : r₁ ≤ u := by
    dsimp [r₁]
    rw [div_le_iff₀ hn_pos]
    have h2n1 : 2 * (n : ℝ) + 1 ≤ (2 * (n : ℝ) + 1) * u := by nlinarith
    linarith
  have hr₀_nn : 0 ≤ r₀ := by
    dsimp [r₀]
    have hsum : W₀ + (n : ℝ) * u ≤ 2 * (n : ℝ) + 1 - (n : ℝ) * ε := by
      have h1 : W₀ + (n : ℝ) * u ≤ (1 + τ + ε) + (n : ℝ) * (1 + τ) := by
        dsimp [W₀]
        nlinarith
      have h2 : (1 + τ + ε) + (n : ℝ) * (1 + τ) = ((n : ℝ) + 1) * (1 + τ) + ε := by ring
      have h3 : ((n : ℝ) + 1) * (1 + τ) ≤ ((n : ℝ) + 1) * (2 - 1 / ((n : ℝ) + 1) - ε) :=
        mul_le_mul_of_nonneg_left (by linarith) hn1_pos.le
      have h4 : ((n : ℝ) + 1) * (2 - 1 / ((n : ℝ) + 1) - ε) =
          2 * (n : ℝ) + 1 - ((n : ℝ) + 1) * ε := by
        field_simp
        ring
      linarith
    exact div_nonneg (by linarith [mul_pos hn_pos hε]) hn_pos.le
  have hr₀_le : r₀ ≤ u := by
    dsimp [r₀]
    rw [div_le_iff₀ hn_pos]
    have h2nu : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * u := by nlinarith
    linarith
  have hr₀_eq : W₀ + (n : ℝ) * u + (n : ℝ) * r₀ = 2 * (n : ℝ) + 1 := by
    dsimp [r₀]; field_simp; ring
  have hr₁_eq : u + (n : ℝ) * r₁ + (n : ℝ) * u = 2 * (n : ℝ) + 1 := by
    dsimp [r₁]; field_simp; ring
  let H := paramHypergraph (d := d) hn hM W₀ u r₀ r₁ (by linarith) hu_half hr₀_nn hr₁_nn
  let π := paramPartition n M
  have hmax : H.maxVertexWeight = W₀ / (M : ℝ) :=
    param_maxVertexWeight hn hd hM hW₀_gt1 hW₀_lt2 hu_lo hu_lt_W₀ hr₀_nn hr₀_le hr₁_nn hr₁_le
  let j0 : Fin d := ⟨0, by omega⟩
  have hbw00 : H.blockWeight π 0 j0 = W₀ := by
    have h := param_blockWeight_eq hn hM W₀ u r₀ r₁ (by linarith) hu_half hr₀_nn hr₁_nn 0 j0
    simp only [↓reduceIte, j0] at h
    exact h
  refine ⟨H, ?_, ?_, ?_, ?_, hmax, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, rfl⟩
  · intro e he
    simp only [H, paramHypergraph, Set.mem_singleton_iff] at he
    subst he
    exact ⟨Sum.inl (Sum.inl ⟨0, by omega⟩), by simp⟩
  · rw [WeightedHypergraph.hasUnitBoundedWeights_iff]
    intro v j
    exact (H.vertexWeight_le_maxVertexWeight v j).trans (by rw [hmax]; exact hWM_le_one)
  · exact param_isNormalized hn hM (by linarith) hu_half hr₀_nn hr₁_nn hr₀_eq hr₁_eq
  · rw [hmax]
    exact div_pos (by linarith) hM_pos
  · rw [hmax]
    exact hWM_le_δ
  · have hnorm : H.blockWeight π 0 j0 ≤ ‖H.blockWeight π 0‖ := by
      have h1 := norm_le_pi_norm (H.blockWeight π 0) j0
      rwa [Real.norm_of_nonneg (H.blockWeight_nonneg π 0 j0)] at h1
    dsimp [W₀] at hbw00
    linarith
  · rw [H.isBalanced_iff]
    intro hbal
    have h0 := hbal 0 j0
    dsimp [W₀] at hbw00
    linarith
  · intro π' hmove
    rw [H.isImbalanceReducingMove_iff] at hmove
    obtain ⟨v, target, rfl, hlt⟩ := hmove
    by_cases ht : target = π v
    · rw [ht, moveVertex_same] at hlt
      exact lt_irrefl _ hlt
    · rcases v with (x | x) | y
      · exact param_not_reducing_type1 hn hd hM (by linarith) hu_half hu_lo hr₀_nn hr₁_nn x ht hlt
      · exact param_not_reducing_type2 hn hM (by linarith) hu_half hu_lo hr₀_nn hr₁_nn x ht hlt
      · exact param_not_reducing_aux hn hM (by linarith) hu_half hu_lo hr₀_nn hr₀_le
          hr₁_nn hr₁_le y ht hlt

/-- Parametric `(2n + 1)`-block higher-dimensional (`d ≥ 3`) lower-bound construction:
for any `n ≥ 1`, `d ≥ 3`, slack `ε > 0`, `τ` with `0 ≤ τ ≤ 1 - 1 / (n + 1) - ε`
(which can be arbitrarily close to `1` as `n → ∞` and `ε → 0`), threshold `u` with
`1 ≤ u ≤ 1 + τ`, and vertex-weight bound `δ > 0`, there exist a finite vertex type `V`,
a normalized `(2 * n + 1)`-way weighted hypergraph `H` with nonempty multi-pin hyperedges,
unit-bounded vertex weights (`c(v)_j ∈ [0, 1]`), and `0 < H.maxVertexWeight ≤ δ`, together
with a `(2 * n + 1)`-way partition `π` such that block `V_0` has `‖c(V_0)‖_∞ > 1 + τ`
(hence `¬ H.IsBalanced τ π`), yet **no** single-vertex move reduces `L_1^u(π)`. -/
theorem exists_imbalanced_local_minimum_parametric {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    {ε τ u δ : ℝ} (hε : 0 < ε) (hτ_nn : 0 ≤ τ)
    (hτ_le : τ ≤ 1 - 1 / ((n : ℝ) + 1) - ε)
    (hu_lo : 1 ≤ u) (hu_hi : u ≤ 1 + τ) (hδ : 0 < δ) :
    ∃ (V : Type) (_ : Fintype V) (H : WeightedHypergraph V d)
      (π : V → Fin (2 * n + 1)),
      H.toHypergraph.edgeSet.Nonempty ∧
      (∀ e ∈ H.toHypergraph.edgeSet, e.Nonempty) ∧
      H.HasUnitBoundedWeights ∧
      H.IsNormalized (2 * n + 1) ∧
      0 < H.maxVertexWeight ∧
      H.maxVertexWeight ≤ δ ∧
      1 + τ < ‖H.blockWeight π 0‖ ∧
      ¬ H.IsBalanced τ π ∧
      ∀ π' : V → Fin (2 * n + 1), ¬ H.IsImbalanceReducingMove u π π' := by
  have hm_pos : 0 < min δ 1 / 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hm_pos
  let M : ℕ := m + 1
  have hM : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h2M : 2 / (M : ℝ) ≤ min δ 1 := by
    have h1 : 1 / (M : ℝ) < min δ 1 / 2 := by simpa [M] using hm
    have h2 : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
    linarith
  have hW₀_lt2 : 1 + τ + ε < 2 := by
    have hinv : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
    linarith
  have hWM_lt : (1 + τ + ε) / (M : ℝ) ≤ min δ 1 := by
    have h1 : (1 + τ + ε) / (M : ℝ) ≤ 2 / (M : ℝ) :=
      div_le_div_of_nonneg_right hW₀_lt2.le hM_pos.le
    exact h1.trans h2M
  obtain ⟨H, hene, hemem, hunit, hnorm, _, hpos, hle_δ, hgt, hnbal, hmin⟩ :=
    param_witness_props hn hd hM hε hτ_nn hτ_le hu_lo hu_hi
      (hWM_lt.trans (min_le_left _ _)) (hWM_lt.trans (min_le_right _ _))
  exact ⟨ParamHighDimVertex n M, inferInstance, H, paramPartition n M,
    hene, hemem, hunit, hnorm, hpos, hle_δ, hgt, hnbal, hmin⟩

/-- Specialization of the parametric `(2n + 1)`-block construction to `u = 1 + H.maxVertexWeight`:
for any `n ≥ 1`, `d ≥ 3`, `ε > 0`, `0 < τ ≤ 1 - 1 / (n + 1) - ε`, and `δ > 0`, there exist a
normalized `(2 * n + 1)`-way weighted hypergraph `H` with `0 < H.maxVertexWeight ≤ min δ τ` and
a partition `π` having `1 + τ < ‖H.blockWeight π 0‖` (hence `¬ H.IsBalanced τ π`), yet admitting
no `L_1^{1 + H.maxVertexWeight}`-reducing single-vertex move. -/
theorem exists_imbalanced_local_minimum_parametric_one_plus_delta {n d : ℕ} (hn : 1 ≤ n)
    (hd : 3 ≤ d) {ε τ δ : ℝ} (hε : 0 < ε) (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ 1 - 1 / ((n : ℝ) + 1) - ε) (hδ : 0 < δ) :
    ∃ (V : Type) (_ : Fintype V) (H : WeightedHypergraph V d)
      (π : V → Fin (2 * n + 1)),
      H.HasUnitBoundedWeights ∧
      H.IsNormalized (2 * n + 1) ∧
      0 < H.maxVertexWeight ∧
      H.maxVertexWeight ≤ δ ∧
      H.maxVertexWeight ≤ τ ∧
      1 + τ < ‖H.blockWeight π 0‖ ∧
      ¬ H.IsBalanced τ π ∧
      ∀ π' : V → Fin (2 * n + 1),
        ¬ H.IsImbalanceReducingMove (1 + H.maxVertexWeight) π π' := by
  let δ' : ℝ := min δ (min τ 1)
  have hm_pos : 0 < δ' / 2 := by
    have : 0 < δ' := lt_min hδ (lt_min hτ_pos zero_lt_one)
    positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hm_pos
  let M : ℕ := m + 1
  have hM : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h2M : 2 / (M : ℝ) ≤ δ' := by
    have h1 : 1 / (M : ℝ) < δ' / 2 := by simpa [M] using hm
    have h2 : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
    linarith
  have hW₀_lt2 : 1 + τ + ε < 2 := by
    have hinv : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
    linarith
  have hWM_le : (1 + τ + ε) / (M : ℝ) ≤ δ' := by
    have h1 : (1 + τ + ε) / (M : ℝ) ≤ 2 / (M : ℝ) :=
      div_le_div_of_nonneg_right hW₀_lt2.le hM_pos.le
    exact h1.trans h2M
  have hWM_le_δ : (1 + τ + ε) / (M : ℝ) ≤ δ :=
    hWM_le.trans (min_le_left _ _)
  have hWM_le_τ : (1 + τ + ε) / (M : ℝ) ≤ τ :=
    hWM_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hWM_le_one : (1 + τ + ε) / (M : ℝ) ≤ 1 :=
    hWM_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let u : ℝ := 1 + (1 + τ + ε) / (M : ℝ)
  have hu_lo : 1 ≤ u := by
    dsimp [u]
    have hnn : 0 ≤ (1 + τ + ε) / (M : ℝ) := by positivity
    linarith
  have hu_hi : u ≤ 1 + τ := by
    dsimp [u]
    linarith
  obtain ⟨H, _, _, hunit, hnorm, hmax, hpos, hle_δ, hgt, hnbal, hmin⟩ :=
    param_witness_props hn hd hM hε hτ_pos.le hτ_le hu_lo hu_hi hWM_le_δ hWM_le_one
  have hu_eq : u = 1 + H.maxVertexWeight := by rw [hmax]
  rw [hu_eq] at hmin
  refine ⟨ParamHighDimVertex n M, inferInstance, H, paramPartition n M,
    hunit, hnorm, hpos, hle_δ, ?_, hgt, hnbal, hmin⟩
  rw [hmax]
  exact hWM_le_τ

end ParametricHigherDimObstruction

end Papers.arxiv_2605_28333
