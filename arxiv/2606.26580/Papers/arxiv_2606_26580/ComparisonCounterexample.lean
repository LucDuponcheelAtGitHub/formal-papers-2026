module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjun Yoo, "Graph-Based ECG Synthesis
   with Activation-Consistency Certification and Diagnostics-Aware Morphology Curation",
   arXiv:2606.26580, https://arxiv.org/abs/2606.26580v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26580.ComparisonCertificate

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Euclidean Comparison Counterexample and Joint Cardiac Pipeline Non-Vacuity

This module provides:

1. An explicit 7-vertex connected planar graph embedded in `EuclideanSpace ℝ (Fin 2)` with positive
   node conduction speeds and exact Euclidean travel-time edge weights `w_{ij} = ‖p_i - p_j‖ /
   max(v(i), v(j))` demonstrating that the one-sided lower bound `T(i) - x(i) ≤ m_max(x) * δ`
   cannot in general be upgraded to the two-sided bound `‖x - T‖ ≤ m_max(x) * δ` without also
   controlling the Eikonal shortest-path hop depth `m_max(T)` (or passing to `(N - 1) * δ`),
   together with its affine-calibrated counterpart for arbitrary `α > 0` and `β : ℝ`.
2. A joint intended-domain non-vacuity theorem (`canonicalHeart_joint_pipeline_nonvacuous`)
   instantiating the Bellman activation certificate, QRS/PR diagnostic interval stability bounds,
   12-lead forward ECG stability bound, and Stage-2 morphology curation simultaneously on the
   13-compartment multi-chamber `canonicalHeartGraph` and `canonicalTorsoNetwork`.

## Main declarations

- `Papers.arxiv_2606_26580.exists_euclidean_comparison_counterexample`: concrete 7-vertex 2D
  Euclidean travel-time graph with `bellmanResidualReal ≤ 1`, acyclic greedy predecessor map of
  maximum depth `3`, and `3 < ‖x - eikonalTimeReal‖`.
- `Papers.arxiv_2606_26580.exists_euclidean_affine_comparison_counterexample`: affine-calibrated
  counterexample for every `α > 0` and `β : ℝ` showing `m_max(τ - β; α w) * δ < ‖τ - (α T + β)‖`.
- `Papers.arxiv_2606_26580.canonicalHeart_joint_pipeline_nonvacuous`: simultaneous inhabitation
  of the Bellman certificate, diagnostic interval error bounds, 12-lead forward ECG error bound,
  and `e6CurationPolicy` acceptance on `canonicalHeartGraph`.

## Source correspondence

- `sections/02_methods.tex`: `\label{thm:comparison}` and
  `\label{eq:affine_residual}`.
- `sections/s1_proofs.tex`: lines 230–237 and `\label{prop:supp_affine_comparison}`
  (lines 323–355).
- `sections/03_results.tex`: `\label{sec:results_certificate}` and `\label{sec:results_curation}`.

## Formalization Notes

Documents and instantiates the compiling 2D Euclidean counterexample for the two-sided
$m_{\max}(x)\,\delta$ statement in `arXiv:2606.26580v2` (`\label{thm:comparison}`, and
`\label{prop:supp_affine_comparison}`).
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2606_26580

/-! ### 1. Concrete 7-Vertex 2D Euclidean Counterexample -/

private def ceAdj : Fin 7 → Fin 7 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 5 | 5, 4 => true
  | 0, 6 | 6, 0 | 6, 5 | 5, 6 => true
  | _, _ => false

private def ceGraph : SimpleGraph (Fin 7) where
  Adj i j := ceAdj i j = true
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [ceAdj]⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp [ceAdj] at h⟩

private lemma ceGraph_adj_iff (i j : Fin 7) : ceGraph.Adj i j ↔ ceAdj i j = true := Iff.rfl

private noncomputable def ceCoords : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[7, 0]
  | 2 => !₂[14, 0]
  | 3 => !₂[21, 0]
  | 4 => !₂[28, 0]
  | 5 => !₂[35, 0]
  | 6 => !₂[0, 12]

private noncomputable def ceSpeed : Fin 7 → ℝ
  | 0 | 6 => 24 / 5
  | 1 | 2 | 3 | 4 => 700
  | 5 => 370 / 6

private lemma ceSpeed_pos (i : Fin 7) : 0 < ceSpeed i := by
  fin_cases i <;> norm_num [ceSpeed]

private lemma norm_sub_ceCoords_sq (i j : Fin 7) :
    ‖ceCoords i - ceCoords j‖ ^ 2 =
      (ceCoords i 0 - ceCoords j 0) ^ 2 + (ceCoords i 1 - ceCoords j 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_sub_ceCoords_eq_of_sq {i j : Fin 7} {r : ℝ} (hr : 0 ≤ r)
    (hsq : (ceCoords i 0 - ceCoords j 0) ^ 2 + (ceCoords i 1 - ceCoords j 1) ^ 2 = r ^ 2) :
    ‖ceCoords i - ceCoords j‖ = r := by
  have h1 : ‖ceCoords i - ceCoords j‖ ^ 2 = r ^ 2 := by rw [norm_sub_ceCoords_sq, hsq]
  nlinarith [norm_nonneg (ceCoords i - ceCoords j)]

private lemma ceCoords_ne_of_adj (i j : Fin 7) (h : ceGraph.Adj i j) :
    ceCoords i ≠ ceCoords j := by
  intro heq
  have h0 : ‖ceCoords i - ceCoords j‖ ^ 2 = 0 := by simp [heq]
  rw [norm_sub_ceCoords_sq] at h0
  rw [ceGraph_adj_iff] at h
  fin_cases i <;> fin_cases j <;> simp [ceAdj] at h <;> norm_num [ceCoords] at h0

private noncomputable def ceWeight : Fin 7 → Fin 7 → ℝ :=
  travelTimeWeight (euclideanEdgeLength ceCoords) ceSpeed

private lemma ceWeight_posEdgeWeight : ceGraph.IsPosEdgeWeight ceWeight :=
  isPosEdgeWeight_euclideanTravelTime ceCoords_ne_of_adj ceSpeed_pos

private lemma ceWeight_01 : ceWeight 0 1 = 1 / 100 := by
  have hd : ‖ceCoords 0 - ceCoords 1‖ = 7 :=
    norm_sub_ceCoords_eq_of_sq (by norm_num) (by norm_num [ceCoords])
  simp only [ceWeight, travelTimeWeight_apply, euclideanEdgeLength_apply, hd, ceSpeed]
  norm_num

private lemma ceWeight_12 : ceWeight 1 2 = 1 / 100 := by
  have hd : ‖ceCoords 1 - ceCoords 2‖ = 7 :=
    norm_sub_ceCoords_eq_of_sq (by norm_num) (by norm_num [ceCoords])
  simp only [ceWeight, travelTimeWeight_apply, euclideanEdgeLength_apply, hd, ceSpeed]
  norm_num

private lemma ceWeight_21 : ceWeight 2 1 = 1 / 100 := by
  rw [ceWeight_posEdgeWeight.symm 2 1, ceWeight_12]

private lemma ceWeight_23 : ceWeight 2 3 = 1 / 100 := by
  have hd : ‖ceCoords 2 - ceCoords 3‖ = 7 :=
    norm_sub_ceCoords_eq_of_sq (by norm_num) (by norm_num [ceCoords])
  simp only [ceWeight, travelTimeWeight_apply, euclideanEdgeLength_apply, hd, ceSpeed]
  norm_num

private lemma ceWeight_32 : ceWeight 3 2 = 1 / 100 := by
  rw [ceWeight_posEdgeWeight.symm 3 2, ceWeight_23]

private lemma ceWeight_34 : ceWeight 3 4 = 1 / 100 := by
  have hd : ‖ceCoords 3 - ceCoords 4‖ = 7 :=
    norm_sub_ceCoords_eq_of_sq (by norm_num) (by norm_num [ceCoords])
  simp only [ceWeight, travelTimeWeight_apply, euclideanEdgeLength_apply, hd, ceSpeed]
  norm_num

private lemma ceWeight_43 : ceWeight 4 3 = 1 / 100 := by
  rw [ceWeight_posEdgeWeight.symm 4 3, ceWeight_34]

private lemma ceWeight_45 : ceWeight 4 5 = 1 / 100 := by
  have hd : ‖ceCoords 4 - ceCoords 5‖ = 7 :=
    norm_sub_ceCoords_eq_of_sq (by norm_num) (by norm_num [ceCoords])
  simp only [ceWeight, travelTimeWeight_apply, euclideanEdgeLength_apply, hd, ceSpeed]
  norm_num

private lemma ceWeight_54 : ceWeight 5 4 = 1 / 100 := by
  rw [ceWeight_posEdgeWeight.symm 5 4, ceWeight_45]

private lemma ceWeight_06 : ceWeight 0 6 = 5 / 2 := by
  have hd : ‖ceCoords 0 - ceCoords 6‖ = 12 :=
    norm_sub_ceCoords_eq_of_sq (by norm_num) (by norm_num [ceCoords])
  simp only [ceWeight, travelTimeWeight_apply, euclideanEdgeLength_apply, hd, ceSpeed]
  norm_num

private lemma ceWeight_65 : ceWeight 6 5 = 3 / 5 := by
  have hd : ‖ceCoords 6 - ceCoords 5‖ = 37 :=
    norm_sub_ceCoords_eq_of_sq (by norm_num) (by norm_num [ceCoords])
  simp only [ceWeight, travelTimeWeight_apply, euclideanEdgeLength_apply, hd, ceSpeed]
  norm_num

private lemma ceWeight_56 : ceWeight 5 6 = 3 / 5 := by
  rw [ceWeight_posEdgeWeight.symm 5 6, ceWeight_65]

private noncomputable def ceCand : Fin 7 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 311 / 100
  | 5 => 211 / 100
  | 6 => 5 / 2

private def cePred : Fin 7 → Fin 7
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 5
  | 5 => 6
  | 6 => 0

private def ceRank : Fin 7 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 6 => 1
  | 5 => 2
  | 4 => 3

private lemma cePred_acyclic : IsAcyclicGreedyPred ({0} : Set (Fin 7)) cePred := by
  rw [isAcyclicGreedyPred_iff]
  intro v htr
  have hlt : ∀ {a b : Fin 7}, GreedyPredStep ({0} : Set (Fin 7)) cePred a b →
      ceRank a < ceRank b := by
    intro a b h
    rw [greedyPredStep_iff] at h
    rcases h with ⟨hb, rfl⟩
    fin_cases b
    · exact absurd rfl hb
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have htrans : ∀ {a b : Fin 7},
      Relation.TransGen (GreedyPredStep ({0} : Set (Fin 7)) cePred) a b →
        ceRank a < ceRank b := by
    intro a b h
    induction h with
    | single h1 => exact hlt h1
    | tail _ h2 ih => exact ih.trans (hlt h2)
  exact lt_irrefl _ (htrans htr)

private lemma ceGraph_connected : ceGraph.Connected where
  preconnected := by
    have h01 : ceGraph.Reachable 0 1 :=
      SimpleGraph.Adj.reachable ((ceGraph_adj_iff 0 1).mpr (by decide))
    have h12 : ceGraph.Reachable 1 2 :=
      SimpleGraph.Adj.reachable ((ceGraph_adj_iff 1 2).mpr (by decide))
    have h23 : ceGraph.Reachable 2 3 :=
      SimpleGraph.Adj.reachable ((ceGraph_adj_iff 2 3).mpr (by decide))
    have h34 : ceGraph.Reachable 3 4 :=
      SimpleGraph.Adj.reachable ((ceGraph_adj_iff 3 4).mpr (by decide))
    have h45 : ceGraph.Reachable 4 5 :=
      SimpleGraph.Adj.reachable ((ceGraph_adj_iff 4 5).mpr (by decide))
    have h06 : ceGraph.Reachable 0 6 :=
      SimpleGraph.Adj.reachable ((ceGraph_adj_iff 0 6).mpr (by decide))
    have hfrom0 : ∀ v : Fin 7, ceGraph.Reachable 0 v := fun v ↦ by
      fin_cases v
      exacts [.refl 0, h01, h01.trans h12, (h01.trans h12).trans h23,
        ((h01.trans h12).trans h23).trans h34, (((h01.trans h12).trans h23).trans h34).trans h45,
        h06]
    exact fun u v ↦ (hfrom0 u).symm.trans (hfrom0 v)
  nonempty := ⟨0⟩

private lemma bellmanOpReal_ceCand_vals :
    bellmanOpReal ceGraph {0} ceWeight ceCand 0 = 0 ∧
      bellmanOpReal ceGraph {0} ceWeight ceCand 1 = 1 / 100 ∧
      bellmanOpReal ceGraph {0} ceWeight ceCand 2 = 101 / 100 ∧
      bellmanOpReal ceGraph {0} ceWeight ceCand 3 = 201 / 100 ∧
      bellmanOpReal ceGraph {0} ceWeight ceCand 4 = 212 / 100 ∧
      bellmanOpReal ceGraph {0} ceWeight ceCand 5 = 31 / 10 ∧
      bellmanOpReal ceGraph {0} ceWeight ceCand 6 = 5 / 2 := by
  have h0 : bellmanOpReal ceGraph {0} ceWeight ceCand 0 = 0 :=
    bellmanOpReal_of_mem ceGraph {0} ceWeight ceCand (by simp)
  have h1 : bellmanOpReal ceGraph {0} ceWeight ceCand 1 = 1 / 100 := by
    refine le_antisymm ?_ ?_
    · exact (bellmanOpReal_le_add_of_adj ceWeight ceCand (by decide)
        ((ceGraph_adj_iff 0 1).mpr (by decide))).trans_eq (by simp [ceCand, ceWeight_01])
    · obtain ⟨j, hadj, heq⟩ := exists_adj_bellmanOpReal_eq (S := {0}) (i := 1) ceWeight ceCand
        (by decide) ⟨0, (ceGraph_adj_iff 0 1).mpr (by decide)⟩
      rw [heq]; rw [ceGraph_adj_iff] at hadj
      fin_cases j <;> (try exact absurd hadj (by decide)) <;>
        simp [ceCand, ceWeight_01, ceWeight_21]
  have h2 : bellmanOpReal ceGraph {0} ceWeight ceCand 2 = 101 / 100 := by
    refine le_antisymm ?_ ?_
    · exact (bellmanOpReal_le_add_of_adj ceWeight ceCand (by decide)
        ((ceGraph_adj_iff 1 2).mpr (by decide))).trans_eq (by simp [ceCand, ceWeight_12]; norm_num)
    · obtain ⟨j, hadj, heq⟩ := exists_adj_bellmanOpReal_eq (S := {0}) (i := 2) ceWeight ceCand
        (by decide) ⟨1, (ceGraph_adj_iff 1 2).mpr (by decide)⟩
      rw [heq]; rw [ceGraph_adj_iff] at hadj
      fin_cases j <;> (try exact absurd hadj (by decide)) <;>
        simp [ceCand, ceWeight_12, ceWeight_32] <;> norm_num
  have h3 : bellmanOpReal ceGraph {0} ceWeight ceCand 3 = 201 / 100 := by
    refine le_antisymm ?_ ?_
    · exact (bellmanOpReal_le_add_of_adj ceWeight ceCand (by decide)
        ((ceGraph_adj_iff 2 3).mpr (by decide))).trans_eq (by simp [ceCand, ceWeight_23]; norm_num)
    · obtain ⟨j, hadj, heq⟩ := exists_adj_bellmanOpReal_eq (S := {0}) (i := 3) ceWeight ceCand
        (by decide) ⟨2, (ceGraph_adj_iff 2 3).mpr (by decide)⟩
      rw [heq]; rw [ceGraph_adj_iff] at hadj
      fin_cases j <;> (try exact absurd hadj (by decide)) <;>
        simp [ceCand, ceWeight_23, ceWeight_43] <;> norm_num
  have h4 : bellmanOpReal ceGraph {0} ceWeight ceCand 4 = 212 / 100 := by
    refine le_antisymm ?_ ?_
    · exact (bellmanOpReal_le_add_of_adj ceWeight ceCand (by decide)
        ((ceGraph_adj_iff 5 4).mpr (by decide))).trans_eq (by simp [ceCand, ceWeight_54]; norm_num)
    · obtain ⟨j, hadj, heq⟩ := exists_adj_bellmanOpReal_eq (S := {0}) (i := 4) ceWeight ceCand
        (by decide) ⟨5, (ceGraph_adj_iff 5 4).mpr (by decide)⟩
      rw [heq]; rw [ceGraph_adj_iff] at hadj
      fin_cases j <;> (try exact absurd hadj (by decide)) <;>
        simp [ceCand, ceWeight_34, ceWeight_54] <;> norm_num
  have h5 : bellmanOpReal ceGraph {0} ceWeight ceCand 5 = 31 / 10 := by
    refine le_antisymm ?_ ?_
    · exact (bellmanOpReal_le_add_of_adj ceWeight ceCand (by decide)
        ((ceGraph_adj_iff 6 5).mpr (by decide))).trans_eq (by simp [ceCand, ceWeight_65]; norm_num)
    · obtain ⟨j, hadj, heq⟩ := exists_adj_bellmanOpReal_eq (S := {0}) (i := 5) ceWeight ceCand
        (by decide) ⟨6, (ceGraph_adj_iff 6 5).mpr (by decide)⟩
      rw [heq]; rw [ceGraph_adj_iff] at hadj
      fin_cases j <;> (try exact absurd hadj (by decide)) <;>
        simp [ceCand, ceWeight_45, ceWeight_65] <;> norm_num
  have h6 : bellmanOpReal ceGraph {0} ceWeight ceCand 6 = 5 / 2 := by
    refine le_antisymm ?_ ?_
    · exact (bellmanOpReal_le_add_of_adj ceWeight ceCand (by decide)
        ((ceGraph_adj_iff 0 6).mpr (by decide))).trans_eq (by simp [ceCand, ceWeight_06])
    · obtain ⟨j, hadj, heq⟩ := exists_adj_bellmanOpReal_eq (S := {0}) (i := 6) ceWeight ceCand
        (by decide) ⟨0, (ceGraph_adj_iff 0 6).mpr (by decide)⟩
      rw [heq]; rw [ceGraph_adj_iff] at hadj
      fin_cases j <;> (try exact absurd hadj (by decide)) <;>
        simp [ceCand, ceWeight_06, ceWeight_56]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma cePred_isGreedy :
    IsGreedyPredecessorReal ceGraph {0} ceWeight ceCand cePred := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := bellmanOpReal_ceCand_vals
  rw [isGreedyPredecessorReal_iff]
  intro i hi
  rw [mem_greedyPredSetReal]
  fin_cases i
  · exact absurd rfl hi
  · exact ⟨(ceGraph_adj_iff 0 1).mpr (by decide), by simp [cePred, ceCand, ceWeight_01, h1]⟩
  · exact ⟨(ceGraph_adj_iff 1 2).mpr (by decide),
      by simp [cePred, ceCand, ceWeight_12, h2]; norm_num⟩
  · exact ⟨(ceGraph_adj_iff 2 3).mpr (by decide),
      by simp [cePred, ceCand, ceWeight_23, h3]; norm_num⟩
  · exact ⟨(ceGraph_adj_iff 5 4).mpr (by decide),
      by simp [cePred, ceCand, ceWeight_54, h4]; norm_num⟩
  · exact ⟨(ceGraph_adj_iff 6 5).mpr (by decide),
      by simp [cePred, ceCand, ceWeight_65, h5]; norm_num⟩
  · exact ⟨(ceGraph_adj_iff 0 6).mpr (by decide), by simp [cePred, ceCand, ceWeight_06, h6]⟩

private lemma maxGreedyDepth_cePred_eq_three :
    maxGreedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic = 3 := by
  have hd0 : greedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic 0 = 0 :=
    greedyDepth_of_mem _ _ _ (by simp)
  have hd1 : greedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic 1 = 1 := by
    rw [greedyDepth_of_notMem _ _ _ (by simp), cePred, hd0]
  have hd2 : greedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic 2 = 2 := by
    rw [greedyDepth_of_notMem _ _ _ (by simp), cePred, hd1]
  have hd3 : greedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic 3 = 3 := by
    rw [greedyDepth_of_notMem _ _ _ (by simp), cePred, hd2]
  have hd6 : greedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic 6 = 1 := by
    rw [greedyDepth_of_notMem _ _ _ (by simp), cePred, hd0]
  have hd5 : greedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic 5 = 2 := by
    rw [greedyDepth_of_notMem _ _ _ (by simp), cePred, hd6]
  have hd4 : greedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic 4 = 3 := by
    rw [greedyDepth_of_notMem _ _ _ (by simp), cePred, hd5]
  refine le_antisymm ?_ (hd3 ▸ greedyDepth_le_maxGreedyDepth _ _ _ 3)
  rw [maxGreedyDepth_def]
  refine Finset.sup_le fun i _ ↦ ?_
  fin_cases i <;> simp [hd0, hd1, hd2, hd3, hd4, hd5, hd6]

private lemma bellmanResidualReal_ceCand_le_one :
    bellmanResidualReal ceGraph {0} ceWeight ceCand ≤ 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := bellmanOpReal_ceCand_vals
  rw [bellmanResidualReal_def]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i <;> simp [ceCand, h0, h1, h2, h3, h4, h5, h6] <;> norm_num

private lemma eikonalTimeReal_ceGraph_four_le :
    eikonalTimeReal ceGraph ({0} : Set (Fin 7)) ceWeight 4 ≤ 4 / 100 := by
  let p01 : ceGraph.Walk 0 1 := SimpleGraph.Adj.toWalk ((ceGraph_adj_iff 0 1).mpr (by decide))
  let p12 : ceGraph.Walk 1 2 := SimpleGraph.Adj.toWalk ((ceGraph_adj_iff 1 2).mpr (by decide))
  let p23 : ceGraph.Walk 2 3 := SimpleGraph.Adj.toWalk ((ceGraph_adj_iff 2 3).mpr (by decide))
  let p34 : ceGraph.Walk 3 4 := SimpleGraph.Adj.toWalk ((ceGraph_adj_iff 3 4).mpr (by decide))
  let p : ceGraph.Walk 0 4 := ((p01.append p12).append p23).append p34
  have hp_wt : p.weight ceWeight = 4 / 100 := by
    simp only [p, p01, p12, p23, p34, SimpleGraph.Walk.weight_append,
      SimpleGraph.Adj.toWalk, SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil,
      ceWeight_01, ceWeight_12, ceWeight_23, ceWeight_34]
    norm_num
  have h0_mem : (0 : Fin 7) ∈ ({0} : Set (Fin 7)) := Set.mem_singleton 0
  have hle := eikonalTime_le_walk_weight ceWeight_posEdgeWeight h0_mem p
  rw [← coe_eikonalTimeReal_of_reachable (w := ceWeight) ⟨0, h0_mem, p.reachable⟩,
    WithTop.coe_le_coe, hp_wt] at hle
  exact hle

/-- **Concrete 2D Euclidean counterexample to the unamended two-sided `m_max(x) * δ` bound**:
on the connected 7-vertex planar Euclidean travel-time graph `ceGraph` with source set `{0}`,
the positive activation field `ceCand` has Bellman residual `≤ 1` and a unique acyclic greedy
predecessor map `cePred` of maximum depth `3`, yet `3 < ‖ceCand - eikonalTimeReal ceGraph {0}
ceWeight‖` (specifically `|ceCand 4 - T 4| ≥ 307 / 100 > 3`). -/
theorem exists_euclidean_comparison_counterexample :
    ∃ (G : SimpleGraph (Fin 7)) (p : Fin 7 → EuclideanSpace ℝ (Fin 2)) (v : Fin 7 → ℝ)
      (S : Set (Fin 7)) (x : Fin 7 → ℝ) (π : Fin 7 → Fin 7)
      (hacyc : IsAcyclicGreedyPred S π),
      G.Connected ∧ S.Nonempty ∧
      G.IsPosEdgeWeight (travelTimeWeight (euclideanEdgeLength p) v) ∧
      IsRealActivationField S x ∧
      (∀ i, i ∉ S → 0 < x i) ∧
      bellmanResidualReal G S (travelTimeWeight (euclideanEdgeLength p) v) x ≤ 1 ∧
      IsGreedyPredecessorReal G S (travelTimeWeight (euclideanEdgeLength p) v) x π ∧
      (maxGreedyDepth S π hacyc : ℝ) * 1 <
        ‖x - eikonalTimeReal G S (travelTimeWeight (euclideanEdgeLength p) v)‖ := by
  refine ⟨ceGraph, ceCoords, ceSpeed, {0}, ceCand, cePred, cePred_acyclic,
    ceGraph_connected, ⟨0, rfl⟩, ceWeight_posEdgeWeight,
    fun s hs ↦ by simp only [Set.mem_singleton_iff] at hs; subst hs; rfl,
    fun i hi ↦ ?_, bellmanResidualReal_ceCand_le_one, cePred_isGreedy, ?_⟩
  · fin_cases i
    · exact absurd rfl hi
    · norm_num [ceCand]
    · norm_num [ceCand]
    · norm_num [ceCand]
    · norm_num [ceCand]
    · norm_num [ceCand]
    · norm_num [ceCand]
  · change (maxGreedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic : ℝ) * 1 <
      ‖ceCand - eikonalTimeReal ceGraph {0} ceWeight‖
    rw [maxGreedyDepth_cePred_eq_three]
    have h4 : (3 : ℝ) * 1 < |ceCand 4 - eikonalTimeReal ceGraph {0} ceWeight 4| := by
      have hT4 := eikonalTimeReal_ceGraph_four_le
      have hx4 : ceCand 4 = 311 / 100 := rfl
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact h4.trans_le ((Real.norm_eq_abs _).symm.trans_le
      (norm_le_pi_norm (ceCand - eikonalTimeReal ceGraph {0} ceWeight) 4))

/-- **Concrete affine-calibrated 2D Euclidean counterexample**: for every `α > 0` and `β : ℝ`,
the affine-shifted activation field `τ i = α * ceCand i + β` satisfies `τ s = β` on `S = {0}`,
has affine Bellman residual `affineBellmanResidualReal ≤ α` with acyclic scaled greedy predecessor
depth `3`, yet `3 * α < ‖τ - (α T + β)‖`. -/
theorem exists_euclidean_affine_comparison_counterexample {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ (G : SimpleGraph (Fin 7)) (p : Fin 7 → EuclideanSpace ℝ (Fin 2)) (v : Fin 7 → ℝ)
      (S : Set (Fin 7)) (τ : Fin 7 → ℝ) (π : Fin 7 → Fin 7)
      (hacyc : IsAcyclicGreedyPred S π),
      G.Connected ∧ S.Nonempty ∧
      G.IsPosEdgeWeight (travelTimeWeight (euclideanEdgeLength p) v) ∧
      (∀ s ∈ S, τ s = β) ∧
      affineBellmanResidualReal G S (travelTimeWeight (euclideanEdgeLength p) v) τ α β ≤ α ∧
      IsGreedyPredecessorReal G S
        (scaleWeight α (travelTimeWeight (euclideanEdgeLength p) v)) (fun i ↦ τ i - β) π ∧
      (maxGreedyDepth S π hacyc : ℝ) * α <
        ‖τ - fun i ↦
          α * eikonalTimeReal G S (travelTimeWeight (euclideanEdgeLength p) v) i + β‖ := by
  let τ : Fin 7 → ℝ := fun i ↦ α * ceCand i + β
  have hsub_eq : (fun i ↦ τ i - β) = α • ceCand := by
    funext i; simp [τ, Pi.smul_apply, smul_eq_mul]
  have hres : affineBellmanResidualReal ceGraph {0} ceWeight τ α β ≤ α := by
    rw [affineBellmanResidualReal_def, bellmanResidualReal_def, hsub_eq,
      bellmanOpReal_scaleWeight ceGraph {0} ceWeight hα ceCand, ← smul_sub,
      norm_smul, Real.norm_of_nonneg hα.le]
    exact mul_le_of_le_one_right hα.le bellmanResidualReal_ceCand_le_one
  have hπ : IsGreedyPredecessorReal ceGraph {0}
      (scaleWeight α ceWeight) (fun i ↦ τ i - β) cePred := by
    rw [hsub_eq, isGreedyPredecessorReal_iff]
    intro i hi
    rw [greedyPredSetReal_scaleWeight ceGraph {0} ceWeight ceCand hα i]
    have hg := cePred_isGreedy
    rw [isGreedyPredecessorReal_iff] at hg
    exact hg i hi
  refine ⟨ceGraph, ceCoords, ceSpeed, {0}, τ, cePred, cePred_acyclic,
    ceGraph_connected, ⟨0, rfl⟩, ceWeight_posEdgeWeight,
    fun s hs ↦ by simp only [Set.mem_singleton_iff] at hs; subst hs; simp [τ, ceCand],
    hres, hπ, ?_⟩
  change (maxGreedyDepth ({0} : Set (Fin 7)) cePred cePred_acyclic : ℝ) * α <
    ‖τ - fun i ↦ α * eikonalTimeReal ceGraph {0} ceWeight i + β‖
  rw [maxGreedyDepth_cePred_eq_three]
  have h4 : (3 : ℝ) * α < |τ 4 - (α * eikonalTimeReal ceGraph {0} ceWeight 4 + β)| := by
    have hT4 := eikonalTimeReal_ceGraph_four_le
    have hx4 : ceCand 4 = 311 / 100 := rfl
    have hdiff : τ 4 - (α * eikonalTimeReal ceGraph {0} ceWeight 4 + β) =
        α * (311 / 100 - eikonalTimeReal ceGraph {0} ceWeight 4) := by
      simp only [τ, hx4]; ring
    rw [hdiff, abs_of_pos (mul_pos hα (by linarith))]
    nlinarith
  exact h4.trans_le ((Real.norm_eq_abs _).symm.trans_le
    (norm_le_pi_norm (τ - fun i ↦ α * eikonalTimeReal ceGraph {0} ceWeight i + β) 4))

/-! ### 2. End-to-End Multi-Chamber Cardiac-Torso Pipeline Joint Non-Vacuity -/

private noncomputable def canonicalHeartWeight :
    CanonicalHeartNode → CanonicalHeartNode → ℝ :=
  fun i j ↦ @ite ℝ (canonicalHeartGraph.graph.Adj i j) (Classical.propDecidable _) 1 0

private lemma canonicalHeartWeight_isPosEdgeWeight :
    canonicalHeartGraph.graph.IsPosEdgeWeight canonicalHeartWeight := by
  refine ⟨fun {i j} hadj ↦ ?_, fun i j ↦ ?_⟩
  · simp [canonicalHeartWeight, hadj]
  · by_cases hadj : canonicalHeartGraph.graph.Adj i j
    · simp [canonicalHeartWeight, hadj, hadj.symm]
    · have hnot : ¬ canonicalHeartGraph.graph.Adj j i := fun h ↦ hadj h.symm
      simp [canonicalHeartWeight, hadj, hnot]

private lemma walk_canonicalHeartWeight_eq_length {a b : CanonicalHeartNode}
    (p : canonicalHeartGraph.graph.Walk a b) :
    p.weight canonicalHeartWeight = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons u v w hadj p' ih =>
    rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, ih]
    simp [canonicalHeartWeight, hadj, add_comm]

private def heartStage : CanonicalHeartNode → ℕ
  | .sa => 0
  | .raEndo => 1
  | .raEpi | .laEndo | .av => 2
  | .laEpi | .his => 3
  | .purkinjeLeft | .purkinjeRight => 4
  | .rvEndo | .lvEndo => 5
  | .rvEpi | .lvEpi => 6

private lemma heartStage_adj_le {u v : CanonicalHeartNode}
    (hadj : canonicalHeartGraph.graph.Adj u v) :
    heartStage v ≤ heartStage u + 1 := by
  rw [canonicalHeartGraph_adj_iff] at hadj
  fin_cases u <;> fin_cases v <;> (try exact absurd hadj (by decide)) <;> decide

private lemma heartStage_walk_le {a b : CanonicalHeartNode}
    (p : canonicalHeartGraph.graph.Walk a b) :
    heartStage b ≤ heartStage a + p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj p' ih =>
    have hstep := heartStage_adj_le hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- **Joint intended-domain non-vacuity across the full synthesis and certification pipeline**:
on the connected 13-compartment multi-chamber `canonicalHeartGraph` coupled to the boundary-grounded
`canonicalTorsoNetwork`, the exact Eikonal activation field `T` has zero Bellman residual,
every candidate field `x` with Bellman residual `≤ δ` and acyclic greedy predecessor map `π`
simultaneously satisfies the sharp `‖x - T‖`, `qrsDurationProxy`, `prDelayProxy`, and 12-lead
`canonicalForwardEcgLin` error certificates, and the resulting `DiagnosticsRecord.ofLatentFields`
is accepted by `e6CurationPolicy`. -/
theorem canonicalHeart_joint_pipeline_nonvacuous :
    ∃ (V_vent V_atr : Finset CanonicalHeartNode) (hVent : V_vent.Nonempty) (hAtr : V_atr.Nonempty)
      (w : CanonicalHeartNode → CanonicalHeartNode → ℝ),
      let T := eikonalTimeReal canonicalHeartGraph.graph canonicalHeartGraph.sources w
      let P_E6 := e6CurationPolicy 65 0 200 0 200 0 500
      let diag := DiagnosticsRecord.ofLatentFields V_vent hVent V_atr hAtr T (fun i ↦ T i + 250)
        (![1, 1] : Fin 2 → ℝ) (![90, 95] : Fin 2 → ℝ) (6 / 1000)
      canonicalHeartGraph.condNet.Connected ∧
        canonicalHeartGraph.graph.IsPosEdgeWeight w ∧
        bellmanResidual canonicalHeartGraph.graph canonicalHeartGraph.sources w
          (eikonalTime canonicalHeartGraph.graph canonicalHeartGraph.sources w) = 0 ∧
        P_E6.Accepts diag ∧
        ∀ {A : ℝ → ℝ} {K_A : ℝ≥0} (_hLip : LipschitzWith K_A A) {x : CanonicalHeartNode → ℝ}
          (_hx : IsRealActivationField canonicalHeartGraph.sources x) {δ : ℝ}
          (_hres : bellmanResidualReal canonicalHeartGraph.graph canonicalHeartGraph.sources w x ≤
            δ)
          {π : CanonicalHeartNode → CanonicalHeartNode}
          (_hπ : IsGreedyPredecessorReal canonicalHeartGraph.graph canonicalHeartGraph.sources w x
            π)
          (hacyc : IsAcyclicGreedyPred canonicalHeartGraph.sources π) (t : ℝ),
          let M : ℝ := max (maxGreedyDepth canonicalHeartGraph.sources π hacyc)
            (maxEikonalHopDepth canonicalHeartGraph.graph canonicalHeartGraph.sources w)
          ‖x - T‖ ≤ M * δ ∧
            |qrsDurationProxy V_vent hVent x - qrsDurationProxy V_vent hVent T| ≤ 2 * M * δ ∧
            |prDelayProxy V_vent hVent V_atr hAtr x - prDelayProxy V_vent hVent V_atr hAtr T| ≤
              2 * M * δ ∧
            ‖canonicalForwardEcgLin (fun i ↦ etTransmembrane A x i t) -
                canonicalForwardEcgLin (fun i ↦ etTransmembrane A T i t)‖ ≤
              ‖canonicalForwardEcgLin.toContinuousLinearMap‖ * (K_A : ℝ) * M * δ := by
  let V_vent : Finset CanonicalHeartNode := {.rvEndo, .rvEpi, .lvEndo, .lvEpi}
  let V_atr : Finset CanonicalHeartNode := {.raEndo, .raEpi, .laEndo, .laEpi}
  have hVent : V_vent.Nonempty := ⟨.rvEndo, by simp [V_vent]⟩
  have hAtr : V_atr.Nonempty := ⟨.raEndo, by simp [V_atr]⟩
  refine ⟨V_vent, V_atr, hVent, hAtr, canonicalHeartWeight, ?_⟩
  intro T P_E6 diag
  have hsa_mem : CanonicalHeartNode.sa ∈ canonicalHeartGraph.sources := by simp
  have hreach_sa : ∀ v : CanonicalHeartNode,
      ∃ s ∈ canonicalHeartGraph.sources, canonicalHeartGraph.graph.Reachable s v := by
    intro v
    refine ⟨.sa, hsa_mem, ?_⟩
    rw [← canonicalHeartGraph.condNet_supportGraph]
    exact canonicalHeartGraph_condNet_connected.preconnected .sa v
  have hT_le_12 : ∀ v : CanonicalHeartNode, T v ≤ 12 := by
    intro v
    obtain ⟨s, hs, p, _, hp_len, _, hp_wt⟩ :=
      exists_isPath_weight_eq_eikonalTime canonicalHeartWeight_isPosEdgeWeight (hreach_sa v)
    have hT_eq : T v = (p.length : ℝ) := by
      have hc := coe_eikonalTimeReal_of_reachable (w := canonicalHeartWeight) (hreach_sa v)
      rw [← hp_wt, WithTop.coe_inj, walk_canonicalHeartWeight_eq_length] at hc
      exact hc
    have hcard : Fintype.card CanonicalHeartNode = 13 := rfl
    have hlen_real : (p.length : ℝ) ≤ 12 := by exact_mod_cast (show p.length ≤ 12 by omega)
    linarith
  refine ⟨canonicalHeartGraph_condNet_connected, canonicalHeartWeight_isPosEdgeWeight,
    (bellmanResidual_eq_zero_iff _ _ _ _).mpr
      (bellmanOp_eikonalTime canonicalHeartWeight_isPosEdgeWeight), ?_, ?_⟩
  · have hqrs_nonneg : 0 ≤ qrsDurationProxy V_vent hVent T :=
      qrsDurationProxy_nonneg V_vent hVent T
    have hqrs_le : qrsDurationProxy V_vent hVent T ≤ 200 := by
      rw [qrsDurationProxy_def, ventActivationOffset_def, ventActivationOnset_def]
      have hup := (empiricalQuantile_bounds V_vent hVent (95 / 100) T).2
      have hlo := (empiricalQuantile_bounds V_vent hVent (5 / 100) T).1
      obtain ⟨j, _, hju⟩ := Finset.exists_mem_eq_sup' hVent T
      obtain ⟨k, _, hkl⟩ := Finset.exists_mem_eq_inf' hVent T
      have hTj := hT_le_12 j
      have hTk := eikonalTimeReal_nonneg (S := canonicalHeartGraph.sources)
        canonicalHeartWeight_isPosEdgeWeight k
      linarith
    have hpr_nonneg : 0 ≤ prDelayProxy V_vent hVent V_atr hAtr T := by
      rw [prDelayProxy_def, ventActivationOnset_def, atrialActivationOnset_def]
      have hlo := (empiricalQuantile_bounds V_vent hVent (5 / 100) T).1
      have hup := (empiricalQuantile_bounds V_atr hAtr (5 / 100) T).2
      obtain ⟨j, hj, hjl⟩ := Finset.exists_mem_eq_inf' hVent T
      obtain ⟨k, hk, hku⟩ := Finset.exists_mem_eq_sup' hAtr T
      have hTk_le3 : T k ≤ 3 := by
        have hsa_ra : canonicalHeartGraph.graph.Adj .sa .raEndo :=
          (canonicalHeartGraph_adj_iff .sa .raEndo).mpr (by decide)
        have hra_rae : canonicalHeartGraph.graph.Adj .raEndo .raEpi :=
          (canonicalHeartGraph_adj_iff .raEndo .raEpi).mpr (by decide)
        have hra_la : canonicalHeartGraph.graph.Adj .raEndo .laEndo :=
          (canonicalHeartGraph_adj_iff .raEndo .laEndo).mpr (by decide)
        have hla_lae : canonicalHeartGraph.graph.Adj .laEndo .laEpi :=
          (canonicalHeartGraph_adj_iff .laEndo .laEpi).mpr (by decide)
        have hbound : ∀ a ∈ V_atr,
            eikonalTime canonicalHeartGraph.graph canonicalHeartGraph.sources
              canonicalHeartWeight a ≤ (3 : ℝ) := fun a ha ↦ by
          simp only [V_atr, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact (eikonalTime_le_walk_weight canonicalHeartWeight_isPosEdgeWeight
              hsa_mem hsa_ra.toWalk).trans
              (WithTop.coe_le_coe.mpr (by simp [canonicalHeartWeight, hsa_ra]))
          · exact (eikonalTime_le_walk_weight canonicalHeartWeight_isPosEdgeWeight
              hsa_mem (hsa_ra.toWalk.append hra_rae.toWalk)).trans
              (WithTop.coe_le_coe.mpr (by
                simp [canonicalHeartWeight, hsa_ra, hra_rae]; norm_num))
          · exact (eikonalTime_le_walk_weight canonicalHeartWeight_isPosEdgeWeight
              hsa_mem (hsa_ra.toWalk.append hra_la.toWalk)).trans
              (WithTop.coe_le_coe.mpr (by
                simp [canonicalHeartWeight, hsa_ra, hra_la]; norm_num))
          · exact (eikonalTime_le_walk_weight canonicalHeartWeight_isPosEdgeWeight
              hsa_mem ((hsa_ra.toWalk.append hra_la.toWalk).append hla_lae.toWalk)).trans
              (WithTop.coe_le_coe.mpr (by
                simp [canonicalHeartWeight, hsa_ra, hra_la, hla_lae]; norm_num))
        have hb := hbound k hk
        rw [← coe_eikonalTimeReal_of_reachable (w := canonicalHeartWeight) (hreach_sa k),
          WithTop.coe_le_coe] at hb
        exact hb
      have hTj_ge5 : 5 ≤ T j := by
        obtain ⟨s, hs, p, _, _, _, hp_wt⟩ :=
          exists_isPath_weight_eq_eikonalTime canonicalHeartWeight_isPosEdgeWeight (hreach_sa j)
        have hs_eq : s = .sa := by simpa using hs
        subst hs_eq
        have hwalk_le := heartStage_walk_le p
        have hstage0 : heartStage .sa = 0 := rfl
        have hj_stage : 5 ≤ heartStage j := by
          simp only [V_vent, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl <;> decide
        have hlen5 : 5 ≤ p.length := by omega
        have hT_eq : T j = (p.length : ℝ) := by
          have hc := coe_eikonalTimeReal_of_reachable (w := canonicalHeartWeight) (hreach_sa j)
          rw [← hp_wt, WithTop.coe_inj, walk_canonicalHeartWeight_eq_length] at hc
          exact hc
        have hlen_real : (5 : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hlen5
        linarith
      linarith
    have hpr_le : prDelayProxy V_vent hVent V_atr hAtr T ≤ 200 := by
      rw [prDelayProxy_def, ventActivationOnset_def, atrialActivationOnset_def]
      have hup := (empiricalQuantile_bounds V_vent hVent (5 / 100) T).2
      have hlo := (empiricalQuantile_bounds V_atr hAtr (5 / 100) T).1
      obtain ⟨j, _, hju⟩ := Finset.exists_mem_eq_sup' hVent T
      obtain ⟨k, _, hkl⟩ := Finset.exists_mem_eq_inf' hAtr T
      have hTj := hT_le_12 j
      have hTk := eikonalTimeReal_nonneg (S := canonicalHeartGraph.sources)
        canonicalHeartWeight_isPosEdgeWeight k
      linarith
    have hqt_nonneg : 0 ≤ qtRecoveryProxy V_vent hVent T (fun i ↦ T i + 250) :=
      qtRecoveryProxy_nonneg V_vent hVent fun i _ ↦ by linarith
    have hqt_le : qtRecoveryProxy V_vent hVent T (fun i ↦ T i + 250) ≤ 500 := by
      rw [qtRecoveryProxy_def, empiricalQuantile_add_const]
      have hqrs : qrsDurationProxy V_vent hVent T ≤ 200 := hqrs_le
      rw [qrsDurationProxy_def, ventActivationOffset_def] at hqrs
      linarith
    have hscore :
        recoveryPlausibilityScore (![1, 1] : Fin 2 → ℝ) (![90, 95] : Fin 2 → ℝ) = 185 / 2 := by
      rw [recoveryPlausibilityScore_def]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [AcceptancePolicy.accepts_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [DiagnosticsRecord.hasHardFailure_eq_false_iff]
      simp [diag, DiagnosticsRecord.ofLatentFields_def]
    · simp only [diag, DiagnosticsRecord.ofLatentFields_def, P_E6, e6CurationPolicy_def, hscore]
      norm_num
    · intro _; norm_num [diag, DiagnosticsRecord.ofLatentFields_def]
    · simp only [diag, DiagnosticsRecord.ofLatentFields_def, P_E6, e6CurationPolicy_def,
        Set.mem_Icc]
      exact ⟨hqrs_nonneg, hqrs_le⟩
    · simp only [diag, DiagnosticsRecord.ofLatentFields_def, P_E6, e6CurationPolicy_def,
        Set.mem_Icc]
      exact ⟨hpr_nonneg, hpr_le⟩
    · simp only [diag, DiagnosticsRecord.ofLatentFields_def, P_E6, e6CurationPolicy_def,
        Set.mem_Icc]
      exact ⟨hqt_nonneg, hqt_le⟩
  · intro A K_A hLip x hx δ hres π hπ hacyc t M
    refine ⟨norm_sub_eikonalTimeReal_le_max_depth_mul canonicalHeartWeight_isPosEdgeWeight hx hres
        hπ hacyc,
      qrsDurationProxy_error_of_bellman_certificate canonicalHeartWeight_isPosEdgeWeight
        V_vent hVent hx hres hπ hacyc,
      prDelayProxy_error_of_bellman_certificate canonicalHeartWeight_isPosEdgeWeight
        V_vent hVent V_atr hAtr hx hres hπ hacyc, ?_⟩
    rw [canonicalForwardEcgLin_def]
    exact forwardEcg12_et_error_of_bellman_certificate canonicalHeartGraph
      canonicalHeartGraph_condNet_connected canonicalBoundaryEmbed canonicalTorsoNetwork
      isBoundaryGrounded_canonicalTorsoNetwork canonicalElectrodePlacement
      canonicalHeartWeight_isPosEdgeWeight hLip hx hres hπ hacyc t

end Papers.arxiv_2606_26580
