module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kushal Raj Bhandari, Adarsh Singh, Jianxi
   Gao, Soham Dan, Vivek Gupta, "Improving Robustness of Tabular Retrieval via Representational
   Stability", arXiv:2604.24040 (v2), https://arxiv.org/abs/2604.24040v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24040.CentroidTheory
public import Papers.arxiv_2604_24040.AdapterAndLoss

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Retrieval Evaluation Metrics and Joint Non-Vacuity Witnesses

This module formalizes the retrieval evaluation metric API and non-degenerate intended-domain
joint witnesses for *Improving Robustness of Tabular Retrieval via Representational Stability*
(`arXiv:2604.24040v2`) on `Papers.arxiv_2604_24040.CentroidTheory` and
`Papers.arxiv_2604_24040.AdapterAndLoss` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Retrieval evaluation metrics** (`Paper/MainPaper/motivation_and_problem_setup.tex`,
   `Paper/MainPaper/mathematical_framework.tex`, `Paper/Appendix/evaluation_metric.tex`):
   boundedness and indicator characterization of `recallAtOne` and `datasetRecallAtOne`;
   nonnegativity and constancy characterization of `recallRange`; self-vanishing, antisymmetry,
   cocycle additivity, and monotonicity for `meanPairwiseScoreDiff`, `meanPairwiseRankDiff`,
   `logRankDelta`, and `meanLogRankDelta`.
2. **Intended-domain joint non-vacuity witnesses**: `intended_domain_joint_witness` (`3 × 2` table
   with nontrivial row permutation, centered shifts, strict MSE reduction, nontrivial
   `ResidualBottleneckAdapter 3 2` inference, and VICReg terms) and
   `intended_domain_vicregTotalLoss_zero_witness` (`4`-table regular-tetrahedron multi-view batch
   attaining `vicregTotalLoss 100 25 1 100 (1 / 2) = 0`).

## Main declarations

- **Recall@1 & recall range** (`Papers.arxiv_2604_24040`): `recallAtOne_nonneg`,
  `recallAtOne_le_one`, `recallAtOne_eq_one_iff`, `recallAtOne_eq_zero_iff`,
  `datasetRecallAtOne_nonneg`, `datasetRecallAtOne_le_one`, `recallRange_nonneg`,
  `recallRange_eq_zero_iff`.
- **Pairwise score & rank differences**: `meanPairwiseScoreDiff_self`,
  `meanPairwiseScoreDiff_antisymm`, `meanPairwiseScoreDiff_add`,
  `meanPairwiseScoreDiff_nonneg_of_le`, `meanPairwiseRankDiff_self`,
  `meanPairwiseRankDiff_antisymm`, `meanPairwiseRankDiff_add`,
  `meanPairwiseRankDiff_nonneg_of_le`.
- **Log-rank delta**: `logRankDelta_self`, `logRankDelta_antisymm`, `logRankDelta_add`,
  `logRankDelta_pos_iff`, `logRankDelta_eq_zero_iff`, `meanLogRankDelta_self`,
  `meanLogRankDelta_antisymm`, `meanLogRankDelta_add`, `meanLogRankDelta_pos_of_lt`.
- **Joint witnesses**: `intended_domain_joint_witness`,
  `intended_domain_vicregTotalLoss_zero_witness`.

## Source correspondence

- Section 2 (`Paper/MainPaper/motivation_and_problem_setup.tex`, Table 1): `recallRange_nonneg`,
  `recallRange_eq_zero_iff`.
- Section 3 (`Paper/MainPaper/mathematical_framework.tex`): `meanPairwiseRankDiff_*`.
- Appendix B (`Paper/Appendix/evaluation_metric.tex`): `recallAtOne_*`, `datasetRecallAtOne_*`,
  `meanPairwiseScoreDiff_*`, `logRankDelta_*`, `meanLogRankDelta_*`.
- Sections 2–4 and Appendices A, D, E, G (`Paper/Appendix/dataset_and_embedding_models.tex`,
  `Paper/Appendix/centroid_theoritical.tex`, `Paper/Appendix/vicreg_loss.tex`,
  `Paper/Appendix/algorithm_and_implementation.tex`): `intended_domain_joint_witness`,
  `intended_domain_vicregTotalLoss_zero_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_24040

/-! ### Retrieval Evaluation Metrics -/

section EvaluationMetrics

/-- Per-query `Recall@1` is nonnegative. -/
theorem recallAtOne_nonneg (rank : ℕ) : 0 ≤ recallAtOne rank := by
  rw [recallAtOne_def]; split_ifs <;> norm_num

/-- Per-query `Recall@1` is at most `1`. -/
theorem recallAtOne_le_one (rank : ℕ) : recallAtOne rank ≤ 1 := by
  rw [recallAtOne_def]; split_ifs <;> norm_num

/-- Per-query `Recall@1` equals `1` iff the gold table has rank `1`. -/
theorem recallAtOne_eq_one_iff (rank : ℕ) : recallAtOne rank = 1 ↔ rank = 1 := by
  rw [recallAtOne_def]; split_ifs with h <;> simp [h]

/-- Per-query `Recall@1` vanishes iff the gold table does not have rank `1`. -/
theorem recallAtOne_eq_zero_iff (rank : ℕ) : recallAtOne rank = 0 ↔ rank ≠ 1 := by
  rw [recallAtOne_def]; split_ifs with h <;> simp [h]

/-- Dataset-level mean `Recall@1` is nonnegative. -/
theorem datasetRecallAtOne_nonneg {QId : Type*} (Q : Finset QId) (rank : QId → ℕ) :
    0 ≤ datasetRecallAtOne Q rank := by
  rw [datasetRecallAtOne_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun q _ ↦ recallAtOne_nonneg (rank q))

/-- Dataset-level mean `Recall@1` is at most `1`. -/
theorem datasetRecallAtOne_le_one {QId : Type*} (Q : Finset QId) (rank : QId → ℕ) :
    datasetRecallAtOne Q rank ≤ 1 := by
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp [datasetRecallAtOne_def]
  · have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
    rw [datasetRecallAtOne_def]
    calc (Q.card : ℝ)⁻¹ * ∑ q ∈ Q, recallAtOne (rank q)
        ≤ (Q.card : ℝ)⁻¹ * ∑ _q ∈ Q, (1 : ℝ) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun q _ ↦ recallAtOne_le_one (rank q))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hQpos.ne']

/-- Nonnegativity of `recallRange` across a nonempty serialization family `S`. -/
theorem recallRange_nonneg {Ser : Type*} (S : Finset Ser) (hS : S.Nonempty) (r : Ser → ℝ) :
    0 ≤ recallRange S hS r := by
  rw [recallRange_def, sub_nonneg]
  have ⟨s₀, hs₀⟩ := hS
  exact (S.inf'_le r hs₀).trans (S.le_sup' r hs₀)

/-- `recallRange` vanishes iff the metric takes the same value on every serialization in `S`. -/
theorem recallRange_eq_zero_iff {Ser : Type*} (S : Finset Ser) (hS : S.Nonempty) (r : Ser → ℝ) :
    recallRange S hS r = 0 ↔ ∀ s₁ ∈ S, ∀ s₂ ∈ S, r s₁ = r s₂ := by
  rw [recallRange_def, sub_eq_zero]
  refine ⟨fun h s₁ hs₁ s₂ hs₂ ↦ ?_, fun h ↦ ?_⟩
  · have hs1 : r s₁ = S.inf' hS r :=
      le_antisymm ((S.le_sup' r hs₁).trans_eq h) (S.inf'_le r hs₁)
    have hs2 : r s₂ = S.inf' hS r :=
      le_antisymm ((S.le_sup' r hs₂).trans_eq h) (S.inf'_le r hs₂)
    exact hs1.trans hs2.symm
  · have ⟨s₀, hs₀⟩ := hS
    have hsup : S.sup' hS r = r s₀ :=
      le_antisymm (Finset.sup'_le hS r fun s hs ↦ (h s hs s₀ hs₀).le) (S.le_sup' r hs₀)
    have hinf : S.inf' hS r = r s₀ :=
      le_antisymm (S.inf'_le r hs₀) (Finset.le_inf' hS r fun s hs ↦ (h s₀ hs₀ s hs).le)
    exact hsup.trans hinf.symm

/-- Self-comparison vanishes for `meanPairwiseScoreDiff`. -/
@[simp, grind =]
theorem meanPairwiseScoreDiff_self {QId Ser : Type*} (Q : Finset QId)
    (score : QId → Ser → ℝ) (s : Ser) : meanPairwiseScoreDiff Q score s s = 0 := by
  simp [meanPairwiseScoreDiff_def]

/-- Antisymmetry of `meanPairwiseScoreDiff`. -/
theorem meanPairwiseScoreDiff_antisymm {QId Ser : Type*} (Q : Finset QId)
    (score : QId → Ser → ℝ) (s₁ s₂ : Ser) :
    meanPairwiseScoreDiff Q score s₁ s₂ = -meanPairwiseScoreDiff Q score s₂ s₁ := by
  rw [meanPairwiseScoreDiff_def, meanPairwiseScoreDiff_def, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ by ring)

/-- Cocycle additivity of `meanPairwiseScoreDiff`. -/
theorem meanPairwiseScoreDiff_add {QId Ser : Type*} (Q : Finset QId)
    (score : QId → Ser → ℝ) (s₁ s₂ s₃ : Ser) :
    meanPairwiseScoreDiff Q score s₁ s₂ + meanPairwiseScoreDiff Q score s₂ s₃ =
      meanPairwiseScoreDiff Q score s₁ s₃ := by
  simp only [meanPairwiseScoreDiff_def, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ by ring)

/-- Pointwise score dominance implies nonnegative `meanPairwiseScoreDiff`. -/
theorem meanPairwiseScoreDiff_nonneg_of_le {QId Ser : Type*} (Q : Finset QId)
    (score : QId → Ser → ℝ) {s₁ s₂ : Ser} (h : ∀ q ∈ Q, score q s₂ ≤ score q s₁) :
    0 ≤ meanPairwiseScoreDiff Q score s₁ s₂ := by
  rw [meanPairwiseScoreDiff_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun q hq ↦ sub_nonneg.mpr (h q hq))

/-- Self-comparison vanishes for `meanPairwiseRankDiff`. -/
@[simp, grind =]
theorem meanPairwiseRankDiff_self {QId Ser : Type*} (Q : Finset QId)
    (rank : QId → Ser → ℕ) (s : Ser) : meanPairwiseRankDiff Q rank s s = 0 := by
  simp [meanPairwiseRankDiff_def]

/-- Antisymmetry of `meanPairwiseRankDiff`. -/
theorem meanPairwiseRankDiff_antisymm {QId Ser : Type*} (Q : Finset QId)
    (rank : QId → Ser → ℕ) (s₁ s₂ : Ser) :
    meanPairwiseRankDiff Q rank s₁ s₂ = -meanPairwiseRankDiff Q rank s₂ s₁ := by
  rw [meanPairwiseRankDiff_def, meanPairwiseRankDiff_def, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ by ring)

/-- Cocycle additivity of `meanPairwiseRankDiff`. -/
theorem meanPairwiseRankDiff_add {QId Ser : Type*} (Q : Finset QId)
    (rank : QId → Ser → ℕ) (s₁ s₂ s₃ : Ser) :
    meanPairwiseRankDiff Q rank s₁ s₂ + meanPairwiseRankDiff Q rank s₂ s₃ =
      meanPairwiseRankDiff Q rank s₁ s₃ := by
  simp only [meanPairwiseRankDiff_def, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ by ring)

/-- Pointwise rank dominance (`rank q s₂ ≤ rank q s₁`) implies nonnegative
`meanPairwiseRankDiff`. -/
theorem meanPairwiseRankDiff_nonneg_of_le {QId Ser : Type*} (Q : Finset QId)
    (rank : QId → Ser → ℕ) {s₁ s₂ : Ser} (h : ∀ q ∈ Q, rank q s₂ ≤ rank q s₁) :
    0 ≤ meanPairwiseRankDiff Q rank s₁ s₂ := by
  rw [meanPairwiseRankDiff_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun q hq ↦ sub_nonneg.mpr (Nat.cast_le.mpr (h q hq)))

/-- Self-comparison vanishes for `logRankDelta`. -/
@[simp, grind =]
theorem logRankDelta_self (r : ℕ) : logRankDelta r r = 0 := by
  rw [logRankDelta_def, sub_self]

/-- Antisymmetry of `logRankDelta`. -/
theorem logRankDelta_antisymm (r₁ r₂ : ℕ) : logRankDelta r₁ r₂ = -logRankDelta r₂ r₁ := by
  rw [logRankDelta_def, logRankDelta_def, neg_sub]

/-- Cocycle additivity of `logRankDelta`. -/
theorem logRankDelta_add (r₁ r₂ r₃ : ℕ) :
    logRankDelta r₁ r₂ + logRankDelta r₂ r₃ = logRankDelta r₁ r₃ := by
  simp only [logRankDelta_def]; ring

/-- Strictly positive `logRankDelta rBase rAdapted` characterizes strict rank improvement
`rAdapted < rBase`. -/
theorem logRankDelta_pos_iff (rBase rAdapted : ℕ) :
    0 < logRankDelta rBase rAdapted ↔ rAdapted < rBase := by
  rw [logRankDelta_def, sub_pos, Real.log_lt_log_iff (by positivity) (by positivity)]
  norm_cast; omega

/-- Zero `logRankDelta rBase rAdapted` characterizes identical ranks `rAdapted = rBase`. -/
theorem logRankDelta_eq_zero_iff (rBase rAdapted : ℕ) :
    logRankDelta rBase rAdapted = 0 ↔ rAdapted = rBase := by
  rw [logRankDelta_def, sub_eq_zero,
    Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))]
  norm_cast; omega

/-- Self-comparison vanishes for `meanLogRankDelta`. -/
@[simp, grind =]
theorem meanLogRankDelta_self {QId : Type*} (Q : Finset QId) (r : QId → ℕ) :
    meanLogRankDelta Q r r = 0 := by
  simp [meanLogRankDelta_def]

/-- Antisymmetry of `meanLogRankDelta`. -/
theorem meanLogRankDelta_antisymm {QId : Type*} (Q : Finset QId) (r₁ r₂ : QId → ℕ) :
    meanLogRankDelta Q r₁ r₂ = -meanLogRankDelta Q r₂ r₁ := by
  rw [meanLogRankDelta_def, meanLogRankDelta_def, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ logRankDelta_antisymm (r₁ q) (r₂ q))

/-- Cocycle additivity of `meanLogRankDelta`. -/
theorem meanLogRankDelta_add {QId : Type*} (Q : Finset QId) (r₁ r₂ r₃ : QId → ℕ) :
    meanLogRankDelta Q r₁ r₂ + meanLogRankDelta Q r₂ r₃ = meanLogRankDelta Q r₁ r₃ := by
  simp only [meanLogRankDelta_def, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ logRankDelta_add (r₁ q) (r₂ q) (r₃ q))

/-- Strict pointwise rank improvement on a nonempty query set yields strictly positive
`meanLogRankDelta`. -/
theorem meanLogRankDelta_pos_of_lt {QId : Type*} {Q : Finset QId} (hQ : Q.Nonempty)
    {rBase rAdapted : QId → ℕ} (h : ∀ q ∈ Q, rAdapted q < rBase q) :
    0 < meanLogRankDelta Q rBase rAdapted := by
  have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  rw [meanLogRankDelta_def]
  exact mul_pos (inv_pos.mpr hQpos)
    (Finset.sum_pos (fun q hq ↦ (logRankDelta_pos_iff _ _).mpr (h q hq)) hQ)

end EvaluationMetrics

/-! ### Intended-Domain Non-Degenerate Joint Witnesses -/

section JointWitness

private def witnessTable : Table where
  numRows := 3
  numCols := 2
  headers c := if c = 0 then "City" else "Country"
  cells r c := match r.1, c.1 with
    | 0, 0 => "Troy" | 0, 1 => "USA" | 1, 0 => "Tempe" | 1, 1 => "USA" | _, _ => "Zurich"

private lemma witnessTable_permuteRows_swap_ne :
    ∀ h : 1 < witnessTable.numRows,
      witnessTable.permuteRows (Equiv.swap ⟨0, Nat.zero_lt_one.trans h⟩ ⟨1, h⟩) ≠
        witnessTable := by
  intro h heq
  let σ : Equiv.Perm (Fin witnessTable.numRows) := Equiv.swap ⟨0, Nat.zero_lt_one.trans h⟩ ⟨1, h⟩
  have hc := congrArg (fun U : Table ↦
    if hk : 0 < U.numRows ∧ 0 < U.numCols then U.cells ⟨0, hk.1⟩ ⟨0, hk.2⟩ else "") heq
  have hk : 0 < witnessTable.numRows ∧ 0 < witnessTable.numCols := ⟨by decide, by decide⟩
  have hkp : 0 < (witnessTable.permuteRows σ).numRows ∧
      0 < (witnessTable.permuteRows σ).numCols := hk
  rw [dite_eq_left hkp, dite_eq_left hk] at hc
  have hcell : (witnessTable.permuteRows σ).cells ⟨0, hkp.1⟩ ⟨0, hkp.2⟩ =
      witnessTable.cells (σ ⟨0, hk.1⟩) ⟨0, hk.2⟩ :=
    Table.permuteRows_cells witnessTable σ ⟨0, hk.1⟩ ⟨0, hk.2⟩
  rw [show σ ⟨0, hk.1⟩ = ⟨1, h⟩ from Equiv.swap_apply_left _ _] at hcell
  have htempe : witnessTable.cells ⟨1, h⟩ ⟨0, hk.2⟩ = "Tempe" := rfl
  have htroy : witnessTable.cells ⟨0, hk.1⟩ ⟨0, hk.2⟩ = "Troy" := rfl
  exact absurd ((hcell.trans htempe).symm.trans (hc.trans htroy)) (by decide)

private def witnessSer (s : Fin 3) (T : Table) : String :=
  if h : 1 < T.numRows ∧ 0 < T.numCols then
    match s.1 with
    | 0 => T.headers ⟨0, h.2⟩ ++ ":" ++ T.cells ⟨0, Nat.zero_lt_one.trans h.1⟩ ⟨0, h.2⟩
    | 1 => T.headers ⟨0, h.2⟩ ++ "\t" ++ T.cells ⟨1, h.1⟩ ⟨0, h.2⟩
    | _ => (T.permuteRows (Equiv.swap ⟨0, Nat.zero_lt_one.trans h.1⟩ ⟨1, h.1⟩)).cells
        ⟨0, Nat.zero_lt_one.trans h.1⟩ ⟨0, h.2⟩
  else ""

private lemma witnessSer_val (s : Fin 3) :
    witnessSer s witnessTable =
      match s.1 with | 0 => "City:Troy" | 1 => "City\tTempe" | _ => "Tempe" := by
  have h : 1 < witnessTable.numRows ∧ 0 < witnessTable.numCols := ⟨by decide, by decide⟩
  fin_cases s <;> simp only [witnessSer, dite_eq_left h] <;> rfl

private noncomputable def witnessShift (s : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  match s.1 with
  | 0 => WithLp.toLp 2 ![1, 1, 0]
  | 1 => WithLp.toLp 2 ![-1, -1, 1]
  | _ => WithLp.toLp 2 ![0, 0, -1]

private noncomputable def witnessEncoder (str : String) : EuclideanSpace ℝ (Fin 3) :=
  if str = witnessSer 0 witnessTable then WithLp.toLp 2 ![1, 0, 0] + witnessShift 0
  else if str = witnessSer 1 witnessTable then WithLp.toLp 2 ![1, 0, 0] + witnessShift 1
  else WithLp.toLp 2 ![1, 0, 0] + witnessShift 2

private noncomputable def witnessAdapter : ResidualBottleneckAdapter 3 2 where
  ln := ⟨fun _ ↦ 1, fun _ ↦ 0⟩
  lnEps := 1
  downProj := ⟨Matrix.of (fun j i ↦ if j.1 = i.1 then 1 else 0), fun _ ↦ 0⟩
  upProj := ⟨Matrix.of (fun i j ↦ if i.1 = j.1 then 1 else 0), fun _ ↦ 0⟩
  alpha := 1 / 10

private lemma witnessAdapter_correction_zero (x : Fin 3 → ℝ) :
    witnessAdapter.correction 1 x 0 = gelu (NeuralNetwork.layerNorm 1 1 0 x 0) := by
  rw [ResidualBottleneckAdapter.correction_def, NeuralNetwork.AffineLayer.eval_apply,
    Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
  have hw0 : witnessAdapter.upProj.weight.row 0 0 = 1 := rfl
  have hw1 : witnessAdapter.upProj.weight.row 0 1 = 0 := rfl
  have hub : witnessAdapter.upProj.bias 0 = 0 := rfl
  rw [hw0, hw1, hub, one_mul, zero_mul, add_zero, add_zero]
  simp only [Pi.one_apply, one_mul, NeuralNetwork.multidimAct_apply]
  congr 1
  rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
  have hd0 : witnessAdapter.downProj.weight.row 0 0 = 1 := rfl
  have hd1 : witnessAdapter.downProj.weight.row 0 1 = 0 := rfl
  have hd2 : witnessAdapter.downProj.weight.row 0 2 = 0 := rfl
  have hdb : witnessAdapter.downProj.bias 0 = 0 := rfl
  rw [hd0, hd1, hd2, hdb, one_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]; rfl

private lemma witnessShift_var (j : Fin 3) :
    ProbabilityTheory.sampleVariance (fun i : Fin 3 ↦ witnessShift i j) = 2 / 3 := by
  have hmean : ProbabilityTheory.sampleMean (fun i : Fin 3 ↦ witnessShift i j) = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    fin_cases j <;> simp [witnessShift]
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def, hmean,
    Fin.sum_univ_three, Fintype.card_fin]
  fin_cases j <;> simp [witnessShift] <;> norm_num

/-- Joint intended-domain non-vacuity witness on a `3 × 2` `Table` with nontrivial row swap,
three distinct serializations, `ℝ³` embeddings, and a `ResidualBottleneckAdapter 3 2`: jointly
establishes table geometry, centered shift cancellation `avgShift = 0`, exact semantic recovery
`c(T) = μ`, strict MSE reduction, nontrivial normalized adapter inference (`‖infer‖ = 1`), and
non-collapsed VICReg invariance/variance terms. -/
theorem intended_domain_joint_witness :
    ∃ (T : Table) (S : Finset (Fin 3)) (f : String → EuclideanSpace ℝ (Fin 3))
      (ser : Fin 3 → Table → String) (μ : EuclideanSpace ℝ (Fin 3))
      (A : ResidualBottleneckAdapter 3 2),
      T.numRows = 3 ∧ T.numCols = 2 ∧ T.transpose.numRows = 2 ∧
      (∃ h : 1 < T.numRows,
        T.permuteRows (Equiv.swap ⟨0, Nat.zero_lt_one.trans h⟩ ⟨1, h⟩) ≠ T) ∧
      S.Nonempty ∧ tableCentroid f ser S T = μ ∧
      ‖tableCentroid f ser S T - μ‖ ^ 2 <
        (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖viewEmbedding f ser s T - μ‖ ^ 2 ∧
      A.alpha ≠ 0 ∧ 0 < A.lnEps ∧ ‖A.infer (tableCentroid f ser S T)‖ = 1 ∧
      vicregInvLoss (Finset.univ : Finset (Fin 1)) (fun _ ↦ S)
          (fun _ ↦ A.infer μ) (fun _ ↦ A.infer μ) = 0 ∧
      vicregVarLoss (1 / 2) (fun s ↦ viewEmbedding f ser s T) = 0 := by
  let S : Finset (Fin 3) := Finset.univ
  let μ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hS : S.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hser : ∀ s₁ s₂ : Fin 3, s₁ ≠ s₂ →
      witnessSer s₁ witnessTable ≠ witnessSer s₂ witnessTable := fun s₁ s₂ hne ↦ by
    fin_cases s₁ <;> fin_cases s₂ <;>
      first | exact absurd rfl hne | (rw [witnessSer_val, witnessSer_val]; decide)
  have hz : ∀ s ∈ S, viewEmbedding witnessEncoder witnessSer s witnessTable =
      μ + witnessShift s := by
    intro s _; fin_cases s
    · simp [viewEmbedding_def, witnessEncoder, μ]
    · simp [viewEmbedding_def, witnessEncoder, hser 1 0 (by decide), μ]
    · simp [viewEmbedding_def, witnessEncoder, hser 2 0 (by decide), hser 2 1 (by decide), μ]
  have hsum_shift : ∑ s ∈ S, witnessShift s = 0 := by
    ext i; fin_cases i <;> simp [S, Fin.sum_univ_three, witnessShift]
  have havg0 : avgShift S witnessShift = 0 := by
    rw [avgShift_eq_inv_card_smul_sum hS, hsum_shift, smul_zero]
  have hcent : tableCentroid witnessEncoder witnessSer S witnessTable = μ := by
    rw [tableCentroid_eq_semantic_add_avgShift witnessEncoder witnessSer hS witnessTable hz,
      havg0, add_zero]
  have hne_shift : witnessShift 0 ≠ witnessShift 1 := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [witnessShift] at h0
  have hstrict := sq_norm_centroid_sub_semantic_lt_avg_of_ne hS hz
    (Finset.mem_univ 0) (Finset.mem_univ 1) hne_shift
  rw [← tableCentroid_def] at hstrict
  have hfwd_ne : witnessAdapter.forward 1 μ ≠ 0 := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have hmean : NeuralNetwork.coordMean (WithLp.ofLp μ) = 1 / 3 := by
      rw [NeuralNetwork.coordMean_def, Fin.sum_univ_three]; norm_num [μ]
    have hpos_ln : 0 < NeuralNetwork.layerNorm 1 1 0 (WithLp.ofLp μ) 0 := by
      rw [NeuralNetwork.layerNorm_apply, Pi.one_apply, one_mul, Pi.zero_apply, add_zero, hmean]
      have hμ0 : (WithLp.ofLp μ) 0 = 1 := rfl
      rw [hμ0]; exact div_pos (by norm_num)
        (Real.sqrt_pos.mpr (NeuralNetwork.coordVar_add_pos (WithLp.ofLp μ) one_pos))
    have hge_gelu : 0 ≤ gelu (NeuralNetwork.layerNorm 1 1 0 (WithLp.ofLp μ) 0) :=
      gelu_nonneg_of_nonneg hpos_ln.le
    rw [ResidualBottleneckAdapter.forward_def] at h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      witnessAdapter_correction_zero] at h0
    have hμ0 : μ 0 = 1 := rfl; have hα : witnessAdapter.alpha = 1 / 10 := rfl
    rw [hμ0, hα] at h0; linarith
  have hvar0 :
      vicregVarLoss (1 / 2)
          (fun s ↦ viewEmbedding witnessEncoder witnessSer s witnessTable) = 0 := by
    rw [vicregVarLoss_eq_zero_iff (by norm_num)]; intro j
    have hfun : (fun s : Fin 3 ↦ viewEmbedding witnessEncoder witnessSer s witnessTable j) =
        fun s : Fin 3 ↦ witnessShift s j + μ j := by
      ext s; rw [hz s (Finset.mem_univ s)]; simp only [PiLp.add_apply]; ring
    have hle : (1 / 4 : ℝ) ≤ ProbabilityTheory.sampleVariance
        (fun s : Fin 3 ↦ viewEmbedding witnessEncoder witnessSer s witnessTable j) := by
      rw [hfun, ProbabilityTheory.sampleVariance_add_const, witnessShift_var j]; norm_num
    have hsqrt : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [ProbabilityTheory.sampleStdDev_def, hsqrt]; exact Real.sqrt_le_sqrt hle
  refine ⟨witnessTable, S, witnessEncoder, witnessSer, μ, witnessAdapter, rfl, rfl, rfl,
    ⟨by decide, witnessTable_permuteRows_swap_ne (by decide)⟩, hS, hcent, hstrict,
    by norm_num [witnessAdapter], by norm_num [witnessAdapter],
    by rw [hcent]; exact witnessAdapter.norm_infer_eq_one hfwd_ne, ?_, hvar0⟩
  rw [vicregInvLoss_eq_zero_iff ⟨0, Finset.mem_univ 0⟩ (fun _ _ ↦ hS)]
  intro _ _ _ _; rfl

private noncomputable def tetScale : ℝ := (Real.sqrt 3)⁻¹

private lemma tetScale_sq : tetScale ^ 2 = 1 / 3 := by
  rw [tetScale, inv_pow, Real.sq_sqrt (by norm_num), one_div]

private noncomputable def tetSign : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => -1
  | 2, 0 => -1 | 2, 1 => 1 | 2, 2 => -1
  | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => 1

private noncomputable def tetVertex (t : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j ↦ tetScale * tetSign t j)

private lemma tetVertex_norm (t : Fin 4) : ‖tetVertex t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin 3, ‖tetVertex t j‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, tetVertex, PiLp.toLp_apply]
    fin_cases t <;> simp only [tetSign] <;> nlinarith [tetScale_sq]
  rw [hsum, Real.sqrt_one]

private lemma tetVertex_zero_ne_one : tetVertex 0 ≠ tetVertex 1 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  have hpos : (0 : ℝ) < tetScale := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  simp only [tetVertex, PiLp.toLp_apply, tetSign, mul_one, mul_neg] at h1; linarith

private lemma tet_coord_mean (j : Fin 3) :
    ProbabilityTheory.sampleMean (fun i : Fin 4 × Fin 2 ↦ tetVertex i.1 j) = 0 := by
  rw [ProbabilityTheory.sampleMean_apply, Fintype.sum_prod_type, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, tetVertex, PiLp.toLp_apply]
  fin_cases j <;> simp only [tetSign] <;> ring

private lemma tet_coord_var (j : Fin 3) :
    ProbabilityTheory.sampleVariance (fun i : Fin 4 × Fin 2 ↦ tetVertex i.1 j) = 1 / 3 := by
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
    tet_coord_mean j, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  simp only [sub_zero, Fin.sum_univ_two, Fin.sum_univ_four, tetVertex, PiLp.toLp_apply]
  fin_cases j <;> simp only [tetSign] <;> · ring_nf; rw [tetScale_sq]

private lemma tet_coord_cov (p q : Fin 3) (hpq : p ≠ q) :
    ProbabilityTheory.sampleCovariance (fun i : Fin 4 × Fin 2 ↦ tetVertex i.1 p)
      (fun i : Fin 4 × Fin 2 ↦ tetVertex i.1 q) = 0 := by
  rw [ProbabilityTheory.sampleCovariance_def, tet_coord_mean p, tet_coord_mean q,
    Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp only [sub_zero, Fin.sum_univ_two, Fin.sum_univ_four, tetVertex, PiLp.toLp_apply]
  fin_cases p <;> fin_cases q <;>
    first | exact absurd rfl hpq | (simp only [tetSign]; ring)

/-- Joint non-collapse witness for `vicregTotalLoss` on a `4`-table multi-view batch in
`EuclideanSpace ℝ (Fin 3)` with `2` views per table (`ι = Fin 4 × Fin 2`), unit-norm embeddings at
regular-tetrahedron vertices scaled by `(√3)⁻¹`, margin `γ = 1 / 2`, and positive weights
`100, 25, 1, 100`. -/
theorem intended_domain_vicregTotalLoss_zero_witness :
    ∃ (views : Fin 4 → Finset (Fin 4 × Fin 2))
      (z e : Fin 4 × Fin 2 → EuclideanSpace ℝ (Fin 3))
      (c : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      (∀ t, 1 < (views t).card) ∧ (∀ i, ‖z i‖ = 1) ∧ (∃ i₁ i₂, z i₁ ≠ z i₂) ∧
      vicregTotalLoss 100 25 1 100 (1 / 2) Finset.univ views z e c = 0 := by
  let views : Fin 4 → Finset (Fin 4 × Fin 2) := fun t ↦ {(t, 0), (t, 1)}
  let z : Fin 4 × Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦ tetVertex i.1
  let c : Fin 4 → EuclideanSpace ℝ (Fin 3) := tetVertex
  have hv_card : ∀ t : Fin 4, 1 < (views t).card := fun t ↦ by fin_cases t <;> decide
  have hv_ne : ∀ t ∈ (Finset.univ : Finset (Fin 4)), (views t).Nonempty := fun t _ ↦
    ⟨(t, 0), by simp [views]⟩
  have hz_norm : ∀ i, ‖z i‖ = 1 := fun i ↦ tetVertex_norm i.1
  have hz_ne : ∃ i₁ i₂, z i₁ ≠ z i₂ := ⟨(0, 0), (1, 0), tetVertex_zero_ne_one⟩
  refine ⟨views, z, z, c, hv_card, hz_norm, hz_ne, ?_⟩
  rw [vicregTotalLoss_eq_zero_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (1 / 2) ⟨0, Finset.mem_univ 0⟩ hv_ne hz_norm hz_norm c]
  refine ⟨?_, ?_, tet_coord_cov, rfl⟩
  · intro t _ i hi; simp only [views, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro j
    rw [ProbabilityTheory.sampleStdDev_def, tet_coord_var j,
      show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)

end JointWitness

end Papers.arxiv_2604_24040
