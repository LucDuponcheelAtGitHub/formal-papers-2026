module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21139.BudgetedCertification

import Mathlib.Data.Finset.Powerset

/-!
# Certification-Frequency Cost Tradeoff (Lemma 5, Theorem 3, and Corollary 2)

Formalization of Section 5.3 of Swati Gupta and Tianjiao Li, *When is a better LLM worth paying
for? Stochastic Optimization with Switching Mixed-Fidelity Oracles*, `arXiv:2610.21139v1`
(`main_arXiv.tex`), proved under standard Lean axioms.

## Main declarations

- **Benchmarks (`Eq. (5.26)`–
  `Eq. (5.30)`)**: `pgAdmissibleOracles`, `pgBenchStageCost`,
  `pgBenchTotalCost`, `globalAdmissibleOracles`, `globalStageCost`, `globalBenchTotalCost`,
  `firstPGInadmStage`, `badOracleSingleIdentCost`, `badOracleIdentCostWith`, `badOracleIdentCost`,
  `badOracleIdentCostGlobal`.
- **Block accounting**: `blockContractionCost`, `blockPGCost`, `blockTrainingCost`,
  `blockTotalCost`, `budgetedTotalCost`, `budgetedWorstCaseCost`, `numFailedBlocks`,
  `numSuccessBlocks`, `numEconSwitchSuccessBlocks`, `numBudgetSuccessBlocks`,
  `numFinalSuccessBlocks`.
- **Lemma 5**: `twoPiece_crossing_unique`,
  `economic_switches_le_choose_two`, `sge_economic_switches_le_choose_two`.
- **Theorem 3 (`Eq. (5.33)`)**:
  `budgeted_cost_le_against_benchmark`, `poolRetention_of_budget_zero`,
  `poolRetention_of_all_pgAdmissible`, `budgeted_cost_le` (Version A),
  `budgeted_cost_le_global` (Version B).
- **Corollary 2 (`Eq. (5.38)`–
  `Eq. (5.39)`)**: `budgetedBIndependentCost`, `budgetedOptimalBudget`,
  `budgeted_u_shape_amgm`, `budgeted_u_shape_amgm_eq`, `budgeted_u_shape_tradeoff`,
  `budgeted_u_shape_optimal`, `budgeted_u_shape_tradeoff_global`,
  `budgeted_u_shape_optimal_global`.

See `README.md` (`## Formalization Notes`) for the pool-retention gap at
`B > 0` in Theorem 3 and Corollary 2; both the pool-retention repair (Version A) and the
unconditional global-benchmark bound on `noFalseEliminationEvent` (Version B) are proved below.
-/

public section

namespace Papers.arxiv_2610_21139

universe u

/-! ### 1. PG-admissible and global switching benchmarks -/

section BenchmarkDefs

variable {ι : Type*} (pool₀ : Finset ι) (bias : ι → ℝ) (admPG : ℝ → ℝ → Prop)
  (stageCost pgCost : ι → ℕ → ℝ) (R₀ : ℝ)

/-- Stage-`k` PG-admissible oracle set `\mathcal{A}_k^{\mathrm{PG}}`. -/
noncomputable def pgAdmissibleOracles (k : ℕ) : Finset ι :=
  @Finset.filter ι (fun lam ↦ admPG (stageRadius R₀ k) (bias lam)) (Classical.decPred _) pool₀

/-- Stage-`k` PG-admissible benchmark `C_k^* = \min_{\lambda \in \mathcal{A}_k^{\mathrm{PG}}}
C_\lambda(k)`, defaulting to `0` if empty. -/
noncomputable def pgBenchStageCost (k : ℕ) : ℝ :=
  if hne : (pgAdmissibleOracles pool₀ bias admPG R₀ k).Nonempty then
    (pgAdmissibleOracles pool₀ bias admPG R₀ k).inf' hne fun lam ↦ stageCost lam k
  else 0

/-- Single-trial PG-admissible switching benchmark `C_{\mathrm{sw}}^{\mathrm{PG}}`. -/
noncomputable def pgBenchTotalCost (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, pgBenchStageCost pool₀ bias admPG stageCost R₀ k

/-- Definitional unfolding of `pgBenchTotalCost`. -/
theorem pgBenchTotalCost_def (K : ℕ) : pgBenchTotalCost pool₀ bias admPG stageCost R₀ K =
    ∑ k ∈ Finset.range K, pgBenchStageCost pool₀ bias admPG stageCost R₀ k := by rfl

/-- Universally PG-admissible oracle set `\mathcal{A}_{\mathrm{all}}` across all `k < K`. -/
noncomputable def globalAdmissibleOracles (K : ℕ) : Finset ι :=
  @Finset.filter ι (fun lam ↦ ∀ k < K, admPG (stageRadius R₀ k) (bias lam))
    (Classical.decPred _) pool₀

/-- Stage-`k` global benchmark `C_k^{\mathrm{global}}`, defaulting to `0` if empty. -/
noncomputable def globalStageCost (K k : ℕ) : ℝ :=
  if hne : (globalAdmissibleOracles pool₀ bias admPG R₀ K).Nonempty then
    (globalAdmissibleOracles pool₀ bias admPG R₀ K).inf' hne fun lam ↦ stageCost lam k
  else 0

/-- Cumulative global switching benchmark `C_{\mathrm{sw}}^{\mathrm{global}}`. -/
noncomputable def globalBenchTotalCost (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, globalStageCost pool₀ bias admPG stageCost R₀ K k

/-- Definitional unfolding of `globalBenchTotalCost`. -/
theorem globalBenchTotalCost_def (K : ℕ) : globalBenchTotalCost pool₀ bias admPG stageCost R₀ K =
    ∑ k ∈ Finset.range K, globalStageCost pool₀ bias admPG stageCost R₀ K k := by rfl

/-- First PG-inadmissible stage `\kappa_\lambda` (or `K` if admissible throughout `k < K`). -/
noncomputable def firstPGInadmStage (K : ℕ) (lam : ι) : ℕ :=
  let S := @Finset.filter ℕ (fun k ↦ lam ∉ pgAdmissibleOracles pool₀ bias admPG R₀ k)
    (Classical.decPred _) (Finset.range K)
  if hne : S.Nonempty then S.min' hne else K

/-- Single-oracle bad-oracle identification overhead against `bench` (or `0` if empty). -/
noncomputable def badOracleSingleIdentCost (K : ℕ) (bench : ℕ → ℝ) (lam : ι) : ℝ :=
  let S := @Finset.filter ℕ (fun k ↦ stageCost lam k ≤ bench k) (Classical.decPred _)
    (Finset.Ico (firstPGInadmStage pool₀ bias admPG R₀ K lam) K)
  if hne : S.Nonempty then S.sup' hne fun k ↦ pgCost lam k else 0

/-- Definitional unfolding of `badOracleSingleIdentCost`. -/
theorem badOracleSingleIdentCost_def (K : ℕ) (bench : ℕ → ℝ) (lam : ι) :
    badOracleSingleIdentCost pool₀ bias admPG stageCost pgCost R₀ K bench lam =
      let S := @Finset.filter ℕ (fun k ↦ stageCost lam k ≤ bench k) (Classical.decPred _)
        (Finset.Ico (firstPGInadmStage pool₀ bias admPG R₀ K lam) K)
      if hne : S.Nonempty then S.sup' hne fun k ↦ pgCost lam k else 0 := by rfl

/-- Bad-oracle identification overhead summed over `λ ∈ pool₀` with `κ_λ < K` against `bench`. -/
noncomputable def badOracleIdentCostWith (K : ℕ) (bench : ℕ → ℝ) : ℝ :=
  ∑ lam ∈ pool₀.filter (fun lam ↦ firstPGInadmStage pool₀ bias admPG R₀ K lam < K),
    badOracleSingleIdentCost pool₀ bias admPG stageCost pgCost R₀ K bench lam

/-- Definitional unfolding of `badOracleIdentCostWith`. -/
theorem badOracleIdentCostWith_def (K : ℕ) (bench : ℕ → ℝ) :
    badOracleIdentCostWith pool₀ bias admPG stageCost pgCost R₀ K bench =
      ∑ lam ∈ pool₀.filter (fun lam ↦ firstPGInadmStage pool₀ bias admPG R₀ K lam < K),
        badOracleSingleIdentCost pool₀ bias admPG stageCost pgCost R₀ K bench lam := by rfl

/-- Bad-oracle identification overhead `C_{\mathrm{bad}}^{\mathrm{PG}}`. -/
noncomputable def badOracleIdentCost (K : ℕ) : ℝ :=
  badOracleIdentCostWith pool₀ bias admPG stageCost pgCost R₀ K
    (pgBenchStageCost pool₀ bias admPG stageCost R₀)

/-- Definitional unfolding of `badOracleIdentCost`. -/
theorem badOracleIdentCost_def (K : ℕ) :
    badOracleIdentCost pool₀ bias admPG stageCost pgCost R₀ K =
      badOracleIdentCostWith pool₀ bias admPG stageCost pgCost R₀ K
        (pgBenchStageCost pool₀ bias admPG stageCost R₀) := by rfl

/-- Global-benchmark bad-oracle identification overhead `C_{\mathrm{bad}}^{\mathrm{global}}`. -/
noncomputable def badOracleIdentCostGlobal (K : ℕ) : ℝ :=
  badOracleIdentCostWith pool₀ bias admPG stageCost pgCost R₀ K
    (globalStageCost pool₀ bias admPG stageCost R₀ K)

/-- Definitional unfolding of `badOracleIdentCostGlobal`. -/
theorem badOracleIdentCostGlobal_def (K : ℕ) :
    badOracleIdentCostGlobal pool₀ bias admPG stageCost pgCost R₀ K =
      badOracleIdentCostWith pool₀ bias admPG stageCost pgCost R₀ K
        (globalStageCost pool₀ bias admPG stageCost R₀ K) := by rfl

end BenchmarkDefs

section BenchmarkLemmas

variable {ι : Type*} {pool₀ : Finset ι} {bias : ι → ℝ} {admPG : ℝ → ℝ → Prop}
  {stageCost pgCost : ι → ℕ → ℝ} {R₀ : ℝ}

/-- Membership characterization for `pgAdmissibleOracles`. -/
@[simp] theorem mem_pgAdmissibleOracles {k : ℕ} {lam : ι} :
    lam ∈ pgAdmissibleOracles pool₀ bias admPG R₀ k ↔
      lam ∈ pool₀ ∧ admPG (stageRadius R₀ k) (bias lam) := by simp [pgAdmissibleOracles]

/-- Unfolding of `pgBenchStageCost` when `pgAdmissibleOracles` is nonempty. -/
theorem pgBenchStageCost_eq_inf' {k : ℕ}
    (hne : (pgAdmissibleOracles pool₀ bias admPG R₀ k).Nonempty) :
    pgBenchStageCost pool₀ bias admPG stageCost R₀ k =
      (pgAdmissibleOracles pool₀ bias admPG R₀ k).inf' hne fun lam ↦ stageCost lam k := by
  simp [pgBenchStageCost, hne]

/-- Attainment of `pgBenchStageCost` by a PG-admissible oracle when nonempty. -/
theorem exists_mem_pgAdmissibleOracles_eq {k : ℕ}
    (hne : (pgAdmissibleOracles pool₀ bias admPG R₀ k).Nonempty) :
    ∃ lam ∈ pgAdmissibleOracles pool₀ bias admPG R₀ k,
      stageCost lam k = pgBenchStageCost pool₀ bias admPG stageCost R₀ k := by
  obtain ⟨lam, hmem, heq⟩ := Finset.exists_mem_eq_inf' hne fun lam ↦ stageCost lam k
  exact ⟨lam, hmem, by rw [pgBenchStageCost_eq_inf' hne, ← heq]⟩

/-- Nonnegativity of `pgBenchStageCost` under nonnegative stage costs. -/
theorem pgBenchStageCost_nonneg {k : ℕ} (hnn : ∀ lam ∈ pool₀, 0 ≤ stageCost lam k) :
    0 ≤ pgBenchStageCost pool₀ bias admPG stageCost R₀ k := by
  by_cases hne : (pgAdmissibleOracles pool₀ bias admPG R₀ k).Nonempty
  · rw [pgBenchStageCost_eq_inf' hne]
    exact Finset.le_inf' _ _ fun lam hlam ↦ hnn lam (mem_pgAdmissibleOracles.mp hlam).1
  · simp [pgBenchStageCost, hne]

/-- Nonnegativity of `pgBenchTotalCost` under nonnegative stage costs. -/
theorem pgBenchTotalCost_nonneg {K : ℕ} (hnn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k) :
    0 ≤ pgBenchTotalCost pool₀ bias admPG stageCost R₀ K :=
  Finset.sum_nonneg fun k hk ↦ pgBenchStageCost_nonneg fun lam hlam ↦
    hnn lam hlam k (Finset.mem_range.mp hk)

/-- Membership characterization for `globalAdmissibleOracles`. -/
theorem mem_globalAdmissibleOracles {K : ℕ} {lam : ι} :
    lam ∈ globalAdmissibleOracles pool₀ bias admPG R₀ K ↔
      lam ∈ pool₀ ∧ ∀ k < K, admPG (stageRadius R₀ k) (bias lam) := by
  simp [globalAdmissibleOracles]

/-- Unfolding of `globalStageCost` when `globalAdmissibleOracles` is nonempty. -/
theorem globalStageCost_eq_inf' {K k : ℕ}
    (hne : (globalAdmissibleOracles pool₀ bias admPG R₀ K).Nonempty) :
    globalStageCost pool₀ bias admPG stageCost R₀ K k =
      (globalAdmissibleOracles pool₀ bias admPG R₀ K).inf' hne fun lam ↦ stageCost lam k := by
  simp [globalStageCost, hne]

/-- Attainment of `globalStageCost` by a universally PG-admissible oracle when nonempty. -/
theorem exists_mem_globalAdmissibleOracles_eq {K k : ℕ}
    (hne : (globalAdmissibleOracles pool₀ bias admPG R₀ K).Nonempty) :
    ∃ lam ∈ globalAdmissibleOracles pool₀ bias admPG R₀ K,
      stageCost lam k = globalStageCost pool₀ bias admPG stageCost R₀ K k := by
  obtain ⟨lam, hmem, heq⟩ := Finset.exists_mem_eq_inf' hne fun lam ↦ stageCost lam k
  exact ⟨lam, hmem, by rw [globalStageCost_eq_inf' hne, ← heq]⟩

/-- Nonnegativity of `globalStageCost` under nonnegative stage costs. -/
theorem globalStageCost_nonneg {K k : ℕ} (hnn : ∀ lam ∈ pool₀, 0 ≤ stageCost lam k) :
    0 ≤ globalStageCost pool₀ bias admPG stageCost R₀ K k := by
  by_cases hne : (globalAdmissibleOracles pool₀ bias admPG R₀ K).Nonempty
  · rw [globalStageCost_eq_inf' hne]
    exact Finset.le_inf' _ _ fun lam hlam ↦ hnn lam (mem_globalAdmissibleOracles.mp hlam).1
  · simp [globalStageCost, hne]

/-- Nonnegativity of `globalBenchTotalCost` under nonnegative stage costs. -/
theorem globalBenchTotalCost_nonneg {K : ℕ} (hnn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k) :
    0 ≤ globalBenchTotalCost pool₀ bias admPG stageCost R₀ K :=
  Finset.sum_nonneg fun k hk ↦ globalStageCost_nonneg fun lam hlam ↦
    hnn lam hlam k (Finset.mem_range.mp hk)

/-- The stagewise PG-admissible benchmark never exceeds the global benchmark (`k < K`). -/
theorem pgBenchStageCost_le_globalStageCost {K k : ℕ} (hk : k < K)
    (hne : (globalAdmissibleOracles pool₀ bias admPG R₀ K).Nonempty) :
    pgBenchStageCost pool₀ bias admPG stageCost R₀ k ≤
      globalStageCost pool₀ bias admPG stageCost R₀ K k := by
  obtain ⟨lam, hlam, heq⟩ := exists_mem_globalAdmissibleOracles_eq (stageCost := stageCost) (k := k)
    hne
  obtain ⟨hmem, hadm⟩ := mem_globalAdmissibleOracles.mp hlam
  have hmemPG : lam ∈ pgAdmissibleOracles pool₀ bias admPG R₀ k :=
    mem_pgAdmissibleOracles.mpr ⟨hmem, hadm k hk⟩
  rw [pgBenchStageCost_eq_inf' ⟨lam, hmemPG⟩, ← heq]; exact Finset.inf'_le _ hmemPG

/-- The cumulative PG-admissible benchmark never exceeds the global benchmark. -/
theorem pgBenchTotalCost_le_globalBenchTotalCost {K : ℕ}
    (hne : (globalAdmissibleOracles pool₀ bias admPG R₀ K).Nonempty) :
    pgBenchTotalCost pool₀ bias admPG stageCost R₀ K ≤
      globalBenchTotalCost pool₀ bias admPG stageCost R₀ K :=
  Finset.sum_le_sum fun _ hk ↦ pgBenchStageCost_le_globalStageCost (Finset.mem_range.mp hk) hne

/-- `firstPGInadmStage` never exceeds `K`. -/
theorem firstPGInadmStage_le (pool₀ : Finset ι) (bias : ι → ℝ) (admPG : ℝ → ℝ → Prop)
    (R₀ : ℝ) (K : ℕ) (lam : ι) : firstPGInadmStage pool₀ bias admPG R₀ K lam ≤ K := by
  dsimp only [firstPGInadmStage]; split_ifs with hne
  · exact (Finset.mem_range.mp
      ((@Finset.mem_filter _ _ (Classical.decPred _) ..).mp (Finset.min'_mem _ hne)).1).le
  · exact le_rfl

/-- If `lam ∉ pgAdmissibleOracles ... k` with `k < K`, then `firstPGInadmStage ... K lam ≤ k`. -/
theorem firstPGInadmStage_le_of_not_mem {K k : ℕ} {lam : ι} (hk : k < K)
    (hnot : lam ∉ pgAdmissibleOracles pool₀ bias admPG R₀ k) :
    firstPGInadmStage pool₀ bias admPG R₀ K lam ≤ k := by
  set S := @Finset.filter ℕ (fun j ↦ lam ∉ pgAdmissibleOracles pool₀ bias admPG R₀ j)
    (Classical.decPred _) (Finset.range K)
  have hmem : k ∈ S :=
    (@Finset.mem_filter _ _ (Classical.decPred _) ..).mpr ⟨Finset.mem_range.mpr hk, hnot⟩
  have hne : S.Nonempty := ⟨k, hmem⟩
  change (if h : S.Nonempty then S.min' h else K) ≤ k
  simp only [hne, ↓reduceDIte]; exact Finset.min'_le S k hmem

/-- If `lam ∈ pgAdmissibleOracles ... k` for all `k < K`, then `firstPGInadmStage ... K lam = K`. -/
theorem firstPGInadmStage_eq_of_forall_mem {K : ℕ} {lam : ι}
    (hall : ∀ k < K, lam ∈ pgAdmissibleOracles pool₀ bias admPG R₀ k) :
    firstPGInadmStage pool₀ bias admPG R₀ K lam = K := by
  dsimp only [firstPGInadmStage]; split_ifs with hne
  · obtain ⟨k, hk⟩ := hne
    have hmf := (@Finset.mem_filter _ _ (Classical.decPred _) ..).mp hk
    exact absurd (hall k (Finset.mem_range.mp hmf.1)) hmf.2
  · rfl

/-- Nonnegativity of `badOracleSingleIdentCost` under nonnegative PG costs. -/
theorem badOracleSingleIdentCost_nonneg {K : ℕ} {bench : ℕ → ℝ} {lam : ι}
    (hpg_nn : ∀ k < K, 0 ≤ pgCost lam k) :
    0 ≤ badOracleSingleIdentCost pool₀ bias admPG stageCost pgCost R₀ K bench lam := by
  dsimp only [badOracleSingleIdentCost]; split_ifs with hne
  · obtain ⟨k, hk⟩ := hne
    exact (hpg_nn k (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2).trans
      (Finset.le_sup' (fun j ↦ pgCost lam j) hk)
  · exact le_rfl

/-- Pointwise upper bound on `pgCost lam k` by `badOracleSingleIdentCost` when PG-inadmissible at
`k < K` and economically competitive with `bench k`. -/
theorem pgCost_le_badOracleSingleIdentCost {K k : ℕ} {bench : ℕ → ℝ} {lam : ι} (hk : k < K)
    (hnot : lam ∉ pgAdmissibleOracles pool₀ bias admPG R₀ k)
    (hcomp : stageCost lam k ≤ bench k) :
    pgCost lam k ≤ badOracleSingleIdentCost pool₀ bias admPG stageCost pgCost R₀ K bench lam := by
  set S := @Finset.filter ℕ (fun j ↦ stageCost lam j ≤ bench j) (Classical.decPred _)
    (Finset.Ico (firstPGInadmStage pool₀ bias admPG R₀ K lam) K)
  have hk_mem : k ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨firstPGInadmStage_le_of_not_mem hk hnot, hk⟩, hcomp⟩
  have hne : S.Nonempty := ⟨k, hk_mem⟩
  change pgCost lam k ≤ if h : S.Nonempty then S.sup' h fun j ↦ pgCost lam j else 0
  simp only [hne, ↓reduceDIte]; exact Finset.le_sup' (fun j ↦ pgCost lam j) hk_mem

end BenchmarkLemmas

/-! ### 2. Block cost accounting and block-count statistics -/

section BlockAccounting

variable {ι : Type*} (stageCost pgCost : ι → ℕ → ℝ) (c_cert : ℝ)

/-- Single-trial contraction cost `\sum_{k=s}^{t-2} C_\lambda(k)` of block `br`. -/
def blockContractionCost (br : BlockRecord ι) : ℝ :=
  ∑ k ∈ Finset.Ico br.startLevel (br.endLevel - 1), stageCost br.oracle k

/-- Definitional unfolding of `blockContractionCost`. -/
theorem blockContractionCost_def (br : BlockRecord ι) : blockContractionCost stageCost br =
    ∑ k ∈ Finset.Ico br.startLevel (br.endLevel - 1), stageCost br.oracle k := by rfl

/-- Single-trial terminal PG-reduction cost `\widetilde C_\lambda(t - 1)` of block `br`. -/
def blockPGCost (br : BlockRecord ι) : ℝ := pgCost br.oracle (br.endLevel - 1)

/-- Definitional unfolding of `blockPGCost`. -/
theorem blockPGCost_def (br : BlockRecord ι) :
    blockPGCost pgCost br = pgCost br.oracle (br.endLevel - 1) := by rfl

/-- Single-trial stochastic training cost of block `br`: contraction plus PG stage. -/
def blockTrainingCost (br : BlockRecord ι) : ℝ :=
  blockContractionCost stageCost br + blockPGCost pgCost br

/-- Definitional unfolding of `blockTrainingCost`. -/
theorem blockTrainingCost_def (br : BlockRecord ι) : blockTrainingCost stageCost pgCost br =
    blockContractionCost stageCost br + blockPGCost pgCost br := by rfl

/-- Actual sequential total cost of block `br` across its `br.trialsUsed` trials. -/
def blockTotalCost (br : BlockRecord ι) : ℝ :=
  (br.trialsUsed : ℝ) * (blockTrainingCost stageCost pgCost br + c_cert)

/-- Definitional unfolding of `blockTotalCost`. -/
theorem blockTotalCost_def (br : BlockRecord ι) : blockTotalCost stageCost pgCost c_cert br =
    (br.trialsUsed : ℝ) * (blockTrainingCost stageCost pgCost br + c_cert) := by rfl

/-- Actual total cost `\mathrm{Cost}_B` of Algorithm 3 across recorded blocks. -/
def budgetedTotalCost (blocks : List (BlockRecord ι)) : ℝ :=
  (blocks.map (blockTotalCost stageCost pgCost c_cert)).sum

/-- Definitional unfolding of `budgetedTotalCost`. -/
theorem budgetedTotalCost_def (blocks : List (BlockRecord ι)) :
    budgetedTotalCost stageCost pgCost c_cert blocks =
      (blocks.map (blockTotalCost stageCost pgCost c_cert)).sum := by rfl

/-- Worst-case `Rrep`-charged total cost across recorded blocks. -/
def budgetedWorstCaseCost (Rrep : ℕ) (blocks : List (BlockRecord ι)) : ℝ :=
  (blocks.map fun br ↦ (Rrep : ℝ) * (blockTrainingCost stageCost pgCost br + c_cert)).sum

/-- Definitional unfolding of `budgetedWorstCaseCost`. -/
theorem budgetedWorstCaseCost_def (Rrep : ℕ) (blocks : List (BlockRecord ι)) :
    budgetedWorstCaseCost stageCost pgCost c_cert Rrep blocks =
      (blocks.map fun br ↦ (Rrep : ℝ) * (blockTrainingCost stageCost pgCost br + c_cert)).sum := by
  rfl

/-- Actual sequential cost never exceeds worst-case `Rrep`-charged cost. -/
theorem budgetedTotalCost_le_budgetedWorstCaseCost {stageCost pgCost : ι → ℕ → ℝ} {c_cert : ℝ}
    {Rrep : ℕ} {blocks : List (BlockRecord ι)}
    (htrials : ∀ br ∈ blocks, br.trialsUsed ≤ Rrep)
    (hnn : ∀ br ∈ blocks, 0 ≤ blockTrainingCost stageCost pgCost br + c_cert) :
    budgetedTotalCost stageCost pgCost c_cert blocks ≤
      budgetedWorstCaseCost stageCost pgCost c_cert Rrep blocks := by
  induction blocks with
  | nil => simp [budgetedTotalCost, budgetedWorstCaseCost]
  | cons br l ih =>
      simp only [budgetedTotalCost, budgetedWorstCaseCost, List.map_cons, List.sum_cons]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (htrials br (List.mem_cons_self ..))) (hnn br (List.mem_cons_self ..)))
        (ih (fun b hb ↦ htrials b (List.mem_cons_of_mem br hb))
          (fun b hb ↦ hnn b (List.mem_cons_of_mem br hb)))

/-- Number `M` of failed blocks in `blocks`. -/
def numFailedBlocks (blocks : List (BlockRecord ι)) : ℕ := (blocks.filter (!·.succeeded)).length

/-- Definitional unfolding of `numFailedBlocks`. -/
theorem numFailedBlocks_def (blocks : List (BlockRecord ι)) :
    numFailedBlocks blocks = (blocks.filter (!·.succeeded)).length := by rfl

/-- Number of fully successful blocks in `blocks`. -/
def numSuccessBlocks (blocks : List (BlockRecord ι)) : ℕ := (blocks.filter (·.succeeded)).length

/-- Definitional unfolding of `numSuccessBlocks`. -/
theorem numSuccessBlocks_def (blocks : List (BlockRecord ι)) :
    numSuccessBlocks blocks = (blocks.filter (·.succeeded)).length := by rfl

/-- Number `Q` of fully successful blocks terminated by economic switching. -/
def numEconSwitchSuccessBlocks (blocks : List (BlockRecord ι)) : ℕ :=
  (blocks.filter fun br ↦ br.succeeded && decide (br.stopReason = .economicSwitch)).length

/-- Definitional unfolding of `numEconSwitchSuccessBlocks`. -/
theorem numEconSwitchSuccessBlocks_def (blocks : List (BlockRecord ι)) :
    numEconSwitchSuccessBlocks blocks =
      (blocks.filter fun br ↦ br.succeeded && decide (br.stopReason = .economicSwitch)).length := by
  rfl

/-- Number of fully successful blocks terminated by the uncertified-training budget. -/
def numBudgetSuccessBlocks (blocks : List (BlockRecord ι)) : ℕ :=
  (blocks.filter fun br ↦ br.succeeded && decide (br.stopReason = .budget)).length

/-- Definitional unfolding of `numBudgetSuccessBlocks`. -/
theorem numBudgetSuccessBlocks_def (blocks : List (BlockRecord ι)) :
    numBudgetSuccessBlocks blocks =
      (blocks.filter fun br ↦ br.succeeded && decide (br.stopReason = .budget)).length := by rfl

/-- Number of fully successful blocks terminated by the final target level `K`. -/
def numFinalSuccessBlocks (blocks : List (BlockRecord ι)) : ℕ :=
  (blocks.filter fun br ↦ br.succeeded && decide (br.stopReason = .finalTarget)).length

/-- Definitional unfolding of `numFinalSuccessBlocks`. -/
theorem numFinalSuccessBlocks_def (blocks : List (BlockRecord ι)) :
    numFinalSuccessBlocks blocks =
      (blocks.filter fun br ↦ br.succeeded && decide (br.stopReason = .finalTarget)).length := by
  rfl

end BlockAccounting

/-! ### 3. Lemma 5: Crossing property and counting economic-switch blocks -/

/-- Crossing lemma for two-piece SGE stage costs `max a (b * 2^k)`: if oracle `1` is no more
expensive than oracle `2` at `k₁` and strictly more expensive at `k₂ > k₁`, then oracle `2`
remains strictly cheaper at every stage `k ≥ k₂`. -/
theorem twoPiece_crossing_unique {a₁ b₁ a₂ b₂ : ℝ} {k₁ k₂ k : ℕ}
    (hk₁₂ : k₁ < k₂) (hk₂ : k₂ ≤ k)
    (hle₁ : twoPieceCost a₁ b₁ k₁ ≤ twoPieceCost a₂ b₂ k₁)
    (hlt₂ : twoPieceCost a₂ b₂ k₂ < twoPieceCost a₁ b₁ k₂) :
    twoPieceCost a₂ b₂ k < twoPieceCost a₁ b₁ k := by
  have h1 : max a₁ (b₁ * (2 : ℝ) ^ k₁) ≤ max a₂ (b₂ * (2 : ℝ) ^ k₁) := hle₁
  have h2 : max a₂ (b₂ * (2 : ℝ) ^ k₂) < max a₁ (b₁ * (2 : ℝ) ^ k₂) := hlt₂
  change max a₂ (b₂ * (2 : ℝ) ^ k) < max a₁ (b₁ * (2 : ℝ) ^ k)
  have hpow₁₂ : (2 : ℝ) ^ k₁ < (2 : ℝ) ^ k₂ := pow_lt_pow_right₀ (by norm_num) hk₁₂
  have hpow₂k : (2 : ℝ) ^ k₂ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk₂
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ k₁ := by positivity
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ k₂ := by positivity
  have hpk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rcases lt_max_iff.mp h2 with h2a | h2b
  · have ha₂ : a₂ < a₁ := (le_max_left _ _).trans_lt h2a
    have hb₂₂ : b₂ * (2 : ℝ) ^ k₂ < a₁ := (le_max_right _ _).trans_lt h2a
    have hb₂₁ : a₁ ≤ b₂ * (2 : ℝ) ^ k₁ :=
      (le_max_iff.mp ((le_max_left _ _).trans h1)).resolve_left (not_le_of_gt ha₂)
    exact (max_lt ha₂ (by nlinarith)).trans_le (le_max_left _ _)
  · have ha₂ : a₂ < b₁ * (2 : ℝ) ^ k₂ := (le_max_left _ _).trans_lt h2b
    have hb₂₂ : b₂ * (2 : ℝ) ^ k₂ < b₁ * (2 : ℝ) ^ k₂ := (le_max_right _ _).trans_lt h2b
    have hb_lt : b₂ < b₁ := by nlinarith
    have hb₁_a₂ : b₁ * (2 : ℝ) ^ k₁ ≤ a₂ :=
      (le_max_iff.mp ((le_max_right _ _).trans h1)).resolve_right (by nlinarith)
    exact (max_lt (by nlinarith) (by nlinarith)).trans_le (le_max_right _ _)

private lemma list_sum_map_eq_filter_add {α : Type*} (p : α → Bool) (g : α → ℝ) :
    ∀ l : List α, (l.map g).sum = ((l.filter p).map g).sum + ((l.filter (!p ·)).map g).sum
  | [] => by simp
  | a :: l => by
      have ih := list_sum_map_eq_filter_add p g l; cases hp : p a <;> simp [hp, ih] <;> ring

private lemma list_sum_finset_sum_le_of_pairwise_disjoint {α β : Type*}
    (f : β → ℝ) (U : Finset β) (hf : ∀ x ∈ U, 0 ≤ f x) (g : α → Finset β) :
    ∀ l : List α, l.Pairwise (fun a b ↦ Disjoint (g a) (g b)) → (∀ a ∈ l, g a ⊆ U) →
      (l.map fun a ↦ ∑ x ∈ g a, f x).sum ≤ ∑ x ∈ U, f x := by
  classical
  intro l; induction l generalizing U with
  | nil => intro _ _; simpa using Finset.sum_nonneg hf
  | cons a l ih =>
      intro hp hU; obtain ⟨hd, hp'⟩ := List.pairwise_cons.mp hp
      have haU : g a ⊆ U := hU a (List.mem_cons_self ..)
      have hl := ih (U \ g a) (fun x hx ↦ hf x (Finset.sdiff_subset hx)) hp' fun b hb ↦
        Finset.subset_sdiff.mpr ⟨hU b (List.mem_cons_of_mem a hb), (hd b hb).symm⟩
      have hsplit : ∑ x ∈ U, f x = (∑ x ∈ g a, f x) + ∑ x ∈ U \ g a, f x := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset haU]
      simp only [List.map_cons, List.sum_cons, hsplit]; linarith

private lemma list_sum_le_finset_sum_of_nodup_map {α β : Type*} (key : α → β) (g : α → ℝ)
    (h : β → ℝ) : ∀ l : List α, (l.map key).Nodup → ∀ U : Finset β, (∀ b ∈ U, 0 ≤ h b) →
      (∀ a ∈ l, key a ∈ U ∧ g a ≤ h (key a)) → (l.map g).sum ≤ ∑ b ∈ U, h b
  | [], _, U, hnn, _ => by simpa using Finset.sum_nonneg hnn
  | a :: l, hnod, U, hnn, ha => by
      classical
      simp only [List.map_cons, List.nodup_cons] at hnod
      obtain ⟨hnm, hnod'⟩ := hnod; obtain ⟨hka, hga⟩ := ha a (List.mem_cons_self ..)
      have ih := list_sum_le_finset_sum_of_nodup_map key g h l hnod' (U.erase (key a))
        (fun b hb ↦ hnn b (Finset.mem_of_mem_erase hb)) fun b hb ↦ by
          obtain ⟨hkb, hgb⟩ := ha b (List.mem_cons_of_mem a hb)
          exact ⟨Finset.mem_erase.mpr ⟨fun heq ↦ hnm (List.mem_map.mpr ⟨b, hb, heq⟩), hkb⟩, hgb⟩
      rw [List.map_cons, List.sum_cons, ← Finset.add_sum_erase U h hka]; exact add_le_add hga ih

private lemma list_sum_le_length_mul {α : Type*} (g : α → ℝ) (c : ℝ) :
    ∀ l : List α, (∀ a ∈ l, g a ≤ c) → (l.map g).sum ≤ (l.length : ℝ) * c
  | [], _ => by simp
  | a :: l, h => by
      have h1 := h a (List.mem_cons_self ..)
      have h2 := list_sum_le_length_mul g c l fun b hb ↦ h b (List.mem_cons_of_mem a hb)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma list_length_mul_lt_sum {α : Type*} (g : α → ℝ) (c : ℝ) :
    ∀ l : List α, l ≠ [] → (∀ a ∈ l, c < g a) → (l.length : ℝ) * c < (l.map g).sum
  | [], hne, _ => absurd rfl hne
  | [a], _, h => by simpa using h a (List.mem_singleton.mpr rfl)
  | a :: b :: l, _, h => by
      have h1 := h a (List.mem_cons_self ..)
      have h2 := list_length_mul_lt_sum g c (b :: l) (List.cons_ne_nil b l)
        fun x hx ↦ h x (List.mem_cons_of_mem a hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at h2 ⊢
      linarith

private lemma list_sum_map_le {α : Type*} {g h : α → ℝ} :
    ∀ l : List α, (∀ a ∈ l, g a ≤ h a) → (l.map g).sum ≤ (l.map h).sum
  | [], _ => le_rfl
  | a :: l, hle => by
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hle a (List.mem_cons_self ..))
        (list_sum_map_le l fun b hb ↦ hle b (List.mem_cons_of_mem a hb))

private lemma list_sum_map_mul_left {α : Type*} (c : ℝ) (g : α → ℝ) :
    ∀ l : List α, (l.map fun a ↦ c * g a).sum = c * (l.map g).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, list_sum_map_mul_left c g l, mul_add]

private lemma list_sum_map_add {α : Type*} (g h : α → ℝ) :
    ∀ l : List α, (l.map fun a ↦ g a + h a).sum = (l.map g).sum + (l.map h).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, list_sum_map_add g h l]; ring

private lemma numSuccessBlocks_eq_sum_reasons {ι : Type*} :
    ∀ blocks : List (BlockRecord ι), numSuccessBlocks blocks =
      numBudgetSuccessBlocks blocks + numEconSwitchSuccessBlocks blocks +
        numFinalSuccessBlocks blocks
  | [] => rfl
  | br :: l => by
      have ih := numSuccessBlocks_eq_sum_reasons l
      dsimp only [numSuccessBlocks, numBudgetSuccessBlocks, numEconSwitchSuccessBlocks,
        numFinalSuccessBlocks] at ih ⊢
      cases hs : br.succeeded <;> cases hr : br.stopReason <;> simp [hs, hr] <;> omega

section BudgetedCostTheory

variable {d : ℕ} {ι : Type*} [DecidableEq ι] {Ωs Ωp : Type u}
  (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty) (hXclosed : IsClosed X)
  (hXconv : Convex ℝ X) (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d))
  (pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d))

/-- Lemma 5: under two-piece SGE stage costs, the number `Q` of
fully successful blocks terminated by economic switching satisfies `Q ≤ |pool₀|.choose 2`. -/
theorem economic_switches_le_choose_two (stageCost : ι → ℕ → ℝ) (A B_coeff : ι → ℝ)
    (B R₀ : ℝ) (K Rrep : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) (m : ℕ) (hm : m ≤ n)
    (htwo : ∀ lam ∈ pool₀, ∀ k < K, stageCost lam k = twoPieceCost (A lam) (B_coeff lam) k) :
    numEconSwitchSuccessBlocks
        (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
          y₀ pool₀ ω m hm).blocks ≤ pool₀.card.choose 2 := by
  classical
  obtain ⟨_, hmem, hpair⟩ := budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract
    pgReduce stageCost B R₀ K Rrep y₀ pool₀ ω m hm
  set st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
    y₀ pool₀ ω m hm
  let p : BlockRecord ι → Bool := fun br ↦ br.succeeded && decide (br.stopReason = .economicSwitch)
  set econ := st.blocks.filter p
  have hwit : ∀ br ∈ econ, br.endLevel < K ∧
      ∃ ν ∈ br.poolBefore, stageCost ν br.endLevel < stageCost br.oracle br.endLevel := by
    intro br hbr; obtain ⟨hbm, hbp⟩ := List.mem_filter.mp hbr; have hb := hmem br hbm
    simpa [← hb.2.2.2.2.2.2.2.2.1] using planBlockStopReason_economicSwitch br.poolBefore stageCost
      B (lt_of_lt_of_le hb.1 hb.2.1) br.oracle (hb.2.2.2.2.2.2.2.2.2.1.symm.trans
        (by simpa [p] using (Bool.and_eq_true_iff.mp hbp).2))
  let pairOf : BlockRecord ι → Finset ι := fun br ↦
    if h : ∃ ν ∈ br.poolBefore, stageCost ν br.endLevel < stageCost br.oracle br.endLevel then
      {br.oracle, h.choose}
    else ∅
  have hpair_mem : ∀ br ∈ econ, pairOf br ∈ pool₀.powersetCard 2 := by
    intro br hbr; have hb := hmem br (List.mem_filter.mp hbr).1; have hex := (hwit br hbr).2
    set ν := hex.choose
    have hne : br.oracle ≠ ν := fun h ↦ by
      have hlt : stageCost ν br.endLevel < stageCost br.oracle br.endLevel := hex.choose_spec.2
      rw [h] at hlt; exact lt_irrefl _ hlt
    rw [show pairOf br = {br.oracle, ν} by simp only [pairOf, hex, ↓reduceDIte]; rfl,
      Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hb.2.2.2.1 hb.2.2.1)
      (fun h ↦ Finset.mem_singleton.mp h ▸ hb.2.2.2.1 hex.choose_spec.1), Finset.card_pair hne⟩
  have hnodup : (econ.map pairOf).Nodup := by
    refine List.pairwise_map.mpr ((hpair.filter p).imp_of_mem fun {b₁ b₂} hb₁ hb₂ hrel heq ↦ ?_)
    obtain ⟨hb₁m, hb₁p⟩ := List.mem_filter.mp hb₁
    have h1 := hmem b₁ hb₁m; have h2 := hmem b₂ (List.mem_filter.mp hb₂).1
    have hend₁_le : b₁.endLevel ≤ b₂.startLevel := hrel.2.2.1 (Bool.and_eq_true_iff.mp hb₁p).1
    have h1w := hwit b₁ hb₁; have h2w := hwit b₂ hb₂; have hex₁ := h1w.2; have hex₂ := h2w.2
    set ν₁ := hex₁.choose; set ν₂ := hex₂.choose
    have hν₁_lt : stageCost ν₁ b₁.endLevel < stageCost b₁.oracle b₁.endLevel := hex₁.choose_spec.2
    have hν₂_lt : stageCost ν₂ b₂.endLevel < stageCost b₂.oracle b₂.endLevel := hex₂.choose_spec.2
    have hne₂ : b₂.oracle ≠ ν₂ := fun h ↦ by rw [h] at hν₂_lt; exact lt_irrefl _ hν₂_lt
    have hpeq : ({b₁.oracle, ν₁} : Finset ι) = {b₂.oracle, ν₂} :=
      (show pairOf b₁ = {b₁.oracle, ν₁} by simp only [pairOf, hex₁, ↓reduceDIte]; rfl).symm.trans
        (heq.trans (by simp only [pairOf, hex₂, ↓reduceDIte]; rfl))
    have hle₁ := h1.2.2.2.2.2.2.2.2.2.2.1 b₁.startLevel (Finset.mem_Ico.mpr ⟨le_rfl, h1.1⟩) ν₁
      hex₁.choose_spec.1
    have hcross : ∀ k, b₁.endLevel ≤ k → k < K → stageCost ν₁ k < stageCost b₁.oracle k := by
      intro k hk hkK
      have ho := h1.2.2.2.1 h1.2.2.1; have hν := h1.2.2.2.1 hex₁.choose_spec.1
      rw [htwo ν₁ hν k hkK, htwo b₁.oracle ho k hkK]
      exact twoPiece_crossing_unique h1.1 hk
        (by rwa [← htwo b₁.oracle ho _ (lt_trans h1.1 h1w.1), ← htwo ν₁ hν _ (lt_trans h1.1 h1w.1)])
        (by rwa [← htwo ν₁ hν _ h1w.1, ← htwo b₁.oracle ho _ h1w.1])
    have hb₂_in : b₂.oracle ∈ ({b₁.oracle, ν₁} : Finset ι) := hpeq ▸ Finset.mem_insert_self _ _
    have hν₂_in : ν₂ ∈ ({b₁.oracle, ν₁} : Finset ι) :=
      hpeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hb₂_in with hEo | hEo
    · have hEν : ν₂ = ν₁ := (Finset.mem_insert.mp hν₂_in).elim
        (fun h ↦ absurd (hEo.trans h.symm) hne₂) Finset.mem_singleton.mp
      have hopt₂ := h2.2.2.2.2.2.2.2.2.2.2.1 b₂.startLevel (Finset.mem_Ico.mpr ⟨le_rfl, h2.1⟩) ν₂
        hex₂.choose_spec.1
      rw [hEo, hEν] at hopt₂
      exact not_lt_of_ge hopt₂ (hcross b₂.startLevel hend₁_le (lt_trans h2.1 h2w.1))
    · have hEo' : b₂.oracle = ν₁ := Finset.mem_singleton.mp hEo
      have hEν : ν₂ = b₁.oracle := (Finset.mem_insert.mp hν₂_in).elim id fun h ↦
        absurd (hEo'.trans (Finset.mem_singleton.mp h).symm) hne₂
      rw [hEo', hEν] at hν₂_lt
      exact lt_asymm hν₂_lt (hcross b₂.endLevel (hend₁_le.trans h2.1.le) h2w.1)
  calc numEconSwitchSuccessBlocks st.blocks
      = (econ.map pairOf).length := (List.length_map ..).symm
    _ = (econ.map pairOf).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (pool₀.powersetCard 2).card := Finset.card_le_card fun s hs ↦ by
        obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs); exact hpair_mem br hbr
    _ = pool₀.card.choose 2 := Finset.card_powersetCard 2 pool₀

/-- SGE specialization of Lemma 5: `Q ≤ |pool₀|.choose 2`. -/
theorem sge_economic_switches_le_choose_two (cost cL sigmaSq : ι → ℝ) (B : ℝ) {R₀ : ℝ}
    (hR₀ : R₀ ≠ 0) (K Rrep : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι)
    (hcost : ∀ lam ∈ pool₀, 0 ≤ cost lam) {n : ℕ}
    (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) (m : ℕ) (hm : m ≤ n) :
    numEconSwitchSuccessBlocks
        (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce
          (fun lam k ↦ sgeStageCost (cost lam) μ L (cL lam) (sigmaSq lam) (stageRadius R₀ k))
          B R₀ K Rrep y₀ pool₀ ω m hm).blocks ≤ pool₀.card.choose 2 :=
  economic_switches_le_choose_two X hXne hXclosed hXconv μ L f contract pgReduce
    (fun lam k ↦ sgeStageCost (cost lam) μ L (cL lam) (sigmaSq lam) (stageRadius R₀ k))
    (fun lam ↦ cost lam * sgeCoarseCost μ L (cL lam))
    (fun lam ↦ cost lam * (3072 * sigmaSq lam / (μ ^ 2 * R₀ ^ 2)))
    B R₀ K Rrep y₀ pool₀ ω m hm fun lam hlam k _ ↦
      sgeStageCost_eq_twoPieceCost (hcost lam hlam) hR₀ μ L (cL lam) (sigmaSq lam) k

/-- Number of failed blocks never exceeds `|pool₀|`. -/
theorem numFailedBlocks_le_card (stageCost : ι → ℕ → ℝ) (B R₀ : ℝ) (K Rrep : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) (m : ℕ) (hm : m ≤ n) :
    numFailedBlocks
        (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
          y₀ pool₀ ω m hm).blocks ≤ pool₀.card := by
  have hmem := (budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract pgReduce stageCost
    B R₀ K Rrep y₀ pool₀ ω m hm).2.1
  have hnod := (budgetedRun_blocks_disjoint_and_nodup X hXne hXclosed hXconv μ L f contract
    pgReduce stageCost B R₀ K Rrep y₀ pool₀ ω m hm).2
  set fails := (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
    y₀ pool₀ ω m hm).blocks.filter (!·.succeeded)
  calc numFailedBlocks _
      = (fails.map (·.oracle)).length := (List.length_map ..).symm
    _ = (fails.map (·.oracle)).toFinset.card := (List.toFinset_card_of_nodup hnod).symm
    _ ≤ pool₀.card := Finset.card_le_card fun lam hlam ↦ by
        obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hlam)
        have hb := hmem br (List.mem_filter.mp hbr).1; exact hb.2.2.2.1 hb.2.2.1

/-! ### 4. Theorem 3: Cost of budgeted sparse certification -/

/-- Unified Theorem 3 master bound against any nonnegative stagewise benchmark `bench : ℕ → ℝ`
that upper-bounds `stageCost br.oracle k` on every stage `k` of every executed block `br`. -/
theorem budgeted_cost_le_against_benchmark (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (stageCost pgCost : ι → ℕ → ℝ) (bench : ℕ → ℝ)
    {B R₀ ζ c_cert : ℝ} (hB : 0 < B) (hR₀ : 0 < R₀) (hζ : 1 ≤ ζ) (hc_cert : 0 ≤ c_cert)
    (K Rrep : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} (m : ℕ) (hm : m ≤ n)
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ n)
    (hcompat : ∀ R b, 0 < R → admPG R b → admC R b)
    (hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b)
    (hstage_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k)
    (hpg_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ pgCost lam k)
    (hpg_le : ∀ lam ∈ pool₀, ∀ k < K, pgCost lam k ≤ ζ * stageCost lam k)
    (hbench_nn : ∀ k < K, 0 ≤ bench k)
    (hbench : ∀ br ∈ (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K
      Rrep y₀ pool₀ ω m hm).blocks,
      ∀ k ∈ Finset.Ico br.startLevel br.endLevel, stageCost br.oracle k ≤ bench k) :
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm
    let C_sw := ∑ k ∈ Finset.range K, bench k
    let C_bad := badOracleIdentCostWith pool₀ bias admPG stageCost pgCost R₀ K bench
    budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
      (Rrep : ℝ) * (ζ * C_sw + C_bad + (numFailedBlocks st.blocks : ℝ) * min B C_sw) +
        (Rrep : ℝ) * c_cert *
          (min (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) +
            (numEconSwitchSuccessBlocks st.blocks : ℝ) + 1) + (numFailedBlocks st.blocks : ℝ)) := by
  intro st C_sw C_bad
  obtain ⟨_, hmem, hpair⟩ := budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract
    pgReduce stageCost B R₀ K Rrep y₀ pool₀ ω m hm
  obtain ⟨hdisj, hnod⟩ := budgetedRun_blocks_disjoint_and_nodup X hXne hXclosed hXconv μ L f
    contract pgReduce stageCost B R₀ K Rrep y₀ pool₀ ω m hm
  set succs := st.blocks.filter (·.succeeded); set fails := st.blocks.filter (!·.succeeded)
  set M := numFailedBlocks st.blocks; set Q := numEconSwitchSuccessBlocks st.blocks
  have hworst_le : budgetedTotalCost stageCost pgCost c_cert st.blocks ≤ (Rrep : ℝ) *
      ((st.blocks.map (blockTrainingCost stageCost pgCost)).sum +
        c_cert * (st.blocks.length : ℝ)) := by
    refine (budgetedTotalCost_le_budgetedWorstCaseCost (stageCost := stageCost) (pgCost := pgCost)
      (c_cert := c_cert) (Rrep := Rrep) (blocks := st.blocks)
      (fun br hbr ↦ (hmem br hbr).2.2.2.2.2.2.2.2.2.2.2) fun br hbr ↦ ?_).trans_eq ?_
    · have hb := hmem br hbr; have hor := hb.2.2.2.1 hb.2.2.1
      have h1' : 0 ≤ blockContractionCost stageCost br := Finset.sum_nonneg fun k hk ↦
        hstage_nn br.oracle hor k
          (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 ((Nat.sub_le _ _).trans hb.2.1))
      have h2' : 0 ≤ blockPGCost pgCost br := hpg_nn br.oracle hor (br.endLevel - 1) (by omega)
      dsimp only [blockTrainingCost]; linarith
    · rw [budgetedWorstCaseCost_def, list_sum_map_mul_left, list_sum_map_add]
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_comm (st.blocks.length : ℝ)]
  have hsucc_train : (succs.map (blockTrainingCost stageCost pgCost)).sum ≤ ζ * C_sw := by
    have hper : ∀ br ∈ succs, blockTrainingCost stageCost pgCost br ≤
        ζ * ∑ k ∈ Finset.Ico br.startLevel br.endLevel, bench k := by
      intro br hbr; have hb := hmem br (List.mem_filter.mp hbr).1; have hor := hb.2.2.2.1 hb.2.2.1
      have hcon : blockContractionCost stageCost br ≤
          ζ * ∑ k ∈ Finset.Ico br.startLevel (br.endLevel - 1), stageCost br.oracle k := by
        rw [blockContractionCost_def, Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦ by
          have := hstage_nn br.oracle hor k
            (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 ((Nat.sub_le _ _).trans hb.2.1))
          nlinarith
      have hsplit : (∑ k ∈ Finset.Ico br.startLevel (br.endLevel - 1), stageCost br.oracle k) +
          stageCost br.oracle (br.endLevel - 1) =
          ∑ k ∈ Finset.Ico br.startLevel br.endLevel, stageCost br.oracle k := by
        rw [← Finset.sum_Ico_succ_top (by omega : br.startLevel ≤ br.endLevel - 1),
          Nat.sub_add_cancel (by omega : 1 ≤ br.endLevel)]
      calc blockTrainingCost stageCost pgCost br
          ≤ ζ * (∑ k ∈ Finset.Ico br.startLevel (br.endLevel - 1), stageCost br.oracle k) +
              ζ * stageCost br.oracle (br.endLevel - 1) :=
            add_le_add hcon (hpg_le br.oracle hor (br.endLevel - 1) (by omega))
        _ = ζ * ∑ k ∈ Finset.Ico br.startLevel br.endLevel, stageCost br.oracle k := by
              rw [← mul_add, hsplit]
        _ ≤ ζ * ∑ k ∈ Finset.Ico br.startLevel br.endLevel, bench k :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun k hk ↦ hbench br (List.mem_filter.mp hbr).1 k hk)
                (by linarith)
    refine (list_sum_map_le succs hper).trans ?_
    rw [list_sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left (list_sum_finset_sum_le_of_pairwise_disjoint bench
      (Finset.range K) (fun k hk ↦ hbench_nn k (Finset.mem_range.mp hk))
      (fun br : BlockRecord ι ↦ Finset.Ico br.startLevel br.endLevel) succs hdisj
      fun br hbr k hk ↦ Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (hmem br (List.mem_filter.mp hbr).1).2.1))
      (by linarith)
  have hfail_con : (fails.map (blockContractionCost stageCost)).sum ≤ (M : ℝ) * min B C_sw := by
    refine list_sum_le_length_mul (blockContractionCost stageCost) (min B C_sw) fails fun br hbr ↦
      le_min ?_ ?_
    · have hb := hmem br (List.mem_filter.mp hbr).1
      rw [blockContractionCost_def, hb.2.2.2.2.2.2.2.2.1]
      exact sum_stageCost_planBlock_le br.poolBefore stageCost hB.le
        (lt_of_lt_of_le hb.1 hb.2.1) br.oracle
    · have hb := hmem br (List.mem_filter.mp hbr).1
      refine (Finset.sum_le_sum fun k hk ↦ hbench br (List.mem_filter.mp hbr).1 k
        (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
          lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (Nat.sub_le _ _)⟩)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 ((Nat.sub_le _ _).trans hb.2.1)))
          fun k hk _ ↦ hbench_nn k (Finset.mem_range.mp hk))
  have hfail_pg : (fails.map (blockPGCost pgCost)).sum ≤ C_bad := by
    refine list_sum_le_finset_sum_of_nodup_map (·.oracle) (blockPGCost pgCost)
      (badOracleSingleIdentCost pool₀ bias admPG stageCost pgCost R₀ K bench) fails hnod
      (pool₀.filter fun lam ↦ firstPGInadmStage pool₀ bias admPG R₀ K lam < K)
      (fun lam hlam ↦ badOracleSingleIdentCost_nonneg fun k hk ↦
        hpg_nn lam (Finset.mem_filter.mp hlam).1 k hk) fun br hbr ↦ ?_
    obtain ⟨hbm, hbf⟩ := List.mem_filter.mp hbr; have hb := hmem br hbm
    have hnot_adm := not_isBlockAdmissible_of_failed_block X hXne hXclosed hXconv μ L f contract
      pgReduce stageCost B R₀ K Rrep bias admC admPG y₀ pool₀ hgood m hm br hbm (by simpa using hbf)
    have hnot_mem : br.oracle ∉ pgAdmissibleOracles pool₀ bias admPG R₀ (br.endLevel - 1) :=
      fun hm' ↦ hnot_adm (isBlockAdmissible_of_terminal_admPG hR₀ hcompat hmonoC
        (mem_pgAdmissibleOracles.mp hm').2)
    have hkbK : br.endLevel - 1 < K := by omega
    exact ⟨Finset.mem_filter.mpr ⟨hb.2.2.2.1 hb.2.2.1,
      lt_of_le_of_lt (firstPGInadmStage_le_of_not_mem hkbK hnot_mem) hkbK⟩,
      pgCost_le_badOracleSingleIdentCost hkbK hnot_mem
        (hbench br hbm _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))⟩
  have hsucc_le_K : numSuccessBlocks st.blocks ≤ K := by
    have hcard := list_sum_finset_sum_le_of_pairwise_disjoint (fun _ : ℕ ↦ (1 : ℝ))
      (Finset.range K) (fun _ _ ↦ zero_le_one)
      (fun br : BlockRecord ι ↦ Finset.Ico br.startLevel br.endLevel) succs hdisj
      fun br hbr k hk ↦ Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (hmem br (List.mem_filter.mp hbr).1).2.1)
    have h1 : (succs.length : ℝ) ≤
        (succs.map fun br ↦ ∑ _ ∈ Finset.Ico br.startLevel br.endLevel, (1 : ℝ)).sum := by
      rw [show (succs.length : ℝ) = (succs.map fun _ ↦ (1 : ℝ)).sum by simp]
      refine list_sum_map_le succs fun br hbr ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
      exact_mod_cast Nat.sub_pos_of_lt (hmem br (List.mem_filter.mp hbr).1).1
    exact_mod_cast h1.trans (hcard.trans_eq (by simp : ∑ _ ∈ Finset.range K, (1 : ℝ) = (K : ℝ)))
  have hbud_le : numBudgetSuccessBlocks st.blocks ≤ Nat.ceil (C_sw / B) := by
    let pB : BlockRecord ι → Bool := fun br ↦ br.succeeded && decide (br.stopReason = .budget)
    set bud := st.blocks.filter pB
    by_cases hemp : bud = []
    · simp [numBudgetSuccessBlocks, bud, pB, hemp]
    · have hdisjB : bud.Pairwise (fun b₁ b₂ ↦ Disjoint (Finset.Ico b₁.startLevel b₁.endLevel)
          (Finset.Ico b₂.startLevel b₂.endLevel)) :=
        (hpair.filter pB).imp_of_mem fun {b₁ b₂} hb₁ _ hrel ↦
          Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
            have := hrel.2.2.1 (Bool.and_eq_true_iff.mp (List.mem_filter.mp hb₁).2).1
            have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega
      have htot_lt : (bud.length : ℝ) * B < C_sw :=
        (list_length_mul_lt_sum (fun br ↦ ∑ k ∈ Finset.Ico br.startLevel br.endLevel, bench k)
          B bud hemp fun br hbr ↦ by
            obtain ⟨hbm, hbp⟩ := List.mem_filter.mp hbr; have hb := hmem br hbm
            have hblt := planBlockStopReason_budget_lt br.poolBefore stageCost B
              (lt_of_lt_of_le hb.1 hb.2.1) br.oracle (hb.2.2.2.2.2.2.2.2.2.1.symm.trans
                (by simpa [pB] using (Bool.and_eq_true_iff.mp hbp).2))
            rw [← hb.2.2.2.2.2.2.2.2.1] at hblt
            exact hblt.trans_le (Finset.sum_le_sum fun k hk ↦ hbench br hbm k hk)).trans_le
          (list_sum_finset_sum_le_of_pairwise_disjoint bench (Finset.range K)
            (fun k hk ↦ hbench_nn k (Finset.mem_range.mp hk))
            (fun br : BlockRecord ι ↦ Finset.Ico br.startLevel br.endLevel) bud hdisjB
            fun br hbr k hk ↦ Finset.mem_range.mpr
              (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (hmem br (List.mem_filter.mp hbr).1).2.1))
      exact_mod_cast ((lt_div_iff₀ hB).mpr htot_lt).le.trans (Nat.le_ceil _)
  have hfin_le : numFinalSuccessBlocks st.blocks ≤ 1 := by
    let pF : BlockRecord ι → Bool := fun br ↦ br.succeeded && decide (br.stopReason = .finalTarget)
    have hpf := hpair.filter pF; dsimp only [numFinalSuccessBlocks]
    cases hfl : st.blocks.filter pF with
    | nil => simp
    | cons b₁ rest =>
        cases rest with
        | nil => simp
        | cons b₂ tail =>
            rw [hfl] at hpf
            have hrel := (List.pairwise_cons.mp hpf).1 b₂ (List.mem_cons_self ..)
            obtain ⟨hb₁m, hb₁p⟩ := List.mem_filter.mp (hfl ▸ List.mem_cons_self ..)
            have h1 := hmem b₁ hb₁m
            have h2 := hmem b₂ (List.mem_filter.mp (hfl ▸ List.mem_cons_of_mem b₁
              (List.mem_cons_self ..))).1
            have hend₁ : b₁.endLevel = K := h1.2.2.2.2.2.2.2.2.1.trans <|
              planBlockStopReason_finalTarget b₁.poolBefore stageCost B
                (lt_of_lt_of_le h1.1 h1.2.1) b₁.oracle (h1.2.2.2.2.2.2.2.2.2.1.symm.trans
                  (by simpa [pF] using (Bool.and_eq_true_iff.mp hb₁p).2))
            have hle := hrel.2.2.1 (Bool.and_eq_true_iff.mp hb₁p).1; omega
  have hsucc_bound : (numSuccessBlocks st.blocks : ℝ) ≤
      min (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) + (Q : ℝ) + 1) := by
    refine le_min (Nat.cast_le.mpr hsucc_le_K) ?_
    have hpart := numSuccessBlocks_eq_sum_reasons st.blocks
    exact_mod_cast (show numSuccessBlocks st.blocks ≤ Nat.ceil (C_sw / B) + Q + 1 by
      dsimp only [Q] at *; omega)
  have htrain_split : (st.blocks.map (blockTrainingCost stageCost pgCost)).sum =
      (succs.map (blockTrainingCost stageCost pgCost)).sum +
        (fails.map (blockContractionCost stageCost)).sum +
        (fails.map (blockPGCost pgCost)).sum := by
    rw [list_sum_map_eq_filter_add (·.succeeded) (blockTrainingCost stageCost pgCost) st.blocks,
      add_assoc]
    exact congrArg _ (list_sum_map_add (blockContractionCost stageCost) (blockPGCost pgCost) fails)
  have hlen_split : (st.blocks.length : ℝ) = (numSuccessBlocks st.blocks : ℝ) + (M : ℝ) := by
    simpa [numSuccessBlocks, M, numFailedBlocks] using
      list_sum_map_eq_filter_add (·.succeeded) (fun _ : BlockRecord ι ↦ (1 : ℝ)) st.blocks
  have htrain_tot : (st.blocks.map (blockTrainingCost stageCost pgCost)).sum ≤
      ζ * C_sw + C_bad + (M : ℝ) * min B C_sw := by linarith
  have hcert_tot : c_cert * (st.blocks.length : ℝ) ≤
      c_cert * (min (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) + (Q : ℝ) + 1) + (M : ℝ)) := by
    rw [hlen_split]; exact mul_le_mul_of_nonneg_left (add_le_add hsucc_bound le_rfl) hc_cert
  calc budgetedTotalCost stageCost pgCost c_cert st.blocks
      ≤ (Rrep : ℝ) * (st.blocks.map (blockTrainingCost stageCost pgCost)).sum +
          (Rrep : ℝ) * (c_cert * (st.blocks.length : ℝ)) := by rw [← mul_add]; exact hworst_le
    _ ≤ (Rrep : ℝ) * (ζ * C_sw + C_bad + (M : ℝ) * min B C_sw) + (Rrep : ℝ) *
          (c_cert * (min (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) + (Q : ℝ) + 1) + (M : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left htrain_tot (Nat.cast_nonneg Rrep))
          (mul_le_mul_of_nonneg_left hcert_tot (Nat.cast_nonneg Rrep))
    _ = _ := by ring

private lemma exists_failed_block_of_notMem_pool (stageCost : ι → ℕ → ℝ) (B R₀ : ℝ) (K Rrep : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) {ν : ι} (hν₀ : ν ∈ pool₀) :
    ∀ m (hm : m ≤ n),
      let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m hm
      (ν ∉ st.pool → ∃ br' ∈ st.blocks, br'.succeeded = false ∧ br'.oracle = ν) ∧
      (∀ br ∈ st.blocks, ν ∉ br.poolBefore →
        ∃ br' ∈ st.blocks, br'.succeeded = false ∧ br'.oracle = ν ∧ br'.startLevel ≤ br.startLevel)
  | 0, _ => by
      simp only [budgetedRun_zero]
      exact ⟨fun h ↦ absurd hν₀ h, fun _ h ↦ by cases h⟩
  | m + 1, hm => by
      obtain ⟨ih_p, ih_b⟩ := exists_failed_block_of_notMem_pool stageCost B R₀ K Rrep y₀ pool₀ ω
        hν₀ m (Nat.le_of_succ_le hm)
      have hmem := (budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract pgReduce stageCost
        B R₀ K Rrep y₀ pool₀ ω m (Nat.le_of_succ_le hm)).2.1
      set st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m (Nat.le_of_succ_le hm)
      dsimp only; rw [budgetedRun_succ]
      change (ν ∉ (budgetedStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ st _).pool → _) ∧ _
      by_cases hact : st.level < K ∧ st.pool.Nonempty
      · rw [budgetedStep_of_active X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
          K Rrep hact]; dsimp only
        set lam := selectBlockOracle st.pool stageCost st.level hact.2
        set t := planBlockEndpoint st.pool stageCost B K st.level lam
        set out := seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ st.level t
          lam st.point Rrep (ω ⟨m, hm⟩)
        set br₀ : BlockRecord ι := ⟨st.level, t, lam, st.pool, out.trialsUsed, out.succeeded,
          planBlockStopReason st.pool stageCost B K st.level lam⟩
        have hblk : ∀ br ∈ st.blocks ++ [br₀], ν ∉ br.poolBefore →
            ∃ br' ∈ st.blocks ++ [br₀],
              br'.succeeded = false ∧ br'.oracle = ν ∧ br'.startLevel ≤ br.startLevel := by
          intro br hbr hnot
          rcases List.mem_append.mp hbr with hbr | hbr
          · obtain ⟨br', h', hsf, hor, hle⟩ := ih_b br hbr hnot
            exact ⟨br', List.mem_append_left _ h', hsf, hor, hle⟩
          · rw [List.mem_singleton.mp hbr] at hnot ⊢
            obtain ⟨br', h', hsf, hor⟩ := ih_p hnot
            exact ⟨br', List.mem_append_left _ h', hsf, hor, (hmem br' h').2.2.2.2.2.1⟩
        split_ifs with hsucc
        · exact ⟨fun hnot ↦ let ⟨br', h', hsf, hor⟩ := ih_p hnot
            ⟨br', List.mem_append_left _ h', hsf, hor⟩, hblk⟩
        · refine ⟨fun hnot ↦ ?_, hblk⟩
          by_cases heq : ν = lam
          · exact ⟨br₀, List.mem_append_right _ (List.mem_singleton.mpr rfl),
              Bool.eq_false_iff.mpr hsucc, heq.symm⟩
          · obtain ⟨br', h', hsf, hor⟩ := ih_p fun hm' ↦ hnot (Finset.mem_erase.mpr ⟨heq, hm'⟩)
            exact ⟨br', List.mem_append_left _ h', hsf, hor⟩
      · rw [budgetedStep_of_inactive X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
          K Rrep hact]; exact ⟨ih_p, ih_b⟩

/-- At `B = 0` with positive stage costs, pool retention holds on `noFalseEliminationEvent`. -/
theorem poolRetention_of_budget_zero (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (stageCost : ι → ℕ → ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (K Rrep : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} (m : ℕ) (hm : m ≤ n)
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      0 R₀ K Rrep bias admC admPG y₀ pool₀ n)
    (hmonoPG : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admPG R₁ b → admPG R₂ b)
    (hstage_pos : ∀ lam ∈ pool₀, ∀ k < K, 0 < stageCost lam k) :
    ∀ br ∈ (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost 0 R₀ K Rrep
      y₀ pool₀ ω m hm).blocks,
      ∀ k, br.startLevel ≤ k → k < br.endLevel →
        pgAdmissibleOracles pool₀ bias admPG R₀ k ⊆ br.poolBefore := by
  intro br hbr k hsk _ ν hν; obtain ⟨hν₀, hν_adm⟩ := mem_pgAdmissibleOracles.mp hν
  by_contra hnot
  obtain ⟨br', hbr', hsf, hor, hle⟩ := (exists_failed_block_of_notMem_pool X hXne hXclosed hXconv
    μ L f contract pgReduce stageCost 0 R₀ K Rrep y₀ pool₀ ω hν₀ m hm).2 br hbr hnot
  have hb' := (budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract pgReduce stageCost
    0 R₀ K Rrep y₀ pool₀ ω m hm).2.1 br' hbr'
  have hend' : br'.endLevel = br'.startLevel + 1 := hb'.2.2.2.2.2.2.2.2.1.trans
    (planBlock_eq_succ_of_lt_stageCost br'.poolBefore stageCost K br'.startLevel
      (hstage_pos _ (hb'.2.2.2.1 hb'.2.2.1) _ (lt_of_lt_of_le hb'.1 hb'.2.1))).1
  have hadm' : IsBlockAdmissible admC admPG R₀ br'.startLevel br'.endLevel (bias br'.oracle) := by
    rw [isBlockAdmissible_iff, hend']; refine ⟨fun j _ _ ↦ by omega, ?_⟩
    rw [Nat.add_sub_cancel, hor]
    exact hmonoPG _ _ _ (stageRadius_pos hR₀ k) (stageRadius_anti hR₀ (hle.trans hsk)) hν_adm
  exact not_isBlockAdmissible_of_failed_block X hXne hXclosed hXconv μ L f contract pgReduce
    stageCost 0 R₀ K Rrep bias admC admPG y₀ pool₀ hgood m hm br' hbr' hsf hadm'

/-- When every oracle in `pool₀` is PG-admissible for all `k < K`, pool retention holds. -/
theorem poolRetention_of_all_pgAdmissible (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (stageCost : ι → ℕ → ℝ) (B : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (K Rrep : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} (m : ℕ) (hm : m ≤ n)
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ n)
    (hcompat : ∀ R b, 0 < R → admPG R b → admC R b)
    (hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b)
    (hall : ∀ lam ∈ pool₀, ∀ k < K, admPG (stageRadius R₀ k) (bias lam)) :
    ∀ br ∈ (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm).blocks,
      ∀ k, br.startLevel ≤ k → k < br.endLevel →
        pgAdmissibleOracles pool₀ bias admPG R₀ k ⊆ br.poolBefore := by
  have hmem := (budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract pgReduce stageCost
    B R₀ K Rrep y₀ pool₀ ω m hm).2.1
  intro br hbr _ _ _ ν hν; have hν₀ := (mem_pgAdmissibleOracles.mp hν).1
  exact (hmem br hbr).2.2.2.2.1 (mem_pool_of_universal_blockAdmissible X hXne hXclosed hXconv μ L f
    contract pgReduce stageCost B R₀ K Rrep bias admC admPG y₀ pool₀ hgood hν₀
    (fun _ t _ htK ↦ isBlockAdmissible_of_terminal_admPG hR₀ hcompat hmonoC
      (hall ν hν₀ (t - 1) (by omega))) m hm)

/-- Theorem 3, Version A (`Eq. (5.33)`):
under pool retention of `pgAdmissibleOracles` on `noFalseEliminationEvent`, Algorithm 3 satisfies
the cost bound against `C_{\mathrm{sw}}^{\mathrm{PG}}` and `C_{\mathrm{bad}}^{\mathrm{PG}}`. -/
theorem budgeted_cost_le (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop) (stageCost pgCost : ι → ℕ → ℝ)
    {B R₀ ζ c_cert : ℝ} (hB : 0 < B) (hR₀ : 0 < R₀) (hζ : 1 ≤ ζ) (hc_cert : 0 ≤ c_cert)
    (K Rrep : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} (m : ℕ) (hm : m ≤ n)
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ n)
    (hcompat : ∀ R b, 0 < R → admPG R b → admC R b)
    (hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b)
    (hne : ∀ k < K, (pgAdmissibleOracles pool₀ bias admPG R₀ k).Nonempty)
    (hret : ∀ br ∈ (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K
      Rrep y₀ pool₀ ω m hm).blocks,
      ∀ k, br.startLevel ≤ k → k < br.endLevel →
        pgAdmissibleOracles pool₀ bias admPG R₀ k ⊆ br.poolBefore)
    (hstage_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k)
    (hpg_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ pgCost lam k)
    (hpg_le : ∀ lam ∈ pool₀, ∀ k < K, pgCost lam k ≤ ζ * stageCost lam k) :
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm
    let C_sw := pgBenchTotalCost pool₀ bias admPG stageCost R₀ K
    let C_bad := badOracleIdentCost pool₀ bias admPG stageCost pgCost R₀ K
    budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
      (Rrep : ℝ) * (ζ * C_sw + C_bad + (numFailedBlocks st.blocks : ℝ) * min B C_sw) +
        (Rrep : ℝ) * c_cert * (min (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) +
          (numEconSwitchSuccessBlocks st.blocks : ℝ) + 1) + (numFailedBlocks st.blocks : ℝ)) := by
  have hmem := (budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract pgReduce stageCost
    B R₀ K Rrep y₀ pool₀ ω m hm).2.1
  exact budgeted_cost_le_against_benchmark X hXne hXclosed hXconv μ L f contract pgReduce bias
    admC admPG stageCost pgCost (pgBenchStageCost pool₀ bias admPG stageCost R₀) hB hR₀ hζ hc_cert
    K Rrep y₀ pool₀ m hm hgood hcompat hmonoC hstage_nn hpg_nn hpg_le
    (fun k hk ↦ pgBenchStageCost_nonneg fun lam hlam ↦ hstage_nn lam hlam k hk)
    fun br hbr k hk ↦ by
      have hb := hmem br hbr; obtain ⟨hsk, hkt⟩ := Finset.mem_Ico.mp hk
      obtain ⟨ν, hν_adm, hν_eq⟩ := exists_mem_pgAdmissibleOracles_eq (stageCost := stageCost)
        (hne k (lt_of_lt_of_le hkt hb.2.1))
      exact (hb.2.2.2.2.2.2.2.2.2.2.1 k hk ν (hret br hbr k hsk hkt hν_adm)).trans_eq hν_eq

/-- Theorem 3, Version B (unconditional global-benchmark repair):
on `noFalseEliminationEvent`, with zero pool-retention hypothesis and at least one universally
PG-admissible oracle in `pool₀`, Algorithm 3 satisfies the cost bound against
`C_{\mathrm{sw}}^{\mathrm{global}}` and `C_{\mathrm{bad}}^{\mathrm{global}}`. -/
theorem budgeted_cost_le_global (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (stageCost pgCost : ι → ℕ → ℝ) {B R₀ ζ c_cert : ℝ} (hB : 0 < B) (hR₀ : 0 < R₀) (hζ : 1 ≤ ζ)
    (hc_cert : 0 ≤ c_cert) (K Rrep : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} (m : ℕ) (hm : m ≤ n)
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ n)
    (hcompat : ∀ R b, 0 < R → admPG R b → admC R b)
    (hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b)
    (hne : (globalAdmissibleOracles pool₀ bias admPG R₀ K).Nonempty)
    (hstage_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k)
    (hpg_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ pgCost lam k)
    (hpg_le : ∀ lam ∈ pool₀, ∀ k < K, pgCost lam k ≤ ζ * stageCost lam k) :
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm
    let C_sw := globalBenchTotalCost pool₀ bias admPG stageCost R₀ K
    let C_bad := badOracleIdentCostGlobal pool₀ bias admPG stageCost pgCost R₀ K
    budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
      (Rrep : ℝ) * (ζ * C_sw + C_bad + (numFailedBlocks st.blocks : ℝ) * min B C_sw) +
        (Rrep : ℝ) * c_cert * (min (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) +
          (numEconSwitchSuccessBlocks st.blocks : ℝ) + 1) + (numFailedBlocks st.blocks : ℝ)) := by
  have hmem := (budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract pgReduce stageCost
    B R₀ K Rrep y₀ pool₀ ω m hm).2.1
  exact budgeted_cost_le_against_benchmark X hXne hXclosed hXconv μ L f contract pgReduce bias
    admC admPG stageCost pgCost (globalStageCost pool₀ bias admPG stageCost R₀ K) hB hR₀ hζ hc_cert
    K Rrep y₀ pool₀ m hm hgood hcompat hmonoC hstage_nn hpg_nn hpg_le
    (fun k hk ↦ globalStageCost_nonneg fun lam hlam ↦ hstage_nn lam hlam k hk)
    fun br hbr k hk ↦ by
      have hb := hmem br hbr
      obtain ⟨ν, hνg, hν_eq⟩ := exists_mem_globalAdmissibleOracles_eq (stageCost := stageCost)
        (k := k) hne
      obtain ⟨hν₀, hν_adm⟩ := mem_globalAdmissibleOracles.mp hνg
      have hkeep := mem_pool_of_universal_blockAdmissible X hXne hXclosed hXconv μ L f contract
        pgReduce stageCost B R₀ K Rrep bias admC admPG y₀ pool₀ hgood hν₀
        (fun _ t _ htK ↦ isBlockAdmissible_of_terminal_admPG hR₀ hcompat hmonoC
          (hν_adm (t - 1) (by omega))) m hm
      exact (hb.2.2.2.2.2.2.2.2.2.2.1 k hk ν (hb.2.2.2.2.1 hkeep)).trans_eq hν_eq

end BudgetedCostTheory

/-! ### 5. Corollary 2: U-shaped certification-frequency tradeoff -/

/-- `B`-independent cost component `C_{\mathrm{B-independent}}`
(`Eq. (5.38)`). -/
def budgetedBIndependentCost (Rrep : ℕ) (ζ c_cert C_sw C_bad : ℝ) (ell : ℕ) : ℝ :=
  (Rrep : ℝ) * (ζ * C_sw + C_bad) + (Rrep : ℝ) * c_cert * ((ell.choose 2 : ℝ) + (ell : ℝ) + 2)

/-- Definitional unfolding of `budgetedBIndependentCost`. -/
theorem budgetedBIndependentCost_def (Rrep : ℕ) (ζ c_cert C_sw C_bad : ℝ) (ell : ℕ) :
    budgetedBIndependentCost Rrep ζ c_cert C_sw C_bad ell = (Rrep : ℝ) * (ζ * C_sw + C_bad) +
      (Rrep : ℝ) * c_cert * ((ell.choose 2 : ℝ) + (ell : ℝ) + 2) := by rfl

/-- Optimal certification budget `B^* = \sqrt{c_{\mathrm{cert}} C_{\mathrm{sw}} / \ell}`. -/
noncomputable def budgetedOptimalBudget (c_cert C_sw : ℝ) (ell : ℕ) : ℝ :=
  Real.sqrt (c_cert * C_sw / (ell : ℝ))

/-- Definitional unfolding of `budgetedOptimalBudget`. -/
theorem budgetedOptimalBudget_def (c_cert C_sw : ℝ) (ell : ℕ) :
    budgetedOptimalBudget c_cert C_sw ell = Real.sqrt (c_cert * C_sw / (ell : ℝ)) := by rfl

/-- AM-GM lower bound: `2 √(ℓ * c_cert * C_sw) ≤ ℓ * B + c_cert * C_sw / B` for all `B > 0`. -/
theorem budgeted_u_shape_amgm {c_cert C_sw B : ℝ} {ell : ℕ}
    (hc : 0 ≤ c_cert) (hC : 0 ≤ C_sw) (hB : 0 < B) :
    2 * Real.sqrt ((ell : ℝ) * c_cert * C_sw) ≤ (ell : ℝ) * B + c_cert * C_sw / B := by
  have h1 : 0 ≤ (ell : ℝ) * B := by positivity
  have h2 : 0 ≤ c_cert * C_sw / B := by positivity
  have hsq := sq_nonneg (Real.sqrt ((ell : ℝ) * B) - Real.sqrt (c_cert * C_sw / B))
  have hprod : Real.sqrt ((ell : ℝ) * B) * Real.sqrt (c_cert * C_sw / B) =
      Real.sqrt ((ell : ℝ) * c_cert * C_sw) := by
    rw [← Real.sqrt_mul h1]; congr 1; field_simp [hB.ne']
  rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc, hprod] at hsq; linarith

/-- Attainment of the AM-GM minimum at `B = B^* = √(c_cert * C_sw / ℓ)` when `B^* > 0`. -/
theorem budgeted_u_shape_amgm_eq {c_cert C_sw : ℝ} {ell : ℕ}
    (hc : 0 ≤ c_cert) (hC : 0 ≤ C_sw) (hell : 0 < ell)
    (hBstar : 0 < budgetedOptimalBudget c_cert C_sw ell) :
    (ell : ℝ) * budgetedOptimalBudget c_cert C_sw ell +
        c_cert * C_sw / budgetedOptimalBudget c_cert C_sw ell =
      2 * Real.sqrt ((ell : ℝ) * c_cert * C_sw) := by
  set Bstar := budgetedOptimalBudget c_cert C_sw ell
  have hell_pos : (0 : ℝ) < (ell : ℝ) := Nat.cast_pos.mpr hell
  have hBsq : Bstar ^ 2 = c_cert * C_sw / (ell : ℝ) :=
    Real.sq_sqrt (by positivity : 0 ≤ c_cert * C_sw / (ell : ℝ))
  have hterm1 : (ell : ℝ) * Bstar = Real.sqrt ((ell : ℝ) * c_cert * C_sw) := by
    calc (ell : ℝ) * Bstar
        = Real.sqrt ((ell : ℝ) ^ 2) * Real.sqrt (c_cert * C_sw / (ell : ℝ)) := by
            rw [Real.sqrt_sq hell_pos.le]; rfl
      _ = Real.sqrt ((ell : ℝ) ^ 2 * (c_cert * C_sw / (ell : ℝ))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((ell : ℝ) * c_cert * C_sw) := by congr 1; field_simp [hell_pos.ne']
  have hterm2 : c_cert * C_sw / Bstar = (ell : ℝ) * Bstar := by
    rw [div_eq_iff hBstar.ne', show (ell : ℝ) * Bstar * Bstar = (ell : ℝ) * Bstar ^ 2 by ring,
      hBsq]
    field_simp [hell_pos.ne']
  linarith

private lemma u_shape_from_theorem3 {Rrep K M Q ell : ℕ} {ζ c_cert B C_sw C_bad cost : ℝ}
    (hB : 0 < B) (hBC : B ≤ C_sw) (hc : 0 ≤ c_cert) (hM : M ≤ ell) (hQ : Q ≤ ell.choose 2)
    (hthm3 : cost ≤ (Rrep : ℝ) * (ζ * C_sw + C_bad + (M : ℝ) * min B C_sw) +
      (Rrep : ℝ) * c_cert *
        (min (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) + (Q : ℝ) + 1) + (M : ℝ))) :
    cost ≤ budgetedBIndependentCost Rrep ζ c_cert C_sw C_bad ell +
      (Rrep : ℝ) * ((ell : ℝ) * B + c_cert * C_sw / B) := by
  have hceil := (Nat.ceil_lt_add_one (div_nonneg (hB.le.trans hBC) hB.le)).le
  have hM_le : (M : ℝ) ≤ (ell : ℝ) := Nat.cast_le.mpr hM
  have hQ_le : (Q : ℝ) ≤ (ell.choose 2 : ℝ) := Nat.cast_le.mpr hQ
  have hmin_le : min (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) + (Q : ℝ) + 1) + (M : ℝ) ≤
      (ell.choose 2 : ℝ) + (ell : ℝ) + 2 + C_sw / B := by
    have := min_le_right (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) + (Q : ℝ) + 1); linarith
  have hMB : (M : ℝ) * min B C_sw ≤ (ell : ℝ) * B := by
    rw [min_eq_left hBC]; exact mul_le_mul_of_nonneg_right hM_le hB.le
  have hR_nn : 0 ≤ (Rrep : ℝ) := Nat.cast_nonneg Rrep
  have h1 := mul_le_mul_of_nonneg_left
    (show ζ * C_sw + C_bad + (M : ℝ) * min B C_sw ≤ ζ * C_sw + C_bad + (ell : ℝ) * B by linarith)
    hR_nn
  have h2 := mul_le_mul_of_nonneg_left hmin_le (mul_nonneg hR_nn hc)
  have hrhs : (Rrep : ℝ) * (ζ * C_sw + C_bad + (ell : ℝ) * B) +
      (Rrep : ℝ) * c_cert * ((ell.choose 2 : ℝ) + (ell : ℝ) + 2 + C_sw / B) =
      budgetedBIndependentCost Rrep ζ c_cert C_sw C_bad ell +
        (Rrep : ℝ) * ((ell : ℝ) * B + c_cert * C_sw / B) := by
    rw [budgetedBIndependentCost_def]; ring
  linarith

section CorollaryTwo

variable {d : ℕ} {ι : Type*} [DecidableEq ι] {Ωs Ωp : Type u}
  (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty) (hXclosed : IsClosed X)
  (hXconv : Convex ℝ X) (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d))
  (pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d))
  (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop) (stageCost pgCost : ι → ℕ → ℝ) (A B_coeff : ι → ℝ)

/-- Corollary 2, Version A (`Eq. (5.39)`):
under two-piece SGE stage costs and pool retention, for `0 < B ≤ C_{\mathrm{sw}}^{\mathrm{PG}}`,
`\mathrm{Cost}_B ≤ C_{\mathrm{B-independent}} + \mathcal{R}(\ell B + c_{\mathrm{cert}}
C_{\mathrm{sw}}^{\mathrm{PG}} / B)`. -/
theorem budgeted_u_shape_tradeoff {B R₀ ζ c_cert : ℝ} (hB : 0 < B) (hR₀ : 0 < R₀) (hζ : 1 ≤ ζ)
    (hc_cert : 0 ≤ c_cert) (K Rrep : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} (m : ℕ) (hm : m ≤ n)
    (hBC : B ≤ pgBenchTotalCost pool₀ bias admPG stageCost R₀ K)
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ n)
    (hcompat : ∀ R b, 0 < R → admPG R b → admC R b)
    (hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b)
    (hne : ∀ k < K, (pgAdmissibleOracles pool₀ bias admPG R₀ k).Nonempty)
    (hret : ∀ br ∈ (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K
      Rrep y₀ pool₀ ω m hm).blocks,
      ∀ k, br.startLevel ≤ k → k < br.endLevel →
        pgAdmissibleOracles pool₀ bias admPG R₀ k ⊆ br.poolBefore)
    (htwo : ∀ lam ∈ pool₀, ∀ k < K, stageCost lam k = twoPieceCost (A lam) (B_coeff lam) k)
    (hstage_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k)
    (hpg_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ pgCost lam k)
    (hpg_le : ∀ lam ∈ pool₀, ∀ k < K, pgCost lam k ≤ ζ * stageCost lam k) :
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm
    let C_sw := pgBenchTotalCost pool₀ bias admPG stageCost R₀ K
    let C_bad := badOracleIdentCost pool₀ bias admPG stageCost pgCost R₀ K
    budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
      budgetedBIndependentCost Rrep ζ c_cert C_sw C_bad pool₀.card +
        (Rrep : ℝ) * ((pool₀.card : ℝ) * B + c_cert * C_sw / B) :=
  u_shape_from_theorem3 hB hBC hc_cert
    (numFailedBlocks_le_card X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm)
    (economic_switches_le_choose_two X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      A B_coeff B R₀ K Rrep y₀ pool₀ ω m hm htwo)
    (budgeted_cost_le X hXne hXclosed hXconv μ L f contract pgReduce bias admC admPG stageCost
      pgCost hB hR₀ hζ hc_cert K Rrep y₀ pool₀ m hm hgood hcompat hmonoC hne hret hstage_nn hpg_nn
      hpg_le)

/-- Corollary 2, Version A specialization at `B = B^*` whenever
`0 < B^* ≤ C_{\mathrm{sw}}^{\mathrm{PG}}`. -/
theorem budgeted_u_shape_optimal {R₀ ζ c_cert : ℝ} (hR₀ : 0 < R₀) (hζ : 1 ≤ ζ)
    (hc_cert : 0 ≤ c_cert) (K Rrep : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) {pool₀ : Finset ι}
    (hpool₀ : pool₀.Nonempty) {n : ℕ} {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} (m : ℕ)
    (hm : m ≤ n)
    (hBpos : 0 < budgetedOptimalBudget c_cert
      (pgBenchTotalCost pool₀ bias admPG stageCost R₀ K) pool₀.card)
    (hBle : budgetedOptimalBudget c_cert
      (pgBenchTotalCost pool₀ bias admPG stageCost R₀ K) pool₀.card ≤
      pgBenchTotalCost pool₀ bias admPG stageCost R₀ K)
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      (budgetedOptimalBudget c_cert (pgBenchTotalCost pool₀ bias admPG stageCost R₀ K) pool₀.card)
      R₀ K Rrep bias admC admPG y₀ pool₀ n)
    (hcompat : ∀ R b, 0 < R → admPG R b → admC R b)
    (hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b)
    (hne : ∀ k < K, (pgAdmissibleOracles pool₀ bias admPG R₀ k).Nonempty)
    (hret : ∀ br ∈ (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      (budgetedOptimalBudget c_cert (pgBenchTotalCost pool₀ bias admPG stageCost R₀ K) pool₀.card)
      R₀ K Rrep y₀ pool₀ ω m hm).blocks,
      ∀ k, br.startLevel ≤ k → k < br.endLevel →
        pgAdmissibleOracles pool₀ bias admPG R₀ k ⊆ br.poolBefore)
    (htwo : ∀ lam ∈ pool₀, ∀ k < K, stageCost lam k = twoPieceCost (A lam) (B_coeff lam) k)
    (hstage_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k)
    (hpg_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ pgCost lam k)
    (hpg_le : ∀ lam ∈ pool₀, ∀ k < K, pgCost lam k ≤ ζ * stageCost lam k) :
    let C_sw := pgBenchTotalCost pool₀ bias admPG stageCost R₀ K
    let Bstar := budgetedOptimalBudget c_cert C_sw pool₀.card
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost Bstar R₀ K Rrep
      y₀ pool₀ ω m hm
    let C_bad := badOracleIdentCost pool₀ bias admPG stageCost pgCost R₀ K
    budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
      budgetedBIndependentCost Rrep ζ c_cert C_sw C_bad pool₀.card +
        2 * (Rrep : ℝ) * Real.sqrt ((pool₀.card : ℝ) * c_cert * C_sw) := by
  have htr := budgeted_u_shape_tradeoff X hXne hXclosed hXconv μ L f contract pgReduce bias admC
    admPG stageCost pgCost A B_coeff hBpos hR₀ hζ hc_cert K Rrep y₀ pool₀ m hm hBle hgood hcompat
    hmonoC hne hret htwo hstage_nn hpg_nn hpg_le
  have heq := budgeted_u_shape_amgm_eq hc_cert (pgBenchTotalCost_nonneg hstage_nn) hpool₀.card_pos
    hBpos
  dsimp only at htr ⊢; rw [heq] at htr; linarith

/-- Corollary 2, Version B (unconditional global-benchmark repair):
for `0 < B ≤ C_{\mathrm{sw}}^{\mathrm{global}}`, `\mathrm{Cost}_B ≤
C_{\mathrm{B-independent}}^{\mathrm{global}} + \mathcal{R}(\ell B + c_{\mathrm{cert}}
C_{\mathrm{sw}}^{\mathrm{global}} / B)` unconditionally on `noFalseEliminationEvent`. -/
theorem budgeted_u_shape_tradeoff_global {B R₀ ζ c_cert : ℝ} (hB : 0 < B) (hR₀ : 0 < R₀)
    (hζ : 1 ≤ ζ) (hc_cert : 0 ≤ c_cert) (K Rrep : ℕ) (y₀ : EuclideanSpace ℝ (Fin d))
    (pool₀ : Finset ι) {n : ℕ} {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} (m : ℕ) (hm : m ≤ n)
    (hBC : B ≤ globalBenchTotalCost pool₀ bias admPG stageCost R₀ K)
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ n)
    (hcompat : ∀ R b, 0 < R → admPG R b → admC R b)
    (hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b)
    (hne : (globalAdmissibleOracles pool₀ bias admPG R₀ K).Nonempty)
    (htwo : ∀ lam ∈ pool₀, ∀ k < K, stageCost lam k = twoPieceCost (A lam) (B_coeff lam) k)
    (hstage_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k)
    (hpg_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ pgCost lam k)
    (hpg_le : ∀ lam ∈ pool₀, ∀ k < K, pgCost lam k ≤ ζ * stageCost lam k) :
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm
    let C_sw := globalBenchTotalCost pool₀ bias admPG stageCost R₀ K
    let C_bad := badOracleIdentCostGlobal pool₀ bias admPG stageCost pgCost R₀ K
    budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
      budgetedBIndependentCost Rrep ζ c_cert C_sw C_bad pool₀.card +
        (Rrep : ℝ) * ((pool₀.card : ℝ) * B + c_cert * C_sw / B) :=
  u_shape_from_theorem3 hB hBC hc_cert
    (numFailedBlocks_le_card X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm)
    (economic_switches_le_choose_two X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      A B_coeff B R₀ K Rrep y₀ pool₀ ω m hm htwo)
    (budgeted_cost_le_global X hXne hXclosed hXconv μ L f contract pgReduce bias admC admPG
      stageCost pgCost hB hR₀ hζ hc_cert K Rrep y₀ pool₀ m hm hgood hcompat hmonoC hne hstage_nn
      hpg_nn hpg_le)

/-- Corollary 2, Version B specialization at `B = B^*` unconditionally on
`noFalseEliminationEvent` whenever `0 < B^* ≤ C_{\mathrm{sw}}^{\mathrm{global}}`. -/
theorem budgeted_u_shape_optimal_global {R₀ ζ c_cert : ℝ} (hR₀ : 0 < R₀) (hζ : 1 ≤ ζ)
    (hc_cert : 0 ≤ c_cert) (K Rrep : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) {pool₀ : Finset ι}
    {n : ℕ} {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} (m : ℕ) (hm : m ≤ n)
    (hBpos : 0 < budgetedOptimalBudget c_cert
      (globalBenchTotalCost pool₀ bias admPG stageCost R₀ K) pool₀.card)
    (hBle : budgetedOptimalBudget c_cert
      (globalBenchTotalCost pool₀ bias admPG stageCost R₀ K) pool₀.card ≤
      globalBenchTotalCost pool₀ bias admPG stageCost R₀ K)
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      (budgetedOptimalBudget c_cert
        (globalBenchTotalCost pool₀ bias admPG stageCost R₀ K) pool₀.card)
      R₀ K Rrep bias admC admPG y₀ pool₀ n)
    (hcompat : ∀ R b, 0 < R → admPG R b → admC R b)
    (hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b)
    (hne : (globalAdmissibleOracles pool₀ bias admPG R₀ K).Nonempty)
    (htwo : ∀ lam ∈ pool₀, ∀ k < K, stageCost lam k = twoPieceCost (A lam) (B_coeff lam) k)
    (hstage_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k)
    (hpg_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ pgCost lam k)
    (hpg_le : ∀ lam ∈ pool₀, ∀ k < K, pgCost lam k ≤ ζ * stageCost lam k) :
    let C_sw := globalBenchTotalCost pool₀ bias admPG stageCost R₀ K
    let Bstar := budgetedOptimalBudget c_cert C_sw pool₀.card
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost Bstar R₀ K Rrep
      y₀ pool₀ ω m hm
    let C_bad := badOracleIdentCostGlobal pool₀ bias admPG stageCost pgCost R₀ K
    budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
      budgetedBIndependentCost Rrep ζ c_cert C_sw C_bad pool₀.card +
        2 * (Rrep : ℝ) * Real.sqrt ((pool₀.card : ℝ) * c_cert * C_sw) := by
  obtain ⟨ν₀, hν₀⟩ := hne
  have hpool₀ : pool₀.Nonempty := ⟨ν₀, (mem_globalAdmissibleOracles.mp hν₀).1⟩
  have htr := budgeted_u_shape_tradeoff_global X hXne hXclosed hXconv μ L f contract pgReduce bias
    admC admPG stageCost pgCost A B_coeff hBpos hR₀ hζ hc_cert K Rrep y₀ pool₀ m hm hBle hgood
    hcompat hmonoC ⟨ν₀, hν₀⟩ htwo hstage_nn hpg_nn hpg_le
  have heq := budgeted_u_shape_amgm_eq hc_cert (globalBenchTotalCost_nonneg hstage_nn)
    hpool₀.card_pos hBpos
  dsimp only at htr ⊢; rw [heq] at htr; linarith

end CorollaryTwo

end Papers.arxiv_2610_21139
