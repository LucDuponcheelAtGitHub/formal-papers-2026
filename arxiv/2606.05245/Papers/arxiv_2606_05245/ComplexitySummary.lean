module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack as
   Optimal Memory for Rate-Independent Sequence Models: Information-Theoretic Foundations and
   Online Complexity", arXiv:2606.05245 (v2), https://arxiv.org/abs/2606.05245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_05245.ArrayAndBinarySearch
public import Papers.arxiv_2606_05245.FingerTreeUpdate

/-!
# Three-Level Complexity Summary and Intended-Domain Witness

This module formalizes Section 7.4 (lines 1448–1542, including Table 2 `\label{tab:summary}`,
lines 1482–1501) of `preisach_unified_NN.tex`
(`arXiv:2606.05245v2`, Piotr Frydrych, *The Extremum Stack as Optimal Memory for Rate-Independent
Sequence Models: Information-Theoretic Foundations and Online Complexity*), unifying all three
compact $\mathcal{R}$-minimal algorithmic representations from Sections 7.1–7.3 (Theorem 7.4,
Theorem 7.8, Theorem 7.11) over canonical `PaperLib` carriers, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_05245.level1ArrayTruncMemoryOps`,
  `Papers.arxiv_2606_05245.level2BinarySearchOps`,
  `Papers.arxiv_2606_05245.level3FingerTreeOps`: per-step memory operation counts across the
  three levels of Table 2.
- `Papers.arxiv_2606_05245.total_fingerTreeStepOps_le`,
  `Papers.arxiv_2606_05245.total_fingerTreeStepOps_le_nlogn`: cumulative $O(n \log k)$ /
  $O(n \log n)$ visit bounds over arbitrary `n`-step trajectories in any linearly ordered domain
  `α`.
- `Papers.arxiv_2606_05245.threeLevel_complexity_picture`: unified theorem formalizing Table 2
  (`\label{tab:summary}`, lines 1472–1501) simultaneously for `ArrayTruncStack` (Level 1),
  `binSearchAlgo L` (Level 2), and `fingerTreeAlgo L` (Level 3) on arbitrary histories
  `w : NonemptyWord (PreisachGrid L)` and updates `u : PreisachGrid L`.
- `Papers.arxiv_2606_05245.threeLevel_adversarial_separation`,
  `Papers.arxiv_2606_05245.threeLevel_adversarial_separation_of_orderEmbedding`: exact
  quantitative separation on Theorem 7.4's global-wipe adversarial sequence over $\mathcal{G}_L$
  and over any totally ordered value domain $\alpha$ witnessing $|\alpha| \ge n + 1$ via
  `e : Fin (n + 1) ↪o α`.
- `Papers.arxiv_2606_05245.benchmarkPairsL8`, `Papers.arxiv_2606_05245.benchmarkStackL8`,
  `Papers.arxiv_2606_05245.benchmarkWordL8`,
  `Papers.arxiv_2606_05245.intendedDomain_witness_L8`: non-degenerate 3-loop hysteresis witness
  on the discrete grid $\mathcal{G}_8$ ($\Delta = 1/8$) exercised across all three representations.

## Source correspondence

Corresponds to `preisach_unified_NN.tex`, Section 7.4
(lines 1448–1542) and Table 2 (`\label{tab:summary}`, lines 1482–1501), referencing Theorem 7.4,
Theorem 7.8, and
Theorem 7.11:
- Table 2 Row 1 (`Array (truncation)`, line 1494): `level1ArrayTruncMemoryOps`, `ArrayTruncStack`,
  `total_stepOps_trajectory_le_two_mul`, `canonicalOnlineAlgo`, `canonicalOnlineAlgoGeneral`.
- Table 2 Row 2 (`Binary search (array)`, lines 1495–1496): `level2BinarySearchOps`,
  `binSearchAlgo`, `binSearchAlgoGeneral`, `binarySearch_complexity_theorem`,
  `binarySearch_complexity_theorem_general`.
- Table 2 Row 3 (`Finger tree (new)`, lines 1497–1498): `level3FingerTreeOps`, `fingerTreeAlgo`,
  `fingerTreeAlgoGeneral`, `fingerTree_exact_worstCase`, `fingerTree_exact_worstCase_general`,
  `total_fingerTreeStepOps_le`, `total_fingerTreeStepOps_le_nlogn`.
- Unified Section 7.4 comparison and witnesses: `threeLevel_complexity_picture`,
  `threeLevel_complexity_picture_general`, `threeLevel_adversarial_separation`,
  `threeLevel_adversarial_separation_of_orderEmbedding`, `intendedDomain_witness_L8`.

## Formalization notes

None in Section 7.4 (Table 2 `\label{tab:summary}`, lines 1448–1542).
-/

public section

namespace Papers.arxiv_2606_05245

open Data Dynamics

section ThreeLevelSummary

/-- Level 1 (Table 2, line 1494): word-RAM pointer truncation updates the
stack length register in `ramTruncationPointerOps = 1` memory operation ($O(1)$). -/
def level1ArrayTruncMemoryOps : ℕ :=
  ramTruncationPointerOps

/-- Definitional expansion of `level1ArrayTruncMemoryOps`. -/
theorem level1ArrayTruncMemoryOps_def :
    level1ArrayTruncMemoryOps = ramTruncationPointerOps := by
  unfold level1ArrayTruncMemoryOps
  rfl

/-- `level1ArrayTruncMemoryOps` equals `1`. -/
@[simp, grind =]
theorem level1ArrayTruncMemoryOps_eq_one : level1ArrayTruncMemoryOps = 1 :=
  ramTruncationPointerOps_def

/-- Level 2 (Table 2, lines 1495–1496): random-access binary search followed
by explicit suffix truncation on `binSearchRun w` at input `u` uses
`binSearchStepCost (binSearchRun w) u` comparisons and deletions ($O(\log k + d)$). -/
def level2BinarySearchOps {α : Type*} [LinearOrder α] (w : NonemptyWord α) (u : α) : ℕ :=
  binSearchStepCost (binSearchRun w) u

/-- Definitional expansion of `level2BinarySearchOps`. -/
theorem level2BinarySearchOps_def {α : Type*} [LinearOrder α] (w : NonemptyWord α) (u : α) :
    level2BinarySearchOps w u = binSearchStepCost (binSearchRun w) u := by
  unfold level2BinarySearchOps
  rfl

/-- Level 3 (Table 2, lines 1497–1498): exact 2-3 finger-tree update on
`fingerTreeRun w` at input `u` uses `fingerTreeStepOps (fingerTreeRun w) u` structural node
visits ($O(\log k)$). -/
def level3FingerTreeOps {α : Type*} [LinearOrder α] (w : NonemptyWord α) (u : α) : ℕ :=
  fingerTreeStepOps (fingerTreeRun w) u

/-- Definitional expansion of `level3FingerTreeOps`. -/
theorem level3FingerTreeOps_def {α : Type*} [LinearOrder α] (w : NonemptyWord α) (u : α) :
    level3FingerTreeOps w u = fingerTreeStepOps (fingerTreeRun w) u := by
  unfold level3FingerTreeOps
  rfl

/-- Cumulative structural node visits for `fingerTreeAlgo` / `fingerTreeAlgoGeneral` over `n`
online steps on any trajectory `u : Fin (n + 1) → α` in any linearly ordered domain `α` are at
most `n * (10 * Nat.clog 2 (n / 2 + 2) + 6)` ($O(n \log n)$ / $O(\log k)$ per step). -/
theorem total_fingerTreeStepOps_le {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) :
    (∑ t : Fin n,
      level3FingerTreeOps ((NonemptyWord.ofFn u).«prefix» t.castSucc.val) (u t.succ)) ≤
      n * (10 * Nat.clog 2 (n / 2 + 2) + 6) := by
  calc
    (∑ t : Fin n,
        level3FingerTreeOps ((NonemptyWord.ofFn u).«prefix» t.castSucc.val) (u t.succ)) ≤
        ∑ _t : Fin n, (10 * Nat.clog 2 (n / 2 + 2) + 6) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [level3FingerTreeOps_def]
      have hstep := fingerTree_stepOps_le_clog_length
        ((NonemptyWord.ofFn u).«prefix» t.castSucc.val) (u t.succ)
      have hlen := length_extremumStackTrajectory_le u t.castSucc
      rw [← extremumStack_prefix_ofFn] at hlen
      have ht_le : t.castSucc.val ≤ n := by omega
      have hclog : Nat.clog 2 ((extremumStack ((NonemptyWord.ofFn u).«prefix»
          t.castSucc.val)).length + 1) ≤ Nat.clog 2 (n / 2 + 2) :=
        Nat.clog_mono_right 2 (by omega)
      omega
    _ = n * (10 * Nat.clog 2 (n / 2 + 2) + 6) := by simp

/-- Coarse $O(n \log n)$ cumulative structural visit bound for `fingerTreeAlgo` /
`fingerTreeAlgoGeneral` over any linearly ordered domain `α` (Table 2,
line 1498): `total ≤ n * (10 * Nat.clog 2 (n + 1) + 6)`. -/
theorem total_fingerTreeStepOps_le_nlogn {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) :
    (∑ t : Fin n,
      level3FingerTreeOps ((NonemptyWord.ofFn u).«prefix» t.castSucc.val) (u t.succ)) ≤
      n * (10 * Nat.clog 2 (n + 1) + 6) := by
  cases n with
  | zero => simp
  | succ m =>
    have hbase := total_fingerTreeStepOps_le u
    have hlog : Nat.clog 2 ((m + 1) / 2 + 2) ≤ Nat.clog 2 (m + 1 + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hmul := Nat.mul_le_mul_left (m + 1) (by omega :
      10 * Nat.clog 2 ((m + 1) / 2 + 2) + 6 ≤ 10 * Nat.clog 2 (m + 1 + 1) + 6)
    exact hbase.trans hmul

/-- Unified three-level complexity theorem (Section 7.4, Table 2,
lines 1448–1542; Theorems 7.4, 7.8, and 7.11): for every grid resolution `L : ℕ`, input history
`w : NonemptyWord (PreisachGrid L)` with stack depth `k = (extremumStack w).length`, and update
sample `u : PreisachGrid L`:
1. **Model-independent output changes**: every `A : DeterministicOnlineCompactRepr L` (including
   `canonicalOnlineAlgo L`, `binSearchAlgo L`, and `fingerTreeAlgo L`) incurs identical
   deactivated pairs `stackDeactivatedPairs (extremumStack w) u` and output changes
   `stackOutputChangeCost (extremumStack w) u`.
2. **Level 1 (`ArrayTruncStack` + `canonicalOnlineAlgo L`)**: pointer truncation takes
   `level1ArrayTruncMemoryOps = 1` memory operation ($O(1)$), yields `survivingPrefix`, and has
   cumulative push/pop work `≤ 2 * n` ($O(1)$ amortized) over any `n` steps.
3. **Level 2 (`binSearchAlgo L`)**: binary search detects `domBoundary` in
   `≤ Nat.clog 2 (k + 1)` comparisons, incurs `level2BinarySearchOps w u ≤ Nat.clog 2 (k + 1) +
   binSearchDelCost ((binSearchAlgo L).run w) u` ($O(\log k + d)$) with deletion count `≤ k`
   (`≤ n` total), and cumulative work `≤ n * Nat.clog 2 (n + 1) + n` ($O(n \log n)$).
4. **Level 3 (`fingerTreeAlgo L`)**: exact 2-3 finger-tree update achieves
   `level3FingerTreeOps w u ≤ 10 * Nat.clog 2 (k + 1) + 6` structural visits ($O(\log k)$),
   node space `≤ 2 * k` ($O(k)$), exact stack list `(extremumStack w).pairs`, `deadCount = 0`, and
   exact $\mathcal{R}$-minimality. -/
theorem threeLevel_complexity_picture (L : ℕ) (w : NonemptyWord (PreisachGrid L))
    (u : PreisachGrid L) :
    let k := (extremumStack w).length
    let arrTrunc := ArrayTruncStack.ofList (extremumStack w).pairs
    (∀ A : DeterministicOnlineCompactRepr L,
      A.deadCount (A.run w) = 0 ∧
      deactivatedPairs A w u = stackDeactivatedPairs (extremumStack w) u ∧
      onlineOutputChangeCost A w u = stackOutputChangeCost (extremumStack w) u) ∧
    (level1ArrayTruncMemoryOps = 1 ∧
      (arrTrunc.truncateDom u).activeSlice = survivingPrefix (extremumStack w).pairs u ∧
      ∀ (n : ℕ) (v : Fin (n + 1) → PreisachGrid L),
        (∑ t : Fin n, (extremumStackTrajectory v t.castSucc).stepOps (v t.succ)) ≤ 2 * n) ∧
    (arrayBinarySearchDom ((binSearchAlgo L).run w) u = domBoundary (extremumStack w).pairs u ∧
      level2BinarySearchOps w u ≤
        Nat.clog 2 (k + 1) + binSearchDelCost ((binSearchAlgo L).run w) u ∧
      binSearchDelCost ((binSearchAlgo L).run w) u ≤ k ∧
      IsRMinimalRepr L (fun z ↦ ((binSearchAlgo L).run z).toList) (encodeGridPairList L) ∧
      ∀ (n : ℕ) (v : Fin (n + 1) → PreisachGrid L),
        (∑ t : Fin n,
          binSearchStepCost
            ((binSearchAlgo L).run ((NonemptyWord.ofFn v).«prefix» t.castSucc.val))
            (v t.succ)) ≤ n * Nat.clog 2 (n + 1) + n) ∧
    (level3FingerTreeOps w u ≤ 10 * Nat.clog 2 (k + 1) + 6 ∧
      ((fingerTreeAlgo L).run w).toList = (extremumStack w).pairs ∧
      ((fingerTreeAlgo L).run w).nodeCount ≤ 2 * k ∧
      ((fingerTreeAlgo L).run w).IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary ((fingerTreeAlgo L).run w) ∧
      IsRMinimalRepr L (fun z ↦ ((fingerTreeAlgo L).run z).toList) (encodeGridPairList L) ∧
      ∀ (n : ℕ) (v : Fin (n + 1) → PreisachGrid L),
        (∑ t : Fin n,
          level3FingerTreeOps ((NonemptyWord.ofFn v).«prefix» t.castSucc.val) (v t.succ)) ≤
          n * (10 * Nat.clog 2 (n + 1) + 6)) := by
  intro k arrTrunc
  have hbs := binarySearch_complexity_theorem L
  have hft := fingerTree_exact_worstCase L
  refine ⟨fun A ↦ ?_, ?_, ?_, ?_⟩
  · have hoc := onlineOutputChangeCost_eq_canonical A w u
    exact ⟨A.deadCount_run_eq_zero w, hoc.1, hoc.2.2⟩
  · refine ⟨level1ArrayTruncMemoryOps_eq_one, ?_, fun _ v ↦ total_stepOps_trajectory_le_two_mul v⟩
    simpa [arrTrunc] using arrTrunc.activeSlice_truncateDom u
  · have hw := (hbs.1 w).2.2 u
    refine ⟨hw.1, ?_, hw.2.2.2.1, ?_, fun n v ↦ (hbs.2 n v).2⟩
    · simpa [level2BinarySearchOps_def, binSearchAlgo_run_eq] using hw.2.2.2.2
    · refine ⟨⟨id, Computable.id, fun z ↦ ?_⟩, ⟨0, fun z ↦ ?_⟩⟩
      · rw [id_eq, binSearchAlgo_run_eq, binSearchRun_toList, encodeGridStack_def]
      · rw [binSearchAlgo_run_eq, binSearchRun_toList, encodeGridStack_def]
        exact Nat.le_refl _
  · have hfw := (hft.2 w).2.2
    refine ⟨?_, hfw.1, hfw.2.2.2.1, hfw.2.1, hfw.2.2.1, hft.1, fun _ v ↦
      total_fingerTreeStepOps_le_nlogn v⟩
    simpa only [level3FingerTreeOps_def, fingerTreeAlgo_run_eq] using (hfw.2.2.2.2 u).1

/-- General-domain unified three-level complexity theorem (Section 7.4, Table 2, lines
1448–1542) over an arbitrary linearly ordered value domain
`α : Type*`: combines model-independent output-change counts (`algoOutputChangeCost`), Level 1
(`ArrayTruncStack`, `Dynamics.sum_stepOps_trajectory_le_two_mul`),
Level 2 (`binSearchAlgoGeneral`), and Level 3 (`fingerTreeAlgoGeneral` /
`total_fingerTreeStepOps_le_nlogn`). -/
theorem threeLevel_complexity_picture_general {α : Type*} [LinearOrder α] (w : NonemptyWord α)
    (u : α) :
    let k := (extremumStack w).length
    let arrTrunc := ArrayTruncStack.ofList (extremumStack w).pairs
    (∀ A : OnlineCompactAlgo α,
      A.deadCount (A.run w) = 0 ∧
      algoDeactivatedPairs A w u = stackDeactivatedPairs (extremumStack w) u ∧
      algoOutputChangeCost A w u = stackOutputChangeCost (extremumStack w) u) ∧
    (level1ArrayTruncMemoryOps = 1 ∧
      (arrTrunc.truncateDom u).activeSlice = survivingPrefix (extremumStack w).pairs u ∧
      ∀ (n : ℕ) (v : Fin (n + 1) → α),
        (∑ t : Fin n, (extremumStackTrajectory v t.castSucc).stepOps (v t.succ)) ≤ 2 * n) ∧
    (arrayBinarySearchDom ((binSearchAlgoGeneral α).run w) u =
        domBoundary (extremumStack w).pairs u ∧
      level2BinarySearchOps w u ≤
        Nat.clog 2 (k + 1) + binSearchDelCost ((binSearchAlgoGeneral α).run w) u ∧
      binSearchDelCost ((binSearchAlgoGeneral α).run w) u ≤ k ∧
      ∀ (n : ℕ) (v : Fin (n + 1) → α),
        (∑ t : Fin n,
          binSearchStepCost
            ((binSearchAlgoGeneral α).run ((NonemptyWord.ofFn v).«prefix» t.castSucc.val))
            (v t.succ)) ≤ n * Nat.clog 2 (n + 1) + n) ∧
    (level3FingerTreeOps w u ≤ 10 * Nat.clog 2 (k + 1) + 6 ∧
      ((fingerTreeAlgoGeneral α).run w).toList = (extremumStack w).pairs ∧
      ((fingerTreeAlgoGeneral α).run w).nodeCount ≤ 2 * k ∧
      ((fingerTreeAlgoGeneral α).run w).IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary ((fingerTreeAlgoGeneral α).run w) ∧
      ∀ (n : ℕ) (v : Fin (n + 1) → α),
        (∑ t : Fin n,
          level3FingerTreeOps ((NonemptyWord.ofFn v).«prefix» t.castSucc.val) (v t.succ)) ≤
          n * (10 * Nat.clog 2 (n + 1) + 6)) := by
  intro k arrTrunc
  have hbs := binarySearch_complexity_theorem_general α
  have hft := fingerTree_exact_worstCase_general α w
  refine ⟨fun A ↦ ?_, ?_, ?_, ?_⟩
  · have hoc := algoOutputChangeCost_eq_canonical A w u
    exact ⟨A.deadCount_run_eq_zero w, hoc.1, hoc.2.2⟩
  · refine ⟨level1ArrayTruncMemoryOps_eq_one, ?_,
      fun _ v ↦ Dynamics.sum_stepOps_trajectory_le_two_mul v⟩
    simpa [arrTrunc] using arrTrunc.activeSlice_truncateDom u
  · have hw := (hbs.1 w).2.2 u
    refine ⟨hw.1, ?_, hw.2.2.2.1, fun n v ↦ (hbs.2 n v).2⟩
    simpa [level2BinarySearchOps_def, binSearchAlgoGeneral_run_eq] using hw.2.2.2.2
  · refine ⟨?_, hft.2.2.1, hft.2.2.2.2.2.1, hft.2.2.2.1, hft.2.2.2.2.1, fun _ v ↦
      total_fingerTreeStepOps_le_nlogn v⟩
    simpa only [level3FingerTreeOps_def, fingerTreeAlgoGeneral_run_eq] using
      (hft.2.2.2.2.2.2 u).1

/-- Adversarial three-level separation theorem (Section 7.4, Table 2,
lines 1472–1501): on Theorem 7.4's adversarial prefix
`w = adversarialPrefixWord L k hk_pos hk` ($0 < k$, $2k \le L$) and global-wipe input
`u = PreisachGrid.one L`:
- every compact algorithm `A` suffers `k` deactivated pairs and `k + 1` output changes;
- Level 1 (`ArrayTruncStack`) performs `1` pointer update (`topLen = 0`);
- Level 2 (`binSearchAlgo L`) finds boundary `0` in $O(\log k)$ comparisons (Theorem 7.8) but
  still pays `k ≤ level2BinarySearchOps w u ≤ Nat.clog 2 (k + 1) + k` ($\Theta(k)$);
- Level 3 (`fingerTreeAlgo L`) maintains exact stack state and reduces worst-case tree visits
  (Theorem 7.11) to `level3FingerTreeOps w u ≤ 10 * Nat.clog 2 (k + 1) + 6` ($O(\log k)$). -/
theorem threeLevel_adversarial_separation {L k : ℕ} (hk_pos : 0 < k) (hk : 2 * k ≤ L) :
    let w := adversarialPrefixWord L k hk_pos hk
    let u := PreisachGrid.one L
    let arrTrunc := ArrayTruncStack.ofList (extremumStack w).pairs
    (∀ A : DeterministicOnlineCompactRepr L,
      (deactivatedPairs A w u).card = k ∧
      onlineOutputChangeCost A w u = k + 1) ∧
    (level1ArrayTruncMemoryOps = 1 ∧ (arrTrunc.truncateDom u).topLen = 0) ∧
    (arrayBinarySearchDom ((binSearchAlgo L).run w) u = 0 ∧
      binSearchDelCost ((binSearchAlgo L).run w) u = k ∧
      k ≤ level2BinarySearchOps w u ∧
      level2BinarySearchOps w u ≤ Nat.clog 2 (k + 1) + k) ∧
    (wipedPairCount ((fingerTreeAlgo L).run w).toList u = k ∧
      (ftreeSplitDom ((fingerTreeAlgo L).run w) u).size = 0 ∧
      level3FingerTreeOps w u ≤ 10 * Nat.clog 2 (k + 1) + 6) := by
  intro w u arrTrunc
  have hstack : extremumStack w = adversarialExtremumStack L k hk_pos hk :=
    extremumStack_adversarialPrefixWord L k hk_pos hk
  have hlt : ∀ p ∈ (extremumStack w).pairs, p.1 < u := by
    rw [hstack, pairs_adversarialExtremumStack]
    exact fun p hp ↦ (adversarialPairs_strict_lt_one hk p hp).2
  have hbs := binSearchStepCost_adversarial hk_pos hk
  have hft := fingerTree_globalWipe_le_clog w hlt
  have hram := ramTruncation_vs_outputChangeCost hk_pos hk (canonicalOnlineAlgo L)
  have hlen : (extremumStack w).length = k := by
    rw [hstack, length_adversarialExtremumStack]
  refine ⟨fun A ↦ ?_, ⟨level1ArrayTruncMemoryOps_eq_one, hram.2.1⟩, ?_, ?_⟩
  · have hoc := outputChange_lower_bound hk_pos hk A
    exact ⟨hoc.2.2.2.1, hoc.2.2.2.2.2⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [binSearchAlgo_run_eq]; exact hbs.1
    · rw [binSearchAlgo_run_eq]; exact hbs.2.1
    · rw [level2BinarySearchOps_def]; exact hbs.2.2.1
    · rw [level2BinarySearchOps_def]; exact hbs.2.2.2
  · rw [hlen] at hft
    rw [fingerTreeAlgo_run_eq, level3FingerTreeOps_def]
    exact ⟨hft.1, hft.2.2.1, hft.2.2.2⟩

private def gridToFinOrderEmbCs (n : ℕ) : PreisachGrid n ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (PreisachGrid.equivFin n) fun a b hab ↦ by
    change (PreisachGrid.equivFin n a).val < (PreisachGrid.equivFin n b).val
    rw [PreisachGrid.equivFin_apply_val, PreisachGrid.equivFin_apply_val,
      ← PreisachGrid.lt_iff_index_lt]
    exact hab

private lemma extremumStack_cons_head_cs {β : Type*} [LinearOrder β] (w : NonemptyWord β) :
    extremumStack (NonemptyWord.cons (w.toList.head w.nonempty) w) = extremumStack w := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons a tl =>
    rw [extremumStack_eq_foldl, extremumStack_eq_foldl]
    simp [ExtremumStack.step_of_eq (ExtremumStack.currentLevel_singleton a).symm]

/-- General-domain adversarial three-level separation theorem (Section 7.4, Table 2, lines
1472–1501) via an order embedding `e : Fin (n + 1) ↪o α`
witnessing $|\alpha| \ge n + 1$ (Theorem 7.4, Theorem 7.8, Theorem 7.11): for every linearly ordered
value domain `α` and horizon `n ≥ 2`, there exist `w : NonemptyWord α` (`w.length = n - 1`) and
`uLast : α` separating Level 1 ($O(1)$ pointer update), Level 2 ($\Theta(k)$ binary-search
deletions), Level 3 ($O(\log k)$ finger-tree visits), and the $\Omega(k)$ output-change lower
bound across every `A : OnlineCompactAlgo α`. -/
theorem threeLevel_adversarial_separation_of_orderEmbedding {α : Type*} [LinearOrder α] {n : ℕ}
    (hn : 2 ≤ n) (e : Fin (n + 1) ↪o α) :
    ∃ (w : NonemptyWord α) (uLast : α),
      let k := if n = 2 then 1 else (n - 1) / 2
      let arrTrunc := ArrayTruncStack.ofList (extremumStack w).pairs
      w.length = n - 1 ∧
      (extremumStack w).length = k ∧
      (∀ A : OnlineCompactAlgo α,
        (algoDeactivatedPairs A w uLast).card = k ∧
        algoOutputChangeCost A w uLast = k + 1) ∧
      (level1ArrayTruncMemoryOps = 1 ∧ (arrTrunc.truncateDom uLast).topLen = 0) ∧
      (arrayBinarySearchDom ((binSearchAlgoGeneral α).run w) uLast = 0 ∧
        binSearchDelCost ((binSearchAlgoGeneral α).run w) uLast = k ∧
        k ≤ level2BinarySearchOps w uLast ∧
        level2BinarySearchOps w uLast ≤ Nat.clog 2 (k + 1) + k) ∧
      (wipedPairCount ((fingerTreeAlgoGeneral α).run w).toList uLast = k ∧
        (ftreeSplitDom ((fingerTreeAlgoGeneral α).run w) uLast).size = 0 ∧
        level3FingerTreeOps w uLast ≤ 10 * Nat.clog 2 (k + 1) + 6) := by
  obtain ⟨w0, u0Last, hw0_len, hstack0_len, hlt0⟩ :
      ∃ (w0 : NonemptyWord (PreisachGrid n)) (u0Last : PreisachGrid n),
        w0.length = n - 1 ∧
        (extremumStack w0).length = (if n = 2 then 1 else (n - 1) / 2) ∧
        ∀ p ∈ (extremumStack w0).pairs, p.1 < u0Last := by
    by_cases hn2 : n = 2
    · subst hn2
      refine ⟨NonemptyWord.singleton (PreisachGrid.zero 2), PreisachGrid.one 2, rfl, by simp, ?_⟩
      intro p hp
      rw [extremumStack_singleton, ExtremumStack.pairs_singleton, List.mem_singleton] at hp
      subst hp
      rw [PreisachGrid.lt_iff_index_lt, PreisachGrid.index_zero, PreisachGrid.index_one]
      omega
    · let k : ℕ := (n - 1) / 2
      have hk_pos : 0 < k := by omega
      have hk_le : 2 * k ≤ n := by omega
      let wbase := adversarialPrefixWord n k hk_pos hk_le
      have hwbase_len : wbase.length = 2 * k := length_adversarialPrefixWord n k hk_pos hk_le
      have hstack_base : extremumStack wbase = adversarialExtremumStack n k hk_pos hk_le :=
        extremumStack_adversarialPrefixWord n k hk_pos hk_le
      let w0 := if 2 * k = n - 1 then wbase else
        NonemptyWord.cons (wbase.toList.head wbase.nonempty) wbase
      have hst : extremumStack w0 = adversarialExtremumStack n k hk_pos hk_le := by
        dsimp [w0]
        split_ifs
        · exact hstack_base
        · rw [extremumStack_cons_head_cs, hstack_base]
      refine ⟨w0, PreisachGrid.one n, ?_, ?_, ?_⟩
      · dsimp [w0]; split_ifs <;> simp [hwbase_len] <;> omega
      · simp [hn2, hst, k]
      · rw [hst, pairs_adversarialExtremumStack]
        exact fun p hp ↦ (adversarialPairs_strict_lt_one hk_le p hp).2
  let emb : PreisachGrid n ↪o α := (gridToFinOrderEmbCs n).trans e
  let w : NonemptyWord α := w0.map emb
  let uLast : α := emb u0Last
  have hw_len : w.length = n - 1 := by rw [NonemptyWord.length_map, hw0_len]
  have hlen : (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) := by
    rw [← mapOrderEmbedding_extremumStack emb w0, ExtremumStack.length_mapOrderEmbedding,
      hstack0_len]
  have hlt : ∀ p ∈ (extremumStack w).pairs, p.1 < uLast := by
    intro p hp
    rw [← mapOrderEmbedding_extremumStack emb w0, ExtremumStack.pairs_mapOrderEmbedding,
      List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact emb.lt_iff_lt.mpr (hlt0 q hq)
  have hdom : domBoundary (extremumStack w).pairs uLast = 0 :=
    (domBoundary_eq_zero_of_forall_lt hlt).1
  have hcur : (extremumStack w).currentLevel < uLast :=
    (extremumStack w).currentLevel_le_topMax.trans_lt
      (hlt _ (List.getLast_mem (extremumStack w).nonempty))
  have hdel : binSearchDelCost ((binSearchAlgoGeneral α).run w) uLast =
      (if n = 2 then 1 else (n - 1) / 2) := by
    rw [binSearchAlgoGeneral_run_eq,
      binSearchDelCost_eq_stackDeactivated_of_gt (binSearchRun_toList w) hcur,
      (stackOutputChange_of_forall_lt (extremumStack w) hlt).1, hlen]
  have hft := fingerTree_globalWipe_le_clog w hlt
  rw [hlen] at hft
  refine ⟨w, uLast, hw_len, hlen, fun A ↦ ?_, ⟨level1ArrayTruncMemoryOps_eq_one, ?_⟩, ?_, ?_⟩
  · have hoc := algoOutputChangeCost_of_forall_lt A w hlt
    rw [hlen] at hoc
    exact ⟨hoc.1, hoc.2.2⟩
  · rw [← ArrayTruncStack.length_activeSlice, ArrayTruncStack.activeSlice_truncateDom,
      ArrayTruncStack.activeSlice_ofList, survivingPrefix_def, hdom, List.take_zero,
      List.length_nil]
  · have hbs := (binarySearch_complexity_theorem_general α).1 w
    have hstep := binSearchStepCost_le w uLast
    rw [binSearchAlgoGeneral_run_eq] at hdel
    rw [← level2BinarySearchOps_def, hlen, hdel] at hstep
    refine ⟨?_, ?_, ?_, hstep⟩
    · rw [(hbs.2.2 uLast).1, hdom]
    · rw [binSearchAlgoGeneral_run_eq]; exact hdel
    · rw [level2BinarySearchOps_def, binSearchStepCost_def, hdel]; omega
  · rw [fingerTreeAlgoGeneral_run_eq, level3FingerTreeOps_def]
    exact ⟨hft.1, hft.2.2.1, hft.2.2.2⟩

end ThreeLevelSummary

section IntendedDomainWitnessL8

/-- Non-degenerate 3-loop hysteresis pair list on the discrete grid $\mathcal{G}_8$ ($L = 8$,
$\Delta = 1/8$): `[(7/8, 0), (6/8, 1/8), (5/8, 2/8)]`. -/
def benchmarkPairsL8 : List (PreisachGrid 8 × PreisachGrid 8) :=
  [(⟨7, by decide⟩, ⟨0, by decide⟩),
   (⟨6, by decide⟩, ⟨1, by decide⟩),
   (⟨5, by decide⟩, ⟨2, by decide⟩)]

/-- Definitional expansion of `benchmarkPairsL8`. -/
theorem benchmarkPairsL8_def :
    benchmarkPairsL8 =
      [(⟨7, by decide⟩, ⟨0, by decide⟩),
       (⟨6, by decide⟩, ⟨1, by decide⟩),
       (⟨5, by decide⟩, ⟨2, by decide⟩)] := by
  unfold benchmarkPairsL8
  rfl

/-- Canonical 3-pair `ExtremumStack` on $\mathcal{G}_8$ representing `benchmarkPairsL8`. -/
def benchmarkStackL8 : ExtremumStack (PreisachGrid 8) where
  pairs := benchmarkPairsL8
  nonempty := by simp [benchmarkPairsL8_def]
  chain_fst := by
    rw [benchmarkPairsL8_def]
    simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt]
  chain_snd := by
    rw [benchmarkPairsL8_def]
    simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt]
  last_le := by
    intro p hp
    rw [benchmarkPairsL8_def] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [PreisachGrid.le_iff_index_le]

/-- Underlying pair list of `benchmarkStackL8`. -/
@[simp, grind =]
theorem pairs_benchmarkStackL8 : benchmarkStackL8.pairs = benchmarkPairsL8 := by
  unfold benchmarkStackL8
  rfl

/-- Depth of `benchmarkStackL8` is `3`. -/
@[simp, grind =]
theorem length_benchmarkStackL8 : benchmarkStackL8.length = 3 := by
  rw [ExtremumStack.length_def, pairs_benchmarkStackL8, benchmarkPairsL8_def]
  rfl

/-- `benchmarkStackL8.pairs` satisfies `IsStrictExtremumStack`. -/
theorem isStrictExtremumStack_benchmarkStackL8 :
    IsStrictExtremumStack benchmarkStackL8.pairs := by
  rw [isStrictExtremumStack_def, pairs_benchmarkStackL8, benchmarkPairsL8_def]
  refine ⟨?_, ?_, ?_⟩
  · simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt]
  · simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [PreisachGrid.lt_iff_index_lt]

/-- Canonical 6-sample 3-loop input word on $\mathcal{G}_8$ synthesizing `benchmarkStackL8`. -/
def benchmarkWordL8 : NonemptyWord (PreisachGrid 8) :=
  benchmarkStackL8.canonicalWord

/-- Definitional expansion of `benchmarkWordL8`. -/
theorem benchmarkWordL8_def :
    benchmarkWordL8 = benchmarkStackL8.canonicalWord := by
  unfold benchmarkWordL8
  rfl

/-- Evaluating `extremumStack` on `benchmarkWordL8` yields `benchmarkStackL8`. -/
@[simp, grind =]
theorem extremumStack_benchmarkWordL8 :
    extremumStack benchmarkWordL8 = benchmarkStackL8 := by
  rw [benchmarkWordL8_def]
  exact extremumStack_canonicalWord benchmarkStackL8

/-- Non-degenerate intended-domain witness on $\mathcal{G}_8$ ($L = 8$, $\Delta = 1/8$):
`benchmarkWordL8` stays inside $\mathcal{G}_8 \subset [0, 1]$ with depth `k = 3`, satisfies
`IsStrictExtremumStack`, realizes identical compact states across `canonicalOnlineAlgo 8`,
`binSearchAlgo 8`, and `fingerTreeAlgo 8`, has finger-tree height `≤ 2` and node count `≤ 6`,
and on the global-wipe input `PreisachGrid.one 8` (`toReal = 1`) causes `3` deactivated pairs
and `4` output changes while `fingerTreeStepOps` stays bounded by `26 = 10 * ⌈log₂ 4⌉ + 6`. -/
theorem intendedDomain_witness_L8 :
    let u := PreisachGrid.one 8
    (∀ x ∈ benchmarkWordL8.toList, 0 ≤ x.toReal ∧ x.toReal ≤ 1) ∧
      u.toReal = 1 ∧
      (extremumStack benchmarkWordL8).length = 3 ∧
      IsStrictExtremumStack (extremumStack benchmarkWordL8).pairs ∧
      ((binSearchAlgo 8).run benchmarkWordL8).toList = benchmarkPairsL8 ∧
      ((fingerTreeAlgo 8).run benchmarkWordL8).toList = benchmarkPairsL8 ∧
      ((fingerTreeAlgo 8).run benchmarkWordL8).height ≤ 2 ∧
      ((fingerTreeAlgo 8).run benchmarkWordL8).nodeCount ≤ 6 ∧
      (∀ A : DeterministicOnlineCompactRepr 8,
        (deactivatedPairs A benchmarkWordL8 u).card = 3 ∧
        onlineOutputChangeCost A benchmarkWordL8 u = 4) ∧
      wipedPairCount ((fingerTreeAlgo 8).run benchmarkWordL8).toList u = 3 ∧
      (ftreeSplitDom ((fingerTreeAlgo 8).run benchmarkWordL8) u).size = 0 ∧
      level3FingerTreeOps benchmarkWordL8 u ≤ 26 := by
  intro u
  have hlt : ∀ p ∈ (extremumStack benchmarkWordL8).pairs, p.1 < u := by
    rw [extremumStack_benchmarkWordL8, pairs_benchmarkStackL8, benchmarkPairsL8_def]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [u, PreisachGrid.lt_iff_index_lt]
  have hft := fingerTree_globalWipe_le_clog benchmarkWordL8 hlt
  have hh : (fingerTreeRun benchmarkWordL8).height ≤
      Nat.clog 2 ((fingerTreeRun benchmarkWordL8).size + 1) :=
    (fingerTreeRun_isBalanced benchmarkWordL8).height_le_clog
  have hclog : Nat.clog 2 ((fingerTreeRun benchmarkWordL8).size + 1) = 2 := by
    rw [fingerTreeRun_size, extremumStack_benchmarkWordL8, length_benchmarkStackL8]
    decide
  refine ⟨fun x _ ↦ ⟨x.zero_le_toReal, x.toReal_le_one⟩, PreisachGrid.toReal_one (by decide),
    by simp, ?_, ?_, ?_, ?_, ?_, fun A ↦ ?_, ?_, ?_, ?_⟩
  · rw [extremumStack_benchmarkWordL8]
    exact isStrictExtremumStack_benchmarkStackL8
  · rw [binSearchAlgo_run_eq, binSearchRun_toList, extremumStack_benchmarkWordL8,
      pairs_benchmarkStackL8]
  · rw [fingerTreeAlgo_run_eq, fingerTreeRun_toList, extremumStack_benchmarkWordL8,
      pairs_benchmarkStackL8]
  · rw [fingerTreeAlgo_run_eq]
    omega
  · rw [fingerTreeAlgo_run_eq]
    have hnc := fingerTreeRun_nodeCount_le benchmarkWordL8
    rw [extremumStack_benchmarkWordL8, length_benchmarkStackL8] at hnc
    omega
  · have hoc := onlineOutputChangeCost_of_forall_lt A benchmarkWordL8 hlt
    rw [extremumStack_benchmarkWordL8, length_benchmarkStackL8] at hoc
    exact ⟨hoc.1, hoc.2.2⟩
  · rw [fingerTreeAlgo_run_eq]
    rw [extremumStack_benchmarkWordL8, length_benchmarkStackL8] at hft
    exact hft.1
  · rw [fingerTreeAlgo_run_eq]
    exact hft.2.2.1
  · rw [level3FingerTreeOps_def]
    rw [extremumStack_benchmarkWordL8, length_benchmarkStackL8] at hft
    have hlog2 : 10 * Nat.clog 2 (3 + 1) + 6 = 26 := by decide
    omega

end IntendedDomainWitnessL8

end Papers.arxiv_2606_05245

end
