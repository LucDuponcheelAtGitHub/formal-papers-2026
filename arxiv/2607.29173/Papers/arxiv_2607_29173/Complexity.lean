module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekai Wu, Jiabao Jin, Peng Cheng, Wangze
   Ni, Haoyang Li, Lei Chen, Junjie Yao, Jingkuan Song, Heng Tao Shen, "MERIT: Efficient
   In-Place Deletion for Dynamic Graph-Based Approximate Nearest Neighbor Indexes",
   arXiv:2607.29173, https://arxiv.org/abs/2607.29173. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_29173.Defs
public import Papers.arxiv_2607_29173.LocalRepair

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion Time and Space Complexity Analysis of MERIT

This module formalizes Section 5.1 (`main.tex:678-687`) of Zekai Wu et al., *"MERIT: Efficient
In-Place Deletion for Dynamic Graph-Based Approximate Nearest Neighbor Indexes"*
(`arXiv:2607.29173`).

## Main definitions

* `Papers.arxiv_2607_29173.deletionCost`: the per-deletion complexity expression
  `M + ef'_c * log n + |C|^2 * log |C| + |C| * k_r * M` (`main.tex:684`).
* `Papers.arxiv_2607_29173.specializedDeletionBound`: the specialized complexity envelope
  `M * log n + M^2 * log M` when `ef'_c = c * M` and `k_r` is fixed (`main.tex:686`).
* `Papers.arxiv_2607_29173.deletionCostConst`: explicit closed-form constant witnessing the
  upper bound `deletionCost ≤ deletionCostConst c kr * specializedDeletionBound`.
* `Papers.arxiv_2607_29173.totalStoredEdges`: total number of stored outgoing edge entries across
  all adjacency lists of a finite `DynamicGraphIndex`.

## Main results

* `Papers.arxiv_2607_29173.deletionCost_le_const_mul_specialized`: explicit non-asymptotic upper
  bound showing that when `|C| ≤ M + c * M`, `ef'_c = c * M`, `n ≥ 2`, and `M ≥ 2`, the deletion
  cost is bounded by `deletionCostConst c kr * (M * log n + M^2 * log M)` (`main.tex:686`).
* `Papers.arxiv_2607_29173.deletionCost_isBigO`: asymptotic `Asymptotics.IsBigO` bound
  `O(M log n + M^2 log M)` along `Filter.atTop ×ˢ Filter.atTop` (`main.tex:686`).
* `Papers.arxiv_2607_29173.completeGraph_edges_le_sq`: `|E_C| = |C|.choose 2 ≤ |C|^2`
  (`main.tex:682`).
* `Papers.arxiv_2607_29173.totalStoredEdges_le_card_mul_maxDeg`,
  `Papers.arxiv_2607_29173.totalSpace_le_three_mul`: `O(nM)` graph space and `O(n)` version
  table + invalidation bitmap space (`main.tex:686`).
-/

public section

namespace Papers.arxiv_2607_29173

open Filter Asymptotics

/-! ### Deletion time complexity (`main.tex:682-686`) -/

/-- Per-deletion time-complexity envelope combining logical invalidation/snapshotting (`M`),
bounded in-neighbor recovery (`ef'_c * log n`), heap-optimized Prim construction
(`|C|^2 * log |C|`), and bidirectional `InsertAndPrune` (`|C| * k_r * M`) (`main.tex:682-684`). -/
noncomputable def deletionCost (M efC cSize kr n : ℝ) : ℝ :=
  M + efC * Real.log n + cSize ^ 2 * Real.log cSize + cSize * kr * M

/-- Specialized deletion complexity envelope `M * log n + M^2 * log M` obtained when
`ef'_c = c * M`, `|C| ≤ M + ef'_c`, and `k_r` is fixed (`main.tex:686`). -/
noncomputable def specializedDeletionBound (M n : ℝ) : ℝ :=
  M * Real.log n + M ^ 2 * Real.log M

/-- Explicit constant witnessing `deletionCost M (c * M) cSize kr n ≤ K * (M log n + M^2 log M)`
for `n ≥ 2`, `M ≥ 2`, `c ≥ 0`, `kr ≥ 0`, and `0 ≤ cSize ≤ M + c * M`. -/
noncomputable def deletionCostConst (c kr : ℝ) : ℝ :=
  max c ((1 + (1 + c) ^ 2 * Real.log (1 + c) + (1 + c) * kr) / Real.log 2 + (1 + c) ^ 2)

/-- `deletionCostConst c kr` is nonnegative whenever `c ≥ 0` and `kr ≥ 0`. -/
theorem deletionCostConst_nonneg {c kr : ℝ} (hc : 0 ≤ c) :
    0 ≤ deletionCostConst c kr :=
  hc.trans (le_max_left _ _)

/-- For natural-number candidate cardinality `cSize : ℕ`, `cSize^2 * log cSize ≥ 0`. -/
theorem nat_sq_mul_log_nonneg (cSize : ℕ) :
    0 ≤ (cSize : ℝ) ^ 2 * Real.log (cSize : ℝ) := by
  cases cSize with
  | zero => simp
  | succ m =>
    have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg h1)

/-- For `n ≥ 1`, `M ≥ 0`, `efC ≥ 0`, `kr ≥ 0`, and natural-number `cSize`, `deletionCost ≥ 0`. -/
theorem deletionCost_nonneg {M efC kr n : ℝ} {cSize : ℕ}
    (hM : 0 ≤ M) (hefC : 0 ≤ efC) (hkr : 0 ≤ kr) (hn : 1 ≤ n) :
    0 ≤ deletionCost M efC (cSize : ℝ) kr n := by
  rw [deletionCost]
  have h1 : 0 ≤ efC * Real.log n := mul_nonneg hefC (Real.log_nonneg hn)
  have h2 : 0 ≤ (cSize : ℝ) ^ 2 * Real.log (cSize : ℝ) := nat_sq_mul_log_nonneg cSize
  have h3 : 0 ≤ (cSize : ℝ) * kr * M := by positivity
  linarith

/-- For `n ≥ 1` and `M ≥ 1`, `specializedDeletionBound M n ≥ 0`. -/
theorem specializedDeletionBound_nonneg {M n : ℝ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    0 ≤ specializedDeletionBound M n := by
  rw [specializedDeletionBound]
  have h1 : 0 ≤ M * Real.log n := mul_nonneg (by linarith) (Real.log_nonneg hn)
  have h2 : 0 ≤ M ^ 2 * Real.log M := mul_nonneg (sq_nonneg M) (Real.log_nonneg hM)
  linarith

/-- **Explicit non-asymptotic specialization bound** (Section 5.1, `main.tex:684-686`):
when `|C| ≤ M + c * M`, `ef'_c = c * M`, `c ≥ 0`, `kr ≥ 0`, `M ≥ 2`, and `n ≥ 2`, the deletion
cost satisfies `deletionCost ≤ deletionCostConst c kr * (M * log n + M^2 * log M)`. -/
theorem deletionCost_le_const_mul_specialized {M cSize c kr n : ℝ}
    (hc : 0 ≤ c) (hkr : 0 ≤ kr) (hM : 2 ≤ M) (hn : 2 ≤ n)
    (hcSize0 : 0 ≤ cSize) (hcSize : cSize ≤ M + c * M) :
    deletionCost M (c * M) cSize kr n ≤
      deletionCostConst c kr * specializedDeletionBound M n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hMpos : 0 < M := by linarith
  have h1c : 1 ≤ 1 + c := by linarith
  have h1cPos : 0 < 1 + c := by linarith
  have hlog1c : 0 ≤ Real.log (1 + c) := Real.log_nonneg h1c
  have hcSize' : cSize ≤ (1 + c) * M := by linarith
  have hM_le_sq : M ≤ M ^ 2 := by nlinarith
  have h1_le_div : 1 ≤ Real.log M / Real.log 2 := (one_le_div hlog2).2 hlogM
  have hM2_le : M ^ 2 ≤ (1 / Real.log 2) * (M ^ 2 * Real.log M) := by
    have hmul := mul_le_mul_of_nonneg_left h1_le_div (sq_nonneg M)
    linarith [show M ^ 2 * (Real.log M / Real.log 2) =
      (1 / Real.log 2) * (M ^ 2 * Real.log M) by ring]
  have hTerm1 : M ≤ (1 / Real.log 2) * (M ^ 2 * Real.log M) := hM_le_sq.trans hM2_le
  have hTerm3 :
      cSize ^ 2 * Real.log cSize ≤
        ((1 + c) ^ 2 * Real.log (1 + c) / Real.log 2 + (1 + c) ^ 2) * (M ^ 2 * Real.log M) := by
    by_cases hgt1 : 1 < cSize
    · have hlog_le : Real.log cSize ≤ Real.log (1 + c) + Real.log M := by
        rw [← Real.log_mul h1cPos.ne' hMpos.ne']
        exact Real.log_le_log (by linarith) hcSize'
      have hsq_le : cSize ^ 2 ≤ (1 + c) ^ 2 * M ^ 2 := by
        have hsq : cSize ^ 2 ≤ ((1 + c) * M) ^ 2 :=
          pow_le_pow_left₀ hcSize0 hcSize' 2
        linarith [show ((1 + c) * M) ^ 2 = (1 + c) ^ 2 * M ^ 2 by ring]
      have hlog_nonneg : 0 ≤ Real.log cSize := Real.log_nonneg hgt1.le
      calc
        cSize ^ 2 * Real.log cSize
            ≤ ((1 + c) ^ 2 * M ^ 2) * (Real.log (1 + c) + Real.log M) :=
          mul_le_mul hsq_le hlog_le hlog_nonneg (by positivity)
        _ = (1 + c) ^ 2 * Real.log (1 + c) * M ^ 2 + (1 + c) ^ 2 * (M ^ 2 * Real.log M) := by ring
        _ ≤ (1 + c) ^ 2 * Real.log (1 + c) * ((1 / Real.log 2) * (M ^ 2 * Real.log M)) +
              (1 + c) ^ 2 * (M ^ 2 * Real.log M) := by
          gcongr
        _ = ((1 + c) ^ 2 * Real.log (1 + c) / Real.log 2 + (1 + c) ^ 2) * (M ^ 2 * Real.log M) := by
          ring
    · have hle1 : cSize ≤ 1 := not_lt.1 hgt1
      have hnonpos : cSize ^ 2 * Real.log cSize ≤ 0 := by
        rcases eq_or_lt_of_le hcSize0 with rfl | hpos
        · simp
        · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg cSize) (Real.log_nonpos hpos.le hle1)
      have hrhs_nonneg :
          0 ≤ ((1 + c) ^ 2 * Real.log (1 + c) / Real.log 2 + (1 + c) ^ 2) *
            (M ^ 2 * Real.log M) := by
        have hlogM0 : 0 ≤ Real.log M := hlog2.le.trans hlogM
        positivity
      exact hnonpos.trans hrhs_nonneg
  have hTerm4 :
      cSize * kr * M ≤ ((1 + c) * kr / Real.log 2) * (M ^ 2 * Real.log M) := by
    calc
      cSize * kr * M ≤ ((1 + c) * M) * kr * M := by gcongr
      _ = (1 + c) * kr * M ^ 2 := by ring
      _ ≤ (1 + c) * kr * ((1 / Real.log 2) * (M ^ 2 * Real.log M)) := by
        gcongr
      _ = ((1 + c) * kr / Real.log 2) * (M ^ 2 * Real.log M) := by ring
  set K2 : ℝ :=
    (1 + (1 + c) ^ 2 * Real.log (1 + c) + (1 + c) * kr) / Real.log 2 + (1 + c) ^ 2
  have hMlogn_nonneg : 0 ≤ M * Real.log n := mul_nonneg hMpos.le hlogn
  have hM2logM_nonneg : 0 ≤ M ^ 2 * Real.log M := mul_nonneg (sq_nonneg M) (hlog2.le.trans hlogM)
  have hK1 : c ≤ deletionCostConst c kr := le_max_left _ _
  have hK2 : K2 ≤ deletionCostConst c kr := le_max_right _ _
  have hsum_terms :
      deletionCost M (c * M) cSize kr n ≤
        c * (M * Real.log n) + K2 * (M ^ 2 * Real.log M) := by
    rw [deletionCost]
    have hK2eq :
        (1 / Real.log 2) * (M ^ 2 * Real.log M) +
          ((1 + c) ^ 2 * Real.log (1 + c) / Real.log 2 + (1 + c) ^ 2) * (M ^ 2 * Real.log M) +
          ((1 + c) * kr / Real.log 2) * (M ^ 2 * Real.log M) =
          K2 * (M ^ 2 * Real.log M) := by
      simp only [K2]
      ring
    linarith [hTerm1, hTerm3, hTerm4, hK2eq,
      show c * M * Real.log n = c * (M * Real.log n) by ring]
  calc
    deletionCost M (c * M) cSize kr n
        ≤ c * (M * Real.log n) + K2 * (M ^ 2 * Real.log M) := hsum_terms
    _ ≤ deletionCostConst c kr * (M * Real.log n) +
          deletionCostConst c kr * (M ^ 2 * Real.log M) :=
      add_le_add (mul_le_mul_of_nonneg_right hK1 hMlogn_nonneg)
        (mul_le_mul_of_nonneg_right hK2 hM2logM_nonneg)
    _ = deletionCostConst c kr * specializedDeletionBound M n := by
      rw [specializedDeletionBound]; ring

/-- **Asymptotic deletion time complexity `O(M log n + M^2 log M)`** (Section 5.1, `main.tex:686`):
for fixed constants `c ≥ 0` (`ef'_c = c * M`) and `k_r ≥ 0`, and any candidate-set cardinality
function `cSize : ℕ × ℕ → ℕ` obeying `|C| ≤ M + c * M`, the deletion cost is
`O(M log n + M^2 log M)` as `n, M → ∞`. -/
theorem deletionCost_isBigO {c kr : ℝ} (hc : 0 ≤ c) (hkr : 0 ≤ kr)
    (cSize : ℕ × ℕ → ℕ) (hcSize : ∀ p : ℕ × ℕ, (cSize p : ℝ) ≤ (p.2 : ℝ) + c * (p.2 : ℝ)) :
    (fun p : ℕ × ℕ ↦ deletionCost (p.2 : ℝ) (c * (p.2 : ℝ)) (cSize p : ℝ) kr (p.1 : ℝ))
      =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ specializedDeletionBound (p.2 : ℝ) (p.1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨deletionCostConst c kr, ?_⟩
  filter_upwards [Filter.prod_mem_prod (Filter.eventually_ge_atTop (2 : ℕ))
    (Filter.eventually_ge_atTop (2 : ℕ))] with p hp
  have hn2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
  have hM2 : (2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
  have hnonnegL : 0 ≤ deletionCost (p.2 : ℝ) (c * (p.2 : ℝ)) (cSize p : ℝ) kr (p.1 : ℝ) :=
    deletionCost_nonneg (by linarith) (by positivity) hkr (by linarith)
  have hnonnegR : 0 ≤ specializedDeletionBound (p.2 : ℝ) (p.1 : ℝ) :=
    specializedDeletionBound_nonneg (by linarith) (by linarith)
  rw [Real.norm_of_nonneg hnonnegL, Real.norm_of_nonneg hnonnegR]
  exact deletionCost_le_const_mul_specialized hc hkr hM2 hn2 (Nat.cast_nonneg _) (hcSize p)

/-! ### Exact operation counts and space complexity (`main.tex:682, 686`) -/

/-- The implicit complete graph `K(C)` on `|C|` candidates has `|E_C| = |C|.choose 2 ≤ |C|^2`
undirected edges, justifying `O(|E_C| log |C|) = O(|C|^2 log |C|)` (`main.tex:682`). -/
theorem completeGraph_edges_le_sq (cSize : ℕ) :
    cSize.choose 2 ≤ cSize ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left cSize (Nat.sub_le cSize 1))

/-- Bidirectional `InsertAndPrune` calls during Algorithm 3: attaching `|C| - 1` candidates with
up to `k_r` undirected edges each performs at most `2 * |C| * k_r` directed insertions, touching
at most `2 * |C| * k_r * (M + 1)` adjacency entries (`main.tex:682`). -/
theorem insertAndPrune_work_le (cSize kr M : ℕ) :
    2 * (kr * (cSize - 1)) * (M + 1) ≤ 2 * cSize * kr * (M + 1) := by
  have h1 : kr * (cSize - 1) ≤ cSize * kr := by
    rw [Nat.mul_comm cSize kr]
    exact Nat.mul_le_mul_left kr (Nat.sub_le cSize 1)
  have h2 : 2 * (kr * (cSize - 1)) ≤ 2 * cSize * kr := by
    calc
      2 * (kr * (cSize - 1)) ≤ 2 * (cSize * kr) := Nat.mul_le_mul_left 2 h1
      _ = 2 * cSize * kr := by ring
  exact Nat.mul_le_mul_right (M + 1) h2

/-- **Operational Algorithm 3 `InsertAndPrune` work bound** (`main.tex:644-647, 682`):
the concrete directed-edge stream `krMstDirectedEdges` emitted by Algorithm 3 performs at most
`2 * |C| * k_r` `InsertAndPrune` calls, touching at most `2 * |C| * k_r * (M + 1)` adjacency
entries. -/
theorem insertAndPrune_directedEdges_work_le {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (δ : α → α → ℝ) (δep : α → ℝ) (kr M : ℕ) :
    (krMstDirectedEdges δ δep kr).length * (M + 1) ≤ 2 * Fintype.card α * kr * (M + 1) := by
  have hlen : (krMstDirectedEdges δ δep kr).length ≤ 2 * (kr * (Fintype.card α - 1)) := by
    rw [← Nat.mul_assoc]
    exact krMstDirectedEdges_length_le δ δep kr
  exact (Nat.mul_le_mul_right (M + 1) hlen).trans
    (insertAndPrune_work_le (Fintype.card α) kr M)

/-- **Index-coupled deletion complexity specialization** (Section 5.1, `main.tex:684-686`):
for any `DegreeBounded` `DynamicGraphIndex` on `n = |V| ≥ 2` vertices with `M = idx.maxDeg ≥ 2`
and search recovery pool `|R| ≤ c * M`, the deletion cost evaluated at the actual candidate set
`repairCandidateSet idx vd (idx.snapshotOutNeighbors vd) R` is bounded by
`deletionCostConst c kr * specializedDeletionBound M n`. -/
theorem deletionCost_repairCandidateSet_le {V : Type*} [Fintype V] [DecidableEq V] {bVer : ℕ}
    (idx : DynamicGraphIndex V bVer) (hdeg : idx.DegreeBounded) (vd : V) (R : Finset V)
    {c kr : ℝ} (hc : 0 ≤ c) (hkr : 0 ≤ kr)
    (hM : 2 ≤ idx.maxDeg) (hn : 2 ≤ Fintype.card V)
    (hR : (R.card : ℝ) ≤ c * (idx.maxDeg : ℝ)) :
    deletionCost (idx.maxDeg : ℝ) (c * (idx.maxDeg : ℝ))
      ((repairCandidateSet idx vd (idx.snapshotOutNeighbors vd) R).card : ℝ) kr
      (Fintype.card V : ℝ) ≤
      deletionCostConst c kr *
        specializedDeletionBound (idx.maxDeg : ℝ) (Fintype.card V : ℝ) := by
  have hsnap : (idx.snapshotOutNeighbors vd).card ≤ idx.maxDeg := by
    rw [DynamicGraphIndex.snapshotOutNeighbors_eq]
    exact (idx.card_rawOutNeighbors_le vd).trans ((idx.degreeBounded_iff.mp hdeg) vd)
  have hcardNat : (repairCandidateSet idx vd (idx.snapshotOutNeighbors vd) R).card ≤
      idx.maxDeg + R.card :=
    (card_repairCandidateSet_le idx vd (idx.snapshotOutNeighbors vd) R).trans
      (Nat.add_le_add_right hsnap R.card)
  have hcardR :
      ((repairCandidateSet idx vd (idx.snapshotOutNeighbors vd) R).card : ℝ) ≤
        (idx.maxDeg : ℝ) + c * (idx.maxDeg : ℝ) := by
    have hcast :
        ((repairCandidateSet idx vd (idx.snapshotOutNeighbors vd) R).card : ℝ) ≤
          (idx.maxDeg : ℝ) + (R.card : ℝ) := by
      exact_mod_cast hcardNat
    linarith
  exact deletionCost_le_const_mul_specialized hc hkr (by exact_mod_cast hM)
    (by exact_mod_cast hn) (Nat.cast_nonneg _) hcardR

/-- Total number of stored outgoing edge words across all adjacency lists of a finite
`DynamicGraphIndex` (`main.tex:686`). -/
def totalStoredEdges {V : Type*} [Fintype V] {bVer : ℕ} (idx : DynamicGraphIndex V bVer) : ℕ :=
  ∑ u : V, (idx.outAdj u).card

/-- **Graph space bound `O(nM)`** (Section 5.1, `main.tex:686`): a degree-bounded
`DynamicGraphIndex` on `n = |V|` vertices with max out-degree `M` stores at most `n * M` edge words,
and adding the `n`-entry version table and `n`-entry deletion bitmap brings total entries to at most
`n * M + 2 * n ≤ 3 * n * M` for `M ≥ 1`. -/
theorem totalStoredEdges_le_card_mul_maxDeg {V : Type*} [Fintype V] {bVer : ℕ}
    (idx : DynamicGraphIndex V bVer) (hdeg : idx.DegreeBounded) :
    totalStoredEdges idx ≤ Fintype.card V * idx.maxDeg := by
  calc
    totalStoredEdges idx = ∑ u : V, (idx.outAdj u).card := rfl
    _ ≤ ∑ _u : V, idx.maxDeg := Finset.sum_le_sum fun u _ ↦ (idx.degreeBounded_iff.1 hdeg) u
    _ = Fintype.card V * idx.maxDeg := by simp

/-- Total space entries (`totalStoredEdges + 2 * n` accounting for graph, version table, and
deletion bitmap) are bounded by `3 * n * M` whenever `M ≥ 1` (`main.tex:686`). -/
theorem totalSpace_le_three_mul {V : Type*} [Fintype V] {bVer : ℕ}
    (idx : DynamicGraphIndex V bVer) (hdeg : idx.DegreeBounded) (hM : 1 ≤ idx.maxDeg) :
    totalStoredEdges idx + 2 * Fintype.card V ≤ 3 * (Fintype.card V * idx.maxDeg) := by
  have h1 := totalStoredEdges_le_card_mul_maxDeg idx hdeg
  have h2 : Fintype.card V ≤ Fintype.card V * idx.maxDeg :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Non-degenerate witness instantiating the complexity and space bounds with MERIT's default
parameters (`M = 32`, `c = 2`, `ef'_c = 64`, `k_r = 2`, `n = 10^6`). -/
theorem complexity_nonvacuity_witness :
    deletionCost 32 (2 * 32) 96 2 (10 ^ 6) ≤
      deletionCostConst 2 2 * specializedDeletionBound 32 (10 ^ 6) ∧
    (96 : ℕ).choose 2 ≤ 96 ^ 2 := by
  refine ⟨deletionCost_le_const_mul_specialized (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), completeGraph_edges_le_sq 96⟩

end Papers.arxiv_2607_29173
