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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2605_28333.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Greedy $L_1^u$ Rebalancing Theorems and Termination Guarantees

Main theoretical results from Nikolai Maas,
*High-Quality Multi-Constraint Hypergraph Partitioning via Greedy Rebalancing* (`arXiv:2605.28333`),
covering Section 4.1 (`theorem:2d`, `corollary:2d`, and the `L_1^u = 0` and `d = 1` observations),
Section 4.2 (`u = 1 + ε - δ` for `2δ ≤ ε` and move rating sign bounds), Section 4.3
(`|Δ L_1^u(v, V_t)| ≤ ‖c(v)‖_1`), and Section 6.1 (trivial infeasibility of heavy vertices).

## Main results

- `WeightedHypergraph.l1Imbalance_eq_zero_iff`,
  `WeightedHypergraph.l1Imbalance_eq_zero_iff_isBalanced`:
  `L_1^u(Π) = 0` iff every block has weight at most `u` in all dimensions (`main.tex:411`).
- `WeightedHypergraph.abs_vecBalanceGain_le_vertexL1Norm`,
  `WeightedHypergraph.fallbackBeta3_nonneg`:
  `|Δ L_1^u(v, V_t)| ≤ ‖c(v)‖_1` and nonnegativity of the fallback balance factor (`main.tex:521`).
- `WeightedHypergraph.exists_rebalancing_move_oneDim`,
  `WeightedHypergraph.greedy_rebalancing_oneDim_terminates`:
  single-constraint (`d = 1`) `δ`-balanced rebalancing (`main.tex:396-398`).
- `WeightedHypergraph.exists_imbalance_reducing_move_twoDim` (**Theorem 1**, `theorem:2d`,
  `main.tex:416-432`): for `d = 2`, normalized `H`, `u ≥ 1 + δ`, and a block `V_1` with
  `‖c(V_1)‖_∞ > u + δ`, moving a single vertex from `V_1` to another block strictly reduces
  `L_1^u(Π)`.
- `WeightedHypergraph.greedy_rebalancing_twoDim_terminates`,
  `WeightedHypergraph.exists_greedy_rebalancing_reach_twoDim`,
  `WeightedHypergraph.greedyRebalanceTwoDim_spec` (**Corollary 1**, `corollary:2d`,
  `main.tex:437-446`): for `d = 2`, repeatedly applying any `L_1^{1+δ}`-reducing move while not
  `2δ`-balanced terminates in fewer than `k ^ |V|` steps at a `2δ`-balanced partition.
- `WeightedHypergraph.greedy_rebalancing_twoDim_eps_balanced`:
  when `2δ ≤ ε`, greedy `L_1^{1+ε-δ}` rebalancing terminates at an `ε`-balanced partition
  (`main.tex:485-487, 718`).
-/

public section

namespace Papers.arxiv_2605_28333

open Finset

namespace WeightedHypergraph

section Elementary

variable {V : Type*} {d k : ℕ}

/-- Scalar helper: increasing the argument of `max (·) 0` by `b ≥ 0` increases `max` by at least
`0` and at most `b`. -/
private lemma max_add_sub_max_bounds {a b : ℝ} (hb : 0 ≤ b) :
    0 ≤ max (a + b) 0 - max a 0 ∧ max (a + b) 0 - max a 0 ≤ b := by
  constructor
  · have h1 : a ≤ max (a + b) 0 := le_trans (by linarith) (le_max_left (a + b) 0)
    have h2 : (0 : ℝ) ≤ max (a + b) 0 := le_max_right (a + b) 0
    linarith [max_le h1 h2]
  · rcases le_total (a + b) 0 with h | h
    · rw [max_eq_right h]
      linarith [le_max_right a 0]
    · rw [max_eq_left h]
      linarith [le_max_left a 0]

/-- Scalar helper: subtracting `b ≥ 0` from the argument of `max (·) 0` decreases `max` by at least
`0` and at most `b`. -/
private lemma max_sub_max_sub_bounds {a b : ℝ} (hb : 0 ≤ b) :
    0 ≤ max a 0 - max (a - b) 0 ∧ max a 0 - max (a - b) 0 ≤ b := by
  have h := max_add_sub_max_bounds (a := a - b) hb
  rwa [sub_add_cancel] at h

/-- Vector `L_1^u` imbalance vanishes iff every block weight coordinate is at most `u j`
(`main.tex:411, 492-493`). -/
theorem vecL1Imbalance_eq_zero_iff [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) :
    H.vecL1Imbalance u π = 0 ↔ ∀ i : Fin k, ∀ j : Fin d, H.blockWeight π i j ≤ u j := by
  rw [vecL1Imbalance_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ H.blockVecL1Imbalance_nonneg u π i]
  constructor
  · intro h i j
    have hi := h i (Finset.mem_univ i)
    rw [blockVecL1Imbalance_eq_sum,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_right _ _] at hi
    have hj := hi j (Finset.mem_univ j)
    have hle : H.blockWeight π i j - u j ≤ 0 := by
      linarith [le_max_left (H.blockWeight π i j - u j) 0]
    linarith
  · intro h i _
    rw [blockVecL1Imbalance_eq_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact max_eq_right (sub_nonpos.mpr (h i j))

/-- Observation (`main.tex:411`): all blocks have weight at most `u` in every dimension if and only
if `L_1^u(Π) = 0`. -/
theorem l1Imbalance_eq_zero_iff [Fintype V] (H : WeightedHypergraph V d) (u : ℝ) (π : V → Fin k) :
    H.l1Imbalance u π = 0 ↔ ∀ i : Fin k, ∀ j : Fin d, H.blockWeight π i j ≤ u := by
  rw [← H.vecL1Imbalance_const u π, H.vecL1Imbalance_eq_zero_iff]

/-- A partition `π` is `ε`-balanced if and only if `L_1^{1 + ε}(π) = 0` (`main.tex:411`). -/
theorem l1Imbalance_eq_zero_iff_isBalanced [Fintype V] (H : WeightedHypergraph V d) (ε : ℝ)
    (π : V → Fin k) :
    H.l1Imbalance (1 + ε) π = 0 ↔ H.IsBalanced ε π := by
  rw [H.l1Imbalance_eq_zero_iff, H.isBalanced_iff]

/-- Trivial infeasibility (`main.tex:715`): if a single vertex exceeds the allowed block weight
`1 + ε` in some dimension, no `ε`-balanced `k`-way partition exists. -/
theorem not_isBalanced_of_heavy_vertex [Fintype V] (H : WeightedHypergraph V d) {ε : ℝ}
    {v : V} {j : Fin d} (hv : 1 + ε < H.vertexWeight v j) (π : V → Fin k) :
    ¬ H.IsBalanced ε π := by
  intro hbal
  have h1 := H.vertexWeight_le_blockWeight π v j
  have h2 := (H.isBalanced_iff ε π).mp hbal (π v) j
  linarith

/-- Exact two-block decomposition of the change in vector `L_1^u` imbalance under a single-vertex
move `v : π v ↦ target` (`target ≠ π v`). -/
theorem vecL1Imbalance_moveVertex_sub [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) (v : V) {target : Fin k} (ht : target ≠ π v) :
    H.vecL1Imbalance u (moveVertex π v target) - H.vecL1Imbalance u π =
      (H.blockVecL1Imbalance u (moveVertex π v target) (π v) -
        H.blockVecL1Imbalance u π (π v)) +
      (H.blockVecL1Imbalance u (moveVertex π v target) target -
        H.blockVecL1Imbalance u π target) := by
  simp only [vecL1Imbalance_eq_sum, ← Finset.sum_sub_distrib]
  have hmem : target ∈ Finset.univ.erase (π v) :=
    Finset.mem_erase.mpr ⟨ht, Finset.mem_univ target⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (π v)),
    ← Finset.add_sum_erase _ _ hmem]
  have hrest :
      ∑ i ∈ (Finset.univ.erase (π v)).erase target,
        (H.blockVecL1Imbalance u (moveVertex π v target) i - H.blockVecL1Imbalance u π i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi₂ : i ≠ target := (Finset.mem_erase.mp hi).1
    have hi₁ : i ≠ π v := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [H.blockVecL1Imbalance_moveVertex_other u π v hi₁ hi₂, sub_self]
  rw [hrest, add_zero]

/-- Exact two-block decomposition of the change in scalar `L_1^u` imbalance under a single-vertex
move `v : π v ↦ target` (`target ≠ π v`). -/
theorem l1Imbalance_moveVertex_sub [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) (v : V) {target : Fin k} (ht : target ≠ π v) :
    H.l1Imbalance u (moveVertex π v target) - H.l1Imbalance u π =
      (H.blockL1Imbalance u (moveVertex π v target) (π v) - H.blockL1Imbalance u π (π v)) +
      (H.blockL1Imbalance u (moveVertex π v target) target - H.blockL1Imbalance u π target) := by
  simpa only [vecL1Imbalance_const, blockVecL1Imbalance_const] using
    H.vecL1Imbalance_moveVertex_sub (fun _ ↦ u) π v ht

/-- Section 4.3 (`main.tex:521`): the `L_1` weight `‖c(v)‖_1` of a moved vertex is an upper bound
on `|Δ L_1^u(v, V_t)|` for any vector upper limit `u : Fin d → ℝ`. -/
theorem abs_vecBalanceGain_le_vertexL1Norm [Fintype V] (H : WeightedHypergraph V d)
    (u : Fin d → ℝ) (π : V → Fin k) (v : V) (target : Fin k) :
    |H.vecBalanceGain u π v target| ≤ H.vertexL1Norm v := by
  by_cases ht : target = π v
  · subst ht
    rw [vecBalanceGain_eq_sub, moveVertex_same, sub_self, abs_zero]
    exact H.vertexL1Norm_nonneg v
  · rw [vecBalanceGain_eq_sub, ← neg_sub, abs_neg,
      H.vecL1Imbalance_moveVertex_sub u π v ht]
    simp only [blockVecL1Imbalance_eq_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      vertexL1Norm_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [H.blockWeight_moveVertex_source π v ht j, H.blockWeight_moveVertex_target π v ht j]
    have hnn := H.vertexWeight_nonneg v j
    have hsrc := max_sub_max_sub_bounds (a := H.blockWeight π (π v) j - u j) hnn
    have htgt := max_add_sub_max_bounds (a := H.blockWeight π target j - u j) hnn
    have heq1 : H.blockWeight π (π v) j - H.vertexWeight v j - u j =
        H.blockWeight π (π v) j - u j - H.vertexWeight v j := by ring
    have heq2 : H.blockWeight π target j + H.vertexWeight v j - u j =
        H.blockWeight π target j - u j + H.vertexWeight v j := by ring
    rw [heq1, heq2, abs_le]
    constructor <;> linarith

/-- Scalar specialization of `abs_vecBalanceGain_le_vertexL1Norm` (`main.tex:521`). -/
theorem abs_balanceGain_le_vertexL1Norm [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) (v : V) (target : Fin k) :
    |H.balanceGain u π v target| ≤ H.vertexL1Norm v := by
  simpa only [vecBalanceGain_const] using
    H.abs_vecBalanceGain_le_vertexL1Norm (fun _ ↦ u) π v target

/-- Section 4.3 (`main.tex:521`): for any vertex with positive `L_1` weight, the fallback
balance-penalty factor `1 + Δ L_1^u(v, V_t) / ‖c(v)‖_1` is nonnegative. -/
theorem fallbackBeta3_nonneg [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) {v : V} (hv : 0 < H.vertexL1Norm v) (target : Fin k) :
    0 ≤ H.fallbackBeta3 u π v target := by
  rw [fallbackBeta3_eq]
  have habs := (abs_le.mp (H.abs_vecBalanceGain_le_vertexL1Norm u π v target)).1
  have hdiv : -1 ≤ H.vecBalanceGain u π v target / H.vertexL1Norm v := by
    rw [le_div_iff₀ hv]
    linarith
  linarith

/-- When a fallback move does not improve `L_1^u` imbalance (`Δ L_1^u ≤ 0`), the fallback
balance-penalty factor lies in `[0, 1]`. -/
theorem fallbackBeta3_le_one_of_nonpos [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) {v : V} (hv : 0 < H.vertexL1Norm v) {target : Fin k}
    (hbg : H.vecBalanceGain u π v target ≤ 0) :
    H.fallbackBeta3 u π v target ≤ 1 := by
  rw [fallbackBeta3_eq]
  have hdiv : H.vecBalanceGain u π v target / H.vertexL1Norm v ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hbg hv.le
  linarith

/-- For a balance-improving move (`Δ L_1^u > 0`) with negative connectivity gain, the greedy
move rating `r(v, V_i)` is strictly negative (`main.tex:470-474`). -/
theorem moveRating_neg_of_neg_connectivityGain [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) {v : V} {target : Fin k}
    (hcg : H.connectivityGain π v target < 0) (hbg : 0 < H.balanceGain u π v target) :
    H.moveRating u π v target < 0 := by
  rw [H.moveRating_of_neg u π hcg]
  exact div_neg_of_neg_of_pos hcg hbg

/-- For a balance-improving move (`Δ L_1^u ≥ 0`) with nonnegative connectivity gain, the greedy
move rating `r(v, V_i)` is nonnegative (`main.tex:470-474`). -/
theorem moveRating_nonneg_of_nonneg_connectivityGain [Fintype V] (H : WeightedHypergraph V d)
    (u : ℝ) (π : V → Fin k) {v : V} {target : Fin k}
    (hcg : 0 ≤ H.connectivityGain π v target) (hbg : 0 ≤ H.balanceGain u π v target) :
    0 ≤ H.moveRating u π v target := by
  rw [H.moveRating_of_nonneg u π hcg]
  exact mul_nonneg hcg hbg

end Elementary

section Termination

variable {V : Type*} {d k : ℕ}

/-- Because there are finitely many `k`-way partitions `V → Fin k`, the strict order induced by
`l1Imbalance H u` is well-founded (`main.tex:445`). -/
theorem wellFounded_flip_l1Imbalance_lt [Fintype V] (H : WeightedHypergraph V d) (u : ℝ) :
    WellFounded (fun π' π : V → Fin k ↦ H.l1Imbalance u π' < H.l1Imbalance u π) := by
  have : IsTrans (V → Fin k) (fun a b ↦ H.l1Imbalance u a < H.l1Imbalance u b) :=
    ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₁ h₂⟩
  have : Std.Irrefl (fun a b : V → Fin k ↦ H.l1Imbalance u a < H.l1Imbalance u b) :=
    ⟨fun _ h ↦ lt_irrefl _ h⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Every sequence of `L_1^u`-reducing single-vertex moves is finite (`main.tex:445`). -/
theorem wellFounded_flip_isImbalanceReducingMove [Fintype V] (H : WeightedHypergraph V d) (u : ℝ) :
    WellFounded (fun π' π : V → Fin k ↦ H.IsImbalanceReducingMove u π π') :=
  Subrelation.wf (fun h ↦ h.l1Imbalance_lt) (H.wellFounded_flip_l1Imbalance_lt u)

/-- Finite-state termination by pigeonhole (`main.tex:445`): any iterative procedure `step` on
`V → Fin k` that strictly reduces `L_1^u` whenever `¬ P π` must reach a partition satisfying `P`
in strictly fewer than `k ^ |V|` steps. -/
theorem exists_iterate_of_strict_imbalance_decrease [Fintype V] (H : WeightedHypergraph V d)
    (u : ℝ) (P : (V → Fin k) → Prop) (step : (V → Fin k) → (V → Fin k))
    (hstep : ∀ π, ¬ P π → H.l1Imbalance u (step π) < H.l1Imbalance u π)
    (π₀ : V → Fin k) :
    ∃ n < k ^ Fintype.card V, P (step^[n] π₀) ∧
      ∀ m < n, H.l1Imbalance u (step^[m + 1] π₀) < H.l1Imbalance u (step^[m] π₀) := by
  by_cases hex : ∃ n < k ^ Fintype.card V, P (step^[n] π₀)
  · classical
    let n₀ := Nat.find hex
    obtain ⟨hn₀_lt, hn₀_P⟩ := Nat.find_spec hex
    refine ⟨n₀, hn₀_lt, hn₀_P, fun m hm ↦ ?_⟩
    have hm_not : ¬ P (step^[m] π₀) := fun hPm ↦
      Nat.find_min hex hm ⟨lt_trans hm hn₀_lt, hPm⟩
    rw [Function.iterate_succ_apply']
    exact hstep (step^[m] π₀) hm_not
  · exfalso
    push Not at hex
    have hdec : ∀ m < k ^ Fintype.card V,
        H.l1Imbalance u (step^[m + 1] π₀) < H.l1Imbalance u (step^[m] π₀) := by
      intro m hm
      rw [Function.iterate_succ_apply']
      exact hstep _ (hex m hm)
    have hanti : ∀ {a b : ℕ}, a < b → b ≤ k ^ Fintype.card V →
        H.l1Imbalance u (step^[b] π₀) < H.l1Imbalance u (step^[a] π₀) := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases hba : a = b
        · subst hba
          exact hdec a (by omega)
        · exact lt_trans (hdec b (by omega)) (ih (by omega) (by omega))
    let f : Fin (k ^ Fintype.card V + 1) → (V → Fin k) := fun m ↦ step^[m.1] π₀
    have hinj : Function.Injective f := by
      intro a b hab
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exfalso
        have h1 := hanti hlt (by omega)
        have h2 : H.l1Imbalance u (step^[a.1] π₀) = H.l1Imbalance u (step^[b.1] π₀) :=
          congrArg (H.l1Imbalance u) hab
        linarith
      · exact Fin.ext heq
      · exfalso
        have h1 := hanti hgt (by omega)
        have h2 : H.l1Imbalance u (step^[a.1] π₀) = H.l1Imbalance u (step^[b.1] π₀) :=
          congrArg (H.l1Imbalance u) hab
        linarith
    classical
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin, Fintype.card_fun] at hcard
    omega

end Termination

section OneDim

variable {V : Type*} {k : ℕ}

/-- Single-constraint rebalancing (`main.tex:396-398`): for `d = 1` and a normalized hypergraph,
if block `i₁` exceeds `1 + δ`, then moving a positive-weight vertex from `i₁` to a block `i₂` of
weight at most `1` does not overload `i₂` beyond `1 + δ` and strictly reduces
`L_1^{1 + δ}(Π)`. -/
theorem exists_rebalancing_move_oneDim [Fintype V] (H : WeightedHypergraph V 1)
    (hnorm : H.IsNormalized k) (π : V → Fin k) {i₁ : Fin k}
    (hi₁ : 1 + H.maxVertexWeight < H.blockWeight π i₁ 0) :
    ∃ v : V, ∃ i₂ : Fin k,
      π v = i₁ ∧ i₂ ≠ i₁ ∧ H.blockWeight π i₂ 0 ≤ 1 ∧
        H.blockWeight (moveVertex π v i₂) i₂ 0 ≤ 1 + H.maxVertexWeight ∧
        H.l1Imbalance (1 + H.maxVertexWeight) (moveVertex π v i₂) <
          H.l1Imbalance (1 + H.maxVertexWeight) π := by
  have hδ : 0 ≤ H.maxVertexWeight := H.maxVertexWeight_nonneg
  obtain ⟨i₂, hi₂_ne, hi₂_lt⟩ := hnorm.exists_blockWeight_lt_one π (i₁ := i₁) (j := 0) (by linarith)
  have hpos_sum : 0 < ∑ v ∈ block π i₁, H.vertexWeight v 0 := by
    rw [← H.blockWeight_apply π i₁ 0]
    linarith
  obtain ⟨v, hv_mem, hv_pos⟩ : ∃ v ∈ block π i₁, 0 < H.vertexWeight v 0 := by
    by_contra hno
    push Not at hno
    have hle : ∑ v ∈ block π i₁, H.vertexWeight v 0 ≤ 0 :=
      Finset.sum_nonpos fun w hw ↦ hno w hw
    linarith
  have hv_block : π v = i₁ := mem_block.mp hv_mem
  have hv_le : H.vertexWeight v 0 ≤ H.maxVertexWeight := H.vertexWeight_le_maxVertexWeight v 0
  have ht : i₂ ≠ π v := by rwa [hv_block]
  refine ⟨v, i₂, hv_block, hi₂_ne, hi₂_lt.le, ?_, ?_⟩
  · rw [H.blockWeight_moveVertex_target π v ht 0]
    linarith
  · have hdiff := H.l1Imbalance_moveVertex_sub (1 + H.maxVertexWeight) π v ht
    simp only [blockL1Imbalance_eq_sum, Fin.sum_univ_one] at hdiff
    rw [H.blockWeight_moveVertex_source π v ht 0,
      H.blockWeight_moveVertex_target π v ht 0, hv_block] at hdiff
    have hsrc1 : max (H.blockWeight π i₁ 0 - (1 + H.maxVertexWeight)) 0 =
        H.blockWeight π i₁ 0 - (1 + H.maxVertexWeight) := max_eq_left (by linarith)
    have hsrc2 : max (H.blockWeight π i₁ 0 - H.vertexWeight v 0 - (1 + H.maxVertexWeight)) 0 <
        H.blockWeight π i₁ 0 - (1 + H.maxVertexWeight) :=
      max_lt (by linarith) (by linarith)
    have htgt1 : max (H.blockWeight π i₂ 0 - (1 + H.maxVertexWeight)) 0 = 0 :=
      max_eq_right (by linarith)
    have htgt2 : max (H.blockWeight π i₂ 0 + H.vertexWeight v 0 - (1 + H.maxVertexWeight)) 0 = 0 :=
      max_eq_right (by linarith)
    linarith

/-- Single-constraint rebalancing termination (`main.tex:396-398`): for `d = 1`, iterating any
`L_1^{1+δ}`-reducing move while not `δ`-balanced terminates in fewer than `k ^ |V|` steps at a
`δ`-balanced partition. -/
theorem greedy_rebalancing_oneDim_terminates [Fintype V] (H : WeightedHypergraph V 1)
    (step : (V → Fin k) → (V → Fin k))
    (hstep : ∀ π, ¬ H.IsBalanced H.maxVertexWeight π →
      H.l1Imbalance (1 + H.maxVertexWeight) (step π) <
        H.l1Imbalance (1 + H.maxVertexWeight) π)
    (π₀ : V → Fin k) :
    ∃ n < k ^ Fintype.card V, H.IsBalanced H.maxVertexWeight (step^[n] π₀) := by
  obtain ⟨n, hn, hbal, _⟩ :=
    H.exists_iterate_of_strict_imbalance_decrease (1 + H.maxVertexWeight)
      (H.IsBalanced H.maxVertexWeight) step hstep π₀
  exact ⟨n, hn, hbal⟩

end OneDim

section TwoDim

variable {V : Type*} {k : ℕ}

/-- Core coordinate-asymmetric case of Theorem 1 (`main.tex:423-432`): if block `i₁` exceeds
`u + δ` in dimension `j₀ : Fin 2` and `u ≥ 1 + δ`, then some vertex `v` in block `i₁` can be
moved to a block `i₂ ≠ i₁` (with `c(V_{i₂})_{j₀} ≤ 1`) so that `L_1^u` strictly decreases. -/
private lemma exists_imbalance_reducing_move_twoDim_of_coord [Fintype V]
    (H : WeightedHypergraph V 2) (hnorm : H.IsNormalized k) (π : V → Fin k) {u : ℝ}
    (hu : 1 + H.maxVertexWeight ≤ u) {i₁ : Fin k} {j₀ : Fin 2}
    (hi₁ : u + H.maxVertexWeight < H.blockWeight π i₁ j₀) :
    ∃ v : V, ∃ i₂ : Fin k, π v = i₁ ∧ i₂ ≠ i₁ ∧
      H.l1Imbalance u (moveVertex π v i₂) < H.l1Imbalance u π := by
  let j₁ : Fin 2 := ⟨1 - j₀.1, by omega⟩
  have hj_ne : j₀ ≠ j₁ := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [j₁] at hv
    omega
  have hsum2 : ∀ f : Fin 2 → ℝ, ∑ j : Fin 2, f j = f j₀ + f j₁ := by
    intro f
    fin_cases j₀ <;> simp [j₁, Fin.sum_univ_two, add_comm]
  have hδ : 0 ≤ H.maxVertexWeight := H.maxVertexWeight_nonneg
  -- Step 1: Choose a target block `i₂ ≠ i₁` with `c(V_{i₂})_{j₀} ≤ 1`.
  obtain ⟨i₂, hi₂_ne, hi₂_lt⟩ :=
    hnorm.exists_blockWeight_lt_one π (i₁ := i₁) (j := j₀) (by linarith)
  -- Helper: compute the exact imbalance change from moving `v ∈ V_{i₁}` to `i₂`.
  have hmove_diff : ∀ v : V, π v = i₁ →
      H.l1Imbalance u (moveVertex π v i₂) - H.l1Imbalance u π =
        (max (H.blockWeight π i₁ j₀ - H.vertexWeight v j₀ - u) 0 -
          max (H.blockWeight π i₁ j₀ - u) 0) +
        (max (H.blockWeight π i₁ j₁ - H.vertexWeight v j₁ - u) 0 -
          max (H.blockWeight π i₁ j₁ - u) 0) +
        (max (H.blockWeight π i₂ j₀ + H.vertexWeight v j₀ - u) 0 -
          max (H.blockWeight π i₂ j₀ - u) 0) +
        (max (H.blockWeight π i₂ j₁ + H.vertexWeight v j₁ - u) 0 -
          max (H.blockWeight π i₂ j₁ - u) 0) := by
    intro v hv
    have ht : i₂ ≠ π v := by rwa [hv]
    rw [H.l1Imbalance_moveVertex_sub u π v ht]
    simp only [blockL1Imbalance_eq_sum, hsum2]
    rw [H.blockWeight_moveVertex_source π v ht j₀, H.blockWeight_moveVertex_source π v ht j₁,
      H.blockWeight_moveVertex_target π v ht j₀, H.blockWeight_moveVertex_target π v ht j₁, hv]
    ring
  -- Step 2: Case split on whether `V_{i₁}` has a vertex `v` with `c(v)_{j₀} > c(v)_{j₁}`.
  by_cases hcase : ∃ v ∈ block π i₁, H.vertexWeight v j₁ < H.vertexWeight v j₀
  · -- Case 1: Move `v` with `c(v)_{j₀} > c(v)_{j₁}` from `i₁` to `i₂`.
    obtain ⟨v, hv_mem, hv_gt⟩ := hcase
    have hv_block : π v = i₁ := mem_block.mp hv_mem
    have hv0_le : H.vertexWeight v j₀ ≤ H.maxVertexWeight := H.vertexWeight_le_maxVertexWeight v j₀
    have hv1_nn : 0 ≤ H.vertexWeight v j₁ := H.vertexWeight_nonneg v j₁
    refine ⟨v, i₂, hv_block, hi₂_ne, ?_⟩
    have hdiff := hmove_diff v hv_block
    have ht1 : max (H.blockWeight π i₁ j₀ - H.vertexWeight v j₀ - u) 0 -
        max (H.blockWeight π i₁ j₀ - u) 0 = -H.vertexWeight v j₀ := by
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    have ht2 : max (H.blockWeight π i₁ j₁ - H.vertexWeight v j₁ - u) 0 -
        max (H.blockWeight π i₁ j₁ - u) 0 ≤ 0 := by
      have h := (max_sub_max_sub_bounds (a := H.blockWeight π i₁ j₁ - u) hv1_nn).1
      have heq : H.blockWeight π i₁ j₁ - H.vertexWeight v j₁ - u =
          H.blockWeight π i₁ j₁ - u - H.vertexWeight v j₁ := by ring
      rw [heq]; linarith
    have ht3 : max (H.blockWeight π i₂ j₀ + H.vertexWeight v j₀ - u) 0 -
        max (H.blockWeight π i₂ j₀ - u) 0 = 0 := by
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
    have ht4 : max (H.blockWeight π i₂ j₁ + H.vertexWeight v j₁ - u) 0 -
        max (H.blockWeight π i₂ j₁ - u) 0 ≤ H.vertexWeight v j₁ := by
      have h := (max_add_sub_max_bounds (a := H.blockWeight π i₂ j₁ - u) hv1_nn).2
      have heq : H.blockWeight π i₂ j₁ + H.vertexWeight v j₁ - u =
          H.blockWeight π i₂ j₁ - u + H.vertexWeight v j₁ := by ring
      rwa [heq]
    linarith
  · -- Case 2: `c(v)_{j₁} ≥ c(v)_{j₀}` for all `v ∈ V_{i₁}`, so `c(V_{i₁})_{j₁} > u + δ`.
    push Not at hcase
    have hi₁_other : u + H.maxVertexWeight < H.blockWeight π i₁ j₁ := by
      have hle : H.blockWeight π i₁ j₀ ≤ H.blockWeight π i₁ j₁ := by
        rw [H.blockWeight_apply, H.blockWeight_apply]
        exact Finset.sum_le_sum fun w hw ↦ hcase w hw
      linarith
    have hpos_sum : 0 < ∑ v ∈ block π i₁, H.vertexWeight v j₀ := by
      rw [← H.blockWeight_apply π i₁ j₀]
      linarith
    obtain ⟨v, hv_mem, hv0_pos⟩ : ∃ v ∈ block π i₁, 0 < H.vertexWeight v j₀ := by
      by_contra hno
      push Not at hno
      have hle : ∑ v ∈ block π i₁, H.vertexWeight v j₀ ≤ 0 :=
        Finset.sum_nonpos fun w hw ↦ hno w hw
      linarith
    have hv_block : π v = i₁ := mem_block.mp hv_mem
    have hv0_le : H.vertexWeight v j₀ ≤ H.maxVertexWeight := H.vertexWeight_le_maxVertexWeight v j₀
    have hv1_le : H.vertexWeight v j₁ ≤ H.maxVertexWeight := H.vertexWeight_le_maxVertexWeight v j₁
    have hv1_nn : 0 ≤ H.vertexWeight v j₁ := H.vertexWeight_nonneg v j₁
    refine ⟨v, i₂, hv_block, hi₂_ne, ?_⟩
    have hdiff := hmove_diff v hv_block
    have ht1 : max (H.blockWeight π i₁ j₀ - H.vertexWeight v j₀ - u) 0 -
        max (H.blockWeight π i₁ j₀ - u) 0 = -H.vertexWeight v j₀ := by
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    have ht2 : max (H.blockWeight π i₁ j₁ - H.vertexWeight v j₁ - u) 0 -
        max (H.blockWeight π i₁ j₁ - u) 0 = -H.vertexWeight v j₁ := by
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    have ht3 : max (H.blockWeight π i₂ j₀ + H.vertexWeight v j₀ - u) 0 -
        max (H.blockWeight π i₂ j₀ - u) 0 = 0 := by
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
    have ht4 : max (H.blockWeight π i₂ j₁ + H.vertexWeight v j₁ - u) 0 -
        max (H.blockWeight π i₂ j₁ - u) 0 ≤ H.vertexWeight v j₁ := by
      have h := (max_add_sub_max_bounds (a := H.blockWeight π i₂ j₁ - u) hv1_nn).2
      have heq : H.blockWeight π i₂ j₁ + H.vertexWeight v j₁ - u =
          H.blockWeight π i₂ j₁ - u + H.vertexWeight v j₁ := by ring
      rwa [heq]
    linarith

/-- **Theorem 1** (`theorem:2d`, `main.tex:416-432`): Let `d = 2` and let `π` be a `k`-way
partition of a normalized weighted hypergraph `H`. If `u ≥ 1 + δ` and there is a block `V_1`
with `‖c(V_1)‖_∞ > u + δ`, then it is possible to move a single vertex from `V_1` to another block
such that the `L_1^u` imbalance is strictly reduced. -/
theorem exists_imbalance_reducing_move_twoDim [Fintype V] (H : WeightedHypergraph V 2)
    (hnorm : H.IsNormalized k) (π : V → Fin k) {u : ℝ}
    (hu : 1 + H.maxVertexWeight ≤ u) {i₁ : Fin k}
    (hi₁ : u + H.maxVertexWeight < ‖H.blockWeight π i₁‖) :
    ∃ v : V, ∃ i₂ : Fin k, π v = i₁ ∧ i₂ ≠ i₁ ∧
      H.l1Imbalance u (moveVertex π v i₂) < H.l1Imbalance u π := by
  have hcoord : ∃ j₀ : Fin 2, u + H.maxVertexWeight < H.blockWeight π i₁ j₀ := by
    by_contra hno
    push Not at hno
    have hnn : 0 ≤ u + H.maxVertexWeight := by linarith [H.maxVertexWeight_nonneg]
    have hle : ‖H.blockWeight π i₁‖ ≤ u + H.maxVertexWeight := by
      rw [pi_norm_le_iff_of_nonneg hnn]
      intro j
      rw [Real.norm_of_nonneg (H.blockWeight_nonneg π i₁ j)]
      exact hno j
    linarith
  obtain ⟨j₀, hj₀⟩ := hcoord
  exact H.exists_imbalance_reducing_move_twoDim_of_coord hnorm π hu hj₀

/-- Progress step of **Corollary 1** (`corollary:2d`, `main.tex:443-444`): for `d = 2`, if a
partition `π` is not `2δ`-balanced, then there exists a single-vertex move strictly decreasing
the `L_1^{1 + δ}` imbalance. -/
theorem exists_imbalanceReducingMove_of_not_isBalanced_twoDim [Fintype V]
    (H : WeightedHypergraph V 2) (hnorm : H.IsNormalized k) {π : V → Fin k}
    (hnot : ¬ H.IsBalanced (2 * H.maxVertexWeight) π) :
    ∃ π' : V → Fin k, H.IsImbalanceReducingMove (1 + H.maxVertexWeight) π π' := by
  rw [H.not_isBalanced_iff_exists_norm_gt (by decide) (2 * H.maxVertexWeight) π] at hnot
  obtain ⟨i₁, hi₁⟩ := hnot
  have hi₁' : (1 + H.maxVertexWeight) + H.maxVertexWeight < ‖H.blockWeight π i₁‖ := by
    linarith
  obtain ⟨v, i₂, _, _, hlt⟩ :=
    H.exists_imbalance_reducing_move_twoDim hnorm π le_rfl hi₁'
  exact ⟨moveVertex π v i₂, (H.isImbalanceReducingMove_iff _ _ _).mpr ⟨v, i₂, rfl, hlt⟩⟩

/-- Normal-form characterization for **Corollary 1**: for `d = 2`, any partition admitting no
`L_1^{1+δ}`-reducing single-vertex move is `2δ`-balanced. -/
theorem isBalanced_of_no_imbalanceReducingMove_twoDim [Fintype V]
    (H : WeightedHypergraph V 2) (hnorm : H.IsNormalized k) {π : V → Fin k}
    (hmin : ∀ π' : V → Fin k, ¬ H.IsImbalanceReducingMove (1 + H.maxVertexWeight) π π') :
    H.IsBalanced (2 * H.maxVertexWeight) π := by
  by_contra hnot
  obtain ⟨π', hmove⟩ := H.exists_imbalanceReducingMove_of_not_isBalanced_twoDim hnorm hnot
  exact hmin π' hmove

/-- **Corollary 1** (`corollary:2d`, `main.tex:437-446`, arbitrary move-selector form):
if `d = 2`, then any algorithm that repeatedly applies any move reducing the `L_1^{1 + δ}`
imbalance while the partition is not `2δ`-balanced always terminates in fewer than `k ^ |V|`
steps at a `2δ`-balanced partition. -/
theorem greedy_rebalancing_twoDim_terminates [Fintype V] (H : WeightedHypergraph V 2)
    (step : (V → Fin k) → (V → Fin k))
    (hstep : ∀ π, ¬ H.IsBalanced (2 * H.maxVertexWeight) π →
      H.l1Imbalance (1 + H.maxVertexWeight) (step π) <
        H.l1Imbalance (1 + H.maxVertexWeight) π)
    (π₀ : V → Fin k) :
    ∃ n < k ^ Fintype.card V,
      H.IsBalanced (2 * H.maxVertexWeight) (step^[n] π₀) ∧
      ∀ m < n,
        H.l1Imbalance (1 + H.maxVertexWeight) (step^[m + 1] π₀) <
          H.l1Imbalance (1 + H.maxVertexWeight) (step^[m] π₀) :=
  H.exists_iterate_of_strict_imbalance_decrease (1 + H.maxVertexWeight)
    (H.IsBalanced (2 * H.maxVertexWeight)) step hstep π₀

/-- Existence of a valid single-vertex move selector for **Corollary 1** (`main.tex:438-439`). -/
theorem exists_greedy_rebalancing_step_twoDim [Fintype V] (H : WeightedHypergraph V 2)
    (hnorm : H.IsNormalized k) :
    ∃ step : (V → Fin k) → (V → Fin k),
      (∀ π, ¬ H.IsBalanced (2 * H.maxVertexWeight) π →
        H.IsImbalanceReducingMove (1 + H.maxVertexWeight) π (step π)) ∧
      (∀ π, H.IsBalanced (2 * H.maxVertexWeight) π → step π = π) := by
  classical
  refine ⟨fun π ↦ if h : H.IsBalanced (2 * H.maxVertexWeight) π then π else
      Classical.choose (H.exists_imbalanceReducingMove_of_not_isBalanced_twoDim hnorm h),
    ?_, ?_⟩
  · intro π hnot
    simp only [hnot, ↓reduceDIte]
    exact Classical.choose_spec (H.exists_imbalanceReducingMove_of_not_isBalanced_twoDim hnorm hnot)
  · intro π hbal
    simp only [hbal, ↓reduceDIte]

/-- Well-founded recursive greedy rebalancing algorithm for **Corollary 1** (`main.tex:437-440`):
given any selector `chooseMove` returning an `L_1^{1+δ}`-reducing single-vertex move whenever `π`
is not `2δ`-balanced, recursively apply `chooseMove` until the partition is `2δ`-balanced. -/
noncomputable def greedyRebalanceTwoDim [Fintype V] (H : WeightedHypergraph V 2)
    (chooseMove : ∀ π : V → Fin k, ¬ H.IsBalanced (2 * H.maxVertexWeight) π →
      {π' : V → Fin k // H.IsImbalanceReducingMove (1 + H.maxVertexWeight) π π'})
    (π : V → Fin k) : V → Fin k := by
  classical
  exact (H.wellFounded_flip_isImbalanceReducingMove (1 + H.maxVertexWeight)).fix
    (fun p rec ↦ if h : H.IsBalanced (2 * H.maxVertexWeight) p then p
      else rec (chooseMove p h).1 (chooseMove p h).2)
    π

/-- **Corollary 1** (`corollary:2d`, `main.tex:437-446`, algorithmic correctness):
`greedyRebalanceTwoDim` always terminates at a `2δ`-balanced partition reachable from `π₀` by a
finite sequence of `L_1^{1+δ}`-reducing single-vertex moves. -/
theorem greedyRebalanceTwoDim_spec [Fintype V] (H : WeightedHypergraph V 2)
    (chooseMove : ∀ π : V → Fin k, ¬ H.IsBalanced (2 * H.maxVertexWeight) π →
      {π' : V → Fin k // H.IsImbalanceReducingMove (1 + H.maxVertexWeight) π π'})
    (π₀ : V → Fin k) :
    H.IsBalanced (2 * H.maxVertexWeight) (H.greedyRebalanceTwoDim chooseMove π₀) ∧
      Relation.ReflTransGen (H.IsImbalanceReducingMove (1 + H.maxVertexWeight))
        π₀ (H.greedyRebalanceTwoDim chooseMove π₀) := by
  classical
  refine WellFounded.induction
    (C := fun p ↦ H.IsBalanced (2 * H.maxVertexWeight) (H.greedyRebalanceTwoDim chooseMove p) ∧
      Relation.ReflTransGen (H.IsImbalanceReducingMove (1 + H.maxVertexWeight))
        p (H.greedyRebalanceTwoDim chooseMove p))
    (H.wellFounded_flip_isImbalanceReducingMove (1 + H.maxVertexWeight)) π₀ ?_
  intro p ih
  have hunfold : H.greedyRebalanceTwoDim chooseMove p =
      if h : H.IsBalanced (2 * H.maxVertexWeight) p then p
      else H.greedyRebalanceTwoDim chooseMove (chooseMove p h).1 := by
    unfold greedyRebalanceTwoDim
    rw [WellFounded.fix_eq]
  rw [hunfold]
  split_ifs with hbal
  · exact ⟨hbal, Relation.ReflTransGen.refl⟩
  · obtain ⟨hres_bal, hres_reach⟩ := ih (chooseMove p hbal).1 (chooseMove p hbal).2
    exact ⟨hres_bal, Relation.ReflTransGen.head (chooseMove p hbal).2 hres_reach⟩

/-- **Corollary 1** (`corollary:2d`, `main.tex:437-446`, reachability form): for `d = 2` and any
initial partition `π₀`, there exists a `2δ`-balanced partition reachable from `π₀` via a finite
sequence of `L_1^{1+δ}`-reducing single-vertex moves. -/
theorem exists_greedy_rebalancing_reach_twoDim [Fintype V] (H : WeightedHypergraph V 2)
    (hnorm : H.IsNormalized k) (π₀ : V → Fin k) :
    ∃ π₁ : V → Fin k,
      H.IsBalanced (2 * H.maxVertexWeight) π₁ ∧
      Relation.ReflTransGen (H.IsImbalanceReducingMove (1 + H.maxVertexWeight)) π₀ π₁ := by
  classical
  let chooseMove : ∀ π : V → Fin k, ¬ H.IsBalanced (2 * H.maxVertexWeight) π →
      {π' : V → Fin k // H.IsImbalanceReducingMove (1 + H.maxVertexWeight) π π'} :=
    fun π h ↦
      ⟨Classical.choose (H.exists_imbalanceReducingMove_of_not_isBalanced_twoDim hnorm h),
        Classical.choose_spec (H.exists_imbalanceReducingMove_of_not_isBalanced_twoDim hnorm h)⟩
  exact ⟨H.greedyRebalanceTwoDim chooseMove π₀, H.greedyRebalanceTwoDim_spec chooseMove π₀⟩

/-- Section 4.2 (`main.tex:485-487`) and Section 6.1 (`main.tex:718`): when `d = 2` and
`2δ ≤ ε`, choosing `u = 1 + ε - δ` satisfies `u ≥ 1 + δ` and guarantees that every non-`ε`-balanced
partition admits an `L_1^{1 + ε - δ}`-reducing single-vertex move. -/
theorem exists_imbalanceReducingMove_of_not_eps_balanced_twoDim [Fintype V]
    (H : WeightedHypergraph V 2) (hnorm : H.IsNormalized k) {ε : ℝ}
    (hε : 2 * H.maxVertexWeight ≤ ε) {π : V → Fin k} (hnot : ¬ H.IsBalanced ε π) :
    ∃ π' : V → Fin k, H.IsImbalanceReducingMove (1 + ε - H.maxVertexWeight) π π' := by
  rw [H.not_isBalanced_iff_exists_norm_gt (by decide) ε π] at hnot
  obtain ⟨i₁, hi₁⟩ := hnot
  have hu : 1 + H.maxVertexWeight ≤ 1 + ε - H.maxVertexWeight := by linarith
  have hi₁' : (1 + ε - H.maxVertexWeight) + H.maxVertexWeight < ‖H.blockWeight π i₁‖ := by
    linarith
  obtain ⟨v, i₂, _, _, hlt⟩ := H.exists_imbalance_reducing_move_twoDim hnorm π hu hi₁'
  exact ⟨moveVertex π v i₂, (H.isImbalanceReducingMove_iff _ _ _).mpr ⟨v, i₂, rfl, hlt⟩⟩

/-- Section 4.2 (`main.tex:485-487`) and Section 6.1 (`main.tex:718`): when `d = 2` and
`2δ ≤ ε`, greedy `L_1^{1 + ε - δ}` rebalancing always terminates in fewer than `k ^ |V|` steps at
an `ε`-balanced partition. -/
theorem greedy_rebalancing_twoDim_eps_balanced [Fintype V] (H : WeightedHypergraph V 2)
    {ε : ℝ} (step : (V → Fin k) → (V → Fin k))
    (hstep : ∀ π, ¬ H.IsBalanced ε π →
      H.l1Imbalance (1 + ε - H.maxVertexWeight) (step π) <
        H.l1Imbalance (1 + ε - H.maxVertexWeight) π)
    (π₀ : V → Fin k) :
    ∃ n < k ^ Fintype.card V, H.IsBalanced ε (step^[n] π₀) := by
  obtain ⟨n, hn, hbal, _⟩ :=
    H.exists_iterate_of_strict_imbalance_decrease (1 + ε - H.maxVertexWeight)
      (H.IsBalanced ε) step hstep π₀
  exact ⟨n, hn, hbal⟩

end TwoDim

end WeightedHypergraph

end Papers.arxiv_2605_28333
