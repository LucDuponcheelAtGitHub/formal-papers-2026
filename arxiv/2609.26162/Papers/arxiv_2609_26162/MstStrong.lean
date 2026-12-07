module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_26162.Distributions
public import Papers.arxiv_2609_26162.GraphConnectivity
public import Papers.arxiv_2609_26162.RandomMarkedGraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_26162.GreedyPath
import Papers.arxiv_2609_26162.MstLightSubgraph

/-!
# Strong Upper Bounds for Minimum Spanning Trees (`arXiv:2609.26162`, Section 9)

Strong high-probability and expectation upper bounds for the minimum spanning tree cost `mstCost`
of homogeneous random marked graphs with uniformly bounded edge-cost factor `r(x, y) ≤ B` and
small-argument edge-weight CDF scaling `CdfLogScaling` (Theorem 2.5, lines 433–451).

## Main declarations

- `nuWt`, `nuWt_def`, `nuWt_nonneg`, `muWt`, `muWt_def`, `muWt_nonneg`: inverse-CDF scale sums
  `\nu_{wt}` and `\mu_{wt}` (eq. `(2.31)`).
- `thm_min_cst_strong_prob`: high-probability connectivity and MST upper bound `(2.29)` under
  standing hypotheses `(A)` and `(B)` of Theorem 2.5 without upper-tail moment assumptions on `μW`.
- `thm_min_cst_strong`: joint high-probability `(2.29)` and expectation `(2.30)` upper bounds under
  `(A)`, `(B)`, and finite second moment `Integrable (fun w : ℝ ↦ w ^ 2) μW`.
- `thm_min_cst_strong_not_integrable_counterexample`: genuine counterexample showing that `(2.30)`
  fails under `(A)` and `(B)` alone when `μW` has infinite mean (`∫⁻ ω, ofReal (mstCost r ω) = ⊤`).
- `thm_min_cst_strong_boundary_counterexample`: domain-ill-definedness and lower-index lemma
  for Theorem 2.5 when `np = κ log n` or `j₀ = κ log n / p`

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`):
  - Section 2, Theorem 2.5 (lines 433–451, eqs. `(2.28)`–`(2.31)`):
    `nuWt`, `muWt`, `thm_min_cst_strong_prob`, `thm_min_cst_strong`.
  - Section 9 (lines 1775–1906): greedy minimum-weight path exploration, binomial unexplored-degree
    bounds, conditional order-statistic domination, truncated one-sided Hoeffding concentration,
    and light-subgraph tree completion (`GreedyPath.lean`).

## Formalization notes

- In `arXiv:2609.26162v1`, Theorem 2.5 (lines 433–451, eq. `(2.30)`) states a finite expectation
  upper bound for `\tau_n` under hypotheses `(A)` and `(B)`, which constrain `F(x)` only near `0`
  (`(0, x_0)`). In Section 9, line 1903 invokes Cauchy–Schwarz on `E_{nice}^c`, which requires
  `\mathbb{E}[W^2] < \infty`. Without a moment assumption on `W`, `thm_min_cst_strong_prob`
  establishes `(2.29)` unconditionally, `thm_min_cst_strong_not_integrable_counterexample` exhibits
  a probability measure `μW` satisfying `(A)` and `(B)` for which `\mathbb{E}[\tau_n] = +\infty`
  for all `n \ge 2` and `p \in (0, 1)`, and `thm_min_cst_strong` proves `(2.30)` under
  `Integrable (fun w : ℝ ↦ w ^ 2) μW`.
- In `arXiv:2609.26162v1`, Theorem 2.5 (lines 440–450, eqs. `(2.29)`–`(2.31)`) permits
  `np = \kappa \log n` and indexes `\nu_{wt}` and `\mu_{wt}` from `j = \kappa \log n / p`, so
  `\varphi_n = H(\kappa \log n / (np))` and the initial summand `H(\kappa \log n / (jp))` hit
  `H(1) := \max \{x > 0 : F(x) \le 1\}`, which does not exist in `ℝ` for any probability measure
  (`{x > 0 : F(x) \le 1} = (0, \infty)` is not bounded above), while `nuWt` and `muWt` become
  empty sums at `np = \kappa \log n` (making `\nu_{wt}^2 / (\kappa \mu_{wt})` an indeterminate
  `0 / 0`; `thm_min_cst_strong_boundary_counterexample`). Following Section 9 (lines 1793, 1804,
  1895), `thm_min_cst_strong_prob` and `thm_min_cst_strong` require `4 * κ * Real.log n / n ≤ p`
  and index from `Nat.floor (κ * Real.log n / p) + 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Inverse-CDF Sums `nuWt` and `muWt` -/

section ScaleSums

/-- Sum `ν_wt` of inverse-CDF edge-weight scales, indexed over `j ∈ [⌊κ * log n / p⌋ + 1, n - 1]`
so `κ / (j * p) ∈ (0, 1)` on every summand. -/
@[expose] def nuWt (μW : Measure ℝ) (κ : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (Nat.floor (κ * Real.log n / p) + 1) n, invCdf μW (κ / ((j : ℝ) * p))

/-- Definitional unfolding of `nuWt`. -/
theorem nuWt_def (μW : Measure ℝ) (κ : ℝ) (n : ℕ) (p : ℝ) :
    nuWt μW κ n p =
      ∑ j ∈ Finset.Ico (Nat.floor (κ * Real.log n / p) + 1) n, invCdf μW (κ / ((j : ℝ) * p)) := by
  rfl

/-- `nuWt` is everywhere nonnegative. -/
theorem nuWt_nonneg (μW : Measure ℝ) (κ : ℝ) (n : ℕ) (p : ℝ) : 0 ≤ nuWt μW κ n p :=
  Finset.sum_nonneg fun _ _ ↦ invCdf_nonneg μW _

/-- Sum `μ_wt` of squared logarithmic inverse-CDF scales, indexed over
`j ∈ [⌊κ * log n / p⌋ + 1, n - 1]` so `κ * log n / (j * p) ∈ (0, 1)`. -/
@[expose] def muWt (μW : Measure ℝ) (κ : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (Nat.floor (κ * Real.log n / p) + 1) n,
    (invCdf μW (κ * Real.log n / ((j : ℝ) * p))) ^ 2

/-- Definitional unfolding of `muWt`. -/
theorem muWt_def (μW : Measure ℝ) (κ : ℝ) (n : ℕ) (p : ℝ) :
    muWt μW κ n p =
      ∑ j ∈ Finset.Ico (Nat.floor (κ * Real.log n / p) + 1) n,
        (invCdf μW (κ * Real.log n / ((j : ℝ) * p))) ^ 2 := by
  rfl

/-- `muWt` is everywhere nonnegative. -/
theorem muWt_nonneg (μW : Measure ℝ) (κ : ℝ) (n : ℕ) (p : ℝ) : 0 ≤ muWt μW κ n p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma log_ge_one_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma muWt_pos (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Set.Iic 0) = 0)
    {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 8 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hp_lb : 4 * κ * Real.log n / n ≤ p) : 0 < muWt μW κ n p := by
  have hp_pos : 0 < p := hp.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [log_ge_one_of_four_le (by omega : 4 ≤ n)]
  have hdiv_le : κ * Real.log n / p ≤ (n : ℝ) / 4 := by
    rw [div_le_iff₀ hp_pos]; have h1 := mul_le_mul_of_nonneg_left hp_lb hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at h1; linarith
  have hfloor_le : (Nat.floor (κ * Real.log n / p) : ℝ) ≤ (n : ℝ) / 4 :=
    (Nat.floor_le (by positivity)).trans hdiv_le
  have hmem : n - 1 ∈ Finset.Ico (Nat.floor (κ * Real.log n / p) + 1) n := by
    rw [Finset.mem_Ico]; have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt_r : (Nat.floor (κ * Real.log n / p) : ℝ) + 1 < (n : ℝ) - 1 := by linarith
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub (by omega : 1 ≤ n)] at hlt_r
    exact ⟨(Nat.cast_lt.mp hlt_r).le, by omega⟩
  have hj_gt : κ * Real.log n / p < ((n - 1 : ℕ) : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ico.mp hmem).1)
  have hj_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hz_lt1 : κ * Real.log n / (((n - 1 : ℕ) : ℝ) * p) < 1 :=
    (div_lt_one (mul_pos hj_pos hp_pos)).mpr ((div_lt_iff₀ hp_pos).mp hj_gt)
  rw [muWt_def]
  exact (sq_pos_of_pos (invCdf_pos μW hW_pos (by positivity) hz_lt1)).trans_le
    (Finset.single_le_sum (f := fun j : ℕ ↦ (invCdf μW (κ * Real.log n / ((j : ℝ) * p))) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem)

private lemma sum_mStep_scales_le (μW : Measure ℝ) {κ_path κ lam_z : ℝ}
    (hκ_path32 : 32 ≤ κ_path) (hκ_lam : 16 * lam_z ≤ κ_path) (hlam_pos : 0 < lam_z)
    (hκ_ge : 2 * κ_path ≤ κ) {n : ℕ} (hn : 8 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hp_lb : 4 * κ * Real.log n / n ≤ p) :
    let J_path := Nat.floor (κ_path * Real.log n / p) + 1
    (∑ q ∈ Finset.Ico J_path n,
        invCdf μW (1 / (Nat.floor ((q : ℝ) * p / 2) : ℝ)) ≤ 2 * nuWt μW κ n p) ∧
      (∑ q ∈ Finset.Ico J_path n,
        (invCdf μW (lam_z * Real.log n / (Nat.floor ((q : ℝ) * p / 2) : ℝ))) ^ 2 ≤
          2 * muWt μW κ n p) := by
  intro J_path; let J₀ := Nat.floor (κ * Real.log n / p) + 1; have hp_pos : 0 < p := hp.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := log_ge_one_of_four_le (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hκ_path_pos : 0 < κ_path := by linarith
  have hκ_pos : 0 < κ := by linarith
  have hJ_le : J_path ≤ J₀ := Nat.add_le_add_right (Nat.floor_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le) hp_pos.le)) 1
  have hκ_div_ge : 64 ≤ κ * Real.log n / p := by rw [le_div_iff₀ hp_pos]; nlinarith [hp.2]
  have hdiv_le_n : 4 * (κ * Real.log n / p) ≤ (n : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hp_pos]; have h1 := mul_le_mul_of_nonneg_left hp_lb hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at h1; linarith
  have h2J₀_r : 2 * (J₀ : ℝ) ≤ 3 * (κ * Real.log n / p) := by
    have hf := Nat.floor_le (by positivity : 0 ≤ κ * Real.log n / p)
    have hJ₀_r : (J₀ : ℝ) = (Nat.floor (κ * Real.log n / p) : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have h2J₀_lt_n : 2 * J₀ < n := by exact_mod_cast (show (2 * J₀ : ℝ) < (n : ℝ) by linarith)
  have hJ₀_lt_n : J₀ ≤ n := by omega
  have hm_lb : ∀ q : ℕ, J_path ≤ q → (q : ℝ) * p / 4 ≤ (Nat.floor ((q : ℝ) * p / 2) : ℝ) := by
    intro q hq; have hq_gt := (Nat.lt_floor_add_one (κ_path * Real.log n / p)).trans_le
      (by exact_mod_cast hq : (Nat.floor (κ_path * Real.log n / p) : ℝ) + 1 ≤ q)
    have hqp : 32 ≤ (q : ℝ) * p := by have := (div_lt_iff₀ hp_pos).mp hq_gt; nlinarith [hp.2]
    linarith [(Nat.sub_one_lt_floor ((q : ℝ) * p / 2)).le]
  have hj_lt1 : ∀ j ∈ Finset.Ico J₀ n,
      κ / ((j : ℝ) * p) < 1 ∧ κ * Real.log n / ((j : ℝ) * p) < 1 := fun j hj ↦ by
    have hj_gt : κ * Real.log n / p < (j : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ico.mp hj).1)
    have hjp : κ * Real.log n < (j : ℝ) * p := (div_lt_iff₀ hp_pos).mp hj_gt
    have hj_pos : (0 : ℝ) < (j : ℝ) := (div_pos (mul_pos hκ_pos hlog_pos) hp_pos).trans hj_gt
    exact ⟨(div_lt_one (mul_pos hj_pos hp_pos)).mpr (by nlinarith),
      (div_lt_one (mul_pos hj_pos hp_pos)).mpr hjp⟩
  let shift : ℕ ↪ ℕ := ⟨fun q ↦ q + (J₀ - J_path), fun _ _ h ↦ Nat.add_right_cancel h⟩
  have hshift_apply : ∀ q : ℕ, shift q = q + (J₀ - J_path) := fun _ ↦ rfl
  have hshift_sub : (Finset.Ico J_path J₀).map shift ⊆ Finset.Ico J₀ n := fun j hj ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hj; obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hq
    rw [hshift_apply, Finset.mem_Ico]; omega
  have hshift_ineq : ∀ q ∈ Finset.Ico J_path J₀,
      1 / (Nat.floor ((q : ℝ) * p / 2) : ℝ) ≤ κ / (((shift q : ℕ) : ℝ) * p) ∧
        lam_z * Real.log n / (Nat.floor ((q : ℝ) * p / 2) : ℝ) ≤
          κ * Real.log n / (((shift q : ℕ) : ℝ) * p) := fun q hq ↦ by
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hq
    have hq_gt : κ_path * Real.log n / p < (q : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hq1)
    have hq_pos : (0 : ℝ) < (q : ℝ) := (div_pos (mul_pos hκ_path_pos hlog_pos) hp_pos).trans hq_gt
    have hsq_lt : ((shift q : ℕ) : ℝ) < 2 * (J₀ : ℝ) := by
      rw [hshift_apply]; exact_mod_cast (show q + (J₀ - J_path) < 2 * J₀ by omega)
    have hsq_pos : (0 : ℝ) < ((shift q : ℕ) : ℝ) := by
      rw [hshift_apply]; exact_mod_cast (show 0 < q + (J₀ - J_path) by omega)
    have hratio : ((shift q : ℕ) : ℝ) * κ_path ≤ 3 * κ * (q : ℝ) := by
      have h1 : ((shift q : ℕ) : ℝ) ≤ 3 * (κ * Real.log n / p) := by linarith
      have h2 : 3 * (κ * Real.log n / p) * κ_path = 3 * κ * (κ_path * Real.log n / p) := by ring
      nlinarith [mul_le_mul_of_nonneg_right h1 hκ_path_pos.le]
    have hm_pos : 0 < (Nat.floor ((q : ℝ) * p / 2) : ℝ) :=
      (div_pos (mul_pos hq_pos hp_pos) (by norm_num)).trans_le (hm_lb q hq1)
    have h1_le : 1 / (Nat.floor ((q : ℝ) * p / 2) : ℝ) ≤ 4 / ((q : ℝ) * p) := by
      rw [div_le_div_iff₀ hm_pos (mul_pos hq_pos hp_pos)]; linarith [hm_lb q hq1]
    have h4_sq : 4 * ((shift q : ℕ) : ℝ) ≤ κ * (q : ℝ) := by
      nlinarith [hratio, mul_le_mul_of_nonneg_left hκ_path32 hsq_pos.le]
    have hlam_sq : 4 * lam_z * ((shift q : ℕ) : ℝ) ≤ κ * (q : ℝ) := by
      nlinarith [hratio, mul_le_mul_of_nonneg_left hκ_lam hsq_pos.le]
    have h4_le : 4 / ((q : ℝ) * p) ≤ κ / (((shift q : ℕ) : ℝ) * p) := by
      rw [div_le_div_iff₀ (mul_pos hq_pos hp_pos) (mul_pos hsq_pos hp_pos)]
      nlinarith [mul_le_mul_of_nonneg_right h4_sq hp_pos.le]
    have hlam_le : lam_z * Real.log n / (Nat.floor ((q : ℝ) * p / 2) : ℝ) ≤
        κ * Real.log n / (((shift q : ℕ) : ℝ) * p) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (hm_lb q hq1)).trans ?_
      rw [div_div_eq_mul_div, mul_comm _ (4 : ℝ), ← mul_assoc,
        div_le_div_iff₀ (mul_pos hq_pos hp_pos) (mul_pos hsq_pos hp_pos)]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlam_sq hlog_pos.le) hp_pos.le
      linarith [show 4 * lam_z * ((shift q : ℕ) : ℝ) * Real.log n * p =
        4 * lam_z * Real.log n * (((shift q : ℕ) : ℝ) * p) by ring,
        show κ * (q : ℝ) * Real.log n * p = κ * Real.log n * ((q : ℝ) * p) by ring]
    exact ⟨h1_le.trans h4_le, hlam_le⟩
  have htail_ineq : ∀ q ∈ Finset.Ico J₀ n,
      1 / (Nat.floor ((q : ℝ) * p / 2) : ℝ) ≤ κ / ((q : ℝ) * p) ∧
        lam_z * Real.log n / (Nat.floor ((q : ℝ) * p / 2) : ℝ) ≤
          κ * Real.log n / ((q : ℝ) * p) := fun q hq ↦ by
    have hqJ : J_path ≤ q := hJ_le.trans (Finset.mem_Ico.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) :=
      by exact_mod_cast (show 0 < q by have := (Finset.mem_Ico.mp hq).1; omega)
    have hm_pos : 0 < (Nat.floor ((q : ℝ) * p / 2) : ℝ) :=
      (div_pos (mul_pos hq_pos hp_pos) (by norm_num)).trans_le (hm_lb q hqJ)
    have h1_le : 1 / (Nat.floor ((q : ℝ) * p / 2) : ℝ) ≤ 4 / ((q : ℝ) * p) := by
      rw [div_le_div_iff₀ hm_pos (mul_pos hq_pos hp_pos)]; linarith [hm_lb q hqJ]
    exact ⟨h1_le.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)),
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (hm_lb q hqJ)).trans <| by
        rw [div_div_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)⟩
  rw [← Finset.Ico_union_Ico_eq_Ico hJ_le hJ₀_lt_n,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive J_path J₀ n),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive J_path J₀ n)]
  refine ⟨?_, ?_⟩
  · have hs1 : ∑ q ∈ Finset.Ico J_path J₀, invCdf μW (1 / (Nat.floor ((q : ℝ) * p / 2) : ℝ)) ≤
        nuWt μW κ n p :=
      (Finset.sum_le_sum (g := fun q : ℕ ↦ invCdf μW (κ / (((shift q : ℕ) : ℝ) * p)))
        fun q hq ↦ by
          have hlt := (hj_lt1 (shift q) (hshift_sub (Finset.mem_map_of_mem shift hq))).1
          exact invCdf_mono_Iio_one μW ((hshift_ineq q hq).1.trans_lt hlt) hlt
            (hshift_ineq q hq).1).trans <| by
        rw [← Finset.sum_map (Finset.Ico J_path J₀) shift
          (fun j : ℕ ↦ invCdf μW (κ / ((j : ℝ) * p))), nuWt_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hshift_sub fun _ _ _ ↦ invCdf_nonneg μW _
    have hs2 : ∑ q ∈ Finset.Ico J₀ n, invCdf μW (1 / (Nat.floor ((q : ℝ) * p / 2) : ℝ)) ≤
        nuWt μW κ n p := by
      rw [nuWt_def]; refine Finset.sum_le_sum fun q hq ↦ ?_
      exact invCdf_mono_Iio_one μW ((htail_ineq q hq).1.trans_lt (hj_lt1 q hq).1)
        (hj_lt1 q hq).1 (htail_ineq q hq).1
    linarith
  · have hs1 : ∑ q ∈ Finset.Ico J_path J₀,
        (invCdf μW (lam_z * Real.log n / (Nat.floor ((q : ℝ) * p / 2) : ℝ))) ^ 2 ≤
        muWt μW κ n p :=
      (Finset.sum_le_sum
        (g := fun q : ℕ ↦ (invCdf μW (κ * Real.log n / (((shift q : ℕ) : ℝ) * p))) ^ 2)
        fun q hq ↦ by
          have hlt := (hj_lt1 (shift q) (hshift_sub (Finset.mem_map_of_mem shift hq))).2
          exact pow_le_pow_left₀ (invCdf_nonneg μW _)
            (invCdf_mono_Iio_one μW ((hshift_ineq q hq).2.trans_lt hlt) hlt
              (hshift_ineq q hq).2) 2).trans <| by
        rw [← Finset.sum_map (Finset.Ico J_path J₀) shift
          (fun j : ℕ ↦ (invCdf μW (κ * Real.log n / ((j : ℝ) * p))) ^ 2), muWt_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hshift_sub fun _ _ _ ↦ sq_nonneg _
    have hs2 : ∑ q ∈ Finset.Ico J₀ n,
        (invCdf μW (lam_z * Real.log n / (Nat.floor ((q : ℝ) * p / 2) : ℝ))) ^ 2 ≤
        muWt μW κ n p := by
      rw [muWt_def]; refine Finset.sum_le_sum fun q hq ↦ pow_le_pow_left₀ (invCdf_nonneg μW _)
        (invCdf_mono_Iio_one μW ((htail_ineq q hq).2.trans_lt (hj_lt1 q hq).2)
          (hj_lt1 q hq).2 (htail_ineq q hq).2) 2
    linarith

end ScaleSums

/-! ### 2. Strong High-Probability and Expectation MST Bounds (Theorem 2.5) -/

section StrongMstBounds

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma exp_neg_mul_log_eq {x α : ℝ} (hx : 0 < x) :
    Real.exp (-α * Real.log x) = 1 / x ^ α := by
  rw [show Real.exp (-α * Real.log x) = x ^ (-α) by rw [Real.rpow_def_of_pos hx]; congr 1; ring,
    Real.rpow_neg hx.le, one_div]

private lemma five_div_rpow3_le {n : ℕ} (hn16 : 16 ≤ n) {γ : ℝ} :
    5 / (n : ℝ) ^ (γ + 3) ≤ 1 / (n : ℝ) ^ (1 + γ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hn2_ge : (5 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hr_pos : 0 < (n : ℝ) ^ (1 + γ) := Real.rpow_pos_of_pos hn_pos (1 + γ)
  have hmul := mul_le_mul_of_nonneg_right hn2_ge hr_pos.le
  have hr3 : (n : ℝ) ^ (γ + 3) = (n : ℝ) ^ 2 * (n : ℝ) ^ (1 + γ) := by
    rw [show (γ + 3 : ℝ) = 2 + (1 + γ) by ring, Real.rpow_add hn_pos, Real.rpow_two]
  rw [hr3, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hn_pos) hr_pos) hr_pos, one_mul]
  exact hmul

private lemma mst_strong_core {B D x₀ θ γ κ_min : ℝ} (hB : 0 < B) (hγ : 0 < γ)
    (hκ_min : 0 < κ_min) (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Set.Iic 0) = 0) (hscale : CdfLogScaling μW D x₀ θ) :
    ∃ κ ≥ κ_min, ∃ N₀ ≥ 8,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 → 4 * κ * Real.log n / n ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) → (∀ x y, r x y ≤ B) →
        let φ_n := invCdf μW (κ * Real.log n / ((n : ℝ) * p))
        let ν_wt := nuWt μW κ n p
        let μ_wt := muWt μW κ n p
        (graphMeasure μX μW (fun _ : Edge n ↦ p)).real
          (eventConn ∅ ∩ {ω | mstCost r ω ≤ κ * ν_wt + κ * φ_n * Real.log n / p})ᶜ ≤
          1 / (n : ℝ) ^ (1 + γ) + Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt)) := by
  let lam_z : ℝ := γ + 4
  obtain ⟨γ_z, hγ_z, N_z, hz_min⟩ := lemma_z_min μW hW_pos hscale (lam := lam_z) (by positivity)
  obtain ⟨lam_L, hlam_L, K_L, hK_L1, M_L, _, N_L, hLight⟩ :=
    lightSubgraph_connected_and_deg (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (B := B ^ 2) (by positivity) (γ + 3)
      (by positivity)
  obtain ⟨κ_path, hκp_γz, hκp_lam, hκp_32⟩ : ∃ κ_path : ℝ,
      4 * γ_z + 4 ≤ κ_path ∧ 16 * lam_z + 16 ≤ κ_path ∧ 32 * (γ + 5) ≤ κ_path :=
    ⟨max (max (4 * γ_z + 4) (16 * lam_z + 16)) (32 * (γ + 5)),
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨κ, hκ_ge, hκ_2p, hκ_Bγ, hκ_γz2, hκ_KL, hκ_ML, hκ_lamL⟩ : ∃ κ : ℝ,
      κ_min ≤ κ ∧ 2 * κ_path ≤ κ ∧ 4 * B * γ_z ≤ κ ∧ 2 / γ_z ^ 2 ≤ κ ∧
        4 * K_L * κ_path ≤ κ ∧ M_L ≤ κ ∧ lam_L ≤ κ := by
    refine ⟨max κ_min (max (max (2 * κ_path) (max (4 * B * γ_z) (2 / γ_z ^ 2)))
      (max (4 * K_L * κ_path) (max M_L lam_L))), le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  have hκ_pos : 0 < κ := hκ_min.trans_le hκ_ge
  refine ⟨κ, hκ_ge, max (max N_z N_L) 16, le_trans (by norm_num) (le_max_right _ _),
    fun {n} hn {p} hp hp_lb {S} _ μX _ {r} hr_meas hr_pos hr_symm hr_le ↦ ?_⟩
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn; have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_pos : 0 < p := hp.1; have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have hlog1 : 1 ≤ Real.log (n : ℝ) := log_ge_one_of_four_le (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
  have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW fun _ ↦ hpIcc
  have : IsProbabilityMeasure (bwMeasure n p μW) := isProbabilityMeasure_bwMeasure n hpIcc μW
  let φ_n := invCdf μW (κ * Real.log n / ((n : ℝ) * p))
  let φ_L := invCdf μW (lam_L * Real.log n / ((n : ℝ) * p))
  let ν_wt := nuWt μW κ n p; let μ_wt := muWt μW κ n p
  have hnp_ge : 4 * κ * Real.log n ≤ (n : ℝ) * p := by
    have h1 := mul_le_mul_of_nonneg_left hp_lb hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at h1
  have hκ_np : κ * Real.log n / ((n : ℝ) * p) ≤ 1 / 4 := by
    rw [div_le_iff₀ (mul_pos hn_pos hp_pos)]; linarith
  have hκ_np_lt1 : κ * Real.log n / ((n : ℝ) * p) < 1 := hκ_np.trans_lt (by norm_num)
  have hφL_le : φ_L ≤ φ_n :=
    have hle := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_lamL hlog_pos.le)
      (by positivity : 0 ≤ (n : ℝ) * p)
    invCdf_mono_Iio_one μW (hle.trans_lt hκ_np_lt1) hκ_np_lt1 hle
  let J_path : ℕ := Nat.floor (κ_path * Real.log n / p) + 1; let k : ℕ := n - J_path
  have hJp_div_ge : 32 ≤ κ_path * Real.log n / p := by
    rw [le_div_iff₀ hp_pos]; nlinarith [hp.2, hκp_32]
  have hJp_le_2 : (J_path : ℝ) ≤ 2 * (κ_path * Real.log n / p) := by
    have hf := Nat.floor_le (by positivity : 0 ≤ κ_path * Real.log n / p)
    have hJr : (J_path : ℝ) = (Nat.floor (κ_path * Real.log n / p) : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hJp_le_n4 : (J_path : ℝ) ≤ (n : ℝ) / 4 + 1 := by
    have hf := Nat.floor_le (by positivity : 0 ≤ κ_path * Real.log n / p)
    have hJr : (J_path : ℝ) = (Nat.floor (κ_path * Real.log n / p) : ℝ) + 1 := by exact_mod_cast rfl
    have hdiv : κ_path * Real.log n / p ≤ (n : ℝ) / 8 := by
      rw [div_le_iff₀ hp_pos]; nlinarith [hκ_2p, hnp_ge]
    linarith
  have hJp_lt : J_path + 2 ≤ n := by
    have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    exact_mod_cast (show (J_path : ℝ) + 2 ≤ (n : ℝ) by linarith)
  have hk_pos : 1 ≤ k := by omega
  have hk_lt : k < n := by omega
  let rev : Fin k ≃ {q : ℕ // q ∈ Finset.Ico J_path n} :=
    ⟨fun i ↦ ⟨n - 1 - i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩,
      fun q ↦ ⟨n - 1 - q.1, by have := Finset.mem_Ico.mp q.2; omega⟩,
      fun i ↦ by ext; dsimp; omega, fun q ↦ by ext; dsimp; have := Finset.mem_Ico.mp q.2; omega⟩
  have hsum_rev : ∀ g : ℕ → ℝ, (∑ i : Fin k, g (n - 1 - i.1)) = ∑ q ∈ Finset.Ico J_path n, g q :=
    fun g ↦ by rw [← Finset.sum_coe_sort (Finset.Ico J_path n) g, ← Equiv.sum_comp rev]; rfl
  have hm_ge : ∀ i : Fin k, (mStep n p i.1 : ℝ) ≥ γ_z * Real.log n := fun i ↦ by
    have hqJ : (Nat.floor (κ_path * Real.log n / p) : ℝ) + 1 ≤ ((n - 1 - i.1 : ℕ) : ℝ) := by
      exact_mod_cast (show J_path ≤ n - 1 - i.1 by omega)
    have hqp : κ_path * Real.log n < ((n - 1 - i.1 : ℕ) : ℝ) * p :=
      (div_lt_iff₀ hp_pos).mp ((Nat.lt_floor_add_one _).trans_le hqJ)
    rw [mStep_def]; linarith [(Nat.sub_one_lt_floor (((n - 1 - i.1 : ℕ) : ℝ) * p / 2)).le,
      mul_le_mul_of_nonneg_right hκp_γz hlog_pos.le]
  have hm_pos : ∀ i : Fin k, 1 ≤ mStep n p i.1 := fun i ↦
    (hz_min n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) (mStep n p i.1) (hm_ge i)).1
  let s : Fin k → ℝ := fun i ↦ invCdf μW (lam_z * Real.log n / (mStep n p i.1 : ℝ))
  let t_sc : Fin k → ℝ := fun i ↦ invCdf μW (1 / (mStep n p i.1 : ℝ))
  have hz_props : ∀ i : Fin k,
      (minLaw μW (mStep n p i.1)).real {x | 2 * s i < x} ≤ Real.exp (-lam_z * Real.log n) ∧
      0 < (minLaw μW (mStep n p i.1)).real {x | x ≤ 2 * s i} ∧
      (∫ x in {x | x ≤ 2 * s i}, x ∂(minLaw μW (mStep n p i.1))) /
        (minLaw μW (mStep n p i.1)).real {x | x ≤ 2 * s i} ≤ γ_z * t_sc i := fun i ↦ by
    let _ : Nonempty (Fin (mStep n p i.1)) := ⟨⟨0, hm_pos i⟩⟩
    have : IsProbabilityMeasure (minLaw μW (mStep n p i.1)) :=
      isProbabilityMeasure_minLaw μW (mStep n p i.1)
    have hz := (hz_min n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
      (mStep n p i.1) (hm_ge i)).2
    rw [← minLaw_of_one_le μW (hm_pos i)] at hz
    have htail : (minLaw μW (mStep n p i.1)).real (Set.Ioi (2 * s i)) ≤
        Real.exp (-lam_z * Real.log n) := by
      rw [minLaw_real_Ioi μW (hm_pos i) (2 * s i)]; exact hz.1
    have hexp_lt1 : Real.exp (-lam_z * Real.log n) < 1 :=
      Real.exp_lt_one_iff.mpr (by dsimp [lam_z]; nlinarith)
    have hs_add := measureReal_add_measureReal_compl
      (measurableSet_Iic (a := 2 * s i)) (μ := minLaw μW (mStep n p i.1))
    rw [probReal_univ, Set.compl_Iic] at hs_add
    exact ⟨htail, show 0 < (minLaw μW (mStep n p i.1)).real (Set.Iic (2 * s i)) by linarith, hz.2.2⟩
  have hscales := sum_mStep_scales_le μW (κ_path := κ_path) (κ := κ) (lam_z := lam_z)
    (by linarith) (by linarith) (by positivity) hκ_2p (by omega) hp hp_lb
  have hmean_sum : ∑ i : Fin k, (∫ x in {x | x ≤ 2 * s i}, x ∂(minLaw μW (mStep n p i.1))) /
      (minLaw μW (mStep n p i.1)).real {x | x ≤ 2 * s i} ≤ 2 * γ_z * ν_wt := by
    refine (Finset.sum_le_sum fun i _ ↦ (hz_props i).2.2).trans ?_; rw [← Finset.mul_sum]
    have htr : (∑ i : Fin k, t_sc i) = ∑ q ∈ Finset.Ico J_path n,
        invCdf μW (1 / (Nat.floor ((q : ℝ) * p / 2) : ℝ)) :=
      hsum_rev fun q ↦ invCdf μW (1 / (Nat.floor ((q : ℝ) * p / 2) : ℝ))
    rw [htr]; nlinarith [hscales.1]
  have hS2_le : ∑ i : Fin k, (s i) ^ 2 ≤ 2 * μ_wt := by
    have hsr : (∑ i : Fin k, (s i) ^ 2) = ∑ q ∈ Finset.Ico J_path n,
        (invCdf μW (lam_z * Real.log n / (Nat.floor ((q : ℝ) * p / 2) : ℝ))) ^ 2 :=
      hsum_rev fun q ↦ (invCdf μW (lam_z * Real.log n / (Nat.floor ((q : ℝ) * p / 2) : ℝ))) ^ 2
    exact hsr.trans_le hscales.2
  have hS2_pos : 0 < ∑ i : Fin k, (s i) ^ 2 := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
      have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith
    have hm0_gt : lam_z * Real.log n < (mStep n p 0 : ℝ) := by
      have hm_eq : (mStep n p 0 : ℝ) = (Nat.floor (((n - 1 : ℕ) : ℝ) * p / 2) : ℝ) := by
        rw [mStep_def]; rfl
      have hfl : ((n - 1 : ℕ) : ℝ) * p / 2 - 1 < (Nat.floor (((n - 1 : ℕ) : ℝ) * p / 2) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hκ_lam1 : lam_z + 1 ≤ κ := by linarith [hκp_lam, hκ_2p]
      have hn1_p : (n : ℝ) * p / 4 ≤ ((n - 1 : ℕ) : ℝ) * p / 2 := by
        have h := mul_le_mul_of_nonneg_right hn1_ge hp_pos.le; linarith
      have hmul : (lam_z + 1) * Real.log n ≤ κ * Real.log n :=
        mul_le_mul_of_nonneg_right hκ_lam1 hlog_pos.le
      rw [add_mul, one_mul] at hmul
      linarith
    have hm0_pos : (0 : ℝ) < (mStep n p 0 : ℝ) := by exact_mod_cast hm_pos i₀
    have hs0 : (s i₀) ^ 2 = (invCdf μW (lam_z * Real.log n / (mStep n p 0 : ℝ))) ^ 2 := rfl
    have h0_pos : 0 < (invCdf μW (lam_z * Real.log n / (mStep n p 0 : ℝ))) ^ 2 :=
      sq_pos_of_pos (invCdf_pos μW hW_pos (by positivity) ((div_lt_one hm0_pos).mpr hm0_gt))
    rw [← hs0] at h0_pos
    exact h0_pos.trans_le (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hμ_pos : 0 < μ_wt := muWt_pos μW hW_pos hκ_pos (by omega) hp hp_lb
  let ε : ℝ := 2 * γ_z * ν_wt
  have hε_nn : 0 ≤ ε := mul_nonneg (by positivity) (nuWt_nonneg μW κ n p)
  have hhoeff_exp : Real.exp (-ε ^ 2 / (2 * ∑ i : Fin k, (s i) ^ 2)) ≤
      Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -ε ^ 2 / (2 * ∑ i : Fin k, (s i) ^ 2) ≤ -(4 * γ_z ^ 2 * ν_wt ^ 2) / (4 * μ_wt) := by
      rw [neg_div, neg_div, neg_le_neg_iff, show ε ^ 2 = 4 * γ_z ^ 2 * ν_wt ^ 2 by dsimp [ε]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : -(4 * γ_z ^ 2 * ν_wt ^ 2) / (4 * μ_wt) ≤ -2 * (ν_wt ^ 2) / (κ * μ_wt) := by
      rw [show -(4 * γ_z ^ 2 * ν_wt ^ 2) / (4 * μ_wt) = -(4 * γ_z ^ 2 * ν_wt ^ 2 / (4 * μ_wt))
          by ring,
        show -2 * (ν_wt ^ 2) / (κ * μ_wt) = -(2 * ν_wt ^ 2 / (κ * μ_wt)) by ring, neg_le_neg_iff,
        div_le_div_iff₀ (mul_pos hκ_pos hμ_pos) (mul_pos (by norm_num : (0 : ℝ) < 4) hμ_pos)]
      have h2κ : 2 ≤ γ_z ^ 2 * κ := by
        linarith [(div_le_iff₀ (sq_pos_of_pos hγ_z)).mp hκ_γz2]
      have hmul := mul_le_mul_of_nonneg_right h2κ (mul_nonneg (sq_nonneg ν_wt) hμ_pos.le)
      linarith [show 4 * γ_z ^ 2 * ν_wt ^ 2 * (κ * μ_wt) =
        4 * (γ_z ^ 2 * κ * (ν_wt ^ 2 * μ_wt)) by ring,
        show 2 * ν_wt ^ 2 * (4 * μ_wt) = 4 * (2 * (ν_wt ^ 2 * μ_wt)) by ring]
    exact h1.trans h2
  have hg_compl : ∀ {u : ℕ}, u ≤ k →
      (bwMeasure n p μW).real (goodPrefix hn1 p u)ᶜ ≤ 1 / (n : ℝ) ^ (γ + 4) := fun {u} hu ↦ by
    refine (prob_goodPrefix_compl_le hn1 hp μW (by omega)).trans ?_
    have hterm : ∀ t ∈ Finset.range u,
        Real.exp (-((n - 1 - t : ℕ) : ℝ) * p / 8) ≤ 1 / (n : ℝ) ^ (γ + 5) := fun t ht ↦ by
      have ht_lt : t < u := Finset.mem_range.mp ht
      have hsub : J_path ≤ n - 1 - t := by omega
      have htJ : (Nat.floor (κ_path * Real.log n / p) : ℝ) + 1 ≤ ((n - 1 - t : ℕ) : ℝ) := by
        exact_mod_cast hsub
      have hqp : κ_path * Real.log n ≤ ((n - 1 - t : ℕ) : ℝ) * p :=
        ((div_lt_iff₀ hp_pos).mp ((Nat.lt_floor_add_one _).trans_le htJ)).le
      have h8 : 8 * (γ + 5) * Real.log n ≤ κ_path * Real.log n :=
        mul_le_mul_of_nonneg_right (by linarith [hκp_32]) hlog_pos.le
      have hexp_le : -((n - 1 - t : ℕ) : ℝ) * p / 8 ≤ -(γ + 5) * Real.log (n : ℝ) := by
        have hpos := hqp.trans' h8
        linarith [show 8 * (γ + 5) * Real.log n = 8 * ((γ + 5) * Real.log n) by ring,
          show -(γ + 5) * Real.log n = -((γ + 5) * Real.log n) by ring]
      rw [← exp_neg_mul_log_eq hn_pos]
      exact Real.exp_le_exp.mpr hexp_le
    have h1 : ∑ t ∈ Finset.range u, Real.exp (-((n - 1 - t : ℕ) : ℝ) * p / 8) ≤
        (u : ℝ) * (1 / (n : ℝ) ^ (γ + 5)) := by
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (u : ℝ) * (1 / (n : ℝ) ^ (γ + 5)) ≤ (n : ℝ) * (1 / (n : ℝ) ^ (γ + 5)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show u ≤ n by omega)) (by positivity)
    have h3 : (n : ℝ) * (1 / (n : ℝ) ^ (γ + 5)) = 1 / (n : ℝ) ^ (γ + 4) := by
      rw [show (γ + 5 : ℝ) = 1 + (γ + 4) by ring, Real.rpow_add hn_pos, Real.rpow_one]
      field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (γ + 4)).ne']
    exact h1.trans (h2.trans_eq h3)
  have hpath_tail : (bwMeasure n p μW).real {bw | 4 * γ_z * ν_wt < pathWtSum hn1 bw k} ≤
      Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt)) + 2 / (n : ℝ) ^ (γ + 3) := by
    have hdom := prob_pathWtSum_gt_le_sum_minLaw hn1 hp μW hk_lt.le hm_pos (4 * γ_z * ν_wt)
    have hpi := prob_sum_minLaw_gt_le μW hW_pos (s := s) (fun _ ↦ invCdf_nonneg μW _)
      (fun i ↦ (hz_props i).2.1) hε_nn hmean_sum
    rw [show 2 * γ_z * ν_wt + ε = 4 * γ_z * ν_wt by dsimp [ε]; ring] at hpi
    have hsum_z : ∑ i : Fin k, (minLaw μW (mStep n p i.1)).real {x | 2 * s i < x} ≤
        1 / (n : ℝ) ^ (γ + 3) := by
      have hexp_eq : Real.exp (-lam_z * Real.log n) = 1 / (n : ℝ) ^ (γ + 4) := by
        dsimp [lam_z]; exact exp_neg_mul_log_eq hn_pos
      have h1 : ∑ i : Fin k, (minLaw μW (mStep n p i.1)).real {x | 2 * s i < x} ≤
          (k : ℝ) * (1 / (n : ℝ) ^ (γ + 4)) := by
        refine (Finset.sum_le_sum fun i _ ↦ (hz_props i).1).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp_eq]
      have h2 : (k : ℝ) * (1 / (n : ℝ) ^ (γ + 4)) ≤ (n : ℝ) * (1 / (n : ℝ) ^ (γ + 4)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt.le) (by positivity)
      have h3 : (n : ℝ) * (1 / (n : ℝ) ^ (γ + 4)) = 1 / (n : ℝ) ^ (γ + 3) := by
        rw [show (γ + 4 : ℝ) = 1 + (γ + 3) by ring, Real.rpow_add hn_pos, Real.rpow_one]
        field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (γ + 3)).ne']
      exact h1.trans (h2.trans_eq h3)
    have hsum_g : ∑ t ∈ Finset.range k, (bwMeasure n p μW).real (goodPrefix hn1 p (t + 1))ᶜ ≤
        1 / (n : ℝ) ^ (γ + 3) := by
      have h1 : ∑ t ∈ Finset.range k, (bwMeasure n p μW).real (goodPrefix hn1 p (t + 1))ᶜ ≤
          (k : ℝ) * (1 / (n : ℝ) ^ (γ + 4)) := by
        refine (Finset.sum_le_sum fun t ht ↦
          hg_compl (Nat.succ_le_of_lt (Finset.mem_range.mp ht))).trans_eq ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : (k : ℝ) * (1 / (n : ℝ) ^ (γ + 4)) ≤ (n : ℝ) * (1 / (n : ℝ) ^ (γ + 4)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt.le) (by positivity)
      have h3 : (n : ℝ) * (1 / (n : ℝ) ^ (γ + 4)) = 1 / (n : ℝ) ^ (γ + 3) := by
        rw [show (γ + 4 : ℝ) = 1 + (γ + 3) by ring, Real.rpow_add hn_pos, Real.rpow_one]
        field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (γ + 3)).ne']
      exact h1.trans (h2.trans_eq h3)
    have h2_inv : 1 / (n : ℝ) ^ (γ + 3) + 1 / (n : ℝ) ^ (γ + 3) = 2 / (n : ℝ) ^ (γ + 3) := by ring
    linarith
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
  let H := lightSubgraph (n := n) r K_L (2 * φ_L)
  let E_light : Set (GraphConfig n S) := {ω | (graphRemove (H ω) ∅).Connected ∧
    ∀ v : Fin n, lam_L * (1 / 6) / 8 * Real.log n ≤
      (((H ω).neighborSet v \ ((∅ : Finset (Fin n)) : Set (Fin n))).ncard : ℝ)}
  have hEl_meas : MeasurableSet E_light :=
    (MeasurableSet.of_discrete (s := {G | (graphRemove G ∅).Connected ∧
      ∀ v : Fin n, lam_L * (1 / 6) / 8 * Real.log n ≤
        ((G.neighborSet v \ ((∅ : Finset (Fin n)) : Set (Fin n))).ncard : ℝ)})).preimage
      (measurable_lightSubgraph hr_meas _ _)
  have hr_int2 : ∀ x : S, Integrable (fun y ↦ (r x y) ^ 2) μX ∧ ∫ y, (r x y) ^ 2 ∂μX ≤ B ^ 2 :=
    fun x ↦ integrable_and_integral_le_of_lintegral_le
      ((hr_meas.comp ((measurable_const (a := x)).prodMk measurable_id)).pow_const 2)
      (fun _ ↦ sq_nonneg _) (sq_nonneg B) <| by
        refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (hr_pos x y).le (hr_le x y) 2)).trans_eq ?_
        rw [lintegral_const, measure_univ, mul_one]
  have hp_ML : M_L * Real.log n / n ≤ p :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le)
      hn_pos.le).trans hp_lb
  have hEl_compl : P.real E_lightᶜ ≤ 2 / (n : ℝ) ^ (γ + 3) := by
    have hge := hLight ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      (uniformEdgeProb_const (by omega) hp) hp_ML μX μW hW_pos hr_meas hr_symm hr_int2 ∅ (by simp)
    have hs := measureReal_add_measureReal_compl hEl_meas (μ := P)
    rw [probReal_univ (μ := P)] at hs; linarith
  let proj : GraphConfig n S → (Edge n → Bool) × (Edge n → ℝ) :=
    fun ω ↦ (edgeState ω, edgeWeight ω)
  have hmp_proj := measurePreserving_projBW (n := n) μX μW hpIcc
  let target : Set (GraphConfig n S) :=
    eventConn ∅ ∩ {ω | mstCost r ω ≤ κ * ν_wt + κ * φ_n * Real.log n / p}
  let E_good : Set (GraphConfig n S) := E_light ∩ {ω | ∀ e : Edge n, 0 ≤ edgeWeight ω e} ∩
    (proj ⁻¹' (goodPrefix hn1 p k ∩ {bw | pathWtSum hn1 bw k ≤ 4 * γ_z * ν_wt}))
  have hgood_sub : E_good ⊆ target := by
    rintro ω ⟨⟨⟨hconn_rem, _⟩, hW_nn⟩, hg_k, hsum_k⟩
    classical
    have hconnG_rem : (graphRemove (randomGraph ω) ∅).Connected :=
      hconn_rem.mono fun _ _ h ↦ by
        rw [graphRemove_def] at h ⊢; exact lightSubgraph_le_randomGraph _ _ _ ω h
    refine ⟨by rwa [eventConn_def], ?_⟩
    have hisoH : H ω ≃g graphRemove (H ω) ∅ :=
      ⟨⟨fun v ↦ ⟨v, Finset.notMem_empty v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        by rw [graphRemove_def]; exact Iff.rfl⟩
    let vs : Fin (k + 1) → Fin n := fun i ↦ (greedyState hn1 (edgeState ω) (edgeWeight ω) i.1).1
    have hstep_i : ∀ i : Fin k, (randomGraph ω).Adj (vs i.castSucc) (vs i.succ) ∧
        edgeCostFn r ω s(vs i.castSucc, vs i.succ) ≤
          B * stepWeight hn1 (edgeState ω) (edgeWeight ω) i.1 := fun i ↦ by
      have hne_N : (neighborSet hn1 (edgeState ω) (edgeWeight ω) i.1).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (hm_pos i)
          ((mem_goodPrefix_iff hn1 p k).mp hg_k i.1 i.2))
      obtain ⟨hne_i, hb_i, hw_i⟩ :=
        greedyState_step_of_nonempty hn1 (edgeState ω) (edgeWeight ω) hne_N
      refine ⟨(randomGraph_adj_of_ne ω hne_i).mpr hb_i, ?_⟩
      change edgeCostFn r ω s((greedyState hn1 (edgeState ω) (edgeWeight ω) i.1).1,
        (greedyState hn1 (edgeState ω) (edgeWeight ω) (i.1 + 1)).1) ≤ _
      rw [edgeCostFn_mk hr_symm ω hne_i]
      exact (mul_le_mul_of_nonneg_right (hr_le _ _) (hW_nn _)).trans_eq (by rw [hw_i])
    have hHM : ∀ e ∈ (H ω).edgeFinset, edgeCostFn r ω e ≤ 2 * K_L * φ_n := fun e he ↦ by
      have hφ_L_nn : 0 ≤ φ_L := invCdf_nonneg μW _
      have hec := edgeCostFn_le_of_mem_lightSubgraph hr_pos hr_symm (by linarith)
        (mul_nonneg zero_le_two hφ_L_nn) he
      have hmul : K_L * (2 * φ_L) ≤ K_L * (2 * φ_n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφL_le zero_le_two) (by linarith)
      exact hec.trans (hmul.trans_eq (by ring))
    rw [Set.mem_ofPred_eq, mstCost_def]
    refine (minSpanningTreeCost_le_sum_path_add (greedyState_injective hn1 _ _ hk_lt)
      (fun i ↦ (hstep_i i).1) (lightSubgraph_le_randomGraph _ _ _ ω)
      (hisoH.connected_iff.mpr hconn_rem) hHM).trans ?_
    have hp1 : ∑ i : Fin k, edgeCostFn r ω s(vs i.castSucc, vs i.succ) ≤ κ * ν_wt := by
      refine (Finset.sum_le_sum fun i _ ↦ (hstep_i i).2).trans ?_
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      have hmul1 : B * pathWtSum hn1 (edgeState ω, edgeWeight ω) k ≤ B * (4 * γ_z * ν_wt) :=
        mul_le_mul_of_nonneg_left hsum_k hB.le
      have hmul2 : B * (4 * γ_z * ν_wt) ≤ κ * ν_wt := by
        rw [show B * (4 * γ_z * ν_wt) = (4 * B * γ_z) * ν_wt by ring]
        exact mul_le_mul_of_nonneg_right hκ_Bγ (nuWt_nonneg μW κ n p)
      exact hmul1.trans hmul2
    have hcard_rem : ((Fintype.card (Fin n) - 1 - k : ℕ) : ℝ) ≤ (J_path : ℝ) := by
      rw [Fintype.card_fin]
      have hle_sub : n - 1 - (n - J_path) ≤ J_path := by omega
      exact_mod_cast hle_sub
    have hp2 : ((Fintype.card (Fin n) - 1 - k : ℕ) : ℝ) * (2 * K_L * φ_n) ≤
        κ * φ_n * Real.log n / p := by
      have hφ_nn : 0 ≤ φ_n := invCdf_nonneg μW _
      have hKL_nn : 0 ≤ K_L := by linarith [hK_L1]
      have hkp_nn : 0 ≤ κ_path := by linarith [hκ_2p, hκ_pos]
      have hmul1 : ((Fintype.card (Fin n) - 1 - k : ℕ) : ℝ) * (2 * K_L * φ_n) ≤
          (2 * (κ_path * Real.log n / p)) * (2 * K_L * φ_n) :=
        mul_le_mul_of_nonneg_right (hcard_rem.trans hJp_le_2) (by positivity)
      have hmul2 : (4 * K_L * κ_path) * (φ_n * Real.log n / p) ≤ κ * (φ_n * Real.log n / p) :=
        mul_le_mul_of_nonneg_right hκ_KL (div_nonneg (mul_nonneg hφ_nn hlog_pos.le) hp_pos.le)
      have heq1 : (2 * (κ_path * Real.log n / p)) * (2 * K_L * φ_n) =
          (4 * K_L * κ_path) * (φ_n * Real.log n / p) := by ring
      have heq2 : κ * (φ_n * Real.log n / p) = κ * φ_n * Real.log n / p := by ring
      exact (hmul1.trans_eq heq1).trans (hmul2.trans_eq heq2)
    have hsum_add : (∑ i : Fin k, edgeCostFn r ω s(vs i.castSucc, vs i.succ)) +
        ((Fintype.card (Fin n) - 1 - k : ℕ) : ℝ) * (2 * K_L * φ_n) ≤
        κ * ν_wt + κ * φ_n * Real.log n / p := add_le_add hp1 hp2
    exact hsum_add
  have hcompl_sub : targetᶜ ⊆ E_lightᶜ ∪ {ω | ∀ e : Edge n, 0 ≤ edgeWeight ω e}ᶜ ∪
      (proj ⁻¹' (goodPrefix hn1 p k)ᶜ ∪ proj ⁻¹' {bw | 4 * γ_z * ν_wt < pathWtSum hn1 bw k}) :=
    fun ω hω ↦ by
      by_cases h1 : ω ∈ E_light
      · by_cases h2 : ∀ e : Edge n, 0 ≤ edgeWeight ω e
        · by_cases h3 : proj ω ∈ goodPrefix hn1 p k
          · refine Or.inr (Or.inr ?_)
            change 4 * γ_z * ν_wt < pathWtSum hn1 (proj ω) k
            exact lt_of_not_ge fun h4 ↦ hω (hgood_sub ⟨⟨h1, h2⟩, h3, h4⟩)
          · exact Or.inr (Or.inl h3)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
  have hW_compl : P.real {ω : GraphConfig n S | ∀ e : Edge n, 0 ≤ edgeWeight ω e}ᶜ = 0 := by
    rw [measureReal_def, show ({ω : GraphConfig n S | ∀ e, 0 ≤ edgeWeight ω e})ᶜ =
      {ω | ¬ ∀ e, 0 ≤ edgeWeight ω e} from rfl,
      ae_iff.mp (ae_edgeWeight_nonneg μX μW hW_pos fun _ ↦ hpIcc), ENNReal.toReal_zero]
  have hproj_g : P.real (proj ⁻¹' (goodPrefix hn1 p k)ᶜ) =
      (bwMeasure n p μW).real (goodPrefix hn1 p k)ᶜ := by
    rw [measureReal_def, ← Measure.map_apply hmp_proj.measurable
      (measurableSet_goodPrefix hn1 p k).compl, hmp_proj.map_eq, ← measureReal_def]
  have hproj_p : P.real (proj ⁻¹' {bw | 4 * γ_z * ν_wt < pathWtSum hn1 bw k}) =
      (bwMeasure n p μW).real {bw | 4 * γ_z * ν_wt < pathWtSum hn1 bw k} := by
    rw [measureReal_def, ← Measure.map_apply hmp_proj.measurable
      (measurableSet_lt measurable_const (measurable_pathWtSum hn1 k)), hmp_proj.map_eq,
      ← measureReal_def]
  have hunion_le := (measureReal_mono hcompl_sub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      (measureReal_union_le _ _)))
  rw [hW_compl, hproj_g, hproj_p] at hunion_le
  have hg4_le : 1 / (n : ℝ) ^ (γ + 4) ≤ 1 / (n : ℝ) ^ (γ + 3) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith))
  have h5_le : 5 / (n : ℝ) ^ (γ + 3) ≤ 1 / (n : ℝ) ^ (1 + γ) := five_div_rpow3_le hn16
  have h5_inv : 2 / (n : ℝ) ^ (γ + 3) + 1 / (n : ℝ) ^ (γ + 3) + 2 / (n : ℝ) ^ (γ + 3) =
      5 / (n : ℝ) ^ (γ + 3) := by ring
  have hg_compl_k : (bwMeasure n p μW).real (goodPrefix hn1 p k)ᶜ ≤ 1 / (n : ℝ) ^ (γ + 3) :=
    (hg_compl le_rfl).trans hg4_le
  have hbound : P.real targetᶜ ≤
      2 / (n : ℝ) ^ (γ + 3) + 0 + (1 / (n : ℝ) ^ (γ + 3) +
        (Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt)) + 2 / (n : ℝ) ^ (γ + 3))) :=
    hunion_le.trans (add_le_add (add_le_add hEl_compl le_rfl) (add_le_add hg_compl_k hpath_tail))
  have hsum_eq : 2 / (n : ℝ) ^ (γ + 3) + 0 + (1 / (n : ℝ) ^ (γ + 3) +
        (Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt)) + 2 / (n : ℝ) ^ (γ + 3))) =
      5 / (n : ℝ) ^ (γ + 3) + Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt)) := by
    rw [add_zero, ← h5_inv]; ring
  exact hbound.trans ((le_of_eq hsum_eq).trans (add_le_add h5_le le_rfl))

/-- High-probability connectivity and minimum spanning tree upper bound under uniformly bounded
edge-cost factor `r(x, y) ≤ B` and small-argument edge-weight CDF scaling `CdfLogScaling`,
without upper-tail moment assumptions on `μW`. -/
theorem thm_min_cst_strong_prob {B D x₀ θ γ : ℝ} (hB : 0 < B) (hγ : 0 < γ)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Set.Iic 0) = 0)
    (hscale : CdfLogScaling μW D x₀ θ) :
    ∃ κ > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 → 4 * κ * Real.log n / n ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) → (∀ x y, r x y ≤ B) →
        let φ_n := invCdf μW (κ * Real.log n / ((n : ℝ) * p))
        let ν_wt := nuWt μW κ n p
        let μ_wt := muWt μW κ n p
        (graphMeasure μX μW (fun _ : Edge n ↦ p)).real
          (eventConn ∅ ∩ {ω | mstCost r ω ≤ κ * ν_wt + κ * φ_n * Real.log n / p}) ≥
          1 - 1 / (n : ℝ) ^ (1 + γ) - Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) := by
  obtain ⟨κ, hκ1, N₀, hN8, hcore⟩ := mst_strong_core hB hγ zero_lt_one μW hW_pos hscale
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ1
  refine ⟨κ, hκ_pos, N₀, fun {n} hn {p} hp hp_lb {S} _ μX _ {r} hr_m hr_p hr_s hr_b ↦ ?_⟩
  let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_graphMeasure μX μW fun _ ↦ Set.Ioo_subset_Icc_self hp
  have hc := hcore hn hp hp_lb μX hr_m hr_p hr_s hr_b
  have hμ_pos : 0 < muWt μW κ n p := muWt_pos μW hW_pos hκ_pos (hN8.trans hn) hp hp_lb
  have hexp : Real.exp (-2 * (nuWt μW κ n p ^ 2) / (κ * muWt μW κ n p)) ≤
      Real.exp (-(nuWt μW κ n p ^ 2) / (κ * muWt μW κ n p)) :=
    Real.exp_le_exp.mpr (by
      have : 0 ≤ nuWt μW κ n p ^ 2 / (κ * muWt μW κ n p) := by positivity
      linarith [show -2 * (nuWt μW κ n p ^ 2) / (κ * muWt μW κ n p) =
          -2 * (nuWt μW κ n p ^ 2 / (κ * muWt μW κ n p)) by ring,
        show -(nuWt μW κ n p ^ 2) / (κ * muWt μW κ n p) =
          -(nuWt μW κ n p ^ 2 / (κ * muWt μW κ n p)) by ring])
  have hmeas : MeasurableSet (eventConn (S := S) ∅ ∩
      {ω | mstCost r ω ≤ κ * nuWt μW κ n p +
        κ * invCdf μW (κ * Real.log n / ((n : ℝ) * p)) * Real.log n / p}) :=
    (measurableSet_eventConn (S := S) (n := n) ∅).inter
      (measurableSet_Iic.preimage (measurable_mstCost hr_m))
  have hs := measureReal_add_measureReal_compl hmeas (μ := P)
  rw [probReal_univ (μ := P)] at hs; linarith

/-- Strong high-probability and expectation upper bounds for minimum spanning tree cost under
uniformly bounded edge-cost factor `r(x, y) ≤ B`, `CdfLogScaling`, and finite second moment
`Integrable (fun w : ℝ ↦ w ^ 2) μW`. -/
theorem thm_min_cst_strong {B D x₀ θ γ : ℝ} (hB : 0 < B) (hγ : 0 < γ)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (hW_pos : μW (Set.Iic 0) = 0)
    (hW_sq : Integrable (fun w : ℝ ↦ w ^ 2) μW) (hscale : CdfLogScaling μW D x₀ θ) :
    ∃ κ > 0, ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 → 4 * κ * Real.log n / n ≤ p →
      ∀ {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
        {r : S → S → ℝ}, Measurable (Function.uncurry r) →
        (∀ x y, 0 < r x y) → (∀ x y, r x y = r y x) → (∀ x y, r x y ≤ B) →
        let φ_n := invCdf μW (κ * Real.log n / ((n : ℝ) * p))
        let ν_wt := nuWt μW κ n p
        let μ_wt := muWt μW κ n p
        let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
        P.real (eventConn ∅ ∩ {ω | mstCost r ω ≤ κ * ν_wt + κ * φ_n * Real.log n / p}) ≥
            1 - 1 / (n : ℝ) ^ (1 + γ) - Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) ∧
          ∫ ω, mstCost r ω ∂P ≤ κ * ν_wt + κ * φ_n * Real.log n / p +
            κ * (n : ℝ) ^ 2 * Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) + 1 / (n : ℝ) ^ (1 + γ) := by
  let m₂ : ℝ := max 1 (∫ w, w ^ 2 ∂μW)
  have hm₂_pos : 0 < m₂ := zero_lt_one.trans_le (le_max_left _ _)
  let D₂ : ℝ := B * Real.sqrt m₂; have hD₂_pos : 0 < D₂ := mul_pos hB (Real.sqrt_pos.mpr hm₂_pos)
  obtain ⟨κ, hκ_ge, N₀, hN8, hcore⟩ := mst_strong_core hB (γ := 2 * γ + 7) (by positivity)
    (κ_min := D₂ + 1) (by positivity) μW hW_pos hscale
  have hκ_pos : 0 < κ := by linarith
  refine ⟨κ, hκ_pos, max N₀ (Nat.ceil D₂ + 2),
    fun {n} hn {p} hp hp_lb {S} _ μX _ {r} hr_m hr_p hr_s hr_b ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn; have hn8 : 8 ≤ n := hN8.trans hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD₂_le_n : D₂ ≤ (n : ℝ) := (Nat.le_ceil D₂).trans
    (by exact_mod_cast (show Nat.ceil D₂ ≤ n by have := (le_max_right N₀ _).trans hn; omega))
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
  have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure μX μW fun _ ↦ hpIcc
  let φ_n := invCdf μW (κ * Real.log n / ((n : ℝ) * p))
  let ν_wt := nuWt μW κ n p; let μ_wt := muWt μW κ n p
  let M_bd := κ * ν_wt + κ * φ_n * Real.log n / p
  have hM_nn : 0 ≤ M_bd := by
    have := log_ge_one_of_four_le (by omega : 4 ≤ n); dsimp [M_bd]
    have := nuWt_nonneg μW κ n p; have := invCdf_nonneg μW (κ * Real.log n / ((n : ℝ) * p))
    have := hp.1; positivity
  let E_nice : Set (GraphConfig n S) := eventConn ∅ ∩ {ω | mstCost r ω ≤ M_bd}
  have hE_meas : MeasurableSet E_nice :=
    (measurableSet_eventConn ∅).inter (measurableSet_Iic.preimage (measurable_mstCost hr_m))
  have hc := hcore hn0 hp hp_lb μX hr_m hr_p hr_s hr_b
  have hrpow_le : 1 / (n : ℝ) ^ (1 + (2 * γ + 7)) ≤ 1 / (n : ℝ) ^ (1 + γ) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
  have hμ_pos : 0 < μ_wt := muWt_pos μW hW_pos hκ_pos hn8 hp hp_lb
  have hexp_le : Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt)) ≤ Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) :=
    Real.exp_le_exp.mpr (by
      have : 0 ≤ ν_wt ^ 2 / (κ * μ_wt) := by positivity
      linarith [show -2 * (ν_wt ^ 2) / (κ * μ_wt) = -2 * (ν_wt ^ 2 / (κ * μ_wt)) by ring,
        show -(ν_wt ^ 2) / (κ * μ_wt) = -(ν_wt ^ 2 / (κ * μ_wt)) by ring])
  have hprob : P.real E_nice ≥ 1 - 1 / (n : ℝ) ^ (1 + γ) - Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) := by
    have hs := measureReal_add_measureReal_compl hE_meas (μ := P)
    rw [probReal_univ (μ := P)] at hs; linarith
  refine ⟨hprob, ?_⟩
  let Y : Edge n → GraphConfig n S → ℝ := fun e ω ↦ max 0 (edgeWeight ω e)
  let Z : GraphConfig n S → ℝ := fun ω ↦ B * ∑ e : Edge n, Y e ω
  have hY_m : ∀ e, Measurable (Y e) := fun e ↦ measurable_const.max (measurable_edgeWeight e)
  have hW_max_sq : Integrable (fun w : ℝ ↦ (max 0 w) ^ 2) μW :=
    hW_sq.mono' ((measurable_const.max measurable_id).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; rcases le_total 0 w with hw | hw
        · rw [max_eq_right hw]
        · rw [max_eq_left hw, zero_pow two_ne_zero]; positivity)
  have hW_max_1 : Integrable (fun w : ℝ ↦ max 0 w) μW :=
    ((integrable_const (1 : ℝ)).add hW_sq).mono'
      (measurable_const.max measurable_id).aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (le_max_left 0 w)]; rcases le_total 0 w with hw | hw
        · rw [max_eq_right hw, Pi.add_apply]; nlinarith [sq_nonneg (w - 1)]
        · rw [max_eq_left hw, Pi.add_apply]; positivity)
  have hY_int : ∀ e, Integrable (Y e) P := fun e ↦
    (integrable_and_integral_le_of_lintegral_le (hY_m e) (fun _ ↦ le_max_left 0 _)
      (integral_nonneg fun _ ↦ le_max_left 0 _) <| by
        have hmap : ∫⁻ ω, ENNReal.ofReal (Y e ω) ∂P =
            ∫⁻ w, ENNReal.ofReal (max 0 w) ∂μW := by
          have hm1 : Measurable (fun w : ℝ ↦ ENNReal.ofReal (max 0 w)) :=
            (measurable_const.max measurable_id).ennreal_ofReal
          have heq : (fun ω ↦ ENNReal.ofReal (Y e ω)) =
              fun ω ↦ (fun w : ℝ ↦ ENNReal.ofReal (max 0 w)) (edgeWeight ω e) := rfl
          rw [heq, ← lintegral_map hm1 (measurable_edgeWeight e),
            (hasLaw_edgeWeight μX μW (fun _ ↦ hpIcc) e).map_eq]
        rw [hmap, ← ofReal_integral_eq_lintegral_ofReal hW_max_1
          (ae_of_all _ fun _ ↦ le_max_left 0 _)]).1
  have hY2 : ∀ e, Integrable (fun ω ↦ (Y e ω) ^ 2) P ∧ ∫ ω, (Y e ω) ^ 2 ∂P ≤ m₂ := fun e ↦ by
    have h := integrable_and_integral_le_of_lintegral_le ((hY_m e).pow_const 2)
      (fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _) <| by
        have hmap : ∫⁻ ω, ENNReal.ofReal ((Y e ω) ^ 2) ∂P =
            ∫⁻ w, ENNReal.ofReal ((max 0 w) ^ 2) ∂μW := by
          have hm2 : Measurable (fun w : ℝ ↦ ENNReal.ofReal ((max 0 w) ^ 2)) :=
            ((measurable_const.max measurable_id).pow_const 2).ennreal_ofReal
          have heq : (fun ω ↦ ENNReal.ofReal ((Y e ω) ^ 2)) =
              fun ω ↦ (fun w : ℝ ↦ ENNReal.ofReal ((max 0 w) ^ 2)) (edgeWeight ω e) := rfl
          rw [heq, ← lintegral_map hm2 (measurable_edgeWeight e),
            (hasLaw_edgeWeight μX μW (fun _ ↦ hpIcc) e).map_eq]
        rw [hmap, ← ofReal_integral_eq_lintegral_ofReal hW_max_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine ⟨h.1, h.2.trans ((integral_mono hW_max_sq hW_sq fun w ↦ ?_).trans (le_max_right 1 _))⟩
    rcases le_total 0 w with hw | hw
    · rw [max_eq_right hw]
    · rw [max_eq_left hw, zero_pow two_ne_zero]; positivity
  have hCed_pos : 0 < (Fintype.card (Edge n) : ℝ) := by
    rw [card_edge]; exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have hCed_le : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : Fintype.card (Edge n) ≤ Fintype.card (Sym2 (Fin n)) := Fintype.card_subtype_le _
    have h2 : Fintype.card (Sym2 (Fin n)) ≤ Fintype.card (Fin n × Fin n) :=
      Fintype.card_le_of_surjective (fun q : Fin n × Fin n ↦ s(q.1, q.2))
        (Sym2.ind fun u v ↦ ⟨(u, v), rfl⟩)
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at h2; exact_mod_cast h1.trans h2
  have hZ2_dom : ∀ ω, (Z ω) ^ 2 ≤ B ^ 2 * (n : ℝ) ^ 2 * ∑ e : Edge n, (Y e ω) ^ 2 := fun ω ↦ by
    let C_ed := (Fintype.card (Edge n) : ℝ); let S_ω := ∑ e : Edge n, Y e ω
    have h0 : 0 ≤ ∑ e : Edge n, (Y e ω - S_ω / C_ed) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ e : Edge n, (Y e ω - S_ω / C_ed) ^ 2 =
        (∑ e : Edge n, (Y e ω) ^ 2) - S_ω ^ 2 / C_ed := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hm : ∑ x : Edge n, 2 * Y x ω * (S_ω / C_ed) = 2 * (S_ω / C_ed) * S_ω := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; dsimp [S_ω]; ring
      rw [hm]; dsimp [C_ed]; field_simp [hCed_pos.ne']; ring
    rw [hexp, sub_nonneg, div_le_iff₀ hCed_pos] at h0
    have hS : S_ω ^ 2 ≤ (n : ℝ) ^ 2 * ∑ e : Edge n, (Y e ω) ^ 2 := by
      have h1 := h0.trans
        (mul_le_mul_of_nonneg_left hCed_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      linarith [show (∑ e : Edge n, (Y e ω) ^ 2) * (n : ℝ) ^ 2 =
        (n : ℝ) ^ 2 * ∑ e : Edge n, (Y e ω) ^ 2 by ring]
    calc (Z ω) ^ 2 = B ^ 2 * S_ω ^ 2 := by dsimp [Z, S_ω]; ring
      _ ≤ B ^ 2 * ((n : ℝ) ^ 2 * ∑ e : Edge n, (Y e ω) ^ 2) :=
          mul_le_mul_of_nonneg_left hS (sq_nonneg B)
      _ = B ^ 2 * (n : ℝ) ^ 2 * ∑ e : Edge n, (Y e ω) ^ 2 := by ring
  have hZ_int : Integrable Z P := (integrable_finsetSum Finset.univ fun e _ ↦ hY_int e).const_mul B
  have hsum_Y2_int : Integrable (fun ω ↦ ∑ e : Edge n, (Y e ω) ^ 2) P :=
    integrable_finsetSum Finset.univ fun e _ ↦ (hY2 e).1
  have hZ2_int : Integrable (fun ω ↦ (Z ω) ^ 2) P :=
    (hsum_Y2_int.const_mul (B ^ 2 * (n : ℝ) ^ 2)).mono'
      (((Finset.measurable_sum Finset.univ fun e _ ↦ hY_m e).const_mul B).pow_const
        2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hZ2_dom ω)
  have hZ2_le : ∫ ω, (Z ω) ^ 2 ∂P ≤ (D₂ * (n : ℝ) ^ 2) ^ 2 := by
    refine (integral_mono hZ2_int (hsum_Y2_int.const_mul _) hZ2_dom).trans ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ ↦ (hY2 e).1]
    have hs : (∑ e : Edge n, ∫ ω, (Y e ω) ^ 2 ∂P) ≤ (n : ℝ) ^ 2 * m₂ :=
      ((Finset.sum_le_sum fun e _ ↦ (hY2 e).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hCed_le hm₂_pos.le)
    calc B ^ 2 * (n : ℝ) ^ 2 * ∑ e : Edge n, ∫ ω, (Y e ω) ^ 2 ∂P
        ≤ B ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * m₂) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (D₂ * (n : ℝ) ^ 2) ^ 2 := by
          dsimp [D₂]; rw [mul_pow, mul_pow, Real.sq_sqrt hm₂_pos.le]; ring
  have hae_mst : ∀ᵐ ω ∂P, 0 ≤ mstCost r ω ∧ mstCost r ω ≤ Z ω :=
    (ae_edgeWeight_nonneg μX μW hW_pos fun _ ↦ hpIcc).mono fun ω hW ↦
      ⟨mstCost_nonneg (fun x y ↦ (hr_p x y).le) hW,
        (mstCost_le_sum_edgeCostFn (fun x y ↦ (hr_p x y).le) hW).trans <| by
          dsimp [Z]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ⟨e, he⟩ _ ↦ ?_
          induction e using Sym2.ind with | _ u v =>
            have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
            rw [edgeCostFn_mk hr_s ω huv, show (⟨s(u, v), he⟩ : Edge n) = mkEdge u v huv from rfl]
            exact mul_le_mul (hr_b _ _) (le_max_right 0 _) (hW _) hB.le⟩
  have hmst_int : Integrable (mstCost r) P :=
    hZ_int.mono' (measurable_mstCost hr_m).aestronglyMeasurable
      (hae_mst.mono fun ω hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  rw [← integral_add_compl hE_meas hmst_int]
  have hint_nice : ∫ ω in E_nice, mstCost r ω ∂P ≤ M_bd :=
    (setIntegral_mono_on hmst_int.integrableOn (integrableOn_const (hs := measure_ne_top P _))
      hE_meas fun ω hω ↦ hω.2).trans <| by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        exact mul_le_of_le_one_right hM_nn measureReal_le_one
  let δ := 1 / (n : ℝ) ^ (1 + (2 * γ + 7)) + Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hint_bad : ∫ ω in E_niceᶜ, mstCost r ω ∂P ≤
      κ * (n : ℝ) ^ 2 * Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) + 1 / (n : ℝ) ^ (1 + γ) := by
    have h1 : ∫ ω in E_niceᶜ, mstCost r ω ∂P ≤ ∫ ω in E_niceᶜ, Z ω ∂P :=
      integral_mono_ae hmst_int.integrableOn hZ_int.integrableOn
        (ae_restrict_of_ae (hae_mst.mono fun _ h ↦ h.2))
    have h2 := setIntegral_le_sqrt_of_sq_int hZ_int hZ2_int
      (M_sq := (D₂ * (n : ℝ) ^ 2) ^ 2) (δ := δ) (by positivity) hδ_pos hZ2_le hE_meas.compl hc
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ D₂ * (n : ℝ) ^ 2)] at h2
    have hsq1 : Real.sqrt (1 / (n : ℝ) ^ (1 + (2 * γ + 7))) = 1 / (n : ℝ) ^ (γ + 4) := by
      have hsq : (1 / (n : ℝ) ^ (γ + 4)) ^ 2 = 1 / (n : ℝ) ^ (1 + (2 * γ + 7)) := by
        rw [div_pow, one_pow, sq, ← Real.rpow_add hn_pos,
          show γ + 4 + (γ + 4) = 1 + (2 * γ + 7) by ring]
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hsq2 : Real.sqrt (Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt))) =
        Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) := by
      have hsq : (Real.exp (-(ν_wt ^ 2) / (κ * μ_wt))) ^ 2 =
          Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt)) := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hsq_sum : Real.sqrt δ ≤
        1 / (n : ℝ) ^ (γ + 4) + Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) :=
      (sqrt_add_le (a := 1 / (n : ℝ) ^ (1 + (2 * γ + 7)))
        (b := Real.exp (-2 * (ν_wt ^ 2) / (κ * μ_wt))) (by positivity) (by positivity)).trans_eq
        (by rw [hsq1, hsq2])
    have hmul := (h1.trans h2).trans (mul_le_mul_of_nonneg_left hsq_sum (by positivity))
    have ht1 : D₂ * (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ (γ + 4)) ≤ 1 / (n : ℝ) ^ (1 + γ) := by
      have hd : D₂ * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        rw [show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hD₂_le_n (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
      rw [show (γ + 4 : ℝ) = 3 + (1 + γ) by ring, Real.rpow_add hn_pos,
        show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 by norm_cast]
      field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (1 + γ)).ne']
    have ht2 : D₂ * (n : ℝ) ^ 2 * Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) ≤
        κ * (n : ℝ) ^ 2 * Real.exp (-(ν_wt ^ 2) / (κ * μ_wt)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (Real.exp_pos _).le
    linarith
  linarith

end StrongMstBounds

/-! ### 5. Infinite-Expectation Counterexample Without Moment Bound -/

section Counterexample

private def cePhi (u : ℝ) : ℝ :=
  if u ≤ 0 then 2 else if u ≤ 1 / 4 then Real.sqrt u else if u < 1 then 1 / (1 - u) else 2

private lemma measurable_cePhi : Measurable cePhi :=
  Measurable.ite measurableSet_Iic measurable_const <|
    Measurable.ite measurableSet_Iic continuous_id.sqrt.measurable <|
      Measurable.ite measurableSet_Iio (measurable_const.div (measurable_const.sub measurable_id))
        measurable_const

private lemma cePhi_pos (u : ℝ) : 0 < cePhi u := by
  dsimp [cePhi]; split_ifs with h1 _ h3
  · norm_num
  · exact Real.sqrt_pos.mpr (lt_of_not_ge h1)
  · exact one_div_pos.mpr (sub_pos.mpr h3)
  · norm_num

/-- Genuine counterexample showing necessity of a weight moment hypothesis for finite expected
MST cost under bounded cost factors and `CdfLogScaling`: there exists a probability measure `μW` on
`(0, ∞)` satisfying `CdfLogScaling` whose lower Lebesgue integral is infinite
(`∫⁻ w, ENNReal.ofReal w ∂μW = ⊤`), such that for every `B > 0`, `n ≥ 2`, and `p ∈ (0, 1)`,
`mstCost (fun _ _ : Unit ↦ B)` has infinite lower Lebesgue integral and is not Bochner integrable
under `graphMeasure (Measure.dirac ()) μW (fun _ ↦ p)`. -/
theorem thm_min_cst_strong_not_integrable_counterexample :
    ∃ (μW : Measure ℝ) (_ : IsProbabilityMeasure μW),
      μW (Set.Iic 0) = 0 ∧ CdfLogScaling μW 1 (1 / 2) 1 ∧
      ∫⁻ w, ENNReal.ofReal w ∂μW = ⊤ ∧
      ∀ {B : ℝ}, 0 < B → ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
        let P := graphMeasure (Measure.dirac ()) μW (fun _ : Edge n ↦ p)
        ∫⁻ ω, ENNReal.ofReal (mstCost (fun _ _ : Unit ↦ B) ω) ∂P = ⊤ ∧
          ¬ Integrable (mstCost (fun _ _ : Unit ↦ B)) P := by
  let ν₀ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_uniformUnit
  let μW := ν₀.map cePhi
  have hprob : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff measurable_cePhi.aemeasurable).mpr inferInstance
  have hW_pos : μW (Set.Iic 0) = 0 := by
    have hemp : cePhi ⁻¹' Set.Iic 0 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ (cePhi_pos u).not_ge hu
    rw [Measure.map_apply measurable_cePhi measurableSet_Iic, hemp, measure_empty]
  have hcdf_sq : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), ProbabilityTheory.cdf μW x = x ^ 2 := fun x hx ↦ by
    have hpre : cePhi ⁻¹' Set.Iic x = Set.Ioc 0 (x ^ 2) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, cePhi]
      split_ifs with h1 h2 h3
      · exact ⟨fun h ↦ by linarith [hx.2], fun ⟨hu0, _⟩ ↦ absurd hu0 (not_lt.mpr h1)⟩
      · exact ⟨fun h ↦ ⟨lt_of_not_ge h1, (Real.sqrt_le_left hx.1.le).mp h⟩,
          fun ⟨_, hux⟩ ↦ (Real.sqrt_le_left hx.1.le).mpr hux⟩
      · have hgt : 1 < 1 / (1 - u) := (one_lt_div (by linarith)).mpr (by linarith)
        exact ⟨fun h ↦ by linarith [hx.2], fun ⟨_, hux⟩ ↦ by nlinarith [hx.1, hx.2]⟩
      · exact ⟨fun h ↦ by linarith [hx.2], fun ⟨_, hux⟩ ↦ by nlinarith [hx.1, hx.2]⟩
    have hinter : Set.Ioc 0 (x ^ 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc 0 (x ^ 2) :=
      Set.inter_eq_left.mpr fun u hu ↦ ⟨hu.1.le, hu.2.trans (by nlinarith [hx.1, hx.2])⟩
    rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_cePhi measurableSet_Iic, hpre,
      Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (sq_nonneg x)]
  have hscale : CdfLogScaling μW 1 (1 / 2) 1 := by
    rw [cdfLogScaling_iff]
    refine ⟨zero_lt_one, by norm_num, zero_lt_one, ⟨1 / 8, by norm_num, fun a ha b hb hab ↦ ?_⟩,
      fun k hk x hx0 hxk ↦ ?_⟩
    · rw [hcdf_sq a ⟨by linarith [ha.1], by linarith [ha.2]⟩,
        hcdf_sq b ⟨by linarith [hb.1], by linarith [hb.2]⟩]
      exact pow_lt_pow_left₀ hab (by linarith [ha.1]) two_ne_zero
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      rw [hcdf_sq x ⟨hx0, hxk.trans_le (div_le_self (by norm_num) hk1)⟩,
        hcdf_sq ((k : ℝ) * x) ⟨mul_pos hk_pos hx0, (lt_div_iff₀' hk_pos).mp hxk⟩,
        one_mul, show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg hk1)
          ((Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)) 2) (sq_nonneg x)
  have hlin_W : ∫⁻ w, ENNReal.ofReal w ∂μW = ⊤ := by
    have hmap_w : ∫⁻ w, ENNReal.ofReal w ∂μW = ∫⁻ u, ENNReal.ofReal (cePhi u) ∂ν₀ := by
      have hm : Measurable (fun w : ℝ ↦ ENNReal.ofReal w) := measurable_id.ennreal_ofReal
      exact lintegral_map hm measurable_cePhi
    rw [hmap_w]
    let I : ℕ → Set ℝ := fun m ↦ Set.Ioo (1 - (1 / 2 : ℝ) ^ (m + 2)) (1 - (1 / 2 : ℝ) ^ (m + 3))
    have hI_disj : (Set.univ : Set ℕ).PairwiseDisjoint I := by
      have hlt_disj : ∀ m₁ m₂ : ℕ, m₁ < m₂ → Disjoint (I m₁) (I m₂) := fun m₁ m₂ hlt ↦ by
        refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
        have hp_le : (1 / 2 : ℝ) ^ (m₂ + 2) ≤ (1 / 2 : ℝ) ^ (m₁ + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [hu1.2, hu2.1]
      intro m₁ _ m₂ _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt_disj m₁ m₂ h
      · exact (hlt_disj m₂ m₁ h).symm
    have hI_ge : ∀ m : ℕ, ENNReal.ofReal (1 / 2) ≤ ∫⁻ u in I m, ENNReal.ofReal (cePhi u) ∂ν₀ :=
      fun m ↦ by
        have hsub : I m ⊆ Set.Icc (0 : ℝ) 1 := fun u hu ↦ by
          have hp2 : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 :=
            pow_le_one₀ (n := m + 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          have hp3 : (0 : ℝ) < (1 / 2) ^ (m + 3) := by positivity
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hvol : ν₀ (I m) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 3)) := by
          rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub,
            Real.volume_Ioo]
          congr 1; rw [pow_succ (1 / 2 : ℝ) (m + 2)]; ring
        have hpt : ∀ u ∈ I m, ENNReal.ofReal ((2 : ℝ) ^ (m + 2)) ≤ ENNReal.ofReal (cePhi u) :=
          fun u hu ↦ ENNReal.ofReal_le_ofReal <| by
            have hp4 : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 / 4 :=
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ m + 2)).trans_eq
                (by norm_num)
            have hu_gt : 1 / 4 < u := by linarith [hu.1]
            have hu_lt : u < 1 := by
              linarith [hu.2, (by positivity : (0 : ℝ) < (1 / 2) ^ (m + 3))]
            have h1' : ¬ u ≤ 0 := by linarith
            have h2' : ¬ u ≤ 1 / 4 := by linarith
            have hce_eq : cePhi u = 1 / (1 - u) := by
              unfold cePhi
              simp only [h1', ↓reduceIte, h2', hu_lt]
            rw [hce_eq, le_div_iff₀ (by linarith)]
            have h1u : 1 - u ≤ (1 / 2 : ℝ) ^ (m + 2) := by linarith [hu.1]
            exact (mul_le_mul_of_nonneg_left h1u (by positivity)).trans_eq
              (by rw [← mul_pow]; norm_num)
        refine (le_of_eq ?_).trans ((setLIntegral_mono measurable_cePhi.ennreal_ofReal hpt) |>
          fun h ↦ (le_of_eq (setLIntegral_const (I m) _).symm).trans h)
        rw [hvol, ← ENNReal.ofReal_mul (by positivity), pow_succ (1 / 2 : ℝ) (m + 2),
          ← mul_assoc, ← mul_pow]; norm_num
    by_contra hne_top
    let c := (∫⁻ u, ENNReal.ofReal (cePhi u) ∂ν₀).toReal
    let M := Nat.ceil (2 * (c + 1))
    have hM_le : M • ENNReal.ofReal (1 / 2) ≤ ∫⁻ u, ENNReal.ofReal (cePhi u) ∂ν₀ := by
      calc M • ENNReal.ofReal (1 / 2)
          = ∑ _m ∈ Finset.range M, ENNReal.ofReal (1 / 2) := by simp
        _ ≤ ∑ m ∈ Finset.range M, ∫⁻ u in I m, ENNReal.ofReal (cePhi u) ∂ν₀ :=
            Finset.sum_le_sum fun m _ ↦ hI_ge m
        _ = ∫⁻ u in ⋃ m ∈ Finset.range M, I m, ENNReal.ofReal (cePhi u) ∂ν₀ :=
            (lintegral_biUnion_finset (hI_disj.subset (Set.subset_univ _))
              (fun _ _ ↦ measurableSet_Ioo) _).symm
        _ ≤ ∫⁻ u, ENNReal.ofReal (cePhi u) ∂ν₀ := setLIntegral_le_lintegral _ _
    have htr := ENNReal.toReal_mono hne_top hM_le
    rw [ENNReal.toReal_nsmul, nsmul_eq_mul, ENNReal.toReal_ofReal (by norm_num)] at htr
    have hceil : 2 * (c + 1) ≤ (M : ℝ) := Nat.le_ceil _
    have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
    linarith
  refine ⟨μW, hprob, hW_pos, hscale, hlin_W, fun {B} hB {n} hn2 {p} hp ↦ ?_⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hpIcc
  let P := graphMeasure (Measure.dirac ()) μW (fun _ : Edge n ↦ p)
  have : IsProbabilityMeasure P := isProbabilityMeasure_graphMeasure _ μW fun _ ↦ hpIcc
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  have hne01 : v₀ ≠ v₁ := Fin.ext_iff.not.mpr (by simp [v₀, v₁])
  let e₀ : Edge n := mkEdge v₀ v₁ hne01
  let b_star : Edge n → Bool := fun e ↦ decide (v₀ ∈ e.1)
  have hstar_lb : ∀ ω : GraphConfig n Unit, edgeState ω = b_star →
      (∀ e : Edge n, 0 ≤ edgeWeight ω e) →
      B * edgeWeight ω e₀ ≤ mstCost (fun _ _ : Unit ↦ B) ω := fun ω hb hW_nn ↦ by
    have hreach : ∀ u : Fin n, (randomGraph ω).Reachable v₀ u := fun u ↦ by
      by_cases h : v₀ = u
      · subst h; exact Reachable.refl _
      · exact Adj.reachable ((randomGraph_adj_of_ne ω h).mpr (by rw [hb]; simp [b_star]))
    have hconn : (randomGraph ω).Connected := ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
    obtain ⟨T, hTG, hT, hT_min⟩ :=
      exists_isTree_edgeCost_eq_minSpanningTreeCost hconn (edgeCostFn (fun _ _ ↦ B) ω)
    let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    have he0_mem : s(v₀, v₁) ∈ T.edgeFinset := by
      obtain ⟨wlk⟩ := hT.1.preconnected v₁ v₀
      have hnnil : ¬ wlk.Nil := fun h ↦ hne01.symm (Walk.Nil.eq h)
      have hadj : T.Adj v₁ wlk.snd := (wlk.firstDart hnnil).adj
      have hadjG := hTG hadj
      have hb1u : b_star (mkEdge v₁ wlk.snd hadjG.ne) = true :=
        hb ▸ (randomGraph_adj_of_ne ω hadjG.ne).mp hadjG
      rcases Sym2.mem_iff.mp (of_decide_eq_true hb1u) with heq | heq
      · exact absurd heq hne01
      · have hs_eq : s(v₁, wlk.snd) = s(v₀, v₁) :=
          (congrArg (fun x ↦ s(v₁, x)) heq.symm).trans Sym2.eq_swap
        rw [← hs_eq, mem_edgeFinset, mem_edgeSet]; exact hadj
    rw [mstCost_def, ← hT_min, edgeCost_def]
    refine (le_of_eq ?_).trans (Finset.single_le_sum
      (fun e _ ↦ edgeCostFn_nonneg (fun _ _ ↦ hB.le) hW_nn e) he0_mem)
    exact (edgeCostFn_mk (fun _ _ : Unit ↦ (rfl : B = B)) ω hne01).symm
  let S_star : Set ((Edge n → Bool) × (Edge n → ℝ)) :=
    ({b_star} : Set (Edge n → Bool)) ×ˢ Set.univ.pi (fun _ : Edge n ↦ Set.Ici (0 : ℝ))
  have hS_meas : MeasurableSet S_star :=
    (MeasurableSet.of_discrete (s := {b_star})).prod
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)
  let g : (Edge n → Bool) × (Edge n → ℝ) → ℝ≥0∞ :=
    S_star.indicator fun bw ↦ ENNReal.ofReal (B * bw.2 e₀)
  have hg_meas : Measurable g :=
    (((measurable_const (a := B)).mul
      ((measurable_pi_apply e₀).comp measurable_snd)).ennreal_ofReal).indicator hS_meas
  have hmp := measurePreserving_projBW (n := n) (Measure.dirac ()) μW hpIcc
  let πB : Measure (Edge n → Bool) := Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure p
  let πW : Measure (Edge n → ℝ) := Measure.pi fun _ : Edge n ↦ μW
  have hpB_ne0 : πB {b_star} ≠ 0 := by
    rw [show ({b_star} : Set (Edge n → Bool)) = Set.univ.pi (fun e ↦ {b_star e}) by
      ext b; simp [funext_iff], Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun e _ ↦ ?_
    cases b_star e <;> simp [ENNReal.ofReal_eq_zero, not_le, hp.1, hp.2]
  have hπW_nn : ∀ᵐ w ∂πW, w ∈ Set.univ.pi (fun _ : Edge n ↦ Set.Ici (0 : ℝ)) := by
    have heq : (∀ᵐ w ∂πW, w ∈ Set.univ.pi (fun _ : Edge n ↦ Set.Ici (0 : ℝ))) ↔
        ∀ᵐ w ∂πW, ∀ e : Edge n, 0 ≤ w e := by
      simp only [Set.mem_univ_pi, Set.mem_Ici]
    rw [heq, ae_all_iff]
    intro e; rw [ae_iff, show {w : Edge n → ℝ | ¬ 0 ≤ w e} =
        (fun w : Edge n → ℝ ↦ w e) ⁻¹' Set.Iio 0 by ext; simp,
      ← Measure.map_apply (measurable_pi_apply e) measurableSet_Iio,
      (measurePreserving_eval (fun _ : Edge n ↦ μW) e).map_eq]
    exact measure_mono_null Set.Iio_subset_Iic_self hW_pos
  have hπW_top : ∫⁻ w, g (b_star, w) ∂πW = ⊤ := by
    have hae_eq : (fun w ↦ g (b_star, w)) =ᵐ[πW] fun w ↦ ENNReal.ofReal (B * w e₀) :=
      hπW_nn.mono fun w hw ↦ Set.indicator_of_mem (Set.mk_mem_prod rfl hw) _
    rw [lintegral_congr_ae hae_eq]
    simp_rw [ENNReal.ofReal_mul hB.le]
    rw [lintegral_const_mul _ (measurable_pi_apply e₀).ennreal_ofReal,
      ← lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal x) measurable_id.ennreal_ofReal
        (measurable_pi_apply e₀),
      (measurePreserving_eval (fun _ : Edge n ↦ μW) e₀).map_eq, hlin_W,
      ENNReal.mul_top (by simp [ENNReal.ofReal_eq_zero, not_le, hB])]
  have hlin_top : ∫⁻ ω, ENNReal.ofReal (mstCost (fun _ _ : Unit ↦ B) ω) ∂P = ⊤ := by
    have hg_top : ∫⁻ ω, g (edgeState ω, edgeWeight ω) ∂P = ⊤ := by
      have hbw_top : ∫⁻ bw, g bw ∂bwMeasure n p μW = ⊤ := by
        have hF : (∫⁻ b in ({b_star} : Set (Edge n → Bool)),
            (fun b' ↦ ∫⁻ w, g (b', w) ∂πW) b ∂πB) = ⊤ := by
          have hc : Set.EqOn (fun b' ↦ ∫⁻ w, g (b', w) ∂πW)
              (fun _ ↦ ∫⁻ w, g (b_star, w) ∂πW) {b_star} :=
            fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]
          rw [setLIntegral_congr_fun (MeasurableSet.of_discrete (s := {b_star})) hc,
            setLIntegral_const, hπW_top, ENNReal.top_mul hpB_ne0]
        refine top_unique <| (le_of_eq hF.symm).trans ?_
        rw [bwMeasure_def, lintegral_prod g hg_meas.aemeasurable]
        exact setLIntegral_le_lintegral {b_star} (fun b' ↦ ∫⁻ w, g (b', w) ∂πW)
      rw [← hmp.map_eq, lintegral_map hg_meas hmp.measurable] at hbw_top
      exact hbw_top
    refine top_unique <| (le_of_eq hg_top.symm).trans (lintegral_mono fun ω ↦ ?_)
    dsimp only [g]
    by_cases hs : (edgeState ω, edgeWeight ω) ∈ S_star
    · rw [Set.indicator_of_mem hs]
      exact ENNReal.ofReal_le_ofReal (hstar_lb ω hs.1 fun e ↦ hs.2 e trivial)
    · rw [Set.indicator_of_notMem hs]; exact zero_le
  refine ⟨hlin_top, fun hint ↦ ?_⟩
  have hae_nn : ∀ᵐ ω ∂P, 0 ≤ mstCost (fun _ _ : Unit ↦ B) ω :=
    (ae_edgeWeight_nonneg _ μW hW_pos fun _ ↦ hpIcc).mono fun ω hW ↦
      mstCost_nonneg (fun _ _ ↦ hB.le) hW
  exact ENNReal.ofReal_ne_top ((ofReal_integral_eq_lintegral_ofReal hint hae_nn).trans hlin_top)

/-- **Boundary and lower-index domain-ill-definedness lemma for `H(1)`**:
for **every** probability measure `ν : Measure ℝ`, `{x : ℝ | 0 < x ∧ cdf ν x ≤ 1} = Set.Ioi 0`
is not bounded above, so `max {x > 0 : F(x) ≤ 1}` fails to exist in `ℝ`. Taking
`μW = expMeasure 1`, `μX = Measure.dirac ()`, `r = fun _ _ ↦ 1`, and `B = 1` satisfies
boundedness, `CdfLogScaling`, and finite second moment `Integrable (fun w ↦ w ^ 2) μW`.
For every `κ > 0`: at the boundary `pSeq n = κ * log n / n`, the argument
`κ * log n / (n * pSeq n)` equals `1` (hitting the undefined endpoint `H(1)`) while both `nuWt`
and `muWt` are empty sums (`nuWt = 0`, `muWt = 0`, making `ν_wt^2 / (κ * μ_wt)` an
indeterminate `0 / 0`); even at even sizes `n = 2 * m` strictly above threshold
(`p_even m = κ * log (2 * m) / m`), the unshifted starting index `j₀ = κ * log n / p = m` hits
the undefined `H(1)` argument `κ * log (2 * m) / (m * p_even m) = 1`. -/
theorem thm_min_cst_strong_boundary_counterexample :
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1} = Set.Ioi (0 : ℝ) ∧
      ¬ BddAbove {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1}) ∧
    let μW : Measure ℝ := ProbabilityTheory.expMeasure 1
    let μX : Measure Unit := Measure.dirac ()
    let r : Unit → Unit → ℝ := fun _ _ ↦ (1 : ℝ)
    let B : ℝ := 1
    IsProbabilityMeasure μW ∧ IsProbabilityMeasure μX ∧
      0 < B ∧ Measurable (Function.uncurry r) ∧
      (∀ x y, 0 < r x y) ∧ (∀ x y, r x y = r y x) ∧ (∀ x y, r x y ≤ B) ∧
      μW (Set.Iic 0) = 0 ∧
      CdfLogScaling μW ((1 - Real.exp (-1)) / 4) 1 1 ∧
      Integrable (fun w : ℝ ↦ w ^ 2) μW ∧
      ¬ BddAbove {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf μW x ≤ 1} ∧
      ∀ {κ : ℝ}, 0 < κ →
        let pSeq : ℕ → ℝ := fun n ↦ κ * Real.log n / n
        let p_even : ℕ → ℝ := fun m ↦ κ * Real.log ((2 * m : ℕ) : ℝ) / (m : ℝ)
        (∀ᶠ n : ℕ in Filter.atTop,
          pSeq n ∈ Set.Ioo (0 : ℝ) 1 ∧
          κ * Real.log n ≤ (n : ℝ) * pSeq n ∧
          κ * Real.log n / ((n : ℝ) * pSeq n) = 1 ∧
          nuWt μW κ n (pSeq n) = 0 ∧
          muWt μW κ n (pSeq n) = 0) ∧
        (∀ᶠ m : ℕ in Filter.atTop,
          p_even m ∈ Set.Ioo (0 : ℝ) 1 ∧
          ((2 * m : ℕ) : ℝ) * p_even m = 2 * κ * Real.log ((2 * m : ℕ) : ℝ) ∧
          κ * Real.log ((2 * m : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) * p_even m ∧
          κ * Real.log ((2 * m : ℕ) : ℝ) / p_even m = (m : ℝ) ∧
          κ * Real.log ((2 * m : ℕ) : ℝ) / ((m : ℝ) * p_even m) = 1) := by
  have hall : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1} = Set.Ioi (0 : ℝ) ∧
      ¬ BddAbove {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1} := by
    intro ν _
    have hset : {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf ν x ≤ 1} = Set.Ioi (0 : ℝ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
      intro _
      exact cdf_le_one ν x
    exact ⟨hset, hset ▸ not_bddAbove_Ioi 0⟩
  refine ⟨hall, ?_⟩
  intro μW μX r B
  have hW_prob : IsProbabilityMeasure μW :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hX_prob : IsProbabilityMeasure μX := inferInstance
  have hW_pos : μW (Set.Iic 0) = 0 := by
    have h0 : ProbabilityTheory.cdf μW 0 = 0 := by
      rw [ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
      norm_num
    rw [cdf_eq_real, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top μW _)
  have hexp_neg1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hD_pos : 0 < (1 - Real.exp (-1)) / 4 := by linarith
  have hcdf_exp_pos : ∀ x : ℝ, 0 ≤ x → ProbabilityTheory.cdf μW x = 1 - Real.exp (-x) := by
    intro x hx
    rw [ProbabilityTheory.cdf_expMeasure_eq zero_lt_one x, ite_eq_left hx, one_mul]
  have hcdf_strict :
      StrictMonoOn (ProbabilityTheory.cdf μW) (Set.Ioo (1 / 2 - 1 / 4) (1 / 2 + 1 / 4)) := by
    intro a ha b hb hab
    rw [hcdf_exp_pos a (by linarith [ha.1]), hcdf_exp_pos b (by linarith [hb.1])]
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]
  have hconc : ∀ y : ℝ, 0 < y → y < 1 → (1 - Real.exp (-1)) * y ≤ 1 - Real.exp (-y) := by
    intro y hy0 hy1
    let f : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let f' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    have hfc : Continuous f := Real.continuous_exp.comp continuous_neg
    have hfd : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
      simpa [f, f', mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
    obtain ⟨c₁, hc₁, hslope₁⟩ :=
      exists_hasDerivAt_eq_slope f f' hy0 hfc.continuousOn fun t _ ↦ hfd t
    obtain ⟨c₂, hc₂, hslope₂⟩ :=
      exists_hasDerivAt_eq_slope f f' hy1 hfc.continuousOn fun t _ ↦ hfd t
    have hfc_lt : f' c₁ < f' c₂ := by
      dsimp [f']
      linarith [Real.exp_lt_exp.mpr (neg_lt_neg (hc₁.2.trans hc₂.1))]
    have hsl_lt : (Real.exp (-y) - 1) / y < (Real.exp (-1) - Real.exp (-y)) / (1 - y) := by
      have h1 : f' c₁ = (Real.exp (-y) - 1) / y := by
        simpa [f] using hslope₁
      have h2 : f' c₂ = (Real.exp (-1) - Real.exp (-y)) / (1 - y) := by
        simpa [f] using hslope₂
      linarith
    have hcross : (Real.exp (-y) - 1) * (1 - y) < (Real.exp (-1) - Real.exp (-y)) * y :=
      (div_lt_div_iff₀ hy0 (sub_pos.mpr hy1)).mp hsl_lt
    have hlin : (Real.exp (-y) - 1) * (1 - y) - (Real.exp (-1) - Real.exp (-y)) * y =
        Real.exp (-y) - (1 - (1 - Real.exp (-1)) * y) := by
      ring
    linarith
  have hscale : CdfLogScaling μW ((1 - Real.exp (-1)) / 4) 1 1 := by
    refine ⟨hD_pos, zero_lt_one, zero_lt_one, ⟨1 / 4, by norm_num, hcdf_strict⟩, ?_⟩
    intro k hk x hx0 hxk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hkx_pos : 0 < (k : ℝ) * x := mul_pos hk_pos hx0
    have hkx_lt1 : (k : ℝ) * x < 1 := (lt_div_iff₀' hk_pos).mp hxk
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hlog_eq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      rw [Real.log_sqrt hk_pos.le]
      ring
    have hlog_le_sqrt : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    have hlog_sq : (Real.log (k : ℝ)) ^ 2 ≤ 4 * (k : ℝ) := by
      have hsq := pow_le_pow_left₀ (Real.log_nonneg hk_ge1) hlog_le_sqrt 2
      rw [mul_pow, Real.sq_sqrt hk_pos.le] at hsq
      linarith
    have hcdf_x_le : ProbabilityTheory.cdf μW x ≤ x := by
      rw [hcdf_exp_pos x hx0.le]
      linarith [Real.add_one_le_exp (-x)]
    have hcdf_kx_ge :
        (1 - Real.exp (-1)) * ((k : ℝ) * x) ≤ ProbabilityTheory.cdf μW ((k : ℝ) * x) := by
      rw [hcdf_exp_pos ((k : ℝ) * x) hkx_pos.le]
      exact hconc ((k : ℝ) * x) hkx_pos hkx_lt1
    have hpow_eq : (Real.log (k : ℝ)) ^ ((1 : ℝ) + 1) = (Real.log (k : ℝ)) ^ 2 := by
      rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow_eq]
    have hmul1 : ((1 - Real.exp (-1)) / 4) * (Real.log (k : ℝ)) ^ 2 *
        ProbabilityTheory.cdf μW x ≤ ((1 - Real.exp (-1)) / 4) * (4 * (k : ℝ)) * x := by
      refine mul_le_mul ?_ hcdf_x_le (cdf_nonneg μW x) (by positivity)
      exact mul_le_mul_of_nonneg_left hlog_sq hD_pos.le
    have heq : ((1 - Real.exp (-1)) / 4) * (4 * (k : ℝ)) * x =
        (1 - Real.exp (-1)) * ((k : ℝ) * x) := by
      ring
    exact hmul1.trans (heq ▸ hcdf_kx_ge)
  obtain ⟨C₀, hC₀, hccdf_scale⟩ := ccdf_expMeasure_one_scaling (s := 3) (by norm_num)
  have hW_iio : μW (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hW_pos
  have hW_sq : Integrable (fun w : ℝ ↦ w ^ 2) μW :=
    (lemma_hz_c μW hW_iio hC₀ zero_lt_one (by norm_num) hccdf_scale).1
  have hnot_bdd : ¬ BddAbove {x : ℝ | 0 < x ∧ ProbabilityTheory.cdf μW x ≤ 1} := (hall μW).2
  refine ⟨hW_prob, hX_prob, zero_lt_one, measurable_const, fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, hW_pos, hscale, hW_sq, hnot_bdd, ?_⟩
  intro κ hκ pSeq p_even
  have hlog_div_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ 1 / (1 * x + 0))
        Filter.atTop (nhds 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 1 / (1 * (n : ℝ) + 0))
        Filter.atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h2
  have hp_tendsto : Filter.Tendsto pSeq Filter.atTop (nhds 0) := by
    simpa only [pSeq, mul_div_assoc', mul_zero] using hlog_div_tendsto.const_mul κ
  have h2m_tendsto : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hp_even_tendsto : Filter.Tendsto p_even Filter.atTop (nhds 0) := by
    have hlim := (hlog_div_tendsto.comp h2m_tendsto).const_mul (2 * κ)
    rw [mul_zero] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [Function.comp_def, p_even]
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · have h_ev_p : ∀ᶠ n : ℕ in Filter.atTop, pSeq n < 1 := hp_tendsto (Iio_mem_nhds zero_lt_one)
    filter_upwards [Filter.eventually_ge_atTop 2, h_ev_p] with n hn2 hp1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_lt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1_lt
    have hp_pos : 0 < pSeq n := by
      dsimp [pSeq]
      positivity
    have hp_Ioo : pSeq n ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp_pos, hp1⟩
    have hnp : (n : ℝ) * pSeq n = κ * Real.log (n : ℝ) := by
      dsimp [pSeq]
      exact mul_div_cancel₀ _ hn_pos.ne'
    have hratio : κ * Real.log (n : ℝ) / pSeq n = (n : ℝ) := by
      dsimp [pSeq]
      field_simp
    have harg1 : κ * Real.log (n : ℝ) / ((n : ℝ) * pSeq n) = 1 := by
      rw [hnp, div_self (mul_pos hκ hlog_pos).ne']
    have hnu : nuWt μW κ n (pSeq n) = 0 := by
      rw [nuWt_def, hratio, Nat.floor_natCast, Finset.Ico_eq_empty (by omega : ¬ n + 1 < n),
        Finset.sum_empty]
    have hmu : muWt μW κ n (pSeq n) = 0 := by
      rw [muWt_def, hratio, Nat.floor_natCast, Finset.Ico_eq_empty (by omega : ¬ n + 1 < n),
        Finset.sum_empty]
    exact ⟨hp_Ioo, hnp.ge, harg1, hnu, hmu⟩
  · have h_ev_pe : ∀ᶠ m : ℕ in Filter.atTop, p_even m < 1 :=
      hp_even_tendsto (Iio_mem_nhds zero_lt_one)
    filter_upwards [Filter.eventually_ge_atTop 1, h_ev_pe] with m hm1 hpe1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h2m_gt1 : (1 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * m)
    have hlog_pos : 0 < Real.log ((2 * m : ℕ) : ℝ) := Real.log_pos h2m_gt1
    have hpe_pos : 0 < p_even m := by
      dsimp [p_even]
      positivity
    have hnp_eq : ((2 * m : ℕ) : ℝ) * p_even m = 2 * κ * Real.log ((2 * m : ℕ) : ℝ) := by
      dsimp [p_even]
      push_cast
      field_simp
    have hnp_ge : κ * Real.log ((2 * m : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) * p_even m := by
      rw [hnp_eq]
      linarith [mul_pos hκ hlog_pos]
    have hj0_eq : κ * Real.log ((2 * m : ℕ) : ℝ) / p_even m = (m : ℝ) := by
      dsimp [p_even]
      field_simp
    have hm_pe_eq : (m : ℝ) * p_even m = κ * Real.log ((2 * m : ℕ) : ℝ) := by
      dsimp [p_even]
      exact mul_div_cancel₀ _ hm_pos.ne'
    have harg1 : κ * Real.log ((2 * m : ℕ) : ℝ) / ((m : ℝ) * p_even m) = 1 := by
      rw [hm_pe_eq, div_self (mul_pos hκ hlog_pos).ne']
    exact ⟨⟨hpe_pos, hpe1⟩, hnp_eq, hnp_ge, hj0_eq, harg1⟩

end Counterexample

end Papers.arxiv_2609_26162

end

end
