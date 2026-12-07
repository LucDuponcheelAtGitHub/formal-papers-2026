module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Hernández, Luke Hetzel, "On growth
   rates of infinite and finite sumsets", arXiv:2606.07310v1, https://arxiv.org/abs/2606.07310.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07310.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2606_07310.BinomialJensen

/-!
# General Finitistic Intersectivity Lemma and Growth-Rate Repair

This module establishes the `k`-dimensional finitistic intersectivity lemma (Theorem 4.2,
`main.tex:599-602`) and resolves the statement discrepancy in the 1-dimensional finitistic
intersectivity lemma (Theorem B / Theorem 4.1, `main.tex:300-303, 552-555`):

1. **General finitistic intersectivity (`finitisticIntersectivityLemma_gen`)**: for
   `0 < δ' < δ < 1`, `1 ≤ k`, `0 < σ < 1 / log (δ'⁻¹)`, `α > 0`, and `M = ω(N ^ α)`, every
   sufficiently large `N` and every family `A : (Fin k → ℕ) → Finset ℕ` of subsets of `[1, N]` of
   size `≥ δ * N` admits `B₁, ..., B_k ⊆ [1, M N]` with `|B_i| ≥ (σ * log N) ^ (1 / k)` whose
   product intersection has cardinality at least `N ^ (1 - σ * log (δ'⁻¹))`.
2. **Disproof of the unmodified 1-dimensional statement
   (`not_finitisticIntersectivityLemma_unmodified`)**: when `δ' = δ`, the unmodified statement
   fails already at `δ = 1 / 2`, `σ = 1 / (2 * log 2)`, `α = 1 / 2`, and `M N = N`. Along
   `N = 2 ^ (2 * m + 1)`, `σ * log N = m + 1 / 2` forces `|B| ≥ m + 1`, losing a factor relative
   to `δ ^ (σ * log N)`, and an exponential-moment counting argument produces families `A` of
   subsets of size `N / 2` whose `(m + 1)`-fold intersections all have size `< √N`.
3. **Sharp repaired 1-dimensional lemma (`finitisticIntersectivityLemma_repaired`)**: replacing
   `δ` with any `δ' < δ` yields the sharp repaired 1-dimensional statement as the `k = 1` case of
   `finitisticIntersectivityLemma_gen`.

## Main declarations

* `Papers.arxiv_2606_07310.finitisticIntersectivityLemma_gen`
* `Papers.arxiv_2606_07310.finitisticIntersectivity_unmodified_counterexample`
* `Papers.arxiv_2606_07310.not_finitisticIntersectivityLemma_unmodified`
* `Papers.arxiv_2606_07310.finitisticIntersectivityLemma_repaired`

## Source correspondence

Corresponds to `main.tex`: Theorem 4.2 (`main.tex:599-602`) and Theorem B / Theorem 4.1
(`main.tex:300-303, 552-555`; see `README.md#formalization-notes` for the 1-dimensional density
relaxation).
-/

public section

namespace Papers.arxiv_2606_07310

open Filter Set
open scoped Topology

/-! ### Part 1: Analytic bounds and inductive averaging for Theorem 4.2 -/

section GeneralFIL

private noncomputable def filBlockSize (k : ℕ) (σ : ℝ) (N : ℕ) : ℕ :=
  Nat.ceil ((σ * Real.log (N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)))

private noncomputable def filDensityIter (δ : ℝ) (u : ℕ) : ℕ → ℝ
  | 0 => δ
  | i + 1 => (1 / 2 : ℝ) * (filDensityIter δ u i) ^ u

private lemma filDensityIter_eq (δ : ℝ) (u i : ℕ) :
    filDensityIter δ u i = (1 / 2 : ℝ) ^ (∑ j ∈ Finset.range i, u ^ j) * δ ^ (u ^ i) := by
  induction i with
  | zero => simp [filDensityIter]
  | succ i ih =>
    rw [filDensityIter, ih, mul_pow, ← pow_mul, ← pow_mul]
    have hsum : 1 + (∑ j ∈ Finset.range i, u ^ j) * u = ∑ j ∈ Finset.range (i + 1), u ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.sum_mul, add_comm]
      congr 1
    rw [← hsum, pow_add, pow_one, mul_assoc]
    congr 1

private lemma filDensityIter_pos {δ : ℝ} (hδ : 0 < δ) (u i : ℕ) : 0 < filDensityIter δ u i := by
  induction i with
  | zero => exact hδ
  | succ i ih =>
    rw [filDensityIter]
    positivity

private lemma filDensityIter_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (u i : ℕ) :
    filDensityIter δ u i ≤ 1 := by
  induction i with
  | zero => exact hδ1
  | succ i ih =>
    rw [filDensityIter]
    have hpow : (filDensityIter δ u i) ^ u ≤ 1 := pow_le_one₀ (filDensityIter_pos hδ0 u i).le ih
    linarith

private lemma filDensityIter_antitone {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {u : ℕ} (hu : 1 ≤ u) :
    Antitone (filDensityIter δ u) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [filDensityIter]
  have hpos := filDensityIter_pos hδ0 u i
  have hle := filDensityIter_le_one hδ0 hδ1 u i
  have hpow : (filDensityIter δ u i) ^ u ≤ filDensityIter δ u i := by
    calc
      (filDensityIter δ u i) ^ u ≤ (filDensityIter δ u i) ^ 1 :=
        pow_le_pow_of_le_one hpos.le hle hu
      _ = filDensityIter δ u i := pow_one _
  linarith

private lemma tendsto_log_natCast_atTop :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_filBlockSize_base_atTop {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    Filter.Tendsto (fun N : ℕ ↦ (σ * Real.log (N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)))
      Filter.atTop Filter.atTop := by
  have hkpos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
  exact (tendsto_rpow_atTop hkpos).comp
    (tendsto_log_natCast_atTop.const_mul_atTop hσ)

private lemma tendsto_filBlockSize_atTop {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    Filter.Tendsto (fun N : ℕ ↦ (filBlockSize k σ N : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.le_ceil _) (tendsto_filBlockSize_base_atTop hk hσ)

private lemma tendsto_filBlockSize_pow_div_atTop {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (filBlockSize k σ N : ℝ) ^ k / (σ * Real.log (N : ℝ)))
      Filter.atTop (𝓝 1) := by
  let x : ℕ → ℝ := fun N ↦ (σ * Real.log (N : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
  have hx_tend : Filter.Tendsto x Filter.atTop Filter.atTop :=
    tendsto_filBlockSize_base_atTop hk hσ
  have hlog_pos : ∀ᶠ N : ℕ in Filter.atTop, 0 < σ * Real.log (N : ℝ) :=
    (tendsto_log_natCast_atTop.const_mul_atTop hσ).eventually_gt_atTop 0
  have hx_pos : ∀ᶠ N : ℕ in Filter.atTop, 0 < x N :=
    hx_tend.eventually_gt_atTop 0
  have hratio : Filter.Tendsto (fun N : ℕ ↦ (filBlockSize k σ N : ℝ) / x N)
      Filter.atTop (𝓝 1) := by
    have hupper : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + (x N)⁻¹) Filter.atTop (𝓝 1) := by
      simpa only [add_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hx_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hx_pos] with N hxN
      exact (one_le_div hxN).mpr (Nat.le_ceil (x N))
    · filter_upwards [hx_pos] with N hxN
      have hceil : (filBlockSize k σ N : ℝ) < x N + 1 := Nat.ceil_lt_add_one hxN.le
      rw [div_le_iff₀ hxN, one_add_mul, inv_mul_cancel₀ hxN.ne']
      exact hceil.le
  have hpow_lim : Filter.Tendsto (fun N : ℕ ↦ ((filBlockSize k σ N : ℝ) / x N) ^ k)
      Filter.atTop (𝓝 1) := by
    simpa only [one_pow] using hratio.pow k
  refine hpow_lim.congr' ?_
  filter_upwards [hlog_pos] with N hN
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hxk : x N ^ k = σ * Real.log (N : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hk_ne, Real.rpow_one]
  rw [div_pow, hxk]

private lemma tendsto_sum_pow_div_pow_nhds_zero {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (m : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ j ∈ Finset.range m, (filBlockSize k σ N : ℝ) ^ j) /
        (filBlockSize k σ N : ℝ) ^ m)
      Filter.atTop (𝓝 0) := by
  have hu_tend := tendsto_filBlockSize_atTop hk hσ
  have hupper : Filter.Tendsto (fun N : ℕ ↦ (m : ℝ) / (filBlockSize k σ N : ℝ))
      Filter.atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (m : ℝ))).mul (tendsto_inv_atTop_zero.comp hu_tend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.Eventually.of_forall fun N ↦ ?_
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [hu_tend.eventually_ge_atTop 1] with N hN1
    have hu_pos : (0 : ℝ) < (filBlockSize k σ N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    rw [div_le_div_iff₀ (pow_pos hu_pos m) hu_pos]
    have hsum_le : (∑ j ∈ Finset.range m, (filBlockSize k σ N : ℝ) ^ j) *
        (filBlockSize k σ N : ℝ) ≤ (m : ℝ) * (filBlockSize k σ N : ℝ) ^ m := by
      rw [Finset.sum_mul]
      calc
        ∑ j ∈ Finset.range m, (filBlockSize k σ N : ℝ) ^ j * (filBlockSize k σ N : ℝ)
            = ∑ j ∈ Finset.range m, (filBlockSize k σ N : ℝ) ^ (j + 1) := by
              refine Finset.sum_congr rfl fun j _ ↦ (pow_succ _ _).symm
        _ ≤ ∑ _j ∈ Finset.range m, (filBlockSize k σ N : ℝ) ^ m := by
              refine Finset.sum_le_sum fun j hj ↦ pow_le_pow_right₀ hN1 ?_
              exact Finset.mem_range.mp hj
        _ = (m : ℝ) * (filBlockSize k σ N : ℝ) ^ m := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hsum_le

private lemma eventually_filDensityIter_k_ge {δ δ' σ : ℝ} {k : ℕ}
    (hδ'0 : 0 < δ') (hδ'δ : δ' < δ) (hk : 1 ≤ k) (hσ0 : 0 < σ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (1 - σ * Real.log (δ'⁻¹)) ≤ (N : ℝ) * filDensityIter δ (filBlockSize k σ N) k := by
  have hδ0 : 0 < δ := hδ'0.trans hδ'δ
  have hpow_div := tendsto_filBlockSize_pow_div_atTop hk hσ0
  have hsum_div := tendsto_sum_pow_div_pow_nhds_zero hk hσ0 k
  have hsum_σL : Filter.Tendsto
      (fun N : ℕ ↦ (∑ j ∈ Finset.range k, (filBlockSize k σ N : ℝ) ^ j) /
        (σ * Real.log (N : ℝ))) Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto
        (fun N : ℕ ↦
          ((∑ j ∈ Finset.range k, (filBlockSize k σ N : ℝ) ^ j) / (filBlockSize k σ N : ℝ) ^ k) *
            ((filBlockSize k σ N : ℝ) ^ k / (σ * Real.log (N : ℝ))))
        Filter.atTop (𝓝 (0 * 1)) := hsum_div.mul hpow_div
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [(tendsto_filBlockSize_atTop hk hσ0).eventually_ge_atTop 1] with N hu1
    have huk : (filBlockSize k σ N : ℝ) ^ k ≠ 0 := pow_ne_zero k (by linarith)
    rw [div_mul_div_cancel₀ huk]
  have hlog_ratio : Filter.Tendsto
      (fun N : ℕ ↦ Real.log (filDensityIter δ (filBlockSize k σ N) k) / (σ * Real.log (N : ℝ)))
      Filter.atTop (𝓝 (Real.log δ)) := by
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦
          - ((∑ j ∈ Finset.range k, (filBlockSize k σ N : ℝ) ^ j) /
              (σ * Real.log (N : ℝ))) * Real.log 2 +
            ((filBlockSize k σ N : ℝ) ^ k / (σ * Real.log (N : ℝ))) * Real.log δ)
        Filter.atTop (𝓝 (-0 * Real.log 2 + 1 * Real.log δ)) :=
      (hsum_σL.neg.mul_const (Real.log 2)).add (hpow_div.mul_const (Real.log δ))
    rw [neg_zero, zero_mul, zero_add, one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards with N
    rw [filDensityIter_eq, Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hδ0.ne'),
      Real.log_pow, Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
    push_cast
    ring
  have hlog_lt : Real.log δ' < Real.log δ := Real.log_lt_log hδ'0 hδ'δ
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log δ' ≤ Real.log (filDensityIter δ (filBlockSize k σ N) k) / (σ * Real.log (N : ℝ)) :=
    hlog_ratio.eventually (Ici_mem_nhds hlog_lt)
  have hN_pos : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℝ) < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop 0
  have hσL_pos : ∀ᶠ N : ℕ in Filter.atTop, 0 < σ * Real.log (N : ℝ) :=
    (tendsto_log_natCast_atTop.const_mul_atTop hσ0).eventually_gt_atTop 0
  filter_upwards [hev_log, hN_pos, hσL_pos] with N hlog hN hσL
  have hmul_log : Real.log (N : ℝ) * (- (σ * Real.log (δ'⁻¹))) ≤
      Real.log (filDensityIter δ (filBlockSize k σ N) k) := by
    have h1 := (le_div_iff₀ hσL).mp hlog
    rw [Real.log_inv]
    linarith
  have hd_ge : (N : ℝ) ^ (- (σ * Real.log (δ'⁻¹))) ≤ filDensityIter δ (filBlockSize k σ N) k := by
    rw [Real.rpow_def_of_pos hN, ← Real.exp_log (filDensityIter_pos hδ0 (filBlockSize k σ N) k)]
    exact Real.exp_le_exp.mpr hmul_log
  calc
    (N : ℝ) ^ (1 - σ * Real.log (δ'⁻¹))
        = (N : ℝ) ^ ((1 : ℝ) + (- (σ * Real.log (δ'⁻¹)))) := by ring_nf
    _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (- (σ * Real.log (δ'⁻¹))) := Real.rpow_add hN _ _
    _ = (N : ℝ) * (N : ℝ) ^ (- (σ * Real.log (δ'⁻¹))) := by rw [Real.rpow_one]
    _ ≤ (N : ℝ) * filDensityIter δ (filBlockSize k σ N) k :=
      mul_le_mul_of_nonneg_left hd_ge hN.le

private lemma eventually_filDensityIter_pred_lower {δ α : ℝ} {k : ℕ} {σ : ℝ}
    (hδ0 : 0 < δ) (hk : 1 ≤ k) (hσ0 : 0 < σ) (hα : 0 < α) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (- (α / 4)) ≤ filDensityIter δ (filBlockSize k σ N) (k - 1) := by
  have hu_tend := tendsto_filBlockSize_atTop hk hσ0
  have hpow_div := tendsto_filBlockSize_pow_div_atTop hk hσ0
  have hsum_div := tendsto_sum_pow_div_pow_nhds_zero hk hσ0 (k - 1)
  have hu_pred_div_log : Filter.Tendsto
      (fun N : ℕ ↦ (filBlockSize k σ N : ℝ) ^ (k - 1) / Real.log (N : ℝ)) Filter.atTop (𝓝 0) := by
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦
          σ * ((filBlockSize k σ N : ℝ)⁻¹ *
            ((filBlockSize k σ N : ℝ) ^ k / (σ * Real.log (N : ℝ)))))
        Filter.atTop (𝓝 (σ * (0 * 1))) :=
      ((tendsto_inv_atTop_zero.comp hu_tend).mul hpow_div).const_mul σ
    rw [zero_mul, mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hu_tend.eventually_ge_atTop 1] with N hu1
    have hu_ne : (filBlockSize k σ N : ℝ) ≠ 0 := by linarith
    have hpow_k : (filBlockSize k σ N : ℝ) ^ k =
        (filBlockSize k σ N : ℝ) * (filBlockSize k σ N : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [hpow_k]
    field_simp [hu_ne, hσ0.ne']
  have hsum_div_log : Filter.Tendsto
      (fun N : ℕ ↦ (∑ j ∈ Finset.range (k - 1), (filBlockSize k σ N : ℝ) ^ j) / Real.log (N : ℝ))
      Filter.atTop (𝓝 0) := by
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦
          ((∑ j ∈ Finset.range (k - 1), (filBlockSize k σ N : ℝ) ^ j) /
            (filBlockSize k σ N : ℝ) ^ (k - 1)) *
            ((filBlockSize k σ N : ℝ) ^ (k - 1) / Real.log (N : ℝ)))
        Filter.atTop (𝓝 (0 * 0)) := hsum_div.mul hu_pred_div_log
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hu_tend.eventually_ge_atTop 1] with N hu1
    have hne : (filBlockSize k σ N : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [div_mul_div_cancel₀ hne]
  have hlog_ratio : Filter.Tendsto
      (fun N : ℕ ↦ Real.log (filDensityIter δ (filBlockSize k σ N) (k - 1)) / Real.log (N : ℝ))
      Filter.atTop (𝓝 0) := by
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦
          - ((∑ j ∈ Finset.range (k - 1), (filBlockSize k σ N : ℝ) ^ j) /
              Real.log (N : ℝ)) * Real.log 2 +
            ((filBlockSize k σ N : ℝ) ^ (k - 1) / Real.log (N : ℝ)) * Real.log δ)
        Filter.atTop (𝓝 (-0 * Real.log 2 + 0 * Real.log δ)) :=
      (hsum_div_log.neg.mul_const (Real.log 2)).add (hu_pred_div_log.mul_const (Real.log δ))
    rw [neg_zero, zero_mul, zero_add, zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards with N
    rw [filDensityIter_eq, Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hδ0.ne'),
      Real.log_pow, Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
    push_cast
    ring
  have hneg : - (α / 4) < 0 := by linarith
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop,
      - (α / 4) ≤ Real.log (filDensityIter δ (filBlockSize k σ N) (k - 1)) / Real.log (N : ℝ) :=
    hlog_ratio.eventually (Ici_mem_nhds hneg)
  have hN_pos : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℝ) < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop 0
  have hL_pos : ∀ᶠ N : ℕ in Filter.atTop, 0 < Real.log (N : ℝ) :=
    tendsto_log_natCast_atTop.eventually_gt_atTop 0
  filter_upwards [hev_log, hN_pos, hL_pos] with N hlog hN hL
  have hmul : Real.log (N : ℝ) * (- (α / 4)) ≤
      Real.log (filDensityIter δ (filBlockSize k σ N) (k - 1)) := by
    linarith [(le_div_iff₀ hL).mp hlog]
  rw [Real.rpow_def_of_pos hN, ← Real.exp_log (filDensityIter_pos hδ0 _ (k - 1))]
  exact Real.exp_le_exp.mpr hmul

private lemma eventually_two_mul_sq_le_mul_filDensityIter {δ α σ : ℝ} {k : ℕ} {M : ℕ → ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 1 ≤ k) (hσ0 : 0 < σ) (hα : 0 < α)
    (hM : IsLittleOmega (fun N : ℕ ↦ (M N : ℝ)) (fun N : ℕ ↦ (N : ℝ) ^ α)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ i < k, 2 * (filBlockSize k σ N : ℝ) ^ 2 ≤
        (M N : ℝ) * filDensityIter δ (filBlockSize k σ N) i := by
  have hlog_littleO : (fun N : ℕ ↦ Real.log (N : ℝ)) =o[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (3 * α / 8) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 3 * α / 8)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hlog_div : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ) ^ (3 * α / 8))
      Filter.atTop (𝓝 0) := hlog_littleO.tendsto_div_nhds_zero
  have hrpow_tend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (3 * α / 8)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hsq_tend : Filter.Tendsto
      (fun N : ℕ ↦ 2 * ((σ * Real.log (N : ℝ) + 1) / (N : ℝ) ^ (3 * α / 8)) ^ 2)
      Filter.atTop (𝓝 0) := by
    have hlin : Filter.Tendsto
        (fun N : ℕ ↦ σ * (Real.log (N : ℝ) / (N : ℝ) ^ (3 * α / 8)) +
          ((N : ℝ) ^ (3 * α / 8))⁻¹) Filter.atTop (𝓝 (σ * 0 + 0)) :=
      (hlog_div.const_mul σ).add (tendsto_inv_atTop_zero.comp hrpow_tend)
    rw [mul_zero, add_zero] at hlin
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ 2 * (σ * (Real.log (N : ℝ) / (N : ℝ) ^ (3 * α / 8)) +
          ((N : ℝ) ^ (3 * α / 8))⁻¹) ^ 2) Filter.atTop (𝓝 (2 * 0 ^ 2)) :=
      (hlin.pow 2).const_mul 2
    rw [zero_pow two_ne_zero, mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hrpow_tend.eventually_gt_atTop 0] with N hpos
    congr 1
    field_simp [hpos.ne']
  have hev_bound := hsq_tend.eventually (ge_mem_nhds zero_lt_one)
  have hev_M := hM.eventually_mul_le 1
  have hev_d := eventually_filDensityIter_pred_lower (σ := σ) hδ0 hk hσ0 hα
  have hev_σL := (tendsto_log_natCast_atTop.const_mul_atTop hσ0).eventually_ge_atTop 1
  have hev_u := (tendsto_filBlockSize_atTop hk hσ0).eventually_ge_atTop 1
  have hN_pos : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℝ) < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop 0
  filter_upwards [hev_bound, hev_M, hev_d, hev_σL, hev_u, hN_pos] with
    N hsq hMN hdN hσL hu1 hN_pos
  have hu_le : (filBlockSize k σ N : ℝ) ≤ σ * Real.log (N : ℝ) + 1 := by
    have hbase_pos : 0 ≤ (σ * Real.log (N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by positivity
    have hbase_le : (σ * Real.log (N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤ σ * Real.log (N : ℝ) := by
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hexp_le : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge (by positivity)
      calc
        (σ * Real.log (N : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
            ≤ (σ * Real.log (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hσL hexp_le
        _ = σ * Real.log (N : ℝ) := Real.rpow_one _
    exact (Nat.ceil_lt_add_one hbase_pos).le.trans (by linarith)
  have hN38_pos : 0 < (N : ℝ) ^ (3 * α / 8) := Real.rpow_pos_of_pos hN_pos _
  have hN34_eq : ((N : ℝ) ^ (3 * α / 8)) ^ 2 = (N : ℝ) ^ (3 * α / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1
    ring
  have htwo_sq_le : 2 * (filBlockSize k σ N : ℝ) ^ 2 ≤ (N : ℝ) ^ (3 * α / 4) := by
    have h1 : 2 * (filBlockSize k σ N : ℝ) ^ 2 ≤ 2 * (σ * Real.log (N : ℝ) + 1) ^ 2 := by
      have hu_nonneg : 0 ≤ (filBlockSize k σ N : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : 2 * (σ * Real.log (N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) ^ (3 * α / 8)) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_one (pow_pos hN38_pos 2)] at hsq
      exact hsq
    exact h1.trans (h2.trans_eq hN34_eq)
  have hprod_ge : (N : ℝ) ^ (3 * α / 4) ≤
      (M N : ℝ) * filDensityIter δ (filBlockSize k σ N) (k - 1) := by
    have hN34_split : (N : ℝ) ^ (3 * α / 4) = (N : ℝ) ^ α * (N : ℝ) ^ (- (α / 4)) := by
      rw [← Real.rpow_add hN_pos]
      congr 1
      ring
    rw [hN34_split]
    have hMN' : (N : ℝ) ^ α ≤ (M N : ℝ) := by simpa only [one_mul] using hMN
    exact mul_le_mul hMN' hdN (Real.rpow_nonneg hN_pos.le _) (by positivity)
  have hu_nat : 1 ≤ filBlockSize k σ N := by
    by_contra! hlt
    have h0 : filBlockSize k σ N = 0 := by omega
    rw [h0, Nat.cast_zero] at hu1
    linarith
  intro i hik
  have hanti : filDensityIter δ (filBlockSize k σ N) (k - 1) ≤
      filDensityIter δ (filBlockSize k σ N) i :=
    filDensityIter_antitone hδ0 hδ1 hu_nat (by omega : i ≤ k - 1)
  have hM_nonneg : (0 : ℝ) ≤ (M N : ℝ) := Nat.cast_nonneg _
  exact htwo_sq_le.trans (hprod_ge.trans (mul_le_mul_of_nonneg_left hanti hM_nonneg))

private lemma sum_update_involution {k : ℕ} {U : Type*} [Fintype U] [DecidableEq (Fin k)]
    (idx : Fin k) (F : (Fin k → U) → U → ℝ)
    (hinv : ∀ B : Fin k → U, ∀ b' b : U, F (Function.update B idx b') b = F B b) :
    (Fintype.card U : ℝ) * ∑ B : Fin k → U, F B (B idx) = ∑ B : Fin k → U, ∑ b : U, F B b := by
  let σ : U × (Fin k → U) ≃ U × (Fin k → U) :=
    { toFun := fun p ↦ (p.2 idx, Function.update p.2 idx p.1)
      invFun := fun p ↦ (p.2 idx, Function.update p.2 idx p.1)
      left_inv := fun ⟨b', B⟩ ↦ by
        simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨b', B⟩ ↦ by
        simp only [Function.update_self, Function.update_idem, Function.update_eq_self] }
  have hL : (Fintype.card U : ℝ) * ∑ B : Fin k → U, F B (B idx) =
      ∑ p : U × (Fin k → U), F p.2 (p.2 idx) := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR : ∑ B : Fin k → U, ∑ b : U, F B b = ∑ p : U × (Fin k → U), F p.2 p.1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hL, hR]
  calc
    ∑ p : U × (Fin k → U), F p.2 (p.2 idx)
        = ∑ p : U × (Fin k → U), F (σ p).2 (σ p).1 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          exact (hinv p.2 p.1 (p.2 idx)).symm
    _ = ∑ p : U × (Fin k → U), F p.2 p.1 := Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private def agreePrefix {k : ℕ} (A : (Fin k → ℕ) → Finset ℕ)
    (B : Fin k → Finset ℕ) (m : Fin k → ℕ) (i n : ℕ) : Prop :=
  ∀ m' : Fin k → ℕ, (∀ j : Fin k, j.1 < i → m' j ∈ B j) →
    (∀ j : Fin k, i ≤ j.1 → m' j = m j) → n ∈ A m'

private lemma agreePrefix_zero {k : ℕ} (A : (Fin k → ℕ) → Finset ℕ)
    (B : Fin k → Finset ℕ) (m : Fin k → ℕ) (n : ℕ) :
    agreePrefix A B m 0 n ↔ n ∈ A m := by
  refine ⟨fun h ↦ h m (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) fun _ _ ↦ rfl, ?_⟩
  intro hm m' _ hm'
  have heq : m' = m := funext fun j ↦ hm' j (Nat.zero_le _)
  rwa [heq]

private lemma agreePrefix_self {k : ℕ} (A : (Fin k → ℕ) → Finset ℕ)
    (B : Fin k → Finset ℕ) (m : Fin k → ℕ) (n : ℕ) :
    agreePrefix A B m k n ↔ ∀ m' : Fin k → ℕ, (∀ j : Fin k, m' j ∈ B j) → n ∈ A m' := by
  refine ⟨fun h m' hm' ↦ h m' (fun j _ ↦ hm' j) fun j hj ↦ absurd j.2 (not_lt.mpr hj), ?_⟩
  intro h m' hm' _
  exact h m' fun j ↦ hm' j j.2

private lemma agreePrefix_succ {k : ℕ} (A : (Fin k → ℕ) → Finset ℕ)
    (B : Fin k → Finset ℕ) (m : Fin k → ℕ) {i : ℕ} (hi : i < k) (n : ℕ) :
    agreePrefix A B m (i + 1) n ↔
      ∀ x ∈ B ⟨i, hi⟩, agreePrefix A B (Function.update m ⟨i, hi⟩ x) i n := by
  classical
  constructor
  · intro h x hx m' hm'1 hm'2
    refine h m' (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hm'1 j hlt
      · have hj_eq : j = ⟨i, hi⟩ := Fin.ext heq
        rw [hj_eq, hm'2 ⟨i, hi⟩ le_rfl, Function.update_self]
        exact hx
    · have hj_ne : j ≠ ⟨i, hi⟩ := fun hje ↦ by
        have hval : j.1 = i := congr_arg Fin.val hje
        omega
      rw [hm'2 j (by omega), Function.update_of_ne hj_ne]
  · intro h m' hm'1 hm'2
    refine h (m' ⟨i, hi⟩) (hm'1 ⟨i, hi⟩ (Nat.lt_succ_self i)) m'
      (fun j hj ↦ hm'1 j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ ?_)
    rcases eq_or_lt_of_le hj with heq | hlt
    · have hj_eq : j = ⟨i, hi⟩ := Fin.ext heq.symm
      rw [hj_eq, Function.update_self]
    · have hj_ne : j ≠ ⟨i, hi⟩ := fun hje ↦ by
        have hval : j.1 = i := congr_arg Fin.val hje
        omega
      rw [Function.update_of_ne hj_ne]
      exact hm'2 j (Nat.succ_le_of_lt hlt)

private lemma agreePrefix_update_ge {k : ℕ} (A : (Fin k → ℕ) → Finset ℕ)
    (B : Fin k → Finset ℕ) {j : Fin k} (b : Finset ℕ) (m : Fin k → ℕ) {i : ℕ}
    (hij : i ≤ j.1) (n : ℕ) :
    agreePrefix A (Function.update B j b) m i n ↔ agreePrefix A B m i n := by
  classical
  have hcongr : ∀ m' : Fin k → ℕ,
      (∀ r : Fin k, r.1 < i → m' r ∈ Function.update B j b r) ↔
        (∀ r : Fin k, r.1 < i → m' r ∈ B r) := by
    intro m'
    refine forall₂_congr fun r hr ↦ ?_
    have hrj : r ≠ j := fun hrj ↦ by subst hrj; omega
    rw [Function.update_of_ne hrj]
  simp only [agreePrefix, hcongr]

private noncomputable def filInd {k : ℕ} (A : (Fin k → ℕ) → Finset ℕ)
    (B : Fin k → Finset ℕ) (m : Fin k → ℕ) (i n : ℕ) : ℝ :=
  @ite ℝ (agreePrefix A B m i n) (Classical.propDecidable _) 1 0

private noncomputable def filL {k : ℕ} (A : (Fin k → ℕ) → Finset ℕ)
    (B : Fin k → Finset ℕ) (m : Fin k → ℕ) {i : ℕ} (hi : i < k) (n M : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun x ↦ agreePrefix A B (Function.update m ⟨i, hi⟩ x) i n)
    (Classical.decPred _) (Finset.Icc 1 M)

private lemma filStep_sum_eq {k N M u i : ℕ} (hi : i < k) (huM : u ≤ M)
    (A : (Fin k → ℕ) → Finset ℕ) (m : Fin k → ℕ) :
    let U := ↥((Finset.Icc 1 M).powersetCard u)
    ∑ B : Fin k → U, ∑ n ∈ Finset.Icc 1 N,
        filInd A (fun j ↦ (B j).1) m (i + 1) n =
      (Fintype.card U : ℝ)⁻¹ * ∑ B : Fin k → U, ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose (filL A (fun j ↦ (B j).1) m hi n M).card u : ℝ) := by
  classical
  intro U
  let idx : Fin k := ⟨i, hi⟩
  let C : Finset (Finset ℕ) := (Finset.Icc 1 M).powersetCard u
  have hC_card : C.card = Nat.choose M u := by
    rw [Finset.card_powersetCard, Nat.card_Icc]; simp
  have hU_card : Fintype.card U = Nat.choose M u := by
    rw [Fintype.card_coe, hC_card]
  have hU_pos : 0 < Fintype.card U := by rw [hU_card]; exact Nat.choose_pos huM
  have hL_inv : ∀ B : Fin k → U, ∀ b' : U, ∀ n : ℕ,
      filL A (fun j ↦ ((Function.update B idx b') j).1) m hi n M =
        filL A (fun j ↦ (B j).1) m hi n M := by
    intro B b' n
    ext x
    simp only [filL, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    have hfun : (fun j : Fin k ↦ ((Function.update B idx b') j).1) =
        Function.update (fun j : Fin k ↦ (B j).1) idx b'.1 := by
      ext j
      by_cases hj : j = idx <;> simp [hj]
    rw [hfun]
    exact agreePrefix_update_ge A (fun j ↦ (B j).1) b'.1 (Function.update m idx x) le_rfl n
  have hagree_iff : ∀ B : Fin k → U, ∀ n : ℕ,
      agreePrefix A (fun j ↦ (B j).1) m (i + 1) n ↔
        (B idx).1 ⊆ filL A (fun j ↦ (B j).1) m hi n M := by
    intro B n
    rw [agreePrefix_succ (hi := hi)]
    have hBsub : (B idx).1 ⊆ Finset.Icc 1 M := (Finset.mem_powersetCard.mp (B idx).2).1
    exact ⟨fun h x hx ↦ Finset.mem_filter.mpr ⟨hBsub hx, h x hx⟩,
      fun h x hx ↦ (Finset.mem_filter.mp (h hx)).2⟩
  rw [Finset.sum_comm]
  have hinner_n : ∀ n ∈ Finset.Icc 1 N,
      ∑ B : Fin k → U, filInd A (fun j ↦ (B j).1) m (i + 1) n =
        (Fintype.card U : ℝ)⁻¹ * ∑ B : Fin k → U,
          (Nat.choose (filL A (fun j ↦ (B j).1) m hi n M).card u : ℝ) := by
    intro n _
    let Fn : (Fin k → U) → U → ℝ := fun B b ↦
      if b.1 ⊆ filL A (fun j ↦ (B j).1) m hi n M then 1 else 0
    have hFn_eq : ∀ B : Fin k → U,
        filInd A (fun j ↦ (B j).1) m (i + 1) n = Fn B (B idx) := by
      intro B
      simp only [filInd, Fn, hagree_iff]
    have hFn_inv : ∀ B : Fin k → U, ∀ b' b : U, Fn (Function.update B idx b') b = Fn B b := by
      intro B b' b; simp only [Fn, hL_inv]
    simp_rw [hFn_eq]
    have hinv_eq := sum_update_involution idx Fn hFn_inv
    have hU_ne0 : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU_pos.ne'
    rw [eq_inv_mul_iff_mul_eq₀ hU_ne0, hinv_eq]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.sum_coe_sort C
      (fun b ↦ if b ⊆ filL A (fun j ↦ (B j).1) m hi n M then (1 : ℝ) else 0)]
    exact sum_ite_subset_powersetCard (Finset.filter_subset _ _) u
  calc
    ∑ n ∈ Finset.Icc 1 N, ∑ B : Fin k → U, filInd A (fun j ↦ (B j).1) m (i + 1) n
        = ∑ n ∈ Finset.Icc 1 N, (Fintype.card U : ℝ)⁻¹ * ∑ B : Fin k → U,
            (Nat.choose (filL A (fun j ↦ (B j).1) m hi n M).card u : ℝ) :=
          Finset.sum_congr rfl hinner_n
    _ = (Fintype.card U : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ B : Fin k → U,
          (Nat.choose (filL A (fun j ↦ (B j).1) m hi n M).card u : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = (Fintype.card U : ℝ)⁻¹ * ∑ B : Fin k → U, ∑ n ∈ Finset.Icc 1 N,
          (Nat.choose (filL A (fun j ↦ (B j).1) m hi n M).card u : ℝ) := by rw [Finset.sum_comm]

private lemma filStep_ind {k N M u i : ℕ} {δ : ℝ} (hi : i < k)
    (hN : 1 ≤ N) (hu : 1 ≤ u) (huM : u ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep_i : 2 * (u : ℝ) ^ 2 ≤ (M : ℝ) * filDensityIter δ u i)
    (A : (Fin k → ℕ) → Finset ℕ) (m : Fin k → ℕ) (hm : ∀ j, m j ∈ Finset.Icc 1 M)
    (ih : ∀ m' : Fin k → ℕ, (∀ j, m' j ∈ Finset.Icc 1 M) →
      (Fintype.card (Fin k → ↥((Finset.Icc 1 M).powersetCard u)) : ℝ) *
          (N : ℝ) * filDensityIter δ u i ≤
        ∑ B : Fin k → ↥((Finset.Icc 1 M).powersetCard u),
          ∑ n ∈ Finset.Icc 1 N, filInd A (fun j ↦ (B j).1) m' i n) :
    (Fintype.card (Fin k → ↥((Finset.Icc 1 M).powersetCard u)) : ℝ) *
        (N : ℝ) * filDensityIter δ u (i + 1) ≤
      ∑ B : Fin k → ↥((Finset.Icc 1 M).powersetCard u),
        ∑ n ∈ Finset.Icc 1 N, filInd A (fun j ↦ (B j).1) m (i + 1) n := by
  classical
  let U := ↥((Finset.Icc 1 M).powersetCard u)
  let Ω := Fin k → U
  let idx : Fin k := ⟨i, hi⟩
  have hU_card : Fintype.card U = Nat.choose M u := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc]; simp
  have hU_pos : 0 < Fintype.card U := by rw [hU_card]; exact Nat.choose_pos huM
  have hU_ne : Nonempty U := Fintype.card_pos_iff.mp hU_pos
  have hΩ_ne : Nonempty Ω := Fintype.card_pos_iff.mp Fintype.card_pos
  have hIccN_card : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; simp
  have hIccM_card : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc]; simp
  let S : Finset (Ω × ℕ) := (Finset.univ : Finset Ω) ×ˢ Finset.Icc 1 N
  have hS_ne : S.Nonempty := Finset.Nonempty.product Finset.univ_nonempty
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hS_card : (S.card : ℝ) = (Fintype.card Ω : ℝ) * (N : ℝ) := by
    rw [Finset.card_product, Finset.card_univ, hIccN_card, Nat.cast_mul]
  rw [filStep_sum_eq hi huM A m, ← Finset.sum_product']
  have havg_L : (M : ℝ) * filDensityIter δ u i ≤
      (∑ p ∈ S, ((filL A (fun j ↦ (p.1 j).1) m hi p.2 M).card : ℝ)) / (S.card : ℝ) := by
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    rw [le_div_iff₀ hS_pos]
    have hsum_L_eq : ∑ p ∈ S, ((filL A (fun j ↦ (p.1 j).1) m hi p.2 M).card : ℝ) =
        ∑ x ∈ Finset.Icc 1 M, ∑ B : Ω, ∑ n ∈ Finset.Icc 1 N,
          filInd A (fun j ↦ (B j).1) (Function.update m idx x) i n := by
      rw [Finset.sum_product]
      have hcard_L : ∀ B : Ω, ∀ n : ℕ,
          ((filL A (fun j ↦ (B j).1) m hi n M).card : ℝ) =
            ∑ x ∈ Finset.Icc 1 M,
              filInd A (fun j ↦ (B j).1) (Function.update m idx x) i n := by
        intro B n
        simp only [filL, filInd, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hcard_L]
      simp_rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.Icc 1 M)]
      exact Finset.sum_comm
    rw [hsum_L_eq]
    have hx_bound : ∀ x ∈ Finset.Icc 1 M, (S.card : ℝ) * filDensityIter δ u i ≤
        ∑ B : Ω, ∑ n ∈ Finset.Icc 1 N,
          filInd A (fun j ↦ (B j).1) (Function.update m idx x) i n := by
      intro x hx
      rw [hS_card]
      refine ih (Function.update m idx x) fun j ↦ ?_
      rcases eq_or_ne j idx with rfl | hj
      · simpa only [Function.update_self] using hx
      · simpa only [Function.update_of_ne hj] using hm j
    calc
      (M : ℝ) * filDensityIter δ u i * (S.card : ℝ)
          = ∑ _x ∈ Finset.Icc 1 M, (S.card : ℝ) * filDensityIter δ u i := by
            rw [Finset.sum_const, hIccM_card, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ Finset.Icc 1 M, ∑ B : Ω, ∑ n ∈ Finset.Icc 1 N,
            filInd A (fun j ↦ (B j).1) (Function.update m idx x) i n :=
          Finset.sum_le_sum hx_bound
  have hjensen := fallingBinomPsi_avg_le_avg_choose S hS_ne
    (fun p ↦ (filL A (fun j ↦ (p.1 j).1) m hi p.2 M).card) u
  have hmono := monotone_fallingBinomPsi u havg_L
  have hux : (u : ℝ) ≤ (M : ℝ) * filDensityIter δ u i := by
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr hu
    have hu_sq : (u : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith
    linarith
  have hxM : (M : ℝ) * filDensityIter δ u i ≤ (M : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg M) (filDensityIter_le_one hδ0 hδ1 u i)
  have hx_pos : 0 < (M : ℝ) * filDensityIter δ u i := (Nat.cast_pos.mpr hu).trans_le hux
  have hbernoulli := div_choose_ge_pow_mul_one_sub hux hxM hx_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := hx_pos.trans_le hxM
  have hratio_eq : ((M : ℝ) * filDensityIter δ u i / (M : ℝ)) ^ u =
      (filDensityIter δ u i) ^ u := by rw [mul_div_cancel_left₀ _ hM_pos.ne']
  have hone_sub : (1 / 2 : ℝ) ≤ 1 - (u : ℝ) ^ 2 / ((M : ℝ) * filDensityIter δ u i) := by
    have hdiv_le : (u : ℝ) ^ 2 / ((M : ℝ) * filDensityIter δ u i) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hx_pos zero_lt_two]; linarith
    linarith
  have hd_succ : filDensityIter δ u (i + 1) ≤
      fallingBinomPsi u ((M : ℝ) * filDensityIter δ u i) / (Nat.choose M u : ℝ) := by
    rw [filDensityIter, mul_comm (1 / 2 : ℝ)]
    calc
      (filDensityIter δ u i) ^ u * (1 / 2 : ℝ)
          ≤ (filDensityIter δ u i) ^ u *
              (1 - (u : ℝ) ^ 2 / ((M : ℝ) * filDensityIter δ u i)) :=
            mul_le_mul_of_nonneg_left hone_sub (pow_nonneg (filDensityIter_pos hδ0 u i).le u)
      _ ≤ fallingBinomPsi u ((M : ℝ) * filDensityIter δ u i) / (Nat.choose M u : ℝ) := by
            simpa only [hratio_eq] using hbernoulli
  have hU_pos_r : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr hU_pos
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hchoose_eq : (Fintype.card U : ℝ) = (Nat.choose M u : ℝ) := by rw [hU_card]
  rw [← hS_card]
  calc
    (S.card : ℝ) * filDensityIter δ u (i + 1)
        ≤ (S.card : ℝ) *
            (fallingBinomPsi u ((M : ℝ) * filDensityIter δ u i) / (Fintype.card U : ℝ)) := by
          rw [hchoose_eq]; exact mul_le_mul_of_nonneg_left hd_succ hS_pos_r.le
    _ ≤ (S.card : ℝ) *
          (fallingBinomPsi u ((∑ p ∈ S,
              ((filL A (fun j ↦ (p.1 j).1) m hi p.2 M).card : ℝ)) / (S.card : ℝ)) /
            (Fintype.card U : ℝ)) := by gcongr
    _ ≤ (S.card : ℝ) *
          (((∑ p ∈ S, (Nat.choose (filL A (fun j ↦ (p.1 j).1) m hi p.2 M).card u : ℝ)) /
              (S.card : ℝ)) / (Fintype.card U : ℝ)) := by gcongr
    _ = (Fintype.card U : ℝ)⁻¹ * ∑ p ∈ S,
          (Nat.choose (filL A (fun j ↦ (p.1 j).1) m hi p.2 M).card u : ℝ) := by
          field_simp [hS_pos_r.ne', hU_pos_r.ne']

private lemma exists_subset_family_of_filDensityIter {k N M u : ℕ} {δ : ℝ}
    (hN : 1 ≤ N) (hu : 1 ≤ u) (huM : u ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ i < k, 2 * (u : ℝ) ^ 2 ≤ (M : ℝ) * filDensityIter δ u i)
    (A : (Fin k → ℕ) → Finset ℕ)
    (hA : ∀ m : Fin k → ℕ, (∀ j, m j ∈ Finset.Icc 1 M) →
      A m ⊆ Finset.Icc 1 N ∧ δ * (N : ℝ) ≤ ((A m).card : ℝ)) :
    ∃ B : Fin k → Finset ℕ,
      (∀ j, B j ⊆ Finset.Icc 1 M ∧ (B j).card = u) ∧
      (N : ℝ) * filDensityIter δ u k ≤
        ((@Finset.filter ℕ
          (fun n ↦ ∀ m : Fin k → ℕ, (∀ j, m j ∈ B j) → n ∈ A m)
          (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) := by
  classical
  let U := ↥((Finset.Icc 1 M).powersetCard u)
  let Ω := Fin k → U
  have hU_card : Fintype.card U = Nat.choose M u := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc]; simp
  have hU_ne : Nonempty U := Fintype.card_pos_iff.mp (by rw [hU_card]; exact Nat.choose_pos huM)
  have hΩ_ne : Nonempty Ω := Fintype.card_pos_iff.mp Fintype.card_pos
  have hind : ∀ i ≤ k, ∀ m : Fin k → ℕ, (∀ j, m j ∈ Finset.Icc 1 M) →
      (Fintype.card Ω : ℝ) * (N : ℝ) * filDensityIter δ u i ≤
        ∑ B : Ω, ∑ n ∈ Finset.Icc 1 N, filInd A (fun j ↦ (B j).1) m i n := by
    intro i hik
    induction i with
    | zero =>
      intro m hm
      rw [filDensityIter]
      have hAm := hA m hm
      have hinner : ∀ B : Ω, ∑ n ∈ Finset.Icc 1 N, filInd A (fun j ↦ (B j).1) m 0 n =
          ((A m).card : ℝ) := by
        intro B
        simp only [filInd, agreePrefix_zero]
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAm.1]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [hAm.2]) (Nat.cast_nonneg _)
    | succ i ih =>
      intro m hm
      exact filStep_ind hik hN hu huM hδ0 hδ1 (hstep i hik) A m hm (ih (by omega))
  have h1M : 1 ≤ M := hu.trans huM
  have hind_k := hind k le_rfl (fun _ ↦ 1) (fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, h1M⟩)
  have hsum_filter : ∑ B : Ω, ((@Finset.filter ℕ
        (fun n ↦ ∀ m : Fin k → ℕ, (∀ j, m j ∈ (B j).1) → n ∈ A m)
        (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) =
      ∑ B : Ω, ∑ n ∈ Finset.Icc 1 N, filInd A (fun j ↦ (B j).1) (fun _ ↦ 1) k n := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [filInd, agreePrefix_self]
    rw [Finset.sum_boole]
  have hsum_le : ∑ B : Ω, ((N : ℝ) * filDensityIter δ u k) ≤
      ∑ B : Ω, ((@Finset.filter ℕ
        (fun n ↦ ∀ m : Fin k → ℕ, (∀ j, m j ∈ (B j).1) → n ∈ A m)
        (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) := by
    rw [hsum_filter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact hind_k
  obtain ⟨B, -, hB⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_le
  exact ⟨fun j ↦ (B j).1, fun j ↦ Finset.mem_powersetCard.mp (B j).2, hB⟩

/-- **General finitistic intersectivity lemma (Theorem 4.2, `main.tex:599-602`)**: for
`0 < δ' < δ < 1`, `1 ≤ k`, `0 < σ`, `0 < α`, and `M = ω(N ^ α)`, for all sufficiently large `N` and
every family `A : (Fin k → ℕ) → Finset ℕ` of subsets of `Finset.Icc 1 N` of cardinality at least
`δ * N`, there exist `B : Fin k → Finset ℕ` with `B i ⊆ Finset.Icc 1 (M N)` and
`(σ * Real.log N) ^ (1 / k) ≤ (B i).card` for all `i` such that the intersection of `A m` over
all `m ∈ Fintype.piFinset B` has cardinality at least `N ^ (1 - σ * Real.log (δ'⁻¹))` (holding
for all `0 < σ`, including the positive-exponent regime `σ < 1 / Real.log (δ'⁻¹)`). -/
theorem finitisticIntersectivityLemma_gen
    {δ δ' σ α : ℝ} {k : ℕ} {M : ℕ → ℕ}
    (hδ'0 : 0 < δ') (hδ'δ : δ' < δ) (hδ1 : δ < 1) (hk : 1 ≤ k)
    (hσ0 : 0 < σ) (hα : 0 < α)
    (hM : IsLittleOmega (fun N : ℕ ↦ (M N : ℝ)) (fun N : ℕ ↦ (N : ℝ) ^ α)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : (Fin k → ℕ) → Finset ℕ,
      (∀ m : Fin k → ℕ, (∀ i, m i ∈ Finset.Icc 1 (M N)) →
        A m ⊆ Finset.Icc 1 N ∧ δ * (N : ℝ) ≤ ((A m).card : ℝ)) →
      ∃ B : Fin k → Finset ℕ,
        (∀ i, B i ⊆ Finset.Icc 1 (M N) ∧
          (σ * Real.log (N : ℝ)) ^ ((1 : ℝ) / k) ≤ ((B i).card : ℝ)) ∧
        (N : ℝ) ^ (1 - σ * Real.log (δ'⁻¹)) ≤
          (((Finset.Icc 1 N).filter (fun n ↦
            ∀ m ∈ Fintype.piFinset B, n ∈ A m)).card : ℝ) := by
  have hδ0 : 0 < δ := hδ'0.trans hδ'δ
  have hev_k := eventually_filDensityIter_k_ge (k := k) hδ'0 hδ'δ hk hσ0
  have hev_step := eventually_two_mul_sq_le_mul_filDensityIter hδ0 hδ1.le hk hσ0 hα hM
  have hev_u := (tendsto_filBlockSize_atTop hk hσ0).eventually_ge_atTop 1
  have hev_N : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  have hev_M : ∀ᶠ N : ℕ in Filter.atTop, 0 < (M N : ℝ) := hM.eventually_pos_left
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hev_k.and (hev_step.and (hev_u.and (hev_N.and hev_M))))
  refine ⟨N₀, fun N hN A hA ↦ ?_⟩
  rcases hN₀ N hN with ⟨hN_k, hN_step, hN_u, hN1, hN_M⟩
  have hu1 : 1 ≤ filBlockSize k σ N := by
    by_contra! hlt
    have h0 : filBlockSize k σ N = 0 := by omega
    rw [h0, Nat.cast_zero] at hN_u
    linarith
  have huM : filBlockSize k σ N ≤ M N := by
    have h0 := hN_step 0 hk
    have hu_sq : (filBlockSize k σ N : ℝ) ≤ (filBlockSize k σ N : ℝ) ^ 2 := by nlinarith
    have hle : (filBlockSize k σ N : ℝ) ≤ (M N : ℝ) := by
      have hd0 : filDensityIter δ (filBlockSize k σ N) 0 = δ := rfl
      rw [hd0] at h0
      have hMd : (M N : ℝ) * δ ≤ (M N : ℝ) := mul_le_of_le_one_right hN_M.le hδ1.le
      linarith
    exact Nat.cast_le.mp hle
  obtain ⟨B, hBcard, hBinter⟩ :=
    exists_subset_family_of_filDensityIter hN1 hu1 huM hδ0 hδ1.le hN_step A hA
  have hfilter_eq :
      (@Finset.filter ℕ (fun n ↦ ∀ m : Fin k → ℕ, (∀ i, m i ∈ B i) → n ∈ A m)
        (Classical.decPred _) (Finset.Icc 1 N)).card =
      ((Finset.Icc 1 N).filter (fun n ↦ ∀ m ∈ Fintype.piFinset B, n ∈ A m)).card := by
    congr 1
    ext n
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨B, fun i ↦ ⟨(hBcard i).1, ?_⟩, ?_⟩
  · rw [(hBcard i).2]
    exact Nat.le_ceil _
  · exact le_of_le_of_eq (hN_k.trans hBinter) (by exact_mod_cast hfilter_eq)

end GeneralFIL

/-! ### Part 2: Disproof and repair of Theorem B / Theorem 4.1 -/

section ErratumOne

private lemma descFactorial_two_mul_ge (M k : ℕ) (hk : k ≤ M) :
    2 ^ k * Nat.descFactorial M k ≤ Nat.descFactorial (2 * M) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have ih' := ih (Nat.le_of_succ_le hk)
    calc
      2 ^ k * 2 * ((M - k) * Nat.descFactorial M k)
          = (2 ^ k * Nat.descFactorial M k) * (2 * (M - k)) := by ring
      _ ≤ Nat.descFactorial (2 * M) k * (2 * M - k) := by
          refine Nat.mul_le_mul ih' ?_
          omega
      _ = (2 * M - k) * Nat.descFactorial (2 * M) k := mul_comm _ _

private lemma choose_two_mul_ge (M k : ℕ) (hk : k ≤ M) :
    2 ^ k * Nat.choose M k ≤ Nat.choose (2 * M) k := by
  have hfact := descFactorial_two_mul_ge M k hk
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hfact
  have hfact_pos : 0 < Nat.factorial k := Nat.factorial_pos k
  have hmul : Nat.factorial k * (2 ^ k * Nat.choose M k) ≤
      Nat.factorial k * Nat.choose (2 * M) k := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmul hfact_pos

private lemma half_subset_ratio_le (N : ℕ) (hNeven : 2 * (N / 2) = N)
    (S : Finset (Fin N)) :
    (((Finset.univ.filter (fun s : {t : Finset (Fin N) // t.card = N / 2} ↦ S ⊆ s.1)).card :
        ℝ) /
      ((Nat.choose N (N / 2) : ℝ))) ≤ (1 / 2 : ℝ) ^ S.card := by
  classical
  let H := {t : Finset (Fin N) // t.card = N / 2}
  rcases lt_or_ge (N / 2) S.card with hgt | hle
  · have hempty : Finset.univ.filter (fun s : H ↦ S ⊆ s.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s _ hSs
      have hcard := Finset.card_le_card hSs
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hbij :
        (Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card =
          ((Finset.univ \ S).powersetCard (N / 2 - S.card)).card := by
      refine Finset.card_bij (fun s _ ↦ s.1 \ S) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hs.2, s.2]
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [Finset.mem_filter] at hs₁ hs₂
        apply Subtype.ext
        rw [← Finset.union_sdiff_of_subset hs₁.2, ← Finset.union_sdiff_of_subset hs₂.2, heq]
      · intro t ht
        rw [Finset.mem_powersetCard] at ht
        have hdisj : Disjoint S t := Finset.disjoint_left.mpr fun x hxS hxt ↦
          (Finset.mem_sdiff.mp (ht.1 hxt)).2 hxS
        have hcard : (S ∪ t).card = N / 2 := by
          rw [Finset.card_union_of_disjoint hdisj, ht.2]
          omega
        refine ⟨⟨S ∪ t, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩,
          ?_⟩
        exact Finset.union_sdiff_cancel_left hdisj
    have hcard_eq :
        (Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card =
          Nat.choose (N - S.card) (N / 2 - S.card) := by
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
    have hchoose_mul : Nat.choose N (N / 2) * Nat.choose (N / 2) S.card =
        Nat.choose N S.card * Nat.choose (N - S.card) (N / 2 - S.card) :=
      Nat.choose_mul (n := N) (k := N / 2) (s := S.card) hle
    have htwo_le := choose_two_mul_ge (N / 2) S.card hle
    rw [hNeven] at htwo_le
    have hnat_ineq :
        Nat.choose N S.card * (2 ^ S.card * Nat.choose (N - S.card) (N / 2 - S.card)) ≤
          Nat.choose N S.card * Nat.choose N (N / 2) := by
      calc
        Nat.choose N S.card * (2 ^ S.card * Nat.choose (N - S.card) (N / 2 - S.card))
            = 2 ^ S.card * (Nat.choose N S.card * Nat.choose (N - S.card) (N / 2 - S.card)) := by
              ring
        _ = 2 ^ S.card * (Nat.choose N (N / 2) * Nat.choose (N / 2) S.card) := by
              rw [hchoose_mul]
        _ = Nat.choose N (N / 2) * (2 ^ S.card * Nat.choose (N / 2) S.card) := by ring
        _ ≤ Nat.choose N (N / 2) * Nat.choose N S.card := Nat.mul_le_mul_left _ htwo_le
        _ = Nat.choose N S.card * Nat.choose N (N / 2) := mul_comm _ _
    have hchoose_pos : 0 < Nat.choose N S.card := Nat.choose_pos (hle.trans (Nat.div_le_self _ _))
    have hnat_final : (Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card * 2 ^ S.card ≤
        Nat.choose N (N / 2) := by
      rw [hcard_eq, mul_comm]
      exact Nat.le_of_mul_le_mul_left hnat_ineq hchoose_pos
    have hN_pos : (0 : ℝ) < (Nat.choose N (N / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self N 2))
    rw [div_le_iff₀ hN_pos, one_div, inv_pow, mul_comm, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact_mod_cast hnat_final

private lemma expand_rpow_common (N : ℕ) (B₀ : Finset (Fin N))
    (f : Fin N → {t : Finset (Fin N) // t.card = N / 2}) :
    (7 / 5 : ℝ) ^ ((Finset.univ : Finset (Fin N)).filter (fun x ↦ ∀ j ∈ B₀, x ∈ (f j).1)).card =
      ∑ S : Finset (Fin N), (2 / 5 : ℝ) ^ S.card *
        (∏ j ∈ B₀, (if S ⊆ (f j).1 then (1 : ℝ) else 0)) := by
  classical
  let common := (Finset.univ : Finset (Fin N)).filter (fun x ↦ ∀ j ∈ B₀, x ∈ (f j).1)
  have h75 : (7 / 5 : ℝ) ^ common.card = ∑ S ∈ common.powerset, (2 / 5 : ℝ) ^ S.card := by
    have hprod := Finset.prod_one_add (f := fun _ : Fin N ↦ (2 / 5 : ℝ)) common
    have hlhs : ∏ _x ∈ common, (1 + (2 / 5 : ℝ)) = (7 / 5 : ℝ) ^ common.card := by
      rw [Finset.prod_const]; norm_num
    have hrhs : ∑ t ∈ common.powerset, ∏ _x ∈ t, (2 / 5 : ℝ) =
        ∑ S ∈ common.powerset, (2 / 5 : ℝ) ^ S.card :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.prod_const _
    rw [← hlhs, hprod, hrhs]
  rw [h75]
  have hfilt : (Finset.univ : Finset (Finset (Fin N))).filter (fun S ↦ S ∈ common.powerset) =
      common.powerset := by ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hiff : S ∈ common.powerset ↔ ∀ j ∈ B₀, S ⊆ (f j).1 := by
    rw [Finset.mem_powerset]
    exact ⟨fun h j hj x hx ↦ (Finset.mem_filter.mp (h hx)).2 j hj,
      fun h x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun j hj ↦ h j hj hx⟩⟩
  have hprod_ite : ∏ j ∈ B₀, (if S ⊆ (f j).1 then (1 : ℝ) else 0) =
      if ∀ j ∈ B₀, S ⊆ (f j).1 then (1 : ℝ) else 0 := by convert Finset.prod_boole
  rw [hprod_ite]
  by_cases hS : S ∈ common.powerset
  · simp only [hS, ↓reduceIte]
    split_ifs with hJ
    · rw [mul_one]
    · exact absurd (hiff.mp hS) hJ
  · simp only [hS, ↓reduceIte]
    split_ifs with hJ
    · exact absurd (hiff.mpr hJ) hS
    · rw [mul_zero]

private lemma sum_rpow_common_le (m : ℕ)
    (B₀ : Finset (Fin (2 ^ (2 * m + 1))))
    (hB₀ : B₀ ∈ (Finset.univ : Finset (Fin (2 ^ (2 * m + 1)))).powersetCard (m + 1)) :
    let N := 2 ^ (2 * m + 1)
    let H := {t : Finset (Fin N) // t.card = N / 2}
    ∑ f : Fin N → H,
        (7 / 5 : ℝ) ^ ((Finset.univ : Finset (Fin N)).filter
          (fun x ↦ ∀ j ∈ B₀, x ∈ (f j).1)).card ≤
      (Fintype.card (Fin N → H) : ℝ) * Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ m) := by
  classical
  intro N H
  let Ω := Fin N → H
  have hNeven : 2 * (N / 2) = N := by
    dsimp [N]; rw [pow_succ', Nat.mul_div_right _ zero_lt_two]
  have hH_card : Fintype.card H = Nat.choose N (N / 2) := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ : Finset (Finset (Fin N))).filter (fun t ↦ t.card = N / 2) =
        (Finset.univ : Finset (Fin N)).powersetCard (N / 2) := by ext t; simp
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hH_pos : 0 < Fintype.card H := by rw [hH_card]; exact Nat.choose_pos (Nat.div_le_self N 2)
  have hΩ_card : (Fintype.card Ω : ℝ) = (Nat.choose N (N / 2) : ℝ) ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin, hH_card, Nat.cast_pow]
  have hB₀_card : B₀.card = m + 1 := (Finset.mem_powersetCard.mp hB₀).2
  have hexp : ∀ f : Ω,
      (7 / 5 : ℝ) ^ ((Finset.univ : Finset (Fin N)).filter
          (fun x ↦ ∀ j ∈ B₀, x ∈ (f j).1)).card =
        ∑ S : Finset (Fin N), (2 / 5 : ℝ) ^ S.card *
          (∏ j ∈ B₀, (if S ⊆ (f j).1 then (1 : ℝ) else 0)) :=
    fun f ↦ expand_rpow_common N B₀ f
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hfactor : ∀ S : Finset (Fin N),
      ∑ f : Ω, (2 / 5 : ℝ) ^ S.card * (∏ j ∈ B₀, (if S ⊆ (f j).1 then (1 : ℝ) else 0)) =
        (2 / 5 : ℝ) ^ S.card * (Fintype.card Ω : ℝ) *
          (((Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card : ℝ) /
            (Nat.choose N (N / 2) : ℝ)) ^ (m + 1) := by
    intro S
    rw [← Finset.mul_sum]
    let g : Fin N → H → ℝ := fun j s ↦ if j ∈ B₀ then (if S ⊆ s.1 then (1 : ℝ) else 0) else 1
    have hprod_eq : ∀ f : Ω, (∏ j ∈ B₀, (if S ⊆ (f j).1 then (1 : ℝ) else 0)) =
        ∏ j : Fin N, g j (f j) := by
      intro f
      rw [← Finset.prod_filter_mul_prod_filter_not
        (Finset.univ : Finset (Fin N)) (fun j ↦ j ∈ B₀)]
      have hf1 : Finset.univ.filter (fun j : Fin N ↦ j ∈ B₀) = B₀ := by ext j; simp
      have hright : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j ∈ B₀), g j (f j) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hjnot := (Finset.mem_filter.mp hj).2
        simp [g, hjnot]
      rw [hright, mul_one, hf1]
      exact Finset.prod_congr rfl fun j hj ↦ by simp only [g, hj, ↓reduceIte]
    have hsum_prod : (∑ f : Ω, ∏ j ∈ B₀, (if S ⊆ (f j).1 then (1 : ℝ) else 0)) =
        ∏ j : Fin N, ∑ s : H, g j s := by
      simp_rw [hprod_eq]; exact (Fintype.prod_sum g).symm
    rw [hsum_prod]
    have hsplit : ∏ j : Fin N, ∑ s : H, g j s =
        (∏ _j ∈ B₀, ((Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card : ℝ)) *
          (∏ _j ∈ Finset.univ \ B₀, (Nat.choose N (N / 2) : ℝ)) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ B₀), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [g, hj, ↓reduceIte]; rw [Finset.sum_boole]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjnot := (Finset.mem_sdiff.mp hj).2
        simp only [g, hjnot, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, hH_card]
    rw [hsplit, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ B₀), Finset.card_univ, Fintype.card_fin,
      hΩ_card]
    simp_rw [hB₀_card]
    have hN_ne : (Nat.choose N (N / 2) : ℝ) ≠ 0 := by
      rw [← hH_card]; exact Nat.cast_ne_zero.mpr hH_pos.ne'
    have hpow_split : (Nat.choose N (N / 2) : ℝ) ^ N =
        (Nat.choose N (N / 2) : ℝ) ^ (m + 1) * (Nat.choose N (N / 2) : ℝ) ^ (N - (m + 1)) := by
      rw [← pow_add]
      congr 1
      have hmN : m + 1 ≤ N := by
        have hle := Finset.card_le_univ B₀
        rwa [hB₀_card, Fintype.card_fin] at hle
      omega
    rw [hpow_split]
    have hmul_div : (Nat.choose N (N / 2) : ℝ) ^ (m + 1) *
        (((Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card : ℝ) /
          (Nat.choose N (N / 2) : ℝ)) ^ (m + 1) =
        ((Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card : ℝ) ^ (m + 1) := by
      rw [← mul_pow, mul_div_cancel₀ _ hN_ne]
    rw [← hmul_div]; ring
  have hbound_S : ∀ S : Finset (Fin N),
      (2 / 5 : ℝ) ^ S.card * (Fintype.card Ω : ℝ) *
        (((Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card : ℝ) /
          (Nat.choose N (N / 2) : ℝ)) ^ (m + 1) ≤
        (Fintype.card Ω : ℝ) * ((2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ^ S.card := by
    intro S
    have hratio := half_subset_ratio_le N hNeven S
    have hratio_nn : 0 ≤ (((Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card : ℝ) /
        (Nat.choose N (N / 2) : ℝ)) := by positivity
    have hpow_le := pow_le_pow_left₀ hratio_nn hratio (m + 1)
    have hpow_comm : (((1 / 2 : ℝ) ^ S.card) ^ (m + 1)) = ((1 / 2 : ℝ) ^ (m + 1)) ^ S.card := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    calc
      (2 / 5 : ℝ) ^ S.card * (Fintype.card Ω : ℝ) *
          (((Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card : ℝ) /
            (Nat.choose N (N / 2) : ℝ)) ^ (m + 1)
          ≤ (2 / 5 : ℝ) ^ S.card * (Fintype.card Ω : ℝ) *
              ((1 / 2 : ℝ) ^ (m + 1)) ^ S.card := by rw [← hpow_comm]; gcongr
      _ = (Fintype.card Ω : ℝ) * ((2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ^ S.card := by
            rw [mul_pow]; ring
  calc
    ∑ S : Finset (Fin N), ∑ f : Ω,
        (2 / 5 : ℝ) ^ S.card * (∏ j ∈ B₀, (if S ⊆ (f j).1 then (1 : ℝ) else 0))
        = ∑ S : Finset (Fin N), (2 / 5 : ℝ) ^ S.card * (Fintype.card Ω : ℝ) *
            (((Finset.univ.filter (fun s : H ↦ S ⊆ s.1)).card : ℝ) /
              (Nat.choose N (N / 2) : ℝ)) ^ (m + 1) :=
          Finset.sum_congr rfl fun S _ ↦ hfactor S
    _ ≤ ∑ S : Finset (Fin N),
            (Fintype.card Ω : ℝ) * ((2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ^ S.card :=
          Finset.sum_le_sum fun S _ ↦ hbound_S S
    _ = (Fintype.card Ω : ℝ) *
          ∑ S : Finset (Fin N), ((2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ^ S.card :=
        (Finset.mul_sum _ _ _).symm
    _ = (Fintype.card Ω : ℝ) * (1 + (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ^ N := by
        congr 1
        have hprod := Finset.prod_one_add
          (f := fun _ : Fin N ↦ (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1))
          (Finset.univ : Finset (Fin N))
        have hlhs : ∏ _x : Fin N, (1 + (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) =
            (1 + (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ^ N := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hrhs : ∑ t ∈ (Finset.univ : Finset (Fin N)).powerset,
            ∏ _x ∈ t, ((2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) =
            ∑ S : Finset (Fin N), ((2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ^ S.card := by
          rw [Finset.powerset_univ]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_const _
        rw [← hlhs, hprod, hrhs]
    _ ≤ (Fintype.card Ω : ℝ) * (Real.exp ((2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1))) ^ N := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp ((2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (m + 1))]) N
    _ = (Fintype.card Ω : ℝ) * Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ m) := by
        rw [← Real.exp_nat_mul]
        congr 2
        have hN_pow : (N : ℝ) = (2 : ℝ) ^ (2 * m + 1) := by dsimp [N]; push_cast; rfl
        rw [hN_pow, one_div, inv_pow]
        have hpow_eq : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_eq]; field_simp

private lemma exists_good_half_family (m : ℕ)
    (hm : (Nat.choose (2 ^ (2 * m + 1)) (m + 1) : ℝ) * Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ m) <
      (7 / 5 : ℝ) ^ (Real.sqrt ((2 ^ (2 * m + 1) : ℕ) : ℝ))) :
    ∃ f : Fin (2 ^ (2 * m + 1)) →
        {t : Finset (Fin (2 ^ (2 * m + 1))) // t.card = (2 ^ (2 * m + 1)) / 2},
      ∀ B₀ ∈ (Finset.univ : Finset (Fin (2 ^ (2 * m + 1)))).powersetCard (m + 1),
        (((Finset.univ : Finset (Fin (2 ^ (2 * m + 1)))).filter
            (fun x ↦ ∀ j ∈ B₀, x ∈ (f j).1)).card : ℝ) <
          Real.sqrt ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
  classical
  let N := 2 ^ (2 * m + 1)
  let H := {t : Finset (Fin N) // t.card = N / 2}
  have hH_card : Fintype.card H = Nat.choose N (N / 2) := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ : Finset (Finset (Fin N))).filter (fun t ↦ t.card = N / 2) =
        (Finset.univ : Finset (Fin N)).powersetCard (N / 2) := by ext t; simp
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hH_ne : Nonempty H :=
    Fintype.card_pos_iff.mp (by rw [hH_card]; exact Nat.choose_pos (Nat.div_le_self N 2))
  let Ω := Fin N → H
  have hΩ_pos : 0 < Fintype.card Ω := Fintype.card_pos
  have hΩ_ne : Nonempty Ω := Fintype.card_pos_iff.mp hΩ_pos
  let U₀ : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard (m + 1)
  let common : Finset (Fin N) → Ω → Finset (Fin N) := fun B₀ f ↦
    (Finset.univ : Finset (Fin N)).filter (fun x ↦ ∀ j ∈ B₀, x ∈ (f j).1)
  have hsum_all :
      ∑ f : Ω, ∑ B₀ ∈ U₀, (7 / 5 : ℝ) ^ (common B₀ f).card <
        ∑ _f : Ω, (7 / 5 : ℝ) ^ (Real.sqrt (N : ℝ)) := by
    calc
      ∑ f : Ω, ∑ B₀ ∈ U₀, (7 / 5 : ℝ) ^ (common B₀ f).card
          = ∑ B₀ ∈ U₀, ∑ f : Ω, (7 / 5 : ℝ) ^ (common B₀ f).card := Finset.sum_comm
      _ ≤ ∑ _B₀ ∈ U₀, (Fintype.card Ω : ℝ) * Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ m) :=
          Finset.sum_le_sum fun B₀ hB₀ ↦ sum_rpow_common_le m B₀ hB₀
      _ = (Fintype.card Ω : ℝ) *
            ((Nat.choose N (m + 1) : ℝ) * Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ m)) := by
          have hU₀_card : U₀.card = Nat.choose N (m + 1) := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [Finset.sum_const, hU₀_card, nsmul_eq_mul]; ring
      _ < (Fintype.card Ω : ℝ) * (7 / 5 : ℝ) ^ (Real.sqrt (N : ℝ)) :=
          mul_lt_mul_of_pos_left hm (Nat.cast_pos.mpr hΩ_pos)
      _ = ∑ _f : Ω, (7 / 5 : ℝ) ^ (Real.sqrt (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨f, -, hf⟩ := Finset.exists_lt_of_sum_lt hsum_all
  refine ⟨f, fun B₀ hB₀ ↦ ?_⟩
  have hterm_le : (7 / 5 : ℝ) ^ (common B₀ f).card ≤
      ∑ B₀' ∈ U₀, (7 / 5 : ℝ) ^ (common B₀' f).card :=
    Finset.single_le_sum (f := fun B₀' ↦ (7 / 5 : ℝ) ^ (common B₀' f).card)
      (fun _ _ ↦ by positivity) hB₀
  have hrpow_lt : (7 / 5 : ℝ) ^ ((common B₀ f).card : ℝ) < (7 / 5 : ℝ) ^ (Real.sqrt (N : ℝ)) := by
    rw [Real.rpow_natCast]
    exact hterm_le.trans_lt hf
  exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 7 / 5)).mp hrpow_lt

private lemma eventually_choose_mul_exp_lt_rpow_sqrt :
    ∀ᶠ m : ℕ in Filter.atTop,
      (Nat.choose (2 ^ (2 * m + 1)) (m + 1) : ℝ) * Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ m) <
        (7 / 5 : ℝ) ^ (Real.sqrt ((2 ^ (2 * m + 1) : ℕ) : ℝ)) := by
  have hexp_lt : Real.exp 1 < (7 / 5 : ℝ) ^ 3 :=
    Real.exp_one_lt_d9.trans (by norm_num)
  have hlog75 : (1 / 3 : ℝ) < Real.log (7 / 5 : ℝ) := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rw [Real.log_exp, Real.log_pow] at h1
    linarith
  let c : ℝ := Real.log (7 / 5 : ℝ) * Real.sqrt 2 - 2 / 5
  have hsqrt2 : (6 / 5 : ℝ) < Real.sqrt 2 := by
    have hsq : (6 / 5 : ℝ) ^ 2 < 2 := by norm_num
    exact Real.lt_sqrt_of_sq_lt hsq
  have hmul : (2 / 5 : ℝ) < Real.log (7 / 5 : ℝ) * Real.sqrt 2 := by nlinarith
  have hc_pos : 0 < c := sub_pos.mpr hmul
  have hpoly_littleO :
      (fun m : ℕ ↦ ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) * Real.log 2) =o[Filter.atTop]
        fun m : ℕ ↦ c * (2 : ℝ) ^ m := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have ho : (fun m : ℕ ↦ (m : ℝ) ^ 2) =o[Filter.atTop] fun m : ℕ ↦ (2 : ℝ) ^ m :=
      ((isLittleO_pow_exp_pos_mul_atTop 2 hlog2).comp_tendsto tendsto_natCast_atTop_atTop).congr'
        (Filter.Eventually.of_forall fun _ ↦ rfl)
        (Filter.Eventually.of_forall fun m ↦ by
          dsimp; rw [mul_comm, Real.exp_nat_mul, Real.exp_log zero_lt_two])
    have hpoly_bigO :
        (fun m : ℕ ↦ ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) * Real.log 2) =O[Filter.atTop]
          fun m : ℕ ↦ (m : ℝ) ^ 2 := by
      refine Asymptotics.isBigO_iff.mpr ⟨6 * Real.log 2, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have hquad : (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) ≤ 6 * (m : ℝ) ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hquad hlog2.le).trans_eq (by ring)
    exact (hpoly_bigO.trans_isLittleO ho).const_mul_right hc_pos.ne'
  have hev_lt : ∀ᶠ m : ℕ in Filter.atTop,
      ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) * Real.log 2 < c * (2 : ℝ) ^ m := by
    have hdiv := hpoly_littleO.tendsto_div_nhds_zero.eventually (gt_mem_nhds one_pos)
    filter_upwards [hdiv] with m hm
    exact (div_lt_one (by positivity)).mp hm
  filter_upwards [hev_lt] with m hm
  have hchoose_le : (Nat.choose (2 ^ (2 * m + 1)) (m + 1) : ℝ) ≤
      ((2 : ℝ) ^ ((2 * m + 1) * (m + 1))) := by
    have hnat : Nat.choose (2 ^ (2 * m + 1)) (m + 1) ≤ (2 ^ (2 * m + 1)) ^ (m + 1) :=
      Nat.choose_le_pow (2 ^ (2 * m + 1)) (m + 1)
    rw [← pow_mul] at hnat
    exact_mod_cast hnat
  have hpow_exp : (2 : ℝ) ^ ((2 * m + 1) * (m + 1)) =
      Real.exp (((2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) * Real.log 2) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((2 * m + 1) * (m + 1))),
      Real.log_pow]
    push_cast
    ring_nf
  have hsqrt_eq : Real.sqrt ((2 ^ (2 * m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ m * Real.sqrt 2 := by
    have hsplit : ((2 ^ (2 * m + 1) : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 * 2 := by
      push_cast
      rw [← pow_mul, ← pow_succ]
      congr 1
      omega
    rw [hsplit, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hrhs_exp : (7 / 5 : ℝ) ^ (Real.sqrt ((2 ^ (2 * m + 1) : ℕ) : ℝ)) =
      Real.exp (Real.log (7 / 5 : ℝ) * Real.sqrt 2 * (2 : ℝ) ^ m) := by
    rw [Real.rpow_def_of_pos (by norm_num), hsqrt_eq]
    ring_nf
  rw [hrhs_exp]
  calc
    (Nat.choose (2 ^ (2 * m + 1)) (m + 1) : ℝ) * Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ m)
        ≤ Real.exp (((2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) * Real.log 2) *
            Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ m) := by
          rw [← hpow_exp]
          exact mul_le_mul_of_nonneg_right hchoose_le (Real.exp_pos _).le
    _ = Real.exp (((2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) * Real.log 2 + (2 / 5 : ℝ) * (2 : ℝ) ^ m) :=
          (Real.exp_add _ _).symm
    _ < Real.exp (Real.log (7 / 5 : ℝ) * Real.sqrt 2 * (2 : ℝ) ^ m) := by
          apply Real.exp_lt_exp.mpr
          dsimp [c] at hm
          linarith

/-- Explicit counterexample witnessing the failure of the unmodified 1-dimensional finitistic
intersectivity lemma at `δ = 1 / 2`, `σ = 1 / (2 * Real.log 2)`, `α = 1 / 2`, and `M N = N`. -/
theorem finitisticIntersectivity_unmodified_counterexample :
    let δ : ℝ := 1 / 2
    let σ : ℝ := 1 / (2 * Real.log 2)
    let α : ℝ := 1 / 2
    let M : ℕ → ℕ := fun N ↦ N
    0 < δ ∧ δ < 1 ∧ 0 < σ ∧ σ < 1 / Real.log (δ⁻¹) ∧ 0 < α ∧
      IsLittleOmega (fun N : ℕ ↦ (M N : ℝ)) (fun N : ℕ ↦ (N : ℝ) ^ α) ∧
      ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ A : ℕ → Finset ℕ,
        (∀ m ∈ Finset.Icc 1 (M N),
          A m ⊆ Finset.Icc 1 N ∧ δ * (N : ℝ) ≤ ((A m).card : ℝ)) ∧
        ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (M N) →
          σ * Real.log (N : ℝ) ≤ (B.card : ℝ) →
          (((Finset.Icc 1 N).filter (fun n ↦ ∀ m ∈ B, n ∈ A m)).card : ℝ) <
            (N : ℝ) ^ (1 - σ * Real.log (δ⁻¹)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨by norm_num, by norm_num, by positivity, ?_, by norm_num, ?_, ?_⟩
  · norm_num [inv_one]
    have hinv_pos : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
    linarith
  · have ho := isLittleOmega_rpow_of_lt (α := (1 / 2 : ℝ)) (β := (1 : ℝ)) (by norm_num)
    simpa only [Real.rpow_one] using ho
  · intro N₀
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp eventually_choose_mul_exp_lt_rpow_sqrt
    let m := max m₀ N₀
    let N : ℕ := 2 ^ (2 * m + 1)
    have hm_bound := hm₀ m (le_max_left _ _)
    obtain ⟨(f : Fin N → {t : Finset (Fin N) // t.card = N / 2}), hf⟩ :=
      exists_good_half_family m hm_bound
    have hN_ge : N ≥ N₀ := by
      have hm_le : m ≤ N := by
        calc
          m ≤ 2 ^ m := Nat.lt_two_pow_self.le
          _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
      exact (le_max_right m₀ N₀).trans hm_le
    have hNeven : 2 * (N / 2) = N := by
      dsimp [N]
      rw [pow_succ', Nat.mul_div_right _ zero_lt_two]
    have hinj : Function.Injective (fun x : Fin N ↦ x.1 + 1) := fun x y hxy ↦
      Fin.ext (Nat.succ.inj (by dsimp only at hxy; exact hxy))
    let A : ℕ → Finset ℕ := fun j ↦
      if hj : 1 ≤ j ∧ j ≤ N then
        ((f ⟨j - 1, by omega⟩).1).image (fun x : Fin N ↦ x.1 + 1)
      else ∅
    refine ⟨N, hN_ge, A, fun j hj ↦ ?_, fun B hBsub hBcard ↦ ?_⟩
    · dsimp only at hj
      rw [Finset.mem_Icc] at hj
      simp only [A, hj, and_self, ↓reduceDIte]
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        have hx_lt : x.1 < N := x.isLt
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Finset.card_image_of_injective _ hinj, (f ⟨j - 1, by omega⟩).2]
        have hN_cast : ((N / 2 : ℕ) : ℝ) = (1 / 2 : ℝ) * (N : ℝ) := by
          have h2 : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hNeven
          linarith
        linarith
    · dsimp only at hBsub
      have hB_ge : m + 1 ≤ B.card := by
        have hlogN : Real.log (N : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * Real.log 2 := by
          dsimp [N]; push_cast; rw [Real.log_pow]; norm_cast
        have hσlog : (1 / (2 * Real.log 2)) * Real.log (N : ℝ) = (m : ℝ) + 1 / 2 := by
          rw [hlogN]
          push_cast
          field_simp [hlog2.ne']
        rw [hσlog] at hBcard
        by_contra! hlt
        have hle : (B.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      obtain ⟨B₁, hB₁B, hB₁card⟩ := Finset.exists_subset_card_eq hB_ge
      have hB₁sub : B₁ ⊆ Finset.Icc 1 N := hB₁B.trans hBsub
      let B₀ : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (fun j ↦ j.1 + 1 ∈ B₁)
      have hB₀_img : B₀.image (fun j : Fin N ↦ j.1 + 1) = B₁ := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, B₀]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hy
          have hyIcc := Finset.mem_Icc.mp (hB₁sub hy)
          refine ⟨⟨y - 1, by omega⟩, ?_, ?_⟩
          · dsimp; rwa [Nat.sub_add_cancel hyIcc.1]
          · dsimp; exact Nat.sub_add_cancel hyIcc.1
      have hB₀_card : B₀.card = m + 1 := by
        rw [← Finset.card_image_of_injective B₀ hinj, hB₀_img, hB₁card]
      have hB₀_mem : B₀ ∈ (Finset.univ : Finset (Fin N)).powersetCard (m + 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₀_card⟩
      have hcommon_lt :
          (((Finset.univ : Finset (Fin N)).filter
              (fun x ↦ ∀ j ∈ B₀, x ∈ (f j).1)).card : ℝ) < Real.sqrt (N : ℝ) :=
        hf B₀ hB₀_mem
      have hinter_sub :
          (Finset.Icc 1 N).filter (fun n ↦ ∀ j ∈ B, n ∈ A j) ⊆
            ((Finset.univ : Finset (Fin N)).filter (fun x ↦ ∀ j ∈ B₀, x ∈ (f j).1)).image
              (fun x : Fin N ↦ x.1 + 1) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_image]
        refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩,
          by dsimp; omega⟩
        have hjB₁ : j.1 + 1 ∈ B₁ := (Finset.mem_filter.mp hj).2
        have hjB : j.1 + 1 ∈ B := hB₁B hjB₁
        have hnA := hn.2 (j.1 + 1) hjB
        have hj_lt : j.1 < N := j.isLt
        have hjIcc : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ N := ⟨by omega, by omega⟩
        simp only [A, hjIcc, and_self, ↓reduceDIte, Finset.mem_image] at hnA
        obtain ⟨x, hx, hxn⟩ := hnA
        have hx_eq : x = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [← hx_eq]
      have hcard_le :
          ((Finset.Icc 1 N).filter (fun n ↦ ∀ j ∈ B, n ∈ A j)).card ≤
            ((Finset.univ : Finset (Fin N)).filter (fun x ↦ ∀ j ∈ B₀, x ∈ (f j).1)).card :=
        (Finset.card_le_card hinter_sub).trans_eq (Finset.card_image_of_injective _ hinj)
      have hrhs_eq : (N : ℝ) ^ (1 - 1 / (2 * Real.log 2) * Real.log ((1 / 2 : ℝ)⁻¹)) =
          Real.sqrt (N : ℝ) := by
        have hexp : 1 - 1 / (2 * Real.log 2) * Real.log ((1 / 2 : ℝ)⁻¹) = 1 / 2 := by
          norm_num [inv_one]
          field_simp [hlog2.ne']
          ring
        rw [hexp, Real.sqrt_eq_rpow]
      rw [hrhs_eq]
      exact (Nat.cast_le.mpr hcard_le).trans_lt hcommon_lt

/-- **Disproof of the unmodified 1-dimensional finitistic intersectivity lemma
(Theorem B / Theorem 4.1, `main.tex:300-303, 552-555`)**: without relaxing `δ` to some `δ' < δ`,
the statement fails (`δ = 1 / 2`, `σ = 1 / (2 * Real.log 2)`, `α = 1 / 2`, `M N = N`). -/
theorem not_finitisticIntersectivityLemma_unmodified :
    ¬ ∀ (δ σ α : ℝ) (M : ℕ → ℕ),
      0 < δ → δ < 1 → 0 < σ → σ < 1 / Real.log (δ⁻¹) → 0 < α →
      IsLittleOmega (fun N : ℕ ↦ (M N : ℝ)) (fun N : ℕ ↦ (N : ℝ) ^ α) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : ℕ → Finset ℕ,
        (∀ m ∈ Finset.Icc 1 (M N),
          A m ⊆ Finset.Icc 1 N ∧ δ * (N : ℝ) ≤ ((A m).card : ℝ)) →
        ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (M N) ∧
          σ * Real.log (N : ℝ) ≤ (B.card : ℝ) ∧
          (N : ℝ) ^ (1 - σ * Real.log (δ⁻¹)) ≤
            (((Finset.Icc 1 N).filter (fun n ↦ ∀ m ∈ B, n ∈ A m)).card : ℝ) := by
  intro hall
  rcases finitisticIntersectivity_unmodified_counterexample with
    ⟨hδ0, hδ1, hσ0, hσ1, hα0, hM, hcex⟩
  obtain ⟨N₀, hN₀⟩ := hall (1 / 2) (1 / (2 * Real.log 2)) (1 / 2) (fun N ↦ N)
    hδ0 hδ1 hσ0 hσ1 hα0 hM
  obtain ⟨N, hN, A, hA, hB_lt⟩ := hcex N₀
  obtain ⟨B, hBsub, hBcard, hBge⟩ := hN₀ N hN A hA
  exact absurd hBge (not_le.mpr (hB_lt B hBsub hBcard))

/-- **Repaired 1-dimensional finitistic intersectivity lemma
(Theorem B / Theorem 4.1, `main.tex:300-303, 552-555`)**: for `0 < δ' < δ < 1`, `0 < σ`,
`0 < α`, and `M = ω(N ^ α)`, every sufficiently large `N` and every family `A : ℕ → Finset ℕ` of
subsets of `Finset.Icc 1 N` of size at least `δ * N` admits `B ⊆ Finset.Icc 1 (M N)` with
`σ * Real.log N ≤ B.card` such that `N ^ (1 - σ * Real.log (δ'⁻¹)) ≤ |⋂ m ∈ B, A m|`. -/
theorem finitisticIntersectivityLemma_repaired
    {δ δ' σ α : ℝ} {M : ℕ → ℕ}
    (hδ'0 : 0 < δ') (hδ'δ : δ' < δ) (hδ1 : δ < 1)
    (hσ0 : 0 < σ) (hα : 0 < α)
    (hM : IsLittleOmega (fun N : ℕ ↦ (M N : ℝ)) (fun N : ℕ ↦ (N : ℝ) ^ α)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : ℕ → Finset ℕ,
      (∀ m ∈ Finset.Icc 1 (M N),
        A m ⊆ Finset.Icc 1 N ∧ δ * (N : ℝ) ≤ ((A m).card : ℝ)) →
      ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (M N) ∧
        σ * Real.log (N : ℝ) ≤ (B.card : ℝ) ∧
        (N : ℝ) ^ (1 - σ * Real.log (δ'⁻¹)) ≤
          (((Finset.Icc 1 N).filter (fun n ↦ ∀ m ∈ B, n ∈ A m)).card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := finitisticIntersectivityLemma_gen (k := 1) hδ'0 hδ'δ hδ1 le_rfl hσ0 hα hM
  refine ⟨N₀, fun N hN A hA ↦ ?_⟩
  obtain ⟨B', hB', hBinter⟩ :=
    hN₀ N hN (fun m ↦ A (m 0)) fun m hm ↦ hA (m 0) (hm 0)
  refine ⟨B' 0, (hB' 0).1, ?_, ?_⟩
  · have hcard := (hB' 0).2
    simpa only [Nat.cast_one, div_one, Real.rpow_one] using hcard
  · refine hBinter.trans_eq ?_
    congr 2
    ext n
    simp only [Finset.mem_filter, Fintype.mem_piFinset, and_congr_right_iff]
    intro _
    exact ⟨fun h m hm ↦ h (fun _ ↦ m) fun i ↦ by rw [Fin.eq_zero i]; exact hm,
      fun h m' hm' ↦ h (m' 0) (hm' 0)⟩

end ErratumOne

end Papers.arxiv_2606_07310
