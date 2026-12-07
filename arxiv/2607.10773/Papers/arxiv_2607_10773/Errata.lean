module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Defs
public import Papers.arxiv_2607_10773.Autocorrelation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

import Papers.arxiv_2607_10773.IntegralCriterion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Source Discrepancy Counterexamples for `arXiv:2607.10773v2`

This module provides compiling counterexamples on the canonical carriers of `Defs` and
`Autocorrelation` for three mathematical discrepancies in Tang and Zhou (`arXiv:2607.10773v2`):

1. **Erratum 1 (Lemma 2.1, `\label{integral}`)**: for fixed $s = 1/2$, $\delta = 1/2$, and
   $\gamma = 1/4 \in \mathbb{T}$, `erratum1Seq` ($1/4$ at squares and $0$ elsewhere) satisfies
   $R_N(1/4, 1/2, 1/2) \to 2 \cdot (1/2)$ while $I_N(1/4, 1/2, 1/2) \to 1/2 \neq (1/2)^2$.
2. **Erratum 2 (Lemma 3.1 proof variance exponent)**: for $\gamma = 1/8$, $\delta = 1/2$,
   $s = 1/32$, and i.i.d. random variables with density $g = 2 \cdot \mathbf{1}_{[0, 1/2)}$, all
   standing hypotheses of Lemma 3.1 hold, yet $\mathrm{Var}[R_N; P] \ge (1/8192)/N$ for all
   $N \ge 2$ via the Hájek projection, disproving $\mathrm{Var}[R_N; P] \ll N^{-(2 - \delta)}$.
3. **Erratum 3 (Section 4, `\eqref{block}`)**: the paper's level-$N$ blocks `paperLevelBlock` of
   length $M_N = 2 N \lfloor N^{\delta/(1-\delta)} \rfloor$ fail prefix compatibility at index
   $1$ between $N = 1$ and $N = 2$ for every $\delta \in (0, 1)$ and $\gamma_2 \in (0, 1/2]$.

## Main declarations

- `Papers.«arxiv-2607.10773».erratum1Seq`, `Papers.«arxiv-2607.10773».erratum1_counterexample`
- `Papers.«arxiv-2607.10773».erratum2Density`, `Papers.«arxiv-2607.10773».erratum2DistFun`,
  `Papers.«arxiv-2607.10773».erratum2Prob`, `Papers.«arxiv-2607.10773».erratum2RV`,
  `Papers.«arxiv-2607.10773».erratum2_standing_hypotheses`,
  `Papers.«arxiv-2607.10773».erratum2_variance_ge`,
  `Papers.«arxiv-2607.10773».erratum2_variance_lower_bound`
- `Papers.«arxiv-2607.10773».paperBlockCount`, `Papers.«arxiv-2607.10773».paperLevelLen`,
  `Papers.«arxiv-2607.10773».paperSubBlock`, `Papers.«arxiv-2607.10773».paperLevelBlock`,
  `Papers.«arxiv-2607.10773».erratum3_block_prefix_incompatible`
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2607_10773

private lemma coe_unitAddCircle_norm_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ‖(x : UnitAddCircle)‖ = |x| := by
  rw [AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero, abs_of_pos zero_lt_one]
  exact hx

private lemma coe_unitAddCircle_ne_zero_of_pos_of_le_half {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    ((γ : ℝ) : UnitAddCircle) ≠ 0 := by
  have hnorm : ‖((γ : ℝ) : UnitAddCircle)‖ = |γ| :=
    coe_unitAddCircle_norm_of_abs_le_half (by rw [abs_of_pos hγ0]; exact hγ1)
  intro heq
  rw [heq, norm_zero, abs_of_pos hγ0] at hnorm
  linarith

/-! ### Erratum 1: Fixed-`s` Counterexample to Lemma 2.1 -/

/-- Counterexample sequence in `UnitAddCircle`: `1 / 4` at perfect squares and `0` elsewhere. -/
noncomputable def erratum1Seq (n : ℕ) : UnitAddCircle :=
  if Nat.sqrt n ^ 2 = n then ((1 / 4 : ℝ) : UnitAddCircle) else 0

/-- Definitional unfolding of `erratum1Seq`. -/
theorem erratum1Seq_def (n : ℕ) :
    erratum1Seq n = if Nat.sqrt n ^ 2 = n then ((1 / 4 : ℝ) : UnitAddCircle) else 0 := by
  rfl

/-- Characterization of `erratum1Seq` in terms of `∃ k : ℕ, k ^ 2 = n`. -/
theorem erratum1Seq_eq_ite_exists (n : ℕ) [Decidable (∃ k : ℕ, k ^ 2 = n)] :
    erratum1Seq n = if ∃ k : ℕ, k ^ 2 = n then ((1 / 4 : ℝ) : UnitAddCircle) else 0 := by
  have hiff : Nat.sqrt n ^ 2 = n ↔ ∃ k : ℕ, k ^ 2 = n :=
    ⟨fun h ↦ ⟨Nat.sqrt n, h⟩, fun ⟨k, hk⟩ ↦ by subst hk; simp only [sq, Nat.sqrt_eq]⟩
  rw [erratum1Seq_def]
  by_cases h1 : Nat.sqrt n ^ 2 = n
  · have h2 : ∃ k : ℕ, k ^ 2 = n := hiff.mp h1
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ ∃ k : ℕ, k ^ 2 = n := mt hiff.mpr h1
    simp only [h1, h2, ↓reduceIte]

private lemma norm_quarter_unitAddCircle :
    ‖((1 / 4 : ℝ) : UnitAddCircle)‖ = 1 / 4 := by
  rw [coe_unitAddCircle_norm_of_abs_le_half (by norm_num),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

private lemma norm_neg_half_unitAddCircle :
    ‖((-1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
  rw [coe_unitAddCircle_norm_of_abs_le_half (by norm_num),
    abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
  norm_num

private lemma erratum1Seq_norm_iff {N : ℕ} (hN : 5 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (m n : ℕ) :
    ‖erratum1Seq m - erratum1Seq n - ((1 / 4 : ℝ) : UnitAddCircle)‖ ≤ u / (N : ℝ) ^ (1 / 2 : ℝ) ↔
      Nat.sqrt m ^ 2 = m ∧ Nat.sqrt n ^ 2 ≠ n := by
  have hsqrt_gt : (2 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h4N : (4 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 4 < N)
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 4 := by norm_num
      _ < Real.sqrt N := Real.sqrt_lt_sqrt (by norm_num) h4N
  have hrad_lt : u / (N : ℝ) ^ (1 / 2 : ℝ) < 1 / 4 := by
    have hdiv : u / (N : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2) / (N : ℝ) ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_right hu1 (by positivity)
    have hdiv2 : (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) < (1 / 2 : ℝ) / 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt_gt
    linarith
  have hrad_nonneg : 0 ≤ u / (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hneg2 : (0 : UnitAddCircle) - ((1 / 4 : ℝ) : UnitAddCircle) -
      ((1 / 4 : ℝ) : UnitAddCircle) = ((-1 / 2 : ℝ) : UnitAddCircle) := by
    rw [zero_sub, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_sub]
    congr 1
    norm_num
  by_cases hm : Nat.sqrt m ^ 2 = m <;> by_cases hn : Nat.sqrt n ^ 2 = n
  · simp only [erratum1Seq_def, hm, hn, ↓reduceIte, sub_self, zero_sub, norm_neg,
      norm_quarter_unitAddCircle, ne_self_iff_false, and_false, iff_false, not_le]
    exact hrad_lt
  · simp only [erratum1Seq_def, hm, hn, ↓reduceIte, sub_zero, sub_self, norm_zero,
      ne_eq, not_false_eq_true, and_self, iff_true]
    exact hrad_nonneg
  · simp only [erratum1Seq_def, hm, hn, ↓reduceIte, hneg2, norm_neg_half_unitAddCircle,
      false_and, iff_false, not_le]
    linarith
  · simp only [erratum1Seq_def, hm, hn, ↓reduceIte, sub_zero, zero_sub, norm_neg,
      norm_quarter_unitAddCircle, false_and, iff_false, not_le]
    exact hrad_lt

private lemma card_filter_sq_Icc (N : ℕ) :
    ((Finset.Icc 1 N).filter fun m ↦ Nat.sqrt m ^ 2 = m).card = Nat.sqrt N := by
  have heq : (Finset.Icc 1 (Nat.sqrt N)).card =
      ((Finset.Icc 1 N).filter fun m ↦ Nat.sqrt m ^ 2 = m).card := by
    refine Finset.card_bij (fun k _ ↦ k ^ 2) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      have hk_sq : k ^ 2 ≤ N := by
        rw [sq]
        exact (Nat.mul_le_mul hk.2 hk.2).trans (Nat.sqrt_le N)
      refine ⟨⟨by nlinarith [hk.1], hk_sq⟩, by simp only [sq, Nat.sqrt_eq]⟩
    · intro k₁ _ k₂ _ h; nlinarith
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨Nat.sqrt m, Finset.mem_Icc.mpr ⟨?_, Nat.sqrt_le_sqrt hm.1.2⟩, hm.2⟩
      by_contra h0
      have hsq : Nat.sqrt m = 0 := by omega
      rw [hsq] at hm; omega
  simpa using heq.symm

private lemma circleWeakPairCorrFn_erratum1Seq {N : ℕ} (hN : 5 ≤ N) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    circleWeakPairCorrFn erratum1Seq ((1 / 4 : ℝ) : UnitAddCircle) u (1 / 2) N =
      (Nat.sqrt N : ℝ) * ((N : ℝ) - Nat.sqrt N) / (N : ℝ) ^ ((2 : ℝ) - 1 / 2) := by
  rw [circleWeakPairCorrFn_def]
  congr 1
  have hset : ((Finset.Icc 1 N).offDiag.filter fun p ↦
      ‖erratum1Seq p.1 - erratum1Seq p.2 - ((1 / 4 : ℝ) : UnitAddCircle)‖ ≤
        u / (N : ℝ) ^ (1 / 2 : ℝ)) =
      ((Finset.Icc 1 N).filter fun m ↦ Nat.sqrt m ^ 2 = m) ×ˢ
        ((Finset.Icc 1 N).filter fun n ↦ Nat.sqrt n ^ 2 ≠ n) := by
    ext ⟨m, n⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    constructor
    · rintro ⟨⟨hm, hn, _⟩, hle⟩
      have h := (erratum1Seq_norm_iff hN hu0 hu1 m n).mp hle
      exact ⟨⟨hm, h.1⟩, ⟨hn, h.2⟩⟩
    · rintro ⟨⟨hm, h1⟩, ⟨hn, h2⟩⟩
      exact ⟨⟨hm, hn, fun h ↦ h2 (h ▸ h1)⟩,
        (erratum1Seq_norm_iff hN hu0 hu1 m n).mpr ⟨h1, h2⟩⟩
  rw [hset, Finset.card_product, card_filter_sq_Icc N]
  have hnot : ((Finset.Icc 1 N).filter fun n ↦ Nat.sqrt n ^ 2 ≠ n).card = N - Nat.sqrt N := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
      (fun n ↦ Nat.sqrt n ^ 2 = n)
    have hIcc : (Finset.Icc 1 N).card = N := by simp
    rw [card_filter_sq_Icc N, hIcc] at hsum
    simp only [ne_eq]
    omega
  rw [hnot, Nat.cast_mul, Nat.cast_sub (Nat.sqrt_le_self N)]

private lemma tendsto_erratum1_ratio :
    Tendsto
      (fun N : ℕ ↦ (Nat.sqrt N : ℝ) * ((N : ℝ) - Nat.sqrt N) / (N : ℝ) ^ ((2 : ℝ) - 1 / 2))
      atTop (nhds 1) := by
  have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_sqrt : Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have h1 : Tendsto (fun N : ℕ ↦ (Nat.sqrt N : ℝ) / Real.sqrt N) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_sqrt)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
      have hlt : Real.sqrt N - 1 < (Nat.sqrt N : ℝ) := by
        have hreal : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
          rw [sq]
          exact_mod_cast Nat.lt_succ_sqrt N
        linarith [(Real.sqrt_lt' (by positivity)).mpr hreal]
      calc 1 - (Real.sqrt N)⁻¹ = (Real.sqrt N - 1) / Real.sqrt N := by field_simp [hNpos.ne']
        _ ≤ (Nat.sqrt N : ℝ) / Real.sqrt N := div_le_div_of_nonneg_right hlt.le hNpos.le
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
      have hle : (Nat.sqrt N : ℝ) ≤ Real.sqrt N :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
      exact (div_le_one hNpos).mpr hle
  have h2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) - Nat.sqrt N) / (N : ℝ)) atTop (nhds 1) := by
    have hsub : Tendsto (fun N : ℕ ↦ (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_sqrt
        (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hle : (Nat.sqrt N : ℝ) ≤ Real.sqrt N :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
      calc (Nat.sqrt N : ℝ) / (N : ℝ) ≤ Real.sqrt N / (N : ℝ) :=
            div_le_div_of_nonneg_right hle hNpos.le
        _ = Real.sqrt N / (Real.sqrt N * Real.sqrt N) := by
            rw [Real.mul_self_sqrt hNpos.le]
        _ = (Real.sqrt N)⁻¹ := by
            rw [div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr hNpos).ne', one_div]
    have hlim : Tendsto (fun N : ℕ ↦ 1 - (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (nhds 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    field_simp [hNpos]
  have h12 : Tendsto
      (fun N : ℕ ↦ ((Nat.sqrt N : ℝ) / Real.sqrt N) * (((N : ℝ) - Nat.sqrt N) / (N : ℝ)))
      atTop (nhds 1) := by
    simpa only [mul_one] using h1.mul h2
  refine h12.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrpow : (N : ℝ) ^ ((2 : ℝ) - 1 / 2) = Real.sqrt N * (N : ℝ) := by
    rw [show (2 : ℝ) - 1 / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hNpos,
      ← Real.sqrt_eq_rpow, Real.rpow_one]
  rw [hrpow, div_mul_div_comm]

/-- Counterexample to the fixed-`s` equivalence claimed in Lemma 2.1 (`\label{integral}`):
at `γ = 1/4`, `δ = 1/2`, and `s = 1/2`, `erratum1Seq` satisfies `R_N → 2 * (1/2)` while
`I_N → 1/2 ≠ (1/2)^2`. -/
theorem erratum1_counterexample :
    Tendsto
        (circleWeakPairCorrFn erratum1Seq ((1 / 4 : ℝ) : UnitAddCircle) (1 / 2) (1 / 2))
        atTop (nhds (2 * (1 / 2))) ∧
      ¬ Tendsto
        (localCountIntegral erratum1Seq ((1 / 4 : ℝ) : UnitAddCircle) (1 / 2) (1 / 2))
        atTop (nhds ((1 / 2) ^ 2)) := by
  have hR : Tendsto
      (circleWeakPairCorrFn erratum1Seq ((1 / 4 : ℝ) : UnitAddCircle) (1 / 2) (1 / 2))
      atTop (nhds (2 * (1 / 2))) := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    refine tendsto_erratum1_ratio.congr' ?_
    filter_upwards [eventually_ge_atTop 5] with N hN
    exact (circleWeakPairCorrFn_erratum1Seq hN (by norm_num) le_rfl).symm
  refine ⟨hR, ?_⟩
  have hγ : ((1 / 4 : ℝ) : UnitAddCircle) ≠ 0 :=
    coe_unitAddCircle_ne_zero_of_pos_of_le_half (by norm_num) (by norm_num)
  have hev := localCountIntegral_eq_integral_circleWeakPairCorrFn erratum1Seq hγ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hI_lim : Tendsto
      (localCountIntegral erratum1Seq ((1 / 4 : ℝ) : UnitAddCircle) (1 / 2) (1 / 2))
      atTop (nhds (1 / 2)) := by
    have hhalf : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) *
        ((Nat.sqrt N : ℝ) * ((N : ℝ) - Nat.sqrt N) / (N : ℝ) ^ ((2 : ℝ) - 1 / 2)))
        atTop (nhds (1 / 2)) := by
      simpa only [mul_one] using tendsto_erratum1_ratio.const_mul (1 / 2 : ℝ)
    refine hhalf.congr' ?_
    filter_upwards [hev, eventually_ge_atTop 5] with N hN hN5
    rw [hN]
    have hconst : (∫ u in (0 : ℝ)..(1 / 2),
        circleWeakPairCorrFn erratum1Seq ((1 / 4 : ℝ) : UnitAddCircle) u (1 / 2) N) =
        ∫ _ in (0 : ℝ)..(1 / 2),
          (Nat.sqrt N : ℝ) * ((N : ℝ) - Nat.sqrt N) / (N : ℝ) ^ ((2 : ℝ) - 1 / 2) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
      exact circleWeakPairCorrFn_erratum1Seq hN5 hu.1 hu.2
    rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  intro hbad
  have heq : (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 2 := tendsto_nhds_unique hI_lim hbad
  norm_num at heq

/-! ### Erratum 2: Variance Lower Bound `Var[R_N; P] ≥ c / N` for Lemma 3.1 -/

/-- Piecewise-constant density $g = 2 \cdot \mathbf{1}_{[0, 1/2)}$ on $[0, 1]$. -/
noncomputable def erratum2Density (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) (1 / 2) then 2 else 0

/-- Definitional unfolding of `erratum2Density`. -/
theorem erratum2Density_def (x : ℝ) :
    erratum2Density x = if x ∈ Set.Ico (0 : ℝ) (1 / 2) then 2 else 0 := by
  rfl

/-- Distribution function $G(u) = \int_0^u g(t)\,dt$ associated to `erratum2Density`. -/
noncomputable def erratum2DistFun (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, erratum2Density t

/-- Definitional unfolding of `erratum2DistFun`. -/
theorem erratum2DistFun_def (u : ℝ) :
    erratum2DistFun u = ∫ t in (0 : ℝ)..u, erratum2Density t := by
  rfl

/-- Product probability space `P = (unitDensityMeasure erratum2Density)^ℕ` on `ℕ → ℝ`. -/
noncomputable def erratum2Prob : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ unitDensityMeasure erratum2Density

/-- Definitional unfolding of `erratum2Prob`. -/
theorem erratum2Prob_def :
    erratum2Prob = Measure.infinitePi fun _ : ℕ ↦ unitDensityMeasure erratum2Density := by
  rfl

/-- Coordinate random variables `X_n(ω) = ω(n)` on `ℕ → ℝ`. -/
def erratum2RV (n : ℕ) (ω : ℕ → ℝ) : ℝ := ω n

/-- Definitional unfolding of `erratum2RV`. -/
theorem erratum2RV_def (n : ℕ) (ω : ℕ → ℝ) : erratum2RV n ω = ω n := by
  rfl

private lemma measurable_erratum2Density : Measurable erratum2Density := by
  have hind : erratum2Density = (Set.Ico (0 : ℝ) (1 / 2)).indicator fun _ ↦ (2 : ℝ) := by
    ext x; simp [erratum2Density_def, Set.indicator_apply]
  rw [hind]
  exact measurable_const.indicator measurableSet_Ico

/-- The density `erratum2Density` belongs to $L^2([0, 1])$. -/
theorem erratum2_memLp_density :
    MemLp erratum2Density 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine MemLp.of_bound measurable_erratum2Density.aestronglyMeasurable 2
    (ae_of_all _ fun x ↦ ?_)
  rw [erratum2Density_def]; split_ifs <;> norm_num

private lemma integral_erratum2Density_Ioc_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (∫ t in (0 : ℝ)..u, erratum2Density t) = 2 * u := by
  have hae : ∀ᵐ t : ℝ, t ∈ Set.uIoc 0 u → erratum2Density t = 2 := by
    have hne : ∀ᵐ t : ℝ, t ≠ 1 / 2 := ae_iff.mpr (by simp)
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hu0] at ht
    have hmem : t ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨ht.1.le, lt_of_le_of_ne (ht.2.trans hu1) hne⟩
    simp only [erratum2Density_def, hmem, ↓reduceIte]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm]

private lemma integral_erratum2Density_ge_half {u : ℝ} (hu : 1 / 2 ≤ u) :
    (∫ t in (1 / 2 : ℝ)..u, erratum2Density t) = 0 := by
  have hae : ∀ᵐ t : ℝ, t ∈ Set.uIoc (1 / 2) u → erratum2Density t = 0 := by
    refine ae_of_all _ fun t ht ↦ ?_
    rw [Set.uIoc_of_le hu] at ht
    have hnot : t ∉ Set.Ico (0 : ℝ) (1 / 2) := fun h ↦ by linarith [ht.1, h.2]
    simp only [erratum2Density_def, hnot, ↓reduceIte]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

private lemma intervalIntegrable_erratum2Density (a b : ℝ) :
    IntervalIntegrable erratum2Density volume a b :=
  (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
    measurable_erratum2Density.aestronglyMeasurable
    (ae_of_all _ fun t ↦ by dsimp only; rw [erratum2Density_def]; split_ifs <;> norm_num)

/-- `erratum2DistFun` is an absolutely continuous distribution function on `[0, 1]` with density
`erratum2Density`. -/
theorem erratum2_isAbsContDistFunWithDensity :
    IsAbsContDistFunWithDensity erratum2DistFun erratum2Density := by
  refine ⟨fun t _ ↦ by rw [erratum2Density_def]; split_ifs <;> norm_num,
    erratum2_memLp_density.integrable one_le_two, ?_, fun u _ ↦ erratum2DistFun_def u⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_erratum2Density 0 (1 / 2))
      (intervalIntegrable_erratum2Density (1 / 2) 1),
    integral_erratum2Density_Ioc_le (by norm_num) le_rfl,
    integral_erratum2Density_ge_half (by norm_num)]
  norm_num

private lemma unitDensityMeasure_erratum2Density_eq :
    unitDensityMeasure erratum2Density =
      (2 : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) (1 / 2)) := by
  ext S hS
  rw [unitDensityMeasure_def, withDensity_apply _ hS, Measure.restrict_restrict hS,
    ← lintegral_indicator (hS.inter measurableSet_Ico), smul_apply, smul_eq_mul,
    Measure.restrict_apply hS]
  have hind : (S ∩ Set.Ico (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (erratum2Density x)) =
      (S ∩ Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (2 : ℝ≥0∞)) := by
    ext x
    by_cases hx : x ∈ S ∩ Set.Ico (0 : ℝ) (1 / 2)
    · have hx1 : x ∈ S ∩ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
      rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx, erratum2Density_def]
      simp only [hx.2, ↓reduceIte]
      norm_num
    · rw [Set.indicator_of_notMem hx]
      by_cases hx1 : x ∈ S ∩ Set.Ico (0 : ℝ) 1
      · have hnot : ¬ x ∈ Set.Ico (0 : ℝ) (1 / 2) := fun h ↦ hx ⟨hx1.1, h⟩
        rw [Set.indicator_of_mem hx1, erratum2Density_def]
        simp only [hnot, ↓reduceIte, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hx1]
  rw [hind, lintegral_indicator_const (hS.inter measurableSet_Ico), mul_comm]

private lemma unitDensityMeasure_real_eq (S : Set ℝ) :
    (unitDensityMeasure erratum2Density).real S =
      2 * volume.real (S ∩ Set.Ico (0 : ℝ) (1 / 2)) := by
  rw [unitDensityMeasure_erratum2Density_eq, Measure.real, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ico, ENNReal.toReal_mul, Measure.real]
  norm_num

/-- `erratum2Prob` is a probability measure on `ℕ → ℝ`. -/
theorem erratum2_isProbabilityMeasure : IsProbabilityMeasure erratum2Prob := by
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  rw [erratum2Prob_def]
  infer_instance

/-- The coordinate random variables `erratum2RV` are mutually independent under `erratum2Prob`. -/
theorem erratum2_iIndepFun :
    ProbabilityTheory.iIndepFun erratum2RV erratum2Prob := by
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  rw [erratum2Prob_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ unitDensityMeasure erratum2Density)
    (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- Each coordinate `erratum2RV n` has distribution function `erratum2DistFun` on `[0, 1]`. -/
theorem erratum2_hasDistFunOnUnit (n : ℕ) :
    HasDistFunOnUnit (erratum2RV n) erratum2Prob erratum2DistFun := by
  intro u hu0 hu1
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  have hmap : erratum2Prob.map (erratum2RV n) = unitDensityMeasure erratum2Density := by
    rw [erratum2Prob_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ unitDensityMeasure erratum2Density) n
  have hpre : erratum2Prob.real {ω | erratum2RV n ω < u} =
      (unitDensityMeasure erratum2Density).real (Set.Iio u) := by
    have hmeas : Measurable (erratum2RV n) := measurable_pi_apply n
    rw [← hmap, Measure.real, Measure.real, Measure.map_apply hmeas measurableSet_Iio]
    rfl
  have hinter : Set.Iio u ∩ Set.Ico (0 : ℝ) (1 / 2) = Set.Ico 0 (min u (1 / 2)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico, lt_min_iff]; tauto
  have hvol : 2 * volume.real (Set.Iio u ∩ Set.Ico (0 : ℝ) (1 / 2)) = 2 * min u (1 / 2) := by
    rw [hinter, Real.volume_real_Ico, sub_zero, max_eq_left (le_min hu0 (by norm_num))]
  rw [hpre, unitDensityMeasure_real_eq, hvol, erratum2DistFun_def]
  rcases le_or_gt u (1 / 2) with hu_le | hu_gt
  · rw [min_eq_left hu_le, integral_erratum2Density_Ioc_le hu0 hu_le]
  · rw [min_eq_right hu_gt.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_erratum2Density 0 (1 / 2))
        (intervalIntegrable_erratum2Density (1 / 2) u),
      integral_erratum2Density_Ioc_le (by norm_num) le_rfl,
      integral_erratum2Density_ge_half hu_gt.le]
    norm_num

/-- All standing hypotheses of Lemma 3.1 hold for the Erratum 2 witness. -/
theorem erratum2_standing_hypotheses :
    IsAbsContDistFunWithDensity erratum2DistFun erratum2Density ∧
      MemLp erratum2Density 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      IsProbabilityMeasure erratum2Prob ∧
      (∀ n, Measurable (erratum2RV n)) ∧
      ProbabilityTheory.iIndepFun erratum2RV erratum2Prob ∧
      (∀ n, HasDistFunOnUnit (erratum2RV n) erratum2Prob erratum2DistFun) :=
  ⟨erratum2_isAbsContDistFunWithDensity, erratum2_memLp_density, erratum2_isProbabilityMeasure,
    fun n ↦ measurable_pi_apply n, erratum2_iIndepFun, erratum2_hasDistFunOnUnit⟩

private lemma distInt_sub_eighth_iff {x y r : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) (hy0 : 0 ≤ y) (hy1 : y < 1 / 2) (hr : r ≤ 1 / 32) :
    Real.distInt (x - y - 1 / 8) ≤ r ↔ |x - y - 1 / 8| ≤ r := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (x - y - 1 / 8)
    rw [hm] at h
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hm_neg | hm_pos
      · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
        linarith [le_abs_self (x - y - 1 / 8 - (m : ℝ))]
      · have hge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm_pos
        linarith [neg_le_abs (x - y - 1 / 8 - (m : ℝ))]
    subst hm0; simpa using h
  · intro h; exact (Real.distInt_le_abs _).trans h

private noncomputable def erratum2F (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  if Real.distInt (p.1 - p.2 - 1 / 8) ≤ r then 1 else 0

private noncomputable def erratum2H (r u : ℝ) : ℝ :=
  ∫ y : ℝ, erratum2F r (u, y) ∂(unitDensityMeasure erratum2Density)

private noncomputable def erratum2H₂ (r v : ℝ) : ℝ :=
  ∫ x : ℝ, erratum2F r (x, v) ∂(unitDensityMeasure erratum2Density)

private lemma measurable_erratum2F (r : ℝ) : Measurable (erratum2F r) := by
  have hset : MeasurableSet {p : ℝ × ℝ | Real.distInt (p.1 - p.2 - 1 / 8) ≤ r} :=
    isClosed_le (Real.continuous_distInt.comp
      ((continuous_fst.sub continuous_snd).sub continuous_const)) continuous_const
      |>.measurableSet
  have hind : erratum2F r =
      {p : ℝ × ℝ | Real.distInt (p.1 - p.2 - 1 / 8) ≤ r}.indicator fun _ ↦ 1 := by
    ext p; simp [erratum2F, Set.indicator_apply]
  rw [hind]
  exact measurable_const.indicator hset

private lemma erratum2F_bounds (r : ℝ) (p : ℝ × ℝ) : 0 ≤ erratum2F r p ∧ erratum2F r p ≤ 1 := by
  dsimp only [erratum2F]; split_ifs <;> norm_num

private lemma integrable_erratum2F (r : ℝ) :
    Integrable (erratum2F r)
      ((unitDensityMeasure erratum2Density).prod (unitDensityMeasure erratum2Density)) := by
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  exact Integrable.of_bound (measurable_erratum2F r).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (erratum2F_bounds r p).1]; exact (erratum2F_bounds r p).2)

private lemma measurable_erratum2H (r : ℝ) : Measurable (erratum2H r) := by
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  exact (measurable_erratum2F r).stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_erratum2H₂ (r : ℝ) : Measurable (erratum2H₂ r) := by
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  exact (measurable_erratum2F r).stronglyMeasurable.integral_prod_left'.measurable

private lemma erratum2H_bounds (r u : ℝ) : 0 ≤ erratum2H r u ∧ erratum2H r u ≤ 1 := by
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  have hm : Measurable (fun y ↦ erratum2F r (u, y)) :=
    (measurable_erratum2F r).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun y ↦ erratum2F r (u, y)) (unitDensityMeasure erratum2Density) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (erratum2F_bounds r _).1]; exact (erratum2F_bounds r _).2)
  refine ⟨integral_nonneg fun y ↦ (erratum2F_bounds r _).1, ?_⟩
  dsimp only [erratum2H]
  simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
    integral_mono hi (integrable_const (1 : ℝ)) fun y ↦ (erratum2F_bounds r _).2

private lemma erratum2H₂_bounds (r v : ℝ) : 0 ≤ erratum2H₂ r v ∧ erratum2H₂ r v ≤ 1 := by
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  have hm : Measurable (fun x ↦ erratum2F r (x, v)) :=
    (measurable_erratum2F r).comp (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun x ↦ erratum2F r (x, v)) (unitDensityMeasure erratum2Density) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (erratum2F_bounds r _).1]; exact (erratum2F_bounds r _).2)
  refine ⟨integral_nonneg fun x ↦ (erratum2F_bounds r _).1, ?_⟩
  dsimp only [erratum2H₂]
  simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
    integral_mono hi (integrable_const (1 : ℝ)) fun x ↦ (erratum2F_bounds r _).2

private lemma erratum2H_eq_real (r u : ℝ) :
    erratum2H r u =
      2 * volume.real ({y : ℝ | Real.distInt (u - y - 1 / 8) ≤ r} ∩ Set.Ico 0 (1 / 2)) := by
  have hm : MeasurableSet {y : ℝ | Real.distInt (u - y - 1 / 8) ≤ r} :=
    isClosed_le (Real.continuous_distInt.comp
      ((continuous_const.sub continuous_id).sub continuous_const)) continuous_const
      |>.measurableSet
  have hind : (fun y ↦ erratum2F r (u, y)) =
      ({y : ℝ | Real.distInt (u - y - 1 / 8) ≤ r}).indicator 1 := by
    ext y; simp [erratum2F, Set.indicator_apply]
  rw [erratum2H, hind, integral_indicator_one hm, unitDensityMeasure_real_eq]

private lemma erratum2H₂_eq_real (r v : ℝ) :
    erratum2H₂ r v =
      2 * volume.real ({x : ℝ | Real.distInt (x - v - 1 / 8) ≤ r} ∩ Set.Ico 0 (1 / 2)) := by
  have hm : MeasurableSet {x : ℝ | Real.distInt (x - v - 1 / 8) ≤ r} :=
    isClosed_le (Real.continuous_distInt.comp
      ((continuous_id.sub continuous_const).sub continuous_const)) continuous_const
      |>.measurableSet
  have hind : (fun x ↦ erratum2F r (x, v)) =
      ({x : ℝ | Real.distInt (x - v - 1 / 8) ≤ r}).indicator 1 := by
    ext x; simp [erratum2F, Set.indicator_apply]
  rw [erratum2H₂, hind, integral_indicator_one hm, unitDensityMeasure_real_eq]

private lemma erratum2_proj_variance_ge {r : ℝ} (hr0 : 0 ≤ r) (hr32 : r ≤ 1 / 32) :
    let ν := unitDensityMeasure erratum2Density
    let μ := ∫ p : ℝ × ℝ, erratum2F r p ∂(ν.prod ν)
    (1 / 2 : ℝ) * r ^ 2 ≤ Var[fun u ↦ erratum2H r u + erratum2H₂ r u - 2 * μ; ν] := by
  intro ν μ
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  have hi1 : Integrable (erratum2H r) ν :=
    Integrable.of_bound (measurable_erratum2H r).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (erratum2H_bounds r u).1]; exact (erratum2H_bounds r u).2)
  have hi2 : Integrable (erratum2H₂ r) ν :=
    Integrable.of_bound (measurable_erratum2H₂ r).aestronglyMeasurable 1 (ae_of_all _ fun v ↦ by
      rw [Real.norm_of_nonneg (erratum2H₂_bounds r v).1]; exact (erratum2H₂_bounds r v).2)
  have hmean0 : (∫ u, (erratum2H r u + erratum2H₂ r u - 2 * μ) ∂ν) = 0 := by
    have hi12 : Integrable (fun u ↦ erratum2H r u + erratum2H₂ r u) ν := hi1.add hi2
    rw [integral_sub hi12 (integrable_const _), integral_add hi1 hi2]
    dsimp only [erratum2H, erratum2H₂]
    rw [← integral_prod (erratum2F r) (integrable_erratum2F r),
      ← integral_prod_symm (erratum2F r) (integrable_erratum2F r),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [μ, ν]
    ring
  have hvar_eq : Var[fun u ↦ erratum2H r u + erratum2H₂ r u - 2 * μ; ν] =
      ∫ u, (erratum2H r u + erratum2H₂ r u - 2 * μ) ^ 2 ∂ν :=
    variance_of_integral_eq_zero
      (((measurable_erratum2H r).add (measurable_erratum2H₂ r)).sub_const _).aemeasurable hmean0
  have hh_I1 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 16), erratum2H r u = 0 := by
    intro u hu
    rw [erratum2H_eq_real]
    have hempty : {y : ℝ | Real.distInt (u - y - 1 / 8) ≤ r} ∩ Set.Ico 0 (1 / 2) = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦ by
        have h1 := abs_le.mp
          ((distInt_sub_eighth_iff hu.1 (by linarith [hu.2]) hy.2.1 hy.2.2 hr32).mp hy.1)
        linarith [hu.2, hy.2.1]
    rw [hempty, measureReal_empty, mul_zero]
  have hh_I2 : ∀ u ∈ Set.Icc (3 / 16 : ℝ) (5 / 16), erratum2H r u = 4 * r := by
    intro u hu
    rw [erratum2H_eq_real]
    have heq : {y : ℝ | Real.distInt (u - y - 1 / 8) ≤ r} ∩ Set.Ico 0 (1 / 2) =
        Set.Icc (u - 1 / 8 - r) (u - 1 / 8 + r) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc]
      constructor
      · rintro ⟨hd, hy0, hy1⟩
        have h1 := abs_le.mp
          ((distInt_sub_eighth_iff (by linarith [hu.1]) (by linarith [hu.2]) hy0 hy1 hr32).mp hd)
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hlo, hhi⟩
        have hy0 : 0 ≤ y := by linarith [hu.1]
        have hy1 : y < 1 / 2 := by linarith [hu.2]
        refine ⟨(distInt_sub_eighth_iff (by linarith [hu.1]) (by linarith [hu.2])
            hy0 hy1 hr32).mpr ?_, hy0, hy1⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [heq, Real.volume_real_Icc, max_eq_left (by linarith)]; ring
  have hh2_I : ∀ v ∈ Set.Icc (0 : ℝ) (5 / 16), erratum2H₂ r v = 4 * r := by
    intro v hv
    rw [erratum2H₂_eq_real]
    have heq : {x : ℝ | Real.distInt (x - v - 1 / 8) ≤ r} ∩ Set.Ico 0 (1 / 2) =
        Set.Icc (v + 1 / 8 - r) (v + 1 / 8 + r) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc]
      constructor
      · rintro ⟨hd, hx0, hx1⟩
        have h1 := abs_le.mp
          ((distInt_sub_eighth_iff hx0 hx1 hv.1 (by linarith [hv.2]) hr32).mp hd)
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hlo, hhi⟩
        have hx0 : 0 ≤ x := by linarith [hv.1]
        have hx1 : x < 1 / 2 := by linarith [hv.2]
        refine ⟨(distInt_sub_eighth_iff hx0 hx1 hv.1 (by linarith [hv.2]) hr32).mpr ?_,
          hx0, hx1⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [heq, Real.volume_real_Icc, max_eq_left (by linarith)]; ring
  have hg_int : Integrable (fun u ↦ (erratum2H r u + erratum2H₂ r u - 2 * μ) ^ 2) ν := by
    have hμ01 : 0 ≤ μ ∧ μ ≤ 1 := by
      refine ⟨integral_nonneg fun p ↦ (erratum2F_bounds r p).1, ?_⟩
      simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
        integral_mono (integrable_erratum2F r) (integrable_const (1 : ℝ))
          fun p ↦ (erratum2F_bounds r p).2
    refine Integrable.of_bound
      ((((measurable_erratum2H r).add (measurable_erratum2H₂ r)).sub_const _).pow_const
        2).aestronglyMeasurable 16 (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hab : |erratum2H r u + erratum2H₂ r u - 2 * μ| ≤ 4 := by
      rw [abs_le]
      exact ⟨by linarith [(erratum2H_bounds r u).1, (erratum2H₂_bounds r u).1, hμ01.2],
        by linarith [(erratum2H_bounds r u).2, (erratum2H₂_bounds r u).2, hμ01.1]⟩
    nlinarith [abs_le.mp hab]
  rw [hvar_eq]
  rcases le_or_gt (2 * μ) (6 * r) with hm_le | hm_gt
  · let A : Set ℝ := Set.Icc (3 / 16 : ℝ) (5 / 16)
    have hνA : ν.real A = 1 / 4 := by
      have hinter : A ∩ Set.Ico (0 : ℝ) (1 / 2) = A :=
        Set.inter_eq_left.mpr fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [unitDensityMeasure_real_eq, hinter, Real.volume_real_Icc]; norm_num
    have hmono : ∫ u in A, (4 * r ^ 2) ∂ν ≤
        ∫ u in A, (erratum2H r u + erratum2H₂ r u - 2 * μ) ^ 2 ∂ν := by
      refine setIntegral_mono_on integrableOn_const hg_int.integrableOn measurableSet_Icc
        fun u hu ↦ ?_
      rw [hh_I2 u hu, hh2_I u ⟨by linarith [hu.1], hu.2⟩]; nlinarith
    have hset_le := setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ sq_nonneg _) (s := A)
    have hconst : ∫ _ in A, (4 * r ^ 2 : ℝ) ∂ν = r ^ 2 := by
      rw [setIntegral_const, hνA, smul_eq_mul]; ring
    linarith [sq_nonneg r]
  · let A : Set ℝ := Set.Icc (0 : ℝ) (1 / 16)
    have hνA : ν.real A = 1 / 8 := by
      have hinter : A ∩ Set.Ico (0 : ℝ) (1 / 2) = A :=
        Set.inter_eq_left.mpr fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩
      rw [unitDensityMeasure_real_eq, hinter, Real.volume_real_Icc]; norm_num
    have hmono : ∫ u in A, (4 * r ^ 2) ∂ν ≤
        ∫ u in A, (erratum2H r u + erratum2H₂ r u - 2 * μ) ^ 2 ∂ν := by
      refine setIntegral_mono_on integrableOn_const hg_int.integrableOn measurableSet_Icc
        fun u hu ↦ ?_
      rw [hh_I1 u hu, hh2_I u ⟨hu.1, by linarith [hu.2]⟩]; nlinarith
    have hset_le := setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ sq_nonneg _) (s := A)
    have hconst : ∫ _ in A, (4 * r ^ 2 : ℝ) ∂ν = (1 / 2 : ℝ) * r ^ 2 := by
      rw [setIntegral_const, hνA, smul_eq_mul]; ring
    linarith

private lemma erratum2_sum_offDiag_eq (s : Finset ℕ) (g : ℕ × ℕ → ℝ) :
    ∑ p ∈ s.offDiag, g p = ∑ a ∈ s, ∑ b ∈ s, if a = b then 0 else g (a, b) := by
  classical
  have h1 : (∑ p ∈ s.diag, if p.1 = p.2 then (0 : ℝ) else g p) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_diag.mp hp).2]
  have h2 := Finset.sum_union (Finset.disjoint_diag_offDiag s)
    (f := fun p : ℕ × ℕ ↦ if p.1 = p.2 then 0 else g p)
  rw [Finset.diag_union_offDiag, Finset.sum_product, h1, zero_add] at h2
  exact (Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_offDiag.mp hp).2.2]).trans h2.symm

/-- Explicit variance lower bound `Var[R_N; P] ≥ (1 / 8192) / N` for all `N ≥ 2` at
`γ = 1/8`, `δ = 1/2`, `s = 1/32` under `erratum2Prob`. -/
theorem erratum2_variance_ge {N : ℕ} (hN : 2 ≤ N) :
    (1 / 8192 : ℝ) / (N : ℝ) ≤
      variance
        (fun ω ↦ weakPairCorrFn (fun n ↦ erratum2RV n ω) (1 / 8) (1 / 32) (1 / 2) N)
        erratum2Prob := by
  classical
  have := isProbabilityMeasure_unitDensityMeasure erratum2_isAbsContDistFunWithDensity
  have := erratum2_isProbabilityMeasure
  let ν : Measure ℝ := unitDensityMeasure erratum2Density
  let P : Measure (ℕ → ℝ) := erratum2Prob
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : ℝ := (1 / 32 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)
  have hr_pos : 0 < r := div_pos (by norm_num) (Real.rpow_pos_of_pos hN_pos _)
  have hr32 : r ≤ 1 / 32 := div_le_self (by norm_num)
    (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
  let F := erratum2F r
  let Z : ℕ × ℕ → (ℕ → ℝ) → ℝ := fun p ω ↦ F (ω p.1, ω p.2)
  let A : Finset ℕ := Finset.Icc 1 N
  let T : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ p ∈ A.offDiag, Z p ω
  let μ : ℝ := ∫ p : ℝ × ℝ, F p ∂(ν.prod ν)
  let h := erratum2H r
  let h₂ := erratum2H₂ r
  let φ₀ : ℝ → ℝ := fun u ↦ h u + h₂ u - 2 * μ
  let φ : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ φ₀ (ω i)
  let S : (ℕ → ℝ) → ℝ := fun ω ↦ ((N : ℝ) - 1) * ∑ i ∈ A, φ i ω
  have hF_meas : Measurable F := measurable_erratum2F r
  have hh_meas : Measurable h := measurable_erratum2H r
  have hh2_meas : Measurable h₂ := measurable_erratum2H₂ r
  have hφ₀_meas : Measurable φ₀ := (hh_meas.add hh2_meas).sub_const _
  have hμ_bound : 0 ≤ μ ∧ μ ≤ 1 := by
    refine ⟨integral_nonneg fun p ↦ (erratum2F_bounds r p).1, ?_⟩
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
      integral_mono (integrable_erratum2F r) (integrable_const (1 : ℝ))
        fun p ↦ (erratum2F_bounds r p).2
  have hφ₀_bound : ∀ u, ‖φ₀ u‖ ≤ 4 := fun u ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(erratum2H_bounds r u).1, (erratum2H₂_bounds r u).1, hμ_bound.2],
      by linarith [(erratum2H_bounds r u).2, (erratum2H₂_bounds r u).2, hμ_bound.1]⟩
  have hφ₀_mem : MemLp φ₀ 2 ν :=
    MemLp.of_bound hφ₀_meas.aestronglyMeasurable 4 (ae_of_all _ hφ₀_bound)
  have hφ₀_mean : (∫ u, φ₀ u ∂ν) = 0 := by
    have hi1 : Integrable h ν := Integrable.of_bound hh_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (erratum2H_bounds r u).1]; exact (erratum2H_bounds r u).2)
    have hi2 : Integrable h₂ ν := Integrable.of_bound hh2_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (erratum2H₂_bounds r u).1]; exact (erratum2H₂_bounds r u).2)
    dsimp only [φ₀]
    have hi12 : Integrable (fun u ↦ h u + h₂ u) ν := hi1.add hi2
    rw [integral_sub hi12 (integrable_const _), integral_add hi1 hi2]
    dsimp only [h, h₂, erratum2H, erratum2H₂]
    rw [← integral_prod F (integrable_erratum2F r),
      ← integral_prod_symm F (integrable_erratum2F r),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [μ, ν]
    ring
  have hZ_mem : ∀ p : ℕ × ℕ, MemLp (Z p) 2 P := fun p ↦
    MemLp.of_bound (hF_meas.comp
      ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (erratum2F_bounds r _).1]; exact (erratum2F_bounds r _).2)
  have hφ_mem : ∀ i : ℕ, MemLp (φ i) 2 P := fun i ↦
    MemLp.of_bound (hφ₀_meas.comp (measurable_pi_apply i)).aestronglyMeasurable 4
      (ae_of_all _ fun ω ↦ hφ₀_bound (ω i))
  have hT_mem : MemLp T 2 P := by
    convert memLp_finsetSum' A.offDiag (fun p _ ↦ hZ_mem p) using 1
    ext ω; simp [T, Finset.sum_apply]
  have hS_mem : MemLp S 2 P := by
    convert (memLp_finsetSum' A (fun i _ ↦ hφ_mem i)).const_mul ((N : ℝ) - 1) using 1
    ext ω; simp [S, Finset.sum_apply]
  have hP_eval : ∀ i : ℕ, MeasurePreserving (Function.eval i) P ν :=
    fun i ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hφ_mean : ∀ i : ℕ, (∫ ω, φ i ω ∂P) = 0 := fun i ↦ by
    change ∫ ω, φ₀ (Function.eval i ω) ∂P = 0
    rw [← integral_map (measurable_pi_apply i).aemeasurable hφ₀_meas.aestronglyMeasurable,
      (hP_eval i).map_eq, hφ₀_mean]
  have hφ_var : ∀ i : ℕ, Var[φ i; P] = Var[φ₀; ν] := fun i ↦
    (hP_eval i).variance_fun_comp hφ₀_meas.aemeasurable
  have hφ_ind : Set.Pairwise ↑A (fun i j ↦ φ i ⟂ᵢ[P] φ j) := fun i _ j _ hij ↦
    (erratum2_iIndepFun.indepFun hij).comp hφ₀_meas hφ₀_meas
  have hA_card : (A.card : ℝ) = (N : ℝ) := by simp [A]
  have hA_erase : ∀ i ∈ A, ((A.erase i).card : ℝ) = (N : ℝ) - 1 := fun i hi ↦ by
    rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), hA_card,
      Nat.cast_one]
  have hvar_S : Var[S; P] = ((N : ℝ) - 1) ^ 2 * (N : ℝ) * Var[φ₀; ν] := by
    have hS_eq : S = fun ω ↦ ((N : ℝ) - 1) * (∑ i ∈ A, φ i) ω := by
      ext ω; simp [S, Finset.sum_apply]
    rw [hS_eq, variance_const_mul, IndepFun.variance_sum (fun i _ ↦ hφ_mem i) hφ_ind,
      Finset.sum_congr rfl (fun i _ ↦ hφ_var i), Finset.sum_const, nsmul_eq_mul, hA_card]
    ring
  have hcov_disj : ∀ {m n i : ℕ}, i ≠ m → i ≠ n → cov[Z (m, n), φ i; P] = 0 := by
    intro m n i him hin
    have hind : IndepFun (fun ω : ℕ → ℝ ↦ (ω m, ω n)) (fun ω : ℕ → ℝ ↦ ω i) P :=
      erratum2_iIndepFun.indepFun_prodMk (fun k ↦ measurable_pi_apply k) m n i
        him.symm hin.symm
    exact (hind.comp hF_meas hφ₀_meas).covariance_eq_zero (hZ_mem (m, n)) (hφ_mem i)
  have hcov_left : ∀ {i n : ℕ}, i ≠ n →
      cov[Z (i, n), φ i; P] = ∫ u, h u * φ₀ u ∂ν := by
    intro i n hin
    rw [covariance_eq_sub (hZ_mem (i, n)) (hφ_mem i), hφ_mean i, mul_zero, sub_zero]
    have hmap : P.map (fun ω : ℕ → ℝ ↦ (ω i, ω n)) = ν.prod ν := by
      simpa [P, erratum2Prob_def, ν] using
        Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ ν) hin
    have hpair : Measurable (fun ω : ℕ → ℝ ↦ (ω i, ω n)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply n)
    have hG_meas : Measurable (fun p : ℝ × ℝ ↦ F p * φ₀ p.1) :=
      hF_meas.mul (hφ₀_meas.comp measurable_fst)
    have hG_int : Integrable (fun p : ℝ × ℝ ↦ F p * φ₀ p.1) (ν.prod ν) :=
      Integrable.of_bound hG_meas.aestronglyMeasurable 4 (ae_of_all _ fun p ↦ by
        rw [norm_mul, Real.norm_of_nonneg (erratum2F_bounds r p).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (erratum2F_bounds r p).2).trans
          (hφ₀_bound p.1))
    calc ∫ ω, (Z (i, n) * φ i) ω ∂P
        = ∫ ω, F (ω i, ω n) * φ₀ (ω i) ∂P := rfl
      _ = ∫ p : ℝ × ℝ, F p * φ₀ p.1 ∂(P.map fun ω ↦ (ω i, ω n)) :=
          (integral_map hpair.aemeasurable hG_meas.aestronglyMeasurable).symm
      _ = ∫ p : ℝ × ℝ, F p * φ₀ p.1 ∂(ν.prod ν) := by rw [hmap]
      _ = ∫ u, (∫ y, F (u, y) * φ₀ u ∂ν) ∂ν := integral_prod _ hG_int
      _ = ∫ u, h u * φ₀ u ∂ν :=
          integral_congr_ae (ae_of_all _ fun u ↦ integral_mul_const _ _)
  have hcov_right : ∀ {m i : ℕ}, m ≠ i →
      cov[Z (m, i), φ i; P] = ∫ v, h₂ v * φ₀ v ∂ν := by
    intro m i hmi
    rw [covariance_eq_sub (hZ_mem (m, i)) (hφ_mem i), hφ_mean i, mul_zero, sub_zero]
    have hmap : P.map (fun ω : ℕ → ℝ ↦ (ω m, ω i)) = ν.prod ν := by
      simpa [P, erratum2Prob_def, ν] using
        Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ ν) hmi
    have hpair : Measurable (fun ω : ℕ → ℝ ↦ (ω m, ω i)) :=
      (measurable_pi_apply m).prodMk (measurable_pi_apply i)
    have hG_meas : Measurable (fun p : ℝ × ℝ ↦ F p * φ₀ p.2) :=
      hF_meas.mul (hφ₀_meas.comp measurable_snd)
    have hG_int : Integrable (fun p : ℝ × ℝ ↦ F p * φ₀ p.2) (ν.prod ν) :=
      Integrable.of_bound hG_meas.aestronglyMeasurable 4 (ae_of_all _ fun p ↦ by
        rw [norm_mul, Real.norm_of_nonneg (erratum2F_bounds r p).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (erratum2F_bounds r p).2).trans
          (hφ₀_bound p.2))
    calc ∫ ω, (Z (m, i) * φ i) ω ∂P
        = ∫ ω, F (ω m, ω i) * φ₀ (ω i) ∂P := rfl
      _ = ∫ p : ℝ × ℝ, F p * φ₀ p.2 ∂(P.map fun ω ↦ (ω m, ω i)) :=
          (integral_map hpair.aemeasurable hG_meas.aestronglyMeasurable).symm
      _ = ∫ p : ℝ × ℝ, F p * φ₀ p.2 ∂(ν.prod ν) := by rw [hmap]
      _ = ∫ v, (∫ x, F (x, v) * φ₀ v ∂ν) ∂ν := integral_prod_symm _ hG_int
      _ = ∫ v, h₂ v * φ₀ v ∂ν :=
          integral_congr_ae (ae_of_all _ fun v ↦ integral_mul_const _ _)
  have hi_h : Integrable (fun u ↦ h u * φ₀ u) ν :=
    Integrable.of_bound (hh_meas.mul hφ₀_meas).aestronglyMeasurable 4 (ae_of_all _ fun u ↦ by
      rw [norm_mul, Real.norm_of_nonneg (erratum2H_bounds r u).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (erratum2H_bounds r u).2).trans
        (hφ₀_bound u))
  have hi_h2 : Integrable (fun u ↦ h₂ u * φ₀ u) ν :=
    Integrable.of_bound (hh2_meas.mul hφ₀_meas).aestronglyMeasurable 4 (ae_of_all _ fun u ↦ by
      rw [norm_mul, Real.norm_of_nonneg (erratum2H₂_bounds r u).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (erratum2H₂_bounds r u).2).trans
        (hφ₀_bound u))
  have hint_prod_φ₀ : (∫ u, (h u + h₂ u) * φ₀ u ∂ν) = Var[φ₀; ν] := by
    have heq_fun : (fun u ↦ (h u + h₂ u) * φ₀ u) = fun u ↦ φ₀ u ^ 2 + 2 * μ * φ₀ u := by
      ext u; dsimp only [φ₀]; ring
    rw [heq_fun, integral_add hφ₀_mem.integrable_sq ((hφ₀_mem.integrable one_le_two).const_mul _),
      integral_const_mul, hφ₀_mean, mul_zero, add_zero,
      variance_of_integral_eq_zero hφ₀_meas.aemeasurable hφ₀_mean]
  have hcov_T_φ : ∀ i ∈ A, cov[T, φ i; P] = ((N : ℝ) - 1) * Var[φ₀; ν] := by
    intro i hi
    rw [show T = ∑ p ∈ A.offDiag, Z p by ext ω; simp [T, Finset.sum_apply],
      covariance_sum_left' (fun p _ ↦ hZ_mem p) (hφ_mem i), erratum2_sum_offDiag_eq,
      ← Finset.add_sum_erase A _ hi]
    have hfirst : (∑ n ∈ A, if i = n then (0 : ℝ) else cov[Z (i, n), φ i; P]) =
        ((N : ℝ) - 1) * ∫ u, h u * φ₀ u ∂ν := by
      rw [← Finset.add_sum_erase A _ hi]
      simp only [↓reduceIte, zero_add]
      have hterm : ∀ n ∈ A.erase i,
          (if i = n then (0 : ℝ) else cov[Z (i, n), φ i; P]) = ∫ u, h u * φ₀ u ∂ν := by
        intro n hn
        have hne : i ≠ n := (Finset.mem_erase.mp hn).1.symm
        simp only [hne, ↓reduceIte, hcov_left hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hA_erase i hi]
    have hrest : (∑ m ∈ A.erase i, ∑ n ∈ A,
        if m = n then (0 : ℝ) else cov[Z (m, n), φ i; P]) =
        ((N : ℝ) - 1) * ∫ v, h₂ v * φ₀ v ∂ν := by
      have hterm : ∀ m ∈ A.erase i,
          (∑ n ∈ A, if m = n then (0 : ℝ) else cov[Z (m, n), φ i; P]) =
            ∫ v, h₂ v * φ₀ v ∂ν := by
        intro m hm
        have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
        rw [Finset.sum_eq_single_of_mem i hi]
        · simp only [hmi, ↓reduceIte, hcov_right hmi]
        · intro n _ hni
          by_cases hmn : m = n
          · simp only [hmn, ↓reduceIte]
          · simp only [hmn, ↓reduceIte, hcov_disj hmi.symm hni.symm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hA_erase i hi]
    rw [hfirst, hrest, ← mul_add, ← integral_add hi_h hi_h2,
      show (fun u ↦ h u * φ₀ u + h₂ u * φ₀ u) = fun u ↦ (h u + h₂ u) * φ₀ u by ext u; ring,
      hint_prod_φ₀]
  have hcov_T_S : cov[T, S; P] = Var[S; P] := by
    have hS_eq : S = fun ω ↦ ((N : ℝ) - 1) * (∑ i ∈ A, φ i) ω := by
      ext ω; simp [S, Finset.sum_apply]
    rw [hvar_S, hS_eq, covariance_const_mul_right,
      covariance_sum_right' (fun i _ ↦ hφ_mem i) hT_mem,
      Finset.sum_congr rfl hcov_T_φ, Finset.sum_const, nsmul_eq_mul, hA_card]
    ring
  have hvar_T_ge : Var[S; P] ≤ Var[T; P] := by
    have hnonneg : 0 ≤ Var[T - S; P] := variance_nonneg _ _
    rw [variance_sub hT_mem hS_mem, hcov_T_S] at hnonneg
    linarith
  have hvar_S_ge : ((N : ℝ) - 1) ^ 2 * (N : ℝ) * ((1 / 2 : ℝ) * r ^ 2) ≤ Var[S; P] := by
    rw [hvar_S]
    exact mul_le_mul_of_nonneg_left (erratum2_proj_variance_ge hr_pos.le hr32) (by positivity)
  have hR_eq : (fun ω ↦ weakPairCorrFn (fun n ↦ erratum2RV n ω) (1 / 8) (1 / 32) (1 / 2) N) =
      fun ω ↦ ((N : ℝ) ^ ((2 : ℝ) - 1 / 2))⁻¹ * T ω := by
    ext ω
    rw [weakPairCorrFn_def, div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Z, F, erratum2F, erratum2RV_def, r, apply_ite ((↑) : ℕ → ℝ), Nat.cast_one,
      Nat.cast_zero]
  rw [hR_eq, variance_const_mul]
  have hpow : (((N : ℝ) ^ ((2 : ℝ) - 1 / 2))⁻¹) ^ 2 = ((N : ℝ) ^ 3)⁻¹ := by
    rw [inv_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) - 1 / 2)) 2,
      ← Real.rpow_mul hN_pos.le]
    norm_num [Real.rpow_natCast]
  have hr_sq : r ^ 2 = (1 / 1024 : ℝ) / (N : ℝ) := by
    dsimp only [r]
    rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
    norm_num [Real.rpow_one]
  have hN1_sq : (N : ℝ) ^ 2 / 4 ≤ ((N : ℝ) - 1) ^ 2 := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN1_ge : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith
    have : ((N : ℝ) / 2) ^ 2 ≤ ((N : ℝ) - 1) ^ 2 := by nlinarith
    linarith
  calc (1 / 8192 : ℝ) / (N : ℝ)
      = ((N : ℝ) ^ 3)⁻¹ *
          ((N : ℝ) ^ 2 / 4 * (N : ℝ) * ((1 / 2 : ℝ) * ((1 / 1024 : ℝ) / (N : ℝ)))) := by
          field_simp [hN_pos.ne']; norm_num
    _ ≤ ((N : ℝ) ^ 3)⁻¹ * (((N : ℝ) - 1) ^ 2 * (N : ℝ) * ((1 / 2 : ℝ) * r ^ 2)) := by
          rw [hr_sq]; gcongr
    _ ≤ (((N : ℝ) ^ ((2 : ℝ) - 1 / 2))⁻¹) ^ 2 * Var[T; P] := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_left (hvar_S_ge.trans hvar_T_ge) (by positivity)

/-- Disproof of the `O(N^{-(2 - δ)})` variance decay claimed in the proof of Lemma 3.1:
for `γ = 1/8`, `δ = 1/2`, `s = 1/32`, and `erratum2Prob`, no constant `C` satisfies
`Var[R_N; P] ≤ C / N^(2 - δ)` eventually as `N → ∞`. -/
theorem erratum2_variance_lower_bound :
    ∀ C : ℝ, ¬ (∀ᶠ N : ℕ in atTop,
      variance
        (fun ω ↦ weakPairCorrFn (fun n ↦ erratum2RV n ω) (1 / 8) (1 / 32) (1 / 2) N)
        erratum2Prob ≤ C / (N : ℝ) ^ ((2 : ℝ) - 1 / 2)) := by
  intro C hbound
  have hsqrt_top : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hev_gt : ∀ᶠ N : ℕ in atTop, 8192 * C < (N : ℝ) ^ (1 / 2 : ℝ) :=
    hsqrt_top.eventually_gt_atTop (8192 * C)
  obtain ⟨N, hN2, hN_le, hN_gt⟩ := ((eventually_ge_atTop 2).and (hbound.and hev_gt)).exists
  exact absurd (erratum2_variance_ge hN2 |>.trans hN_le) (by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : (N : ℝ) ^ ((2 : ℝ) - 1 / 2) = (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (2 : ℝ) - 1 / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
    rw [hrpow, not_le]
    have hsqrt_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    rw [div_lt_div_iff₀ (by positivity) hN_pos]
    nlinarith)

/-! ### Erratum 3: Prefix Incompatibility of `\eqref{block}` in Section 4 -/

/-- The paper's block count $K_N = \lfloor N^{\delta / (1 - \delta)} \rfloor$. -/
noncomputable def paperBlockCount (δ : ℝ) (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (δ / (1 - δ))⌋₊

/-- Definitional unfolding of `paperBlockCount`. -/
theorem paperBlockCount_def (δ : ℝ) (N : ℕ) :
    paperBlockCount δ N = ⌊(N : ℝ) ^ (δ / (1 - δ))⌋₊ := by
  rfl

/-- The paper's level-$N$ total prefix length $M_N = 2 N K_N$. -/
noncomputable def paperLevelLen (δ : ℝ) (N : ℕ) : ℕ :=
  2 * N * paperBlockCount δ N

/-- Definitional unfolding of `paperLevelLen`. -/
theorem paperLevelLen_def (δ : ℝ) (N : ℕ) :
    paperLevelLen δ N = 2 * N * paperBlockCount δ N := by
  rfl

/-- The paper's sub-block $\mathcal{B}_{N, k}$ consisting of $N$ copies of $x_k$ followed by $N$
copies of $x_k + \gamma_2$. -/
def paperSubBlock (γ₂ : UnitAddCircle) (x : ℕ → UnitAddCircle) (N k : ℕ) :
    List UnitAddCircle :=
  List.replicate N (x k) ++ List.replicate N (x k + γ₂)

/-- Definitional unfolding of `paperSubBlock`. -/
theorem paperSubBlock_def (γ₂ : UnitAddCircle) (x : ℕ → UnitAddCircle) (N k : ℕ) :
    paperSubBlock γ₂ x N k = List.replicate N (x k) ++ List.replicate N (x k + γ₂) := by
  rfl

/-- The paper's level-$N$ block concatenation $B_N = (\mathcal{B}_{N, 0}, \dots,
\mathcal{B}_{N, K_N - 1})$ of length $M_N = 2 N K_N$. -/
noncomputable def paperLevelBlock (δ : ℝ) (γ₂ : UnitAddCircle) (x : ℕ → UnitAddCircle)
    (N : ℕ) : List UnitAddCircle :=
  (List.range (paperBlockCount δ N)).flatMap (paperSubBlock γ₂ x N)

/-- Definitional unfolding of `paperLevelBlock`. -/
theorem paperLevelBlock_def (δ : ℝ) (γ₂ : UnitAddCircle) (x : ℕ → UnitAddCircle) (N : ℕ) :
    paperLevelBlock δ γ₂ x N =
      (List.range (paperBlockCount δ N)).flatMap (paperSubBlock γ₂ x N) := by
  rfl

/-- Each level-$N$ block `paperLevelBlock δ γ₂ x N` has length `paperLevelLen δ N`. -/
theorem paperLevelBlock_length (δ : ℝ) (γ₂ : UnitAddCircle) (x : ℕ → UnitAddCircle) (N : ℕ) :
    (paperLevelBlock δ γ₂ x N).length = paperLevelLen δ N := by
  rw [paperLevelBlock_def, paperLevelLen_def, List.length_flatMap]
  have hconst : ∀ k ∈ List.range (paperBlockCount δ N),
      (paperSubBlock γ₂ x N k).length = 2 * N := fun k _ ↦ by
    rw [paperSubBlock_def, List.length_append, List.length_replicate, List.length_replicate]
    omega
  rw [List.map_congr_left hconst, List.map_const', List.length_range, List.sum_replicate,
    smul_eq_mul, mul_comm]

/-- Incompatibility of `\eqref{block}`: for every `δ ∈ (0, 1)`, `γ₂ ∈ (0, 1/2]`, and sequence
`x : ℕ → UnitAddCircle`, no sequence `y : ℕ → UnitAddCircle` agrees with `paperLevelBlock` on
`[0, M_N)` for all `N ≥ 1`. -/
theorem erratum3_block_prefix_incompatible {δ γ₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγ0 : 0 < γ₂) (hγhalf : γ₂ ≤ 1 / 2) (x : ℕ → UnitAddCircle) :
    ¬ ∃ y : ℕ → UnitAddCircle, ∀ N : ℕ, 1 ≤ N →
      ∀ (j : ℕ) (hj : j < (paperLevelBlock δ (γ₂ : UnitAddCircle) x N).length),
        y j = (paperLevelBlock δ (γ₂ : UnitAddCircle) x N)[j] := by
  rintro ⟨y, hy⟩
  have hk1 : paperBlockCount δ 1 = 1 := by
    rw [paperBlockCount_def, Nat.cast_one, Real.one_rpow]
    exact Nat.floor_one
  have hB1 : paperLevelBlock δ (γ₂ : UnitAddCircle) x 1 =
      [x 0, x 0 + (γ₂ : UnitAddCircle)] := by
    rw [paperLevelBlock_def, hk1]
    simp [paperSubBlock_def]
  have hk2 : 1 ≤ paperBlockCount δ 2 := by
    rw [paperBlockCount_def]
    have hexp : 0 ≤ δ / (1 - δ) := div_nonneg hδ0.le (sub_nonneg.mpr hδ1.le)
    have hpow : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (δ / (1 - δ)) :=
      Real.one_le_rpow (by norm_num) hexp
    exact Nat.le_floor (by simpa using hpow)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk2
  have hB2_eq : paperLevelBlock δ (γ₂ : UnitAddCircle) x 2 =
      [x 0, x 0, x 0 + (γ₂ : UnitAddCircle), x 0 + (γ₂ : UnitAddCircle)] ++
        (List.range m).flatMap (fun k ↦ paperSubBlock (γ₂ : UnitAddCircle) x 2 (k + 1)) := by
    rw [paperLevelBlock_def, hm, List.range_succ_eq_map, List.flatMap_cons]
    simp [paperSubBlock_def, List.flatMap_map]
  have hy1_B1 : y 1 = x 0 + (γ₂ : UnitAddCircle) := by
    have h1 := hy 1 le_rfl 1 (by simp [hB1])
    simpa [hB1] using h1
  have hy1_B2 : y 1 = x 0 := by
    have hlen : 1 < (paperLevelBlock δ (γ₂ : UnitAddCircle) x 2).length := by
      rw [hB2_eq, List.length_append]
      simp
      omega
    have h2 := hy 2 (by omega) 1 hlen
    simpa [hB2_eq] using h2
  have hγ_zero : (γ₂ : UnitAddCircle) = 0 := by
    have heq : x 0 + (γ₂ : UnitAddCircle) = x 0 := hy1_B1.symm.trans hy1_B2
    simpa using heq
  exact coe_unitAddCircle_ne_zero_of_pos_of_le_half hγ0 hγhalf hγ_zero

end Papers.arxiv_2607_10773
