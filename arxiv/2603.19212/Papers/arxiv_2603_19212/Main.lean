module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2603_19212.Defs

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Papers.arxiv_2603_19212.LowerBound
import Papers.arxiv_2603_19212.PoissonTransition
import Papers.arxiv_2603_19212.PrimeDensity
import Papers.arxiv_2603_19212.SieveCount
import Papers.arxiv_2603_19212.UpperBoundReduction
import Papers.arxiv_2603_19212.UpperBoundSimplex

/-!
# Main Theorems and Multiplication Table Corollaries

Final assembly of the main results of Jeremy Schlitt, *Multiplication tables for integers with
restricted prime factors* (`arXiv:2603.19212v2`).

## Main declarations

- `Papers.arxiv_2603_19212.exists_divisorCountIn_upper_poisson`: Section 4 upper bound in terms
  of the weighted Poisson sum
- `Papers.arxiv_2603_19212.divisorCountIn_poisson_asymp`: Proposition 1.4
- `Papers.arxiv_2603_19212.divisorCountIn_asymp`: Theorem 1.2
- `Papers.arxiv_2603_19212.divisorCountIn_le_multTableCard`,
  `Papers.arxiv_2603_19212.multTableCard_le_tsum_divisorCountIn`: Equation (1.4)
- `Papers.arxiv_2603_19212.multTableCard_asymp`: Corollary 1.3
- `Papers.arxiv_2603_19212.multTableCard_subcritical_asymp`,
  `Papers.arxiv_2603_19212.multTableCard_critical_or_supercritical_tendsto_zero`,
  `Papers.arxiv_2603_19212.multTableCard_critical_or_supercritical_isLittleO`: Equation (1.5)
- `Papers.arxiv_2603_19212.ford_divisorCountAll_asymp`: Theorem 1.1
- `Papers.arxiv_2603_19212.ford_multTableCard_asymp`: Ford's Corollary 3 for `A(N)`
- `Papers.arxiv_2603_19212.nonvacuity_allPrimes`,
  `Papers.arxiv_2603_19212.nonvacuity_evenIndexPrimes`,
  `Papers.arxiv_2603_19212.nonvacuity_tenthIndexPrimes`: non-vacuity instantiations

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Theorem 1.1 (`\label{fordthm}`, lines 128–137): `ford_divisorCountAll_asymp`,
  `ford_multTableCard_asymp`
- Theorem 1.2 (`\label{mainthm}`, lines 151–167, proof lines 229–243): `divisorCountIn_asymp`
- Equation (1.4) (lines 173–175): `divisorCountIn_le_multTableCard`,
  `multTableCard_le_tsum_divisorCountIn`
- Corollary 1.3 (`\label{maincor}`, lines 177–181): `multTableCard_asymp`
- Equation (1.5) (`\label{comb inter}`, lines 183–187): `multTableCard_subcritical_asymp`,
  `multTableCard_critical_or_supercritical_tendsto_zero`,
  `multTableCard_critical_or_supercritical_isLittleO`
- Proposition 1.4 (`\label{prop 1.4}`, lines 209–215): `divisorCountIn_poisson_asymp`

## Formalization Notes

None directly in Section 1; see `README.md#formalization-notes` for upstream repairs.
-/

public section

namespace Papers.arxiv_2603_19212

open Filter Topology

/-! ### Elementary Bounds for `fordEta`, `transitionExp`, and `transitionFactor` -/

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring

private lemma fordEta_pos : 0 < fordEta := by
  rw [fordEta_def, sub_pos, div_lt_one (Real.log_pos (by norm_num))]
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlt : Real.log 2 < 2 / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), Real.exp_pos 1]
  have hll : Real.log (Real.log 2) < Real.log 2 - 1 := by
    calc Real.log (Real.log 2)
        < Real.log (2 / Real.exp 1) := Real.log_lt_log (Real.log_pos (by norm_num)) hlt
      _ = Real.log 2 - Real.log (Real.exp 1) :=
          Real.log_div (by norm_num) (Real.exp_pos 1).ne'
      _ = Real.log 2 - 1 := by rw [Real.log_exp]
  linarith

private lemma transitionExp_sub_ge (δ : ℝ) :
    0 ≤ transitionExp δ - (1 - δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hle : δ ≤ 1 / Real.log 4
  · rw [transitionExp_def]; simp only [hle, ↓reduceIte, sub_self, le_rfl]
  · rw [transitionExp_def]; simp only [hle, ↓reduceIte]
    have hgt : 1 / Real.log 4 < δ := not_le.mp hle
    have hδ_pos : 0 < δ := lt_trans (div_pos one_pos (Real.log_pos (by norm_num))) hgt
    have ht_gt : 1 < 2 * δ * Real.log 2 := by
      rw [log_four_eq, div_lt_iff₀ (by positivity)] at hgt; linarith
    have hlogt : Real.log (2 * δ * Real.log 2) ≤ 2 * δ * Real.log 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hsplit : Real.log (2 * δ * Real.log 2) = Real.log 2 + Real.log (δ * Real.log 2) := by
      rw [show 2 * δ * Real.log 2 = 2 * (δ * Real.log 2) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    have hnum : 0 ≤ 2 * δ * Real.log 2 - Real.log 2 - 1 - Real.log (δ * Real.log 2) := by
      linarith
    have heq : δ - (1 + Real.log (δ * Real.log 2)) / Real.log 2 - (1 - δ) =
        (2 * δ * Real.log 2 - Real.log 2 - 1 - Real.log (δ * Real.log 2)) / Real.log 2 := by
      field_simp [hlog2.ne']; ring
    rw [heq]; exact div_nonneg hnum hlog2.le

private lemma transitionExp_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ transitionExp δ ∧ transitionExp δ ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hle : δ ≤ 1 / Real.log 4
  · rw [transitionExp_def]; simp only [hle, ↓reduceIte]; constructor <;> linarith
  · have hgt : 1 / Real.log 4 < δ := not_le.mp hle
    have hge : 1 - δ ≤ transitionExp δ := by linarith [transitionExp_sub_ge δ]
    refine ⟨by linarith, ?_⟩
    rw [transitionExp_def]; simp only [hle, ↓reduceIte]
    have harg_gt : (1 / 2 : ℝ) < δ * Real.log 2 := by
      rw [log_four_eq, div_lt_iff₀ (by positivity)] at hgt; linarith
    have hlog_ge : -Real.log 2 ≤ Real.log (δ * Real.log 2) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hfrac : (1 + Real.log (δ * Real.log 2)) / Real.log 2 ≥ 0 := by
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      exact div_nonneg (by linarith) hlog2.le
    linarith

private lemma transitionFactor_pos {y δ : ℝ} (hy : Real.exp 1 < y) :
    0 < transitionFactor y δ := by
  have hlogy : 1 < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos 1) hy
    rwa [Real.log_exp] at this
  have hL : 0 < Real.log (Real.log y) := Real.log_pos hlogy
  rw [transitionFactor_def]; split_ifs
  · exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  · have hmax : 0 < max ((δ - 1 / Real.log 4) ^ 2) (1 / Real.log (Real.log y)) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    positivity

private lemma transitionFactor_ge_inv_rpow {y δ : ℝ} (hy : Real.exp (Real.exp 1) < y)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 / (Real.log (Real.log y)) ^ ((3 : ℝ) / 2) ≤ transitionFactor y δ := by
  have hlogy : Real.exp 1 < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos _) hy
    rwa [Real.log_exp] at this
  have hL : 1 < Real.log (Real.log y) := by
    have := Real.log_lt_log (Real.exp_pos 1) hlogy
    rwa [Real.log_exp] at this
  set L := Real.log (Real.log y)
  rw [transitionFactor_def]; split_ifs with h
  · refine le_trans ?_ (le_max_right _ _)
    rw [Real.sqrt_eq_rpow]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num))
  · have hsq_le : (δ - 1 / Real.log 4) ^ 2 ≤ 1 := by
      have hc0 : 0 < 1 / Real.log 4 := div_pos one_pos (Real.log_pos (by norm_num))
      have hsub : 0 ≤ δ - 1 / Real.log 4 := by linarith
      have hsub1 : δ - 1 / Real.log 4 ≤ 1 := by linarith
      nlinarith
    have hinv_le : 1 / L ≤ 1 := div_le_one_of_le₀ hL.le (by linarith)
    have hmax_le : max ((δ - 1 / Real.log 4) ^ 2) (1 / L) ≤ 1 := max_le hsq_le hinv_le
    have hmax_pos : 0 < max ((δ - 1 / Real.log 4) ^ 2) (1 / L) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    exact one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left hmax_le (by positivity)).trans_eq (mul_one _))

private lemma transitionFactor_le_inv_sqrt {y δ : ℝ} (hy : Real.exp 1 < y)
    (hδ : 1 / Real.log 4 ≤ δ) :
    transitionFactor y δ ≤ 1 / Real.sqrt (Real.log (Real.log y)) := by
  have hlogy : 1 < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos 1) hy
    rwa [Real.log_exp] at this
  have hL : 0 < Real.log (Real.log y) := Real.log_pos hlogy
  set L := Real.log (Real.log y)
  rw [transitionFactor_def]; split_ifs with h
  · have heq : δ = 1 / Real.log 4 := le_antisymm h hδ
    rw [heq, sub_self, max_eq_right (by positivity)]
  · have hden : Real.sqrt L ≤ L ^ ((3 : ℝ) / 2) * max ((δ - 1 / Real.log 4) ^ 2) (1 / L) := by
      calc Real.sqrt L
          = L ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow L
        _ = L ^ ((3 : ℝ) / 2) * (1 / L) := by
            rw [mul_one_div, ← Real.rpow_sub_one hL.ne']; congr 1; norm_num
        _ ≤ L ^ ((3 : ℝ) / 2) * max ((δ - 1 / Real.log 4) ^ 2) (1 / L) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL) hden

private lemma transitionFactor_comparable {y₁ y₂ δ : ℝ} (hy₁ : Real.exp 1 < y₁)
    (hL_le : Real.log (Real.log y₁) ≤ Real.log (Real.log y₂))
    (hL_hi : Real.log (Real.log y₂) ≤ 2 * Real.log (Real.log y₁)) :
    transitionFactor y₂ δ ≤ transitionFactor y₁ δ ∧
      transitionFactor y₁ δ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * transitionFactor y₂ δ := by
  have hlogy₁ : 1 < Real.log y₁ := by
    have := Real.log_lt_log (Real.exp_pos 1) hy₁
    rwa [Real.log_exp] at this
  set L₁ := Real.log (Real.log y₁)
  set L₂ := Real.log (Real.log y₂)
  have hL₁ : 0 < L₁ := Real.log_pos hlogy₁
  have hL₂ : 0 < L₂ := lt_of_lt_of_le hL₁ hL_le
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow one_le_two (by norm_num)
  have hsqrt2_le : Real.sqrt 2 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [transitionFactor_def, transitionFactor_def]
  split_ifs with h
  · have hsub_nn : 0 ≤ 1 / Real.log 4 - δ := by linarith
    constructor
    · exact max_le_max_left _ (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL₁)
        (Real.sqrt_le_sqrt hL_le))
    · rw [mul_max_of_nonneg _ _ (by positivity)]
      refine max_le_max (le_mul_of_one_le_left hsub_nn h2pow_ge1) ?_
      have hsq : Real.sqrt L₂ ≤ Real.sqrt 2 * Real.sqrt L₁ := by
        rw [← Real.sqrt_mul two_pos.le]; exact Real.sqrt_le_sqrt hL_hi
      have h1 : 1 / Real.sqrt L₁ ≤ Real.sqrt 2 * (1 / Real.sqrt L₂) := by
        rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hL₁) (Real.sqrt_pos.mpr hL₂)]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hsqrt2_le (by positivity))
  · set a := (δ - 1 / Real.log 4) ^ 2
    have ha_nn : 0 ≤ a := sq_nonneg _
    have hrew : ∀ L : ℝ, 0 < L →
        L ^ ((3 : ℝ) / 2) * max a (1 / L) = max (a * L ^ ((3 : ℝ) / 2)) (L ^ ((1 : ℝ) / 2)) := by
      intro L hL
      rw [mul_max_of_nonneg _ _ (by positivity), mul_comm (L ^ ((3 : ℝ) / 2)) a,
        mul_one_div, ← Real.rpow_sub_one hL.ne']
      congr 2; norm_num
    rw [hrew L₁ hL₁, hrew L₂ hL₂]
    have hden₁_pos : 0 < max (a * L₁ ^ ((3 : ℝ) / 2)) (L₁ ^ ((1 : ℝ) / 2)) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hden₂_pos : 0 < max (a * L₂ ^ ((3 : ℝ) / 2)) (L₂ ^ ((1 : ℝ) / 2)) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    constructor
    · exact one_div_le_one_div_of_le hden₁_pos (max_le_max
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL₁.le hL_le (by norm_num)) ha_nn)
        (Real.rpow_le_rpow hL₁.le hL_le (by norm_num)))
    · rw [mul_one_div, div_le_div_iff₀ hden₁_pos hden₂_pos, one_mul,
        mul_max_of_nonneg _ _ (by positivity)]
      refine max_le_max ?_ ?_
      · calc a * L₂ ^ ((3 : ℝ) / 2)
            ≤ a * (2 * L₁) ^ ((3 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL₂.le hL_hi (by norm_num)) ha_nn
          _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * (a * L₁ ^ ((3 : ℝ) / 2)) := by
              rw [Real.mul_rpow two_pos.le hL₁.le]; ring
      · calc L₂ ^ ((1 : ℝ) / 2)
            ≤ (2 * L₁) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hL₂.le hL_hi (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * L₁ ^ ((1 : ℝ) / 2) :=
              Real.mul_rpow two_pos.le hL₁.le
          _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * L₁ ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)) (by positivity)

/-! ### Proposition 1.4 and Theorem 1.2 -/

private lemma sq_le_of_le_sqrt {x y : ℝ} (hy_pos : 0 < y) (hy_sq : y ≤ Real.sqrt x) :
    y ^ 2 ≤ x := by
  have hx0 : 0 ≤ x := by
    by_contra hneg; push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hy_sq; linarith
  have hsq := pow_le_pow_left₀ hy_pos.le hy_sq 2
  rwa [Real.sq_sqrt hx0] at hsq

/-- **Upper Bound of Proposition 1.4**: combining Section 4
(`exists_divisorCountIn_upper_propinquity` and `exists_sum_smoothSquarefree_divisorPropinquity_le`)
yields the upper bound on `H_Q(x, y, 2y)` in terms of the weighted Poisson sum. -/
theorem exists_divisorCountIn_upper_poisson {c κ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {x y : ℝ}, y₀ < y → y ≤ Real.sqrt x →
          (divisorCountIn Q x y (2 * y) : ℝ) ≤
            C * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
              poissonWeightedSum (poissonParam δ y) (thresholdIdx y) := by
  obtain ⟨y₁, C₁, hy₁, hC₁, hred⟩ := exists_divisorCountIn_upper_propinquity hc0 hc1 hκ
  obtain ⟨y₂, C₂, _, hC₂, hsimp⟩ := exists_sum_smoothSquarefree_divisorPropinquity_le hc0 hc1 hκ
  refine ⟨max y₁ y₂, C₁ * C₂, hy₁.trans_le (le_max_left _ _), mul_pos hC₁ hC₂,
    fun {Q δ} hQ hcδ {x y} hy hy_sq ↦ ?_⟩
  have hy_gt1 : y₁ < y := (le_max_left _ _).trans_lt hy
  have hy_gt2 : y₂ < y := (le_max_right _ _).trans_lt hy
  have hy_ee : Real.exp (Real.exp 1) < y := hy₁.trans hy_gt1
  have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy_ee
  have hy1 : 1 < y := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    ((Real.add_one_le_exp (Real.exp 1)).trans hy_ee.le)
  have hx_ge : y ^ 2 ≤ x := sq_le_of_le_sqrt hy_pos hy_sq
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith)
  have hpref_nn : 0 ≤ C₁ * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) := by
    have hx_pos : 0 < x := by nlinarith
    positivity
  calc (divisorCountIn Q x y (2 * y) : ℝ)
      ≤ C₁ * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
          ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
              (smoothSquarefreeFinset (2 * y)),
            divisorPropinquity a / (a : ℝ) := hred hQ hcδ hy_gt1 hy_sq
    _ ≤ C₁ * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
          (C₂ * poissonWeightedSum (poissonParam δ y) (thresholdIdx y)) :=
        mul_le_mul_of_nonneg_left (hsimp hQ hcδ hy_gt2) hpref_nn
    _ = (C₁ * C₂) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
          poissonWeightedSum (poissonParam δ y) (thresholdIdx y) := by ring

/-- **Proposition 1.4**: uniformly for `c ∈ (0, 1/10]`, `κ ≥ 2`, prime sets
`Q` satisfying `HasPrimeDensity Q δ κ` with `δ ≥ c`, and `y₀ < y ≤ √x`,
`H_Q(x, y, 2y) ≍_{c,κ} (x / ((log x)^{1-δ} (log y)^{1+δ})) · poissonWeightedSum λ v`. -/
theorem divisorCountIn_poisson_asymp {c κ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {x y : ℝ}, y₀ < y → y ≤ Real.sqrt x →
          let main := (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
            poissonWeightedSum (poissonParam δ y) (thresholdIdx y)
          C₁ * main ≤ (divisorCountIn Q x y (2 * y) : ℝ) ∧
            (divisorCountIn Q x y (2 * y) : ℝ) ≤ C₂ * main := by
  obtain ⟨y₁, C₁, hy₁, hC₁, hlo⟩ := exists_divisorCountIn_lower_poisson hc0 hc1 hκ
  obtain ⟨y₂, C₂, _, hC₂, hhi⟩ := exists_divisorCountIn_upper_poisson hc0 hc1 hκ
  refine ⟨max y₁ y₂, C₁, C₂, hy₁.trans_le (le_max_left _ _), hC₁, hC₂,
    fun {Q δ} hQ hcδ {x y} hy hy_sq ↦ ?_⟩
  have hy_gt1 : y₁ < y := (le_max_left _ _).trans_lt hy
  have hy_gt2 : y₂ < y := (le_max_right _ _).trans_lt hy
  exact ⟨(by ring : C₁ * _ = _).trans_le (hlo hQ hcδ hy_gt1 hy_sq),
    (hhi hQ hcδ hy_gt2 hy_sq).trans_eq (by ring)⟩

/-- **Theorem 1.2**: let `c ∈ (0, 1/10]` and `κ ≥ 2`. There exists
`y₀ = y₀(c, κ)` such that uniformly over all prime sets `Q` satisfying `HasPrimeDensity Q δ κ` with
`δ ≥ c` and all `y₀ ≤ y ≤ √x`,
`H_Q(x, y, 2y) ≍_{c,κ} (x / (log x)^{1-δ}) · (1 / (log y)^{G(δ)}) · E(y; δ)`. -/
theorem divisorCountIn_asymp {c κ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {x y : ℝ}, y₀ ≤ y → y ≤ Real.sqrt x →
          let main := (x / (Real.log x) ^ (1 - δ)) *
            (1 / (Real.log y) ^ (transitionExp δ)) * transitionFactor y δ
          C₁ * main ≤ (divisorCountIn Q x y (2 * y) : ℝ) ∧
            (divisorCountIn Q x y (2 * y) : ℝ) ≤ C₂ * main := by
  obtain ⟨y₁, A₁, B₁, hy₁, hA₁, hB₁, hprop14⟩ := divisorCountIn_poisson_asymp hc0 hc1 hκ
  obtain ⟨y₂, A₂, B₂, _, hA₂, hB₂, hprop15⟩ := poissonWeightedSum_transition_asymp hc0
  refine ⟨max y₁ y₂ + 1, A₁ * A₂, B₁ * B₂,
    hy₁.trans (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)),
    mul_pos hA₁ hA₂, mul_pos hB₁ hB₂, fun {Q δ} hQ hcδ {x y} hy hy_sq ↦ ?_⟩
  have hy_gt1 : y₁ < y := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (lt_add_one _) hy)
  have hy_gt2 : y₂ < y := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (lt_add_one _) hy)
  have hy_ee : Real.exp (Real.exp 1) < y := hy₁.trans hy_gt1
  have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy_ee
  have hy1 : 1 < y := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    ((Real.add_one_le_exp (Real.exp 1)).trans hy_ee.le)
  have hx_ge : y ^ 2 ≤ x := sq_le_of_le_sqrt hy_pos hy_sq
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith)
  have hx_pos : 0 < x := by nlinarith
  have ⟨h14_lo, h14_hi⟩ := hprop14 hQ hcδ hy_gt1 hy_sq
  have ⟨h15_lo, h15_hi⟩ := hprop15 hy_gt2 hcδ hQ.2.2.1
  have hident :
      (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
        ((Real.log y) ^ (1 + δ - transitionExp δ) * transitionFactor y δ) =
      (x / (Real.log x) ^ (1 - δ)) *
        (1 / (Real.log y) ^ (transitionExp δ)) * transitionFactor y δ := by
    rw [Real.rpow_sub hlogy_pos]
    field_simp [(Real.rpow_pos_of_pos hlogy_pos (1 + δ)).ne',
      (Real.rpow_pos_of_pos hlogy_pos (transitionExp δ)).ne']
  have hpref_nn : 0 ≤ x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ)) := by positivity
  constructor
  · calc (A₁ * A₂) * ((x / (Real.log x) ^ (1 - δ)) *
            (1 / (Real.log y) ^ (transitionExp δ)) * transitionFactor y δ)
        = A₁ * ((x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
            (A₂ * ((Real.log y) ^ (1 + δ - transitionExp δ) * transitionFactor y δ))) := by
          rw [← hident]; ring
      _ ≤ A₁ * ((x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
            poissonWeightedSum (poissonParam δ y) (thresholdIdx y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h15_lo hpref_nn) hA₁.le
      _ ≤ (divisorCountIn Q x y (2 * y) : ℝ) := h14_lo
  · calc (divisorCountIn Q x y (2 * y) : ℝ)
        ≤ B₁ * ((x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
            poissonWeightedSum (poissonParam δ y) (thresholdIdx y)) := h14_hi
      _ ≤ B₁ * ((x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
            (B₂ * ((Real.log y) ^ (1 + δ - transitionExp δ) * transitionFactor y δ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h15_hi hpref_nn) hB₁.le
      _ = (B₁ * B₂) * ((x / (Real.log x) ^ (1 - δ)) *
            (1 / (Real.log y) ^ (transitionExp δ)) * transitionFactor y δ) := by
          rw [← hident]; ring

/-! ### Equation (1.4): Relating `A_Q(N)` to `H_Q` -/

private lemma finite_multTableSet (Q : Set ℕ) (N : ℝ) :
    Set.Finite {m : ℕ | ∃ a b : ℕ, a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N ∧
      b ∈ restrictedInts Q ∧ (b : ℝ) ≤ N ∧ m = a * b} := by
  refine (Finset.finite_toSet (Finset.Icc 0 ⌊max 0 N ^ 2⌋₊)).subset ?_
  rintro m ⟨a, b, haQ, haN, hbQ, hbN, rfl⟩
  rw [Finset.mem_coe, Finset.mem_Icc]
  refine ⟨Nat.zero_le _, Nat.le_floor ?_⟩
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have ha' : (a : ℝ) ≤ max 0 N := haN.trans (le_max_right _ _)
  have hb' : (b : ℝ) ≤ max 0 N := hbN.trans (le_max_right _ _)
  push_cast; nlinarith

private lemma finite_divisorCountSet (Q : Set ℕ) (x y z : ℝ) :
    Set.Finite {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ x ∧
      ∃ d : ℕ, d ∣ n ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ z} := by
  refine (Finset.finite_toSet (Finset.Icc 0 ⌊max 0 x⌋₊)).subset ?_
  rintro n ⟨_, hnx, _⟩
  rw [Finset.mem_coe, Finset.mem_Icc]
  exact ⟨Nat.zero_le _, Nat.le_floor (hnx.trans (le_max_right _ _))⟩

/-- **Equation (1.4), lower inequality**: `H_Q(N^2 / 4, N / 4, N / 2) ≤ A_Q(N)`. -/
theorem divisorCountIn_le_multTableCard (Q : Set ℕ) (N : ℝ) :
    divisorCountIn Q (N ^ 2 / 4) (N / 4) (N / 2) ≤ multTableCard Q N := by
  rw [divisorCountIn_def, multTableCard_def]
  refine Set.ncard_le_ncard ?_ (finite_multTableSet Q N)
  rintro n ⟨hnQ, hnx, d, ⟨b, rfl⟩, hd_lo, hd_hi⟩
  have hdQ : d ∈ restrictedInts Q := mem_restrictedInts_of_dvd (dvd_mul_right d b) hnQ
  have hbQ : b ∈ restrictedInts Q := mem_restrictedInts_of_dvd (dvd_mul_left b d) hnQ
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hdQ.1
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hbQ.1
  have hN_pos : 0 < N := by linarith
  have hbN : (b : ℝ) ≤ N := by
    by_contra hlt; push Not at hlt
    have hmul : N ^ 2 / 4 < (d : ℝ) * (b : ℝ) := by nlinarith
    have hcast : ((d * b : ℕ) : ℝ) = (d : ℝ) * (b : ℝ) := Nat.cast_mul d b
    linarith
  exact ⟨d, b, hdQ, by linarith, hbQ, hbN, rfl⟩

/-- Finite-range version of the upper inequality of **Equation (1.4)**: for any `K` with
`N < 2 ^ K`, `A_Q(N) ≤ ∑_{k < K} H_Q(N^2 / 2^k, N / 2^{k+1}, N / 2^k)`. -/
theorem multTableCard_le_sum_divisorCountIn (Q : Set ℕ) {N : ℝ} {K : ℕ}
    (hK : N < (2 : ℝ) ^ K) :
    multTableCard Q N ≤
      ∑ k ∈ Finset.range K,
        divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1)) (N / (2 : ℝ) ^ k) := by
  classical
  let S : ℕ → Set ℕ := fun k ↦
    {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ N ^ 2 / (2 : ℝ) ^ k ∧
      ∃ d : ℕ, d ∣ n ∧ N / (2 : ℝ) ^ (k + 1) < (d : ℝ) ∧ (d : ℝ) ≤ N / (2 : ℝ) ^ k}
  have hfin : ∀ k, (S k).Finite := fun k ↦ finite_divisorCountSet Q _ _ _
  have hsub : {m : ℕ | ∃ a b : ℕ, a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N ∧
      b ∈ restrictedInts Q ∧ (b : ℝ) ≤ N ∧ m = a * b} ⊆ ⋃ k ∈ Finset.range K, S k := by
    rintro m ⟨a, b, haQ, haN, hbQ, hbN, rfl⟩
    -- Pick the smaller factor `d = min a b` and complementary factor `e = max a b`.
    have hde : ∃ d e : ℕ, d ∈ restrictedInts Q ∧ e ∈ restrictedInts Q ∧
        (d : ℝ) ≤ N ∧ (e : ℝ) ≤ N ∧ d * e = a * b :=
      ⟨a, b, haQ, hbQ, haN, hbN, rfl⟩
    rcases hde with ⟨d, e, hdQ, heQ, hdN, heN, hmul⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hdQ.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hN_ge1 : 1 ≤ N := hd1.trans hdN
    have hratio_ge1 : 1 ≤ N / (d : ℝ) := (one_le_div hd_pos).mpr hdN
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let k : ℕ := ⌊Real.log (N / (d : ℝ)) / Real.log 2⌋₊
    have hk_le : (k : ℝ) ≤ Real.log (N / (d : ℝ)) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le)
    have hk_lt : Real.log (N / (d : ℝ)) / Real.log 2 < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2k_le : (2 : ℝ) ^ k ≤ N / (d : ℝ) := by
      have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (N / (d : ℝ)) :=
        (le_div_iff₀ hlog2_pos).mp hk_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos (by linarith) hd_pos),
        show Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k by
          rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]] at h2
      exact h2
    have h2k1_gt : N / (d : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have h1 : Real.log (N / (d : ℝ)) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast; exact (div_lt_iff₀ hlog2_pos).mp hk_lt
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (div_pos (by linarith) hd_pos),
        show Real.exp (((k + 1 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (k + 1) by
          rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]] at h2
      exact h2
    have hk_lt_K : k < K := by
      have h2k_lt : (2 : ℝ) ^ k < (2 : ℝ) ^ K := by
        calc (2 : ℝ) ^ k ≤ N / (d : ℝ) := h2k_le
          _ ≤ N := div_le_self (by linarith) hd1
          _ < (2 : ℝ) ^ K := hK
      by_contra hge; push Not at hge
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
      linarith
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt_K, ?_⟩
    have hd_hi : (d : ℝ) ≤ N / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hd_pos).mp h2k_le; linarith
    have hd_lo : N / (2 : ℝ) ^ (k + 1) < (d : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hd_pos).mp h2k1_gt; linarith
    refine ⟨mul_mem_restrictedInts haQ hbQ, ?_, d, hmul ▸ dvd_mul_right d e, hd_lo, hd_hi⟩
    calc ((a * b : ℕ) : ℝ) = ((d * e : ℕ) : ℝ) := by rw [hmul]
      _ = (d : ℝ) * (e : ℝ) := Nat.cast_mul d e
      _ ≤ (N / (2 : ℝ) ^ k) * N := mul_le_mul hd_hi heN (Nat.cast_nonneg e) (by positivity)
      _ = N ^ 2 / (2 : ℝ) ^ k := by ring
  have hfin_u : (⋃ k ∈ Finset.range K, S k).Finite :=
    (Finset.finite_toSet _).biUnion fun k _ ↦ hfin k
  rw [multTableCard_def]
  calc Set.ncard {m : ℕ | ∃ a b : ℕ, a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N ∧
          b ∈ restrictedInts Q ∧ (b : ℝ) ≤ N ∧ m = a * b}
      ≤ Set.ncard (⋃ k ∈ Finset.range K, S k) := Set.ncard_le_ncard hsub hfin_u
    _ ≤ ∑ k ∈ Finset.range K, Set.ncard (S k) := by
        induction Finset.range K using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.sum_insert hj]
          have hunion : (⋃ k ∈ insert j s, S k) = S j ∪ ⋃ k ∈ s, S k := by
            ext x; simp
          rw [hunion]
          exact (Set.ncard_union_le (S j) (⋃ k ∈ s, S k)).trans (Nat.add_le_add_left ih _)
    _ = ∑ k ∈ Finset.range K,
          divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1)) (N / (2 : ℝ) ^ k) := by
        refine Finset.sum_congr rfl fun k _ ↦ (divisorCountIn_def _ _ _ _).symm

/-- **Equation (1.4), upper inequality** (infinite-series form):
`A_Q(N) ≤ ∑'_{k ≥ 0} H_Q(N^2 / 2^k, N / 2^{k+1}, N / 2^k)`. -/
theorem multTableCard_le_tsum_divisorCountIn (Q : Set ℕ) (N : ℝ) :
    (multTableCard Q N : ℝ) ≤
      ∑' k : ℕ,
        (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1)) (N / (2 : ℝ) ^ k) : ℝ) := by
  let K : ℕ := ⌊max 0 N⌋₊ + 1
  have hK : N < (2 : ℝ) ^ K := by
    have h1 : N < (K : ℝ) := by
      dsimp only [K]; push_cast
      exact (le_max_right 0 N).trans_lt (Nat.lt_floor_add_one (max 0 N))
    have h2 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    linarith
  have hzero : ∀ k : ℕ, k ∉ Finset.range K →
      (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1)) (N / (2 : ℝ) ^ k) : ℝ) =
        0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have h2k : N < (2 : ℝ) ^ k :=
      hK.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    have hdiv_lt : N / (2 : ℝ) ^ k < 1 := (div_lt_one (by positivity)).mpr h2k
    have hempty : {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ N ^ 2 / (2 : ℝ) ^ k ∧
        ∃ d : ℕ, d ∣ n ∧ N / (2 : ℝ) ^ (k + 1) < (d : ℝ) ∧ (d : ℝ) ≤ N / (2 : ℝ) ^ k} = ∅ := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hnQ _ d hdn _ hd_hi
      have hdQ := mem_restrictedInts_of_dvd hdn hnQ
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hdQ.1
      linarith
    rw [divisorCountIn_def, hempty, Set.ncard_empty, Nat.cast_zero]
  rw [tsum_eq_sum hzero]
  exact_mod_cast multTableCard_le_sum_divisorCountIn Q hK

/-- Elementary cardinality upper bound `A_Q(N) ≤ |S_Q(N)|^2`. -/
theorem multTableCard_le_restrictedIntsCount_sq (Q : Set ℕ) (N : ℝ) :
    multTableCard Q N ≤ (restrictedIntsCount Q N) ^ 2 := by
  classical
  let A : Set ℕ := {a : ℕ | a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N}
  have hAfin : A.Finite := by
    refine (Finset.finite_toSet (Finset.Icc 0 ⌊max 0 N⌋₊)).subset ?_
    rintro a ⟨_, haN⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Nat.zero_le _, Nat.le_floor (haN.trans (le_max_right _ _))⟩
  have heq : {m : ℕ | ∃ a b : ℕ, a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N ∧
      b ∈ restrictedInts Q ∧ (b : ℝ) ≤ N ∧ m = a * b} =
      (fun p : ℕ × ℕ ↦ p.1 * p.2) '' (A ×ˢ A) := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists, A]
    constructor
    · rintro ⟨a, b, haQ, haN, hbQ, hbN, rfl⟩; exact ⟨a, b, ⟨⟨haQ, haN⟩, ⟨hbQ, hbN⟩⟩, rfl⟩
    · rintro ⟨a, b, ⟨⟨haQ, haN⟩, ⟨hbQ, hbN⟩⟩, rfl⟩; exact ⟨a, b, haQ, haN, hbQ, hbN, rfl⟩
  rw [multTableCard_def, restrictedIntsCount_def, heq, sq]
  calc Set.ncard ((fun p : ℕ × ℕ ↦ p.1 * p.2) '' (A ×ˢ A))
      ≤ Set.ncard (A ×ˢ A) := Set.ncard_image_le (hAfin.prod hAfin)
    _ = Set.ncard A * Set.ncard A := Set.ncard_prod

/-! ### Corollary 1.3 and Equation (1.5) -/

private lemma divisorCountIn_le_floor_x (Q : Set ℕ) {x y z : ℝ} (hx : 0 ≤ x) :
    (divisorCountIn Q x y z : ℝ) ≤ x := by
  have hsub : {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ x ∧
      ∃ d : ℕ, d ∣ n ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ z} ⊆ ↑(Finset.Icc 1 ⌊x⌋₊) := by
    rintro n ⟨hnQ, hnx, _⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hnQ.1, Nat.le_floor hnx⟩
  have hcard : divisorCountIn Q x y z ≤ ⌊x⌋₊ := by
    rw [divisorCountIn_def]
    calc Set.ncard _ ≤ Set.ncard (↑(Finset.Icc 1 ⌊x⌋₊) : Set ℕ) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc 1 ⌊x⌋₊).card := Set.ncard_coe_finset _
      _ = ⌊x⌋₊ := by simp
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx)

private lemma geom_half_sum_range_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [this, pow_zero]; linarith

private lemma four_mul_log_sq_mul_log_log_rpow_le_sqrt {N : ℝ}
    (hN : Real.exp (Real.exp 16) < N) :
    4 * (Real.log N) ^ 2 * (Real.log (Real.log N)) ^ ((3 : ℝ) / 2) ≤ Real.sqrt N := by
  have hN_pos : 0 < N := lt_trans (Real.exp_pos _) hN
  have hlogN_ge : Real.exp 16 < Real.log N := by
    have := Real.log_lt_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log N := lt_trans (Real.exp_pos _) hlogN_ge
  have hL_ge : 16 < Real.log (Real.log N) := by
    have := Real.log_lt_log (Real.exp_pos _) hlogN_ge
    rwa [Real.log_exp] at this
  have hlogN_ge1 : 1 ≤ Real.log N := by
    linarith [Real.add_one_le_exp (16 : ℝ)]
  have hLL_le_log : Real.log (Real.log N) ≤ Real.log N :=
    (Real.log_le_sub_one_of_pos hlogN_pos).trans (by linarith)
  have hLL32_le : (Real.log (Real.log N)) ^ ((3 : ℝ) / 2) ≤ (Real.log N) ^ 2 := by
    calc (Real.log (Real.log N)) ^ ((3 : ℝ) / 2)
        ≤ (Real.log N) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by linarith) hLL_le_log (by norm_num)
      _ ≤ (Real.log N) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (by norm_num)
      _ = (Real.log N) ^ 2 := Real.rpow_two _
  have hexp_ge : (Real.log N / 2) ^ 5 / 120 ≤ Real.exp (Real.log N / 2) := by
    have h1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log N / 2) 6
    have h2 : (Real.log N / 2) ^ 5 / ((5 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 6, (Real.log N / 2) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (Real.log N / 2) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num : 5 < 6))
    have hf5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hf5] at h2; exact h2.trans h1
  have hexp_half : Real.exp (Real.log N / 2) = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos]; ring_nf
  have hlogN_huge : (16000 : ℝ) < Real.log N := by
    have he4 : (20 : ℝ) < Real.exp 4 := by
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
      norm_num at h2; linarith
    have he16 : (20 : ℝ) ^ 4 < Real.exp 16 := by
      rw [show (16 : ℝ) = (4 : ℕ) * (4 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he4 (by norm_num) (by norm_num)
    linarith
  have hpoly : 4 * (Real.log N) ^ 4 ≤ (Real.log N / 2) ^ 5 / 120 := by
    have hrew : (Real.log N / 2) ^ 5 / 120 = (Real.log N / 3840) * (Real.log N) ^ 4 := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlog4_le : 4 * (Real.log N) ^ 4 ≤ Real.sqrt N :=
    hpoly.trans (hexp_ge.trans_eq hexp_half)
  have hstep := mul_le_mul_of_nonneg_left hLL32_le (by positivity : 0 ≤ 4 * (Real.log N) ^ 2)
  exact (hstep.trans_eq (by ring)).trans hlog4_le

private lemma multTableCard_upper_main_term_le {Q : Set ℕ} {δ y₁ B₁ N : ℝ} {k : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hy₁_pos : 0 < y₁) (hB₁ : 0 < B₁)
    (hN_y1sq : y₁ ^ 2 < N) (hN_exp : Real.exp (Real.exp 16) < N)
    (hy_ge_sqrt : Real.sqrt N ≤ N / (2 : ℝ) ^ (k + 1))
    (hthm : ∀ {x y : ℝ}, y₁ ≤ y → y ≤ Real.sqrt x →
      (divisorCountIn Q x y (2 * y) : ℝ) ≤
        B₁ * ((x / (Real.log x) ^ (1 - δ)) *
          (1 / (Real.log y) ^ (transitionExp δ)) * transitionFactor y δ)) :
    (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1)) (N / (2 : ℝ) ^ k) : ℝ) ≤
      (1 / 2 : ℝ) ^ k *
        ((8 * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2)) *
          ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ)) := by
  have hN_pos : 0 < N := lt_trans (Real.exp_pos _) hN_exp
  have hlogN_ge : Real.exp 16 < Real.log N := by
    have := Real.log_lt_log (Real.exp_pos _) hN_exp
    rwa [Real.log_exp] at this
  have hL_ge : 16 < Real.log (Real.log N) := by
    have := Real.log_lt_log (Real.exp_pos _) hlogN_ge
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log N := lt_trans (Real.exp_pos _) hlogN_ge
  have hlogN_ge16 : 16 < Real.log N :=
    lt_trans (by linarith [Real.add_one_le_exp (16 : ℝ)]) hlogN_ge
  have ⟨hG0, hG1⟩ := transitionExp_bounds hδ0 hδ1
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set xk := N ^ 2 / (2 : ℝ) ^ k
  set yk := N / (2 : ℝ) ^ (k + 1)
  have h2yk : 2 * yk = N / (2 : ℝ) ^ k := by dsimp only [yk]; rw [pow_succ]; ring
  have hyk_ge_y1 : y₁ ≤ yk := by
    have h1 := Real.sqrt_le_sqrt hN_y1sq.le
    rw [Real.sqrt_sq hy₁_pos.le] at h1
    exact h1.trans hy_ge_sqrt
  have hyk_le_sqx : yk ≤ Real.sqrt xk := by
    have hsq : yk ^ 2 ≤ xk := by
      dsimp only [xk, yk]
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by
        calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ k)
          _ = (2 : ℝ) ^ (k + 1) * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ one_le_two) (by positivity)
          _ = ((2 : ℝ) ^ (k + 1)) ^ 2 := (sq _).symm
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg N)
    calc yk = Real.sqrt (yk ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt xk := Real.sqrt_le_sqrt hsq
  have h12 := hthm hyk_ge_y1 hyk_le_sqx
  rw [h2yk] at h12
  have h2k_le_sqrt : (2 : ℝ) ^ k ≤ Real.sqrt N := by
    have h1 : Real.sqrt N * (2 : ℝ) ^ (k + 1) ≤ N :=
      (le_div_iff₀ (by positivity)).mp hy_ge_sqrt
    have h2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
    have h2kp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h3 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith
    nlinarith [Real.sqrt_pos.mpr hN_pos]
  have hxk_ge : N ≤ xk := by
    dsimp only [xk]; rw [le_div_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ N := by
      have ha := Real.add_one_le_exp (16 : ℝ)
      have hb := Real.add_one_le_exp (Real.exp 16)
      linarith
    have h2k_le_N : (2 : ℝ) ^ k ≤ N :=
      h2k_le_sqrt.trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
    rw [sq]; exact mul_le_mul_of_nonneg_left h2k_le_N hN_pos.le
  have hlogxk_ge : Real.log N ≤ Real.log xk := Real.log_le_log hN_pos hxk_ge
  have hyk_le_N : yk ≤ N := div_le_self hN_pos.le (one_le_pow₀ (by norm_num))
  have hlogyk_ge : Real.log N / 2 ≤ Real.log yk := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hN_pos) hy_ge_sqrt
    rwa [Real.log_sqrt hN_pos.le] at h1
  have hlogyk_le : Real.log yk ≤ Real.log N := Real.log_le_log (by positivity) hyk_le_N
  have hlogyk_pos : 0 < Real.log yk := by linarith
  have hyk_gt_e : Real.exp 1 < yk := by
    have := Real.exp_lt_exp.mpr (show 1 < Real.log yk by linarith)
    rwa [Real.exp_log (by positivity)] at this
  have hLL_le : Real.log (Real.log yk) ≤ Real.log (Real.log N) :=
    Real.log_le_log hlogyk_pos hlogyk_le
  have hLL_hi : Real.log (Real.log N) ≤ 2 * Real.log (Real.log yk) := by
    have h1 := Real.log_le_log (by positivity) hlogyk_ge
    rw [Real.log_div hlogN_pos.ne' (by norm_num)] at h1; linarith
  have hE_le : transitionFactor yk δ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * transitionFactor N δ :=
    (transitionFactor_comparable hyk_gt_e hLL_le hLL_hi).2
  have hpowx_ge : (Real.log N) ^ (1 - δ) ≤ (Real.log xk) ^ (1 - δ) :=
    Real.rpow_le_rpow hlogN_pos.le hlogxk_ge (by linarith)
  have hpowy_ge : (Real.log N) ^ (transitionExp δ) / 2 ≤ (Real.log yk) ^ (transitionExp δ) := by
    calc (Real.log N) ^ (transitionExp δ) / 2
        ≤ (Real.log N) ^ (transitionExp δ) / (2 : ℝ) ^ (transitionExp δ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            ((Real.rpow_le_rpow_of_exponent_le one_le_two hG1).trans_eq (Real.rpow_one 2))
      _ = (Real.log N / 2) ^ (transitionExp δ) := (Real.div_rpow hlogN_pos.le two_pos.le _).symm
      _ ≤ (Real.log yk) ^ (transitionExp δ) := Real.rpow_le_rpow (by positivity) hlogyk_ge hG0
  have hpow_comb :
      (Real.log N) ^ (1 - δ) * (Real.log N) ^ (transitionExp δ) =
        (Real.log N) ^ (transitionExp δ - δ + 1) := by
    rw [← Real.rpow_add hlogN_pos]; congr 1; ring
  have hdiv1 : xk / (Real.log xk) ^ (1 - δ) ≤ xk / (Real.log N) ^ (1 - δ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpowx_ge
  have hdiv2 : 1 / (Real.log yk) ^ (transitionExp δ) ≤ 2 / (Real.log N) ^ (transitionExp δ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hstep1 := mul_le_mul hdiv1 hdiv2 (by positivity) (by positivity)
  have hstep2 := mul_le_mul hstep1 hE_le (transitionFactor_pos hyk_gt_e).le (by positivity)
  have hstep3 := mul_le_mul_of_nonneg_left hstep2 hB₁.le
  refine h12.trans (hstep3.trans ?_)
  rw [← hpow_comb, show xk = (1 / 2 : ℝ) ^ k * N ^ 2 by dsimp only [xk]; rw [one_div_pow]; ring]
  have hE_pos : 0 < transitionFactor N δ :=
    transitionFactor_pos ((Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (16 : ℝ)])).trans
      hN_exp)
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ k * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2) *
      ((N ^ 2 / ((Real.log N) ^ (1 - δ) * (Real.log N) ^ (transitionExp δ))) *
        transitionFactor N δ) := by positivity
  calc B₁ * ((1 / 2 : ℝ) ^ k * N ^ 2 / (Real.log N) ^ (1 - δ) *
        (2 / (Real.log N) ^ (transitionExp δ)) *
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * transitionFactor N δ))
      = 2 * ((1 / 2 : ℝ) ^ k * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2) *
          ((N ^ 2 / ((Real.log N) ^ (1 - δ) * (Real.log N) ^ (transitionExp δ))) *
            transitionFactor N δ)) := by ring
    _ ≤ 8 * ((1 / 2 : ℝ) ^ k * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2) *
          ((N ^ 2 / ((Real.log N) ^ (1 - δ) * (Real.log N) ^ (transitionExp δ))) *
            transitionFactor N δ)) := by linarith
    _ = (1 / 2 : ℝ) ^ k *
          ((8 * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2)) *
            ((N ^ 2 / ((Real.log N) ^ (1 - δ) * (Real.log N) ^ (transitionExp δ))) *
              transitionFactor N δ)) := by ring

private lemma multTableCard_upper_tail_le {Q : Set ℕ} {δ N : ℝ} {K : ℕ}
    [DecidablePred fun k : ℕ ↦ Real.sqrt N ≤ N / (2 : ℝ) ^ (k + 1)]
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hN_exp : Real.exp (Real.exp 16) < N) :
    ∑ k ∈ (Finset.range K).filter (fun k ↦ ¬ (Real.sqrt N ≤ N / (2 : ℝ) ^ (k + 1))),
      (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1)) (N / (2 : ℝ) ^ k) : ℝ) ≤
      (N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ := by
  set Stail := (Finset.range K).filter (fun k ↦ ¬ (Real.sqrt N ≤ N / (2 : ℝ) ^ (k + 1)))
  have hN_pos : 0 < N := lt_trans (Real.exp_pos _) hN_exp
  have hlogN_ge : Real.exp 16 < Real.log N := by
    have := Real.log_lt_log (Real.exp_pos _) hN_exp
    rwa [Real.log_exp] at this
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hL_ge : 16 < Real.log (Real.log N) := by
    have := Real.log_lt_log (Real.exp_pos _) hlogN_ge
    rwa [Real.log_exp] at this
  have ⟨_, hG1⟩ := transitionExp_bounds hδ0 hδ1
  have hstail_le : ∑ k ∈ Stail,
        (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1))
          (N / (2 : ℝ) ^ k) : ℝ) ≤ 4 * N * Real.sqrt N := by
    by_cases hne : Stail.Nonempty
    · let k₀ : ℕ := Stail.min' hne
      have hk₀_lt : N / (2 : ℝ) ^ (k₀ + 1) < Real.sqrt N :=
        not_le.mp (Finset.mem_filter.mp (Finset.min'_mem Stail hne)).2
      have h2k₀_gt : Real.sqrt N / 2 < (2 : ℝ) ^ k₀ := by
        have h1 : N < Real.sqrt N * (2 : ℝ) ^ (k₀ + 1) :=
          (div_lt_iff₀ (by positivity)).mp hk₀_lt
        have h2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
        rw [pow_succ] at h1; nlinarith [Real.sqrt_pos.mpr hN_pos]
      have hinv_le : (1 / 2 : ℝ) ^ k₀ ≤ 2 / Real.sqrt N := by
        rw [one_div_pow, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hN_pos)]; linarith
      have hsum_shift : ∑ k ∈ Stail, (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ k₀ := by
        have hsub : Stail ⊆ (Finset.range K).image (fun j ↦ k₀ + j) := by
          intro k hk
          have hk_ge : k₀ ≤ k := Finset.min'_le Stail k hk
          have hk_lt : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          exact Finset.mem_image.mpr ⟨k - k₀, Finset.mem_range.mpr (by omega), by omega⟩
        calc ∑ k ∈ Stail, (1 / 2 : ℝ) ^ k
            ≤ ∑ k ∈ (Finset.range K).image (fun j ↦ k₀ + j), (1 / 2 : ℝ) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ ≤ ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (k₀ + j) :=
              Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
          _ = (1 / 2 : ℝ) ^ k₀ * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ pow_add _ _ _
          _ ≤ (1 / 2 : ℝ) ^ k₀ * 2 :=
              mul_le_mul_of_nonneg_left (geom_half_sum_range_le K) (by positivity)
          _ = 2 * (1 / 2 : ℝ) ^ k₀ := mul_comm _ _
      calc ∑ k ∈ Stail,
            (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1))
              (N / (2 : ℝ) ^ k) : ℝ)
          ≤ ∑ k ∈ Stail, N ^ 2 / (2 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ ↦ divisorCountIn_le_floor_x Q (by positivity)
        _ = N ^ 2 * ∑ k ∈ Stail, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [one_div_pow]; ring
        _ ≤ N ^ 2 * (2 * (1 / 2 : ℝ) ^ k₀) := mul_le_mul_of_nonneg_left hsum_shift (by positivity)
        _ ≤ N ^ 2 * (2 * (2 / Real.sqrt N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le two_pos.le) (by positivity)
        _ = 4 * N * Real.sqrt N := by
            have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
            field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
            nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hdom := four_mul_log_sq_mul_log_log_rpow_le_sqrt hN_exp
  have hpow_le : (Real.log N) ^ (transitionExp δ - δ + 1) ≤ (Real.log N) ^ 2 := by
    calc (Real.log N) ^ (transitionExp δ - δ + 1)
        ≤ (Real.log N) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (by linarith)
      _ = (Real.log N) ^ 2 := Real.rpow_two _
  have hE_ge := transitionFactor_ge_inv_rpow
    ((Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num))).trans hN_exp) hδ0 hδ1
  have hN_main : 4 * N * Real.sqrt N ≤
      N ^ 2 / ((Real.log N) ^ 2 * (Real.log (Real.log N)) ^ ((3 : ℝ) / 2)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
    calc 4 * N * Real.sqrt N * ((Real.log N) ^ 2 * (Real.log (Real.log N)) ^ ((3 : ℝ) / 2))
        = N * Real.sqrt N * (4 * (Real.log N) ^ 2 * (Real.log (Real.log N)) ^ ((3 : ℝ) / 2)) := by
          ring
      _ ≤ N * Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_left hdom (by positivity)
      _ = N ^ 2 := by rw [mul_assoc, hsq, sq]
  calc ∑ k ∈ Stail,
        (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1)) (N / (2 : ℝ) ^ k) : ℝ)
      ≤ 4 * N * Real.sqrt N := hstail_le
    _ ≤ N ^ 2 / ((Real.log N) ^ 2 * (Real.log (Real.log N)) ^ ((3 : ℝ) / 2)) := hN_main
    _ = (N ^ 2 / (Real.log N) ^ 2) * (1 / (Real.log (Real.log N)) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ (N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)
          hE_ge (by positivity) (by positivity)

/-- **Corollary 1.3**: uniformly for `c ∈ (0, 1/10]`, `κ ≥ 2`, prime sets `Q`
satisfying `HasPrimeDensity Q δ κ` with `δ ≥ c`, and `N > y₀`,
`A_Q(N) ≍_{c,κ} (N^2 / (log N)^{G(δ) - δ + 1}) · E(N; δ)`. -/
theorem multTableCard_asymp {c κ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {N : ℝ}, y₀ < N →
          let main := (N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ
          C₁ * main ≤ (multTableCard Q N : ℝ) ∧
            (multTableCard Q N : ℝ) ≤ C₂ * main := by
  obtain ⟨y₁, A₁, B₁, hy₁, hA₁, hB₁, hthm12⟩ := divisorCountIn_asymp hc0 hc1 hκ
  let y₀ : ℝ := max (max (4 * y₁) (y₁ ^ 2)) (Real.exp (Real.exp 16))
  have hy₀_gt : Real.exp (Real.exp 1) < y₀ :=
    (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num))).trans_le (le_max_right _ _)
  let C₁ : ℝ := A₁ / 8
  let C₂ : ℝ := 16 * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2) + 1
  refine ⟨y₀, C₁, C₂, hy₀_gt, by positivity, by positivity, fun {Q δ} hQ hcδ {N} hN ↦ ?_⟩
  have hN_gt_4y1 : 4 * y₁ < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN
  have hN_gt_y1sq : y₁ ^ 2 < N := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN
  have hN_gt_exp : Real.exp (Real.exp 16) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hN_pos : 0 < N := lt_trans (Real.exp_pos _) hN_gt_exp
  have hlogN_ge : Real.exp 16 < Real.log N := by
    have := Real.log_lt_log (Real.exp_pos _) hN_gt_exp
    rwa [Real.log_exp] at this
  have hL_ge : 16 < Real.log (Real.log N) := by
    have := Real.log_lt_log (Real.exp_pos _) hlogN_ge
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log N := lt_trans (Real.exp_pos _) hlogN_ge
  have hlogN_ge16 : 16 < Real.log N :=
    lt_trans (by linarith [Real.add_one_le_exp (16 : ℝ)]) hlogN_ge
  have hδ0 : 0 < δ := hQ.2.1
  have hδ1 : δ ≤ 1 := hQ.2.2.1
  have ⟨hG0, _⟩ := transitionExp_bounds hδ0 hδ1
  have hlog4_lt : Real.log 4 < 2 := by rw [log_four_eq]; linarith [Real.log_two_lt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE_pos : 0 < transitionFactor N δ :=
    transitionFactor_pos ((Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (16 : ℝ)])).trans
      hN_gt_exp)
  constructor
  · -- Lower bound via `H_Q(N^2 / 4, N / 4, N / 2) ≤ A_Q(N)`.
    have hy_ge : y₁ ≤ N / 4 := by linarith
    have hy_sq : N / 4 ≤ Real.sqrt (N ^ 2 / 4) := by
      rw [show N ^ 2 / 4 = (N / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]; linarith
    have hlo := (hthm12 hQ hcδ hy_ge hy_sq).1
    rw [show 2 * (N / 4) = N / 2 by ring] at hlo
    have hlogx_le : Real.log (N ^ 2 / 4) ≤ 2 * Real.log N := by
      calc Real.log (N ^ 2 / 4) ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
    have hlogx_pos : 0 < Real.log (N ^ 2 / 4) := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; linarith
    have hlogy_le : Real.log (N / 4) ≤ Real.log N :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogy_ge_half : Real.log N / 2 ≤ Real.log (N / 4) := by
      rw [Real.log_div hN_pos.ne' (by norm_num)]; linarith
    have hN4_gt_e : Real.exp 1 < N / 4 := by
      have := Real.exp_lt_exp.mpr (show 1 < Real.log (N / 4) by linarith)
      rwa [Real.exp_log (by positivity)] at this
    have hLL_le : Real.log (Real.log (N / 4)) ≤ Real.log (Real.log N) :=
      Real.log_le_log (by linarith) hlogy_le
    have hLL_hi : Real.log (Real.log N) ≤ 2 * Real.log (Real.log (N / 4)) := by
      have h1 := Real.log_le_log (by positivity) hlogy_ge_half
      rw [Real.log_div hlogN_pos.ne' (by norm_num)] at h1; linarith
    have hE_ge : transitionFactor N δ ≤ transitionFactor (N / 4) δ :=
      (transitionFactor_comparable hN4_gt_e hLL_le hLL_hi).1
    have hpowx : (Real.log (N ^ 2 / 4)) ^ (1 - δ) ≤ 2 * (Real.log N) ^ (1 - δ) := by
      calc (Real.log (N ^ 2 / 4)) ^ (1 - δ)
          ≤ (2 * Real.log N) ^ (1 - δ) := Real.rpow_le_rpow hlogx_pos.le hlogx_le (by linarith)
        _ = (2 : ℝ) ^ (1 - δ) * (Real.log N) ^ (1 - δ) := Real.mul_rpow two_pos.le hlogN_pos.le
        _ ≤ 2 * (Real.log N) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 - δ ≤ 1)).trans_eq
                (Real.rpow_one 2)) (by positivity)
    have hpowy : (Real.log (N / 4)) ^ (transitionExp δ) ≤ (Real.log N) ^ (transitionExp δ) :=
      Real.rpow_le_rpow (by linarith) hlogy_le hG0
    have hpow_comb :
        (Real.log N) ^ (1 - δ) * (Real.log N) ^ (transitionExp δ) =
          (Real.log N) ^ (transitionExp δ - δ + 1) := by
      rw [← Real.rpow_add hlogN_pos]; congr 1; ring
    have hstep :
        C₁ * ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ) ≤
          A₁ * ((N ^ 2 / 4 / (Real.log (N ^ 2 / 4)) ^ (1 - δ)) *
            (1 / (Real.log (N / 4)) ^ (transitionExp δ)) * transitionFactor (N / 4) δ) := by
      rw [← hpow_comb]
      have hdiv1 : (N ^ 2 / 4) / (2 * (Real.log N) ^ (1 - δ)) ≤
          (N ^ 2 / 4) / (Real.log (N ^ 2 / 4)) ^ (1 - δ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpowx
      have hlogy_pos : 0 < Real.log (N / 4) := by linarith
      have hdiv2 : 1 / (Real.log N) ^ (transitionExp δ) ≤
          1 / (Real.log (N / 4)) ^ (transitionExp δ) :=
        one_div_le_one_div_of_le (by positivity) hpowy
      have hA := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hdiv1 hdiv2 (by positivity) (by positivity)) hE_ge hE_pos.le
          (by positivity)) hA₁.le
      refine (le_of_eq ?_).trans hA; dsimp only [C₁]; ring
    exact (hstep.trans hlo).trans (Nat.cast_le.mpr (divisorCountIn_le_multTableCard Q N))
  · -- Upper bound via `A_Q(N) ≤ ∑_{k < K} H_Q(N^2 / 2^k, N / 2^{k+1}, N / 2^k)`.
    let K : ℕ := ⌊N⌋₊ + 1
    have hK : N < (2 : ℝ) ^ K := by
      have h1 : N < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one N
      have h2 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
      linarith
    have hsum_le : (multTableCard Q N : ℝ) ≤
        ∑ k ∈ Finset.range K,
          (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1))
            (N / (2 : ℝ) ^ k) : ℝ) := by
      exact_mod_cast multTableCard_le_sum_divisorCountIn Q hK
    classical
    let Smain := (Finset.range K).filter (fun k ↦ Real.sqrt N ≤ N / (2 : ℝ) ^ (k + 1))
    let Stail := (Finset.range K).filter (fun k ↦ ¬ (Real.sqrt N ≤ N / (2 : ℝ) ^ (k + 1)))
    have hsplit :
        ∑ k ∈ Finset.range K,
          (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1))
            (N / (2 : ℝ) ^ k) : ℝ) =
        ∑ k ∈ Smain,
          (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1))
            (N / (2 : ℝ) ^ k) : ℝ) +
        ∑ k ∈ Stail,
          (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1))
            (N / (2 : ℝ) ^ k) : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hmain_bound :
        ∑ k ∈ Smain,
          (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1))
            (N / (2 : ℝ) ^ k) : ℝ) ≤
        (16 * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2)) *
          ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ) := by
      have hy₁_pos : 0 < y₁ := lt_trans (Real.exp_pos _) hy₁
      calc ∑ k ∈ Smain,
            (divisorCountIn Q (N ^ 2 / (2 : ℝ) ^ k) (N / (2 : ℝ) ^ (k + 1))
              (N / (2 : ℝ) ^ k) : ℝ)
          ≤ ∑ k ∈ Smain, (1 / 2 : ℝ) ^ k *
              ((8 * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2)) *
                ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ)) :=
            Finset.sum_le_sum fun k hk ↦
              multTableCard_upper_main_term_le hδ0 hδ1 hy₁_pos hB₁ hN_gt_y1sq hN_gt_exp
                (Finset.mem_filter.mp hk).2 (fun hy hy_sq ↦ (hthm12 hQ hcδ hy hy_sq).2)
        _ = (∑ k ∈ Smain, (1 / 2 : ℝ) ^ k) *
              ((8 * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2)) *
                ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) *
              ((8 * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2)) *
                ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ)) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by positivity) (by positivity)
        _ ≤ 2 * ((8 * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2)) *
              ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ)) :=
            mul_le_mul_of_nonneg_right (geom_half_sum_range_le K) (by positivity)
        _ = (16 * B₁ * (2 : ℝ) ^ ((3 : ℝ) / 2)) *
              ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ) := by ring
    have htail_bound := multTableCard_upper_tail_le (Q := Q) (K := K) hδ0 hδ1 hN_gt_exp
    dsimp only [C₂]
    linarith [hsum_le.trans_eq hsplit]

/-- **Equation (1.5), subcritical regime (`δ < 1 / log 4`)**: for any fixed prime set `Q`
satisfying `HasPrimeDensity Q δ κ` with `δ < 1 / log 4`, `A_Q(N) ≍ |S_Q(N)|^2`. -/
theorem multTableCard_subcritical_asymp {Q : Set ℕ} {δ κ : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hδ : δ < 1 / Real.log 4) :
    ∃ N₀ C₁ : ℝ, 0 < N₀ ∧ 0 < C₁ ∧
      ∀ {N : ℝ}, N₀ < N →
        C₁ * (restrictedIntsCount Q N : ℝ) ^ 2 ≤ (multTableCard Q N : ℝ) ∧
          (multTableCard Q N : ℝ) ≤ (restrictedIntsCount Q N : ℝ) ^ 2 := by
  let c : ℝ := min δ (1 / 10)
  have hc0 : 0 < c := lt_min hQ.2.1 (by norm_num)
  have hc1 : c ≤ 1 / 10 := min_le_right _ _
  have hcδ : c ≤ δ := min_le_left _ _
  obtain ⟨y₁, A₁, _, hy₁, hA₁, _, hcor⟩ := multTableCard_asymp hc0 hc1 hQ.2.2.2.1
  obtain ⟨y₂, _, B₂, hy₂, _, hB₂, hcnt⟩ := restrictedIntsCount_asymp hc0 hc1 hQ.2.2.2.1
  let N₀ : ℝ := max y₁ y₂
  have hgap : 0 < 1 / Real.log 4 - δ := sub_pos.mpr hδ
  refine ⟨N₀, A₁ * (1 / Real.log 4 - δ) / B₂ ^ 2,
    lt_trans (Real.exp_pos _) (hy₁.trans_le (le_max_left _ _)), by positivity, fun {N} hN ↦ ?_⟩
  have hN1 : y₁ < N := (le_max_left _ _).trans_lt hN
  have hN2 : y₂ < N := (le_max_right _ _).trans_lt hN
  have hN_ee : Real.exp (Real.exp 1) < N := hy₁.trans hN1
  have hlogN_pos : 0 < Real.log N := Real.log_pos (lt_of_lt_of_le
    (by linarith [Real.add_one_le_exp (1 : ℝ)]) ((Real.add_one_le_exp (Real.exp 1)).trans hN_ee.le))
  have hlo := (hcor hQ hcδ hN1).1
  have hhi := (hcnt hQ hcδ hN2).2
  have hG : transitionExp δ = 1 - δ := by
    rw [transitionExp_def]; simp only [hδ.le, ↓reduceIte]
  have hE : 1 / Real.log 4 - δ ≤ transitionFactor N δ := by
    rw [transitionFactor_def]; simp only [hδ.le, ↓reduceIte]; exact le_max_left _ _
  have hpow : (Real.log N) ^ (transitionExp δ - δ + 1) = ((Real.log N) ^ (1 - δ)) ^ 2 := by
    rw [hG, ← Real.rpow_natCast ((Real.log N) ^ (1 - δ)) 2, ← Real.rpow_mul hlogN_pos.le]
    congr 1; push_cast; ring
  have hsq_le : (restrictedIntsCount Q N : ℝ) ^ 2 ≤
      B₂ ^ 2 * (N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
    rw [mul_pow, div_pow, ← hpow] at h1; exact h1
  constructor
  · calc (A₁ * (1 / Real.log 4 - δ) / B₂ ^ 2) * (restrictedIntsCount Q N : ℝ) ^ 2
        ≤ (A₁ * (1 / Real.log 4 - δ) / B₂ ^ 2) *
            (B₂ ^ 2 * (N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1))) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = A₁ * ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * (1 / Real.log 4 - δ)) := by
          field_simp [hB₂.ne']
      _ ≤ A₁ * ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) hA₁.le
      _ ≤ (multTableCard Q N : ℝ) := hlo
  · exact_mod_cast multTableCard_le_restrictedIntsCount_sq Q N

/-- **Equation (1.5), critical and supercritical regimes (`δ ≥ 1 / log 4`)**: for any fixed prime
set `Q` satisfying `HasPrimeDensity Q δ κ` with `δ ≥ 1 / log 4`,
`A_Q(N) / |S_Q(N)|^2 → 0` as `N → ∞`. -/
theorem multTableCard_critical_or_supercritical_tendsto_zero {Q : Set ℕ} {δ κ : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hδ : 1 / Real.log 4 ≤ δ) :
    Tendsto (fun N : ℝ ↦ (multTableCard Q N : ℝ) / (restrictedIntsCount Q N : ℝ) ^ 2)
      atTop (nhds 0) := by
  let c : ℝ := min δ (1 / 10)
  have hc0 : 0 < c := lt_min hQ.2.1 (by norm_num)
  have hc1 : c ≤ 1 / 10 := min_le_right _ _
  have hcδ : c ≤ δ := min_le_left _ _
  obtain ⟨y₁, _, B₁, hy₁, _, hB₁, hcor⟩ := multTableCard_asymp hc0 hc1 hQ.2.2.2.1
  obtain ⟨y₂, A₂, _, hy₂, hA₂, _, hcnt⟩ := restrictedIntsCount_asymp hc0 hc1 hQ.2.2.2.1
  let N₀ : ℝ := max y₁ y₂
  have hbound : ∀ᶠ N : ℝ in atTop,
      0 ≤ (multTableCard Q N : ℝ) / (restrictedIntsCount Q N : ℝ) ^ 2 ∧
        (multTableCard Q N : ℝ) / (restrictedIntsCount Q N : ℝ) ^ 2 ≤
          (B₁ / A₂ ^ 2) / Real.sqrt (Real.log (Real.log N)) := by
    filter_upwards [eventually_gt_atTop N₀] with N hN
    have hN1 : y₁ < N := (le_max_left _ _).trans_lt hN
    have hN2 : y₂ < N := (le_max_right _ _).trans_lt hN
    have hN_ee : Real.exp (Real.exp 1) < N := hy₁.trans hN1
    have hN_pos : 0 < N := lt_trans (Real.exp_pos _) hN_ee
    have hlogy_gt : Real.exp 1 < Real.log N := by
      have := Real.log_lt_log (Real.exp_pos _) hN_ee
      rwa [Real.log_exp] at this
    have hlogN_ge1 : 1 ≤ Real.log N := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlogN_pos : 0 < Real.log N := by linarith
    have hhi := (hcor hQ hcδ hN1).2
    have hlo := (hcnt hQ hcδ hN2).1
    have hcnt_pos : 0 < (restrictedIntsCount Q N : ℝ) := lt_of_lt_of_le (by positivity) hlo
    have hsq_ge : A₂ ^ 2 * (N ^ 2 / ((Real.log N) ^ (1 - δ)) ^ 2) ≤
        (restrictedIntsCount Q N : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hlo 2
      rw [mul_pow, div_pow] at h1; exact h1
    have hpow_ge : ((Real.log N) ^ (1 - δ)) ^ 2 ≤ (Real.log N) ^ (transitionExp δ - δ + 1) := by
      rw [← Real.rpow_natCast ((Real.log N) ^ (1 - δ)) 2, ← Real.rpow_mul hlogN_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hlogN_ge1 ?_
      push_cast; linarith [transitionExp_sub_ge δ]
    have hN_gt_e : Real.exp 1 < N :=
      (Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans hN_ee
    have hE_pos : 0 < transitionFactor N δ := transitionFactor_pos hN_gt_e
    have hE_le : transitionFactor N δ ≤ 1 / Real.sqrt (Real.log (Real.log N)) :=
      transitionFactor_le_inv_sqrt hN_gt_e hδ
    refine ⟨by positivity, ?_⟩
    calc (multTableCard Q N : ℝ) / (restrictedIntsCount Q N : ℝ) ^ 2
        ≤ (B₁ * ((N ^ 2 / (Real.log N) ^ (transitionExp δ - δ + 1)) * transitionFactor N δ)) /
            (A₂ ^ 2 * (N ^ 2 / ((Real.log N) ^ (1 - δ)) ^ 2)) :=
          div_le_div₀ (by positivity) hhi (by positivity) hsq_ge
      _ ≤ (B₁ * ((N ^ 2 / ((Real.log N) ^ (1 - δ)) ^ 2) *
            (1 / Real.sqrt (Real.log (Real.log N))))) /
            (A₂ ^ 2 * (N ^ 2 / ((Real.log N) ^ (1 - δ)) ^ 2)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hB₁.le
          exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge)
            hE_le hE_pos.le (by positivity)
      _ = (B₁ / A₂ ^ 2) / Real.sqrt (Real.log (Real.log N)) := by
          have hnz : N ^ 2 / ((Real.log N) ^ (1 - δ)) ^ 2 ≠ 0 := by positivity
          field_simp [hnz, hA₂.ne']
  have hrhs_tendsto :
      Tendsto (fun N : ℝ ↦ (B₁ / A₂ ^ 2) / Real.sqrt (Real.log (Real.log N))) atTop (nhds 0) := by
    have hLL : Tendsto (fun N : ℝ ↦ Real.log (Real.log N)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hsq : Tendsto (fun N : ℝ ↦ Real.sqrt (Real.log (Real.log N))) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦
        (le_max_right 0 b).trans (by
          have := Real.sqrt_le_sqrt hx; rwa [Real.sqrt_sq (le_max_left 0 b)] at this)⟩).comp hLL
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsq)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **Equation (1.5), `IsLittleO` form**: for any fixed prime set `Q` satisfying
`HasPrimeDensity Q δ κ` with `δ ≥ 1 / log 4`, `A_Q(N) = o(|S_Q(N)|^2)` as `N → ∞`. -/
theorem multTableCard_critical_or_supercritical_isLittleO {Q : Set ℕ} {δ κ : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hδ : 1 / Real.log 4 ≤ δ) :
    Asymptotics.IsLittleO atTop (fun N : ℝ ↦ (multTableCard Q N : ℝ))
      (fun N : ℝ ↦ (restrictedIntsCount Q N : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact multTableCard_critical_or_supercritical_tendsto_zero hQ hδ
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN hzero
    have h1_mem : (1 : ℕ) ∈ {a : ℕ | a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N} :=
      ⟨one_mem_restrictedInts Q, by norm_num; linarith⟩
    have hfin : {a : ℕ | a ∈ restrictedInts Q ∧ (a : ℝ) ≤ N}.Finite := by
      refine (Finset.finite_toSet (Finset.Icc 0 ⌊max 0 N⌋₊)).subset ?_
      rintro a ⟨_, haN⟩; rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Nat.zero_le _, Nat.le_floor (haN.trans (le_max_right _ _))⟩
    have hpos : 0 < restrictedIntsCount Q N := by
      rw [restrictedIntsCount_def]
      exact Set.ncard_pos hfin |>.mpr ⟨1, h1_mem⟩
    have : (0 : ℝ) < (restrictedIntsCount Q N : ℝ) ^ 2 := by positivity
    linarith

/-! ### Theorem 1.1 (Ford's Multiplication Table Theorem) and Corollary 3 -/

/-- **Theorem 1.1 (`\label{fordthm}`, Ford 2008)**: uniformly for `100 ≤ y ≤ √x`,
`H(x, y, 2y) ≍ x / ((log y)^η · (log log y)^{3/2})`. -/
theorem ford_divisorCountAll_asymp :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {x y : ℝ}, 100 ≤ y → y ≤ Real.sqrt x →
        let main := x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2))
        C₁ * main ≤ (divisorCountAll x y (2 * y) : ℝ) ∧
          (divisorCountAll x y (2 * y) : ℝ) ≤ C₂ * main := by
  obtain ⟨κ, hQall⟩ := hasPrimeDensity_allPrimes
  obtain ⟨y₁, A₁, B₁, hy₁, hA₁, hB₁, hthm12⟩ :=
    divisorCountIn_asymp (c := 1 / 10) (by norm_num) le_rfl hQall.2.2.2.1
  have hgap : 0 < 1 - 1 / Real.log 4 := by
    have : 1 < Real.log 4 := by rw [log_four_eq]; linarith [Real.log_two_gt_d9]
    have : 1 / Real.log 4 < 1 := (div_lt_one (by linarith)).mpr this
    linarith
  let y₂ : ℝ := max y₁ (max 100 (Real.exp (Real.exp (1 / (1 - 1 / Real.log 4) ^ 2))))
  have hy₂_ge100 : 100 ≤ y₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlog100 : Real.exp 1 < Real.log 100 := by
    have h1 : Real.exp 3 < 100 := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by
            rw [← Real.exp_nat_mul]; norm_num
        _ < 3 ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < 100 := by norm_num
    have h2 := Real.log_lt_log (Real.exp_pos 3) h1
    rw [Real.log_exp] at h2
    linarith [Real.exp_one_lt_d9]
  have hLL100 : 1 < Real.log (Real.log 100) := by
    have := Real.log_lt_log (Real.exp_pos 1) hlog100
    rwa [Real.log_exp] at this
  have hlog100_pos : 0 < Real.log 100 := lt_trans (Real.exp_pos 1) hlog100
  have hlogy₂_pos : 0 < Real.log y₂ :=
    lt_of_lt_of_le hlog100_pos (Real.log_le_log (by norm_num) hy₂_ge100)
  have hLLy₂_pos : 0 < Real.log (Real.log y₂) :=
    lt_of_lt_of_le (by linarith : (0 : ℝ) < Real.log (Real.log 100))
      (Real.log_le_log hlog100_pos (Real.log_le_log (by norm_num) hy₂_ge100))
  let D_lo : ℝ := (Real.log 100) ^ fordEta * (Real.log (Real.log 100)) ^ ((3 : ℝ) / 2)
  let D_hi : ℝ := (Real.log y₂) ^ fordEta * (Real.log (Real.log y₂)) ^ ((3 : ℝ) / 2)
  let C₁ : ℝ := min (A₁ / (1 - 1 / Real.log 4) ^ 2) (D_lo / (2 * (y₂ + 1)))
  let C₂ : ℝ := max (B₁ / (1 - 1 / Real.log 4) ^ 2) D_hi
  refine ⟨C₁, C₂, lt_min (by positivity) (by positivity),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {x y} hy100 hy_sq ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  have hx_ge : y ^ 2 ≤ x := sq_le_of_le_sqrt hy_pos hy_sq
  have hx_pos : 0 < x := by nlinarith
  have hlogy_ge : Real.log 100 ≤ Real.log y := Real.log_le_log (by norm_num) hy100
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlog100_pos hlogy_ge
  have hLLy_ge : Real.log (Real.log 100) ≤ Real.log (Real.log y) :=
    Real.log_le_log hlog100_pos hlogy_ge
  have hLLy_pos : 0 < Real.log (Real.log y) := by linarith
  by_cases hy_big : y₂ ≤ y
  · have hy_ge1 : y₁ ≤ y := (le_max_left _ _).trans hy_big
    have h12 := hthm12 hQall (by norm_num) hy_ge1 hy_sq
    rw [← divisorCountAll_def] at h12
    have hE1 : transitionFactor y 1 =
        1 / ((Real.log (Real.log y)) ^ ((3 : ℝ) / 2) * (1 - 1 / Real.log 4) ^ 2) := by
      rw [transitionFactor_def]
      have hgt : ¬ ((1 : ℝ) ≤ 1 / Real.log 4) := by linarith
      simp only [hgt, ↓reduceIte]
      have hLL_big : 1 / (1 - 1 / Real.log 4) ^ 2 ≤ Real.log (Real.log y) := by
        have h1 : Real.exp (Real.exp (1 / (1 - 1 / Real.log 4) ^ 2)) ≤ y :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hy_big
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at h2
        have h3 := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at h3
      have hinv : 1 / Real.log (Real.log y) ≤ (1 - 1 / Real.log 4) ^ 2 := by
        rw [div_le_iff₀ hLLy_pos, mul_comm]
        exact (div_le_iff₀ (sq_pos_of_pos hgap)).mp hLL_big
      rw [max_eq_left hinv]
    have hmain_eq :
        (x / (Real.log x) ^ (1 - (1 : ℝ))) * (1 / (Real.log y) ^ (transitionExp 1)) *
          transitionFactor y 1 =
        (1 / (1 - 1 / Real.log 4) ^ 2) *
          (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2))) := by
      rw [sub_self, Real.rpow_zero, div_one, transitionExp_one, hE1]
      field_simp [(Real.rpow_pos_of_pos hlogy_pos fordEta).ne',
        (Real.rpow_pos_of_pos hLLy_pos ((3 : ℝ) / 2)).ne', (sq_pos_of_pos hgap).ne']
    rw [hmain_eq] at h12
    constructor
    · calc C₁ * (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2)))
          ≤ (A₁ / (1 - 1 / Real.log 4) ^ 2) *
              (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = A₁ * ((1 / (1 - 1 / Real.log 4) ^ 2) *
              (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2)))) := by ring
        _ ≤ (divisorCountAll x y (2 * y) : ℝ) := h12.1
    · calc (divisorCountAll x y (2 * y) : ℝ)
          ≤ B₁ * ((1 / (1 - 1 / Real.log 4) ^ 2) *
              (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2)))) := h12.2
        _ = (B₁ / (1 - 1 / Real.log 4) ^ 2) *
              (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2))) := by ring
        _ ≤ C₂ * (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- Compact range `100 ≤ y < y₂`.
    have hy_lt : y < y₂ := not_le.mp hy_big
    constructor
    · -- Lower bound via multiples of `d = ⌊y⌋₊ + 1 ∈ (y, 2y]`.
      let d : ℕ := ⌊y⌋₊ + 1
      have hd_gt : y < (d : ℝ) := by dsimp only [d]; push_cast; exact Nat.lt_floor_add_one y
      have hd_le : (d : ℝ) ≤ y + 1 := by
        dsimp only [d]; push_cast; linarith [Nat.floor_le hy_pos.le]
      have hd_pos : 0 < d := Nat.succ_pos _
      have hd_le_2y : (d : ℝ) ≤ 2 * y := by linarith
      have hd_le_y2 : (d : ℝ) ≤ y₂ + 1 := by linarith
      let M : ℕ := ⌊x / (d : ℝ)⌋₊
      have hx_div_ge2 : 2 ≤ x / (d : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]; nlinarith
      have hM_ge : x / (2 * (d : ℝ)) ≤ (M : ℝ) := by
        have h1 : x / (d : ℝ) - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (x / (d : ℝ))]
        have h2 : x / (2 * (d : ℝ)) = (x / (d : ℝ)) / 2 := by ring
        linarith
      have hsub : ↑((Finset.Icc 1 M).image (fun k ↦ k * d)) ⊆
          {n : ℕ | n ∈ restrictedInts {p : ℕ | p.Prime} ∧ (n : ℝ) ≤ x ∧
            ∃ e : ℕ, e ∣ n ∧ y < (e : ℝ) ∧ (e : ℝ) ≤ 2 * y} := by
        intro n hn
        rw [Finset.mem_coe, Finset.mem_image] at hn
        rcases hn with ⟨k, hk, rfl⟩
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
        refine ⟨⟨Nat.mul_pos hk1 hd_pos, fun p hp ↦ Nat.prime_of_mem_primeFactors hp⟩, ?_,
          d, dvd_mul_left d k, hd_gt, hd_le_2y⟩
        have hk_le : (k : ℝ) ≤ x / (d : ℝ) :=
          (Nat.cast_le.mpr hkM).trans (Nat.floor_le (by positivity))
        rw [Nat.cast_mul]; exact (le_div_iff₀ (Nat.cast_pos.mpr hd_pos)).mp hk_le
      have hinj : Set.InjOn (fun k : ℕ ↦ k * d) ↑(Finset.Icc 1 M) := fun _ _ _ _ h ↦
        Nat.eq_of_mul_eq_mul_right hd_pos h
      have hcard_ge : M ≤ divisorCountAll x y (2 * y) := by
        rw [divisorCountAll_def, divisorCountIn_def]
        calc M = (Finset.Icc 1 M).card := by simp
          _ = ((Finset.Icc 1 M).image (fun k ↦ k * d)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ = Set.ncard (↑((Finset.Icc 1 M).image (fun k ↦ k * d)) : Set ℕ) :=
              (Set.ncard_coe_finset _).symm
          _ ≤ Set.ncard _ := Set.ncard_le_ncard hsub (finite_divisorCountSet _ _ _ _)
      have hD_ge : D_lo ≤ (Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2) :=
        mul_le_mul (Real.rpow_le_rpow hlog100_pos.le hlogy_ge fordEta_pos.le)
          (Real.rpow_le_rpow (by linarith) hLLy_ge (by norm_num)) (by positivity) (by positivity)
      calc C₁ * (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2)))
          ≤ (D_lo / (2 * (y₂ + 1))) *
              (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ (D_lo / (2 * (y₂ + 1))) * (x / D_lo) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hx_pos.le (by positivity) hD_ge) (by positivity)
        _ = x / (2 * (y₂ + 1)) := by
            have hDlo_pos : 0 < D_lo := by positivity
            field_simp [hDlo_pos.ne']
        _ ≤ x / (2 * (d : ℝ)) :=
            div_le_div_of_nonneg_left hx_pos.le (by positivity) (by linarith)
        _ ≤ (M : ℝ) := hM_ge
        _ ≤ (divisorCountAll x y (2 * y) : ℝ) := Nat.cast_le.mpr hcard_ge
    · -- Upper bound via `H(x, y, 2y) ≤ x`.
      have hlogy_le : Real.log y ≤ Real.log y₂ := Real.log_le_log hy_pos hy_lt.le
      have hLLy_le : Real.log (Real.log y) ≤ Real.log (Real.log y₂) :=
        Real.log_le_log hlogy_pos hlogy_le
      have hD_le : (Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2) ≤ D_hi :=
        mul_le_mul (Real.rpow_le_rpow hlogy_pos.le hlogy_le fordEta_pos.le)
          (Real.rpow_le_rpow hLLy_pos.le hLLy_le (by norm_num)) (by positivity) (by positivity)
      calc (divisorCountAll x y (2 * y) : ℝ)
          ≤ x := divisorCountIn_le_floor_x _ hx_pos.le
        _ = D_hi * (x / D_hi) := by
            have hDhi_pos : 0 < D_hi := by positivity
            field_simp [hDhi_pos.ne']
        _ ≤ D_hi * (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hx_pos.le (by positivity) hD_le) (by positivity)
        _ ≤ C₂ * (x / ((Real.log y) ^ fordEta * (Real.log (Real.log y)) ^ ((3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Ford's Corollary 3 (`MTP_arxiv_v1.tex`, line 137)**: for sufficiently large `N`,
`A(N) ≍ N^2 / ((log N)^η · (log log N)^{3/2})`. -/
theorem ford_multTableCard_asymp :
    ∃ N₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < N₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {N : ℝ}, N₀ < N →
        let main := N ^ 2 / ((Real.log N) ^ fordEta * (Real.log (Real.log N)) ^ ((3 : ℝ) / 2))
        C₁ * main ≤ (multTableCard {p : ℕ | p.Prime} N : ℝ) ∧
          (multTableCard {p : ℕ | p.Prime} N : ℝ) ≤ C₂ * main := by
  obtain ⟨κ, hQall⟩ := hasPrimeDensity_allPrimes
  obtain ⟨y₁, A₁, B₁, hy₁, hA₁, hB₁, hcor⟩ :=
    multTableCard_asymp (c := 1 / 10) (by norm_num) le_rfl hQall.2.2.2.1
  have hgap : 0 < 1 - 1 / Real.log 4 := by
    have : 1 < Real.log 4 := by rw [log_four_eq]; linarith [Real.log_two_gt_d9]
    have : 1 / Real.log 4 < 1 := (div_lt_one (by linarith)).mpr this
    linarith
  let N₀ : ℝ := max y₁ (Real.exp (Real.exp (1 / (1 - 1 / Real.log 4) ^ 2)))
  refine ⟨N₀, A₁ / (1 - 1 / Real.log 4) ^ 2, B₁ / (1 - 1 / Real.log 4) ^ 2,
    hy₁.trans_le (le_max_left _ _), by positivity, by positivity, fun {N} hN ↦ ?_⟩
  have hN1 : y₁ < N := (le_max_left _ _).trans_lt hN
  have hcor1 := hcor hQall (by norm_num) hN1
  have hN_ee : Real.exp (Real.exp 1) < N := hy₁.trans hN1
  have hlogN_pos : 0 < Real.log N := Real.log_pos (lt_of_lt_of_le
    (by linarith [Real.add_one_le_exp (1 : ℝ)]) ((Real.add_one_le_exp (Real.exp 1)).trans hN_ee.le))
  have hLL_big : 1 / (1 - 1 / Real.log 4) ^ 2 < Real.log (Real.log N) := by
    have h1 : Real.exp (Real.exp (1 / (1 - 1 / Real.log 4) ^ 2)) < N :=
      (le_max_right _ _).trans_lt hN
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have h3 := Real.log_lt_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hLL_pos : 0 < Real.log (Real.log N) := lt_trans (by positivity) hLL_big
  have hE1 : transitionFactor N 1 =
      1 / ((Real.log (Real.log N)) ^ ((3 : ℝ) / 2) * (1 - 1 / Real.log 4) ^ 2) := by
    rw [transitionFactor_def]
    have hgt : ¬ ((1 : ℝ) ≤ 1 / Real.log 4) := by linarith
    simp only [hgt, ↓reduceIte]
    have hinv : 1 / Real.log (Real.log N) ≤ (1 - 1 / Real.log 4) ^ 2 := by
      rw [div_le_iff₀ hLL_pos, mul_comm]
      exact ((div_lt_iff₀ (sq_pos_of_pos hgap)).mp hLL_big).le
    rw [max_eq_left hinv]
  have hmain_eq :
      (N ^ 2 / (Real.log N) ^ (transitionExp 1 - 1 + 1)) * transitionFactor N 1 =
      (1 / (1 - 1 / Real.log 4) ^ 2) *
        (N ^ 2 / ((Real.log N) ^ fordEta * (Real.log (Real.log N)) ^ ((3 : ℝ) / 2))) := by
    rw [transitionExp_one, sub_add_cancel, hE1]
    field_simp [(Real.rpow_pos_of_pos hlogN_pos fordEta).ne',
      (Real.rpow_pos_of_pos hLL_pos ((3 : ℝ) / 2)).ne', (sq_pos_of_pos hgap).ne']
  rw [hmain_eq] at hcor1
  exact ⟨(by ring : _ = A₁ * _).trans_le hcor1.1, hcor1.2.trans_eq (by ring)⟩

/-! ### Non-Vacuity Instantiations -/

/-- Non-vacuity witness at `δ = 1`: all primes `{p | p.Prime}` satisfy the hypotheses of
Theorem 1.2 and Corollary 1.3 (supercritical regime). -/
theorem nonvacuity_allPrimes :
    ∃ κ : ℝ, HasPrimeDensity {p : ℕ | p.Prime} 1 κ ∧ (1 / 10 : ℝ) ≤ 1 := by
  obtain ⟨κ, hQ⟩ := hasPrimeDensity_allPrimes
  exact ⟨κ, hQ, by norm_num⟩

/-- Non-vacuity witness at `δ = 1 / 2`: even-indexed primes `{p_{2j} : j ∈ ℕ}` (containing `2`)
satisfy the hypotheses of Theorem 1.2, Corollary 1.3, and the subcritical regime of eq. (1.5). -/
theorem nonvacuity_evenIndexPrimes :
    ∃ κ : ℝ,
      HasPrimeDensity {p : ℕ | ∃ j : ℕ, p = Nat.nth Nat.Prime (2 * j)} (1 / 2) κ ∧
      (1 / 10 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 / Real.log 4 := by
  obtain ⟨κ, hQ⟩ := hasPrimeDensity_nthPrime_mul (m := 2) (by norm_num)
  have hlt : (1 / 2 : ℝ) < 1 / Real.log 4 := by
    rw [div_lt_div_iff₀ two_pos (Real.log_pos (by norm_num)), one_mul, one_mul, log_four_eq]
    linarith [Real.log_two_lt_d9]
  exact ⟨κ, by simpa using hQ, by norm_num, hlt⟩

/-- Non-vacuity witness at the boundary `δ = c = 1 / 10`: every tenth prime `{p_{10j} : j ∈ ℕ}`
satisfies the hypotheses of Theorem 1.2 and Corollary 1.3 with `c = δ = 1 / 10`. -/
theorem nonvacuity_tenthIndexPrimes :
    ∃ κ : ℝ,
      HasPrimeDensity {p : ℕ | ∃ j : ℕ, p = Nat.nth Nat.Prime (10 * j)} (1 / 10) κ ∧
      2 ∈ {p : ℕ | ∃ j : ℕ, p = Nat.nth Nat.Prime (10 * j)} := by
  obtain ⟨κ, hQ⟩ := hasPrimeDensity_nthPrime_mul (m := 10) (by norm_num)
  exact ⟨κ, by simpa using hQ, two_mem_nthPrime_mul⟩

end Papers.arxiv_2603_19212
