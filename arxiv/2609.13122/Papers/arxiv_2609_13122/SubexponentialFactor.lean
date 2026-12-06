module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Hisatsuga, Griffin Johnston, Rafael
   Miyazaki, "A base-$8$ upper bound for planar peeling sequences", arXiv:2609.13122,
   https://arxiv.org/abs/2609.13122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subexponential Factor and Asymptotic Algebra for Planar Peeling Bounds

This module defines the integer ceiling base-`3` logarithm `ceilLog3 n = ⌈log_3 n⌉₊` and the
subexponential multiplier

$$M(n) = 12^{2^{\lceil \log_3 n \rceil + 1} - 1}$$

used in the inductive upper bound on planar peeling numbers of one-sided truncations, and proves
its ternary-child multiplicative recurrence, its subexponential growth
`log M(n) = O(n ^ (log_3 2)) = o(n)`, the dyadic exponent inequalities for the active-ray leaf
bound and the depleted-ray truncation bound, and the asymptotic deduction of `(8 + o(1)) ^ n`
bounds from `M(n) * 8 ^ n` bounds. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_13122.ceilLog3`: `⌈log_3 n⌉` as a natural number.
* `Papers.arxiv_2609_13122.subexpFactor`: the multiplier
  `M(n) = 12 ^ (2 ^ (ceilLog3 n + 1) - 1)`.
* `Papers.arxiv_2609_13122.ceilLog3_le_iff`: for `1 ≤ n`, `ceilLog3 n ≤ k ↔ n ≤ 3 ^ k`.
* `Papers.arxiv_2609_13122.ceilLog3_child_le_pred`: for `4 ≤ n` and `1 ≤ m ≤ (n + 2) / 3`,
  `ceilLog3 m ≤ ceilLog3 n - 1`.
* `Papers.arxiv_2609_13122.six_le_subexpFactor_mul_eight_pow_two_zpow`: base-case bound
  `6 ≤ M(n) * 8 ^ n * 2 ^ (-a)` for `a ≤ n`.
* `Papers.arxiv_2609_13122.subexpFactor_mul_le_div_twelve`: ternary-block product inequality
  `M(m₁) * M(m₂) ≤ M(n) / 12`.
* `Papers.arxiv_2609_13122.log_subexpFactor_isBigO_rpow` and
  `Papers.arxiv_2609_13122.log_subexpFactor_isLittleO`: `log M(n) = O(n ^ log_3 2)` and
  `log M(n) = o(n)`.
* `Papers.arxiv_2609_13122.leaf_term_le_weight_mul_third`: dyadic leaf-to-weight bound
  for the three-active-ray case.
* `Papers.arxiv_2609_13122.large_trunc_term_le`: dyadic bound for the large-truncation case.
* `Papers.arxiv_2609_13122.exists_littleO_eight_add_pow_of_le_subexpFactor` and
  `Papers.arxiv_2609_13122.eventually_le_eight_add_eps_pow_of_littleO`: conversion from
  `f n ≤ M(n) * 8 ^ n` to `(8 + o(1)) ^ n` and eventual `(8 + δ) ^ n` bounds.

## Source correspondence

* `arXiv:2609.13122` (`PeelingBase8UpperBound.tex`), proof of `\label{lemma:recursive}`:
  definition of `M(n)` (lines 883–884), base-case bound for `n ≤ 3` (line 884),
  `\eqref{eq:M(n)_property}` (lines 889–894), `\eqref{eq: uniform_bounding}` (lines 909–919),
  and large-truncation estimate (lines 924–930).
* `arXiv:2609.13122` (`PeelingBase8UpperBound.tex`), proof of `\label{thm:main}` (lines 938–943):
  deduction of `(8 + o(1)) ^ n` from `M(n) * 8 ^ n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13122

open Asymptotics Filter Real
open scoped Topology

/-! ### Integer ceiling base-3 logarithm and subexponential factor -/

/-- The nonnegative integer ceiling `⌈log_3 n⌉₊` of the base-`3` logarithm of `n`. -/
noncomputable def ceilLog3 (n : ℕ) : ℕ :=
  Int.toNat ⌈Real.logb 3 (n : ℝ)⌉

/-- Defining equation for `ceilLog3`. -/
theorem ceilLog3_def (n : ℕ) : ceilLog3 n = Int.toNat ⌈Real.logb 3 (n : ℝ)⌉ := by
  rfl

/-- At `0`, `ceilLog3 0 = 0`. -/
@[simp]
theorem ceilLog3_zero : ceilLog3 0 = 0 := by
  simp [ceilLog3]

/-- At `1`, `ceilLog3 1 = 0`. -/
@[simp]
theorem ceilLog3_one : ceilLog3 1 = 0 := by
  simp [ceilLog3]

/-- The subexponential factor `M(n) = 12 ^ (2 ^ (⌈log_3 n⌉₊ + 1) - 1)` governing the recursive
upper bound on planar peeling numbers. -/
noncomputable def subexpFactor (n : ℕ) : ℝ :=
  (12 : ℝ) ^ (2 ^ (ceilLog3 n + 1) - 1)

/-- Defining equation for `subexpFactor`. -/
theorem subexpFactor_def (n : ℕ) :
    subexpFactor n = (12 : ℝ) ^ (2 ^ (ceilLog3 n + 1) - 1) := by
  rfl

/-- At `0`, `subexpFactor 0 = 12`. -/
@[simp]
theorem subexpFactor_zero : subexpFactor 0 = 12 := by
  norm_num [subexpFactor]

/-- At `1`, `subexpFactor 1 = 12`. -/
@[simp]
theorem subexpFactor_one : subexpFactor 1 = 12 := by
  norm_num [subexpFactor]

private lemma logb_three_natCast_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.logb 3 (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) hn'

private lemma intCast_ceilLog3 {n : ℕ} (hn : 1 ≤ n) :
    ((ceilLog3 n : ℕ) : ℤ) = ⌈Real.logb 3 (n : ℝ)⌉ := by
  rw [ceilLog3_def]
  exact Int.toNat_of_nonneg (Int.ceil_nonneg (logb_three_natCast_nonneg hn))

/-- For `1 ≤ n`, `ceilLog3 n ≤ k` holds if and only if `n ≤ 3 ^ k`. -/
theorem ceilLog3_le_iff {n k : ℕ} (hn : 1 ≤ n) :
    ceilLog3 n ≤ k ↔ n ≤ 3 ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Int.ofNat_le, intCast_ceilLog3 hn, Int.ceil_le, Int.cast_natCast,
    Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 3) hn_pos,
    Real.rpow_natCast]
  exact_mod_cast Iff.rfl

/-- For `1 ≤ n`, `k < ceilLog3 n` holds if and only if `3 ^ k < n`. -/
theorem lt_ceilLog3_iff {n k : ℕ} (hn : 1 ≤ n) :
    k < ceilLog3 n ↔ 3 ^ k < n := by
  rw [← not_le, ceilLog3_le_iff hn, not_le]

/-- Exact evaluation of `ceilLog3` on powers of `3`. -/
@[simp]
theorem ceilLog3_three_pow (k : ℕ) : ceilLog3 (3 ^ k) = k := by
  have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  apply le_antisymm
  · exact (ceilLog3_le_iff hpos).mpr le_rfl
  · rcases k with _ | k
    · exact Nat.zero_le _
    · rw [Nat.succ_le_iff, lt_ceilLog3_iff hpos]
      exact Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.lt_succ_self k)

/-- Every natural number `n` satisfies `n ≤ 3 ^ ceilLog3 n`. -/
theorem le_three_pow_ceilLog3 (n : ℕ) : n ≤ 3 ^ ceilLog3 n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Nat.zero_le _
  · exact (ceilLog3_le_iff (Nat.one_le_iff_ne_zero.mpr hn0)).mp le_rfl

/-- If `2 ≤ n`, then `1 ≤ ceilLog3 n`. -/
theorem one_le_ceilLog3 {n : ℕ} (hn : 2 ≤ n) : 1 ≤ ceilLog3 n := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, lt_ceilLog3_iff (by omega)]
  omega

/-- If `4 ≤ n`, then `2 ≤ ceilLog3 n`. -/
theorem two_le_ceilLog3 {n : ℕ} (hn : 4 ≤ n) : 2 ≤ ceilLog3 n := by
  change 1 < ceilLog3 n
  rw [lt_ceilLog3_iff (by omega)]
  omega

/-- For `2 ≤ n`, the preceding power of `3` is strictly smaller than `n`:
`3 ^ (ceilLog3 n - 1) < n`. -/
theorem three_pow_pred_lt {n : ℕ} (hn : 2 ≤ n) : 3 ^ (ceilLog3 n - 1) < n := by
  have hk : 1 ≤ ceilLog3 n := one_le_ceilLog3 hn
  exact (lt_ceilLog3_iff (by omega)).mp (Nat.sub_lt hk Nat.zero_lt_one)

/-- If `4 ≤ n` and a positive block size `m` satisfies `m ≤ (n + 2) / 3`, then
`ceilLog3 m ≤ ceilLog3 n - 1`. -/
theorem ceilLog3_child_le_pred {n m : ℕ} (hn : 4 ≤ n) (hm1 : 1 ≤ m)
    (hm : m ≤ (n + 2) / 3) : ceilLog3 m ≤ ceilLog3 n - 1 := by
  have hk : 2 ≤ ceilLog3 n := two_le_ceilLog3 hn
  have hn_pow : n ≤ 3 ^ ceilLog3 n := le_three_pow_ceilLog3 n
  have hpow_split : 3 ^ ceilLog3 n = 3 * 3 ^ (ceilLog3 n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ceilLog3 n), pow_succ']
  rw [ceilLog3_le_iff hm1]
  omega

/-- The subexponential factor `subexpFactor n` is strictly positive for all `n`. -/
theorem subexpFactor_pos (n : ℕ) : 0 < subexpFactor n := by
  rw [subexpFactor_def]
  positivity

/-- The subexponential factor `subexpFactor n` is nonnegative for all `n`. -/
theorem subexpFactor_nonneg (n : ℕ) : 0 ≤ subexpFactor n :=
  (subexpFactor_pos n).le

/-- The subexponential factor `subexpFactor n` is nonzero for all `n`. -/
theorem subexpFactor_ne_zero (n : ℕ) : subexpFactor n ≠ 0 :=
  (subexpFactor_pos n).ne'

/-- The subexponential factor satisfies `12 ≤ subexpFactor n` for all `n`. -/
theorem twelve_le_subexpFactor (n : ℕ) : (12 : ℝ) ≤ subexpFactor n := by
  rw [subexpFactor_def]
  have hpow : 2 ≤ 2 ^ (ceilLog3 n + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (Nat.succ_le_succ (Nat.zero_le (ceilLog3 n)))
  have hexp : 1 ≤ 2 ^ (ceilLog3 n + 1) - 1 := by omega
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) hexp

/-- The subexponential factor satisfies `6 ≤ subexpFactor n` for all `n`. -/
theorem six_le_subexpFactor (n : ℕ) : (6 : ℝ) ≤ subexpFactor n := by
  linarith [twelve_le_subexpFactor n]

/-- Base-case upper-bound inequality: for every `a ≤ n`,
`6 ≤ subexpFactor n * 8 ^ n * 2 ^ (-a)`. -/
theorem six_le_subexpFactor_mul_eight_pow_two_zpow {n a : ℕ} (ha : a ≤ n) :
    (6 : ℝ) ≤ subexpFactor n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by
  have h8 : (8 : ℝ) ^ n = (2 : ℝ) ^ (3 * (n : ℤ)) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul, ← zpow_natCast]
    push_cast
    rfl
  have h2_ge_one : (1 : ℝ) ≤ (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by
    rw [h8, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (0 : ℤ) ≤ 3 * (n : ℤ) + -(a : ℤ) := by omega
    exact one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  have h6 : (6 : ℝ) ≤ subexpFactor n := six_le_subexpFactor n
  calc
    (6 : ℝ) = 6 * 1 := by ring
    _ ≤ subexpFactor n * ((8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) := by
      gcongr
    _ = subexpFactor n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by ring

/-- Multiplicative recurrence inequality for ternary child blocks: if `4 ≤ n` and
`1 ≤ m₁, m₂ ≤ (n + 2) / 3`, then `subexpFactor m₁ * subexpFactor m₂ ≤ subexpFactor n / 12`. -/
theorem subexpFactor_mul_le_div_twelve {n m₁ m₂ : ℕ} (hn : 4 ≤ n)
    (hm₁_pos : 1 ≤ m₁) (hm₁ : m₁ ≤ (n + 2) / 3)
    (hm₂_pos : 1 ≤ m₂) (hm₂ : m₂ ≤ (n + 2) / 3) :
    subexpFactor m₁ * subexpFactor m₂ ≤ subexpFactor n / 12 := by
  let k := ceilLog3 n
  have hk : 2 ≤ k := two_le_ceilLog3 hn
  have hc₁ : ceilLog3 m₁ + 1 ≤ k := by
    have := ceilLog3_child_le_pred hn hm₁_pos hm₁
    omega
  have hc₂ : ceilLog3 m₂ + 1 ≤ k := by
    have := ceilLog3_child_le_pred hn hm₂_pos hm₂
    omega
  have he₁ : 2 ^ (ceilLog3 m₁ + 1) - 1 ≤ 2 ^ k - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hc₁) 1
  have he₂ : 2 ^ (ceilLog3 m₂ + 1) - 1 ≤ 2 ^ k - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hc₂) 1
  have hfactor₁ : subexpFactor m₁ ≤ (12 : ℝ) ^ (2 ^ k - 1) := by
    rw [subexpFactor_def]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) he₁
  have hfactor₂ : subexpFactor m₂ ≤ (12 : ℝ) ^ (2 ^ k - 1) := by
    rw [subexpFactor_def]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) he₂
  have hpk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hexp_eq : (2 ^ k - 1) + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
    have hsucc : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    omega
  have hsubexp_n : subexpFactor n = (12 : ℝ) ^ ((2 ^ k - 1) + (2 ^ k - 1)) * 12 := by
    rw [subexpFactor_def, show ceilLog3 n = k from rfl, ← hexp_eq, pow_succ]
  calc
    subexpFactor m₁ * subexpFactor m₂
        ≤ (12 : ℝ) ^ (2 ^ k - 1) * (12 : ℝ) ^ (2 ^ k - 1) :=
      mul_le_mul hfactor₁ hfactor₂ (subexpFactor_pos m₂).le (by positivity)
    _ = (12 : ℝ) ^ ((2 ^ k - 1) + (2 ^ k - 1)) := (pow_add 12 _ _).symm
    _ = subexpFactor n / 12 := by
      rw [hsubexp_n]
      ring

/-! ### Subexponential asymptotics -/

/-- Exponential representation `subexpFactor n = exp (log (subexpFactor n))`. -/
theorem subexpFactor_eq_exp_log (n : ℕ) :
    subexpFactor n = Real.exp (Real.log (subexpFactor n)) :=
  (Real.exp_log (subexpFactor_pos n)).symm

private lemma log_subexpFactor_nonneg (n : ℕ) : 0 ≤ Real.log (subexpFactor n) :=
  Real.log_nonneg (( by norm_num : (1 : ℝ) ≤ 12 ).trans (twelve_le_subexpFactor n))

private lemma two_pow_le_rpow_logb_three_two {n : ℕ} (hn : 2 ≤ n) :
    ((2 ^ (ceilLog3 n - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ Real.logb 3 2 := by
  let α := Real.logb 3 2
  have hα_pos : 0 < α := Real.logb_pos (by norm_num : (1 : ℝ) < 3) (by norm_num : (1 : ℝ) < 2)
  have h3α : (3 : ℝ) ^ α = 2 :=
    Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num) (by norm_num : (0 : ℝ) < 2)
  have hpred_le : ((3 ^ (ceilLog3 n - 1) : ℕ) : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (three_pow_pred_lt hn).le
  calc
    ((2 ^ (ceilLog3 n - 1) : ℕ) : ℝ)
        = ((3 : ℝ) ^ α) ^ ((ceilLog3 n - 1 : ℕ) : ℝ) := by
          rw [h3α, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ = (3 : ℝ) ^ (α * ((ceilLog3 n - 1 : ℕ) : ℝ)) :=
          (Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3) _ _).symm
    _ = (((3 ^ (ceilLog3 n - 1) : ℕ) : ℝ)) ^ α := by
          rw [mul_comm, Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3),
            Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (n : ℝ) ^ α :=
          Real.rpow_le_rpow (by positivity) hpred_le hα_pos.le

/-- The logarithm of `subexpFactor n` grows as `O(n ^ log_3 2)` as `n → ∞`. -/
theorem log_subexpFactor_isBigO_rpow :
    (fun n : ℕ ↦ Real.log (subexpFactor n)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ Real.logb 3 2) := by
  refine IsBigO.of_bound (4 * Real.log 12) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hk : 1 ≤ ceilLog3 n := one_le_ceilLog3 hn
  have hlog_nonneg : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have h2split : 2 ^ (ceilLog3 n + 1) = 4 * 2 ^ (ceilLog3 n - 1) := by
    have h_eq : ceilLog3 n + 1 = (ceilLog3 n - 1) + 2 := by omega
    rw [h_eq, pow_add]
    ring
  have hbound : Real.log (subexpFactor n) ≤
      (4 * Real.log 12) * (n : ℝ) ^ Real.logb 3 2 := by
    rw [subexpFactor_def, Real.log_pow]
    have hsub : ((2 ^ (ceilLog3 n + 1) - 1 : ℕ) : ℝ) ≤
        ((2 ^ (ceilLog3 n + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    calc
      ((2 ^ (ceilLog3 n + 1) - 1 : ℕ) : ℝ) * Real.log 12
          ≤ ((2 ^ (ceilLog3 n + 1) : ℕ) : ℝ) * Real.log 12 :=
            mul_le_mul_of_nonneg_right hsub hlog_nonneg
      _ = (4 * Real.log 12) * ((2 ^ (ceilLog3 n - 1) : ℕ) : ℝ) := by
            rw [h2split, Nat.cast_mul, Nat.cast_ofNat]
            ring
      _ ≤ (4 * Real.log 12) * (n : ℝ) ^ Real.logb 3 2 :=
            mul_le_mul_of_nonneg_left (two_pow_le_rpow_logb_three_two hn) (by positivity)
  rw [Real.norm_of_nonneg (log_subexpFactor_nonneg n),
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ Real.logb 3 2)]
  exact hbound

private lemma rpow_logb_three_two_isLittleO_natCast :
    (fun n : ℕ ↦ (n : ℝ) ^ Real.logb 3 2) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hlt : Real.logb 3 2 < 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hη : 0 < 1 - Real.logb 3 2 := sub_pos.mpr hlt
  have h_tendsto :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - Real.logb 3 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    linarith
  · refine h_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [show -(1 - Real.logb 3 2) = Real.logb 3 2 - 1 by ring,
      Real.rpow_sub hn_pos, Real.rpow_one]

/-- The logarithm of `subexpFactor n` is `o(n)` as `n → ∞`, witnessing `M(n) = e^{o(n)}`. -/
theorem log_subexpFactor_isLittleO :
    (fun n : ℕ ↦ Real.log (subexpFactor n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  log_subexpFactor_isBigO_rpow.trans_isLittleO rpow_logb_three_two_isLittleO_natCast

/-! ### Dyadic algebraic bounds for the inductive step -/

private lemma eight_pow_eq_two_zpow (m : ℕ) :
    (8 : ℝ) ^ m = (2 : ℝ) ^ (3 * (m : ℤ)) := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul, ← zpow_natCast]
  push_cast
  rfl

private lemma inv_two_pow_eq_two_zpow (r : ℕ) :
    (2 : ℝ)⁻¹ ^ r = (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]

private lemma inv_four_pow_eq_two_zpow (b : ℕ) :
    (4 : ℝ)⁻¹ ^ b = (2 : ℝ) ^ (-(2 * (b : ℤ))) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, inv_pow, ← pow_mul,
    ← zpow_natCast, ← zpow_neg]
  push_cast
  rfl

private lemma two_pow_mul_block_terms_eq {n k m₁ m₂ x₁ x₂ : ℕ} (hk : k ≤ n) :
    (2 : ℝ) ^ (n - k) *
      (subexpFactor m₁ * (8 : ℝ) ^ m₁ * (2 : ℝ) ^ (-(x₁ : ℤ))) *
      (subexpFactor m₂ * (8 : ℝ) ^ m₂ * (2 : ℝ) ^ (-(x₂ : ℤ))) =
    (subexpFactor m₁ * subexpFactor m₂) *
      (2 : ℝ) ^ (((n : ℤ) - (k : ℤ)) + 3 * (m₁ : ℤ) + -(x₁ : ℤ) +
        3 * (m₂ : ℤ) + -(x₂ : ℤ)) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_natCast (2 : ℝ) (n - k), Nat.cast_sub hk,
    eight_pow_eq_two_zpow m₁, eight_pow_eq_two_zpow m₂]
  calc
    (2 : ℝ) ^ ((n : ℤ) - (k : ℤ)) *
        (subexpFactor m₁ * (2 : ℝ) ^ (3 * (m₁ : ℤ)) * (2 : ℝ) ^ (-(x₁ : ℤ))) *
        (subexpFactor m₂ * (2 : ℝ) ^ (3 * (m₂ : ℤ)) * (2 : ℝ) ^ (-(x₂ : ℤ)))
        = (subexpFactor m₁ * subexpFactor m₂) *
            ((2 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * (2 : ℝ) ^ (3 * (m₁ : ℤ)) *
              (2 : ℝ) ^ (-(x₁ : ℤ)) * (2 : ℝ) ^ (3 * (m₂ : ℤ)) *
              (2 : ℝ) ^ (-(x₂ : ℤ))) := by ring
    _ = (subexpFactor m₁ * subexpFactor m₂) *
          (2 : ℝ) ^ (((n : ℤ) - (k : ℤ)) + 3 * (m₁ : ℤ) + -(x₁ : ℤ) +
            3 * (m₂ : ℤ) + -(x₂ : ℤ)) := by
          simp only [← zpow_add₀ h2ne]

/-- Uniform leaf-to-weight inequality for the three-active-ray case: when `4 ≤ n`, both
non-leading ray sizes `m₁, m₂` lie in `[1, (n + 2) / 3]`, `m₁ + m₂ + mL = n` with
`n ≤ 3 * mL + 2`, `a ≤ len ≤ n`, `R + B = len - a`, and `B ≤ x₁ + x₂`, the leaf contribution
is at most `(2⁻¹ ^ R * 4⁻¹ ^ B) * (subexpFactor n / 3 * 8 ^ n * 2 ^ (-a))`. -/
theorem leaf_term_le_weight_mul_third {n a len R B m₁ m₂ mL x₁ x₂ : ℕ}
    (hn : 4 ≤ n) (hm₁_pos : 1 ≤ m₁) (hm₁ : m₁ ≤ (n + 2) / 3)
    (hm₂_pos : 1 ≤ m₂) (hm₂ : m₂ ≤ (n + 2) / 3)
    (hsum : m₁ + m₂ + mL = n) (hmL : n ≤ 3 * mL + 2)
    (ha_len : a ≤ len) (hlen_n : len ≤ n)
    (hRB : R + B = len - a) (hBx : B ≤ x₁ + x₂) :
    (2 : ℝ) ^ (n - len) *
      (subexpFactor m₁ * (8 : ℝ) ^ m₁ * (2 : ℝ) ^ (-(x₁ : ℤ))) *
      (subexpFactor m₂ * (8 : ℝ) ^ m₂ * (2 : ℝ) ^ (-(x₂ : ℤ))) ≤
    ((2 : ℝ)⁻¹ ^ R * (4 : ℝ)⁻¹ ^ B) *
      (subexpFactor n / 3 * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) := by
  have hM : subexpFactor m₁ * subexpFactor m₂ ≤ subexpFactor n / 12 :=
    subexpFactor_mul_le_div_twelve hn hm₁_pos hm₁ hm₂_pos hm₂
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hRB_int : (R : ℤ) + (B : ℤ) = (len : ℤ) - (a : ℤ) := by
    have := congrArg (Int.ofNat ·) hRB
    simpa [Nat.cast_sub ha_len] using this
  have hexp :
      ((n : ℤ) - (len : ℤ)) + 3 * (m₁ : ℤ) + -(x₁ : ℤ) + 3 * (m₂ : ℤ) + -(x₂ : ℤ) ≤
        2 + -(R : ℤ) + -(2 * (B : ℤ)) + 3 * (n : ℤ) + -(a : ℤ) := by
    omega
  have hzpow :
      (2 : ℝ) ^ (((n : ℤ) - (len : ℤ)) + 3 * (m₁ : ℤ) + -(x₁ : ℤ) + 3 * (m₂ : ℤ) + -(x₂ : ℤ)) ≤
        (2 : ℝ) ^ (2 + -(R : ℤ) + -(2 * (B : ℤ)) + 3 * (n : ℤ) + -(a : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hrhs :
      ((2 : ℝ)⁻¹ ^ R * (4 : ℝ)⁻¹ ^ B) *
        (subexpFactor n / 3 * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) =
      (subexpFactor n / 12) *
        (2 : ℝ) ^ (2 + -(R : ℤ) + -(2 * (B : ℤ)) + 3 * (n : ℤ) + -(a : ℤ)) := by
    rw [inv_two_pow_eq_two_zpow R, inv_four_pow_eq_two_zpow B, eight_pow_eq_two_zpow n,
      show subexpFactor n / 3 = (subexpFactor n / 12) * (2 : ℝ) ^ (2 : ℤ) by norm_num; ring]
    calc
      ((2 : ℝ) ^ (-(R : ℤ)) * (2 : ℝ) ^ (-(2 * (B : ℤ)))) *
          ((subexpFactor n / 12) * (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (3 * (n : ℤ)) *
            (2 : ℝ) ^ (-(a : ℤ)))
          = (subexpFactor n / 12) *
              ((2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-(R : ℤ)) * (2 : ℝ) ^ (-(2 * (B : ℤ))) *
                (2 : ℝ) ^ (3 * (n : ℤ)) * (2 : ℝ) ^ (-(a : ℤ))) := by ring
      _ = (subexpFactor n / 12) *
            (2 : ℝ) ^ (2 + -(R : ℤ) + -(2 * (B : ℤ)) + 3 * (n : ℤ) + -(a : ℤ)) := by
            simp only [← zpow_add₀ h2ne]
  rw [two_pow_mul_block_terms_eq hlen_n, hrhs]
  exact mul_le_mul hM hzpow (by positivity)
    (div_nonneg (subexpFactor_nonneg n) (by positivity))

/-- Large-truncation algebraic bound: when `4 ≤ n`, `1 ≤ m₁, m₂ ≤ (n + 2) / 3`,
`m₀ + m₁ + m₂ = n`, `n ≤ 3 * m₀ + 2`, `m₀ ≤ a ≤ n`, and `x₁ + x₂ = a - m₀`, the product
bound over the two remaining blocks is at most `subexpFactor n * 8 ^ n * 2 ^ (-a)`. -/
theorem large_trunc_term_le {n a m₀ m₁ m₂ x₁ x₂ : ℕ}
    (hn : 4 ≤ n) (hm₁_pos : 1 ≤ m₁) (hm₁ : m₁ ≤ (n + 2) / 3)
    (hm₂_pos : 1 ≤ m₂) (hm₂ : m₂ ≤ (n + 2) / 3)
    (hsum : m₀ + m₁ + m₂ = n) (hm₀ : n ≤ 3 * m₀ + 2)
    (hma : m₀ ≤ a) (han : a ≤ n) (hx : x₁ + x₂ = a - m₀) :
    (2 : ℝ) ^ (n - a) *
      (subexpFactor m₁ * (8 : ℝ) ^ m₁ * (2 : ℝ) ^ (-(x₁ : ℤ))) *
      (subexpFactor m₂ * (8 : ℝ) ^ m₂ * (2 : ℝ) ^ (-(x₂ : ℤ))) ≤
    subexpFactor n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by
  have hM : subexpFactor m₁ * subexpFactor m₂ ≤ subexpFactor n / 12 :=
    subexpFactor_mul_le_div_twelve hn hm₁_pos hm₁ hm₂_pos hm₂
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hx_int : (x₁ : ℤ) + (x₂ : ℤ) = (a : ℤ) - (m₀ : ℤ) := by
    have := congrArg (Int.ofNat ·) hx
    simpa [Nat.cast_sub hma] using this
  have hexp :
      ((n : ℤ) - (a : ℤ)) + 3 * (m₁ : ℤ) + -(x₁ : ℤ) + 3 * (m₂ : ℤ) + -(x₂ : ℤ) ≤
        2 + 3 * (n : ℤ) + -(a : ℤ) := by
    omega
  have hzpow :
      (2 : ℝ) ^ (((n : ℤ) - (a : ℤ)) + 3 * (m₁ : ℤ) + -(x₁ : ℤ) + 3 * (m₂ : ℤ) + -(x₂ : ℤ)) ≤
        (2 : ℝ) ^ (2 + 3 * (n : ℤ) + -(a : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hmid :
      (subexpFactor n / 12) * (2 : ℝ) ^ (2 + 3 * (n : ℤ) + -(a : ℤ)) =
        (subexpFactor n / 3) * ((8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) := by
    rw [eight_pow_eq_two_zpow n,
      show (2 : ℝ) ^ (2 + 3 * (n : ℤ) + -(a : ℤ)) =
        (2 : ℝ) ^ (2 : ℤ) * ((2 : ℝ) ^ (3 * (n : ℤ)) * (2 : ℝ) ^ (-(a : ℤ))) by
        simp only [← zpow_add₀ h2ne, add_assoc]]
    norm_num
    ring
  have hdiv3_le : subexpFactor n / 3 ≤ subexpFactor n := by
    linarith [subexpFactor_pos n]
  calc
    (2 : ℝ) ^ (n - a) *
        (subexpFactor m₁ * (8 : ℝ) ^ m₁ * (2 : ℝ) ^ (-(x₁ : ℤ))) *
        (subexpFactor m₂ * (8 : ℝ) ^ m₂ * (2 : ℝ) ^ (-(x₂ : ℤ)))
        ≤ (subexpFactor n / 12) * (2 : ℝ) ^ (2 + 3 * (n : ℤ) + -(a : ℤ)) := by
          rw [two_pow_mul_block_terms_eq han]
          exact mul_le_mul hM hzpow (by positivity)
            (div_nonneg (subexpFactor_nonneg n) (by positivity))
    _ = (subexpFactor n / 3) * ((8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) := hmid
    _ ≤ subexpFactor n * ((8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) :=
          mul_le_mul_of_nonneg_right hdiv3_le (by positivity)
    _ = subexpFactor n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by ring

/-! ### Asymptotic `(8 + o(1)) ^ n` deduction -/

/-- Any sequence `f : ℕ → ℕ` with `f 0 ≤ 1` and `f n ≤ subexpFactor n * 8 ^ n` for all `1 ≤ n`
satisfies `f n ≤ (8 + ε n) ^ n` for all `n` with `ε = o(1)` as `n → ∞`. -/
theorem exists_littleO_eight_add_pow_of_le_subexpFactor {f : ℕ → ℕ}
    (hf0 : f 0 ≤ 1)
    (hf : ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ subexpFactor n * (8 : ℝ) ^ n) :
    ∃ ε : ℕ → ℝ, ε =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, (f n : ℝ) ≤ (8 + ε n) ^ n := by
  refine ⟨fun n ↦ 8 * (Real.exp (Real.log (subexpFactor n) / (n : ℝ)) - 1), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff]
    have hdiv :
        Tendsto (fun n : ℕ ↦ Real.log (subexpFactor n) / (n : ℝ)) atTop (𝓝 0) :=
      log_subexpFactor_isLittleO.tendsto_div_nhds_zero
    have hexp :
        Tendsto (fun n : ℕ ↦ Real.exp (Real.log (subexpFactor n) / (n : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdiv
    have hsub :
        Tendsto (fun n : ℕ ↦ Real.exp (Real.log (subexpFactor n) / (n : ℝ)) - 1)
          atTop (𝓝 0) := by
      simpa using hexp.sub_const (1 : ℝ)
    simpa using hsub.const_mul (8 : ℝ)
  · intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero]
      exact_mod_cast hf0
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hrewrite :
          (8 + 8 * (Real.exp (Real.log (subexpFactor n) / (n : ℝ)) - 1)) ^ n =
            subexpFactor n * (8 : ℝ) ^ n := by
        rw [show 8 + 8 * (Real.exp (Real.log (subexpFactor n) / (n : ℝ)) - 1) =
              8 * Real.exp (Real.log (subexpFactor n) / (n : ℝ)) by ring,
          mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn_ne,
          Real.exp_log (subexpFactor_pos n), mul_comm]
      rw [hrewrite]
      exact hf n hn1

/-- If `f n ≤ (8 + ε n) ^ n` with `ε = o(1)`, then for every `δ > 0` we eventually have
`f n ≤ (8 + δ) ^ n`. -/
theorem eventually_le_eight_add_eps_pow_of_littleO {f : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : ε =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hf : ∀ n : ℕ, (f n : ℝ) ≤ (8 + ε n) ^ n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) ≤ (8 + δ) ^ n := by
  have h_tendsto : Tendsto ε atTop (𝓝 0) := by
    rwa [Asymptotics.isLittleO_one_iff] at hε
  filter_upwards [h_tendsto.eventually
    (Ioo_mem_nhds (by linarith : (-8 : ℝ) < 0) hδ)] with n hn
  rcases hn with ⟨hn_low, hn_high⟩
  exact (hf n).trans (pow_le_pow_left₀ (by linarith) (by linarith) n)

end Papers.arxiv_2609_13122
