module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_24675.MidpointAndMoments
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bhattacharyya Expansion and Midpoint Log-Likelihood Ratio Moments

This module formalizes the asymptotic expansion of the one-block Bhattacharyya coefficient
`ρ_m = 1 - χ₂(Q₁ ‖ Q₀) / (8 m) + O(m⁻²)` (Lemma 2), Equation (A) for `ρ_m ^ l`, and the
mean, variance, and centered third absolute moment of the one-block log-likelihood ratio `C_m`
under the geometric midpoint law `H_m` (Appendix G).

## Main declarations

* `bhattacharyyaBlock_approx_sq`, `bhattacharyyaBlock_approx`, `bhattacharyyaBlock_pow_approx`,
  `bhattacharyyaBlock_pow_mul_approx`:
  the `O(m⁻²)` and `O(m^(-3/2))` Bhattacharyya expansions and both additive and multiplicative
  forms of Equation (A) for `ρ_m ^ l`.
* `midpoint_llrBlock_mean_approx`, `midpoint_llrBlock_variance_approx`,
  `midpoint_llrBlock_abs_cube_bound`:
  the mean `E_{H_m}[C_m] = O(m⁻²)`, variance `Var_{H_m}(C_m) = χ₂(Q₁ ‖ Q₀) / m + O(m⁻²)`, and
  third centered absolute moment `E_{H_m}[|C_m - E_{H_m}[C_m]|^3] = O(m^(-3/2))`.

## Source correspondence

`latex_0920.tex` (`arXiv:2609.24675v2`):
* Section III.B and Appendix B.1: Lemma 2 and Equation (A).
* Appendix G: moments of `C_m = log(P_m / Q₀^{⊗ m})` under `H_m`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2609_24675

section BhattacharyyaAndLLRAsymptotics

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (C : BinaryCovertDMC Y Z)

private lemma sqrt_one_add_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)| ≤ (1 / 2) * |x| ^ 3 := by
  have hx_nonneg : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hden : (1 : ℝ) ≤ Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8) := by
    have hx_ge : -(1 / 2) ≤ x := (abs_le.mp hx).1
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 + x) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hpoly_ge : 1 - 1 / 4 - 1 / 32 ≤ 1 + x / 2 - x ^ 2 / 8 := by
      have hx2 : x ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
      linarith
    linarith [hsqrt_ge, hpoly_ge]
  have hdiff_sq :
      (Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)) *
          (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8)) =
        x ^ 3 / 8 - x ^ 4 / 64 := by
    have hsq : (Real.sqrt (1 + x)) ^ 2 = 1 + x := Real.sq_sqrt hx_nonneg
    nlinarith [hsq]
  have hden_pos : 0 < Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8) := by linarith
  have hnum_le : |x ^ 3 / 8 - x ^ 4 / 64| ≤ (1 / 4) * |x| ^ 3 := by
    have hx3 : x ^ 3 / 8 - x ^ 4 / 64 = x ^ 3 * (1 / 8 - x / 64) := by ring
    rw [hx3, abs_mul, abs_pow]
    have hfac : |1 / 8 - x / 64| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
    exact (mul_le_mul_of_nonneg_left hfac (pow_nonneg (abs_nonneg x) 3)).trans_eq (by ring)
  have hdiv :
      |Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)| =
        |x ^ 3 / 8 - x ^ 4 / 64| / (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8)) := by
    have h1 := congrArg abs hdiff_sq
    rw [abs_mul, abs_of_pos hden_pos] at h1
    exact eq_div_of_mul_eq hden_pos.ne' h1
  rw [hdiv]
  calc
    |x ^ 3 / 8 - x ^ 4 / 64| / (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8))
        ≤ ((1 / 4) * |x| ^ 3) / 1 := by gcongr
    _ = (1 / 4) * |x| ^ 3 := by ring
    _ ≤ (1 / 2) * |x| ^ 3 := by gcongr; norm_num

private lemma sqrt_one_add_sub_cubic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16)| ≤ x ^ 4 := by
  have hx_nonneg : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have h1 : |x ^ 3 / 16| ≤ 1 / 128 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith [pow_le_pow_left₀ (abs_nonneg x) hx 3]
  have hpoly_ge : 1 / 2 ≤ 1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16 := by
    nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2, sq_abs x, (abs_le.mp h1).1]
  have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 + x) :=
    Real.le_sqrt_of_sq_le (by linarith [(abs_le.mp hx).1])
  have hden_ge : (1 : ℝ) ≤ Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) := by
    linarith
  have hden_pos : 0 < Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) := by linarith
  have hdiff_sq :
      (Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16)) *
          (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16)) =
        x ^ 4 * (-5 / 64 + x / 64 - x ^ 2 / 256) := by
    have hsq : (Real.sqrt (1 + x)) ^ 2 = 1 + x := Real.sq_sqrt hx_nonneg
    have hpoly :
        (1 + x) - (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) ^ 2 =
          x ^ 4 * (-5 / 64 + x / 64 - x ^ 2 / 256) := by ring
    nlinarith [hsq, hpoly]
  have hfac : |-5 / 64 + x / 64 - x ^ 2 / 256| ≤ 1 := by
    rw [abs_le]
    have hx2 : x ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
    constructor <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  have hdiv :
      |Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16)| =
        |x ^ 4 * (-5 / 64 + x / 64 - x ^ 2 / 256)| /
          (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16)) := by
    have h2 := congrArg abs hdiff_sq
    rw [abs_mul, abs_of_pos hden_pos] at h2
    exact eq_div_of_mul_eq hden_pos.ne' h2
  rw [hdiv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
  calc
    x ^ 4 * |-5 / 64 + x / 64 - x ^ 2 / 256| /
        (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16))
        ≤ (x ^ 4 * 1) / 1 := by gcongr
    _ = x ^ 4 := by ring

private lemma abs_log_one_add_sub_cubic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ 2 * x ^ 4 := by
  have hx_lt1 : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx_lt1 3
  have hsub : 1 - (-x) = 1 + x := by ring
  have hsum : ∑ i ∈ Finset.range 3, (-x) ^ (i + 1) / ((i : ℝ) + 1) =
      -(x - x ^ 2 / 2 + x ^ 3 / 3) := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl]
    repeat rw [Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  rw [hsub, hsum, show -(x - x ^ 2 / 2 + x ^ 3 / 3) + Real.log (1 + x) =
    Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3) by ring, abs_neg] at h
  have hpow4 : |x| ^ 4 / (1 - |x|) ≤ 2 * x ^ 4 := by
    have h4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [h4]
    have hden : (1 / 2 : ℝ) ≤ 1 - |x| := by linarith
    calc
      x ^ 4 / (1 - |x|) ≤ x ^ 4 / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 2 * x ^ 4 := by ring
  exact h.trans hpow4

private lemma abs_sqrt_mul_log_one_add_sub_approx_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) * Real.log (1 + x) - (x - x ^ 3 / 24)| ≤ 10 * x ^ 4 := by
  have hsq := sqrt_one_add_sub_cubic_le hx
  have hlg := abs_log_one_add_sub_cubic_le hx
  set P : ℝ := 1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16
  set Q : ℝ := x - x ^ 2 / 2 + x ^ 3 / 3
  have hsqrt_abs : |Real.sqrt (1 + x)| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(abs_le.mp hx).2]⟩
  have hQ_abs : |Q| ≤ 1 := by
    dsimp only [Q]; rw [abs_le]
    have hx2 : x ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
    have h3 : |x ^ 3| ≤ 1 / 8 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg x) hx 3).trans (by norm_num)
    constructor <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2,
      (abs_le.mp h3).1, (abs_le.mp h3).2]
  have hPQ_diff : |P * Q - (x - x ^ 3 / 24)| ≤ 3 * x ^ 4 := by
    have hid : P * Q - (x - x ^ 3 / 24) =
        x ^ 4 * (7 / 24 - x * 7 / 96 + x ^ 2 / 48) := by
      dsimp only [P, Q]; ring
    rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
    have hfac : |7 / 24 - x * 7 / 96 + x ^ 2 / 48| ≤ 3 := by
      rw [abs_le]
      have hx2 : x ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
      constructor <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
    nlinarith [pow_nonneg (sq_nonneg x) 2]
  have hid2 : Real.sqrt (1 + x) * Real.log (1 + x) - (x - x ^ 3 / 24) =
      Real.sqrt (1 + x) * (Real.log (1 + x) - Q) +
        (Real.sqrt (1 + x) - P) * Q + (P * Q - (x - x ^ 3 / 24)) := by ring
  rw [hid2]
  calc
    |Real.sqrt (1 + x) * (Real.log (1 + x) - Q) + (Real.sqrt (1 + x) - P) * Q +
        (P * Q - (x - x ^ 3 / 24))|
        ≤ |Real.sqrt (1 + x) * (Real.log (1 + x) - Q)| + |(Real.sqrt (1 + x) - P) * Q| +
            |P * Q - (x - x ^ 3 / 24)| := by
          linarith [abs_add_le (Real.sqrt (1 + x) * (Real.log (1 + x) - Q))
            ((Real.sqrt (1 + x) - P) * Q),
            abs_add_le (Real.sqrt (1 + x) * (Real.log (1 + x) - Q) + (Real.sqrt (1 + x) - P) * Q)
              (P * Q - (x - x ^ 3 / 24))]
    _ = |Real.sqrt (1 + x)| * |Real.log (1 + x) - Q| + |Real.sqrt (1 + x) - P| * |Q| +
          |P * Q - (x - x ^ 3 / 24)| := by rw [abs_mul, abs_mul]
    _ ≤ 2 * (2 * x ^ 4) + x ^ 4 * 1 + 3 * x ^ 4 := by gcongr
    _ ≤ 10 * x ^ 4 := by nlinarith [pow_nonneg (sq_nonneg x) 2]

private lemma abs_sqrt_mul_sq_log_one_add_sub_approx_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) * (Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3 / 2)| ≤ 24 * x ^ 4 := by
  have hx_lt1 : |-x| < 1 := by rw [abs_neg]; linarith
  have hlg_quad : |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
    have h := Real.abs_log_sub_add_sum_range_le hx_lt1 2
    have hsub : 1 - (-x) = 1 + x := by ring
    have hsum : ∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1) = -(x - x ^ 2 / 2) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl]
      repeat rw [Finset.sum_range_succ]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      ring
    rw [hsub, hsum, show -(x - x ^ 2 / 2) + Real.log (1 + x) =
      Real.log (1 + x) - (x - x ^ 2 / 2) by ring, abs_neg] at h
    have hden : (1 / 2 : ℝ) ≤ 1 - |x| := by linarith
    calc
      |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ |x| ^ 3 / (1 - |x|) := h
      _ ≤ |x| ^ 3 / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 2 * |x| ^ 3 := by ring
  have hlg_lin : |Real.log (1 + x)| ≤ 2 * |x| := by
    have h := Real.abs_log_sub_add_sum_range_le hx_lt1 0
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_neg_eq_add, pow_one, abs_neg] at h
    have hden : (1 / 2 : ℝ) ≤ 1 - |x| := by linarith
    calc
      |Real.log (1 + x)| ≤ |x| / (1 - |x|) := h
      _ ≤ |x| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg x) (by norm_num) hden
      _ = 2 * |x| := by ring
  have hsq_lg : |(Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3)| ≤ 10 * x ^ 4 := by
    set Q₁ : ℝ := x - x ^ 2 / 2
    have hQ₁_abs : |Q₁| ≤ 2 * |x| := by
      dsimp only [Q₁]
      have hx_sq : x ^ 2 / 2 ≤ |x| := by
        rw [← sq_abs x]; nlinarith [abs_nonneg x]
      calc
        |x - x ^ 2 / 2| ≤ |x| + |x ^ 2 / 2| := abs_sub _ _
        _ = |x| + x ^ 2 / 2 := by rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
        _ ≤ 2 * |x| := by linarith
    have hsum_abs : |Real.log (1 + x) + Q₁| ≤ 4 * |x| := (abs_add_le _ _).trans (by linarith)
    have hdiff_sq : |(Real.log (1 + x)) ^ 2 - Q₁ ^ 2| ≤ 8 * x ^ 4 := by
      rw [sq_sub_sq, abs_mul]
      calc
        |Real.log (1 + x) + Q₁| * |Real.log (1 + x) - Q₁|
            ≤ (4 * |x|) * (2 * |x| ^ 3) :=
              mul_le_mul hsum_abs hlg_quad (abs_nonneg _) (by positivity)
        _ = 8 * |x| ^ 4 := by ring
        _ = 8 * x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    have hQ₁_sq : |Q₁ ^ 2 - (x ^ 2 - x ^ 3)| = x ^ 4 / 4 := by
      rw [show Q₁ ^ 2 - (x ^ 2 - x ^ 3) = x ^ 4 / 4 by dsimp only [Q₁]; ring,
        abs_of_nonneg (by positivity)]
    calc
      |(Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3)|
          ≤ |(Real.log (1 + x)) ^ 2 - Q₁ ^ 2| + |Q₁ ^ 2 - (x ^ 2 - x ^ 3)| := abs_sub_le _ _ _
      _ ≤ 8 * x ^ 4 + x ^ 4 / 4 := add_le_add hdiff_sq (le_of_eq hQ₁_sq)
      _ ≤ 10 * x ^ 4 := by linarith [pow_nonneg (sq_nonneg x) 2]
  have hsqrt_quad : |Real.sqrt (1 + x) - (1 + x / 2)| ≤ x ^ 2 := by
    have h1 := sqrt_one_add_sub_quadratic_le hx
    have h_abs3 : (1 / 2 : ℝ) * |x| ^ 3 ≤ x ^ 2 / 4 := by
      have : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ', sq_abs]
      rw [this]; nlinarith [sq_nonneg x, abs_nonneg x]
    have hx2_8 : |-(x ^ 2 / 8)| ≤ x ^ 2 / 8 := by rw [abs_neg, abs_of_nonneg (by positivity)]
    calc
      |Real.sqrt (1 + x) - (1 + x / 2)|
          ≤ |Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)| + |-(x ^ 2 / 8)| := by
            have h := abs_add_le (Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)) (-(x ^ 2 / 8))
            rw [show Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8) + -(x ^ 2 / 8) =
              Real.sqrt (1 + x) - (1 + x / 2) by ring] at h
            exact h
      _ ≤ (1 / 2) * |x| ^ 3 + x ^ 2 / 8 := add_le_add h1 hx2_8
      _ ≤ x ^ 2 / 4 + x ^ 2 / 8 := by linarith
      _ ≤ x ^ 2 := by linarith [sq_nonneg x]
  have hsqrt_le : |Real.sqrt (1 + x)| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(abs_le.mp hx).2]⟩
  have hpoly : |(1 + x / 2) * (x ^ 2 - x ^ 3) - (x ^ 2 - x ^ 3 / 2)| ≤ x ^ 4 := by
    rw [show (1 + x / 2) * (x ^ 2 - x ^ 3) - (x ^ 2 - x ^ 3 / 2) = -x ^ 4 / 2 by ring,
      abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ x ^ 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [pow_nonneg (sq_nonneg x) 2]
  have hprod_x23 : |x ^ 2 - x ^ 3| ≤ 2 * x ^ 2 := by
    rw [abs_le]
    have hx3 : |x ^ 3| ≤ x ^ 2 := by
      rw [abs_pow, pow_succ', sq_abs]; nlinarith [sq_nonneg x, abs_nonneg x]
    constructor <;> linarith [(abs_le.mp hx3).1, (abs_le.mp hx3).2, sq_nonneg x]
  have hid : Real.sqrt (1 + x) * (Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3 / 2) =
      Real.sqrt (1 + x) * ((Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3)) +
        (Real.sqrt (1 + x) - (1 + x / 2)) * (x ^ 2 - x ^ 3) +
        ((1 + x / 2) * (x ^ 2 - x ^ 3) - (x ^ 2 - x ^ 3 / 2)) := by ring
  rw [hid]
  have h1 := abs_mul (Real.sqrt (1 + x)) ((Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3))
  have h2 := abs_mul (Real.sqrt (1 + x) - (1 + x / 2)) (x ^ 2 - x ^ 3)
  calc
    |Real.sqrt (1 + x) * ((Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3)) +
        (Real.sqrt (1 + x) - (1 + x / 2)) * (x ^ 2 - x ^ 3) +
        ((1 + x / 2) * (x ^ 2 - x ^ 3) - (x ^ 2 - x ^ 3 / 2))|
        ≤ |Real.sqrt (1 + x)| * |(Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3)| +
            |Real.sqrt (1 + x) - (1 + x / 2)| * |x ^ 2 - x ^ 3| +
            |(1 + x / 2) * (x ^ 2 - x ^ 3) - (x ^ 2 - x ^ 3 / 2)| := by
          have := abs_add_le (Real.sqrt (1 + x) * ((Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3)))
            ((Real.sqrt (1 + x) - (1 + x / 2)) * (x ^ 2 - x ^ 3))
          have := abs_add_le (Real.sqrt (1 + x) * ((Real.log (1 + x)) ^ 2 - (x ^ 2 - x ^ 3)) +
              (Real.sqrt (1 + x) - (1 + x / 2)) * (x ^ 2 - x ^ 3))
            ((1 + x / 2) * (x ^ 2 - x ^ 3) - (x ^ 2 - x ^ 3 / 2))
          rw [h1, h2] at *; linarith
    _ ≤ 2 * (10 * x ^ 4) + x ^ 2 * (2 * x ^ 2) + x ^ 4 := by gcongr
    _ = 23 * x ^ 4 := by ring
    _ ≤ 24 * x ^ 4 := by linarith [pow_nonneg (sq_nonneg x) 2]

private lemma sqrt_mul_abs_log_pow_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    Real.sqrt u * |Real.log u| ^ k ≤ max ((2 * (k : ℝ)) ^ k) (Real.sqrt u * u ^ k) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu hu1
    rw [abs_of_nonpos hlog_np]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Real.sqrt_le_one.mpr hu1]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      set t : ℝ := (-Real.log u) / (2 * (k : ℝ))
      have ht_nn : 0 ≤ t := div_nonneg (neg_nonneg.mpr hlog_np) (by positivity)
      have h_mul : t * Real.exp (-t) ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one t
      have h_t_le : t * Real.exp (-t) ≤ 1 :=
        h_mul.trans (Real.exp_neg_one_lt_half.le.trans (by norm_num))
      have hsqrt_eq : Real.sqrt u = Real.exp (Real.log u / 2) := by
        rw [← Real.log_sqrt hu, Real.exp_log (Real.sqrt_pos.mpr hu_pos)]
      have h_eq : Real.sqrt u * (-Real.log u) ^ k =
          (2 * (k : ℝ)) ^ k * (t * Real.exp (-t)) ^ k := by
        have hexp_arg : -((k : ℝ) * t) = Real.log u / 2 := by
          dsimp only [t]; field_simp [hk_pos.ne']
        have hlog_eq : -Real.log u = (2 * (k : ℝ)) * t := by
          dsimp only [t]; field_simp [hk_pos.ne']
        have h_e : (Real.exp (-t)) ^ k = Real.exp (Real.log u / 2) := by
          rw [← Real.exp_nat_mul, show (k : ℝ) * (-t) = -((k : ℝ) * t) by ring, hexp_arg]
        rw [hsqrt_eq, ← h_e, hlog_eq, mul_pow, mul_pow]; ring
      rw [h_eq]
      have hpow_le : (t * Real.exp (-t)) ^ k ≤ 1 :=
        pow_le_one₀ (mul_nonneg ht_nn (Real.exp_pos _).le) h_t_le
      calc
        (2 * (k : ℝ)) ^ k * (t * Real.exp (-t)) ^ k
            ≤ (2 * (k : ℝ)) ^ k * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 * (k : ℝ)) ^ k := mul_one _
        _ ≤ max ((2 * (k : ℝ)) ^ k) (Real.sqrt u * u ^ k) := le_max_left _ _
  · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1.le
    rw [abs_of_nonneg hlog_nn]
    have hpow : (Real.log u) ^ k ≤ u ^ k := pow_le_pow_left₀ hlog_nn (Real.log_le_self hu) k
    calc
      Real.sqrt u * (Real.log u) ^ k ≤ Real.sqrt u * u ^ k :=
        mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
      _ ≤ max ((2 * (k : ℝ)) ^ k) (Real.sqrt u * u ^ k) := le_max_right _ _

private lemma exp_neg_div_le_inv_sq {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : 0 < m) :
    Real.exp (-(m : ℝ) / σ) ≤ 2 * σ ^ 2 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set u : ℝ := (m : ℝ) / σ
  have hu_nn : 0 ≤ u := by positivity
  have hu2_le_exp : u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith [sq_nonneg u]
  have hexp_neg : Real.exp (-u) ≤ 2 / u ^ 2 := by
    rw [Real.exp_neg, ← one_div]
    have hu_pos : 0 < u := div_pos hm_pos hσ
    simpa only [one_div, inv_div] using inv_anti₀ (by positivity) hu2_le_exp
  calc
    Real.exp (-(m : ℝ) / σ) = Real.exp (-u) := by congr 1; ring
    _ ≤ 2 / u ^ 2 := hexp_neg
    _ = 2 * σ ^ 2 / (m : ℝ) ^ 2 := by dsimp only [u]; field_simp [hm_pos.ne', hσ.ne']

private lemma sum_out_constProdPMF_le_hoeffding {m : ℕ} (hm : 0 < m) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin m → Z ↦ 1 / 2 < |blockRatioMean C m z|),
        (constProdPMF C.Q₀ m z).toReal ≤
      2 * Real.exp (-(m : ℝ) / (2 * (aMax C - aMin C) ^ 2)) := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let S_out : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ 1 / 2 < |blockRatioMean C m z|
  have hmeas :
      (constProdPMF C.Q₀ m).toMeasure.real {z : Fin m → Z | 1 / 2 < |blockRatioMean C m z|} =
        ∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun z _ ↦
      ne_top_of_le_ne_top ((constProdPMF C.Q₀ m).apply_ne_top z) (Set.indicator_le_self _ _ z)]
    simp_rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    rw [← Finset.sum_filter]
    rfl
  rw [← hmeas]
  exact blockRatioMean_abs_gt_half_le C hm

private lemma sum_constProdPMF_blockRatioMean_pow_four_le {m : ℕ} (hm : 0 < m) :
    ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4 ≤
      (3 * C.chiSqWarden ^ 2 +
        |∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2|) /
          (m : ℝ) ^ 2 := by
  let μ₄ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4
  rw [sum_constProdPMF_blockRatioMean_pow_four C hm]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    calc (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (m : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hm_ge1
      _ = (m : ℝ) ^ 3 := by ring
  have hK : (μ₄ - 3 * C.chiSqWarden ^ 2) / (m : ℝ) ^ 3 ≤
      |μ₄ - 3 * C.chiSqWarden ^ 2| / (m : ℝ) ^ 2 := by
    calc
      (μ₄ - 3 * C.chiSqWarden ^ 2) / (m : ℝ) ^ 3
          ≤ |μ₄ - 3 * C.chiSqWarden ^ 2| / (m : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |μ₄ - 3 * C.chiSqWarden ^ 2| / (m : ℝ) ^ 2 := by
            rcases eq_or_lt_of_le (abs_nonneg (μ₄ - 3 * C.chiSqWarden ^ 2)) with h0 | hpos
            · simp [← h0]
            · exact div_le_div_of_nonneg_left hpos.le (by positivity) h3
  dsimp only [μ₄] at hK ⊢
  linarith [show 3 * C.chiSqWarden ^ 2 / (m : ℝ) ^ 2 +
      |μ₄ - 3 * C.chiSqWarden ^ 2| / (m : ℝ) ^ 2 =
      (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) / (m : ℝ) ^ 2 by ring]

private lemma toReal_midpointBlockPMF_mul_llrBlock_pow {m : ℕ} (hm : 0 < m)
    (k : ℕ) (z : Fin m → Z) :
    (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z) ^ k =
      ((constProdPMF C.Q₀ m z).toReal / bhattacharyyaBlock C m hm) *
        (Real.sqrt (1 + blockRatioMean C m z) * (Real.log (1 + blockRatioMean C m z)) ^ k) := by
  by_cases hQ : constProdPMF C.Q₀ m z = 0
  · simp [hQ]
  · rw [toReal_midpointBlockPMF_eq C m hm z, llrBlock_def,
      toReal_ppmBlockPMF_div_constProdPMF C hm hQ]
    ring

private lemma abs_sum_constProdPMF_taylor_sub_le
    {m : ℕ} (hm : 0 < m) (f : ℝ → ℝ) (c₁ c₂ c₃ A_in B_out : ℝ)
    (hA_nn : 0 ≤ A_in) (hB_nn : 0 ≤ B_out)
    (h_in : ∀ x : ℝ, |x| ≤ 1 / 2 → |f x - (c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)| ≤ A_in * x ^ 4)
    (h_out : ∀ z : Fin m → Z, constProdPMF C.Q₀ m z ≠ 0 →
      |f (blockRatioMean C m z) -
        (c₁ * blockRatioMean C m z + c₂ * (blockRatioMean C m z) ^ 2 +
          c₃ * (blockRatioMean C m z) ^ 3)| ≤ B_out) :
    |∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * f (blockRatioMean C m z) -
        (c₂ * C.chiSqWarden / (m : ℝ) +
          c₃ * (∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 3) / (m : ℝ) ^ 2)| ≤
      (A_in * (3 * C.chiSqWarden ^ 2 +
          |∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2|) +
        4 * B_out * (2 * (aMax C - aMin C) ^ 2) ^ 2) / (m : ℝ) ^ 2 := by
  classical
  let σ : ℝ := 2 * (aMax C - aMin C) ^ 2
  have hσ_pos : 0 < σ := by
    have hwidth : 0 < aMax C - aMin C := sub_pos.mpr (aMin_lt_aMax C)
    positivity
  let μ₃ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 3
  let μ₄ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4
  have hpoly_sum :
      ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal *
          (c₁ * blockRatioMean C m z + c₂ * (blockRatioMean C m z) ^ 2 +
            c₃ * (blockRatioMean C m z) ^ 3) =
        c₂ * C.chiSqWarden / (m : ℝ) + c₃ * μ₃ / (m : ℝ) ^ 2 := by
    have hpt : ∀ z : Fin m → Z,
        (constProdPMF C.Q₀ m z).toReal *
            (c₁ * blockRatioMean C m z + c₂ * (blockRatioMean C m z) ^ 2 +
              c₃ * (blockRatioMean C m z) ^ 3) =
          c₁ * ((constProdPMF C.Q₀ m z).toReal * blockRatioMean C m z) +
            c₂ * ((constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 2) +
            c₃ * ((constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 3) := fun z ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_constProdPMF_blockRatioMean C m, sum_constProdPMF_blockRatioMean_sq C hm,
      sum_constProdPMF_blockRatioMean_cube C hm]
    dsimp only [μ₃]; ring
  let S_in : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ |blockRatioMean C m z| ≤ 1 / 2
  let S_out : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ 1 / 2 < |blockRatioMean C m z|
  have hsplit :
      ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * f (blockRatioMean C m z) -
          (c₂ * C.chiSqWarden / (m : ℝ) + c₃ * μ₃ / (m : ℝ) ^ 2) =
        (∑ z ∈ S_in, (constProdPMF C.Q₀ m z).toReal *
            (f (blockRatioMean C m z) - (c₁ * blockRatioMean C m z +
              c₂ * (blockRatioMean C m z) ^ 2 + c₃ * (blockRatioMean C m z) ^ 3))) +
        (∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal *
            (f (blockRatioMean C m z) - (c₁ * blockRatioMean C m z +
              c₂ * (blockRatioMean C m z) ^ 2 + c₃ * (blockRatioMean C m z) ^ 3))) := by
    rw [← hpoly_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ z : Fin m → Z,
        (constProdPMF C.Q₀ m z).toReal * f (blockRatioMean C m z) -
          (constProdPMF C.Q₀ m z).toReal * (c₁ * blockRatioMean C m z +
            c₂ * (blockRatioMean C m z) ^ 2 + c₃ * (blockRatioMean C m z) ^ 3) =
          (constProdPMF C.Q₀ m z).toReal * (f (blockRatioMean C m z) -
            (c₁ * blockRatioMean C m z + c₂ * (blockRatioMean C m z) ^ 2 +
              c₃ * (blockRatioMean C m z) ^ 3)) := fun z ↦ by ring
    simp_rw [hpt]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z ↦ |blockRatioMean C m z| ≤ 1 / 2)]
    congr 2; ext z; simp [S_out]
  have h_in_bound :
      |∑ z ∈ S_in, (constProdPMF C.Q₀ m z).toReal *
          (f (blockRatioMean C m z) - (c₁ * blockRatioMean C m z +
            c₂ * (blockRatioMean C m z) ^ 2 + c₃ * (blockRatioMean C m z) ^ 3))| ≤
        A_in * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) / (m : ℝ) ^ 2 := by
    calc
      |∑ z ∈ S_in, _| ≤ ∑ z ∈ S_in, |(constProdPMF C.Q₀ m z).toReal *
            (f (blockRatioMean C m z) - (c₁ * blockRatioMean C m z +
              c₂ * (blockRatioMean C m z) ^ 2 + c₃ * (blockRatioMean C m z) ^ 3))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ S_in, (constProdPMF C.Q₀ m z).toReal * (A_in * (blockRatioMean C m z) ^ 4) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (h_in _ (Finset.mem_filter.mp hz).2)
            ENNReal.toReal_nonneg
      _ ≤ ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (A_in * (blockRatioMean C m z) ^ 4) :=
          Finset.sum_le_univ_sum_of_nonneg fun z ↦ by positivity
      _ = A_in * ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 4 := by
          simp_rw [← mul_assoc, mul_comm _ A_in, mul_assoc, ← Finset.mul_sum]
      _ ≤ A_in * ((3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_constProdPMF_blockRatioMean_pow_four_le C hm) hA_nn
      _ = _ := by ring
  have h_out_bound :
      |∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal *
          (f (blockRatioMean C m z) - (c₁ * blockRatioMean C m z +
            c₂ * (blockRatioMean C m z) ^ 2 + c₃ * (blockRatioMean C m z) ^ 3))| ≤
        (4 * B_out * σ ^ 2) / (m : ℝ) ^ 2 := by
    calc
      |∑ z ∈ S_out, _| ≤ ∑ z ∈ S_out, |(constProdPMF C.Q₀ m z).toReal *
            (f (blockRatioMean C m z) - (c₁ * blockRatioMean C m z +
              c₂ * (blockRatioMean C m z) ^ 2 + c₃ * (blockRatioMean C m z) ^ 3))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal * B_out := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          by_cases hz : constProdPMF C.Q₀ m z = 0
          · simp [hz]
          · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (h_out z hz) ENNReal.toReal_nonneg
      _ = (∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal) * B_out := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * Real.exp (-(m : ℝ) / σ)) * B_out :=
          mul_le_mul_of_nonneg_right (sum_out_constProdPMF_le_hoeffding C hm) hB_nn
      _ ≤ (2 * (2 * σ ^ 2 / (m : ℝ) ^ 2)) * B_out := by
          gcongr; exact exp_neg_div_le_inv_sq hσ_pos hm
      _ = (4 * B_out * σ ^ 2) / (m : ℝ) ^ 2 := by ring
  rw [hsplit]
  calc
    |∑ z ∈ S_in, _ + ∑ z ∈ S_out, _|
        ≤ |∑ z ∈ S_in, _| + |∑ z ∈ S_out, _| := abs_add_le _ _
    _ ≤ A_in * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) / (m : ℝ) ^ 2 +
          (4 * B_out * σ ^ 2) / (m : ℝ) ^ 2 := add_le_add h_in_bound h_out_bound
    _ = _ := by dsimp only [σ]; ring

/-- **Lemma 2 (Bhattacharyya coefficient asymptotic expansion, `O(m^-2)` form)**:
`|ρ_m - (1 - χ₂(Q₁ ‖ Q₀) / (8 m))| ≤ K / m^2` for all `m ≥ 1`. -/
theorem bhattacharyyaBlock_approx_sq :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (m : ℕ) (hm : 0 < m),
        |bhattacharyyaBlock C m hm - (1 - C.chiSqWarden / (8 * (m : ℝ)))| ≤ K / (m : ℝ) ^ 2 := by
  classical
  let σ : ℝ := 2 * (aMax C - aMin C) ^ 2
  let μ₃ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 3
  let μ₄ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4
  have haBound_nn : 0 ≤ aBound C := le_trans (abs_nonneg _) (le_max_left _ _)
  let Bmax : ℝ := 2 + aBound C / 2 + (aBound C) ^ 2 / 8 + |aBound C| ^ 3 / 16
  have hBmax_nn : 0 ≤ Bmax := by positivity
  let K : ℝ := |μ₃| / 16 + (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) +
    4 * Bmax * σ ^ 2
  refine ⟨K, by positivity, fun m hm ↦ ?_⟩
  have hρ_eq : bhattacharyyaBlock C m hm - 1 =
      ∑ z : Fin m → Z,
        (constProdPMF C.Q₀ m z).toReal * (Real.sqrt (1 + blockRatioMean C m z) - 1) := by
    calc
      bhattacharyyaBlock C m hm - 1
          = ∑ z : Fin m → Z,
              Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) -
            ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal := by
              rw [bhattacharyyaBlock_def, (constProdPMF C.Q₀ m).sum_toReal_eq_one]
      _ = ∑ z : Fin m → Z,
            (Real.sqrt ((ppmBlockPMF C.Q₀ C.Q₁ m hm z).toReal * (constProdPMF C.Q₀ m z).toReal) -
              (constProdPMF C.Q₀ m z).toReal) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ z : Fin m → Z,
            (constProdPMF C.Q₀ m z).toReal * (Real.sqrt (1 + blockRatioMean C m z) - 1) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hz : constProdPMF C.Q₀ m z = 0
          · simp [hz]
          · have hQ_pos : 0 < (constProdPMF C.Q₀ m z).toReal :=
              ENNReal.toReal_pos hz ((constProdPMF C.Q₀ m).apply_ne_top z)
            rw [toReal_ppmBlockPMF_eq_mul_one_add C hm hz,
              show (constProdPMF C.Q₀ m z).toReal * (1 + blockRatioMean C m z) *
                  (constProdPMF C.Q₀ m z).toReal =
                (constProdPMF C.Q₀ m z).toReal ^ 2 * (1 + blockRatioMean C m z) by ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ_pos.le]
            ring
  have h_in : ∀ x : ℝ, |x| ≤ 1 / 2 →
      |(Real.sqrt (1 + x) - 1) - ((1 / 2) * x + (-1 / 8) * x ^ 2 + (1 / 16) * x ^ 3)| ≤
        1 * x ^ 4 := fun x hx ↦ by
    simpa only [one_mul, show (Real.sqrt (1 + x) - 1) -
        ((1 / 2 : ℝ) * x + (-1 / 8) * x ^ 2 + (1 / 16) * x ^ 3) =
        Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) by ring] using
      sqrt_one_add_sub_cubic_le hx
  have h_out : ∀ z : Fin m → Z, constProdPMF C.Q₀ m z ≠ 0 →
      |(Real.sqrt (1 + blockRatioMean C m z) - 1) -
        ((1 / 2) * blockRatioMean C m z + (-1 / 8) * (blockRatioMean C m z) ^ 2 +
          (1 / 16) * (blockRatioMean C m z) ^ 3)| ≤ Bmax := by
    intro z hz
    set x := blockRatioMean C m z
    have hx_ge : -1 ≤ x := by linarith [one_add_blockRatioMean_nonneg C m z]
    have hsqrt_le : Real.sqrt (1 + x) ≤ 1 + x / 2 := Real.sqrt_one_add_le hx_ge
    have hsqrt_nn : 0 ≤ Real.sqrt (1 + x) := Real.sqrt_nonneg _
    have habs := abs_blockRatioMean_le_aBound C hm hz
    have hx2 : x ^ 2 ≤ (aBound C) ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hx3 : |x ^ 3| ≤ |aBound C| ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans (le_abs_self _)) 3
    have h_ab : aBound C ≤ |aBound C| := le_abs_self _
    have h_ba : |aBound C| ≤ aBound C := by rw [abs_of_nonneg haBound_nn]
    have hx3_lo : -|aBound C| ^ 3 ≤ x ^ 3 := (abs_le.mp hx3).1
    have hx3_hi : x ^ 3 ≤ |aBound C| ^ 3 := (abs_le.mp hx3).2
    have hx_lo : -aBound C ≤ x := (abs_le.mp habs).1
    have hx_hi : x ≤ aBound C := (abs_le.mp habs).2
    rw [abs_le]
    dsimp only [Bmax]
    constructor <;> linarith [sq_nonneg x]
  have hmain := abs_sum_constProdPMF_taylor_sub_le C hm (fun x ↦ Real.sqrt (1 + x) - 1)
    (1 / 2) (-1 / 8) (1 / 16) 1 Bmax zero_le_one hBmax_nn h_in h_out
  rw [← hρ_eq] at hmain
  have hμ₃ : |(1 / 16 : ℝ) * μ₃ / (m : ℝ) ^ 2| ≤ (|μ₃| / 16) / (m : ℝ) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
      abs_of_pos (by positivity : 0 < (m : ℝ) ^ 2)]
    exact le_of_eq (by ring)
  calc
    |bhattacharyyaBlock C m hm - (1 - C.chiSqWarden / (8 * (m : ℝ)))|
        = |((bhattacharyyaBlock C m hm - 1) -
            ((-1 / 8) * C.chiSqWarden / (m : ℝ) + (1 / 16) * μ₃ / (m : ℝ) ^ 2)) +
            (1 / 16) * μ₃ / (m : ℝ) ^ 2| := by congr 1; ring
    _ ≤ |(bhattacharyyaBlock C m hm - 1) -
            ((-1 / 8) * C.chiSqWarden / (m : ℝ) + (1 / 16) * μ₃ / (m : ℝ) ^ 2)| +
          |(1 / 16) * μ₃ / (m : ℝ) ^ 2| := abs_add_le _ _
    _ ≤ (1 * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) + 4 * Bmax * σ ^ 2) /
            (m : ℝ) ^ 2 + (|μ₃| / 16) / (m : ℝ) ^ 2 := add_le_add hmain hμ₃
    _ = K / (m : ℝ) ^ 2 := by dsimp only [K, μ₃, μ₄, σ]; ring

/-- **Lemma 2 (Bhattacharyya coefficient `O(m^(-3/2))` form)**. -/
theorem bhattacharyyaBlock_approx :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (m : ℕ) (hm : 0 < m),
        |bhattacharyyaBlock C m hm - (1 - C.chiSqWarden / (8 * (m : ℝ)))| ≤
          K / ((m : ℝ) * Real.sqrt m) := by
  obtain ⟨K, hK_nn, hK⟩ := bhattacharyyaBlock_approx_sq C
  refine ⟨K, hK_nn, fun m hm ↦ (hK m hm).trans ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_sqrt_le : (m : ℝ) * Real.sqrt m ≤ (m : ℝ) ^ 2 := by
    have hsq : Real.sqrt m ≤ (m : ℝ) := Real.sqrt_le_iff.mpr ⟨hm_pos.le, by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith⟩
    nlinarith
  rcases eq_or_lt_of_le hK_nn with rfl | hK_pos
  · simp
  · exact div_le_div_of_nonneg_left hK_pos.le (by positivity) hm_sqrt_le

/-- **Equation (A): Exponential approximation for `ρ_m ^ l` (additive form)**:
`|ρ_m^l - exp(-l * χ₂ / (8 m))| ≤ C_A * (l / m^2)` for all sufficiently large `m` and all `l`. -/
theorem bhattacharyyaBlock_pow_approx :
    ∃ (m₀ : ℕ) (C_A : ℝ), 0 < m₀ ∧ 0 ≤ C_A ∧
      ∀ (m l : ℕ) (hm0 : 0 < m), m₀ ≤ m →
        |bhattacharyyaBlock C m hm0 ^ l -
            Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ)))| ≤
          C_A * ((l : ℝ) / (m : ℝ) ^ 2) := by
  obtain ⟨K, hK_nn, hK⟩ := bhattacharyyaBlock_approx_sq C
  obtain ⟨m₀, hm₀_ge⟩ := exists_nat_gt (max 1 (4 * (C.chiSqWarden / 8 + K)))
  have hm₀_pos : 0 < m₀ := by
    have h1 : (1 : ℝ) < (m₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm₀_ge
    exact_mod_cast (by linarith : (0 : ℝ) < m₀)
  let C_A : ℝ := K + (C.chiSqWarden / 8) ^ 2
  refine ⟨m₀, C_A, hm₀_pos, by positivity, fun m l hm0 hm ↦ ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have hm_big : 4 * (C.chiSqWarden / 8 + K) < (m : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm₀_ge) (Nat.cast_le.mpr hm)
  set ρ := bhattacharyyaBlock C m hm0
  set a : ℝ := C.chiSqWarden / (8 * (m : ℝ))
  set b : ℝ := Real.exp (-a)
  have hρ_nn : 0 ≤ ρ := bhattacharyyaBlock_nonneg C m hm0
  have hρ_le1 : ρ ≤ 1 := bhattacharyyaBlock_le_one C m hm0
  have ha_nn : 0 ≤ a := div_nonneg C.chiSqWarden_pos.le (by positivity)
  have hb_nn : 0 ≤ b := (Real.exp_pos _).le
  have hb_le1 : b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha_nn)
  have hexp_sub : |b - (1 - a)| ≤ a ^ 2 := by
    have h1 : 1 - a ≤ b := Real.one_sub_le_exp_neg a
    have ha_le1 : a ≤ 1 := by
      have : C.chiSqWarden / 8 < (m : ℝ) / 4 := by linarith
      dsimp only [a]; rw [div_le_one (by positivity)]; nlinarith [hm_ge1]
    have h2 : b - (1 - a) ≤ a ^ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := -a)
        (by simpa [abs_of_nonneg ha_nn] using ha_le1)
      rw [abs_le] at h
      linarith [h.2]
    rw [abs_le]
    constructor <;> linarith [sq_nonneg a]
  have hstep : |ρ - b| ≤ C_A / (m : ℝ) ^ 2 := by
    have htri := abs_sub_le ρ (1 - a) b
    rw [abs_sub_comm (1 - a) b] at htri
    calc
      |ρ - b| ≤ |ρ - (1 - a)| + |b - (1 - a)| := htri
      _ ≤ K / (m : ℝ) ^ 2 + a ^ 2 := add_le_add (hK m hm0) hexp_sub
      _ = C_A / (m : ℝ) ^ 2 := by dsimp only [C_A, a]; ring
  have hpow_diff : ∀ k : ℕ, |ρ ^ k - b ^ k| ≤ (k : ℝ) * |ρ - b| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h_id : ρ ^ (k + 1) - b ^ (k + 1) = ρ * (ρ ^ k - b ^ k) + (ρ - b) * b ^ k := by ring
      rw [h_id]
      have hbk : |b ^ k| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hb_nn k)]; exact pow_le_one₀ hb_nn hb_le1
      calc
        |ρ * (ρ ^ k - b ^ k) + (ρ - b) * b ^ k|
            ≤ |ρ * (ρ ^ k - b ^ k)| + |(ρ - b) * b ^ k| := abs_add_le _ _
        _ = ρ * |ρ ^ k - b ^ k| + |ρ - b| * |b ^ k| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hρ_nn]
        _ ≤ 1 * ((k : ℝ) * |ρ - b|) + |ρ - b| * 1 := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) * |ρ - b| := by push_cast; ring
  have hb_pow : b ^ l = Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ))) := by
    dsimp only [b, a]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← hb_pow]
  calc
    |ρ ^ l - b ^ l| ≤ (l : ℝ) * |ρ - b| := hpow_diff l
    _ ≤ (l : ℝ) * (C_A / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg l)
    _ = C_A * ((l : ℝ) / (m : ℝ) ^ 2) := by ring

/-- **Equation (A): Multiplicative `(1 + O(m^-1))` approximation for `ρ_m ^ l`**:
for any `0 ≤ c₁`, when `(l : ℝ) / (m : ℝ) ≤ c₁` and `m ≥ m₀`,
`|ρ_m^l - exp(-l * χ₂ / (8 m))| ≤ exp(-l * χ₂ / (8 m)) * (C_A / m)`. -/
theorem bhattacharyyaBlock_pow_mul_approx {c₁ : ℝ} (hc₁ : 0 ≤ c₁) :
    ∃ (m₀ : ℕ) (C_A : ℝ), 0 < m₀ ∧ 0 ≤ C_A ∧
      ∀ (m l : ℕ) (hm0 : 0 < m), m₀ ≤ m → (l : ℝ) / (m : ℝ) ≤ c₁ →
        |bhattacharyyaBlock C m hm0 ^ l -
            Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ)))| ≤
          Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ))) * (C_A / (m : ℝ)) := by
  obtain ⟨m₀, C₀, hm₀, hC₀, hpow⟩ := bhattacharyyaBlock_pow_approx C
  let C_mul : ℝ := C₀ * c₁ * Real.exp (c₁ * C.chiSqWarden / 8)
  refine ⟨m₀, C_mul, hm₀, by positivity, fun m l hm0 hm hlm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1 := hpow m l hm0 hm
  have hlm_div : (l : ℝ) / (m : ℝ) ^ 2 ≤ c₁ / (m : ℝ) := by
    rw [sq, ← div_div]
    exact div_le_div_of_nonneg_right hlm hm_pos.le
  have hexp_ge : Real.exp (-(c₁ * C.chiSqWarden / 8)) ≤
      Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hexp_arg : -((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ)) =
        -((l : ℝ) / (m : ℝ)) * (C.chiSqWarden / 8) := by ring
    rw [hexp_arg]
    have hχ_nn : 0 ≤ C.chiSqWarden / 8 := div_nonneg C.chiSqWarden_pos.le (by norm_num)
    nlinarith [hlm, hχ_nn]
  have hprod : 1 ≤ Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ))) *
      Real.exp (c₁ * C.chiSqWarden / 8) := by
    calc (1 : ℝ)
        = Real.exp (-(c₁ * C.chiSqWarden / 8)) * Real.exp (c₁ * C.chiSqWarden / 8) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ))) *
            Real.exp (c₁ * C.chiSqWarden / 8) :=
          mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
  calc
    |bhattacharyyaBlock C m hm0 ^ l -
        Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ)))|
        ≤ C₀ * ((l : ℝ) / (m : ℝ) ^ 2) := h1
    _ ≤ C₀ * (c₁ / (m : ℝ)) := mul_le_mul_of_nonneg_left hlm_div hC₀
    _ = 1 * (C₀ * c₁ / (m : ℝ)) := by ring
    _ ≤ (Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ))) *
          Real.exp (c₁ * C.chiSqWarden / 8)) * (C₀ * c₁ / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = Real.exp (-((l : ℝ) * C.chiSqWarden) / (8 * (m : ℝ))) * (C_mul / (m : ℝ)) := by
        dsimp only [C_mul]; ring

/-- Helper: there exists `m₀ ≥ 2` such that `1 / 2 ≤ bhattacharyyaBlock C m hm`
for all `m ≥ m₀`. -/
private lemma bhattacharyyaBlock_ge_half_eventually :
    ∃ (m₀ : ℕ) (Kρ : ℝ), 1 < m₀ ∧ 0 ≤ Kρ ∧
      (∀ (m : ℕ) (hm : 0 < m),
        |bhattacharyyaBlock C m hm - (1 - C.chiSqWarden / (8 * (m : ℝ)))| ≤ Kρ / (m : ℝ) ^ 2) ∧
      ∀ {m : ℕ} (hm : 0 < m), m₀ ≤ m → 1 / 2 ≤ bhattacharyyaBlock C m hm := by
  obtain ⟨Kρ, hKρ_nn, hKρ⟩ := bhattacharyyaBlock_approx_sq C
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max 1 (4 * (C.chiSqWarden / 8 + Kρ)))
  have hm₀_gt1 : 1 < m₀ := by
    have : (1 : ℝ) < m₀ := lt_of_le_of_lt (le_max_left _ _) hm₀
    exact_mod_cast this
  refine ⟨m₀, Kρ, hm₀_gt1, hKρ_nn, hKρ, fun {m} hm hm_ge ↦ ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_big : 4 * (C.chiSqWarden / 8 + Kρ) < (m : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm₀) (Nat.cast_le.mpr hm_ge)
  have h1 := hKρ m hm
  rw [abs_le] at h1
  have ha : C.chiSqWarden / (8 * (m : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hm_ge1]
  have hK_le : Kρ / (m : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h4K : 4 * Kρ ≤ (m : ℝ) := by linarith [C.chiSqWarden_pos]
    have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    linarith
  linarith [h1.1]

/-- Helper extending a `K_tail / m^2` bound for `m ≥ m₀` (with `1 < m₀`) to all `m ≥ 1`. -/
private lemma extend_inv_sq_bound {m₀ : ℕ} (hm₀ : 1 < m₀) (f : ∀ m : ℕ, 0 < m → ℝ)
    {K_tail : ℝ} (hK_tail_nn : 0 ≤ K_tail)
    (hf : ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m → f m hm ≤ K_tail / (m : ℝ) ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (hm : 0 < m), f m hm ≤ K / (m : ℝ) ^ 2 := by
  let K_small : ℝ := (Finset.Ico 1 m₀).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm₀⟩⟩ fun k ↦
    if hk : 0 < k then (k : ℝ) ^ 2 * f k hk else 0
  let K : ℝ := max K_tail K_small
  refine ⟨K, le_trans hK_tail_nn (le_max_left _ _), fun m hm ↦ ?_⟩
  by_cases hm_lt : m < m₀
  · have hmem : m ∈ Finset.Ico 1 m₀ := Finset.mem_Ico.mpr ⟨hm, hm_lt⟩
    have hsup := Finset.le_sup' (fun k : ℕ ↦ if hk : 0 < k then (k : ℝ) ^ 2 * f k hk else 0) hmem
    split_ifs at hsup
    have hleK : (m : ℝ) ^ 2 * f m hm ≤ K := hsup.trans (le_max_right _ _)
    exact (le_div_iff₀ (by positivity : 0 < (m : ℝ) ^ 2)).mpr (by linarith)
  · push Not at hm_lt
    exact (hf m hm hm_lt).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

/-- **Appendix G.1 (Mean of `C_m` under `H_m`)**:
`|E_{H_m}[C_m]| ≤ C₁ / m^2` for all `m ≥ 1`. -/
theorem midpoint_llrBlock_mean_approx :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (m : ℕ) (hm : 0 < m),
        |∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * llrBlock C m hm z| ≤
          K / (m : ℝ) ^ 2 := by
  classical
  obtain ⟨m₀, _, hm₀_gt1, _, _, hρ_half⟩ := bhattacharyyaBlock_ge_half_eventually C
  let σ : ℝ := 2 * (aMax C - aMin C) ^ 2
  let μ₃ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 3
  let μ₄ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4
  have haBound_nn : 0 ≤ aBound C := le_trans (abs_nonneg _) (le_max_left _ _)
  let Bmax : ℝ := max 2 (Real.sqrt (1 + aBound C) * (1 + aBound C)) +
    aBound C + |aBound C| ^ 3 / 24
  have hBmax_nn : 0 ≤ Bmax := by positivity
  let K_num : ℝ := |μ₃| / 24 + 10 * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) +
    4 * Bmax * σ ^ 2
  refine extend_inv_sq_bound hm₀_gt1
    (fun m hm ↦ |∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * llrBlock C m hm z|)
    (by positivity : 0 ≤ 2 * K_num) fun m hm hm_ge ↦ ?_
  have hρ_ge : 1 / 2 ≤ bhattacharyyaBlock C m hm := hρ_half hm hm_ge
  have hρ_pos : 0 < bhattacharyyaBlock C m hm := by linarith
  have hrew : ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * llrBlock C m hm z =
      (bhattacharyyaBlock C m hm)⁻¹ *
        ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal *
          (Real.sqrt (1 + blockRatioMean C m z) * Real.log (1 + blockRatioMean C m z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hid := toReal_midpointBlockPMF_mul_llrBlock_pow C hm 1 z
    simp only [pow_one] at hid; rw [hid]; ring
  have h_in : ∀ x : ℝ, |x| ≤ 1 / 2 →
      |Real.sqrt (1 + x) * Real.log (1 + x) - (1 * x + 0 * x ^ 2 + (-1 / 24) * x ^ 3)| ≤
        10 * x ^ 4 := fun x hx ↦ by
    simpa only [one_mul, zero_mul, add_zero, show (-1 / 24 : ℝ) * x ^ 3 = -(x ^ 3 / 24) by ring,
      ← sub_eq_add_neg] using abs_sqrt_mul_log_one_add_sub_approx_le hx
  have h_out : ∀ z : Fin m → Z, constProdPMF C.Q₀ m z ≠ 0 →
      |Real.sqrt (1 + blockRatioMean C m z) * Real.log (1 + blockRatioMean C m z) -
        (1 * blockRatioMean C m z + 0 * (blockRatioMean C m z) ^ 2 +
          (-1 / 24) * (blockRatioMean C m z) ^ 3)| ≤ Bmax := by
    intro z hz
    have hu_nn : 0 ≤ 1 + blockRatioMean C m z := one_add_blockRatioMean_nonneg C m z
    have h1 := sqrt_mul_abs_log_pow_le hu_nn 1
    simp only [pow_one, Nat.cast_one, mul_one] at h1
    have habs := abs_blockRatioMean_le_aBound C hm hz
    have hu_le : 1 + blockRatioMean C m z ≤ 1 + aBound C := by linarith [(abs_le.mp habs).2]
    have hterm1 : |Real.sqrt (1 + blockRatioMean C m z) * Real.log (1 + blockRatioMean C m z)| ≤
        max 2 (Real.sqrt (1 + aBound C) * (1 + aBound C)) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine h1.trans (max_le_max_left 2 ?_)
      exact mul_le_mul (Real.sqrt_le_sqrt hu_le) hu_le hu_nn (Real.sqrt_nonneg _)
    have h3 : |(blockRatioMean C m z) ^ 3 / 24| ≤ |aBound C| ^ 3 / 24 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (habs.trans (le_abs_self _)) 3) (by norm_num)
    have h2 : |1 * blockRatioMean C m z + 0 * (blockRatioMean C m z) ^ 2 +
        (-1 / 24) * (blockRatioMean C m z) ^ 3| ≤ aBound C + |aBound C| ^ 3 / 24 := by
      rw [show 1 * blockRatioMean C m z + 0 * (blockRatioMean C m z) ^ 2 +
          (-1 / 24) * (blockRatioMean C m z) ^ 3 =
          blockRatioMean C m z - (blockRatioMean C m z) ^ 3 / 24 by ring]
      exact (abs_sub _ _).trans (add_le_add habs h3)
    exact ((abs_sub _ _).trans (add_le_add hterm1 h2)).trans_eq (by dsimp only [Bmax]; ring)
  have hmain := abs_sum_constProdPMF_taylor_sub_le C hm
    (fun x ↦ Real.sqrt (1 + x) * Real.log (1 + x))
    1 0 (-1 / 24) 10 Bmax (by norm_num) hBmax_nn h_in h_out
  have hμ₃ : |(-1 / 24 : ℝ) * μ₃ / (m : ℝ) ^ 2| ≤ (|μ₃| / 24) / (m : ℝ) ^ 2 := by
    rw [abs_div, abs_mul, show |(-1 / 24 : ℝ)| = 1 / 24 by norm_num,
      abs_of_pos (by positivity : 0 < (m : ℝ) ^ 2)]
    exact le_of_eq (by ring)
  have hnum_bound :
      |∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal *
          (Real.sqrt (1 + blockRatioMean C m z) * Real.log (1 + blockRatioMean C m z))| ≤
        K_num / (m : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) * C.chiSqWarden / (m : ℝ) = 0 := by ring
    rw [h0, zero_add] at hmain
    calc
      |∑ z : Fin m → Z, _|
          = |(∑ z : Fin m → Z, _ - (-1 / 24) * μ₃ / (m : ℝ) ^ 2) +
              (-1 / 24) * μ₃ / (m : ℝ) ^ 2| := by congr 1; ring
      _ ≤ |∑ z : Fin m → Z, _ - (-1 / 24) * μ₃ / (m : ℝ) ^ 2| +
            |(-1 / 24) * μ₃ / (m : ℝ) ^ 2| := abs_add_le _ _
      _ ≤ (10 * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) + 4 * Bmax * σ ^ 2) /
              (m : ℝ) ^ 2 + (|μ₃| / 24) / (m : ℝ) ^ 2 := add_le_add hmain hμ₃
      _ = K_num / (m : ℝ) ^ 2 := by dsimp only [K_num, μ₃, μ₄, σ]; ring
  rw [hrew, abs_mul, abs_inv, abs_of_pos hρ_pos]
  have hinv_le : (bhattacharyyaBlock C m hm)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hρ_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  calc
    (bhattacharyyaBlock C m hm)⁻¹ * |∑ z : Fin m → Z, _|
        ≤ 2 * (K_num / (m : ℝ) ^ 2) := mul_le_mul hinv_le hnum_bound (abs_nonneg _) (by norm_num)
    _ = (2 * K_num) / (m : ℝ) ^ 2 := by ring

/-- **Appendix G.2 (Variance of `C_m` under `H_m`)**:
`|Var_{H_m}(C_m) - χ₂(Q₁ ‖ Q₀) / m| ≤ C₂ / m^2` for all `m ≥ 1`. -/
theorem midpoint_llrBlock_variance_approx :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (m : ℕ) (hm : 0 < m),
        |∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
              (llrBlock C m hm z -
                ∑ w : Fin m → Z, (midpointBlockPMF C m hm w).toReal * llrBlock C m hm w) ^ 2 -
            C.chiSqWarden / (m : ℝ)| ≤ K / (m : ℝ) ^ 2 := by
  classical
  obtain ⟨m₀, Kρ, hm₀_gt1, hKρ_nn, hKρ, hρ_half⟩ := bhattacharyyaBlock_ge_half_eventually C
  obtain ⟨K₁, _, hK₁⟩ := midpoint_llrBlock_mean_approx C
  let σ : ℝ := 2 * (aMax C - aMin C) ^ 2
  let μ₃ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 3
  let μ₄ : ℝ := ∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4
  have haBound_nn : 0 ≤ aBound C := le_trans (abs_nonneg _) (le_max_left _ _)
  let Bmax2 : ℝ := max 16 (Real.sqrt (1 + aBound C) * (1 + aBound C) ^ 2) +
    (aBound C) ^ 2 + |aBound C| ^ 3 / 2
  have hBmax2_nn : 0 ≤ Bmax2 := by positivity
  let K₂_num : ℝ := |μ₃| / 2 + 24 * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) +
    4 * Bmax2 * σ ^ 2
  let K_tail : ℝ := 2 * K₂_num + 2 * C.chiSqWarden * (C.chiSqWarden / 8 + Kρ) + K₁ ^ 2
  have hK_tail_nn : 0 ≤ K_tail := by
    have hχ_nn : 0 ≤ C.chiSqWarden := C.chiSqWarden_pos.le
    positivity
  refine extend_inv_sq_bound hm₀_gt1
    (fun m hm ↦ |∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
      (llrBlock C m hm z -
        ∑ w : Fin m → Z, (midpointBlockPMF C m hm w).toReal * llrBlock C m hm w) ^ 2 -
      C.chiSqWarden / (m : ℝ)|) hK_tail_nn fun m hm hm_ge ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hρ_ge : 1 / 2 ≤ bhattacharyyaBlock C m hm := hρ_half hm hm_ge
  have hρ_pos : 0 < bhattacharyyaBlock C m hm := by linarith
  set μ_C : ℝ := ∑ w : Fin m → Z, (midpointBlockPMF C m hm w).toReal * llrBlock C m hm w
  have hvar_id :
      ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z - μ_C) ^ 2 =
        (∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z) ^ 2) -
          μ_C ^ 2 := by
    have hpt : ∀ z : Fin m → Z,
        (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z - μ_C) ^ 2 =
          (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z) ^ 2 -
            2 * μ_C * ((midpointBlockPMF C m hm z).toReal * llrBlock C m hm z) +
            μ_C ^ 2 * (midpointBlockPMF C m hm z).toReal := fun z ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (midpointBlockPMF C m hm).sum_toReal_eq_one]
    change _ - 2 * μ_C * μ_C + μ_C ^ 2 * 1 = _
    ring
  have hrew2 :
      ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z) ^ 2 =
        (bhattacharyyaBlock C m hm)⁻¹ *
          ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal *
            (Real.sqrt (1 + blockRatioMean C m z) * (Real.log (1 + blockRatioMean C m z)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [toReal_midpointBlockPMF_mul_llrBlock_pow C hm 2 z]; ring
  have h_in : ∀ x : ℝ, |x| ≤ 1 / 2 →
      |Real.sqrt (1 + x) * (Real.log (1 + x)) ^ 2 - (0 * x + 1 * x ^ 2 + (-1 / 2) * x ^ 3)| ≤
        24 * x ^ 4 := fun x hx ↦ by
    simpa only [zero_mul, one_mul, zero_add, show (-1 / 2 : ℝ) * x ^ 3 = -(x ^ 3 / 2) by ring,
      ← sub_eq_add_neg] using abs_sqrt_mul_sq_log_one_add_sub_approx_le hx
  have h_out : ∀ z : Fin m → Z, constProdPMF C.Q₀ m z ≠ 0 →
      |Real.sqrt (1 + blockRatioMean C m z) * (Real.log (1 + blockRatioMean C m z)) ^ 2 -
        (0 * blockRatioMean C m z + 1 * (blockRatioMean C m z) ^ 2 +
          (-1 / 2) * (blockRatioMean C m z) ^ 3)| ≤ Bmax2 := by
    intro z hz
    have hu_nn : 0 ≤ 1 + blockRatioMean C m z := one_add_blockRatioMean_nonneg C m z
    have h1 := sqrt_mul_abs_log_pow_le hu_nn 2
    have h4sq : (2 * ((2 : ℕ) : ℝ)) ^ 2 = 16 := by norm_num
    rw [h4sq] at h1
    have habs := abs_blockRatioMean_le_aBound C hm hz
    have hu_le : 1 + blockRatioMean C m z ≤ 1 + aBound C := by linarith [(abs_le.mp habs).2]
    have hterm1 : |Real.sqrt (1 + blockRatioMean C m z) *
        (Real.log (1 + blockRatioMean C m z)) ^ 2| ≤
        max 16 (Real.sqrt (1 + aBound C) * (1 + aBound C) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_pow]
      refine h1.trans (max_le_max_left 16 ?_)
      exact mul_le_mul (Real.sqrt_le_sqrt hu_le) (pow_le_pow_left₀ hu_nn hu_le 2) (by positivity)
        (Real.sqrt_nonneg _)
    have hsq2 : |(blockRatioMean C m z) ^ 2| ≤ (aBound C) ^ 2 := by
      rw [abs_pow, sq_abs, ← sq_abs (blockRatioMean C m z)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h3 : |(blockRatioMean C m z) ^ 3 / 2| ≤ |aBound C| ^ 3 / 2 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (habs.trans (le_abs_self _)) 3) (by norm_num)
    have h2 : |0 * blockRatioMean C m z + 1 * (blockRatioMean C m z) ^ 2 +
        (-1 / 2) * (blockRatioMean C m z) ^ 3| ≤ (aBound C) ^ 2 + |aBound C| ^ 3 / 2 := by
      rw [show 0 * blockRatioMean C m z + 1 * (blockRatioMean C m z) ^ 2 +
          (-1 / 2) * (blockRatioMean C m z) ^ 3 =
          (blockRatioMean C m z) ^ 2 - (blockRatioMean C m z) ^ 3 / 2 by ring]
      exact (abs_sub _ _).trans (add_le_add hsq2 h3)
    exact ((abs_sub _ _).trans (add_le_add hterm1 h2)).trans_eq (by dsimp only [Bmax2]; ring)
  have hmain := abs_sum_constProdPMF_taylor_sub_le C hm
    (fun x ↦ Real.sqrt (1 + x) * (Real.log (1 + x)) ^ 2)
    0 1 (-1 / 2) 24 Bmax2 (by norm_num) hBmax2_nn h_in h_out
  set num := ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal *
    (Real.sqrt (1 + blockRatioMean C m z) * (Real.log (1 + blockRatioMean C m z)) ^ 2)
  have hnum_diff : |num - C.chiSqWarden / (m : ℝ)| ≤ K₂_num / (m : ℝ) ^ 2 := by
    have hμ₃ : |(-1 / 2 : ℝ) * μ₃ / (m : ℝ) ^ 2| ≤ (|μ₃| / 2) / (m : ℝ) ^ 2 := by
      rw [abs_div, abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num,
        abs_of_pos (by positivity : 0 < (m : ℝ) ^ 2)]
      exact le_of_eq (by ring)
    have h1m : (1 : ℝ) * C.chiSqWarden / (m : ℝ) = C.chiSqWarden / (m : ℝ) := by ring
    rw [h1m] at hmain
    calc
      |num - C.chiSqWarden / (m : ℝ)|
          = |(num - (C.chiSqWarden / (m : ℝ) + (-1 / 2) * μ₃ / (m : ℝ) ^ 2)) +
              (-1 / 2) * μ₃ / (m : ℝ) ^ 2| := by congr 1; ring
      _ ≤ |num - (C.chiSqWarden / (m : ℝ) + (-1 / 2) * μ₃ / (m : ℝ) ^ 2)| +
            |(-1 / 2) * μ₃ / (m : ℝ) ^ 2| := abs_add_le _ _
      _ ≤ (24 * (3 * C.chiSqWarden ^ 2 + |μ₄ - 3 * C.chiSqWarden ^ 2|) + 4 * Bmax2 * σ ^ 2) /
              (m : ℝ) ^ 2 + (|μ₃| / 2) / (m : ℝ) ^ 2 := add_le_add hmain hμ₃
      _ = K₂_num / (m : ℝ) ^ 2 := by dsimp only [K₂_num, μ₃, μ₄, σ]; ring
  have hinv_le : (bhattacharyyaBlock C m hm)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hρ_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hinv_diff : |(bhattacharyyaBlock C m hm)⁻¹ - 1| ≤
      2 * (C.chiSqWarden / 8 + Kρ) / (m : ℝ) := by
    have h1mρ : |1 - bhattacharyyaBlock C m hm| ≤ (C.chiSqWarden / 8 + Kρ) / (m : ℝ) := by
      have hKm1 : Kρ / (m : ℝ) ^ 2 ≤ Kρ / (m : ℝ) := by
        rcases eq_or_lt_of_le hKρ_nn with h0 | hpos
        · simp [← h0]
        · exact div_le_div_of_nonneg_left hKρ_nn hm_pos (by nlinarith)
      calc
        |1 - bhattacharyyaBlock C m hm|
            = |(1 - C.chiSqWarden / (8 * (m : ℝ)) - bhattacharyyaBlock C m hm) +
                C.chiSqWarden / (8 * (m : ℝ))| := by congr 1; ring
        _ ≤ |(1 - C.chiSqWarden / (8 * (m : ℝ))) - bhattacharyyaBlock C m hm| +
              |C.chiSqWarden / (8 * (m : ℝ))| := abs_add_le _ _
        _ ≤ Kρ / (m : ℝ) ^ 2 + (C.chiSqWarden / 8) / (m : ℝ) := by
              rw [abs_sub_comm (1 - C.chiSqWarden / (8 * (m : ℝ)))]
              gcongr
              · exact hKρ m hm
              · rw [abs_of_nonneg (div_nonneg C.chiSqWarden_pos.le (by positivity))]
                exact le_of_eq (by ring)
        _ ≤ Kρ / (m : ℝ) + (C.chiSqWarden / 8) / (m : ℝ) := add_le_add_left hKm1 _
        _ = (C.chiSqWarden / 8 + Kρ) / (m : ℝ) := by ring
    rw [show (bhattacharyyaBlock C m hm)⁻¹ - 1 =
        (1 - bhattacharyyaBlock C m hm) / bhattacharyyaBlock C m hm by
      field_simp [hρ_pos.ne'], abs_div, abs_of_pos hρ_pos]
    calc
      |1 - bhattacharyyaBlock C m hm| / bhattacharyyaBlock C m hm
          ≤ |1 - bhattacharyyaBlock C m hm| * 2 := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)
      _ ≤ ((C.chiSqWarden / 8 + Kρ) / (m : ℝ)) * 2 := by gcongr
      _ = 2 * (C.chiSqWarden / 8 + Kρ) / (m : ℝ) := by ring
  have hμ_sq : μ_C ^ 2 ≤ K₁ ^ 2 / (m : ℝ) ^ 2 := by
    have h_pow : μ_C ^ 2 ≤ (K₁ / (m : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs μ_C]; exact pow_le_pow_left₀ (abs_nonneg _) (hK₁ m hm) 2
    have hm4 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by
      calc (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 :=
            le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [hm_ge1])
        _ = (m : ℝ) ^ 4 := by ring
    calc
      μ_C ^ 2 ≤ K₁ ^ 2 / (m : ℝ) ^ 4 := by
            simpa only [div_pow, show ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) ^ 4 by ring] using h_pow
      _ ≤ K₁ ^ 2 / (m : ℝ) ^ 2 := by
            rcases eq_or_lt_of_le (sq_nonneg K₁) with h0 | hpos
            · simp [← h0]
            · exact div_le_div_of_nonneg_left (sq_nonneg K₁) (by positivity) hm4
  rw [hvar_id, hrew2]
  have hid3 : (bhattacharyyaBlock C m hm)⁻¹ * num - μ_C ^ 2 - C.chiSqWarden / (m : ℝ) =
      (bhattacharyyaBlock C m hm)⁻¹ * (num - C.chiSqWarden / (m : ℝ)) +
        ((bhattacharyyaBlock C m hm)⁻¹ - 1) * (C.chiSqWarden / (m : ℝ)) - μ_C ^ 2 := by ring
  rw [hid3]
  have hχ_nn : 0 ≤ C.chiSqWarden / (m : ℝ) := div_nonneg C.chiSqWarden_pos.le hm_pos.le
  calc
    |(bhattacharyyaBlock C m hm)⁻¹ * (num - C.chiSqWarden / (m : ℝ)) +
        ((bhattacharyyaBlock C m hm)⁻¹ - 1) * (C.chiSqWarden / (m : ℝ)) - μ_C ^ 2|
        ≤ |(bhattacharyyaBlock C m hm)⁻¹ * (num - C.chiSqWarden / (m : ℝ))| +
            |((bhattacharyyaBlock C m hm)⁻¹ - 1) * (C.chiSqWarden / (m : ℝ))| +
            |μ_C ^ 2| := by
          have h1 := abs_sub ((bhattacharyyaBlock C m hm)⁻¹ * (num - C.chiSqWarden / (m : ℝ)) +
              ((bhattacharyyaBlock C m hm)⁻¹ - 1) * (C.chiSqWarden / (m : ℝ))) (μ_C ^ 2)
          have h2 := abs_add_le ((bhattacharyyaBlock C m hm)⁻¹ * (num - C.chiSqWarden / (m : ℝ)))
            (((bhattacharyyaBlock C m hm)⁻¹ - 1) * (C.chiSqWarden / (m : ℝ)))
          linarith
    _ = (bhattacharyyaBlock C m hm)⁻¹ * |num - C.chiSqWarden / (m : ℝ)| +
          |(bhattacharyyaBlock C m hm)⁻¹ - 1| * (C.chiSqWarden / (m : ℝ)) + μ_C ^ 2 := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hρ_pos.le), abs_mul,
            abs_of_nonneg hχ_nn, abs_of_nonneg (sq_nonneg μ_C)]
    _ ≤ 2 * (K₂_num / (m : ℝ) ^ 2) +
          (2 * (C.chiSqWarden / 8 + Kρ) / (m : ℝ)) * (C.chiSqWarden / (m : ℝ)) +
          K₁ ^ 2 / (m : ℝ) ^ 2 := by
          gcongr
    _ = K_tail / (m : ℝ) ^ 2 := by dsimp only [K_tail]; ring

/-- **Appendix G.3 (Centered third absolute moment of `C_m` under `H_m`)**:
`E_{H_m}[|C_m - E_{H_m}[C_m]|^3] ≤ C₃ / (m * √m)` for all `m ≥ 1`. -/
theorem midpoint_llrBlock_abs_cube_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (m : ℕ) (hm : 0 < m),
        ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
            |llrBlock C m hm z -
              ∑ w : Fin m → Z, (midpointBlockPMF C m hm w).toReal * llrBlock C m hm w| ^ 3 ≤
          K / ((m : ℝ) * Real.sqrt m) := by
  classical
  obtain ⟨m₀, _, hm₀_gt1, _, _, hρ_half⟩ := bhattacharyyaBlock_ge_half_eventually C
  obtain ⟨K₁, _, hK₁⟩ := midpoint_llrBlock_mean_approx C
  let σ : ℝ := 2 * (aMax C - aMin C) ^ 2
  have hσ_pos : 0 < σ := by
    have hwidth : 0 < aMax C - aMin C := sub_pos.mpr (aMin_lt_aMax C)
    positivity
  let C₃_B : ℝ := Real.sqrt (C.chiSqWarden *
    (3 * C.chiSqWarden ^ 2 +
      |∑ z : Z, (C.Q₀ z).toReal * (singleLetterA C z) ^ 4 - 3 * C.chiSqWarden ^ 2|))
  let Bmax3 : ℝ := max 216 (Real.sqrt (1 + aBound C) * (1 + aBound C) ^ 3)
  have haBound_nn : 0 ≤ aBound C := le_trans (abs_nonneg _) (le_max_left _ _)
  have hBmax3_nn : 0 ≤ Bmax3 := by positivity
  let K_tail : ℝ := 4 * (2 * (16 * C₃_B + 4 * Bmax3 * σ ^ 2)) + 4 * K₁ ^ 3
  let g : ℕ → ℝ := fun k ↦
    if hk : 0 < k then
      ((k : ℝ) * Real.sqrt k) *
        ∑ z : Fin k → Z, (midpointBlockPMF C k hk z).toReal *
          |llrBlock C k hk z -
            ∑ w : Fin k → Z, (midpointBlockPMF C k hk w).toReal * llrBlock C k hk w| ^ 3
    else 0
  let K_small : ℝ := (Finset.Ico 1 m₀).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm₀_gt1⟩⟩ g
  let K : ℝ := max K_tail K_small
  refine ⟨K, le_trans (by positivity) (le_max_left _ _), fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hm_lt : m < m₀
  · have hmem : m ∈ Finset.Ico 1 m₀ := Finset.mem_Ico.mpr ⟨hm, hm_lt⟩
    have hsup : g m ≤ K_small := Finset.le_sup' g hmem
    have hgm : g m = ((m : ℝ) * Real.sqrt m) *
        ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
          |llrBlock C m hm z -
            ∑ w : Fin m → Z, (midpointBlockPMF C m hm w).toReal * llrBlock C m hm w| ^ 3 := by
      dsimp only [g]; split_ifs; rfl
    rw [hgm] at hsup
    have hleK : ((m : ℝ) * Real.sqrt m) *
        ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
          |llrBlock C m hm z -
            ∑ w : Fin m → Z, (midpointBlockPMF C m hm w).toReal * llrBlock C m hm w| ^ 3 ≤ K :=
      hsup.trans (le_max_right K_tail K_small)
    exact (le_div_iff₀ (by positivity : 0 < (m : ℝ) * Real.sqrt m)).mpr (by linarith)
  · push Not at hm_lt
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_sqrt_le : (m : ℝ) * Real.sqrt m ≤ (m : ℝ) ^ 2 := by
      have hsq : Real.sqrt m ≤ (m : ℝ) := Real.sqrt_le_iff.mpr ⟨hm_pos.le, by nlinarith⟩
      nlinarith
    have hρ_ge : 1 / 2 ≤ bhattacharyyaBlock C m hm := hρ_half hm hm_lt
    have hρ_pos : 0 < bhattacharyyaBlock C m hm := by linarith
    have hinv_le : (bhattacharyyaBlock C m hm)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hρ_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    set μ_C : ℝ := ∑ w : Fin m → Z, (midpointBlockPMF C m hm w).toReal * llrBlock C m hm w
    have htri_sum :
        ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * |llrBlock C m hm z - μ_C| ^ 3 ≤
          4 * ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * |llrBlock C m hm z| ^ 3 +
            4 * |μ_C| ^ 3 := by
      have h_tri3 : ∀ a b : ℝ, |a - b| ^ 3 ≤ 4 * |a| ^ 3 + 4 * |b| ^ 3 := fun a b ↦ by
        have h1 : |a - b| ≤ |a| + |b| := abs_sub _ _
        have h2 : (|a| + |b|) ^ 3 ≤ 4 * |a| ^ 3 + 4 * |b| ^ 3 := by
          nlinarith [abs_nonneg a, abs_nonneg b, sq_nonneg (|a| - |b|)]
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 3).trans h2
      calc
        ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * |llrBlock C m hm z - μ_C| ^ 3
            ≤ ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
                (4 * |llrBlock C m hm z| ^ 3 + 4 * |μ_C| ^ 3) :=
              Finset.sum_le_sum fun z _ ↦
                mul_le_mul_of_nonneg_left (h_tri3 _ _) ENNReal.toReal_nonneg
        _ = 4 * ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * |llrBlock C m hm z| ^ 3 +
              4 * |μ_C| ^ 3 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc,
              ← Finset.mul_sum]
            rw [← Finset.sum_mul, (midpointBlockPMF C m hm).sum_toReal_eq_one, one_mul]
    have hrew3 :
        ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * |llrBlock C m hm z| ^ 3 =
          (bhattacharyyaBlock C m hm)⁻¹ *
            ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal *
              (Real.sqrt (1 + blockRatioMean C m z) *
                |Real.log (1 + blockRatioMean C m z)| ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hQ : constProdPMF C.Q₀ m z = 0
      · simp [hQ]
      · rw [toReal_midpointBlockPMF_eq C m hm z, llrBlock_def,
          toReal_ppmBlockPMF_div_constProdPMF C hm hQ]; ring
    let S_in : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ |blockRatioMean C m z| ≤ 1 / 2
    let S_out : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ 1 / 2 < |blockRatioMean C m z|
    have hsplit :
        ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal *
            (Real.sqrt (1 + blockRatioMean C m z) * |Real.log (1 + blockRatioMean C m z)| ^ 3) =
          (∑ z ∈ S_in, (constProdPMF C.Q₀ m z).toReal *
              (Real.sqrt (1 + blockRatioMean C m z) * |Real.log (1 + blockRatioMean C m z)| ^ 3)) +
          (∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal *
              (Real.sqrt (1 + blockRatioMean C m z) *
                |Real.log (1 + blockRatioMean C m z)| ^ 3)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z ↦ |blockRatioMean C m z| ≤ 1 / 2)]
      congr 2; ext z; simp [S_out]
    have h_in_pt : ∀ {x : ℝ}, |x| ≤ 1 / 2 →
        Real.sqrt (1 + x) * |Real.log (1 + x)| ^ 3 ≤ 16 * |x| ^ 3 := fun {x} hx ↦ by
      have hx_lt1 : |-x| < 1 := by rw [abs_neg]; linarith
      have hlg_lin : |Real.log (1 + x)| ≤ 2 * |x| := by
        have h := Real.abs_log_sub_add_sum_range_le hx_lt1 0
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_neg_eq_add, pow_one,
          abs_neg] at h
        have hden : (1 / 2 : ℝ) ≤ 1 - |x| := by linarith
        calc |Real.log (1 + x)| ≤ |x| / (1 - |x|) := h
          _ ≤ |x| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg x) (by norm_num) hden
          _ = 2 * |x| := by ring
      have hsqrt_le : Real.sqrt (1 + x) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(abs_le.mp hx).2]⟩
      calc Real.sqrt (1 + x) * |Real.log (1 + x)| ^ 3
          ≤ 2 * (2 * |x|) ^ 3 :=
            mul_le_mul hsqrt_le (pow_le_pow_left₀ (abs_nonneg _) hlg_lin 3)
              (by positivity) (by norm_num)
        _ = 16 * |x| ^ 3 := by ring
    have h_in_bound :
        ∑ z ∈ S_in, (constProdPMF C.Q₀ m z).toReal *
            (Real.sqrt (1 + blockRatioMean C m z) * |Real.log (1 + blockRatioMean C m z)| ^ 3) ≤
          (16 * C₃_B) / ((m : ℝ) * Real.sqrt m) := by
      calc
        ∑ z ∈ S_in, _ ≤ ∑ z ∈ S_in,
              (constProdPMF C.Q₀ m z).toReal * (16 * |blockRatioMean C m z| ^ 3) :=
            Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left
              (h_in_pt (Finset.mem_filter.mp hz).2) ENNReal.toReal_nonneg
        _ ≤ ∑ z : Fin m → Z,
              (constProdPMF C.Q₀ m z).toReal * (16 * |blockRatioMean C m z| ^ 3) :=
            Finset.sum_le_univ_sum_of_nonneg fun z ↦ by positivity
        _ = 16 * ∑ z : Fin m → Z,
              (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ^ 3 := by
            simp_rw [← mul_assoc, mul_comm _ (16 : ℝ), mul_assoc, ← Finset.mul_sum]
        _ ≤ 16 * (C₃_B / ((m : ℝ) * Real.sqrt m)) :=
            mul_le_mul_of_nonneg_left
              (sum_constProdPMF_abs_blockRatioMean_cube_le_const C hm) (by norm_num)
        _ = (16 * C₃_B) / ((m : ℝ) * Real.sqrt m) := by ring
    have h_out_bound :
        ∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal *
            (Real.sqrt (1 + blockRatioMean C m z) * |Real.log (1 + blockRatioMean C m z)| ^ 3) ≤
          (4 * Bmax3 * σ ^ 2) / ((m : ℝ) * Real.sqrt m) := by
      calc
        ∑ z ∈ S_out, _ ≤ ∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal * Bmax3 := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            by_cases hz : constProdPMF C.Q₀ m z = 0
            · simp [hz]
            · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hu_nn : 0 ≤ 1 + blockRatioMean C m z := one_add_blockRatioMean_nonneg C m z
              have h1 := sqrt_mul_abs_log_pow_le hu_nn 3
              have h6pow : (2 * ((3 : ℕ) : ℝ)) ^ 3 = 216 := by norm_num
              rw [h6pow] at h1
              have habs := abs_blockRatioMean_le_aBound C hm hz
              have hu_le : 1 + blockRatioMean C m z ≤ 1 + aBound C := by
                linarith [(abs_le.mp habs).2]
              refine h1.trans (max_le_max_left 216 ?_)
              exact mul_le_mul (Real.sqrt_le_sqrt hu_le) (pow_le_pow_left₀ hu_nn hu_le 3)
                (by positivity) (Real.sqrt_nonneg _)
        _ = (∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal) * Bmax3 := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * Real.exp (-(m : ℝ) / σ)) * Bmax3 :=
            mul_le_mul_of_nonneg_right (sum_out_constProdPMF_le_hoeffding C hm) hBmax3_nn
        _ ≤ (2 * (2 * σ ^ 2 / (m : ℝ) ^ 2)) * Bmax3 := by
            gcongr; exact exp_neg_div_le_inv_sq hσ_pos hm
        _ = (4 * Bmax3 * σ ^ 2) / (m : ℝ) ^ 2 := by ring
        _ ≤ (4 * Bmax3 * σ ^ 2) / ((m : ℝ) * Real.sqrt m) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hm_sqrt_le
    have hμ_cube : |μ_C| ^ 3 ≤ K₁ ^ 3 / ((m : ℝ) * Real.sqrt m) := by
      have h_pow : |μ_C| ^ 3 ≤ (K₁ / (m : ℝ) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (hK₁ m hm) 3
      have hm_pow : (m : ℝ) * Real.sqrt m ≤ (m : ℝ) ^ 6 :=
        hm_sqrt_le.trans (pow_le_pow_right₀ hm_ge1 (by norm_num))
      calc
        |μ_C| ^ 3 ≤ K₁ ^ 3 / (m : ℝ) ^ 6 := by
            simpa only [div_pow, show ((m : ℝ) ^ 2) ^ 3 = (m : ℝ) ^ 6 by ring] using h_pow
        _ ≤ K₁ ^ 3 / ((m : ℝ) * Real.sqrt m) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hm_pow
    have hraw : ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * |llrBlock C m hm z| ^ 3 ≤
        (2 * (16 * C₃_B + 4 * Bmax3 * σ ^ 2)) / ((m : ℝ) * Real.sqrt m) := by
      rw [hrew3, hsplit]
      calc
        (bhattacharyyaBlock C m hm)⁻¹ * (∑ z ∈ S_in, _ + ∑ z ∈ S_out, _)
            ≤ 2 * ((16 * C₃_B) / ((m : ℝ) * Real.sqrt m) +
                (4 * Bmax3 * σ ^ 2) / ((m : ℝ) * Real.sqrt m)) := by
              refine mul_le_mul hinv_le (add_le_add h_in_bound h_out_bound) ?_ (by norm_num)
              exact add_nonneg
                (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
                  (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (abs_nonneg _) 3)))
                (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
                  (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (abs_nonneg _) 3)))
        _ = (2 * (16 * C₃_B + 4 * Bmax3 * σ ^ 2)) / ((m : ℝ) * Real.sqrt m) := by ring
    calc
      ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * |llrBlock C m hm z - μ_C| ^ 3
          ≤ 4 * ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * |llrBlock C m hm z| ^ 3 +
              4 * |μ_C| ^ 3 := htri_sum
      _ ≤ 4 * ((2 * (16 * C₃_B + 4 * Bmax3 * σ ^ 2)) / ((m : ℝ) * Real.sqrt m)) +
            4 * (K₁ ^ 3 / ((m : ℝ) * Real.sqrt m)) := by gcongr
      _ = K_tail / ((m : ℝ) * Real.sqrt m) := by dsimp only [K_tail]; ring
      _ ≤ K / ((m : ℝ) * Real.sqrt m) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

end BhattacharyyaAndLLRAsymptotics

end Papers.arxiv_2609_24675

end
