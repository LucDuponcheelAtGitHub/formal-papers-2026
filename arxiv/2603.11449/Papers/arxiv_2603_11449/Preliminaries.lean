module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Gang Wang, Brindha Valson E, R.
   Vijayakumar, "Integral mean estimates for $(\alpha,\beta)$-harmonic functions", arXiv:2603.11449,
   https://arxiv.org/abs/2603.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Preliminaries for Integral Mean Estimates of $(\alpha,\beta)$-Harmonic Functions

This module formalizes the analytic, hypergeometric, and convexity preliminaries used in the
study of integral mean estimates for $(\alpha,\beta)$-harmonic functions on the unit disk:

1. **Complex binomial and hypergeometric identities**: the binomial expansion of `(1 - w) ^ (-a)`
   on the open unit disk, Euler's transformation for `₂F₁(a, b; c; z)` in both the complex and real
   settings, Gauss's boundary limit at `1⁻` (for real and complex parameters), and termwise
   differentiation of `₂F₁(a, b; c; z)`.
2. **Weighted Jensen's inequality on intervals**: integrability of bounded-composition products
   and the integral form of Jensen's inequality for convex functions on `[c, d]` with nonnegative
   weight `p` on `[a, b]`.
3. **Monotonicity of Gauss hypergeometric functions**: monotonicity and antitonicity of
   `x ↦ ₂F₁(a, b; c; x)` on `[0, 1)` and `(0, 1)` under `0 < c`, `a ≤ c`, `b ≤ c`, and fixed
   sign of `a * b`, together with the resulting boundary upper bound by Gauss's `z = 1` value.
4. **Hypergeometric Poisson-type integral identities**: evaluation of
   `∫ t in 0..π, (1 + r^2 - 2*r*cos t)^(-v)` and its `0..2π` and complex-exponential variants
   for `|r| < 1` in terms of `₂F₁(v, v; 1; r^2)` and Euler-transformed kernel averages.
5. **Strict Biernacki–Krzyż ratio monotonicity**: strict monotonicity and strict antitonicity on
   `[0, T)` and `(0, T)` of power series quotients `R(x) / S(x)` whose coefficient ratios are
   monotone (resp. antitone) and non-constant.

## Main declarations

* `hasSum_one_sub_cpow_neg`, `ordinaryHypergeometric_euler_transform_complex`,
  `ordinaryHypergeometric_euler_transform_real`, `tendsto_ordinaryHypergeometric_one_left`,
  `tendsto_ordinaryHypergeometric_ofReal_one_left`, `hasDerivAt_ordinaryHypergeometric`,
  `deriv_ordinaryHypergeometric`, `ordinaryHypergeometric_ofReal_eq`.
* `intervalIntegrable_mul_of_mem_Icc`, `intervalIntegrable_convexOn_comp_mul`,
  `jensen_integral_weight`.
* `ordinaryHypergeometric_nonneg_of_nonneg`, `ordinaryHypergeometric_pos_of_nonneg`,
  `monotoneOn_ordinaryHypergeometric_Ico`, `antitoneOn_ordinaryHypergeometric_Ico`,
  `monotoneOn_ordinaryHypergeometric_Ioo`, `antitoneOn_ordinaryHypergeometric_Ioo`,
  `ordinaryHypergeometric_le_limit_one_Ico`.
* `norm_sq_one_sub_mul_exp_mul_I`, `norm_sq_one_sub_mul_exp_neg_mul_I`,
  `one_add_sq_sub_two_mul_cos_pos`, `integral_one_add_sq_sub_two_mul_cos_rpow_two_pi`,
  `integral_one_add_sq_sub_two_mul_cos_rpow`, `integral_norm_one_sub_mul_exp_neg_rpow_two_pi`,
  `integral_norm_one_sub_mul_exp_sub_rpow_two_pi`, `integral_poisson_weight_rpow_two_pi`.
* `strictMonoOn_Ico_tsum_pow_div_of_monotone_nonconst_summable`,
  `strictAntiOn_Ico_tsum_pow_div_of_antitone_nonconst_summable`,
  `strictMonoOn_Ico_tsum_pow_div_of_monotone_nonconst`,
  `strictAntiOn_Ico_tsum_pow_div_of_antitone_nonconst`,
  `strictMonoOn_Ioo_tsum_pow_div_of_monotone_nonconst`,
  `strictAntiOn_Ioo_tsum_pow_div_of_antitone_nonconst`.

## Source correspondence

* `Integral_means_2026__3.12_.tex` (Section Preliminaries):
  - Subsection Jensen's inequality: `jensen_integral_weight`.
  - Subsection Gauss hypergeometric functions:
    * `\eqref{F(a,b;c;x)prop_1}`: `tendsto_ordinaryHypergeometric_one_left`,
      `tendsto_ordinaryHypergeometric_ofReal_one_left`.
    * `\eqref{F(a,b;c;x)prop_2}`: `hasDerivAt_ordinaryHypergeometric`,
      `deriv_ordinaryHypergeometric`.
    * `\label{Lemma1}`: `monotoneOn_ordinaryHypergeometric_Ico`,
      `antitoneOn_ordinaryHypergeometric_Ico`, `monotoneOn_ordinaryHypergeometric_Ioo`,
      `antitoneOn_ordinaryHypergeometric_Ioo`.
    * `\label{lem4}`: `integral_one_add_sq_sub_two_mul_cos_rpow`,
      `integral_one_add_sq_sub_two_mul_cos_rpow_two_pi`,
      `integral_norm_one_sub_mul_exp_neg_rpow_two_pi`,
      `integral_norm_one_sub_mul_exp_sub_rpow_two_pi`, `integral_poisson_weight_rpow_two_pi`.
    * `\label{seriesconverge}`: `strictMonoOn_Ioo_tsum_pow_div_of_monotone_nonconst`,
      `strictAntiOn_Ioo_tsum_pow_div_of_antitone_nonconst`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_11449

open Filter Finset MeasureTheory Polynomial
open scoped Nat Real Topology

/-! ### 1. Complex Binomial and Hypergeometric Identities -/

section HypergeometricIdentities

/-- Binomial power series expansion of `(1 - w) ^ (-a)` on the complex open unit disk `‖w‖ < 1`.
-/
theorem hasSum_one_sub_cpow_neg (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n) ((1 - w) ^ (-a)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a) hw
  rw [one_div, ← Complex.cpow_neg] at h
  refine h.congr_fun fun n ↦ ?_
  have hfac : ((n ! : ℕ) : ℂ) * Ring.multichoose a n = (ascPochhammer ℂ n).eval a := by
    have hp := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
    rwa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hp
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hfac, mul_div_cancel_left₀ _ hn_ne]

private lemma ascPochhammer_eval_add_nat {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_rev {R : Type*} [CommRing R] (k : ℕ) (u : R) :
    (-1 : R) ^ k * (ascPochhammer R k).eval (1 - u - k) = (ascPochhammer R k).eval u := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer R (-u) k
  rw [neg_neg] at h1
  rw [h1, descPochhammer_eval_eq_ascPochhammer]
  congr 2
  ring

private lemma sum_choose_euler_ascPochhammer {R : Type*} [CommRing R] (a b c : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) *
      (ascPochhammer R (n - k)).eval (a + b - c) * (ascPochhammer R (n - k)).eval (c + k) *
      (ascPochhammer R k).eval (c - a) * (ascPochhammer R k).eval (c - b) =
      (ascPochhammer R n).eval a * (ascPochhammer R n).eval b := by
  have hterm : ∀ k ∈ range (n + 1),
      (n.choose k : R) * (ascPochhammer R (n - k)).eval (a + b - c) *
        (ascPochhammer R (n - k)).eval (c + k) * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R k).eval (c - b) =
      ∑ i ∈ range (k + 1), (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hcb : (ascPochhammer R k).eval (c - b) =
        (-1 : R) ^ k * ∑ i ∈ range (k + 1), (k.choose i : R) *
          (ascPochhammer R i).eval (1 - a - n) *
          (ascPochhammer R (k - i)).eval (a + b - c + (n - k : ℕ)) := by
      rw [← ascPochhammer_eval_rev k (c - b),
        show 1 - (c - b) - (k : R) = (1 - a - n) + (a + b - c + ((n - k : ℕ) : R)) by
          rw [Nat.cast_sub hkn]; ring,
        ascPochhammer_eval_add_eq_sum]
    rw [hcb, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcomb : (n.choose k : R) * (k.choose i : R) =
        (n.choose i : R) * ((n - i).choose (k - i) : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := n) (k := k) (s := i) hik)
    have hpoch : (ascPochhammer R (n - k)).eval (a + b - c) *
        (ascPochhammer R (k - i)).eval (a + b - c + (n - k : ℕ)) =
        (ascPochhammer R (n - i)).eval (a + b - c) := by
      rw [← ascPochhammer_eval_add_nat, show (n - k) + (k - i) = n - i by omega]
    linear_combination ((ascPochhammer R (n - i)).eval (a + b - c) *
      (ascPochhammer R i).eval (1 - a - n) * (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
      (ascPochhammer R (n - k)).eval (c + k)) * hcomb +
      ((n.choose k : R) * (k.choose i : R) * (ascPochhammer R i).eval (1 - a - n) * (-1 : R) ^ k *
      (ascPochhammer R k).eval (c - a) * (ascPochhammer R (n - k)).eval (c + k)) * hpoch
  rw [sum_congr rfl hterm]
  simp_rw [range_eq_Ico]
  rw [← sum_Ico_Ico_comm]
  simp_rw [← range_eq_Ico]
  have houter : ∀ i ∈ range (n + 1),
      ∑ k ∈ Ico i (n + 1), (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) =
      (ascPochhammer R n).eval a *
        ((n.choose i : R) * (ascPochhammer R i).eval (c - a) *
          (ascPochhammer R (n - i)).eval (a + b - c)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [sum_Ico_eq_sum_range, show n + 1 - i = (n - i) + 1 by omega]
    have hfactor : ∑ m ∈ range (n - i + 1), (n.choose i : R) * ((n - i).choose (i + m - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ (i + m) * (ascPochhammer R (i + m)).eval (c - a) *
        (ascPochhammer R (n - (i + m))).eval (c + ↑(i + m)) =
        (n.choose i : R) * (ascPochhammer R (n - i)).eval (a + b - c) *
          ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
          (ascPochhammer R i).eval (c - a) *
          ∑ m ∈ range (n - i + 1), ((n - i).choose m : R) * (-1 : R) ^ m *
            (ascPochhammer R m).eval ((c + i) - a) *
            (ascPochhammer R (n - i - m)).eval ((c + i) + m) := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_sub_cancel_left, show n - (i + m) = n - i - m by omega, pow_add,
        ascPochhammer_eval_add_nat i m (c - a), show c - a + (i : R) = (c + i) - a by ring,
        Nat.cast_add, show c + ((i : R) + m) = (c + i) + m by ring]
      ring
    have ha : ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
        (ascPochhammer R (n - i)).eval a = (ascPochhammer R n).eval a := by
      have hrev := ascPochhammer_eval_rev i (a + (n - i : ℕ))
      rw [show 1 - (a + ((n - i : ℕ) : R)) - (i : R) = 1 - a - n by rw [Nat.cast_sub hin]; ring]
        at hrev
      rw [hrev, mul_comm, ← ascPochhammer_eval_add_nat (n - i) i a, Nat.sub_add_cancel hin]
    rw [hfactor, sum_choose_neg_one_pow_ascPochhammer a (c + i) (n - i)]
    linear_combination (n.choose i : R) * (ascPochhammer R i).eval (c - a) *
      (ascPochhammer R (n - i)).eval (a + b - c) * ha
  rw [sum_congr rfl houter, ← mul_sum, ← ascPochhammer_eval_add_eq_sum (c - a) (a + b - c) n,
    show (c - a) + (a + b - c) = b by ring]

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma choose_eq_factorial_mul_inv {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hkn : k ≤ n) : (n.choose k : K) = (n ! : K) * ((k ! : K)⁻¹ * ((n - k)! : K)⁻¹) := by
  have hcast : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hcast
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [← hcast]
  field_simp [hk_ne, hnk_ne]

private lemma sum_range_mul_swap {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) :
    ∑ j ∈ range (n + 1), f j * g (n - j) = ∑ k ∈ range (n + 1), f (n - k) * g k := by
  rw [← sum_range_reflect (fun k ↦ f (n - k) * g k) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]
  exact sum_congr rfl fun j hj ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hj))]

private lemma summable_norm_ordinaryHypergeometric_complex (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n * z ^ n‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b c
  have hmem : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hz)
  refine ((ordinaryHypergeometricSeries ℂ a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow_complex (a : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n‖) := by
  refine (summable_norm_ordinaryHypergeometric_complex a (1 : ℂ) (1 : ℂ) hz).congr fun n ↦ ?_
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  congr 1
  field_simp [hn_ne]

/-- **Complex Euler transformation for Gauss's hypergeometric function**: for `c + n ≠ 0`
(`∀ n : ℕ`) and `‖z‖ < 1`,
`₂F₁(a, b; c; z) = (1 - z) ^ (c - a - b) * ₂F₁(c - a, c - b; c; z)`. -/
theorem ordinaryHypergeometric_euler_transform_complex (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c z := by
  let f : ℕ → ℂ := fun j ↦ (ascPochhammer ℂ j).eval (a + b - c) / (j ! : ℂ) * z ^ j
  let g : ℕ → ℂ := fun k ↦ ordinaryHypergeometricCoefficient (c - a) (c - b) c k * z ^ k
  have hf_sum : HasSum f ((1 - z) ^ (c - a - b)) := by
    simpa only [f, show -(a + b - c) = c - a - b by ring] using
      hasSum_one_sub_cpow_neg (a + b - c) hz
  have hf_norm : Summable (fun j ↦ ‖f j‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow_complex (a + b - c) hz
  have hg_norm : Summable (fun k ↦ ‖g k‖) :=
    summable_norm_ordinaryHypergeometric_complex (c - a) (c - b) c hz
  rw [(hasSum_ordinaryHypergeometric a b c hz).tsum_eq.symm, ← hf_sum.tsum_eq,
    (hasSum_ordinaryHypergeometric (c - a) (c - b) c hz).tsum_eq.symm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
  refine tsum_congr fun n ↦ ?_
  rw [sum_range_mul_swap]
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hterm : ∀ k ∈ range (n + 1), f (n - k) * g k =
      ((n ! : ℂ)⁻¹ * ((ascPochhammer ℂ n).eval c)⁻¹ * z ^ n) *
        ((n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval (a + b - c) *
          (ascPochhammer ℂ (n - k)).eval (c + k) *
          (ascPochhammer ℂ k).eval (c - a) * (ascPochhammer ℂ k).eval (c - b)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hck_ne : (ascPochhammer ℂ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero fun j _ ↦ hc j
    have hcn_nk_ne : (ascPochhammer ℂ (n - k)).eval (c + k) ≠ 0 :=
      ascPochhammer_eval_ne_zero fun j _ ↦ by
        simpa [add_assoc, ← Nat.cast_add] using hc (k + j)
    have hcn_split : (ascPochhammer ℂ n).eval c =
        (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ (n - k)).eval (c + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add_nat]
    have hzpow : z ^ (n - k) * z ^ k = z ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
    simp only [f, g, ordinaryHypergeometricCoefficient, div_eq_mul_inv]
    calc (ascPochhammer ℂ (n - k)).eval (a + b - c) * ((n - k)! : ℂ)⁻¹ * z ^ (n - k) *
          (((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (c - a) *
            (ascPochhammer ℂ k).eval (c - b) * ((ascPochhammer ℂ k).eval c)⁻¹) * z ^ k)
        = (z ^ (n - k) * z ^ k) * (((k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹) *
            ((ascPochhammer ℂ k).eval c)⁻¹ *
            (ascPochhammer ℂ (n - k)).eval (a + b - c) *
            (ascPochhammer ℂ k).eval (c - a) * (ascPochhammer ℂ k).eval (c - b)) := by ring
      _ = _ := by
          rw [hzpow, choose_eq_factorial_mul_inv hkn, hcn_split]
          field_simp [hn_ne, hck_ne, hcn_nk_ne]
  rw [sum_congr rfl hterm, ← mul_sum, sum_choose_euler_ascPochhammer a b c n,
    ordinaryHypergeometricCoefficient]
  ring

/-- **Real Euler transformation for Gauss's hypergeometric function**: for `c + n ≠ 0` (`∀ n : ℕ`)
and `|x| < 1`, `₂F₁(a, b; c; x) = (1 - x) ^ (c - a - b) * ₂F₁(c - a, c - b; c; x)`. -/
theorem ordinaryHypergeometric_euler_transform_real (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1) :
    ordinaryHypergeometric a b c x =
      (1 - x) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c x :=
  Real.ordinaryHypergeometric_euler_transform a b hc hx

/-- **Gauss's boundary limit at `1⁻`** for real parameters: if `c + n ≠ 0` (`∀ n : ℕ`) and
`0 < c - a - b`, then `₂F₁(a, b; c; x) → Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))` as
`x → 1⁻`. -/
theorem tendsto_ordinaryHypergeometric_one_left {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    Tendsto (ordinaryHypergeometric a b c) (𝓝[<] 1)
      (𝓝 (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)))) :=
  Real.tendsto_ordinaryHypergeometric_one_left hc hcab

/-- **Gauss's radial boundary limit at `1⁻`** for complex parameters: if `c + n ≠ 0` (`∀ n : ℕ`)
and `0 < (c - a - b).re`, then
`₂F₁(a, b; c; (x : ℂ)) → Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))` as `x → 1⁻`. -/
theorem tendsto_ordinaryHypergeometric_ofReal_one_left {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric a b c (x : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)))) := by
  rw [← Complex.tsum_ordinaryHypergeometricCoefficient hc hcab]
  have hdom : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n *
      (x : ℂ) ^ n) (𝓝[<] 1) (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (Complex.summable_norm_ordinaryHypergeometricCoefficient hc hcab) (fun n ↦ ?_) ?_
    · have hpow : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ n) (𝓝[<] 1) (𝓝 ((1 : ℂ) ^ n)) :=
        ((Complex.continuous_ofReal.pow n).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      simpa using hpow.const_mul (ordinaryHypergeometricCoefficient a b c n)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  exact (_root_.hasSum_ordinaryHypergeometric a b c hx_norm).tsum_eq

/-- Termwise derivative of `₂F₁(a, b; c; z)` on the open unit ball `‖z‖ < 1` when `c + n ≠ 0`
(`∀ n : ℕ`). -/
theorem hasDerivAt_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) {c : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : 𝕂} (hz : ‖z‖ < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) z :=
  _root_.hasDerivAt_ordinaryHypergeometric a b hc hz

/-- Derivative value formula for `₂F₁(a, b; c; z)` on `‖z‖ < 1` when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem deriv_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) {c : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : 𝕂} (hz : ‖z‖ < 1) :
    deriv (ordinaryHypergeometric a b c) z =
      a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z :=
  _root_.deriv_ordinaryHypergeometric a b hc hz

private lemma ascPochhammer_eval_ofReal (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, ih, ascPochhammer_succ_eval]

/-- Casting compatibility of `ordinaryHypergeometric` from `ℝ` to `ℂ` on `|x| < 1`. -/
theorem ordinaryHypergeometric_ofReal_eq (a b c x : ℝ) (hx : |x| < 1) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  have hx_r : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hx_c : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hreal := _root_.hasSum_ordinaryHypergeometric a b c hx_r
  have hmap := hreal.map Complex.ofRealCLM Complex.ofRealCLM.continuous
  refine hmap.unique ((_root_.hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) hx_c).congr_fun
    fun n ↦ ?_)
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, ordinaryHypergeometricCoefficient,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
  rw [ascPochhammer_eval_ofReal a, ascPochhammer_eval_ofReal b, ascPochhammer_eval_ofReal c]

end HypergeometricIdentities

/-! ### 2. Jensen's Inequality on Intervals -/

section JensenInequality

private lemma convexOn_Icc_support_line {c d : ℝ} (hcd : c < d) {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ (Set.Icc c d) ψ) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo c d) :
    ∃ m : ℝ, ∀ y ∈ Set.Icc c d, ψ x₀ + m * (y - x₀) ≤ ψ y := by
  let S : Set ℝ := slope ψ x₀ '' {y ∈ Set.Icc c d | x₀ < y}
  have hS_ne : S.Nonempty := ⟨slope ψ x₀ d, d, ⟨Set.right_mem_Icc.mpr hcd.le, hx₀.2⟩, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨slope ψ x₀ c, ?_⟩
    rintro _ ⟨z, ⟨hz_mem, hxz⟩, rfl⟩
    exact hψ.slope_mono (Set.Ioo_subset_Icc_self hx₀)
      ⟨Set.left_mem_Icc.mpr hcd.le, hx₀.1.ne⟩ ⟨hz_mem, hxz.ne'⟩ (hx₀.1.trans hxz).le
  refine ⟨sInf S, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hyx | rfl | hxy
  · have hle : slope ψ x₀ y ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨z, ⟨hz_mem, hxz⟩, rfl⟩
      exact hψ.slope_mono (Set.Ioo_subset_Icc_self hx₀) ⟨hy, hyx.ne⟩ ⟨hz_mem, hxz.ne'⟩
        (hyx.trans hxz).le
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hyx)] at hle
    linarith
  · simp
  · have hle : sInf S ≤ slope ψ x₀ y := csInf_le hS_bdd ⟨y, ⟨hy, hxy⟩, rfl⟩
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hle
    linarith

private lemma convexOn_Icc_abs_le {c d : ℝ} (hcd : c < d) {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ (Set.Icc c d) ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc c d, |ψ y| ≤ M := by
  let m₀ : ℝ := (c + d) / 2
  have hm₀ : m₀ ∈ Set.Ioo c d := ⟨by dsimp only [m₀]; linarith, by dsimp only [m₀]; linarith⟩
  obtain ⟨m, hm⟩ := convexOn_Icc_support_line hcd hψ hm₀
  let M : ℝ := max (max (|ψ c|) (|ψ d|)) (|ψ m₀| + |m| * (d - c))
  refine ⟨M, le_trans (abs_nonneg (ψ c)) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun y hy ↦ ?_⟩
  have hup : ψ y ≤ max (|ψ c|) (|ψ d|) := by
    have hcd_pos : 0 < d - c := sub_pos.mpr hcd
    let t : ℝ := (d - y) / (d - c)
    let s : ℝ := (y - c) / (d - c)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.2) hcd_pos.le
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hy.1) hcd_pos.le
    have hts : t + s = 1 := by simp only [t, s]; field_simp [hcd_pos.ne']; ring
    have hy_eq : t • c + s • d = y := by
      simp only [smul_eq_mul, t, s]; field_simp [hcd_pos.ne']; ring
    have hconv := hψ.2 (Set.left_mem_Icc.mpr hcd.le) (Set.right_mem_Icc.mpr hcd.le) ht hs hts
    rw [hy_eq] at hconv
    calc ψ y ≤ t * ψ c + s * ψ d := hconv
      _ ≤ t * max (|ψ c|) (|ψ d|) + s * max (|ψ c|) (|ψ d|) := by
          gcongr
          · exact (le_abs_self _).trans (le_max_left _ _)
          · exact (le_abs_self _).trans (le_max_right _ _)
      _ = max (|ψ c|) (|ψ d|) := by rw [← add_mul, hts, one_mul]
  have hlow : -(|ψ m₀| + |m| * (d - c)) ≤ ψ y := by
    have hmy := hm y hy
    have hdiff : |y - m₀| ≤ d - c := abs_le.mpr ⟨by linarith [hy.1, hm₀.2],
      by linarith [hy.2, hm₀.1]⟩
    have hmul : -(|m| * (d - c)) ≤ m * (y - m₀) := by
      have hab : |m * (y - m₀)| ≤ |m| * (d - c) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg m)
      linarith [(abs_le.mp hab).1]
    linarith [neg_abs_le (ψ m₀)]
  exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_right _ _)) hlow,
    le_trans hup (le_max_left _ _)⟩

/-- If `f` takes values in `[c, d]` on `[a, b]` and both `f` and `p` are interval integrable on
`[a, b]`, then the product `x ↦ f x * p x` is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_mul_of_mem_Icc {a b c d : ℝ} (hab : a ≤ b) {f p : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hp : IntervalIntegrable p volume a b)
    (hmem : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d) :
    IntervalIntegrable (fun x ↦ f x * p x) volume a b := by
  let M : ℝ := max (|c|) (|d|)
  refine IntervalIntegrable.mono_fun' (hp.norm.const_mul M)
    (hf.def'.aestronglyMeasurable.mul hp.def'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le hab] at hx
  have hfx := hmem x (Set.Ioc_subset_Icc_self hx)
  have hfx_abs : |f x| ≤ M := abs_le.mpr
    ⟨by linarith [hfx.1, neg_abs_le c, le_max_left (|c|) (|d|)],
      by linarith [hfx.2, le_abs_self d, le_max_right (|c|) (|d|)]⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hfx_abs (norm_nonneg (p x))

/-- If `ψ` is convex on `[c, d]` (`c < d`), `f` takes values in `[c, d]` on `[a, b]`, and `f`, `p`
are interval integrable on `[a, b]`, then `x ↦ ψ (f x) * p x` is interval integrable on `[a, b]`.
-/
theorem intervalIntegrable_convexOn_comp_mul {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Icc c d) ψ) {f p : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hp : IntervalIntegrable p volume a b)
    (hmem : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d) :
    IntervalIntegrable (fun x ↦ ψ (f x) * p x) volume a b := by
  classical
  have hψ_int : ContinuousOn ψ (Set.Ioo c d) := by
    simpa only [interior_Icc] using hψ.continuousOn_interior
  let g₁ : ℝ → ℝ := Set.piecewise (Set.Ioo c d) ψ (fun _ ↦ 0)
  have hg₁ : Measurable g₁ := hψ_int.measurable_piecewise continuousOn_const measurableSet_Ioo
  let g : ℝ → ℝ := fun y ↦ if y = c then ψ c else if y = d then ψ d else g₁ y
  have hg : Measurable g :=
    Measurable.ite (measurableSet_singleton c) measurable_const
      (Measurable.ite (measurableSet_singleton d) measurable_const hg₁)
  have hgf_meas : AEStronglyMeasurable (fun x ↦ g (f x)) (volume.restrict (Set.uIoc a b)) :=
    (hg.comp_aemeasurable hf.def'.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hψf_meas : AEStronglyMeasurable (fun x ↦ ψ (f x)) (volume.restrict (Set.uIoc a b)) := by
    refine hgf_meas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [Set.uIoc_of_le hab] at hx
    have hfx := hmem x (Set.Ioc_subset_Icc_self hx)
    dsimp only [g, g₁]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · have hfx_oo : f x ∈ Set.Ioo c d := ⟨lt_of_le_of_ne hfx.1 (Ne.symm h1),
        lt_of_le_of_ne hfx.2 h2⟩
      simp [Set.piecewise_eq_of_mem _ _ _ hfx_oo]
  obtain ⟨M, _, hM⟩ := convexOn_Icc_abs_le hcd hψ
  refine IntervalIntegrable.mono_fun' (hp.norm.const_mul M)
    (hψf_meas.mul hp.def'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le hab] at hx
  have hfx := hmem x (Set.Ioc_subset_Icc_self hx)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM (f x) hfx) (norm_nonneg (p x))

/-- **Weighted Jensen's inequality on a compact interval**: for `a < b`, `c < d`, a convex
function `ψ` on `[c, d]`, and interval integrable functions `f, p` on `[a, b]` satisfying
`f x ∈ [c, d]` and `0 ≤ p x` on `[a, b]` with `0 < ∫ x in a..b, p x`,
`ψ ((∫ x in a..b, f x * p x) / ∫ x in a..b, p x) ≤ (∫ x in a..b, ψ (f x) * p x) / ∫ x in a..b, p x`.
-/
theorem jensen_integral_weight {a b c d : ℝ} (hab : a < b) (hcd : c < d) {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ (Set.Icc c d) ψ) {f p : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hp : IntervalIntegrable p volume a b)
    (hmem : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d)
    (hp_nn : ∀ x ∈ Set.Icc a b, 0 ≤ p x) (hp_pos : 0 < ∫ x in a..b, p x) :
    ψ ((∫ x in a..b, f x * p x) / ∫ x in a..b, p x) ≤
      (∫ x in a..b, ψ (f x) * p x) / ∫ x in a..b, p x := by
  have hfp : IntervalIntegrable (fun x ↦ f x * p x) volume a b :=
    intervalIntegrable_mul_of_mem_Icc hab.le hf hp hmem
  have hψfp : IntervalIntegrable (fun x ↦ ψ (f x) * p x) volume a b :=
    intervalIntegrable_convexOn_comp_mul hab.le hcd hψ hf hp hmem
  set P : ℝ := ∫ x in a..b, p x
  set F : ℝ := ∫ x in a..b, f x * p x
  set x₀ : ℝ := F / P
  have hc_le : c * P ≤ F := by
    have hmono := intervalIntegral.integral_mono_on hab.le (hp.const_mul c) hfp fun x hx ↦
      mul_le_mul_of_nonneg_right (hmem x hx).1 (hp_nn x hx)
    simpa only [intervalIntegral.integral_const_mul] using hmono
  have hd_ge : F ≤ d * P := by
    have hmono := intervalIntegral.integral_mono_on hab.le hfp (hp.const_mul d) fun x hx ↦
      mul_le_mul_of_nonneg_right (hmem x hx).2 (hp_nn x hx)
    simpa only [intervalIntegral.integral_const_mul] using hmono
  have hx₀_mem : x₀ ∈ Set.Icc c d :=
    ⟨(le_div_iff₀ hp_pos).mpr hc_le, (div_le_iff₀ hp_pos).mpr hd_ge⟩
  rcases eq_or_lt_of_le hx₀_mem.1 with hxc | hcx
  · have hzero : ∫ x in a..b, (f x - c) * p x = 0 := by
      have hsub : (fun x ↦ (f x - c) * p x) = fun x ↦ f x * p x - c * p x := by
        ext x; ring
      rw [hsub, intervalIntegral.integral_sub hfp (hp.const_mul c),
        intervalIntegral.integral_const_mul]
      change F - c * P = 0
      rw [hxc]
      simp [x₀, hp_pos.ne']
    have hae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun x ↦ (f x - c) * p x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg (sub_nonneg.mpr (hmem x (Set.Ioc_subset_Icc_self hx)).1)
        (hp_nn x (Set.Ioc_subset_Icc_self hx))
    have hae_zero : (fun x ↦ (f x - c) * p x) =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hae_nonneg
        ((hfp.sub (hp.const_mul c)).congr fun x _ ↦ by ring)).mp hzero
    have hae_eq : (fun x ↦ ψ (f x) * p x) =ᵐ[volume.restrict (Set.Ioc a b)] fun x ↦ ψ c * p x := by
      filter_upwards [hae_zero] with x hx
      rcases mul_eq_zero.mp hx with hfc | hp0
      · rw [sub_eq_zero.mp hfc]
      · simp [hp0]
    have hint_eq : (∫ x in a..b, ψ (f x) * p x) = ψ c * P := by
      rw [intervalIntegral.integral_of_le hab.le, setIntegral_congr_ae measurableSet_Ioc
        (ae_imp_of_ae_restrict hae_eq), ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_const_mul]
    rw [← hxc, hint_eq, mul_div_cancel_right₀ _ hp_pos.ne']
  rcases eq_or_lt_of_le hx₀_mem.2 with hxd | hxd
  · have hzero : ∫ x in a..b, (d - f x) * p x = 0 := by
      have hsub : (fun x ↦ (d - f x) * p x) = fun x ↦ d * p x - f x * p x := by
        ext x; ring
      rw [hsub, intervalIntegral.integral_sub (hp.const_mul d) hfp,
        intervalIntegral.integral_const_mul]
      change d * P - F = 0
      rw [← hxd]
      simp [x₀, hp_pos.ne']
    have hae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun x ↦ (d - f x) * p x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg (sub_nonneg.mpr (hmem x (Set.Ioc_subset_Icc_self hx)).2)
        (hp_nn x (Set.Ioc_subset_Icc_self hx))
    have hae_zero : (fun x ↦ (d - f x) * p x) =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hae_nonneg
        (((hp.const_mul d).sub hfp).congr fun x _ ↦ by ring)).mp hzero
    have hae_eq : (fun x ↦ ψ (f x) * p x) =ᵐ[volume.restrict (Set.Ioc a b)] fun x ↦ ψ d * p x := by
      filter_upwards [hae_zero] with x hx
      rcases mul_eq_zero.mp hx with hfd | hp0
      · rw [sub_eq_zero.mp hfd]
      · simp [hp0]
    have hint_eq : (∫ x in a..b, ψ (f x) * p x) = ψ d * P := by
      rw [intervalIntegral.integral_of_le hab.le, setIntegral_congr_ae measurableSet_Ioc
        (ae_imp_of_ae_restrict hae_eq), ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_const_mul]
    rw [hxd, hint_eq, mul_div_cancel_right₀ _ hp_pos.ne']
  obtain ⟨m, hm⟩ := convexOn_Icc_support_line hcd hψ ⟨hcx, hxd⟩
  have hline_le :
      (∫ x in a..b, ((ψ x₀ - m * x₀) * p x + m * (f x * p x))) ≤
        ∫ x in a..b, ψ (f x) * p x := by
    refine intervalIntegral.integral_mono_on hab.le
      ((hp.const_mul (ψ x₀ - m * x₀)).add (hfp.const_mul m)) hψfp fun x hx ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (hm (f x) (hmem x hx)) (hp_nn x hx)
    linarith
  rw [intervalIntegral.integral_add (hp.const_mul (ψ x₀ - m * x₀)) (hfp.const_mul m),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hline_le
  have hlin_eval : (ψ x₀ - m * x₀) * P + m * F = ψ x₀ * P := by
    change (ψ x₀ - m * (F / P)) * P + m * F = ψ x₀ * P
    field_simp [hp_pos.ne']
    ring
  rw [hlin_eval] at hline_le
  exact (le_div_iff₀ hp_pos).mpr hline_le

end JensenInequality

/-! ### 3. Monotonicity of Gauss Hypergeometric Functions -/

section HypergeometricMonotonicity

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Nonnegativity of `₂F₁(a, b; c; x)` when `0 ≤ a`, `0 ≤ b`, `0 < c`, and `0 ≤ x`. -/
theorem ordinaryHypergeometric_nonneg_of_nonneg {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hx : 0 ≤ x) : 0 ≤ ordinaryHypergeometric a b c x := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_nonneg fun n ↦ ?_
  rw [smul_eq_mul]
  refine mul_nonneg ?_ (pow_nonneg hx n)
  refine mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (ascPochhammer_eval_nonneg ha n)) (ascPochhammer_eval_nonneg hb n))
    (inv_nonneg.mpr (ascPochhammer_pos n c hc).le)

/-- Strict positivity of `₂F₁(a, b; c; x)` when `0 ≤ a`, `0 ≤ b`, `0 < c`, and `0 ≤ x < 1`. -/
theorem ordinaryHypergeometric_pos_of_nonneg {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hx : 0 ≤ x) (hx1 : x < 1) : 0 < ordinaryHypergeometric a b c x := by
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx]; exact hx1
  have hs := (_root_.hasSum_ordinaryHypergeometric a b c hx_norm).summable
  rw [← (_root_.hasSum_ordinaryHypergeometric a b c hx_norm).tsum_eq]
  refine hs.tsum_pos (fun n ↦ ?_) 0 (by simp [ordinaryHypergeometricCoefficient])
  refine mul_nonneg ?_ (pow_nonneg hx n)
  exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (ascPochhammer_eval_nonneg ha n)) (ascPochhammer_eval_nonneg hb n))
    (inv_nonneg.mpr (ascPochhammer_pos n c hc).le)

private lemma deriv_ordinaryHypergeometric_eq_euler_nonneg {a b c x : ℝ} (hc : 0 < c)
    (hac : a ≤ c) (hbc : b ≤ c) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x := by
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by positivity
  rw [Real.ordinaryHypergeometric_euler_transform (a + 1) (b + 1) hc1 hx_abs]
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  refine mul_nonneg (Real.rpow_nonneg h1x.le _) ?_
  have hca : 0 ≤ (c + 1) - (a + 1) := by linarith
  have hcb : 0 ≤ (c + 1) - (b + 1) := by linarith
  exact ordinaryHypergeometric_nonneg_of_nonneg hca hcb (by linarith) hx.1.le

/-- `x ↦ ₂F₁(a, b; c; x)` is monotone on `[0, 1)` when `0 < c`, `a ≤ c`, `b ≤ c`, and
`0 ≤ a * b`. -/
theorem monotoneOn_ordinaryHypergeometric_Ico {a b c : ℝ} (hc : 0 < c) (hac : a ≤ c)
    (hbc : b ≤ c) (hab : 0 ≤ a * b) :
    MonotoneOn (ordinaryHypergeometric a b c) (Set.Ico (0 : ℝ) 1) := by
  have hcont : ContinuousOn (ordinaryHypergeometric a b c) (Set.Ico (0 : ℝ) 1) := by
    refine (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).continuousOn.mono ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by positivity
  have hderiv :
      DifferentiableOn ℝ (ordinaryHypergeometric a b c) (interior (Set.Ico (0 : ℝ) 1)) := by
    rw [interior_Ico]
    intro x hx
    have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
    exact (_root_.hasDerivAt_ordinaryHypergeometric
      a b hc_ne hx_norm).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ico (0 : ℝ) 1) hcont hderiv fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  rw [_root_.deriv_ordinaryHypergeometric a b hc_ne hx_norm]
  exact mul_nonneg (div_nonneg hab hc.le)
    (deriv_ordinaryHypergeometric_eq_euler_nonneg hc hac hbc hx)

/-- `x ↦ ₂F₁(a, b; c; x)` is antitone on `[0, 1)` when `0 < c`, `a ≤ c`, `b ≤ c`, and
`a * b ≤ 0`. -/
theorem antitoneOn_ordinaryHypergeometric_Ico {a b c : ℝ} (hc : 0 < c) (hac : a ≤ c)
    (hbc : b ≤ c) (hab : a * b ≤ 0) :
    AntitoneOn (ordinaryHypergeometric a b c) (Set.Ico (0 : ℝ) 1) := by
  have hcont : ContinuousOn (ordinaryHypergeometric a b c) (Set.Ico (0 : ℝ) 1) := by
    refine (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).continuousOn.mono ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by positivity
  have hderiv :
      DifferentiableOn ℝ (ordinaryHypergeometric a b c) (interior (Set.Ico (0 : ℝ) 1)) := by
    rw [interior_Ico]
    intro x hx
    have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
    exact (_root_.hasDerivAt_ordinaryHypergeometric
      a b hc_ne hx_norm).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ico (0 : ℝ) 1) hcont hderiv fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  rw [_root_.deriv_ordinaryHypergeometric a b hc_ne hx_norm]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hab hc.le)
    (deriv_ordinaryHypergeometric_eq_euler_nonneg hc hac hbc hx)

/-- `x ↦ ₂F₁(a, b; c; x)` is monotone on `(0, 1)` when `0 < c`, `a ≤ c`, `b ≤ c`, and
`0 ≤ a * b`. -/
theorem monotoneOn_ordinaryHypergeometric_Ioo {a b c : ℝ} (hc : 0 < c) (hac : a ≤ c)
    (hbc : b ≤ c) (hab : 0 ≤ a * b) :
    MonotoneOn (ordinaryHypergeometric a b c) (Set.Ioo (0 : ℝ) 1) :=
  (monotoneOn_ordinaryHypergeometric_Ico hc hac hbc hab).mono Set.Ioo_subset_Ico_self

/-- `x ↦ ₂F₁(a, b; c; x)` is antitone on `(0, 1)` when `0 < c`, `a ≤ c`, `b ≤ c`, and
`a * b ≤ 0`. -/
theorem antitoneOn_ordinaryHypergeometric_Ioo {a b c : ℝ} (hc : 0 < c) (hac : a ≤ c)
    (hbc : b ≤ c) (hab : a * b ≤ 0) :
    AntitoneOn (ordinaryHypergeometric a b c) (Set.Ioo (0 : ℝ) 1) :=
  (antitoneOn_ordinaryHypergeometric_Ico hc hac hbc hab).mono Set.Ioo_subset_Ico_self

/-- Upper bound for `₂F₁(a, b; c; r)` on `r ∈ [0, 1)` by its `r → 1⁻` Gauss limit when
`0 < c`, `a ≤ c`, `b ≤ c`, `0 ≤ a * b`, and `0 < c - a - b`. -/
theorem ordinaryHypergeometric_le_limit_one_Ico {a b c r : ℝ} (hc : 0 < c) (hac : a ≤ c)
    (hbc : b ≤ c) (hab : 0 ≤ a * b) (hcab : 0 < c - a - b) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ordinaryHypergeometric a b c r ≤
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by positivity
  have hlim := Real.tendsto_ordinaryHypergeometric_one_left hc_ne hcab
  have hmono := monotoneOn_ordinaryHypergeometric_Ico hc hac hbc hab
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ico_mem_nhdsLT hr.2] with x hx
  exact hmono hr ⟨hr.1.trans hx.1, hx.2⟩ hx.1

end HypergeometricMonotonicity

/-! ### 4. Hypergeometric Integral Identity -/

section HypergeometricIntegral

/-- Squared modulus identity `‖1 - r * exp (t * I)‖ ^ 2 = 1 + r ^ 2 - 2 * r * cos t`. -/
theorem norm_sq_one_sub_mul_exp_mul_I (r t : ℝ) :
    ‖1 - (r : ℂ) * Complex.exp (t * Complex.I)‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos t := by
  rw [← Complex.normSq_eq_norm_sq]
  have hre : (1 - (r : ℂ) * Complex.exp (t * Complex.I)).re = 1 - r * Real.cos t := by
    rw [Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    ring
  have him : (1 - (r : ℂ) * Complex.exp (t * Complex.I)).im = -(r * Real.sin t) := by
    rw [Complex.exp_mul_I]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring
  rw [Complex.normSq_apply, hre, him]
  have hcs := Real.cos_sq_add_sin_sq t
  nlinarith [sq_nonneg (r * Real.cos t), sq_nonneg (r * Real.sin t)]

/-- Squared modulus identity `‖1 - r * exp (-t * I)‖ ^ 2 = 1 + r ^ 2 - 2 * r * cos t`. -/
theorem norm_sq_one_sub_mul_exp_neg_mul_I (r t : ℝ) :
    ‖1 - (r : ℂ) * Complex.exp (-t * Complex.I)‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos t := by
  simpa [Real.cos_neg] using norm_sq_one_sub_mul_exp_mul_I r (-t)

/-- Strict positivity of `1 + r ^ 2 - 2 * r * cos t` when `|r| < 1`. -/
theorem one_add_sq_sub_two_mul_cos_pos {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    0 < 1 + r ^ 2 - 2 * r * Real.cos t := by
  have habs : |r * Real.cos t| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one t)
  have hle : r * Real.cos t ≤ |r| := (le_abs_self _).trans habs
  have hsq : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  nlinarith

private lemma integral_exp_int_mul_I_two_pi (k : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hne : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- Full-period hypergeometric integral identity on `[0, 2π]`: for `v : ℝ` and `|r| < 1`,
`∫ t in 0..2π, (1 + r ^ 2 - 2 * r * cos t) ^ (-v) = 2 * π * ₂F₁(v, v; 1; r ^ 2)`. -/
theorem integral_one_add_sq_sub_two_mul_cos_rpow_two_pi (v r : ℝ) (hr : |r| < 1) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), (1 + r ^ 2 - 2 * r * Real.cos t) ^ (-v)) =
      2 * Real.pi * ordinaryHypergeometric v v 1 (r ^ 2) := by
  let c : ℕ → ℂ := fun n ↦ (ascPochhammer ℂ n).eval (v : ℂ) / (n ! : ℂ)
  let F : ℕ × ℕ → ℝ → ℂ := fun p t ↦
    (c p.1 * ((r : ℂ) * Complex.exp (t * Complex.I)) ^ p.1) *
      (c p.2 * ((r : ℂ) * Complex.exp (-t * Complex.I)) ^ p.2)
  let bound : ℕ × ℕ → ℝ → ℝ := fun p _ ↦ (‖c p.1‖ * |r| ^ p.1) * (‖c p.2‖ * |r| ^ p.2)
  have hc_summ : Summable (fun n : ℕ ↦ ‖c n‖ * |r| ^ n) := by
    have hr_norm : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hr
    refine (summable_norm_ascPochhammer_div_factorial_mul_pow_complex (v : ℂ) hr_norm).congr
      fun n ↦ ?_
    simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hF_meas : ∀ p : ℕ × ℕ,
      AEStronglyMeasurable (F p) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := fun p ↦
    (Continuous.aestronglyMeasurable (by fun_prop))
  have h_bound : ∀ p : ℕ × ℕ, ∀ᵐ t ∂volume,
      t ∈ Set.uIoc 0 (2 * Real.pi) → ‖F p t‖ ≤ bound p t := fun p ↦
    ae_of_all _ fun t _ ↦ by
      simp only [F, bound, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, show ‖Complex.exp (-t * Complex.I)‖ = 1 by
          simpa using Complex.norm_exp_ofReal_mul_I (-t), mul_one, le_rfl]
  have bound_summ : ∀ᵐ t ∂volume,
      t ∈ Set.uIoc 0 (2 * Real.pi) → Summable (fun p : ℕ × ℕ ↦ bound p t) :=
    ae_of_all _ fun _ _ ↦ hc_summ.mul_of_nonneg hc_summ
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg r) n))
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg r) n))
  have bound_int :
      IntervalIntegrable (fun t ↦ ∑' p : ℕ × ℕ, bound p t) volume 0 (2 * Real.pi) := by
    change IntervalIntegrable
      (fun _ : ℝ ↦ ∑' p : ℕ × ℕ, (‖c p.1‖ * |r| ^ p.1) * (‖c p.2‖ * |r| ^ p.2)) volume 0
      (2 * Real.pi)
    exact intervalIntegrable_const
  have h_lim : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 (2 * Real.pi) →
      HasSum (fun p : ℕ × ℕ ↦ F p t)
        (((1 + r ^ 2 - 2 * r * Real.cos t) ^ (-v) : ℝ) : ℂ) := by
    refine ae_of_all _ fun t _ ↦ ?_
    let z : ℂ := (r : ℂ) * Complex.exp (t * Complex.I)
    have hz_norm : ‖z‖ < 1 := by
      simpa [z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I] using hr
    have hstar_z : star z = (r : ℂ) * Complex.exp (-t * Complex.I) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [Complex.conj_ofReal, mul_comm]
    have h1z : HasSum (fun n : ℕ ↦ c n * z ^ n) ((1 - z) ^ (-(v : ℂ))) :=
      hasSum_one_sub_cpow_neg (v : ℂ) hz_norm
    have h1sz : HasSum (fun m : ℕ ↦ c m * (star z) ^ m) ((1 - star z) ^ (-(v : ℂ))) := by
      refine hasSum_one_sub_cpow_neg (v : ℂ) ?_
      simpa [norm_star] using hz_norm
    have hs1 : Summable (fun n : ℕ ↦ ‖c n * z ^ n‖) := by
      refine hc_summ.congr fun n ↦ ?_
      simp [z, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I]
    have hs2 : Summable (fun m : ℕ ↦ ‖c m * (star z) ^ m‖) := by
      refine hc_summ.congr fun m ↦ ?_
      simp [z, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I]
    have hmul := h1z.mul h1sz (summable_mul_of_summable_norm hs1 hs2)
    have hpow_eq : (1 - z) ^ (-(v : ℂ)) * (1 - star z) ^ (-(v : ℂ)) =
        (((1 + r ^ 2 - 2 * r * Real.cos t) ^ (-v) : ℝ) : ℂ) := by
      have hslit : 1 - z ∈ Complex.slitPlane := by
        simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hz_norm)
      have harg : (1 - z).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hslit
      have hconj_v : starRingEnd ℂ (-(v : ℂ)) = -(v : ℂ) := by
        simp [Complex.conj_ofReal]
      have h1sz_eq : 1 - star z = starRingEnd ℂ (1 - z) := by
        simp
      have hconj_eq : (1 - star z) ^ (-(v : ℂ)) = starRingEnd ℂ ((1 - z) ^ (-(v : ℂ))) := by
        rw [h1sz_eq, Complex.conj_cpow (1 - z) (-(v : ℂ)) harg, hconj_v]
      have hnorm_sq :
          ‖(1 - z) ^ (-(v : ℂ))‖ ^ 2 = (1 + r ^ 2 - 2 * r * Real.cos t) ^ (-v) := by
        have hnorm_v : ‖(1 - z) ^ (-(v : ℂ))‖ = ‖1 - z‖ ^ (-v) := by
          simpa [Complex.ofReal_neg] using Complex.norm_cpow_real (1 - z) (-v)
        rw [hnorm_v, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          mul_comm (-v), Real.rpow_mul (norm_nonneg _),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          norm_sq_one_sub_mul_exp_mul_I]
        norm_num
      rw [hconj_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_sq]
    rw [← hpow_eq]
    simpa only [F, z, hstar_z] using hmul
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound bound_summ bound_int h_lim
  have heval : ∀ p : ℕ × ℕ, (∫ t in (0 : ℝ)..(2 * Real.pi), F p t) =
      if p.1 = p.2 then ((2 * Real.pi : ℝ) : ℂ) * (c p.1 * c p.1 * (r : ℂ) ^ (2 * p.1))
      else 0 := by
    intro ⟨n, m⟩
    have hfun : (fun t : ℝ ↦ F (n, m) t) = fun (t : ℝ) ↦
        (c n * c m * (r : ℂ) ^ (n + m)) *
          Complex.exp (((((n : ℤ) - (m : ℤ)) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
      ext t
      dsimp only [F]
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp :
          Complex.exp ((n : ℂ) * (t * Complex.I)) * Complex.exp ((m : ℂ) * (-t * Complex.I)) =
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (c n * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * (t * Complex.I)))) *
            (c m * ((r : ℂ) ^ m * Complex.exp ((m : ℂ) * (-t * Complex.I))))
          = (c n * c m * ((r : ℂ) ^ n * (r : ℂ) ^ m)) *
              (Complex.exp ((n : ℂ) * (t * Complex.I)) *
                Complex.exp ((m : ℂ) * (-t * Complex.I))) := by ring
        _ = _ := by rw [← pow_add, hexp]
    rw [hfun, intervalIntegral.integral_const_mul, integral_exp_int_mul_I_two_pi]
    by_cases hnm : n = m
    · subst hnm
      simp [← two_mul, mul_comm]
    · have hkne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
      simp [hnm, hkne]
  have hdiag : HasSum (fun n : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ) *
      (c n * c n * (r : ℂ) ^ (2 * n)))
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        (((1 + r ^ 2 - 2 * r * Real.cos t) ^ (-v) : ℝ) : ℂ)) := by
    have hinj : Function.Injective (fun n : ℕ ↦ (n, n)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hcomp := (hinj.hasSum_iff (f := fun p : ℕ × ℕ ↦
        if p.1 = p.2 then ((2 * Real.pi : ℝ) : ℂ) * (c p.1 * c p.1 * (r : ℂ) ^ (2 * p.1)) else 0)
      fun ⟨n, m⟩ hnm ↦ by
        simp only [Set.mem_range, not_exists, Prod.mk.injEq] at hnm
        have hne : n ≠ m := fun h ↦ hnm n ⟨rfl, h⟩
        simp [hne]).mpr (hsum_int.congr_fun fun p ↦ (heval p).symm)
    simpa only [Function.comp_def, ↓reduceIte] using hcomp
  have hr2_abs : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r), ← sq_abs]
    nlinarith [abs_nonneg r]
  have hr2_norm : ‖((r ^ 2 : ℝ) : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hr2_abs
  have hhg := (_root_.hasSum_ordinaryHypergeometric (v : ℂ) (v : ℂ) 1 hr2_norm).mul_left
    ((2 * Real.pi : ℝ) : ℂ)
  have huniq := hdiag.unique (hhg.congr_fun fun n ↦ ?_)
  · have hhg_eq : ((2 * Real.pi * ordinaryHypergeometric v v 1 (r ^ 2) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) *
          ordinaryHypergeometric (v : ℂ) (v : ℂ) 1 ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ordinaryHypergeometric_ofReal_eq v v 1 (r ^ 2) hr2_abs,
        Complex.ofReal_one]
    rw [intervalIntegral.integral_ofReal, ← hhg_eq] at huniq
    exact Complex.ofReal_inj.mp huniq
  · have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [c, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, Complex.ofReal_pow,
      pow_mul]
    congr 1
    field_simp [hn_ne]

/-- Hypergeometric integral identity on `[0, π]`: for `v : ℝ` and `|r| < 1`,
`∫ t in 0..π, (1 + r ^ 2 - 2 * r * cos t) ^ (-v) = π * ₂F₁(v, v; 1; r ^ 2)`. -/
theorem integral_one_add_sq_sub_two_mul_cos_rpow (v r : ℝ) (hr : |r| < 1) :
    (∫ t in (0 : ℝ)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos t) ^ (-v)) =
      Real.pi * ordinaryHypergeometric v v 1 (r ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ (1 + r ^ 2 - 2 * r * Real.cos t) ^ (-v)
  have hf_cont : Continuous f :=
    Continuous.rpow (by fun_prop) continuous_const fun t ↦
      Or.inl (one_add_sq_sub_two_mul_cos_pos hr t).ne'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hf_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hsym : (∫ t in Real.pi..(2 * Real.pi), f t) = ∫ t in (0 : ℝ)..Real.pi, f t := by
    have hcomp :=
      intervalIntegral.integral_comp_sub_left f (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
    have hpi : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [sub_zero, hpi] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [f, Real.cos_two_pi_sub]
  have h2 := integral_one_add_sq_sub_two_mul_cos_rpow_two_pi v r hr
  change (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = _ at h2
  rw [← hsplit, hsym, ← two_mul] at h2
  change (∫ t in (0 : ℝ)..Real.pi, f t) = _
  linarith

/-- Complex-circle norm power integral on `[0, 2π]`: for `s : ℝ` and `|r| < 1`,
`∫ t in 0..2π, ‖1 - r * exp (-t * I)‖ ^ s = 2 * π * ₂F₁(-s / 2, -s / 2; 1; r ^ 2)`. -/
theorem integral_norm_one_sub_mul_exp_neg_rpow_two_pi (s r : ℝ) (hr : |r| < 1) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), ‖1 - (r : ℂ) * Complex.exp (-t * Complex.I)‖ ^ s) =
      2 * Real.pi * ordinaryHypergeometric (-s / 2) (-s / 2) 1 (r ^ 2) := by
  have hfun : (fun t : ℝ ↦ ‖1 - (r : ℂ) * Complex.exp (-t * Complex.I)‖ ^ s) =
      fun t : ℝ ↦ (1 + r ^ 2 - 2 * r * Real.cos t) ^ (-(-s / 2)) := by
    ext t
    rw [neg_div, neg_neg, ← norm_sq_one_sub_mul_exp_neg_mul_I r t, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, show (2 : ℝ) * (s / 2) = s by ring]
  rw [hfun, integral_one_add_sq_sub_two_mul_cos_rpow_two_pi (-s / 2) r hr]

/-- Phase-shifted complex-circle norm power integral on `[0, 2π]`: for `s θ : ℝ` and `|r| < 1`,
`∫ t in 0..2π, ‖1 - r * exp ((θ - t) * I)‖ ^ s = 2 * π * ₂F₁(-s / 2, -s / 2; 1; r ^ 2)`. -/
theorem integral_norm_one_sub_mul_exp_sub_rpow_two_pi (s r θ : ℝ) (hr : |r| < 1) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ s) =
      2 * Real.pi * ordinaryHypergeometric (-s / 2) (-s / 2) 1 (r ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ ‖1 - (r : ℂ) * Complex.exp (u * Complex.I)‖ ^ s
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp only [g]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (2 * (Real.pi : ℂ)) * Complex.I = (1 : ℤ) * (2 * Real.pi * Complex.I) by simp,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsub := intervalIntegral.integral_comp_sub_left g θ (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hshift := hg_per.intervalIntegral_add_eq (θ - 2 * Real.pi) 0
  rw [sub_add_cancel, zero_add] at hshift
  rw [sub_zero] at hsub
  rw [← integral_norm_one_sub_mul_exp_neg_rpow_two_pi s r hr]
  have hneg : (∫ t in (0 : ℝ)..(2 * Real.pi), g (-t)) = ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
    have hcomp := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [neg_zero] at hcomp
    have hper := hg_per.intervalIntegral_add_eq (-(2 * Real.pi)) 0
    rw [neg_add_cancel, zero_add] at hper
    rw [hcomp, hper]
  rw [show (fun t : ℝ ↦ ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ s) =
      fun t ↦ g (θ - t) from rfl, hsub, hshift,
    show (fun t : ℝ ↦ ‖1 - (r : ℂ) * Complex.exp (-t * Complex.I)‖ ^ s) =
      fun t ↦ g (-t) from by ext t; simp [g], hneg]

/-- Normalized `(α, β)`-Poisson kernel power integral on `[0, 2π]`: for `u θ : ℝ` and `|r| < 1`,
`(1 / (2 * π)) * ∫ t in 0..2π, (1 - r^2) ^ (u - 1) / ‖1 - r * exp ((θ - t) * I)‖ ^ u =`
`₂F₁(1 - u / 2, 1 - u / 2; 1; r ^ 2)`. -/
theorem integral_poisson_weight_rpow_two_pi (u r θ : ℝ) (hr : |r| < 1) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 - r ^ 2) ^ (u - 1) /
          ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ u =
      ordinaryHypergeometric (1 - u / 2) (1 - u / 2) 1 (r ^ 2) := by
  have h1r2_pos : 0 < 1 - r ^ 2 := by
    have : r ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    linarith
  have hr2_abs : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r), ← sq_abs]
    nlinarith [abs_nonneg r]
  have hfun : (fun t : ℝ ↦ (1 - r ^ 2) ^ (u - 1) /
      ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ u) =
      fun t : ℝ ↦ (1 - r ^ 2) ^ (u - 1) *
        ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ (-u) := by
    ext t
    rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]
  rw [hfun, intervalIntegral.integral_const_mul,
    integral_norm_one_sub_mul_exp_sub_rpow_two_pi (-u) r θ hr, neg_neg,
    Real.ordinaryHypergeometric_euler_transform (u / 2) (u / 2) (fun _ ↦ by positivity) hr2_abs]
  have hpow : (1 - r ^ 2) ^ (u - 1) * (1 - r ^ 2) ^ (1 - u / 2 - u / 2) = 1 := by
    rw [← Real.rpow_add h1r2_pos, show u - 1 + (1 - u / 2 - u / 2) = 0 by ring, Real.rpow_zero]
  have hcalc : (1 / (2 * Real.pi)) *
      ((1 - r ^ 2) ^ (u - 1) * (2 * Real.pi * ((1 - r ^ 2) ^ (1 - u / 2 - u / 2) *
        ordinaryHypergeometric (1 - u / 2) (1 - u / 2) 1 (r ^ 2)))) =
      ((1 - r ^ 2) ^ (u - 1) * (1 - r ^ 2) ^ (1 - u / 2 - u / 2)) *
        ordinaryHypergeometric (1 - u / 2) (1 - u / 2) 1 (r ^ 2) := by
    field_simp [Real.pi_ne_zero]
  rw [hcalc, hpow, one_mul]

end HypergeometricIntegral

/-! ### 5. Biernacki–Krzyż Strict Power Series Ratio Monotonicity -/

section BiernackiKrzyzStrict

private lemma korkine_sum_range {a b : ℕ → ℝ} (hb_ne : ∀ n : ℕ, b n ≠ 0) (x y : ℝ) (N : ℕ) :
    2 * ((∑ n ∈ range N, a n * y ^ n) * (∑ m ∈ range N, b m * x ^ m) -
      (∑ n ∈ range N, a n * x ^ n) * (∑ m ∈ range N, b m * y ^ m)) =
    ∑ n ∈ range N, ∑ m ∈ range N,
      b n * b m * (a n / b n - a m / b m) * (y ^ n * x ^ m - x ^ n * y ^ m) := by
  have h1 :
      (∑ n ∈ range N, a n * y ^ n) * (∑ m ∈ range N, b m * x ^ m) -
        (∑ n ∈ range N, a n * x ^ n) * (∑ m ∈ range N, b m * y ^ m) =
      ∑ n ∈ range N, ∑ m ∈ range N,
        (a n * y ^ n * (b m * x ^ m) - a n * x ^ n * (b m * y ^ m)) := by
    simp_rw [sum_mul, mul_sum, ← sum_sub_distrib]
  have h2 :
      (∑ n ∈ range N, a n * y ^ n) * (∑ m ∈ range N, b m * x ^ m) -
        (∑ n ∈ range N, a n * x ^ n) * (∑ m ∈ range N, b m * y ^ m) =
      ∑ n ∈ range N, ∑ m ∈ range N,
        (a m * y ^ m * (b n * x ^ n) - a m * x ^ m * (b n * y ^ n)) := by
    rw [h1, sum_comm]
  have hdouble :
      2 * ((∑ n ∈ range N, a n * y ^ n) * (∑ m ∈ range N, b m * x ^ m) -
        (∑ n ∈ range N, a n * x ^ n) * (∑ m ∈ range N, b m * y ^ m)) =
      ∑ n ∈ range N, ∑ m ∈ range N,
        ((a n * y ^ n * (b m * x ^ m) - a n * x ^ n * (b m * y ^ m)) +
          (a m * y ^ m * (b n * x ^ n) - a m * x ^ m * (b n * y ^ n))) := by
    rw [two_mul]
    conv_lhs => lhs; rw [h1]
    conv_lhs => rhs; rw [h2]
    simp_rw [← sum_add_distrib]
  rw [hdouble]
  refine sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_
  have han : a n = b n * (a n / b n) := (mul_div_cancel₀ (a n) (hb_ne n)).symm
  have ham : a m = b m * (a m / b m) := (mul_div_cancel₀ (a m) (hb_ne m)).symm
  conv_lhs => rw [han, ham]
  ring

private lemma pow_mul_pow_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m n : ℕ} (hmn : m ≤ n) :
    x ^ n * y ^ m ≤ y ^ n * x ^ m := by
  have hy : 0 ≤ y := hx.trans hxy
  have hbase : x ^ (n - m) * (x ^ m * y ^ m) ≤ y ^ (n - m) * (x ^ m * y ^ m) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy (n - m))
      (mul_nonneg (pow_nonneg hx m) (pow_nonneg hy m))
  have hL : x ^ (n - m) * (x ^ m * y ^ m) = x ^ n * y ^ m := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]
  have hR : y ^ (n - m) * (x ^ m * y ^ m) = y ^ n * x ^ m := by
    calc y ^ (n - m) * (x ^ m * y ^ m) = (y ^ (n - m) * y ^ m) * x ^ m := by ring
      _ = y ^ n * x ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
  rwa [hL, hR] at hbase

private lemma korkine_term_nonneg {a b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n)
    (hc : Monotone (fun n : ℕ ↦ a n / b n)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n m : ℕ) :
    0 ≤ b n * b m * (a n / b n - a m / b m) * (y ^ n * x ^ m - x ^ n * y ^ m) := by
  have hbb : 0 ≤ b n * b m := mul_nonneg (hb_pos n).le (hb_pos m).le
  rcases le_total m n with hmn | hnm
  · have hc_diff : 0 ≤ a n / b n - a m / b m := sub_nonneg.mpr (hc hmn)
    have hxy_diff : 0 ≤ y ^ n * x ^ m - x ^ n * y ^ m :=
      sub_nonneg.mpr (pow_mul_pow_le_of_le hx hxy hmn)
    exact mul_nonneg (mul_nonneg hbb hc_diff) hxy_diff
  · have hc_diff : 0 ≤ a m / b m - a n / b n := sub_nonneg.mpr (hc hnm)
    have hxy_diff : 0 ≤ y ^ m * x ^ n - x ^ m * y ^ n :=
      sub_nonneg.mpr (pow_mul_pow_le_of_le hx hxy hnm)
    have hrew :
        b n * b m * (a n / b n - a m / b m) * (y ^ n * x ^ m - x ^ n * y ^ m) =
          b n * b m * (a m / b m - a n / b n) * (y ^ m * x ^ n - x ^ m * y ^ n) := by ring
    rw [hrew]
    exact mul_nonneg (mul_nonneg hbb hc_diff) hxy_diff

private lemma exists_gt_zero_of_monotone_nonconst {c : ℕ → ℝ} (hc : Monotone c)
    (hne : ∃ m n : ℕ, c m ≠ c n) : ∃ k : ℕ, 0 < k ∧ c 0 < c k := by
  by_contra h
  push Not at h
  have hconst : ∀ n : ℕ, c n = c 0 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · exact le_antisymm (h n hn) (hc (Nat.zero_le n))
  obtain ⟨m, n, hmn⟩ := hne
  exact hmn (by rw [hconst m, hconst n])

/-- **Biernacki–Krzyż strict monotonicity (`[0, T)`, summable form)** for monotone non-constant
coefficient ratios: if `∑ a_n x^n` and `∑ b_n x^n` are summable on `(-T, T)`, `0 < b_n` for all
`n`, and `n ↦ a_n / b_n` is monotone and non-constant, then
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is strictly increasing on `[0, T)`. -/
theorem strictMonoOn_Ico_tsum_pow_div_of_monotone_nonconst_summable {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Monotone (fun n : ℕ ↦ a n / b n))
    (hne : ∃ m n : ℕ, a m / b m ≠ a n / b n) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ico 0 T) := by
  obtain ⟨k, hk_pos, hck⟩ := exists_gt_zero_of_monotone_nonconst hc hne
  intro x hx y hy hxy
  have hx_abs : |x| < T := (abs_of_nonneg hx.1).trans_lt hx.2
  have hy_abs : |y| < T := (abs_of_nonneg hy.1).trans_lt hy.2
  have hBx : 0 < ∑' n : ℕ, b n * x ^ n :=
    (hb x hx_abs).tsum_pos (fun n ↦ mul_nonneg (hb_pos n).le (pow_nonneg hx.1 n)) 0
      (by simpa using hb_pos 0)
  have hBy : 0 < ∑' n : ℕ, b n * y ^ n :=
    (hb y hy_abs).tsum_pos (fun n ↦ mul_nonneg (hb_pos n).le (pow_nonneg hy.1 n)) 0
      (by simpa using hb_pos 0)
  have hlim :
      Tendsto (fun N : ℕ ↦
          2 * ((∑ n ∈ range N, a n * y ^ n) * (∑ m ∈ range N, b m * x ^ m) -
            (∑ n ∈ range N, a n * x ^ n) * (∑ m ∈ range N, b m * y ^ m)))
        atTop (𝓝 (2 * ((∑' n : ℕ, a n * y ^ n) * (∑' m : ℕ, b m * x ^ m) -
          (∑' n : ℕ, a n * x ^ n) * (∑' m : ℕ, b m * y ^ m)))) :=
    tendsto_const_nhds.mul
      ((((ha y hy_abs).tendsto_sum_tsum_nat).mul ((hb x hx_abs).tendsto_sum_tsum_nat)).sub
        (((ha x hx_abs).tendsto_sum_tsum_nat).mul ((hb y hy_abs).tendsto_sum_tsum_nat)))
  set δ : ℝ := b k * b 0 * (a k / b k - a 0 / b 0) * (y ^ k - x ^ k)
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk_pos
  have hδ_pos : 0 < δ :=
    mul_pos (mul_pos (mul_pos (hb_pos k) (hb_pos 0)) (sub_pos.mpr hck))
      (sub_pos.mpr (pow_lt_pow_left₀ hxy hx.1 hk_ne))
  have hge :
      δ ≤ 2 * ((∑' n : ℕ, a n * y ^ n) * (∑' m : ℕ, b m * x ^ m) -
        (∑' n : ℕ, a n * x ^ n) * (∑' m : ℕ, b m * y ^ m)) := by
    refine ge_of_tendsto hlim ((eventually_ge_atTop (k + 1)).mono fun N hN ↦ ?_)
    rw [korkine_sum_range (fun n ↦ (hb_pos n).ne') x y N]
    have hk_mem : k ∈ range N := mem_range.mpr (by omega)
    have h0_mem : 0 ∈ range N := mem_range.mpr (by omega)
    have hinner :
        δ ≤ ∑ m ∈ range N,
          b k * b m * (a k / b k - a m / b m) * (y ^ k * x ^ m - x ^ k * y ^ m) := by
      have hterm0 :
          b k * b 0 * (a k / b k - a 0 / b 0) * (y ^ k * x ^ 0 - x ^ k * y ^ 0) = δ := by
        simp [δ]
      rw [← hterm0]
      exact single_le_sum (fun m _ ↦ korkine_term_nonneg hb_pos hc hx.1 hxy.le k m) h0_mem
    exact hinner.trans <| single_le_sum
      (fun n _ ↦ sum_nonneg fun m _ ↦ korkine_term_nonneg hb_pos hc hx.1 hxy.le n m) hk_mem
  rw [div_lt_div_iff₀ hBx hBy]
  linarith

/-- **Biernacki–Krzyż strict antitonicity (`[0, T)`, summable form)** for antitone non-constant
coefficient ratios. -/
theorem strictAntiOn_Ico_tsum_pow_div_of_antitone_nonconst_summable {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Antitone (fun n : ℕ ↦ a n / b n))
    (hne : ∃ m n : ℕ, a m / b m ≠ a n / b n) :
    StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ico 0 T) := by
  have hneg := strictMonoOn_Ico_tsum_pow_div_of_monotone_nonconst_summable (a := fun n ↦ -a n)
    (fun x hx ↦ by simpa only [neg_mul] using (ha x hx).neg) hb hb_pos
    (by simpa only [neg_div] using hc.neg)
    (let ⟨m, n, hmn⟩ := hne; ⟨m, n, mt (fun h ↦ by simpa only [neg_div, neg_inj] using h) hmn⟩)
  intro x hx y hy hxy
  have hlt := hneg hx hy hxy
  simp only [neg_mul, tsum_neg, neg_div, neg_lt_neg_iff] at hlt
  exact hlt

/-- **Biernacki–Krzyż strict monotonicity (`[0, T)`)** under partial-sum convergence for monotone
non-constant coefficient ratios. -/
theorem strictMonoOn_Ico_tsum_pow_div_of_monotone_nonconst {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, a n * x ^ n) atTop (𝓝 S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, b n * x ^ n) atTop (𝓝 S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Monotone (fun n : ℕ ↦ a n / b n))
    (hne : ∃ m n : ℕ, a m / b m ≠ a n / b n) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ico 0 T) :=
  strictMonoOn_Ico_tsum_pow_div_of_monotone_nonconst_summable
    (fun _ hx ↦ PaperLib.Real.summable_pow_of_tendsto_sum_range hA hx)
    (fun _ hx ↦ PaperLib.Real.summable_pow_of_tendsto_sum_range hB hx) hb_pos hc hne

/-- **Biernacki–Krzyż strict antitonicity (`[0, T)`)** under partial-sum convergence for antitone
non-constant coefficient ratios. -/
theorem strictAntiOn_Ico_tsum_pow_div_of_antitone_nonconst {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, a n * x ^ n) atTop (𝓝 S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, b n * x ^ n) atTop (𝓝 S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Antitone (fun n : ℕ ↦ a n / b n))
    (hne : ∃ m n : ℕ, a m / b m ≠ a n / b n) :
    StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ico 0 T) :=
  strictAntiOn_Ico_tsum_pow_div_of_antitone_nonconst_summable
    (fun _ hx ↦ PaperLib.Real.summable_pow_of_tendsto_sum_range hA hx)
    (fun _ hx ↦ PaperLib.Real.summable_pow_of_tendsto_sum_range hB hx) hb_pos hc hne

/-- **Biernacki–Krzyż strict monotonicity (`(0, T)`)** under partial-sum convergence for monotone
non-constant coefficient ratios. -/
theorem strictMonoOn_Ioo_tsum_pow_div_of_monotone_nonconst {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, a n * x ^ n) atTop (𝓝 S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, b n * x ^ n) atTop (𝓝 S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Monotone (fun n : ℕ ↦ a n / b n))
    (hne : ∃ m n : ℕ, a m / b m ≠ a n / b n) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ioo 0 T) :=
  (strictMonoOn_Ico_tsum_pow_div_of_monotone_nonconst hA hB hb_pos hc hne).mono
    Set.Ioo_subset_Ico_self

/-- **Biernacki–Krzyż strict antitonicity (`(0, T)`)** under partial-sum convergence for antitone
non-constant coefficient ratios. -/
theorem strictAntiOn_Ioo_tsum_pow_div_of_antitone_nonconst {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, a n * x ^ n) atTop (𝓝 S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, b n * x ^ n) atTop (𝓝 S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Antitone (fun n : ℕ ↦ a n / b n))
    (hne : ∃ m n : ℕ, a m / b m ≠ a n / b n) :
    StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ioo 0 T) :=
  (strictAntiOn_Ico_tsum_pow_div_of_antitone_nonconst hA hB hb_pos hc hne).mono
    Set.Ioo_subset_Ico_self

end BiernackiKrzyzStrict

end Papers.arxiv_2603_11449

end
