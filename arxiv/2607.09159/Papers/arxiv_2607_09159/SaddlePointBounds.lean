module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Barman, Kamalakshya Mahatab,
   "Asymptotic Formula for Multipartitions", arXiv:2607.09159, https://arxiv.org/abs/2607.09159v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09159.SaddlePoint

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2607_09159.EtaBounds
import Papers.arxiv_2607_09159.EtaMomentBounds
import Papers.arxiv_2607_09159.EtaMoments
import Papers.arxiv_2607_09159.Multipartitions

/-!
# Quadratic Saddle-Point Equation, Tail Decay, and Preliminary Bounds

This module establishes the quadratic identity and explicit upper/lower localization estimates for
`y = saddlePoint t N` (`0 < t < N`), together with the super-exponential decay bound on the modular
tail `saddleTailA1 y = ∑_{n ≥ 1} σ₁(n) exp(-2π n / y)` and the sharp lower bound on
`Re(μ₂(i y))` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2607_09159.saddleTailA1`, `Papers.arxiv_2607_09159.saddleTailA1_def`:
  the modular exponential sum $A_1(y) = \sum_{n=1}^{\infty} \sigma_1(n) \exp(-2\pi n / y)$.
* `Papers.arxiv_2607_09159.saddleLeading`, `Papers.arxiv_2607_09159.saddleLeading_def`,
  `Papers.arxiv_2607_09159.saddleLeading_pos`: leading saddle-point approximation
  $y_0 = \sqrt{t / (24 M)}$.
* `Papers.arxiv_2607_09159.saddlePoint_quadratic_eq`,
  `Papers.arxiv_2607_09159.saddlePoint_lt_saddleLeading`,
  `Papers.arxiv_2607_09159.saddleTailA1_saddlePoint_le`,
  `Papers.arxiv_2607_09159.saddlePoint_ratio_bounds`: quadratic saddle-point equation, strict
  upper bound `y < y₀`, super-exponential bound $A_1(y) \ll (t/M)^3$, and relative ratio bounds.
* `Papers.arxiv_2607_09159.re_mu_two_ge_one_div_twelve_sub`: explicit lower bound
  $1/12 - y / (4\pi) \le \mathrm{Re}(\mu_2(i y))$ for $0 < y \le 9/50$.

## Source correspondence

Corresponds to `VERSION-4.tex` (`arXiv:2607.09159`, Section 4,
lines 538–578, and Lemma 3.6 equation (3.8), lines 379–383).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2607_09159

/-! ### 1. Modular tail `A₁(y)`, shifted weight positivity, and leading saddle point `y₀` -/

/-- The modular exponential sum
$A_1(y) = \sum_{n=0}^{\infty} \sigma_1(n + 1) \exp(-2\pi (n + 1) / y)$ for $y > 0$. -/
noncomputable def saddleTailA1 (y : ℝ) : ℝ :=
  ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
    Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y)

/-- Definitional unfolding of `saddleTailA1`. -/
theorem saddleTailA1_def (y : ℝ) :
    saddleTailA1 y =
      ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) := by
  rfl

/-- Nonnegativity of `saddleTailA1 y`. -/
theorem saddleTailA1_nonneg (y : ℝ) : 0 ≤ saddleTailA1 y :=
  tsum_nonneg fun _ ↦ by positivity

/-- Leading saddle-point approximation $y_0 = \sqrt{t / (24 M)}$ where $M = N - t / 24$. -/
noncomputable def saddleLeading (t N : ℕ) : ℝ :=
  Real.sqrt ((t : ℝ) / (24 * shiftedWeight t N))

/-- Definitional unfolding of `saddleLeading`. -/
theorem saddleLeading_def (t N : ℕ) :
    saddleLeading t N = Real.sqrt ((t : ℝ) / (24 * shiftedWeight t N)) := by
  rfl

/-- Lower bound `shiftedWeight t N > (23 / 24) * N` for `0 < N` and `t < N`. -/
theorem shiftedWeight_gt_mul_N {t N : ℕ} (hN : 0 < N) (htN : t < N) :
    (23 / 24 : ℝ) * (N : ℝ) < shiftedWeight t N := by
  rw [shiftedWeight_def]
  have h1 : (t : ℝ) < (N : ℝ) := by exact_mod_cast htN
  have h2 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Lower bound `shiftedWeight t N > (23 / 24) * t` whenever `t < N`. -/
theorem shiftedWeight_gt_mul_t {t N : ℕ} (htN : t < N) :
    (23 / 24 : ℝ) * (t : ℝ) < shiftedWeight t N := by
  rw [shiftedWeight_def]
  have h1 : (t : ℝ) < (N : ℝ) := by exact_mod_cast htN
  linarith

/-- Positivity of `shiftedWeight t N` whenever `0 < t < N`. -/
theorem shiftedWeight_pos {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    0 < shiftedWeight t N := by
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  linarith [shiftedWeight_gt_mul_t htN]

/-- Positivity of `saddleLeading t N` whenever `0 < t < N`. -/
theorem saddleLeading_pos {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    0 < saddleLeading t N := by
  rw [saddleLeading_def]
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
  positivity

/-! ### 2. Exact imaginary-axis formulas and upper/lower saddle-point bounds -/

private lemma nat_sq_le_four_pow_exp : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ n
  | 0 => by norm_num
  | m + 1 => by
      have ih := nat_sq_le_four_pow_exp m
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hc : (((m + 1 + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hp1 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [hc, pow_succ (4 : ℝ) m]
      nlinarith

private lemma re_mu_one_mul_I_eq {y : ℝ} (hy : 0 < y) :
    (mu 1 (Complex.I * y)).re = saddleTailA1 y - 1 / 24 + y / (4 * Real.pi) := by
  have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmod := mu_modularInversion 1 (z := Complex.I * y) (by simp [hy])
  simp only [Nat.one_ne_zero, ↓reduceIte, tylerP_one, one_mul, pow_one, Nat.factorial_one,
    Nat.cast_one, Nat.sub_self, pow_zero, Nat.factorial_zero] at hmod
  have hterm : ∀ n : ℕ,
      (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * y)) =
      (((ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) : ℝ) : ℂ) := fun n ↦ by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * (y : ℂ)) =
        ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ) := by
      push_cast; field_simp [hI, hy_c]
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hlin : (Complex.I * (y : ℂ) / (4 * (Real.pi : ℂ) * Complex.I)) * 1 =
      ((y / (4 * Real.pi) : ℝ) : ℂ) := by
    push_cast; field_simp [hI, hpi]
  simp_rw [hterm, ← Complex.ofReal_tsum, hlin] at hmod
  have hmod' : mu 1 (Complex.I * y) =
      ((saddleTailA1 y - 1 / 24 + y / (4 * Real.pi) : ℝ) : ℂ) := by
    rw [hmod, saddleTailA1_def]
    push_cast
    ring
  have hre := congrArg Complex.re hmod'
  rwa [Complex.ofReal_re] at hre

/-- Quadratic equation satisfied by `y = saddlePoint t N` for `0 < t` and `0 < N`:
`y ^ 2 * M + t * y / (4π) - t / 24 + t * A₁(y) = 0` where `M = shiftedWeight t N`. -/
theorem saddlePoint_quadratic_eq {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    let y := saddlePoint t N
    y ^ 2 * shiftedWeight t N + (t : ℝ) * y / (4 * Real.pi) - (t : ℝ) / 24 +
      (t : ℝ) * saddleTailA1 y = 0 := by
  intro y
  have hy : 0 < y := saddlePoint_pos ht hN
  have hspec := saddlePoint_spec_re ht hN
  change y ^ 2 * shiftedWeight t N + (t : ℝ) * (mu 1 (Complex.I * y)).re = 0 at hspec
  rw [re_mu_one_mul_I_eq hy] at hspec
  linear_combination hspec

/-- For all `0 < t < N`, the unique saddle point satisfies `saddlePoint t N < saddleLeading t N`. -/
theorem saddlePoint_lt_saddleLeading {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    saddlePoint t N < saddleLeading t N := by
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
  let y : ℝ := saddlePoint t N
  have hy_pos : 0 < y := saddlePoint_pos ht hN
  have hquad := saddlePoint_quadratic_eq ht hN
  change y ^ 2 * shiftedWeight t N + (t : ℝ) * y / (4 * Real.pi) - (t : ℝ) / 24 +
    (t : ℝ) * saddleTailA1 y = 0 at hquad
  have hA1 : 0 ≤ saddleTailA1 y := saddleTailA1_nonneg y
  have hty : 0 < (t : ℝ) * y / (4 * Real.pi) := by positivity
  have hy2 : y ^ 2 < (t : ℝ) / (24 * shiftedWeight t N) := by
    rw [lt_div_iff₀ (by positivity)]
    change y ^ 2 * (24 * shiftedWeight t N) < (t : ℝ)
    nlinarith
  rw [saddleLeading_def, Real.lt_sqrt hy_pos.le]
  exact hy2

private lemma saddleTailA1_le_exp_of_le_nine_fiftieths {y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 9 / 50) :
    saddleTailA1 y ≤ 8 * Real.exp (-2 * Real.pi / y) := by
  let r : ℝ := Real.exp (-2 * Real.pi / y)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have h2py : 34 ≤ 2 * Real.pi / y := by
    rw [le_div_iff₀ hy0]
    nlinarith [Real.pi_gt_d2]
  have hr_le : r ≤ 1 / 16 := by
    have hexp : (16 : ℝ) ≤ Real.exp (2 * Real.pi / y) := by
      have h1 := Real.add_one_le_exp (2 * Real.pi / y)
      linarith
    have hr_inv : r = (Real.exp (2 * Real.pi / y))⁻¹ := by
      dsimp [r]
      rw [show -2 * Real.pi / y = -(2 * Real.pi / y) by ring, Real.exp_neg]
    rw [hr_inv, one_div]
    exact inv_anti₀ (by norm_num) hexp
  have h4r_lt : 4 * r < 1 := by linarith
  have hgeom : Summable fun n : ℕ ↦ (4 * r) * (4 * r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) h4r_lt).mul_left (4 * r)
  have hterm : ∀ n : ℕ,
      (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) ≤ (4 * r) * (4 * r) ^ n := by
    intro n
    have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
    have hexp : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) = r ^ (n + 1) := by
      change Real.exp _ = (Real.exp (-2 * Real.pi / y)) ^ (n + 1)
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp]
    calc (ArithmeticFunction.sigma 1 (n + 1) : ℝ) * r ^ (n + 1)
        ≤ (4 * (4 : ℝ) ^ n) * r ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hsig.trans (nat_sq_le_four_pow_exp n)) (pow_nonneg hr0 _)
      _ = (4 * r) * (4 * r) ^ n := by rw [pow_succ', mul_pow]; ring
  have hsumm := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hgeom
  have htsum := Summable.tsum_le_tsum hterm hsumm hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h4r_lt, ← div_eq_mul_inv] at htsum
  rw [saddleTailA1_def]
  refine htsum.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 1 / 2 ≤ 1 - 4 * r := by linarith
  nlinarith

private lemma exp_neg_two_pi_div_saddlePoint_le {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    Real.exp (-2 * Real.pi / saddlePoint t N) ≤
      (1 / 1000000 : ℝ) * ((t : ℝ) / shiftedWeight t N) ^ 3 := by
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
  let y : ℝ := saddlePoint t N
  let y₀ : ℝ := saddleLeading t N
  have hy0 : 0 < y := saddlePoint_pos ht hN
  have hy_lt : y < y₀ := saddlePoint_lt_saddleLeading ht htN
  let u : ℝ := Real.sqrt (shiftedWeight t N / (t : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hM_pos ht_pos)
  have hy0_eq : y₀ = 1 / (Real.sqrt 24 * u) := by
    dsimp [y₀, u]
    rw [saddleLeading_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]
    have hmul : 24 * (shiftedWeight t N / (t : ℝ)) = ((t : ℝ) / (24 * shiftedWeight t N))⁻¹ := by
      field_simp [ht_pos.ne', hM_pos.ne']
    rw [hmul, Real.sqrt_inv, one_div, inv_inv]
  have h30_le : 30 * u ≤ 2 * Real.pi / y := by
    have hpi24 : 30 ≤ 2 * Real.pi * Real.sqrt 24 := by
      have hs24 : (48 / 10 : ℝ) < Real.sqrt 24 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith [Real.pi_gt_d2]
    have h2py0 : 30 * u ≤ 2 * Real.pi / y₀ := by
      rw [div_eq_mul_inv, hy0_eq, one_div, inv_inv]
      calc 30 * u ≤ (2 * Real.pi * Real.sqrt 24) * u :=
            mul_le_mul_of_nonneg_right hpi24 hu_pos.le
        _ = 2 * Real.pi * (Real.sqrt 24 * u) := by ring
    calc 30 * u ≤ 2 * Real.pi / y₀ := h2py0
      _ ≤ 2 * Real.pi / y := div_le_div_of_nonneg_left (by positivity) hy0 hy_lt.le
  have hexp_u : Real.exp (-(30 * u)) ≤ (1 / 1000000 : ℝ) * (u ^ 6)⁻¹ := by
    have hp6 := Real.pow_div_factorial_le_exp (x := 30 * u) (by positivity) 6
    have hexp_ge : (729000000 : ℝ) * u ^ 6 / 720 ≤ Real.exp (30 * u) := by
      norm_num [Nat.factorial] at hp6
      linarith
    have hinv : Real.exp (-(30 * u)) ≤ 720 / ((729000000 : ℝ) * u ^ 6) := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by positivity) hexp_ge).trans_eq (inv_div _ _)
    refine hinv.trans ?_
    rw [div_eq_mul_inv, mul_inv]
    have hc : (720 : ℝ) * (729000000 : ℝ)⁻¹ ≤ 1 / 1000000 := by norm_num
    calc 720 * ((729000000 : ℝ)⁻¹ * (u ^ 6)⁻¹)
        = (720 * (729000000 : ℝ)⁻¹) * (u ^ 6)⁻¹ := by ring
      _ ≤ (1 / 1000000 : ℝ) * (u ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_right hc (by positivity)
  have hu_pow : (u ^ 6)⁻¹ = ((t : ℝ) / shiftedWeight t N) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity),
      ← inv_pow, inv_div]
  calc Real.exp (-2 * Real.pi / y)
      ≤ Real.exp (-(30 * u)) := by
        rw [show -2 * Real.pi / y = -(2 * Real.pi / y) by ring]
        exact Real.exp_le_exp.mpr (neg_le_neg h30_le)
    _ ≤ (1 / 1000000 : ℝ) * (u ^ 6)⁻¹ := hexp_u
    _ = (1 / 1000000 : ℝ) * ((t : ℝ) / shiftedWeight t N) ^ 3 := by rw [hu_pow]

/-- Super-exponential bound on `saddleTailA1 (saddlePoint t N)` in powers of `t / M` for all
`0 < t < N`. -/
theorem saddleTailA1_saddlePoint_le {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    saddleTailA1 (saddlePoint t N) ≤
      (1 / 100000 : ℝ) * ((t : ℝ) / shiftedWeight t N) ^ 3 := by
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
  have h1 := saddleTailA1_le_exp_of_le_nine_fiftieths (saddlePoint_pos ht hN)
    (saddlePoint_lt_nine_fiftieths ht htN).le
  have h2 := exp_neg_two_pi_div_saddlePoint_le ht htN
  have h3nn : 0 ≤ ((t : ℝ) / shiftedWeight t N) ^ 3 := by positivity
  calc saddleTailA1 (saddlePoint t N)
      ≤ 8 * Real.exp (-2 * Real.pi / saddlePoint t N) := h1
    _ ≤ 8 * ((1 / 1000000 : ℝ) * ((t : ℝ) / shiftedWeight t N) ^ 3) := by gcongr
    _ ≤ (1 / 100000 : ℝ) * ((t : ℝ) / shiftedWeight t N) ^ 3 := by nlinarith

/-- Uniform bounds on the ratio `y / y₀` for `y = saddlePoint t N` and `y₀ = saddleLeading t N`
across `0 < t < N`. -/
theorem saddlePoint_ratio_bounds {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    0 < 1 - saddlePoint t N / saddleLeading t N ∧
      1 - saddlePoint t N / saddleLeading t N ≤
        (1 / 2 : ℝ) * Real.sqrt ((t : ℝ) / shiftedWeight t N) ∧
      (4 / 9 : ℝ) < saddlePoint t N / saddleLeading t N := by
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
  let y : ℝ := saddlePoint t N
  let y₀ : ℝ := saddleLeading t N
  have hy0 : 0 < y := saddlePoint_pos ht hN
  have hy₀0 : 0 < y₀ := saddleLeading_pos ht htN
  have hy_lt : y < y₀ := saddlePoint_lt_saddleLeading ht htN
  have h1 : 0 < 1 - y / y₀ := sub_pos.mpr ((div_lt_one hy₀0).mpr hy_lt)
  have hquad := saddlePoint_quadratic_eq ht hN
  change y ^ 2 * shiftedWeight t N + (t : ℝ) * y / (4 * Real.pi) - (t : ℝ) / 24 +
    (t : ℝ) * saddleTailA1 y = 0 at hquad
  have hy0_sq : y₀ ^ 2 = (t : ℝ) / (24 * shiftedWeight t N) := by
    dsimp [y₀]
    rw [saddleLeading_def, Real.sq_sqrt (by positivity)]
  have hdiff_sq : (y₀ - y) * (y₀ + y) =
      ((t : ℝ) / shiftedWeight t N) * (y / (4 * Real.pi) + saddleTailA1 y) := by
    have h2 : y₀ ^ 2 * shiftedWeight t N = (t : ℝ) / 24 := by
      rw [hy0_sq]; field_simp [hM_pos.ne']
    calc (y₀ - y) * (y₀ + y)
        = (y₀ ^ 2 * shiftedWeight t N - y ^ 2 * shiftedWeight t N) / shiftedWeight t N := by
          field_simp [hM_pos.ne']; ring
      _ = ((t : ℝ) / 24 - ((t : ℝ) / 24 - (t : ℝ) * y / (4 * Real.pi) -
            (t : ℝ) * saddleTailA1 y)) / shiftedWeight t N := by
          rw [h2]
          congr 1
          linarith
      _ = ((t : ℝ) / shiftedWeight t N) * (y / (4 * Real.pi) + saddleTailA1 y) := by ring
  have hA1 := saddleTailA1_saddlePoint_le ht htN
  have htM_le : (t : ℝ) / shiftedWeight t N < 24 / 23 := by
    rw [div_lt_iff₀ hM_pos]
    linarith [shiftedWeight_gt_mul_t htN]
  have hA1_le : 24 * saddleTailA1 y ≤
      (1 / 1000 : ℝ) * Real.sqrt ((t : ℝ) / shiftedWeight t N) := by
    have htm_sq : ((t : ℝ) / shiftedWeight t N) ^ 2 ≤ (24 / 23 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htM_le.le 2
    have htm5 : ((t : ℝ) / shiftedWeight t N) ^ 3 =
        ((t : ℝ) / shiftedWeight t N) ^ 2 *
          (Real.sqrt ((t : ℝ) / shiftedWeight t N)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hs_le : Real.sqrt ((t : ℝ) / shiftedWeight t N) ≤ 24 / 23 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    have hcube : ((t : ℝ) / shiftedWeight t N) ^ 3 ≤
        (24 / 23 : ℝ) ^ 3 * Real.sqrt ((t : ℝ) / shiftedWeight t N) := by
      rw [htm5]
      have hsq2 : (Real.sqrt ((t : ℝ) / shiftedWeight t N)) ^ 2 ≤
          (24 / 23 : ℝ) * Real.sqrt ((t : ℝ) / shiftedWeight t N) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hs_le (Real.sqrt_nonneg _)
      calc ((t : ℝ) / shiftedWeight t N) ^ 2 *
            (Real.sqrt ((t : ℝ) / shiftedWeight t N)) ^ 2
          ≤ (24 / 23 : ℝ) ^ 2 * ((24 / 23 : ℝ) * Real.sqrt ((t : ℝ) / shiftedWeight t N)) :=
            mul_le_mul htm_sq hsq2 (by positivity) (by positivity)
        _ = (24 / 23 : ℝ) ^ 3 * Real.sqrt ((t : ℝ) / shiftedWeight t N) := by ring
    nlinarith
  have hupper : 1 - y / y₀ ≤ (1 / 2 : ℝ) * Real.sqrt ((t : ℝ) / shiftedWeight t N) := by
    have hdiv : 1 - y / y₀ = (y₀ - y) / y₀ := by field_simp [hy₀0.ne']
    rw [hdiv]
    have hle1 : (y₀ - y) * y₀ ≤ (y₀ - y) * (y₀ + y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hle2 : (y₀ - y) / y₀ ≤
        ((t : ℝ) / shiftedWeight t N) * (y₀ / (4 * Real.pi) + saddleTailA1 y) / y₀ ^ 2 := by
      rw [div_le_div_iff₀ hy₀0 (pow_pos hy₀0 2)]
      calc (y₀ - y) * y₀ ^ 2 = ((y₀ - y) * y₀) * y₀ := by ring
        _ ≤ ((y₀ - y) * (y₀ + y)) * y₀ := mul_le_mul_of_nonneg_right hle1 hy₀0.le
        _ = ((t : ℝ) / shiftedWeight t N) * (y / (4 * Real.pi) + saddleTailA1 y) * y₀ := by
            rw [hdiff_sq]
        _ ≤ ((t : ℝ) / shiftedWeight t N) * (y₀ / (4 * Real.pi) + saddleTailA1 y) * y₀ := by
            gcongr
    have hsimp : ((t : ℝ) / shiftedWeight t N) * (y₀ / (4 * Real.pi) + saddleTailA1 y) / y₀ ^ 2 =
        Real.sqrt 24 / (4 * Real.pi) * Real.sqrt ((t : ℝ) / shiftedWeight t N) +
          24 * saddleTailA1 y := by
      rw [hy0_sq]
      dsimp [y₀]
      simp_rw [saddleLeading_def, Real.sqrt_div ht_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]
      have hs24_ne : Real.sqrt 24 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 24)).ne'
      have hsM_ne : Real.sqrt (shiftedWeight t N) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      field_simp [hM_pos.ne', ht_pos.ne', Real.pi_ne_zero, hs24_ne, hsM_ne, hst_ne]
      have h24 : Real.sqrt 24 * Real.sqrt 24 = 24 := Real.mul_self_sqrt (by norm_num)
      calc (Real.sqrt t + Real.sqrt 24 * Real.sqrt (shiftedWeight t N) * 4 * Real.pi *
              saddleTailA1 y) * 24
          = Real.sqrt t * (Real.sqrt 24 * Real.sqrt 24) +
              Real.sqrt 24 * (Real.sqrt (shiftedWeight t N) * 4 * Real.pi *
                saddleTailA1 y * 24) := by
            rw [h24]; ring
        _ = Real.sqrt 24 * (Real.sqrt t * Real.sqrt 24 +
              Real.sqrt (shiftedWeight t N) * 4 * Real.pi * saddleTailA1 y * 24) := by
            ring
    have hconst : Real.sqrt 24 / (4 * Real.pi) ≤ 4 / 10 := by
      have hs24 : Real.sqrt 24 < 4.9 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_d2]
    calc (y₀ - y) / y₀
        ≤ Real.sqrt 24 / (4 * Real.pi) * Real.sqrt ((t : ℝ) / shiftedWeight t N) +
            24 * saddleTailA1 y := hle2.trans_eq hsimp
      _ ≤ (4 / 10 : ℝ) * Real.sqrt ((t : ℝ) / shiftedWeight t N) +
            (1 / 1000 : ℝ) * Real.sqrt ((t : ℝ) / shiftedWeight t N) := by
          gcongr
      _ ≤ (1 / 2 : ℝ) * Real.sqrt ((t : ℝ) / shiftedWeight t N) := by
          nlinarith [Real.sqrt_nonneg ((t : ℝ) / shiftedWeight t N)]
  have hlower : (4 / 9 : ℝ) < y / y₀ := by
    have hs_lt : Real.sqrt ((t : ℝ) / shiftedWeight t N) < 10 / 9 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith
    linarith
  exact ⟨h1, hupper, hlower⟩

/-- Explicit lower bound `1 / 12 - y / (4π) ≤ (mu 2 (Complex.I * y)).re` for `0 < y ≤ 1`. -/
theorem re_mu_two_ge_one_div_twelve_sub {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1) :
    1 / 12 - y / (4 * Real.pi) ≤ (mu 2 (Complex.I * (y : ℂ))).re := by
  have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmod := mu_modularInversion 2 (z := Complex.I * y) (by simp [hy0])
  simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte] at hmod
  have hterm : ∀ n : ℕ,
      tylerP 2 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * y)) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * y)) =
      (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2) * (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) : ℝ) : ℂ) := fun n ↦ by
    have harg1 : 2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * (y : ℂ)) =
        ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ) := by
      push_cast; field_simp [hI, hy_c]
    have harg2 : -2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * (y : ℂ)) =
        ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ) := by
      push_cast; field_simp [hI, hy_c]
    rw [harg1, harg2, tylerP_two, ← Complex.ofReal_exp]
    push_cast
    ring
  have hlin : (Complex.I * (y : ℂ) / (4 * (Real.pi : ℂ) * Complex.I)) *
      ((-1 : ℂ) ^ (2 - 1) * ((2 - 1).factorial : ℂ)) =
      ((-(y / (4 * Real.pi)) : ℝ) : ℂ) := by
    norm_num [Nat.factorial]
    field_simp [hI, hpi]
  have hcst : ((-1 : ℂ) ^ 2 * (Nat.factorial 2 : ℂ)) / 24 = ((1 / 12 : ℝ) : ℂ) := by
    norm_num [Nat.factorial]
  simp_rw [hterm, ← Complex.ofReal_tsum, hcst, hlin] at hmod
  have hre := congrArg Complex.re hmod
  simp only [← Complex.ofReal_add, Complex.ofReal_re] at hre
  rw [hre]
  have htsum_nn : 0 ≤ ∑' n : ℕ, (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2) *
      (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
      Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) := by
    refine tsum_nonneg fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hdiv : 2 ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y := by
      rw [le_div_iff₀ hy0]; nlinarith [Real.pi_gt_three]
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
  linarith

end Papers.arxiv_2607_09159
