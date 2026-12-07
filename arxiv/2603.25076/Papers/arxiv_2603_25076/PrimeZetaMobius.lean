module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Analytical continuation of
   prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)", arXiv:2603.25076v2,
   https://arxiv.org/abs/2603.25076v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.PrimeZeta.ExponentialIntegralContinuation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Prime Zeta Series and Möbius Inversion (`arXiv:2603.25076v2`)

This module formalizes Eq (1)–(2) from Section 1 of Artur Kawalec, *Analytical continuation of
prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)* (`arXiv:2603.25076v2`):

- **Eq (1)**: absolute convergence of the prime zeta Dirichlet series `PaperLib.Complex.primeZeta s`
  if and only if $1 < \mathrm{Re}(s)$.
- **Eq (2)**: the Euler-product logarithm branch
  $\log_{\mathrm{EP}}\zeta(s) = P(s) + T(s) = \sum_{m=1}^{\infty} \frac{P(ms)}{m}$ and the
  Möbius inversion identity $P(s) = \sum_{n=1}^{\infty} \frac{\mu(n)}{n} \log \zeta(ns)$ for
  all $\mathrm{Re}(s) > 1$ (with principal `Complex.log` for $\mathrm{Re}(s) \ge 2$ and for real
  $s > 1$).

## Main declarations

- `Papers.arxiv_2603_25076.summable_norm_prime_cpow_neg_iff`
- `Papers.arxiv_2603_25076.eulerProductLogZeta`,
  `Papers.arxiv_2603_25076.eulerProductLogZeta_def`,
  `Papers.arxiv_2603_25076.eulerProductLogZeta_apply`,
  `Papers.arxiv_2603_25076.eulerProductLogZeta_eq_tsum`,
  `Papers.arxiv_2603_25076.exp_eulerProductLogZeta`,
  `Papers.arxiv_2603_25076.eulerProductLogZeta_ofReal_eq_log`,
  `Papers.arxiv_2603_25076.norm_eulerProductLogZeta_lt_pi_of_two_le_re`,
  `Papers.arxiv_2603_25076.eulerProductLogZeta_eq_log_of_two_le_re`
- `Papers.arxiv_2603_25076.primeZeta_eq_tsum_moebius_eulerProductLogZeta`,
  `Papers.arxiv_2603_25076.primeZeta_eq_tsum_moebius_log_zeta_of_two_le_re`,
  `Papers.arxiv_2603_25076.primeZeta_ofReal_eq_tsum_moebius_log_zeta`

## Source correspondence

- `prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex`:
  - Eq (1) (L42–44): `PaperLib.Complex.primeZeta`, `summable_norm_prime_cpow_neg_iff`.
  - Eq (2) (L47–50): `eulerProductLogZeta`, `primeZeta_eq_tsum_moebius_eulerProductLogZeta`,
    `primeZeta_eq_tsum_moebius_log_zeta_of_two_le_re`,
    `primeZeta_ofReal_eq_tsum_moebius_log_zeta`.

## Formalization notes

None for Section 1.
-/

public section

namespace Papers.arxiv_2603_25076

open Complex Filter Finset
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The prime zeta Dirichlet series $\sum_p p^{-s}$ converges absolutely if and only if
$1 < \mathrm{Re}(s)$ (Eq (1)). -/
theorem summable_norm_prime_cpow_neg_iff {s : ℂ} :
    Summable (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-s)‖) ↔ 1 < s.re :=
  summable_norm_iff.trans PaperLib.Complex.summable_prime_cpow_neg_iff

/-- Euler-product branch of $\log \zeta(s) = P(s) + T(s) = \sum_{m=1}^{\infty} \frac{P(ms)}{m}$
for $\mathrm{Re}(s) > 1$. -/
noncomputable def eulerProductLogZeta (s : ℂ) : ℂ :=
  PaperLib.Complex.primeZeta s + PaperLib.Complex.primeZetaHigherPowerSum s

/-- Definitional unfolding lemma for `eulerProductLogZeta`. -/
lemma eulerProductLogZeta_def (s : ℂ) :
    eulerProductLogZeta s =
      PaperLib.Complex.primeZeta s + PaperLib.Complex.primeZetaHigherPowerSum s := by
  rfl

/-- Pointwise evaluation of `eulerProductLogZeta`. -/
@[simp]
lemma eulerProductLogZeta_apply (s : ℂ) :
    eulerProductLogZeta s =
      PaperLib.Complex.primeZeta s + PaperLib.Complex.primeZetaHigherPowerSum s := by
  rfl

/-- Series expansion $\log \zeta(s) = \sum_{m=0}^{\infty} \frac{P((m + 1)s)}{m + 1}$ for
$\mathrm{Re}(s) > 1$. -/
theorem eulerProductLogZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    eulerProductLogZeta s =
      ∑' m : ℕ, PaperLib.Complex.primeZeta (((m + 1 : ℕ) : ℂ) * s) / ((m + 1 : ℕ) : ℂ) := by
  have hsum_tail := PaperLib.Complex.summable_primeZetaHigherPowerSum (by linarith : 1 / 2 < s.re)
  have hsum_all :
      Summable (fun m : ℕ ↦
        PaperLib.Complex.primeZeta (((m + 1 : ℕ) : ℂ) * s) / ((m + 1 : ℕ) : ℂ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.add_assoc] using hsum_tail
  rw [hsum_all.tsum_eq_zero_add]
  simp [eulerProductLogZeta_apply, PaperLib.Complex.primeZetaHigherPowerSum_def, Nat.add_assoc]

/-- Exponential identity $\exp(\log_{\mathrm{EP}} \zeta(s)) = \zeta(s)$ for $\mathrm{Re}(s) > 1$.
-/
theorem exp_eulerProductLogZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (eulerProductLogZeta s) = riemannZeta s :=
  PaperLib.Complex.exp_primeZeta_add_higherPowerSum hs

private lemma norm_primeZeta_nat_mul_le {s : ℂ} (hs : 1 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖PaperLib.Complex.primeZeta ((k : ℂ) * s)‖ ≤
      PaperLib.Real.primeZeta s.re * ((2 : ℝ) ^ (-s.re)) ^ (k - 1) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hks_re : 1 < ((k : ℂ) * s).re := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hre : ((k : ℂ) * s).re = (k : ℝ) * s.re := by simp
    rw [hre]
    nlinarith
  rw [PaperLib.Complex.primeZeta_def, PaperLib.Real.primeZeta_def, ← tsum_mul_right]
  have hsum_c : Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-((k : ℂ) * s))) :=
    PaperLib.Complex.summable_prime_cpow_neg_iff.mpr hks_re
  have hsum_r : Summable (fun p : Nat.Primes ↦
      (p : ℝ) ^ (-s.re) * ((2 : ℝ) ^ (-s.re)) ^ (k - 1)) :=
    (PaperLib.Real.summable_prime_rpow_neg_iff.mpr hs).mul_right _
  calc ‖∑' p : Nat.Primes, (p : ℂ) ^ (-((k : ℂ) * s))‖
      ≤ ∑' p : Nat.Primes, ‖(p : ℂ) ^ (-((k : ℂ) * s))‖ :=
        norm_tsum_le_tsum_norm hsum_c.norm
    _ ≤ ∑' p : Nat.Primes, (p : ℝ) ^ (-s.re) * ((2 : ℝ) ^ (-s.re)) ^ (k - 1) := by
        refine Summable.tsum_le_tsum (fun p ↦ ?_) hsum_c.norm hsum_r
        have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        have hexp : (-((k : ℂ) * s)).re = -s.re + ((k - 1 : ℕ) : ℝ) * (-s.re) := by
          have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
            have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
            exact_mod_cast this
          simp only [neg_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
          rw [hk_cast]
          ring
        rw [hexp, Real.rpow_add hp_pos, mul_comm ((k - 1 : ℕ) : ℝ) (-s.re),
          Real.rpow_mul hp_pos.le, Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hp_pos.le _)
        exact pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _)
          (Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hs_pos.le)) (k - 1)

/-- For every real $s > 1$, `eulerProductLogZeta (s : ℂ)` agrees with the principal complex
logarithm `Complex.log (riemannZeta (s : ℂ))`. -/
theorem eulerProductLogZeta_ofReal_eq_log {s : ℝ} (hs : 1 < s) :
    eulerProductLogZeta (s : ℂ) = Complex.log (riemannZeta (s : ℂ)) := by
  have hs_re : 1 < (s : ℂ).re := by simpa using hs
  have him_p : (PaperLib.Complex.primeZeta (s : ℂ)).im = 0 := by
    rw [PaperLib.Complex.primeZeta_ofReal, Complex.ofReal_im]
  have him_t : (PaperLib.Complex.primeZetaHigherPowerSum (s : ℂ)).im = 0 := by
    rw [PaperLib.Complex.primeZetaHigherPowerSum_def]
    have hfun :
        (fun n : ℕ ↦
          PaperLib.Complex.primeZeta (((n + 2 : ℕ) : ℂ) * (s : ℂ)) / ((n + 2 : ℕ) : ℂ)) =
        fun n : ℕ ↦
          ((PaperLib.Real.primeZeta (((n + 2 : ℕ) : ℝ) * s) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
      ext n
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, PaperLib.Complex.primeZeta_ofReal,
        ← Complex.ofReal_div]
    rw [hfun, ← Complex.ofReal_tsum, Complex.ofReal_im]
  have him : (eulerProductLogZeta (s : ℂ)).im = 0 := by
    rw [eulerProductLogZeta_apply, Complex.add_im, him_p, him_t, add_zero]
  rw [← exp_eulerProductLogZeta hs_re, Complex.log_exp] <;> linarith [Real.pi_pos]

/-- For every complex $s$ with $\mathrm{Re}(s) \ge 2$, `‖eulerProductLogZeta s‖ < Real.pi`. -/
theorem norm_eulerProductLogZeta_lt_pi_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖eulerProductLogZeta s‖ < Real.pi := by
  have hs1 : 1 < s.re := by linarith
  have hs_pos : 0 < s.re := by linarith
  have h2s : (2 : ℝ) ^ (-s.re) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 4 := by norm_num
  have h_pz : PaperLib.Real.primeZeta s.re ≤ PaperLib.Real.primeZeta 2 := by
    rcases eq_or_lt_of_le hs with h_eq | h_lt
    · rw [h_eq]
    · exact (PaperLib.Real.primeZeta_strictAntiOn (by norm_num) hs1 h_lt).le
  have hsum_geom : Summable (fun m : ℕ ↦ PaperLib.Real.primeZeta 2 * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsum_term :
      Summable (fun m : ℕ ↦
        PaperLib.Complex.primeZeta (((m + 1 : ℕ) : ℂ) * s) / ((m + 1 : ℕ) : ℂ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.add_assoc] using
      PaperLib.Complex.summable_primeZetaHigherPowerSum (by linarith : 1 / 2 < s.re)
  have hnorm_le : ‖eulerProductLogZeta s‖ ≤ PaperLib.Real.primeZeta 2 * (4 / 3 : ℝ) := by
    rw [eulerProductLogZeta_eq_tsum hs1]
    calc ‖∑' m : ℕ, PaperLib.Complex.primeZeta (((m + 1 : ℕ) : ℂ) * s) / ((m + 1 : ℕ) : ℂ)‖
        ≤ ∑' m : ℕ, ‖PaperLib.Complex.primeZeta (((m + 1 : ℕ) : ℂ) * s) / ((m + 1 : ℕ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsum_term.norm
      _ ≤ ∑' m : ℕ, PaperLib.Real.primeZeta 2 * (1 / 4 : ℝ) ^ m := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_) hsum_term.norm hsum_geom
          rw [norm_div, Complex.norm_natCast]
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
          have h1 :=
            div_le_self (norm_nonneg (PaperLib.Complex.primeZeta (((m + 1 : ℕ) : ℂ) * s))) hm1
          have h2 := norm_primeZeta_nat_mul_le hs1 (by omega : 1 ≤ m + 1)
          rw [Nat.add_sub_cancel] at h2
          have h3 : ((2 : ℝ) ^ (-s.re)) ^ m ≤ (1 / 4 : ℝ) ^ m :=
            pow_le_pow_left₀ (Real.rpow_nonneg zero_le_two _) h2s m
          calc ‖PaperLib.Complex.primeZeta (((m + 1 : ℕ) : ℂ) * s)‖ / ((m + 1 : ℕ) : ℝ)
              ≤ ‖PaperLib.Complex.primeZeta (((m + 1 : ℕ) : ℂ) * s)‖ := h1
            _ ≤ PaperLib.Real.primeZeta s.re * ((2 : ℝ) ^ (-s.re)) ^ m := h2
            _ ≤ PaperLib.Real.primeZeta 2 * (1 / 4 : ℝ) ^ m :=
                mul_le_mul h_pz h3 (by positivity) (PaperLib.Real.primeZeta_nonneg _)
      _ = PaperLib.Real.primeZeta 2 * (4 / 3 : ℝ) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          ring
  have hlt_zeta : PaperLib.Real.primeZeta 2 < (riemannZeta 2).re - 1 :=
    PaperLib.Real.primeZeta_two_lt_riemannZeta_two_sub_one
  have hzeta2_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]
    norm_cast
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
  linarith

/-- For every complex $s$ with $\mathrm{Re}(s) \ge 2$, `eulerProductLogZeta s` agrees with the
principal complex logarithm `Complex.log (riemannZeta s)`. -/
theorem eulerProductLogZeta_eq_log_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    eulerProductLogZeta s = Complex.log (riemannZeta s) := by
  have hlt : ‖eulerProductLogZeta s‖ < Real.pi := norm_eulerProductLogZeta_lt_pi_of_two_le_re hs
  have him_abs : |(eulerProductLogZeta s).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt hlt
  have him_bounds := abs_lt.mp him_abs
  rw [← exp_eulerProductLogZeta (by linarith : 1 < s.re),
    Complex.log_exp him_bounds.1 him_bounds.2.le]

private lemma moebius_mul_coe_zeta_divisors_sum (k : ℕ) (_hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) = if k = 1 then 1 else 0 := by
  have h1 : (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) k =
      if k = 1 then 1 else 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rfl
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h1
  have h2 := congrArg (Int.cast (R := ℂ)) h1
  push_cast at h2
  split_ifs at h2 ⊢ <;> simpa using h2

private def divisorSigmaEquiv :
    (Σ k : ℕ, {d : ℕ // d ∈ (k + 1).divisors}) ≃ ℕ × ℕ where
  toFun x := (x.2.1 - 1, (x.1 + 1) / x.2.1 - 1)
  invFun p :=
    ⟨(p.1 + 1) * (p.2 + 1) - 1,
      ⟨p.1 + 1, Nat.mem_divisors.mpr ⟨by
        have hpos : 0 < (p.1 + 1) * (p.2 + 1) := by positivity
        rw [Nat.sub_add_cancel hpos]
        exact dvd_mul_right _ _, Nat.succ_ne_zero _⟩⟩⟩
  left_inv x := by
    rcases x with ⟨k, ⟨d, hd⟩⟩
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hq_pos : 0 < (k + 1) / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hdvd) hd_pos
    have hmul : d * ((k + 1) / d) = k + 1 := Nat.mul_div_cancel' hdvd
    ext
    · dsimp only
      rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, hmul, Nat.add_sub_cancel]
    · simp only [Nat.sub_add_cancel hd_pos]
  right_inv p := by
    have hpos : 0 < (p.1 + 1) * (p.2 + 1) := by positivity
    ext
    · simp
    · simp [Nat.sub_add_cancel hpos, Nat.mul_div_cancel_left _ (Nat.succ_pos p.1)]

/-- **Eq (2) Möbius inversion for the prime zeta function** (Euler-product logarithm branch):
for every $s \in \mathbb{C}$ with $1 < \mathrm{Re}(s)$,
$$P(s) = \sum_{n=1}^{\infty} \frac{\mu(n)}{n}\,\log_{\mathrm{EP}}\zeta(ns).$$ -/
theorem primeZeta_eq_tsum_moebius_eulerProductLogZeta {s : ℂ} (hs : 1 < s.re) :
    PaperLib.Complex.primeZeta s =
      ∑' n : ℕ, ((ArithmeticFunction.moebius (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        eulerProductLogZeta (((n + 1 : ℕ) : ℂ) * s) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  set r : ℝ := (2 : ℝ) ^ (-s.re)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  let F : ℕ × ℕ → ℂ := fun p ↦
    ((ArithmeticFunction.moebius (p.1 + 1) : ℂ) / ((p.1 + 1 : ℕ) : ℂ)) *
      (PaperLib.Complex.primeZeta (((p.2 + 1 : ℕ) : ℂ) * (((p.1 + 1 : ℕ) : ℂ) * s)) /
        ((p.2 + 1 : ℕ) : ℂ))
  have hgeom1 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr_nn hr_lt1
  have hgeom2 : Summable (fun p : ℕ × ℕ ↦ PaperLib.Real.primeZeta s.re * (r ^ p.1 * r ^ p.2)) :=
    (hgeom1.mul_of_nonneg hgeom1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  have hF_sum : Summable F := by
    refine hgeom2.of_norm_bounded fun p ↦ ?_
    dsimp only [F]
    have hmul_arg : (((p.2 + 1 : ℕ) : ℂ) * (((p.1 + 1 : ℕ) : ℂ) * s)) =
        ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * s) := by
      push_cast; ring
    rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, hmul_arg]
    have hmu : ‖(ArithmeticFunction.moebius (p.1 + 1) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1 + 1)
    have hden1 : (1 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.1 + 1)
    have hden2 : (1 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.2 + 1)
    have hfac1 : ‖(ArithmeticFunction.moebius (p.1 + 1) : ℂ)‖ / ((p.1 + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by linarith)).mpr (hmu.trans hden1)
    have hk_pos : 1 ≤ (p.1 + 1) * (p.2 + 1) := by nlinarith
    have hpow_le : p.1 + p.2 ≤ (p.1 + 1) * (p.2 + 1) - 1 := by
      have : p.1 + p.2 + 1 ≤ (p.1 + 1) * (p.2 + 1) := by nlinarith
      omega
    have hr_pow : r ^ ((p.1 + 1) * (p.2 + 1) - 1) ≤ r ^ (p.1 + p.2) :=
      pow_le_pow_of_le_one hr_nn hr_lt1.le hpow_le
    have hfac2 : ‖PaperLib.Complex.primeZeta ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * s)‖ /
        ((p.2 + 1 : ℕ) : ℝ) ≤ PaperLib.Real.primeZeta s.re * (r ^ p.1 * r ^ p.2) := by
      calc ‖PaperLib.Complex.primeZeta ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * s)‖ /
            ((p.2 + 1 : ℕ) : ℝ)
          ≤ ‖PaperLib.Complex.primeZeta ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * s)‖ :=
            div_le_self (norm_nonneg _) hden2
        _ ≤ PaperLib.Real.primeZeta s.re * r ^ ((p.1 + 1) * (p.2 + 1) - 1) :=
            norm_primeZeta_nat_mul_le hs hk_pos
        _ ≤ PaperLib.Real.primeZeta s.re * r ^ (p.1 + p.2) := by
            gcongr
            exact PaperLib.Real.primeZeta_nonneg _
        _ = PaperLib.Real.primeZeta s.re * (r ^ p.1 * r ^ p.2) := by rw [pow_add]
    calc (‖(ArithmeticFunction.moebius (p.1 + 1) : ℂ)‖ / ((p.1 + 1 : ℕ) : ℝ)) *
          (‖PaperLib.Complex.primeZeta ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * s)‖ /
            ((p.2 + 1 : ℕ) : ℝ))
        ≤ 1 * (PaperLib.Real.primeZeta s.re * (r ^ p.1 * r ^ p.2)) :=
          mul_le_mul hfac1 hfac2 (by positivity) zero_le_one
      _ = PaperLib.Real.primeZeta s.re * (r ^ p.1 * r ^ p.2) := one_mul _
  have h_rhs : ∑' p : ℕ × ℕ, F p =
      ∑' n : ℕ, ((ArithmeticFunction.moebius (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        eulerProductLogZeta (((n + 1 : ℕ) : ℂ) * s) := by
    rw [hF_sum.tsum_prod' fun b ↦
      hF_sum.comp_injective fun x y h ↦ (Prod.mk.inj h).2]
    refine tsum_congr fun n ↦ ?_
    have hn_re : 1 < (((n + 1 : ℕ) : ℂ) * s).re := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hre : (((n + 1 : ℕ) : ℂ) * s).re = ((n + 1 : ℕ) : ℝ) * s.re := by simp
      rw [hre]
      nlinarith
    rw [eulerProductLogZeta_eq_tsum hn_re, ← tsum_mul_left]
  have h_lhs : ∑' p : ℕ × ℕ, F p = PaperLib.Complex.primeZeta s := by
    have hsum_sig : Summable (fun x : Σ k : ℕ, {d : ℕ // d ∈ (k + 1).divisors} ↦
        F (divisorSigmaEquiv x)) :=
      (divisorSigmaEquiv.summable_iff).mpr hF_sum
    rw [← divisorSigmaEquiv.tsum_eq F, hsum_sig.tsum_sigma' fun _ ↦ Summable.of_finite]
    have h_inner : ∀ k : ℕ,
        (∑' d : {d : ℕ // d ∈ (k + 1).divisors}, F (divisorSigmaEquiv ⟨k, d⟩)) =
          if k = 0 then PaperLib.Complex.primeZeta s else 0 := by
      intro k
      have h_term : ∀ d : {d : ℕ // d ∈ (k + 1).divisors},
          F (divisorSigmaEquiv ⟨k, d⟩) =
            (ArithmeticFunction.moebius (d : ℕ) : ℂ) *
              (PaperLib.Complex.primeZeta (((k + 1 : ℕ) : ℂ) * s) / ((k + 1 : ℕ) : ℂ)) := by
        rintro ⟨d, hd⟩
        obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hq_pos : 0 < (k + 1) / d :=
          Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hdvd) hd_pos
        dsimp only [divisorSigmaEquiv, Equiv.coe_fn_mk, F]
        have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
        have hq1 : (k + 1) / d - 1 + 1 = (k + 1) / d := Nat.sub_add_cancel hq_pos
        rw [hd1, hq1]
        have harg : (((((k + 1) / d : ℕ) : ℂ) * ((d : ℂ) * s))) =
            (((k + 1 : ℕ) : ℂ) * s) := by
          have hmul : d * ((k + 1) / d) = k + 1 := Nat.mul_div_cancel' hdvd
          calc ((((k + 1) / d : ℕ) : ℂ) * ((d : ℂ) * s))
              = ((d * ((k + 1) / d) : ℕ) : ℂ) * s := by push_cast; ring
            _ = (((k + 1 : ℕ) : ℂ) * s) := by rw [hmul]
        have hden : ((d : ℂ) * (((k + 1) / d : ℕ) : ℂ)) = ((k + 1 : ℕ) : ℂ) := by
          have hmul : d * ((k + 1) / d) = k + 1 := Nat.mul_div_cancel' hdvd
          calc (d : ℂ) * (((k + 1) / d : ℕ) : ℂ)
              = ((d * ((k + 1) / d) : ℕ) : ℂ) := by push_cast; ring
            _ = ((k + 1 : ℕ) : ℂ) := by rw [hmul]
        rw [harg]
        calc ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) *
              (PaperLib.Complex.primeZeta (((k + 1 : ℕ) : ℂ) * s) / (((k + 1) / d : ℕ) : ℂ))
            = (ArithmeticFunction.moebius d : ℂ) *
                (PaperLib.Complex.primeZeta (((k + 1 : ℕ) : ℂ) * s) /
                  ((d : ℂ) * (((k + 1) / d : ℕ) : ℂ))) := by ring
          _ = (ArithmeticFunction.moebius d : ℂ) *
                (PaperLib.Complex.primeZeta (((k + 1 : ℕ) : ℂ) * s) /
                  ((k + 1 : ℕ) : ℂ)) := by rw [hden]
      have h_eq :
          (∑' d : {d : ℕ // d ∈ (k + 1).divisors}, F (divisorSigmaEquiv ⟨k, d⟩)) =
            ∑ d ∈ (k + 1).divisors,
              (ArithmeticFunction.moebius d : ℂ) *
                (PaperLib.Complex.primeZeta (((k + 1 : ℕ) : ℂ) * s) / ((k + 1 : ℕ) : ℂ)) := by
        simp_rw [h_term]
        rw [tsum_fintype]
        exact Finset.sum_coe_sort (k + 1).divisors fun d ↦
          (ArithmeticFunction.moebius d : ℂ) *
            (PaperLib.Complex.primeZeta (((k + 1 : ℕ) : ℂ) * s) / ((k + 1 : ℕ) : ℂ))
      rw [h_eq, ← Finset.sum_mul, moebius_mul_coe_zeta_divisors_sum (k + 1) (Nat.succ_pos k)]
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · simp [hk0]
    simp_rw [h_inner]
    rw [tsum_ite_eq]
  exact h_lhs.symm.trans h_rhs

/-- **Eq (2) Möbius inversion with principal `Complex.log`** for all complex $s$ with
$2 \le \mathrm{Re}(s)$. -/
theorem primeZeta_eq_tsum_moebius_log_zeta_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    PaperLib.Complex.primeZeta s =
      ∑' n : ℕ, ((ArithmeticFunction.moebius (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        Complex.log (riemannZeta (((n + 1 : ℕ) : ℂ) * s)) := by
  rw [primeZeta_eq_tsum_moebius_eulerProductLogZeta (by linarith)]
  refine tsum_congr fun n ↦ ?_
  have hn2 : 2 ≤ (((n + 1 : ℕ) : ℂ) * s).re := by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    have hre : (((n + 1 : ℕ) : ℂ) * s).re = ((n + 1 : ℕ) : ℝ) * s.re := by simp
    rw [hre]
    nlinarith
  rw [eulerProductLogZeta_eq_log_of_two_le_re hn2]

/-- **Eq (2) Möbius inversion with principal `Complex.log`** for every real $s > 1$. -/
theorem primeZeta_ofReal_eq_tsum_moebius_log_zeta {s : ℝ} (hs : 1 < s) :
    PaperLib.Complex.primeZeta (s : ℂ) =
      ∑' n : ℕ, ((ArithmeticFunction.moebius (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        Complex.log (riemannZeta (((n + 1 : ℕ) : ℂ) * (s : ℂ))) := by
  rw [primeZeta_eq_tsum_moebius_eulerProductLogZeta (by simpa using hs)]
  refine tsum_congr fun n ↦ ?_
  have hns : 1 < ((n + 1 : ℕ) : ℝ) * s := by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    nlinarith
  have hcast : (((n + 1 : ℕ) : ℂ) * (s : ℂ)) = ((((n + 1 : ℕ) : ℝ) * s : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, eulerProductLogZeta_ofReal_eq_log hns]

end Papers.arxiv_2603_25076
