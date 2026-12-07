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

public import Papers.arxiv_2603_19212.Defs
public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.EulerProduct.PrimeSupport
import PaperLib.NumberTheory.SelbergDelange.ConvolutionTransfer
import PaperLib.NumberTheory.SelbergDelange.DivisorAsymptotics
import PaperLib.NumberTheory.SelbergDelange.PrimeFactorWeights
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.SumPrimePow

/-!
# Multiplicative Function Bounds and Smooth Squarefree Weighted Sums

Section 2 of Jeremy Schlitt (`arXiv:2603.19212v2`, lines 307–377 and 416–420): Hall–Tenenbaum
Theorem 14.2, eq. (2.6), repaired Lemma 2.2 ($\asymp_{c, k}$), Erratum #1 counterexample, and
Lemma 2.4 (`smoothSquarefreeFinset`).
-/

@[expose] public section

namespace Papers.arxiv_2603_19212

open Finset Filter
open ArithmeticFunction (divisorPow squarefreeOmegaPow selbergDelangeCofactor)
open Nat (primesLE)
open Real (exp log)
open scoped ArithmeticFunction ArithmeticFunction.Moebius Topology Nat.Prime

/-! ### Mertens Estimates, Prime-Power Bounds, and Finite Euler Products -/

private noncomputable def mertensErr : ℝ := |EulerProduct.meisselMertensConstant| + 15 / log 2
private noncomputable def zeta32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹

private lemma summable_zeta32 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
  Real.summable_nat_rpow_inv.mpr (by norm_num)

private lemma le_of_le_divisorPow_prime {k : ℕ} {f : ArithmeticFunction ℝ}
    (hle : ∀ n, f n ≤ divisorPow (k : ℝ) n) {p : ℕ} (hp : p.Prime) : f p ≤ k := by
  simpa [ArithmeticFunction.divisorPow_prime (k : ℝ) hp] using hle p

private lemma abs_sum_inv_prime_sub_log_log_le {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) - log (log x)| ≤ mertensErr := by
  have : 0 < log 2 := Real.log_pos one_lt_two
  have : log 2 ≤ log x := Real.log_le_log zero_lt_two hx
  have hM := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx
  rw [EulerProduct.mertensSecondSum_eq] at hM
  have htri := abs_add_le ((∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) - log (log x) -
    EulerProduct.meisselMertensConstant) EulerProduct.meisselMertensConstant
  have : 15 / log x ≤ 15 / log 2 := by gcongr
  rw [sub_add_cancel] at htri; unfold mertensErr; linarith

private lemma exp_sum_inv_prime_bounds {x : ℝ} (hx : 2 ≤ x) :
    exp (-mertensErr) * log x ≤ exp (∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) ∧
      exp (∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) ≤ exp mertensErr * log x := by
  have hlogx := Real.log_pos (one_lt_two.trans_le hx)
  obtain ⟨_, _⟩ := abs_le.mp (abs_sum_inv_prime_sub_log_log_le hx)
  constructor <;> (rw [← Real.exp_log hlogx, ← Real.exp_add]; gcongr; linarith)

private lemma sum_Ioc_one_divisorPow_log_div_pow_le {k : ℕ} :
    ∃ B : ℝ, 0 < B ∧ ∀ {p : ℕ}, p.Prime → ∀ M : ℕ,
      ∑ r ∈ Ioc 1 M, divisorPow (k : ℝ) (p ^ r) * log ((p ^ r : ℕ) : ℝ) / (p : ℝ) ^ r ≤
        B * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
  obtain ⟨C, hC, hCb⟩ :=
    ArithmeticFunction.exists_abs_divisorPow_le_mul_rpow (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)
  let q : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 4)
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine ⟨8 * C / (1 - q), div_pos (by positivity) (sub_pos.mpr hq1), fun {p} hp M ↦ ?_⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let u : ℝ := (p : ℝ) ^ (-(3 : ℝ) / 4)
  have huq : u ≤ q :=
    Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast hp.two_le) (by norm_num)
  calc _ ≤ 8 * C * ∑ r ∈ Ioc 1 M, u ^ r := by
        rw [mul_sum]; refine sum_le_sum fun r _ ↦ ?_
        have hpr0 : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos r)
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpr0 ((1 : ℝ) / 8))
        rw [Real.log_rpow hpr0] at h1
        have hpow : ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 8) * ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 8) /
            (p : ℝ) ^ r = u ^ r := by
          rw [← Real.rpow_add hpr0, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) r,
            ← Real.rpow_mul hp0.le, ← Real.rpow_sub hp0, ← Real.rpow_natCast u,
            ← Real.rpow_mul hp0.le]; congr 1; ring
        exact (div_le_div_of_nonneg_right (mul_le_mul ((le_abs_self _).trans (hCb (p ^ r)
          (pow_ne_zero r hp.ne_zero)))
          (by linarith : log ((p ^ r : ℕ) : ℝ) ≤ 8 * ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 8))
          (Real.log_natCast_nonneg _) (by positivity)) (by positivity)).trans_eq
            (by rw [← hpow]; ring)
    _ ≤ 8 * C * (u ^ 2 / (1 - q)) := by
        gcongr; rcases lt_or_ge M 2 with hM | hM
        · rw [Ioc_eq_empty (by omega), sum_empty]; exact div_nonneg (by positivity) (by linarith)
        · rw [show Ioc 1 M = Ico 2 (M + 1) by ext; simp only [mem_Ioc, mem_Ico]; omega,
            geom_sum_Ico (huq.trans_lt hq1).ne (by omega : 2 ≤ M + 1),
            show (u ^ (M + 1) - u ^ 2) / (u - 1) = (u ^ 2 - u ^ (M + 1)) / (1 - u) by
              rw [← neg_div_neg_eq]; congr 1 <;> ring]
          have : 0 ≤ u ^ (M + 1) := by positivity
          exact div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hq1) (by linarith)
    _ = 8 * C / (1 - q) * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [show u ^ 2 = ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg hp0.le]
          congr 1; norm_num]; ring

private lemma sum_Icc_le_exp_of_primes {h : ℕ → ℝ} (h1 : h 1 = 1)
    (hmul : ∀ a b, Nat.Coprime a b → h (a * b) = h a * h b) (hnn : ∀ n, 0 ≤ h n)
    {u : ℕ → ℝ} {N : ℕ} (hu : ∀ p ∈ primesLE N, ∑ e ∈ Icc 1 (p.log N), h (p ^ e) ≤ u p) :
    ∑ n ∈ Icc 1 N, h n ≤ exp (∑ p ∈ primesLE N, u p) := by
  let P := primesLE N; let B : ℕ → ℕ := fun p ↦ p.log N; let M := ∏ p ∈ P, p ^ B p
  calc _ ≤ ∑ n ∈ M.divisors, h n := sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
        obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
        refine Nat.mem_divisors.mpr ⟨?_, prod_ne_zero_iff.mpr fun p hp ↦
          pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero⟩
        rw [← Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)]
        exact (prod_dvd_prod_of_dvd _ _ fun p hp ↦ Nat.pow_dvd_pow p <| Nat.le_log_of_pow_le
          (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)).one_lt
          ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)).trans hn2)).trans
          (prod_dvd_prod_of_subset _ _ _ fun p hp ↦ by
            rw [Nat.support_factorization] at hp; exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd
              (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hn2,
              Nat.prime_of_mem_primeFactors hp⟩)) fun _ _ _ ↦ hnn _
    _ = ∏ p ∈ P, ∑ e ∈ Iic (B p), h (p ^ e) := EulerProduct.sum_divisors_prod_pow_eq_prod_Iic
        h1 (fun hab ↦ hmul _ _ hab) (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) B
    _ ≤ ∏ p ∈ P, exp (u p) := Finset.prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ hnn _)
        fun p hp ↦ by
          rw [show Iic (B p) = insert 0 (Icc 1 (B p)) by
            ext; simp only [mem_Iic, mem_insert, mem_Icc]; omega, sum_insert (by simp),
            pow_zero, h1]; linarith [hu p hp, Real.add_one_le_exp (u p)]
    _ = exp (∑ p ∈ P, u p) := (Real.exp_sum _ _).symm

private lemma sum_div_multiplicative_le_exp {k : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℝ}, f.IsMultiplicative → (∀ n, 0 ≤ f n) →
      (∀ n, f n ≤ divisorPow (k : ℝ) n) → ∀ {x : ℝ}, 1 ≤ x →
        ∑ n ∈ Icc 1 ⌊x⌋₊, f n / n ≤ C * exp (∑ p ∈ primesLE ⌊x⌋₊, f p / p) := by
  obtain ⟨B, hB, hBb⟩ := sum_Ioc_one_divisorPow_log_div_pow_le (k := k)
  refine ⟨exp (B * zeta32), Real.exp_pos _, fun {f} hmult hnn hle {x} _ ↦ ?_⟩
  have hbound := sum_Icc_le_exp_of_primes (h := fun n ↦ f n / n) (by simp [hmult.1])
    (fun a b hab ↦ by rw [hmult.2 hab, Nat.cast_mul]; ring)
    (fun n ↦ div_nonneg (hnn n) n.cast_nonneg)
    (u := fun p ↦ f p / p + B * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) (N := ⌊x⌋₊) fun p hp ↦ by
      have hp' := Nat.prime_of_mem_primesLE hp
      rw [← add_sum_Ioc_eq_sum_Icc (Nat.log_pos hp'.one_lt (Nat.le_of_mem_primesLE hp)), pow_one]
      refine add_le_add_right ((sum_le_sum fun r hr ↦ ?_).trans (hBb hp' _)) _
      have h4 : (4 : ℝ) ≤ ((p ^ r : ℕ) : ℝ) := by exact_mod_cast (le_trans
        (Nat.pow_le_pow_left hp'.two_le 2) (Nat.pow_le_pow_right hp'.pos (mem_Ioc.mp hr).1))
      have hlog1 : 1 ≤ log ((p ^ r : ℕ) : ℝ) :=
        Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      conv_lhs => rw [Nat.cast_pow]
      exact div_le_div_of_nonneg_right ((hle _).trans (le_mul_of_one_le_right
        (ArithmeticFunction.divisorPow_nonneg k.cast_nonneg _) hlog1)) (by positivity)
  calc _ ≤ exp (B * ∑ p ∈ primesLE ⌊x⌋₊, ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) *
          exp (∑ p ∈ primesLE ⌊x⌋₊, f p / p) :=
        hbound.trans_eq (by rw [sum_add_distrib, Real.exp_add, mul_comm, mul_sum])
    _ ≤ exp (B * zeta32) * exp (∑ p ∈ primesLE ⌊x⌋₊, f p / p) := by
        gcongr; exact summable_zeta32.sum_le_tsum _ fun _ _ ↦ by positivity

/-! ### Hall–Tenenbaum Upper Bound (Theorem 14.2) -/

private lemma sum_primePow_mul_log_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℝ}, (∀ n, 0 ≤ f n) →
      (∀ n, f n ≤ divisorPow (k : ℝ) n) → ∀ {y : ℝ}, 1 ≤ y →
        ∑ q ∈ (Icc 1 ⌊y⌋₊).filter IsPrimePow, f q * log q ≤ C * y := by
  obtain ⟨B, hB, hBb⟩ := sum_Ioc_one_divisorPow_log_div_pow_le (k := k)
  have : 0 ≤ zeta32 := tsum_nonneg fun _ ↦ by positivity
  have : 0 < log 4 := Real.log_pos (by norm_num); have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine ⟨k * log 4 + B * zeta32, by positivity, fun {f} hnn hle {y} hy ↦ ?_⟩
  let Py := primesLE ⌊y⌋₊
  have hrew : ∑ q ∈ (Icc 1 ⌊y⌋₊).filter IsPrimePow, f q * log q = (∑ p ∈ Py, f p * log p) +
      ∑ p ∈ Py, ∑ r ∈ Ioc 1 (p.log ⌊y⌋₊), f (p ^ r) * log ((p ^ r : ℕ) : ℝ) := by
    rw [sum_filter, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log
      (f := fun q ↦ if IsPrimePow q then f q * log q else 0) (fun q hq ↦ by simp [hq]) ⌊y⌋₊,
      ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_; have hp' := Nat.prime_of_mem_primesLE hp
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.log_pos hp'.one_lt (Nat.le_of_mem_primesLE hp)),
      pow_one, ite_eq_left hp'.isPrimePow]
    congr 1; exact sum_congr rfl fun r hr ↦
      ite_eq_left (hp'.isPrimePow.pow (by have := (mem_Ioc.mp hr).1; omega))
  have h1 : ∑ p ∈ Py, f p * log p ≤ k * log 4 * y := by
    calc _ ≤ k * Chebyshev.theta y := by
          rw [Chebyshev.theta_eq_sum_primesLE, mul_sum]; exact sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_right (le_of_le_divisorPow_prime hle
              (Nat.prime_of_mem_primesLE hp)) (Real.log_natCast_nonneg p)
      _ ≤ k * (log 4 * y) := by gcongr; exact Chebyshev.theta_le_log4_mul_x (by linarith)
      _ = k * log 4 * y := by ring
  have h2 : ∑ p ∈ Py, ∑ r ∈ Ioc 1 (p.log ⌊y⌋₊), f (p ^ r) * log ((p ^ r : ℕ) : ℝ) ≤
      B * zeta32 * y := by
    calc _ ≤ ∑ p ∈ Py, y * (B * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := sum_le_sum fun p hp ↦ by
          have hp' := Nat.prime_of_mem_primesLE hp
          refine (sum_le_sum fun r hr ↦ ?_).trans
            (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hBb hp' _) (by linarith))
          have hpr_le : (p : ℝ) ^ r ≤ y := (by exact_mod_cast (Nat.pow_le_of_le_log
            (Nat.floor_pos.mpr hy).ne' (mem_Ioc.mp hr).2) : (p : ℝ) ^ r ≤ (⌊y⌋₊ : ℝ)).trans
            (Nat.floor_le (by linarith))
          rw [mul_div_assoc', le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hp'.pos) r)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right (hle _) (Real.log_natCast_nonneg _)) hpr_le
            (by positivity) (mul_nonneg (ArithmeticFunction.divisorPow_nonneg k.cast_nonneg _)
              (Real.log_natCast_nonneg _))).trans_eq (by ring)
      _ = y * B * ∑ p ∈ Py, ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ y * B * zeta32 := by
          gcongr; exact summable_zeta32.sum_le_tsum _ fun _ _ ↦ by positivity
      _ = B * zeta32 * y := by ring
  rw [hrew]; linarith

/-- **Hall–Tenenbaum / Koukoulopoulos Theorem 14.2**: for every integer `k ≥ 1`, there exists
`C > 0` such that every nonnegative multiplicative function `f ≤ τ_k` satisfies
`∑_{n ≤ x} f(n) ≤ C x exp(∑_{p ≤ x} (f(p) - 1) / p)` for all `x ≥ 2`. -/
theorem sum_multiplicative_le_of_le_divisorPow {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℝ}, f.IsMultiplicative → (∀ n, 0 ≤ f n) →
      (∀ n, f n ≤ divisorPow (k : ℝ) n) → ∀ {x : ℝ}, 2 ≤ x →
        ∑ n ∈ Icc 1 ⌊x⌋₊, f n ≤
          C * x * exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (f p - 1) / p) := by
  obtain ⟨C₁, hC₁, hpp⟩ := sum_primePow_mul_log_le hk
  obtain ⟨C₂, hC₂, hep⟩ := sum_div_multiplicative_le_exp (k := k)
  refine ⟨(C₁ + 1) * C₂ * exp mertensErr, by positivity, fun {f} hmult hnn hle {x} hx ↦ ?_⟩
  let Ix := Icc 1 ⌊x⌋₊; let Px := primesLE ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < log x := Real.log_pos (one_lt_two.trans_le hx)
  let h : ArithmeticFunction ℝ := ⟨fun q ↦ if IsPrimePow q then f q * log q else 0, by simp⟩
  have hsplit : log x * ∑ n ∈ Ix, f n ≤ (∑ n ∈ Ix, f n * log n) + x * ∑ n ∈ Ix, f n / n := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_le_sum fun n hn ↦ ?_
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hn0)
    rw [Real.log_div hx0.ne' hn0.ne'] at h1
    nlinarith [hnn n, show x / n * f n = x * (f n / n) by ring]
  have hpart1 : ∑ n ∈ Ix, f n * log n ≤ C₁ * x * ∑ m ∈ Ix, f m / m := by
    have hpt (n : ℕ) (hn : n ∈ Ix) : f n * log n ≤ (f * h) n := by
      have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
      rw [show log n = ∑ p ∈ n.primeFactors, log ((ordProj[p] n : ℕ) : ℝ) by
            conv_rhs => rw [← Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr
              (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
              ← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hn0],
          mul_sum, ArithmeticFunction.mul_apply,
          show ∑ p ∈ n.primeFactors, f n * log ((ordProj[p] n : ℕ) : ℝ) =
              ∑ dm ∈ n.primeFactors.image (fun p ↦ (ordCompl[p] n, ordProj[p] n)), f dm.1 * h dm.2
            by
            rw [sum_image (f := fun dm : ℕ × ℕ ↦ f dm.1 * h dm.2) fun p₁ hp1 p₂ hp2 hEq ↦
              ((Nat.prime_of_mem_primeFactors hp1).pow_inj' (Nat.prime_of_mem_primeFactors hp2)
                (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp1))
                (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp2))
                (Prod.mk.inj hEq).2).1]
            refine sum_congr rfl fun p hp ↦ ?_; have hp' := Nat.prime_of_mem_primeFactors hp
            rw [show h (ordProj[p] n) = f (ordProj[p] n) * log ((ordProj[p] n : ℕ) : ℝ) from
                ite_eq_left (hp'.isPrimePow.pow (Finsupp.mem_support_iff.mp
                  (Nat.support_factorization n ▸ hp))),
              ← mul_assoc, ← hmult.2 ((Nat.coprime_ordCompl hp' hn0).pow_left _).symm,
              mul_comm (ordCompl[p] n), Nat.ordProj_mul_ordCompl_eq_self]]
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun p _ ↦
        Nat.mem_divisorsAntidiagonal.mpr ⟨(mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self
          n p), hn0⟩) fun dm _ _ ↦ mul_nonneg (hnn _) ?_
      dsimp [h]; split_ifs
      · exact mul_nonneg (hnn _) (Real.log_natCast_nonneg _)
      · exact le_rfl
    calc _ ≤ ∑ m ∈ Ix, f m * ∑ q ∈ Icc 1 ⌊x / m⌋₊, h q :=
          (sum_le_sum hpt).trans_eq (ArithmeticFunction.sum_Icc_mul_eq_sum_sum f h x)
      _ ≤ ∑ m ∈ Ix, f m * (C₁ * (x / m)) := sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (by
          rw [show ∑ q ∈ Icc 1 ⌊x / m⌋₊, h q =
            ∑ q ∈ (Icc 1 ⌊x / m⌋₊).filter IsPrimePow, f q * log q by rw [sum_filter]; rfl]
          exact hpp hnn hle <| (one_le_div (Nat.cast_pos.mpr (mem_Icc.mp hm).1)).mpr
            ((Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le hx0.le))) (hnn m)
      _ = C₁ * x * ∑ m ∈ Ix, f m / m := by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [← Nat.primesLE_eq_filter_Icc_one]; refine le_of_mul_le_mul_left ?_ hlogx
  have hexp : exp (∑ p ∈ Px, f p / p) =
      exp (∑ p ∈ Px, (1 : ℝ) / p) * exp (∑ p ∈ Px, (f p - 1) / p) := by
    rw [← Real.exp_add, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring
  calc log x * ∑ n ∈ Ix, f n ≤ (C₁ + 1) * x * ∑ m ∈ Ix, f m / m := by linarith
    _ ≤ (C₁ + 1) * x * (C₂ * exp (∑ p ∈ Px, f p / p)) :=
        mul_le_mul_of_nonneg_left (hep hmult hnn hle (by linarith)) (by positivity)
    _ = (C₁ + 1) * C₂ * x * exp (∑ p ∈ Px, (f p - 1) / p) * exp (∑ p ∈ Px, (1 : ℝ) / p) := by
        rw [hexp]; ring
    _ ≤ (C₁ + 1) * C₂ * x * exp (∑ p ∈ Px, (f p - 1) / p) * (exp mertensErr * log x) := by
        gcongr; exact (exp_sum_inv_prime_bounds hx).2
    _ = log x * ((C₁ + 1) * C₂ * exp mertensErr * x * exp (∑ p ∈ Px, (f p - 1) / p)) := by ring

/-! ### Reciprocal Sum Equivalence (Eq. (2.6)) -/

private lemma sum_squarefree_div_ge {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x →
      C * exp (∑ p ∈ primesLE ⌊x⌋₊, (k : ℝ) / p) ≤
        ∑ a ∈ (Icc 1 ⌊x⌋₊).filter Squarefree, (k : ℝ) ^ a.primeFactors.card / a := by
  classical
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, _, ha⟩ := ArithmeticFunction.exists_norm_sum_Icc_divisorPow_ofReal_div_sub_le hk0
  obtain ⟨C, hC, htr⟩ := ArithmeticFunction.exists_norm_sum_Icc_mul_div_sub_le
    (a := divisorPow ((k : ℝ) : ℂ)) (z := ((k : ℝ) : ℂ)) (c := ((Real.Gamma ((k : ℝ) + 1) : ℂ)⁻¹))
    (by norm_num : (3 / 4 : ℝ) < 1)
    (ArithmeticFunction.LSeriesSummable_selbergDelangeCofactor_squarefreeOmegaPow ((k : ℝ) : ℂ)
      (s := ((3 / 4 : ℝ) : ℂ)) (by norm_num))
    fun y hy ↦ by simpa only [Complex.ofReal_re] using ha y hy
  let A : ℝ := (LSeries (selbergDelangeCofactor ((k : ℝ) : ℂ)
      (squarefreeOmegaPow ((k : ℝ) : ℂ)) ·) 1).re * (Real.Gamma ((k : ℝ) + 1))⁻¹
  have hA : 0 < A := mul_pos
    (ArithmeticFunction.re_LSeries_selbergDelangeCofactor_squarefreeOmegaPow_ofReal_one_pos hk0)
    (inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
  let X₀ : ℝ := max 2 (exp (2 * C / A)); let c₀ : ℝ := min (A / 2) (1 / (log X₀) ^ k)
  have hlogX₀ : 0 < log X₀ := Real.log_pos (one_lt_two.trans_le (le_max_left _ _))
  have hc₀ : 0 < c₀ := lt_min (half_pos hA) (by positivity)
  refine ⟨c₀ * exp (-(k : ℝ) * mertensErr), by positivity, fun {x} hx ↦ ?_⟩
  let S : ℝ := ∑ a ∈ (Icc 1 ⌊x⌋₊).filter Squarefree, (k : ℝ) ^ a.primeFactors.card / a
  have hlogx : 0 < log x := Real.log_pos (one_lt_two.trans_le hx)
  have hsf_lo : c₀ * (log x) ^ k ≤ S := by
    rcases le_or_gt X₀ x with hX | hX
    · have hsf_eq : S = (∑ a ∈ Icc 1 ⌊x⌋₊, squarefreeOmegaPow ((k : ℝ) : ℂ) a / (a : ℂ)).re := by
        dsimp only [S]; rw [sum_filter, Complex.re_sum]; refine sum_congr rfl fun a ha ↦ ?_
        rw [← ArithmeticFunction.ofReal_squarefreeOmegaPow, ← Complex.ofReal_natCast,
          ← Complex.ofReal_div, Complex.ofReal_re,
          ArithmeticFunction.squarefreeOmegaPow_apply_of_ne_zero (k : ℝ)
            (Nat.ne_of_gt (mem_Icc.mp ha).1),
          ← Int.cast_pow, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
        split_ifs with hsf
        · rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
      have habs := (Complex.abs_re_le_norm _).trans (by
        simpa only [ArithmeticFunction.selbergDelangeCofactor_mul_divisorPow, Complex.ofReal_re]
          using htr x hx)
      have hL :=
        ArithmeticFunction.LSeries_selbergDelangeCofactor_squarefreeOmegaPow_ofReal_one_eq_ofReal
          hk0
      rw [Complex.sub_re, ← hsf_eq, show (LSeries _ 1 * ((Real.Gamma ((k : ℝ) + 1) : ℂ)⁻¹) *
          (log x : ℂ) ^ ((k : ℝ) : ℂ)).re = A * log x ^ k by
            rw [hL, ← Complex.ofReal_inv, ← Complex.ofReal_cpow hlogx.le, ← Complex.ofReal_mul,
              ← Complex.ofReal_mul, Complex.ofReal_re, Real.rpow_natCast]] at habs
      have hClog : C / log x ≤ A / 2 := (div_le_iff₀ hlogx).mpr <| by
        have hle := Real.log_le_log (Real.exp_pos _) ((le_max_right 2 _).trans hX)
        rw [Real.log_exp] at hle; linarith [(div_le_iff₀ hA).mp hle]
      have herr : C * log x ^ ((k : ℝ) - 1) ≤ (A / 2) * log x ^ k := by
        rw [Real.rpow_sub hlogx, Real.rpow_natCast, Real.rpow_one,
          show C * (log x ^ k / log x) = (C / log x) * log x ^ k by ring]; gcongr
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hlogx.le k)).trans
        (by linarith [(abs_le.mp habs).1])
    · have h1le : 1 ≤ S := by
        simpa [S] using single_le_sum (f := fun a : ℕ ↦ (k : ℝ) ^ a.primeFactors.card / a)
          (fun _ _ ↦ by positivity) (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,
            Nat.le_floor (by norm_num; linarith)⟩, squarefree_one⟩)
      exact ((mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hlogx.le
        (Real.log_le_log (by linarith) hX.le) k) (pow_nonneg hlogx.le k) (by positivity)).trans_eq
        (one_div_mul_cancel (pow_ne_zero k hlogX₀.ne'))).trans h1le
  have hmert :
      exp (-(k : ℝ) * mertensErr) * exp (∑ p ∈ primesLE ⌊x⌋₊, (k : ℝ) / p) ≤ (log x) ^ k := by
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) (exp_sum_inv_prime_bounds hx).2 k
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_sum,
      sum_congr rfl fun _ _ ↦ mul_one_div (k : ℝ) _] at hpow
    exact (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)).trans_eq
      (by rw [← mul_assoc, ← Real.exp_add]; simp)
  exact (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left hmert hc₀.le).trans hsf_lo)

/-- **Reciprocal sum equivalence (eq. (2.6) / `\label{ex 14.5 eq 7}`)**: for every `k ≥ 1`,
nonnegative multiplicative functions `f ≤ τ_k` satisfy
`∑_{n ≤ x} f(n) / n ≍_k exp(∑_{p ≤ x} f(p) / p)` uniformly for `x ≥ 2`. -/
theorem sum_div_multiplicative_asymp {k : ℕ} (hk : 1 ≤ k) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {f : ArithmeticFunction ℝ}, f.IsMultiplicative →
      (∀ n, 0 ≤ f n) → (∀ n, f n ≤ divisorPow (k : ℝ) n) → ∀ {x : ℝ}, 2 ≤ x →
        C₁ * exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p / p) ≤ (∑ n ∈ Icc 1 ⌊x⌋₊, f n / n) ∧
          (∑ n ∈ Icc 1 ⌊x⌋₊, f n / n) ≤
            C₂ * exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p / p) := by
  classical
  obtain ⟨C₁, hC₁, hsf_lo⟩ := sum_squarefree_div_ge hk
  obtain ⟨C₂, hC₂, hep_hi⟩ := sum_div_multiplicative_le_exp (k := k)
  refine ⟨C₁, C₂, hC₁, hC₂, fun {f} hmult hnn hle {x} hx ↦ ?_⟩
  let Ix := Icc 1 ⌊x⌋₊; let Px := primesLE ⌊x⌋₊
  rw [← Nat.primesLE_eq_filter_Icc_one]; refine ⟨?_, hep_hi hmult hnn hle (by linarith)⟩
  let g : ArithmeticFunction ℝ :=
    ⟨fun m ↦ if m = 0 then 0 else if Squarefree m then ∏ p ∈ m.primeFactors, ((k : ℝ) - f p) else 0,
      rfl⟩
  have hg_nn (m : ℕ) : 0 ≤ g m := by
    dsimp [g]; split_ifs
    · exact le_rfl
    · exact prod_nonneg fun p hp ↦
        sub_nonneg.mpr (le_of_le_divisorPow_prime hle (Nat.prime_of_mem_primeFactors hp))
    · exact le_rfl
  have hg_mult : g.IsMultiplicative :=
    ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [g], fun {a b} ha0 hb0 hab ↦ by
      dsimp [g]; simp only [mul_ne_zero ha0 hb0, ha0, hb0, ↓reduceIte, Nat.squarefree_mul hab]
      by_cases ha : Squarefree a <;> by_cases hb : Squarefree b <;>
        simp only [ha, hb, ↓reduceIte, mul_zero, zero_mul, and_self, and_false, false_and]
      rw [Nat.primeFactors_mul ha0 hb0, prod_union hab.disjoint_primeFactors]⟩
  have hg_sum_le : ∑ m ∈ Ix, g m / m ≤ exp (∑ p ∈ Px, ((k : ℝ) - f p) / p) :=
    sum_Icc_le_exp_of_primes (h := fun m ↦ g m / m) (by simp [g])
      (fun a b hab ↦ by rw [hg_mult.2 hab, Nat.cast_mul]; ring)
      (fun m ↦ div_nonneg (hg_nn m) m.cast_nonneg) fun p hp ↦ by
        have hp' := Nat.prime_of_mem_primesLE hp
        rw [← add_sum_Ioc_eq_sum_Icc (Nat.log_pos hp'.one_lt (Nat.le_of_mem_primesLE hp)),
          pow_one, sum_eq_zero fun e he ↦ by
            have hnsf : ¬ Squarefree (p ^ e) := fun hsf ↦ hp'.not_isUnit (hsf p (by
              rw [← pow_two]; exact pow_dvd_pow p (mem_Ioc.mp he).1))
            simp [g, hnsf], add_zero]
        simp [g, hp'.ne_zero, hp'.squarefree, hp'.primeFactors]
  have hconv : ∑ a ∈ Ix.filter Squarefree, (k : ℝ) ^ a.primeFactors.card / a ≤
      (∑ n ∈ Ix, f n / n) * (∑ m ∈ Ix, g m / m) := by
    calc _ = ∑ a ∈ Ix.filter Squarefree, (f * g) a / a := sum_congr rfl fun a ha ↦ by
            have hsf := (mem_filter.mp ha).2; congr 1
            rw [← hmult.prodPrimeFactors_add_of_squarefree hg_mult hsf,
              ArithmeticFunction.prodPrimeFactors_apply hsf.ne_zero, ← prod_const]
            refine prod_congr rfl fun p hp ↦ ?_; have hp' := Nat.prime_of_mem_primeFactors hp
            rw [add_apply]; simp [g, hp'.ne_zero, hp'.squarefree, hp'.primeFactors]
      _ ≤ ∑ a ∈ Ix, (f * g) a / a := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun a _ _ ↦ div_nonneg (by
            rw [ArithmeticFunction.mul_apply]; exact sum_nonneg fun _ _ ↦
              mul_nonneg (hnn _) (hg_nn _)) a.cast_nonneg
      _ = ∑ d ∈ Ix, (f d / d) * ∑ m ∈ Icc 1 ⌊x / d⌋₊, g m / m :=
          ArithmeticFunction.sum_Icc_mul_div_eq_sum_sum f g x
      _ ≤ ∑ d ∈ Ix, (f d / d) * ∑ m ∈ Ix, g m / m := sum_le_sum fun d hd ↦
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right
            (Nat.floor_mono (div_le_self (by linarith) (by exact_mod_cast (mem_Icc.mp hd).1))))
            fun m _ _ ↦ div_nonneg (hg_nn m) m.cast_nonneg) (div_nonneg (hnn d) d.cast_nonneg)
      _ = _ := (sum_mul _ _ _).symm
  have hprod_le := (hsf_lo hx).trans (hconv.trans (mul_le_mul_of_nonneg_left hg_sum_le
    (sum_nonneg fun n _ ↦ div_nonneg (hnn n) n.cast_nonneg)))
  rw [show exp (∑ p ∈ Px, (k : ℝ) / p) =
      exp (∑ p ∈ Px, f p / p) * exp (∑ p ∈ Px, ((k : ℝ) - f p) / p) by
    rw [← Real.exp_add, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring,
    ← mul_assoc] at hprod_le
  exact le_of_mul_le_mul_right hprod_le (Real.exp_pos _)

/-! ### Lemma 2.2 (Repaired) and Counterexample to Uniformity in `k` -/

/-- **Lemma 2.2 (repaired from `\asymp_c` to `\asymp_{c, k}`)**:
for `k ≥ 1` and `c > 0`, there exist `x₀ ≥ 2` and `C₁, C₂ > 0` such that every nonnegative
multiplicative function `f ≤ τ_k` satisfying `∑_{p ≤ y} f(p) ≥ c y / log y` on `[√x, x]`
satisfies `∑_{n ≤ x} f(n) ≍_{c, k} x exp(∑_{p ≤ x} (f(p) - 1) / p)` for all `x ≥ x₀`. -/
theorem sum_multiplicative_asymp_of_le_divisorPow {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∃ x₀ C₁ C₂ : ℝ, 2 ≤ x₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ {x : ℝ}, x₀ ≤ x →
      ∀ {f : ArithmeticFunction ℝ}, f.IsMultiplicative → (∀ n, 0 ≤ f n) →
        (∀ n, f n ≤ divisorPow (k : ℝ) n) →
        (∀ y : ℝ, Real.sqrt x ≤ y → y ≤ x →
          c * y / log y ≤ ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, f p) →
        C₁ * x * exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (f p - 1) / p) ≤
            (∑ n ∈ Icc 1 ⌊x⌋₊, f n) ∧
          (∑ n ∈ Icc 1 ⌊x⌋₊, f n) ≤
            C₂ * x * exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (f p - 1) / p) := by
  obtain ⟨C₂, hC₂, hupper⟩ := sum_multiplicative_le_of_le_divisorPow hk
  obtain ⟨D₁, _, hD₁, _, hdiv⟩ := sum_div_multiplicative_asymp hk
  let x₀ : ℝ := max 8 ((12 * (k : ℝ) / c) ^ 6)
  let Kext : ℝ := k * (log 3 + 2 * mertensErr) + mertensErr
  refine ⟨x₀, (c / 2) * D₁ * exp (-Kext), C₂, le_trans (by norm_num) (le_max_left _ _),
    by positivity, hC₂, fun {x} hx {f} hmult hnn hle hprime ↦ ?_⟩
  have hx8 : 8 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  refine ⟨?_, hupper hmult hnn hle (by linarith)⟩
  let z : ℝ := x ^ ((1 : ℝ) / 3); let Px := primesLE ⌊x⌋₊; let Pz := primesLE ⌊z⌋₊
  have hz3 : z ^ 3 = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hz2 : 2 ≤ z := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h (Real.rpow_nonneg hx0.le _) (by norm_num : 3 ≠ 0); linarith
  have hzx : z ≤ x := by nlinarith [show z ^ 3 = z * z ^ 2 by ring]
  have hk_err : k * z ≤ (c / 2) * z ^ 2 / log x := by
    have hrz : 12 * (k : ℝ) / c ≤ Real.sqrt z := by
      rw [Real.le_sqrt (by positivity) (by linarith)]; by_contra h; push Not at h
      have hlt := pow_lt_pow_left₀ h (by linarith) (by norm_num : 3 ≠ 0)
      rw [hz3, ← pow_mul] at hlt; linarith [(le_max_right 8 _).trans hx]
    have hlogz : log x ≤ 6 * Real.sqrt z := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < z))
      rw [Real.log_sqrt (by linarith)] at h1; rw [← hz3, Real.log_pow]; norm_num; linarith
    have : 12 * (k : ℝ) ≤ Real.sqrt z * c := (div_le_iff₀ hc).mp hrz
    rw [le_div_iff₀ hlogx]
    calc k * z * log x ≤ k * z * (6 * Real.sqrt z) := by gcongr
      _ = (12 * (k : ℝ)) * (z * Real.sqrt z / 2) := by ring
      _ ≤ (Real.sqrt z * c) * (z * Real.sqrt z / 2) := by gcongr
      _ = (c / 2) * (z * (Real.sqrt z * Real.sqrt z)) := by ring
      _ = (c / 2) * z ^ 2 := by rw [Real.mul_self_sqrt (by linarith)]; ring
  let A := Icc 1 ⌊z⌋₊; let B : ℕ → Finset ℕ := fun m ↦ primesLE ⌊x / m⌋₊ \ Pz
  have hp_gt {m p : ℕ} (hp : p ∈ B m) : ⌊z⌋₊ < p := by
    by_contra h; exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr
      ⟨by omega, Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1⟩)
  have hlow_mp : ∑ m ∈ A, f m * ∑ p ∈ B m, f p ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, f n := by
    let U := A.sigma B
    rw [show ∑ m ∈ A, f m * ∑ p ∈ B m, f p = ∑ n ∈ U.image (fun mp ↦ mp.1 * mp.2), f n by
      rw [sum_image (f := f) fun ⟨m₁, p₁⟩ h₁ ⟨m₂, p₂⟩ h₂ hEq ↦ by
        have hp1 := (mem_sigma.mp h₁).2; have hm2 := mem_Icc.mp (mem_sigma.mp h₂).1
        have hp1' := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp1).1
        have hp2' := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (mem_sigma.mp h₂).2).1
        rcases hp1'.dvd_mul.mp (⟨m₁, by dsimp at hEq; linarith⟩ : p₁ ∣ m₂ * p₂) with hdm2 | hdp2
        · have := Nat.le_of_dvd hm2.1 hdm2; have := hp_gt hp1; omega
        · have hpEq := (Nat.prime_dvd_prime_iff_eq hp1' hp2').mp hdp2
          subst hpEq; have hmEq := Nat.eq_of_mul_eq_mul_right hp1'.pos hEq; subst hmEq; rfl,
        sum_sigma]
      refine sum_congr rfl fun m hm ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun p hp ↦ ?_
      have hp' := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
      exact (hmult.2 (hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans_lt (hp_gt hp)))).symm).symm]
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun ⟨m, p⟩ hmp ↦ ?_)
      fun _ _ _ ↦ hnn _
    obtain ⟨hm, hp⟩ := mem_sigma.mp hmp
    have hpLE := (Finset.mem_sdiff.mp hp).1; have hm1 := (mem_Icc.mp hm).1
    exact mem_Icc.mpr ⟨Nat.mul_pos hm1 (Nat.prime_of_mem_primesLE hpLE).one_le, Nat.le_floor <| by
      rw [Nat.cast_mul, mul_comm]; exact (le_div_iff₀ (Nat.cast_pos.mpr hm1)).mp
        ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hpLE)).trans (Nat.floor_le (by positivity)))⟩
  have hinner (m : ℕ) (hm : m ∈ A) : (c / 2) * (x / m) / log x ≤ ∑ p ∈ B m, f p := by
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
    have hxm_ge : z ^ 2 ≤ x / m := (le_div_iff₀ (Nat.cast_pos.mpr hm1)).mpr <| by
      have : (m : ℝ) ≤ z := (Nat.cast_le.mpr hm2).trans (Nat.floor_le (by linarith)); nlinarith
    have hsqrt_le : Real.sqrt x ≤ x / m :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans hxm_ge
    have hxm_le : x / m ≤ x := div_le_self hx0.le (by exact_mod_cast hm1)
    rw [sum_sdiff_eq_sub <| Nat.primesLE_mono <| Nat.floor_mono (by nlinarith)]
    have hP1 : c * (x / m) / log x ≤ ∑ p ∈ primesLE ⌊x / m⌋₊, f p := by
      have hpr := hprime (x / m) hsqrt_le hxm_le; rw [← Nat.primesLE_eq_filter_Icc_one] at hpr
      exact (div_le_div_of_nonneg_left (by positivity)
        (Real.log_pos (by nlinarith)) (Real.log_le_log (by positivity) hxm_le)).trans hpr
    have hP2 : ∑ p ∈ Pz, f p ≤ k * z := by
      have hcard : (Pz.card : ℝ) ≤ z := (Nat.cast_le.mpr <|
        (card_le_card (show primesLE ⌊z⌋₊ ⊆ Icc 1 ⌊z⌋₊ by
          rw [Nat.primesLE_eq_filter_Icc_one]; exact filter_subset _ _)).trans (by simp)).trans
        (Nat.floor_le (by linarith))
      exact ((sum_le_sum fun p hp ↦ le_of_le_divisorPow_prime hle
        (Nat.prime_of_mem_primesLE hp)).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hcard k.cast_nonneg).trans_eq (mul_comm _ _))
    have : (c / 2) * z ^ 2 / log x ≤ (c / 2) * (x / m) / log x := by gcongr
    linarith [show c * (x / m) / log x = 2 * ((c / 2) * (x / m) / log x) by ring]
  have hsum_low : (c / 2) * (x / log x) * ∑ m ∈ A, f m / m ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, f n :=
    (by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring :
      _ = ∑ m ∈ A, f m * ((c / 2) * (x / m) / log x)).trans_le
      ((sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hinner m hm) (hnn m)).trans hlow_mp)
  have hdiv_z := (hdiv hmult hnn hle hz2).1; rw [← Nat.primesLE_eq_filter_Icc_one] at hdiv_z ⊢
  have hext : (∑ p ∈ Px, f p / p) - (∑ p ∈ Pz, f p / p) ≤ k * (log 3 + 2 * mertensErr) := by
    have hsub : Pz ⊆ Px := Nat.primesLE_mono (Nat.floor_mono hzx)
    rw [← sum_sdiff_eq_sub hsub]
    have h1 : ∑ p ∈ Px \ Pz, f p / p ≤ k * ((∑ p ∈ Px, (1 : ℝ) / p) - (∑ p ∈ Pz, (1 : ℝ) / p)) := by
      rw [← sum_sdiff_eq_sub hsub, mul_sum]; refine sum_le_sum fun p hp ↦ ?_
      have := le_of_le_divisorPow_prime hle (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1)
      rw [mul_one_div]; gcongr
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
    have : log (log x) - log (log z) = log 3 := by
      rw [← hz3, Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num)
        (Real.log_pos (by linarith)).ne']; ring
    linarith [(abs_le.mp (abs_sum_inv_prime_sub_log_log_le (by linarith : 2 ≤ x))).2,
      (abs_le.mp (abs_sum_inv_prime_sub_log_log_le hz2)).1]
  have hexp_all : exp (-Kext) * exp (∑ p ∈ Px, (f p - 1) / p) ≤
      (1 / log x) * exp (∑ p ∈ Pz, f p / p) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlogx, ← Real.exp_log hlogx, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : ∑ p ∈ Px, (f p - 1) / p = (∑ p ∈ Px, f p / p) - ∑ p ∈ Px, (1 : ℝ) / p := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    have := (abs_le.mp (abs_sum_inv_prime_sub_log_log_le (by linarith : 2 ≤ x))).1
    simp only [Kext]; linarith
  calc _ = (c / 2) * x * (D₁ * (exp (-Kext) * exp (∑ p ∈ Px, (f p - 1) / p))) := by ring
    _ ≤ (c / 2) * x * (D₁ * ((1 / log x) * exp (∑ p ∈ Pz, f p / p))) := by gcongr
    _ = (c / 2) * (x / log x) * (D₁ * exp (∑ p ∈ Pz, f p / p)) := by ring
    _ ≤ (c / 2) * (x / log x) * ∑ m ∈ A, f m / m := by gcongr
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, f n := hsum_low

/-- **Counterexample to uniformity in `k` for Lemma 2.2 (Erratum #1)**:
the lower bound of Lemma 2.2 cannot hold with a constant `C₁ > 0`
independent of `k`, even allowing the threshold `x₀` to depend on `k` (witness `f = τ_k`). -/
theorem not_sum_multiplicative_lower_uniform_in_k :
    ¬ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k → ∃ x₀ : ℝ, 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∀ f : ArithmeticFunction ℝ, f.IsMultiplicative → (∀ n, 0 ≤ f n) →
          (∀ n, f n ≤ divisorPow (k : ℝ) n) →
          (∀ y : ℝ, Real.sqrt x ≤ y → y ≤ x →
            (1 / 4 : ℝ) * y / log y ≤ ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, f p) →
          C₁ * x * exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (f p - 1) / p) ≤
            ∑ n ∈ Icc 1 ⌊x⌋₊, f n := by
  rintro ⟨C₁, hC₁, hbound⟩
  let R : ℝ := exp mertensErr
  obtain ⟨m, hm⟩ := ((Real.summable_pow_div_factorial R).tendsto_atTop_zero.eventually
    (gt_mem_nhds (half_pos hC₁))).exists
  let k : ℕ := m + 1; have hk : 1 ≤ k := Nat.succ_pos m
  obtain ⟨x₀, _, hxbound⟩ := hbound k hk
  obtain ⟨C, hC, hPiltz⟩ := ArithmeticFunction.exists_abs_sum_Icc_divisorPow_natCast_sub_le hk
  let x : ℝ := max (max x₀ 64) (exp (C * m.factorial)); let Px := primesLE ⌊x⌋₊
  have hx64 : 64 ≤ x := (le_max_right x₀ 64).trans (le_max_left _ _)
  have hlogx_pos : 0 < log x := Real.log_pos (by linarith)
  have hlogx_ge : C * m.factorial ≤ log x :=
    Real.log_exp (C * m.factorial) ▸ Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hprime : ∀ y : ℝ, Real.sqrt x ≤ y → y ≤ x →
      (1 / 4 : ℝ) * y / log y ≤ ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, divisorPow (k : ℝ) p := by
    intro y hy _
    have hy8 : 8 ≤ y := (Real.le_sqrt (by norm_num) (by linarith) |>.mpr (by linarith)).trans hy
    have hfl4 : 4 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
    rw [← Nat.primesLE_eq_filter_Icc_one]
    calc (1 / 4 : ℝ) * y / log y = (y / 2) * (1 / 2) / log y := by ring
      _ ≤ (⌊y⌋₊ : ℝ) * log 2 / log (⌊y⌋₊ : ℝ) :=
          (div_le_div_of_nonneg_right (mul_le_mul (by linarith [Nat.lt_floor_add_one y])
              (by linarith [Real.log_two_gt_d9]) (by norm_num) (Nat.cast_nonneg _))
            (Real.log_pos (by linarith)).le).trans (div_le_div_of_nonneg_left (by positivity)
              (Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊y⌋₊)))
              (Real.log_le_log (by positivity) (Nat.floor_le (by linarith))))
      _ ≤ (π ⌊y⌋₊ : ℝ) := Chebyshev.pi_ge_of_four_le hfl4
      _ ≤ ((primesLE ⌊y⌋₊).card : ℝ) * k := by
          rw [← Nat.primesLE_card_eq_primeCounting]
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hk)
      _ = ∑ p ∈ primesLE ⌊y⌋₊, divisorPow (k : ℝ) p := by
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun p hp ↦
            (ArithmeticFunction.divisorPow_prime (k : ℝ) (Nat.prime_of_mem_primesLE hp)).symm
  have hmain := hxbound x ((le_max_left x₀ 64).trans (le_max_left _ _)) (divisorPow (k : ℝ))
    (ArithmeticFunction.isMultiplicative_divisorPow (k : ℝ))
    (ArithmeticFunction.divisorPow_nonneg k.cast_nonneg) (fun _ ↦ le_rfl) hprime
  rw [← Nat.primesLE_eq_filter_Icc_one] at hmain
  have hlhs : C₁ * exp (-(m : ℝ) * mertensErr) * (x * log x ^ m) ≤
      C₁ * x * exp (∑ p ∈ Px, (divisorPow (k : ℝ) p - 1) / p) := by
    rw [show ∑ p ∈ Px, (divisorPow (k : ℝ) p - 1) / p = m * ∑ p ∈ Px, (1 : ℝ) / p by
      rw [mul_sum]; refine sum_congr rfl fun p hp ↦ ?_
      rw [ArithmeticFunction.divisorPow_prime (k : ℝ) (Nat.prime_of_mem_primesLE hp)]
      simp only [k, Nat.cast_add, Nat.cast_one]; ring]
    have hM := pow_le_pow_left₀ (by positivity) (exp_sum_inv_prime_bounds (by linarith : 2 ≤ x)).1 m
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hM
    exact (by ring_nf : _ = C₁ * x * (exp ((m : ℝ) * -mertensErr) * log x ^ m)).trans_le
      (mul_le_mul_of_nonneg_left hM (by positivity))
  have hrhs : ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow (k : ℝ) n ≤ (2 / m.factorial) * (x * log x ^ m) := by
    have hp := (abs_le.mp (hPiltz x (by linarith))).2
    rw [show k - 1 = m from Nat.add_sub_cancel m 1,
      show (k : ℝ) - 2 = (m : ℝ) - 1 by simp only [k, Nat.cast_add, Nat.cast_one]; ring,
      Real.rpow_sub hlogx_pos, Real.rpow_natCast, Real.rpow_one] at hp
    have herr : C / log x ≤ (m.factorial : ℝ)⁻¹ := by
      rw [div_le_iff₀ hlogx_pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
    have : C * x * (log x ^ m / log x) ≤ (m.factorial : ℝ)⁻¹ * (x * log x ^ m) :=
      (by ring : _ = (C / log x) * (x * log x ^ m)).trans_le
        (mul_le_mul_of_nonneg_right herr (by positivity))
    linarith [show (2 / (m.factorial : ℝ)) * (x * log x ^ m) =
      2 * ((m.factorial : ℝ)⁻¹ * (x * log x ^ m)) by ring]
  have h1 := mul_le_mul_of_nonneg_right
    (le_of_mul_le_mul_right ((hlhs.trans hmain).trans hrhs) (by positivity))
    (Real.exp_pos ((m : ℝ) * mertensErr)).le
  rw [mul_assoc, ← Real.exp_add, show -(m : ℝ) * mertensErr + (m : ℝ) * mertensErr = 0 by ring,
    Real.exp_zero, mul_one] at h1
  have : C₁ ≤ 2 * (R ^ m / m.factorial) := h1.trans_eq (by simp only [R, ← Real.exp_nat_mul]; ring)
  linarith

/-! ### Smooth Squarefree Weighted Sums (Lemma 2.4) -/

/-- The finite set `P(z)` of squarefree positive integers whose prime factors are at most `z`. -/
noncomputable def smoothSquarefreeFinset (z : ℝ) : Finset ℕ :=
  (powerset (primesLE ⌊z⌋₊)).image fun s ↦ ∏ p ∈ s, p

/-- Membership in `smoothSquarefreeFinset z` coincides with membership in `smoothSquarefree z`. -/
@[simp]
lemma mem_smoothSquarefreeFinset_iff {z : ℝ} {a : ℕ} :
    a ∈ smoothSquarefreeFinset z ↔ a ∈ smoothSquarefree z := by
  simp only [smoothSquarefreeFinset, mem_image, mem_powerset, mem_smoothSquarefree_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsP : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hs hp)
    refine ⟨prod_pos fun p hp ↦ (hsP p hp).pos, squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hsP p hp)
        (hsP q hq)).mpr hpq)) fun p hp ↦ (hsP p hp).prime.squarefree, fun p hp ↦ ?_⟩
    rw [Nat.primeFactors_prod hsP] at hp; have hp_le := Nat.le_of_mem_primesLE (hs hp)
    have hz0 : 0 ≤ z := by
      by_contra hneg; push Not at hneg
      rw [Nat.floor_of_nonpos hneg.le] at hp_le; have := (hsP p hp).two_le; omega
    exact (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hz0)
  · rintro ⟨_, hsqf, hpf⟩
    exact ⟨a.primeFactors, fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (hpf p hp), Nat.prime_of_mem_primeFactors hp⟩,
      Nat.prod_primeFactors_of_squarefree hsqf⟩

private lemma sum_smoothSquarefree_rpow_le {Cf : ℝ} (hCf : 0 < Cf) {f : ℕ → ℝ} (hnn : ∀ n, 0 ≤ f n)
    (hmul : ∀ a p : ℕ, p.Prime → Nat.Coprime a p → f (a * p) ≤ Cf * f a) {w : ℝ} (hw : 2 ≤ w) :
    ∑ a ∈ smoothSquarefreeFinset w, f a * (a : ℝ) ^ (1 / log w - 1) ≤
      exp (Cf * exp 1 * (1 + 7 / log 2)) * ∑ a ∈ smoothSquarefreeFinset w, f a / a := by
  have hlogw : 0 < log w := Real.log_pos (one_lt_two.trans_le hw)
  let P := smoothSquarefreeFinset w; let Pw := primesLE ⌊w⌋₊
  let M : ℝ := Cf * exp 1 * (1 + 7 / log 2)
  let Φ : ℝ → ℝ := fun α ↦ ∑ a ∈ P, f a * exp ((α - 1) * log a)
  let Φ' : ℝ → ℝ := fun α ↦ ∑ a ∈ P, f a * exp ((α - 1) * log a) * log a
  let Ψ : ℝ → ℝ := fun α ↦ exp (-M * log w * α) * Φ α
  have hΦ_deriv (α : ℝ) : HasDerivAt Φ (Φ' α) α := HasDerivAt.fun_sum fun a _ ↦
    (((by simpa using ((hasDerivAt_id α).sub_const 1).mul_const (log a) :
      HasDerivAt (fun t ↦ (t - 1) * log a) (log a) α).exp).const_mul (f a)).congr_deriv (by ring)
  have hΦ_bound (α : ℝ) (hα : α ∈ Set.Icc 0 (1 / log w)) : Φ' α ≤ M * log w * Φ α := by
    let e : ℕ → ℝ := fun n ↦ exp ((α - 1) * log n); let g : ℕ → ℝ := fun n ↦ f n * e n
    have hswap : Φ' α = ∑ p ∈ Pw, ∑ a ∈ P.filter (p ∣ ·), g a * log p := by
      have h1 : Φ' α = ∑ a ∈ P, ∑ p ∈ Pw.filter (· ∣ a), g a * log p :=
        sum_congr rfl fun a ha ↦ by
          have ha' := mem_smoothSquarefreeFinset_iff.mp ha
          have hpf : a.primeFactors = Pw.filter (· ∣ a) := by
            ext p; simp only [Pw, Nat.mem_primeFactors, mem_filter, Nat.mem_primesLE]
            exact ⟨fun ⟨hp, hda, _⟩ ↦ ⟨⟨Nat.le_floor (ha'.2.2 p
                (Nat.mem_primeFactors.mpr ⟨hp, hda, by have := ha'.1; omega⟩)), hp⟩, hda⟩,
              fun ⟨⟨_, hp⟩, hda⟩ ↦ ⟨hp, hda, by have := ha'.1; omega⟩⟩
          have hloga : log a = ∑ p ∈ a.primeFactors, log p := by
            rw [← Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr
              (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
              Nat.prod_primeFactors_of_squarefree ha'.2.1]
          change g a * log a = _; rw [hloga, hpf, mul_sum]
      rw [h1]; simp_rw [sum_filter]; rw [sum_comm]
    have hlog_step : Φ' α ≤ Cf * (∑ p ∈ Pw, log p * e p) * Φ α := by
      rw [hswap]; refine (sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [← sum_mul, ← mul_sum])
      have hp' := Nat.prime_of_mem_primesLE hp
      calc ∑ a ∈ P.filter (p ∣ ·), g a * log p
          ≤ Cf * (log p * e p) * ∑ a ∈ P.filter (p ∣ ·), g (a / p) := by
            rw [mul_sum]; refine sum_le_sum fun a ha ↦ ?_
            have ha' := mem_smoothSquarefreeFinset_iff.mp (mem_filter.mp ha).1
            have hpa := (mem_filter.mp ha).2; have hmul_eq := Nat.div_mul_cancel hpa
            have hcop : Nat.Coprime (a / p) p := (hp'.coprime_iff_not_dvd.mpr fun hpd ↦
              hp'.not_isUnit (ha'.2.1 p (by rw [← hmul_eq]; exact mul_dvd_mul_right hpd p))).symm
            have he : e a = e (a / p) * e p := by
              dsimp only [e]; conv_lhs => rw [← hmul_eq]
              rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr
                (Nat.div_pos (Nat.le_of_dvd ha'.1 hpa) hp'.pos).ne')
                (Nat.cast_ne_zero.mpr hp'.ne_zero), mul_add, Real.exp_add]
            have hf_le : f a ≤ Cf * f (a / p) := by
              simpa only [hmul_eq] using hmul (a / p) p hp' hcop
            have : 0 ≤ log p := Real.log_natCast_nonneg p
            have : 0 ≤ e (a / p) := Real.exp_nonneg _; have : 0 ≤ e p := Real.exp_nonneg _
            calc g a * log p = f a * (e (a / p) * e p) * log p := by simp only [g, he]
              _ ≤ (Cf * f (a / p)) * (e (a / p) * e p) * log p := by gcongr
              _ = Cf * (log p * e p) * g (a / p) := by simp only [g]; ring
        _ = Cf * (log p * e p) * ∑ b ∈ (P.filter (p ∣ ·)).image (· / p), g b := by
            congr 1; exact (sum_image fun a₁ h₁ a₂ h₂ hEq ↦ by
              rw [← Nat.div_mul_cancel (mem_filter.mp h₁).2,
                ← Nat.div_mul_cancel (mem_filter.mp h₂).2, hEq]).symm
        _ ≤ Cf * (log p * e p) * Φ α := by
            have : 0 ≤ log p := Real.log_natCast_nonneg p; have : 0 ≤ e p := Real.exp_nonneg _
            gcongr; refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun a ha ↦ ?_)
              fun _ _ _ ↦ mul_nonneg (hnn _) (Real.exp_nonneg _)
            have ha' := mem_smoothSquarefreeFinset_iff.mp (mem_filter.mp ha).1
            have hpa := (mem_filter.mp ha).2
            exact mem_smoothSquarefreeFinset_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha'.1 hpa) hp'.pos,
              ha'.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hpa), fun q hq ↦
                ha'.2.2 q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpa)
                  (Nat.ne_of_gt ha'.1) hq)⟩
    have hprime_sum : ∑ p ∈ Pw, log p * e p ≤ exp 1 * (1 + 7 / log 2) * log w := by
      have hM1 := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hw)).2
      have h1 : ∑ p ∈ Pw, log p * e p ≤ exp 1 * ∑ p ∈ Pw, log p / p := by
        rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
        have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
        have hαp : α * log p ≤ 1 := (mul_le_mul hα.2 (Real.log_le_log hp0 ((Nat.cast_le.mpr
          (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le (by linarith))))
          (Real.log_natCast_nonneg p) (by positivity)).trans_eq (one_div_mul_cancel hlogw.ne')
        simp only [e, sub_mul, one_mul, Real.exp_sub, Real.exp_log hp0]
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hαp)
          hp0.le) (Real.log_natCast_nonneg p)).trans_eq (by ring)
      have h7 : 7 ≤ (7 / log 2) * log w := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hw) (by norm_num)
      have h2 : ∑ p ∈ Pw, log p / p ≤ (1 + 7 / log 2) * log w := by linarith
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg 1))).trans_eq (by ring)
    exact hlog_step.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprime_sum hCf.le)
      (sum_nonneg fun _ _ ↦ mul_nonneg (hnn _) (Real.exp_nonneg _))).trans_eq
        (by simp only [M]; ring))
  have hΨ_deriv (α : ℝ) : HasDerivAt Ψ (exp (-M * log w * α) * (Φ' α - M * log w * Φ α)) α :=
    (((by simpa [mul_comm] using ((hasDerivAt_id α).const_mul (-M * log w)).exp :
      HasDerivAt (fun t ↦ exp (-M * log w * t)) ((-M * log w) * exp (-M * log w * α)) α)).mul
      (hΦ_deriv α)).congr_deriv (by ring)
  have hle_val := antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / log w))
    (fun α _ ↦ (hΨ_deriv α).continuousAt.continuousWithinAt)
    (fun α _ ↦ (hΨ_deriv α).differentiableAt.differentiableWithinAt)
    (fun α hα ↦ by
      rw [(hΨ_deriv α).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (sub_nonpos.mpr (hΦ_bound α (interior_subset hα))))
    (Set.left_mem_Icc.mpr (by positivity)) (Set.right_mem_Icc.mpr (by positivity)) (by positivity)
  rw [show Ψ 0 = ∑ a ∈ P, f a / a by
        simp only [Ψ, Φ, mul_zero, Real.exp_zero, one_mul, zero_sub, neg_one_mul]
        exact sum_congr rfl fun a ha ↦ by
          have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr (mem_smoothSquarefreeFinset_iff.mp ha).1
          rw [Real.exp_neg, Real.exp_log ha0, div_eq_mul_inv],
      show Ψ (1 / log w) = exp (-M) * ∑ a ∈ P, f a * (a : ℝ) ^ (1 / log w - 1) by
        simp only [Ψ, Φ, show -M * log w * (1 / log w) = -M by field_simp [hlogw.ne']]
        congr 1; exact sum_congr rfl fun a ha ↦ by
          rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (mem_smoothSquarefreeFinset_iff.mp ha).1),
            mul_comm (log _)]] at hle_val
  have hmul_exp := mul_le_mul_of_nonneg_left hle_val (Real.exp_pos M).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul_exp

private lemma sum_dyadic_shell_bound (h : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ,
      ∑ k ∈ S, (2 : ℝ) ^ (h * ((k + 1 : ℕ) : ℝ)) * exp (-((2 : ℝ) ^ k)) ≤ C := by
  let N : ℕ := ⌈h⌉₊ + 1
  have hN : h + 1 ≤ N := by
    simpa [N, Nat.cast_add, Nat.cast_one] using add_le_add_right (Nat.le_ceil h) 1
  refine ⟨2 * ((2 : ℝ) ^ h * N.factorial), by positivity, fun S ↦ ?_⟩
  calc _ ≤ ((2 : ℝ) ^ h * N.factorial) * ∑ k ∈ S, (1 / 2 : ℝ) ^ k := by
        rw [mul_sum]; refine sum_le_sum fun k _ ↦ ?_
        have hinv : exp (-((2 : ℝ) ^ k)) ≤ (N.factorial : ℝ) / ((2 : ℝ) ^ k) ^ N := by
          rw [Real.exp_neg, ← inv_div]
          exact inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp _ (by positivity) N)
        have hpow : (2 : ℝ) ^ (h * ((k + 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ k) ^ N ≤
            (2 : ℝ) ^ h * (1 / 2 : ℝ) ^ k := by
          rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_sub zero_lt_two,
            show (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) by
              rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two],
            ← Real.rpow_add zero_lt_two]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; nlinarith)
        calc _ ≤ (2 : ℝ) ^ (h * ((k + 1 : ℕ) : ℝ)) * ((N.factorial : ℝ) / ((2 : ℝ) ^ k) ^ N) := by
              gcongr
          _ = (N.factorial : ℝ) * ((2 : ℝ) ^ (h * ((k + 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ k) ^ N) := by
              ring
          _ ≤ (N.factorial : ℝ) * ((2 : ℝ) ^ h * (1 / 2 : ℝ) ^ k) := by gcongr
          _ = _ := by ring
    _ ≤ ((2 : ℝ) ^ h * N.factorial) * 2 := by
        gcongr; exact (summable_geometric_two.sum_le_tsum S fun _ _ ↦ by positivity).trans_eq
          tsum_geometric_two
    _ = _ := by ring

private lemma rpow_inv_le_of_mul_le {a b c h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 ≤ h)
    (hle : a * b ≤ c) : (c ^ h)⁻¹ ≤ (1 / a) ^ h / b ^ h :=
  (inv_anti₀ (Real.rpow_pos_of_pos (mul_pos ha hb) h)
    (Real.rpow_le_rpow (mul_pos ha hb).le hle hh)).trans_eq <| by
      rw [Real.mul_rpow ha.le hb.le, mul_inv, Real.div_rpow zero_le_one ha.le, Real.one_rpow,
        div_eq_mul_inv, one_div]

/-- **Lemma 2.4 (`\label{dimitris lemma 2.2}`, Koukoulopoulos 2010 Lemma 2.2(b))**:
for `Cf > 0`, `h ≥ 0`, `ε > 0`, there exists `C > 0` such that every nonnegative function
`f : ℕ → ℝ` with `f(a p) ≤ Cf f(a)` for primes `p ∤ a` satisfies
`∑_{a ∈ P(2y)} f(a) / (a (log (P^+(a) + (2y)^ε / a))^h) ≤ (C / (log y)^h) ∑_{a ∈ P(2y)} f(a) / a`
for all `y ≥ 3 / 2`. -/
theorem sum_smoothSquarefree_div_log_pow_le {Cf h ε : ℝ} (hCf : 0 < Cf) (hh : 0 ≤ h) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℕ → ℝ}, (∀ n, 0 ≤ f n) →
      (∀ a p : ℕ, p.Prime → Nat.Coprime a p → f (a * p) ≤ Cf * f a) →
      ∀ {y : ℝ}, (3 / 2 : ℝ) ≤ y →
        ∑ a ∈ smoothSquarefreeFinset (2 * y),
          f a / ((a : ℝ) * (log ((a.maxPrimeFac : ℝ) + (2 * y) ^ ε / a)) ^ h) ≤
          (C / (log y) ^ h) * ∑ a ∈ smoothSquarefreeFinset (2 * y), f a / a := by
  classical
  obtain ⟨Cshell, hCshell, hshell_sum⟩ := sum_dyadic_shell_bound h
  let δ : ℝ := min (ε / 2) 1; let M : ℝ := Cf * exp 1 * (1 + 7 / log 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hδ_half : δ ≤ ε / 2 := min_le_left _ _; have hδ_one : δ ≤ 1 := min_le_right _ _
  refine ⟨(1 / δ) ^ h * (1 + exp M * Cshell), by positivity, fun {f} hnn hmul {y} hy ↦ ?_⟩
  have h2y0 : 0 < 2 * y := by linarith
  have h2y1 : 1 < 2 * y := by linarith
  have hlogy : 0 < log y := Real.log_pos (by linarith)
  let L : ℝ := log (2 * y); have hL_ge : log y ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hL_pos : 0 < L := hlogy.trans_le hL_ge
  let P2y := smoothSquarefreeFinset (2 * y); let S := ∑ a ∈ P2y, f a / a
  let C₀ : ℝ := (1 / δ) ^ h / (log y) ^ h
  let sh : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (h * ((k + 1 : ℕ) : ℝ)) * exp (-((2 : ℝ) ^ k))
  let D : ℕ → ℝ := fun a ↦ log ((a.maxPrimeFac : ℝ) + (2 * y) ^ ε / a)
  let mp : ℕ → ℝ := fun a ↦ log (a.maxPrimeFac : ℝ)
  let term : ℕ → ℝ := fun a ↦ f a / ((a : ℝ) * (D a) ^ h)
  let Good := P2y.filter fun a ↦ δ * L ≤ mp a ∨ (a : ℝ) ≤ (2 * y) ^ δ
  let Bad := P2y.filter fun a ↦ ¬ (δ * L ≤ mp a ∨ (a : ℝ) ≤ (2 * y) ^ δ)
  have hGood : ∑ a ∈ Good, term a ≤ C₀ * S := by
    refine ((sum_le_sum fun a ha ↦ ?_).trans_eq (mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun a _ _ ↦ div_nonneg (hnn a) a.cast_nonneg) (by positivity))
    have ha1 : 1 ≤ a := (mem_smoothSquarefreeFinset_iff.mp (mem_filter.mp ha).1).1
    have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
    have hlog_lb : δ * log y ≤ D a := by
      rcases (mem_filter.mp ha).2 with hmp | hsm
      · exact (mul_le_mul_of_nonneg_left hL_ge hδ0.le).trans (hmp.trans <| Real.log_le_log
          (Nat.cast_pos.mpr (Nat.one_le_maxPrimeFac_iff.mpr ha1))
          (le_add_of_nonneg_right (by positivity)))
      · have hdiv : (2 * y) ^ δ ≤ (2 * y) ^ ε / a := (le_div_iff₀ ha0).mpr <|
          (mul_le_mul_of_nonneg_left hsm (by positivity)).trans
            ((Real.rpow_add h2y0 δ δ).symm.trans_le
              (Real.rpow_le_rpow_of_exponent_le h2y1.le (by linarith)))
        exact (mul_le_mul_of_nonneg_left hL_ge hδ0.le).trans <| (Real.log_rpow h2y0 δ).symm.trans_le
          (Real.log_le_log (by positivity) (hdiv.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
    exact (by simp only [term]; ring : term a = (f a / a) * ((D a) ^ h)⁻¹).trans_le
      ((mul_le_mul_of_nonneg_left (rpow_inv_le_of_mul_le hδ0 hlogy hh hlog_lb)
        (div_nonneg (hnn a) a.cast_nonneg)).trans_eq (mul_comm _ _))
  let idx : ℕ → ℕ := fun a ↦ ⌊Real.logb 2 (δ * L / mp a)⌋₊
  have hbad_idx (a : ℕ) (ha : a ∈ Bad) :
      log 2 ≤ mp a ∧ δ * L / (2 : ℝ) ^ (idx a + 1) ≤ mp a ∧ mp a ≤ δ * L / (2 : ℝ) ^ (idx a) := by
    have hnot := (mem_filter.mp ha).2; push Not at hnot
    have ha_gt1 : 1 < a := by
      exact_mod_cast lt_of_le_of_lt (Real.one_le_rpow h2y1.le hδ0.le) hnot.2
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr ha_gt1
    have hlog_mp : log 2 ≤ mp a := Real.log_le_log zero_lt_two
      (by exact_mod_cast ((Nat.prime_of_mem_primeFactors hp).two_le.trans
        (Nat.le_maxPrimeFac (by omega)
          (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))))
    have hmp_pos : 0 < mp a := (Real.log_pos one_lt_two).trans_le hlog_mp
    set t := δ * L / mp a; have ht1 : 1 < t := (one_lt_div hmp_pos).mpr hnot.1
    have ht_eq := Real.rpow_logb zero_lt_two one_lt_two.ne' (zero_lt_one.trans ht1)
    have hlo : (2 : ℝ) ^ (idx a) ≤ t := by
      rw [← Real.rpow_natCast, ← ht_eq]; exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (Nat.floor_le (Real.logb_nonneg one_lt_two ht1.le))
    have hhi : t ≤ (2 : ℝ) ^ (idx a + 1) := by
      rw [← Real.rpow_natCast, ← ht_eq]; exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (by simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (Real.logb 2 t)).le)
    exact ⟨hlog_mp, (div_le_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ hmp_pos).mp hhi]),
      (le_div_iff₀ (by positivity)).mpr (by linarith [(le_div_iff₀ hmp_pos).mp hlo])⟩
  have hfiber_le (k : ℕ) (hk : k ∈ Bad.image idx) :
      ∑ a ∈ Bad.filter (fun a ↦ idx a = k), term a ≤ C₀ * exp M * sh k * S := by
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp hk; set k := idx a₀
    let F := Bad.filter (fun a ↦ idx a = k); let wk : ℝ := exp (δ * L / (2 : ℝ) ^ k)
    have hwk2 : 2 ≤ wk := (Real.exp_log zero_lt_two).symm.trans_le <|
      Real.exp_le_exp.mpr ((hbad_idx a₀ ha₀).1.trans (hbad_idx a₀ ha₀).2.2)
    have hwk_le : wk ≤ 2 * y := (Real.exp_le_exp.mpr <| (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hL_pos.le hδ_one) (by positivity)).trans (div_le_self hL_pos.le
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))).trans_eq (Real.exp_log h2y0)
    have hpt (a : ℕ) (ha : a ∈ F) :
        term a ≤ C₀ * sh k * (f a * (a : ℝ) ^ (1 / log wk - 1)) := by
      have haB := (mem_filter.mp ha).1
      have ha1 : 1 ≤ a := (mem_smoothSquarefreeFinset_iff.mp (mem_filter.mp haB).1).1
      have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
      have hnot := (mem_filter.mp haB).2; push Not at hnot
      have hlogD_lb : (δ / (2 : ℝ) ^ (k + 1)) * log y ≤ D a :=
        ((by rw [div_mul_eq_mul_div]; gcongr : _ ≤ δ * L / (2 : ℝ) ^ (k + 1)).trans
          ((mem_filter.mp ha).2 ▸ (hbad_idx a haB).2.1)).trans (Real.log_le_log
          (Nat.cast_pos.mpr (Nat.one_le_maxPrimeFac_iff.mpr ha1))
          (le_add_of_nonneg_right (by positivity)))
      have hinv : ((D a) ^ h)⁻¹ ≤ C₀ * (2 : ℝ) ^ (h * ((k + 1 : ℕ) : ℝ)) :=
        (rpow_inv_le_of_mul_le (by positivity) hlogy hh hlogD_lb).trans_eq <| by
          simp only [C₀]
          rw [one_div_div, Real.div_rpow (by positivity) hδ0.le, Real.div_rpow zero_le_one hδ0.le,
            Real.one_rpow, show ((2 : ℝ) ^ (k + 1)) ^ h = (2 : ℝ) ^ (h * ((k + 1 : ℕ) : ℝ)) by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]]
          ring
      have hrankin : (a : ℝ)⁻¹ ≤ exp (-((2 : ℝ) ^ k)) * (a : ℝ) ^ (1 / log wk - 1) := by
        have h3 : exp ((2 : ℝ) ^ k) ≤ (a : ℝ) ^ (1 / log wk) :=
          (show exp ((2 : ℝ) ^ k) = ((2 * y) ^ δ) ^ (1 / log wk) by
            rw [← Real.rpow_mul h2y0.le, Real.rpow_def_of_pos h2y0, Real.log_exp]
            congr 1; change (2 : ℝ) ^ k = L * (δ * (1 / (δ * L / 2 ^ k)))
            field_simp [hδ0.ne', hL_pos.ne']).trans_le
            (Real.rpow_le_rpow (by positivity) hnot.2.le
              (div_nonneg zero_le_one (Real.log_pos (one_lt_two.trans_le hwk2)).le))
        rw [Real.rpow_sub ha0, Real.rpow_one, div_eq_mul_inv, Real.exp_neg]
        calc (a : ℝ)⁻¹ = (exp ((2 : ℝ) ^ k))⁻¹ * exp ((2 : ℝ) ^ k) * (a : ℝ)⁻¹ := by
              rw [inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
          _ ≤ (exp ((2 : ℝ) ^ k))⁻¹ * (a : ℝ) ^ (1 / log wk) * (a : ℝ)⁻¹ := by gcongr
          _ = _ := by ring
      have hD_pos : 0 < D a := (by positivity : (0 : ℝ) < _).trans_le hlogD_lb
      calc term a = f a * (a : ℝ)⁻¹ * ((D a) ^ h)⁻¹ := by
            simp only [term, div_eq_mul_inv, mul_inv]; ring
        _ ≤ f a * (exp (-((2 : ℝ) ^ k)) * (a : ℝ) ^ (1 / log wk - 1)) *
              (C₀ * (2 : ℝ) ^ (h * ((k + 1 : ℕ) : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrankin (hnn a)) hinv
              (inv_nonneg.mpr (Real.rpow_nonneg hD_pos.le h)) (mul_nonneg (hnn a) (by positivity))
        _ = _ := by simp only [sh]; ring
    calc ∑ a ∈ F, term a ≤ C₀ * sh k * ∑ a ∈ F, f a * (a : ℝ) ^ (1 / log wk - 1) := by
          rw [mul_sum]; exact sum_le_sum hpt
      _ ≤ C₀ * sh k * (exp M * S) := by
          gcongr
          exact (sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by
            have haB := (mem_filter.mp ha).1
            have ha' := mem_smoothSquarefreeFinset_iff.mp (mem_filter.mp haB).1
            refine mem_smoothSquarefreeFinset_iff.mpr ⟨ha'.1, ha'.2.1, fun p hp ↦ ?_⟩
            calc (p : ℝ) ≤ a.maxPrimeFac := by
                  exact_mod_cast Nat.le_maxPrimeFac (Nat.pos_iff_ne_zero.mp ha'.1)
                    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
              _ = exp (mp a) :=
                  (Real.exp_log (Nat.cast_pos.mpr (Nat.one_le_maxPrimeFac_iff.mpr ha'.1))).symm
              _ ≤ wk := Real.exp_le_exp.mpr ((mem_filter.mp ha).2 ▸ (hbad_idx a haB).2.2))
            fun a _ _ ↦ mul_nonneg (hnn a) (Real.rpow_nonneg a.cast_nonneg _)).trans
            ((sum_smoothSquarefree_rpow_le hCf hnn hmul hwk2).trans (mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by
                rw [mem_smoothSquarefreeFinset_iff, mem_smoothSquarefree_iff] at ha ⊢
                exact ⟨ha.1, ha.2.1, fun p hp ↦ (ha.2.2 p hp).trans hwk_le⟩) fun a _ _ ↦
                  div_nonneg (hnn a) a.cast_nonneg) (Real.exp_nonneg _)))
      _ = _ := by ring
  have hBad : ∑ a ∈ Bad, term a ≤ C₀ * exp M * Cshell * S := by
    rw [← sum_fiberwise_of_maps_to (t := Bad.image idx) (g := idx) fun _ ↦ mem_image_of_mem idx]
    calc _ ≤ C₀ * exp M * (∑ k ∈ Bad.image idx, sh k) * S :=
          (sum_le_sum hfiber_le).trans_eq (by rw [← sum_mul, ← mul_sum])
      _ ≤ C₀ * exp M * Cshell * S := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hshell_sum _) (by positivity))
          (sum_nonneg fun a _ ↦ div_nonneg (hnn a) a.cast_nonneg)
  exact ((sum_filter_add_sum_filter_not P2y _ term).symm.trans_le (add_le_add hGood hBad)).trans_eq
    (by simp only [C₀]; ring)

end Papers.arxiv_2603_19212
