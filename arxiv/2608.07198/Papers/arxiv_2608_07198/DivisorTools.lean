module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

import PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Divisor Function Estimates and the Algebra of Arithmetic Functions

This module formalizes the higher divisor function estimates and algebraic properties of the
Dirichlet convolution ring of complex arithmetic functions used in Nicolas Robles, "Heath-Brown
identities for fractional powers of $\zeta$" (`arXiv:2608.07198`).

## Main declarations

- `Papers.arxiv_2608_07198.tauFunc`: the $m$-fold divisor function $\tau_m = \mathbf{1}^{*m}$.
- `Papers.arxiv_2608_07198.tauFunc_isMultiplicative`,
  `Papers.arxiv_2608_07198.tauFunc_prime_pow`,
  `Papers.arxiv_2608_07198.tauFunc_le_tau_pow`: multiplicativity, prime-power binomial formula,
  and the comparison $\tau_m(n) \le \tau(n)^{m-1}$.
- `Papers.arxiv_2608_07198.tauFunc_mul_le`: submultiplicativity
  $\tau_m(uv) \le \tau_m(u)\tau_m(v)$.
- `Papers.arxiv_2608_07198.tauFunc_mul_tauFunc_le`: pointwise bound
  $\tau_j(n)\tau_k(n) \le \tau_{jk}(n)$.
- `Papers.arxiv_2608_07198.exists_tau_le_exp_log_div_log_log`,
  `Papers.arxiv_2608_07198.exists_tauFunc_le_exp_log_div_log_log`: maximal-order upper bounds
  for $\tau$ and $\tau_m$.
- `Papers.arxiv_2608_07198.exists_sum_tauFunc_le`,
  `Papers.arxiv_2608_07198.exists_sum_tauFunc_sq_le`: first-moment and second-moment upper
  bounds for $\tau_m$.
- `Papers.arxiv_2608_07198.arithmeticFunction_mul_ne_zero`,
  `Papers.arxiv_2608_07198.arithmeticFunction_isDomain`,
  `Papers.arxiv_2608_07198.arithmeticFunction_mul_left_cancel`: integral-domain and
  cancellation properties of `ArithmeticFunction ℂ`.
- `Papers.arxiv_2608_07198.eq_of_pow_eq_of_apply_one_eq_one`: uniqueness of $b$-th convolution
  roots normalized at $1$.

## Source correspondence

`main_HB_fractional.tex` (`arXiv:2608.07198`):
- Lemma 2.1 (`lem:tau-basic`): `tauFunc`, `tauFunc_isMultiplicative`, `tauFunc_prime_pow`,
  `tauFunc_le_tau_pow`.
- Lemma 2.2 (`lem:submult`): `tauFunc_mul_le`.
- Lemma 2.3 (`lem:taujk`): `tauFunc_mul_tauFunc_le`.
- Lemma 2.4 (`lem:tau-max`): `exists_tau_le_exp_log_div_log_log`,
  `exists_tauFunc_le_exp_log_div_log_log`.
- Lemma 2.5 (`lem:tau-mean`): `exists_sum_tauFunc_le`.
- Lemma 2.6 (`lem:tau-meansq`): `exists_sum_tauFunc_sq_le`.
- Lemma 2.9 (`lem:domain`): `arithmeticFunction_mul_ne_zero`,
  `arithmeticFunction_isDomain`, `arithmeticFunction_mul_left_cancel`.
- Lemma 2.10 (`lem:root`): `eq_of_pow_eq_of_apply_one_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07198

open Finset

/-! ### Higher divisor functions $\tau_m$ -/

/-- The $m$-fold divisor function $\tau_m = \mathbf{1}^{*m}$, counting ordered $m$-tuples of
positive integers with given product. -/
def tauFunc (m : ℕ) : ArithmeticFunction ℕ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ m

/-- Definitional equality for `tauFunc`. -/
theorem tauFunc_def (m : ℕ) :
    tauFunc m = (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ m := by rfl

@[simp]
theorem tauFunc_zero : tauFunc 0 = 1 := by
  simp [tauFunc_def]

@[simp]
theorem tauFunc_one : tauFunc 1 = ArithmeticFunction.zeta := by
  simp [tauFunc_def]

/-- Successor convolution recurrence $\tau_{m+1} = \mathbf{1} * \tau_m$. -/
theorem tauFunc_succ (m : ℕ) : tauFunc (m + 1) = ArithmeticFunction.zeta * tauFunc m := by
  rw [tauFunc_def, tauFunc_def, pow_succ']

/-- Convolution additivity $\tau_{j+k} = \tau_j * \tau_k$. -/
theorem tauFunc_add (j k : ℕ) : tauFunc (j + k) = tauFunc j * tauFunc k := by
  rw [tauFunc_def, tauFunc_def, tauFunc_def, pow_add]

/-- Convolution power identity $\tau_{jk} = \tau_j^{*k}$. -/
theorem tauFunc_mul (j k : ℕ) : tauFunc (j * k) = tauFunc j ^ k := by
  rw [tauFunc_def, tauFunc_def, pow_mul]

/-- Divisor-sum formula $\tau_{m+1}(n) = \sum_{d \mid n} \tau_m(d)$. -/
theorem tauFunc_succ_apply (m n : ℕ) :
    tauFunc (m + 1) n = ∑ d ∈ n.divisors, tauFunc m d := by
  rw [tauFunc_succ, ArithmeticFunction.zeta_mul_apply]

/-- Evaluation of $\tau_2$ as the ordinary divisor-counting function $\tau(n)$. -/
theorem tauFunc_two_apply (n : ℕ) : tauFunc 2 n = n.divisors.card := by
  rw [tauFunc_succ_apply, tauFunc_one]
  calc
    ∑ d ∈ n.divisors, ArithmeticFunction.zeta d = ∑ _d ∈ n.divisors, 1 := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      exact ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne'
    _ = n.divisors.card := by simp

/-- Every $m$-fold divisor function $\tau_m$ is multiplicative. -/
theorem tauFunc_isMultiplicative (m : ℕ) : (tauFunc m).IsMultiplicative := by
  rw [tauFunc_def]
  exact ArithmeticFunction.isMultiplicative_zeta.pow

@[simp]
theorem tauFunc_apply_one (m : ℕ) : tauFunc m 1 = 1 :=
  (tauFunc_isMultiplicative m).map_one

private lemma tauFunc_le_succ (m n : ℕ) : tauFunc m n ≤ tauFunc (m + 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [tauFunc_succ_apply]
    exact Finset.single_le_sum (f := fun d ↦ tauFunc m d) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

/-- Monotonicity of $\tau_m(n)$ in the fold index $m$. -/
theorem tauFunc_mono {j k : ℕ} (hjk : j ≤ k) (n : ℕ) : tauFunc j n ≤ tauFunc k n := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (tauFunc_le_succ _ n)

/-- Positivity $\tau_m(n) \ge 1$ for $m \ge 1$ and $n \ge 1$. -/
theorem tauFunc_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : 1 ≤ tauFunc m n := by
  calc
    1 = tauFunc 1 n := by
      rw [tauFunc_one, ArithmeticFunction.zeta_apply_ne (by omega)]
    _ ≤ tauFunc m n := tauFunc_mono hm n

/-! ### Prime-power evaluation and pointwise divisor bounds -/

private lemma sum_range_choose_add (k m : ℕ) :
    ∑ i ∈ Finset.range (k + 1), Nat.choose (i + m) m = Nat.choose (k + m + 1) (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + m = k + m + 1 by omega, add_comm,
      ← Nat.choose_succ_succ (k + m + 1) m]

/-- Prime-power evaluation $\tau_m(p^k) = \binom{k + m - 1}{m - 1}$ for $m \ge 1$ and prime $p$. -/
theorem tauFunc_prime_pow {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (k : ℕ) :
    tauFunc m (p ^ k) = Nat.choose (k + m - 1) (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r generalizing k with
  | zero =>
    simp [tauFunc_one, ArithmeticFunction.zeta_apply_ne (pow_ne_zero k hp.ne_zero)]
  | succ r ih =>
    rw [tauFunc_succ_apply, Nat.sum_divisors_prime_pow hp]
    calc
      ∑ i ∈ Finset.range (k + 1), tauFunc (r + 1) (p ^ i)
          = ∑ i ∈ Finset.range (k + 1), Nat.choose (i + r) r := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simpa [Nat.add_sub_cancel] using ih i
      _ = Nat.choose (k + r + 1) (r + 1) := sum_range_choose_add k r
      _ = Nat.choose (k + (r + 1 + 1) - 1) (r + 1 + 1 - 1) := by congr 1

private lemma tauFunc_prime_pow_le_pow {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (k : ℕ) :
    tauFunc m (p ^ k) ≤ (tauFunc 2 (p ^ k)) ^ (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  have htau2 : tauFunc 2 (p ^ k) = k + 1 := by
    rw [tauFunc_prime_pow (by omega) hp k]
    simp
  rw [htau2]
  induction r with
  | zero => simp [htau2]
  | succ r ih =>
    have hsum : tauFunc (r + 2 + 1) (p ^ k) =
        ∑ i ∈ Finset.range (k + 1), tauFunc (r + 2) (p ^ i) := by
      rw [tauFunc_succ_apply, Nat.sum_divisors_prime_pow hp]
    rw [hsum]
    have hterm : ∀ i ∈ Finset.range (k + 1), tauFunc (r + 2) (p ^ i) ≤ tauFunc (r + 2) (p ^ k) := by
      intro i hi
      rw [tauFunc_prime_pow (by omega) hp i, tauFunc_prime_pow (by omega) hp k]
      exact Nat.choose_le_choose _ (by have := Finset.mem_range.mp hi; omega)
    calc
      ∑ i ∈ Finset.range (k + 1), tauFunc (r + 2) (p ^ i)
          ≤ ∑ _i ∈ Finset.range (k + 1), tauFunc (r + 2) (p ^ k) := Finset.sum_le_sum hterm
      _ = (k + 1) * tauFunc (r + 2) (p ^ k) := by simp
      _ ≤ (k + 1) * (k + 1) ^ (r + 2 - 1) := Nat.mul_le_mul_left _ ih
      _ = (k + 1) ^ (r + 2 + 1 - 1) := by
        rw [show r + 2 + 1 - 1 = (r + 2 - 1) + 1 by omega, pow_succ']

/-- Comparison inequality $\tau_m(n) \le \tau(n)^{m-1}$ for all $m \ge 2$ and $n \ge 1$. -/
theorem tauFunc_le_tau_pow {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    tauFunc m n ≤ (tauFunc 2 n) ^ (m - 1) := by
  have hn0 : n ≠ 0 := by omega
  rw [(tauFunc_isMultiplicative m).multiplicative_factorization (tauFunc m) hn0,
    (tauFunc_isMultiplicative 2).multiplicative_factorization (tauFunc 2) hn0,
    Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  exact tauFunc_prime_pow_le_pow hm (Nat.prime_of_mem_primeFactors hp) _

private lemma choose_add_add_le (r a b : ℕ) :
    Nat.choose (a + b + r) r ≤ Nat.choose (a + r) r * Nat.choose (b + r) r := by
  induction r generalizing a b with
  | zero => simp
  | succ r ihr =>
    induction a with
    | zero => simp
    | succ a iha =>
      have h1 : Nat.choose (a + b + r + 1) r ≤
          Nat.choose (a + r + 1) r * Nat.choose (b + r + 1) (r + 1) := by
        calc
          Nat.choose (a + b + r + 1) r = Nat.choose ((a + 1) + b + r) r := by congr 1; omega
          _ ≤ Nat.choose ((a + 1) + r) r * Nat.choose (b + r) r := ihr (a + 1) b
          _ ≤ Nat.choose (a + r + 1) r * Nat.choose (b + r + 1) (r + 1) := by
            rw [show a + 1 + r = a + r + 1 by omega]
            refine Nat.mul_le_mul_left _ ?_
            rw [Nat.choose_succ_succ (b + r) r]
            exact Nat.le_add_right _ _
      have hpascal : Nat.choose (a + r + 1) r + Nat.choose (a + (r + 1)) (r + 1) =
          Nat.choose (a + 1 + (r + 1)) (r + 1) := by
        rw [show a + 1 + (r + 1) = (a + r + 1) + 1 by omega, Nat.choose_succ_succ (a + r + 1) r,
          Nat.succ_eq_add_one, add_assoc]
      calc
        Nat.choose (a + 1 + b + (r + 1)) (r + 1)
            = Nat.choose (a + b + r + 1) r + Nat.choose (a + b + r + 1) (r + 1) := by
          rw [show a + 1 + b + (r + 1) = (a + b + r + 1) + 1 by omega, Nat.choose_succ_succ]
        _ ≤ Nat.choose (a + r + 1) r * Nat.choose (b + r + 1) (r + 1) +
            Nat.choose (a + (r + 1)) (r + 1) * Nat.choose (b + (r + 1)) (r + 1) :=
          Nat.add_le_add h1 iha
        _ = (Nat.choose (a + r + 1) r + Nat.choose (a + (r + 1)) (r + 1)) *
            Nat.choose (b + (r + 1)) (r + 1) := by
          rw [add_mul, show b + r + 1 = b + (r + 1) by omega]
        _ = Nat.choose (a + 1 + (r + 1)) (r + 1) * Nat.choose (b + (r + 1)) (r + 1) := by
          rw [hpascal]

/-- Submultiplicativity $\tau_m(uv) \le \tau_m(u)\,\tau_m(v)$ for all $m \ge 1$ and $u, v \ge 1$. -/
theorem tauFunc_mul_le (m : ℕ) {u v : ℕ} (hm : 1 ≤ m) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    tauFunc m (u * v) ≤ tauFunc m u * tauFunc m v := by
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have huv0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
  let S := u.primeFactors ∪ v.primeFactors
  have hzero : ∀ p : ℕ, tauFunc m (p ^ 0) = 1 := fun p ↦ by simp
  have h1 : tauFunc m (u * v) = ∏ p ∈ S, tauFunc m (p ^ ((u * v).factorization p)) := by
    rw [(tauFunc_isMultiplicative m).multiplicative_factorization (tauFunc m) huv0]
    refine Finsupp.prod_of_support_subset _ ?_ _ (fun p _ ↦ hzero p)
    rw [Nat.support_factorization, Nat.primeFactors_mul hu0 hv0]
  have h2 : tauFunc m u = ∏ p ∈ S, tauFunc m (p ^ (u.factorization p)) := by
    rw [(tauFunc_isMultiplicative m).multiplicative_factorization (tauFunc m) hu0]
    exact Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (fun p _ ↦ hzero p)
  have h3 : tauFunc m v = ∏ p ∈ S, tauFunc m (p ^ (v.factorization p)) := by
    rw [(tauFunc_isMultiplicative m).multiplicative_factorization (tauFunc m) hv0]
    exact Finsupp.prod_of_support_subset _ Finset.subset_union_right _ (fun p _ ↦ hzero p)
  rw [h1, h2, h3, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hp_prime : p.Prime := by
    rcases Finset.mem_union.mp hp with hpu | hpv
    · exact Nat.prime_of_mem_primeFactors hpu
    · exact Nat.prime_of_mem_primeFactors hpv
  rw [Nat.factorization_mul hu0 hv0, Finsupp.add_apply,
    tauFunc_prime_pow hm hp_prime, tauFunc_prime_pow hm hp_prime, tauFunc_prime_pow hm hp_prime]
  have h := choose_add_add_le (m - 1) (u.factorization p) (v.factorization p)
  simpa [Nat.add_sub_assoc hm] using h

private lemma tauFunc_mul_tauFunc_le_pow {j k n : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    tauFunc j n * tauFunc k n ≤ (tauFunc j ^ k) n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r generalizing n with
  | zero =>
    simp [tauFunc_one, ArithmeticFunction.zeta_apply_ne (by omega : n ≠ 0)]
  | succ r ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    have hsum : tauFunc j n * tauFunc (r + 1 + 1) n =
        ∑ x ∈ n.divisorsAntidiagonal, tauFunc j n * tauFunc (r + 1) x.1 := by
      rw [← Finset.mul_sum]
      congr 1
      rw [tauFunc_succ, mul_comm, ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hn0⟩
      have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hn0)
      rw [ArithmeticFunction.zeta_apply_ne hx2, mul_one]
    rw [hsum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hn0⟩
    have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hprod.symm ▸ hn0))
    have hx2 : 1 ≤ x.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hprod.symm ▸ hn0))
    calc
      tauFunc j n * tauFunc (r + 1) x.1
          = tauFunc j (x.1 * x.2) * tauFunc (r + 1) x.1 := by rw [hprod]
      _ ≤ (tauFunc j x.1 * tauFunc j x.2) * tauFunc (r + 1) x.1 :=
        Nat.mul_le_mul_right _ (tauFunc_mul_le j hj hx1 hx2)
      _ = (tauFunc j x.1 * tauFunc (r + 1) x.1) * tauFunc j x.2 := by ring
      _ ≤ (tauFunc j ^ (r + 1)) x.1 * tauFunc j x.2 :=
        Nat.mul_le_mul_right _ (ih hx1)

/-- Pointwise multiplicative-index inequality $\tau_j(n)\,\tau_k(n) \le \tau_{jk}(n)$ for
$j, k, n \ge 1$. -/
theorem tauFunc_mul_tauFunc_le {j k n : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    tauFunc j n * tauFunc k n ≤ tauFunc (j * k) n := by
  rw [tauFunc_mul]
  exact tauFunc_mul_tauFunc_le_pow hj hk hn

/-! ### Maximal-order and mean-value estimates -/

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) (hexp.trans_le h3)

/-- Maximal-order upper bound for $\tau(n)$: there is an absolute constant $C_1 > 0$ such that
$\tau(n) \le \exp(C_1 \log n / \log\log n)$ for all $n \ge 3$. -/
theorem exists_tau_le_exp_log_div_log_log :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 3 ≤ n →
      (tauFunc 2 n : ℝ) ≤ Real.exp (C₁ * Real.log n / Real.log (Real.log n)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_card_divisors_le_two_rpow_log_div_log_log zero_lt_one)
  let c : ℕ → ℝ := fun k ↦
    Real.log (k.divisors.card : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)
  let C₁ : ℝ := max (2 * Real.log 2) 1 + ∑ k ∈ Finset.Ico 3 N₀, c k
  have hc_nonneg : ∀ k ∈ Finset.Ico 3 N₀, 0 ≤ c k := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    have hlogk : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk3
    have hllk : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlogk
    have hcard1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hlogc : 0 ≤ Real.log (k.divisors.card : ℝ) := Real.log_nonneg hcard1
    exact div_nonneg (mul_nonneg hlogc hllk.le) (by linarith)
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 3 N₀, c k := Finset.sum_nonneg hc_nonneg
  refine ⟨C₁, by linarith [le_max_right (2 * Real.log 2) (1 : ℝ)], fun n hn ↦ ?_⟩
  rw [tauFunc_two_apply]
  have hlogn : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn
  by_cases hge : N₀ ≤ n
  · have hbound := hN₀ n hge
    have h2log2_le : 2 * Real.log 2 ≤ C₁ :=
      (le_max_left (2 * Real.log 2) 1).trans (le_add_of_nonneg_right hsum_nonneg)
    have hpow_eq : (2 : ℝ) ^ ((1 + 1) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
        Real.exp ((2 * Real.log 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1
      ring
    rw [hpow_eq] at hbound
    refine hbound.trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2log2_le hlogn_pos.le) hlln_pos.le
  · have hn_mem : n ∈ Finset.Ico 3 N₀ := Finset.mem_Ico.mpr ⟨hn, Nat.lt_of_not_ge hge⟩
    have hcn_le : c n ≤ C₁ := by
      have h1 : c n ≤ ∑ k ∈ Finset.Ico 3 N₀, c k :=
        Finset.single_le_sum hc_nonneg hn_mem
      linarith [le_max_right (2 * Real.log 2) (1 : ℝ)]
    have hcard_pos : (0 : ℝ) < (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hlog_le : Real.log (n.divisors.card : ℝ) ≤
        C₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      have hmul : Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          C₁ * Real.log (n : ℝ) := (div_le_iff₀ hlogn_pos).mp hcn_le
      exact (le_div_iff₀ hlln_pos).mpr hmul
    calc
      (n.divisors.card : ℝ) = Real.exp (Real.log (n.divisors.card : ℝ)) :=
        (Real.exp_log hcard_pos).symm
      _ ≤ Real.exp (C₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr hlog_le

/-- Maximal-order upper bound for $\tau_m(n)$ uniformly in $m \ge 1$ and $n \ge 3$. -/
theorem exists_tauFunc_le_exp_log_div_log_log :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (m n : ℕ), 1 ≤ m → 3 ≤ n →
      (tauFunc m n : ℝ) ≤
        Real.exp (((m - 1 : ℕ) : ℝ) * C₁ * Real.log n / Real.log (Real.log n)) := by
  obtain ⟨C₁, hC₁, htau⟩ := exists_tau_le_exp_log_div_log_log
  refine ⟨C₁, hC₁, fun m n hm hn ↦ ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [tauFunc_one, ArithmeticFunction.zeta_apply_ne (by omega : n ≠ 0)]
  · calc
      (tauFunc m n : ℝ) ≤ ((tauFunc 2 n : ℝ)) ^ (m - 1) := by
        exact_mod_cast tauFunc_le_tau_pow (by omega) (by omega)
      _ ≤ (Real.exp (C₁ * Real.log n / Real.log (Real.log n))) ^ (m - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (htau n hn) (m - 1)
      _ = Real.exp (((m - 1 : ℕ) : ℝ) * C₁ * Real.log n / Real.log (Real.log n)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

private lemma sum_Icc_tauFunc_succ (m N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, tauFunc (m + 1) n =
      ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N / d), tauFunc m e := by
  have hlhs : ∑ n ∈ Finset.Icc 1 N, tauFunc (m + 1) n =
      ∑ x ∈ (Finset.Icc 1 N).sigma (fun n ↦ n.divisorsAntidiagonal), tauFunc m x.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [tauFunc_succ, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hn0⟩
    have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hn0)
    rw [ArithmeticFunction.zeta_apply_ne hx1, one_mul]
  have hrhs : ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N / d), tauFunc m e =
      ∑ y ∈ (Finset.Icc 1 N).sigma (fun d ↦ Finset.Icc 1 (N / d)), tauFunc m y.2 := by
    rw [Finset.sum_sigma]
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2.1, x.2.2⟩) (fun y ↦ ⟨y.1 * y.2, (y.1, y.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, ⟨d, e⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    rcases hx with ⟨⟨hn1, hnN⟩, ⟨hde, _⟩⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have he_pos : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; omega)
    refine ⟨⟨hd_pos, ?_⟩, ⟨he_pos, (Nat.le_div_iff_mul_le hd_pos).mpr ?_⟩⟩
    · calc
        d = d * 1 := (mul_one d).symm
        _ ≤ d * e := Nat.mul_le_mul_left d he_pos
        _ ≤ N := by omega
    · rw [mul_comm]; omega
  · rintro ⟨d, e⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hy ⊢
    rcases hy with ⟨⟨hd1, _⟩, ⟨he1, heN⟩⟩
    have hprod_le : d * e ≤ N := by
      have h := (Nat.le_div_iff_mul_le hd1).mp heN
      rwa [mul_comm] at h
    have hprod_pos : 1 ≤ d * e := Nat.mul_pos hd1 he1
    exact ⟨⟨hprod_pos, hprod_le⟩, ⟨trivial, by omega⟩⟩
  · rintro ⟨n, ⟨d, e⟩⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
    rcases hx with ⟨_, ⟨hde, _⟩⟩
    ext <;> simp [hde]
  · rintro ⟨d, e⟩ _
    rfl
  · rintro ⟨n, ⟨d, e⟩⟩ _
    rfl

private lemma one_add_log_le_two_mul_log_two_mul {Y : ℝ} (hY : 1 ≤ Y) :
    1 + Real.log Y ≤ 2 * Real.log (2 * Y) := by
  have hYpos : 0 < Y := by linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  rw [Real.log_mul two_ne_zero hYpos.ne']
  linarith

/-- First-moment upper bound $\sum_{1 \le n \le Y} \tau_m(n) \le C\, Y (\log 2Y)^{m-1}$ for
$m \ge 1$ and $Y \ge 1$. -/
theorem exists_sum_tauFunc_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (tauFunc m n : ℝ)) ≤ C * Y * (Real.log (2 * Y)) ^ (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r with
  | zero =>
    refine ⟨1, zero_lt_one, fun Y hY ↦ ?_⟩
    simp only [zero_add, Nat.sub_self, pow_zero, mul_one, one_mul]
    calc
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (tauFunc 1 n : ℝ) = ∑ _n ∈ Finset.Icc 1 ⌊Y⌋₊, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        simp [tauFunc_one, ArithmeticFunction.zeta_apply_ne (by omega : n ≠ 0)]
      _ = (⌊Y⌋₊ : ℝ) := by simp
      _ ≤ Y := Nat.floor_le (by linarith)
  | succ r ih =>
    obtain ⟨C₀, hC₀, hbound⟩ := ih
    refine ⟨2 * C₀, by positivity, fun Y hY ↦ ?_⟩
    have hY_nonneg : 0 ≤ Y := by linarith
    have hlog2Y_nonneg : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hswitch : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (tauFunc (r + 1 + 1) n : ℝ)) =
        ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ e ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, (tauFunc (r + 1) e : ℝ) := by
      have hnat : ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tauFunc (r + 1 + 1) n =
          ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ e ∈ Finset.Icc 1 (⌊Y⌋₊ / d), tauFunc (r + 1) e :=
        sum_Icc_tauFunc_succ (r + 1) ⌊Y⌋₊
      have hcast : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (tauFunc (r + 1 + 1) n : ℝ)) =
          ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ e ∈ Finset.Icc 1 (⌊Y⌋₊ / d), (tauFunc (r + 1) e : ℝ) := by
        exact_mod_cast hnat
      rw [hcast]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Nat.floor_div_natCast]
    rw [hswitch]
    have hinner : ∀ d ∈ Finset.Icc 1 ⌊Y⌋₊,
        (∑ e ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, (tauFunc (r + 1) e : ℝ)) ≤
          C₀ * Y * (Real.log (2 * Y)) ^ r * (d : ℝ)⁻¹ := by
      intro d hd
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdY⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hd_le_Y : (d : ℝ) ≤ Y := (Nat.le_floor_iff hY_nonneg).mp hdY
      have hYd_ge : 1 ≤ Y / (d : ℝ) := (one_le_div hd_pos).mpr hd_le_Y
      have hlog_le : Real.log (2 * (Y / (d : ℝ))) ≤ Real.log (2 * Y) := by
        refine Real.log_le_log (by linarith) ?_
        have hdiv_le : Y / (d : ℝ) ≤ Y := div_le_self hY_nonneg (by exact_mod_cast hd1)
        linarith
      have hlog_nonneg : 0 ≤ Real.log (2 * (Y / (d : ℝ))) := Real.log_nonneg (by linarith)
      calc
        ∑ e ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, (tauFunc (r + 1) e : ℝ)
            ≤ C₀ * (Y / (d : ℝ)) * (Real.log (2 * (Y / (d : ℝ)))) ^ (r + 1 - 1) :=
          hbound (Y / (d : ℝ)) hYd_ge
        _ ≤ C₀ * (Y / (d : ℝ)) * (Real.log (2 * Y)) ^ r := by
          rw [Nat.add_sub_cancel]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nonneg hlog_le r) (by positivity)
        _ = C₀ * Y * (Real.log (2 * Y)) ^ r * (d : ℝ)⁻¹ := by ring
    have hharm : (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d : ℝ)⁻¹) ≤ 1 + Real.log Y := by
      have hEq : (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d : ℝ)⁻¹) = (harmonic ⌊Y⌋₊ : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [hEq]
      exact harmonic_floor_le_one_add_log Y hY
    calc
      ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ e ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, (tauFunc (r + 1) e : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, C₀ * Y * (Real.log (2 * Y)) ^ r * (d : ℝ)⁻¹ :=
        Finset.sum_le_sum hinner
      _ = C₀ * Y * (Real.log (2 * Y)) ^ r * (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (d : ℝ)⁻¹) := by
        rw [← Finset.mul_sum]
      _ ≤ C₀ * Y * (Real.log (2 * Y)) ^ r * (2 * Real.log (2 * Y)) := by
        refine mul_le_mul_of_nonneg_left (hharm.trans (one_add_log_le_two_mul_log_two_mul hY)) ?_
        positivity
      _ = 2 * C₀ * Y * (Real.log (2 * Y)) ^ (r + 1 + 1 - 1) := by
        rw [Nat.add_sub_cancel, pow_succ]
        ring

/-- Second-moment upper bound $\sum_{1 \le n \le Y} \tau_m(n)^2 \le C\, Y (\log 2Y)^{m^2 - 1}$
for $m \ge 1$ and $Y \ge 1$. -/
theorem exists_sum_tauFunc_sq_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (tauFunc m n : ℝ) ^ 2) ≤
        C * Y * (Real.log (2 * Y)) ^ (m ^ 2 - 1) := by
  obtain ⟨C, hC, hmean⟩ := exists_sum_tauFunc_le (m ^ 2) (by nlinarith)
  refine ⟨C, hC, fun Y hY ↦ ?_⟩
  calc
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (tauFunc m n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (tauFunc (m ^ 2) n : ℝ) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hsq : tauFunc m n ^ 2 ≤ tauFunc (m ^ 2) n := by
        simpa [sq] using tauFunc_mul_tauFunc_le hm hm hn1
      exact_mod_cast hsq
    _ ≤ C * Y * (Real.log (2 * Y)) ^ (m ^ 2 - 1) := hmean Y hY

/-! ### Integral-domain structure and uniqueness of convolution roots -/

/-- The Dirichlet convolution of two nonzero complex arithmetic functions is nonzero. -/
theorem arithmeticFunction_mul_ne_zero {f g : ArithmeticFunction ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 := by
  classical
  have hex_f : ∃ n : ℕ, f n ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (ArithmeticFunction.ext h)
  have hex_g : ∃ n : ℕ, g n ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (ArithmeticFunction.ext h)
  let mf := Nat.find hex_f
  let mg := Nat.find hex_g
  have hmf : f mf ≠ 0 := Nat.find_spec hex_f
  have hmg : g mg ≠ 0 := Nat.find_spec hex_g
  have hmf0 : mf ≠ 0 := fun h ↦ hmf (by simp [h])
  have hmg0 : mg ≠ 0 := fun h ↦ hmg (by simp [h])
  have heval : (f * g) (mf * mg) = f mf * g mg := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_single (mf, mg) ?_ ?_
    · intro x hx hne
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, _⟩
      by_cases hfx : f x.1 = 0
      · simp [hfx]
      · by_cases hgx : g x.2 = 0
        · simp [hgx]
        · have hle1 : mf ≤ x.1 := Nat.find_min' hex_f hfx
          have hle2 : mg ≤ x.2 := Nat.find_min' hex_g hgx
          have h1 : x.1 = mf := by
            by_contra h1ne
            have hlt : mf < x.1 := lt_of_le_of_ne hle1 (Ne.symm h1ne)
            have : mf * mg < x.1 * x.2 :=
              lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hmg0))
                (Nat.mul_le_mul_left x.1 hle2)
            omega
          have h2 : x.2 = mg := by
            by_contra h2ne
            have hlt : mg < x.2 := lt_of_le_of_ne hle2 (Ne.symm h2ne)
            have : mf * mg < x.1 * x.2 :=
              lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero hmf0))
                (Nat.mul_le_mul_right x.2 hle1)
            omega
          exact False.elim (hne (Prod.ext h1 h2))
    · intro hnot
      exact False.elim (hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hmf0 hmg0⟩))
  intro hzero
  have h0 : (f * g) (mf * mg) = 0 := by rw [hzero]; rfl
  rw [heval] at h0
  exact mul_ne_zero hmf hmg h0

/-- The ring `ArithmeticFunction ℂ` under pointwise addition and Dirichlet convolution is an
integral domain. -/
theorem arithmeticFunction_isDomain : IsDomain (ArithmeticFunction ℂ) := by
  have : Nontrivial (ArithmeticFunction ℂ) :=
    ⟨⟨1, 0, fun h ↦ (one_ne_zero (α := ℂ))
      (by simpa using congrArg (fun f : ArithmeticFunction ℂ ↦ f 1) h)⟩⟩
  have : NoZeroDivisors (ArithmeticFunction ℂ) :=
    ⟨fun {a b} hab ↦ by
      by_contra h
      push Not at h
      exact arithmeticFunction_mul_ne_zero h.1 h.2 hab⟩
  exact NoZeroDivisors.to_isDomain (ArithmeticFunction ℂ)

/-- Left cancellation in `ArithmeticFunction ℂ`: $f * g = f * g'$ and $f \ne 0$ imply $g = g'$. -/
theorem arithmeticFunction_mul_left_cancel {f g g' : ArithmeticFunction ℂ}
    (hf : f ≠ 0) (h : f * g = f * g') : g = g' := by
  have hsub : f * (g - g') = 0 := by rw [mul_sub, h, sub_self]
  by_contra hne
  exact arithmeticFunction_mul_ne_zero hf (sub_ne_zero.mpr hne) hsub

private lemma poly_X_pow_sub_one_eq_prod {b : ℕ} (hb : 1 ≤ b) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (b : ℂ))
    (Polynomial.X : Polynomial ℂ) ^ b - 1 =
      ∏ j ∈ Finset.range b, (Polynomial.X - Polynomial.C (ω ^ j)) := by
  intro ω
  have hb0 : b ≠ 0 := by omega
  have hω : IsPrimitiveRoot ω b := Complex.isPrimitiveRoot_exp b hb0
  let P : Polynomial ℂ := Polynomial.X ^ b - 1
  let Q : Polynomial ℂ := ∏ j ∈ Finset.range b, (Polynomial.X - Polynomial.C (ω ^ j))
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 hb0
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (ω ^ j)
  have hP_deg : P.natDegree = b := by
    simpa only [P, map_one] using (Polynomial.natDegree_X_pow_sub_C (n := b) (a := (1 : ℂ)))
  have hQ_deg : Q.natDegree = b := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (ω ^ j)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hcop : Set.Pairwise (Finset.range b : Set ℕ) fun i j ↦
      IsCoprime (Polynomial.X - Polynomial.C (ω ^ i)) (Polynomial.X - Polynomial.C (ω ^ j)) := by
    intro i hi j hj hij
    have hne : ω ^ i ≠ ω ^ j := fun heq ↦ hij (hω.injOn_pow hi hj heq)
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
  have hdvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime hcop fun j _ ↦ ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self]
  rcases hdvd with ⟨R, hR⟩
  have hR_ne : R ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hR
    exact hP_monic.ne_zero hR
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hR
    rw [hP_deg, Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg] at hdeg
    omega
  have hR_lead : R.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hR
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR_one : R = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    rw [Polynomial.leadingCoeff, hR_deg] at hR_lead
    rw [hR_lead, map_one]
  change P = Q
  rw [hR, hR_one, mul_one]

private lemma finset_prod_ne_zero_arith {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∏ i ∈ s, f i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro h
    exact (one_ne_zero (α := ℂ))
      (by simpa using congrArg (fun g : ArithmeticFunction ℂ ↦ g 1) h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact arithmeticFunction_mul_ne_zero (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Uniqueness of $b$-th convolution roots normalized at $1$: if $b \ge 1$, $A^{*b} = C^{*b}$,
and $A(1) = C(1) = 1$, then $A = C$. -/
theorem eq_of_pow_eq_of_apply_one_eq_one {b : ℕ} (hb : 1 ≤ b) {A C : ArithmeticFunction ℂ}
    (hpow : A ^ b = C ^ b) (hA : A 1 = 1) (hC : C 1 = 1) : A = C := by
  have hb0 : b ≠ 0 := by omega
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (b : ℂ))
  have hω : IsPrimitiveRoot ω b := Complex.isPrimitiveRoot_exp b hb0
  have hC_unit : IsUnit C :=
    ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by rw [hC]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hC_unit
  have hu_val : (u : ArithmeticFunction ℂ) = C := hu
  have hpoly := poly_X_pow_sub_one_eq_prod hb
  have haeval := congrArg (Polynomial.aeval (A * (↑u⁻¹ : ArithmeticFunction ℂ))) hpoly
  simp only [map_sub, map_one, map_prod, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
  rw [map_pow, Polynomial.aeval_X] at haeval
  have hmul : ((A * (↑u⁻¹ : ArithmeticFunction ℂ)) ^ b - 1) * C ^ b =
      (∏ j ∈ Finset.range b, (A * (↑u⁻¹ : ArithmeticFunction ℂ) -
        algebraMap ℂ (ArithmeticFunction ℂ) (ω ^ j))) * C ^ b :=
    congrArg (· * C ^ b) haeval
  have hlhs : ((A * (↑u⁻¹ : ArithmeticFunction ℂ)) ^ b - 1) * C ^ b = A ^ b - C ^ b := by
    rw [sub_mul, one_mul, ← mul_pow, mul_assoc, ← hu_val, Units.inv_mul, mul_one]
  have hrhs : (∏ j ∈ Finset.range b, (A * (↑u⁻¹ : ArithmeticFunction ℂ) -
        algebraMap ℂ (ArithmeticFunction ℂ) (ω ^ j))) * C ^ b =
      ∏ j ∈ Finset.range b, (A - ω ^ j • C) := by
    have hCb : C ^ b = ∏ _j ∈ Finset.range b, C := by simp
    rw [hCb, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sub_mul, mul_assoc, ← hu_val, Units.inv_mul, mul_one, Algebra.smul_def]
  have hzero : ∏ j ∈ Finset.range b, (A - ω ^ j • C) = 0 := by
    rw [← hrhs, ← hmul, hlhs, hpow, sub_self]
  have h0_mem : 0 ∈ Finset.range b := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase (Finset.range b) (fun j ↦ A - ω ^ j • C) h0_mem] at hzero
  simp only [pow_zero, one_smul] at hzero
  have hprod_ne : ∏ j ∈ (Finset.range b).erase 0, (A - ω ^ j • C) ≠ 0 := by
    refine finset_prod_ne_zero_arith _ _ fun j hj ↦ ?_
    rcases Finset.mem_erase.mp hj with ⟨hj0, hjb⟩
    have hj_lt : j < b := Finset.mem_range.mp hjb
    have hωj_ne : ω ^ j ≠ 1 := hω.pow_ne_one_of_pos_of_lt hj0 hj_lt
    intro hfac
    have h1 := congrArg (fun f : ArithmeticFunction ℂ ↦ f 1) hfac
    simp only [sub_apply, smul_apply, smul_eq_mul, hA, hC, mul_one, zero_apply] at h1
    exact hωj_ne (sub_eq_zero.mp h1).symm
  have hAC : A - C = 0 := by
    by_contra hne
    exact arithmeticFunction_mul_ne_zero hne hprod_ne hzero
  exact sub_eq_zero.mp hAC

end Papers.arxiv_2608_07198
