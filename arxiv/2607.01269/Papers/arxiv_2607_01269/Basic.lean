module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray, "On
   Mersenne-Bernoulli and Mersenne-Euler polynomials", arXiv:2607.01269 (v1),
   https://arxiv.org/abs/2607.01269. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Foundations of $M$-Calculus: Mersenne Factorials, $M$-Binomials, and $M$-Exponentials

This module formalizes the foundational $M$-calculus identities of Section 1 of
Artatrana Suna and Prasanta Kumar Ray, *On Mersenne-Bernoulli and Mersenne-Euler polynomials*
(`arXiv:2607.01269v1`). Connecting the Mersenne sequence $M_n = 2^n - 1$ (`mersenne n`) to the
$q$-analogue calculus at $q = 2$ (`QAnalogue`), we develop the Mersenne factorial $M_n!$,
Mersenne binomial coefficients $\binom{n}{k}_M$, the $M$-binomial power $(x +_M y)^n$,
umbral $M$-polynomial evaluation, and the formal $M$-exponential power series $e_M^{xt}$.

## Main declarations

- `mersenne_eq_qInt_two`, `mersenne_two_step`: bridge from `mersenne n` to `QAnalogue.qInt 2 n`
  and the second-order linear recurrence $M_{n+2} + 2 M_n = 3 M_{n+1}$
- `mersenneFactorial`, `mersenneFactorial_pos`: the Mersenne factorial $M_n! = [n]_2!$
- `mersenneBinom`, `mersenneBinom_mul_factorial`, `mersenneBinom_succ_succ`,
  `mersenneBinom_three_term`: Mersenne binomial coefficients $\binom{n}{k}_M = \binom{n}{k}_2$,
  their factorial formula, $M$-Pascal recurrence, and three-term identity
- `mBinomPow`, `mBinomPow_comm`, `evalMBinom`: the $M$-binomial power
  $(x +_M y)^n = \sum_{k=0}^n \binom{n}{k}_M x^k y^{n-k}$ and umbral $M$-evaluation of polynomials
- `mersenneExp`, `mersenneExp_mul_mersenneExp`, `coeff_mul_mersenne_egf`: formal $M$-exponential
  series $e_M^{xt} = \sum_{n=0}^\infty x^n \frac{t^n}{M_n!}$ and $M$-EGF convolution

## Source correspondence

- `Bernoulli_Mersenne.tex`, Section 1 (lines 76–103):
  - Two-term recurrence $M_{n+2} = 3 M_{n+1} - 2 M_n$: `mersenne_two_step`
  - Mersenne factorial $M_n!$: `mersenneFactorial`, `mersenneFactorial_pos`
  - Mersenne binomial coefficients $\binom{n}{k}_M$, Eq. `(3)` (line 89), and
    Eq. `(4)` (line 93): `mersenneBinom`, `mersenneBinom_sub_self`,
    `mersenneBinom_succ_succ`, `mersenneBinom_three_term`
  - $M$-binomial power $(x +_M y)^n$: `mBinomPow`, `mBinomPow_comm`, `evalMBinom`
  - $M$-exponential Eq. `(5)` (`e^{xt}_M`) and product law: `mersenneExp`,
    `mersenneExp_mul_mersenneExp`, `coeff_mul_mersenne_egf`

## Formalization notes

None in the statements formalized here (Section 1 line 84 writes `$M_n = M_n M_{n-1}!$` as a
typographical omission of `!` on the left-hand side; the intended recurrence $M_n! = M_n M_{n-1}!$
is formalized as `mersenneFactorial_succ`).
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2607_01269

/-! ### Mersenne numbers and $q = 2$ integer bridge -/

/-- The $n$-th Mersenne number $M_n = 2^n - 1$ equals the $q$-integer $[n]_2$ in `ℕ`. -/
theorem mersenne_eq_qInt_two (n : ℕ) : mersenne n = QAnalogue.qInt (2 : ℕ) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mersenne_succ, QAnalogue.qInt_succ', ih]
    ring

/-- Casting `mersenne n` into any semiring `A` agrees with `QAnalogue.qInt (2 : A) n`. -/
theorem natCast_mersenne_eq_qInt {A : Type*} [Semiring A] (n : ℕ) :
    (mersenne n : A) = QAnalogue.qInt (2 : A) n := by
  rw [mersenne_eq_qInt_two]
  simpa using QAnalogue.map_qInt (Nat.castRingHom A) (2 : ℕ) n

/-- Second-order linear recurrence $M_{n+2} + 2 M_n = 3 M_{n+1}$ (corresponding to
$M_{n+2} = 3 M_{n+1} - 2 M_n$ with $M_0 = 0, M_1 = 1$). -/
theorem mersenne_two_step (n : ℕ) :
    mersenne (n + 2) + 2 * mersenne n = 3 * mersenne (n + 1) := by
  rw [mersenne_succ (n + 1), mersenne_succ n]
  ring

/-! ### Mersenne factorial $M_n!$ -/

/-- The Mersenne factorial $M_n! = \prod_{i=1}^n M_i$, defined as
`QAnalogue.qFactorial (2 : ℕ) n`. -/
def mersenneFactorial (n : ℕ) : ℕ :=
  QAnalogue.qFactorial (2 : ℕ) n

/-- Definitional unfolding of `mersenneFactorial`. -/
theorem mersenneFactorial_def (n : ℕ) : mersenneFactorial n = QAnalogue.qFactorial (2 : ℕ) n := by
  unfold mersenneFactorial
  rfl

@[simp, grind =]
theorem mersenneFactorial_zero : mersenneFactorial 0 = 1 := by
  unfold mersenneFactorial
  rfl

@[simp, grind =]
theorem mersenneFactorial_one : mersenneFactorial 1 = 1 := by
  rw [mersenneFactorial_def, QAnalogue.qFactorial_one_right (2 : ℕ)]

/-- Step recurrence $M_{n+1}! = M_n! \cdot M_{n+1}$. -/
@[grind =]
theorem mersenneFactorial_succ (n : ℕ) :
    mersenneFactorial (n + 1) = mersenneFactorial n * mersenne (n + 1) := by
  rw [mersenneFactorial_def, QAnalogue.qFactorial_succ, ← mersenne_eq_qInt_two]
  rfl

/-- Every Mersenne factorial $M_n!$ is strictly positive. -/
theorem mersenneFactorial_pos (n : ℕ) : 0 < mersenneFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mersenneFactorial_succ]
    exact Nat.mul_pos ih (mersenne_pos.mpr (Nat.succ_pos n))

/-- Every Mersenne factorial is nonzero. -/
theorem mersenneFactorial_ne_zero (n : ℕ) : mersenneFactorial n ≠ 0 :=
  (mersenneFactorial_pos n).ne'

/-- Casting `mersenneFactorial n` into any semiring `A` gives `QAnalogue.qFactorial (2 : A) n`. -/
theorem natCast_mersenneFactorial_eq_qFactorial {A : Type*} [Semiring A] (n : ℕ) :
    (mersenneFactorial n : A) = QAnalogue.qFactorial (2 : A) n := by
  rw [mersenneFactorial_def]
  simpa using QAnalogue.map_qFactorial (Nat.castRingHom A) (2 : ℕ) n

/-! ### Mersenne binomial coefficients $\binom{n}{k}_M$ -/

/-- The Mersenne binomial coefficient $\binom{n}{k}_M = \binom{n}{k}_2 \in \mathbb{N}$. -/
def mersenneBinom (n k : ℕ) : ℕ :=
  QAnalogue.qBinom (2 : ℕ) n k

/-- Definitional unfolding of `mersenneBinom`. -/
theorem mersenneBinom_def (n k : ℕ) : mersenneBinom n k = QAnalogue.qBinom (2 : ℕ) n k := by
  unfold mersenneBinom
  rfl

@[simp, grind =]
theorem mersenneBinom_zero_right (n : ℕ) : mersenneBinom n 0 = 1 :=
  QAnalogue.qBinom_zero_right (2 : ℕ) n

@[simp, grind =]
theorem mersenneBinom_zero_left_succ (k : ℕ) : mersenneBinom 0 (k + 1) = 0 :=
  QAnalogue.qBinom_zero_left_succ (2 : ℕ) k

@[simp, grind =]
theorem mersenneBinom_self (n : ℕ) : mersenneBinom n n = 1 :=
  QAnalogue.qBinom_self (2 : ℕ) n

@[simp, grind =]
theorem mersenneBinom_one_right (n : ℕ) : mersenneBinom n 1 = mersenne n := by
  rw [mersenneBinom_def, QAnalogue.qBinom_one_right, mersenne_eq_qInt_two]

/-- Vanishing $\binom{n}{k}_M = 0$ for $k > n$. -/
theorem mersenneBinom_eq_zero_of_lt {n k : ℕ} (h : n < k) : mersenneBinom n k = 0 :=
  QAnalogue.qBinom_eq_zero_of_lt (2 : ℕ) h

/-- Symmetry $\binom{n}{n - k}_M = \binom{n}{k}_M$ for $k \le n$. -/
theorem mersenneBinom_sub_self {n k : ℕ} (h : k ≤ n) :
    mersenneBinom n (n - k) = mersenneBinom n k :=
  QAnalogue.qBinom_sub_self (2 : ℕ) h

/-- Factorial identity $\binom{n}{k}_M M_k! M_{n-k}! = M_n!$ for $k \le n$. -/
theorem mersenneBinom_mul_factorial {n k : ℕ} (h : k ≤ n) :
    mersenneBinom n k * (mersenneFactorial k * mersenneFactorial (n - k)) =
      mersenneFactorial n :=
  QAnalogue.qBinom_mul_qFactorial (2 : ℕ) h

/-- Rational division formula $\binom{n}{k}_M = \frac{M_n!}{M_k! M_{n-k}!}$ for $k \le n$. -/
theorem natCast_mersenneBinom_eq_div {R : Type*} [Field R] [CharZero R] {n k : ℕ} (h : k ≤ n) :
    (mersenneBinom n k : R) =
      (mersenneFactorial n : R) /
        ((mersenneFactorial k : R) * (mersenneFactorial (n - k) : R)) := by
  have hk : (mersenneFactorial k : R) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero k)
  have hnk : (mersenneFactorial (n - k) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero (n - k))
  rw [eq_div_iff (mul_ne_zero hk hnk)]
  exact_mod_cast mersenneBinom_mul_factorial h

/-- $M$-Pascal recurrence (Eq. `(3)`, line 89):
$\binom{n+1}{k+1}_M = 2^{k+1} \binom{n}{k+1}_M + \binom{n}{k}_M$. -/
theorem mersenneBinom_succ_succ (n k : ℕ) :
    mersenneBinom (n + 1) (k + 1) =
      2 ^ (k + 1) * mersenneBinom n (k + 1) + mersenneBinom n k :=
  QAnalogue.qBinom_succ_succ (2 : ℕ) n k

/-- Variant $M$-Pascal recurrence
$\binom{n+1}{k+1}_M = \binom{n}{k+1}_M + 2^{n-k} \binom{n}{k}_M$. -/
theorem mersenneBinom_succ_succ' (n k : ℕ) :
    mersenneBinom (n + 1) (k + 1) =
      mersenneBinom n (k + 1) + 2 ^ (n - k) * mersenneBinom n k :=
  QAnalogue.qBinom_succ_succ' (2 : ℕ) n k

/-- Three-term $M$-binomial identity (Eq. `(4)`, line 93, in 0-indexed form):
for $j \le k \le i$, $\binom{i}{k}_M \binom{k}{j}_M = \binom{i}{j}_M \binom{i - j}{k - j}_M$. -/
theorem mersenneBinom_three_term {i j k : ℕ} (hjk : j ≤ k) (hki : k ≤ i) :
    mersenneBinom i k * mersenneBinom k j = mersenneBinom i j * mersenneBinom (i - j) (k - j) := by
  have hji : j ≤ i := le_trans hjk hki
  have hkj_ij : k - j ≤ i - j := Nat.sub_le_sub_right hki j
  have hsub : i - j - (k - j) = i - k := by omega
  have hpos : 0 < mersenneFactorial j * mersenneFactorial (k - j) * mersenneFactorial (i - k) :=
    mul_pos (mul_pos (mersenneFactorial_pos j) (mersenneFactorial_pos (k - j)))
      (mersenneFactorial_pos (i - k))
  exact (Nat.mul_left_inj hpos.ne').mp <| by
    calc
      mersenneBinom i k * mersenneBinom k j *
          (mersenneFactorial j * mersenneFactorial (k - j) * mersenneFactorial (i - k))
        = (mersenneBinom k j * (mersenneFactorial j * mersenneFactorial (k - j))) *
            mersenneBinom i k * mersenneFactorial (i - k) := by ring
      _ = mersenneFactorial k * mersenneBinom i k * mersenneFactorial (i - k) := by
            rw [mersenneBinom_mul_factorial hjk]
      _ = mersenneBinom i k * (mersenneFactorial k * mersenneFactorial (i - k)) := by ring
      _ = mersenneFactorial i := mersenneBinom_mul_factorial hki
      _ = mersenneBinom i j * (mersenneFactorial j * mersenneFactorial (i - j)) :=
            (mersenneBinom_mul_factorial hji).symm
      _ = mersenneBinom i j *
            (mersenneFactorial j *
              (mersenneBinom (i - j) (k - j) *
                (mersenneFactorial (k - j) * mersenneFactorial (i - j - (k - j))))) := by
            rw [mersenneBinom_mul_factorial hkj_ij]
      _ = mersenneBinom i j * mersenneBinom (i - j) (k - j) *
            (mersenneFactorial j * mersenneFactorial (k - j) * mersenneFactorial (i - k)) := by
            rw [hsub]; ring

/-- Casting `mersenneBinom n k` into any semiring `A` gives `QAnalogue.qBinom (2 : A) n k`. -/
theorem natCast_mersenneBinom_eq_qBinom {A : Type*} [Semiring A] (n k : ℕ) :
    (mersenneBinom n k : A) = QAnalogue.qBinom (2 : A) n k := by
  rw [mersenneBinom_def]
  simpa using QAnalogue.map_qBinom (Nat.castRingHom A) (2 : ℕ) n k

/-! ### $M$-binomial powers $(x +_M y)^n$ and umbral evaluation -/

section MBinomPow

variable {R : Type*} [CommSemiring R]

/-- The $n$-th $M$-binomial power $(x +_M y)^n = \sum_{k=0}^n \binom{n}{k}_M x^k y^{n-k}$ in any
commutative semiring `R`. -/
def mBinomPow (n : ℕ) (x y : R) : R :=
  ∑ k ∈ range (n + 1), (mersenneBinom n k : R) * x ^ k * y ^ (n - k)

/-- Definitional unfolding of `mBinomPow`. -/
theorem mBinomPow_def (n : ℕ) (x y : R) :
    mBinomPow n x y = ∑ k ∈ range (n + 1), (mersenneBinom n k : R) * x ^ k * y ^ (n - k) := by
  unfold mBinomPow
  rfl

@[simp, grind =]
theorem mBinomPow_zero (x y : R) : mBinomPow 0 x y = 1 := by
  simp [mBinomPow_def]

@[simp, grind =]
theorem mBinomPow_one (x y : R) : mBinomPow 1 x y = x + y := by
  rw [mBinomPow_def, sum_range_succ, sum_range_one]
  simp [add_comm]

/-- Symmetry $(x +_M y)^n = (y +_M x)^n$. -/
theorem mBinomPow_comm (n : ℕ) (x y : R) : mBinomPow n x y = mBinomPow n y x := by
  rw [mBinomPow_def, mBinomPow_def, ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.add_succ_sub_one, add_zero, mersenneBinom_sub_self hkn, Nat.sub_sub_self hkn]
  ring

@[simp, grind =]
theorem mBinomPow_zero_left (n : ℕ) (y : R) : mBinomPow n 0 y = y ^ n := by
  rw [mBinomPow_def, sum_range_succ']
  simp

@[simp, grind =]
theorem mBinomPow_zero_right (n : ℕ) (x : R) : mBinomPow n x 0 = x ^ n := by
  rw [mBinomPow_comm, mBinomPow_zero_left]

/-- Umbral $M$-evaluation $P(x +_M y) = \sum_{i=0}^{\deg P} c_i (x +_M y)^i$ of a polynomial
$P(X) = \sum_i c_i X^i \in R[X]$. -/
noncomputable def evalMBinom (P : Polynomial R) (x y : R) : R :=
  P.sum fun i c ↦ c * mBinomPow i x y

/-- Definitional unfolding of `evalMBinom`. -/
theorem evalMBinom_def (P : Polynomial R) (x y : R) :
    evalMBinom P x y = P.sum fun i c ↦ c * mBinomPow i x y := by
  unfold evalMBinom
  rfl

@[simp, grind =]
theorem evalMBinom_zero (x y : R) : evalMBinom (0 : Polynomial R) x y = 0 := by
  simp [evalMBinom_def]

@[simp, grind =]
theorem evalMBinom_add (P Q : Polynomial R) (x y : R) :
    evalMBinom (P + Q) x y = evalMBinom P x y + evalMBinom Q x y := by
  simp only [evalMBinom_def]
  exact Polynomial.sum_add_index P Q _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

@[simp, grind =]
theorem evalMBinom_smul (a : R) (P : Polynomial R) (x y : R) :
    evalMBinom (a • P) x y = a * evalMBinom P x y := by
  rw [evalMBinom_def, Polynomial.sum_smul_index' _ _ _ (fun _ ↦ by simp), evalMBinom_def,
    Polynomial.sum, Polynomial.sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_assoc]

@[simp, grind =]
theorem evalMBinom_monomial (n : ℕ) (c x y : R) :
    evalMBinom (Polynomial.monomial n c) x y = c * mBinomPow n x y := by
  simp [evalMBinom_def, Polynomial.sum_monomial_index]

@[simp, grind =]
theorem evalMBinom_X_pow (n : ℕ) (x y : R) :
    evalMBinom (Polynomial.X ^ n : Polynomial R) x y = mBinomPow n x y := by
  rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_pow, one_pow, one_mul,
    evalMBinom_monomial, one_mul]

/-- Left specialization $P(0 +_M y) = P(y)$. -/
@[simp, grind =]
theorem evalMBinom_zero_left (P : Polynomial R) (y : R) :
    evalMBinom P 0 y = P.eval y := by
  rw [evalMBinom_def, Polynomial.eval_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp

/-- Right specialization $P(x +_M 0) = P(x)$. -/
@[simp, grind =]
theorem evalMBinom_zero_right (P : Polynomial R) (x : R) :
    evalMBinom P x 0 = P.eval x := by
  rw [evalMBinom_def, Polynomial.eval_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp

end MBinomPow

/-! ### Formal $M$-exponential power series $e_M^{xt}$ -/

section MersenneExp

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal $M$-exponential power series
$e_M^{xt} = \sum_{n=0}^\infty x^n \frac{t^n}{M_n!} \in R\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra `R`. -/
def mersenneExp (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ x ^ n * algebraMap ℚ R (1 / (mersenneFactorial n : ℚ))

/-- Definitional unfolding of `mersenneExp`. -/
theorem mersenneExp_def (x : R) :
    mersenneExp x =
      PowerSeries.mk fun n ↦ x ^ n * algebraMap ℚ R (1 / (mersenneFactorial n : ℚ)) := by
  unfold mersenneExp
  rfl

@[simp, grind =]
theorem coeff_mersenneExp (x : R) (n : ℕ) :
    PowerSeries.coeff n (mersenneExp x) =
      x ^ n * algebraMap ℚ R (1 / (mersenneFactorial n : ℚ)) := by
  rw [mersenneExp_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_mersenneExp (x : R) :
    PowerSeries.constantCoeff (mersenneExp x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mersenneExp]
  simp

@[simp, grind =]
theorem mersenneExp_zero : mersenneExp (0 : R) = 1 := by
  ext (_ | n) <;> simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `mersenneExp`. -/
@[simp]
theorem map_mersenneExp {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (x : R) :
    PowerSeries.map f (mersenneExp x) = mersenneExp (f x) := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- General $M$-EGF convolution formula (Section 1, line 102): for two formal series
$A(t) = \sum_{n=0}^\infty a_n \frac{t^n}{M_n!}$ and $B(t) = \sum_{n=0}^\infty b_n \frac{t^n}{M_n!}$,
the $n$-th coefficient of $A(t) B(t)$ equals
$\frac{1}{M_n!} \sum_{k=0}^n \binom{n}{k}_M a_k b_{n-k}$. -/
theorem coeff_mul_mersenne_egf (a b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk fun k ↦ a k * algebraMap ℚ R (1 / (mersenneFactorial k : ℚ))) *
         (PowerSeries.mk fun k ↦ b k * algebraMap ℚ R (1 / (mersenneFactorial k : ℚ)))) =
      (∑ k ∈ range (n + 1), (mersenneBinom n k : R) * a k * b (n - k)) *
        algebraMap ℚ R (1 / (mersenneFactorial n : ℚ)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [PowerSeries.coeff_mk]
  have hrat :
      (1 / (mersenneFactorial k : ℚ)) * (1 / (mersenneFactorial (n - k) : ℚ)) =
        (mersenneBinom n k : ℚ) * (1 / (mersenneFactorial n : ℚ)) := by
    have hk0 : (mersenneFactorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero k)
    have hnk0 : (mersenneFactorial (n - k) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero (n - k))
    have hn0 : (mersenneFactorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mersenneFactorial_ne_zero n)
    have hfac : (mersenneBinom n k : ℚ) *
        ((mersenneFactorial k : ℚ) * (mersenneFactorial (n - k) : ℚ)) =
        (mersenneFactorial n : ℚ) := by
      exact_mod_cast mersenneBinom_mul_factorial hkn
    field_simp
    linarith
  calc
    a k * algebraMap ℚ R (1 / (mersenneFactorial k : ℚ)) *
        (b (n - k) * algebraMap ℚ R (1 / (mersenneFactorial (n - k) : ℚ)))
        = a k * b (n - k) *
            algebraMap ℚ R
              ((1 / (mersenneFactorial k : ℚ)) * (1 / (mersenneFactorial (n - k) : ℚ))) := by
            rw [map_mul]; ring
    _ = a k * b (n - k) *
          algebraMap ℚ R ((mersenneBinom n k : ℚ) * (1 / (mersenneFactorial n : ℚ))) := by
          rw [hrat]
    _ = (mersenneBinom n k : R) * a k * b (n - k) *
          algebraMap ℚ R (1 / (mersenneFactorial n : ℚ)) := by
          rw [map_mul, map_natCast]; ring

/-- Fundamental addition identity
$e_M^{xt} e_M^{yt} = \sum_{n=0}^\infty (x +_M y)^n \frac{t^n}{M_n!}$ (Section 1, line 102). -/
theorem mersenneExp_mul_mersenneExp (x y : R) :
    mersenneExp x * mersenneExp y =
      PowerSeries.mk fun n ↦ mBinomPow n x y * algebraMap ℚ R (1 / (mersenneFactorial n : ℚ)) := by
  ext n
  rw [mersenneExp_def, mersenneExp_def, coeff_mul_mersenne_egf, PowerSeries.coeff_mk, mBinomPow_def]

end MersenneExp

end Papers.arxiv_2607_01269
