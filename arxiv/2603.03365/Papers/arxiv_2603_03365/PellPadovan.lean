module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Pell-Padovan tetranacci
   numbers and their Hadamard product with classical sequences", arXiv:2603.03365v1,
   https://arxiv.org/abs/2603.03365v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pell--Padovan Tetranacci Numbers and Their Generating Function

This module formalizes the Pell--Padovan tetranacci sequence `Papers.«arxiv-2603.03365».pellPadovan`
(`𝒫_n`) over an arbitrary semiring `R` (and its integer specializations `pellPadovan ℕ` /
`pellPadovan ℤ`), as introduced in Helmut Prodinger's note
*Pell-Padovan tetranacci numbers and their Hadamard product with classical sequences*
(`arXiv:2603.03365`), originally studied by Zerroug (2025).

We establish:
* the defining recursion `𝒫_0 = 0`, `𝒫_1 = 1`, `𝒫_2 = 1`, `𝒫_3 = 1`, and
  `𝒫_{n+4} = 𝒫_{n+2} + 2 𝒫_{n+1} + 𝒫_n`, together with initial values through `n = 11`,
  `Nat.cast` / `RingHom.map` compatibility, and the order-`4` linear recurrence
  `pellPadovanRecurrence` over commutative rings;
* the rational generating function identity
  `(1 - X ^ 2 - 2 * X ^ 3 - X ^ 4 : R⟦X⟧) * PowerSeries.mk (pellPadovan R) = X * (1 + X)`
  together with its `Units` inverse form in `R⟦X⟧`;
* the denominator polynomial factorization
  `1 - X ^ 2 - 2 * X ^ 3 - X ^ 4 = (1 - X - X ^ 2) * (1 + X + X ^ 2)`,
  which directly accounts for the `2 * pellPadovan R n = (Nat.fib (n + 1) : R) + periodic3 R n`
  decomposition linking Pell--Padovan tetranacci numbers to shifted Fibonacci numbers and a
  period-`3` oscillation `[-1, 1, 0, -1, 1, 0, ...]`.

## Main declarations

* `Papers.«arxiv-2603.03365».pellPadovan`: the Pell--Padovan tetranacci sequence over any
  `[Semiring R]`.
* `Papers.«arxiv-2603.03365».pellPadovanDenomPoly`: the order-`4` denominator polynomial
  `1 - X ^ 2 - 2 * X ^ 3 - X ^ 4` in `R[X]`.
* `Papers.«arxiv-2603.03365».pellPadovanRecurrence`: the canonical `LinearRecurrence R` of order `4`
  solved by `pellPadovan R`.
* `Papers.«arxiv-2603.03365».pellPadovanDenomPoly_mul_mk`:
  `(pellPadovanDenomPoly R : R⟦X⟧) * PowerSeries.mk (pellPadovan R) = X * (1 + X)`.
* `Papers.«arxiv-2603.03365».mk_pellPadovan_eq_mul_inv`: explicit inverse generating function
  `PowerSeries.mk (pellPadovan R) = (X * (1 + X)) * ↑((isUnit_coe_pellPadovanDenomPoly R).unit⁻¹)`.
* `Papers.«arxiv-2603.03365».pellPadovanDenomPoly_eq_mul`: factorization
  `(1 - X - X ^ 2) * (1 + X + X ^ 2) = 1 - X ^ 2 - 2 * X ^ 3 - X ^ 4`.
* `Papers.«arxiv-2603.03365».two_mul_pellPadovan_eq_fib_add_periodic3`: Fibonacci-plus-periodic
  identity `2 * pellPadovan R n = (Nat.fib (n + 1) : R) + periodic3 R n`.

## Source correspondence

* `hadamard2026.tex`, lines 102--110:
  * Definition of $\mathscr{P}_n$: `Papers.«arxiv-2603.03365».pellPadovan`,
    `pellPadovan_zero`, `pellPadovan_one`, `pellPadovan_two`, `pellPadovan_three`,
    `pellPadovan_add_four`, `pellPadovanRecurrence`.
  * Generating function $\sum_{n \ge 0} \mathscr{P}_n z^n = z(1+z)/(1-z^2-2z^3-z^4)$:
    `pellPadovanDenomPoly_mul_mk`, `mk_pellPadovan_eq_mul_inv`.
-/

@[expose] public section

open PowerSeries
open scoped Polynomial

namespace Papers.arxiv_2603_03365

/-! ### Definition and Basic Properties over Semirings -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The Pell--Padovan tetranacci sequence `(𝒫_n)_{n ∈ ℕ}` over a semiring `R`, defined by
`𝒫_0 = 0`, `𝒫_1 = 1`, `𝒫_2 = 1`, `𝒫_3 = 1`, and `𝒫_{n+4} = 𝒫_{n+2} + 2 * 𝒫_{n+1} + 𝒫_n`. -/
def pellPadovan : ℕ → R
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | n + 4 => pellPadovan (n + 2) + 2 * pellPadovan (n + 1) + pellPadovan n

/-- Explicit recursive unfolding equation for `pellPadovan`. -/
theorem pellPadovan_def (n : ℕ) :
    pellPadovan R n = match n with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | 3 => 1
      | n + 4 => pellPadovan R (n + 2) + 2 * pellPadovan R (n + 1) + pellPadovan R n := by
  rcases n with _ | _ | _ | _ | _ <;> rfl

/-- Initial value `pellPadovan R 0 = 0`. -/
@[simp, grind =] theorem pellPadovan_zero : pellPadovan R 0 = 0 := rfl

/-- Initial value `pellPadovan R 1 = 1`. -/
@[simp, grind =] theorem pellPadovan_one : pellPadovan R 1 = 1 := rfl

/-- Initial value `pellPadovan R 2 = 1`. -/
@[simp, grind =] theorem pellPadovan_two : pellPadovan R 2 = 1 := rfl

/-- Initial value `pellPadovan R 3 = 1`. -/
@[simp, grind =] theorem pellPadovan_three : pellPadovan R 3 = 1 := rfl

/-- Order-`4` linear recurrence `𝒫_{n+4} = 𝒫_{n+2} + 2 * 𝒫_{n+1} + 𝒫_n`. -/
@[simp, grind =]
theorem pellPadovan_add_four (n : ℕ) :
    pellPadovan R (n + 4) =
      pellPadovan R (n + 2) + 2 * pellPadovan R (n + 1) + pellPadovan R n :=
  rfl

/-- Concrete value `pellPadovan R 4 = 3`. -/
theorem pellPadovan_four : pellPadovan R 4 = 3 := by
  rw [show (4 : ℕ) = 0 + 4 from rfl, pellPadovan_add_four]
  norm_num

/-- Concrete value `pellPadovan R 5 = 4`. -/
theorem pellPadovan_five : pellPadovan R 5 = 4 := by
  rw [show (5 : ℕ) = 1 + 4 from rfl, pellPadovan_add_four]
  norm_num

/-- Concrete value `pellPadovan R 6 = 6`. -/
theorem pellPadovan_six : pellPadovan R 6 = 6 := by
  rw [show (6 : ℕ) = 2 + 4 from rfl, pellPadovan_add_four]
  norm_num

/-- Concrete value `pellPadovan R 7 = 11`. -/
theorem pellPadovan_seven : pellPadovan R 7 = 11 := by
  rw [show (7 : ℕ) = 3 + 4 from rfl, pellPadovan_add_four]
  norm_num

/-- Concrete value `pellPadovan R 8 = 17`. -/
theorem pellPadovan_eight : pellPadovan R 8 = 17 := by
  rw [show (8 : ℕ) = 4 + 4 from rfl, pellPadovan_add_four, pellPadovan_four, pellPadovan_five,
    pellPadovan_six]
  norm_num

/-- Concrete value `pellPadovan R 9 = 27`. -/
theorem pellPadovan_nine : pellPadovan R 9 = 27 := by
  rw [show (9 : ℕ) = 5 + 4 from rfl, pellPadovan_add_four, pellPadovan_five, pellPadovan_six,
    pellPadovan_seven]
  norm_num

/-- Concrete value `pellPadovan R 10 = 45`. -/
theorem pellPadovan_ten : pellPadovan R 10 = 45 := by
  rw [show (10 : ℕ) = 6 + 4 from rfl, pellPadovan_add_four, pellPadovan_six, pellPadovan_seven,
    pellPadovan_eight]
  norm_num

/-- Concrete value `pellPadovan R 11 = 72`. -/
theorem pellPadovan_eleven : pellPadovan R 11 = 72 := by
  rw [show (11 : ℕ) = 7 + 4 from rfl, pellPadovan_add_four, pellPadovan_seven, pellPadovan_eight,
    pellPadovan_nine]
  norm_num

end Semiring

/-- Coefficientwise four-step induction principle for `ℕ`. -/
private lemma fourStepInduction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (hstep : ∀ n, P n → P (n + 1) → P (n + 2) → P (n + 3) → P (n + 4)) (n : ℕ) : P n := by
  have hall : ∀ m : ℕ, P m ∧ P (m + 1) ∧ P (m + 2) ∧ P (m + 3) := by
    intro m
    induction m with
    | zero => exact ⟨h0, h1, h2, h3⟩
    | succ k ih => exact ⟨ih.2.1, ih.2.2.1, ih.2.2.2, hstep k ih.1 ih.2.1 ih.2.2.1 ih.2.2.2⟩
  exact (hall n).1

/-- Functoriality of `pellPadovan` under semiring homomorphisms. -/
@[simp]
theorem map_pellPadovan {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (n : ℕ) :
    φ (pellPadovan R n) = pellPadovan S n := by
  induction n using fourStepInduction with
  | h0 => simp
  | h1 => simp
  | h2 => simp
  | h3 => simp
  | hstep k ih0 ih1 ih2 _ =>
    simp only [pellPadovan_add_four, map_add, map_mul, map_ofNat, ih0, ih1, ih2]

/-- Casting natural Pell--Padovan numbers into any semiring `R` yields `pellPadovan R`. -/
@[simp]
theorem natCast_pellPadovan (R : Type*) [Semiring R] (n : ℕ) :
    (pellPadovan ℕ n : R) = pellPadovan R n :=
  map_pellPadovan (Nat.castRingHom R) n

/-! ### Linear Recurrence and Rational Generating Function -/

section CommRing

variable (R : Type*) [CommRing R]

/-- The order-`4` linear recurrence `u (n + 4) = u (n + 2) + 2 * u (n + 1) + u n` over `R`. -/
def pellPadovanRecurrence : LinearRecurrence R :=
  ⟨4, ![1, 2, 1, 0]⟩

/-- Definitional unfolding of `pellPadovanRecurrence`. -/
theorem pellPadovanRecurrence_def :
    pellPadovanRecurrence R = ⟨4, ![1, 2, 1, 0]⟩ :=
  rfl

/-- The order of `pellPadovanRecurrence R` is `4`. -/
@[simp, grind =]
theorem pellPadovanRecurrence_order : (pellPadovanRecurrence R).order = 4 :=
  rfl

/-- Unfolding `LinearRecurrence.IsSolution` for `pellPadovanRecurrence R`. -/
@[simp, grind =]
theorem isSolution_pellPadovanRecurrence_iff {u : ℕ → R} :
    (pellPadovanRecurrence R).IsSolution u ↔
      ∀ n : ℕ, u (n + 4) = u (n + 2) + 2 * u (n + 1) + u n := by
  rw [LinearRecurrence.IsSolution]
  refine forall_congr' fun n ↦ ?_
  rw [pellPadovanRecurrence_def, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, add_zero]
  constructor <;> intro h <;> linear_combination h

/-- The Pell--Padovan tetranacci sequence solves `pellPadovanRecurrence R`. -/
theorem isSolution_pellPadovan :
    (pellPadovanRecurrence R).IsSolution (pellPadovan R) :=
  (isSolution_pellPadovanRecurrence_iff R).mpr fun n ↦ pellPadovan_add_four R n

/-- Reciprocal characteristic polynomial `1 - X ^ 2 - 2 * X ^ 3 - X ^ 4` in `R[X]`. -/
noncomputable def pellPadovanDenomPoly : R[X] :=
  1 - Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4

/-- Definitional unfolding of `pellPadovanDenomPoly`. -/
theorem pellPadovanDenomPoly_def :
    pellPadovanDenomPoly R = 1 - Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4 :=
  rfl

/-- Constant coefficient of `pellPadovanDenomPoly R` is `1`. -/
@[simp, grind =]
theorem pellPadovanDenomPoly_coeff_zero : (pellPadovanDenomPoly R).coeff 0 = 1 := by
  rw [pellPadovanDenomPoly_def]
  simp [Polynomial.coeff_X_pow]

/-- `pellPadovanDenomPoly R` coincides with `(pellPadovanRecurrence R).denomPoly`. -/
theorem denomPoly_pellPadovanRecurrence :
    (pellPadovanRecurrence R).denomPoly = pellPadovanDenomPoly R := by
  rw [LinearRecurrence.denomPoly_def, pellPadovanDenomPoly_def, pellPadovanRecurrence_def,
    Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
    Fin.val_one, map_zero, Nat.reduceSub]
  have h1 : Polynomial.monomial 3 (2 : R) = 2 * Polynomial.X ^ 3 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_ofNat]
  have h2 : Polynomial.monomial (4 - (2 : Fin 4) : ℕ) (1 : R) = Polynomial.X ^ 2 := by
    rw [show (4 - (2 : Fin 4) : ℕ) = 2 from rfl, ← Polynomial.C_mul_X_pow_eq_monomial, map_one,
      one_mul]
  have h0 : Polynomial.monomial 4 (1 : R) = Polynomial.X ^ 4 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [h0, h1, h2]
  ring

/-- The characteristic polynomial of `pellPadovanRecurrence R` is
`X ^ 4 - X ^ 2 - 2 * X - 1`. -/
@[simp]
theorem charPoly_pellPadovanRecurrence :
    (pellPadovanRecurrence R).charPoly =
      Polynomial.X ^ 4 - Polynomial.X ^ 2 - 2 * Polynomial.X - 1 := by
  rw [pellPadovanRecurrence_def, LinearRecurrence.charPoly, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
    Fin.val_one, map_zero]
  have h0 : Polynomial.monomial 0 (1 : R) = 1 := by simp
  have h1 : Polynomial.monomial 1 (2 : R) = 2 * Polynomial.X := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_ofNat, pow_one]
  have h2 : Polynomial.monomial ((2 : Fin 4) : ℕ) (1 : R) = Polynomial.X ^ 2 := by
    rw [show ((2 : Fin 4) : ℕ) = 2 from rfl, ← Polynomial.C_mul_X_pow_eq_monomial, map_one,
      one_mul]
  have h4 : Polynomial.monomial 4 (1 : R) = Polynomial.X ^ 4 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [h4, h0, h1, h2]
  ring

/-- The numerator polynomial of `pellPadovan R` with respect to `pellPadovanRecurrence R` is
`X + X ^ 2 = X * (1 + X)`. -/
theorem numeratorPoly_pellPadovan :
    (pellPadovanRecurrence R).numeratorPoly (pellPadovan R) =
      Polynomial.X * (1 + Polynomial.X) := by
  refine (LinearRecurrence.eq_numeratorPoly_of_degree_lt ?_ ?_).symm
  · have hd : (Polynomial.X * (1 + Polynomial.X) : R[X]).degree ≤ (2 : ℕ) := by
      have hdx : (Polynomial.X : R[X]).degree ≤ (2 : ℕ) :=
        Polynomial.degree_X_le.trans (by decide)
      calc (Polynomial.X * (1 + Polynomial.X) : R[X]).degree
          = (Polynomial.X ^ 2 + Polynomial.X : R[X]).degree := by ring_nf
        _ ≤ max (Polynomial.X ^ 2 : R[X]).degree (Polynomial.X : R[X]).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ max (2 : WithBot ℕ) 2 := max_le (Polynomial.degree_X_pow_le 2) hdx
        _ = (2 : ℕ) := by decide
    exact hd.trans_lt (by rw [pellPadovanRecurrence_order]; exact_mod_cast (by decide : 2 < 4))
  · rw [denomPoly_pellPadovanRecurrence, pellPadovanDenomPoly_def]
    have hcoe : ((1 - Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4 : R[X]) : R⟦X⟧) =
        1 - X ^ 2 - 2 * X ^ 3 - X ^ 4 := by
      simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_mul,
        Polynomial.coe_X]
      rw [← Polynomial.C_ofNat (R := R) 2, Polynomial.coe_C]
      change 1 - X ^ 2 - C (2 : R) * X ^ 3 - X ^ 4 = 1 - X ^ 2 - 2 * X ^ 3 - X ^ 4
      rw [map_ofNat]
    have hrhs : ((Polynomial.X * (1 + Polynomial.X) : R[X]) : R⟦X⟧) = X + X ^ 2 := by
      rw [Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_add, Polynomial.coe_one,
        Polynomial.coe_X]
      ring
    rw [hcoe, hrhs]
    ext (_ | _ | _ | _ | m)
    · simp [sub_mul]
    · simp [sub_mul, mul_assoc, coeff_X_pow_mul']
    · have hc2 : coeff 2 ((1 - X ^ 2 - 2 * X ^ 3 - X ^ 4 : R⟦X⟧) * mk (pellPadovan R)) =
          coeff 2 (X + X ^ 2 : R⟦X⟧) := by
        simp [sub_mul, mul_assoc, coeff_X_pow_mul', coeff_X, coeff_X_pow]
      exact hc2
    · have hc3 : coeff 3 ((1 - X ^ 2 - 2 * X ^ 3 - X ^ 4 : R⟦X⟧) * mk (pellPadovan R)) =
          coeff 3 (X + X ^ 2 : R⟦X⟧) := by
        simp [sub_mul, mul_assoc, coeff_X_pow_mul', coeff_X, coeff_X_pow]
      exact hc3
    · have hm4 : m + 1 + 1 + 1 + 1 = m + 4 := by omega
      rw [hm4, ← hcoe, ← pellPadovanDenomPoly_def, ← denomPoly_pellPadovanRecurrence]
      have hrec : coeff (m + 4) (((pellPadovanRecurrence R).denomPoly : R⟦X⟧) *
            mk (pellPadovan R)) =
          pellPadovan R (m + 4) -
            ∑ i : Fin (pellPadovanRecurrence R).order,
              (pellPadovanRecurrence R).coeffs i * pellPadovan R (m + i) :=
        (pellPadovanRecurrence R).coeff_coe_denomPoly_mul_mk_add_order (pellPadovan R) m
      have hsol := isSolution_pellPadovan R m
      have hlhs : coeff (m + 4) (((pellPadovanRecurrence R).denomPoly : R⟦X⟧) *
            mk (pellPadovan R)) = 0 := by
        rw [hrec, sub_eq_zero]
        exact hsol
      have hxr : coeff (m + 4) (X + X ^ 2 : R⟦X⟧) = 0 := by
        rw [map_add, coeff_X, coeff_X_pow, ite_eq_right, ite_eq_right, add_zero] <;> omega
      rw [hlhs, hxr]

/-- **Generating function identity (cleared denominator).** Over any commutative ring `R`,
`(1 - X ^ 2 - 2 * X ^ 3 - X ^ 4 : R⟦X⟧) * PowerSeries.mk (pellPadovan R) = X * (1 + X)`. -/
theorem pellPadovanDenomPoly_mul_mk :
    (pellPadovanDenomPoly R : R⟦X⟧) * PowerSeries.mk (pellPadovan R) =
      (X : R⟦X⟧) * (1 + X) := by
  have h := (LinearRecurrence.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (pellPadovanRecurrence R) (pellPadovan R)).mp (isSolution_pellPadovan R)
  rw [denomPoly_pellPadovanRecurrence, numeratorPoly_pellPadovan, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] at h
  exact h

/-- `pellPadovanDenomPoly R` is a unit in `R⟦X⟧`. -/
theorem isUnit_coe_pellPadovanDenomPoly : IsUnit (pellPadovanDenomPoly R : R⟦X⟧) := by
  rw [← denomPoly_pellPadovanRecurrence]
  exact (pellPadovanRecurrence R).isUnit_coe_denomPoly

/-- **Rational generating function formula for Pell--Padovan numbers.** Over any commutative ring
`R`, `∑ n, 𝒫_n X ^ n = X * (1 + X) * (1 - X ^ 2 - 2 * X ^ 3 - X ^ 4)⁻¹` in `R⟦X⟧`. -/
theorem mk_pellPadovan_eq_mul_inv :
    PowerSeries.mk (pellPadovan R) =
      ((X : R⟦X⟧) * (1 + X)) *
        (((isUnit_coe_pellPadovanDenomPoly R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  have hmul := pellPadovanDenomPoly_mul_mk R
  have hinv : (pellPadovanDenomPoly R : R⟦X⟧) *
      (((isUnit_coe_pellPadovanDenomPoly R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
    have h := Units.mul_inv (isUnit_coe_pellPadovanDenomPoly R).unit
    rwa [IsUnit.unit_spec] at h
  calc PowerSeries.mk (pellPadovan R)
      = ((pellPadovanDenomPoly R : R⟦X⟧) *
          (((isUnit_coe_pellPadovanDenomPoly R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          PowerSeries.mk (pellPadovan R) := by
          rw [hinv, one_mul]
    _ = (((isUnit_coe_pellPadovanDenomPoly R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
          ((pellPadovanDenomPoly R : R⟦X⟧) * PowerSeries.mk (pellPadovan R)) := by ring
    _ = ((X : R⟦X⟧) * (1 + X)) *
          (((isUnit_coe_pellPadovanDenomPoly R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
          rw [hmul, mul_comm]

/-- Factorization of the Pell--Padovan denominator polynomial:
`1 - X ^ 2 - 2 * X ^ 3 - X ^ 4 = (1 - X - X ^ 2) * (1 + X + X ^ 2)`. -/
theorem pellPadovanDenomPoly_eq_mul :
    pellPadovanDenomPoly R =
      (1 - Polynomial.X - Polynomial.X ^ 2) * (1 + Polynomial.X + Polynomial.X ^ 2) := by
  rw [pellPadovanDenomPoly_def]
  ring

/-- Factorization of the Pell--Padovan characteristic polynomial:
`X ^ 4 - X ^ 2 - 2 * X - 1 = (X ^ 2 - X - 1) * (X ^ 2 + X + 1)`. -/
theorem charPoly_pellPadovanRecurrence_eq_mul :
    (pellPadovanRecurrence R).charPoly =
      (Polynomial.X ^ 2 - Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
  rw [charPoly_pellPadovanRecurrence]
  ring

/-- Period-`3` auxiliary sequence `[-1, 1, 0, -1, 1, 0, ...]` appearing in the Fibonacci
decomposition of the Pell--Padovan numbers: `2 * 𝒫_n = F_{n+1} + periodic3 R n`. -/
def periodic3 (n : ℕ) : R :=
  match n % 3 with
  | 0 => -1
  | 1 => 1
  | _ => 0

/-- Explicit unfolding equation for `periodic3`. -/
theorem periodic3_def (n : ℕ) :
    periodic3 R n = match n % 3 with | 0 => -1 | 1 => 1 | _ => 0 :=
  rfl

/-- `periodic3 R` has period `3`. -/
@[simp, grind =]
theorem periodic3_add_three (n : ℕ) : periodic3 R (n + 3) = periodic3 R n := by
  simp only [periodic3_def, Nat.add_mod_right]

/-- Sum of three consecutive terms vanishes for `periodic3 R`. -/
theorem periodic3_sum_three (n : ℕ) :
    periodic3 R (n + 2) + periodic3 R (n + 1) + periodic3 R n = 0 := by
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h | h | h
  · have h1 : (n + 1) % 3 = 1 := by omega
    have h2 : (n + 2) % 3 = 2 := by omega
    simp only [periodic3_def, h, h1, h2]
    norm_num
  · have h1 : (n + 1) % 3 = 2 := by omega
    have h2 : (n + 2) % 3 = 0 := by omega
    simp only [periodic3_def, h, h1, h2]
    norm_num
  · have h1 : (n + 1) % 3 = 0 := by omega
    have h2 : (n + 2) % 3 = 1 := by omega
    simp only [periodic3_def, h, h1, h2]
    norm_num

/-- **Fibonacci decomposition of Pell--Padovan numbers.** Over any commutative ring `R`,
`2 * 𝒫_n = F_{n + 1} + periodic3 R n` for all `n : ℕ`. -/
theorem two_mul_pellPadovan_eq_fib_add_periodic3 (n : ℕ) :
    2 * pellPadovan R n = (Nat.fib (n + 1) : R) + periodic3 R n := by
  have h1 : ∀ k, (Nat.fib (k + 1) : R) + periodic3 R k = 2 * pellPadovan R k := by
    intro k
    induction k using fourStepInduction with
    | h0 =>
      have hf1 : Nat.fib 1 = 1 := by decide
      rw [zero_add, hf1, periodic3_def, pellPadovan_zero]
      norm_num
    | h1 =>
      have hf2 : Nat.fib 2 = 1 := by decide
      rw [show (1 : ℕ) + 1 = 2 from rfl, hf2, periodic3_def, pellPadovan_one]
      norm_num
    | h2 =>
      have hf3 : Nat.fib 3 = 2 := by decide
      rw [show (2 : ℕ) + 1 = 3 from rfl, hf3, periodic3_def, pellPadovan_two]
      norm_num
    | h3 =>
      have hf4 : Nat.fib 4 = 3 := by decide
      rw [show (3 : ℕ) + 1 = 4 from rfl, hf4, periodic3_def, pellPadovan_three]
      norm_num
    | hstep m ih0 ih1 ih2 ih3 =>
      have hp : periodic3 R (m + 4) = periodic3 R (m + 1) := periodic3_add_three R (m + 1)
      have hp2 : periodic3 R (m + 2) + periodic3 R (m + 1) + periodic3 R m = 0 :=
        periodic3_sum_three R m
      have hfib3 : Nat.fib (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 1) := by
        rw [show m + 3 = (m + 1) + 2 from rfl, Nat.fib_add_two]
        ring
      have hfib4 : Nat.fib (m + 4) = Nat.fib (m + 3) + Nat.fib (m + 2) := by
        rw [show m + 4 = (m + 2) + 2 from rfl, Nat.fib_add_two]
        ring
      have hfib5 : Nat.fib (m + 5) = Nat.fib (m + 4) + Nat.fib (m + 3) := by
        rw [show m + 5 = (m + 3) + 2 from rfl, Nat.fib_add_two]
        ring
      have hfib34 : Nat.fib (m + 5) =
          Nat.fib (m + 3) + 2 * Nat.fib (m + 2) + Nat.fib (m + 1) := by
        omega
      rw [pellPadovan_add_four, show m + 4 + 1 = m + 5 from rfl, hfib34, hp]
      push_cast
      have h21 : m + 1 + 1 = m + 2 := rfl
      have h22 : m + 2 + 1 = m + 3 := rfl
      rw [h21] at ih1
      rw [h22] at ih2
      clear ih3
      linear_combination ih2 + 2 * ih1 + ih0 - hp2
  exact (h1 n).symm

end CommRing

end Papers.arxiv_2603_03365
