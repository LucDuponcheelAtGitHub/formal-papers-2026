module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "The generating function
   of A348410 in OEIS using the diagonal method and another sequence (A001008) from OEIS",
   arXiv:2605.21255, https://arxiv.org/abs/2605.21255. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Generating Function Carriers for OEIS Sequence A348410

This module defines the formal power series, bivariate generating function, kernel polynomials,
and small formal root series underlying Helmut Prodinger's diagonalization derivation of the
generating function of OEIS sequence A348410 (`arXiv:2605.21255`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_21255.baseFactor`, `Papers.arxiv_2605_21255.bivariateCoeff`,
  `Papers.arxiv_2605_21255.a348410`, `Papers.arxiv_2605_21255.a348410Series`:
  the base factor $(1 - X)^{-1}(1 - X^2)^{-1}$, the bivariate coefficient array $f_{m,n}$,
  the diagonal sequence $a_n = [x^n](1 - x)^{-n}(1 - x^2)^{-n}$ (with its finite binomial-sum
  formula, strict positivity, and initial values $1, 1, 5, 19, 85, 376, 1715, 7890$), and its
  ordinary generating series $g(z) = \sum_{n \ge 0} a_n z^n$.
- `Papers.arxiv_2605_21255.bivariateSeries`,
  `Papers.arxiv_2605_21255.bivariateSeries_denom_mul_eq`,
  `Papers.arxiv_2605_21255.bivariateSeries_eq_div`:
  the bivariate generating series $F(x, y) = \sum_{m, n \ge 0} f_{m,n} x^m y^n$ and its rational
  closed form $\frac{(1 + x)(1 - x)^2}{1 - x - x^2 + x^3 - y}$.
- `Papers.arxiv_2605_21255.kernelNumerPoly`, `Papers.arxiv_2605_21255.kernelDenomPoly`,
  `Papers.arxiv_2605_21255.derivative_kernelDenomPoly`:
  the numerator and denominator polynomials in $t$ of the diagonalization kernel
  $\frac{1}{t} F(z t, t^{-1})$ and the factored $t$-derivative of the quartic denominator.
- `Papers.arxiv_2605_21255.smallRootSeries`,
  `Papers.arxiv_2605_21255.smallRootSeries_quartic_eq`,
  `Papers.arxiv_2605_21255.eq_smallRootSeries_iff`,
  `Papers.arxiv_2605_21255.existsUnique_smallRootSeries`:
  the unique formal power series root $s_4(z) \in R\llbracket X \rrbracket$ of
  $-1 + s - z s^2 - z^2 s^3 + z^3 s^4 = 0$ and its initial coefficients
  $1, 1, 3, 9, 32, 119, 466, 1881$.

## Source correspondence

Compiled source `A348410.tex` (`arXiv:2605.21255`):
- Lines 108–116 & 166 (definition of $a_n$, generating series $g(z)$, and initial coefficients):
  `baseFactor`, `bivariateCoeff`, `a348410`, `cast_a348410_field`, `a348410_eq_sum_choose`,
  `a348410_pos`, `a348410_zero`..`a348410_seven`, `a348410Series`,
  `coeff_zero_a348410Series`..`coeff_seven_a348410Series`.
- Lines 124–130 (bivariate generating function $F(x, y)$ and diagonal extraction):
  `bivariateSeries`, `bivariateCoeff_diag`, `coeff_bivariateSeries_diag`,
  `bivariateSeries_denom_mul_eq`, `bivariateSeries_eq_div`.
- Lines 135, 150, 161–163 (substituted rational kernel, unique bounded root $s_4(z)$, and
  denominator derivative factorization):
  `kernelNumerPoly`, `kernelDenomPoly`, `derivative_kernelDenomPoly`,
  `aeval_derivative_kernelDenomPoly`, `smallRootSeries`, `smallRootSeries_quartic_eq`,
  `eq_smallRootSeries_iff`, `existsUnique_smallRootSeries`,
  `coeff_zero_smallRootSeries`..`coeff_seven_smallRootSeries`.
-/

public section

namespace Papers.arxiv_2605_21255

open PowerSeries

/-! ### 1. Sequence A348410 and its ordinary generating series -/

/-- The base formal power series factor $(1 - X)^{-1} (1 - X^2)^{-1} \in R\llbracket X \rrbracket$
over a commutative ring $R$. -/
noncomputable def baseFactor (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (1 - X) 1 * PowerSeries.invOfUnit (1 - X ^ 2) 1

/-- Explicit unfolding formula for `baseFactor`. -/
theorem baseFactor_def (R : Type*) [CommRing R] :
    baseFactor R = PowerSeries.invOfUnit (1 - X) 1 * PowerSeries.invOfUnit (1 - X ^ 2) 1 := by
  rfl

/-- The constant coefficient of `baseFactor R` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_baseFactor (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (baseFactor R) = 1 := by
  simp [baseFactor]

/-- Multiplying `(1 - X) * (1 - X ^ 2)` by `baseFactor R` yields `1`. -/
theorem one_sub_X_mul_one_sub_X_sq_mul_baseFactor (R : Type*) [CommRing R] :
    ((1 - X) * (1 - X ^ 2) : R⟦X⟧) * baseFactor R = 1 := by
  have h1 : (1 - X : R⟦X⟧) * PowerSeries.invOfUnit (1 - X) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 - X) 1 (by simp)
  have h2 : (1 - X ^ 2 : R⟦X⟧) * PowerSeries.invOfUnit (1 - X ^ 2) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 - X ^ 2) 1 (by simp [pow_two])
  calc
    ((1 - X) * (1 - X ^ 2) : R⟦X⟧) * baseFactor R
      = ((1 - X) * PowerSeries.invOfUnit (1 - X) 1) *
          ((1 - X ^ 2) * PowerSeries.invOfUnit (1 - X ^ 2) 1) := by
        rw [baseFactor_def]; ring
    _ = 1 := by rw [h1, h2, mul_one]

/-- Multiplying `(1 + X) * (1 - X) ^ 2` by `baseFactor R` yields `1`. -/
theorem one_add_X_mul_one_sub_X_pow_two_mul_baseFactor (R : Type*) [CommRing R] :
    ((1 + X) * (1 - X) ^ 2 : R⟦X⟧) * baseFactor R = 1 := by
  have hfac : ((1 + X) * (1 - X) ^ 2 : R⟦X⟧) = (1 - X) * (1 - X ^ 2) := by ring
  rw [hfac, one_sub_X_mul_one_sub_X_sq_mul_baseFactor]

/-- Multiplying `1 - X - X ^ 2 + X ^ 3` by `baseFactor R` yields `1`. -/
theorem one_sub_X_sub_X_sq_add_X_cube_mul_baseFactor (R : Type*) [CommRing R] :
    (1 - X - X ^ 2 + X ^ 3 : R⟦X⟧) * baseFactor R = 1 := by
  have hfac : (1 - X - X ^ 2 + X ^ 3 : R⟦X⟧) = (1 - X) * (1 - X ^ 2) := by ring
  rw [hfac, one_sub_X_mul_one_sub_X_sq_mul_baseFactor]

/-- Applying any ring homomorphism to coefficients sends `baseFactor R` to `baseFactor S`. -/
@[simp]
theorem map_baseFactor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (baseFactor R).map f = baseFactor S := by
  have hunit : IsUnit (((1 - X) * (1 - X ^ 2) : S⟦X⟧)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [pow_two])
  refine hunit.mul_left_cancel ?_
  rw [one_sub_X_mul_one_sub_X_sq_mul_baseFactor]
  have hmap := congrArg (PowerSeries.map f) (one_sub_X_mul_one_sub_X_sq_mul_baseFactor R)
  simpa only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X] using hmap

/-- Over a field $K$, `baseFactor K` equals $(1 - X)^{-1} (1 - X^2)^{-1}$. -/
theorem baseFactor_eq_inv_mul_inv (K : Type*) [Field K] :
    baseFactor K = (1 - X)⁻¹ * (1 - X ^ 2)⁻¹ := by
  rw [baseFactor_def, PowerSeries.invOfUnit_eq' (1 - X) 1 (by simp),
    PowerSeries.invOfUnit_eq' (1 - X ^ 2) 1 (by simp [pow_two])]

/-- The bivariate integer coefficient $f_{m,n} = [X^m]\bigl((1 - X)^{-n} (1 - X^2)^{-n}\bigr)
\in \mathbb{Z}$. -/
noncomputable def bivariateCoeff (m n : ℕ) : ℤ :=
  PowerSeries.coeff m (baseFactor ℤ ^ n)

/-- Explicit unfolding formula for `bivariateCoeff`. -/
theorem bivariateCoeff_def (m n : ℕ) :
    bivariateCoeff m n = PowerSeries.coeff m (baseFactor ℤ ^ n) := by rfl

/-- Casting `bivariateCoeff m n` into any commutative ring $R$ extracts
$[X^m] (\mathrm{baseFactor}_R)^n$. -/
@[simp]
theorem cast_bivariateCoeff (R : Type*) [CommRing R] (m n : ℕ) :
    (bivariateCoeff m n : R) = PowerSeries.coeff m (baseFactor R ^ n) := by
  rw [bivariateCoeff_def, ← map_baseFactor (Int.castRingHom R), ← map_pow, PowerSeries.coeff_map]
  rfl

/-- Over a field $K$, casting `bivariateCoeff m n` extracts
$[X^m]\bigl((1 - X)^{-n} (1 - X^2)^{-n}\bigr)$. -/
theorem cast_bivariateCoeff_field (K : Type*) [Field K] (m n : ℕ) :
    (bivariateCoeff m n : K) = PowerSeries.coeff m ((1 - X)⁻¹ ^ n * (1 - X ^ 2)⁻¹ ^ n) := by
  rw [cast_bivariateCoeff, baseFactor_eq_inv_mul_inv, mul_pow]

private theorem invOfUnit_one_sub_X_pow_eq (n : ℕ) :
    PowerSeries.invOfUnit (1 - X : ℤ⟦X⟧) 1 ^ n = (PowerSeries.invOneSubPow ℤ n).val := by
  have hunit : IsUnit ((1 - X : ℤ⟦X⟧) ^ n) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  refine hunit.mul_left_cancel ?_
  have h1 : (1 - X : ℤ⟦X⟧) * PowerSeries.invOfUnit (1 - X) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 - X) 1 (by simp)
  rw [← mul_pow, h1, one_pow, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℤ n,
    (PowerSeries.invOneSubPow ℤ n).inv_val]

private theorem invOfUnit_one_sub_X_sq_eq_expand :
    PowerSeries.invOfUnit (1 - X ^ 2 : ℤ⟦X⟧) 1 =
      PowerSeries.expand 2 (by omega) (PowerSeries.invOfUnit (1 - X : ℤ⟦X⟧) 1) := by
  have hunit : IsUnit (1 - X ^ 2 : ℤ⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [pow_two])
  refine hunit.mul_left_cancel ?_
  have h1 := congrArg (PowerSeries.expand 2 (by omega))
    (PowerSeries.mul_invOfUnit (1 - X : ℤ⟦X⟧) 1 (by simp))
  simpa only [map_mul, map_sub, map_one, PowerSeries.expand_X,
    PowerSeries.mul_invOfUnit (1 - X ^ 2 : ℤ⟦X⟧) 1 (by simp [pow_two])] using h1.symm

/-- For $n \ge 1$, the bivariate coefficient $f_{m,n}$ is given by the finite binomial sum
$\sum_{k=0}^{\lfloor m / 2 \rfloor} \binom{n - 1 + k}{k} \binom{n - 1 + m - 2 k}{m - 2 k}$. -/
theorem bivariateCoeff_eq_sum_choose (m : ℕ) {n : ℕ} (hn : 0 < n) :
    bivariateCoeff m n =
      ∑ k ∈ Finset.range (m / 2 + 1),
        ((n - 1 + k).choose k : ℤ) * ((n - 1 + (m - 2 * k)).choose (m - 2 * k) : ℤ) := by
  have hpow1 : PowerSeries.invOfUnit (1 - X : ℤ⟦X⟧) 1 ^ n =
      PowerSeries.mk (fun j ↦ ((n - 1 + j).choose j : ℤ)) := by
    rw [invOfUnit_one_sub_X_pow_eq,
      PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn]
    ext j
    simp [Nat.choose_symm_add]
  have hpow2 : PowerSeries.invOfUnit (1 - X ^ 2 : ℤ⟦X⟧) 1 ^ n =
      PowerSeries.expand 2 (by omega) (PowerSeries.mk (fun j ↦ ((n - 1 + j).choose j : ℤ))) := by
    rw [invOfUnit_one_sub_X_sq_eq_expand, ← map_pow, hpow1]
  rw [bivariateCoeff_def, baseFactor_def, mul_pow, mul_comm, hpow1, hpow2, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_expand 2 (by omega), PowerSeries.coeff_mk, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (· / 2) (2 * ·) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
    exact ⟨by omega, ⟨k, rfl⟩⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi
    omega
  · intro k _; omega
  · intro i hi
    simp only [Finset.mem_filter] at hi
    have h2i : 2 * (i / 2) = i := by omega
    rw [h2i]

/-- OEIS sequence A348410, defined by $a_n = [X^n]\bigl((1 - X)^{-n} (1 - X^2)^{-n}\bigr) \in
\mathbb{Z}$. -/
noncomputable def a348410 (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (PowerSeries.invOfUnit (1 - X : ℤ⟦X⟧) 1 ^ n *
      PowerSeries.invOfUnit (1 - X ^ 2 : ℤ⟦X⟧) 1 ^ n)

/-- Explicit unfolding formula for `a348410`. -/
theorem a348410_def (n : ℕ) :
    a348410 n =
      PowerSeries.coeff n
        (PowerSeries.invOfUnit (1 - X : ℤ⟦X⟧) 1 ^ n *
          PowerSeries.invOfUnit (1 - X ^ 2 : ℤ⟦X⟧) 1 ^ n) := by rfl

/-- The diagonal $f_{n,n}$ of `bivariateCoeff` equals `a348410 n`. -/
@[simp]
theorem bivariateCoeff_diag (n : ℕ) : bivariateCoeff n n = a348410 n := by
  rw [bivariateCoeff_def, a348410_def, baseFactor_def, mul_pow]

/-- Casting `a348410 n` into any commutative ring $R$ extracts
$[X^n] (\mathrm{baseFactor}_R)^n$. -/
theorem cast_a348410 (R : Type*) [CommRing R] (n : ℕ) :
    (a348410 n : R) = PowerSeries.coeff n (baseFactor R ^ n) := by
  rw [← bivariateCoeff_diag, cast_bivariateCoeff]

/-- Over a field $K$, casting `a348410 n` gives $[X^n]\bigl((1 - X)^{-n} (1 - X^2)^{-n}\bigr)$. -/
@[simp]
theorem cast_a348410_field (K : Type*) [Field K] (n : ℕ) :
    (a348410 n : K) = PowerSeries.coeff n ((1 - X)⁻¹ ^ n * (1 - X ^ 2)⁻¹ ^ n) := by
  rw [← bivariateCoeff_diag, cast_bivariateCoeff_field]

/-- For $n \ge 1$, `a348410 n` equals
$\sum_{k=0}^{\lfloor n / 2 \rfloor} \binom{n - 1 + k}{k} \binom{2 n - 1 - 2 k}{n - 2 k}$. -/
theorem a348410_eq_sum_choose {n : ℕ} (hn : 0 < n) :
    a348410 n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((n - 1 + k).choose k : ℤ) * ((n - 1 + (n - 2 * k)).choose (n - 2 * k) : ℤ) := by
  rw [← bivariateCoeff_diag, bivariateCoeff_eq_sum_choose n hn]

/-- Initial value $a_0 = 1$ of `a348410`. -/
@[simp] theorem a348410_zero : a348410 0 = 1 := by simp [a348410]

/-- Initial value $a_1 = 1$ of `a348410`. -/
@[simp] theorem a348410_one : a348410 1 = 1 := by
  rw [a348410_eq_sum_choose (by omega)]; decide

/-- Initial value $a_2 = 5$ of `a348410`. -/
@[simp] theorem a348410_two : a348410 2 = 5 := by
  rw [a348410_eq_sum_choose (by omega)]; decide

/-- Initial value $a_3 = 19$ of `a348410`. -/
@[simp] theorem a348410_three : a348410 3 = 19 := by
  rw [a348410_eq_sum_choose (by omega)]; decide

/-- Initial value $a_4 = 85$ of `a348410`. -/
@[simp] theorem a348410_four : a348410 4 = 85 := by
  rw [a348410_eq_sum_choose (by omega)]; decide

/-- Initial value $a_5 = 376$ of `a348410`. -/
@[simp] theorem a348410_five : a348410 5 = 376 := by
  rw [a348410_eq_sum_choose (by omega)]; decide

/-- Initial value $a_6 = 1715$ of `a348410`. -/
@[simp] theorem a348410_six : a348410 6 = 1715 := by
  rw [a348410_eq_sum_choose (by omega)]; decide

/-- Initial value $a_7 = 7890$ of `a348410`. -/
@[simp] theorem a348410_seven : a348410 7 = 7890 := by
  rw [a348410_eq_sum_choose (by omega)]; decide

/-- Every term $a_n$ of sequence A348410 is strictly positive. -/
theorem a348410_pos (n : ℕ) : 0 < a348410 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [a348410_eq_sum_choose (Nat.pos_of_ne_zero hn)]
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simpa using Nat.choose_pos (n := n - 1 + n) (k := n) (by omega)

/-- The ordinary generating series $g(X) = \sum_{n \ge 0} a_n X^n \in R\llbracket X \rrbracket$
of sequence A348410 over a ring $R$. -/
noncomputable def a348410Series (R : Type*) [Ring R] : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦ (a348410 n : R))

/-- Explicit unfolding formula for `a348410Series`. -/
theorem a348410Series_def (R : Type*) [Ring R] :
    a348410Series R = PowerSeries.mk (fun n ↦ (a348410 n : R)) := by rfl

/-- Extracting the $n$-th coefficient of `a348410Series R` yields `(a348410 n : R)`. -/
@[simp, grind =]
theorem coeff_a348410Series (R : Type*) [Ring R] (n : ℕ) :
    PowerSeries.coeff n (a348410Series R) = (a348410 n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `a348410Series R` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_a348410Series (R : Type*) [Ring R] :
    PowerSeries.constantCoeff (a348410Series R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_a348410Series, a348410_zero,
    Int.cast_one]

/-- Applying any ring homomorphism sends `a348410Series R` to `a348410Series S`. -/
@[simp]
theorem map_a348410Series {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    (a348410Series R).map f = a348410Series S := by ext n; simp

/-- Coefficient $[X^0] g(X) = 1$ of `a348410Series R`. -/
theorem coeff_zero_a348410Series (R : Type*) [Ring R] :
    PowerSeries.coeff 0 (a348410Series R) = 1 := by simp

/-- Coefficient $[X^1] g(X) = 1$ of `a348410Series R`. -/
theorem coeff_one_a348410Series (R : Type*) [Ring R] :
    PowerSeries.coeff 1 (a348410Series R) = 1 := by simp

/-- Coefficient $[X^2] g(X) = 5$ of `a348410Series R`. -/
theorem coeff_two_a348410Series (R : Type*) [Ring R] :
    PowerSeries.coeff 2 (a348410Series R) = 5 := by simp

/-- Coefficient $[X^3] g(X) = 19$ of `a348410Series R`. -/
theorem coeff_three_a348410Series (R : Type*) [Ring R] :
    PowerSeries.coeff 3 (a348410Series R) = 19 := by simp

/-- Coefficient $[X^4] g(X) = 85$ of `a348410Series R`. -/
theorem coeff_four_a348410Series (R : Type*) [Ring R] :
    PowerSeries.coeff 4 (a348410Series R) = 85 := by simp

/-- Coefficient $[X^5] g(X) = 376$ of `a348410Series R`. -/
theorem coeff_five_a348410Series (R : Type*) [Ring R] :
    PowerSeries.coeff 5 (a348410Series R) = 376 := by simp

/-- Coefficient $[X^6] g(X) = 1715$ of `a348410Series R`. -/
theorem coeff_six_a348410Series (R : Type*) [Ring R] :
    PowerSeries.coeff 6 (a348410Series R) = 1715 := by simp

/-- Coefficient $[X^7] g(X) = 7890$ of `a348410Series R`. -/
theorem coeff_seven_a348410Series (R : Type*) [Ring R] :
    PowerSeries.coeff 7 (a348410Series R) = 7890 := by simp

/-! ### 2. Bivariate generating function $F(x, y)$ -/

/-- The bivariate formal power series $F(x, y) = \sum_{m, n \ge 0} f_{m,n} x^m y^n$ in
`MvPowerSeries (Fin 2) R`, where variable `0` represents $x$ and variable `1` represents $y$. -/
noncomputable def bivariateSeries (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  fun d ↦ (bivariateCoeff (d 0) (d 1) : R)

/-- Explicit unfolding formula for `bivariateSeries`. -/
theorem bivariateSeries_def (R : Type*) [CommRing R] :
    bivariateSeries R = fun d ↦ (bivariateCoeff (d 0) (d 1) : R) := by rfl

/-- Extracting multi-index coefficient `d` of `bivariateSeries R` gives
`bivariateCoeff (d 0) (d 1)`. -/
@[simp, grind =]
theorem coeff_bivariateSeries (R : Type*) [CommRing R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivariateSeries R) = (bivariateCoeff (d 0) (d 1) : R) := by rfl

/-- The constant coefficient of `bivariateSeries R` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_bivariateSeries (R : Type*) [CommRing R] :
    MvPowerSeries.constantCoeff (bivariateSeries R) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bivariateSeries]
  simp [bivariateCoeff]

/-- Applying any ring homomorphism sends `bivariateSeries R` to `bivariateSeries S`. -/
@[simp]
theorem map_bivariateSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPowerSeries.map f (bivariateSeries R) = bivariateSeries S := by
  ext d
  simp only [MvPowerSeries.coeff_map, coeff_bivariateSeries, map_intCast]

/-- The diagonal coefficients $[x^n y^n] F(x, y)$ of `bivariateSeries R` match `[X^n] g(X)`. -/
theorem coeff_bivariateSeries_diag (R : Type*) [CommRing R] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 n) (bivariateSeries R) =
      PowerSeries.coeff n (a348410Series R) := by
  simp

private theorem coeff_X_pow_mul_fin2 {R : Type*} [CommRing R] (i : Fin 2) (k : ℕ)
    (φ : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i ^ k * φ) =
      if k ≤ d i then MvPowerSeries.coeff (d - Finsupp.single i k) φ else 0 := by
  have hle : Finsupp.single i k ≤ d ↔ k ≤ d i := by
    rw [Finsupp.le_def]
    refine ⟨fun h ↦ by simpa using h i, fun h j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  simp only [hle]

private theorem coeff_X_zero_pow {R : Type*} [CommRing R] (k : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X (0 : Fin 2) ^ k : MvPowerSeries (Fin 2) R) =
      if d 1 = 0 then PowerSeries.coeff (d 0) (X ^ k : R⟦X⟧) else 0 := by
  rw [MvPowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have heq : (d = Finsupp.single (0 : Fin 2) k) ↔ (d 1 = 0 ∧ d 0 = k) := by
    rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp [and_comm]
  by_cases hd1 : d 1 = 0 <;> simp [heq, hd1]

/-- Polynomial-clearing rational identity
$(1 - x - x^2 + x^3 - y) F(x, y) = (1 + x)(1 - x)^2$ in `MvPowerSeries (Fin 2) R`. -/
theorem bivariateSeries_denom_mul_eq (R : Type*) [CommRing R] :
    (1 - MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X (0 : Fin 2) ^ 2 +
        MvPowerSeries.X (0 : Fin 2) ^ 3 - MvPowerSeries.X (1 : Fin 2)) *
      bivariateSeries R =
    (1 + MvPowerSeries.X (0 : Fin 2)) * (1 - MvPowerSeries.X (0 : Fin 2)) ^ 2 := by
  have hrhs_expand :
      ((1 + MvPowerSeries.X (0 : Fin 2)) * (1 - MvPowerSeries.X (0 : Fin 2)) ^ 2 :
        MvPowerSeries (Fin 2) R) =
      MvPowerSeries.X (0 : Fin 2) ^ 0 - MvPowerSeries.X (0 : Fin 2) ^ 1 -
        MvPowerSeries.X (0 : Fin 2) ^ 2 + MvPowerSeries.X (0 : Fin 2) ^ 3 := by ring
  have hlhs_expand :
      (1 - MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X (0 : Fin 2) ^ 2 +
          MvPowerSeries.X (0 : Fin 2) ^ 3 - MvPowerSeries.X (1 : Fin 2)) *
        bivariateSeries R =
      MvPowerSeries.X (0 : Fin 2) ^ 0 * bivariateSeries R -
        MvPowerSeries.X (0 : Fin 2) ^ 1 * bivariateSeries R -
        MvPowerSeries.X (0 : Fin 2) ^ 2 * bivariateSeries R +
        MvPowerSeries.X (0 : Fin 2) ^ 3 * bivariateSeries R -
        MvPowerSeries.X (1 : Fin 2) ^ 1 * bivariateSeries R := by ring
  rw [hlhs_expand, hrhs_expand]
  ext d
  have hterm : ∀ k : ℕ,
      MvPowerSeries.coeff d (MvPowerSeries.X (0 : Fin 2) ^ k * bivariateSeries R) =
        PowerSeries.coeff (d 0) (X ^ k * baseFactor R ^ d 1) := by
    intro k
    rw [coeff_X_pow_mul_fin2 0 k, PowerSeries.coeff_X_pow_mul']
    split_ifs with hk <;> simp
  simp only [map_sub, map_add, hterm, coeff_X_pow_mul_fin2 1 1, coeff_X_zero_pow]
  have hcomb :
      PowerSeries.coeff (d 0) (X ^ 0 * baseFactor R ^ d 1) -
        PowerSeries.coeff (d 0) (X ^ 1 * baseFactor R ^ d 1) -
        PowerSeries.coeff (d 0) (X ^ 2 * baseFactor R ^ d 1) +
        PowerSeries.coeff (d 0) (X ^ 3 * baseFactor R ^ d 1) =
      PowerSeries.coeff (d 0) ((1 - X - X ^ 2 + X ^ 3) * baseFactor R ^ d 1) := by
    rw [← map_sub, ← map_sub, ← map_add]; congr 1; ring
  rw [hcomb]
  rcases eq_zero_or_pos (d 1) with hd1 | hd1
  · have hle0 : ¬(1 ≤ 0) := by omega
    simp only [hd1, hle0, pow_zero, mul_one, ↓reduceIte, sub_zero]
    rw [← map_sub, ← map_sub, ← map_add]; congr 1; ring
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hd1
    have hd1_ne : d 1 ≠ 0 := by omega
    have hd1_ge : 1 ≤ d 1 := by omega
    simp only [hd1_ge, hd1_ne, ↓reduceIte, coeff_bivariateSeries, Finsupp.tsub_apply,
      Finsupp.single_eq_same]
    have hd0 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    have hbf :
        (1 - X - X ^ 2 + X ^ 3 : R⟦X⟧) * baseFactor R ^ (n + 1) = baseFactor R ^ n := by
      rw [pow_succ' (baseFactor R) n, ← mul_assoc,
        one_sub_X_sub_X_sq_add_X_cube_mul_baseFactor, one_mul]
    rw [hd0, Nat.sub_zero, hn, Nat.add_sub_cancel, hbf, cast_bivariateCoeff]
    ring

/-- Rational closed form $F(x, y) = \frac{(1 + x)(1 - x)^2}{1 - x - x^2 + x^3 - y}$ in
`MvPowerSeries (Fin 2) K` over a field $K$. -/
theorem bivariateSeries_eq_div (K : Type*) [Field K] :
    bivariateSeries K =
      ((1 + MvPowerSeries.X (0 : Fin 2)) * (1 - MvPowerSeries.X (0 : Fin 2)) ^ 2) *
        (1 - MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X (0 : Fin 2) ^ 2 +
          MvPowerSeries.X (0 : Fin 2) ^ 3 - MvPowerSeries.X (1 : Fin 2))⁻¹ := by
  have hconst :
      MvPowerSeries.constantCoeff
        (1 - MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X (0 : Fin 2) ^ 2 +
          MvPowerSeries.X (0 : Fin 2) ^ 3 - MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) K) ≠ 0 := by simp [pow_two, pow_three]
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact bivariateSeries_denom_mul_eq K

/-! ### 3. Kernel polynomials and small root series $s_4(z)$ -/

section KernelPoly

variable {R : Type*} [CommRing R]

/-- The numerator polynomial $(1 + z t)(1 - z t)^2 \in R[t]$ of the diagonalization kernel
$\frac{1}{t} F(z t, t^{-1})$. -/
noncomputable def kernelNumerPoly (z : R) : Polynomial R :=
  (1 + Polynomial.C z * Polynomial.X) * (1 - Polynomial.C z * Polynomial.X) ^ 2

/-- The quartic denominator polynomial $-1 + t - z t^2 - z^2 t^3 + z^3 t^4 \in R[t]$ of the
diagonalization kernel $\frac{1}{t} F(z t, t^{-1})$. -/
noncomputable def kernelDenomPoly (z : R) : Polynomial R :=
  -1 + Polynomial.X - Polynomial.C z * Polynomial.X ^ 2 -
    Polynomial.C (z ^ 2) * Polynomial.X ^ 3 + Polynomial.C (z ^ 3) * Polynomial.X ^ 4

/-- Explicit unfolding formula for `kernelNumerPoly`. -/
theorem kernelNumerPoly_def (z : R) :
    kernelNumerPoly z =
      (1 + Polynomial.C z * Polynomial.X) * (1 - Polynomial.C z * Polynomial.X) ^ 2 := by rfl

/-- Explicit unfolding formula for `kernelDenomPoly`. -/
theorem kernelDenomPoly_def (z : R) :
    kernelDenomPoly z =
      -1 + Polynomial.X - Polynomial.C z * Polynomial.X ^ 2 -
        Polynomial.C (z ^ 2) * Polynomial.X ^ 3 + Polynomial.C (z ^ 3) * Polynomial.X ^ 4 := by
  rfl

/-- Algebraic relation `kernelDenomPoly z = X * kernelNumerPoly z - 1` in `Polynomial R`. -/
theorem kernelDenomPoly_eq_X_mul_kernelNumerPoly_sub_one (z : R) :
    kernelDenomPoly z = Polynomial.X * kernelNumerPoly z - 1 := by
  rw [kernelDenomPoly_def, kernelNumerPoly_def]; simp only [map_pow]; ring

/-- Evaluating `kernelNumerPoly z` at `t` in an $R$-algebra $A$ yields
$(1 + z \cdot t)(1 - z \cdot t)^2$. -/
@[simp]
theorem aeval_kernelNumerPoly {A : Type*} [CommRing A] [Algebra R A] (z : R) (t : A) :
    Polynomial.aeval t (kernelNumerPoly z) =
      (1 + algebraMap R A z * t) * (1 - algebraMap R A z * t) ^ 2 := by
  simp [kernelNumerPoly]

/-- Evaluating `kernelDenomPoly z` at `t` in an $R$-algebra $A$ yields
$-1 + t - z t^2 - z^2 t^3 + z^3 t^4$. -/
@[simp]
theorem aeval_kernelDenomPoly {A : Type*} [CommRing A] [Algebra R A] (z : R) (t : A) :
    Polynomial.aeval t (kernelDenomPoly z) =
      -1 + t - algebraMap R A z * t ^ 2 - (algebraMap R A z) ^ 2 * t ^ 3 +
        (algebraMap R A z) ^ 3 * t ^ 4 := by
  simp [kernelDenomPoly, map_pow]

/-- Evaluating `kernelNumerPoly z` at `t : R` yields `(1 + z * t) * (1 - z * t) ^ 2`. -/
@[simp, grind =]
theorem eval_kernelNumerPoly (z t : R) :
    (kernelNumerPoly z).eval t = (1 + z * t) * (1 - z * t) ^ 2 := by simp [kernelNumerPoly]

/-- Evaluating `kernelDenomPoly z` at `t : R` yields
`-1 + t - z * t ^ 2 - z ^ 2 * t ^ 3 + z ^ 3 * t ^ 4`. -/
@[simp, grind =]
theorem eval_kernelDenomPoly (z t : R) :
    (kernelDenomPoly z).eval t = -1 + t - z * t ^ 2 - z ^ 2 * t ^ 3 + z ^ 3 * t ^ 4 := by
  simp [kernelDenomPoly]

/-- Mapping coefficients of `kernelNumerPoly z` along a ring homomorphism sends `z` to `f z`. -/
@[simp]
theorem map_kernelNumerPoly {S : Type*} [CommRing S] (f : R →+* S) (z : R) :
    (kernelNumerPoly z).map f = kernelNumerPoly (f z) := by simp [kernelNumerPoly]

/-- Mapping coefficients of `kernelDenomPoly z` along a ring homomorphism sends `z` to `f z`. -/
@[simp]
theorem map_kernelDenomPoly {S : Type*} [CommRing S] (f : R →+* S) (z : R) :
    (kernelDenomPoly z).map f = kernelDenomPoly (f z) := by simp [kernelDenomPoly]

/-- Factored formal $t$-derivative of `kernelDenomPoly z`:
$\frac{\partial}{\partial t}(-1 + t - z t^2 - z^2 t^3 + z^3 t^4) =
(1 - z t)(1 - z t - 4 z^2 t^2)$. -/
theorem derivative_kernelDenomPoly (z : R) :
    Polynomial.derivative (kernelDenomPoly z) =
      (1 - Polynomial.C z * Polynomial.X) *
        (1 - Polynomial.C z * Polynomial.X - 4 * Polynomial.C (z ^ 2) * Polynomial.X ^ 2) := by
  rw [kernelDenomPoly_def]
  simp only [map_add, map_sub, map_neg, Polynomial.derivative_one, Polynomial.derivative_X,
    Polynomial.derivative_C_mul_X_pow]
  simp only [map_mul, map_pow, map_ofNat, Nat.cast_ofNat]; ring

/-- Evaluating the formal $t$-derivative of `kernelDenomPoly z` at `t : R` gives
`(1 - z * t) * (1 - z * t - 4 * z ^ 2 * t ^ 2)`. -/
theorem aeval_derivative_kernelDenomPoly (z t : R) :
    Polynomial.aeval t (Polynomial.derivative (kernelDenomPoly z)) =
      (1 - z * t) * (1 - z * t - 4 * z ^ 2 * t ^ 2) := by
  rw [derivative_kernelDenomPoly]; simp

/-- Evaluating the formal $t$-derivative of `kernelDenomPoly z` at `t : A` in an $R$-algebra $A$
gives `(1 - z • t) * (1 - z • t - 4 * z ^ 2 • t ^ 2)`. -/
theorem aeval_algebra_derivative_kernelDenomPoly {A : Type*} [CommRing A] [Algebra R A]
    (z : R) (t : A) :
    Polynomial.aeval t (Polynomial.derivative (kernelDenomPoly z)) =
      (1 - algebraMap R A z * t) *
        (1 - algebraMap R A z * t - 4 * (algebraMap R A z) ^ 2 * t ^ 2) := by
  rw [derivative_kernelDenomPoly]; simp [map_pow, map_ofNat]

/-- Evaluating `Polynomial.eval t` of `Polynomial.derivative (kernelDenomPoly z)` gives
`(1 - z * t) * (1 - z * t - 4 * z ^ 2 * t ^ 2)`. -/
theorem eval_derivative_kernelDenomPoly (z t : R) :
    (Polynomial.derivative (kernelDenomPoly z)).eval t =
      (1 - z * t) * (1 - z * t - 4 * z ^ 2 * t ^ 2) := by
  rw [derivative_kernelDenomPoly]; simp

end KernelPoly

/-- The unique formal power series root $s_4(X) \in R\llbracket X \rrbracket$ of the quartic
kernel equation $-1 + s - X s^2 - X^2 s^3 + X^3 s^4 = 0$. -/
noncomputable def smallRootSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  (baseFactor R).subst (PowerSeries.lagrangeSeries (baseFactor R) (by simp))

/-- Explicit unfolding formula for `smallRootSeries`. -/
theorem smallRootSeries_def (R : Type*) [CommRing R] :
    smallRootSeries R =
      (baseFactor R).subst (PowerSeries.lagrangeSeries (baseFactor R) (by simp)) := by rfl

/-- Multiplying `smallRootSeries R` by `X` recovers the Lagrange series of `baseFactor R`. -/
theorem X_mul_smallRootSeries (R : Type*) [CommRing R] :
    X * smallRootSeries R = PowerSeries.lagrangeSeries (baseFactor R) (by simp) :=
  (PowerSeries.lagrangeSeries_eq_X_mul_subst (baseFactor R) (by simp)).symm

/-- Unit-factor identity $(1 - X s_4 - X^2 s_4^2 + X^3 s_4^3) s_4 = 1$ in
$R\llbracket X \rrbracket$. -/
theorem mul_smallRootSeries_eq_one (R : Type*) [CommRing R] :
    (1 - X * smallRootSeries R - X ^ 2 * smallRootSeries R ^ 2 +
        X ^ 3 * smallRootSeries R ^ 3) * smallRootSeries R = 1 := by
  let T : R⟦X⟧ := PowerSeries.lagrangeSeries (baseFactor R) (by simp)
  have hT : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries (baseFactor R) (by simp)
  have hsub := congrArg (PowerSeries.substAlgHom hT)
    (one_sub_X_sub_X_sq_add_X_cube_mul_baseFactor R)
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.substAlgHom_X] at hsub
  have hXT : T = X * smallRootSeries R := (X_mul_smallRootSeries R).symm
  have hs : (PowerSeries.substAlgHom hT) (baseFactor R) = smallRootSeries R := by
    rw [PowerSeries.coe_substAlgHom, smallRootSeries_def]
  rw [hs, hXT] at hsub; linear_combination hsub

/-- The constant coefficient of `smallRootSeries R` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_smallRootSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (smallRootSeries R) = 1 := by
  simpa [pow_two, pow_three] using
    congrArg PowerSeries.constantCoeff (mul_smallRootSeries_eq_one R)

/-- Quartic functional equation $-1 + s_4 - X s_4^2 - X^2 s_4^3 + X^3 s_4^4 = 0$ satisfied by
`smallRootSeries R` over any commutative ring $R$. -/
theorem smallRootSeries_quartic_eq (R : Type*) [CommRing R] :
    -1 + smallRootSeries R - X * smallRootSeries R ^ 2 -
      X ^ 2 * smallRootSeries R ^ 3 + X ^ 3 * smallRootSeries R ^ 4 = 0 := by
  linear_combination mul_smallRootSeries_eq_one R

/-- Evaluating `kernelDenomPoly X` at `smallRootSeries R` yields `0`. -/
theorem eval_smallRootSeries_kernelDenomPoly (R : Type*) [CommRing R] :
    (kernelDenomPoly (X : R⟦X⟧)).eval (smallRootSeries R) = 0 := by
  rw [eval_kernelDenomPoly]; exact smallRootSeries_quartic_eq R

/-- Evaluating `Polynomial.aeval (smallRootSeries R)` on `kernelDenomPoly X` yields `0`. -/
theorem aeval_smallRootSeries_kernelDenomPoly (R : Type*) [CommRing R] :
    Polynomial.aeval (smallRootSeries R) (kernelDenomPoly (X : R⟦X⟧)) = 0 := by
  rw [aeval_kernelDenomPoly]; simpa using smallRootSeries_quartic_eq R

/-- Characterization of `smallRootSeries R`: over any commutative ring $R$, a formal power series
$s \in R\llbracket X \rrbracket$ satisfies $-1 + s - X s^2 - X^2 s^3 + X^3 s^4 = 0$ if and only
if $s = \mathrm{smallRootSeries}_R$. -/
theorem eq_smallRootSeries_iff {R : Type*} [CommRing R] {s : R⟦X⟧} :
    s = smallRootSeries R ↔
      -1 + s - X * s ^ 2 - X ^ 2 * s ^ 3 + X ^ 3 * s ^ 4 = 0 := by
  constructor
  · rintro rfl; exact smallRootSeries_quartic_eq R
  · intro hs
    let u : R⟦X⟧ := X * s
    have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
    have hu : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu0
    have hmul_s : (1 - u - u ^ 2 + u ^ 3) * s = 1 := by dsimp only [u]; linear_combination hs
    have hmul_bf : (1 - u - u ^ 2 + u ^ 3) * (baseFactor R).subst u = 1 := by
      have hsub := congrArg (PowerSeries.substAlgHom hu)
        (one_sub_X_sub_X_sq_add_X_cube_mul_baseFactor R)
      simpa only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.substAlgHom_X,
        PowerSeries.coe_substAlgHom] using hsub
    have hunit : IsUnit (1 - u - u ^ 2 + u ^ 3) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hu0, pow_two, pow_three])
    have hs_eq : s = (baseFactor R).subst u := hunit.mul_left_cancel (hmul_s.trans hmul_bf.symm)
    have hu_eq : u = PowerSeries.lagrangeSeries (baseFactor R) (by simp) := by
      refine (PowerSeries.eq_lagrangeSeries_iff (baseFactor R) (by simp)).mpr ⟨hu0, ?_⟩
      dsimp only [u]; rw [← hs_eq]
    rw [hs_eq, hu_eq, smallRootSeries_def]

/-- Over any commutative ring $R$, there exists a unique formal power series
$s \in R\llbracket X \rrbracket$ satisfying $-1 + s - X s^2 - X^2 s^3 + X^3 s^4 = 0$. -/
theorem existsUnique_smallRootSeries (R : Type*) [CommRing R] :
    ∃! s : R⟦X⟧, -1 + s - X * s ^ 2 - X ^ 2 * s ^ 3 + X ^ 3 * s ^ 4 = 0 :=
  ⟨smallRootSeries R, smallRootSeries_quartic_eq R, fun _ h ↦ eq_smallRootSeries_iff.mpr h⟩

/-- Applying any ring homomorphism sends `smallRootSeries R` to `smallRootSeries S`. -/
@[simp]
theorem map_smallRootSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (smallRootSeries R).map f = smallRootSeries S := by
  refine eq_smallRootSeries_iff.mpr ?_
  have h := congrArg (PowerSeries.map f) (smallRootSeries_quartic_eq R)
  simpa only [map_add, map_sub, map_neg, map_one, map_mul, map_pow, PowerSeries.map_X,
    map_zero] using h

/-- Division-free Lagrange–Bürmann relation $(n + 1) [X^n] s_4(X) = f_{n, n + 1}$ over any
commutative ring $R$. -/
theorem nsmul_coeff_smallRootSeries (R : Type*) [CommRing R] (n : ℕ) :
    (n + 1) • PowerSeries.coeff n (smallRootSeries R) = (bivariateCoeff n (n + 1) : R) := by
  have hlag := PowerSeries.nsmul_coeff_succ_lagrangeSeries (baseFactor R) (by simp) n
  rw [← X_mul_smallRootSeries R, PowerSeries.coeff_succ_X_mul, ← cast_bivariateCoeff] at hlag
  exact hlag

private theorem coeff_smallRootSeries_eq (R : Type*) [CommRing R] (n : ℕ) (v : ℤ)
    (hv : (∑ k ∈ Finset.range (n / 2 + 1),
      ((n + k).choose k : ℤ) * ((n + (n - 2 * k)).choose (n - 2 * k) : ℤ)) =
        ((n + 1 : ℕ) : ℤ) * v) :
    PowerSeries.coeff n (smallRootSeries R) = (v : R) := by
  have h := nsmul_coeff_smallRootSeries ℤ n
  rw [nsmul_eq_mul, Int.cast_id, bivariateCoeff_eq_sum_choose n (by omega),
    Nat.add_sub_cancel, hv] at h
  have hz : PowerSeries.coeff n (smallRootSeries ℤ) = v := mul_left_cancel₀ (by positivity) h
  rw [← map_smallRootSeries (Int.castRingHom R), PowerSeries.coeff_map, hz]; rfl

/-- Coefficient $[X^0] s_4(X) = 1$ of `smallRootSeries R`. -/
theorem coeff_zero_smallRootSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 0 (smallRootSeries R) = 1 := by simp

/-- Coefficient $[X^1] s_4(X) = 1$ of `smallRootSeries R`. -/
@[simp] theorem coeff_one_smallRootSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (smallRootSeries R) = 1 := by
  simpa using coeff_smallRootSeries_eq R 1 1 (by decide)

/-- Coefficient $[X^2] s_4(X) = 3$ of `smallRootSeries R`. -/
@[simp] theorem coeff_two_smallRootSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 2 (smallRootSeries R) = 3 := by
  simpa using coeff_smallRootSeries_eq R 2 3 (by decide)

/-- Coefficient $[X^3] s_4(X) = 9$ of `smallRootSeries R`. -/
@[simp] theorem coeff_three_smallRootSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 3 (smallRootSeries R) = 9 := by
  simpa using coeff_smallRootSeries_eq R 3 9 (by decide)

/-- Coefficient $[X^4] s_4(X) = 32$ of `smallRootSeries R`. -/
@[simp] theorem coeff_four_smallRootSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 4 (smallRootSeries R) = 32 := by
  simpa using coeff_smallRootSeries_eq R 4 32 (by decide)

/-- Coefficient $[X^5] s_4(X) = 119$ of `smallRootSeries R`. -/
@[simp] theorem coeff_five_smallRootSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 5 (smallRootSeries R) = 119 := by
  simpa using coeff_smallRootSeries_eq R 5 119 (by decide)

/-- Coefficient $[X^6] s_4(X) = 466$ of `smallRootSeries R`. -/
@[simp] theorem coeff_six_smallRootSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 6 (smallRootSeries R) = 466 := by
  simpa using coeff_smallRootSeries_eq R 6 466 (by decide)

/-- Coefficient $[X^7] s_4(X) = 1881$ of `smallRootSeries R`. -/
@[simp] theorem coeff_seven_smallRootSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 7 (smallRootSeries R) = 1881 := by
  simpa using coeff_smallRootSeries_eq R 7 1881 (by decide)

end Papers.arxiv_2605_21255
