module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khady Faye, Bernadette Faye, "Tribonacci
   numbers that are palindromic concatenations of two distinct repdigits", arXiv:2610.15770,
   https://arxiv.org/abs/2610.15770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.FieldTheory.GaloisGroups.Label
public import TauCeti.FieldTheory.Minpoly.Primitive
public import TauCeti.NumberTheory.Height.Absolute
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Positivity
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Tribonacci Sequence Preliminaries, Binet Formulas, Galois Group, and Weil Heights

This module formalizes the Tribonacci preliminaries from the source paper in Lean with standard
axioms:

1. **Tribonacci recurrence**: the sequence `tribonacci : ℕ → ℕ` with `T₀ = 0`, `T₁ = T₂ = 1`,
   `T₃ = 2`, and `Tₙ = Tₙ₋₁ + Tₙ₋₂ + Tₙ₋₃`, together with positivity for `n ≥ 1`.
2. **Characteristic polynomial and Cardano roots**: `tribonacciCharPoly = X ^ 3 - X ^ 2 - X - 1`
   over `ℚ`, its irreducibility, the explicit Cardano real root `tribonacciAlpha` and complex
   conjugate roots `tribonacciBeta` and `tribonacciGamma`, their cubic polynomial factorization,
   norm relation `‖β‖ = ‖γ‖ = α ^ (-1/2)`, monotonic cubic comparison helpers on `(1, ∞)`, and
   sharp numerical enclosures `1.839 < α < 1.840` and `0.737 < ‖β‖ = ‖γ‖ < 0.738`.
3. **Binet formulas and analytic bounds**: both the derivative-residue Binet formula
   `Tₙ = g(α) α ^ n + e(n)` (`g(λ) = λ / (3 λ ^ 2 - 2 λ - 1)`) for all `n : ℕ` and the
   Dresden–Du formula `Tₙ = C_α α ^ (n - 1) + C_β β ^ (n - 1) + C_γ γ ^ (n - 1)` for `n ≥ 1`,
   equivalent rational and `ℚ(α)`-basis forms of `g(α)`, error bounds `|e(n)| < 0.384 < 0.4` and
   `|Tₙ - C_α α ^ (n - 1)| < 1 / 2`, and two-sided power bounds `α ^ (n - 2) ≤ Tₙ ≤ α ^ (n - 1)`.
4. **Number field, Galois group, conjugate embedding, and logarithmic Weil heights**: the cubic
   number field `tribonacciField = ℚ⟮α⟯` of degree `3`, complex conjugate embedding
   `tribonacciConjHom : ℚ⟮α⟯ →+* ℂ` sending `α ↦ β` and `g(α) ↦ g(β)`, splitting field degree `6`
   and Galois group isomorphism `tribonacciCharPoly.Gal ≃* Equiv.Perm (Fin 3)`, and exact primitive
   minimal polynomial `44 X ^ 3 - 2 X - 1` and absolute logarithmic Weil heights
   `h(g(α)) = log 44 / 3` and `h(α) = log α / 3`.

## Main declarations

- `Papers.arxiv_2610_15770.tribonacci`, `Papers.arxiv_2610_15770.tribonacci_rec`,
  `Papers.arxiv_2610_15770.tribonacci_pos`: Tribonacci sequence and recurrence properties.
- `Papers.arxiv_2610_15770.tribonacciCharPoly`,
  `Papers.arxiv_2610_15770.irreducible_tribonacciCharPoly`,
  `Papers.arxiv_2610_15770.tribonacciAlpha`, `Papers.arxiv_2610_15770.tribonacciBeta`,
  `Papers.arxiv_2610_15770.tribonacciGamma`: characteristic polynomial and Cardano roots.
- `Papers.arxiv_2610_15770.tribonacciGAlpha`, `Papers.arxiv_2610_15770.tribonacciGBeta`,
  `Papers.arxiv_2610_15770.tribonacciGGamma`, `Papers.arxiv_2610_15770.tribonacciError`,
  `Papers.arxiv_2610_15770.tribonacci_binet`,
  `Papers.arxiv_2610_15770.tribonacci_dresden_binet`,
  `Papers.arxiv_2610_15770.abs_tribonacci_sub_dresden_lt_half`,
  `Papers.arxiv_2610_15770.tribonacci_pow_bounds`: Binet formulas, error bounds, and power bounds.
- `Papers.arxiv_2610_15770.tribonacciField`, `Papers.arxiv_2610_15770.finrank_tribonacciField`,
  `Papers.arxiv_2610_15770.tribonacciConjHom`,
  `Papers.arxiv_2610_15770.finrank_splittingField_tribonacciCharPoly`,
  `Papers.arxiv_2610_15770.nonempty_gal_tribonacciCharPoly_mulEquiv_perm_fin_three`: cubic field,
  conjugate embedding, splitting field degree, and symmetric Galois group.
- `Papers.arxiv_2610_15770.primitiveMinpoly_tribonacciGAlpha`,
  `Papers.arxiv_2610_15770.minpoly_tribonacciGAlpha`,
  `Papers.arxiv_2610_15770.absLogHeight₁_tribonacciGAlpha`,
  `Papers.arxiv_2610_15770.absLogHeight₁_tribonacciAlpha`: minimal polynomial and absolute
  logarithmic Weil heights of `g(α)` and `α`.

## Source correspondence

- `tribonacci_palindrome_concatenation_v4.tex`, Abstract and
  Section 2.1: Eqs. (2)–(5) and Lemma 2.1.

## Formalization notes

None in this section.
-/

public section

open Polynomial IntermediateField
open scoped ComplexConjugate

namespace Papers.arxiv_2610_15770

/-! ### 1. Tribonacci Sequence -/

/-- The Tribonacci sequence `(Tₙ)ₙ≥₀` defined by `T₀ = 0`, `T₁ = 1`, `T₂ = 1`, and
`Tₙ₊₃ = Tₙ₊₂ + Tₙ₊₁ + Tₙ`. -/
def tribonacci : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n

/-- Initial value `T₀ = 0`. -/
@[simp, grind =]
theorem tribonacci_zero : tribonacci 0 = 0 := by rfl

/-- Initial value `T₁ = 1`. -/
@[simp, grind =]
theorem tribonacci_one : tribonacci 1 = 1 := by rfl

/-- Initial value `T₂ = 1`. -/
@[simp, grind =]
theorem tribonacci_two : tribonacci 2 = 1 := by rfl

/-- Three-term shift recurrence `Tₙ₊₃ = Tₙ₊₂ + Tₙ₊₁ + Tₙ`. -/
@[simp, grind =]
theorem tribonacci_add_three (n : ℕ) :
    tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n := by rfl

/-- Value `T₃ = 2`. -/
@[grind =]
theorem tribonacci_three : tribonacci 3 = 2 := by rfl

/-- Subtraction-indexed recurrence `Tₙ = Tₙ₋₁ + Tₙ₋₂ + Tₙ₋₃` for `n ≥ 4` (in fact all `n ≥ 3`). -/
theorem tribonacci_rec {n : ℕ} (hn : 4 ≤ n) :
    tribonacci n = tribonacci (n - 1) + tribonacci (n - 2) + tribonacci (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp

/-- Every Tribonacci number `Tₙ` with `1 ≤ n` is strictly positive. -/
theorem tribonacci_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tribonacci n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k + 4 =>
      have h1 : 0 < tribonacci (k + 1 + 2) := ih (k + 1 + 2) (by omega) (by omega)
      rw [show k + 4 = (k + 1) + 3 by omega, tribonacci_add_three]
      omega

/-! ### 2. Characteristic Polynomial and Cardano Roots -/

/-- Characteristic polynomial `Ψ(X) = X ^ 3 - X ^ 2 - X - 1` of the Tribonacci sequence over `ℚ`. -/
noncomputable def tribonacciCharPoly : ℚ[X] :=
  X ^ 3 - X ^ 2 - X - 1

/-- Unfolding lemma for `tribonacciCharPoly`. -/
theorem tribonacciCharPoly_def :
    tribonacciCharPoly = X ^ 3 - X ^ 2 - X - 1 := by rfl

/-- `tribonacciCharPoly` is monic. -/
theorem monic_tribonacciCharPoly : tribonacciCharPoly.Monic := by
  rw [tribonacciCharPoly_def]
  monicity!

/-- `tribonacciCharPoly` has degree `3`. -/
@[simp]
theorem natDegree_tribonacciCharPoly : tribonacciCharPoly.natDegree = 3 := by
  rw [tribonacciCharPoly_def]
  compute_degree!

/-- The Tribonacci characteristic polynomial `X ^ 3 - X ^ 2 - X - 1` is irreducible over `ℚ`. -/
theorem irreducible_tribonacciCharPoly : Irreducible tribonacciCharPoly := by
  have h := Polynomial.Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    (g := (X ^ 3 - X ^ 2 - X - 1 : ℤ[X])) (by monicity!) (by compute_degree!) fun m hm => by
      have h3 := congrArg (Int.cast : ℤ → ZMod 3) hm
      push_cast [eval_sub, eval_pow, eval_X, eval_one] at h3
      generalize (m : ZMod 3) = y at h3
      revert y
      decide
  simpa [tribonacciCharPoly_def] using h

/-- Positive real root `α = (1 + (19 + 3√33)^(1/3) + (19 - 3√33)^(1/3)) / 3` of
`X ^ 3 - X ^ 2 - X - 1`. -/
noncomputable def tribonacciAlpha : ℝ :=
  (1 + (19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) + (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) / 3

/-- Unfolding lemma for `tribonacciAlpha`. -/
theorem tribonacciAlpha_def :
    tribonacciAlpha =
      (1 + (19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) +
        (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) / 3 := by rfl

/-- Complex root `β` of `X ^ 3 - X ^ 2 - X - 1` with positive imaginary part. -/
noncomputable def tribonacciBeta : ℂ :=
  (((2 - (19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) -
      (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) / 6 : ℝ) : ℂ) +
    ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I *
      ((((19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) -
        (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ)

/-- Unfolding lemma for `tribonacciBeta`. -/
theorem tribonacciBeta_def :
    tribonacciBeta =
      (((2 - (19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) -
          (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) / 6 : ℝ) : ℂ) +
        ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I *
          ((((19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) -
            (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) := by rfl

/-- Complex root `γ` of `X ^ 3 - X ^ 2 - X - 1` with negative imaginary part. -/
noncomputable def tribonacciGamma : ℂ :=
  (((2 - (19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) -
      (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) / 6 : ℝ) : ℂ) -
    ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I *
      ((((19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) -
        (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ)

/-- Unfolding lemma for `tribonacciGamma`. -/
theorem tribonacciGamma_def :
    tribonacciGamma =
      (((2 - (19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) -
          (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) / 6 : ℝ) : ℂ) -
        ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I *
          ((((19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) -
            (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) := by rfl

private noncomputable def cardanoU : ℝ :=
  (19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)

private noncomputable def cardanoV : ℝ :=
  (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)

private lemma nineteen_sub_three_sqrt_pos : 0 < 19 - 3 * Real.sqrt 33 := by
  have hsq : (3 * Real.sqrt 33) ^ 2 < 19 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt : 3 * Real.sqrt 33 < 19 := by
    nlinarith [Real.sqrt_nonneg 33]
  linarith

private lemma cardanoU_pos : 0 < cardanoU := by
  unfold cardanoU
  positivity

private lemma cardanoV_pos : 0 < cardanoV := by
  unfold cardanoV
  exact Real.rpow_pos_of_pos nineteen_sub_three_sqrt_pos _

private lemma cardanoU_cubed : cardanoU ^ 3 = 19 + 3 * Real.sqrt 33 := by
  unfold cardanoU
  have hpos : (0 : ℝ) ≤ 19 + 3 * Real.sqrt 33 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

private lemma cardanoV_cubed : cardanoV ^ 3 = 19 - 3 * Real.sqrt 33 := by
  unfold cardanoV
  rw [← Real.rpow_natCast, ← Real.rpow_mul nineteen_sub_three_sqrt_pos.le]
  norm_num

private lemma cardano_sum_cubes : cardanoU ^ 3 + cardanoV ^ 3 = 38 := by
  rw [cardanoU_cubed, cardanoV_cubed]
  ring

private lemma cardano_mul : cardanoU * cardanoV = 4 := by
  have hpow : (cardanoU * cardanoV) ^ 3 = 4 ^ 3 := by
    rw [mul_pow, cardanoU_cubed, cardanoV_cubed]
    calc
      (19 + 3 * Real.sqrt 33) * (19 - 3 * Real.sqrt 33)
          = 19 ^ 2 - 9 * (Real.sqrt 33) ^ 2 := by ring
      _ = 4 ^ 3 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
  have hnn : 0 ≤ cardanoU * cardanoV := mul_nonneg cardanoU_pos.le cardanoV_pos.le
  exact (pow_left_inj₀ hnn (by norm_num) (by decide : 3 ≠ 0)).mp hpow

private lemma cardanoV_lt_cardanoU : cardanoV < cardanoU := by
  unfold cardanoV cardanoU
  have hlt : 19 - 3 * Real.sqrt 33 < 19 + 3 * Real.sqrt 33 := by
    have : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact Real.rpow_lt_rpow nineteen_sub_three_sqrt_pos.le hlt (by norm_num)

/-- `tribonacciGamma` is the complex conjugate of `tribonacciBeta`. -/
theorem tribonacciGamma_eq_conj : tribonacciGamma = conj tribonacciBeta := by
  rw [tribonacciBeta_def, tribonacciGamma_def]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  ring

/-- `tribonacciBeta` is the complex conjugate of `tribonacciGamma`. -/
theorem tribonacciBeta_eq_conj : tribonacciBeta = conj tribonacciGamma := by
  rw [tribonacciGamma_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- `tribonacciAlpha` is a root of `x ^ 3 - x ^ 2 - x - 1 = 0`. -/
theorem tribonacciAlpha_cubic :
    tribonacciAlpha ^ 3 - tribonacciAlpha ^ 2 - tribonacciAlpha - 1 = 0 := by
  have hα : tribonacciAlpha = (1 + cardanoU + cardanoV) / 3 := rfl
  have hsum := cardano_sum_cubes
  have hmul := cardano_mul
  rw [hα]
  linear_combination (1 / 27 : ℝ) * hsum + ((cardanoU + cardanoV) / 9 : ℝ) * hmul

/-- Equivalent recurrence form `α ^ 3 = α ^ 2 + α + 1` for `tribonacciAlpha`. -/
theorem tribonacciAlpha_pow_three :
    tribonacciAlpha ^ 3 = tribonacciAlpha ^ 2 + tribonacciAlpha + 1 := by
  linarith [tribonacciAlpha_cubic]

/-- Vieta sum `α + β + γ = 1` over `ℂ`. -/
theorem tribonacci_roots_sum :
    (tribonacciAlpha : ℂ) + tribonacciBeta + tribonacciGamma = 1 := by
  rw [tribonacciAlpha_def, tribonacciBeta_def, tribonacciGamma_def]
  push_cast
  ring

/-- Vieta sum of pairs `β + γ = 1 - α`. -/
private lemma tribonacciBeta_add_gamma :
    tribonacciBeta + tribonacciGamma = 1 - (tribonacciAlpha : ℂ) := by
  linear_combination tribonacci_roots_sum

/-- Product of the complex conjugate roots `β * γ = 1 / α` in real coordinates. -/
private lemma tribonacciBeta_mul_gamma_real :
    ((2 - cardanoU - cardanoV) / 6) ^ 2 +
      (Real.sqrt 3 / 6 * (cardanoU - cardanoV)) ^ 2 =
        ((cardanoU + cardanoV) ^ 2 - (cardanoU + cardanoV) - 11) / 9 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul := cardano_mul
  linear_combination (1 / 36 : ℝ) * (cardanoU - cardanoV) ^ 2 * h3 - (1 / 3 : ℝ) * hmul

/-- Norm-squared formula `α * ‖β‖ ^ 2 = 1`. -/
theorem tribonacciAlpha_mul_norm_beta_sq :
    tribonacciAlpha * ‖tribonacciBeta‖ ^ 2 = 1 := by
  have hnorm : ‖tribonacciBeta‖ ^ 2 =
      ((2 - cardanoU - cardanoV) / 6) ^ 2 + (Real.sqrt 3 / 6 * (cardanoU - cardanoV)) ^ 2 := by
    have hb : tribonacciBeta =
        ⟨(2 - cardanoU - cardanoV) / 6, Real.sqrt 3 / 6 * (cardanoU - cardanoV)⟩ := by
      apply Complex.ext <;> simp [tribonacciBeta_def, cardanoU, cardanoV]
    rw [hb, Complex.sq_norm, Complex.normSq_mk]
    ring
  rw [hnorm, tribonacciBeta_mul_gamma_real]
  have hα : tribonacciAlpha = (1 + cardanoU + cardanoV) / 3 := rfl
  have hsum := cardano_sum_cubes
  have hmul := cardano_mul
  rw [hα]
  linear_combination (1 / 27 : ℝ) * hsum + ((cardanoU + cardanoV) / 9 : ℝ) * hmul

/-- Vieta product `β * γ = ‖β‖ ^ 2` over `ℂ`. -/
theorem tribonacciBeta_mul_gamma_eq_norm_sq :
    tribonacciBeta * tribonacciGamma = (‖tribonacciBeta‖ ^ 2 : ℝ) := by
  rw [tribonacciGamma_eq_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Vieta full product `α * β * γ = 1` over `ℂ`. -/
theorem tribonacci_roots_prod :
    (tribonacciAlpha : ℂ) * tribonacciBeta * tribonacciGamma = 1 := by
  rw [mul_assoc, tribonacciBeta_mul_gamma_eq_norm_sq]
  exact_mod_cast tribonacciAlpha_mul_norm_beta_sq

/-- Vieta symmetric pair sum `α * β + α * γ + β * γ = -1` over `ℂ`. -/
theorem tribonacci_roots_pair_sum :
    (tribonacciAlpha : ℂ) * tribonacciBeta + (tribonacciAlpha : ℂ) * tribonacciGamma +
      tribonacciBeta * tribonacciGamma = -1 := by
  have hsum : tribonacciBeta + tribonacciGamma = 1 - (tribonacciAlpha : ℂ) :=
    tribonacciBeta_add_gamma
  have hprod : (tribonacciAlpha : ℂ) * (tribonacciBeta * tribonacciGamma) = 1 := by
    simpa [mul_assoc] using tribonacci_roots_prod
  have hcub : (tribonacciAlpha : ℂ) ^ 3 - (tribonacciAlpha : ℂ) ^ 2 -
      (tribonacciAlpha : ℂ) - 1 = 0 := by
    exact_mod_cast tribonacciAlpha_cubic
  have hα0 : (tribonacciAlpha : ℂ) ≠ 0 := fun h0 => by
    rw [h0] at hprod
    simp at hprod
  apply mul_left_cancel₀ hα0
  calc
    (tribonacciAlpha : ℂ) *
        ((tribonacciAlpha : ℂ) * tribonacciBeta + (tribonacciAlpha : ℂ) * tribonacciGamma +
          tribonacciBeta * tribonacciGamma)
        = (tribonacciAlpha : ℂ) ^ 2 * (tribonacciBeta + tribonacciGamma) +
            (tribonacciAlpha : ℂ) * (tribonacciBeta * tribonacciGamma) := by ring
    _ = (tribonacciAlpha : ℂ) ^ 2 * (1 - (tribonacciAlpha : ℂ)) + 1 := by rw [hsum, hprod]
    _ = (tribonacciAlpha : ℂ) * (-1) -
          ((tribonacciAlpha : ℂ) ^ 3 - (tribonacciAlpha : ℂ) ^ 2 -
            (tribonacciAlpha : ℂ) - 1) := by ring
    _ = (tribonacciAlpha : ℂ) * (-1) := by rw [hcub, sub_zero]

/-- Complete linear factorization of `tribonacciCharPoly` over `ℂ` into `(X - α)(X - β)(X - γ)`. -/
theorem map_tribonacciCharPoly_complex :
    tribonacciCharPoly.map (algebraMap ℚ ℂ) =
      (X - C (tribonacciAlpha : ℂ)) * (X - C tribonacciBeta) * (X - C tribonacciGamma) := by
  have hs1 := tribonacci_roots_sum
  have hs2 := tribonacci_roots_pair_sum
  have hs3 := tribonacci_roots_prod
  rw [tribonacciCharPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hpoly :
      (X - C (tribonacciAlpha : ℂ)) * (X - C tribonacciBeta) * (X - C tribonacciGamma) =
        X ^ 3 - C ((tribonacciAlpha : ℂ) + tribonacciBeta + tribonacciGamma) * X ^ 2 +
          C ((tribonacciAlpha : ℂ) * tribonacciBeta + (tribonacciAlpha : ℂ) * tribonacciGamma +
            tribonacciBeta * tribonacciGamma) * X -
          C ((tribonacciAlpha : ℂ) * tribonacciBeta * tribonacciGamma) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly, hs1, hs2, hs3]
  simp only [map_one, map_neg, one_mul]
  ring

/-- `tribonacciBeta` is a root of `z ^ 3 - z ^ 2 - z - 1 = 0`. -/
theorem tribonacciBeta_cubic :
    tribonacciBeta ^ 3 - tribonacciBeta ^ 2 - tribonacciBeta - 1 = 0 := by
  have h := congrArg (eval tribonacciBeta) map_tribonacciCharPoly_complex
  simpa [tribonacciCharPoly_def] using h

/-- `tribonacciGamma` is a root of `z ^ 3 - z ^ 2 - z - 1 = 0`. -/
theorem tribonacciGamma_cubic :
    tribonacciGamma ^ 3 - tribonacciGamma ^ 2 - tribonacciGamma - 1 = 0 := by
  have h := congrArg (eval tribonacciGamma) map_tribonacciCharPoly_complex
  simpa [tribonacciCharPoly_def] using h

/-- Equivalent recurrence form `β ^ 3 = β ^ 2 + β + 1`. -/
theorem tribonacciBeta_pow_three :
    tribonacciBeta ^ 3 = tribonacciBeta ^ 2 + tribonacciBeta + 1 := by
  linear_combination tribonacciBeta_cubic

/-- Equivalent recurrence form `γ ^ 3 = γ ^ 2 + γ + 1`. -/
theorem tribonacciGamma_pow_three :
    tribonacciGamma ^ 3 = tribonacciGamma ^ 2 + tribonacciGamma + 1 := by
  linear_combination tribonacciGamma_cubic

/-- `tribonacciBeta` has strictly positive imaginary part, hence is non-real. -/
theorem tribonacciBeta_im_pos : 0 < tribonacciBeta.im := by
  have hb : tribonacciBeta.im = Real.sqrt 3 / 6 * (cardanoU - cardanoV) := by
    simp [tribonacciBeta_def, cardanoU, cardanoV]
  rw [hb]
  exact mul_pos (by positivity) (sub_pos.mpr cardanoV_lt_cardanoU)

/-- `tribonacciGamma` has strictly negative imaginary part, hence is non-real. -/
theorem tribonacciGamma_im_neg : tribonacciGamma.im < 0 := by
  rw [tribonacciGamma_eq_conj, Complex.conj_im]
  linarith [tribonacciBeta_im_pos]

/-- The three roots `(α : ℂ)`, `β`, `γ` are pairwise distinct. -/
theorem tribonacci_roots_pairwise_ne :
    (tribonacciAlpha : ℂ) ≠ tribonacciBeta ∧
      (tribonacciAlpha : ℂ) ≠ tribonacciGamma ∧
      tribonacciBeta ≠ tribonacciGamma := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have him := congrArg Complex.im h
    simp at him
    linarith [tribonacciBeta_im_pos]
  · intro h
    have him := congrArg Complex.im h
    simp at him
    linarith [tribonacciGamma_im_neg]
  · intro h
    have him := congrArg Complex.im h
    linarith [tribonacciBeta_im_pos, tribonacciGamma_im_neg]

/-- `tribonacciAlpha` is strictly greater than `1`. -/
theorem one_lt_tribonacciAlpha : 1 < tribonacciAlpha := by
  have hsum : 2 < cardanoU + cardanoV := by
    have hpos := cardanoU_pos
    have hpos' := cardanoV_pos
    have hmul := cardano_mul
    nlinarith [sq_nonneg (cardanoU - cardanoV)]
  have hα : tribonacciAlpha = (1 + cardanoU + cardanoV) / 3 := rfl
  linarith

/-- `tribonacciAlpha` is strictly positive. -/
theorem tribonacciAlpha_pos : 0 < tribonacciAlpha :=
  zero_lt_one.trans one_lt_tribonacciAlpha

/-- Uniqueness of the real root of `x ^ 3 - x ^ 2 - x - 1 = 0`. -/
theorem eq_tribonacciAlpha_of_cubic {x : ℝ} (hx : x ^ 3 - x ^ 2 - x - 1 = 0) :
    x = tribonacciAlpha := by
  have hxc : (x : ℂ) ^ 3 - (x : ℂ) ^ 2 - (x : ℂ) - 1 = 0 := by exact_mod_cast hx
  have heval : eval (x : ℂ) (tribonacciCharPoly.map (algebraMap ℚ ℂ)) = 0 := by
    simpa [tribonacciCharPoly_def] using hxc
  rw [map_tribonacciCharPoly_complex] at heval
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at heval
  rcases heval with (h | h) | h
  · exact Complex.ofReal_injective h
  · exfalso
    have him := congrArg Complex.im h
    simp at him
    linarith [tribonacciBeta_im_pos]
  · exfalso
    have him := congrArg Complex.im h
    simp at him
    linarith [tribonacciGamma_im_neg]

/-- Monotonicity helper: since `x ^ 3 - x ^ 2 - x - 1` is strictly increasing on `[1, ∞)` (its
derivative `(3x + 1)(x - 1)` is positive for `x > 1`), any `x ≥ 0` with `x ^ 3 - x ^ 2 - x - 1 < 0`
satisfies `x < tribonacciAlpha`. -/
theorem tribonacciAlpha_gt_of_eval_neg {x : ℝ} (hx0 : 0 ≤ x)
    (heval : x ^ 3 - x ^ 2 - x - 1 < 0) : x < tribonacciAlpha := by
  have hdiff :
      x ^ 3 - x ^ 2 - x - 1 =
        (x - tribonacciAlpha) *
          (x ^ 2 + (tribonacciAlpha - 1) * x + (tribonacciAlpha ^ 2 - tribonacciAlpha - 1)) := by
    linear_combination tribonacciAlpha_cubic
  have hquad_pos :
      0 < x ^ 2 + (tribonacciAlpha - 1) * x + (tribonacciAlpha ^ 2 - tribonacciAlpha - 1) := by
    have hconst : 0 < tribonacciAlpha ^ 2 - tribonacciAlpha - 1 := by
      have hα := tribonacciAlpha_pos
      have hcub := tribonacciAlpha_cubic
      have : tribonacciAlpha * (tribonacciAlpha ^ 2 - tribonacciAlpha - 1) = 1 := by linarith
      nlinarith
    have hα1 : 0 < tribonacciAlpha - 1 := sub_pos.mpr one_lt_tribonacciAlpha
    nlinarith [sq_nonneg x]
  rw [hdiff] at heval
  have hneg : x - tribonacciAlpha < 0 := by nlinarith
  linarith

/-- Monotonicity helper: any `x : ℝ` with `0 < x ^ 3 - x ^ 2 - x - 1` satisfies
`tribonacciAlpha < x` (indeed for `x ≤ 0`, `x ^ 3 - x ^ 2 - x - 1 < 0`, so `x > 0` is automatic). -/
theorem tribonacciAlpha_lt_of_eval_pos {x : ℝ}
    (heval : 0 < x ^ 3 - x ^ 2 - x - 1) : tribonacciAlpha < x := by
  have hx0 : 0 < x := by
    by_contra! hle
    have h1 : x ^ 3 ≤ 0 := by
      have : x ^ 2 ≥ 0 := sq_nonneg x
      nlinarith
    have h2 : -x ^ 2 - x - 1 < 0 := by
      nlinarith [sq_nonneg (x + 1 / 2)]
    linarith
  have hdiff :
      x ^ 3 - x ^ 2 - x - 1 =
        (x - tribonacciAlpha) *
          (x ^ 2 + (tribonacciAlpha - 1) * x + (tribonacciAlpha ^ 2 - tribonacciAlpha - 1)) := by
    linear_combination tribonacciAlpha_cubic
  have hquad_pos :
      0 < x ^ 2 + (tribonacciAlpha - 1) * x + (tribonacciAlpha ^ 2 - tribonacciAlpha - 1) := by
    have hconst : 0 < tribonacciAlpha ^ 2 - tribonacciAlpha - 1 := by
      have hcub := tribonacciAlpha_cubic
      have : tribonacciAlpha * (tribonacciAlpha ^ 2 - tribonacciAlpha - 1) = 1 := by linarith
      nlinarith [tribonacciAlpha_pos]
    have hα1 : 0 < tribonacciAlpha - 1 := sub_pos.mpr one_lt_tribonacciAlpha
    nlinarith [sq_nonneg x]
  rw [hdiff] at heval
  have hpos : 0 < x - tribonacciAlpha := by nlinarith
  linarith

/-- Numerical enclosure `1.839 < tribonacciAlpha < 1.840` (tightened internally to
`1.839286 < α < 1.839287`). -/
theorem tribonacciAlpha_bounds_tight :
    (1.839286 : ℝ) < tribonacciAlpha ∧ tribonacciAlpha < (1.839287 : ℝ) := by
  exact ⟨tribonacciAlpha_gt_of_eval_neg (by norm_num) (by norm_num),
    tribonacciAlpha_lt_of_eval_pos (by norm_num)⟩

/-- Paper numerical enclosure `1.839 < tribonacciAlpha < 1.840`. -/
theorem tribonacciAlpha_bounds :
    (1.839 : ℝ) < tribonacciAlpha ∧ tribonacciAlpha < (1.840 : ℝ) := by
  obtain ⟨hl, hu⟩ := tribonacciAlpha_bounds_tight
  exact ⟨by linarith, by linarith⟩

/-- Exact norm identity `‖tribonacciBeta‖ = tribonacciAlpha ^ (-1/2 : ℝ)`. -/
theorem norm_tribonacciBeta : ‖tribonacciBeta‖ = tribonacciAlpha ^ (-(1 / 2 : ℝ)) := by
  have hαpos := tribonacciAlpha_pos
  have hsq : ‖tribonacciBeta‖ ^ 2 = (tribonacciAlpha ^ (-(1 / 2 : ℝ))) ^ 2 := by
    have h1 : ‖tribonacciBeta‖ ^ 2 = tribonacciAlpha⁻¹ := by
      apply mul_left_cancel₀ hαpos.ne'
      rw [tribonacciAlpha_mul_norm_beta_sq, mul_inv_cancel₀ hαpos.ne']
    rw [h1, ← Real.rpow_natCast (tribonacciAlpha ^ _), ← Real.rpow_mul hαpos.le]
    norm_num
    exact (Real.rpow_neg_one tribonacciAlpha).symm
  have hrpos : 0 ≤ tribonacciAlpha ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hαpos.le _
  exact (sq_eq_sq₀ (norm_nonneg _) hrpos).mp hsq

/-- Exact norm identity `‖tribonacciGamma‖ = ‖tribonacciBeta‖`. -/
@[simp]
theorem norm_tribonacciGamma_eq_beta : ‖tribonacciGamma‖ = ‖tribonacciBeta‖ := by
  rw [tribonacciGamma_eq_conj, Complex.norm_conj]

/-- Exact norm identity `‖tribonacciGamma‖ = tribonacciAlpha ^ (-1/2 : ℝ)`. -/
theorem norm_tribonacciGamma : ‖tribonacciGamma‖ = tribonacciAlpha ^ (-(1 / 2 : ℝ)) := by
  rw [norm_tribonacciGamma_eq_beta, norm_tribonacciBeta]

/-- Tight numerical enclosure `0.737 < ‖tribonacciBeta‖ < 0.7374` (hence `< 0.738`). -/
theorem norm_tribonacciBeta_bounds_tight :
    (0.737 : ℝ) < ‖tribonacciBeta‖ ∧ ‖tribonacciBeta‖ < (0.7374 : ℝ) := by
  obtain ⟨hl, hu⟩ := tribonacciAlpha_bounds_tight
  have hprod := tribonacciAlpha_mul_norm_beta_sq
  have hb0 : 0 ≤ ‖tribonacciBeta‖ := norm_nonneg _
  constructor
  · have hsq : (0.737 : ℝ) ^ 2 < ‖tribonacciBeta‖ ^ 2 := by nlinarith
    nlinarith
  · have hsq : ‖tribonacciBeta‖ ^ 2 < (0.7374 : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- Paper numerical enclosure `0.737 < ‖tribonacciBeta‖ < 0.738`. -/
theorem norm_tribonacciBeta_bounds :
    (0.737 : ℝ) < ‖tribonacciBeta‖ ∧ ‖tribonacciBeta‖ < (0.738 : ℝ) := by
  obtain ⟨hl, hu⟩ := norm_tribonacciBeta_bounds_tight
  exact ⟨hl, by linarith⟩

/-- `tribonacciBeta` lies strictly inside the unit circle (`‖β‖ < 1`). -/
theorem norm_tribonacciBeta_lt_one : ‖tribonacciBeta‖ < 1 := by
  linarith [norm_tribonacciBeta_bounds.2]

/-- `tribonacciGamma` lies strictly inside the unit circle (`‖γ‖ < 1`). -/
theorem norm_tribonacciGamma_lt_one : ‖tribonacciGamma‖ < 1 := by
  rw [norm_tribonacciGamma_eq_beta]
  exact norm_tribonacciBeta_lt_one

/-! ### 3. Binet Formulas, Error Bounds, and Power Bounds -/

/-- Dominant Binet coefficient `g(α) = α / (3 α ^ 2 - 2 α - 1)`. -/
noncomputable def tribonacciGAlpha : ℝ :=
  tribonacciAlpha / (3 * tribonacciAlpha ^ 2 - 2 * tribonacciAlpha - 1)

/-- Unfolding lemma for `tribonacciGAlpha`. -/
theorem tribonacciGAlpha_def :
    tribonacciGAlpha =
      tribonacciAlpha / (3 * tribonacciAlpha ^ 2 - 2 * tribonacciAlpha - 1) := by rfl

/-- Complex Binet coefficient `g(β) = β / (3 β ^ 2 - 2 β - 1)`. -/
noncomputable def tribonacciGBeta : ℂ :=
  tribonacciBeta / (3 * tribonacciBeta ^ 2 - 2 * tribonacciBeta - 1)

/-- Unfolding lemma for `tribonacciGBeta`. -/
theorem tribonacciGBeta_def :
    tribonacciGBeta =
      tribonacciBeta / (3 * tribonacciBeta ^ 2 - 2 * tribonacciBeta - 1) := by rfl

/-- Complex Binet coefficient `g(γ) = γ / (3 γ ^ 2 - 2 γ - 1)`. -/
noncomputable def tribonacciGGamma : ℂ :=
  tribonacciGamma / (3 * tribonacciGamma ^ 2 - 2 * tribonacciGamma - 1)

/-- Unfolding lemma for `tribonacciGGamma`. -/
theorem tribonacciGGamma_def :
    tribonacciGGamma =
      tribonacciGamma / (3 * tribonacciGamma ^ 2 - 2 * tribonacciGamma - 1) := by rfl

/-- Real Binet error term `e(n) = 2 Re(g(β) β ^ n)`. -/
noncomputable def tribonacciError (n : ℕ) : ℝ :=
  2 * (tribonacciGBeta * tribonacciBeta ^ n).re

/-- Unfolding lemma for `tribonacciError`. -/
theorem tribonacciError_def (n : ℕ) :
    tribonacciError n = 2 * (tribonacciGBeta * tribonacciBeta ^ n).re := by rfl

/-- Universal algebraic identities for `g(λ) = λ / (3 λ ^ 2 - 2 λ - 1)` at any root `λ` of
`λ ^ 3 - λ ^ 2 - λ - 1 = 0` in a characteristic-zero field. -/
private lemma root_psi_identities {K : Type*} [Field K] [CharZero K] {x : K}
    (hx : x ^ 3 - x ^ 2 - x - 1 = 0) :
    3 * x ^ 2 - 2 * x - 1 ≠ 0 ∧
      -x ^ 2 + 4 * x - 1 ≠ 0 ∧
      4 * x - 6 ≠ 0 ∧
      x / (3 * x ^ 2 - 2 * x - 1) = (-4 - 3 * x + 5 * x ^ 2) / 22 ∧
      x / (3 * x ^ 2 - 2 * x - 1) = 1 / (-x ^ 2 + 4 * x - 1) ∧
      (x - 1) / (4 * x - 6) = x * (x / (3 * x ^ 2 - 2 * x - 1)) ∧
      44 * (x / (3 * x ^ 2 - 2 * x - 1)) ^ 3 - 2 * (x / (3 * x ^ 2 - 2 * x - 1)) - 1 = 0 := by
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0] at hx
    norm_num at hx
  have h22 : (22 : K) ≠ 0 := by norm_num
  have hbez1 : (3 * x ^ 2 - 2 * x - 1) * (-4 - 3 * x + 5 * x ^ 2) =
      22 * x + (15 * x - 4) * (x ^ 3 - x ^ 2 - x - 1) := by ring
  rw [hx, mul_zero, add_zero] at hbez1
  have hden1 : 3 * x ^ 2 - 2 * x - 1 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hbez1
    exact mul_ne_zero h22 hx0 hbez1.symm
  have hbez2 : x * (-x ^ 2 + 4 * x - 1) =
      3 * x ^ 2 - 2 * x - 1 - (x ^ 3 - x ^ 2 - x - 1) := by ring
  rw [hx, sub_zero] at hbez2
  have hden2 : -x ^ 2 + 4 * x - 1 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hbez2
    exact hden1 hbez2.symm
  have hden3 : 4 * x - 6 ≠ 0 := by
    intro h0
    have hxval : x = 3 / 2 := by
      have h4 : (4 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h4
      linear_combination h0
    rw [hxval] at hx
    norm_num at hx
  have hg_basis : x / (3 * x ^ 2 - 2 * x - 1) = (-4 - 3 * x + 5 * x ^ 2) / 22 := by
    rw [div_eq_div_iff hden1 h22]
    linear_combination -(15 * x - 4) * hx
  have hg_inv : x / (3 * x ^ 2 - 2 * x - 1) = 1 / (-x ^ 2 + 4 * x - 1) := by
    rw [div_eq_div_iff hden1 hden2]
    linear_combination -hx
  have hg_dresden : (x - 1) / (4 * x - 6) = x * (x / (3 * x ^ 2 - 2 * x - 1)) := by
    rw [mul_div_assoc', div_eq_div_iff hden3 hden1]
    linear_combination -hx
  have hg_cubic :
      44 * (x / (3 * x ^ 2 - 2 * x - 1)) ^ 3 - 2 * (x / (3 * x ^ 2 - 2 * x - 1)) - 1 = 0 := by
    rw [hg_basis]
    linear_combination
      ((125 * x ^ 3 - 100 * x ^ 2 - 140 * x + 218) / 242 : K) * hx
  exact ⟨hden1, hden2, hden3, hg_basis, hg_inv, hg_dresden, hg_cubic⟩

/-- Polynomial basis expression `g(α) = (-4 - 3 α + 5 α ^ 2) / 22` in `ℚ(α)`. -/
theorem tribonacciGAlpha_eq_basis :
    tribonacciGAlpha = (-4 - 3 * tribonacciAlpha + 5 * tribonacciAlpha ^ 2) / 22 :=
  (root_psi_identities tribonacciAlpha_cubic).2.2.2.1

/-- Rational expression `g(α) = 1 / (-α ^ 2 + 4 α - 1)`. -/
theorem tribonacciGAlpha_eq_inv_quad :
    tribonacciGAlpha = 1 / (-tribonacciAlpha ^ 2 + 4 * tribonacciAlpha - 1) :=
  (root_psi_identities tribonacciAlpha_cubic).2.2.2.2.1

/-- Dresden–Du coefficient identity `(α - 1) / (4 α - 6) = α * g(α)`. -/
theorem dresdenCoeff_alpha_eq :
    (tribonacciAlpha - 1) / (4 * tribonacciAlpha - 6) = tribonacciAlpha * tribonacciGAlpha :=
  (root_psi_identities tribonacciAlpha_cubic).2.2.2.2.2.1

/-- Polynomial basis expression `g(β) = (-4 - 3 β + 5 β ^ 2) / 22`. -/
theorem tribonacciGBeta_eq_basis :
    tribonacciGBeta = (-4 - 3 * tribonacciBeta + 5 * tribonacciBeta ^ 2) / 22 :=
  (root_psi_identities tribonacciBeta_cubic).2.2.2.1

/-- Rational expression `g(β) = 1 / (-β ^ 2 + 4 β - 1)`. -/
theorem tribonacciGBeta_eq_inv_quad :
    tribonacciGBeta = 1 / (-tribonacciBeta ^ 2 + 4 * tribonacciBeta - 1) :=
  (root_psi_identities tribonacciBeta_cubic).2.2.2.2.1

/-- Dresden–Du coefficient identity `(β - 1) / (4 β - 6) = β * g(β)`. -/
theorem dresdenCoeff_beta_eq :
    (tribonacciBeta - 1) / (4 * tribonacciBeta - 6) = tribonacciBeta * tribonacciGBeta :=
  (root_psi_identities tribonacciBeta_cubic).2.2.2.2.2.1

/-- Polynomial basis expression `g(γ) = (-4 - 3 γ + 5 γ ^ 2) / 22`. -/
theorem tribonacciGGamma_eq_basis :
    tribonacciGGamma = (-4 - 3 * tribonacciGamma + 5 * tribonacciGamma ^ 2) / 22 :=
  (root_psi_identities tribonacciGamma_cubic).2.2.2.1

/-- Rational expression `g(γ) = 1 / (-γ ^ 2 + 4 γ - 1)`. -/
theorem tribonacciGGamma_eq_inv_quad :
    tribonacciGGamma = 1 / (-tribonacciGamma ^ 2 + 4 * tribonacciGamma - 1) :=
  (root_psi_identities tribonacciGamma_cubic).2.2.2.2.1

/-- Dresden–Du coefficient identity `(γ - 1) / (4 γ - 6) = γ * g(γ)`. -/
theorem dresdenCoeff_gamma_eq :
    (tribonacciGamma - 1) / (4 * tribonacciGamma - 6) = tribonacciGamma * tribonacciGGamma :=
  (root_psi_identities tribonacciGamma_cubic).2.2.2.2.2.1

/-- `tribonacciGGamma` is the complex conjugate of `tribonacciGBeta`. -/
theorem tribonacciGGamma_eq_conj : tribonacciGGamma = conj tribonacciGBeta := by
  rw [tribonacciGGamma_def, tribonacciGBeta_def, tribonacciGamma_eq_conj]
  simp only [map_div₀, map_sub, map_mul, map_pow, map_one, map_ofNat]

/-- `‖tribonacciGGamma‖ = ‖tribonacciGBeta‖`. -/
@[simp]
theorem norm_tribonacciGGamma_eq_beta : ‖tribonacciGGamma‖ = ‖tribonacciGBeta‖ := by
  rw [tribonacciGGamma_eq_conj, Complex.norm_conj]

/-- Complex conjugate sum form `(e(n) : ℂ) = g(β) β ^ n + g(γ) γ ^ n`. -/
theorem tribonacciError_coe_complex (n : ℕ) :
    (tribonacciError n : ℂ) =
      tribonacciGBeta * tribonacciBeta ^ n + tribonacciGGamma * tribonacciGamma ^ n := by
  rw [tribonacciError_def, tribonacciGGamma_eq_conj, tribonacciGamma_eq_conj, ← map_pow, ← map_mul]
  set z := tribonacciGBeta * tribonacciBeta ^ n
  apply Complex.ext
  · simp; ring
  · simp

/-- Complex Binet formula `(Tₙ : ℂ) = g(α) α ^ n + g(β) β ^ n + g(γ) γ ^ n` for all `n : ℕ`. -/
theorem tribonacci_binet_complex (n : ℕ) :
    (tribonacci n : ℂ) =
      (tribonacciGAlpha : ℂ) * (tribonacciAlpha : ℂ) ^ n +
        tribonacciGBeta * tribonacciBeta ^ n + tribonacciGGamma * tribonacciGamma ^ n := by
  have hgα : (tribonacciGAlpha : ℂ) =
      (-4 - 3 * (tribonacciAlpha : ℂ) + 5 * (tribonacciAlpha : ℂ) ^ 2) / 22 := by
    exact_mod_cast tribonacciGAlpha_eq_basis
  have hs1 := tribonacci_roots_sum
  have hs2 := tribonacci_roots_pair_sum
  have hp2 : (tribonacciAlpha : ℂ) ^ 2 + tribonacciBeta ^ 2 + tribonacciGamma ^ 2 = 3 := by
    calc
      (tribonacciAlpha : ℂ) ^ 2 + tribonacciBeta ^ 2 + tribonacciGamma ^ 2
          = ((tribonacciAlpha : ℂ) + tribonacciBeta + tribonacciGamma) ^ 2 -
              2 * ((tribonacciAlpha : ℂ) * tribonacciBeta +
                (tribonacciAlpha : ℂ) * tribonacciGamma + tribonacciBeta * tribonacciGamma) := by
            ring
      _ = 3 := by rw [hs1, hs2]; norm_num
  have hp3 : (tribonacciAlpha : ℂ) ^ 3 + tribonacciBeta ^ 3 + tribonacciGamma ^ 3 = 7 := by
    have ha3 : (tribonacciAlpha : ℂ) ^ 3 =
        (tribonacciAlpha : ℂ) ^ 2 + (tribonacciAlpha : ℂ) + 1 := by
      exact_mod_cast tribonacciAlpha_pow_three
    rw [ha3, tribonacciBeta_pow_three, tribonacciGamma_pow_three]
    linear_combination hp2 + hs1
  have hp4 : (tribonacciAlpha : ℂ) ^ 4 + tribonacciBeta ^ 4 + tribonacciGamma ^ 4 = 11 := by
    have ha3 : (tribonacciAlpha : ℂ) ^ 3 =
        (tribonacciAlpha : ℂ) ^ 2 + (tribonacciAlpha : ℂ) + 1 := by
      exact_mod_cast tribonacciAlpha_pow_three
    have ha4 : (tribonacciAlpha : ℂ) ^ 4 =
        (tribonacciAlpha : ℂ) ^ 3 + (tribonacciAlpha : ℂ) ^ 2 + (tribonacciAlpha : ℂ) := by
      linear_combination (tribonacciAlpha : ℂ) * ha3
    have hb4 : tribonacciBeta ^ 4 = tribonacciBeta ^ 3 + tribonacciBeta ^ 2 + tribonacciBeta := by
      linear_combination tribonacciBeta * tribonacciBeta_pow_three
    have hc4 : tribonacciGamma ^ 4 =
        tribonacciGamma ^ 3 + tribonacciGamma ^ 2 + tribonacciGamma := by
      linear_combination tribonacciGamma * tribonacciGamma_pow_three
    rw [ha4, hb4, hc4]
    linear_combination hp3 + hp2 + hs1
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [tribonacci_zero, Nat.cast_zero, pow_zero, mul_one, hgα,
        tribonacciGBeta_eq_basis, tribonacciGGamma_eq_basis]
      linear_combination (3 / 22 : ℂ) * hs1 - (5 / 22 : ℂ) * hp2
    | 1 =>
      simp only [tribonacci_one, Nat.cast_one, pow_one, hgα,
        tribonacciGBeta_eq_basis, tribonacciGGamma_eq_basis]
      linear_combination (4 / 22 : ℂ) * hs1 + (3 / 22 : ℂ) * hp2 - (5 / 22 : ℂ) * hp3
    | 2 =>
      simp only [tribonacci_two, Nat.cast_one, hgα,
        tribonacciGBeta_eq_basis, tribonacciGGamma_eq_basis]
      linear_combination (4 / 22 : ℂ) * hp2 + (3 / 22 : ℂ) * hp3 - (5 / 22 : ℂ) * hp4
    | m + 3 =>
      have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      have h2 := ih (m + 2) (by omega)
      rw [tribonacci_add_three]
      push_cast
      rw [h2, h1, h0]
      have ha : (tribonacciAlpha : ℂ) ^ (m + 3) =
          (tribonacciAlpha : ℂ) ^ (m + 2) + (tribonacciAlpha : ℂ) ^ (m + 1) +
            (tribonacciAlpha : ℂ) ^ m := by
        have ha3 : (tribonacciAlpha : ℂ) ^ 3 =
            (tribonacciAlpha : ℂ) ^ 2 + (tribonacciAlpha : ℂ) + 1 := by
          exact_mod_cast tribonacciAlpha_pow_three
        calc
          (tribonacciAlpha : ℂ) ^ (m + 3) =
              (tribonacciAlpha : ℂ) ^ m * (tribonacciAlpha : ℂ) ^ 3 := pow_add _ m 3
          _ = (tribonacciAlpha : ℂ) ^ (m + 2) + (tribonacciAlpha : ℂ) ^ (m + 1) +
                (tribonacciAlpha : ℂ) ^ m := by rw [ha3]; ring
      have hb : tribonacciBeta ^ (m + 3) =
          tribonacciBeta ^ (m + 2) + tribonacciBeta ^ (m + 1) + tribonacciBeta ^ m := by
        rw [pow_add _ m 3, tribonacciBeta_pow_three]; ring
      have hc : tribonacciGamma ^ (m + 3) =
          tribonacciGamma ^ (m + 2) + tribonacciGamma ^ (m + 1) + tribonacciGamma ^ m := by
        rw [pow_add _ m 3, tribonacciGamma_pow_three]; ring
      rw [ha, hb, hc]
      ring

/-- Real Binet formula `(Tₙ : ℝ) = g(α) α ^ n + e(n)` for all `n : ℕ`. -/
theorem tribonacci_binet (n : ℕ) :
    (tribonacci n : ℝ) = tribonacciGAlpha * tribonacciAlpha ^ n + tribonacciError n := by
  apply Complex.ofReal_injective
  push_cast
  rw [tribonacciError_coe_complex, ← add_assoc]
  exact tribonacci_binet_complex n

/-- Dresden–Du Binet formula `Tₙ = C_α α ^ (n - 1) + C_β β ^ (n - 1) + C_γ γ ^ (n - 1)` for `1 ≤ n`,
where `C_X = (X - 1) / (4 X - 6)`. -/
theorem tribonacci_dresden_binet {n : ℕ} (hn : 1 ≤ n) :
    (tribonacci n : ℂ) =
      (((tribonacciAlpha - 1) / (4 * tribonacciAlpha - 6) : ℝ) : ℂ) *
        (tribonacciAlpha : ℂ) ^ (n - 1) +
      ((tribonacciBeta - 1) / (4 * tribonacciBeta - 6)) * tribonacciBeta ^ (n - 1) +
      ((tribonacciGamma - 1) / (4 * tribonacciGamma - 6)) * tribonacciGamma ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [dresdenCoeff_alpha_eq, dresdenCoeff_beta_eq, dresdenCoeff_gamma_eq]
  push_cast
  have h := tribonacci_binet_complex (k + 1)
  rw [h]
  simp only [pow_succ]
  ring

/-- `tribonacciGAlpha` is strictly positive, with `0.336 < tribonacciGAlpha < 0.337`. -/
theorem tribonacciGAlpha_bounds :
    (0.336 : ℝ) < tribonacciGAlpha ∧ tribonacciGAlpha < (0.337 : ℝ) := by
  obtain ⟨hl, hu⟩ := tribonacciAlpha_bounds_tight
  rw [tribonacciGAlpha_eq_basis]
  constructor <;> nlinarith

/-- Strict positivity `0 < tribonacciGAlpha`. -/
theorem tribonacciGAlpha_pos : 0 < tribonacciGAlpha := by
  linarith [tribonacciGAlpha_bounds.1]

/-- Cubic equation `44 g(α) ^ 3 - 2 g(α) - 1 = 0`. -/
theorem tribonacciGAlpha_cubic :
    44 * tribonacciGAlpha ^ 3 - 2 * tribonacciGAlpha - 1 = 0 :=
  (root_psi_identities tribonacciAlpha_cubic).2.2.2.2.2.2

/-- Cubic equation `44 g(β) ^ 3 - 2 g(β) - 1 = 0`. -/
theorem tribonacciGBeta_cubic :
    44 * tribonacciGBeta ^ 3 - 2 * tribonacciGBeta - 1 = 0 :=
  (root_psi_identities tribonacciBeta_cubic).2.2.2.2.2.2

/-- Cubic equation `44 g(γ) ^ 3 - 2 g(γ) - 1 = 0`. -/
theorem tribonacciGGamma_cubic :
    44 * tribonacciGGamma ^ 3 - 2 * tribonacciGGamma - 1 = 0 :=
  (root_psi_identities tribonacciGamma_cubic).2.2.2.2.2.2

/-- Factorization of `44 X ^ 3 - 2 X - 1` over `ℂ` at `g(α), g(β), g(γ)`, yielding the exact norm
relation `44 * g(α) * ‖g(β)‖ ^ 2 = 1`. -/
theorem norm_tribonacciGBeta_sq_eq :
    44 * tribonacciGAlpha * ‖tribonacciGBeta‖ ^ 2 = 1 := by
  have hsum0 : (tribonacciGAlpha : ℂ) + tribonacciGBeta + tribonacciGGamma = 0 := by
    have h0 := tribonacci_binet_complex 0
    simpa using h0.symm
  have hga_cub : 44 * (tribonacciGAlpha : ℂ) ^ 3 - 2 * (tribonacciGAlpha : ℂ) - 1 = 0 := by
    exact_mod_cast tribonacciGAlpha_cubic
  have hgb_cub := tribonacciGBeta_cubic
  have hdiff_ne : tribonacciGBeta ≠ (tribonacciGAlpha : ℂ) := by
    intro heq
    have hconj : tribonacciGGamma = (tribonacciGAlpha : ℂ) := by
      rw [tribonacciGGamma_eq_conj, heq, Complex.conj_ofReal]
    rw [heq, hconj] at hsum0
    have h3 : (3 : ℝ) * tribonacciGAlpha = 0 := by
      have : ((3 * tribonacciGAlpha : ℝ) : ℂ) = 0 := by push_cast; linear_combination hsum0
      exact Complex.ofReal_injective (by simpa using this)
    linarith [tribonacciGAlpha_pos]
  have hquad : 44 * (tribonacciGBeta ^ 2 + tribonacciGBeta * (tribonacciGAlpha : ℂ) +
      (tribonacciGAlpha : ℂ) ^ 2) - 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hdiff_ne)
    linear_combination hgb_cub - hga_cub
  have hprod_c : 44 * (tribonacciGAlpha : ℂ) * (tribonacciGBeta * tribonacciGGamma) = 1 := by
    have hbg : tribonacciGGamma = -(tribonacciGAlpha : ℂ) - tribonacciGBeta := by
      linear_combination hsum0
    rw [hbg]
    linear_combination -(tribonacciGAlpha : ℂ) * hquad + hga_cub
  rw [tribonacciGGamma_eq_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod_c
  exact_mod_cast hprod_c

/-- Numerical enclosure `0.259 < ‖tribonacciGBeta‖ < 0.260`. -/
theorem norm_tribonacciGBeta_bounds :
    (0.259 : ℝ) < ‖tribonacciGBeta‖ ∧ ‖tribonacciGBeta‖ < (0.260 : ℝ) := by
  have hga : (0.33622 : ℝ) < tribonacciGAlpha ∧ tribonacciGAlpha < (0.33623 : ℝ) := by
    obtain ⟨hl, hu⟩ := tribonacciAlpha_bounds_tight
    rw [tribonacciGAlpha_eq_basis]
    constructor <;> nlinarith
  have hprod := norm_tribonacciGBeta_sq_eq
  have hb0 : 0 ≤ ‖tribonacciGBeta‖ := norm_nonneg _
  constructor
  · have hsq : (0.259 : ℝ) ^ 2 < ‖tribonacciGBeta‖ ^ 2 := by nlinarith
    nlinarith
  · have hsq : ‖tribonacciGBeta‖ ^ 2 < (0.260 : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- Uniform norm bound `‖g(β) * β ^ n‖ < 0.26` for all `n : ℕ`. -/
theorem norm_tribonacciGBeta_mul_pow_lt (n : ℕ) :
    ‖tribonacciGBeta * tribonacciBeta ^ n‖ < (0.26 : ℝ) := by
  rw [norm_mul, norm_pow]
  have hpow : ‖tribonacciBeta‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) norm_tribonacciBeta_lt_one.le
  have hgb := norm_tribonacciGBeta_bounds.2
  have hb0 : 0 ≤ ‖tribonacciGBeta‖ := norm_nonneg _
  nlinarith

/-- Scaled norm bound `‖9 * g(β) * β ^ n‖ < 2.34` for all `n : ℕ`, used in the non-vanishing of
the first linear form in logarithms. -/
theorem norm_nine_mul_tribonacciGBeta_mul_pow_lt (n : ℕ) :
    ‖(9 : ℂ) * tribonacciGBeta * tribonacciBeta ^ n‖ < (2.34 : ℝ) := by
  rw [mul_assoc, norm_mul, Complex.norm_ofNat]
  linarith [norm_tribonacciGBeta_mul_pow_lt n]

/-- Pointwise bound `|e(n)| ≤ 2 * ‖g(β)‖ * ‖β‖ ^ n` for all `n : ℕ`. -/
theorem abs_tribonacciError_le (n : ℕ) :
    |tribonacciError n| ≤ 2 * ‖tribonacciGBeta‖ * ‖tribonacciBeta‖ ^ n := by
  rw [tribonacciError_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  gcongr
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_pow])

/-- Sharp numerical error bound `|e(n)| < 0.384` for all `n ≥ 1`. -/
theorem abs_tribonacciError_lt_384 {n : ℕ} (hn : 1 ≤ n) :
    |tribonacciError n| < (0.384 : ℝ) := by
  have hpow : ‖tribonacciBeta‖ ^ n ≤ ‖tribonacciBeta‖ ^ 1 :=
    pow_le_pow_of_le_one (norm_nonneg _) norm_tribonacciBeta_lt_one.le hn
  rw [pow_one] at hpow
  have hgb := norm_tribonacciGBeta_bounds.2
  have hb := norm_tribonacciBeta_bounds_tight.2
  have hle := abs_tribonacciError_le n
  have hgb0 : 0 ≤ ‖tribonacciGBeta‖ := norm_nonneg _
  nlinarith

/-- Error bound `|e(n)| < 0.4` for all `n ≥ 1`. -/
theorem abs_tribonacciError_lt {n : ℕ} (hn : 1 ≤ n) :
    |tribonacciError n| < (0.4 : ℝ) :=
  (abs_tribonacciError_lt_384 hn).trans (by norm_num)

/-- Dresden–Du proximity bound `|(Tₙ : ℝ) - C_α α ^ (n - 1)| < 1 / 2` for all `n ≥ 1`. -/
theorem abs_tribonacci_sub_dresden_lt_half {n : ℕ} (hn : 1 ≤ n) :
    |(tribonacci n : ℝ) - ((tribonacciAlpha - 1) / (4 * tribonacciAlpha - 6)) *
        tribonacciAlpha ^ (n - 1)| < 1 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [dresdenCoeff_alpha_eq]
  have hterm : tribonacciAlpha * tribonacciGAlpha * tribonacciAlpha ^ k =
      tribonacciGAlpha * tribonacciAlpha ^ (k + 1) := by
    rw [pow_succ]
    ring
  rw [hterm, tribonacci_binet (k + 1), add_sub_cancel_left]
  exact (abs_tribonacciError_lt hn).trans (by norm_num)

/-- Two-sided power bounds `α ^ (n - 2) ≤ Tₙ ≤ α ^ (n - 1)` for all `n ≥ 1`. -/
theorem tribonacci_pow_bounds {n : ℕ} (hn : 1 ≤ n) :
    tribonacciAlpha ^ ((n : ℤ) - 2) ≤ (tribonacci n : ℝ) ∧
      (tribonacci n : ℝ) ≤ tribonacciAlpha ^ (n - 1) := by
  obtain ⟨hαl, hαu⟩ := tribonacciAlpha_bounds
  have hαpos := tribonacciAlpha_pos
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      simp only [tribonacci_one, Nat.cast_one, Int.reduceSub, zpow_neg_one, Nat.sub_self, pow_zero,
        le_refl, and_true]
      exact inv_le_one_of_one_le₀ one_lt_tribonacciAlpha.le
    | 2 =>
      simp [tribonacci_two, one_lt_tribonacciAlpha.le]
    | 3 =>
      simp only [tribonacci_three, Nat.cast_ofNat]
      norm_num
      constructor <;> nlinarith
    | k + 4 =>
      have h1 := ih (k + 3) (by omega) (by omega)
      have h2 := ih (k + 2) (by omega) (by omega)
      have h3 := ih (k + 1) (by omega) (by omega)
      have hrec : tribonacci (k + 4) =
          tribonacci (k + 3) + tribonacci (k + 2) + tribonacci (k + 1) := by
        simp [Nat.add_assoc]
      rw [hrec]
      push_cast
      have hcub := tribonacciAlpha_pow_three
      constructor
      · have hz1 : ((k + 3 : ℕ) : ℤ) - 2 = (k : ℤ) + 1 := by omega
        have hz2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
        have hz3 : ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 := by omega
        have hz4 : ((k : ℤ) + 4) - 2 = (k : ℤ) + 2 := by omega
        rw [hz1] at h1
        rw [hz2] at h2
        rw [hz3] at h3
        rw [hz4]
        have hstep : tribonacciAlpha ^ ((k : ℤ) + 2) =
            tribonacciAlpha ^ ((k : ℤ) + 1) + tribonacciAlpha ^ (k : ℤ) +
              tribonacciAlpha ^ ((k : ℤ) - 1) := by
          have hbase : tribonacciAlpha ^ ((k : ℤ) - 1) * tribonacciAlpha ^ (3 : ℕ) =
              tribonacciAlpha ^ ((k : ℤ) + 2) := by
            rw [← zpow_natCast, ← zpow_add₀ hαpos.ne']
            congr 1
            omega
          have hbase1 : tribonacciAlpha ^ ((k : ℤ) - 1) * tribonacciAlpha ^ (2 : ℕ) =
              tribonacciAlpha ^ ((k : ℤ) + 1) := by
            rw [← zpow_natCast, ← zpow_add₀ hαpos.ne']
            congr 1
            omega
          have hbase2 : tribonacciAlpha ^ ((k : ℤ) - 1) * tribonacciAlpha =
              tribonacciAlpha ^ (k : ℤ) := by
            nth_rw 2 [← zpow_one tribonacciAlpha]
            rw [← zpow_add₀ hαpos.ne']
            congr 1
            omega
          calc
            tribonacciAlpha ^ ((k : ℤ) + 2)
                = tribonacciAlpha ^ ((k : ℤ) - 1) * tribonacciAlpha ^ 3 := hbase.symm
            _ = tribonacciAlpha ^ ((k : ℤ) - 1) *
                  (tribonacciAlpha ^ 2 + tribonacciAlpha + 1) := by rw [hcub]
            _ = tribonacciAlpha ^ ((k : ℤ) - 1) * tribonacciAlpha ^ 2 +
                  tribonacciAlpha ^ ((k : ℤ) - 1) * tribonacciAlpha +
                  tribonacciAlpha ^ ((k : ℤ) - 1) := by ring
            _ = tribonacciAlpha ^ ((k : ℤ) + 1) + tribonacciAlpha ^ (k : ℤ) +
                  tribonacciAlpha ^ ((k : ℤ) - 1) := by rw [hbase1, hbase2]
        linarith [h1.1, h2.1, h3.1]
      · simp only [Nat.add_sub_cancel] at h1 h2 h3 ⊢
        have hk3 : k + 3 - 1 = k + 2 := by omega
        have hk2 : k + 2 - 1 = k + 1 := by omega
        rw [hk3] at h1
        rw [hk2] at h2
        have hstep : tribonacciAlpha ^ (k + 3) =
            tribonacciAlpha ^ (k + 2) + tribonacciAlpha ^ (k + 1) + tribonacciAlpha ^ k := by
          rw [pow_add _ k 3, hcub]
          ring
        linarith [h1.2, h2.2, h3.2]

/-! ### 4. Cubic Number Field, Conjugate Embedding, Galois Group, and Logarithmic Weil Heights -/

/-- Minimal polynomial of `tribonacciAlpha` over `ℚ` is `tribonacciCharPoly`. -/
theorem minpoly_tribonacciAlpha : minpoly ℚ tribonacciAlpha = tribonacciCharPoly := by
  refine (minpoly.eq_of_irreducible_of_monic irreducible_tribonacciCharPoly ?_
    monic_tribonacciCharPoly).symm
  rw [tribonacciCharPoly_def]
  simp [tribonacciAlpha_cubic]

/-- `tribonacciAlpha` is integral over `ℤ` (hence over `ℚ`). -/
theorem isIntegral_int_tribonacciAlpha : IsIntegral ℤ tribonacciAlpha := by
  refine ⟨X ^ 3 - X ^ 2 - X - 1, by monicity!, ?_⟩
  simp [tribonacciAlpha_cubic]

/-- `tribonacciAlpha` is integral over `ℚ`. -/
theorem isIntegral_rat_tribonacciAlpha : IsIntegral ℚ tribonacciAlpha :=
  isIntegral_int_tribonacciAlpha.tower_top

/-- Minimal polynomial of `tribonacciBeta` over `ℚ` is `tribonacciCharPoly`. -/
theorem minpoly_tribonacciBeta : minpoly ℚ tribonacciBeta = tribonacciCharPoly := by
  refine (minpoly.eq_of_irreducible_of_monic irreducible_tribonacciCharPoly ?_
    monic_tribonacciCharPoly).symm
  rw [tribonacciCharPoly_def]
  simp [tribonacciBeta_cubic]

/-- The real cubic Tribonacci number field `K = ℚ(α) ⊆ ℝ`. -/
noncomputable def tribonacciField : IntermediateField ℚ ℝ :=
  ℚ⟮tribonacciAlpha⟯

/-- Unfolding lemma for `tribonacciField`. -/
theorem tribonacciField_def : tribonacciField = ℚ⟮tribonacciAlpha⟯ := by rfl

/-- `tribonacciField` is finite-dimensional over `ℚ`. -/
scoped instance : FiniteDimensional ℚ tribonacciField := by
  rw [tribonacciField_def]
  exact IntermediateField.adjoin.finiteDimensional isIntegral_rat_tribonacciAlpha

/-- `tribonacciField` has degree `[ℚ(α) : ℚ] = 3`. -/
theorem finrank_tribonacciField : Module.finrank ℚ tribonacciField = 3 := by
  rw [tribonacciField_def, IntermediateField.adjoin.finrank isIntegral_rat_tribonacciAlpha,
    minpoly_tribonacciAlpha, natDegree_tribonacciCharPoly]

/-- Generator `α` as an element of `tribonacciField`. -/
noncomputable def tribonacciAlphaField : tribonacciField :=
  AdjoinSimple.gen ℚ tribonacciAlpha

/-- Coercion of `tribonacciAlphaField` to `ℝ` is `tribonacciAlpha`. -/
@[simp]
theorem coe_tribonacciAlphaField : (tribonacciAlphaField : ℝ) = tribonacciAlpha := by rfl

/-- Membership witness for `g(α)` inside `tribonacciField`. -/
noncomputable def tribonacciGAlphaField : tribonacciField :=
  (-4 - 3 * tribonacciAlphaField + 5 * tribonacciAlphaField ^ 2) / 22

/-- Coercion of `tribonacciGAlphaField` to `ℝ` is `tribonacciGAlpha`. -/
@[simp]
theorem coe_tribonacciGAlphaField : (tribonacciGAlphaField : ℝ) = tribonacciGAlpha := by
  rw [tribonacciGAlpha_eq_basis]
  rfl

/-- Complex conjugate field embedding `σ : ℚ(α) →+* ℂ` sending `α ↦ β`. -/
noncomputable def tribonacciConjHom : tribonacciField →+* ℂ :=
  ((IntermediateField.adjoin.powerBasis isIntegral_rat_tribonacciAlpha).lift tribonacciBeta
    (by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
        minpoly_tribonacciAlpha, tribonacciCharPoly_def]
      simp [tribonacciBeta_cubic])).toRingHom

/-- `tribonacciConjHom` maps `α` to `β`. -/
@[simp]
theorem tribonacciConjHom_alpha :
    tribonacciConjHom tribonacciAlphaField = tribonacciBeta := by
  change (IntermediateField.adjoin.powerBasis isIntegral_rat_tribonacciAlpha).lift tribonacciBeta _
    (IntermediateField.adjoin.powerBasis isIntegral_rat_tribonacciAlpha).gen = tribonacciBeta
  exact PowerBasis.lift_gen _ _ _

/-- `tribonacciConjHom` maps `g(α)` to `g(β)`. -/
@[simp]
theorem tribonacciConjHom_gAlpha :
    tribonacciConjHom tribonacciGAlphaField = tribonacciGBeta := by
  rw [tribonacciGAlphaField, tribonacciGBeta_eq_basis]
  simp only [map_div₀, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
    tribonacciConjHom_alpha]

/-- The discriminant of `tribonacciCharPoly` is `-44`. -/
theorem discr_tribonacciCharPoly : tribonacciCharPoly.discr = -44 := by
  rw [tribonacciCharPoly_def, discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_one]
  norm_num

/-- `tribonacciCharPoly` has transitive-group label `3T2` (full symmetric group `S₃`). -/
theorem hasGaloisLabel_tribonacciCharPoly :
    TauCeti.HasGaloisLabel tribonacciCharPoly (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 3) := by
  refine (TauCeti.hasGaloisLabel_three_one_iff (by simp)).mpr
    ⟨irreducible_tribonacciCharPoly, natDegree_tribonacciCharPoly, ?_⟩
  rw [discr_tribonacciCharPoly]
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

/-- The Galois group of `tribonacciCharPoly` over `ℚ` has order `6`. -/
theorem natCard_gal_tribonacciCharPoly : Nat.card tribonacciCharPoly.Gal = 6 := by
  rw [hasGaloisLabel_tribonacciCharPoly.natCard_gal, TauCeti.natCard_referenceSubgroup_three_one]

/-- The splitting field of `tribonacciCharPoly` over `ℚ` has degree `6`. -/
theorem finrank_splittingField_tribonacciCharPoly :
    Module.finrank ℚ tribonacciCharPoly.SplittingField = 6 := by
  rw [← Polynomial.Gal.card_of_separable irreducible_tribonacciCharPoly.separable,
    natCard_gal_tribonacciCharPoly]

/-- The Galois group of `tribonacciCharPoly` over `ℚ` is isomorphic to `Equiv.Perm (Fin 3)`. -/
theorem nonempty_gal_tribonacciCharPoly_mulEquiv_perm_fin_three :
    Nonempty (tribonacciCharPoly.Gal ≃* Equiv.Perm (Fin 3)) := by
  have : Fact ((tribonacciCharPoly.map (algebraMap ℚ tribonacciCharPoly.SplittingField)).Splits) :=
    ⟨SplittingField.splits tribonacciCharPoly⟩
  obtain ⟨e⟩ := Polynomial.nonempty_rootSet_equiv_fin
    irreducible_tribonacciCharPoly.separable (SplittingField.splits tribonacciCharPoly)
  rw [natDegree_tribonacciCharPoly] at e
  let φ : tribonacciCharPoly.Gal →* Equiv.Perm (Fin 3) :=
    e.permCongrHom.toMonoidHom.comp
      (Polynomial.Gal.galActionHom tribonacciCharPoly tribonacciCharPoly.SplittingField)
  have hφ_inj : Function.Injective φ :=
    e.permCongrHom.injective.comp
      (Polynomial.Gal.galActionHom_injective tribonacciCharPoly tribonacciCharPoly.SplittingField)
  have hcard : Nat.card φ.range = Nat.card (Equiv.Perm (Fin 3)) := by
    rw [Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv.symm,
      natCard_gal_tribonacciCharPoly, Nat.card_perm, Nat.card_fin]
    decide
  have hrange : φ.range = ⊤ := Subgroup.eq_top_of_card_eq _ hcard
  have hφ_surj : Function.Surjective φ := MonoidHom.range_eq_top.mp hrange
  exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

private lemma leadingCoeff_fortyFour_cubic :
    (44 * X ^ 3 - 2 * X - 1 : ℤ[X]).leadingCoeff = 44 := by
  have hdeg : (44 * X ^ 3 - 2 * X - 1 : ℤ[X]).natDegree = 3 := by compute_degree!
  rw [leadingCoeff, hdeg]
  simp only [coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num

/-- The integer polynomial `44 X ^ 3 - 2 X - 1` has no rational root. -/
private lemma not_exists_rat_root_fortyFour_cubic :
    ¬∃ r : ℚ, aeval r (44 * X ^ 3 - 2 * X - 1 : ℤ[X]) = 0 := by
  rintro ⟨r, hr⟩
  have hrel : 44 * r.num ^ 3 - 2 * r.num * (r.den : ℤ) ^ 2 - (r.den : ℤ) ^ 3 = 0 := by
    have hq : 44 * r ^ 3 - 2 * r - 1 = 0 := by
      simpa [aeval_def] using hr
    have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hq' : (r.den : ℚ) ^ 3 * (44 * (r.num / (r.den : ℚ)) ^ 3 -
        2 * (r.num / (r.den : ℚ)) - 1) = 0 := by
      rw [Rat.num_div_den, hq, mul_zero]
    have hq'' : (44 * r.num ^ 3 - 2 * r.num * (r.den : ℤ) ^ 2 - (r.den : ℤ) ^ 3 : ℚ) = 0 := by
      push_cast
      field_simp [hd0] at hq' ⊢
      linear_combination hq'
    exact_mod_cast hq''
  have hp_dvd : r.num ∣ (r.den : ℤ) ^ 3 := by
    refine ⟨44 * r.num ^ 2 - 2 * (r.den : ℤ) ^ 2, ?_⟩
    linarith
  have hp_unit : IsUnit r.num :=
    (Rat.isCoprime_num_den r).pow_right.isUnit_of_dvd' dvd_rfl hp_dvd
  have hd_dvd : (r.den : ℤ) ∣ 44 := by
    have hd_dvd_mul : (r.den : ℤ) ∣ 44 * r.num ^ 3 :=
      ⟨2 * r.num * (r.den : ℤ) + (r.den : ℤ) ^ 2, by linarith⟩
    exact (Rat.isCoprime_num_den r).symm.pow_right.dvd_of_dvd_mul_right hd_dvd_mul
  have hd_le : r.den ≤ 44 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hd_dvd)
  have hd_pos : 1 ≤ r.den := r.den_pos
  rcases Int.isUnit_iff.mp hp_unit with hp | hp <;> rw [hp] at hrel
  · interval_cases d : r.den <;> norm_num at hrel
  · interval_cases d : r.den <;> norm_num at hrel

/-- The primitive integer polynomial `44 X ^ 3 - 2 X - 1` is irreducible in `ℤ[X]`. -/
theorem irreducible_fortyFour_cubic_int :
    Irreducible (44 * X ^ 3 - 2 * X - 1 : ℤ[X]) := by
  have hprim : (44 * X ^ 3 - 2 * X - 1 : ℤ[X]).IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h0 := hr 0
    simp only [coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X, coeff_one] at h0
    norm_num at h0
    exact isUnit_of_dvd_one h0
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : ((44 * X ^ 3 - 2 * X - 1 : ℤ[X]).map (Int.castRingHom ℚ)).natDegree = 3 := by
      rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]
      compute_degree!
    rw [hdeg]
    decide
  · intro r hr
    apply not_exists_rat_root_fortyFour_cubic
    refine ⟨r, ?_⟩
    rwa [aeval_def, algebraMap_int_eq, ← eval_map]

/-- The primitive minimal polynomial of `g(α)` over `ℤ` is `44 X ^ 3 - 2 X - 1`. -/
theorem primitiveMinpoly_tribonacciGAlpha :
    TauCeti.primitiveMinpoly tribonacciGAlpha = 44 * X ^ 3 - 2 * X - 1 := by
  have hlc : 0 < (44 * X ^ 3 - 2 * X - 1 : ℤ[X]).leadingCoeff := by
    rw [leadingCoeff_fortyFour_cubic]
    decide
  refine TauCeti.primitiveMinpoly_eq_of_irreducible irreducible_fortyFour_cubic_int hlc ?_
  simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
  exact tribonacciGAlpha_cubic

/-- The monic minimal polynomial of `g(α)` over `ℚ` is `X ^ 3 - (1 / 22) X - 1 / 44`. -/
theorem minpoly_tribonacciGAlpha :
    minpoly ℚ tribonacciGAlpha = X ^ 3 - C (1 / 22 : ℚ) * X - C (1 / 44 : ℚ) := by
  have halg : IsAlgebraic ℚ tribonacciGAlpha :=
    ⟨X ^ 3 - C (1 / 22 : ℚ) * X - C (1 / 44 : ℚ), by
      intro h0
      have := congrArg (eval 0) h0
      norm_num at this, by
      simp only [map_sub, map_pow, aeval_X, map_mul, aeval_C, eq_ratCast]
      push_cast
      linear_combination (1 / 44 : ℝ) * tribonacciGAlpha_cubic⟩
  have hmap := TauCeti.map_primitiveMinpoly halg
  rw [primitiveMinpoly_tribonacciGAlpha, leadingCoeff_fortyFour_cubic] at hmap
  have hmap' : (44 : ℚ[X]) * X ^ 3 - 2 * X - 1 = C (44 : ℚ) * minpoly ℚ tribonacciGAlpha := by
    simpa using hmap
  have hmul : C (44 : ℚ) * minpoly ℚ tribonacciGAlpha =
      C (44 : ℚ) * (X ^ 3 - C (1 / 22 : ℚ) * X - C (1 / 44 : ℚ)) := by
    rw [← hmap']
    ext k
    simp only [coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X, coeff_one, coeff_C_mul, coeff_C]
    split_ifs <;> norm_num
  exact mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (44 : ℚ) ≠ 0)) hmul

/-- Complete factorization of `minpoly ℚ tribonacciGAlpha` over `ℂ` into
`(X - g(α))(X - g(β))(X - g(γ))`. -/
private lemma map_minpoly_tribonacciGAlpha_complex :
    (minpoly ℚ tribonacciGAlpha).map (algebraMap ℚ ℂ) =
      (X - C (tribonacciGAlpha : ℂ)) * (X - C tribonacciGBeta) * (X - C tribonacciGGamma) := by
  rw [minpoly_tribonacciGAlpha]
  have hsum0 : (tribonacciGAlpha : ℂ) + tribonacciGBeta + tribonacciGGamma = 0 := by
    simpa using (tribonacci_binet_complex 0).symm
  have hprod : (tribonacciGAlpha : ℂ) * tribonacciGBeta * tribonacciGGamma = 1 / 44 := by
    have h := norm_tribonacciGBeta_sq_eq
    have hc : 44 * (tribonacciGAlpha : ℂ) * (tribonacciGBeta * tribonacciGGamma) = 1 := by
      rw [tribonacciGGamma_eq_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast h
    linear_combination (1 / 44 : ℂ) * hc
  have hpair :
      (tribonacciGAlpha : ℂ) * tribonacciGBeta + (tribonacciGAlpha : ℂ) * tribonacciGGamma +
        tribonacciGBeta * tribonacciGGamma = -1 / 22 := by
    have hga0 : (tribonacciGAlpha : ℂ) ≠ 0 := by exact_mod_cast tribonacciGAlpha_pos.ne'
    have hcub : 44 * (tribonacciGAlpha : ℂ) ^ 3 - 2 * (tribonacciGAlpha : ℂ) - 1 = 0 := by
      exact_mod_cast tribonacciGAlpha_cubic
    apply mul_left_cancel₀ hga0
    have hbg : tribonacciGBeta + tribonacciGGamma = -(tribonacciGAlpha : ℂ) := by
      linear_combination hsum0
    calc
      (tribonacciGAlpha : ℂ) *
          ((tribonacciGAlpha : ℂ) * tribonacciGBeta + (tribonacciGAlpha : ℂ) * tribonacciGGamma +
            tribonacciGBeta * tribonacciGGamma)
          = (tribonacciGAlpha : ℂ) ^ 2 * (tribonacciGBeta + tribonacciGGamma) +
              (tribonacciGAlpha : ℂ) * tribonacciGBeta * tribonacciGGamma := by ring
      _ = -(tribonacciGAlpha : ℂ) ^ 3 + 1 / 44 := by rw [hbg, hprod]; ring
      _ = (tribonacciGAlpha : ℂ) * (-1 / 22) -
            (1 / 44 : ℂ) * (44 * (tribonacciGAlpha : ℂ) ^ 3 - 2 * (tribonacciGAlpha : ℂ) - 1) := by
          ring
      _ = (tribonacciGAlpha : ℂ) * (-1 / 22) := by rw [hcub, mul_zero, sub_zero]
  have hpoly :
      (X - C (tribonacciGAlpha : ℂ)) * (X - C tribonacciGBeta) * (X - C tribonacciGGamma) =
        X ^ 3 - C ((tribonacciGAlpha : ℂ) + tribonacciGBeta + tribonacciGGamma) * X ^ 2 +
          C ((tribonacciGAlpha : ℂ) * tribonacciGBeta +
            (tribonacciGAlpha : ℂ) * tribonacciGGamma + tribonacciGBeta * tribonacciGGamma) * X -
          C ((tribonacciGAlpha : ℂ) * tribonacciGBeta * tribonacciGGamma) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly, hsum0, hpair, hprod]
  ext k
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul, map_C,
    map_zero, zero_mul, sub_zero, eq_ratCast, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul,
    coeff_X, coeff_C]
  push_cast
  ring

/-- Mahler measure `M(g(α)) = 44`. -/
theorem mahlerMeasure_tribonacciGAlpha : TauCeti.mahlerMeasure tribonacciGAlpha = 44 := by
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, primitiveMinpoly_tribonacciGAlpha,
    leadingCoeff_fortyFour_cubic, aroots_def, map_minpoly_tribonacciGAlpha_complex]
  have hroots :
      ((X - C (tribonacciGAlpha : ℂ)) * (X - C tribonacciGBeta) *
        (X - C tribonacciGGamma)).roots =
        {(tribonacciGAlpha : ℂ), tribonacciGBeta, tribonacciGGamma} := by
    have hne1 : (X - C (tribonacciGAlpha : ℂ)) * (X - C tribonacciGBeta) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    rw [roots_mul (mul_ne_zero hne1 (X_sub_C_ne_zero _)), roots_mul hne1,
      roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    rfl
  rw [hroots]
  have hmax1 : max 1 ‖(tribonacciGAlpha : ℂ)‖ = 1 :=
    max_eq_left (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos tribonacciGAlpha_pos]
      linarith [tribonacciGAlpha_bounds.2])
  have hmax2 : max 1 ‖tribonacciGBeta‖ = 1 :=
    max_eq_left (by linarith [norm_tribonacciGBeta_bounds.2])
  have hmax3 : max 1 ‖tribonacciGGamma‖ = 1 := by
    rw [norm_tribonacciGGamma_eq_beta]
    exact hmax2
  rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton, hmax1, hmax2, hmax3]
  norm_num

/-- Absolute logarithmic Weil height `h(g(α)) = log 44 / 3`. -/
theorem absLogHeight₁_tribonacciGAlpha :
    NumberField.absLogHeight₁ tribonacciGAlpha = Real.log 44 / 3 := by
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ tribonacciGAlpha
  have hdeg : (minpoly ℚ tribonacciGAlpha).natDegree = 3 := by
    rw [minpoly_tribonacciGAlpha]
    compute_degree!
  rw [mahlerMeasure_tribonacciGAlpha, hdeg] at hlog
  push_cast at hlog
  linarith

/-- Primitive minimal polynomial of `tribonacciAlpha` over `ℤ` is `X ^ 3 - X ^ 2 - X - 1`. -/
theorem primitiveMinpoly_tribonacciAlpha :
    TauCeti.primitiveMinpoly tribonacciAlpha = X ^ 3 - X ^ 2 - X - 1 := by
  have hlc : 0 < (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]).leadingCoeff := by
    have hmon : (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
    rw [hmon.leadingCoeff]
    exact zero_lt_one
  have hirr : Irreducible (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]) := by
    have hmon : (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
    rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
    simpa [tribonacciCharPoly_def] using irreducible_tribonacciCharPoly
  refine TauCeti.primitiveMinpoly_eq_of_irreducible hirr hlc ?_
  simp [tribonacciAlpha_cubic]

/-- Mahler measure `M(α) = α`. -/
theorem mahlerMeasure_tribonacciAlpha :
    TauCeti.mahlerMeasure tribonacciAlpha = tribonacciAlpha := by
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, primitiveMinpoly_tribonacciAlpha,
    minpoly_tribonacciAlpha]
  have hlc : (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]).leadingCoeff = 1 := by
    have hmon : (X ^ 3 - X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
    exact hmon.leadingCoeff
  rw [hlc, aroots_def, map_tribonacciCharPoly_complex]
  have hroots :
      ((X - C (tribonacciAlpha : ℂ)) * (X - C tribonacciBeta) *
        (X - C tribonacciGamma)).roots =
        {(tribonacciAlpha : ℂ), tribonacciBeta, tribonacciGamma} := by
    have hne1 : (X - C (tribonacciAlpha : ℂ)) * (X - C tribonacciBeta) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    rw [roots_mul (mul_ne_zero hne1 (X_sub_C_ne_zero _)), roots_mul hne1,
      roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    rfl
  rw [hroots]
  have hmax1 : max 1 ‖(tribonacciAlpha : ℂ)‖ = tribonacciAlpha := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos tribonacciAlpha_pos]
    exact max_eq_right one_lt_tribonacciAlpha.le
  have hmax2 : max 1 ‖tribonacciBeta‖ = 1 := max_eq_left norm_tribonacciBeta_lt_one.le
  have hmax3 : max 1 ‖tribonacciGamma‖ = 1 := max_eq_left norm_tribonacciGamma_lt_one.le
  rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton, hmax1, hmax2, hmax3]
  norm_num

/-- Absolute logarithmic Weil height `h(α) = log α / 3`. -/
theorem absLogHeight₁_tribonacciAlpha :
    NumberField.absLogHeight₁ tribonacciAlpha = Real.log tribonacciAlpha / 3 := by
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ tribonacciAlpha
  rw [mahlerMeasure_tribonacciAlpha, minpoly_tribonacciAlpha, natDegree_tribonacciCharPoly] at hlog
  push_cast at hlog
  linarith

end Papers.arxiv_2610_15770
