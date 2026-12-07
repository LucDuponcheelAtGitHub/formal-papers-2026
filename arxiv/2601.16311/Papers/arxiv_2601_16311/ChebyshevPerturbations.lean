module

/- Source paper attribution (adapted work):
Title: A Non-Autonomous Model for Parabolic Implosion
Authors: Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
Source: arXiv:2601.16311 (v1), https://arxiv.org/abs/2601.16311
Copyright: Copyright (c) 2026 Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2601_16311.MobiusComposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Orthogonal Polynomials and Perturbation Bounds for Parabolic Implosion

Section 3 core bounds for `arXiv:2601.16311v1` (*A Non-Autonomous Model for Parabolic
Implosion*, by Katelynn Huneycutt, Samantha Sandberg-Clark, and Liz Vivas).

## Main declarations

* `Papers.arxiv_2601_16311.unpertT_eq_geom_sum`,
  `Papers.arxiv_2601_16311.unpertT_pi_div_eq_trig`,
  `Papers.arxiv_2601_16311.norm_unpertT_pi_div_le`,
  `Papers.arxiv_2601_16311.pow_mul_unpertT_sub`:
  geometric-sum, trigonometric, Jordan-bound, and root-of-unity reflection formulas for `unpertT`.
* `Papers.arxiv_2601_16311.exmp_basic_parabolicCompMap`: autonomous root-of-unity composition
  equals the identity on `OnePoint ℂ`.
* `Papers.arxiv_2601_16311.pertRec_sub_unpertT_eq_sum`,
  `Papers.arxiv_2601_16311.pertRec_succ_sub_eq_sum`:
  exact difference formula between `pertRec` and `unpertT`.
* `Papers.arxiv_2601_16311.pertRec_diff_bound_of_cubic_shared`,
  `Papers.arxiv_2601_16311.pertRec_quadratic_diff_bound`: uniform difference and linear growth
  bounds.
* `Papers.arxiv_2601_16311.polyQ_cubic_bound`: `O(1 / N)` bounds on `q_{N-1} - T_{N-1}`, `q_N`,
  and `q_{N+1} - 1` under cubic perturbations.
* `Papers.arxiv_2601_16311.polyQ_quadratic_summation_bound`,
  `Papers.arxiv_2601_16311.polyQ_quadratic_summation_bound_of_cubic_shared`: `O(1 / N)` bounds
  under summation cancellation conditions.

## Source correspondence

`arXiv:2601.16311v1`, Section 3 (`sec:orthogonalpolynomials`):

* `exmp_basic_parabolicCompMap`: `\label{exmp: basic}`.
* `pertRec_sub_unpertT_eq_sum`: `\label{lem:relationship}`.
* `pertRec_quadratic_diff_bound`: `\label{lem:q_kdifferencebound}`.
* `polyQ_cubic_bound`: `\label{prop:cubic}`.
* `polyQ_quadratic_summation_bound`: `\label{pro:summationconstant}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Topology
open scoped OnePoint

namespace Papers.arxiv_2601_16311

/-- Closed-form geometric sum formula `T_k = ∑_{j=0}^{k-1} ρ₀^j` for `unpertT ρ₀ k`. -/
lemma unpertT_eq_geom_sum (ρ₀ : ℂ) (k : ℕ) :
    unpertT ρ₀ k = ∑ j ∈ Finset.range k, ρ₀ ^ j := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [unpertT_add_two, ih0, ih1, Finset.sum_range_succ (fun j ↦ ρ₀ ^ j) (k + 1),
      Finset.sum_range_succ (fun j ↦ ρ₀ ^ j) k, pow_succ']
    ring

/-- Telescoping identity `(1 - ρ₀) * unpertT ρ₀ k = 1 - ρ₀ ^ k`. -/
lemma one_sub_mul_unpertT (ρ₀ : ℂ) (k : ℕ) : (1 - ρ₀) * unpertT ρ₀ k = 1 - ρ₀ ^ k := by
  rw [unpertT_eq_geom_sum]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Quotient formula `unpertT ρ₀ k = (1 - ρ₀ ^ k) / (1 - ρ₀)` when `ρ₀ ≠ 1`. -/
lemma unpertT_eq_div_of_ne_one {ρ₀ : ℂ} (hρ : ρ₀ ≠ 1) (k : ℕ) :
    unpertT ρ₀ k = (1 - ρ₀ ^ k) / (1 - ρ₀) := by
  rw [eq_div_iff (sub_ne_zero.mpr hρ.symm), mul_comm, one_sub_mul_unpertT]

/-- Successive difference `unpertT ρ₀ (k + 1) - unpertT ρ₀ k = ρ₀ ^ k`. -/
lemma unpertT_succ_sub (ρ₀ : ℂ) (k : ℕ) : unpertT ρ₀ (k + 1) - unpertT ρ₀ k = ρ₀ ^ k := by
  rw [unpertT_eq_geom_sum, unpertT_eq_geom_sum, Finset.sum_range_succ]; ring

/-- Root-of-unity reflection identity: if `ρ₀ ^ N = 1` and `ρ₀ ≠ 1`, then for all `j ≤ N`,
`ρ₀ ^ j * unpertT ρ₀ (N - j) = -unpertT ρ₀ j`. -/
lemma pow_mul_unpertT_sub {ρ₀ : ℂ} {N j : ℕ} (hpow : ρ₀ ^ N = 1) (hne : ρ₀ ≠ 1) (hj : j ≤ N) :
    ρ₀ ^ j * unpertT ρ₀ (N - j) = -unpertT ρ₀ j := by
  rw [unpertT_eq_div_of_ne_one hne, unpertT_eq_div_of_ne_one hne]
  have hden : (1 : ℂ) - ρ₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hexp : ρ₀ ^ j * ρ₀ ^ (N - j) = 1 := by rw [← pow_add, Nat.add_sub_of_le hj, hpow]
  field_simp [hden]; rw [mul_sub, mul_one, hexp]; ring

/-- Unit-modulus norm of `exp (2 * π * I / N)`. -/
lemma norm_exp_two_pi_mul_I_div (N : ℕ) : ‖Complex.exp (2 * Real.pi * Complex.I / N)‖ = 1 := by
  rw [show (2 * (Real.pi : ℂ) * Complex.I / N : ℂ) =
    (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_two_pi_mul_I_mul_div (N k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * k / N)‖ = 1 := by
  rw [show (2 * (Real.pi : ℂ) * Complex.I * k / N : ℂ) =
    (((2 * Real.pi * k / N : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- `N`-th power of `exp (2 * π * I / N)` equals `1` for `N ≠ 0`. -/
lemma exp_two_pi_mul_I_div_pow_self {N : ℕ} (hN : N ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I / N) ^ N = 1 := by
  rw [← Complex.exp_nat_mul]
  rw [show (N : ℂ) * (2 * Real.pi * Complex.I / N) = 2 * Real.pi * Complex.I by
    field_simp [Nat.cast_ne_zero.mpr hN], Complex.exp_two_pi_mul_I]

/-- `exp (2 * π * I / N) ≠ 1` whenever `2 ≤ N`. -/
lemma exp_two_pi_mul_I_div_ne_one {N : ℕ} (hN : 2 ≤ N) :
    Complex.exp (2 * Real.pi * Complex.I / N) ≠ 1 := by
  have hN0 : N ≠ 0 := by omega
  rw [show 2 * (Real.pi : ℂ) * Complex.I / N = 2 * Real.pi * Complex.I * (1 : ℕ) / N by simp,
    ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN0]
  exact fun hdvd ↦ absurd (Nat.le_of_dvd one_pos hdvd) (by omega)

/-- Trigonometric formula for `unpertT` at `ρ₀ = exp (2 * π * I / N)` when `2 ≤ N`:
`T_k = exp (I * π * (k - 1) / N) * (Real.sin (π * k / N) / Real.sin (π / N))`. -/
theorem unpertT_pi_div_eq_trig {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k =
      Complex.exp (Complex.I * Real.pi * ((k : ℂ) - 1) / N) *
        ((Real.sin (Real.pi * k / N) / Real.sin (Real.pi / N) : ℝ) : ℂ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_gt : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hsin_pos : 0 < Real.sin (Real.pi / N) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hN_pos) (div_lt_self Real.pi_pos hN_gt)
  have hsin_ne : (Real.sin (Real.pi / N) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  apply mul_left_cancel₀ (sub_ne_zero.mpr (exp_two_pi_mul_I_div_ne_one hN).symm)
  rw [one_sub_mul_unpertT]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfactor (z : ℂ) : (1 : ℂ) - Complex.exp (2 * Complex.I * z) =
      Complex.exp (Complex.I * z) * -(2 * Complex.I * Complex.sin z) := by
    rw [Complex.sin, show -z * Complex.I = -(Complex.I * z) by ring,
      show z * Complex.I = Complex.I * z by ring]
    have hmul : -(2 * Complex.I * ((Complex.exp (-(Complex.I * z)) -
        Complex.exp (Complex.I * z)) * Complex.I / 2)) =
        Complex.exp (-(Complex.I * z)) - Complex.exp (Complex.I * z) := by
      calc _ = (Complex.exp (-(Complex.I * z)) - Complex.exp (Complex.I * z)) *
          (-(Complex.I * Complex.I)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
    rw [hmul, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show Complex.I * z + -(Complex.I * z) = 0 by ring,
      show Complex.I * z + Complex.I * z = 2 * Complex.I * z by ring, Complex.exp_zero]
  have h1ρ : (1 : ℂ) - ρ₀ =
      Complex.exp (Complex.I * (Real.pi / N)) * -(2 * Complex.I * Complex.sin (Real.pi / N)) := by
    simpa [ρ₀, show 2 * Complex.I * ((Real.pi : ℂ) / N) = 2 * Real.pi * Complex.I / N by ring]
      using hfactor (Real.pi / N)
  have h1ρk : (1 : ℂ) - ρ₀ ^ k = Complex.exp (Complex.I * (Real.pi * k / N)) *
      -(2 * Complex.I * Complex.sin (Real.pi * k / N)) := by
    have hpow : ρ₀ ^ k = Complex.exp (2 * Complex.I * (Real.pi * k / N)) := by
      simp only [ρ₀, ← Complex.exp_nat_mul]; congr 1; ring
    rw [hpow]; exact hfactor (Real.pi * k / N)
  have hexp_mul : Complex.exp (Complex.I * Real.pi * ((k : ℂ) - 1) / N) *
      Complex.exp (Complex.I * (Real.pi / N)) = Complex.exp (Complex.I * (Real.pi * k / N)) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hN_ne]; ring
  rw [h1ρ, h1ρk, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_sin]
  have hsin_eq1 : ((Real.pi / N : ℝ) : ℂ) = (Real.pi : ℂ) / N := by push_cast; rfl
  have hsin_eq2 : ((Real.pi * k / N : ℝ) : ℂ) = (Real.pi : ℂ) * k / N := by push_cast; rfl
  rw [hsin_eq1, hsin_eq2]
  have hsin_ne' : Complex.sin ((Real.pi : ℂ) / N) ≠ 0 := by
    rwa [← hsin_eq1, ← Complex.ofReal_sin]
  apply Eq.symm
  calc
    Complex.exp (Complex.I * (Real.pi / N)) * -(2 * Complex.I * Complex.sin (Real.pi / N)) *
        (Complex.exp (Complex.I * Real.pi * ((k : ℂ) - 1) / N) *
          (Complex.sin (Real.pi * k / N) / Complex.sin (Real.pi / N)))
      = (Complex.exp (Complex.I * Real.pi * ((k : ℂ) - 1) / N) *
            Complex.exp (Complex.I * (Real.pi / N))) *
          -(2 * Complex.I * Complex.sin (Real.pi * k / N)) *
          (Complex.sin (Real.pi / N) / Complex.sin (Real.pi / N)) := by ring
    _ = Complex.exp (Complex.I * (Real.pi * k / N)) *
          -(2 * Complex.I * Complex.sin (Real.pi * k / N)) := by
        rw [hexp_mul, div_self hsin_ne', mul_one]

/-- At `ρ₀ = exp (2 * π * I / N)` (`2 ≤ N`), `unpertT ρ₀ N = 0`. -/
@[simp]
lemma unpertT_pi_div_N {N : ℕ} (hN : 2 ≤ N) :
    unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) N = 0 := by
  rw [unpertT_eq_div_of_ne_one (exp_two_pi_mul_I_div_ne_one hN),
    exp_two_pi_mul_I_div_pow_self (by omega), sub_self, zero_div]

/-- At `ρ₀ = exp (2 * π * I / N)` (`2 ≤ N`), `unpertT ρ₀ (N + 1) = 1`. -/
@[simp]
lemma unpertT_pi_div_N_add_one {N : ℕ} (hN : 2 ≤ N) :
    unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) (N + 1) = 1 := by
  have h := unpertT_succ_sub (Complex.exp (2 * Real.pi * Complex.I / N)) N
  rw [unpertT_pi_div_N hN, exp_two_pi_mul_I_div_pow_self (by omega), sub_zero] at h; exact h

/-- At `ρ₀ = exp (2 * π * I / N)` (`2 ≤ N`), `unpertT ρ₀ (N - 1) = -(exp (2 * π * I / N))⁻¹`. -/
@[simp]
lemma unpertT_pi_div_N_sub_one {N : ℕ} (hN : 2 ≤ N) :
    unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) (N - 1) =
      -(Complex.exp (2 * Real.pi * Complex.I / N))⁻¹ := by
  set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have h := unpertT_succ_sub ρ₀ (N - 1)
  rw [hN1, unpertT_pi_div_N hN, zero_sub] at h
  have hpow : ρ₀ ^ (N - 1) = ρ₀⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [← pow_succ, hN1]; exact exp_two_pi_mul_I_div_pow_self (by omega)
  rw [← hpow]; linear_combination -h

/-- Jordan-inequality bound `‖unpertT (exp (2 * π * I / N)) k‖ ≤ N / 2` for `2 ≤ N`. -/
lemma norm_unpertT_pi_div_le {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ‖unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ (N : ℝ) / 2 := by
  rw [unpertT_pi_div_eq_trig hN k, norm_mul]
  have hexp_norm : ‖Complex.exp (Complex.I * Real.pi * ((k : ℂ) - 1) / N)‖ = 1 := by
    rw [show (Complex.I * Real.pi * ((k : ℂ) - 1) / N : ℂ) =
      (((Real.pi * ((k : ℝ) - 1) / N : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hθ_le : Real.pi / N ≤ Real.pi / 2 := by
    rw [div_le_div_iff_of_pos_left Real.pi_pos hN_pos zero_lt_two]; exact_mod_cast hN
  have hjordan : 2 / (N : ℝ) ≤ Real.sin (Real.pi / N) := by
    have h := Real.mul_le_sin (by positivity) hθ_le
    rwa [show 2 / Real.pi * (Real.pi / N) = 2 / (N : ℝ) by field_simp [Real.pi_ne_zero]] at h
  have hsin_pos : 0 < Real.sin (Real.pi / N) :=
    lt_of_lt_of_le (div_pos zero_lt_two hN_pos) hjordan
  rw [abs_div, abs_of_pos hsin_pos]
  calc
    |Real.sin (Real.pi * k / N)| / Real.sin (Real.pi / N)
      ≤ 1 / Real.sin (Real.pi / N) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hsin_pos.le
    _ ≤ 1 / (2 / (N : ℝ)) := one_div_le_one_div_of_le (div_pos zero_lt_two hN_pos) hjordan
    _ = (N : ℝ) / 2 := by rw [one_div, inv_div]

/-- General linear norm bound `‖unpertT ρ₀ k‖ ≤ k` whenever `‖ρ₀‖ = 1`. -/
lemma norm_unpertT_le_of_norm_eq_one {ρ₀ : ℂ} (hρ : ‖ρ₀‖ = 1) (k : ℕ) :
    ‖unpertT ρ₀ k‖ ≤ k := by
  rw [unpertT_eq_geom_sum]
  calc
    ‖∑ j ∈ Finset.range k, ρ₀ ^ j‖ ≤ ∑ j ∈ Finset.range k, ‖ρ₀ ^ j‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_pow, hρ, one_pow]
    _ = k := by simp

/-! ### Example `exmp: basic`: autonomous rotation composition -/

/-- **Autonomous root-of-unity composition**: for `N ≥ 2` and
`ρ₀ = exp (2 * π * I / N)`, the `N`-fold composition `parabolicCompGL (fun _ ↦ ρ₀) 0 hρ N` equals
`1 : GL (Fin 2) ℂ` and `parabolicCompMap (fun _ ↦ ρ₀) 0 hρ N` is the identity on `OnePoint ℂ`. -/
theorem exmp_basic_parabolicCompMap {N : ℕ} (hN : 2 ≤ N) :
    let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    let hρ : ∀ _ : ℕ, ρ₀ ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
    parabolicCompGL (fun _ ↦ ρ₀) 0 hρ N = 1 ∧
      ∀ z : OnePoint ℂ, parabolicCompMap (fun _ ↦ ρ₀) 0 hρ N z = z := by
  intro ρ₀ hρ
  rcases onlyRho_composition (fun _ ↦ ρ₀) hρ N with ⟨-, hdiff, h00, h01, h10, h11, -⟩
  have hq_eq : polyQ (fun _ ↦ ρ₀) 0 N = unpertT ρ₀ N := by
    rw [polyQ_eq_pertRec ρ₀ (fun _ ↦ ρ₀) 0 N, unpertT_def]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self]
    rfl
  have hprod : (∏ k ∈ Finset.Icc 1 N, ρ₀) = 1 := by
    rw [Finset.prod_const, Nat.card_Icc, show N + 1 - 1 = N by omega]
    exact exp_two_pi_mul_I_div_pow_self (by omega)
  have hqN : polyQ (fun _ ↦ ρ₀) 0 N = 0 := hq_eq.trans (unpertT_pi_div_N hN)
  have hGL : parabolicCompGL (fun _ ↦ ρ₀) 0 hρ N = 1 := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j
    · simpa [hdiff, hprod] using h00
    · simpa using h01
    · simpa [hqN] using h10
    · simpa using h11
  exact ⟨hGL, fun z ↦ by rw [parabolicCompMap_def, hGL, one_smul]⟩

/-! ### Difference formula `lem:relationship` and general helpers -/

/-- Congruence lemma: `pertRec ρ₀ a b x₀ x₁ k` depends on `a, b` only at `1 ≤ j ≤ k - 1`. -/
lemma pertRec_congr {ρ₀ : ℂ} {a a' b b' : ℕ → ℂ} {x₀ x₁ : ℂ} {k : ℕ}
    (ha : ∀ j ∈ Finset.Icc 1 (k - 1), a j = a' j)
    (hb : ∀ j ∈ Finset.Icc 1 (k - 1), b j = b' j) :
    pertRec ρ₀ a b x₀ x₁ k = pertRec ρ₀ a' b' x₀ x₁ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [pertRec_add_two, pertRec_add_two,
      ih0 (fun j hj ↦ ha j (Finset.Icc_subset_Icc_right (by omega) hj))
        (fun j hj ↦ hb j (Finset.Icc_subset_Icc_right (by omega) hj)),
      ih1 (fun j hj ↦ ha j (Finset.Icc_subset_Icc_right (by omega) hj))
        (fun j hj ↦ hb j (Finset.Icc_subset_Icc_right (by omega) hj)),
      ha (k + 1) (by simp), hb (k + 1) (by simp)]

/-- **Discrete Duhamel difference formula**: for
`q = pertRec ρ₀ a b 0 1`
and `T = unpertT ρ₀`, for every `k : ℕ`,
`q k - T k = ∑ j ∈ Finset.Icc 1 (k - 1), (a j * q j - b j * q (j - 1)) * T (k - j)`. -/
theorem pertRec_sub_unpertT_eq_sum (ρ₀ : ℂ) (a b : ℕ → ℂ) (k : ℕ) :
    let q := pertRec ρ₀ a b 0 1
    let T := unpertT ρ₀
    q k - T k = ∑ j ∈ Finset.Icc 1 (k - 1), (a j * q j - b j * q (j - 1)) * T (k - j) := by
  dsimp only; set q := pertRec ρ₀ a b 0 1; set Δ : ℕ → ℂ := fun j ↦ a j * q j - b j * q (j - 1)
  induction k using Nat.twoStepInduction with
  | zero => simp [q]
  | one => simp [q]
  | more k ih0 ih1 =>
    have hstep : q (k + 2) - unpertT ρ₀ (k + 2) =
        (1 + ρ₀) * (q (k + 1) - unpertT ρ₀ (k + 1)) - ρ₀ * (q k - unpertT ρ₀ k) + Δ (k + 1) := by
      have hq := pertRec_add_two ρ₀ a b 0 1 k; have hT := unpertT_add_two ρ₀ k
      simp only [Δ, Nat.add_sub_cancel]; linear_combination hq - hT
    rw [hstep, ih1, ih0, Nat.add_sub_cancel]
    have hsum_ext : ∑ j ∈ Finset.Icc 1 (k - 1), Δ j * unpertT ρ₀ (k - j) =
        ∑ j ∈ Finset.Icc 1 k, Δ j * unpertT ρ₀ (k - j) := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), Nat.sub_self, unpertT_zero, mul_zero,
          zero_add]
    rw [hsum_ext, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcombine : ∑ j ∈ Finset.Icc 1 k, ((1 + ρ₀) * (Δ j * unpertT ρ₀ (k + 1 - j)) -
          ρ₀ * (Δ j * unpertT ρ₀ (k - j))) =
        ∑ j ∈ Finset.Icc 1 k, Δ j * unpertT ρ₀ (k + 2 - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
      rw [show k + 1 - j = (k - j) + 1 by omega, show k + 2 - j = (k - j) + 2 by omega,
        unpertT_add_two]; ring
    have hIcc2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hcombine, show k + 2 - 1 = k + 1 by rfl, hIcc2, Finset.sum_insert (by simp),
      show k + 2 - (k + 1) = 1 by omega, unpertT_one, mul_one]; ring

/-- Forward difference formula for `pertRec ρ₀ a b 0 1`:
`q (k + 1) - q k = ρ₀ ^ k + ∑ j ∈ Finset.Icc 1 k, (a j * q j - b j * q (j - 1)) * ρ₀ ^ (k - j)`. -/
theorem pertRec_succ_sub_eq_sum (ρ₀ : ℂ) (a b : ℕ → ℂ) (k : ℕ) :
    let q := pertRec ρ₀ a b 0 1
    q (k + 1) - q k =
      ρ₀ ^ k + ∑ j ∈ Finset.Icc 1 k, (a j * q j - b j * q (j - 1)) * ρ₀ ^ (k - j) := by
  dsimp only; set q := pertRec ρ₀ a b 0 1; set Δ : ℕ → ℂ := fun j ↦ a j * q j - b j * q (j - 1)
  have hsplit : q (k + 1) - q k = (q (k + 1) - unpertT ρ₀ (k + 1)) +
      (unpertT ρ₀ (k + 1) - unpertT ρ₀ k) - (q k - unpertT ρ₀ k) := by ring
  rw [hsplit, pertRec_sub_unpertT_eq_sum, pertRec_sub_unpertT_eq_sum, unpertT_succ_sub,
    Nat.add_sub_cancel]
  have hsum_ext : ∑ j ∈ Finset.Icc 1 (k - 1), Δ j * unpertT ρ₀ (k - j) =
      ∑ j ∈ Finset.Icc 1 k, Δ j * unpertT ρ₀ (k - j) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), Nat.sub_self, unpertT_zero, mul_zero,
        zero_add]
  rw [hsum_ext]
  have hsub : ∑ j ∈ Finset.Icc 1 k, Δ j * unpertT ρ₀ (k + 1 - j) -
        ∑ j ∈ Finset.Icc 1 k, Δ j * unpertT ρ₀ (k - j) =
      ∑ j ∈ Finset.Icc 1 k, Δ j * ρ₀ ^ (k - j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [show k + 1 - j = (k - j) + 1 by omega, ← mul_sub, unpertT_succ_sub]
  linear_combination hsub

lemma norm_sum_Icc_le {f : ℕ → ℂ} {m N : ℕ} {B : ℝ} (hB : 0 ≤ B) (hm : m ≤ N)
    (hf : ∀ j ∈ Finset.Icc 1 m, ‖f j‖ ≤ B) : ‖∑ j ∈ Finset.Icc 1 m, f j‖ ≤ (N : ℝ) * B := by
  calc
    ‖∑ j ∈ Finset.Icc 1 m, f j‖ ≤ ∑ j ∈ Finset.Icc 1 m, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 m, B := Finset.sum_le_sum hf
    _ = (m : ℝ) * B := by
        simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    _ ≤ (N : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hB

lemma norm_two_pi_I_mul (z : ℂ) : ‖2 * Real.pi * Complex.I * z‖ = 2 * Real.pi * ‖z‖ := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]

lemma norm_sq_div_four_le {ε : ℂ} {Cε : ℝ} {N : ℕ} (hε : ‖ε‖ ≤ Cε / (N : ℝ) ^ 2) :
    ‖ε ^ 2‖ ≤ Cε ^ 2 / (N : ℝ) ^ 4 := by
  rw [norm_pow]
  calc
    ‖ε‖ ^ 2 ≤ (Cε / (N : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hε 2
    _ = Cε ^ 2 / (N : ℝ) ^ 4 := by ring

lemma norm_sub_sq_le_div {E ε : ℂ} {C Cε : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hE : ‖E‖ ≤ C / (N : ℝ) ^ 3) (hε : ‖ε‖ ≤ Cε / (N : ℝ) ^ 2) :
    ‖E - ε ^ 2‖ ≤ (C + Cε ^ 2) / (N : ℝ) ^ 3 := by
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε_sq : ‖ε ^ 2‖ ≤ Cε ^ 2 / (N : ℝ) ^ 3 := le_trans (norm_sq_div_four_le hε)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hN_ge (by omega)))
  linarith [norm_sub_le E (ε ^ 2),
    show C / (N : ℝ) ^ 3 + Cε ^ 2 / (N : ℝ) ^ 3 = (C + Cε ^ 2) / (N : ℝ) ^ 3 by ring]

/-! ### Quadratic difference and growth bounds `lem:q_kdifferencebound` -/

private lemma norm_pert_step_le_of_cubic_shared {C : ℝ} (hC : 0 < C) {N : ℕ} (hN : 1 ≤ N)
    {a b c e E₁ E₂ : ℂ} (ha : a = c / (N : ℂ) ^ 2 + e + E₁) (hb : b = c / (N : ℂ) ^ 2 + e + E₂)
    (hc : ‖c‖ ≤ C) (he : ‖e‖ ≤ C / (N : ℝ) ^ 3)
    (hE1 : ‖E₁‖ ≤ C / (N : ℝ) ^ 4) (hE2 : ‖E₂‖ ≤ C / (N : ℝ) ^ 4)
    {q₁ q₀ : ℂ} (hq1 : ‖q₁‖ ≤ 2 * (N : ℝ)) (hq0 : ‖q₀‖ ≤ 2 * (N : ℝ))
    (hdiff : ‖q₁ - q₀‖ ≤ 4) :
    ‖a * q₁ - b * q₀‖ ≤ 8 * C / (N : ℝ) ^ 2 + 4 * C / (N : ℝ) ^ 3 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [show a * q₁ - b * q₀ = (c / (N : ℂ) ^ 2 + e) * (q₁ - q₀) + E₁ * q₁ - E₂ * q₀ by
    rw [ha, hb]; ring]
  have hc' : ‖c / (N : ℂ) ^ 2‖ ≤ C / (N : ℝ) ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hc (by positivity)
  have he' : ‖e‖ ≤ C / (N : ℝ) ^ 2 := le_trans he
    (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hN_ge (by omega)))
  have hce : ‖c / (N : ℂ) ^ 2 + e‖ ≤ 2 * C / (N : ℝ) ^ 2 := by
    linarith [norm_add_le (c / (N : ℂ) ^ 2) e,
      show C / (N : ℝ) ^ 2 + C / (N : ℝ) ^ 2 = 2 * C / (N : ℝ) ^ 2 by ring]
  have h1 : ‖(c / (N : ℂ) ^ 2 + e) * (q₁ - q₀)‖ ≤ 8 * C / (N : ℝ) ^ 2 := by
    rw [norm_mul]
    calc
      ‖c / (N : ℂ) ^ 2 + e‖ * ‖q₁ - q₀‖ ≤ (2 * C / (N : ℝ) ^ 2) * 4 :=
          mul_le_mul hce hdiff (norm_nonneg _) (by positivity)
      _ = 8 * C / (N : ℝ) ^ 2 := by ring
  have h2 : ‖E₁ * q₁‖ ≤ 2 * C / (N : ℝ) ^ 3 := by
    rw [norm_mul]
    calc
      ‖E₁‖ * ‖q₁‖ ≤ (C / (N : ℝ) ^ 4) * (2 * N) :=
          mul_le_mul hE1 hq1 (norm_nonneg _) (by positivity)
      _ = 2 * C / (N : ℝ) ^ 3 := by field_simp [hN_pos.ne']
  have h3 : ‖E₂ * q₀‖ ≤ 2 * C / (N : ℝ) ^ 3 := by
    rw [norm_mul]
    calc
      ‖E₂‖ * ‖q₀‖ ≤ (C / (N : ℝ) ^ 4) * (2 * N) :=
          mul_le_mul hE2 hq0 (norm_nonneg _) (by positivity)
      _ = 2 * C / (N : ℝ) ^ 3 := by field_simp [hN_pos.ne']
  linarith [norm_sub_le ((c / (N : ℂ) ^ 2 + e) * (q₁ - q₀) + E₁ * q₁) (E₂ * q₀),
    norm_add_le ((c / (N : ℂ) ^ 2 + e) * (q₁ - q₀)) (E₁ * q₁),
    show 2 * C / (N : ℝ) ^ 3 + 2 * C / (N : ℝ) ^ 3 = 4 * C / (N : ℝ) ^ 3 by ring]

private lemma pertRec_diff_bound_large_of_cubic_shared {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (a b c e E₁ E₂ : ℕ → ℂ),
        (∀ k ∈ Finset.Icc 1 N,
          a k = c k / (N : ℂ) ^ 2 + e k + E₁ k ∧
          b k = c k / (N : ℂ) ^ 2 + e k + E₂ k ∧
          ‖c k‖ ≤ C ∧ ‖e k‖ ≤ C / (N : ℝ) ^ 3 ∧
          ‖E₁ k‖ ≤ C / (N : ℝ) ^ 4 ∧ ‖E₂ k‖ ≤ C / (N : ℝ) ^ 4) →
        let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
        let q := pertRec ρ₀ a b 0 1
        let T := unpertT ρ₀
        ∀ k ∈ Finset.Icc 1 (N + 1),
          ‖q k - q (k - 1)‖ ≤ 4 ∧ ‖q k - T k‖ ≤ 6 * C ∧ ‖q k‖ ≤ 2 * (N : ℝ) := by
  refine ⟨max 2 (Nat.ceil (12 * C + 1)), le_max_left _ _, fun N hN a b c e E₁ E₂ hcoef ↦ ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_real : 12 * C + 1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N); set q := pertRec ρ₀ a b 0 1
  have hρ_norm : ‖ρ₀‖ = 1 := norm_exp_two_pi_mul_I_div N
  have hbound : ∀ m : ℕ, m ≤ N + 1 → (∀ j ≤ m, ‖q j‖ ≤ 2 * (N : ℝ)) ∧
      (∀ j ∈ Finset.Icc 1 m, ‖q j - q (j - 1)‖ ≤ 4 ∧ ‖q j - unpertT ρ₀ j‖ ≤ 6 * C) := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨fun j hj ↦ ?_, fun j hj ↦ by simp at hj⟩
      have hj0 : j = 0 := by omega
      subst hj0; simp only [q, pertRec_zero, norm_zero]; positivity
    | succ m ih =>
      intro hm; rcases ih (by omega) with ⟨ih_norm, ih_step⟩
      by_cases hm0 : m = 0
      · subst hm0; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · simp only [q, pertRec_zero, norm_zero]; positivity
          · simp only [q, pertRec_one, norm_one]; linarith
        · have hj1 : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
          subst hj1; simp only [q, pertRec_one, unpertT_one, sub_self, norm_zero]
          exact ⟨by norm_num, by positivity⟩
      · have hm_le_N : m ≤ N := by omega
        have hstep_term : ∀ j ∈ Finset.Icc 1 m,
            ‖a j * q j - b j * q (j - 1)‖ ≤ 8 * C / (N : ℝ) ^ 2 + 4 * C / (N : ℝ) ^ 3 := by
          intro j hj; have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
          rcases hcoef j (Finset.Icc_subset_Icc_right hm_le_N hj) with
            ⟨ha_eq, hb_eq, hc_le, he_le, hE1_le, hE2_le⟩
          exact norm_pert_step_le_of_cubic_shared hC (by omega) ha_eq hb_eq hc_le he_le hE1_le
            hE2_le (ih_norm j hj_le) (ih_norm (j - 1) (by omega)) (ih_step j hj).1
        have hpow3 : 4 * C / (N : ℝ) ^ 3 ≤ 4 * C / (N : ℝ) ^ 2 := div_le_div_of_nonneg_left
          (by positivity) (by positivity) (pow_le_pow_right₀ hN_ge (by omega))
        have hstep1 : ‖q (m + 1) - q m‖ ≤ 4 := by
          rw [pertRec_succ_sub_eq_sum]
          have hpow : ‖ρ₀ ^ m‖ = 1 := by rw [norm_pow, hρ_norm, one_pow]
          have hsum_le :
              ‖∑ j ∈ Finset.Icc 1 m, (a j * q j - b j * q (j - 1)) * ρ₀ ^ (m - j)‖ ≤ 1 := by
            calc
              ‖∑ j ∈ Finset.Icc 1 m, (a j * q j - b j * q (j - 1)) * ρ₀ ^ (m - j)‖
                ≤ (N : ℝ) * (8 * C / (N : ℝ) ^ 2 + 4 * C / (N : ℝ) ^ 3) :=
                    norm_sum_Icc_le (by positivity) hm_le_N fun j hj ↦ by
                      rw [norm_mul, norm_pow, hρ_norm, one_pow, mul_one]; exact hstep_term j hj
              _ ≤ (N : ℝ) * (8 * C / (N : ℝ) ^ 2 + 4 * C / (N : ℝ) ^ 2) := by gcongr
              _ = 12 * C / (N : ℝ) := by field_simp [hN_pos.ne']; ring
              _ ≤ 1 := by rw [div_le_one hN_pos]; linarith
          linarith [norm_add_le (ρ₀ ^ m)
            (∑ j ∈ Finset.Icc 1 m, (a j * q j - b j * q (j - 1)) * ρ₀ ^ (m - j))]
        have hstep2_diff : ‖q (m + 1) - unpertT ρ₀ (m + 1)‖ ≤ 6 * C := by
          rw [pertRec_sub_unpertT_eq_sum, Nat.add_sub_cancel]
          calc
            ‖∑ j ∈ Finset.Icc 1 m, (a j * q j - b j * q (j - 1)) * unpertT ρ₀ (m + 1 - j)‖
              ≤ (N : ℝ) * ((8 * C / (N : ℝ) ^ 2 + 4 * C / (N : ℝ) ^ 3) * ((N : ℝ) / 2)) :=
                  norm_sum_Icc_le (by positivity) hm_le_N fun j hj ↦ by
                    rw [norm_mul]; exact mul_le_mul (hstep_term j hj)
                      (norm_unpertT_pi_div_le hN2 _) (norm_nonneg _) (by positivity)
            _ ≤ (N : ℝ) * ((8 * C / (N : ℝ) ^ 2 + 4 * C / (N : ℝ) ^ 2) * ((N : ℝ) / 2)) := by
                gcongr
            _ = 6 * C := by field_simp [hN_pos.ne']; ring
        have hstep2_norm : ‖q (m + 1)‖ ≤ 2 * (N : ℝ) := by
          have hT : ‖unpertT ρ₀ (m + 1)‖ ≤ (N : ℝ) / 2 := norm_unpertT_pi_div_le hN2 _
          have htri := norm_add_le (unpertT ρ₀ (m + 1)) (q (m + 1) - unpertT ρ₀ (m + 1))
          rw [add_sub_cancel] at htri; linarith
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · rcases Nat.lt_or_eq_of_le hj with _ | rfl; exacts [ih_norm j (by omega), hstep2_norm]
        · rcases Nat.lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with _ | rfl
          exacts [ih_step j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩),
            ⟨hstep1, hstep2_diff⟩]
  exact fun k hk ↦ ⟨(hbound (N + 1) le_rfl).2 k hk |>.1,
    (hbound (N + 1) le_rfl).2 k hk |>.2, (hbound (N + 1) le_rfl).1 k (Finset.mem_Icc.mp hk).2⟩

/-- **Quadratic perturbation difference and growth bound (generalized with shared `O(1 / N ^ 3)`
term)**: for `a_k = c_k / N^2 + e_k + E_{1,k}`, `b_k = c_k / N^2 + e_k + E_{2,k}` with
`‖c_k‖ ≤ C`, `‖e_k‖ ≤ C / N^3`, and `‖E_{j,k}‖ ≤ C / N^4` (`1 ≤ k ≤ N`), there exist uniform
constants `C_diff > 0` and `C' > 0` independent of `N` and `k` such that for all `N ≥ 1` and
`1 ≤ k ≤ N + 1`, `‖q_k - q_{k-1}‖ ≤ C_diff`, `‖q_k - T_k‖ ≤ C'`, and `‖q_k‖ ≤ 2 N + C'`. -/
theorem pertRec_diff_bound_of_cubic_shared {C : ℝ} (hC : 0 < C) :
    ∃ C_diff > 0, ∃ C' > 0, ∀ (N : ℕ), 1 ≤ N →
      ∀ (a b c e E₁ E₂ : ℕ → ℂ),
        (∀ k ∈ Finset.Icc 1 N,
          a k = c k / (N : ℂ) ^ 2 + e k + E₁ k ∧
          b k = c k / (N : ℂ) ^ 2 + e k + E₂ k ∧
          ‖c k‖ ≤ C ∧ ‖e k‖ ≤ C / (N : ℝ) ^ 3 ∧
          ‖E₁ k‖ ≤ C / (N : ℝ) ^ 4 ∧ ‖E₂ k‖ ≤ C / (N : ℝ) ^ 4) →
        let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
        let q := pertRec ρ₀ a b 0 1
        let T := unpertT ρ₀
        ∀ k ∈ Finset.Icc 1 (N + 1),
          ‖q k - q (k - 1)‖ ≤ C_diff ∧ ‖q k - T k‖ ≤ C' ∧ ‖q k‖ ≤ 2 * (N : ℝ) + C' := by
  obtain ⟨N₀, _, hlarge⟩ := pertRec_diff_bound_large_of_cubic_shared hC
  let M : ℝ := (3 + 6 * C) ^ (N₀ + 1); have hM_pos : 0 < M := by positivity
  refine ⟨max 4 (2 * M), by positivity, max (6 * C) (M + (N₀ : ℝ) + 1), by positivity,
    fun N hN a b c e E₁ E₂ hcoef ↦ ?_⟩
  dsimp only
  by_cases hN_large : N₀ ≤ N
  · intro k hk; rcases hlarge N hN_large a b c e E₁ E₂ hcoef k hk with ⟨h1, h2, h3⟩
    exact ⟨le_trans h1 (le_max_left _ _), le_trans h2 (le_max_left _ _),
      by linarith [show 0 ≤ max (6 * C) (M + (N₀ : ℝ) + 1) by positivity]⟩
  · have hN_lt : N < N₀ := Nat.lt_of_not_ge hN_large
    have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
    set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N); set q := pertRec ρ₀ a b 0 1
    have hρ_norm : ‖ρ₀‖ = 1 := norm_exp_two_pi_mul_I_div N
    have hstep_growth : ∀ k : ℕ, k ≤ N + 1 → ‖q k‖ ≤ (3 + 6 * C) ^ k := by
      intro k; induction k using Nat.twoStepInduction with
      | zero => intro _; simp [q]
      | one => intro _; simp only [q, pertRec_one, norm_one, pow_one]; linarith
      | more k ih0 ih1 =>
        intro hk; rcases hcoef (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with
          ⟨ha_eq, hb_eq, hc_le, he_le, hE1_le, hE2_le⟩
        have hc' : ‖c (k + 1) / (N : ℂ) ^ 2‖ ≤ C := by
          rw [norm_div, norm_pow, Complex.norm_natCast]
          exact le_trans (div_le_div_of_nonneg_right hc_le (by positivity))
            (div_le_self hC.le (one_le_pow₀ hN_ge))
        have he' := le_trans he_le (div_le_self hC.le (one_le_pow₀ hN_ge))
        have hE1' := le_trans hE1_le (div_le_self hC.le (one_le_pow₀ hN_ge))
        have hE2' := le_trans hE2_le (div_le_self hC.le (one_le_pow₀ hN_ge))
        have ha_le : ‖a (k + 1)‖ ≤ 3 * C := by
          rw [ha_eq]
          linarith [norm_add_le (c (k + 1) / (N : ℂ) ^ 2 + e (k + 1)) (E₁ (k + 1)),
            norm_add_le (c (k + 1) / (N : ℂ) ^ 2) (e (k + 1))]
        have hb_le : ‖b (k + 1)‖ ≤ 3 * C := by
          rw [hb_eq]
          linarith [norm_add_le (c (k + 1) / (N : ℂ) ^ 2 + e (k + 1)) (E₂ (k + 1)),
            norm_add_le (c (k + 1) / (N : ℂ) ^ 2) (e (k + 1))]
        have hc1 : ‖1 + ρ₀ + a (k + 1)‖ ≤ 2 + 3 * C := by
          have ht2 := norm_add_le (1 : ℂ) ρ₀; rw [norm_one, hρ_norm] at ht2
          linarith [norm_add_le (1 + ρ₀) (a (k + 1))]
        have hc2 : ‖ρ₀ + b (k + 1)‖ ≤ 1 + 3 * C := by
          have ht1 := norm_add_le ρ₀ (b (k + 1)); rw [hρ_norm] at ht1; linarith
        have ih0' : ‖q k‖ ≤ (3 + 6 * C) ^ (k + 1) :=
          le_trans (ih0 (by omega)) (pow_le_pow_right₀ (by linarith) (by omega))
        rw [show q (k + 2) = pertRec ρ₀ a b 0 1 (k + 2) from rfl, pertRec_add_two]
        have hm1 : ‖(1 + ρ₀ + a (k + 1)) * q (k + 1)‖ ≤ (2 + 3 * C) * (3 + 6 * C) ^ (k + 1) := by
          rw [norm_mul]; exact mul_le_mul hc1 (ih1 (by omega)) (norm_nonneg _) (by positivity)
        have hm2 : ‖(ρ₀ + b (k + 1)) * q k‖ ≤ (1 + 3 * C) * (3 + 6 * C) ^ (k + 1) := by
          rw [norm_mul]; exact mul_le_mul hc2 ih0' (norm_nonneg _) (by positivity)
        calc
          ‖(1 + ρ₀ + a (k + 1)) * q (k + 1) - (ρ₀ + b (k + 1)) * q k‖
            ≤ (2 + 3 * C) * (3 + 6 * C) ^ (k + 1) + (1 + 3 * C) * (3 + 6 * C) ^ (k + 1) := by
                linarith [norm_sub_le ((1 + ρ₀ + a (k + 1)) * q (k + 1)) ((ρ₀ + b (k + 1)) * q k)]
          _ = (3 + 6 * C) ^ (k + 2) := by ring
    intro k hk; have hk_le : k ≤ N + 1 := (Finset.mem_Icc.mp hk).2
    have hq_k : ‖q k‖ ≤ M :=
      le_trans (hstep_growth k hk_le) (pow_le_pow_right₀ (by linarith) (by omega))
    have hq_km1 : ‖q (k - 1)‖ ≤ M :=
      le_trans (hstep_growth (k - 1) (by omega)) (pow_le_pow_right₀ (by linarith) (by omega))
    have hT_k : ‖unpertT ρ₀ k‖ ≤ (N₀ : ℝ) + 1 := by
      have h1 := norm_unpertT_le_of_norm_eq_one hρ_norm k
      have h2 : (k : ℝ) ≤ (N₀ : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ N₀ + 1)
      linarith
    refine ⟨le_trans (by linarith [norm_sub_le (q k) (q (k - 1))] : ‖q k - q (k - 1)‖ ≤ 2 * M)
      (le_max_right _ _), le_trans (by linarith [norm_sub_le (q k) (unpertT ρ₀ k)] :
        ‖q k - unpertT ρ₀ k‖ ≤ M + (N₀ : ℝ) + 1) (le_max_right _ _), ?_⟩
    have hle : M ≤ max (6 * C) (M + (N₀ : ℝ) + 1) :=
      le_trans (by linarith [show (0 : ℝ) ≤ (N₀ : ℝ) + 1 by positivity]) (le_max_right _ _)
    linarith [show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity]

/-- **Quadratic perturbation difference and growth bound**:
for `a_k = c_k / N^2 + E_{1,k}` and `b_k = c_k / N^2 + E_{2,k}` with `‖c_k‖ ≤ C` and
`‖E_{j,k}‖ ≤ C / N^4` (`1 ≤ k ≤ N`), there exist uniform constants `C_diff > 0` and `C' > 0`
independent of `N` and `k` such that for all `N ≥ 1` and `1 ≤ k ≤ N + 1`,
`‖q_k - q_{k-1}‖ ≤ C_diff`, `‖q_k - T_k‖ ≤ C'`, and `‖q_k‖ ≤ 2 N + C'`. -/
theorem pertRec_quadratic_diff_bound {C : ℝ} (hC : 0 < C) :
    ∃ C_diff > 0, ∃ C' > 0, ∀ (N : ℕ), 1 ≤ N →
      ∀ (a b c E₁ E₂ : ℕ → ℂ),
        (∀ k ∈ Finset.Icc 1 N,
          a k = c k / (N : ℂ) ^ 2 + E₁ k ∧
          b k = c k / (N : ℂ) ^ 2 + E₂ k ∧
          ‖c k‖ ≤ C ∧ ‖E₁ k‖ ≤ C / (N : ℝ) ^ 4 ∧ ‖E₂ k‖ ≤ C / (N : ℝ) ^ 4) →
        let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
        let q := pertRec ρ₀ a b 0 1
        let T := unpertT ρ₀
        ∀ k ∈ Finset.Icc 1 (N + 1),
          ‖q k - q (k - 1)‖ ≤ C_diff ∧ ‖q k - T k‖ ≤ C' ∧ ‖q k‖ ≤ 2 * (N : ℝ) + C' := by
  obtain ⟨C_diff, hCd, C', hC', hmain⟩ := pertRec_diff_bound_of_cubic_shared hC
  refine ⟨C_diff, hCd, C', hC', fun N hN a b c E₁ E₂ hcoef ↦ hmain N hN a b c 0 E₁ E₂ fun k hk ↦ ?_⟩
  rcases hcoef k hk with ⟨ha, hb, hc, hE1, hE2⟩
  refine ⟨by simpa using ha, by simpa using hb, hc, ?_, hE1, hE2⟩
  simp only [Pi.zero_apply, norm_zero]; positivity

/-! ### Cubic error bounds `prop:cubic` -/

/-- **Cubic perturbation `O(1 / N)` bound**: when
`a_k = c_k / N^3 + E_{1,k}`, `b_k = c_k / N^3 + E_{2,k}` with `‖c_k‖ ≤ C` and
`‖E_{j,k}‖ ≤ C / N^4` (`1 ≤ k ≤ N`), there exists `C' > 0` independent of `N` such that for all
`N ≥ 2`, `‖q_{N-1} - T_{N-1}‖ ≤ C' / N`, `‖q_N‖ ≤ C' / N`, and `‖q_{N+1} - 1‖ ≤ C' / N`. -/
theorem polyQ_cubic_bound {C : ℝ} (hC : 0 < C) :
    ∃ C' > 0, ∀ (N : ℕ), 2 ≤ N →
      ∀ (a b c E₁ E₂ : ℕ → ℂ),
        (∀ k ∈ Finset.Icc 1 N,
          a k = c k / (N : ℂ) ^ 3 + E₁ k ∧
          b k = c k / (N : ℂ) ^ 3 + E₂ k ∧
          ‖c k‖ ≤ C ∧ ‖E₁ k‖ ≤ C / (N : ℝ) ^ 4 ∧ ‖E₂ k‖ ≤ C / (N : ℝ) ^ 4) →
        let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
        let q := pertRec ρ₀ a b 0 1
        let T := unpertT ρ₀
        ‖q (N - 1) - T (N - 1)‖ ≤ C' / N ∧
          ‖q N‖ ≤ C' / N ∧ ‖q (N + 1) - 1‖ ≤ C' / N := by
  obtain ⟨C_diff, _, C_q, hCq, hbound⟩ := pertRec_diff_bound_of_cubic_shared hC
  let C' : ℝ := (C * C_diff + 2 * C * (2 + C_q)) / 2
  refine ⟨C', by positivity, fun N hN a b c E₁ E₂ hcoef ↦ ?_⟩
  dsimp only; have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hbound_N := hbound N hN1 a b 0 (fun k ↦ c k / (N : ℂ) ^ 3) E₁ E₂ fun k hk ↦ by
    rcases hcoef k hk with ⟨ha, hb, hc, hE1, hE2⟩
    have he_le : ‖c k / (N : ℂ) ^ 3‖ ≤ C / (N : ℝ) ^ 3 := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hc (by positivity)
    exact ⟨by simpa using ha, by simpa using hb, by simpa using hC.le, he_le, hE1, hE2⟩
  set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N); set q := pertRec ρ₀ a b 0 1
  have hdiff_gen : ∀ k : ℕ, k ≤ N + 1 → ‖q k - unpertT ρ₀ k‖ ≤ C' / N := by
    intro k hk; rw [pertRec_sub_unpertT_eq_sum]; have hk1_le : k - 1 ≤ N := by omega
    calc
      ‖∑ j ∈ Finset.Icc 1 (k - 1), (a j * q j - b j * q (j - 1)) * unpertT ρ₀ (k - j)‖
        ≤ (N : ℝ) * ((C * C_diff / (N : ℝ) ^ 3 + 2 * C * (2 + C_q) / (N : ℝ) ^ 3) *
            ((N : ℝ) / 2)) :=
            norm_sum_Icc_le (by positivity) hk1_le fun j hj ↦ by
              have hj1_le : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hj_le_km1 : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
              have hjN : j ∈ Finset.Icc 1 N :=
                Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩
              have hjNp1 : j ∈ Finset.Icc 1 (N + 1) :=
                Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩
              rcases hcoef j hjN with ⟨ha_eq, hb_eq, hc_le, hE1_le, hE2_le⟩
              have hqj_norm : ‖q j‖ ≤ (2 + C_q) * N := by
                have := (hbound_N j hjNp1).2.2; linarith [le_mul_of_one_le_right hCq.le hN_ge]
              have hqjm1_norm : ‖q (j - 1)‖ ≤ (2 + C_q) * N := by
                by_cases hj1 : j = 1
                · subst hj1; simp only [Nat.sub_self, q, pertRec_zero, norm_zero]; positivity
                · have := (hbound_N (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2
                  linarith [le_mul_of_one_le_right hCq.le hN_ge]
              rw [show a j * q j - b j * q (j - 1) =
                (c j / (N : ℂ) ^ 3) * (q j - q (j - 1)) + E₁ j * q j - E₂ j * q (j - 1) by
                rw [ha_eq, hb_eq]; ring]
              have h1 : ‖(c j / (N : ℂ) ^ 3) * (q j - q (j - 1))‖ ≤ C * C_diff / (N : ℝ) ^ 3 := by
                rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
                have hhc : ‖c j‖ / (N : ℝ) ^ 3 ≤ C / (N : ℝ) ^ 3 :=
                  div_le_div_of_nonneg_right hc_le (by positivity)
                calc
                  ‖c j‖ / (N : ℝ) ^ 3 * ‖q j - q (j - 1)‖ ≤ (C / (N : ℝ) ^ 3) * C_diff :=
                      mul_le_mul hhc (hbound_N j hjNp1).1 (norm_nonneg _) (by positivity)
                  _ = C * C_diff / (N : ℝ) ^ 3 := by ring
              have h2 : ‖E₁ j * q j‖ ≤ C * (2 + C_q) / (N : ℝ) ^ 3 := by
                rw [norm_mul]
                calc
                  ‖E₁ j‖ * ‖q j‖ ≤ (C / (N : ℝ) ^ 4) * ((2 + C_q) * N) :=
                      mul_le_mul hE1_le hqj_norm (norm_nonneg _) (by positivity)
                  _ = C * (2 + C_q) / (N : ℝ) ^ 3 := by field_simp [hN_pos.ne']
              have h3 : ‖E₂ j * q (j - 1)‖ ≤ C * (2 + C_q) / (N : ℝ) ^ 3 := by
                rw [norm_mul]
                calc
                  ‖E₂ j‖ * ‖q (j - 1)‖ ≤ (C / (N : ℝ) ^ 4) * ((2 + C_q) * N) :=
                      mul_le_mul hE2_le hqjm1_norm (norm_nonneg _) (by positivity)
                  _ = C * (2 + C_q) / (N : ℝ) ^ 3 := by field_simp [hN_pos.ne']
              have hΔ : ‖(c j / (N : ℂ) ^ 3) * (q j - q (j - 1)) + E₁ j * q j - E₂ j * q (j - 1)‖ ≤
                  C * C_diff / (N : ℝ) ^ 3 + 2 * C * (2 + C_q) / (N : ℝ) ^ 3 := by
                linarith [norm_sub_le ((c j / (N : ℂ) ^ 3) * (q j - q (j - 1)) + E₁ j * q j)
                    (E₂ j * q (j - 1)),
                  norm_add_le ((c j / (N : ℂ) ^ 3) * (q j - q (j - 1))) (E₁ j * q j),
                  show C * (2 + C_q) / (N : ℝ) ^ 3 + C * (2 + C_q) / (N : ℝ) ^ 3 =
                    2 * C * (2 + C_q) / (N : ℝ) ^ 3 by ring]
              rw [norm_mul]
              exact mul_le_mul hΔ (norm_unpertT_pi_div_le hN _) (norm_nonneg _) (by positivity)
      _ = C' / (N : ℝ) := by dsimp only [C']; field_simp [hN_pos.ne']
  have hTN : unpertT ρ₀ N = 0 := unpertT_pi_div_N hN
  have hTN1 : unpertT ρ₀ (N + 1) = 1 := unpertT_pi_div_N_add_one hN
  refine ⟨hdiff_gen (N - 1) (by omega), ?_, ?_⟩
  · simpa [hTN] using hdiff_gen N (by omega)
  · simpa [hTN1] using hdiff_gen (N + 1) le_rfl

/-! ### Telescoping product bound, `pro:summationconstant`, `consecutive`, and `expsums` -/

/-- Telescoping product error bound without logarithms: if `‖ρ₀‖ = 1` and `‖x k‖ ≤ M` for
`1 ≤ k ≤ m`, then `‖(∏ k ∈ Icc 1 m, (ρ₀ + x k)) - ρ₀ ^ m‖ ≤ m * M * (1 + M) ^ m`. -/
lemma norm_prod_Icc_add_sub_pow_le {ρ₀ : ℂ} (hρ : ‖ρ₀‖ = 1) {M : ℝ} (hM : 0 ≤ M)
    (x : ℕ → ℂ) (m : ℕ) (hx : ∀ k ∈ Finset.Icc 1 m, ‖x k‖ ≤ M) :
    ‖(∏ k ∈ Finset.Icc 1 m, (ρ₀ + x k)) - ρ₀ ^ m‖ ≤ (m : ℝ) * M * (1 + M) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx_sub : ∀ k ∈ Finset.Icc 1 m, ‖x k‖ ≤ M :=
      fun k hk ↦ hx k (Finset.Icc_subset_Icc_right (by omega) hk)
    have ih' := ih hx_sub
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hprod_norm : ‖∏ k ∈ Finset.Icc 1 m, (ρ₀ + x k)‖ ≤ (1 + M) ^ m := by
      calc
        ‖∏ k ∈ Finset.Icc 1 m, (ρ₀ + x k)‖ ≤ ∏ k ∈ Finset.Icc 1 m, ‖ρ₀ + x k‖ :=
            norm_prod_le _ _
        _ ≤ ∏ _k ∈ Finset.Icc 1 m, (1 + M) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun k hk ↦ by linarith [norm_add_le ρ₀ (x k), hx_sub k hk]
        _ = (1 + M) ^ m := by simp [Nat.card_Icc]
    rw [hIcc, Finset.prod_insert (by simp), pow_succ']
    set P : ℂ := ∏ k ∈ Finset.Icc 1 m, (ρ₀ + x k)
    rw [show (ρ₀ + x (m + 1)) * P - ρ₀ * ρ₀ ^ m = ρ₀ * (P - ρ₀ ^ m) + x (m + 1) * P by ring]
    have h1 : ‖ρ₀ * (P - ρ₀ ^ m)‖ ≤ (m : ℝ) * M * (1 + M) ^ m := by
      rw [norm_mul, hρ, one_mul]; exact ih'
    have h2 : ‖x (m + 1) * P‖ ≤ M * (1 + M) ^ m := by
      rw [norm_mul]; exact mul_le_mul (hx (m + 1) (by simp)) hprod_norm (norm_nonneg _) hM
    have hpow_le : (1 + M) ^ m ≤ (1 + M) ^ (m + 1) := by
      simpa [pow_succ] using
        mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + M) (by positivity)
    calc
      ‖ρ₀ * (P - ρ₀ ^ m) + x (m + 1) * P‖ ≤ ((m : ℝ) + 1) * M * (1 + M) ^ m := by
          linarith [norm_add_le (ρ₀ * (P - ρ₀ ^ m)) (x (m + 1) * P)]
      _ ≤ ((m : ℝ) + 1) * M * (1 + M) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * M * (1 + M) ^ (m + 1) := by push_cast; ring

/-- Exponential `O(1 / N)` version of `norm_prod_Icc_add_sub_pow_le` for `O(1 / N ^ 2)`
perturbations: `‖(∏ k ∈ Icc 1 m, (ρ₀ + x k)) - ρ₀ ^ m‖ ≤ (M * Real.exp M) / N` for `m ≤ N`. -/
lemma norm_prod_Icc_add_sub_pow_le_div {ρ₀ : ℂ} (hρ : ‖ρ₀‖ = 1) {M : ℝ} (hM : 0 ≤ M)
    {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (x : ℕ → ℂ)
    (hx : ∀ k ∈ Finset.Icc 1 m, ‖x k‖ ≤ M / (N : ℝ) ^ 2) :
    ‖(∏ k ∈ Finset.Icc 1 m, (ρ₀ + x k)) - ρ₀ ^ m‖ ≤ (M * Real.exp M) / N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm_div : (m : ℝ) * (M / (N : ℝ) ^ 2) ≤ M / (N : ℝ) := by
    calc
      (m : ℝ) * (M / (N : ℝ) ^ 2) ≤ (N : ℝ) * (M / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      _ = M / (N : ℝ) := by field_simp [hN_pos.ne']
  have hexp_bound : (1 + M / (N : ℝ) ^ 2) ^ m ≤ Real.exp M := by
    have h1 : 1 + M / (N : ℝ) ^ 2 ≤ Real.exp (M / (N : ℝ) ^ 2) := by
      simpa [add_comm] using Real.add_one_le_exp (M / (N : ℝ) ^ 2)
    have h2 : (1 + M / (N : ℝ) ^ 2) ^ m ≤ Real.exp ((m : ℝ) * (M / (N : ℝ) ^ 2)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h1 m
    exact le_trans h2 (Real.exp_le_exp.mpr (le_trans hm_div (div_le_self hM hN_ge)))
  calc
    ‖(∏ k ∈ Finset.Icc 1 m, (ρ₀ + x k)) - ρ₀ ^ m‖
      ≤ (m : ℝ) * (M / (N : ℝ) ^ 2) * (1 + M / (N : ℝ) ^ 2) ^ m :=
          norm_prod_Icc_add_sub_pow_le hρ (by positivity) x m hx
    _ ≤ (M / (N : ℝ)) * Real.exp M := mul_le_mul hm_div hexp_bound (by positivity) (by positivity)
    _ = (M * Real.exp M) / N := by ring

private lemma pertRec_diff_eq_prod_add_sum (ρ₀ : ℂ) (a b : ℕ → ℂ) (m : ℕ) :
    let q := pertRec ρ₀ a b 0 1
    q (m + 1) - q m = (∏ k ∈ Finset.Icc 1 m, (ρ₀ + a k)) +
      ∑ i ∈ Finset.Icc 1 m, ((a i - b i) * q (i - 1)) * ∏ k ∈ Finset.Icc (i + 1) m, (ρ₀ + a k) := by
  dsimp only; set q := pertRec ρ₀ a b 0 1
  induction m with
  | zero => simp [q]
  | succ m ih =>
    have hstep : q (m + 2) - q (m + 1) =
        (ρ₀ + a (m + 1)) * (q (m + 1) - q m) + (a (m + 1) - b (m + 1)) * q m := by
      have hrec := pertRec_add_two ρ₀ a b 0 1 m; linear_combination hrec
    rw [hstep, ih, mul_add, Finset.mul_sum]
    have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hprod_succ : (ρ₀ + a (m + 1)) * ∏ k ∈ Finset.Icc 1 m, (ρ₀ + a k) =
        ∏ k ∈ Finset.Icc 1 (m + 1), (ρ₀ + a k) := by rw [hIcc1, Finset.prod_insert (by simp)]
    have hsum_succ :
        ∑ i ∈ Finset.Icc 1 m, (ρ₀ + a (m + 1)) * (((a i - b i) * q (i - 1)) *
            ∏ k ∈ Finset.Icc (i + 1) m, (ρ₀ + a k)) + (a (m + 1) - b (m + 1)) * q m =
        ∑ i ∈ Finset.Icc 1 (m + 1), ((a i - b i) * q (i - 1)) *
          ∏ k ∈ Finset.Icc (i + 1) (m + 1), (ρ₀ + a k) := by
      rw [hIcc1, Finset.sum_insert (by simp),
        show Finset.Icc (m + 1 + 1) (m + 1) = ∅ by simp, Finset.prod_empty, mul_one, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m := (Finset.mem_Icc.mp hi).2
      have hIcc_i : Finset.Icc (i + 1) (m + 1) = insert (m + 1) (Finset.Icc (i + 1) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_i, Finset.prod_insert (by simp)]; ring
    rw [hprod_succ]; linear_combination hsum_succ

private lemma norm_sum_pert_main_le {ρ₀ : ℂ} (hρ_norm : ‖ρ₀‖ = 1) (hρ_ne0 : ρ₀ ≠ 0)
    (hρ_ne1 : ρ₀ ≠ 1) {N : ℕ} (hN : 2 ≤ N) (hρ_pow : ρ₀ ^ N = 1)
    {C C₀ : ℝ} {a : ℕ → ℂ} (ha_le : ∀ j ∈ Finset.Icc 1 N, ‖a j‖ ≤ 3 * C / (N : ℝ) ^ 2)
    (hC : 0 < C) (hsum_cond : ‖∑ k ∈ Finset.Icc 1 (N - 1), a k * unpertT ρ₀ k‖ ≤ C₀ / N)
    {k : ℕ} (hk_case : k = N - 1 ∨ k = N ∨ k = N + 1) :
    ‖∑ j ∈ Finset.Icc 1 (k - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (k - j)‖ ≤
      (C₀ + 3 * C) / N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmain_N :
      ∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) =
        -ρ₀⁻¹ * ∑ j ∈ Finset.Icc 1 (N - 1), a j * unpertT ρ₀ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow_j : ρ₀ ^ (j - 1) = ρ₀⁻¹ * ρ₀ ^ j := by
      have hsucc : ρ₀ * ρ₀ ^ (j - 1) = ρ₀ ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj1]
      rw [← hsucc, ← mul_assoc, inv_mul_cancel₀ hρ_ne0, one_mul]
    rw [show a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) =
      a j * (ρ₀⁻¹ * (ρ₀ ^ j * unpertT ρ₀ (N - j))) by rw [hpow_j]; ring,
      pow_mul_unpertT_sub hρ_pow hρ_ne1 (by have := (Finset.mem_Icc.mp hj).2; omega)]; ring
  have hmain_N_norm : ‖∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j)‖ ≤
      C₀ / N := by
    rw [hmain_N, norm_mul, norm_neg, norm_inv, hρ_norm, inv_one, one_mul]; exact hsum_cond
  have ha_pow_sum_le : ∀ m : ℕ, m ≤ N → ∀ r : ℕ, ‖∑ j ∈ Finset.Icc 1 m, a j * ρ₀ ^ r‖ ≤ 3 * C / N :=
    fun m hm r ↦ by
      calc
        ‖∑ j ∈ Finset.Icc 1 m, a j * ρ₀ ^ r‖ ≤ (N : ℝ) * (3 * C / (N : ℝ) ^ 2) :=
            norm_sum_Icc_le (by positivity) hm fun j hj ↦ by
              rw [norm_mul, norm_pow, hρ_norm, one_pow, mul_one]
              exact ha_le j (Finset.Icc_subset_Icc_right hm hj)
        _ = 3 * C / N := by field_simp [hN_pos.ne']
  rcases hk_case with rfl | rfl | rfl
  · have hIcc : Finset.Icc 1 (N - 1) = insert (N - 1) (Finset.Icc 1 (N - 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hext : ∑ j ∈ Finset.Icc 1 (N - 1 - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - 1 - j) =
        ∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - 1 - j) := by
      rw [show N - 1 - 1 = N - 2 by omega, hIcc, Finset.sum_insert (by simp; omega),
        Nat.sub_self, unpertT_zero, mul_zero, zero_add]
    have hsplit : ∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - 1 - j) =
        ∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) -
          ∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (N - 2) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j ≤ N - 1 := (Finset.mem_Icc.mp hj).2
      have hT := unpertT_succ_sub ρ₀ (N - 1 - j); rw [show N - 1 - j + 1 = N - j by omega] at hT
      have hexp : ρ₀ ^ (j - 1) * ρ₀ ^ (N - 1 - j) = ρ₀ ^ (N - 2) := by
        rw [← pow_add]; congr 1; omega
      calc
        a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - 1 - j)
          = a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) -
              a j * (ρ₀ ^ (j - 1) * (unpertT ρ₀ (N - j) - unpertT ρ₀ (N - 1 - j))) := by ring
        _ = a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) - a j * ρ₀ ^ (N - 2) := by rw [hT, hexp]
    rw [hext, hsplit]
    linarith [norm_sub_le (∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j))
      (∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (N - 2)), ha_pow_sum_le (N - 1) (by omega) (N - 2),
      show C₀ / (N : ℝ) + 3 * C / N = (C₀ + 3 * C) / N by ring]
  · exact le_trans hmain_N_norm (div_le_div_of_nonneg_right (by linarith) hN_pos.le)
  · have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hfirst : ∑ j ∈ Finset.Icc 1 N, a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) =
        ∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) := by
      rw [hIcc, Finset.sum_insert (by simp; omega), Nat.sub_self, unpertT_zero, mul_zero, zero_add]
    have hsplit : ∑ j ∈ Finset.Icc 1 (N + 1 - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N + 1 - j) =
        ∑ j ∈ Finset.Icc 1 N, a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) +
          ∑ j ∈ Finset.Icc 1 N, a j * ρ₀ ^ (N - 1) := by
      rw [Nat.add_sub_cancel, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
      have hT := unpertT_succ_sub ρ₀ (N - j); rw [show N - j + 1 = N + 1 - j by omega] at hT
      have hexp : ρ₀ ^ (j - 1) * ρ₀ ^ (N - j) = ρ₀ ^ (N - 1) := by rw [← pow_add]; congr 1; omega
      calc
        a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N + 1 - j)
          = a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) +
              a j * (ρ₀ ^ (j - 1) * (unpertT ρ₀ (N + 1 - j) - unpertT ρ₀ (N - j))) := by ring
        _ = a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j) + a j * ρ₀ ^ (N - 1) := by rw [hT, hexp]
    rw [hsplit, hfirst]
    linarith [norm_add_le (∑ j ∈ Finset.Icc 1 (N - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (N - j))
      (∑ j ∈ Finset.Icc 1 N, a j * ρ₀ ^ (N - 1)), ha_pow_sum_le N le_rfl (N - 1),
      show C₀ / (N : ℝ) + 3 * C / N = (C₀ + 3 * C) / N by ring]

/-- **Summation condition `O(1 / N)` bound (generalized with shared `O(1 / N ^ 3)` term)**:
for `a_k = c_k / N^2 + e_k + E_{1,k}`, `b_k = c_k / N^2 + e_k + E_{2,k}` with `‖c_k‖ ≤ C`,
`‖e_k‖ ≤ C / N^3`, `‖E_{j,k}‖ ≤ C / N^4` (`1 ≤ k ≤ N`), and `‖∑_{k=1}^{N-1} a_k T_k‖ ≤ C₀ / N`,
there exists `C' > 0` independent of `N` such that for all `N ≥ 2`,
`‖q_{N-1} - T_{N-1}‖ ≤ C' / N`, `‖q_N‖ ≤ C' / N`, and `‖q_{N+1} - 1‖ ≤ C' / N`. -/
theorem polyQ_quadratic_summation_bound_of_cubic_shared {C C₀ : ℝ} (hC : 0 < C) (hC₀ : 0 ≤ C₀) :
    ∃ C' > 0, ∀ (N : ℕ), 2 ≤ N →
      ∀ (a b c e E₁ E₂ : ℕ → ℂ),
        (∀ k ∈ Finset.Icc 1 N,
          a k = c k / (N : ℂ) ^ 2 + e k + E₁ k ∧
          b k = c k / (N : ℂ) ^ 2 + e k + E₂ k ∧
          ‖c k‖ ≤ C ∧ ‖e k‖ ≤ C / (N : ℝ) ^ 3 ∧
          ‖E₁ k‖ ≤ C / (N : ℝ) ^ 4 ∧ ‖E₂ k‖ ≤ C / (N : ℝ) ^ 4) →
        let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
        let q := pertRec ρ₀ a b 0 1
        let T := unpertT ρ₀
        ‖∑ k ∈ Finset.Icc 1 (N - 1), a k * T k‖ ≤ C₀ / N →
          ‖q (N - 1) - T (N - 1)‖ ≤ C' / N ∧
            ‖q N‖ ≤ C' / N ∧ ‖q (N + 1) - 1‖ ≤ C' / N := by
  obtain ⟨_, _, C_q, hCq, hbound⟩ := pertRec_diff_bound_of_cubic_shared hC
  let C₁ : ℝ := 3 * C * Real.exp (3 * C); let C₂ : ℝ := 2 * C * (2 + C_q) * Real.exp (3 * C)
  let C_err : ℝ := 3 * C * C₁ / 2 + 3 * C * C₂ / 2 + C * (2 + C_q)
  let C' : ℝ := C₀ + 3 * C + C_err + 1
  refine ⟨C', by positivity, fun N hN a b c e E₁ E₂ hcoef hsum_cond ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N); set q := pertRec ρ₀ a b 0 1
  have hρ_norm : ‖ρ₀‖ = 1 := norm_exp_two_pi_mul_I_div N
  have hbound_N := hbound N hN1 a b c e E₁ E₂ hcoef
  have ha_le : ∀ j ∈ Finset.Icc 1 N, ‖a j‖ ≤ 3 * C / (N : ℝ) ^ 2 := fun j hj ↦ by
    rcases hcoef j hj with ⟨ha_eq, _, hc_le, he_le, hE1_le, _⟩; rw [ha_eq]
    have h1 : ‖c j / (N : ℂ) ^ 2‖ ≤ C / (N : ℝ) ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hc_le (by positivity)
    have h2 : ‖e j‖ ≤ C / (N : ℝ) ^ 2 := le_trans he_le
      (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hN_ge (by omega)))
    have h3 : ‖E₁ j‖ ≤ C / (N : ℝ) ^ 2 := le_trans hE1_le
      (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hN_ge (by omega)))
    linarith [norm_add_le (c j / (N : ℂ) ^ 2 + e j) (E₁ j), norm_add_le (c j / (N : ℂ) ^ 2) (e j),
      show C / (N : ℝ) ^ 2 + C / (N : ℝ) ^ 2 + C / (N : ℝ) ^ 2 = 3 * C / (N : ℝ) ^ 2 by ring]
  have hq_le : ∀ j ≤ N, ‖q j‖ ≤ (2 + C_q) * N := fun j hj ↦ by
    by_cases hj0 : j = 0
    · subst hj0; simp only [q, pertRec_zero, norm_zero]; positivity
    · have := (hbound_N j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2
      linarith [le_mul_of_one_le_right hCq.le hN_ge]
  have hab_le : ∀ j ∈ Finset.Icc 1 N, ‖a j - b j‖ ≤ 2 * C / (N : ℝ) ^ 4 := fun j hj ↦ by
    rcases hcoef j hj with ⟨ha_eq, hb_eq, _, _, hE1_le, hE2_le⟩
    rw [show a j - b j = E₁ j - E₂ j by rw [ha_eq, hb_eq]; ring]
    linarith [norm_sub_le (E₁ j) (E₂ j),
      show C / (N : ℝ) ^ 4 + C / (N : ℝ) ^ 4 = 2 * C / (N : ℝ) ^ 4 by ring]
  have hprod_sub_bound : ∀ s ⊆ Finset.Icc 1 N, ‖∏ k ∈ s, (ρ₀ + a k)‖ ≤ Real.exp (3 * C) := by
    intro s hs
    have hs_card : s.card ≤ N := by
      have hle := Finset.card_le_card hs
      simp only [Nat.card_Icc, add_tsub_cancel_right] at hle; exact hle
    calc
      ‖∏ k ∈ s, (ρ₀ + a k)‖ ≤ ∏ k ∈ s, ‖ρ₀ + a k‖ := norm_prod_le _ _
      _ ≤ ∏ _k ∈ s, (1 + 3 * C / (N : ℝ) ^ 2) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun k hk ↦ by linarith [norm_add_le ρ₀ (a k), ha_le k (hs hk)]
      _ = (1 + 3 * C / (N : ℝ) ^ 2) ^ s.card := by simp
      _ ≤ Real.exp ((s.card : ℝ) * (3 * C / (N : ℝ) ^ 2)) := by
          rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity)
            (by simpa [add_comm] using Real.add_one_le_exp (3 * C / (N : ℝ) ^ 2)) _
      _ ≤ Real.exp (3 * C) := Real.exp_le_exp.mpr <| by
          calc
            (s.card : ℝ) * (3 * C / (N : ℝ) ^ 2) ≤ (N : ℝ) * (3 * C / (N : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hs_card) (by positivity)
            _ = 3 * C / (N : ℝ) := by field_simp [hN_pos.ne']
            _ ≤ 3 * C := div_le_self (by positivity) hN_ge
  have hP_diff : ∀ j ∈ Finset.Icc 1 N,
      ‖(∏ k ∈ Finset.Icc 1 (j - 1), (ρ₀ + a k)) - ρ₀ ^ (j - 1)‖ ≤ C₁ / N := fun j hj ↦
    norm_prod_Icc_add_sub_pow_le_div hρ_norm (by positivity) hN1
      (by have := (Finset.mem_Icc.mp hj).2; omega) a fun k hk ↦
      ha_le k (Finset.Icc_subset_Icc_right (by have := (Finset.mem_Icc.mp hj).2; omega) hk)
  have hR_bound : ∀ j ∈ Finset.Icc 1 N,
      ‖(q j - q (j - 1)) - ∏ k ∈ Finset.Icc 1 (j - 1), (ρ₀ + a k)‖ ≤ C₂ / (N : ℝ) ^ 2 := by
    intro j hj; have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    have hrew := pertRec_diff_eq_prod_add_sum ρ₀ a b (j - 1)
    dsimp only at hrew; rw [Nat.sub_add_cancel hj1] at hrew
    rw [show q j - q (j - 1) - ∏ k ∈ Finset.Icc 1 (j - 1), (ρ₀ + a k) =
      ∑ i ∈ Finset.Icc 1 (j - 1), ((a i - b i) * q (i - 1)) *
        ∏ k ∈ Finset.Icc (i + 1) (j - 1), (ρ₀ + a k) by linear_combination hrew]
    calc
      ‖∑ i ∈ Finset.Icc 1 (j - 1), ((a i - b i) * q (i - 1)) *
            ∏ k ∈ Finset.Icc (i + 1) (j - 1), (ρ₀ + a k)‖
        ≤ (N : ℝ) * ((2 * C / (N : ℝ) ^ 4) * ((2 + C_q) * N) * Real.exp (3 * C)) :=
            norm_sum_Icc_le (by positivity) (by omega) fun i hi ↦ by
              have hiN : i ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega) hi
              rw [norm_mul, norm_mul]
              exact mul_le_mul (mul_le_mul (hab_le i hiN)
                (hq_le (i - 1) (by have := (Finset.mem_Icc.mp hiN).2; omega))
                (norm_nonneg _) (by positivity)) (hprod_sub_bound _ fun k hk ↦ by
                  simp only [Finset.mem_Icc] at hk ⊢; omega) (norm_nonneg _) (by positivity)
      _ = C₂ / (N : ℝ) ^ 2 := by dsimp only [C₂]; field_simp [hN_pos.ne']
  have hdecomp : ∀ k : ℕ, k ≤ N + 1 →
      ‖(q k - unpertT ρ₀ k) - ∑ j ∈ Finset.Icc 1 (k - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (k - j)‖ ≤
        C_err / N := by
    intro k hk; rw [pertRec_sub_unpertT_eq_sum]; have hk1_le : k - 1 ≤ N := by omega
    let P : ℕ → ℂ := fun j ↦ ∏ m ∈ Finset.Icc 1 (j - 1), (ρ₀ + a m)
    let R : ℕ → ℂ := fun j ↦ (q j - q (j - 1)) - P j
    rw [show (∑ j ∈ Finset.Icc 1 (k - 1), (a j * q j - b j * q (j - 1)) * unpertT ρ₀ (k - j)) -
        ∑ j ∈ Finset.Icc 1 (k - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (k - j) =
      ∑ j ∈ Finset.Icc 1 (k - 1), (a j * (P j - ρ₀ ^ (j - 1)) * unpertT ρ₀ (k - j) +
        a j * R j * unpertT ρ₀ (k - j) + (a j - b j) * q (j - 1) * unpertT ρ₀ (k - j)) by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [P, R]; ring]
    calc
      ‖∑ j ∈ Finset.Icc 1 (k - 1), (a j * (P j - ρ₀ ^ (j - 1)) * unpertT ρ₀ (k - j) +
            a j * R j * unpertT ρ₀ (k - j) + (a j - b j) * q (j - 1) * unpertT ρ₀ (k - j))‖
        ≤ (N : ℝ) * ((3 * C / (N : ℝ) ^ 2) * (C₁ / N) * (N / 2) +
            (3 * C / (N : ℝ) ^ 2) * (C₂ / (N : ℝ) ^ 2) * (N / 2) +
            (2 * C / (N : ℝ) ^ 4) * ((2 + C_q) * N) * (N / 2)) :=
            norm_sum_Icc_le (by positivity) hk1_le fun j hj ↦ by
              have hjN : j ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hk1_le hj
              have hT_le : ‖unpertT ρ₀ (k - j)‖ ≤ (N : ℝ) / 2 := norm_unpertT_pi_div_le hN _
              have h1 : ‖a j * (P j - ρ₀ ^ (j - 1)) * unpertT ρ₀ (k - j)‖ ≤
                  (3 * C / (N : ℝ) ^ 2) * (C₁ / N) * (N / 2) := by
                rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul (ha_le j hjN) (hP_diff j hjN)
                  (norm_nonneg _) (by positivity)) hT_le (norm_nonneg _) (by positivity)
              have h2 : ‖a j * R j * unpertT ρ₀ (k - j)‖ ≤
                  (3 * C / (N : ℝ) ^ 2) * (C₂ / (N : ℝ) ^ 2) * (N / 2) := by
                rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul (ha_le j hjN) (hR_bound j hjN)
                  (norm_nonneg _) (by positivity)) hT_le (norm_nonneg _) (by positivity)
              have h3 : ‖(a j - b j) * q (j - 1) * unpertT ρ₀ (k - j)‖ ≤
                  (2 * C / (N : ℝ) ^ 4) * ((2 + C_q) * N) * (N / 2) := by
                rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul (hab_le j hjN)
                  (hq_le (j - 1) (by have := (Finset.mem_Icc.mp hjN).2; omega))
                  (norm_nonneg _) (by positivity)) hT_le (norm_nonneg _) (by positivity)
              linarith [norm_add_le (a j * (P j - ρ₀ ^ (j - 1)) * unpertT ρ₀ (k - j) +
                a j * R j * unpertT ρ₀ (k - j)) ((a j - b j) * q (j - 1) * unpertT ρ₀ (k - j)),
                norm_add_le (a j * (P j - ρ₀ ^ (j - 1)) * unpertT ρ₀ (k - j))
                  (a j * R j * unpertT ρ₀ (k - j))]
      _ = 3 * C * C₁ / (2 * N) + 3 * C * C₂ / (2 * N ^ 2) + C * (2 + C_q) / N := by
          field_simp [hN_pos.ne']
      _ ≤ C_err / N := by
          have hmid : 3 * C * C₂ / (2 * (N : ℝ) ^ 2) ≤ 3 * C * C₂ / (2 * N) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          dsimp only [C_err]
          linarith [show (3 * C * C₁ / 2 + 3 * C * C₂ / 2 + C * (2 + C_q)) / N =
            3 * C * C₁ / (2 * N) + 3 * C * C₂ / (2 * N) + C * (2 + C_q) / N by ring]
  have hq_any : ∀ k : ℕ, k ≤ N + 1 → (k = N - 1 ∨ k = N ∨ k = N + 1) →
      ‖q k - unpertT ρ₀ k‖ ≤ C' / N := fun k hk_le hk_case ↦ by
    have htri := norm_add_le
      ((q k - unpertT ρ₀ k) - ∑ j ∈ Finset.Icc 1 (k - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (k - j))
      (∑ j ∈ Finset.Icc 1 (k - 1), a j * ρ₀ ^ (j - 1) * unpertT ρ₀ (k - j))
    rw [sub_add_cancel] at htri
    have h1 := hdecomp k hk_le
    have h2 := norm_sum_pert_main_le hρ_norm (Complex.exp_ne_zero _)
      (exp_two_pi_mul_I_div_ne_one hN)
      hN (exp_two_pi_mul_I_div_pow_self (by omega)) ha_le hC hsum_cond hk_case
    have hpos : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith [show C_err / (N : ℝ) + (C₀ + 3 * C) / N + 1 / N = C' / N by dsimp only [C']; ring]
  have hTN : unpertT ρ₀ N = 0 := unpertT_pi_div_N hN
  have hTN1 : unpertT ρ₀ (N + 1) = 1 := unpertT_pi_div_N_add_one hN
  refine ⟨hq_any (N - 1) (by omega) (Or.inl rfl), ?_, ?_⟩
  · simpa [hTN] using hq_any N (by omega) (Or.inr (Or.inl rfl))
  · simpa [hTN1] using hq_any (N + 1) le_rfl (Or.inr (Or.inr rfl))

/-- **Summation condition `O(1 / N)` bound**: for
`a_k = c_k / N^2 + E_{1,k}`, `b_k = c_k / N^2 + E_{2,k}` with `‖c_k‖ ≤ C`,
`‖E_{j,k}‖ ≤ C / N^4` (`1 ≤ k ≤ N`), and `‖∑_{k=1}^{N-1} a_k T_k‖ ≤ C₀ / N`, there exists
`C' > 0` independent of `N` such that for all `N ≥ 2`,
`‖q_{N-1} - T_{N-1}‖ ≤ C' / N`, `‖q_N‖ ≤ C' / N`, and `‖q_{N+1} - 1‖ ≤ C' / N`. -/
theorem polyQ_quadratic_summation_bound {C C₀ : ℝ} (hC : 0 < C) (hC₀ : 0 ≤ C₀) :
    ∃ C' > 0, ∀ (N : ℕ), 2 ≤ N →
      ∀ (a b c E₁ E₂ : ℕ → ℂ),
        (∀ k ∈ Finset.Icc 1 N,
          a k = c k / (N : ℂ) ^ 2 + E₁ k ∧
          b k = c k / (N : ℂ) ^ 2 + E₂ k ∧
          ‖c k‖ ≤ C ∧ ‖E₁ k‖ ≤ C / (N : ℝ) ^ 4 ∧ ‖E₂ k‖ ≤ C / (N : ℝ) ^ 4) →
        let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
        let q := pertRec ρ₀ a b 0 1
        let T := unpertT ρ₀
        ‖∑ k ∈ Finset.Icc 1 (N - 1), a k * T k‖ ≤ C₀ / N →
          ‖q (N - 1) - T (N - 1)‖ ≤ C' / N ∧
            ‖q N‖ ≤ C' / N ∧ ‖q (N + 1) - 1‖ ≤ C' / N := by
  obtain ⟨C', hC', hmain⟩ := polyQ_quadratic_summation_bound_of_cubic_shared hC hC₀
  refine ⟨C', hC', fun N hN a b c E₁ E₂ hcoef hsum ↦
    hmain N hN a b c 0 E₁ E₂ (fun k hk ↦ ?_) hsum⟩
  rcases hcoef k hk with ⟨ha, hb, hc, hE1, hE2⟩
  refine ⟨by simpa using ha, by simpa using hb, hc, ?_, hE1, hE2⟩
  simp only [Pi.zero_apply, norm_zero]; positivity

end Papers.arxiv_2601_16311

end
