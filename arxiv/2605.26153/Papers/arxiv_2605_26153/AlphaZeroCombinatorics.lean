module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo, Chanatip
   Sujsuntinukul, "Convergence criteria for Frullani-type integrals involving differences of
   cosines", arXiv:2605.26153 (v2), https://arxiv.org/abs/2605.26153. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2605_26153.Basic
public import Papers.arxiv_2605_26153.MonotonicityAndBounds
public import Papers.arxiv_2605_26153.TrigExpansions

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Special Case `α = 0`, Combinatorial Identities, and Single-Sum Evaluations

This module formalizes Section 5 (`sec5`) of Laoharenoo–Sujsuntinukul (`arXiv:2605.26153v2`),
covering the Fourier-cosine coefficients `a_k` of `(1 - cos (β x)) ^ p`, the power-reduction
expansion (Eq. 5.1) and central binomial identity (Eq. 5.3), the moment vanishing identities
(Eq. 5.4 and Lemma 5.1), the Vandermonde–Cramer product formulas (Theorem 5.2), the direct
exponential derivation (Remark 5.3), the Fourier integral representations and resulting
combinatorial identities (`sum_double_eq_alphaZeroCoeff`, `sum_choose_double_eq_choose_two_mul`,
`sum_choose_double_one_eq_prod`, `sum_double_eq_prod`), and the single-sum evaluations of
`𝓘_{p, q}(0, β)` for even and odd `q` (Corollary 5.4).

## Main declarations

- `Papers.arxiv_2605_26153.alphaZeroCoeff`: explicit Fourier-cosine coefficients `a_k`.
- `Papers.arxiv_2605_26153.one_sub_cos_pow_eq_sum_alphaZeroCoeff`: Remark 5.3 (`explicita_k`).
- `Papers.arxiv_2605_26153.one_sub_cos_pow_eq_double_sum`: Equation (5.1) (`1-cosx`).
- `Papers.arxiv_2605_26153.sum_choose_two_mul_eq_centralBinom`: Equation (5.3) (`a0`).
- `Papers.arxiv_2605_26153.sum_alphaZeroCoeff_eq_zero`: Equation (5.4) (`easy`).
- `Papers.arxiv_2605_26153.sum_pow_mul_alphaZeroCoeff_eq_zero`: Lemma 5.1 (`diffmanytimes`).
- `Papers.arxiv_2605_26153.vandermondeSqMatrix`,
  `Papers.arxiv_2605_26153.det_vandermondeSqMatrix`,
  `Papers.arxiv_2605_26153.vandermondeSqMatrix_mulVec_alphaZeroCoeff`,
  `Papers.arxiv_2605_26153.alphaZeroCoeff_succ_eq_cramer`,
  `Papers.arxiv_2605_26153.alphaZeroCoeff_one_eq_prod`,
  `Papers.arxiv_2605_26153.alphaZeroCoeff_eq_prod`: Theorem 5.2 (`rmk5.3`).
- `Papers.arxiv_2605_26153.alphaZeroCoeff_zero_eq_integral`,
  `Papers.arxiv_2605_26153.alphaZeroCoeff_eq_integral`,
  `Papers.arxiv_2605_26153.sum_double_eq_alphaZeroCoeff`,
  `Papers.arxiv_2605_26153.sum_choose_double_eq_choose_two_mul`: Fourier integral formulas and
  Section 5 combinatorial comparisons.
- `Papers.arxiv_2605_26153.cosDiffIntegral_zero_left_even`,
  `Papers.arxiv_2605_26153.cosDiffIntegral_zero_left_odd`: Corollary 5.4 (`cor5.4`).
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2605_26153

/-! ### Common summation, calculus, and integration helpers -/

private lemma sum_range_succ_eq_zero_add_Icc (p : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (p + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 p, f k := by
  rw [Finset.sum_range_succ', add_comm]; congr 1
  refine Finset.sum_nbij' (fun m ↦ m + 1) (fun k ↦ k - 1)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun _ _ ↦ by omega) (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; omega)
    (fun _ _ ↦ rfl)

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {a b : ℝ}
    (hi : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have h2 : IntervalIntegrable (fun x ↦ ∑ i ∈ s, g i x) volume a b := by
      have hsum : (fun x ↦ ∑ i ∈ s, g i x) = ∑ i ∈ s, g i := by ext x; simp
      rw [hsum]; exact IntervalIntegrable.sum s fun i hi' ↦ hi i (Finset.mem_insert_of_mem hi')
    rw [intervalIntegral.integral_add (hi k (Finset.mem_insert_self k s)) h2,
      ih fun i hi' ↦ hi i (Finset.mem_insert_of_mem hi')]

private lemma hasDerivAt_cos_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-c * Real.sin (c * x)) x := by
  have ht : HasDerivAt (fun u : ℝ ↦ c * u) c x := by simpa using (hasDerivAt_id x).const_mul c
  convert HasDerivAt.comp x (Real.hasDerivAt_cos (c * x)) ht using 1
  · rfl
  · ring

private lemma hasDerivAt_sin_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (c * Real.cos (c * x)) x := by
  have ht : HasDerivAt (fun u : ℝ ↦ c * u) c x := by simpa using (hasDerivAt_id x).const_mul c
  convert HasDerivAt.comp x (Real.hasDerivAt_sin (c * x)) ht using 1
  · rfl
  · ring

private lemma continuous_cos_mul (c : ℝ) : Continuous (fun x : ℝ ↦ Real.cos (c * x)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma intervalIntegrable_cos_finset_sum (s : Finset ℕ) (w : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ k ∈ s, w k * Real.cos ((k : ℝ) * x)) volume a b := by
  have hsum : (fun x : ℝ ↦ ∑ k ∈ s, w k * Real.cos ((k : ℝ) * x)) =
      ∑ k ∈ s, fun x : ℝ ↦ w k * Real.cos ((k : ℝ) * x) := by ext x; simp
  rw [hsum]
  exact IntervalIntegrable.sum s fun k _ ↦
    ((continuous_cos_mul (k : ℝ)).const_mul (w k)).intervalIntegrable _ _

/-! ### Explicit Fourier-cosine coefficients `a_k` and Remark 5.3 (`explicita_k`) -/

/-- Fourier-cosine coefficients `a_k` in `(1 - cos (β x)) ^ p = ∑_{k=0}^p a_k cos (k β x)`
(Section 5, Eq. 5.2 and Remark 5.3 (`explicita_k`)). -/
noncomputable def alphaZeroCoeff (p k : ℕ) : ℝ :=
  if k = 0 then (1 / (2 : ℝ) ^ p) * (Nat.choose (2 * p) p : ℝ)
  else ((-1 : ℝ) ^ k / (2 : ℝ) ^ (p - 1)) * (Nat.choose (2 * p) (p - k) : ℝ)

@[simp]
lemma alphaZeroCoeff_zero (p : ℕ) :
    alphaZeroCoeff p 0 = (1 / (2 : ℝ) ^ p) * (Nat.choose (2 * p) p : ℝ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
lemma alphaZeroCoeff_of_ne_zero {p k : ℕ} (hk : k ≠ 0) :
    alphaZeroCoeff p k = ((-1 : ℝ) ^ k / (2 : ℝ) ^ (p - 1)) * (Nat.choose (2 * p) (p - k) : ℝ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hk

private lemma exp_sub_exp_neg_mul_I (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (-(t : ℂ) * Complex.I) =
      ((2 * Real.sin t : ℝ) : ℂ) * Complex.I := by
  have h1 : Complex.exp ((t : ℂ) * Complex.I) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (t : ℂ)
  have h2 : Complex.exp (-(t : ℂ) * Complex.I) =
      (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
      using Complex.exp_mul_I ((-t : ℝ) : ℂ)
  rw [h1, h2]; push_cast; ring

private lemma sin_even_pow_eq_complex_sum (p : ℕ) (t : ℝ) :
    (Real.sin t) ^ (2 * p) =
      ((-1 : ℝ) ^ p / (2 : ℝ) ^ (2 * p)) *
        ∑ m ∈ Finset.range (2 * p + 1),
          (-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) *
            Real.cos (((p - m : ℤ) : ℝ) * (2 * t)) := by
  have h1 : (((2 * Real.sin t : ℝ) : ℂ) * Complex.I) ^ (2 * p) =
      ∑ m ∈ Finset.range (2 * p + 1),
        (-1 : ℂ) ^ m * (Nat.choose (2 * p) m : ℂ) *
          Complex.exp (((((p - m : ℤ) : ℝ) * (2 * t) : ℝ) : ℂ) * Complex.I) := by
    rw [← exp_sub_exp_neg_mul_I t, sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ 2 * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((m : ℂ) * (-(t : ℂ) * Complex.I)) *
        Complex.exp (((2 * p - m : ℕ) : ℂ) * ((t : ℂ) * Complex.I)) =
        Complex.exp (((((p - m : ℤ) : ℝ) * (2 * t) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; rw [Nat.cast_sub hm_le]; push_cast; ring
    calc (-1 : ℂ) ^ m * Complex.exp ((m : ℂ) * (-(t : ℂ) * Complex.I)) *
          Complex.exp (((2 * p - m : ℕ) : ℂ) * ((t : ℂ) * Complex.I)) *
            (Nat.choose (2 * p) m : ℂ)
      _ = (-1 : ℂ) ^ m * (Nat.choose (2 * p) m : ℂ) *
            (Complex.exp ((m : ℂ) * (-(t : ℂ) * Complex.I)) *
              Complex.exp (((2 * p - m : ℕ) : ℂ) * ((t : ℂ) * Complex.I))) := by ring
      _ = (-1 : ℂ) ^ m * (Nat.choose (2 * p) m : ℂ) *
            Complex.exp (((((p - m : ℤ) : ℝ) * (2 * t) : ℝ) : ℂ) * Complex.I) := by rw [hexp]
  rw [mul_pow, pow_mul Complex.I 2 p, Complex.I_sq, ← Complex.ofReal_pow] at h1
  have hre := congrArg Complex.re h1
  have hc_neg1 : ((-1 : ℂ) ^ p) = (((-1 : ℝ) ^ p : ℝ) : ℂ) := by push_cast; rfl
  have hre_term : ∀ m : ℕ, ((-1 : ℂ) ^ m * (Nat.choose (2 * p) m : ℂ) *
      Complex.exp (((((p - m : ℤ) : ℝ) * (2 * t) : ℝ) : ℂ) * Complex.I)).re =
      (-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) * Real.cos (((p - m : ℤ) : ℝ) * (2 * t)) := by
    intro m
    have hc : (-1 : ℂ) ^ m * (Nat.choose (2 * p) m : ℂ) =
        (((-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hre_sum : (∑ m ∈ Finset.range (2 * p + 1),
      (-1 : ℂ) ^ m * (Nat.choose (2 * p) m : ℂ) *
        Complex.exp (((((p - m : ℤ) : ℝ) * (2 * t) : ℝ) : ℂ) * Complex.I)).re =
      ∑ m ∈ Finset.range (2 * p + 1),
        (-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) * Real.cos (((p - m : ℤ) : ℝ) * (2 * t)) := by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun m _ ↦ hre_term m
  simp only [hc_neg1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    hre_sum] at hre
  rw [mul_pow] at hre
  have h2ne : (2 : ℝ) ^ (2 * p) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm1_sq : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hmul := congrArg (fun z : ℝ ↦ (-1 : ℝ) ^ p * z) hre
  have hmul' : (2 : ℝ) ^ (2 * p) * Real.sin t ^ (2 * p) =
      (-1 : ℝ) ^ p * ∑ m ∈ Finset.range (2 * p + 1),
        (-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) * Real.cos (((p - m : ℤ) : ℝ) * (2 * t)) := by
    calc (2 : ℝ) ^ (2 * p) * Real.sin t ^ (2 * p)
      _ = (2 : ℝ) ^ (2 * p) * Real.sin t ^ (2 * p) * ((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) := by
          rw [hm1_sq, mul_one]
      _ = (-1 : ℝ) ^ p * ((2 : ℝ) ^ (2 * p) * Real.sin t ^ (2 * p) * (-1 : ℝ) ^ p) := by ring
      _ = (-1 : ℝ) ^ p * ∑ m ∈ Finset.range (2 * p + 1),
            (-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) *
              Real.cos (((p - m : ℤ) : ℝ) * (2 * t)) := hmul
  calc (Real.sin t) ^ (2 * p)
    _ = ((2 : ℝ) ^ (2 * p) * Real.sin t ^ (2 * p)) / (2 : ℝ) ^ (2 * p) := by
        rw [mul_div_cancel_left₀ _ h2ne]
    _ = ((-1 : ℝ) ^ p * ∑ m ∈ Finset.range (2 * p + 1),
          (-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) *
            Real.cos (((p - m : ℤ) : ℝ) * (2 * t))) / (2 : ℝ) ^ (2 * p) := by rw [hmul']
    _ = ((-1 : ℝ) ^ p / (2 : ℝ) ^ (2 * p)) *
          ∑ m ∈ Finset.range (2 * p + 1),
            (-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) *
              Real.cos (((p - m : ℤ) : ℝ) * (2 * t)) := by ring

/-- **Remark 5.3 (`explicita_k`)**: For `1 ≤ p` and `β, x ∈ ℝ`,
`(1 - cos (β x)) ^ p = ∑_{k=0}^p a_k cos (k β x)` with `a_k = alphaZeroCoeff p k`. -/
theorem one_sub_cos_pow_eq_sum_alphaZeroCoeff {p : ℕ} (hp : 1 ≤ p) (β x : ℝ) :
    (1 - Real.cos (β * x)) ^ p =
      ∑ k ∈ Finset.range (p + 1), alphaZeroCoeff p k * Real.cos (k * β * x) := by
  have hhalf : 1 - Real.cos (β * x) = 2 * Real.sin (β * x / 2) ^ 2 := by
    have h2 := Real.cos_two_mul_eq_one_sub (β * x / 2)
    rw [show 2 * (β * x / 2) = β * x by ring] at h2; linarith
  rw [hhalf, mul_pow, ← pow_mul, sin_even_pow_eq_complex_sum p (β * x / 2),
    show 2 * (β * x / 2) = β * x by ring,
    show 2 * p + 1 = (p + 1) + p by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hsymm :
      (∑ m ∈ Finset.range p, (-1 : ℝ) ^ (p + 1 + m) * (Nat.choose (2 * p) (p + 1 + m) : ℝ) *
        Real.cos (((p - (p + 1 + m : ℕ) : ℤ) : ℝ) * (β * x))) =
      ∑ m ∈ Finset.range p, (-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) *
        Real.cos (((p - m : ℤ) : ℝ) * (β * x)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < p := Finset.mem_range.mp hm
    rw [show p + 1 + (p - 1 - m) = 2 * p - m by omega,
      Nat.choose_symm (by omega : m ≤ 2 * p)]
    have hneg_pow : (-1 : ℝ) ^ (2 * p - m) = (-1 : ℝ) ^ m := by
      have hev : Even (2 * p - 2 * m) := ⟨p - m, by omega⟩
      rw [show 2 * p - m = m + (2 * p - 2 * m) by omega, pow_add, hev.neg_one_pow, mul_one]
    have hcos_eq : Real.cos (((p - (2 * p - m : ℕ) : ℤ) : ℝ) * (β * x)) =
        Real.cos (((p - m : ℤ) : ℝ) * (β * x)) := by
      rw [← Real.cos_neg]; congr 1; push_cast [Nat.cast_sub (by omega : m ≤ 2 * p)]; ring
    rw [hneg_pow, hcos_eq]
  have hmid : (-1 : ℝ) ^ p * (Nat.choose (2 * p) p : ℝ) *
      Real.cos (((p - p : ℤ) : ℝ) * (β * x)) = (-1 : ℝ) ^ p * (Nat.choose (2 * p) p : ℝ) := by
    simp
  have hreindex :
      (∑ m ∈ Finset.range p, (-1 : ℝ) ^ m * (Nat.choose (2 * p) m : ℝ) *
        Real.cos (((p - m : ℤ) : ℝ) * (β * x))) =
      ∑ k ∈ Finset.Icc 1 p, (-1 : ℝ) ^ (p - k) * (Nat.choose (2 * p) (p - k) : ℝ) *
        Real.cos ((k : ℝ) * β * x) := by
    refine Finset.sum_nbij' (fun m ↦ p - m) (fun k ↦ p - k)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega, Nat.sub_le p m⟩)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun m hm ↦ by have := Finset.mem_range.mp hm; omega)
      (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega)
      fun m hm ↦ ?_
    have hm_le : m ≤ p := (Finset.mem_range.mp hm).le
    have harg : (((p - m : ℤ) : ℝ) * (β * x)) = ((p - m : ℕ) : ℝ) * β * x := by
      push_cast [Nat.cast_sub hm_le]; ring
    rw [harg, Nat.sub_sub_self hm_le]
  rw [hsymm, hmid, hreindex, sum_range_succ_eq_zero_add_Icc, alphaZeroCoeff_zero]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hm1_sq : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h2_pow : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  have hpow2p : (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [show 2 * p = p + p by omega, pow_add]
  have hp_ne : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero _ two_ne_zero
  have hp1_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hconst : (2 : ℝ) ^ p * (((-1 : ℝ) ^ p / (2 : ℝ) ^ (2 * p)) *
      ((-1 : ℝ) ^ p * (Nat.choose (2 * p) p : ℝ))) =
      (1 / (2 : ℝ) ^ p) * (Nat.choose (2 * p) p : ℝ) := by
    rw [hpow2p]
    calc (2 : ℝ) ^ p * (((-1 : ℝ) ^ p / ((2 : ℝ) ^ p * (2 : ℝ) ^ p)) *
          ((-1 : ℝ) ^ p * (Nat.choose (2 * p) p : ℝ)))
      _ = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p * (2 : ℝ) ^ p)) *
            (Nat.choose (2 * p) p : ℝ) := by ring
      _ = (1 / (2 : ℝ) ^ p) * (Nat.choose (2 * p) p : ℝ) := by rw [hm1_sq]; field_simp
  have htail : (2 : ℝ) ^ p * (((-1 : ℝ) ^ p / (2 : ℝ) ^ (2 * p)) *
      (2 * ∑ k ∈ Finset.Icc 1 p, (-1 : ℝ) ^ (p - k) * (Nat.choose (2 * p) (p - k) : ℝ) *
        Real.cos (k * β * x))) =
      ∑ k ∈ Finset.Icc 1 p, alphaZeroCoeff p k * Real.cos (k * β * x) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_icc := Finset.mem_Icc.mp hk
    rw [alphaZeroCoeff_of_ne_zero (by omega)]
    have hpow_k : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - k) = (-1 : ℝ) ^ k := by
      rw [← pow_add, show p + (p - k) = k + 2 * (p - k) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    rw [hpow2p]
    calc (2 : ℝ) ^ p * (((-1 : ℝ) ^ p / ((2 : ℝ) ^ p * (2 : ℝ) ^ p)) *
          (2 * ((-1 : ℝ) ^ (p - k) * (Nat.choose (2 * p) (p - k) : ℝ) *
            Real.cos (k * β * x))))
      _ = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - k)) *
            ((2 : ℝ) ^ p * 2 / ((2 : ℝ) ^ p * (2 : ℝ) ^ p)) *
            (Nat.choose (2 * p) (p - k) : ℝ) * Real.cos (k * β * x) := by ring
      _ = ((-1 : ℝ) ^ k / (2 : ℝ) ^ (p - 1)) * (Nat.choose (2 * p) (p - k) : ℝ) *
            Real.cos (k * β * x) := by rw [hpow_k, h2_pow]; field_simp
  linarith

private lemma one_sub_cos_pow_eq_zero_add_Icc {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    (1 - Real.cos x) ^ p =
      alphaZeroCoeff p 0 + ∑ k ∈ Finset.Icc 1 p, alphaZeroCoeff p k * Real.cos ((k : ℝ) * x) := by
  have h := one_sub_cos_pow_eq_sum_alphaZeroCoeff hp 1 x
  rw [one_mul, sum_range_succ_eq_zero_add_Icc] at h
  simpa using h

/-! ### Equations (5.1) and (5.3) (`1-cosx` and `a0`) -/

private lemma cos_pow_eq_unified_sum {j : ℕ} (hj : 1 ≤ j) (y : ℝ) :
    Real.cos y ^ j =
      (if Even j then (1 / (2 : ℝ) ^ j) * (Nat.choose j (j / 2) : ℝ) else 0) +
      (1 / (2 : ℝ) ^ (j - 1)) *
        ∑ m ∈ Finset.range ((j + 1) / 2),
          (Nat.choose j m : ℝ) * Real.cos (((j - 2 * m : ℤ) : ℝ) * y) := by
  rcases Nat.even_or_odd j with hev | hodd
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h,
      cos_pow_eq_sum_even hev y, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      show (j - 2) / 2 + 1 = (j + 1) / 2 by rcases hev with ⟨s, rfl⟩; omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd),
      zero_add, cos_pow_eq_sum_odd hodd y,
      show (j - 1) / 2 + 1 = (j + 1) / 2 by rcases hodd with ⟨s, rfl⟩; omega]

/-- **Equation (5.1) (`1-cosx`)**: Power-reduction double-sum expansion of `(1 - cos (β x)) ^ p`
obtained from the binomial theorem and cosine power-reduction formulas. -/
theorem one_sub_cos_pow_eq_double_sum (p : ℕ) (β x : ℝ) :
    (1 - Real.cos (β * x)) ^ p =
      (∑ k ∈ Finset.Icc 1 p,
        ((-1 : ℝ) ^ k * ∑ m ∈ Finset.range ((p - k) / 2 + 1),
          (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
            (Nat.choose (2 * m + k) m : ℝ)) * Real.cos (k * β * x)) +
      ∑ m ∈ Finset.range (p / 2 + 1),
        (1 / (2 : ℝ) ^ (2 * m)) * (Nat.choose p (2 * m) : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
  have hbinom : (1 - Real.cos (β * x)) ^ p =
      1 + ∑ j ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ j * (Nat.choose p j : ℝ) * Real.cos (β * x) ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow, sum_range_succ_eq_zero_add_Icc]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [neg_eq_neg_one_mul, mul_pow]; ring
  rw [hbinom]
  have hterm : ∀ j ∈ Finset.Icc 1 p,
      (-1 : ℝ) ^ j * (Nat.choose p j : ℝ) * Real.cos (β * x) ^ j =
        (if Even j then
          (1 / (2 : ℝ) ^ j) * (Nat.choose p j : ℝ) * (Nat.choose j (j / 2) : ℝ)
        else 0) +
        ∑ m ∈ Finset.range ((j + 1) / 2),
          (-1 : ℝ) ^ j * (1 / (2 : ℝ) ^ (j - 1)) * (Nat.choose p j : ℝ) *
            (Nat.choose j m : ℝ) * Real.cos (((j - 2 * m : ℤ) : ℝ) * (β * x)) := by
    intro j hj
    rw [cos_pow_eq_unified_sum (Finset.mem_Icc.mp hj).1 (β * x), mul_add]
    congr 1
    · split_ifs with hev
      · rw [hev.neg_one_pow]; ring
      · ring
    · simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hconst : 1 + ∑ j ∈ Finset.Icc 1 p,
      (if Even j then
        (1 / (2 : ℝ) ^ j) * (Nat.choose p j : ℝ) * (Nat.choose j (j / 2) : ℝ)
      else 0) =
      ∑ m ∈ Finset.range (p / 2 + 1),
        (1 / (2 : ℝ) ^ (2 * m)) * (Nat.choose p (2 * m) : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, div_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_comm _ (1 : ℝ)]
    congr 1
    refine Finset.sum_nbij' (fun j ↦ j / 2 - 1) (fun m ↦ 2 * (m + 1))
      (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m _ ↦ by omega) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj; rcases hj.2 with ⟨s, rfl⟩
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hm; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨m + 1, by omega⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj; rcases hj.2 with ⟨s, rfl⟩; omega
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj; rcases hj.2 with ⟨s, rfl⟩
      have hs1 : (s + s) / 2 - 1 + 1 = s := by omega
      have hs2 : s + s = 2 * s := by omega
      rw [hs1, hs2, Nat.mul_div_cancel_left s two_pos]
  have hosc :
      (∑ j ∈ Finset.Icc 1 p, ∑ m ∈ Finset.range ((j + 1) / 2),
        (-1 : ℝ) ^ j * (1 / (2 : ℝ) ^ (j - 1)) * (Nat.choose p j : ℝ) *
          (Nat.choose j m : ℝ) * Real.cos (((j - 2 * m : ℤ) : ℝ) * (β * x))) =
      ∑ k ∈ Finset.Icc 1 p,
        ((-1 : ℝ) ^ k * ∑ m ∈ Finset.range ((p - k) / 2 + 1),
          (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
            (Nat.choose (2 * m + k) m : ℝ)) * Real.cos (k * β * x) := by
    have hsig1 := (Finset.sum_sigma' (Finset.Icc 1 p) (fun j ↦ Finset.range ((j + 1) / 2))
      (fun j m ↦ (-1 : ℝ) ^ j * (1 / (2 : ℝ) ^ (j - 1)) * (Nat.choose p j : ℝ) *
        (Nat.choose j m : ℝ) * Real.cos (((j - 2 * m : ℤ) : ℝ) * (β * x)))).symm
    have hterm_k : ∀ k ∈ Finset.Icc 1 p,
        ((-1 : ℝ) ^ k * ∑ m ∈ Finset.range ((p - k) / 2 + 1),
          (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
            (Nat.choose (2 * m + k) m : ℝ)) * Real.cos (k * β * x) =
        ∑ m ∈ Finset.range ((p - k) / 2 + 1),
          (-1 : ℝ) ^ k * (1 / (2 : ℝ) ^ (2 * m + k - 1)) *
            (Nat.choose p (2 * m + k) : ℝ) * (Nat.choose (2 * m + k) m : ℝ) *
            Real.cos ((k : ℝ) * β * x) := fun k _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hsig2 :
        (∑ k ∈ Finset.Icc 1 p,
          ((-1 : ℝ) ^ k * ∑ m ∈ Finset.range ((p - k) / 2 + 1),
            (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
              (Nat.choose (2 * m + k) m : ℝ)) * Real.cos (k * β * x)) =
        ∑ r ∈ (Finset.Icc 1 p).sigma (fun k ↦ Finset.range ((p - k) / 2 + 1)),
          (-1 : ℝ) ^ r.1 * (1 / (2 : ℝ) ^ (2 * r.2 + r.1 - 1)) *
            (Nat.choose p (2 * r.2 + r.1) : ℝ) * (Nat.choose (2 * r.2 + r.1) r.2 : ℝ) *
            Real.cos ((r.1 : ℝ) * β * x) := by
      rw [Finset.sum_congr rfl hterm_k]
      exact Finset.sum_sigma' (Finset.Icc 1 p) (fun k ↦ Finset.range ((p - k) / 2 + 1))
        (fun k m ↦ (-1 : ℝ) ^ k * (1 / (2 : ℝ) ^ (2 * m + k - 1)) *
          (Nat.choose p (2 * m + k) : ℝ) * (Nat.choose (2 * m + k) m : ℝ) *
          Real.cos ((k : ℝ) * β * x))
    rw [← hsig1, hsig2]
    refine Finset.sum_nbij'
      (fun q : Σ _ : ℕ, ℕ ↦ (⟨q.1 - 2 * q.2, q.2⟩ : Σ _ : ℕ, ℕ))
      (fun r : Σ _ : ℕ, ℕ ↦ (⟨2 * r.2 + r.1, r.2⟩ : Σ _ : ℕ, ℕ))
      (fun q hq ↦ ?_) (fun r hr ↦ ?_) (fun q hq ↦ ?_) (fun r _ ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq ⊢
      have hlt : q.2 < (q.1 + 1) / 2 := hq.2; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hr ⊢
      have hlt : r.2 < (p - r.1) / 2 + 1 := hr.2; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
      have hlt : q.2 < (q.1 + 1) / 2 := hq.2
      refine Sigma.ext ?_ (heq_of_eq rfl); dsimp only; omega
    · refine Sigma.ext ?_ (heq_of_eq rfl); dsimp only; omega
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
      have hlt : q.2 < (q.1 + 1) / 2 := hq.2
      have h2m_le : 2 * q.2 ≤ q.1 := by omega
      have hj_eq : 2 * q.2 + (q.1 - 2 * q.2) = q.1 := by omega
      have hpow_neg : (-1 : ℝ) ^ q.1 = (-1 : ℝ) ^ (q.1 - 2 * q.2) := by
        calc (-1 : ℝ) ^ q.1 = (-1 : ℝ) ^ (2 * q.2 + (q.1 - 2 * q.2)) := by rw [hj_eq]
          _ = ((-1 : ℝ) ^ 2) ^ q.2 * (-1 : ℝ) ^ (q.1 - 2 * q.2) := by rw [pow_add, pow_mul]
          _ = (-1 : ℝ) ^ (q.1 - 2 * q.2) := by norm_num
      have hcos_arg : (((q.1 - 2 * q.2 : ℤ) : ℝ) * (β * x)) =
          ((q.1 - 2 * q.2 : ℕ) : ℝ) * β * x := by
        push_cast [Nat.cast_sub h2m_le]; ring
      dsimp only; rw [hj_eq, hpow_neg, hcos_arg]
  linarith

private lemma integral_cos_int_mul_two_pi {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * x) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hd : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Real.sin ((m : ℝ) * t) / (m : ℝ))
        (Real.cos ((m : ℝ) * x)) x := fun x _ ↦ by
    convert (hasDerivAt_sin_mul (m : ℝ) x).div_const (m : ℝ) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_cos_mul (m : ℝ)).intervalIntegrable _ _)]
  have hsin_nat : ∀ n : ℕ, Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => push_cast; rw [add_mul, one_mul, Real.sin_add_two_pi, ih]
  have hsin_int : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    cases m with
    | ofNat n => simpa using hsin_nat n
    | negSucc n =>
      push_cast
      rw [show -((n : ℝ) + 1) * (2 * Real.pi) = -(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) by
        push_cast; ring, Real.sin_neg, hsin_nat (n + 1), neg_zero]
  rw [hsin_int]; simp

private lemma integral_cos_finset_sum_zero {p : ℕ} (w : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ Finset.Icc 1 p, w k * Real.cos ((k : ℝ) * x)) = 0 := by
  rw [integral_finset_sum_aux (Finset.Icc 1 p) (g := fun k x ↦ w k * Real.cos ((k : ℝ) * x))
    fun k _ ↦ ((continuous_cos_mul (k : ℝ)).const_mul (w k)).intervalIntegrable _ _]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by have := Finset.mem_Icc.mp hk; omega)
  have h0 : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * x) = 0 := by
    simpa using integral_cos_int_mul_two_pi hk0
  rw [intervalIntegral.integral_const_mul, h0, mul_zero]

/-- **Equation (5.3) (`a0`)**: Combinatorial identity for the constant Fourier-cosine term
`a_0 = ∑_{m=0}^{⌊p/2⌋} 2^{-2m} binom(p, 2m) binom(2m, m) = 2^{-p} binom(2p, p)`. -/
theorem sum_choose_two_mul_eq_centralBinom (p : ℕ) :
    ∑ m ∈ Finset.range (p / 2 + 1),
      (1 / (2 : ℝ) ^ (2 * m)) * (Nat.choose p (2 * m) : ℝ) * (Nat.choose (2 * m) m : ℝ) =
      (1 / (2 : ℝ) ^ p) * (Nat.choose (2 * p) p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  let C : ℝ := ∑ m ∈ Finset.range (p / 2 + 1),
      (1 / (2 : ℝ) ^ (2 * m)) * (Nat.choose p (2 * m) : ℝ) * (Nat.choose (2 * m) m : ℝ)
  let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ∑ m ∈ Finset.range ((p - k) / 2 + 1),
      (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
        (Nat.choose (2 * m + k) m : ℝ)
  have h1 : (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos x) ^ p) = C * (2 * Real.pi) := by
    have hfun : (fun x : ℝ ↦ (1 - Real.cos x) ^ p) =
        fun x ↦ (∑ k ∈ Finset.Icc 1 p, c k * Real.cos ((k : ℝ) * x)) + C := by
      ext x; simpa [c, C, mul_one] using one_sub_cos_pow_eq_double_sum p 1 x
    rw [hfun, intervalIntegral.integral_add
      (intervalIntegrable_cos_finset_sum _ _ _ _) intervalIntegrable_const,
      integral_cos_finset_sum_zero c, zero_add, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm]
  have h2 : (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos x) ^ p) =
      alphaZeroCoeff p 0 * (2 * Real.pi) := by
    rw [funext (one_sub_cos_pow_eq_zero_add_Icc hp),
      intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegrable_cos_finset_sum _ _ _ _),
      integral_cos_finset_sum_zero (alphaZeroCoeff p), add_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  exact (mul_right_cancel₀ hpi (h1.symm.trans h2)).trans (alphaZeroCoeff_zero p)

/-! ### Equation (5.4) and Lemma 5.1 (`easy` and `diffmanytimes`) -/

/-- **Equation (5.4) (`easy`)**: For `1 ≤ p`, `∑_{k=0}^p a_k = 0`. -/
theorem sum_alphaZeroCoeff_eq_zero {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range (p + 1), alphaZeroCoeff p k = 0 := by
  have h := one_sub_cos_pow_eq_sum_alphaZeroCoeff hp 1 0
  simp only [mul_zero, Real.cos_zero, sub_self, zero_pow (by omega : p ≠ 0), mul_one] at h
  exact h.symm

private lemma iteratedDeriv_one_sub_cos_pow_zero :
    ∀ (p n : ℕ), n < 2 * p → iteratedDeriv n (fun x : ℝ ↦ (1 - Real.cos x) ^ p) 0 = 0
  | 0, _, hn => by omega
  | p + 1, n, hn => by
    have hpow : (fun x : ℝ ↦ (1 - Real.cos x) ^ (p + 1)) =
        (fun x : ℝ ↦ (1 - Real.cos x) ^ p) * (fun x : ℝ ↦ 1 - Real.cos x) := by
      ext x; rw [Pi.mul_apply, pow_succ]
    have hcd1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ (1 - Real.cos x) ^ p) :=
      (contDiff_const.sub Real.contDiff_cos).pow p
    have hcd2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 - Real.cos x) :=
      contDiff_const.sub Real.contDiff_cos
    rw [hpow, iteratedDeriv_mul ((hcd1.of_le le_top).contDiffAt) ((hcd2.of_le le_top).contDiffAt)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hip : i < 2 * p
    · rw [iteratedDeriv_one_sub_cos_pow_zero p i hip]; ring
    · have hni : n - i = 0 ∨ n - i = 1 := by omega
      rcases hni with h0 | h1
      · rw [h0, iteratedDeriv_zero]; simp
      · rw [h1, iteratedDeriv_one]
        have hd : deriv (fun x : ℝ ↦ 1 - Real.cos x) = Real.sin := by
          ext x; have h := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x); simp
        rw [hd, Real.sin_zero]; ring

private lemma iteratedDeriv_cos_mul_even (c : ℝ) :
    ∀ (m : ℕ) (x : ℝ),
      iteratedDeriv (2 * m) (fun t : ℝ ↦ Real.cos (c * t)) x =
        (-1 : ℝ) ^ m * c ^ (2 * m) * Real.cos (c * x)
  | 0, x => by simp
  | m + 1, x => by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, iteratedDeriv_succ, iteratedDeriv_succ,
      funext (iteratedDeriv_cos_mul_even c m)]
    have hd1 : deriv (fun t : ℝ ↦ (-1 : ℝ) ^ m * c ^ (2 * m) * Real.cos (c * t)) =
        fun t : ℝ ↦ -((-1 : ℝ) ^ m * c ^ (2 * m + 1) * Real.sin (c * t)) := by
      ext t
      convert ((hasDerivAt_cos_mul c t).const_mul ((-1 : ℝ) ^ m * c ^ (2 * m))).deriv using 1
      rw [pow_succ]; ring
    rw [hd1]
    convert (((hasDerivAt_sin_mul c x).const_mul ((-1 : ℝ) ^ m * c ^ (2 * m + 1))).neg).deriv
      using 1
    rw [pow_succ c (2 * m + 1)]; ring

private lemma iteratedDeriv_cos_mul_odd (c : ℝ) (m : ℕ) (x : ℝ) :
    iteratedDeriv (2 * m + 1) (fun t : ℝ ↦ Real.cos (c * t)) x =
      (-1 : ℝ) ^ (m + 1) * c ^ (2 * m + 1) * Real.sin (c * x) := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_cos_mul_even c m)]
  convert ((hasDerivAt_cos_mul c x).const_mul ((-1 : ℝ) ^ m * c ^ (2 * m))).deriv using 1
  rw [pow_succ (-1 : ℝ) m, pow_succ c (2 * m)]; ring

private lemma iteratedDeriv_cos_finset_sum (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ ∑ k ∈ s, w k * Real.cos ((k : ℝ) * t)) x =
      ∑ k ∈ s, w k * iteratedDeriv n (fun t : ℝ ↦ Real.cos ((k : ℝ) * t)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    let f₁ : ℝ → ℝ := fun t ↦ w k * Real.cos ((k : ℝ) * t)
    let f₂ : ℝ → ℝ := fun t ↦ ∑ j ∈ s, w j * Real.cos ((j : ℝ) * t)
    have hsplit : (fun t : ℝ ↦ ∑ j ∈ insert k s, w j * Real.cos ((j : ℝ) * t)) = f₁ + f₂ := by
      ext t; simp [f₁, f₂, Finset.sum_insert hk]
    have hcd1 : ContDiff ℝ ⊤ f₁ :=
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hcd2 : ContDiff ℝ ⊤ f₂ :=
      ContDiff.sum fun j _ ↦ contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    rw [show (fun t : ℝ ↦ ∑ j ∈ insert k s, w j * Real.cos ((j : ℝ) * t)) = f₁ + f₂ from hsplit,
      Pi.add_def, iteratedDeriv_fun_add ((hcd1.of_le le_top).contDiffAt)
        ((hcd2.of_le le_top).contDiffAt), Finset.sum_insert hk, ih]
    congr 1
    exact iteratedDeriv_const_mul _ (((Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id)).of_le le_top).contDiffAt)

private lemma iteratedDeriv_const_of_pos (c₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n (fun _ : ℝ ↦ c₀) x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [iteratedDeriv_succ']
  have hd : deriv (fun _ : ℝ ↦ c₀) = fun _ ↦ (0 : ℝ) := by ext y; exact deriv_const y c₀
  rw [hd]
  clear hd hn
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, funext ih]; simp

private lemma iteratedDeriv_const_add_cos_finset_sum (c₀ : ℝ) (s : Finset ℕ) (w : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ c₀ + ∑ k ∈ s, w k * Real.cos ((k : ℝ) * t)) x =
      ∑ k ∈ s, w k * iteratedDeriv n (fun t : ℝ ↦ Real.cos ((k : ℝ) * t)) x := by
  let f₁ : ℝ → ℝ := fun _ ↦ c₀
  let f₂ : ℝ → ℝ := fun t ↦ ∑ k ∈ s, w k * Real.cos ((k : ℝ) * t)
  have hsplit : (fun t : ℝ ↦ c₀ + ∑ k ∈ s, w k * Real.cos ((k : ℝ) * t)) = f₁ + f₂ := rfl
  have hcd2 : ContDiff ℝ ⊤ f₂ :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  rw [show (fun t : ℝ ↦ c₀ + ∑ k ∈ s, w k * Real.cos ((k : ℝ) * t)) = f₁ + f₂ from hsplit,
    Pi.add_def, iteratedDeriv_fun_add ((contDiff_const.of_le le_top).contDiffAt)
      ((hcd2.of_le le_top).contDiffAt)]
  dsimp only [f₁, f₂]
  rw [iteratedDeriv_const_of_pos c₀ hn x, zero_add, iteratedDeriv_cos_finset_sum]

/-- **Lemma 5.1 (`diffmanytimes`)**: For `1 ≤ p` and even `n` with `2 ≤ n ≤ 2p - 2`,
`∑_{k=1}^p k^n a_k = 0`. -/
theorem sum_pow_mul_alphaZeroCoeff_eq_zero {p n : ℕ} (hp : 1 ≤ p) (heven : Even n)
    (hn2 : 2 ≤ n) (hnp : n ≤ 2 * p - 2) :
    ∑ k ∈ Finset.Icc 1 p, (k : ℝ) ^ n * alphaZeroCoeff p k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by rcases heven with ⟨r, rfl⟩; exact ⟨r, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hlhs := iteratedDeriv_one_sub_cos_pow_zero p (2 * m) (by omega)
  have hrhs : iteratedDeriv (2 * m) (fun x : ℝ ↦ (1 - Real.cos x) ^ p) 0 =
      (-1 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 p, (k : ℝ) ^ (2 * m) * alphaZeroCoeff p k := by
    rw [funext (one_sub_cos_pow_eq_zero_add_Icc hp),
      iteratedDeriv_const_add_cos_finset_sum _ _ _ (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_cos_mul_even (k : ℝ) m 0]
    simp only [mul_zero, Real.cos_zero, mul_one]; ring
  exact (mul_eq_zero.mp (hrhs.symm.trans hlhs)).resolve_left (pow_ne_zero m (by norm_num))

/-! ### Theorem 5.2 (`rmk5.3`): Vandermonde system, Cramer's rule, and product formulas -/

/-- The `p × p` transposed Vandermonde matrix `P_{i, j} = (j + 1)^{2i}` arising in Theorem 5.2. -/
noncomputable def vandermondeSqMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.vandermonde (fun j : Fin p ↦ ((j.val + 1 : ℝ) ^ 2)))ᵀ

/-- Determinant of the transposed squared-node Vandermonde matrix `vandermondeSqMatrix p`. -/
theorem det_vandermondeSqMatrix (p : ℕ) :
    (vandermondeSqMatrix p).det =
      ∏ i : Fin p, ∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ i < j),
        (((j.val + 1 : ℝ) ^ 2) - ((i.val + 1 : ℝ) ^ 2)) := by
  rw [vandermondeSqMatrix, Matrix.det_transpose, Matrix.det_vandermonde]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j; simp

/-- The Vandermonde linear system `P a = b` of Theorem 5.2 for `(a_1, …, a_p)`. -/
theorem vandermondeSqMatrix_mulVec_alphaZeroCoeff {p : ℕ} (hp : 1 ≤ p) :
    vandermondeSqMatrix p *ᵥ (fun j : Fin p ↦ alphaZeroCoeff p (j.val + 1)) =
      fun i : Fin p ↦ if i.val = 0 then -alphaZeroCoeff p 0 else 0 := by
  ext i
  simp only [vandermondeSqMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.vandermonde_apply, ← pow_mul]
  have hsum : (∑ j : Fin p, ((j.val + 1 : ℝ)) ^ (2 * i.val) * alphaZeroCoeff p (j.val + 1)) =
      ∑ k ∈ Finset.Icc 1 p, (k : ℝ) ^ (2 * i.val) * alphaZeroCoeff p k := by
    refine Finset.sum_nbij' (fun j : Fin p ↦ j.val + 1)
      (fun k : ℕ ↦ if hk : k - 1 < p then ⟨k - 1, hk⟩ else ⟨0, hp⟩)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have hlt : j.val < p := j.isLt; omega⟩)
      (fun k _ ↦ Finset.mem_univ _)
      (fun j _ ↦ by
        ext; split_ifs with hlt <;> dsimp only <;> have hjlt : j.val < p := j.isLt <;> omega)
      (fun k hk ↦ by
        have h := Finset.mem_Icc.mp hk
        split_ifs with hlt <;> dsimp only <;> omega)
      (fun j _ ↦ by push_cast; rfl)
  rw [hsum]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi0 h, hi0]
    simp only [mul_zero, pow_zero, one_mul]
    have h0 := sum_alphaZeroCoeff_eq_zero hp
    rw [sum_range_succ_eq_zero_add_Icc] at h0; linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    exact sum_pow_mul_alphaZeroCoeff_eq_zero hp ⟨i.val, by omega⟩ (by omega)
      (by have hlt : i.val < p := i.isLt; omega)

/-- Cramer's rule characterization of `alphaZeroCoeff p (j + 1)` from `vandermondeSqMatrix p`. -/
theorem alphaZeroCoeff_succ_eq_cramer {p : ℕ} (hp : 1 ≤ p) (j : Fin p) :
    alphaZeroCoeff p (j.val + 1) =
      (vandermondeSqMatrix p).det⁻¹ *
        ((vandermondeSqMatrix p).cramer
          (fun i : Fin p ↦ if i.val = 0 then -alphaZeroCoeff p 0 else 0) j) := by
  let P := vandermondeSqMatrix p
  let a : Fin p → ℝ := fun l ↦ alphaZeroCoeff p (l.val + 1)
  let b : Fin p → ℝ := fun i ↦ if i.val = 0 then -alphaZeroCoeff p 0 else 0
  have hdet_ne : P.det ≠ 0 := by
    rw [det_vandermondeSqMatrix]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
    have hil : i.val < l.val := (Finset.mem_filter.mp hl).2
    have hlt : (i.val + 1 : ℝ) < (l.val + 1 : ℝ) := by exact_mod_cast Nat.succ_lt_succ hil
    nlinarith
  have hcramer : P *ᵥ (P.cramer b) = P *ᵥ (P.det • a) := by
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, vandermondeSqMatrix_mulVec_alphaZeroCoeff hp]
  have hsol : P.cramer b = P.det • a :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det P).mpr (Ne.isUnit hdet_ne))
      hcramer
  have hj := congrFun hsol j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  change a j = P.det⁻¹ * P.cramer b j
  rw [hj, inv_mul_cancel_left₀ hdet_ne]

private lemma prod_range_sq_sub_eq_factorial_div_two :
    ∀ (k : ℕ), 1 ≤ k →
      (∏ m ∈ Finset.range k, ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) =
        ((Nat.factorial (2 * k) : ℝ) / 2)
  | 0, hk => by omega
  | 1, _ => by simp [Nat.factorial]
  | k + 2, _ => by
    have hk1 : 1 ≤ k + 1 := by omega
    have hsplit : Finset.range (k + 2) =
        insert 0 ((Finset.range (k + 1)).image (· + 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      refine ⟨fun hm ↦ ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact Or.inl rfl
        · exact Or.inr ⟨m - 1, by omega, by omega⟩
      · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
    rw [hsplit, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    have hdiff_prod : (∏ m ∈ Finset.range (k + 1),
        (((k + 2 : ℕ) : ℝ) ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2)) =
        (∏ m ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
          (((2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3)) / ((k : ℝ) + 2) ^ 2) := by
      have hfactor : ∀ m ∈ Finset.range (k + 1),
          (((k + 2 : ℕ) : ℝ) ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) =
            (((k + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) *
              (((k + 2 + (m + 1) : ℕ) : ℝ) / ((k + 1 + m : ℕ) : ℝ)) := by
        intro m _
        push_cast
        have hden : (k : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]; congr 1
      have htele : ∀ n : ℕ,
          (∏ m ∈ Finset.range (n + 1),
            (((k + 2 + (m + 1) : ℕ) : ℝ) / ((k + 1 + m : ℕ) : ℝ))) =
          ((((k : ℝ) + (n : ℝ) + 2) * ((k : ℝ) + (n : ℝ) + 3)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
        intro n; induction n with
        | zero =>
          simp only [Nat.zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_add,
            Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero]
          have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp; ring
        | succ n ih =>
          rw [Finset.prod_range_succ, ih]; push_cast
          have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
          have h3 : (k : ℝ) + 1 + ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp; ring
      rw [htele k]
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    rw [hdiff_prod, prod_range_sq_sub_eq_factorial_div_two (k + 1) hk1]
    have hfact : ((Nat.factorial (2 * (k + 2)) : ℝ)) =
        ((2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3)) * (Nat.factorial (2 * (k + 1)) : ℝ) := by
      rw [show 2 * (k + 2) = (2 * (k + 1) + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    rw [hfact]; push_cast
    have hk2_ne : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp; ring

private lemma prod_Icc_filter_ne_sq_sub {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ (p : ℕ), k ≤ p →
      (∏ m ∈ (Finset.Icc 0 p).filter (· ≠ k), ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) =
        (-1 : ℝ) ^ (p - k) * ((Nat.factorial (p - k) : ℝ) * (Nat.factorial (p + k) : ℝ)) / 2
  | 0, hkp => by omega
  | p + 1, hkp => by
    rcases eq_or_lt_of_le hkp with rfl | hlt
    · have hfilt : (Finset.Icc 0 (p + 1)).filter (· ≠ p + 1) = Finset.range (p + 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]; omega
      rw [hfilt, prod_range_sq_sub_eq_factorial_div_two (p + 1) hk1, Nat.sub_self,
        pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul, two_mul]
    · have hfilt : (Finset.Icc 0 (p + 1)).filter (· ≠ k) =
          insert (p + 1) ((Finset.Icc 0 p).filter (· ≠ k)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hfilt, Finset.prod_insert (by simp), prod_Icc_filter_ne_sq_sub hk1 p (by omega),
        show p + 1 - k = (p - k) + 1 by omega, show p + 1 + k = (p + k) + 1 by omega,
        pow_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast [Nat.cast_sub (by omega : k ≤ p)]; ring

/-- **Theorem 5.2 (`rmk5.3`), Case `2 ≤ k ≤ p`**: Product representation of `a_k`. -/
theorem alphaZeroCoeff_eq_prod {p k : ℕ} (hp : 1 ≤ p) (hk2 : 2 ≤ k) (hkp : k ≤ p) :
    alphaZeroCoeff p k =
      (-1 : ℝ) ^ p * ((Nat.factorial (2 * p) : ℝ) /
        ((2 : ℝ) ^ p * ∏ m ∈ (Finset.Icc 0 p).filter (· ≠ k), ((k : ℝ) ^ 2 - (m : ℝ) ^ 2))) := by
  rw [alphaZeroCoeff_of_ne_zero (by omega), prod_Icc_filter_ne_sq_sub (by omega) p hkp,
    Nat.choose_eq_factorial_div_factorial (by omega : p - k ≤ 2 * p),
    show 2 * p - (p - k) = p + k by omega]
  have hfact_dvd : (p - k).factorial * (p + k).factorial ∣ (2 * p).factorial := by
    simpa [show 2 * p - (p - k) = p + k by omega] using
      Nat.factorial_mul_factorial_dvd_factorial (by omega : p - k ≤ 2 * p)
  rw [Nat.cast_div hfact_dvd (by positivity), Nat.cast_mul,
    show (-1 : ℝ) ^ p = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (p - k) by
      rw [← pow_add, show k + (p - k) = p by omega],
    show (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']]
  have hm1_ne : (-1 : ℝ) ^ (p - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf1_ne : ((p - k).factorial : ℝ) ≠ 0 := by positivity
  have hf2_ne : ((p + k).factorial : ℝ) ≠ 0 := by positivity
  have hp1_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- **Theorem 5.2 (`rmk5.3`), Case `k = 1`**: Product representation of `a_1`. -/
theorem alphaZeroCoeff_one_eq_prod {p : ℕ} (hp : 1 ≤ p) :
    alphaZeroCoeff p 1 =
      -((Nat.factorial (2 * p) : ℝ) /
        ((2 : ℝ) ^ p * ∏ m ∈ Finset.Icc 2 p, ((m : ℝ) ^ 2 - 1))) := by
  rw [alphaZeroCoeff_of_ne_zero one_ne_zero,
    Nat.choose_eq_factorial_div_factorial (by omega : p - 1 ≤ 2 * p),
    show 2 * p - (p - 1) = p + 1 by omega]
  have hfact_dvd : (p - 1).factorial * (p + 1).factorial ∣ (2 * p).factorial := by
    simpa [show 2 * p - (p - 1) = p + 1 by omega] using
      Nat.factorial_mul_factorial_dvd_factorial (by omega : p - 1 ≤ 2 * p)
  rw [Nat.cast_div hfact_dvd (by positivity), Nat.cast_mul]
  have hprod : (∏ m ∈ Finset.Icc 2 p, ((m : ℝ) ^ 2 - 1)) =
      ((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) / 2 := by
    have h1 := prod_Icc_filter_ne_sq_sub (k := 1) le_rfl p hp
    have hsplit : (Finset.Icc 0 p).filter (· ≠ 1) = insert 0 (Finset.Icc 2 p) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)] at h1
    simp only [Nat.cast_one, one_pow, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, one_mul] at h1
    have hneg : (∏ m ∈ Finset.Icc 2 p, ((m : ℝ) ^ 2 - 1)) =
        (-1 : ℝ) ^ (p - 1) * ∏ m ∈ Finset.Icc 2 p, (1 - (m : ℝ) ^ 2) := by
      have hcard : (Finset.Icc 2 p).card = p - 1 := by simp
      calc ∏ m ∈ Finset.Icc 2 p, ((m : ℝ) ^ 2 - 1)
        _ = ∏ m ∈ Finset.Icc 2 p, (-1 : ℝ) * (1 - (m : ℝ) ^ 2) :=
            Finset.prod_congr rfl fun _ _ ↦ by ring
        _ = (∏ _ ∈ Finset.Icc 2 p, (-1 : ℝ)) * ∏ m ∈ Finset.Icc 2 p, (1 - (m : ℝ) ^ 2) :=
            Finset.prod_mul_distrib
        _ = (-1 : ℝ) ^ (p - 1) * ∏ m ∈ Finset.Icc 2 p, (1 - (m : ℝ) ^ 2) := by
            rw [Finset.prod_const, hcard]
    rw [hneg, h1, ← mul_div_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [hprod, show (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ'], pow_one]
  have hf1_ne : ((p - 1).factorial : ℝ) ≠ 0 := by positivity
  have hf2_ne : ((p + 1).factorial : ℝ) ≠ 0 := by positivity
  have hp1_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-! ### Fourier-cosine integral representations and Section 5 combinatorial identities -/

private lemma integral_cos_mul_cos_two_pi {j k : ℕ} (hk : 1 ≤ k) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) =
      if j = k then Real.pi else 0 := by
  have hprod : (fun x : ℝ ↦ Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) =
      fun x ↦ (1 / 2 : ℝ) *
        (Real.cos (((j + k : ℤ) : ℝ) * x) + Real.cos (((j - k : ℤ) : ℝ) * x)) := by
    ext x
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  rw [hprod, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((continuous_cos_mul _).intervalIntegrable _ _)
    ((continuous_cos_mul _).intervalIntegrable _ _),
    integral_cos_int_mul_two_pi (by omega), zero_add]
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
      integral_cos_int_mul_two_pi (by omega), mul_zero]

/-- Fourier-cosine integral representation of `a_0` (Section 5). -/
theorem alphaZeroCoeff_zero_eq_integral (p : ℕ) :
    alphaZeroCoeff p 0 =
      (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos x) ^ p := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [alphaZeroCoeff_zero, pow_zero, div_one, Nat.mul_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  · rw [funext (one_sub_cos_pow_eq_zero_add_Icc hp),
      intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegrable_cos_finset_sum _ _ _ _),
      integral_cos_finset_sum_zero (alphaZeroCoeff p), add_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    field_simp

/-- Fourier-cosine integral representation of `a_k` for `1 ≤ k ≤ p` (Section 5). -/
theorem alphaZeroCoeff_eq_integral {p k : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    alphaZeroCoeff p k =
      (1 / Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos x) ^ p * Real.cos (k * x) := by
  have hfun : (fun x : ℝ ↦ (1 - Real.cos x) ^ p * Real.cos ((k : ℝ) * x)) =
      fun x ↦ ∑ j ∈ Finset.range (p + 1),
        alphaZeroCoeff p j * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) := by
    ext x; have h := one_sub_cos_pow_eq_sum_alphaZeroCoeff hp 1 x
    simp only [one_mul, mul_one] at h; rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, integral_finset_sum_aux (Finset.range (p + 1))
    (g := fun j x ↦ alphaZeroCoeff p j * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)))
    fun j _ ↦ ((continuous_cos_mul _).mul (continuous_cos_mul _)).const_mul _
      |>.intervalIntegrable _ _]
  have hterm : ∀ j ∈ Finset.range (p + 1),
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        alphaZeroCoeff p j * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x))) =
        if j = k then alphaZeroCoeff p k * Real.pi else 0 := fun j _ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_two_pi hk1]
    split_ifs with hjk
    · subst hjk; rfl
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (p + 1)) k,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **Section 5 comparison (Eq. 5.1 vs. `a_k`)**: For `1 ≤ k ≤ p`, the `k`-th cosine
coefficient in Equation (5.1) equals `alphaZeroCoeff p k`. -/
theorem sum_double_eq_alphaZeroCoeff {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    (-1 : ℝ) ^ k * ∑ m ∈ Finset.range ((p - k) / 2 + 1),
        (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
          (Nat.choose (2 * m + k) m : ℝ) =
      alphaZeroCoeff p k := by
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * ∑ m ∈ Finset.range ((p - j) / 2 + 1),
      (1 / (2 : ℝ) ^ (2 * m + j - 1)) * (Nat.choose p (2 * m + j) : ℝ) *
        (Nat.choose (2 * m + j) m : ℝ)
  let C : ℝ := ∑ m ∈ Finset.range (p / 2 + 1),
      (1 / (2 : ℝ) ^ (2 * m)) * (Nat.choose p (2 * m) : ℝ) * (Nat.choose (2 * m) m : ℝ)
  have hfun : (fun x : ℝ ↦ (1 - Real.cos x) ^ p * Real.cos ((k : ℝ) * x)) =
      fun x ↦ (∑ j ∈ Finset.Icc 1 p,
        c j * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x))) + C * Real.cos ((k : ℝ) * x) := by
    ext x
    have h := one_sub_cos_pow_eq_double_sum p 1 x
    simp only [one_mul, mul_one] at h
    rw [h, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [c]; ring
  have hint_double :
      (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos x) ^ p * Real.cos ((k : ℝ) * x)) =
        c k * Real.pi := by
    have hi_sum : IntervalIntegrable
        (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 p,
          c j * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)))
        volume 0 (2 * Real.pi) := by
      have hsum : (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 p,
          c j * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x))) =
          ∑ j ∈ Finset.Icc 1 p,
            fun x ↦ c j * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) := by
        ext x; simp
      rw [hsum]
      exact IntervalIntegrable.sum _ fun j _ ↦
        ((continuous_cos_mul (j : ℝ)).mul (continuous_cos_mul (k : ℝ))).const_mul (c j)
          |>.intervalIntegrable _ _
    have hi_c : IntervalIntegrable (fun x : ℝ ↦ C * Real.cos ((k : ℝ) * x))
        volume 0 (2 * Real.pi) :=
      ((continuous_cos_mul (k : ℝ)).const_mul C).intervalIntegrable _ _
    have hk0 : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * x) = 0 := by
      simpa using integral_cos_int_mul_two_pi (by omega : (k : ℤ) ≠ 0)
    rw [hfun, intervalIntegral.integral_add hi_sum hi_c,
      intervalIntegral.integral_const_mul, hk0, mul_zero, add_zero,
      integral_finset_sum_aux (Finset.Icc 1 p)
        (g := fun j x ↦ c j * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)))
        fun j _ ↦ ((continuous_cos_mul _).mul (continuous_cos_mul _)).const_mul _
          |>.intervalIntegrable _ _]
    have hterm : ∀ j ∈ Finset.Icc 1 p,
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          c j * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x))) =
          if j = k then c k * Real.pi else 0 := fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_two_pi hk1]
      split_ifs with hjk
      · subst hjk; rfl
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 p) k,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk1, hkp⟩) h]
  have hint_alpha := alphaZeroCoeff_eq_integral (hk1.trans hkp) hk1 hkp
  rw [hint_double] at hint_alpha
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  change c k = alphaZeroCoeff p k
  calc c k = (1 / Real.pi) * (c k * Real.pi) := by field_simp
    _ = alphaZeroCoeff p k := hint_alpha.symm

/-- **Section 5 combinatorial identity (Eq. 5.1 vs. Remark 5.3)**: For `1 ≤ k ≤ p`,
`∑_{m=0}^{⌊(p-k)/2⌋} 2^{-(2m+k-1)} binom(p, 2m+k) binom(2m+k, m) = 2^{-(p-1)} binom(2p, p-k)`. -/
theorem sum_choose_double_eq_choose_two_mul {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    ∑ m ∈ Finset.range ((p - k) / 2 + 1),
        (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
          (Nat.choose (2 * m + k) m : ℝ) =
      (1 / (2 : ℝ) ^ (p - 1)) * (Nat.choose (2 * p) (p - k) : ℝ) := by
  have h := sum_double_eq_alphaZeroCoeff hk1 hkp
  rw [alphaZeroCoeff_of_ne_zero (by omega)] at h
  have hsgn : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  calc ∑ m ∈ Finset.range ((p - k) / 2 + 1),
        (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
          (Nat.choose (2 * m + k) m : ℝ)
    _ = ((-1 : ℝ) ^ k)⁻¹ * ((-1 : ℝ) ^ k * ∑ m ∈ Finset.range ((p - k) / 2 + 1),
          (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
            (Nat.choose (2 * m + k) m : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsgn, one_mul]
    _ = ((-1 : ℝ) ^ k)⁻¹ *
          (((-1 : ℝ) ^ k / (2 : ℝ) ^ (p - 1)) * (Nat.choose (2 * p) (p - k) : ℝ)) := by rw [h]
    _ = (1 / (2 : ℝ) ^ (p - 1)) * (Nat.choose (2 * p) (p - k) : ℝ) := by
        field_simp

/-- **Section 5 combinatorial identity (Eq. 5.1 vs. Theorem 5.2, `k = 1`)**: For `1 ≤ p`,
`∑_{m=0}^{⌊(p-1)/2⌋} 2^{-2m} binom(p, 2m+1) binom(2m+1, m) = (2p)! / (2^p ∏_{m=2}^p (m^2 - 1))`. -/
theorem sum_choose_double_one_eq_prod {p : ℕ} (hp : 1 ≤ p) :
    ∑ m ∈ Finset.range ((p - 1) / 2 + 1),
        (1 / (2 : ℝ) ^ (2 * m)) * (Nat.choose p (2 * m + 1) : ℝ) *
          (Nat.choose (2 * m + 1) m : ℝ) =
      (Nat.factorial (2 * p) : ℝ) /
        ((2 : ℝ) ^ p * ∏ m ∈ Finset.Icc 2 p, ((m : ℝ) ^ 2 - 1)) := by
  have h1 := (sum_double_eq_alphaZeroCoeff le_rfl hp).trans (alphaZeroCoeff_one_eq_prod hp)
  simp only [pow_one, Nat.add_sub_cancel] at h1
  linarith

/-- **Section 5 combinatorial identity (Eq. 5.1 vs. Theorem 5.2, `2 ≤ k ≤ p`)**: For `2 ≤ k ≤ p`,
`(-1)^k ∑_{m=0}^{⌊(p-k)/2⌋} 2^{-(2m+k-1)} binom(p, 2m+k) binom(2m+k, m)` equals the product
formula of Theorem 5.2. -/
theorem sum_double_eq_prod {p k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p) :
    (-1 : ℝ) ^ k * ∑ m ∈ Finset.range ((p - k) / 2 + 1),
        (1 / (2 : ℝ) ^ (2 * m + k - 1)) * (Nat.choose p (2 * m + k) : ℝ) *
          (Nat.choose (2 * m + k) m : ℝ) =
      (-1 : ℝ) ^ p * ((Nat.factorial (2 * p) : ℝ) /
        ((2 : ℝ) ^ p * ∏ m ∈ (Finset.Icc 0 p).filter (· ≠ k), ((k : ℝ) ^ 2 - (m : ℝ) ^ 2))) :=
  (sum_double_eq_alphaZeroCoeff (by omega) hkp).trans (alphaZeroCoeff_eq_prod (by omega) hk2 hkp)

/-- **Section 5 Fourier-combinatorial identity (`k = 0`)**:
`(1 / (2π)) ∫_0^{2π} (1 - cos x)^p dx = 2^{-p} binom(2p, p)`. -/
theorem integral_one_sub_cos_pow_eq_centralBinom (p : ℕ) :
    (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos x) ^ p =
      (1 / (2 : ℝ) ^ p) * (Nat.choose (2 * p) p : ℝ) :=
  (alphaZeroCoeff_zero_eq_integral p).symm.trans (alphaZeroCoeff_zero p)

/-- **Section 5 Fourier-combinatorial identity (`1 ≤ k ≤ p`)**:
`(1 / π) ∫_0^{2π} (1 - cos x)^p cos(k x) dx = ((-1)^k / 2^{p-1}) binom(2p, p - k)`. -/
theorem integral_one_sub_cos_pow_mul_cos_eq_choose {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    (1 / Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos x) ^ p * Real.cos (k * x) =
      ((-1 : ℝ) ^ k / (2 : ℝ) ^ (p - 1)) * (Nat.choose (2 * p) (p - k) : ℝ) :=
  (alphaZeroCoeff_eq_integral (hk1.trans hkp) hk1 hkp).symm.trans
    (alphaZeroCoeff_of_ne_zero (by omega))

/-! ### Corollary 5.4 (`cor5.4`): Single-sum evaluations of `𝓘_{p, q}(0, β)` -/

private lemma hasCosDiffIntegral_zero_left_of_unit {p q : ℕ} {β I : ℝ}
    (hq1 : 1 ≤ q) (hβ : β ≠ 0) (h1 : HasCosDiffIntegral p q 0 1 I) :
    HasCosDiffIntegral p q 0 β (|β| ^ (q - 1) * I) := by
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  have heq : cosDiffIntegrand p q 0 β =
      fun x ↦ |β| ^ q * cosDiffIntegrand p q 0 1 (|β| * x) := by
    ext x
    have hscale := cosDiffIntegrand_comp_mul p q 0 1 |β| x hβpos.ne'
    rw [zero_mul, one_mul] at hscale
    rw [← cosDiffIntegrand_abs p q 0 β x, show cosDiffIntegrand p q |0| |β| x =
      cosDiffIntegrand p q 0 |β| x by simp, hscale]
  have h1' : HasImproperIntegralIoi (cosDiffIntegrand p q 0 1) I := h1
  have hres : HasImproperIntegralIoi (fun x ↦ |β| ^ q * cosDiffIntegrand p q 0 1 (|β| * x))
      (|β| ^ (q - 1) * I) := by
    convert (h1'.comp_mul_pos hβpos).const_mul (|β| ^ q) using 1
    have hq_eq : |β| ^ q = |β| ^ (q - 1) * |β| := by
      rw [← pow_succ, Nat.sub_add_cancel hq1]
    rw [hq_eq, mul_assoc, ← mul_assoc |β|, mul_inv_cancel₀ hβpos.ne', one_mul]
  have hres' : HasImproperIntegralIoi (cosDiffIntegrand p q 0 β) (|β| ^ (q - 1) * I) :=
    hres.congr fun x _ ↦ (congrFun heq x).symm
  exact hres'

private lemma iteratedDeriv_one_sub_cos_pow_bound {p m : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv m (fun t : ℝ ↦ (1 - Real.cos t) ^ p) x| ≤ C := by
  have hfun : (fun t : ℝ ↦ (1 - Real.cos t) ^ p) =
      fun t ↦ ∑ k ∈ Finset.range (p + 1), alphaZeroCoeff p k * Real.cos ((k : ℝ) * t) := by
    ext t; simpa using one_sub_cos_pow_eq_sum_alphaZeroCoeff hp 1 t
  refine ⟨∑ k ∈ Finset.range (p + 1), |alphaZeroCoeff p k| * (k : ℝ) ^ m, fun x ↦ ?_⟩
  rw [hfun, iteratedDeriv_cos_finset_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show r + r = 2 * r by omega, iteratedDeriv_cos_mul_even (k : ℝ) r x, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · rw [iteratedDeriv_cos_mul_odd (k : ℝ) r x, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma abel_sum_cos_eq_zero_end {p : ℕ} (hp : 1 ≤ p) (u : ℕ → ℝ)
    (hsum0 : ∑ k ∈ Finset.Icc 1 p, u k = 0) (x : ℝ) :
    (∑ k ∈ Finset.Icc 1 p, u k * Real.cos ((k : ℝ) * x)) =
      ∑ m ∈ Finset.Icc 1 (p - 1),
        (∑ k ∈ Finset.Icc 1 m, u k) *
          (Real.cos ((m : ℝ) * x) - Real.cos (((m + 1 : ℕ) : ℝ) * x)) := by
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 m, u k
  have habel : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc 1 (n + 1), u k * Real.cos ((k : ℝ) * x)) =
        (∑ m ∈ Finset.Icc 1 n,
          S m * (Real.cos ((m : ℝ) * x) - Real.cos (((m + 1 : ℕ) : ℝ) * x))) +
        S (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
    intro n; induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (n + 1)), ih,
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
        show S (n + 1 + 1) = S (n + 1) + u (n + 1 + 1) by
          dsimp [S]; rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (n + 1))]]
      push_cast; ring
  have h := habel (p - 1)
  rw [show (p - 1) + 1 = p by omega] at h
  rw [h, show S p = 0 from hsum0, zero_mul, add_zero]

private lemma sum_partial_mul_log_eq_sum_log {p : ℕ} (hp : 1 ≤ p) (u : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 (p - 1),
      (∑ k ∈ Finset.Icc 1 m, u k) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ))) =
      ∑ k ∈ Finset.Icc 1 (p - 1), u k * Real.log ((p : ℝ) / (k : ℝ)) := by
  have hswap :
      (∑ m ∈ Finset.Icc 1 (p - 1),
        (∑ k ∈ Finset.Icc 1 m, u k) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ))) =
      ∑ k ∈ Finset.Icc 1 (p - 1),
        u k * ∑ m ∈ Finset.Icc k (p - 1), Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    have hsig1 := (Finset.sum_sigma' (Finset.Icc 1 (p - 1)) (fun m ↦ Finset.Icc 1 m)
      (fun m k ↦ u k * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)))).symm
    have hsig2 := (Finset.sum_sigma' (Finset.Icc 1 (p - 1)) (fun k ↦ Finset.Icc k (p - 1))
      (fun k m ↦ u k * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)))).symm
    rw [Finset.sum_congr rfl fun m _ ↦ Finset.sum_mul (Finset.Icc 1 m) u _,
      Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum (Finset.Icc k (p - 1)) _ (u k),
      ← hsig1, ← hsig2]
    refine Finset.sum_nbij'
      (fun q : Σ _ : ℕ, ℕ ↦ (⟨q.2, q.1⟩ : Σ _ : ℕ, ℕ))
      (fun r : Σ _ : ℕ, ℕ ↦ (⟨r.2, r.1⟩ : Σ _ : ℕ, ℕ))
      (fun q hq ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hr ⊢; omega
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_icc := Finset.mem_Icc.mp hk
  have hk0 : 0 < k := by omega
  have htele : ∀ n : ℕ, k ≤ n →
      (∑ m ∈ Finset.Icc k n, Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ))) =
        Real.log (((n + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    intro n hkn; induction n, hkn using Nat.le_induction with
    | base => simp
    | succ n hkn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn2_ne : ((n + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Real.log_div hn1_ne hk_ne, Real.log_div hn2_ne hn1_ne, Real.log_div hn2_ne hk_ne]; ring
  rw [htele (p - 1) hk_icc.2, show p - 1 + 1 = p by omega]

/-- **Corollary 5.4 (`cor5.4`), Part (a)**: Explicit single-sum evaluation of `𝓘_{p, q}(0, β)`
for even `q` with `2 ≤ q ≤ 2p` and `β ∈ ℝ`. -/
theorem cosDiffIntegral_zero_left_even {p q : ℕ} {β : ℝ}
    (hp : 1 ≤ p) (hq2 : 2 ≤ q) (hq2p : q ≤ 2 * p) (heven : Even q) :
    cosDiffIntegral p q 0 β =
      (Real.pi * (-1 : ℝ) ^ (q / 2) * |β| ^ (q - 1) /
        ((2 : ℝ) ^ p * (Nat.factorial (q - 1) : ℝ))) *
        ∑ k ∈ Finset.Icc 1 p,
          (-1 : ℝ) ^ k * (Nat.choose (2 * p) (p - k) : ℝ) * (k : ℝ) ^ (q - 1) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have h0 : HasCosDiffIntegral p q 0 0 0 :=
      hasImproperIntegralIoi_zero.congr fun x _ ↦ by
        simp [cosDiffIntegrand_def, zero_pow (by omega : p ≠ 0)]
    change improperIntegralIoi (cosDiffIntegrand p q 0 0) = _
    rw [h0.improperIntegralIoi_eq]
    simp [zero_pow (by omega : q - 1 ≠ 0)]
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := by rcases heven with ⟨s, rfl⟩; exact ⟨s, by omega⟩
  have hr1 : 1 ≤ r := by omega
  let f : ℝ → ℝ := fun x ↦ (1 - Real.cos x) ^ p
  let I₀ : ℝ := ∑ k ∈ Finset.Icc 1 p,
      (-1 : ℝ) ^ r * alphaZeroCoeff p k * (k : ℝ) ^ (2 * r - 1) * (Real.pi / 2)
  have hderiv_eq : ∀ x : ℝ, iteratedDeriv (2 * r - 1) f x =
      ∑ k ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ r * alphaZeroCoeff p k * (k : ℝ) ^ (2 * r - 1) * Real.sin ((k : ℝ) * x) := by
    intro x
    dsimp only [f]
    rw [funext (one_sub_cos_pow_eq_zero_add_Icc hp),
      iteratedDeriv_const_add_cos_finset_sum _ _ _ (by omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * r - 1 = 2 * (r - 1) + 1 by omega,
      iteratedDeriv_cos_mul_odd (k : ℝ) (r - 1) x, show r - 1 + 1 = r by omega]; ring
  have hint_deriv : HasImproperIntegralIoi (fun x ↦ iteratedDeriv (2 * r - 1) f x / x) I₀ := by
    have heq : (fun x : ℝ ↦ iteratedDeriv (2 * r - 1) f x / x) =
        fun x ↦ ∑ k ∈ Finset.Icc 1 p,
          ((-1 : ℝ) ^ r * alphaZeroCoeff p k * (k : ℝ) ^ (2 * r - 1)) *
            (Real.sin ((k : ℝ) * x) / x) := by
      ext x; rw [hderiv_eq x, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    refine hasImproperIntegralIoi_finset_sum (Finset.Icc 1 p)
      (fun k _ ↦ ContinuousOn.locallyIntegrableOn
        (by fun_prop (disch := intro x hx; exact hx.ne')) measurableSet_Ioi)
      fun k hk ↦ (hasImproperIntegralIoi_sin_div_of_pos
        (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1)).const_mul _
  have h1 : HasCosDiffIntegral p (2 * r) 0 1 (I₀ / ((2 * r - 1).factorial : ℝ)) := by
    have hlem := hasImproperIntegralIoi_div_pow_eq_iteratedDeriv (f := f) (k := 2 * p) (l := 2 * r)
      (by omega) hq2p ((contDiff_const.sub Real.contDiff_cos).pow p)
      (fun m hm ↦ iteratedDeriv_one_sub_cos_pow_zero p m hm)
      (fun m _ ↦ iteratedDeriv_one_sub_cos_pow_bound hp) hint_deriv
    refine hlem.congr fun x _ ↦ ?_
    simp only [cosDiffIntegrand_def, zero_mul, Real.cos_zero, one_mul, f]
  change improperIntegralIoi (cosDiffIntegrand p (2 * r) 0 β) = _
  rw [(hasCosDiffIntegral_zero_left_of_unit (by omega) hβ h1).improperIntegralIoi_eq,
    Nat.mul_div_cancel_left r two_pos,
    show (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']]
  dsimp only [I₀]
  rw [div_eq_mul_inv, mul_left_comm (|β| ^ (2 * r - 1)), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_icc := Finset.mem_Icc.mp hk
  rw [alphaZeroCoeff_of_ne_zero (by omega)]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- **Corollary 5.4 (`cor5.4`), Part (b)**: Explicit single-sum evaluation of `𝓘_{p, q}(0, β)`
for odd `q` with `2 ≤ q ≤ 2p` and `β ∈ ℝ`. -/
theorem cosDiffIntegral_zero_left_odd {p q : ℕ} {β : ℝ}
    (hp : 1 ≤ p) (hq2 : 2 ≤ q) (hq2p : q ≤ 2 * p) (hodd : Odd q) :
    cosDiffIntegral p q 0 β =
      ((-1 : ℝ) ^ ((q - 1) / 2) * |β| ^ (q - 1) /
        ((2 : ℝ) ^ (p - 1) * (Nat.factorial (q - 1) : ℝ))) *
        ∑ k ∈ Finset.Icc 1 (p - 1),
          (-1 : ℝ) ^ k * (Nat.choose (2 * p) (p - k) : ℝ) * (k : ℝ) ^ (q - 1) *
            Real.log ((p : ℝ) / (k : ℝ)) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have h0 : HasCosDiffIntegral p q 0 0 0 :=
      hasImproperIntegralIoi_zero.congr fun x _ ↦ by
        simp [cosDiffIntegrand_def, zero_pow (by omega : p ≠ 0)]
    change improperIntegralIoi (cosDiffIntegrand p q 0 0) = _
    rw [h0.improperIntegralIoi_eq]
    simp [zero_pow (by omega : q - 1 ≠ 0)]
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := hodd
  have hr1 : 1 ≤ r := by omega
  let f : ℝ → ℝ := fun x ↦ (1 - Real.cos x) ^ p
  let u : ℕ → ℝ := fun k ↦ alphaZeroCoeff p k * (k : ℝ) ^ (2 * r)
  let I₀ : ℝ := (-1 : ℝ) ^ r *
      ∑ k ∈ Finset.Icc 1 (p - 1), u k * Real.log ((p : ℝ) / (k : ℝ))
  have hderiv_eq : ∀ x : ℝ, iteratedDeriv (2 * r) f x =
      (-1 : ℝ) ^ r * ∑ k ∈ Finset.Icc 1 p, u k * Real.cos ((k : ℝ) * x) := by
    intro x
    dsimp only [f]
    rw [funext (one_sub_cos_pow_eq_zero_add_Icc hp),
      iteratedDeriv_const_add_cos_finset_sum _ _ _ (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_cos_mul_even (k : ℝ) r x]; dsimp [u]; ring
  have hsum_u0 : ∑ k ∈ Finset.Icc 1 p, u k = 0 := by
    have h0 := iteratedDeriv_one_sub_cos_pow_zero p (2 * r) (by omega)
    rw [hderiv_eq 0] at h0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero r (by norm_num))
  have hint_deriv : HasImproperIntegralIoi (fun x ↦ iteratedDeriv (2 * r) f x / x) I₀ := by
    have heq : (fun x : ℝ ↦ iteratedDeriv (2 * r) f x / x) =
        fun x ↦ (-1 : ℝ) ^ r * ∑ m ∈ Finset.Icc 1 (p - 1),
          (∑ k ∈ Finset.Icc 1 m, u k) *
            ((Real.cos ((m : ℝ) * x) - Real.cos (((m + 1 : ℕ) : ℝ) * x)) / x) := by
      ext x
      rw [hderiv_eq x, abel_sum_cos_eq_zero_end hp u hsum_u0 x, mul_div_assoc, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
    dsimp only [I₀]
    rw [heq, ← sum_partial_mul_log_eq_sum_log hp u]
    refine HasImproperIntegralIoi.const_mul ((-1 : ℝ) ^ r) ?_
    refine hasImproperIntegralIoi_finset_sum (Finset.Icc 1 (p - 1))
      (fun m _ ↦ ContinuousOn.locallyIntegrableOn
        (by fun_prop (disch := intro x hx; exact hx.ne')) measurableSet_Ioi)
      fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have habs : |(((m + 1 : ℕ) : ℝ)) / (m : ℝ)| = (((m + 1 : ℕ) : ℝ)) / (m : ℝ) :=
      abs_of_pos (by positivity)
    have hfrull := (hasImproperIntegralIoi_cos_sub_cos_div
      (by positivity : (m : ℝ) ≠ 0) (by positivity : (((m + 1 : ℕ) : ℝ)) ≠ 0)).const_mul
      (∑ k ∈ Finset.Icc 1 m, u k)
    rw [habs] at hfrull
    exact hfrull
  have h1 : HasCosDiffIntegral p (2 * r + 1) 0 1 (I₀ / ((2 * r).factorial : ℝ)) := by
    have hint_deriv' :
        HasImproperIntegralIoi (fun x ↦ iteratedDeriv (2 * r + 1 - 1) f x / x) I₀ := by
      simpa only [Nat.add_sub_cancel] using hint_deriv
    have hlem := hasImproperIntegralIoi_div_pow_eq_iteratedDeriv (f := f) (k := 2 * p)
      (l := 2 * r + 1) (by omega) hq2p ((contDiff_const.sub Real.contDiff_cos).pow p)
      (fun m hm ↦ iteratedDeriv_one_sub_cos_pow_zero p m hm)
      (fun m _ ↦ iteratedDeriv_one_sub_cos_pow_bound hp) hint_deriv'
    refine hlem.congr fun x _ ↦ ?_
    simp only [cosDiffIntegrand_def, zero_mul, Real.cos_zero, one_mul, f]
  change improperIntegralIoi (cosDiffIntegrand p (2 * r + 1) 0 β) = _
  rw [(hasCosDiffIntegral_zero_left_of_unit (by omega) hβ h1).improperIntegralIoi_eq,
    show (2 * r + 1 - 1) / 2 = r by omega, show 2 * r + 1 - 1 = 2 * r by omega]
  dsimp only [I₀, u]
  rw [div_eq_mul_inv, mul_assoc ((-1 : ℝ) ^ r), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
      |β| ^ (2 * r) *
        ((-1 : ℝ) ^ r *
          (alphaZeroCoeff p k * (k : ℝ) ^ (2 * r) * Real.log ((p : ℝ) / (k : ℝ)) *
            ((2 * r).factorial : ℝ)⁻¹)) =
      ((-1 : ℝ) ^ r * |β| ^ (2 * r) / ((2 : ℝ) ^ (p - 1) * ((2 * r).factorial : ℝ))) *
        ((-1 : ℝ) ^ k * (Nat.choose (2 * p) (p - k) : ℝ) * (k : ℝ) ^ (2 * r) *
          Real.log ((p : ℝ) / (k : ℝ))) := by
    intro k hk
    have hk_icc := Finset.mem_Icc.mp hk
    rw [alphaZeroCoeff_of_ne_zero (by omega)]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  exact Finset.sum_congr rfl hterm

end Papers.arxiv_2605_26153
