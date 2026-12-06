module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19132.AuxiliaryResults
public import Papers.arxiv_2602_19132.CohnCriterion

import Mathlib.Tactic.ComputeDegree

/-!
# Half-Angle Joukowsky Lift of Chebyshev-II Derivatives

This module formalizes the half-angle Joukowsky polynomial lift
`chebyshevDerivJoukowsky N s` representing
$z^{(N - s)/2} U_N^{(s)}\!\left(\frac{1}{2}(z^{1/2} + z^{-1/2})\right)$, together with its
unit-circle quadratic factorization, degree, constant and leading coefficients, symmetric
reciprocity, unit-circle root localization, and closed-form low-order expansions ($s = 0$ and
$s = 1$), from Section 2 ("Auxiliary results") of Dmitrishin, Gray, and Stokolos, *Reciprocal
Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of the Second
Kind* (`arXiv:2602.19132v1`), proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky_def`,
  `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky_self`,
  `Papers.arxiv_2602_19132.aeval_sq_chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.eval_sq_chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.eq_chebyshevDerivJoukowsky_of_eval_sq`: canonical half-angle
  Joukowsky polynomial lift in `ℝ[X]`, its algebraic and complex half-angle evaluation identities,
  and uniqueness from real half-angle evaluation.
* `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky_eq_prod`,
  `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky_eq_prod_of_even`,
  `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky_eq_prod_of_odd`,
  `Papers.arxiv_2602_19132.eval_sq_chebyshevDerivJoukowsky_eq_prod`: unit-circle quadratic
  factorizations of `chebyshevDerivJoukowsky N s` in terms of the positive zeros `ν_j^{(s)}` of
  `U_N^{(s)}`.
* `Papers.arxiv_2602_19132.eval_zero_chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.natDegree_chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.leadingCoeff_chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.reverse_chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.isSelfReciprocal_chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.isReciprocal_chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.allRootsOnUnitCircle_chebyshevDerivJoukowsky`,
  `Papers.arxiv_2602_19132.norm_eq_one_of_aeval_chebyshevDerivJoukowsky_eq_zero`,
  `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky_ne_zero`: constant term, exact degree `N - s`,
  leading coefficient, self-reciprocity, and localization of all complex zeros to the unit
  circle.
* `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky_zero`,
  `Papers.arxiv_2602_19132.eval_sq_chebyshevDerivJoukowsky_zero`,
  `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky_one`,
  `Papers.arxiv_2602_19132.eval_sq_chebyshevDerivJoukowsky_one`: closed-form expansions for
  `s = 0` and `s = 1`.

## Source correspondence

* `main.tex`, Section 2 (lines 148–201):
  - Line 148: `chebyshevDerivJoukowsky`, `chebyshevDerivJoukowsky_self`,
    `aeval_sq_chebyshevDerivJoukowsky`, `eval_sq_chebyshevDerivJoukowsky`,
    `eq_chebyshevDerivJoukowsky_of_eval_sq`.
  - `\label{lem1}` (lines 151–167): `chebyshevDerivJoukowsky_eq_prod`,
    `chebyshevDerivJoukowsky_eq_prod_of_even`, `chebyshevDerivJoukowsky_eq_prod_of_odd`,
    `eval_sq_chebyshevDerivJoukowsky_eq_prod`.
  - Lines 169–170: `eval_zero_chebyshevDerivJoukowsky`, `natDegree_chebyshevDerivJoukowsky`,
    `leadingCoeff_chebyshevDerivJoukowsky`, `reverse_chebyshevDerivJoukowsky`,
    `isSelfReciprocal_chebyshevDerivJoukowsky`, `isReciprocal_chebyshevDerivJoukowsky`,
    `allRootsOnUnitCircle_chebyshevDerivJoukowsky`,
    `norm_eq_one_of_aeval_chebyshevDerivJoukowsky_eq_zero`.
  - `\label{lem2}` (lines 172–200): `chebyshevDerivJoukowsky_zero`,
    `eval_sq_chebyshevDerivJoukowsky_zero`, `chebyshevDerivJoukowsky_one`,
    `eval_sq_chebyshevDerivJoukowsky_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_19132

open Finset Polynomial
open scoped Nat Polynomial

/-! ### 1. Canonical Half-Angle Joukowsky Lift and Uniqueness -/

/-- Canonical polynomial lift of `z^{(N - s)/2} U_N^{(s)}((z^{1/2} + z^{-1/2}) / 2)` in `ℝ[X]`,
constructed directly from the same-parity coefficients of `U_N^{(s)}` via `(X + 1)^{N - s - 2j}`.
At `s = N` this equals the constant polynomial `2^N N!`, and for `N < s` it vanishes since
`U_N^{(s)} = 0`. -/
noncomputable def chebyshevDerivJoukowsky (N s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range ((N - s) / 2 + 1),
    C ((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).coeff (N - s - 2 * j) *
        (2⁻¹ : ℝ) ^ (N - s - 2 * j)) *
      X ^ j * (X + 1) ^ (N - s - 2 * j)

/-- Definitional unfolding of `chebyshevDerivJoukowsky`. -/
theorem chebyshevDerivJoukowsky_def (N s : ℕ) :
    chebyshevDerivJoukowsky N s =
      ∑ j ∈ Finset.range ((N - s) / 2 + 1),
        C ((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).coeff (N - s - 2 * j) *
            (2⁻¹ : ℝ) ^ (N - s - 2 * j)) *
          X ^ j * (X + 1) ^ (N - s - 2 * j) :=
  rfl

/-- At `s = N`, `chebyshevDerivJoukowsky N N` is the constant polynomial `2^N * N!`. -/
@[simp, grind =]
theorem chebyshevDerivJoukowsky_self (N : ℕ) :
    chebyshevDerivJoukowsky N N = C ((2 : ℝ) ^ N * (N ! : ℝ)) := by
  rw [chebyshevDerivJoukowsky_def, iterate_derivative_chebyshevU_self ℝ N]
  simp only [Nat.sub_self, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
    mul_zero, pow_zero, mul_one, coeff_C_zero]

private lemma aeval_real_eq_eval (x : ℝ) (P : ℝ[X]) : aeval x P = P.eval x := by
  rw [aeval_def, Algebra.algebraMap_self, eval₂_id]

private lemma chebyshevU_eq_sum_parity (N s : ℕ) (hs : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      ∑ j ∈ Finset.range ((N - s) / 2 + 1),
        C ((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).coeff (N - s - 2 * j)) *
          X ^ (N - s - 2 * j) := by
  ext k
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ N - s
  · rcases Nat.even_or_odd (N - s - k) with ⟨j, hj⟩ | hodd
    · have hj_mem : j ∈ Finset.range ((N - s) / 2 + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single j]
      · have heq : k = N - s - 2 * j := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, heq]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : i = j) hne
      · intro hnot
        exact absurd hj_mem hnot
    · rw [coeff_iterate_derivative_chebyshevU_eq_zero_of_odd hs (Or.inr hodd),
        Finset.sum_eq_zero]
      intro i hi
      rw [Finset.mem_range] at hi
      refine ite_eq_right_iff.mpr fun heq ↦ ?_
      rcases hodd with ⟨m, hm⟩
      omega
  · rw [coeff_iterate_derivative_chebyshevU_eq_zero_of_odd hs (Or.inl (by omega)),
      Finset.sum_eq_zero]
    intro i _
    exact ite_eq_right_iff.mpr fun heq ↦ by omega

/-- Fundamental half-angle Joukowsky identity over any commutative `ℝ`-algebra `A` (`s ≤ N`):
for every invertible `w : A`,
`aeval (w ^ 2) (chebyshevDerivJoukowsky N s) =
  w ^ (N - s) * aeval (2⁻¹ • (w + ⅟w)) (U_N^{(s)})`. -/
theorem aeval_sq_chebyshevDerivJoukowsky {A : Type*} [CommRing A] [Algebra ℝ A]
    {N s : ℕ} (hs : s ≤ N) (w : A) [Invertible w] :
    aeval (w ^ 2) (chebyshevDerivJoukowsky N s) =
      w ^ (N - s) *
        aeval ((2⁻¹ : ℝ) • (w + ⅟w))
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))) := by
  rw [chebyshevDerivJoukowsky_def]
  conv_rhs => rw [chebyshevU_eq_sum_parity N s hs]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hle : 2 * j ≤ N - s := by omega
  simp only [map_mul, map_pow, map_add, map_one, aeval_C, aeval_X, Algebra.smul_def, mul_pow]
  have h1 : w ^ (N - s) = w ^ (2 * j) * w ^ (N - s - 2 * j) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have h2 : w ^ (2 * j) = (w ^ 2) ^ j := pow_mul w 2 j
  have h3 : w ^ (N - s - 2 * j) * (w + ⅟w) ^ (N - s - 2 * j) =
      (w ^ 2 + 1) ^ (N - s - 2 * j) := by
    rw [← mul_pow]
    congr 1
    calc w * (w + ⅟w) = w * w + w * ⅟w := mul_add w w (⅟w)
      _ = w ^ 2 + 1 := by rw [sq, mul_invOf_self]
  rw [h1, h2, ← h3]
  ring

/-- Pointwise complex half-angle Joukowsky identity (`s ≤ N`, `w ≠ 0`):
`aeval (w ^ 2) (chebyshevDerivJoukowsky N s) =
  w ^ (N - s) * eval ((w + w⁻¹) / 2) (U_N^{(s)})`. -/
theorem eval_sq_chebyshevDerivJoukowsky {N s : ℕ} (hs : s ≤ N) {w : ℂ} (hw : w ≠ 0) :
    aeval (w ^ 2) (chebyshevDerivJoukowsky N s) =
      w ^ (N - s) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ))).eval ((w + w⁻¹) / 2) := by
  let _ : Invertible w := invertibleOfNonzero hw
  have h := aeval_sq_chebyshevDerivJoukowsky (A := ℂ) hs w
  have hinv : ⅟w = w⁻¹ := invOf_eq_inv w
  have harg : (2⁻¹ : ℝ) • (w + ⅟w) = (w + w⁻¹) / 2 := by
    rw [hinv, Complex.real_smul]
    push_cast
    ring
  have hmap : Polynomial.map (algebraMap ℝ ℂ)
      (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))) =
      Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ)) := by
    have hm : ∀ k : ℕ, ∀ p : ℝ[X],
        Polynomial.map (algebraMap ℝ ℂ) (Polynomial.derivative^[k] p) =
          Polynomial.derivative^[k] (p.map (algebraMap ℝ ℂ)) := by
      intro k p
      induction k generalizing p with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply, ih, ← Polynomial.derivative_map,
          ← Function.iterate_succ_apply]
    rw [hm, Polynomial.Chebyshev.map_U]
  rw [h, harg, aeval_def, eval₂_eq_eval_map, hmap]

/-- Uniqueness of the Joukowsky lift: any polynomial `P : ℝ[X]` satisfying the half-angle
Joukowsky identity for all nonzero `w : ℝ` equals `chebyshevDerivJoukowsky N s`. -/
theorem eq_chebyshevDerivJoukowsky_of_eval_sq {N s : ℕ} (hs : s ≤ N) (P : ℝ[X])
    (hP : ∀ w : ℝ, w ≠ 0 →
      P.eval (w ^ 2) =
        w ^ (N - s) *
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval ((w + w⁻¹) / 2)) :
    P = chebyshevDerivJoukowsky N s := by
  have heval_pos : ∀ t : ℝ, 0 < t → P.eval t = (chebyshevDerivJoukowsky N s).eval t := by
    intro t ht
    set w := Real.sqrt t
    have hw0 : w ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hw_sq : w ^ 2 = t := Real.sq_sqrt ht.le
    let _ : Invertible w := invertibleOfNonzero hw0
    have h1 := hP w hw0
    have h2 := aeval_sq_chebyshevDerivJoukowsky (A := ℝ) hs w
    have hinv : ⅟w = w⁻¹ := invOf_eq_inv w
    have harg : (2⁻¹ : ℝ) • (w + ⅟w) = (w + w⁻¹) / 2 := by
      rw [hinv, smul_eq_mul]; ring
    rw [aeval_real_eq_eval, aeval_real_eq_eval, harg] at h2
    rw [← hw_sq, h1, h2]
  by_contra hne
  have hdiff_ne : P - chebyshevDerivJoukowsky N s ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
  have hsub : Set.Ioi (0 : ℝ) ⊆ ↑(P - chebyshevDerivJoukowsky N s).roots.toFinset := by
    intro t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hdiff_ne, IsRoot.def, eval_sub,
      heval_pos t ht, sub_self]
  exact hinf ((P - chebyshevDerivJoukowsky N s).roots.toFinset.finite_toSet.subset hsub)

/-! ### 2. Unit-Circle Quadratic Factorization, Reciprocity, and Root Localization -/

/-- Unit-circle quadratic factorization of the Joukowsky lift (`s ≤ N`):
`chebyshevDerivJoukowsky N s =
  C (2^s * N! / (N - s)!) * (if Odd (N - s) then 1 + X else 1) *
    ∏ j : Fin ((N - s) / 2), (X^2 + 1 + 2 * X * C (1 - 2 * (ν_j^{(s)})^2))`. -/
theorem chebyshevDerivJoukowsky_eq_prod {N s : ℕ} (hs : s ≤ N) :
    chebyshevDerivJoukowsky N s =
      C ((2 : ℝ) ^ s * (N ! : ℝ) / ((N - s)! : ℝ)) *
        (if Odd (N - s) then 1 + X else 1) *
        ∏ j : Fin ((N - s) / 2),
          (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2)) := by
  symm
  refine eq_chebyshevDerivJoukowsky_of_eval_sq hs _ fun w hw ↦ ?_
  let _ : Invertible w := invertibleOfNonzero hw
  rw [iterate_derivative_chebyshevU_eq_prod hs]
  simp only [eval_mul, eval_C, eval_prod]
  have hquad : ∀ j : Fin ((N - s) / 2),
      ((X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2)).eval (w ^ 2)) =
        (4 : ℝ) * w ^ 2 *
          (((w + w⁻¹) / 2) ^ 2 - chebyshevDerivPosRoot N s j ^ 2) := by
    intro j
    simp only [eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_ofNat, eval_C]
    field_simp [hw]
    ring
  simp_rw [hquad, eval_sub, eval_pow, eval_X, eval_C]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set Pprod : ℝ := ∏ j : Fin ((N - s) / 2),
      (((w + w⁻¹) / 2) ^ 2 - chebyshevDerivPosRoot N s j ^ 2)
  rcases Nat.even_or_odd (N - s) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hnot : ¬Odd (N - s) := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
    have hdiv : (N - s) / 2 = m := by omega
    simp only [hnot, ↓reduceIte, eval_one, mul_one, hdiv]
    have h4w : (4 * w ^ 2) ^ m = (2 : ℝ) ^ (N - s) * w ^ (N - s) := by
      have h2m : N - s = 2 * m := by omega
      rw [h2m, mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    rw [h4w]
    have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ s * (2 : ℝ) ^ (N - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hs]
    rw [h2N]
    ring
  · have hodd : Odd (N - s) := ⟨m, hm⟩
    have hdiv : (N - s) / 2 = m := by omega
    simp only [hodd, ↓reduceIte, eval_add, eval_one, eval_X, hdiv]
    have h4w : (4 * w ^ 2) ^ m = (2 : ℝ) ^ (2 * m) * w ^ (2 * m) := by
      rw [mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    have h1w : (1 + w ^ 2) = (2 : ℝ) * w * ((w + w⁻¹) / 2) := by
      field_simp [hw]; ring
    rw [h4w, h1w]
    have hpow_w : w * w ^ (2 * m) = w ^ (N - s) := by
      rw [← pow_succ', show 2 * m + 1 = N - s by omega]
    have hpow_2 : (2 : ℝ) ^ s * (2 : ℝ) * (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ N := by
      have hexp : s + 1 + 2 * m = N := by omega
      calc (2 : ℝ) ^ s * 2 * 2 ^ (2 * m)
          = (2 : ℝ) ^ (s + 1) * 2 ^ (2 * m) := by rw [pow_succ]
        _ = (2 : ℝ) ^ (s + 1 + 2 * m) := (pow_add 2 (s + 1) (2 * m)).symm
        _ = (2 : ℝ) ^ N := by rw [hexp]
    rw [← hpow_w, ← hpow_2]
    ring

/-- Even-degree-difference unit-circle factorization of `chebyshevDerivJoukowsky N s`
(`s ≤ N`, `Even (N - s)`). -/
theorem chebyshevDerivJoukowsky_eq_prod_of_even {N s : ℕ} (hs : s ≤ N) (hev : Even (N - s)) :
    chebyshevDerivJoukowsky N s =
      C ((2 : ℝ) ^ s * (N ! : ℝ) / ((N - s)! : ℝ)) *
        ∏ j : Fin ((N - s) / 2),
          (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2)) := by
  rw [chebyshevDerivJoukowsky_eq_prod hs,
    ite_eq_right_iff.mpr fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr hev), mul_one]

/-- Odd-degree-difference unit-circle factorization of `chebyshevDerivJoukowsky N s`
(`s ≤ N`, `Odd (N - s)`). -/
theorem chebyshevDerivJoukowsky_eq_prod_of_odd {N s : ℕ} (hs : s ≤ N) (hodd : Odd (N - s)) :
    chebyshevDerivJoukowsky N s =
      C ((2 : ℝ) ^ s * (N ! : ℝ) / ((N - s)! : ℝ)) * (1 + X) *
        ∏ j : Fin ((N - s) / 2),
          (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2)) := by
  rw [chebyshevDerivJoukowsky_eq_prod hs, ite_eq_left_iff.mpr fun h ↦ absurd hodd h]

/-- Complex half-angle evaluation form of the unit-circle factorization (`s ≤ N`, `w ≠ 0`). -/
theorem eval_sq_chebyshevDerivJoukowsky_eq_prod {N s : ℕ} (hs : s ≤ N) {w : ℂ} (hw : w ≠ 0) :
    w ^ (N - s) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ))).eval ((w + w⁻¹) / 2) =
      ((2 : ℂ) ^ s * (N ! : ℂ) / ((N - s)! : ℂ)) *
        (if Odd (N - s) then 1 + w ^ 2 else 1) *
        ∏ j : Fin ((N - s) / 2),
          ((w ^ 2) ^ 2 + 1 + 2 * w ^ 2 * (1 - 2 * (chebyshevDerivPosRoot N s j : ℂ) ^ 2)) := by
  rw [← eval_sq_chebyshevDerivJoukowsky hs hw, chebyshevDerivJoukowsky_eq_prod hs]
  split_ifs <;>
    simp only [map_mul, map_prod, map_add, map_sub, map_pow, map_one, map_ofNat,
      aeval_C, aeval_X, Complex.coe_algebraMap] <;>
    push_cast <;> rfl

/-- Constant term `(chebyshevDerivJoukowsky N s).eval 0 = 2^s * N! / (N - s)!` for `s ≤ N`. -/
theorem eval_zero_chebyshevDerivJoukowsky {N s : ℕ} (hs : s ≤ N) :
    (chebyshevDerivJoukowsky N s).eval 0 = (2 : ℝ) ^ s * (N ! : ℝ) / ((N - s)! : ℝ) := by
  rw [chebyshevDerivJoukowsky_eq_prod hs]
  simp only [eval_mul, eval_C, eval_prod]
  split_ifs <;> simp

private lemma joukowskyQuad_eq (c : ℝ) :
    (X ^ 2 + 1 + 2 * X * C c : ℝ[X]) = X ^ 2 + C (2 * c) * X + 1 := by
  rw [C_mul, C_ofNat]
  ring

private lemma monic_joukowskyQuad (c : ℝ) : (X ^ 2 + 1 + 2 * X * C c : ℝ[X]).Monic := by
  have heq : (X ^ 2 + 1 + 2 * X * C c : ℝ[X]) = X ^ 2 + (C (2 * c) * X + C 1) := by
    rw [joukowskyQuad_eq, C_1, add_assoc]
  rw [heq]
  refine monic_X_pow_add ((degree_add_le _ _).trans_lt (max_lt ?_ ?_))
  · exact (degree_C_mul_X_le _).trans_lt (WithBot.coe_lt_coe.mpr (by omega))
  · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))

private lemma natDegree_joukowskyQuad (c : ℝ) :
    (X ^ 2 + 1 + 2 * X * C c : ℝ[X]).natDegree = 2 := by
  rw [joukowskyQuad_eq]
  compute_degree!

private lemma reverse_joukowskyQuad (c : ℝ) :
    (X ^ 2 + 1 + 2 * X * C c : ℝ[X]).reverse = X ^ 2 + 1 + 2 * X * C c := by
  have heq : (X ^ 2 + 1 + 2 * X * C c : ℝ[X]) = X ^ 2 + C (2 * c) * X + C 1 := by
    rw [joukowskyQuad_eq, C_1]
  ext k
  rw [coeff_reverse, natDegree_joukowskyQuad, heq]
  match k with
  | 0 => rw [revAt_le (by omega)]; simp [coeff_X_pow, coeff_C, coeff_one]
  | 1 => rw [revAt_le (by omega)]
  | 2 => rw [revAt_le (by omega)]; simp [coeff_X_pow, coeff_C, coeff_one]
  | k + 3 => rw [revAt_eq_self_of_lt (by omega)]

/-- Exact degree `(chebyshevDerivJoukowsky N s).natDegree = N - s` for `s ≤ N`. -/
theorem natDegree_chebyshevDerivJoukowsky {N s : ℕ} (hs : s ≤ N) :
    (chebyshevDerivJoukowsky N s).natDegree = N - s := by
  rw [chebyshevDerivJoukowsky_eq_prod hs]
  have hc_ne : (2 : ℝ) ^ s * (N ! : ℝ) / ((N - s)! : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hmon_prod : (∏ j : Fin ((N - s) / 2),
      (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_joukowskyQuad _
  have hdeg_prod : (∏ j : Fin ((N - s) / 2),
      (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2))).natDegree =
      2 * ((N - s) / 2) := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_joukowskyQuad _]
    simp_rw [natDegree_joukowskyQuad]
    simp [mul_comm]
  rw [mul_assoc, natDegree_C_mul hc_ne]
  rcases Nat.even_or_odd (N - s) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hnot : ¬Odd (N - s) := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
    simp only [hnot, ↓reduceIte, one_mul, hdeg_prod]
    omega
  · have hodd : Odd (N - s) := ⟨m, hm⟩
    simp only [hodd, ↓reduceIte]
    have h1X_mon : (1 + X : ℝ[X]).Monic := by rw [add_comm, ← C_1]; exact monic_X_add_C 1
    have h1X_deg : (1 + X : ℝ[X]).natDegree = 1 := by compute_degree!
    rw [natDegree_mul h1X_mon.ne_zero hmon_prod.ne_zero, hdeg_prod, h1X_deg]
    omega

/-- Leading coefficient of `chebyshevDerivJoukowsky N s` (`s ≤ N`) equals `2^s * N! / (N - s)!`. -/
theorem leadingCoeff_chebyshevDerivJoukowsky {N s : ℕ} (hs : s ≤ N) :
    (chebyshevDerivJoukowsky N s).leadingCoeff = (2 : ℝ) ^ s * (N ! : ℝ) / ((N - s)! : ℝ) := by
  rw [chebyshevDerivJoukowsky_eq_prod hs, mul_assoc, leadingCoeff_mul, leadingCoeff_C]
  have hmon_prod : (∏ j : Fin ((N - s) / 2),
      (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_joukowskyQuad _
  rcases Nat.even_or_odd (N - s) with hev | hodd
  · have hnot : ¬Odd (N - s) := Nat.not_odd_iff_even.mpr hev
    simp only [hnot, ↓reduceIte, one_mul, hmon_prod.leadingCoeff, mul_one]
  · simp only [hodd, ↓reduceIte]
    have h1X_mon : (1 + X : ℝ[X]).Monic := by rw [add_comm, ← C_1]; exact monic_X_add_C 1
    rw [(h1X_mon.mul hmon_prod).leadingCoeff, mul_one]

/-- Self-reciprocity (`reverse`) of `chebyshevDerivJoukowsky N s` (`s ≤ N`). -/
theorem reverse_chebyshevDerivJoukowsky {N s : ℕ} (hs : s ≤ N) :
    (chebyshevDerivJoukowsky N s).reverse = chebyshevDerivJoukowsky N s := by
  have hrev_one : (1 : ℝ[X]).reverse = 1 := by rw [← C_1, reverse_C, C_1]
  rw [chebyshevDerivJoukowsky_eq_prod hs, reverse_mul_of_domain, reverse_mul_of_domain, reverse_C]
  congr 1
  · congr 1
    split_ifs
    · have hX1 : (1 + X : ℝ[X]).IsSelfReciprocal := by
        rw [add_comm]
        exact Polynomial.isSelfReciprocal_X_add_one
      exact hX1.reverse_eq
    · exact hrev_one
  · classical
    have hprod_rev : ∀ (S : Finset (Fin ((N - s) / 2))),
        (∏ j ∈ S, (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2))).reverse =
          ∏ j ∈ S, (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact hrev_one
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, reverse_mul_of_domain, reverse_joukowskyQuad, ih]
    exact hprod_rev Finset.univ

/-- For `s ≤ N`, `chebyshevDerivJoukowsky N s` is self-reciprocal. -/
theorem isSelfReciprocal_chebyshevDerivJoukowsky {N s : ℕ} (hs : s ≤ N) :
    (chebyshevDerivJoukowsky N s).IsSelfReciprocal :=
  reverse_chebyshevDerivJoukowsky hs

/-- For `s ≤ N`, `chebyshevDerivJoukowsky N s` is reciprocal. -/
theorem isReciprocal_chebyshevDerivJoukowsky {N s : ℕ} (hs : s ≤ N) :
    IsReciprocal (chebyshevDerivJoukowsky N s) :=
  isReciprocal_of_isSelfReciprocal (isSelfReciprocal_chebyshevDerivJoukowsky hs)

/-- All complex zeros of `chebyshevDerivJoukowsky N s` (`s ≤ N`) lie on the unit circle. -/
theorem allRootsOnUnitCircle_chebyshevDerivJoukowsky {N s : ℕ} (hs : s ≤ N) :
    AllRootsOnUnitCircle (chebyshevDerivJoukowsky N s) := by
  rw [chebyshevDerivJoukowsky_eq_prod hs, mul_assoc]
  have hc_ne : (2 : ℝ) ^ s * (N ! : ℝ) / ((N - s)! : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine AllRootsOnUnitCircle.C_mul hc_ne (AllRootsOnUnitCircle.mul ?_ ?_)
  · split_ifs
    · simpa using allRootsOnUnitCircle_one_add_X_pow 1
    · intro z hz
      simp at hz
  · classical
    have hprod_unit : ∀ (S : Finset (Fin ((N - s) / 2))),
        AllRootsOnUnitCircle
          (∏ j ∈ S, (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2))) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro z hz
        simp at hz
      | insert j S hj ih =>
        rw [Finset.prod_insert hj, joukowskyQuad_eq]
        have hν := chebyshevDerivPosRoot_mem_Ioo hs j
        have hb : |1 - 2 * chebyshevDerivPosRoot N s j ^ 2| ≤ 1 := by
          rw [abs_le]
          constructor <;> nlinarith [hν.1, hν.2]
        exact (allRootsOnUnitCircle_quadratic hb).mul ih
    exact hprod_unit Finset.univ

/-- Every complex root `z` of `chebyshevDerivJoukowsky N s` (`s ≤ N`) lies on the unit circle
(`‖z‖ = 1`). -/
theorem norm_eq_one_of_aeval_chebyshevDerivJoukowsky_eq_zero {N s : ℕ} (hs : s ≤ N) {z : ℂ}
    (hz : aeval z (chebyshevDerivJoukowsky N s) = 0) : ‖z‖ = 1 :=
  allRootsOnUnitCircle_chebyshevDerivJoukowsky hs z hz

/-- For `s ≤ N`, `chebyshevDerivJoukowsky N s` is nonzero. -/
theorem chebyshevDerivJoukowsky_ne_zero {N s : ℕ} (hs : s ≤ N) :
    chebyshevDerivJoukowsky N s ≠ 0 :=
  (allRootsOnUnitCircle_chebyshevDerivJoukowsky hs).ne_zero

/-! ### 3. Closed-Form Low-Order Expansions (`s = 0` and `s = 1`) -/

/-- Closed-form geometric sum for the `s = 0` Joukowsky lift:
`chebyshevDerivJoukowsky N 0 = ∑ j ∈ range (N + 1), X ^ j`. -/
theorem chebyshevDerivJoukowsky_zero (N : ℕ) :
    chebyshevDerivJoukowsky N 0 = ∑ j ∈ Finset.range (N + 1), X ^ j := by
  symm
  refine eq_chebyshevDerivJoukowsky_of_eval_sq (Nat.zero_le N) _ fun w hw ↦ ?_
  simp only [Nat.sub_zero, Function.iterate_zero_apply, eval_finsetSum, eval_pow, eval_X]
  induction N using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [Nat.cast_one, Polynomial.Chebyshev.U_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, eval_mul, eval_ofNat, eval_X]
    field_simp [hw]
    ring
  | more n ih0 ih1 =>
    have hrec : Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.U ℝ (n : ℤ) := by
      simp [Nat.cast_add]
    rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    have h2 : (2 : ℝ) * ((w + w⁻¹) / 2) = w + w⁻¹ := by ring
    rw [h2]
    have heq_rhs : w ^ (n + 2) *
          ((w + w⁻¹) * (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval ((w + w⁻¹) / 2) -
            (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval ((w + w⁻¹) / 2)) =
        (w ^ 2 + 1) * (w ^ (n + 1) *
          (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval ((w + w⁻¹) / 2)) -
          w ^ 2 * (w ^ n * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval ((w + w⁻¹) / 2)) := by
      have hw1 : w ^ (n + 2) * (w + w⁻¹) = (w ^ 2 + 1) * w ^ (n + 1) := by
        rw [pow_succ w (n + 1)]
        field_simp [hw]
      have hw2 : w ^ (n + 2) = w ^ 2 * w ^ n := by ring
      linear_combination
        (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval ((w + w⁻¹) / 2) * hw1 -
          (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval ((w + w⁻¹) / 2) * hw2
    rw [heq_rhs, ← ih1, ← ih0, Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ (n + 1),
      pow_succ' (w ^ 2) (n + 1)]
    ring

/-- Pointwise complex evaluation of the `s = 0` Joukowsky lift (`w ≠ 0`):
`w ^ N * U_N((w + w⁻¹) / 2) = ∑ j ∈ range (N + 1), (w ^ 2) ^ j`. -/
theorem eval_sq_chebyshevDerivJoukowsky_zero (N : ℕ) {w : ℂ} (hw : w ≠ 0) :
    w ^ N * (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval ((w + w⁻¹) / 2) =
      ∑ j ∈ Finset.range (N + 1), (w ^ 2) ^ j := by
  have h := eval_sq_chebyshevDerivJoukowsky (Nat.zero_le N) hw
  simp only [Nat.sub_zero, Function.iterate_zero_apply] at h
  rw [← h, chebyshevDerivJoukowsky_zero N, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Closed-form polynomial expansion for the `s = 1` Joukowsky lift (`1 ≤ N`):
`chebyshevDerivJoukowsky N 1 =
  2 * ∑ j ∈ range N, C ((j + 1) * (N - j)) * X ^ j`. -/
theorem chebyshevDerivJoukowsky_one {N : ℕ} (hN : 1 ≤ N) :
    chebyshevDerivJoukowsky N 1 =
      2 * ∑ j ∈ Finset.range N, C (((j + 1) * (N - j) : ℕ) : ℝ) * X ^ j := by
  symm
  refine eq_chebyshevDerivJoukowsky_of_eval_sq hN _ fun w hw ↦ ?_
  let _ : Invertible w := invertibleOfNonzero hw
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [Polynomial.Chebyshev.U_one]
  | one =>
    have hU2 : (Polynomial.Chebyshev.U ℝ 2).derivative = 8 * X := by
      rw [Polynomial.Chebyshev.U_two]
      simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add,
        derivative_X_pow, Nat.cast_ofNat, C_ofNat, derivative_one, sub_zero]
      ring
    simp only [Nat.reduceAdd, Function.iterate_one, Nat.cast_ofNat, hU2,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, mul_one,
      eval_mul, eval_ofNat, eval_add, eval_C, eval_X, pow_zero, pow_one]
    field_simp [hw]
    ring
  | more m ih0 _ =>
    have hN2 : 1 + (m + 2) = (1 + m) + 2 := by omega
    rw [hN2]
    have hdiff := iterate_derivative_chebyshevU_add_two_sub ℝ (1 + m) (le_refl 1)
    have hstep : Polynomial.derivative^[1] (Polynomial.Chebyshev.U ℝ ((1 + m + 2 : ℕ) : ℤ)) =
        Polynomial.derivative^[1] (Polynomial.Chebyshev.U ℝ ((1 + m : ℕ) : ℤ)) +
          C (2 * ((1 + m + 2 : ℕ) : ℝ)) * Polynomial.Chebyshev.U ℝ ((1 + m + 1 : ℕ) : ℤ) := by
      rw [Nat.sub_self, Function.iterate_zero_apply] at hdiff
      linear_combination hdiff
    rw [hstep]
    have hsub1 : 1 + m + 2 - 1 = m + 2 := by omega
    have hsub0 : 1 + m - 1 = m := by omega
    rw [hsub1]
    simp only [eval_add, eval_mul, eval_C]
    have hU_eval : w ^ (m + 2) *
          (Polynomial.Chebyshev.U ℝ ((1 + m + 1 : ℕ) : ℤ)).eval ((w + w⁻¹) / 2) =
        ∑ j ∈ Finset.range (1 + m + 2), (w ^ 2) ^ j := by
      have hm_eq : 1 + m + 1 = m + 2 := by omega
      have hm_eq2 : 1 + m + 2 = m + 2 + 1 := by omega
      have h0 := aeval_sq_chebyshevDerivJoukowsky (A := ℝ) (Nat.zero_le (m + 2)) w
      have hinv : ⅟w = w⁻¹ := invOf_eq_inv w
      have harg : (2⁻¹ : ℝ) • (w + ⅟w) = (w + w⁻¹) / 2 := by
        rw [hinv, smul_eq_mul]; ring
      rw [Nat.sub_zero, Function.iterate_zero_apply, aeval_real_eq_eval, aeval_real_eq_eval,
        harg, chebyshevDerivJoukowsky_zero (m + 2), eval_finsetSum] at h0
      rw [hm_eq, hm_eq2, ← h0]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hih0' : w ^ (m + 2) *
          (Polynomial.derivative^[1] (Polynomial.Chebyshev.U ℝ ((1 + m : ℕ) : ℤ))).eval
            ((w + w⁻¹) / 2) =
        w ^ 2 * ((2 * ∑ j ∈ Finset.range (1 + m),
          C (((j + 1) * (1 + m - j) : ℕ) : ℝ) * X ^ j).eval (w ^ 2)) := by
      rw [hsub0] at ih0
      have hw_pow : w ^ (m + 2) = w ^ 2 * w ^ m := by ring
      rw [hw_pow, mul_assoc, ← ih0]
    have hrhs_split : w ^ (m + 2) *
          ((Polynomial.derivative^[1] (Polynomial.Chebyshev.U ℝ ((1 + m : ℕ) : ℤ))).eval
              ((w + w⁻¹) / 2) +
            2 * ((1 + m + 2 : ℕ) : ℝ) *
              (Polynomial.Chebyshev.U ℝ ((1 + m + 1 : ℕ) : ℤ)).eval ((w + w⁻¹) / 2)) =
        w ^ 2 * ((2 * ∑ j ∈ Finset.range (1 + m),
          C (((j + 1) * (1 + m - j) : ℕ) : ℝ) * X ^ j).eval (w ^ 2)) +
          2 * ((1 + m + 2 : ℕ) : ℝ) * ∑ j ∈ Finset.range (1 + m + 2), (w ^ 2) ^ j := by
      rw [mul_add, hih0', ← mul_assoc, mul_comm (w ^ (m + 2)), mul_assoc, hU_eval]
    rw [hrhs_split]
    simp only [eval_mul, eval_ofNat, eval_finsetSum, eval_C, eval_pow, eval_X]
    set z := w ^ 2
    have h1m2 : 1 + m + 2 = (1 + m + 1) + 1 := by omega
    conv_lhs => rw [h1m2, Finset.sum_range_succ, Finset.sum_range_succ']
    conv in (∑ j ∈ Finset.range (1 + m + 2), z ^ j) =>
      rw [h1m2, Finset.sum_range_succ, Finset.sum_range_succ']
    have htop : 1 + m + 1 + 1 - (1 + m + 1) = 1 := by omega
    rw [htop]
    simp only [zero_add, one_mul, mul_one, Nat.sub_zero, pow_zero]
    rw [← mul_assoc (z : ℝ), mul_comm z 2, mul_assoc (2 : ℝ) z, Finset.mul_sum]
    have hsum_id : ∑ k ∈ Finset.range (1 + m),
          (((k + 1 + 1) * (1 + m + 1 + 1 - (k + 1)) : ℕ) : ℝ) * z ^ (k + 1) =
        (∑ k ∈ Finset.range (1 + m), z * ((((k + 1) * (1 + m - k) : ℕ) : ℝ) * z ^ k)) +
          ((1 + m + 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (1 + m), z ^ (k + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hs_a : 1 + m + 1 + 1 - (k + 1) = (1 + m - k) + 1 := by omega
      have hz_p : z ^ (k + 1) = z * z ^ k := pow_succ' z k
      rw [hs_a, hz_p]
      have hsub_cast : ((1 + m - k : ℕ) : ℝ) = 1 + (m : ℝ) - (k : ℝ) := by
        have hle : k ≤ 1 + m := by omega
        rw [Nat.cast_sub hle]; push_cast; ring
      push_cast
      rw [hsub_cast]
      ring
    rw [hsum_id]
    have hcast_eq : ((1 + m + 1 + 1 : ℕ) : ℝ) = ((1 + m + 2 : ℕ) : ℝ) := rfl
    rw [hcast_eq]
    ring

/-- Pointwise complex evaluation of the `s = 1` Joukowsky lift (`1 ≤ N`, `w ≠ 0`):
`w ^ (N - 1) * U_N'((w + w⁻¹) / 2) = 2 * ∑ j ∈ range N, (j + 1) * (N - j) * (w ^ 2) ^ j`. -/
theorem eval_sq_chebyshevDerivJoukowsky_one {N : ℕ} (hN : 1 ≤ N) {w : ℂ} (hw : w ≠ 0) :
    w ^ (N - 1) * (Polynomial.Chebyshev.U ℂ (N : ℤ)).derivative.eval ((w + w⁻¹) / 2) =
      2 * ∑ j ∈ Finset.range N, (((j + 1) * (N - j) : ℕ) : ℂ) * (w ^ 2) ^ j := by
  have h := eval_sq_chebyshevDerivJoukowsky hN hw
  simp only [Function.iterate_one] at h
  rw [← h, chebyshevDerivJoukowsky_one hN]
  simp only [map_mul, map_ofNat, map_sum, aeval_C, aeval_X, map_pow, Complex.coe_algebraMap]
  congr 1

end Papers.arxiv_2602_19132
