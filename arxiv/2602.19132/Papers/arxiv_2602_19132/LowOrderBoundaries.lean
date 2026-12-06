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

public import Papers.arxiv_2602_19132.S2EndpointAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Low-Order Boundary Slices ($s = 1$) and Case $s = 2$ Cramer Curve

This module formalizes the Section 5 $s = 1$ boundary analysis and the $s = 2$ Cramer boundary
curve (`main.tex` lines 511–548) of Dmitrishin, Gray, and Stokolos, *Reciprocal Polynomials with
Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of the Second Kind*
(`arXiv:2602.19132v1`), in Lean with standard axioms:

1. **Case $s = 1$ (`main.tex` lines 513–530)**: emptiness of `boundarySetTau N 1 τ` for all
   `τ ∈ (0, π)`, exact singleton descriptions of `boundarySetZero N 1` and `boundarySetPi N 1`
   (parity-dependent at `-1`), and the full unit-circle coefficient locus `unitCircleCoeffSet N 1`.
2. **Case $s = 2$ Cramer curve (`main.tex` lines 531–548)**: exact equivalence of the $(S, C)$
   critical-point system with the Cramer curve `s2Curve N t` for `t ∈ (0, π)`, proof that
   `s2Curve N τ ∈ boundarySetTau N 2 τ` for all `2 ≤ N` and `τ ∈ (0, π)`, and the full union
   equality $\bigcup_{\tau \in (0,\pi)} U_\tau = \mathrm{s2Curve}(N, \cdot)'' (0, \pi)$.

## Main declarations

* `Papers.arxiv_2602_19132.boundarySetTau_one_eq_empty`,
  `Papers.arxiv_2602_19132.mem_boundarySetZero_one_iff`,
  `Papers.arxiv_2602_19132.mem_boundarySetPi_one_iff_even`,
  `Papers.arxiv_2602_19132.mem_boundarySetPi_one_iff_odd`,
  `Papers.arxiv_2602_19132.mem_unitCircleCoeffSet_one_iff`
* `Papers.arxiv_2602_19132.s2CurveDenom`, `Papers.arxiv_2602_19132.s2CurveGamma1`,
  `Papers.arxiv_2602_19132.s2CurveGamma2`, `Papers.arxiv_2602_19132.s2Curve`,
  `Papers.arxiv_2602_19132.s2CurveDenom_pos`,
  `Papers.arxiv_2602_19132.trigSinSum_and_trigCosSum_two_eq_zero_iff`,
  `Papers.arxiv_2602_19132.allRootsOnUnitCircle_coeffSpacePoly_s2Curve`,
  `Papers.arxiv_2602_19132.s2Curve_mem_boundarySetTau`,
  `Papers.arxiv_2602_19132.mem_boundarySetTau_two_iff`,
  `Papers.arxiv_2602_19132.iUnion_boundarySetTau_two_eq_image_s2Curve`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v1`), Section 5 (lines 511–548):
  - $s = 1$ boundary analysis (lines 513–530): `boundarySetTau_one_eq_empty`,
    `mem_boundarySetZero_one_iff`, `mem_boundarySetPi_one_iff_even`,
    `mem_boundarySetPi_one_iff_odd`, `mem_unitCircleCoeffSet_one_iff`.
  - $s = 2$ Cramer curve (lines 531–548): `s2CurveDenom`, `s2CurveGamma1`, `s2CurveGamma2`,
    `s2Curve`, `trigSinSum_and_trigCosSum_two_eq_zero_iff`,
    `allRootsOnUnitCircle_coeffSpacePoly_s2Curve`, `s2Curve_mem_boundarySetTau`,
    `mem_boundarySetTau_two_iff`, `iUnion_boundarySetTau_two_eq_image_s2Curve`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

/-! ### Section 1: Trigonometric Inequality Helpers -/

private lemma abs_cos_lt_one_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    |Real.cos t| < 1 := by
  have hlt : Real.cos t < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have hgt : -1 < Real.cos t := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht.2
  exact abs_lt.mpr ⟨hgt, hlt⟩

private lemma abs_sin_nat_mul_lt {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    |Real.sin ((n : ℝ) * t)| < (n : ℝ) * Real.sin t := by
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hcos_lt : |Real.cos t| < 1 := abs_cos_lt_one_of_mem_Ioo ht
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h2 | hm2
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [show ((1 + 1 : ℕ) : ℝ) * t = 2 * t by push_cast; ring, Real.sin_two_mul,
        abs_mul, abs_mul, abs_two, abs_of_pos hsin_pos]
      push_cast
      nlinarith
    · have hm_ge : 2 ≤ m := by omega
      have ihm := ih hm_ge
      rw [show ((m + 1 : ℕ) : ℝ) * t = (m : ℝ) * t + t by push_cast; ring, Real.sin_add]
      have htri : |Real.sin ((m : ℝ) * t) * Real.cos t + Real.cos ((m : ℝ) * t) * Real.sin t| ≤
          |Real.sin ((m : ℝ) * t)| * |Real.cos t| + |Real.cos ((m : ℝ) * t)| * |Real.sin t| := by
        simpa [abs_mul] using
          abs_add_le (Real.sin ((m : ℝ) * t) * Real.cos t) (Real.cos ((m : ℝ) * t) * Real.sin t)
      have h1 : |Real.sin ((m : ℝ) * t)| * |Real.cos t| < (m : ℝ) * Real.sin t * 1 :=
        mul_lt_mul' ihm.le hcos_lt (abs_nonneg _) (by positivity)
      have h2 : |Real.cos ((m : ℝ) * t)| * |Real.sin t| ≤ 1 * Real.sin t := by
        rw [abs_of_pos hsin_pos]
        exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le
      push_cast
      linarith

private lemma nat_mul_sin_sub_sin_pos {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    0 < (n : ℝ) * Real.sin t - Real.sin ((n : ℝ) * t) := by
  have hlt := abs_sin_nat_mul_lt hn ht
  linarith [(abs_lt.mp hlt).2]

/-! ### Section 2: Case $s = 1$ Boundary Slices and Coefficient Locus -/

/-- Exact evaluation of `trigSinSum N 1 (coeffExt 1 ![γ₁]) t` for `1 ≤ N`. -/
theorem trigSinSum_one_eq (N : ℕ) (γ₁ t : ℝ) :
    trigSinSum N 1 (coeffExt 1 ![γ₁]) t =
      Real.sin ((((N + 2 : ℕ) : ℝ) / 2) * t) - γ₁ * Real.sin (((N : ℝ) / 2) * t) := by
  rw [trigSinSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, pow_one, coeffExt_zero, Nat.cast_zero, sub_zero,
    coeffExt_succ (s := 1) ![γ₁] ⟨0, by decide⟩, Fin.zero_eta, Matrix.cons_val_zero,
    Nat.cast_one, neg_one_mul]
  rw [show (((N + 1 + 1 : ℕ) : ℝ) / 2) = ((N + 2 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (((N + 2 : ℕ) : ℝ) / 2 - 1) = (N : ℝ) / 2 by push_cast; ring]
  ring

/-- Exact evaluation of `trigCosSum N 1 (coeffExt 1 ![γ₁]) t`. -/
theorem trigCosSum_one_eq (N : ℕ) (γ₁ t : ℝ) :
    trigCosSum N 1 (coeffExt 1 ![γ₁]) t =
      Real.cos ((((N + 2 : ℕ) : ℝ) / 2) * t) -
        ((N : ℝ) / ((N + 2 : ℕ) : ℝ)) * γ₁ * Real.cos (((N : ℝ) / 2) * t) := by
  rw [trigCosSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, pow_one, coeffExt_zero, Nat.cast_zero, mul_zero, sub_zero,
    coeffExt_succ (s := 1) ![γ₁] ⟨0, by decide⟩, Fin.zero_eta, Matrix.cons_val_zero,
    Nat.cast_one, mul_one, neg_one_mul]
  have hden : ((N + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_self hden, one_mul,
    show (((N + 1 + 1 : ℕ) : ℝ) / 2) = ((N + 2 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (((N + 2 : ℕ) : ℝ) / 2 - 1) = (N : ℝ) / 2 by push_cast; ring,
    show (((N + 1 + 1 : ℕ) : ℝ) - 2) / ((N + 1 + 1 : ℕ) : ℝ) =
      (N : ℝ) / ((N + 2 : ℕ) : ℝ) by push_cast; ring]
  ring

/-- For `1 ≤ N` and `τ ∈ (0, π)`, eliminating $\gamma_1$ from `S(τ) = C(τ) = 0` yields
$(N + 1)\sin\tau - \sin((N + 1)\tau) = 0$, which has no solution on $(0, \pi)$; hence
`boundarySetTau N 1 τ = ∅`. -/
theorem boundarySetTau_one_eq_empty {N : ℕ} (hN : 1 ≤ N) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 Real.pi) :
    boundarySetTau N 1 τ = ∅ := by
  ext γ
  simp only [Set.mem_empty_iff_false, iff_false, mem_boundarySetTau_iff]
  rintro ⟨hS, hC, _⟩
  have hγ : coeffExt 1 γ = coeffExt 1 ![γ 0] := by
    congr 1; ext i; fin_cases i; rfl
  rw [hγ, trigSinSum_one_eq] at hS
  rw [hγ, trigCosSum_one_eq] at hC
  let u : ℝ := (((N + 2 : ℕ) : ℝ) / 2) * τ
  let v : ℝ := ((N : ℝ) / 2) * τ
  have hN2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hC' : ((N + 2 : ℕ) : ℝ) * Real.cos u - (N : ℝ) * γ 0 * Real.cos v = 0 := by
    have hmul := congrArg (((N + 2 : ℕ) : ℝ) * ·) hC
    rw [mul_zero] at hmul
    have heq : ((N + 2 : ℕ) : ℝ) * (Real.cos u - (N : ℝ) / ((N + 2 : ℕ) : ℝ) * γ 0 * Real.cos v) =
        ((N + 2 : ℕ) : ℝ) * Real.cos u - (N : ℝ) * γ 0 * Real.cos v := by
      field_simp [hN2]
    linarith
  have hcomb : ((N + 1 : ℕ) : ℝ) * Real.sin (u - v) - Real.sin (u + v) = 0 := by
    rw [Real.sin_sub, Real.sin_add]
    have hl := (by linear_combination (N : ℝ) * Real.cos v * hS - Real.sin v * hC' :
      (N : ℝ) * Real.cos v * (Real.sin u - γ 0 * Real.sin v) -
        Real.sin v * (((N + 2 : ℕ) : ℝ) * Real.cos u - (N : ℝ) * γ 0 * Real.cos v) = 0)
    push_cast at hl ⊢
    linear_combination hl
  have huv_sub : u - v = τ := by dsimp only [u, v]; push_cast; ring
  have huv_add : u + v = ((N + 1 : ℕ) : ℝ) * τ := by dsimp only [u, v]; push_cast; ring
  rw [huv_sub, huv_add] at hcomb
  have hpos := nat_mul_sin_sub_sin_pos (by omega : 2 ≤ N + 1) hτ
  linarith

/-- Bridge between `coeffSpacePoly N 1 γ` and `quadrinomialQ (N + 2) (-(γ 0))`. -/
theorem coeffSpacePoly_one_eq_quadrinomialQ (N : ℕ) (γ : Fin 1 → ℝ) :
    coeffSpacePoly N 1 γ = quadrinomialQ (N + 2) (-(γ 0)) := by
  rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly,
    quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly, antisymmetricReciprocalPoly_def,
    antisymmetricReciprocalPoly_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have hj1 : j = 1 := by omega
    subst hj1
    have h0 : coeffExt 1 γ 1 = γ ⟨0, by decide⟩ := coeffExt_succ 1 γ ⟨0, by decide⟩
    simp [h0]

/-- Complete characterization of `unitCircleCoeffSet N 1` (`1 ≤ N`):
$\mathcal{U}_{N,1} = \{\gamma : -1 \le \gamma_1 \le \frac{N + 2}{N}\}$ ($N$ odd) or
$\{\gamma : |\gamma_1| \le \frac{N + 2}{N}\}$ ($N$ even). -/
theorem mem_unitCircleCoeffSet_one_iff {N : ℕ} (hN : 1 ≤ N) (γ : Fin 1 → ℝ) :
    γ ∈ unitCircleCoeffSet N 1 ↔
      (if Even N then -(((N + 2 : ℕ) : ℝ) / (N : ℝ)) else (-1 : ℝ)) ≤ γ 0 ∧
        γ 0 ≤ ((N + 2 : ℕ) : ℝ) / (N : ℝ) := by
  rw [mem_unitCircleCoeffSet_iff, coeffSpacePoly_one_eq_quadrinomialQ,
    allRootsOnUnitCircle_quadrinomialQ_iff (by omega : 3 ≤ N + 2) (-(γ 0))]
  have hsub : N + 2 - 2 = N := rfl
  have hpar : Odd (N + 2) ↔ ¬ Even N := by
    rw [Nat.not_even_iff_odd]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
  rw [hsub]
  by_cases heven : Even N
  · have hnodd : ¬ Odd (N + 2) := fun h ↦ (hpar.mp h) heven
    simp only [heven, ↓reduceIte, hnodd]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · have hodd : Odd (N + 2) := hpar.mpr heven
    simp only [heven, ↓reduceIte, hodd]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Exact singleton characterization of `boundarySetZero N 1` (`1 ≤ N`):
$U_0 = \{\gamma_1 = \frac{N + 2}{N}\}$. -/
theorem mem_boundarySetZero_one_iff {N : ℕ} (hN : 1 ≤ N) (γ : Fin 1 → ℝ) :
    γ ∈ boundarySetZero N 1 ↔ γ 0 = ((N + 2 : ℕ) : ℝ) / (N : ℝ) := by
  rw [mem_boundarySetZero_iff_sum hN, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pow_one, mul_one, neg_one_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : -((N + 1 + 1 : ℕ) : ℝ) - -((N + 1 + 1 - 2 : ℕ) : ℝ) * γ 0 = 0 ↔
      γ 0 = ((N + 2 : ℕ) : ℝ) / (N : ℝ) := by
    rw [show N + 1 + 1 = N + 2 by omega, show N + 2 - 2 = N from rfl]
    constructor <;> intro h
    · exact eq_div_of_mul_eq hN0 (by linarith)
    · rw [h]; field_simp [hN0]; ring
  rw [hlin]
  constructor
  · exact fun h ↦ h.1
  · intro h
    refine ⟨h, ?_⟩
    rw [← mem_unitCircleCoeffSet_iff, mem_unitCircleCoeffSet_one_iff hN]
    have hge : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hN)]
      push_cast; linarith
    refine ⟨?_, h.le⟩
    split_ifs <;> linarith

/-- Exact singleton characterization of `boundarySetPi N 1` for `2 ≤ N` and `Even N`
(equivalently `Odd (N - 1)`): $U_\pi = \{\gamma_1 = -\frac{N + 2}{N}\}$. -/
theorem mem_boundarySetPi_one_iff_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N) (γ : Fin 1 → ℝ) :
    γ ∈ boundarySetPi N 1 ↔ γ 0 = -(((N + 2 : ℕ) : ℝ) / (N : ℝ)) := by
  have hodd : Odd (N - 1) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
  rw [mem_boundarySetPi_iff_odd (by omega) hodd, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, mul_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : ((N + 1 + 1 : ℕ) : ℝ) + ((N + 1 + 1 - 2 : ℕ) : ℝ) * γ 0 = 0 ↔
      γ 0 = -(((N + 2 : ℕ) : ℝ) / (N : ℝ)) := by
    rw [show N + 1 + 1 = N + 2 by omega, show N + 2 - 2 = N from rfl]
    constructor <;> intro h
    · rw [← neg_div]
      exact eq_div_of_mul_eq hN0 (by linarith)
    · rw [h, mul_neg, mul_div_cancel₀ _ hN0]; ring
  rw [hlin]
  constructor
  · exact fun h ↦ h.1
  · intro h
    refine ⟨h, ?_⟩
    rw [← mem_unitCircleCoeffSet_iff, mem_unitCircleCoeffSet_one_iff (by omega)]
    simp only [heven, ↓reduceIte]
    have hpos : 0 ≤ ((N + 2 : ℕ) : ℝ) / (N : ℝ) := by positivity
    exact ⟨h.ge, by linarith⟩

/-- Exact singleton characterization of `boundarySetPi N 1` for `1 ≤ N` and `Odd N`
(equivalently `Even (N - 1)`): $U_\pi = \{\gamma_1 = -1\}$. -/
theorem mem_boundarySetPi_one_iff_odd {N : ℕ} (hN : 1 ≤ N) (hodd : Odd N) (γ : Fin 1 → ℝ) :
    γ ∈ boundarySetPi N 1 ↔ γ 0 = -1 := by
  have heven : Even (N - 1) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by omega⟩
  rw [mem_boundarySetPi_iff_even hN heven, Fin.sum_univ_one]
  have hlin : 1 + γ 0 = 0 ↔ γ 0 = -1 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlin]
  constructor
  · exact fun h ↦ h.1
  · intro h
    refine ⟨h, ?_⟩
    rw [← mem_unitCircleCoeffSet_iff, mem_unitCircleCoeffSet_one_iff hN]
    have hne : ¬ Even N := Nat.not_even_iff_odd.mpr hodd
    have hge : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hN)]
      push_cast; linarith
    simp only [hne, ↓reduceIte]
    exact ⟨h.ge, by linarith⟩

/-! ### Section 2: Case $s = 2$ Cramer Curve and Boundary Slices -/

/-- The Cramer denominator $N\sin t - \sin(Nt)$ for the $s = 2$ critical-point system. -/
@[expose] def s2CurveDenom (N : ℕ) (t : ℝ) : ℝ :=
  (N : ℝ) * Real.sin t - Real.sin ((N : ℝ) * t)

/-- Definitional unfolding of `s2CurveDenom`. -/
theorem s2CurveDenom_def (N : ℕ) (t : ℝ) :
    s2CurveDenom N t = (N : ℝ) * Real.sin t - Real.sin ((N : ℝ) * t) := rfl

/-- First coordinate $\gamma_1(t)$ of the $s = 2$ boundary curve:
$\frac{(N + 1)\sin(2t) - 2\sin((N + 1)t)}{N\sin t - \sin(Nt)}$. -/
@[expose] def s2CurveGamma1 (N : ℕ) (t : ℝ) : ℝ :=
  (((N + 1 : ℕ) : ℝ) * Real.sin (2 * t) - 2 * Real.sin (((N + 1 : ℕ) : ℝ) * t)) /
    s2CurveDenom N t

/-- Definitional unfolding of `s2CurveGamma1`. -/
theorem s2CurveGamma1_def (N : ℕ) (t : ℝ) :
    s2CurveGamma1 N t =
      (((N + 1 : ℕ) : ℝ) * Real.sin (2 * t) - 2 * Real.sin (((N + 1 : ℕ) : ℝ) * t)) /
        s2CurveDenom N t := rfl

/-- Second coordinate $\gamma_2(t)$ of the $s = 2$ boundary curve:
$\frac{(N + 2)\sin t - \sin((N + 2)t)}{N\sin t - \sin(Nt)}$. -/
@[expose] def s2CurveGamma2 (N : ℕ) (t : ℝ) : ℝ :=
  (((N + 2 : ℕ) : ℝ) * Real.sin t - Real.sin (((N + 2 : ℕ) : ℝ) * t)) /
    s2CurveDenom N t

/-- Definitional unfolding of `s2CurveGamma2`. -/
theorem s2CurveGamma2_def (N : ℕ) (t : ℝ) :
    s2CurveGamma2 N t =
      (((N + 2 : ℕ) : ℝ) * Real.sin t - Real.sin (((N + 2 : ℕ) : ℝ) * t)) /
        s2CurveDenom N t := rfl

/-- The parameterized $s = 2$ Cramer boundary curve $t \mapsto (\gamma_1(t), \gamma_2(t)) \in
\mathbb{R}^2$. -/
@[expose] def s2Curve (N : ℕ) (t : ℝ) : Fin 2 → ℝ :=
  ![s2CurveGamma1 N t, s2CurveGamma2 N t]

/-- Definitional unfolding of `s2Curve`. -/
theorem s2Curve_def (N : ℕ) (t : ℝ) :
    s2Curve N t = ![s2CurveGamma1 N t, s2CurveGamma2 N t] := rfl

/-- Strictly positive Cramer denominator $N\sin t - \sin(Nt) > 0$ for `2 ≤ N` and `t ∈ (0, π)`. -/
theorem s2CurveDenom_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    0 < s2CurveDenom N t :=
  nat_mul_sin_sub_sin_pos hN ht

/-- Exact expansion of `(N + 3) * trigCosSum N 2 (coeffExt 2 ![γ₁, γ₂]) t` for `1 ≤ N`. -/
theorem mul_trigCosSum_two_eq {N : ℕ} (hN : 1 ≤ N) (γ₁ γ₂ t : ℝ) :
    ((N + 3 : ℕ) : ℝ) * trigCosSum N 2 (coeffExt 2 ![γ₁, γ₂]) t =
      ((N + 3 : ℕ) : ℝ) * Real.cos ((((N + 3 : ℕ) : ℝ) / 2) * t) -
        ((N + 1 : ℕ) : ℝ) * γ₁ * Real.cos ((((N + 1 : ℕ) : ℝ) / 2) * t) +
        ((N - 1 : ℕ) : ℝ) * γ₂ * Real.cos ((((N - 1 : ℕ) : ℝ) / 2) * t) := by
  rw [trigCosSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : coeffExt 2 ![γ₁, γ₂] 0 = 1 := rfl
  have h1 : coeffExt 2 ![γ₁, γ₂] 1 = γ₁ := rfl
  have h2 : coeffExt 2 ![γ₁, γ₂] 2 = γ₂ := rfl
  rw [h0, h1, h2]
  simp only [pow_zero, pow_one, neg_one_sq, one_mul, mul_one, neg_one_mul, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, mul_zero, sub_zero]
  have hden : ((N + 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_self hden, one_mul,
    show (((N + 2 + 1 : ℕ) : ℝ) / 2) = ((N + 3 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (((N + 3 : ℕ) : ℝ) / 2 - 1) = ((N + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (((N + 3 : ℕ) : ℝ) / 2 - 2) = ((N - 1 : ℕ) : ℝ) / 2 by
      rw [Nat.cast_sub hN]; push_cast; ring]
  have h1' : (((N + 2 + 1 : ℕ) : ℝ) - 2) / ((N + 2 + 1 : ℕ) : ℝ) =
      ((N + 1 : ℕ) : ℝ) / ((N + 3 : ℕ) : ℝ) := by
    push_cast; ring
  have h2' : (((N + 2 + 1 : ℕ) : ℝ) - 2 * 2) / ((N + 2 + 1 : ℕ) : ℝ) =
      ((N - 1 : ℕ) : ℝ) / ((N + 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN]; push_cast; ring
  rw [h1', h2']
  have hN3 : ((N + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hN3]
  ring

private lemma s2_cramer_system_identities {N : ℕ} (hN : 1 ≤ N) (γ₁ γ₂ t : ℝ) :
    let a : ℝ := (((N + 3 : ℕ) : ℝ) / 2) * t
    let b : ℝ := (((N + 1 : ℕ) : ℝ) / 2) * t
    let c : ℝ := (((N - 1 : ℕ) : ℝ) / 2) * t
    let u₁ : ℝ := Real.sin a - γ₁ * Real.sin b + γ₂ * Real.sin c
    let u₂ : ℝ := ((N + 3 : ℕ) : ℝ) * Real.cos a - ((N + 1 : ℕ) : ℝ) * γ₁ * Real.cos b +
      ((N - 1 : ℕ) : ℝ) * γ₂ * Real.cos c
    (-((N - 1 : ℕ) : ℝ) * Real.cos c * u₁ + Real.sin c * u₂ =
        s2CurveDenom N t * γ₁ -
          (((N + 1 : ℕ) : ℝ) * Real.sin (2 * t) - 2 * Real.sin (((N + 1 : ℕ) : ℝ) * t))) ∧
      (-((N + 1 : ℕ) : ℝ) * Real.cos b * u₁ + Real.sin b * u₂ =
        s2CurveDenom N t * γ₂ -
          (((N + 2 : ℕ) : ℝ) * Real.sin t - Real.sin (((N + 2 : ℕ) : ℝ) * t))) ∧
      ((N : ℝ) * Real.sin t - Real.sin ((N : ℝ) * t) =
        ((N - 1 : ℕ) : ℝ) * Real.sin b * Real.cos c -
          ((N + 1 : ℕ) : ℝ) * Real.sin c * Real.cos b) := by
  intro a b c u₁ u₂
  have hab : a - b = t := by dsimp only [a, b]; push_cast; ring
  have hbc : b - c = t := by dsimp only [b, c]; rw [Nat.cast_sub hN]; push_cast; ring
  have hac : a - c = 2 * t := by dsimp only [a, c]; rw [Nat.cast_sub hN]; push_cast; ring
  have hapc : a + c = ((N + 1 : ℕ) : ℝ) * t := by
    dsimp only [a, c]; rw [Nat.cast_sub hN]; push_cast; ring
  have hapb : a + b = ((N + 2 : ℕ) : ℝ) * t := by dsimp only [a, b]; push_cast; ring
  have hbpc : b + c = (N : ℝ) * t := by
    dsimp only [b, c]; rw [Nat.cast_sub hN]; push_cast; ring
  have hden : (N : ℝ) * Real.sin t - Real.sin ((N : ℝ) * t) =
      ((N - 1 : ℕ) : ℝ) * Real.sin b * Real.cos c -
        ((N + 1 : ℕ) : ℝ) * Real.sin c * Real.cos b := by
    have hs1 : Real.sin t = Real.sin (b - c) := by rw [hbc]
    have hs2 : Real.sin ((N : ℝ) * t) = Real.sin (b + c) := by rw [hbpc]
    rw [hs1, hs2, Real.sin_sub, Real.sin_add, Nat.cast_sub hN]
    push_cast; ring
  have hnum1 : ((N + 1 : ℕ) : ℝ) * Real.sin (2 * t) - 2 * Real.sin (((N + 1 : ℕ) : ℝ) * t) =
      ((N - 1 : ℕ) : ℝ) * Real.sin a * Real.cos c -
        ((N + 3 : ℕ) : ℝ) * Real.cos a * Real.sin c := by
    have hs1 : Real.sin (2 * t) = Real.sin (a - c) := by rw [hac]
    have hs2 : Real.sin (((N + 1 : ℕ) : ℝ) * t) = Real.sin (a + c) := by rw [hapc]
    rw [hs1, hs2, Real.sin_sub, Real.sin_add, Nat.cast_sub hN]
    push_cast; ring
  have hnum2 : ((N + 2 : ℕ) : ℝ) * Real.sin t - Real.sin (((N + 2 : ℕ) : ℝ) * t) =
      ((N + 1 : ℕ) : ℝ) * Real.sin a * Real.cos b -
        ((N + 3 : ℕ) : ℝ) * Real.cos a * Real.sin b := by
    have hs1 : Real.sin t = Real.sin (a - b) := by rw [hab]
    have hs2 : Real.sin (((N + 2 : ℕ) : ℝ) * t) = Real.sin (a + b) := by rw [hapb]
    rw [hs1, hs2, Real.sin_sub, Real.sin_add]
    push_cast; ring
  refine ⟨?_, ?_, hden⟩
  · dsimp only [u₁, u₂, s2CurveDenom]
    rw [hden, hnum1]
    ring
  · dsimp only [u₁, u₂, s2CurveDenom]
    rw [hden, hnum2]
    ring

/-- **Exact Cramer Curve Equivalence for $s = 2$**: for `2 ≤ N` and `t ∈ (0, π)`,
$S(t) = 0$ and $C(t) = 0$ hold if and only if $\gamma_1 = \gamma_1(t)$ and $\gamma_2 = \gamma_2(t)$
on `s2Curve N t`. -/
theorem trigSinSum_and_trigCosSum_two_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) (γ₁ γ₂ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t = 0 ∧
        trigCosSum N 2 (coeffExt 2 ![γ₁, γ₂]) t = 0 ↔
      γ₁ = s2CurveGamma1 N t ∧ γ₂ = s2CurveGamma2 N t := by
  have hden_pos : 0 < s2CurveDenom N t := s2CurveDenom_pos hN ht
  have hden_ne : s2CurveDenom N t ≠ 0 := hden_pos.ne'
  have hN3_ne : ((N + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  obtain ⟨heq1, heq2, hden⟩ := s2_cramer_system_identities (by omega : 1 ≤ N) γ₁ γ₂ t
  rw [trigSinSum_two_eq (by omega : 1 ≤ N)]
  have hC_iff : trigCosSum N 2 (coeffExt 2 ![γ₁, γ₂]) t = 0 ↔
      ((N + 3 : ℕ) : ℝ) * trigCosSum N 2 (coeffExt 2 ![γ₁, γ₂]) t = 0 :=
    ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hN3_ne⟩
  rw [hC_iff, mul_trigCosSum_two_eq (by omega : 1 ≤ N)]
  constructor
  · rintro ⟨hu1, hu2⟩
    rw [hu1, hu2, mul_zero, mul_zero, add_zero] at heq1 heq2
    refine ⟨?_, ?_⟩
    · rw [s2CurveGamma1_def, eq_div_iff hden_ne]; linarith
    · rw [s2CurveGamma2_def, eq_div_iff hden_ne]; linarith
  · rintro ⟨rfl, rfl⟩
    conv_rhs at heq1 => rw [s2CurveGamma1_def, mul_div_cancel₀ _ hden_ne, sub_self]
    conv_rhs at heq2 => rw [s2CurveGamma2_def, mul_div_cancel₀ _ hden_ne, sub_self]
    set u₁ := Real.sin ((((N + 3 : ℕ) : ℝ) / 2) * t) -
      s2CurveGamma1 N t * Real.sin ((((N + 1 : ℕ) : ℝ) / 2) * t) +
      s2CurveGamma2 N t * Real.sin ((((N - 1 : ℕ) : ℝ) / 2) * t)
    set u₂ := ((N + 3 : ℕ) : ℝ) * Real.cos ((((N + 3 : ℕ) : ℝ) / 2) * t) -
      ((N + 1 : ℕ) : ℝ) * s2CurveGamma1 N t * Real.cos ((((N + 1 : ℕ) : ℝ) / 2) * t) +
      ((N - 1 : ℕ) : ℝ) * s2CurveGamma2 N t * Real.cos ((((N - 1 : ℕ) : ℝ) / 2) * t)
    have hmul1 : s2CurveDenom N t * u₁ = 0 := by
      rw [s2CurveDenom_def, hden]
      linear_combination Real.sin ((((N - 1 : ℕ) : ℝ) / 2) * t) * heq2 -
        Real.sin ((((N + 1 : ℕ) : ℝ) / 2) * t) * heq1
    have hmul2 : s2CurveDenom N t * u₂ = 0 := by
      rw [s2CurveDenom_def, hden]
      linear_combination ((N - 1 : ℕ) : ℝ) * Real.cos ((((N - 1 : ℕ) : ℝ) / 2) * t) *
        heq2 - ((N + 1 : ℕ) : ℝ) * Real.cos ((((N + 1 : ℕ) : ℝ) / 2) * t) * heq1
    exact ⟨(mul_eq_zero.mp hmul1).resolve_left hden_ne,
      (mul_eq_zero.mp hmul2).resolve_left hden_ne⟩

private lemma s2CurveGamma2_sub_one {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    s2CurveGamma2 N t - 1 =
      2 * Real.sin t * (1 - Real.cos (((N + 1 : ℕ) : ℝ) * t)) / s2CurveDenom N t := by
  have hden_ne : s2CurveDenom N t ≠ 0 := (s2CurveDenom_pos hN ht).ne'
  rw [s2CurveGamma2_def, div_sub_one hden_ne, s2CurveDenom_def]
  have hdiff : Real.sin (((N + 2 : ℕ) : ℝ) * t) - Real.sin ((N : ℝ) * t) =
      2 * Real.cos (((N + 1 : ℕ) : ℝ) * t) * Real.sin t := by
    have h1 : (((N + 2 : ℕ) : ℝ) * t) = ((N + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
    have h2 : (N : ℝ) * t = ((N + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  congr 1
  calc ((N + 2 : ℕ) : ℝ) * Real.sin t - Real.sin (((N + 2 : ℕ) : ℝ) * t) -
        ((N : ℝ) * Real.sin t - Real.sin ((N : ℝ) * t))
    _ = 2 * Real.sin t - (Real.sin (((N + 2 : ℕ) : ℝ) * t) - Real.sin ((N : ℝ) * t)) := by
        push_cast; ring
    _ = 2 * Real.sin t * (1 - Real.cos (((N + 1 : ℕ) : ℝ) * t)) := by rw [hdiff]; ring

/-- For `2 ≤ N` and `t ∈ (0, π)`, `1 ≤ s2CurveGamma2 N t`. -/
theorem one_le_s2CurveGamma2 {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    1 ≤ s2CurveGamma2 N t := by
  have hsub := s2CurveGamma2_sub_one hN ht
  have hsin : 0 ≤ Real.sin t := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
  have hcos : 0 ≤ 1 - Real.cos (((N + 1 : ℕ) : ℝ) * t) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have hden : 0 ≤ s2CurveDenom N t := (s2CurveDenom_pos hN ht).le
  have hnn : 0 ≤ s2CurveGamma2 N t - 1 := by
    rw [hsub]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hsin) hcos) hden
  linarith

private lemma allRootsOnUnitCircle_s2Curve_of_gamma2_eq_one {N : ℕ} (hN : 2 ≤ N) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 Real.pi) (hg2 : s2CurveGamma2 N τ = 1) :
    AllRootsOnUnitCircle (coeffSpacePoly N 2 (s2Curve N τ)) := by
  have hsub := s2CurveGamma2_sub_one hN hτ
  rw [hg2, sub_self] at hsub
  have hsin_pos : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2
  have hden_ne : s2CurveDenom N τ ≠ 0 := (s2CurveDenom_pos hN hτ).ne'
  have hnum0 : 2 * Real.sin τ * (1 - Real.cos (((N + 1 : ℕ) : ℝ) * τ)) = 0 :=
    (div_eq_zero_iff.mp hsub.symm).resolve_right hden_ne
  have hcos1 : Real.cos (((N + 1 : ℕ) : ℝ) * τ) = 1 := by
    have h1 : 1 - Real.cos (((N + 1 : ℕ) : ℝ) * τ) = 0 :=
      (mul_eq_zero.mp hnum0).resolve_left (by positivity)
    linarith
  have hsin0 : Real.sin (((N + 1 : ℕ) : ℝ) * τ) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq (((N + 1 : ℕ) : ℝ) * τ)
    rw [hcos1, one_pow] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  have hsinN : Real.sin ((N : ℝ) * τ) = -Real.sin τ := by
    have harg : (N : ℝ) * τ = ((N + 1 : ℕ) : ℝ) * τ - τ := by push_cast; ring
    rw [harg, Real.sin_sub, hsin0, hcos1]
    ring
  have hden_eq : s2CurveDenom N τ = ((N + 1 : ℕ) : ℝ) * Real.sin τ := by
    rw [s2CurveDenom_def, hsinN]
    push_cast; ring
  have hg1 : s2CurveGamma1 N τ = 2 * Real.cos τ := by
    rw [s2CurveGamma1_def, hsin0, hden_eq, Real.sin_two_mul]
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hN1, hsin_pos.ne']
    ring
  have hvec : s2Curve N τ = ![2 * Real.cos τ, 1] := by
    ext i; fin_cases i <;> simp [s2Curve_def, hg1, hg2]
  have hfac : coeffSpacePoly N 2 (s2Curve N τ) =
      (Polynomial.X ^ 2 + Polynomial.C (2 * (-Real.cos τ)) * Polynomial.X + 1) *
        (1 - Polynomial.X ^ (N + 1)) := by
    rw [hvec, coeffSpacePoly_two_eq, Polynomial.C_1,
      show (2 * -Real.cos τ : ℝ) = -(2 * Real.cos τ) by ring, Polynomial.C_neg]
    ring
  have hq : AllRootsOnUnitCircle
      (Polynomial.X ^ 2 + Polynomial.C (2 * (-Real.cos τ)) * Polynomial.X + 1) :=
    allRootsOnUnitCircle_quadratic (by simpa [abs_neg] using Real.abs_cos_le_one τ)
  have hpow : AllRootsOnUnitCircle (1 - Polynomial.X ^ (N + 1)) := by
    intro z hz
    rw [map_sub, map_one, map_pow, Polynomial.aeval_X] at hz
    have hzpow : z ^ (N + 1) = 1 := by linear_combination -hz
    have hnorm : ‖z‖ ^ (N + 1) = 1 := by rw [← norm_pow, hzpow, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega : N + 1 ≠ 0)
      rw [one_pow] at this; linarith
    · have := pow_lt_pow_left₀ hgt zero_le_one (by omega : N + 1 ≠ 0)
      rw [one_pow] at this; linarith
  rw [hfac]
  exact hq.mul hpow

private lemma allRootsOnUnitCircle_s2Curve_of_finset_roots {N m : ℕ} {γ₁ γ₂ τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 Real.pi)
    (hP0 : coeffSpacePoly N 2 ![γ₁, γ₂] ≠ 0)
    (hdegP : (coeffSpacePoly N 2 ![γ₁, γ₂]).natDegree = N + 3)
    {mn1 : ℕ}
    (hm1 : 1 ≤ ((coeffSpacePoly N 2 ![γ₁, γ₂]).map (algebraMap ℝ ℂ)).rootMultiplicity 1)
    (hmn1 : mn1 ≤ ((coeffSpacePoly N 2 ![γ₁, γ₂]).map (algebraMap ℝ ℂ)).rootMultiplicity (-1))
    (hSτ : trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) τ = 0)
    {T : Finset (Fin (m - 1))} {r : Fin (m - 1) → ℝ}
    (hr_mem : ∀ i ∈ T, r i ∈ Set.Ioo 0 Real.pi ∧
      trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) (r i) = 0)
    (hr_inj : Set.InjOn r (T : Set (Fin (m - 1))))
    (hr_ne : ∀ i ∈ T, r i ≠ τ)
    (hmult : N + 3 ≤ 1 + mn1 +
      2 * (((coeffSpacePoly N 2 ![γ₁, γ₂]).map (algebraMap ℝ ℂ)).rootMultiplicity
        (Complex.exp (Complex.I * τ)) + T.card)) :
    AllRootsOnUnitCircle (coeffSpacePoly N 2 ![γ₁, γ₂]) := by
  let P := coeffSpacePoly N 2 ![γ₁, γ₂]
  let Pℂ := P.map (algebraMap ℝ ℂ)
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  let R : Finset ℂ := T.image (fun i ↦ f (r i))
  let zτ : ℂ := f τ
  have hzτ_mem : zτ ∈ upperOpenSemicircleRoots P := by
    dsimp only [P, zτ, f]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact (exp_I_mul_mem_upperOpenSemicircleRoots_iff N 2 (coeffExt_zero 2 _) hτ).mpr hSτ
  have hR_sub : R ⊆ upperOpenSemicircleRoots P := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    dsimp only [P, f]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact (exp_I_mul_mem_upperOpenSemicircleRoots_iff N 2 (coeffExt_zero 2 _)
      (hr_mem i hi).1).mpr (hr_mem i hi).2
  have hzτ_not : zτ ∉ R := by
    intro hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, heq⟩
    exact hr_ne i hi (injOn_Ioo_exp_I_mul (hr_mem i hi).1 hτ heq)
  have hU_sub : insert zτ R ⊆ upperOpenSemicircleRoots P :=
    Finset.insert_subset_iff.mpr ⟨hzτ_mem, hR_sub⟩
  have hf_injOn : ∀ i ∈ (T : Set (Fin (m - 1))), ∀ j ∈ (T : Set (Fin (m - 1))),
      f (r i) = f (r j) → i = j := fun i hi j hj heq ↦
    hr_inj hi hj (injOn_Ioo_exp_I_mul (hr_mem i hi).1 (hr_mem j hj).1 heq)
  have hR_card : R.card = T.card := Finset.card_image_of_injOn hf_injOn
  have hR_mult : T.card ≤ ∑ z ∈ R, Pℂ.rootMultiplicity z := by
    calc T.card = ∑ _ ∈ R, (1 : ℕ) := by simp [hR_card]
      _ ≤ ∑ z ∈ R, Pℂ.rootMultiplicity z := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
          dsimp only [Pℂ, P, f]
          rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
          exact one_le_rootMultiplicity_exp_I_mul N 2 (coeffExt_zero 2 _) (hr_mem i hi).2
  have hsum_ins : Pℂ.rootMultiplicity zτ + T.card ≤
      ∑ z ∈ insert zτ R, Pℂ.rootMultiplicity z := by
    rw [Finset.sum_insert hzτ_not]
    exact Nat.add_le_add_left hR_mult _
  dsimp only [Pℂ, P, zτ, f] at hsum_ins
  refine allRootsOnUnitCircle_of_semicircle_mult_le hP0 hm1 hmn1 hU_sub ?_
  dsimp only [zτ, f]
  rw [hdegP]
  omega

/-- **Full Unconditional Unit-Circle Validity on the $s = 2$ Cramer Curve**:
for every `2 ≤ N` and `τ ∈ (0, π)`, all complex zeros of `coeffSpacePoly N 2 (s2Curve N τ)`
lie on the unit circle. -/
theorem allRootsOnUnitCircle_coeffSpacePoly_s2Curve {N : ℕ} (hN : 2 ≤ N) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 Real.pi) :
    AllRootsOnUnitCircle (coeffSpacePoly N 2 (s2Curve N τ)) := by
  by_cases hg2_eq : s2CurveGamma2 N τ = 1
  · exact allRootsOnUnitCircle_s2Curve_of_gamma2_eq_one hN hτ hg2_eq
  have hg2_gt : 1 < s2CurveGamma2 N τ :=
    lt_of_le_of_ne (one_le_s2CurveGamma2 hN hτ) (Ne.symm hg2_eq)
  let γ₁ : ℝ := s2CurveGamma1 N τ
  let γ₂ : ℝ := s2CurveGamma2 N τ
  have hvec : s2Curve N τ = ![γ₁, γ₂] := by
    ext i; fin_cases i <;> rfl
  rw [hvec]
  let P : ℝ[X] := coeffSpacePoly N 2 ![γ₁, γ₂]
  let Pℂ : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := by
    dsimp only [P]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact antisymmetricReciprocalPoly_ne_zero N 2 (coeffExt_zero 2 _)
  have hPC0 : Pℂ ≠ 0 := Polynomial.map_ne_zero hP0
  have hdegP : P.natDegree = N + 3 := by
    dsimp only [P]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact natDegree_antisymmetricReciprocalPoly N 2 (coeffExt_zero 2 _)
  have hm1 : 1 ≤ Pℂ.rootMultiplicity 1 := by
    refine (Polynomial.rootMultiplicity_pos hPC0).mpr ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
      show (1 : ℂ) = algebraMap ℝ ℂ 1 by simp, Polynomial.eval₂_hom]
    dsimp only [P]
    rw [eval_one_coeffSpacePoly, map_zero]
  let mn1 : ℕ := if Odd N then 1 else 0
  have hmn1 : mn1 ≤ Pℂ.rootMultiplicity (-1) := by
    dsimp only [mn1]
    split_ifs with hodd
    · refine (Polynomial.rootMultiplicity_pos hPC0).mpr ?_
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
        show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp, Polynomial.eval₂_hom]
      have hodd' : Odd (N - 2) := by obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
      dsimp only [P]
      rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly,
        eval_neg_one_antisymmetricReciprocalPoly_of_odd hodd', map_zero]
    · exact Nat.zero_le _
  have hSC : trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) τ = 0 ∧
      trigCosSum N 2 (coeffExt 2 ![γ₁, γ₂]) τ = 0 :=
    (trigSinSum_and_trigCosSum_two_eq_zero_iff hN γ₁ γ₂ hτ).mpr ⟨rfl, rfl⟩
  let zτ : ℂ := Complex.exp (Complex.I * τ)
  have hτ_mult : 2 ≤ Pℂ.rootMultiplicity zτ := by
    simpa [Pℂ, P, zτ, coeffSpacePoly_eq_antisymmetricReciprocalPoly] using
      two_le_rootMultiplicity_exp_I_mul N 2 (coeffExt_zero 2 ![γ₁, γ₂]) hSC.1 hSC.2
  by_cases hN4 : N < 4
  · have hτ_mem : zτ ∈ upperOpenSemicircleRoots P := by
      dsimp only [P, zτ]
      rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
      exact (exp_I_mul_mem_upperOpenSemicircleRoots_iff N 2 (coeffExt_zero 2 _) hτ).mpr hSC.1
    have hU_sub : ({zτ} : Finset ℂ) ⊆ upperOpenSemicircleRoots P :=
      Finset.singleton_subset_iff.mpr hτ_mem
    have hmn1_lt4 : N + 3 ≤ 1 + mn1 + 2 * 2 := by
      have hN3 : N = 2 ∨ N = 3 := by omega
      rcases hN3 with rfl | rfl
      · dsimp only [mn1]; simp
      · have hodd3 : Odd 3 := ⟨1, rfl⟩
        dsimp only [mn1]; simp [hodd3]
    have hsum_d : P.natDegree ≤ 1 + mn1 +
        2 * ∑ z ∈ ({zτ} : Finset ℂ), Pℂ.rootMultiplicity z := by
      rw [Finset.sum_singleton, hdegP]
      dsimp only [Pℂ, P, zτ] at hτ_mult ⊢
      omega
    exact allRootsOnUnitCircle_of_semicircle_mult_le hP0 hm1 hmn1 hU_sub hsum_d
  have hNge4 : 4 ≤ N := by omega
  let m : ℕ := N / 2
  have hm_ge2 : 2 ≤ m := by omega
  have hpar_m : mn1 + 2 * m = N := by
    dsimp only [mn1, m]
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hnot : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
      simp only [hnot, ↓reduceIte]; omega
    · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      simp only [hodd, ↓reduceIte]; omega
  let S : ℝ → ℝ := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t
  have hS_cont : Continuous S := continuous_trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂])
  let u : Fin m → ℝ := fun j ↦ 2 * ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)
  have hu_strict : StrictMono u := fun i j hij ↦ by
    dsimp only [u]
    refine div_lt_div_of_pos_right ?_ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))
    have hlt : ((i.val + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_lt_succ hij
    nlinarith [Real.pi_pos]
  have hu_Ioo : ∀ j : Fin m, u j ∈ Set.Ioo 0 Real.pi := fun j ↦ by
    dsimp only [u]
    have hnum_lt : 2 * ((j.val + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      have hj : 2 * (j.val + 1) ≤ N := by omega
      have hjR : ((2 * (j.val + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
      push_cast at hjR ⊢; linarith
    refine ⟨div_pos (mul_pos (mul_pos zero_lt_two (by positivity)) Real.pi_pos) (by positivity),
      ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
    calc 2 * ((j.val + 1 : ℕ) : ℝ) * Real.pi
      _ < ((N + 1 : ℕ) : ℝ) * Real.pi := mul_lt_mul_of_pos_right hnum_lt Real.pi_pos
      _ = Real.pi * ((N + 1 : ℕ) : ℝ) := mul_comm _ _
  have hu_S : ∀ j : Fin m,
      S (u j) = (-1 : ℝ) ^ (j.val + 1) * (1 - γ₂) * Real.sin (u j) := fun j ↦ by
    dsimp only [S]
    rw [trigSinSum_two_eq (by omega : 1 ≤ N)]
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have ha1 : (((N + 1 : ℕ) : ℝ) / 2) * u j = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp only [u]; field_simp [hN1]
    have ha3 : (((N + 3 : ℕ) : ℝ) / 2) * u j = ((j.val + 1 : ℕ) : ℝ) * Real.pi + u j := by
      have hsplit : (((N + 3 : ℕ) : ℝ) / 2) = (((N + 1 : ℕ) : ℝ) / 2) + 1 := by
        push_cast; ring
      rw [hsplit, add_mul, ha1, one_mul]
    have ha0 : (((N - 1 : ℕ) : ℝ) / 2) * u j = ((j.val + 1 : ℕ) : ℝ) * Real.pi - u j := by
      have hsplit : (((N - 1 : ℕ) : ℝ) / 2) = (((N + 1 : ℕ) : ℝ) / 2) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
      rw [hsplit, sub_mul, ha1, one_mul]
    rw [ha3, ha1, ha0, Real.sin_add, Real.sin_sub, Real.sin_nat_mul_pi,
      Real.cos_nat_mul_pi]
    ring
  have hu_sign : ∀ j : Fin m, 0 < (-1 : ℝ) ^ j.val * S (u j) := fun j ↦ by
    rw [hu_S j]
    have hsq : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
      rw [← pow_add, ← two_mul, (even_two_mul j.val).neg_one_pow]
    have hcalc : (-1 : ℝ) ^ j.val * ((-1 : ℝ) ^ (j.val + 1) * (1 - γ₂) * Real.sin (u j)) =
        (γ₂ - 1) * Real.sin (u j) := by
      rw [pow_succ]
      calc (-1 : ℝ) ^ j.val * (((-1 : ℝ) ^ j.val * -1) * (1 - γ₂) * Real.sin (u j))
        _ = ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) * ((γ₂ - 1) * Real.sin (u j)) := by ring
        _ = (γ₂ - 1) * Real.sin (u j) := by rw [hsq, one_mul]
    rw [hcalc]
    have hsin_pos : 0 < Real.sin (u j) :=
      Real.sin_pos_of_pos_of_lt_pi (hu_Ioo j).1 (hu_Ioo j).2
    exact mul_pos (sub_pos.mpr hg2_gt) hsin_pos
  have hu_ne_tau : ∀ j : Fin m, τ ≠ u j := fun j heq ↦ by
    have h1 := hu_sign j
    have h0 : S (u j) = 0 := heq ▸ hSC.1
    rw [h0, mul_zero] at h1
    exact lt_irrefl 0 h1
  have hstep : ∀ i : Fin (m - 1),
      ∃ r ∈ Set.Ioo (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩), S r = 0 := fun i ↦ by
    let j0 : Fin m := ⟨i.val, by omega⟩
    let j1 : Fin m := ⟨i.val + 1, by omega⟩
    have hlt : u j0 < u j1 := hu_strict (Fin.lt_def.mpr (by simp [j0, j1]))
    have ha : 0 < (-1 : ℝ) ^ i.val * S (u j0) := hu_sign j0
    have hb : 0 < -((-1 : ℝ) ^ i.val) * S (u j1) := by
      have h1 := hu_sign j1
      dsimp only [j1] at h1
      rw [pow_succ] at h1
      linarith
    exact exists_root_Ioo_of_mul_pos hS_cont hlt ha hb
  choose r hr_mem hr_eq using hstep
  have hr_Ioo : ∀ i : Fin (m - 1), r i ∈ Set.Ioo 0 Real.pi := fun i ↦
    ⟨(hu_Ioo ⟨i.val, by omega⟩).1.trans (hr_mem i).1,
      (hr_mem i).2.trans (hu_Ioo ⟨i.val + 1, by omega⟩).2⟩
  have hr_strict : ∀ {r' : Fin (m - 1) → ℝ},
      (∀ i : Fin (m - 1), r' i ∈ Set.Ioo (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)) →
      StrictMono r' := fun hr' i j hij ↦ by
    have hle : (⟨i.val + 1, by omega⟩ : Fin m) ≤ ⟨j.val, by omega⟩ :=
      Fin.le_def.mpr (by exact Nat.succ_le_of_lt hij)
    exact (hr' i).2.trans_le ((hu_strict.monotone hle).trans_lt (hr' j).1 |>.le)
  by_cases hout : τ < u ⟨0, by omega⟩ ∨ u ⟨m - 1, by omega⟩ < τ
  · have hr_ne : ∀ i : Fin (m - 1), r i ≠ τ := fun i heq ↦ by
      rcases hout with hlt | hgt
      · have hle : u ⟨0, by omega⟩ ≤ u ⟨i.val, by omega⟩ :=
          hu_strict.monotone (Fin.le_def.mpr (Nat.zero_le _))
        linarith [(hr_mem i).1]
      · have hle : u ⟨i.val + 1, by omega⟩ ≤ u ⟨m - 1, by omega⟩ :=
          hu_strict.monotone (Fin.le_def.mpr (by dsimp; omega))
        linarith [(hr_mem i).2]
    refine allRootsOnUnitCircle_s2Curve_of_finset_roots (m := m) hτ hP0 hdegP hm1 hmn1 hSC.1
      (T := Finset.univ) (fun i _ ↦ ⟨hr_Ioo i, hr_eq i⟩)
      (hr_strict hr_mem).injective.injOn (fun i _ ↦ hr_ne i) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp only [Pℂ, P, zτ] at hτ_mult
    omega
  have hu0_lt : u ⟨0, by omega⟩ < τ :=
    lt_of_le_of_ne (not_lt.mp fun h ↦ hout (Or.inl h)) (hu_ne_tau ⟨0, by omega⟩).symm
  have hum_gt : τ < u ⟨m - 1, by omega⟩ :=
    lt_of_le_of_ne (not_lt.mp fun h ↦ hout (Or.inr h)) (hu_ne_tau ⟨m - 1, by omega⟩)
  let J : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ u j < τ
  have hJ_ne : J.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_lt⟩⟩
  let jMax : Fin m := J.max' hJ_ne
  have hjMax_mem : u jMax < τ := (Finset.mem_filter.mp (Finset.max'_mem J hJ_ne)).2
  have hjMax_lt : jMax.val < m - 1 := by
    by_contra hge
    have heq : jMax = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at hjMax_mem
    linarith
  let j₀ : Fin (m - 1) := ⟨jMax.val, hjMax_lt⟩
  have hj0_lo : u ⟨j₀.val, by omega⟩ < τ := hjMax_mem
  have hj0_hi : τ < u ⟨j₀.val + 1, by omega⟩ := by
    let jNext : Fin m := ⟨j₀.val + 1, by omega⟩
    have hnot : ¬ u jNext < τ := fun hlt ↦ by
      have hle := Finset.le_max' J jNext (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hval : jNext.val ≤ jMax.val := Fin.le_def.mp hle
      dsimp only [jNext, j₀] at hval; omega
    exact lt_of_le_of_ne (not_lt.mp hnot) (hu_ne_tau jNext)
  have hr_ne_j0 : ∀ i ∈ Finset.univ.erase j₀, r i ≠ τ := fun i hi heq ↦ by
    have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (⟨i.val + 1, by omega⟩ : Fin m) ≤ ⟨j₀.val, by omega⟩ :=
        Fin.le_def.mpr (by dsimp; omega)
      have hu_le := hu_strict.monotone hle
      linarith [(hr_mem i).2]
    · have hle : (⟨j₀.val + 1, by omega⟩ : Fin m) ≤ ⟨i.val, by omega⟩ :=
        Fin.le_def.mpr (by dsimp; omega)
      have hu_le := hu_strict.monotone hle
      linarith [(hr_mem i).1]
  let a : ℝ := ((N + 3 : ℕ) : ℝ) / 2
  let b : ℝ := ((N + 1 : ℕ) : ℝ) / 2
  let c : ℝ := ((N - 1 : ℕ) : ℝ) / 2
  let S1 : ℝ → ℝ := fun t ↦ a * Real.cos (a * t) - γ₁ * b * Real.cos (b * t) +
    γ₂ * c * Real.cos (c * t)
  let S2 : ℝ → ℝ := fun t ↦ -(a ^ 2) * Real.sin (a * t) + γ₁ * b ^ 2 * Real.sin (b * t) -
    γ₂ * c ^ 2 * Real.sin (c * t)
  obtain ⟨hd1, hd2, _⟩ := s2_trig_derivs (by omega : 1 ≤ N) γ₁ γ₂
  have hS1_zero : S1 τ = 0 := by
    have hc := hSC.2
    rw [trigCosSum_eq_two_div_mul_deriv, (hd1 τ).deriv] at hc
    have hne : (2 / ((N + 2 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hc).resolve_left hne
  let s₀ : ℝ := (-1 : ℝ) ^ j₀.val
  rcases lt_trichotomy (s₀ * S2 τ) 0 with hneg | hzero | hpos
  · have hpos' : 0 < (-s₀) * S2 τ := by linarith
    let f : ℝ → ℝ := fun t ↦ (-s₀) * S (-t)
    let f' : ℝ → ℝ := fun t ↦ s₀ * S1 (-t)
    have hf_neg_tau : f (-τ) = 0 := by dsimp only [f, S]; rw [neg_neg, hSC.1, mul_zero]
    have hf'_neg_tau : f' (-τ) = 0 := by dsimp only [f']; rw [neg_neg, hS1_zero, mul_zero]
    have hdf : ∀ t, HasDerivAt f (f' t) t := fun t ↦ by
      have hc := ((hd1 (-t)).comp t (hasDerivAt_neg t)).const_mul (-s₀)
      convert hc using 1
      · rfl
      · dsimp only [f']; ring
    have hdf'0 : HasDerivAt f' ((-s₀) * S2 τ) (-τ) := by
      have hc := ((hd2 τ).comp_of_eq (-τ) (hasDerivAt_neg (-τ)) (neg_neg τ).symm).const_mul s₀
      convert hc using 1
      · rfl
      · ring
    obtain ⟨w, hw_mem, hw_pos⟩ := exists_pos_Ioo_right_of_double_zero (neg_lt_neg hj0_lo)
      hf_neg_tau hf'_neg_tau hdf hdf'0 hpos'
    have hwc_mem : -w ∈ Set.Ioo (u ⟨j₀.val, by omega⟩) τ := ⟨by linarith [hw_mem.2],
      by linarith [hw_mem.1]⟩
    have hS_nw : 0 < (-s₀) * S (-w) := hw_pos
    have hS_lo : 0 < s₀ * S (u ⟨j₀.val, by omega⟩) := hu_sign ⟨j₀.val, by omega⟩
    obtain ⟨rx, hrx_mem, hrx_eq⟩ := exists_root_Ioo_of_mul_pos hS_cont hwc_mem.1 hS_lo hS_nw
    let r' : Fin (m - 1) → ℝ := fun i ↦ if i = j₀ then rx else r i
    have hr'_mem : ∀ i : Fin (m - 1),
        r' i ∈ Set.Ioo (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩) := fun i ↦ by
      dsimp only [r']
      split_ifs with hi
      · subst hi
        exact ⟨hrx_mem.1, hrx_mem.2.trans (hwc_mem.2.trans hj0_hi)⟩
      · exact hr_mem i
    have hr'_Ioo : ∀ i ∈ (Finset.univ : Finset (Fin (m - 1))),
        r' i ∈ Set.Ioo 0 Real.pi ∧ S (r' i) = 0 := fun i _ ↦ by
      refine ⟨⟨(hu_Ioo ⟨i.val, by omega⟩).1.trans (hr'_mem i).1,
        (hr'_mem i).2.trans (hu_Ioo ⟨i.val + 1, by omega⟩).2⟩, ?_⟩
      dsimp only [r']; split_ifs with hi
      · exact hrx_eq
      · exact hr_eq i
    have hr'_ne : ∀ i ∈ (Finset.univ : Finset (Fin (m - 1))), r' i ≠ τ := fun i _ ↦ by
      dsimp only [r']; split_ifs with hi
      · exact (hrx_mem.2.trans hwc_mem.2).ne
      · exact hr_ne_j0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    refine allRootsOnUnitCircle_s2Curve_of_finset_roots (m := m) hτ hP0 hdegP hm1 hmn1 hSC.1
      (T := Finset.univ) hr'_Ioo (hr_strict hr'_mem).injective.injOn hr'_ne ?_
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp only [Pℂ, P, zτ] at hτ_mult
    omega
  · have hs₀_ne : s₀ ≠ 0 := pow_ne_zero _ (by norm_num)
    have hS2_zero : S2 τ = 0 := (mul_eq_zero.mp hzero).resolve_left hs₀_ne
    have hτ_mult3 : 3 ≤ Pℂ.rootMultiplicity zτ := by
      simpa [Pℂ, P, zτ] using three_le_rootMultiplicity_exp_I_mul (by omega : 1 ≤ N) γ₁ γ₂ τ
        hSC.1 hS1_zero hS2_zero
    let T := Finset.univ.erase j₀
    have hT_card : T.card = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    refine allRootsOnUnitCircle_s2Curve_of_finset_roots (m := m) hτ hP0 hdegP hm1 hmn1 hSC.1
      (T := T) (fun i _ ↦ ⟨hr_Ioo i, hr_eq i⟩) (hr_strict hr_mem).injective.injOn hr_ne_j0 ?_
    rw [hT_card]
    dsimp only [Pℂ, P, zτ] at hτ_mult3
    omega
  · let f : ℝ → ℝ := fun t ↦ s₀ * S t
    let f' : ℝ → ℝ := fun t ↦ s₀ * S1 t
    have hf_tau : f τ = 0 := by dsimp only [f, S]; rw [hSC.1, mul_zero]
    have hf'_tau : f' τ = 0 := by dsimp only [f']; rw [hS1_zero, mul_zero]
    have hdf : ∀ t, HasDerivAt f (f' t) t := fun t ↦ (hd1 t).const_mul s₀
    have hdf'0 : HasDerivAt f' (s₀ * S2 τ) τ := (hd2 τ).const_mul s₀
    obtain ⟨w, hw_mem, hw_pos⟩ := exists_pos_Ioo_right_of_double_zero hj0_hi
      hf_tau hf'_tau hdf hdf'0 hpos
    have hS_hi : 0 < (-s₀) * S (u ⟨j₀.val + 1, by omega⟩) := by
      have h1 := hu_sign ⟨j₀.val + 1, by omega⟩
      dsimp only at h1
      rw [pow_succ] at h1
      dsimp only [s₀]; linarith
    obtain ⟨rx, hrx_mem, hrx_eq⟩ := exists_root_Ioo_of_mul_pos hS_cont hw_mem.2 hw_pos hS_hi
    let r' : Fin (m - 1) → ℝ := fun i ↦ if i = j₀ then rx else r i
    have hr'_mem : ∀ i : Fin (m - 1),
        r' i ∈ Set.Ioo (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩) := fun i ↦ by
      dsimp only [r']
      split_ifs with hi
      · subst hi
        exact ⟨hj0_lo.trans (hw_mem.1.trans hrx_mem.1), hrx_mem.2⟩
      · exact hr_mem i
    have hr'_Ioo : ∀ i ∈ (Finset.univ : Finset (Fin (m - 1))),
        r' i ∈ Set.Ioo 0 Real.pi ∧ S (r' i) = 0 := fun i _ ↦ by
      refine ⟨⟨(hu_Ioo ⟨i.val, by omega⟩).1.trans (hr'_mem i).1,
        (hr'_mem i).2.trans (hu_Ioo ⟨i.val + 1, by omega⟩).2⟩, ?_⟩
      dsimp only [r']; split_ifs with hi
      · exact hrx_eq
      · exact hr_eq i
    have hr'_ne : ∀ i ∈ (Finset.univ : Finset (Fin (m - 1))), r' i ≠ τ := fun i _ ↦ by
      dsimp only [r']; split_ifs with hi
      · exact (hw_mem.1.trans hrx_mem.1).ne'
      · exact hr_ne_j0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    refine allRootsOnUnitCircle_s2Curve_of_finset_roots (m := m) hτ hP0 hdegP hm1 hmn1 hSC.1
      (T := Finset.univ) hr'_Ioo (hr_strict hr'_mem).injective.injOn hr'_ne ?_
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp only [Pℂ, P, zτ] at hτ_mult
    omega

/-- For every `2 ≤ N` and `τ ∈ (0, π)`, `s2Curve N τ ∈ boundarySetTau N 2 τ`. -/
theorem s2Curve_mem_boundarySetTau {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 Real.pi) :
    s2Curve N τ ∈ boundarySetTau N 2 τ := by
  have hγ : coeffExt 2 (s2Curve N τ) = coeffExt 2 ![s2CurveGamma1 N τ, s2CurveGamma2 N τ] := rfl
  rw [mem_boundarySetTau_iff, hγ]
  have hSC := (trigSinSum_and_trigCosSum_two_eq_zero_iff hN (s2CurveGamma1 N τ)
    (s2CurveGamma2 N τ) hτ).mpr ⟨rfl, rfl⟩
  exact ⟨hSC.1, hSC.2, allRootsOnUnitCircle_coeffSpacePoly_s2Curve hN hτ⟩

/-- Exact characterization of `boundarySetTau N 2 τ` (`2 ≤ N`, `τ ∈ (0, π)`):
$\gamma \in U_\tau$ if and only if $\gamma = (\gamma_1(\tau), \gamma_2(\tau))$ on the Cramer curve.
-/
theorem mem_boundarySetTau_two_iff {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 Real.pi)
    (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetTau N 2 τ ↔ γ = s2Curve N τ := by
  constructor
  · intro hmem
    have hγ : coeffExt 2 γ = coeffExt 2 ![γ 0, γ 1] := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [mem_boundarySetTau_iff, hγ, ← and_assoc,
      trigSinSum_and_trigCosSum_two_eq_zero_iff hN (γ 0) (γ 1) hτ] at hmem
    ext i; fin_cases i <;> simp [s2Curve, hmem.1.1, hmem.1.2]
  · rintro rfl
    exact s2Curve_mem_boundarySetTau hN hτ

/-- Complete union equality for $s = 2$ (`main.tex` lines 545–548): for `2 ≤ N`,
$\bigcup_{\tau \in (0, \pi)} U_\tau = \mathrm{s2Curve}(N, \cdot)'' (0, \pi)$. -/
theorem iUnion_boundarySetTau_two_eq_image_s2Curve {N : ℕ} (hN : 2 ≤ N) :
    (⋃ τ ∈ Set.Ioo (0 : ℝ) Real.pi, boundarySetTau N 2 τ) =
      s2Curve N '' Set.Ioo (0 : ℝ) Real.pi := by
  ext γ
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨τ, hτ, hmem⟩
    exact ⟨τ, hτ, ((mem_boundarySetTau_two_iff hN hτ γ).mp hmem).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, s2Curve_mem_boundarySetTau hN hτ⟩

end

end Papers.arxiv_2602_19132
