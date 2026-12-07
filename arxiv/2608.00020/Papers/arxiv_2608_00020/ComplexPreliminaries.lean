module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Quaternionic Kittaneh
   Numerical Radius Inequalities", arXiv:2608.00020, https://arxiv.org/abs/2608.00020v4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import PaperLib.Analysis.InnerProductSpace.KatoInequality

/-!
# Complex Numerical Radius Preliminaries and Kittaneh's Norm Chain

This module formalizes the complex matrix numerical range and numerical radius preliminaries from
Section 1 of K. Mahesh Krishna, *Quaternionic Kittaneh Numerical Radius Inequalities*
(`arXiv:2608.00020v4`, 2026):

* Reconciliation of the paper's first-variable-linear inner product
  `complexInnerFirstLinear x y := ⟪y, x⟫_ℂ` and Rayleigh quotient `⟨T h, h⟩` with the canonical
  `Matrix.numericalRange` and `Matrix.numericalRadius` carriers.
* Halmos's classical norm equivalence `‖T‖ / 2 ≤ w_ℂ(T) ≤ ‖T‖`.
* Kittaneh's 2005 two-sided numerical radius inequality
  `(1 / 2) * √‖Tᴴ * T + T * Tᴴ‖ ≤ w_ℂ(T) ≤ (1 / √2) * √‖Tᴴ * T + T * Tᴴ‖` and the full
  five-term comparison chain interpolating between `‖T‖ / 2` and `‖T‖`.

## Main declarations

* `Papers.arxiv_2608_00020.complexInnerFirstLinear`,
  `Papers.arxiv_2608_00020.complexRayleighFirstLinear`: first-variable-linear inner product
  `⟪y, x⟫_ℂ` and Rayleigh quotient `⟨T h, h⟩ = ⟪h, T h⟫_ℂ` (linear in `T`).
* `Papers.arxiv_2608_00020.numericalRange_eq_complexRayleighFirstLinear`,
  `Papers.arxiv_2608_00020.norm_complexRayleighFirstLinear_eq`,
  `Papers.arxiv_2608_00020.norm_complexRayleighFirstLinear_eq_inner_left`: agreement of the
  unit-sphere Rayleigh image with `Matrix.numericalRange` and modulus invariance under conjugation.
* `Papers.arxiv_2608_00020.half_l2_opNorm_le_numericalRadius`,
  `Papers.arxiv_2608_00020.numericalRadius_le_l2_opNorm`: Halmos's equivalence
  `‖T‖ / 2 ≤ w_ℂ(T) ≤ ‖T‖`.
* `Papers.arxiv_2608_00020.kittaneh_complex_matrix_numericalRadius`: Kittaneh's two-sided
  numerical radius bounds for complex square matrices.
* `Papers.arxiv_2608_00020.kittaneh_complex_matrix_norm_chain`: Kittaneh's full five-term
  operator-norm and numerical-radius chain.

## Source correspondence

* Source file: `KITTANEH.tex` (`arXiv:2608.00020v4`).
* Complex numerical range and radius (`KITTANEH.tex:95-103`):
  `Papers.arxiv_2608_00020.complexInnerFirstLinear`,
  `Papers.arxiv_2608_00020.complexInnerFirstLinear_smul_left`,
  `Papers.arxiv_2608_00020.complexRayleighFirstLinear`,
  `Papers.arxiv_2608_00020.complexRayleighFirstLinear_smul`,
  `Papers.arxiv_2608_00020.numericalRange_eq_complexRayleighFirstLinear`,
  `Papers.arxiv_2608_00020.norm_complexRayleighFirstLinear_eq`,
  `Papers.arxiv_2608_00020.norm_complexRayleighFirstLinear_eq_inner_left`.
* Eq. (1) (`KITTANEH.tex:105-107`):
  `Papers.arxiv_2608_00020.half_l2_opNorm_le_numericalRadius`,
  `Papers.arxiv_2608_00020.numericalRadius_le_l2_opNorm`.
* Theorem 1.1 and Eq. (2) (`KITTANEH.tex:110-115`):
  `Papers.arxiv_2608_00020.kittaneh_complex_matrix_numericalRadius`.
* Norm refinement chain (`KITTANEH.tex:116-120`):
  `Papers.arxiv_2608_00020.kittaneh_complex_matrix_norm_chain`.

## Formalization Notes

* `KITTANEH.tex:95` adopts the first-variable-linear complex inner product on `ℂ^d`, whereas
  Mathlib's `⟪·, ·⟫_ℂ` is conjugate-linear in the first slot and linear in the second.
  `complexInnerFirstLinear x y := ⟪y, x⟫_ℂ` and `complexRayleighFirstLinear T h := ⟪h, T h⟫_ℂ`
  match the paper's convention directly (and coincide with `Matrix.numericalRange`).
-/

public section

open Complex ContinuousLinearMap
open scoped ComplexConjugate ComplexStarModule InnerProduct InnerProductSpace Matrix
  Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00020

section ComplexNumericalRadius

variable {d : ℕ}

/-- First-variable-linear complex inner product `⟨x, y⟩_first := ⟪y, x⟫_ℂ` on `ℂ^d`, which is
`ℂ`-linear in `x` and conjugate-linear in `y`, matching `KITTANEH.tex:95`. -/
@[expose] noncomputable def complexInnerFirstLinear (x y : EuclideanSpace ℂ (Fin d)) : ℂ :=
  ⟪y, x⟫_ℂ

/-- Definitional unfolding of `complexInnerFirstLinear`. -/
theorem complexInnerFirstLinear_def (x y : EuclideanSpace ℂ (Fin d)) :
    complexInnerFirstLinear x y = ⟪y, x⟫_ℂ :=
  rfl

/-- `ℂ`-linearity of `complexInnerFirstLinear` in its first argument. -/
theorem complexInnerFirstLinear_smul_left (c : ℂ) (x y : EuclideanSpace ℂ (Fin d)) :
    complexInnerFirstLinear (c • x) y = c * complexInnerFirstLinear x y := by
  simp [complexInnerFirstLinear_def, inner_smul_right]

/-- Rayleigh quotient `⟨T h, h⟩` formed with the first-variable-linear inner product
`complexInnerFirstLinear`, matching `KITTANEH.tex:95-103` (equal to `⟪h, T.toEuclideanLin h⟫_ℂ`
in Mathlib's second-variable-linear convention). -/
@[expose] noncomputable def complexRayleighFirstLinear (T : Matrix (Fin d) (Fin d) ℂ)
    (h : EuclideanSpace ℂ (Fin d)) : ℂ :=
  complexInnerFirstLinear (T.toEuclideanLin h) h

/-- Definitional unfolding of `complexRayleighFirstLinear`. -/
theorem complexRayleighFirstLinear_def (T : Matrix (Fin d) (Fin d) ℂ)
    (h : EuclideanSpace ℂ (Fin d)) :
    complexRayleighFirstLinear T h = ⟪h, T.toEuclideanLin h⟫_ℂ :=
  rfl

/-- `ℂ`-linearity of `complexRayleighFirstLinear` in the matrix `T`. -/
theorem complexRayleighFirstLinear_smul (c : ℂ) (T : Matrix (Fin d) (Fin d) ℂ)
    (h : EuclideanSpace ℂ (Fin d)) :
    complexRayleighFirstLinear (c • T) h = c * complexRayleighFirstLinear T h := by
  simp [complexRayleighFirstLinear_def, map_smul, inner_smul_right]

/-- Exact agreement of the unit-sphere image of `complexRayleighFirstLinear` with
`Matrix.numericalRange`. -/
theorem numericalRange_eq_complexRayleighFirstLinear (T : Matrix (Fin d) (Fin d) ℂ) :
    T.numericalRange =
      {z | ∃ h : EuclideanSpace ℂ (Fin d), ‖h‖ = 1 ∧ complexRayleighFirstLinear T h = z} := by
  simp only [Matrix.numericalRange_def, complexRayleighFirstLinear_def]

/-- Modulus agreement between `complexRayleighFirstLinear T h` and `⟪h, T.toEuclideanLin h⟫_ℂ`. -/
theorem norm_complexRayleighFirstLinear_eq (T : Matrix (Fin d) (Fin d) ℂ)
    (h : EuclideanSpace ℂ (Fin d)) :
    ‖complexRayleighFirstLinear T h‖ = ‖⟪h, T.toEuclideanLin h⟫_ℂ‖ :=
  rfl

/-- Switching to Mathlib's first-slot-conjugate-linear inner product `⟪T h, h⟫_ℂ` conjugates the
Rayleigh quotient and therefore preserves its modulus. -/
theorem norm_complexRayleighFirstLinear_eq_inner_left (T : Matrix (Fin d) (Fin d) ℂ)
    (h : EuclideanSpace ℂ (Fin d)) :
    ‖complexRayleighFirstLinear T h‖ = ‖⟪T.toEuclideanLin h, h⟫_ℂ‖ := by
  rw [complexRayleighFirstLinear_def, ← inner_conj_symm (T.toEuclideanLin h) h, Complex.norm_conj]

/-- Halmos's lower bound on the complex matrix numerical radius: `‖T‖ / 2 ≤ w_ℂ(T)`. -/
theorem half_l2_opNorm_le_numericalRadius (T : Matrix (Fin d) (Fin d) ℂ) :
    ‖T‖ / 2 ≤ T.numericalRadius := by
  have h := Matrix.half_mul_l2_opNorm_le_numericalRadius T
  linarith

/-- Operator-norm upper bound on the complex matrix numerical radius: `w_ℂ(T) ≤ ‖T‖`. -/
theorem numericalRadius_le_l2_opNorm (T : Matrix (Fin d) (Fin d) ℂ) :
    T.numericalRadius ≤ ‖T‖ :=
  Matrix.numericalRadius_le_l2_opNorm T

private lemma numericalRange_toEuclideanCLM_eq (T : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) T).numericalRange = T.numericalRange := by
  ext z
  simp only [ContinuousLinearMap.mem_numericalRange_iff, Matrix.mem_numericalRange_iff,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe]

private lemma numericalRadius_toEuclideanCLM_eq (T : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) T).numericalRadius = T.numericalRadius := by
  rw [ContinuousLinearMap.numericalRadius_def, Matrix.numericalRadius_def,
    numericalRange_toEuclideanCLM_eq]

private lemma inner_realPart_smul_apply_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (c : ℂ) (x : E) :
    ⟪x, (ℜ (c • A) : E →L[ℂ] E) x⟫_ℂ = ((RCLike.re (c * ⟪x, A x⟫_ℂ) : ℝ) : ℂ) := by
  rw [realPart_apply_coe, smul_apply, add_apply, smul_apply, star_eq_adjoint,
    ← Complex.coe_smul, inner_smul_right, inner_add_right, inner_smul_right,
    adjoint_inner_right, smul_apply, inner_smul_left, ← inner_conj_symm (A x) x, ← map_mul,
    Complex.add_conj (c * ⟪x, A x⟫_ℂ), RCLike.re_to_complex]
  push_cast
  ring

private lemma norm_realPart_smul_le_numericalRadius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖(ℜ (c • A) : E →L[ℂ] E)‖ ≤ A.numericalRadius := by
  have hsa : IsSelfAdjoint (ℜ (c • A) : E →L[ℂ] E) := (ℜ (c • A)).2
  rw [← hsa.numericalRadius_eq_opNorm, numericalRadius_le_iff A.numericalRadius_nonneg]
  intro x hx
  rw [inner_realPart_smul_apply_self A c x, Complex.norm_real, Real.norm_eq_abs]
  calc |RCLike.re (c * ⟪x, A x⟫_ℂ)|
      ≤ ‖c * ⟪x, A x⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ = ‖⟪x, A x⟫_ℂ‖ := by rw [norm_mul, hc, one_mul]
    _ ≤ A.numericalRadius := by simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x

private lemma adjoint_comp_add_self_comp_adjoint_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) :
    A† ∘L A + A ∘L A† = (2 : ℝ) • ((ℜ A : E →L[ℂ] E) ^ 2 + (ℑ A : E →L[ℂ] E) ^ 2) := by
  set H : E →L[ℂ] E := (ℜ A : E →L[ℂ] E)
  set K : E →L[ℂ] E := (ℑ A : E →L[ℂ] E)
  have hA : A = H + Complex.I • K := (realPart_add_I_smul_imaginaryPart A).symm
  have hAstar : A† = H - Complex.I • K := by
    have h1 : star A = star (H + Complex.I • K) := congrArg star hA
    simpa [H, K, star_eq_adjoint, (ℜ A).2.star_eq, (ℑ A).2.star_eq, star_smul, Complex.star_def,
      sub_eq_add_neg] using h1
  rw [hAstar, hA, ← mul_def, ← mul_def]
  simp only [sub_mul, mul_sub, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sq, two_smul, sub_neg_eq_add]
  abel

private lemma clm_kittaneh_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) :
    (1 / 2) * Real.sqrt ‖A† ∘L A + A ∘L A†‖ ≤ A.numericalRadius ∧
      A.numericalRadius ≤ (1 / Real.sqrt 2) * Real.sqrt ‖A† ∘L A + A ∘L A†‖ := by
  refine ⟨?_, ?_⟩
  · set H : E →L[ℂ] E := (ℜ A : E →L[ℂ] E)
    set K : E →L[ℂ] E := (ℑ A : E →L[ℂ] E)
    have hH : ‖H‖ ≤ A.numericalRadius := by
      simpa [H] using norm_realPart_smul_le_numericalRadius A norm_one
    have hK_eq : K = (ℜ ((-Complex.I) • A) : E →L[ℂ] E) := by
      dsimp only [K]
      rw [realPart_apply_coe, imaginaryPart_apply_coe, star_smul, Complex.star_def, map_neg,
        Complex.conj_I, neg_neg, smul_comm (-Complex.I) (2⁻¹ : ℝ), smul_sub, neg_smul, neg_smul,
        sub_neg_eq_add]
    have hK : ‖K‖ ≤ A.numericalRadius := by
      rw [hK_eq]
      exact norm_realPart_smul_le_numericalRadius A (by simp)
    have hH2 : ‖H ^ 2‖ ≤ A.numericalRadius ^ 2 := by
      rw [sq]
      exact (opNorm_comp_le H H).trans
        (by simpa [sq] using pow_le_pow_left₀ (norm_nonneg H) hH 2)
    have hK2 : ‖K ^ 2‖ ≤ A.numericalRadius ^ 2 := by
      rw [sq]
      exact (opNorm_comp_le K K).trans
        (by simpa [sq] using pow_le_pow_left₀ (norm_nonneg K) hK 2)
    have hnorm_le : ‖A† ∘L A + A ∘L A†‖ ≤ (2 * A.numericalRadius) ^ 2 := by
      rw [adjoint_comp_add_self_comp_adjoint_eq A, norm_smul, Real.norm_ofNat]
      calc 2 * ‖H ^ 2 + K ^ 2‖
          ≤ 2 * (‖H ^ 2‖ + ‖K ^ 2‖) := by gcongr; exact norm_add_le _ _
        _ ≤ (2 * A.numericalRadius) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt ‖A† ∘L A + A ∘L A†‖ ≤ 2 * A.numericalRadius :=
      Real.sqrt_le_iff.mpr ⟨mul_nonneg zero_le_two A.numericalRadius_nonneg, hnorm_le⟩
    linarith
  · refine (numericalRadius_le_sqrt_half_norm_modulus_sq_add A).trans_eq ?_
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / 2), Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- **Kittaneh's numerical radius inequalities for complex matrices**: for every `d × d` complex
matrix `T`,
`(1 / 2) * √‖Tᴴ * T + T * Tᴴ‖ ≤ w_ℂ(T) ≤ (1 / √2) * √‖Tᴴ * T + T * Tᴴ‖`. -/
theorem kittaneh_complex_matrix_numericalRadius (T : Matrix (Fin d) (Fin d) ℂ) :
    (1 / 2) * Real.sqrt ‖Tᴴ * T + T * Tᴴ‖ ≤ T.numericalRadius ∧
      T.numericalRadius ≤ (1 / Real.sqrt 2) * Real.sqrt ‖Tᴴ * T + T * Tᴴ‖ := by
  let A := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) T
  have hnorm : ‖Tᴴ * T + T * Tᴴ‖ = ‖A† ∘L A + A ∘L A†‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (Tᴴ * T + T * Tᴴ), map_add, map_mul, map_mul,
      ← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint, mul_def,
      mul_def]
  rw [hnorm, ← numericalRadius_toEuclideanCLM_eq T]
  exact clm_kittaneh_bounds A

/-- **Kittaneh's five-term operator-norm and numerical-radius refinement chain**: for every `d × d`
complex matrix `T`,
`‖T‖ / 2 ≤ (1 / 2) * √‖Tᴴ * T + T * Tᴴ‖ ≤ w_ℂ(T) ≤ (1 / √2) * √‖Tᴴ * T + T * Tᴴ‖ ≤ ‖T‖`. -/
theorem kittaneh_complex_matrix_norm_chain (T : Matrix (Fin d) (Fin d) ℂ) :
    ‖T‖ / 2 ≤ (1 / 2) * Real.sqrt ‖Tᴴ * T + T * Tᴴ‖ ∧
      (1 / 2) * Real.sqrt ‖Tᴴ * T + T * Tᴴ‖ ≤ T.numericalRadius ∧
      T.numericalRadius ≤ (1 / Real.sqrt 2) * Real.sqrt ‖Tᴴ * T + T * Tᴴ‖ ∧
      (1 / Real.sqrt 2) * Real.sqrt ‖Tᴴ * T + T * Tᴴ‖ ≤ ‖T‖ := by
  let A := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) T
  have hnorm : ‖Tᴴ * T + T * Tᴴ‖ = ‖A† ∘L A + A ∘L A†‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (Tᴴ * T + T * Tᴴ), map_add, map_mul, map_mul,
      ← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint, mul_def,
      mul_def]
  have hTnorm : ‖T‖ = ‖A‖ := (Matrix.l2_opNorm_toEuclideanCLM T).symm
  have hlower_op : ‖A‖ ≤ Real.sqrt ‖A† ∘L A + A ∘L A†‖ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    have hnorm_sq : ‖A‖ ^ 2 ≤ ‖A† ∘L A + A ∘L A†‖ := by
      have hbound : ‖A‖ ≤ Real.sqrt ‖A† ∘L A + A ∘L A†‖ := by
        refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
        have hsq_x : ‖A x‖ ^ 2 ≤ (Real.sqrt ‖A† ∘L A + A ∘L A†‖ * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
          have hpos2 : 0 ≤ RCLike.re ⟪x, (A ∘L A†) x⟫_ℂ := by
            rw [comp_apply, ← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
            norm_cast
            positivity
          have h1 : ‖A x‖ ^ 2 = RCLike.re ⟪x, (A† ∘L A) x⟫_ℂ := by
            rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
            norm_cast
          calc ‖A x‖ ^ 2
              ≤ RCLike.re ⟪x, (A† ∘L A) x⟫_ℂ + RCLike.re ⟪x, (A ∘L A†) x⟫_ℂ := by linarith
            _ = RCLike.re ⟪x, (A† ∘L A + A ∘L A†) x⟫_ℂ := by
              rw [add_apply, inner_add_right, map_add]
            _ ≤ ‖⟪x, (A† ∘L A + A ∘L A†) x⟫_ℂ‖ := RCLike.re_le_norm _
            _ ≤ ‖x‖ * ‖(A† ∘L A + A ∘L A†) x‖ := norm_inner_le_norm _ _
            _ ≤ ‖x‖ * (‖A† ∘L A + A ∘L A†‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left ((A† ∘L A + A ∘L A†).le_opNorm x) (norm_nonneg x)
            _ = ‖A† ∘L A + A ∘L A†‖ * ‖x‖ ^ 2 := by ring
        exact le_of_sq_le_sq hsq_x (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
      have hsq := pow_le_pow_left₀ (norm_nonneg A) hbound 2
      rwa [Real.sq_sqrt (norm_nonneg _)] at hsq
    linarith [sq ‖A‖]
  have hupper_op : Real.sqrt ‖A† ∘L A + A ∘L A†‖ ≤ Real.sqrt 2 * ‖A‖ := by
    have hle : ‖A† ∘L A + A ∘L A†‖ ≤ 2 * ‖A‖ ^ 2 := by
      have hAA : ‖A ∘L A†‖ = ‖A‖ ^ 2 := by
        have h := norm_adjoint_comp_self (A†)
        rwa [adjoint_adjoint, LinearIsometryEquiv.norm_map, ← sq] at h
      calc ‖A† ∘L A + A ∘L A†‖
          ≤ ‖A† ∘L A‖ + ‖A ∘L A†‖ := norm_add_le _ _
        _ = 2 * ‖A‖ ^ 2 := by rw [norm_adjoint_comp_self, hAA]; ring
    calc Real.sqrt ‖A† ∘L A + A ∘L A†‖
        ≤ Real.sqrt (2 * ‖A‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 2 * ‖A‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg A)]
  obtain ⟨hk_lo, hk_hi⟩ := kittaneh_complex_matrix_numericalRadius T
  refine ⟨by rw [hTnorm, hnorm]; linarith, hk_lo, hk_hi, ?_⟩
  rw [hTnorm, hnorm]
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  calc (1 / Real.sqrt 2) * Real.sqrt ‖A† ∘L A + A ∘L A†‖
      ≤ (1 / Real.sqrt 2) * (Real.sqrt 2 * ‖A‖) :=
        mul_le_mul_of_nonneg_left hupper_op (by positivity)
    _ = ‖A‖ := by field_simp [hs2.ne']

end ComplexNumericalRadius

end Papers.arxiv_2608_00020
