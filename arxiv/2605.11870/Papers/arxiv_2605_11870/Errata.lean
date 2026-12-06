module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Kittler, Sara Atito, Muhammad Awais,
   "Information theoretic underpinning of self-supervised learning by clustering",
   arXiv:2605.11870 (v1), https://arxiv.org/abs/2605.11870. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11870.Relationship
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Source Discrepancy Counterexamples

Formalizes concrete Euclidean counterexamples demonstrating the three equation discrepancies in
Kittler, Atito, and Awais (`arXiv:2605.11870v1`) documented in `README.md#formalization-notes`,
paired with the repaired identities proved in `Preliminaries.lean`, `RegularisedEM.lean`, and
`Relationship.lean`.

## Main declarations

- `Papers.«arxiv-2605.11870».counterexample_it4b_it4_gradient_sign`: counterexample on
  `EuclideanSpace ℝ (Fin 1)` with `K = 2` clusters showing that `\label{it4b}` and `\label{it4}`
  (`sec/S3Preliminaries.tex:43-51`) have the opposite sign and omit the factor `2` from
  $\nabla_{w_y}\lVert z - w_y \rVert^2 = -2(z - w_y)$.
- `Papers.«arxiv-2605.11870».counterexample_it6_regularisedKL_deriv`: counterexample on
  `N = 2` samples and `K = 2` clusters showing that `\label{it6}` (`sec/regularisedEM.tex:56-58`)
  omits $\log N$ and uses the dataset-averaged simplex sum in place of the sample simplex sum.
- `Papers.«arxiv-2605.11870».counterexample_it16_exponent_factor`: counterexample on
  `EuclideanSpace ℝ (Fin 1)` with `K = 2` clusters showing that `\label{it16}`
  (`sec/relationship.tex:41`) misplaces the factor `K` inside the exponent instead of multiplying
  `exp`.

## Source correspondence

- `sec/S3Preliminaries.tex:43-51` (`\label{it4b}`, `\label{it4}`):
  `counterexample_it4b_it4_gradient_sign`
- `sec/regularisedEM.tex:56-58` (`\label{it6}`): `counterexample_it6_regularisedKL_deriv`
- `sec/relationship.tex:41` (`\label{it16}`): `counterexample_it16_exponent_factor`
-/

namespace Papers.arxiv_2605_11870

open Finset Real InnerProductSpace
open scoped RealInnerProductSpace

public section

/-- Concrete counterexample to the literal signs and constants in `\label{it4b}` and `\label{it4}`
(`sec/S3Preliminaries.tex:43-51`): on `EuclideanSpace ℝ (Fin 1)` with `K = 2`, `τ = 1`, uniform
priors `1 / 2`, `w _ = 0`, `z = !₂[1]`, and `Q = ![1, 0]`, the true gradient of `P(0 | z)` has
inner product `+1 / 2 > 0` with `z` (whereas `\label{it4b}` predicts `-1 / 4 < 0`), and the true
gradient of `-Q(0 | z) * log P(0 | z)` has inner product `-1 < 0` with `z` (whereas `\label{it4}`
predicts `+1 / 2 > 0`). -/
theorem counterexample_it4b_it4_gradient_sign :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1))
      (prior Q : Fin 2 → ℝ),
      (∀ y : Fin 2, 0 < prior y) ∧
      (∑ y : Fin 2, prior y = 1) ∧
      (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn Q ∧
      ∃ (gP gJ : EuclideanSpace ℝ (Fin 1)),
        HasGradientAt (fun u ↦ gaussianPosterior 1 (Function.update w 0 u) prior z 0) gP (w 0) ∧
        HasGradientAt (fun u ↦ -(Q 0 * Real.log (gaussianPosterior 1
          (Function.update w 0 u) prior z 0))) gJ (w 0) ∧
        0 < ⟪gP, z⟫_ℝ ∧
        ⟪(-(1 : ℝ) * gaussianPosterior 1 w prior z 0 *
          (1 - gaussianPosterior 1 w prior z 0)) • (z - w 0), z⟫_ℝ < 0 ∧
        ⟪gJ, z⟫_ℝ < 0 ∧
        0 < ⟪((1 : ℝ) * Q 0 * (1 - gaussianPosterior 1 w prior z 0)) • (z - w 0), z⟫_ℝ := by
  let w : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let z : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let prior : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let Q : Fin 2 → ℝ := ![1, 0]
  have hprior_pos : ∀ y : Fin 2, 0 < prior y := fun _ ↦ by norm_num [prior]
  have hprior_sum : ∑ y : Fin 2, prior y = 1 := by simp [prior]
  have hQ_simplex : (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn Q := by
    rw [Finset.isSimplexWeightOn_iff]
    refine ⟨fun y _ ↦ ?_, by simp [Q]⟩
    fin_cases y <;> norm_num [Q]
  have hP0 : gaussianPosterior 1 w prior z 0 = (2 : ℝ)⁻¹ := by
    simp [gaussianPosterior_apply, gaussianKernel_apply, w, prior]
  have hznorm : ‖z‖ = 1 := by simp [z, EuclideanSpace.norm_eq]
  refine ⟨w, z, prior, Q, hprior_pos, hprior_sum, hQ_simplex,
    ((2 : ℝ) / 1 * gaussianPosterior 1 w prior z 0 *
      (1 - gaussianPosterior 1 w prior z 0)) • (z - w 0),
    (-(2 / 1 * Q 0 * (1 - gaussianPosterior 1 w prior z 0))) • (z - w 0),
    hasGradientAt_gaussianPosterior 1 hprior_pos w z 0,
    hasGradientAt_neg_mul_log_gaussianPosterior 1 hprior_pos w z 0 (Q 0),
    ?_, ?_, ?_, ?_⟩
  · rw [hP0]
    simp only [w, sub_zero, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hznorm]
    norm_num
  · rw [hP0]
    simp only [w, sub_zero, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hznorm]
    norm_num
  · rw [hP0]
    simp only [Q, w, Matrix.cons_val_zero, sub_zero, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hznorm]
    norm_num
  · rw [hP0]
    simp only [Q, w, Matrix.cons_val_zero, sub_zero, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hznorm]
    norm_num

/-- Concrete counterexample to the literal derivative expression in `\label{it6}`
(`sec/regularisedEM.tex:56-58`): for `N = 2`, `K = 2`, and `Q j y = P j y = 1 / 2`, the true
derivative of `regularisedKL` (`\label{rem11}`) at `Q 0 0 = 1 / 2` is `2`, whereas the literal
expression in `\label{it6}` evaluates to `Real.log (1 / 2) + 2 ≠ 2`. -/
theorem counterexample_it6_regularisedKL_deriv :
    ∃ (Q P : Fin 2 → Fin 2 → ℝ) (d_true : ℝ),
      (∀ j y, 0 < Q j y) ∧
      (∀ j y, 0 < P j y) ∧
      (∀ j, ∑ y : Fin 2, Q j y = 1) ∧
      HasDerivAt (fun x : ℝ ↦ regularisedKL (Function.update Q 0 (Function.update (Q 0) 0 x)) P)
        d_true (Q 0 0) ∧
      d_true ≠
        Real.log (Q 0 0) - Real.log (P 0 0) +
          Real.log ((Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j : Fin 2, Q j 0) +
          (∑ y : Fin 2, (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j : Fin 2, Q j y) + 1 := by
  let Q : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
  let P : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
  refine ⟨Q, P,
    Real.log (Q 0 0) - Real.log (P 0 0) + Real.log (∑ j : Fin 2, Q j 0) +
      (∑ y : Fin 2, Q 0 y) + 1,
    fun _ _ ↦ by norm_num [Q],
    fun _ _ ↦ by norm_num [P],
    fun _ ↦ by simp [Q],
    hasDerivAt_regularisedKL_entry 0 0 (by norm_num [Q]) (by norm_num [P]) (by simp [Q]),
    ?_⟩
  simp only [Q, P, Fintype.card_fin, Fin.sum_univ_two]
  norm_num
  have hlog2 : Real.log ((1 : ℝ) / 2) ≠ 0 := by
    rw [one_div, Real.log_inv, neg_ne_zero]
    exact (Real.log_pos (by norm_num)).ne'
  intro h
  apply hlog2
  linarith

/-- Concrete counterexample to the literal RHS `exp (K * ⟪x, meanClusterWeight w⟫ / τ)` written in
`\label{it16}` (`sec/relationship.tex:41`): for `K = 2`, `τ = 1`, `w _ = !₂[1]`, and `x = !₂[1]`,
the partition sum equals `2 * exp 1`, whereas `exp (2 * ⟪x, meanClusterWeight w⟫ / 1) = exp 2` is
strictly larger (`2 * exp 1 < exp 2`). -/
theorem counterexample_it16_exponent_factor :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)),
      ∑ i : Fin 2, Real.exp (⟪x, w i⟫_ℝ / 1) =
        (Fintype.card (Fin 2) : ℝ) * Real.exp (⟪x, meanClusterWeight w⟫_ℝ / 1) ∧
      ∑ i : Fin 2, Real.exp (⟪x, w i⟫_ℝ / 1) <
        Real.exp ((Fintype.card (Fin 2) : ℝ) * ⟪x, meanClusterWeight w⟫_ℝ / 1) := by
  let w : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[1]
  let x : EuclideanSpace ℝ (Fin 1) := !₂[1]
  have h1norm : ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    simp [EuclideanSpace.norm_eq]
  have hw_mean : meanClusterWeight w = !₂[1] := by
    ext i
    fin_cases i
    simp [meanClusterWeight_apply, w]
  have hinner : ⟪x, meanClusterWeight w⟫_ℝ = 1 := by
    rw [hw_mean]
    simp [x, h1norm]
  refine ⟨w, x, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, w, x, hinner, Fintype.card_fin, Nat.cast_ofNat,
      real_inner_self_eq_norm_sq, h1norm]
    norm_num
    ring
  · simp only [Fin.sum_univ_two, w, x, hinner, Fintype.card_fin, Nat.cast_ofNat]
    have hsum : Real.exp (⟪(!₂[1] : EuclideanSpace ℝ (Fin 1)), !₂[1]⟫_ℝ / 1) +
        Real.exp (⟪(!₂[1] : EuclideanSpace ℝ (Fin 1)), !₂[1]⟫_ℝ / 1) = 2 * Real.exp 1 := by
      simp [h1norm]
      ring
    rw [hsum]
    have hexp2 : Real.exp (2 * 1 / 1) = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) * 1 / 1 = 1 + 1 by norm_num, Real.exp_add]
    rw [hexp2]
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    exact mul_lt_mul_of_pos_right h2lt (Real.exp_pos 1)

end

end Papers.arxiv_2605_11870
