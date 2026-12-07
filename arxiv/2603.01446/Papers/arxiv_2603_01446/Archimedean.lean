module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"Non-Archimedean Tarski-Maligranda Inequalities", arXiv:2603.01446v2 (2026-05-11 e-print),
https://arxiv.org/abs/2603.01446v1. Original paper copyright (c) 2026 K. Mahesh Krishna,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Archimedean Tarski-Maligranda Inequalities

Formalization of the Abstract and Section 1 (Introduction) of K. Mahesh Krishna,
*Non-Archimedean Tarski-Maligranda Inequalities* (`arXiv:2603.01446v2`, 2026-05-11 e-print),
covering the classical reverse-triangle bound on `ℝ`, Tarski's 1930 identity on `ℝ`, its
failure on `ℂ`, Maligranda's 2008 Tarski-Maligranda inequalities in real and complex normed spaces,
and higher-dimensional strictness and equality-attainment examples.

## Main declarations

- `Papers.arxiv_2603_01446.real_abs_abs_sub_abs_le_min`: reverse-triangle minimum bound for real
  numbers.
- `Papers.arxiv_2603_01446.real_abs_abs_sub_abs_eq`: Tarski's 1930 identity on `ℝ`.
- `Papers.arxiv_2603_01446.complex_abs_norm_sub_norm_ne_one_I`: failure of Tarski's equality at
  `1` and `Complex.I`.
- `Papers.arxiv_2603_01446.complex_not_forall_abs_norm_sub_norm_eq`: negation of universal
  Tarski equality on `ℂ`.
- `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_add_sub`: lower Tarski-Maligranda bound in real
  seminormed spaces.
- `Papers.arxiv_2603_01446.norm_add_add_norm_sub_sub_le_min`: upper minimum bound in seminormed
  additive commutative groups.
- `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_add_sub_abs`: second Tarski-Maligranda
  inequality in real seminormed spaces.
- `Papers.arxiv_2603_01446.tarski_maligranda`: combined Tarski-Maligranda inequalities for real
  seminormed spaces.
- `Papers.arxiv_2603_01446.tarski_maligranda_rclike`: combined Tarski-Maligranda inequalities
  over any `RCLike` scalar field (covering both `ℝ` and `ℂ`).
- `Papers.arxiv_2603_01446.euclideanSpace_exists_strict_tarski_maligranda_fin_two`: nonzero
  vectors in `EuclideanSpace ℝ (Fin 2)` realizing strict inequality in both parts of the first
  Tarski-Maligranda chain.
- `Papers.arxiv_2603_01446.pi_exists_eq_and_strict_tarski_maligranda_fin_two`: linearly
  independent nonzero vectors in `Fin 2 → ℝ` (supremum norm) attaining equality on the left and
  strict inequality on the right.

## Source correspondence

- `arXiv:2603.01446v2` (2026-05-11 e-print), Abstract and Section 1:
  - Eq. (1): `Papers.arxiv_2603_01446.real_abs_abs_sub_abs_le_min`.
  - Abstract and Eq. (2): `Papers.arxiv_2603_01446.real_abs_abs_sub_abs_eq`.
  - Section 1 complex counterexample:
    `Papers.arxiv_2603_01446.complex_abs_norm_sub_norm_ne_one_I`,
    `Papers.arxiv_2603_01446.complex_not_forall_abs_norm_sub_norm_eq`.
  - Theorem 1.1, Eqs. (3) and (4):
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_add_sub`,
    `Papers.arxiv_2603_01446.norm_add_add_norm_sub_sub_le_min`,
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_add_sub_abs`,
    `Papers.arxiv_2603_01446.tarski_maligranda`,
    `Papers.arxiv_2603_01446.tarski_maligranda_rclike`.
  - Higher-dimensional strictness and attainment examples:
    `Papers.arxiv_2603_01446.euclideanSpace_exists_strict_tarski_maligranda_fin_two`,
    `Papers.arxiv_2603_01446.pi_exists_eq_and_strict_tarski_maligranda_fin_two`.
-/

public section

namespace Papers.arxiv_2603_01446

/-- Reverse-triangle minimum bound on `ℝ`: `|(|r| - |s|)| ≤ min |r - s| |r + s|` for all
`r s : ℝ`. -/
theorem real_abs_abs_sub_abs_le_min (r s : ℝ) : |(|r| - |s|)| ≤ min |r - s| |r + s| := by
  refine le_min (abs_abs_sub_abs_le r s) ?_
  simpa [sub_neg_eq_add, abs_neg] using abs_abs_sub_abs_le r (-s)

/-- Tarski's 1930 identity on `ℝ`: `|(|r| - |s|)| = |r - s| + |r + s| - (|r| + |s|)` for all
`r s : ℝ`. -/
theorem real_abs_abs_sub_abs_eq (r s : ℝ) :
    |(|r| - |s|)| = |r - s| + |r + s| - (|r| + |s|) := by
  rcases le_total 0 r with hr | hr <;> rcases le_total 0 s with hs | hs
  · have hrs : 0 ≤ r + s := add_nonneg hr hs
    rw [abs_of_nonneg hr, abs_of_nonneg hs, abs_of_nonneg hrs]
    ring
  · have hrs : 0 ≤ r - s := sub_nonneg.mpr (hs.trans hr)
    rw [abs_of_nonneg hr, abs_of_nonpos hs, abs_of_nonneg hrs, sub_neg_eq_add]
    ring
  · have hrs : r - s ≤ 0 := sub_nonpos.mpr (hr.trans hs)
    rw [abs_of_nonpos hr, abs_of_nonneg hs, abs_of_nonpos hrs]
    have hadd : |-r - s| = |r + s| := by
      rw [show (-r - s : ℝ) = -(r + s) by ring, abs_neg]
    rw [hadd]
    ring
  · have hrs : r + s ≤ 0 := add_nonpos hr hs
    rw [abs_of_nonpos hr, abs_of_nonpos hs, abs_of_nonpos hrs]
    have hsub : |-r - -s| = |r - s| := by
      rw [show (-r - -s : ℝ) = -(r - s) by ring, abs_neg]
    rw [hsub]
    ring

/-- Tarski's equality fails on `ℂ` at `z = 1` and `w = Complex.I`. -/
theorem complex_abs_norm_sub_norm_ne_one_I :
    |‖(1 : ℂ)‖ - ‖Complex.I‖| ≠
      ‖(1 : ℂ) - Complex.I‖ + ‖(1 : ℂ) + Complex.I‖ - (‖(1 : ℂ)‖ + ‖Complex.I‖) := by
  have hsub : ‖(1 : ℂ) - Complex.I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    norm_num
  have hadd : ‖(1 : ℂ) + Complex.I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    norm_num
  have hsqrt : (1 : ℝ) < √2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [hsub, hadd, norm_one, Complex.norm_I]
  intro heq
  norm_num at heq
  linarith

/-- Tarski's real-line identity does not hold universally on `ℂ`. -/
theorem complex_not_forall_abs_norm_sub_norm_eq :
    ¬ ∀ z w : ℂ, |‖z‖ - ‖w‖| = ‖z - w‖ + ‖z + w‖ - (‖z‖ + ‖w‖) :=
  fun h ↦ complex_abs_norm_sub_norm_ne_one_I (h 1 Complex.I)

/-- Lower Tarski-Maligranda inequality in any real seminormed space:
`|‖x‖ - ‖y‖| ≤ ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖)` for all `x y : X`. -/
theorem abs_norm_sub_norm_le_add_sub {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) :
    |‖x‖ - ‖y‖| ≤ ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) := by
  have hx : 2 * ‖x‖ ≤ ‖x + y‖ + ‖x - y‖ := by
    calc
      2 * ‖x‖ = ‖(2 : ℝ) • x‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = ‖(x + y) + (x - y)‖ := by rw [show (x + y) + (x - y) = (2 : ℝ) • x by module]
      _ ≤ ‖x + y‖ + ‖x - y‖ := norm_add_le _ _
  have hy : 2 * ‖y‖ ≤ ‖x + y‖ + ‖x - y‖ := by
    calc
      2 * ‖y‖ = ‖(2 : ℝ) • y‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = ‖(x + y) - (x - y)‖ := by rw [show (x + y) - (x - y) = (2 : ℝ) • y by module]
      _ ≤ ‖x + y‖ + ‖x - y‖ := norm_sub_le _ _
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Upper Tarski-Maligranda minimum bound in any seminormed additive commutative group:
`‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) ≤ min ‖x - y‖ ‖x + y‖` for all `x y : X`. -/
theorem norm_add_add_norm_sub_sub_le_min {X : Type*} [SeminormedAddCommGroup X] (x y : X) :
    ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) ≤ min ‖x - y‖ ‖x + y‖ := by
  refine le_min ?_ ?_
  · linarith [norm_add_le x y]
  · linarith [norm_sub_le x y]

/-- Second Tarski-Maligranda inequality in any real seminormed space:
`|‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - |‖x + y‖ - ‖x - y‖|` for all `x y : X`. -/
theorem abs_norm_sub_norm_le_add_sub_abs {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) :
    |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - |‖x + y‖ - ‖x - y‖| := by
  have hx : |‖x + y‖ - ‖x - y‖| ≤ 2 * ‖x‖ := by
    calc
      |‖x + y‖ - ‖x - y‖| = |‖x + y‖ - ‖y - x‖| := by rw [norm_sub_rev x y]
      _ ≤ ‖(x + y) - (y - x)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(2 : ℝ) • x‖ := by rw [show (x + y) - (y - x) = (2 : ℝ) • x by module]
      _ = 2 * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hy : |‖x + y‖ - ‖x - y‖| ≤ 2 * ‖y‖ := by
    calc
      |‖x + y‖ - ‖x - y‖| ≤ ‖(x + y) - (x - y)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(2 : ℝ) • y‖ := by rw [show (x + y) - (x - y) = (2 : ℝ) • y by module]
      _ = 2 * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Maligranda's Tarski-Maligranda inequalities in any real seminormed space `X`. -/
theorem tarski_maligranda {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (x y : X) :
    (|‖x‖ - ‖y‖| ≤ ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) ∧
      ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) ≤ min ‖x - y‖ ‖x + y‖) ∧
      |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - |‖x + y‖ - ‖x - y‖| :=
  ⟨⟨abs_norm_sub_norm_le_add_sub x y, norm_add_add_norm_sub_sub_le_min x y⟩,
    abs_norm_sub_norm_le_add_sub_abs x y⟩

/-- Maligranda's Tarski-Maligranda inequalities in any seminormed space over an `RCLike` scalar
field `𝕜` (covering both `ℝ` and `ℂ`). -/
theorem tarski_maligranda_rclike {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x y : X) :
    (|‖x‖ - ‖y‖| ≤ ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) ∧
      ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) ≤ min ‖x - y‖ ‖x + y‖) ∧
      |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - |‖x + y‖ - ‖x - y‖| := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  exact tarski_maligranda x y

private lemma euclideanSpace_norm_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- On `EuclideanSpace ℝ (Fin 2)`, nonzero orthogonal unit vectors satisfy strict inequalities in
both parts of the first Tarski-Maligranda chain. -/
theorem euclideanSpace_exists_strict_tarski_maligranda_fin_two :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ 0 ∧ y ≠ 0 ∧
      |‖x‖ - ‖y‖| < ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) ∧
      ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) < min ‖x - y‖ ‖x + y‖ := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hx0 : x ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x] at h0
  have hy0 : y ≠ 0 := by
    intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [y] at h1
  have hx : ‖x‖ = 1 := by
    rw [euclideanSpace_norm_fin_two]
    simp [x]
  have hy : ‖y‖ = 1 := by
    rw [euclideanSpace_norm_fin_two]
    simp [y]
  have hadd : ‖x + y‖ = √2 := by
    rw [euclideanSpace_norm_fin_two]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_zero, zero_add, one_pow, x, y]
    norm_num
  have hsub : ‖x - y‖ = √2 := by
    rw [euclideanSpace_norm_fin_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_zero, zero_sub, one_pow, even_two, Even.neg_pow, x, y]
    norm_num
  have hsqrt1 : (1 : ℝ) < √2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsqrt2 : √2 < (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine ⟨x, y, hx0, hy0, ?_, ?_⟩
  · rw [hx, hy, hadd, hsub]
    norm_num
    linarith
  · rw [hx, hy, hadd, hsub, min_self]
    linarith

private lemma pi_norm_fin_two (f : Fin 2 → ℝ) : ‖f‖ = max |f 0| |f 1| := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr ?_
    exact Fin.forall_fin_two.mpr
      ⟨by simp only [Real.norm_eq_abs, le_max_left],
       by simp only [Real.norm_eq_abs, le_max_right]⟩
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm f 0
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm f 1

/-- On `Fin 2 → ℝ` equipped with the supremum norm, the standard basis vectors are linearly
independent and nonzero, attain equality in the lower Tarski-Maligranda bound, and satisfy a strict
upper minimum bound. -/
theorem pi_exists_eq_and_strict_tarski_maligranda_fin_two :
    ∃ x y : Fin 2 → ℝ,
      LinearIndependent ℝ ![x, y] ∧
      x ≠ 0 ∧ y ≠ 0 ∧
      |‖x‖ - ‖y‖| = ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) ∧
      ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) < min ‖x - y‖ ‖x + y‖ := by
  let x : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![0, 1]
  have hli : LinearIndependent ℝ ![x, y] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    rw [Fin.sum_univ_two] at hg
    have hg0 : g 0 = 0 := by simpa [x, y] using congr_fun hg 0
    have hg1 : g 1 = 0 := by simpa [x, y] using congr_fun hg 1
    exact Fin.forall_fin_two.mpr ⟨hg0, hg1⟩
  have hx0 : x ≠ 0 := fun h ↦ by simpa [x] using congr_fun h 0
  have hy0 : y ≠ 0 := fun h ↦ by simpa [y] using congr_fun h 1
  have hx : ‖x‖ = 1 := by rw [pi_norm_fin_two]; norm_num [x]
  have hy : ‖y‖ = 1 := by rw [pi_norm_fin_two]; norm_num [y]
  have hadd : ‖x + y‖ = 1 := by rw [pi_norm_fin_two]; norm_num [x, y]
  have hsub : ‖x - y‖ = 1 := by rw [pi_norm_fin_two]; norm_num [x, y]
  refine ⟨x, y, hli, hx0, hy0, ?_, ?_⟩
  · rw [hx, hy, hadd, hsub]; norm_num
  · rw [hx, hy, hadd, hsub]; norm_num

end Papers.arxiv_2603_01446

end
