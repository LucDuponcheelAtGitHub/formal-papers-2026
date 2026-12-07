module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Demmel, Greg Henry, Igor Kozachenko,
   Julien Langou, Xiaoye Sherry Li, Jason Riedy, Jackson Vanover, "How to grade the accuracy of
   the BLAS", arXiv:2609.12307 (v1), https://arxiv.org/abs/2609.12307. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12307.TiledCholesky

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2 Grade C vs. Grade A Separation Counterexample

Formalization of the Grade `C` versus Grade `A` separation counterexample for Algorithm 1 and
Theorem 2 of Demmel et al., "How to grade the accuracy of the BLAS" (`arXiv:2609.12307v1`), proved
under standard Lean axioms. (See `TiledCholeskyBinary64Witness` for the `Fin 4` IEEE-754 binary64
joint non-vacuity witness.)

## Main declarations

- **Theorem 2 Grade `C` vs Grade `A` separation**: `sepFactorB`, `sepMatA`, `sepGradeCGemm`,
  `sepGradeCTrsm`, `isGemmGradeC_sepGradeCGemm`, `not_isGemmGradeB_sepGradeCGemm`,
  `isTrsmGradeC_sepGradeCTrsm`, `not_isTrsmGradeB_sepGradeCTrsm`, and
  `theorem_two_gradeC_fails_gradeA`.

## Source correspondence

- `main_v3_long-version.tex` (`arXiv:2609.12307v1`), Section 8
  (`\label{sec:LUQRChol}`), lines 2637–2848: Theorem 2 (`\label{eqn:CholBndC}`,
  `\label{eqn:CholBndA}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_12307

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open FloatingPoint

/-! ### Part 1: Theorem 2 Grade `C` vs Grade `A` Separation Counterexample -/

section GradeCSeparation

/-- Upper-triangular factor `B` on `Fin 4` producing a coupled, ill-conditioned `2 × 2` tiled SPD
matrix `sepMatA M = Bᵀ * B` whose equilibrated condition number remains bounded independently of
`M`. -/
noncomputable def sepFactorB (M : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1 / 2, M / 2, 0], ![0, 1, 0, 0], ![0, 0, M, 0], ![0, 0, 0, 1]]

/-- Definitional expansion of `sepFactorB`. -/
theorem sepFactorB_def (M : ℝ) : sepFactorB M =
    Matrix.of ![![1, 1 / 2, M / 2, 0], ![0, 1, 0, 0], ![0, 0, M, 0], ![0, 0, 0, 1]] := by rfl

/-- Entrywise expansion of `sepFactorB`. -/
@[simp, grind =] theorem sepFactorB_apply (M : ℝ) (i j : Fin 4) : sepFactorB M i j =
    ![![1, 1 / 2, M / 2, 0], ![0, 1, 0, 0], ![0, 0, M, 0], ![0, 0, 0, 1]] i j := by rfl

/-- Coupled non-diagonal `Fin 4` SPD test matrix `(sepFactorB M)ᵀ * sepFactorB M`. -/
noncomputable def sepMatA (M : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := (sepFactorB M)ᵀ * sepFactorB M

/-- Definitional expansion of `sepMatA`. -/
theorem sepMatA_def (M : ℝ) : sepMatA M = (sepFactorB M)ᵀ * sepFactorB M := by rfl

private theorem sepMatA_entries (M : ℝ) :
    sepMatA M 0 0 = 1 ∧ sepMatA M 0 1 = 1 / 2 ∧ sepMatA M 0 2 = M / 2 ∧ sepMatA M 0 3 = 0 ∧
    sepMatA M 1 0 = 1 / 2 ∧ sepMatA M 1 1 = 5 / 4 ∧ sepMatA M 1 2 = M / 4 ∧ sepMatA M 1 3 = 0 ∧
    sepMatA M 2 0 = M / 2 ∧ sepMatA M 2 1 = M / 4 ∧ sepMatA M 2 2 = 5 / 4 * M ^ 2 ∧
      sepMatA M 2 3 = 0 ∧
    sepMatA M 3 0 = 0 ∧ sepMatA M 3 1 = 0 ∧ sepMatA M 3 2 = 0 ∧ sepMatA M 3 3 = 1 := by
  simp only [sepMatA_def, Matrix.mul_apply, Matrix.transpose_apply, sepFactorB_apply,
    Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- `sepMatA M` is positive definite whenever `M ≠ 0`. -/
theorem sepMatA_posDef {M : ℝ} (hM : M ≠ 0) : (sepMatA M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self _)) fun x hx ↦ ?_
  have hexp : star x ⬝ᵥ (sepMatA M *ᵥ x) =
      (x 0 + 1 / 2 * x 1 + M / 2 * x 2) ^ 2 + x 1 ^ 2 + (M * x 2) ^ 2 + x 3 ^ 2 := by
    simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four, sepMatA_def,
      Matrix.mul_apply, Matrix.transpose_apply, sepFactorB_apply]; ring
  rw [hexp]; by_contra! hle; apply hx
  have hs0 : 0 ≤ (x 0 + 1 / 2 * x 1 + M / 2 * x 2) ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (M * x 2) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ x 3 ^ 2 := sq_nonneg _
  have hx3 : x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx2 : x 2 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))).resolve_left hM
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx0 : x 0 = 0 := by
    have h0 : x 0 + 1 / 2 * x 1 + M / 2 * x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [hx1, hx2] at h0; linarith
  ext i; fin_cases i <;> first | exact hx0 | exact hx1 | exact hx2 | exact hx3

private noncomputable def sepFactorBInv (M : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -(1 / 2), -(1 / 2), 0], ![0, 1, 0, 0], ![0, 0, M⁻¹, 0], ![0, 0, 0, 1]]

private theorem sepFactorB_mul_inv {M : ℝ} (hM : M ≠ 0) :
    sepFactorB M * sepFactorBInv M = 1 ∧ sepFactorBInv M * sepFactorB M = 1 := by
  constructor <;>
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, sepFactorB_apply, sepFactorBInv,
        Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;>
      first | (field_simp [hM]; done) | (field_simp [hM]; ring)

private theorem sepMatA_inv_eq {M : ℝ} (hM : M ≠ 0) :
    (sepMatA M)⁻¹ = sepFactorBInv M * (sepFactorBInv M)ᵀ := by
  obtain ⟨hR, hL⟩ := sepFactorB_mul_inv hM
  refine Matrix.inv_eq_right_inv ?_
  calc sepMatA M * (sepFactorBInv M * (sepFactorBInv M)ᵀ)
      = (sepFactorB M)ᵀ * (sepFactorB M * sepFactorBInv M) * (sepFactorBInv M)ᵀ := by
        rw [sepMatA_def]; simp only [Matrix.mul_assoc]
    _ = (sepFactorBInv M * sepFactorB M)ᵀ := by
        rw [hR, Matrix.mul_one, Matrix.transpose_mul]
    _ = 1 := by rw [hL, Matrix.transpose_one]

/-- Quadratic condition-number upper bound `(sepMatA M).l2CondNumber ≤ 80 * M ^ 2` for `1 ≤ M`. -/
theorem sepMatA_cond_le {M : ℝ} (hM : 1 ≤ M) : (sepMatA M).l2CondNumber ≤ 80 * M ^ 2 := by
  have hM0 : M ≠ 0 := by linarith
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    sepMatA_entries M
  have h1_le : (1 : ℝ) ≤ 5 / 4 * M ^ 2 := by linarith only [hM2]
  have hM_le : M ≤ 5 / 4 * M ^ 2 := by nlinarith only [hM]
  have hmaxA : Matrix.maxNorm (sepMatA M) ≤ 5 / 4 * M ^ 2 :=
    (Matrix.maxNorm_le_iff (by positivity)).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, h00, h01, h02, h03, h10, h11, h12, h13,
          h20, h21, h22, h23, h30, h31, h32, h33] <;>
        exact abs_le.mpr ⟨by linarith only [hM, hM2, h1_le, hM_le],
          by linarith only [hM, hM2, h1_le, hM_le]⟩
  have hrt4 : Real.sqrt (((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 4 := by
    rw [show (((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAnorm : ‖sepMatA M‖ ≤ 5 * M ^ 2 :=
    (l2_opNorm_le_sqrt_mul_maxNorm _).trans (by rw [hrt4]; nlinarith)
  have hmaxBinv : Matrix.maxNorm (sepFactorBInv M) ≤ 1 :=
    (Matrix.maxNorm_le_iff zero_le_one).mpr fun i j ↦ by
      have hMinv : |M|⁻¹ ≤ 1 := by
        rw [abs_of_pos (by linarith)]; exact inv_le_one_of_one_le₀ hM
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, sepFactorBInv, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, abs_zero, abs_one, abs_neg, abs_inv] <;>
        first | exact hMinv | norm_num
  have hBnorm : ‖sepFactorBInv M‖ ≤ 4 :=
    (l2_opNorm_le_sqrt_mul_maxNorm _).trans (by rw [hrt4]; nlinarith)
  have hAinv_norm : ‖(sepMatA M)⁻¹‖ ≤ 16 := by
    rw [sepMatA_inv_eq hM0]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hBnorm
      ((Matrix.l2_opNorm_transpose _).le.trans hBnorm) (norm_nonneg _) (by norm_num)).trans
      (by norm_num))
  rw [Matrix.l2CondNumber_def]
  exact (mul_le_mul hAnorm hAinv_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Equilibrated condition number bound `(cholScaled (sepMatA M)).l2CondNumber ≤ 256`,
independent of `M ≥ 1`. -/
theorem cholScaled_sepMatA_cond_le {M : ℝ} (hM : 1 ≤ M) :
    (cholScaled (sepMatA M)).l2CondNumber ≤ 256 := by
  have hM0 : M ≠ 0 := by linarith
  have hA := sepMatA_posDef hM0
  let D := cholDiag (sepMatA M); let H := cholScaled (sepMatA M)
  have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp (isUnit_cholDiag hA)
  have hA_det : IsUnit (sepMatA M).det := (sepMatA M).isUnit_iff_isUnit_det.mp hA.isUnit
  have hDT : Dᵀ = D := (cholDiag_isSymm (sepMatA M)).eq
  have hHinv_eq : H⁻¹ = (D * sepFactorBInv M) * (D * sepFactorBInv M)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc H * ((D * sepFactorBInv M) * (D * sepFactorBInv M)ᵀ)
        = D⁻¹ * (sepMatA M * (D⁻¹ * D) * (sepFactorBInv M * (sepFactorBInv M)ᵀ)) * D := by
          rw [show H = D⁻¹ * sepMatA M * D⁻¹ from cholScaled_def _]
          rw [Matrix.transpose_mul, hDT]; simp only [Matrix.mul_assoc]
      _ = D⁻¹ * (sepMatA M * (sepMatA M)⁻¹) * D := by
          rw [Matrix.nonsing_inv_mul D hD_det, Matrix.mul_one, sepMatA_inv_eq hM0]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hA_det, Matrix.mul_one,
            Matrix.nonsing_inv_mul D hD_det]
  obtain ⟨h00, _, _, _, _, h11, _, _, _, _, h22, _, _, _, _, h33⟩ := sepMatA_entries M
  have hsqrt54 : Real.sqrt (5 / 4) ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (5 / 4 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have hs0 : Real.sqrt (sepMatA M 0 0) = 1 := by rw [h00, Real.sqrt_one]
  have hs1 : Real.sqrt (sepMatA M 1 1) = Real.sqrt (5 / 4) := by rw [h11]
  have hs2 : Real.sqrt (sepMatA M 2 2) = Real.sqrt (5 / 4) * M := by
    rw [h22, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
  have hs3 : Real.sqrt (sepMatA M 3 3) = 1 := by rw [h33, Real.sqrt_one]
  have hBinv_le : ∀ i j : Fin 4, |sepFactorBInv M i j| ≤ 1 := fun i j ↦ by
    have hMinv : |M|⁻¹ ≤ 1 := by
      rw [abs_of_pos (by linarith)]; exact inv_le_one_of_one_le₀ hM
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, sepFactorBInv, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, abs_zero, abs_one, abs_neg, abs_inv] <;>
      first | exact hMinv | norm_num
  have hBinv2 : sepFactorBInv M 2 0 = 0 ∧ sepFactorBInv M 2 1 = 0 ∧
      sepFactorBInv M 2 2 = M⁻¹ ∧ sepFactorBInv M 2 3 = 0 := by
    simp only [sepFactorBInv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, and_self]
  have hmaxDB : Matrix.maxNorm (D * sepFactorBInv M) ≤ 2 :=
    (Matrix.maxNorm_le_iff (by norm_num)).mpr fun i j ↦ by
      dsimp only [D]
      rw [cholDiag_def, Matrix.diagonal_mul, abs_mul]
      fin_cases i <;> simp only [Fin.reduceFinMk]
      · rw [hs0, abs_one, one_mul]; exact (hBinv_le 0 j).trans (by norm_num)
      · rw [hs1, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul hsqrt54 (hBinv_le 1 j) (abs_nonneg _) (by norm_num)).trans (by norm_num)
      · rw [hs2]
        fin_cases j <;> simp only [Fin.reduceFinMk]
        · rw [hBinv2.1, abs_zero, mul_zero]; norm_num
        · rw [hBinv2.2.1, abs_zero, mul_zero]; norm_num
        · rw [hBinv2.2.2.1, abs_mul, abs_inv, mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hM0),
            mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hsqrt54
        · rw [hBinv2.2.2.2, abs_zero, mul_zero]; norm_num
      · rw [hs3, abs_one, one_mul]; exact (hBinv_le 3 j).trans (by norm_num)
  have hrt4 : Real.sqrt (((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 4 := by
    rw [show (((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hDB_norm : ‖D * sepFactorBInv M‖ ≤ 8 :=
    (l2_opNorm_le_sqrt_mul_maxNorm _).trans (by rw [hrt4]; nlinarith)
  have hHinv_norm : ‖H⁻¹‖ ≤ 64 := by
    rw [hHinv_eq]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hDB_norm
      ((Matrix.l2_opNorm_transpose _).le.trans hDB_norm) (norm_nonneg _) (by norm_num)).trans
      (by norm_num))
  rw [Matrix.l2CondNumber_def]
  exact (mul_le_mul (l2_opNorm_cholScaled_le hA) hHinv_norm (norm_nonneg _) (by norm_num)).trans
    (by norm_num)

/-- Grade `C` matrix multiplication perturbing entry `(1, 1)` by `-eps * maxNorm X * maxNorm Y`. -/
noncomputable def sepGradeCGemm (eps : ℝ) {p q r : ℕ}
    (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ) : Matrix (Fin p) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 1 ∧ j.val = 1 then (X * Y) i j - eps * Matrix.maxNorm X * Matrix.maxNorm Y
    else (X * Y) i j

/-- Definitional entrywise formula for `sepGradeCGemm`. -/
@[simp, grind =] theorem sepGradeCGemm_apply (eps : ℝ) {p q r : ℕ}
    (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ) (i : Fin p) (j : Fin r) :
    sepGradeCGemm eps X Y i j =
      if i.val = 1 ∧ j.val = 1 then (X * Y) i j - eps * Matrix.maxNorm X * Matrix.maxNorm Y
      else (X * Y) i j := by rfl

/-- `sepGradeCGemm eps` satisfies `IsGemmGradeC 1 eps` universally across dimensions. -/
theorem isGemmGradeC_sepGradeCGemm {eps : ℝ} (heps : 0 ≤ eps) {p q r : ℕ}
    (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ) :
    IsGemmGradeC 1 eps X Y (sepGradeCGemm eps X Y) := by
  have hnn : 0 ≤ 1 * eps * (Matrix.maxNorm X * Matrix.maxNorm Y) :=
    mul_nonneg (mul_nonneg zero_le_one heps)
      (mul_nonneg (Matrix.maxNorm_nonneg X) (Matrix.maxNorm_nonneg Y))
  rw [isGemmGradeC_iff, Matrix.maxNorm_le_iff hnn]
  intro i j; rw [gemmError_apply, sepGradeCGemm_apply]; split_ifs
  · rw [show (X * Y) i j - eps * X.maxNorm * Y.maxNorm - (X * Y) i j =
      -(eps * X.maxNorm * Y.maxNorm) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg heps (Matrix.maxNorm_nonneg X))
        (Matrix.maxNorm_nonneg Y))]; linarith
  · rw [sub_self, abs_zero]; exact hnn

/-- `sepGradeCGemm eps` fails `IsGemmGradeB f eps` for every `f : ℝ` when `0 < eps`. -/
theorem not_isGemmGradeB_sepGradeCGemm {eps : ℝ} (heps : 0 < eps) (f : ℝ) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsGemmGradeB f eps X Xᵀ (sepGradeCGemm eps X Xᵀ) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨X, fun hB ↦ ?_⟩
  have h11 := (isGemmGradeB_iff f eps X Xᵀ (sepGradeCGemm eps X Xᵀ)).mp hB 1 1
  have hmax : Matrix.maxNorm X = 1 := le_antisymm
    ((Matrix.maxNorm_le_iff zero_le_one).mpr fun i j ↦ by simp [X]; split_ifs <;> norm_num)
    (by simpa [X] using Matrix.abs_apply_le_maxNorm X 0 0)
  have hmaxT : Matrix.maxNorm Xᵀ = 1 := le_antisymm
    ((Matrix.maxNorm_le_iff zero_le_one).mpr fun i j ↦ by simp [X]; split_ifs <;> norm_num)
    (by simpa [X] using Matrix.abs_apply_le_maxNorm Xᵀ 0 0)
  have hrow1 : rowmax (Matrix.entryAbs X) 1 = 0 := by
    rw [rowmax_def]; apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ ↦ by simp [X]
    · exact Matrix.entryAbs_nonneg X 1 0 |>.trans (Finset.le_sup' _ (Finset.mem_univ 0))
  have h11_eq : (1 : Fin 2).val = 1 ∧ (1 : Fin 2).val = 1 := ⟨rfl, rfl⟩
  rw [gemmError_apply, sepGradeCGemm_apply, hmax, hmaxT, hrow1] at h11
  simp only [h11_eq, and_self, ↓reduceIte, mul_one, zero_mul, mul_zero] at h11
  rw [show (X * Xᵀ) 1 1 - eps - (X * Xᵀ) 1 1 = -eps by ring, abs_neg, abs_of_pos heps] at h11
  linarith

/-- Grade `C` triangular solve perturbing `X₀ = L⁻¹ * B` at entry `(1, 0)` on `2 × 2` blocks. -/
noncomputable def sepGradeCTrsm (eps : ℝ) {p q : ℕ}
    (L : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  let X₀ := L⁻¹ * B
  if hp : p = 2 then
    if hq : q = 2 then
      let i₁ : Fin p := ⟨1, by omega⟩; let j₀ : Fin q := ⟨0, by omega⟩
      let s : ℝ := if 0 ≤ X₀ i₁ j₀ then 1 else -1
      let σ : ℝ := if 0 ≤ L i₁ i₁ then 1 else -1
      Matrix.of fun i j ↦
        if i = i₁ ∧ j = j₀ ∧ L i₁ i₁ ≠ 0 then
          X₀ i j + (s * σ / L i₁ i₁) * ((eps / 4) * Matrix.maxNorm L * Matrix.maxNorm X₀)
        else X₀ i j
    else X₀
  else X₀

/-- `sepGradeCTrsm eps` satisfies `IsTrsmGradeC 1 eps` for all invertible lower-triangular `L`. -/
theorem isTrsmGradeC_sepGradeCTrsm {eps : ℝ} (heps : 0 ≤ eps) {p q : ℕ}
    (L : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (hLtri : L.IsLowerTriangular) (hLdiag : ∀ i, L i i ≠ 0) :
    IsTrsmGradeC 1 eps L B (sepGradeCTrsm eps L B) := by
  have hL_unit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L hLtri]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hLdiag i).isUnit
  have hL_det : IsUnit L.det := L.isUnit_iff_isUnit_det.mp hL_unit
  let X₀ := L⁻¹ * B
  have hLX₀ : L * X₀ = B := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hL_det,
    Matrix.one_mul]
  by_cases hp : p = 2
  · by_cases hq : q = 2
    · subst hp hq; let i₁ : Fin 2 := 1; let j₀ : Fin 2 := 0
      let s : ℝ := if 0 ≤ X₀ i₁ j₀ then 1 else -1
      let σ : ℝ := if 0 ≤ L i₁ i₁ then 1 else -1
      let δ : ℝ := (eps / 4) * Matrix.maxNorm L * Matrix.maxNorm X₀
      have hδ0 : 0 ≤ δ := mul_nonneg (mul_nonneg (div_nonneg heps (by norm_num))
        (Matrix.maxNorm_nonneg _)) (Matrix.maxNorm_nonneg _)
      let ΔX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
        if i = i₁ ∧ j = j₀ then (s * σ / L i₁ i₁) * δ else 0
      have hXhat_eq : sepGradeCTrsm eps L B = X₀ + ΔX := by
        ext i j; dsimp only [sepGradeCTrsm]; simp only [↓reduceDIte]
        simp only [Matrix.add_apply, Matrix.of_apply, ΔX, i₁, j₀]
        have hi₁ : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
        have hj₀ : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hi₁, hj₀]
        by_cases h : i = 1 ∧ j = 0
        · simp only [h, hLdiag 1, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; rfl
        · have h' : ¬(i = 1 ∧ j = 0 ∧ L 1 1 ≠ 0) := fun hc ↦ h ⟨hc.1, hc.2.1⟩
          simp only [h, h', ↓reduceIte, add_zero]; rfl
      have hres_eq : trsmResidual L B (sepGradeCTrsm eps L B) = -(L * ΔX) := by
        rw [trsmResidual_def, hXhat_eq, Matrix.mul_add, hLX₀]; abel
      have hσ_abs : σ * L i₁ i₁ = |L i₁ i₁| := by
        dsimp [σ]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      have hLΔX : ∀ r c : Fin 2, |(L * ΔX) r c| ≤ δ := fun r c ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases r <;> fin_cases c <;> simp only [Fin.reduceFinMk]
        · have hL01 : L 0 1 = 0 := hLtri (by decide : (0 : Fin 2) < 1)
          have hz : L 0 0 * ΔX 0 0 + L 0 1 * ΔX 1 0 = 0 := by simp [ΔX, hL01, i₁, j₀]
          rw [hz, abs_zero]; exact hδ0
        · have hz : L 0 0 * ΔX 0 1 + L 0 1 * ΔX 1 1 = 0 := by simp [ΔX, i₁, j₀]
          rw [hz, abs_zero]; exact hδ0
        · simp only [ΔX, Matrix.of_apply, i₁, j₀, Fin.isValue, zero_ne_one,
            false_and, ↓reduceIte, mul_zero, zero_add, and_self]
          rw [← mul_assoc, show L 1 1 * (s * σ / L 1 1) = s * σ by field_simp [hLdiag 1],
            mul_assoc, abs_mul, abs_mul, ← mul_assoc |s| |σ|,
            show |s| * |σ| = 1 by dsimp [s, σ]; split_ifs <;> norm_num,
            one_mul, abs_of_nonneg hδ0]
        · have hz : L 1 0 * ΔX 0 1 + L 1 1 * ΔX 1 1 = 0 := by simp [ΔX, i₁, j₀]
          rw [hz, abs_zero]; exact hδ0
      have hX₀_le : Matrix.maxNorm X₀ ≤ Matrix.maxNorm (sepGradeCTrsm eps L B) := by
        refine (Matrix.maxNorm_le_iff (Matrix.maxNorm_nonneg _)).mpr fun i j ↦ ?_
        by_cases hij : i = i₁ ∧ j = j₀
        · rcases hij with ⟨rfl, rfl⟩
          have hsign : 0 ≤ X₀ i₁ j₀ * ΔX i₁ j₀ := by
            have hdiv_pos : 0 < σ / L i₁ i₁ := by
              rw [show σ / L i₁ i₁ = (σ * L i₁ i₁) / (L i₁ i₁) ^ 2 by field_simp [hLdiag i₁],
                hσ_abs]
              exact div_pos (abs_pos.mpr (hLdiag i₁)) (sq_pos_of_ne_zero (hLdiag i₁))
            have h1 : 0 ≤ X₀ i₁ j₀ * s := by dsimp [s]; split_ifs <;> nlinarith
            have heq : X₀ i₁ j₀ * ΔX i₁ j₀ = (X₀ i₁ j₀ * s) * ((σ / L i₁ i₁) * δ) := by
              simp only [ΔX, Matrix.of_apply, and_self, ↓reduceIte]; ring
            rw [heq]; exact mul_nonneg h1 (mul_nonneg hdiv_pos.le hδ0)
          have habs : |X₀ i₁ j₀| ≤ |X₀ i₁ j₀ + ΔX i₁ j₀| := by
            rcases lt_trichotomy (X₀ i₁ j₀) 0 with h | h | h
            · have hΔ : ΔX i₁ j₀ ≤ 0 := by
                by_contra! hgt; linarith [mul_neg_of_neg_of_pos h hgt]
              rw [abs_of_neg h, abs_of_nonpos (by linarith)]; linarith
            · rw [h, abs_zero]; exact abs_nonneg _
            · have hΔ : 0 ≤ ΔX i₁ j₀ := by
                by_contra! hlt; linarith [mul_neg_of_pos_of_neg h hlt]
              rw [abs_of_pos h, abs_of_pos (by linarith)]; linarith
          exact habs.trans (by
            rw [← Matrix.add_apply X₀ ΔX, ← hXhat_eq]; exact Matrix.abs_apply_le_maxNorm _ i₁ j₀)
        · have heq : X₀ i j = sepGradeCTrsm eps L B i j := by
            rw [hXhat_eq, Matrix.add_apply]; simp [ΔX, hij]
          rw [heq]; exact Matrix.abs_apply_le_maxNorm _ i j
      have hnn : 0 ≤ 1 * eps * (Matrix.maxNorm L * Matrix.maxNorm (sepGradeCTrsm eps L B)) :=
        mul_nonneg (mul_nonneg zero_le_one heps)
          (mul_nonneg (Matrix.maxNorm_nonneg _) (Matrix.maxNorm_nonneg _))
      rw [isTrsmGradeC_iff, hres_eq, Matrix.maxNorm_neg, Matrix.maxNorm_le_iff hnn]
      intro r c; refine (hLΔX r c).trans ?_
      have h1 : (eps / 4) * L.maxNorm * X₀.maxNorm ≤ 1 * eps * (L.maxNorm * X₀.maxNorm) := by
        nlinarith [mul_nonneg (Matrix.maxNorm_nonneg L) (Matrix.maxNorm_nonneg X₀)]
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX₀_le
        (Matrix.maxNorm_nonneg L)) (mul_nonneg zero_le_one heps))
    · have heq : sepGradeCTrsm eps L B = X₀ := by
        dsimp only [sepGradeCTrsm]; simp only [hp, hq, ↓reduceDIte]; rfl
      rw [isTrsmGradeC_iff, trsmResidual_def, heq, hLX₀, sub_self, Matrix.maxNorm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one heps)
        (mul_nonneg (Matrix.maxNorm_nonneg _) (Matrix.maxNorm_nonneg _))
  · have heq : sepGradeCTrsm eps L B = X₀ := by
      dsimp only [sepGradeCTrsm]; simp only [hp, ↓reduceDIte]; rfl
    rw [isTrsmGradeC_iff, trsmResidual_def, heq, hLX₀, sub_self, Matrix.maxNorm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one heps)
      (mul_nonneg (Matrix.maxNorm_nonneg _) (Matrix.maxNorm_nonneg _))

/-- `sepGradeCTrsm eps` fails `IsTrsmGradeB f eps` whenever `0 < eps` and `f * eps < 1`. -/
theorem not_isTrsmGradeB_sepGradeCTrsm {eps f : ℝ} (heps : 0 < eps)
    (hfe : f * eps < 1) :
    ∃ L B : Matrix (Fin 2) (Fin 2) ℝ, L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧
      ¬ IsTrsmGradeB f eps L B (sepGradeCTrsm eps L B) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨L, B, fun _ _ h ↦ Matrix.one_apply_ne (OrderDual.toDual_lt_toDual.mp h).ne,
    fun i ↦ by simp [L], fun hB ↦ ?_⟩
  have hX₀ : L⁻¹ * B = B := by rw [inv_one, Matrix.one_mul]
  have hmaxL : Matrix.maxNorm L = 1 := le_antisymm
    ((Matrix.maxNorm_le_iff zero_le_one).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [L])
    (by simpa [L] using Matrix.abs_apply_le_maxNorm L 0 0)
  have hmaxB : Matrix.maxNorm B = 1 := le_antisymm
    ((Matrix.maxNorm_le_iff zero_le_one).mpr fun i j ↦ by simp [B]; split_ifs <;> norm_num)
    (by simpa [B] using Matrix.abs_apply_le_maxNorm B 0 1)
  let Xhat := sepGradeCTrsm eps L B
  have hXhat10 : Xhat 1 0 = eps / 4 := by
    dsimp only [Xhat, sepGradeCTrsm]
    simp only [↓reduceDIte, hX₀, hmaxL, hmaxB, Matrix.of_apply,
      show (⟨1, by omega⟩ : Fin 2) = 1 from rfl,
      show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, and_self, L, Matrix.one_apply_eq,
      one_ne_zero, ne_eq, not_false_eq_true, ↓reduceIte, B, zero_ne_one, zero_le_one, le_refl]
    ring
  have hXhat00 : Xhat 0 0 = 0 := by
    dsimp only [Xhat, sepGradeCTrsm]
    simp only [↓reduceDIte, hX₀, Matrix.of_apply, show (⟨1, by omega⟩ : Fin 2) = 1 from rfl,
      show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, zero_ne_one, false_and, ↓reduceIte, B]
    simp
  have hcol0 : colmax (Matrix.entryAbs Xhat) 0 = eps / 4 := by
    rw [colmax_def]; apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.entryAbs_apply, hXhat00, abs_zero]
        positivity
      · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.entryAbs_apply, hXhat10,
          abs_of_pos (div_pos heps (by norm_num : (0 : ℝ) < 4)), le_rfl]
    · exact (Finset.le_sup' (fun i : Fin 2 ↦ Matrix.entryAbs Xhat i 0) (Finset.mem_univ 1))
        |>.trans_eq' (by rw [Matrix.entryAbs_apply, hXhat10,
          abs_of_pos (div_pos heps (by norm_num : (0 : ℝ) < 4))])
  have hrow1 : rowmax (Matrix.entryAbs L) 1 = 1 := by
    rw [rowmax_def]; apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_; fin_cases j <;> simp [L]
    · exact (Finset.le_sup' (fun j : Fin 2 ↦ Matrix.entryAbs L 1 j) (Finset.mem_univ 1)).trans_eq'
        (by simp [L])
  have h10 := (isTrsmGradeB_iff f eps L B Xhat).mp hB 1 0
  rw [trsmResidual_apply, show L * Xhat = Xhat from Matrix.one_mul Xhat, hrow1, hcol0] at h10
  simp only [B, Matrix.of_apply, one_ne_zero, false_and, ↓reduceIte, zero_sub, hXhat10, abs_neg,
    abs_of_pos (by positivity : 0 < eps / 4)] at h10
  nlinarith

private theorem sepGradeCTrsm_fin2_apply (eps : ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin (1 * 2)) ℝ) (j : Fin 2) (i : Fin (1 * 2)) :
    sepGradeCTrsm eps L B j i =
      if j = 1 ∧ i.val = 0 ∧ L 1 1 ≠ 0 then
        (L⁻¹ * B) 1 0 + (((if 0 ≤ (L⁻¹ * B) 1 0 then (1 : ℝ) else -1) *
          (if 0 ≤ L 1 1 then (1 : ℝ) else -1) / L 1 1) *
          ((eps / 4) * Matrix.maxNorm L * Matrix.maxNorm (L⁻¹ * B)))
      else (L⁻¹ * B) j i := by
  dsimp only [sepGradeCTrsm]
  simp only [Nat.one_mul, ↓reduceDIte, Matrix.of_apply]
  have hi₁ : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have hj₀ : (⟨0, by omega⟩ : Fin (1 * 2)) = 0 := Fin.ext rfl
  rw [hi₁, hj₀]
  by_cases hj : j = 1 <;> by_cases hi : i.val = 0
  · have hi_eq : i = (0 : Fin (1 * 2)) := Fin.ext hi
    subst hj hi_eq; simp
  · simp [hj, hi, show ¬ (i = (0 : Fin (1 * 2))) from fun h ↦ hi (by subst h; rfl)]
  · simp [hj, hi]
  · simp [hj, hi]

private noncomputable def sepA11 (M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  tileBlock11 (N := 1) (b := 2) (sepMatA M)

private noncomputable def sepL11 (M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepA11 M)

private noncomputable def sepL21 (M eps : ℝ) : Matrix (Fin (1 * 2)) (Fin 2) ℝ :=
  (sepGradeCTrsm eps (sepL11 M) (tileBlock21 (N := 1) (b := 2) (sepMatA M))ᵀ)ᵀ

private noncomputable def sepAhat22 (M eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  tileSchurUpdate (N := 1) (b := 2) (· - ·) (sepGradeCGemm eps)
    (tileBlock22 (N := 1) (b := 2) (sepMatA M)) (sepL21 M eps)

private theorem sepMatA_L11_eval (M : ℝ) :
    UnblockedCholeskyCompletes (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepA11 M) ∧
    sepL11 M 0 0 = 1 ∧ sepL11 M 1 0 = 1 / 2 ∧ sepL11 M 0 1 = 0 ∧ sepL11 M 1 1 = 1 := by
  obtain ⟨h00, h01, _, _, h10, h11, _, _, _, _, _, _, _, _, _, _⟩ := sepMatA_entries M
  have he_inl0 : tileSplitEquiv 1 2 (.inl 0) = (0 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
  have he_inl1 : tileSplitEquiv 1 2 (.inl 1) = (1 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
  have hA11 : sepA11 M 0 0 = 1 ∧ sepA11 M 0 1 = 1 / 2 ∧ sepA11 M 1 0 = 1 / 2 ∧
      sepA11 M 1 1 = 5 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sepA11, tileBlock11_apply, he_inl0, he_inl1] <;>
      first | exact h00 | exact h01 | exact h10 | exact h11
  have hrad0 : cholStepRadicand (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepA11 M) 0 = 1 := by
    rw [cholStepRadicand_def]; dsimp only; rw [flDotFin_zero, sub_zero, hA11.1]
  have hL00 : sepL11 M 0 0 = 1 := by
    rw [sepL11, unblockedCholesky_apply_diag, hrad0, Real.sqrt_one]
  have hL10 : sepL11 M 1 0 = 1 / 2 := by
    rw [sepL11, unblockedCholesky_apply_lt _ _ _ _ _ (sepA11 M) (by decide : (0 : Fin 2) < 1)]
    change (sepA11 M 1 0 - flDotFin (· + ·) (· * ·) _ _) / sepL11 M 0 0 = 1 / 2
    rw [flDotFin_zero, sub_zero, hA11.2.2.1, hL00, div_one]
  have hrad1 : cholStepRadicand (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepA11 M) 1 = 1 := by
    rw [cholStepRadicand_def]; dsimp only
    have hdot : flDotFin (· + ·) (· * ·)
        (fun k : Fin (1 : Fin 2).val ↦ sepL11 M 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩)
        (fun k : Fin (1 : Fin 2).val ↦ sepL11 M 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩) =
        sepL11 M 1 0 * sepL11 M 1 0 := flDotFin_one _ _ _ _
    change sepA11 M 1 1 - flDotFin (· + ·) (· * ·)
      (fun k : Fin (1 : Fin 2).val ↦ sepL11 M 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩)
      (fun k : Fin (1 : Fin 2).val ↦ sepL11 M 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩) = 1
    rw [hdot, hL10, hA11.2.2.2]; norm_num
  have hL11 : sepL11 M 1 1 = 1 := by
    rw [sepL11, unblockedCholesky_apply_diag, hrad1, Real.sqrt_one]
  have hL01 : sepL11 M 0 1 = 0 :=
    unblockedCholesky_isLowerTriangular (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepA11 M)
      (by decide)
  have hcomp11 :
      UnblockedCholeskyCompletes (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepA11 M) := by
    rw [unblockedCholeskyCompletes_iff]; intro i; fin_cases i
    · change 0 < cholStepRadicand (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepA11 M) 0
      rw [hrad0]; norm_num
    · change 0 < cholStepRadicand (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepA11 M) 1
      rw [hrad1]; norm_num
  exact ⟨hcomp11, hL00, hL10, hL01, hL11⟩

private theorem sepMatA_L11_inv (M : ℝ) :
    (sepL11 M)⁻¹ = Matrix.of ![![1, 0], ![-(1 / 2), 1]] := by
  obtain ⟨-, hL00, hL10, hL01, hL11⟩ := sepMatA_L11_eval M
  refine Matrix.inv_eq_right_inv ?_; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte,
    hL00, hL01, hL10, hL11] <;> norm_num

private theorem sepMatA_X0_eval (M : ℝ) :
    ((sepL11 M)⁻¹ * (tileBlock21 (N := 1) (b := 2) (sepMatA M))ᵀ) 0 0 = M / 2 ∧
    ((sepL11 M)⁻¹ * (tileBlock21 (N := 1) (b := 2) (sepMatA M))ᵀ) 0 1 = 0 ∧
    ((sepL11 M)⁻¹ * (tileBlock21 (N := 1) (b := 2) (sepMatA M))ᵀ) 1 0 = 0 ∧
    ((sepL11 M)⁻¹ * (tileBlock21 (N := 1) (b := 2) (sepMatA M))ᵀ) 1 1 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, h20, h21, _, _, h30, h31, _, _⟩ := sepMatA_entries M
  have he_inl0 : tileSplitEquiv 1 2 (.inl 0) = (0 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
  have he_inl1 : tileSplitEquiv 1 2 (.inl 1) = (1 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
  have he_inr0 : tileSplitEquiv 1 2 (.inr 0) = (2 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inr]; rfl)
  have he_inr1 : tileSplitEquiv 1 2 (.inr 1) = (3 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inr]; rfl)
  have hA21 : tileBlock21 (N := 1) (b := 2) (sepMatA M) 0 0 = M / 2 ∧
      tileBlock21 (N := 1) (b := 2) (sepMatA M) 0 1 = M / 4 ∧
      tileBlock21 (N := 1) (b := 2) (sepMatA M) 1 0 = 0 ∧
      tileBlock21 (N := 1) (b := 2) (sepMatA M) 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [tileBlock21_apply, he_inl0, he_inl1, he_inr0,
      he_inr1] <;> first | exact h20 | exact h21 | exact h30 | exact h31
  have hL11_inv := sepMatA_L11_inv M
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [hL11_inv, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.transpose_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, hA21.1, hA21.2.1, hA21.2.2.1, hA21.2.2.2]
    ring

private theorem sepMatA_L21_eval {M eps : ℝ} (hM : 1 ≤ M) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) :
    sepL21 M eps 0 0 = M / 2 ∧ sepL21 M eps 0 1 = eps * M / 8 ∧
    sepL21 M eps 1 0 = 0 ∧ sepL21 M eps 1 1 = 0 ∧
    Matrix.maxNorm (sepL21 M eps) = M / 2 := by
  have hM0_nn : 0 ≤ M := by linarith
  obtain ⟨-, hL00, hL10, hL01, hL11⟩ := sepMatA_L11_eval M
  have hX0 := sepMatA_X0_eval M
  have hmaxL11 : Matrix.maxNorm (sepL11 M) = 1 := le_antisymm
    ((Matrix.maxNorm_le_iff zero_le_one).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, hL00, hL01, hL10, hL11] <;> norm_num)
    (by simpa [hL00] using Matrix.abs_apply_le_maxNorm (sepL11 M) 0 0)
  have hmaxX0 : Matrix.maxNorm
      ((sepL11 M)⁻¹ * (tileBlock21 (N := 1) (b := 2) (sepMatA M))ᵀ) = M / 2 := by
    refine le_antisymm ((Matrix.maxNorm_le_iff (by positivity)).mpr fun j i ↦ ?_) ?_
    · fin_cases j <;> fin_cases i <;>
        simp only [Fin.reduceFinMk, hX0, abs_zero, abs_of_nonneg (by positivity : 0 ≤ M / 2)] <;>
        linarith
    · have h00 := Matrix.abs_apply_le_maxNorm
        ((sepL11 M)⁻¹ * (tileBlock21 (N := 1) (b := 2) (sepMatA M))ᵀ) 0 0
      rw [hX0.1, abs_of_nonneg (by positivity)] at h00; exact h00
  have hL21 : sepL21 M eps 0 0 = M / 2 ∧ sepL21 M eps 0 1 = eps * M / 8 ∧
      sepL21 M eps 1 0 = 0 ∧ sepL21 M eps 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sepL21, Matrix.transpose_apply, sepGradeCTrsm_fin2_apply]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ zero_ne_one h.1)), hX0.1]
    · rw [sepL21, Matrix.transpose_apply, sepGradeCTrsm_fin2_apply]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, by rw [hL11]; exact one_ne_zero⟩)]
      rw [hX0.2.2.1, hL11, hmaxL11, hmaxX0]
      rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl),
        ite_eq_left_of_eq_true _ _ (eq_true zero_le_one)]
      ring
    · rw [sepL21, Matrix.transpose_apply, sepGradeCTrsm_fin2_apply]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ zero_ne_one h.1)), hX0.2.1]
    · rw [sepL21, Matrix.transpose_apply, sepGradeCTrsm_fin2_apply]
      rw [ite_eq_right_of_eq_false _ _
        (eq_false (fun h ↦ (by decide : (1 : Fin (1 * 2)).val ≠ 0) h.2.1)), hX0.2.2.2]
  have hmaxL21 : Matrix.maxNorm (sepL21 M eps) = M / 2 := le_antisymm
    ((Matrix.maxNorm_le_iff (by positivity)).mpr fun i j ↦ by
      have hepsM : eps * M ≤ M := (mul_le_mul_of_nonneg_right heps1 hM0_nn).trans_eq (one_mul M)
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, hL21, abs_zero, abs_of_nonneg (by positivity : 0 ≤ M / 2),
          abs_of_nonneg (by positivity : 0 ≤ eps * M / 8)] <;> linarith)
    (by simpa [hL21.1, abs_of_nonneg (by linarith : 0 ≤ M / 2)] using
      Matrix.abs_apply_le_maxNorm (sepL21 M eps) 0 0)
  exact ⟨hL21.1, hL21.2.1, hL21.2.2.1, hL21.2.2.2, hmaxL21⟩

private theorem sepMatA_Ahat22_eval {M eps : ℝ} (hM : 1 ≤ M) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) :
    UnblockedCholeskyCompletes (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepAhat22 M eps) ∧
    unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepAhat22 M eps) 1 0 = 0 ∧
    unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepAhat22 M eps) 1 1 =
      Real.sqrt (1 + eps * M ^ 2 / 4) := by
  have hM0_nn : 0 ≤ M := by linarith
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h22, h23, _, _, h32, h33⟩ := sepMatA_entries M
  obtain ⟨hL21_00, hL21_01, hL21_10, hL21_11, hmaxL21⟩ := sepMatA_L21_eval hM heps0 heps1
  have he_inr0 : tileSplitEquiv 1 2 (.inr 0) = (2 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inr]; rfl)
  have he_inr1 : tileSplitEquiv 1 2 (.inr 1) = (3 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inr]; rfl)
  have hA22 : tileBlock22 (N := 1) (b := 2) (sepMatA M) 0 0 = 5 / 4 * M ^ 2 ∧
      tileBlock22 (N := 1) (b := 2) (sepMatA M) 0 1 = 0 ∧
      tileBlock22 (N := 1) (b := 2) (sepMatA M) 1 0 = 0 ∧
      tileBlock22 (N := 1) (b := 2) (sepMatA M) 1 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [tileBlock22_apply, he_inr0, he_inr1] <;>
      first | exact h22 | exact h23 | exact h32 | exact h33
  have hmaxL21T : Matrix.maxNorm (sepL21 M eps)ᵀ = M / 2 := le_antisymm
    ((Matrix.maxNorm_le_iff (by positivity)).mpr fun i j ↦ by
      rw [Matrix.transpose_apply]
      exact (Matrix.abs_apply_le_maxNorm (sepL21 M eps) j i).trans_eq hmaxL21)
    (by simpa [hL21_00, abs_of_nonneg (by linarith : 0 ≤ M / 2)] using
      Matrix.abs_apply_le_maxNorm (sepL21 M eps)ᵀ 0 0)
  have hsyrk : syrk (sepGradeCGemm eps) (sepL21 M eps) 0 0 = M ^ 2 / 4 + (eps * M / 8) ^ 2 ∧
      syrk (sepGradeCGemm eps) (sepL21 M eps) 1 0 = 0 ∧
      syrk (sepGradeCGemm eps) (sepL21 M eps) 1 1 = -(eps * M ^ 2 / 4) := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [syrk_def, symmetrizeLower_apply, ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
      simp only [sepGradeCGemm_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, hL21_00, hL21_01, hL21_10, hL21_11, hmaxL21, hmaxL21T,
        show (0 : Fin (1 * 2)).val = 0 from rfl, show (1 : Fin (1 * 2)).val = 1 from rfl,
        zero_ne_one, and_self, and_false, ↓reduceIte]
      ring
  have hAhat22 : sepAhat22 M eps 0 0 = M ^ 2 - (eps * M / 8) ^ 2 ∧ sepAhat22 M eps 0 1 = 0 ∧
      sepAhat22 M eps 1 0 = 0 ∧ sepAhat22 M eps 1 1 = 1 + eps * M ^ 2 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [sepAhat22, tileSchurUpdate_apply, le_refl, ↓reduceIte, hA22.1, hsyrk.1]; ring
    · simp only [sepAhat22, tileSchurUpdate_apply, show ¬((1 : Fin (1 * 2)) ≤ 0) by decide,
        ↓reduceIte, hA22.2.2.1, hsyrk.2.1]; ring
    · simp only [sepAhat22, tileSchurUpdate_apply, show (0 : Fin (1 * 2)) ≤ 1 by decide,
        ↓reduceIte, hA22.2.2.1, hsyrk.2.1]; ring
    · simp only [sepAhat22, tileSchurUpdate_apply, le_refl, ↓reduceIte, hA22.2.2.2, hsyrk.2.2]
      ring
  have hAhat00_pos : 0 < sepAhat22 M eps 0 0 := by
    rw [hAhat22.1]
    have hsq_le : (eps * M / 8) ^ 2 ≤ M ^ 2 / 64 := by
      have h1 : (eps * M / 8) ^ 2 = eps ^ 2 * (M ^ 2 / 64) := by ring
      have heps_sq : eps ^ 2 ≤ 1 := by nlinarith
      rw [h1]; exact mul_le_of_le_one_left (by positivity) heps_sq
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    linarith
  let L₂₂ := unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepAhat22 M eps)
  have hrad0 : cholStepRadicand (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepAhat22 M eps) 0 =
      sepAhat22 M eps 0 0 := by
    rw [cholStepRadicand_def]; dsimp only; rw [flDotFin_zero, sub_zero]
  have hL10 : L₂₂ 1 0 = 0 := by
    dsimp only [L₂₂]
    rw [unblockedCholesky_apply_lt _ _ _ _ _ (sepAhat22 M eps) (by decide : (0 : Fin 2) < 1)]
    change (sepAhat22 M eps 1 0 - flDotFin (· + ·) (· * ·) _ _) / L₂₂ 0 0 = 0
    rw [flDotFin_zero, sub_zero, hAhat22.2.2.1, zero_div]
  have hrad1 : cholStepRadicand (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepAhat22 M eps) 1 =
      1 + eps * M ^ 2 / 4 := by
    rw [cholStepRadicand_def]; dsimp only
    have hdot : flDotFin (· + ·) (· * ·)
        (fun k : Fin (1 : Fin 2).val ↦ L₂₂ 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩)
        (fun k : Fin (1 : Fin 2).val ↦ L₂₂ 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩) =
        L₂₂ 1 0 * L₂₂ 1 0 := flDotFin_one _ _ _ _
    change sepAhat22 M eps 1 1 - flDotFin (· + ·) (· * ·)
      (fun k : Fin (1 : Fin 2).val ↦ L₂₂ 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩)
      (fun k : Fin (1 : Fin 2).val ↦ L₂₂ 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩) =
      1 + eps * M ^ 2 / 4
    rw [hdot, hL10, mul_zero, sub_zero, hAhat22.2.2.2]
  have hL11 : L₂₂ 1 1 = Real.sqrt (1 + eps * M ^ 2 / 4) := by
    dsimp only [L₂₂]; rw [unblockedCholesky_apply_diag, hrad1]
  have hcomp22 : UnblockedCholeskyCompletes (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt
      (sepAhat22 M eps) := by
    rw [unblockedCholeskyCompletes_iff]; intro i; fin_cases i
    · change 0 < cholStepRadicand (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepAhat22 M eps) 0
      rw [hrad0]; exact hAhat00_pos
    · change 0 < cholStepRadicand (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepAhat22 M eps) 1
      rw [hrad1]; positivity
  exact ⟨hcomp22, hL10, hL11⟩

private theorem sepMatA_tiledCholesky_eval {M eps : ℝ} (hM : 1 ≤ M) (heps0 : 0 ≤ eps)
    (heps1 : eps ≤ 1) :
    let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := sepMatA M
    let flAdd : ℝ → ℝ → ℝ := (· + ·); let flSub : ℝ → ℝ → ℝ := (· - ·)
    let flMul : ℝ → ℝ → ℝ := (· * ·); let flDiv : ℝ → ℝ → ℝ := (· / ·)
    let Lhat := tiledCholesky flAdd flSub flMul flDiv Real.sqrt (sepGradeCTrsm eps)
      (sepGradeCGemm eps) A
    TiledCholeskyCompletes flAdd flSub flMul flDiv Real.sqrt (sepGradeCTrsm eps)
      (sepGradeCGemm eps) A ∧
    Lhat 3 0 = 0 ∧ Lhat 3 1 = 0 ∧ Lhat 3 2 = 0 ∧ Lhat 3 3 = Real.sqrt (1 + eps * M ^ 2 / 4) ∧
    |(Lhat * Lhatᵀ - A) 3 3| = eps * M ^ 2 / 4 := by
  intro A flAdd flSub flMul flDiv Lhat
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h33⟩ := sepMatA_entries M
  obtain ⟨hcomp11, -⟩ := sepMatA_L11_eval M
  obtain ⟨-, -, hL21_10, hL21_11, -⟩ := sepMatA_L21_eval hM heps0 heps1
  obtain ⟨hcomp22, hL22_10, hL22_11⟩ := sepMatA_Ahat22_eval hM heps0 heps1
  have he_inl0 : tileSplitEquiv 1 2 (.inl 0) = (0 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
  have he_inl1 : tileSplitEquiv 1 2 (.inl 1) = (1 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
  have he_inr0 : tileSplitEquiv 1 2 (.inr 0) = (2 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inr]; rfl)
  have he_inr1 : tileSplitEquiv 1 2 (.inr 1) = (3 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inr]; rfl)
  have hAhat11_eq : tileBlock11 (N := 0) (b := 2) (sepAhat22 M eps) = sepAhat22 M eps := by
    ext i j; simp only [tileBlock11_apply]
    congr 1 <;> exact Fin.ext (val_tileSplitEquiv_inl 0 2 _)
  have he0_0 : tileSplitEquiv 0 2 (.inl 0) = (0 : Fin ((0 + 1) * 2)) :=
    Fin.ext (val_tileSplitEquiv_inl 0 2 0)
  have he0_1 : tileSplitEquiv 0 2 (.inl 1) = (1 : Fin ((0 + 1) * 2)) :=
    Fin.ext (val_tileSplitEquiv_inl 0 2 1)
  have hcomp : TiledCholeskyCompletes flAdd flSub flMul flDiv Real.sqrt (sepGradeCTrsm eps)
      (sepGradeCGemm eps) A := by
    rw [tiledCholeskyCompletes_succ (N := 1) (b := 2)]; refine ⟨hcomp11, ?_⟩
    change TiledCholeskyCompletes (N := 1) (b := 2) flAdd flSub flMul flDiv Real.sqrt
      (sepGradeCTrsm eps) (sepGradeCGemm eps) (sepAhat22 M eps)
    rw [tiledCholeskyCompletes_succ (N := 0) (b := 2), tiledCholeskyCompletes_zero]
    exact ⟨by rwa [hAhat11_eq], trivial⟩
  have hrow3_0 : Lhat 3 0 = 0 := by
    have h := tiledCholesky_succ_inr_inl (N := 1) (b := 2) flAdd flSub flMul flDiv Real.sqrt
      (sepGradeCTrsm eps) (sepGradeCGemm eps) A 1 0
    rw [he_inr1, he_inl0] at h
    exact h.trans hL21_10
  have hrow3_1 : Lhat 3 1 = 0 := by
    have h := tiledCholesky_succ_inr_inl (N := 1) (b := 2) flAdd flSub flMul flDiv Real.sqrt
      (sepGradeCTrsm eps) (sepGradeCGemm eps) A 1 1
    rw [he_inr1, he_inl1] at h
    exact h.trans hL21_11
  have hrow3_2 : Lhat 3 2 = 0 := by
    have h := tiledCholesky_succ_inr_inr (N := 1) (b := 2) flAdd flSub flMul flDiv Real.sqrt
      (sepGradeCTrsm eps) (sepGradeCGemm eps) A 1 0
    rw [he_inr1, he_inr0] at h
    have h2 := tiledCholesky_succ_inl_inl (N := 0) (b := 2) flAdd flSub flMul flDiv Real.sqrt
      (sepGradeCTrsm eps) (sepGradeCGemm eps) (sepAhat22 M eps) 1 0
    rw [he0_1, he0_0] at h2
    exact h.trans (h2.trans (by rw [hAhat11_eq]; exact hL22_10))
  have hrow3_3 : Lhat 3 3 = Real.sqrt (1 + eps * M ^ 2 / 4) := by
    have h := tiledCholesky_succ_inr_inr (N := 1) (b := 2) flAdd flSub flMul flDiv Real.sqrt
      (sepGradeCTrsm eps) (sepGradeCGemm eps) A 1 1
    rw [he_inr1] at h
    have h2 := tiledCholesky_succ_inl_inl (N := 0) (b := 2) flAdd flSub flMul flDiv Real.sqrt
      (sepGradeCTrsm eps) (sepGradeCGemm eps) (sepAhat22 M eps) 1 1
    rw [he0_1] at h2
    exact h.trans (h2.trans (by rw [hAhat11_eq]; exact hL22_11))
  have hE33 : |(Lhat * Lhatᵀ - A) 3 3| = eps * M ^ 2 / 4 := by
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply, hrow3_0, hrow3_1, hrow3_2, hrow3_3, mul_zero, zero_add]
    dsimp only [A]; rw [h33, ← sq, Real.sq_sqrt (by positivity),
      show 1 + eps * M ^ 2 / 4 - 1 = eps * M ^ 2 / 4 by ring, abs_of_nonneg (by positivity)]
  exact ⟨hcomp, hrow3_0, hrow3_1, hrow3_2, hrow3_3, hE33⟩

/-- **Tiled Cholesky Grade `C` vs Grade `A` separation counterexample**: for every `C : ℝ`,
there exist a coupled non-diagonal `Fin 4` SPD matrix `A`, linear system `A *ᵥ x = rhs`,
tolerance `0 < eps`, and strictly Grade `C` `trsm`/`gemm` implementations satisfying every
hypothesis of `theorem_two_tiledCholesky_gradeC` (`eqn:CholBndC` holds) while violating both the
Grade `A` entrywise factor bound and the Grade `A` `cholScaled A` forward solve bound in
`eqn:CholBndA`. -/
theorem theorem_two_gradeC_fails_gradeA (C : ℝ) :
    ∃ (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) (x rhs : Fin (2 * 2) → ℝ) (eps : ℝ)
      (trsm : ∀ {p q : ℕ}, Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin q) ℝ →
        Matrix (Fin p) (Fin q) ℝ)
      (gemm : ∀ {p q r : ℕ}, Matrix (Fin p) (Fin q) ℝ → Matrix (Fin q) (Fin r) ℝ →
        Matrix (Fin p) (Fin r) ℝ),
      A.PosDef ∧ A 0 1 ≠ 0 ∧ A *ᵥ x = rhs ∧ rhs ≠ 0 ∧ 0 < eps ∧
      (∀ {m : ℕ}, m ≤ 2 * 2 → ∀ (L : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin m) ℝ),
        L.IsLowerTriangular → (∀ i, L i i ≠ 0) → IsTrsmGradeC 1 eps L B (trsm L B)) ∧
      (∀ f : ℝ, 0 ≤ f → f * eps < 1 → ∃ L B : Matrix (Fin 2) (Fin 2) ℝ,
        L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧ ¬ IsTrsmGradeB f eps L B (trsm L B)) ∧
      (∀ {m : ℕ}, m ≤ 2 * 2 → ∀ (X : Matrix (Fin m) (Fin 2) ℝ),
        IsGemmGradeC 1 eps X Xᵀ (gemm X Xᵀ)) ∧
      (∀ f : ℝ, ∃ X : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsGemmGradeB f eps X Xᵀ (gemm X Xᵀ)) ∧
      TiledCholeskyCompletes (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt trsm gemm A ∧
      A.l2CondNumber * (16 * (2 : ℝ) * (4 * ((2 * 2 : ℕ) : ℝ) * ((2 : ℝ) + 3) * eps +
        ((2 * 2 : ℕ) : ℝ) * (2 * 1 + 1) * eps)) ≤ 1 / 2 ∧
      (let Lhat := tiledCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt trsm gemm A
       let xhat := tiledCholeskySolve (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt trsm gemm A rhs
       let E := Lhat * Lhatᵀ - A; let D := cholDiag A; let H := cholScaled A
       let β_C := 4 * ((2 * 2 : ℕ) : ℝ) * ((2 : ℝ) + 3) * eps +
         ((2 * 2 : ℕ) : ℝ) * (2 * 1 + 1) * eps
       (‖E‖ ≤ 4 * (2 : ℝ) * β_C * ‖A‖ ∧
         ‖WithLp.toLp 2 (x - xhat)‖ / ‖WithLp.toLp 2 x‖ ≤ 32 * (2 : ℝ) * β_C * A.l2CondNumber) ∧
       (∃ r s, C * eps * Real.sqrt (A r r * A s s) < |E r s|) ∧
       C * eps * H.l2CondNumber <
         ‖WithLp.toLp 2 (D *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (D *ᵥ x)‖) := by
  let k : ℕ := max 2 (Nat.ceil (6400 * max C 0) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  let M : ℝ := (2 : ℝ) ^ k
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  let eps : ℝ := (2 : ℝ) ^ (-2 * (k : ℤ) - 19)
  have heps_pos : 0 < eps := by positivity
  have hM2eps : M ^ 2 * eps = (2 : ℝ) ^ (-19 : ℤ) := by
    dsimp only [M, eps]
    rw [← zpow_natCast (2 : ℝ) k, ← zpow_natCast ((2 : ℝ) ^ (k : ℤ)) 2, ← zpow_mul,
      ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  have heps1 : eps ≤ 1 := by
    have : 1 ≤ M ^ 2 := one_le_pow₀ hM1
    nlinarith [show (2 : ℝ) ^ (-19 : ℤ) ≤ 1 by norm_num]
  let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := sepMatA M
  let x : Fin (2 * 2) → ℝ := ![0, 0, 0, 1]
  let rhs : Fin (2 * 2) → ℝ := ![0, 0, 0, 1]
  have hA := sepMatA_posDef (by linarith : M ≠ 0)
  obtain ⟨h00, h01, _, h03, h10, h11, _, h13, _, _, _, h23, _, _, _, h33⟩ := sepMatA_entries M
  have hAx : A *ᵥ x = rhs := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> simp [A, x, rhs, h03, h13, h23, h33]
  have hrhs_ne : rhs ≠ 0 := fun h0 ↦ by have := congr_fun h0 3; simp [rhs] at this
  have hcondA_le := sepMatA_cond_le hM1
  have hcondA_hyp : A.l2CondNumber * (16 * (2 : ℝ) * (4 * ((2 * 2 : ℕ) : ℝ) * ((2 : ℝ) + 3) *
      eps + ((2 * 2 : ℕ) : ℝ) * (2 * 1 + 1) * eps)) ≤ 1 / 2 := by
    have hcoeff : 16 * (2 : ℝ) * (4 * ((2 * 2 : ℕ) : ℝ) * ((2 : ℝ) + 3) * eps +
        ((2 * 2 : ℕ) : ℝ) * (2 * 1 + 1) * eps) = 2944 * eps := by norm_num; ring
    rw [hcoeff]
    calc A.l2CondNumber * (2944 * eps) ≤ (80 * M ^ 2) * (2944 * eps) :=
          mul_le_mul_of_nonneg_right hcondA_le (by positivity)
      _ = 235520 * (M ^ 2 * eps) := by ring
      _ ≤ 1 / 2 := by rw [hM2eps]; norm_num
  have hself := FloatingPoint.isFloatRound_self (u := eps) heps_pos.le
  obtain ⟨hcomp, hr30, hr31, hr32, hr33, hE33⟩ := sepMatA_tiledCholesky_eval hM1 heps_pos.le heps1
  have hC_bnd := theorem_two_tiledCholesky_gradeC (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt
    (sepGradeCTrsm eps) (sepGradeCGemm eps) A hA x rhs hAx hrhs_ne heps_pos.le heps_pos.le
    zero_le_one zero_le_one (fun _ _ ↦ hself _) (fun _ _ ↦ hself _) (fun _ _ ↦ hself _)
    (fun _ _ ↦ hself _) (fun _ _ _ ↦ hself _)
    (fun _ L B hLtri hLdiag ↦ isTrsmGradeC_sepGradeCTrsm heps_pos.le L B hLtri hLdiag)
    (fun _ X ↦ isGemmGradeC_sepGradeCGemm heps_pos.le X Xᵀ) hcomp hcondA_hyp
  let Lhat := tiledCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepGradeCTrsm eps)
    (sepGradeCGemm eps) A
  let xhat := tiledCholeskySolve (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt (sepGradeCTrsm eps)
    (sepGradeCGemm eps) A rhs
  let yhat := forwardSubst (· + ·) (· - ·) (· * ·) (· / ·) Lhat rhs
  have hy0 : yhat 0 = 0 := by
    rw [show yhat 0 = forwardSubst (· + ·) (· - ·) (· * ·) (· / ·) Lhat rhs 0 from rfl,
      forwardSubst_apply]; simp [rhs, flDotFin_zero]
  have hy1 : yhat 1 = 0 := by
    have he_inl0 : tileSplitEquiv 1 2 (.inl 0) = (0 : Fin (2 * 2)) :=
      Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
    have he_inl1 : tileSplitEquiv 1 2 (.inl 1) = (1 : Fin (2 * 2)) :=
      Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
    have hA11_10 : tileBlock11 (N := 1) (b := 2) A 1 0 = 1 / 2 := by
      simp [tileBlock11_apply, he_inl1, he_inl0, A, h10]
    have hA11_00 : tileBlock11 (N := 1) (b := 2) A 0 0 = 1 := by
      simp [tileBlock11_apply, he_inl0, A, h00]
    have hA11_11 : tileBlock11 (N := 1) (b := 2) A 1 1 = 5 / 4 := by
      simp [tileBlock11_apply, he_inl1, A, h11]
    have hL0 : unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt
        (tileBlock11 (N := 1) (b := 2) A) 0 0 = 1 := by
      rw [unblockedCholesky_apply_diag, cholStepRadicand_def]; dsimp only
      rw [flDotFin_zero, sub_zero, hA11_00, Real.sqrt_one]
    have hL10' : unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt
        (tileBlock11 (N := 1) (b := 2) A) 1 0 = 1 / 2 := by
      rw [unblockedCholesky_apply_lt _ _ _ _ _ _ (by decide : (0 : Fin 2) < 1),
        flDotFin_zero, sub_zero, hA11_10, hL0, div_one]
    have hL10 : Lhat 1 0 = 1 / 2 := by
      have h := tiledCholesky_succ_inl_inl (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt
        (sepGradeCTrsm eps) (sepGradeCGemm eps)
        (A : Matrix (Fin ((1 + 1) * 2)) (Fin ((1 + 1) * 2)) ℝ) 1 0
      rw [he_inl1, he_inl0] at h; dsimp only [Lhat]; exact h.trans hL10'
    have hL11 : Lhat 1 1 = 1 := by
      have h := tiledCholesky_succ_inl_inl (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt
        (sepGradeCTrsm eps) (sepGradeCGemm eps)
        (A : Matrix (Fin ((1 + 1) * 2)) (Fin ((1 + 1) * 2)) ℝ) 1 1
      rw [he_inl1] at h; dsimp only [Lhat]; rw [h]
      rw [unblockedCholesky_apply_diag, cholStepRadicand_def]; dsimp only
      have hdot : flDotFin (· + ·) (· * ·)
          (fun k : Fin (1 : Fin 2).val ↦ unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·)
            Real.sqrt (tileBlock11 (N := 1) (b := 2) A) 1
            ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩)
          (fun k : Fin (1 : Fin 2).val ↦ unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·)
            Real.sqrt (tileBlock11 (N := 1) (b := 2) A) 1
            ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩) =
          unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt
            (tileBlock11 (N := 1) (b := 2) A) 1 0 *
          unblockedCholesky (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt
            (tileBlock11 (N := 1) (b := 2) A) 1 0 := flDotFin_one _ _ _ _
      rw [hdot, hL10', hA11_11]; norm_num
    rw [show yhat 1 = forwardSubst (· + ·) (· - ·) (· * ·) (· / ·) Lhat rhs 1 from rfl,
      forwardSubst_apply, flDotFin_one]
    change (rhs 1 - Lhat 1 0 * yhat 0) / Lhat 1 1 = 0
    rw [hy0, mul_zero, sub_zero, show rhs 1 = 0 by simp [rhs], zero_div]
  have hy3 : yhat 3 = (Real.sqrt (1 + eps * M ^ 2 / 4))⁻¹ := by
    have hr0' : Lhat 3 0 = 0 := hr30
    have hr1' : Lhat 3 1 = 0 := hr31
    have hr2' : Lhat 3 2 = 0 := hr32
    have hr3' : Lhat 3 3 = Real.sqrt (1 + eps * M ^ 2 / 4) := hr33
    have hdot3 : flDotFin (· + ·) (· * ·)
        (fun k : Fin (3 : Fin 4).val ↦ Lhat 3 ⟨k.val, lt_trans k.isLt (3 : Fin 4).isLt⟩)
        (fun k : Fin (3 : Fin 4).val ↦ yhat ⟨k.val, lt_trans k.isLt (3 : Fin 4).isLt⟩) = 0 := by
      rw [flDotFin_succ_succ, flDotFin_succ_succ, flDotFin_one]
      change (Lhat 3 0 * yhat 0 + Lhat 3 1 * yhat 1) + Lhat 3 2 * yhat 2 = 0
      rw [hr0', hr1', hr2']; ring
    rw [show yhat 3 = forwardSubst (· + ·) (· - ·) (· * ·) (· / ·) Lhat rhs 3 from rfl,
      forwardSubst_apply, hdot3, sub_zero, show rhs 3 = 1 by simp [rhs], hr3', one_div]
  have hxhat3 : xhat 3 = (1 + eps * M ^ 2 / 4)⁻¹ := by
    have hr3' : Lhat 3 3 = Real.sqrt (1 + eps * M ^ 2 / 4) := hr33
    have hrev : Fin.rev (3 : Fin 4) = 0 := rfl
    rw [show xhat = tiledCholeskySolve (· + ·) (· - ·) (· * ·) (· / ·) Real.sqrt
        (sepGradeCTrsm eps) (sepGradeCGemm eps) A rhs from rfl, tiledCholeskySolve_def,
      backSubst_def, hrev, forwardSubst_apply]
    change ((yhat ∘ Fin.rev) 0 - flDotFin (· + ·) (· * ·) _ _) /
      (Lhatᵀ.submatrix Fin.rev Fin.rev) 0 0 = _
    rw [flDotFin_zero, sub_zero, Function.comp_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, show Fin.rev (0 : Fin 4) = 3 from rfl, hy3, hr3',
      div_eq_mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (by positivity)]
  have hDx_norm : ‖WithLp.toLp 2 (cholDiag A *ᵥ x)‖ = 1 := by
    have hvec : cholDiag A *ᵥ x = ![0, 0, 0, 1] := by
      ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cholDiag_def]
      fin_cases i <;> simp [x, show A 3 3 = 1 from h33]
    rw [hvec, EuclideanSpace.norm_eq, Fin.sum_univ_four]; norm_num
  have hfwd_lb : (2 : ℝ) ^ (-22 : ℤ) ≤
      ‖WithLp.toLp 2 (cholDiag A *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (cholDiag A *ᵥ x)‖ := by
    rw [hDx_norm, div_one]
    have hcoord : (cholDiag A *ᵥ (x - xhat)) 3 = 1 - (1 + eps * M ^ 2 / 4)⁻¹ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cholDiag_def]
      simp [show A 3 3 = 1 from h33, x, hxhat3]
    have hdiff_ge : (2 : ℝ) ^ (-22 : ℤ) ≤ 1 - (1 + eps * M ^ 2 / 4)⁻¹ := by
      rw [mul_comm eps (M ^ 2), hM2eps]; norm_num
    have hle := PiLp.norm_apply_le (WithLp.toLp 2 (cholDiag A *ᵥ (x - xhat))) 3
    rw [WithLp.ofLp_toLp, hcoord, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-22 : ℤ) by positivity])] at hle
    exact hdiff_ge.trans hle
  have hk_ge_ceil : 6400 * max C 0 + 1 ≤ (k : ℝ) := by
    have h1 : (Nat.ceil (6400 * max C 0) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (6400 * max C 0) + 1)
    linarith [Nat.le_ceil (6400 * max C 0)]
  have hM4 : 4 ≤ M := by
    dsimp only [M]; exact (by norm_num : (4 : ℝ) = 2 ^ 2).symm ▸ pow_le_pow_right₀ (by norm_num) hk2
  have hk_le_M : (k : ℝ) ≤ M := by
    dsimp only [M]; norm_cast; exact k.lt_two_pow_self.le
  have hM_gt_C : 4 * C < M := by
    linarith only [hk_ge_ceil, hk_le_M, le_max_left C 0, le_max_right C 0]
  have hfactor_fail : C * eps * Real.sqrt (A 3 3 * A 3 3) < |(Lhat * Lhatᵀ - A) 3 3| := by
    have hA33 : A 3 3 = 1 := h33
    have hE33' : |(Lhat * Lhatᵀ - A) 3 3| = eps * M ^ 2 / 4 := hE33
    rw [hA33, mul_one, Real.sqrt_one, mul_one, hE33']
    have hM_le_sq : M ≤ M ^ 2 := by
      calc M = 1 * M := (one_mul M).symm
        _ ≤ M * M := mul_le_mul_of_nonneg_right hM1 (by positivity)
        _ = M ^ 2 := (sq M).symm
    have hC_lt_M2 : C < M ^ 2 / 4 := by linarith only [hM_gt_C, hM_le_sq]
    exact (mul_lt_mul_of_pos_right hC_lt_M2 heps_pos).trans_eq (by ring)
  have hsolve_fail : C * eps * (cholScaled A).l2CondNumber <
      ‖WithLp.toLp 2 (cholDiag A *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (cholDiag A *ᵥ x)‖ := by
    have hH256 : (cholScaled A).l2CondNumber ≤ 256 := cholScaled_sepMatA_cond_le hM1
    have hC_lt : max C 0 * 256 * eps < (2 : ℝ) ^ (-22 : ℤ) := by
      have hM_gt : 6400 * max C 0 < M := by linarith only [hk_ge_ceil, hk_le_M]
      have hsq : M ^ 2 = (2 : ℝ) ^ (2 * k) := by dsimp only [M]; rw [← pow_mul, mul_comm]
      have h4M_le : 4 * M ≤ (2 : ℝ) ^ (2 * k) := by
        have hmul : 4 * M ≤ M ^ 2 :=
          (mul_le_mul_of_nonneg_right hM4 (by linarith only [hM4])).trans_eq (sq M).symm
        linarith only [hsq, hmul]
      have h1 : 25600 * max C 0 < (2 : ℝ) ^ (2 * k) := by linarith only [hM_gt, h4M_le]
      have heps_eq : (2 : ℝ) ^ (2 * k) * eps = (2 : ℝ) ^ (-19 : ℤ) := by
        rw [← hsq]; exact hM2eps
      have h2 := mul_lt_mul_of_pos_right h1 heps_pos
      rw [heps_eq] at h2
      have h8 : (2 : ℝ) ^ (-19 : ℤ) = 8 * (2 : ℝ) ^ (-22 : ℤ) := by norm_num
      have hnonneg : 0 ≤ max C 0 * eps := mul_nonneg (le_max_right C 0) heps_pos.le
      linarith only [h2, h8, hnonneg]
    have hC_le_max : C * eps * (cholScaled A).l2CondNumber ≤ max C 0 * 256 * eps := by
      calc C * eps * (cholScaled A).l2CondNumber
          ≤ max C 0 * eps * 256 := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C 0)
            heps_pos.le) hH256 (Matrix.l2CondNumber_nonneg _) (by positivity)
        _ = max C 0 * 256 * eps := by ring
    exact (hC_le_max.trans_lt hC_lt).trans_le hfwd_lb
  refine ⟨A, x, rhs, eps, sepGradeCTrsm eps, sepGradeCGemm eps, hA, ?_, hAx, hrhs_ne,
    heps_pos, fun _ L B hLtri hLdiag ↦ isTrsmGradeC_sepGradeCTrsm heps_pos.le L B hLtri hLdiag,
    fun f _ hfe ↦ not_isTrsmGradeB_sepGradeCTrsm heps_pos hfe,
    fun _ X ↦ isGemmGradeC_sepGradeCGemm heps_pos.le X Xᵀ,
    fun f ↦ not_isGemmGradeB_sepGradeCGemm heps_pos f, hcomp, hcondA_hyp, hC_bnd,
    ⟨3, 3, hfactor_fail⟩, hsolve_fail⟩
  change sepMatA M 0 1 ≠ 0; rw [h01]; norm_num

end GradeCSeparation
end Papers.arxiv_2609_12307
