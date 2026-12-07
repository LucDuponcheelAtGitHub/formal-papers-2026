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
# Fin 4 Binary64 Joint Non-Vacuity Witness for Theorem 2

Constructive IEEE-754 binary64 (`rnBinade 53`) joint intended-domain non-vacuity witness for
Algorithm 1 (`tiledCholesky`, `tiledCholeskySolve`) and both branches of Theorem 2
(`theorem_two_tiledCholesky_gradeA` and `theorem_two_tiledCholesky_gradeC`) in Demmel et al.,
"How to grade the accuracy of the BLAS" (`arXiv:2609.12307v1`), proved under standard Lean axioms.

## Main declarations

- `bin64Gemm`, `bin64Trsm`, `isGemmGradeA_bin64Gemm`, `isTrsmGradeA_bin64Trsm`.
- `tiledWitnessB`, `tiledWitnessDhat`, `tiledWitnessA`, `tiledWitnessRhs`.
- `exists_fin4_nonDiag_spd_theorem2_witness`.

## Source correspondence

- `main_v3_long-version.tex` (`arXiv:2609.12307v1`), Section 8
  (`\label{sec:LUQRChol}`), lines 2637–2848: Algorithm 1 and Theorem 2 (`\label{eqn:CholBndA}`,
  `\label{eqn:CholBndC}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_12307

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open FloatingPoint

section Binary64Blas

/-- Binary64 left-to-right sequential matrix multiplication `rnBinade 53`. -/
noncomputable def bin64Gemm {p q r : ℕ}
    (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ) : Matrix (Fin p) (Fin r) ℝ :=
  Matrix.of fun i k ↦
    flDotFin (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a + c))
      (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c))
      (fun j ↦ X i j) (fun j ↦ Y j k)

/-- Definitional entrywise expansion of `bin64Gemm`. -/
@[simp, grind =] theorem bin64Gemm_apply {p q r : ℕ}
    (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ) (i : Fin p) (k : Fin r) :
    bin64Gemm X Y i k =
      flDotFin (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a + c))
        (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c))
        (fun j ↦ X i j) (fun j ↦ Y j k) := by rfl

/-- `bin64Gemm` satisfies `IsGemmGradeA 3 binary64UnitRoundoff` on inner dimension `2`. -/
theorem isGemmGradeA_bin64Gemm {p r : ℕ}
    (X : Matrix (Fin p) (Fin 2) ℝ) (Y : Matrix (Fin 2) (Fin r) ℝ) :
    IsGemmGradeA 3 FloatingPoint.binary64UnitRoundoff X Y (bin64Gemm X Y) := by
  let u := FloatingPoint.binary64UnitRoundoff
  have hp53 : u = FloatingPoint.unitRoundoff FloatingPoint.binary64Precision := by
    dsimp only [u]; rw [FloatingPoint.binary64UnitRoundoff_def, FloatingPoint.binary64Precision_def]
  have hu_eq : u = (2 : ℝ) ^ (-53 : ℤ) := FloatingPoint.binary64UnitRoundoff_eq
  have hu_nn : 0 ≤ u := by rw [hu_eq]; positivity
  have hu_le1 : u ≤ 1 := by rw [hu_eq]; norm_num
  have hflAdd : ∀ a c, FloatingPoint.IsFloatRound u (a + c)
      (FloatingPoint.rnBinade FloatingPoint.binary64Precision (a + c)) := fun a c ↦
    hp53 ▸ FloatingPoint.isFloatRound_rnBinade FloatingPoint.binary64Precision (a + c)
  have hflMul : ∀ a c, FloatingPoint.IsFloatRound u (a * c)
      (FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c)) := fun a c ↦
    hp53 ▸ FloatingPoint.isFloatRound_rnBinade FloatingPoint.binary64Precision (a * c)
  rw [isGemmGradeA_iff]; intro i k
  obtain ⟨θ, hθ, hdot⟩ := flDotFin_eq_sum_one_add _ _ hu_nn hflAdd hflMul
    (fun j : Fin 2 ↦ X i j) (fun j : Fin 2 ↦ Y j k)
  have herr : gemmError X Y (bin64Gemm X Y) i k = ∑ j : Fin 2, X i j * Y j k * θ j := by
    rw [gemmError_apply, bin64Gemm_apply, hdot, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hθ3 : ∀ j : Fin 2, |θ j| ≤ 3 * u := fun j ↦ by
    have h1 := hθ j
    have h2 : (1 + u) ^ 2 - 1 ≤ 3 * u := by nlinarith
    exact h1.trans h2
  rw [herr]
  calc |∑ j : Fin 2, X i j * Y j k * θ j|
      ≤ ∑ j : Fin 2, |X i j * Y j k * θ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 2, |X i j| * |Y j k| * |θ j| := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_mul]
    _ ≤ ∑ j : Fin 2, |X i j| * |Y j k| * (3 * u) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hθ3 j) (by positivity)
    _ = 3 * u * (Matrix.entryAbs X * Matrix.entryAbs Y) i k := by
        rw [← Finset.sum_mul, Matrix.mul_apply]
        simp only [Matrix.entryAbs_apply]; ring

/-- Binary64 columnwise forward-substitution triangular solve `L⁻¹ * B`. -/
noncomputable def bin64Trsm {p q : ℕ}
    (L : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦
    forwardSubst (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a + c))
      (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a - c))
      (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c))
      (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a / c))
      L (fun k ↦ B k j) i

/-- Definitional entrywise expansion of `bin64Trsm`. -/
@[simp, grind =] theorem bin64Trsm_apply {p q : ℕ}
    (L : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) (j : Fin q) :
    bin64Trsm L B i j =
      forwardSubst (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a + c))
        (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a - c))
        (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c))
        (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a / c))
        L (fun k ↦ B k j) i := by rfl

/-- `bin64Trsm` satisfies `IsTrsmGradeA 8 binary64UnitRoundoff` on `2 × 2` lower triangular `L`. -/
theorem isTrsmGradeA_bin64Trsm {m : ℕ}
    (L : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin m) ℝ)
    (hLtri : L.IsLowerTriangular) (hLdiag : ∀ i, L i i ≠ 0) :
    IsTrsmGradeA 8 FloatingPoint.binary64UnitRoundoff L B (bin64Trsm L B) := by
  let u := FloatingPoint.binary64UnitRoundoff
  have hp53 : u = FloatingPoint.unitRoundoff FloatingPoint.binary64Precision := by
    dsimp only [u]; rw [FloatingPoint.binary64UnitRoundoff_def, FloatingPoint.binary64Precision_def]
  have hu_eq : u = (2 : ℝ) ^ (-53 : ℤ) := FloatingPoint.binary64UnitRoundoff_eq
  have hu_nn : 0 ≤ u := by rw [hu_eq]; positivity
  have hnu : ((2 : ℝ) + 3) * u ≤ 1 / 2 := by rw [hu_eq]; norm_num
  have hflAdd : ∀ a c, FloatingPoint.IsFloatRound u (a + c)
      (FloatingPoint.rnBinade FloatingPoint.binary64Precision (a + c)) := fun a c ↦
    hp53 ▸ FloatingPoint.isFloatRound_rnBinade FloatingPoint.binary64Precision (a + c)
  have hflSub : ∀ a c, FloatingPoint.IsFloatRound u (a - c)
      (FloatingPoint.rnBinade FloatingPoint.binary64Precision (a - c)) := fun a c ↦
    hp53 ▸ FloatingPoint.isFloatRound_rnBinade FloatingPoint.binary64Precision (a - c)
  have hflMul : ∀ a c, FloatingPoint.IsFloatRound u (a * c)
      (FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c)) := fun a c ↦
    hp53 ▸ FloatingPoint.isFloatRound_rnBinade FloatingPoint.binary64Precision (a * c)
  have hflDiv : ∀ a c, c ≠ 0 → FloatingPoint.IsFloatRound u (a / c)
      (FloatingPoint.rnBinade FloatingPoint.binary64Precision (a / c)) := fun a c _ ↦
    hp53 ▸ FloatingPoint.isFloatRound_rnBinade FloatingPoint.binary64Precision (a / c)
  rw [isTrsmGradeA_iff]; intro i j
  obtain ⟨ΔL, hsol, hbnd⟩ := forwardSubst_backward_error _ _ _ _ L (fun k ↦ B k j)
    hLtri hLdiag hu_nn hnu hflAdd hflSub hflMul hflDiv
  have hres : trsmResidual L B (bin64Trsm L B) i j =
      ∑ k : Fin 2, ΔL i k * bin64Trsm L B k j := by
    have hsi := congr_fun hsol i
    rw [trsmResidual_apply, ← hsi, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.add_apply, bin64Trsm_apply]; ring
  rw [hres]
  calc |∑ k : Fin 2, ΔL i k * bin64Trsm L B k j|
      ≤ ∑ k : Fin 2, |ΔL i k * bin64Trsm L B k j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 2, |ΔL i k| * |bin64Trsm L B k j| := by
        refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
    _ ≤ ∑ k : Fin 2, (8 * u * |L i k|) * |bin64Trsm L B k j| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hbk : |ΔL i k| ≤ 8 * u * |L i k| := (hbnd i k).trans_eq (by ring)
        exact mul_le_mul_of_nonneg_right hbk (abs_nonneg _)
    _ = 8 * u * (Matrix.entryAbs L * Matrix.entryAbs (bin64Trsm L B)) i j := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp only [Matrix.entryAbs_apply]; ring

end Binary64Blas

section Fin4Witness

/-- Unit upper-triangular `4 × 4` Cholesky factor coupling both `2 × 2` tiles. -/
noncomputable def tiledWitnessB : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1 / 2, 1 / 2, 0], ![0, 1, 0, 0], ![0, 0, 1, 1 / 2], ![0, 0, 0, 1]]

theorem tiledWitnessB_def : tiledWitnessB =
    Matrix.of ![![1, 1 / 2, 1 / 2, 0], ![0, 1, 0, 0], ![0, 0, 1, 1 / 2], ![0, 0, 0, 1]] := by rfl

@[simp, grind =] theorem tiledWitnessB_apply (i j : Fin 4) : tiledWitnessB i j =
    ![![(1 : ℝ), 1 / 2, 1 / 2, 0], ![0, 1, 0, 0], ![0, 0, 1, 1 / 2], ![0, 0, 0, 1]] i j := by rfl

/-- Exact inverse of `tiledWitnessB`. -/
private noncomputable def tiledWitnessBInv : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -(1 / 2), -(1 / 2), 1 / 4], ![0, 1, 0, 0], ![0, 0, 1, -(1 / 2)], ![0, 0, 0, 1]]

private theorem tiledWitnessB_mul_inv :
    tiledWitnessB * tiledWitnessBInv = 1 ∧ tiledWitnessBInv * tiledWitnessB = 1 := by
  constructor <;>
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [tiledWitnessB_apply, tiledWitnessBInv]; norm_num

/-- Diagonal power-of-2 scaling matrix `diag(2^16, 1, 1, 1)` inducing `κ₂(A) ≥ 2^32`. -/
noncomputable def tiledWitnessDhat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![((2 : ℝ) ^ (16 : ℤ)), 1, 1, 1]

theorem tiledWitnessDhat_def :
    tiledWitnessDhat = Matrix.diagonal ![((2 : ℝ) ^ (16 : ℤ)), 1, 1, 1] := by rfl

/-- Coupled non-diagonal ill-conditioned `Fin (2 * 2)` SPD witness matrix
`Dhat * (Bᵀ * B) * Dhat`. -/
noncomputable def tiledWitnessA : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  tiledWitnessDhat * (tiledWitnessBᵀ * tiledWitnessB) * tiledWitnessDhat

theorem tiledWitnessA_def : tiledWitnessA =
    tiledWitnessDhat * (tiledWitnessBᵀ * tiledWitnessB) * tiledWitnessDhat := by rfl

/-- Right-hand side `![1, 1, 1, 1]` for the `Fin 4` tiled Cholesky witness. -/
def tiledWitnessRhs : Fin (2 * 2) → ℝ := ![1, 1, 1, 1]

theorem tiledWitnessRhs_def : tiledWitnessRhs = ![1, 1, 1, 1] := by rfl

private theorem tiledWitnessA_posDef : tiledWitnessA.PosDef := by
  have hBB : (tiledWitnessBᵀ * tiledWitnessB).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self _)) fun x hx ↦ ?_
    have hexp : star x ⬝ᵥ ((tiledWitnessBᵀ * tiledWitnessB) *ᵥ x) =
        (x 0 + 1 / 2 * x 1 + 1 / 2 * x 2) ^ 2 + x 1 ^ 2 + (x 2 + 1 / 2 * x 3) ^ 2 + x 3 ^ 2 := by
      simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
        Matrix.mul_apply, Matrix.transpose_apply, tiledWitnessB_apply]; ring
    rw [hexp]; by_contra! hle; apply hx
    have h0 : (x 0 + 1 / 2 * x 1 + 1 / 2 * x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + 1 / 2 * x 1 + 1 / 2 * x 2), sq_nonneg (x 1),
        sq_nonneg (x 2 + 1 / 2 * x 3), sq_nonneg (x 3)]
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (x 0 + 1 / 2 * x 1 + 1 / 2 * x 2), sq_nonneg (x 1),
        sq_nonneg (x 2 + 1 / 2 * x 3), sq_nonneg (x 3)])
    have hx3 : x 3 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (x 0 + 1 / 2 * x 1 + 1 / 2 * x 2), sq_nonneg (x 1),
        sq_nonneg (x 2 + 1 / 2 * x 3), sq_nonneg (x 3)])
    have hx2 : x 2 = 0 := by
      have h2 : (x 2 + 1 / 2 * x 3) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 0 + 1 / 2 * x 1 + 1 / 2 * x 2), sq_nonneg (x 1),
          sq_nonneg (x 2 + 1 / 2 * x 3), sq_nonneg (x 3)]
      have h2' := sq_eq_zero_iff.mp h2; linarith
    have hx0 : x 0 = 0 := by have h0' := sq_eq_zero_iff.mp h0; linarith
    ext i; fin_cases i <;> first | exact hx0 | exact hx1 | exact hx2 | exact hx3
  have hD_unit : IsUnit tiledWitnessDhat := by
    refine ⟨⟨tiledWitnessDhat, Matrix.diagonal ![((2 : ℝ) ^ (-16 : ℤ)), 1, 1, 1], ?_, ?_⟩, rfl⟩
    all_goals
      rw [tiledWitnessDhat_def, Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 4 ↦ ![((2 : ℝ) ^ (16 : ℤ)), 1, 1, 1] i *
          ![((2 : ℝ) ^ (-16 : ℤ)), 1, 1, 1] i) = 1 := by funext i; fin_cases i <;> norm_num
      have h2 : (fun i : Fin 4 ↦ ![((2 : ℝ) ^ (-16 : ℤ)), 1, 1, 1] i *
          ![((2 : ℝ) ^ (16 : ℤ)), 1, 1, 1] i) = 1 := by funext i; fin_cases i <;> norm_num
      first | (rw [h1]; rfl) | (rw [h2]; rfl)
  have hDT : tiledWitnessDhatᴴ = tiledWitnessDhat := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, tiledWitnessDhat_def,
      Matrix.diagonal_transpose]
  have hpd := hBB.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hD_unit)
  rwa [hDT, ← tiledWitnessA_def] at hpd

private theorem tiledWitnessA_entries :
    tiledWitnessA 0 0 = (2 : ℝ) ^ (32 : ℤ) ∧ tiledWitnessA 0 1 = (2 : ℝ) ^ (15 : ℤ) ∧
    tiledWitnessA 0 2 = (2 : ℝ) ^ (15 : ℤ) ∧ tiledWitnessA 0 3 = 0 ∧
    tiledWitnessA 1 0 = (2 : ℝ) ^ (15 : ℤ) ∧ tiledWitnessA 1 1 = 5 / 4 ∧
    tiledWitnessA 1 2 = 1 / 4 ∧ tiledWitnessA 1 3 = 0 ∧
    tiledWitnessA 2 0 = (2 : ℝ) ^ (15 : ℤ) ∧ tiledWitnessA 2 1 = 1 / 4 ∧
    tiledWitnessA 2 2 = 5 / 4 ∧ tiledWitnessA 2 3 = 1 / 2 ∧
    tiledWitnessA 3 0 = 0 ∧ tiledWitnessA 3 1 = 0 ∧
    tiledWitnessA 3 2 = 1 / 2 ∧ tiledWitnessA 3 3 = 5 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [tiledWitnessA_def, tiledWitnessDhat_def, Matrix.mul_apply,
        Matrix.transpose_apply, tiledWitnessB_apply, Fin.sum_univ_four]
      norm_num

private theorem tiledWitnessA_cond_bounds :
    (2 : ℝ) ^ (32 : ℕ) ≤ tiledWitnessA.l2CondNumber ∧
    tiledWitnessA.l2CondNumber ≤ (2 : ℝ) ^ (38 : ℕ) ∧
    (cholScaled tiledWitnessA).l2CondNumber ≤ 256 := by
  have hA := tiledWitnessA_posDef
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    tiledWitnessA_entries
  let DhatInv : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![((2 : ℝ) ^ (-16 : ℤ)), 1, 1, 1]
  have hDDinv : tiledWitnessDhat * DhatInv = 1 ∧ DhatInv * tiledWitnessDhat = 1 := by
    constructor <;>
    · ext i j; rw [tiledWitnessDhat_def, Matrix.diagonal_mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp
  have hAinv_eq : tiledWitnessA⁻¹ =
      (DhatInv * tiledWitnessBInv) * (DhatInv * tiledWitnessBInv)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    obtain ⟨hBR, hBL⟩ := tiledWitnessB_mul_inv
    calc tiledWitnessA * ((DhatInv * tiledWitnessBInv) * (DhatInv * tiledWitnessBInv)ᵀ)
        = tiledWitnessDhat * tiledWitnessBᵀ *
            (tiledWitnessB * ((tiledWitnessDhat * DhatInv) * tiledWitnessBInv)) *
            tiledWitnessBInvᵀ * DhatInvᵀ := by
          rw [tiledWitnessA_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = tiledWitnessDhat * (tiledWitnessBInv * tiledWitnessB)ᵀ * DhatInvᵀ := by
          rw [hDDinv.1, Matrix.one_mul, hBR, Matrix.mul_one, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = tiledWitnessDhat * DhatInv := by
          rw [hBL, Matrix.transpose_one, Matrix.mul_one,
            show DhatInvᵀ = DhatInv from Matrix.diagonal_transpose _]
      _ = 1 := hDDinv.1
  have hrt4 : Real.sqrt (((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 4 := by
    rw [show (((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmaxA : Matrix.maxNorm tiledWitnessA ≤ (2 : ℝ) ^ (32 : ℕ) :=
    (Matrix.maxNorm_le_iff (by positivity)).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, h00, h01, h02, h03, h10, h11, h12, h13,
          h20, h21, h22, h23, h30, h31, h32, h33] <;> norm_num
  have hAnorm_le : ‖tiledWitnessA‖ ≤ 4 * (2 : ℝ) ^ (32 : ℕ) :=
    (l2_opNorm_le_sqrt_mul_maxNorm _).trans (by rw [hrt4]; nlinarith)
  have hmaxDBinv : Matrix.maxNorm (DhatInv * tiledWitnessBInv) ≤ 1 :=
    (Matrix.maxNorm_le_iff zero_le_one).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [DhatInv, tiledWitnessBInv, Matrix.diagonal_mul] <;> norm_num
  have hDBinv_norm : ‖DhatInv * tiledWitnessBInv‖ ≤ 4 :=
    (l2_opNorm_le_sqrt_mul_maxNorm _).trans (by rw [hrt4]; nlinarith)
  have hAinv_le : ‖tiledWitnessA⁻¹‖ ≤ 16 := by
    rw [hAinv_eq]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hDBinv_norm
      ((Matrix.l2_opNorm_transpose _).le.trans hDBinv_norm) (norm_nonneg _) (by norm_num)).trans
      (by norm_num))
  have hAnorm_ge : (2 : ℝ) ^ (32 : ℕ) ≤ ‖tiledWitnessA‖ := by
    have h := abs_apply_le_l2_opNorm tiledWitnessA 0 0
    rw [h00, abs_of_pos (by positivity)] at h
    exact (by norm_num : (2 : ℝ) ^ (32 : ℕ) = (2 : ℝ) ^ (32 : ℤ)).symm ▸ h
  have hAinv_ge : 1 ≤ ‖tiledWitnessA⁻¹‖ := by
    have h11 : tiledWitnessA⁻¹ 1 1 = 1 := by
      rw [hAinv_eq, Matrix.mul_apply, Fin.sum_univ_four]
      simp [DhatInv, tiledWitnessBInv, Matrix.diagonal_mul]
    calc (1 : ℝ) = |tiledWitnessA⁻¹ 1 1| := by rw [h11, abs_one]
      _ ≤ ‖tiledWitnessA⁻¹‖ := abs_apply_le_l2_opNorm tiledWitnessA⁻¹ 1 1
  have hcond_ge : (2 : ℝ) ^ (32 : ℕ) ≤ tiledWitnessA.l2CondNumber := by
    rw [Matrix.l2CondNumber_def, ← mul_one ((2 : ℝ) ^ (32 : ℕ))]
    exact mul_le_mul hAnorm_ge hAinv_ge zero_le_one (by positivity)
  have hcond_le : tiledWitnessA.l2CondNumber ≤ (2 : ℝ) ^ (38 : ℕ) := by
    rw [Matrix.l2CondNumber_def]
    exact (mul_le_mul hAnorm_le hAinv_le (norm_nonneg _) (by positivity)).trans (by norm_num)
  have hH_le : (cholScaled tiledWitnessA).l2CondNumber ≤ 256 := by
    let D := cholDiag tiledWitnessA; let H := cholScaled tiledWitnessA
    have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp (isUnit_cholDiag hA)
    have hA_det : IsUnit tiledWitnessA.det := tiledWitnessA.isUnit_iff_isUnit_det.mp hA.isUnit
    have hDT : Dᵀ = D := (cholDiag_isSymm tiledWitnessA).eq
    let W := D * (DhatInv * tiledWitnessBInv)
    have hHinv_eq : H⁻¹ = W * Wᵀ := by
      refine Matrix.inv_eq_right_inv ?_
      calc H * (W * Wᵀ)
          = D⁻¹ * (tiledWitnessA * (D⁻¹ * D) *
              ((DhatInv * tiledWitnessBInv) * (DhatInv * tiledWitnessBInv)ᵀ)) * D := by
            rw [show H = D⁻¹ * tiledWitnessA * D⁻¹ from cholScaled_def _]
            dsimp only [W]; rw [Matrix.transpose_mul, hDT]; simp only [Matrix.mul_assoc]
        _ = D⁻¹ * (tiledWitnessA * tiledWitnessA⁻¹) * D := by
            rw [Matrix.nonsing_inv_mul D hD_det, Matrix.mul_one, hAinv_eq]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hA_det, Matrix.mul_one, Matrix.nonsing_inv_mul D hD_det]
    have hsqrt54 : Real.sqrt (5 / 4) ≤ 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (5 / 4 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    have hs0 : Real.sqrt (tiledWitnessA 0 0) = (2 : ℝ) ^ (16 : ℤ) := by
      rw [h00, show (2 : ℝ) ^ (32 : ℤ) = ((2 : ℝ) ^ (16 : ℤ)) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    have hs1 : Real.sqrt (tiledWitnessA 1 1) = Real.sqrt (5 / 4) := by rw [h11]
    have hs2 : Real.sqrt (tiledWitnessA 2 2) = Real.sqrt (5 / 4) := by rw [h22]
    have hs3 : Real.sqrt (tiledWitnessA 3 3) = Real.sqrt (5 / 4) := by rw [h33]
    have hmaxW : Matrix.maxNorm W ≤ 2 :=
      (Matrix.maxNorm_le_iff (by norm_num)).mpr fun i j ↦ by
        have hBinv_le : ∀ r c : Fin 4, |tiledWitnessBInv r c| ≤ 1 := fun r c ↦ by
          fin_cases r <;> fin_cases c <;> simp [tiledWitnessBInv] <;> norm_num
        dsimp only [W]; rw [← Matrix.mul_assoc]
        have hDDinv_eq : D * DhatInv =
            Matrix.diagonal ![1, Real.sqrt (5 / 4), Real.sqrt (5 / 4), Real.sqrt (5 / 4)] := by
          dsimp only [D, DhatInv]; rw [cholDiag_def, Matrix.diagonal_mul_diagonal]
          congr 1; funext k; fin_cases k <;> simp [hs0, hs1, hs2, hs3]
        rw [hDDinv_eq, Matrix.diagonal_mul, abs_mul]
        have hleft : |![1, Real.sqrt (5 / 4), Real.sqrt (5 / 4), Real.sqrt (5 / 4)] i| ≤ 2 := by
          fin_cases i
          · change |(1 : ℝ)| ≤ 2; norm_num
          · change |Real.sqrt (5 / 4)| ≤ 2; rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt54
          · change |Real.sqrt (5 / 4)| ≤ 2; rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt54
          · change |Real.sqrt (5 / 4)| ≤ 2; rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt54
        exact (mul_le_mul hleft (hBinv_le i j) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hW_norm : ‖W‖ ≤ 8 := (l2_opNorm_le_sqrt_mul_maxNorm _).trans (by rw [hrt4]; nlinarith)
    have hHinv_norm : ‖H⁻¹‖ ≤ 64 := by
      rw [hHinv_eq]
      exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hW_norm
        ((Matrix.l2_opNorm_transpose _).le.trans hW_norm) (norm_nonneg _) (by norm_num)).trans
        (by norm_num))
    rw [Matrix.l2CondNumber_def]
    exact (mul_le_mul (l2_opNorm_cholScaled_le hA) hHinv_norm (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  exact ⟨hcond_ge, hcond_le, hH_le⟩

private theorem isBinaryFloat_53_five_fourths :
    FloatingPoint.IsBinaryFloat FloatingPoint.binary64Precision (5 / 4 : ℝ) := by
  rw [FloatingPoint.isBinaryFloat_iff]; right
  refine ⟨0, 5 * 2 ^ 50, ?_, ?_, ?_⟩
  · rw [FloatingPoint.binary64Precision_def]; norm_num
  · rw [FloatingPoint.binary64Precision_def]; norm_num
  · rw [FloatingPoint.binary64Precision_def]; norm_num

private theorem rnBinade_53_five_fourths :
    FloatingPoint.rnBinade FloatingPoint.binary64Precision (5 / 4 : ℝ) = 5 / 4 :=
  FloatingPoint.rnBinade_eq_self_of_isBinaryFloat
    (by rw [FloatingPoint.binary64Precision_def]; norm_num) isBinaryFloat_53_five_fourths

private theorem tiledWitnessA_tiledCholesky_completes :
    let flAdd := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a + c)
    let flSub := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a - c)
    let flMul := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c)
    let flDiv := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a / c)
    let flSqrt := fun a ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (Real.sqrt a)
    TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt bin64Trsm bin64Gemm tiledWitnessA := by
  intro flAdd flSub flMul flDiv flSqrt
  have hp : 1 ≤ FloatingPoint.binary64Precision := by
    rw [FloatingPoint.binary64Precision_def]; norm_num
  have rn1 : FloatingPoint.rnBinade FloatingPoint.binary64Precision 1 = 1 :=
    FloatingPoint.rnBinade_one hp
  have rn54 : FloatingPoint.rnBinade FloatingPoint.binary64Precision (5 / 4) = 5 / 4 :=
    rnBinade_53_five_fourths
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    tiledWitnessA_entries
  have he_inl0 : tileSplitEquiv 1 2 (.inl 0) = (0 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
  have he_inl1 : tileSplitEquiv 1 2 (.inl 1) = (1 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inl]; rfl)
  have he_inr0 : tileSplitEquiv 1 2 (.inr 0) = (2 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inr]; rfl)
  have he_inr1 : tileSplitEquiv 1 2 (.inr 1) = (3 : Fin (2 * 2)) :=
    Fin.ext (by rw [val_tileSplitEquiv_inr]; rfl)
  let A11 := tileBlock11 (N := 1) (b := 2) tiledWitnessA
  have hA11_00 : A11 0 0 = (2 : ℝ) ^ (32 : ℤ) := by
    simp only [A11, tileBlock11_apply, he_inl0]; exact h00
  have hA11_10 : A11 1 0 = (2 : ℝ) ^ (15 : ℤ) := by
    simp only [A11, tileBlock11_apply, he_inl1, he_inl0]; exact h10
  have hA11_11 : A11 1 1 = 5 / 4 := by
    simp only [A11, tileBlock11_apply, he_inl1]; exact h11
  let L11 := unblockedCholesky flAdd flSub flMul flDiv flSqrt A11
  have hrad11_0 : cholStepRadicand flAdd flSub flMul flDiv flSqrt A11 0 = (2 : ℝ) ^ (32 : ℤ) := by
    rw [cholStepRadicand_def]; dsimp only [flSub]; rw [flDotFin_zero, sub_zero, hA11_00]
    exact FloatingPoint.rnBinade_zpow_two hp 32
  have hL11_00 : L11 0 0 = (2 : ℝ) ^ (16 : ℤ) := by
    dsimp only [L11]; rw [unblockedCholesky_apply_diag, hrad11_0]; dsimp only [flSqrt]
    rw [show Real.sqrt ((2 : ℝ) ^ (32 : ℤ)) = (2 : ℝ) ^ (16 : ℤ) by
      rw [show (2 : ℝ) ^ (32 : ℤ) = ((2 : ℝ) ^ (16 : ℤ)) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]]
    exact FloatingPoint.rnBinade_zpow_two hp 16
  have hL11_10 : L11 1 0 = (2 : ℝ) ^ (-1 : ℤ) := by
    rw [show L11 1 0 = unblockedCholesky flAdd flSub flMul flDiv flSqrt A11 1 0 from rfl,
      unblockedCholesky_apply_lt flAdd flSub flMul flDiv flSqrt A11 (by decide : (0 : Fin 2) < 1),
      flDotFin_zero]
    change FloatingPoint.rnBinade FloatingPoint.binary64Precision
      (FloatingPoint.rnBinade FloatingPoint.binary64Precision (A11 1 0 - 0) / L11 0 0) = _
    rw [sub_zero, hA11_10, hL11_00, FloatingPoint.rnBinade_zpow_two hp 15,
      show (2 : ℝ) ^ (15 : ℤ) / (2 : ℝ) ^ (16 : ℤ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
    exact FloatingPoint.rnBinade_zpow_two hp (-1)
  have hrad11_1 : cholStepRadicand flAdd flSub flMul flDiv flSqrt A11 1 = 1 := by
    rw [cholStepRadicand_def]; dsimp only [flSub, flMul]
    have hdot : flDotFin flAdd
        (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c))
        (fun k : Fin (1 : Fin 2).val ↦ L11 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩)
        (fun k : Fin (1 : Fin 2).val ↦ L11 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩) =
        FloatingPoint.rnBinade FloatingPoint.binary64Precision (L11 1 0 * L11 1 0) := by
      rw [flDotFin_one]; rfl
    change FloatingPoint.rnBinade FloatingPoint.binary64Precision
      (A11 1 1 - flDotFin flAdd flMul _ _) = 1
    rw [hdot, hL11_10, hA11_11,
      show (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      FloatingPoint.rnBinade_zpow_two hp (-2),
      show (5 : ℝ) / 4 - (2 : ℝ) ^ (-2 : ℤ) = 1 by norm_num]
    exact rn1
  have hL11_11 : L11 1 1 = 1 := by
    dsimp only [L11]; rw [unblockedCholesky_apply_diag, hrad11_1]; dsimp only [flSqrt]
    rw [Real.sqrt_one]; exact rn1
  have hcomp11 : UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A11 := by
    rw [unblockedCholeskyCompletes_iff]; intro i; fin_cases i
    · change 0 < cholStepRadicand flAdd flSub flMul flDiv flSqrt A11 0
      rw [hrad11_0]; positivity
    · change 0 < cholStepRadicand flAdd flSub flMul flDiv flSqrt A11 1
      rw [hrad11_1]; norm_num
  let A21 := tileBlock21 (N := 1) (b := 2) tiledWitnessA
  have hA21 : A21 0 0 = (2 : ℝ) ^ (15 : ℤ) ∧ A21 0 1 = 1 / 4 ∧ A21 1 0 = 0 ∧ A21 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [A21, tileBlock21_apply, he_inl0, he_inl1, he_inr0, he_inr1] <;>
      first | exact h20 | exact h21 | exact h30 | exact h31
  let L21 := (bin64Trsm L11 A21ᵀ)ᵀ
  have hL21 : L21 0 0 = (2 : ℝ) ^ (-1 : ℤ) ∧ L21 0 1 = 0 ∧ L21 1 0 = 0 ∧ L21 1 1 = 0 := by
    have h00_y : bin64Trsm L11 A21ᵀ 0 0 = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [bin64Trsm_apply, forwardSubst_apply, flDotFin_zero]
      simp only [Matrix.transpose_apply, hA21.1, hL11_00, sub_zero,
        FloatingPoint.rnBinade_zpow_two hp 15,
        show (2 : ℝ) ^ (15 : ℤ) / (2 : ℝ) ^ (16 : ℤ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
      exact FloatingPoint.rnBinade_zpow_two hp (-1)
    have h10_y : bin64Trsm L11 A21ᵀ 1 0 = 0 := by
      rw [bin64Trsm_apply, forwardSubst_apply, flDotFin_one]
      change FloatingPoint.rnBinade _ (FloatingPoint.rnBinade _
        (A21 0 1 - FloatingPoint.rnBinade _ (L11 1 0 * bin64Trsm L11 A21ᵀ 0 0)) / L11 1 1) = 0
      rw [hA21.2.1, hL11_10, h00_y, hL11_11,
        show (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
        FloatingPoint.rnBinade_zpow_two hp (-2),
        show (1 : ℝ) / 4 - (2 : ℝ) ^ (-2 : ℤ) = 0 by norm_num,
        FloatingPoint.rnBinade_zero, zero_div, FloatingPoint.rnBinade_zero]
    have h01_y : bin64Trsm L11 A21ᵀ 0 1 = 0 := by
      rw [bin64Trsm_apply, forwardSubst_apply, flDotFin_zero]
      simp only [Matrix.transpose_apply, hA21.2.2.1, sub_zero, FloatingPoint.rnBinade_zero,
        zero_div]
    have h11_y : bin64Trsm L11 A21ᵀ 1 1 = 0 := by
      rw [bin64Trsm_apply, forwardSubst_apply, flDotFin_one]
      change FloatingPoint.rnBinade _ (FloatingPoint.rnBinade _
        (A21 1 1 - FloatingPoint.rnBinade _ (L11 1 0 * bin64Trsm L11 A21ᵀ 0 1)) / L11 1 1) = 0
      rw [hA21.2.2.2, h01_y, mul_zero, FloatingPoint.rnBinade_zero, sub_zero,
        FloatingPoint.rnBinade_zero, zero_div, FloatingPoint.rnBinade_zero]
    exact ⟨h00_y, h10_y, h01_y, h11_y⟩
  let Ahat22 := tileSchurUpdate flSub bin64Gemm (tileBlock22 (N := 1) (b := 2) tiledWitnessA) L21
  have hA22 : tileBlock22 (N := 1) (b := 2) tiledWitnessA 0 0 = 5 / 4 ∧
      tileBlock22 (N := 1) (b := 2) tiledWitnessA 1 0 = 1 / 2 ∧
      tileBlock22 (N := 1) (b := 2) tiledWitnessA 1 1 = 5 / 4 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [tileBlock22_apply, he_inr0, he_inr1] <;>
      first | exact h22 | exact h32 | exact h33
  have hsyrk : syrk bin64Gemm L21 0 0 = (2 : ℝ) ^ (-2 : ℤ) ∧
      syrk bin64Gemm L21 1 0 = 0 ∧ syrk bin64Gemm L21 1 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [syrk_def, symmetrizeLower_apply, ite_eq_left_of_eq_true _ _ (eq_true (by decide)),
        bin64Gemm_apply, flDotFin_succ_succ, flDotFin_one]
      change FloatingPoint.rnBinade _ (FloatingPoint.rnBinade _ (L21 0 0 * L21 0 0) +
        FloatingPoint.rnBinade _ (L21 0 1 * L21 0 1)) = (2 : ℝ) ^ (-2 : ℤ)
      rw [hL21.1, hL21.2.1, mul_zero, FloatingPoint.rnBinade_zero, add_zero,
        show (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
        FloatingPoint.rnBinade_zpow_two hp (-2), FloatingPoint.rnBinade_zpow_two hp (-2)]
    · rw [syrk_def, symmetrizeLower_apply, ite_eq_left_of_eq_true _ _ (eq_true (by decide)),
        bin64Gemm_apply, flDotFin_succ_succ, flDotFin_one]
      change FloatingPoint.rnBinade _ (FloatingPoint.rnBinade _ (L21 1 0 * L21 0 0) +
        FloatingPoint.rnBinade _ (L21 1 1 * L21 0 1)) = 0
      simp only [hL21.2.2.1, hL21.2.2.2, zero_mul, FloatingPoint.rnBinade_zero, add_zero]
    · rw [syrk_def, symmetrizeLower_apply, ite_eq_left_of_eq_true _ _ (eq_true (by decide)),
        bin64Gemm_apply, flDotFin_succ_succ, flDotFin_one]
      change FloatingPoint.rnBinade _ (FloatingPoint.rnBinade _ (L21 1 0 * L21 1 0) +
        FloatingPoint.rnBinade _ (L21 1 1 * L21 1 1)) = 0
      simp only [hL21.2.2.1, hL21.2.2.2, zero_mul, FloatingPoint.rnBinade_zero, add_zero]
  have hAhat22 : Ahat22 0 0 = 1 ∧ Ahat22 1 0 = (2 : ℝ) ^ (-1 : ℤ) ∧ Ahat22 1 1 = 5 / 4 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Ahat22, tileSchurUpdate_apply, le_refl, ↓reduceIte, hA22.1, hsyrk.1]
      dsimp only [flSub]
      rw [show (5 : ℝ) / 4 - (2 : ℝ) ^ (-2 : ℤ) = 1 by norm_num]; exact rn1
    · simp only [Ahat22, tileSchurUpdate_apply, show (0 : Fin (1 * 2)) ≤ 1 by decide, ↓reduceIte,
        hA22.2.1, hsyrk.2.1]
      dsimp only [flSub]; rw [sub_zero, show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
      exact FloatingPoint.rnBinade_zpow_two hp (-1)
    · simp only [Ahat22, tileSchurUpdate_apply, le_refl, ↓reduceIte, hA22.2.2, hsyrk.2.2]
      dsimp only [flSub]; rw [sub_zero]; exact rn54
  have hAhat11_eq : tileBlock11 (N := 0) (b := 2) Ahat22 = Ahat22 := by
    ext i j; simp only [tileBlock11_apply]
    congr 1 <;> exact Fin.ext (val_tileSplitEquiv_inl 0 2 _)
  let L22 := unblockedCholesky flAdd flSub flMul flDiv flSqrt Ahat22
  have hrad22_0 : cholStepRadicand flAdd flSub flMul flDiv flSqrt Ahat22 0 = 1 := by
    rw [cholStepRadicand_def]; dsimp only [flSub]; rw [flDotFin_zero, sub_zero, hAhat22.1]
    exact rn1
  have hL22_00 : L22 0 0 = 1 := by
    dsimp only [L22]; rw [unblockedCholesky_apply_diag, hrad22_0]; dsimp only [flSqrt]
    rw [Real.sqrt_one]; exact rn1
  have hL22_10 : L22 1 0 = (2 : ℝ) ^ (-1 : ℤ) := by
    rw [show L22 1 0 = unblockedCholesky flAdd flSub flMul flDiv flSqrt Ahat22 1 0 from rfl,
      unblockedCholesky_apply_lt flAdd flSub flMul flDiv flSqrt Ahat22
        (by decide : (0 : Fin 2) < 1), flDotFin_zero]
    change FloatingPoint.rnBinade FloatingPoint.binary64Precision
      (FloatingPoint.rnBinade FloatingPoint.binary64Precision (Ahat22 1 0 - 0) / L22 0 0) = _
    rw [sub_zero, hAhat22.2.1, hL22_00, div_one, FloatingPoint.rnBinade_zpow_two hp (-1)]
    exact FloatingPoint.rnBinade_zpow_two hp (-1)
  have hrad22_1 : cholStepRadicand flAdd flSub flMul flDiv flSqrt Ahat22 1 = 1 := by
    rw [cholStepRadicand_def]; dsimp only [flSub, flMul]
    have hdot : flDotFin flAdd
        (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c))
        (fun k : Fin (1 : Fin 2).val ↦ L22 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩)
        (fun k : Fin (1 : Fin 2).val ↦ L22 1 ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩) =
        FloatingPoint.rnBinade FloatingPoint.binary64Precision (L22 1 0 * L22 1 0) := by
      rw [flDotFin_one]; rfl
    change FloatingPoint.rnBinade FloatingPoint.binary64Precision
      (Ahat22 1 1 - flDotFin flAdd flMul _ _) = 1
    rw [hdot, hL22_10, hAhat22.2.2,
      show (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      FloatingPoint.rnBinade_zpow_two hp (-2),
      show (5 : ℝ) / 4 - (2 : ℝ) ^ (-2 : ℤ) = 1 by norm_num]
    exact rn1
  have hcomp22 : UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt Ahat22 := by
    rw [unblockedCholeskyCompletes_iff]; intro i; fin_cases i
    · change 0 < cholStepRadicand flAdd flSub flMul flDiv flSqrt Ahat22 0
      rw [hrad22_0]; norm_num
    · change 0 < cholStepRadicand flAdd flSub flMul flDiv flSqrt Ahat22 1
      rw [hrad22_1]; norm_num
  rw [tiledCholeskyCompletes_succ (N := 1) (b := 2)]; refine ⟨hcomp11, ?_⟩
  change TiledCholeskyCompletes (N := 1) (b := 2) flAdd flSub flMul flDiv flSqrt
    bin64Trsm bin64Gemm Ahat22
  rw [tiledCholeskyCompletes_succ (N := 0) (b := 2), tiledCholeskyCompletes_zero]
  exact ⟨by rwa [hAhat11_eq], trivial⟩

/-- **Joint intended-domain binary64 non-vacuity witness for tiled Cholesky** on `Fin (2 * 2)`
(`N = 2`, `b = 2`): `tiledWitnessA` is non-diagonal SPD with `tiledWitnessA 0 2 ≠ 0`,
`2 ^ 32 ≤ tiledWitnessA.l2CondNumber` while `(cholScaled tiledWitnessA).l2CondNumber ≤ 256`,
runs `tiledCholesky` to completion under IEEE-754 binary64 `rnBinade 53` arithmetic with
`bin64Trsm` and `bin64Gemm`, and simultaneously satisfies all hypotheses of both
`theorem_two_tiledCholesky_gradeA` (`gA = 8`, `fA = 3`) and
`theorem_two_tiledCholesky_gradeC` (`gC = 16`, `fC = 6`). -/
theorem exists_fin4_nonDiag_spd_theorem2_witness :
    let A := tiledWitnessA; let rhs := tiledWitnessRhs
    let u := FloatingPoint.binary64UnitRoundoff
    let flAdd := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a + c)
    let flSub := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a - c)
    let flMul := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c)
    let flDiv := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a / c)
    let flSqrt := fun a ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (Real.sqrt a)
    A.PosDef ∧ ∃ x : Fin (2 * 2) → ℝ,
      A 0 1 ≠ 0 ∧ A 0 2 ≠ 0 ∧ (cholScaled A).l2CondNumber ≤ 256 ∧
      (2 : ℝ) ^ (32 : ℕ) ≤ A.l2CondNumber ∧
      A *ᵥ x = rhs ∧ rhs ≠ 0 ∧ 0 ≤ u ∧
      (∀ {m : ℕ}, m ≤ 2 * 2 → ∀ (L : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin m) ℝ),
        L.IsLowerTriangular → (∀ i, L i i ≠ 0) → IsTrsmGradeA 8 u L B (bin64Trsm L B)) ∧
      (∀ {m : ℕ}, m ≤ 2 * 2 → ∀ (X : Matrix (Fin m) (Fin 2) ℝ),
        IsGemmGradeA 3 u X Xᵀ (bin64Gemm X Xᵀ)) ∧
      (∀ {m : ℕ}, m ≤ 2 * 2 → ∀ (L : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin m) ℝ),
        L.IsLowerTriangular → (∀ i, L i i ≠ 0) → IsTrsmGradeC 16 u L B (bin64Trsm L B)) ∧
      (∀ {m : ℕ}, m ≤ 2 * 2 → ∀ (X : Matrix (Fin m) (Fin 2) ℝ),
        IsGemmGradeC 6 u X Xᵀ (bin64Gemm X Xᵀ)) ∧
      TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt bin64Trsm bin64Gemm A ∧
      (cholScaled A).l2CondNumber * (16 * ((2 * 2 : ℕ) : ℝ) * (2 : ℝ) *
        (2 * ((2 : ℝ) + 3) * u + ((2 : ℝ) * 8 + (2 : ℝ) * 3) * u)) ≤ 1 / 2 ∧
      A.l2CondNumber * (16 * (2 : ℝ) * (4 * ((2 * 2 : ℕ) : ℝ) * ((2 : ℝ) + 3) * u +
        ((2 * 2 : ℕ) : ℝ) * (2 * 16 + 6) * u)) ≤ 1 / 2 := by
  intro A rhs u flAdd flSub flMul flDiv flSqrt
  have hA := tiledWitnessA_posDef
  obtain ⟨_, h01, h02, _⟩ := tiledWitnessA_entries
  obtain ⟨hcond_ge, hcond_le, hH_le⟩ := tiledWitnessA_cond_bounds
  have hu_eq : u = (2 : ℝ) ^ (-53 : ℤ) := FloatingPoint.binary64UnitRoundoff_eq
  have hu_nn : 0 ≤ u := by rw [hu_eq]; positivity
  have hAx : A *ᵥ (A⁻¹ *ᵥ rhs) = rhs := by
    have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  refine ⟨hA, A⁻¹ *ᵥ rhs, by dsimp only [A]; rw [h01]; positivity,
    by dsimp only [A]; rw [h02]; positivity, hH_le, hcond_ge,
    hAx, fun h0 ↦ by have := congr_fun h0 0; simp [rhs, tiledWitnessRhs_def] at this, hu_nn,
    fun _ L B htri hdiag ↦ isTrsmGradeA_bin64Trsm L B htri hdiag,
    fun _ X ↦ isGemmGradeA_bin64Gemm X Xᵀ,
    fun _ L B htri hdiag ↦ by
      have hC := (isTrsmGradeA_bin64Trsm L B htri hdiag).isTrsmGradeC (by norm_num) hu_nn
      simpa only [Fintype.card_fin, Nat.cast_ofNat,
        show (2 : ℝ) * 8 = 16 by norm_num] using hC,
    fun _ X ↦ by
      have hC := (isGemmGradeA_bin64Gemm X Xᵀ).isGemmGradeC (by norm_num) hu_nn
      simpa only [Fintype.card_fin, Nat.cast_ofNat,
        show (2 : ℝ) * 3 = 6 by norm_num] using hC,
    tiledWitnessA_tiledCholesky_completes, ?_, ?_⟩
  · calc (cholScaled A).l2CondNumber * (16 * ((2 * 2 : ℕ) : ℝ) * (2 : ℝ) *
        (2 * ((2 : ℝ) + 3) * u + ((2 : ℝ) * 8 + (2 : ℝ) * 3) * u))
        ≤ 256 * (16 * ((2 * 2 : ℕ) : ℝ) * (2 : ℝ) *
            (2 * ((2 : ℝ) + 3) * (2 : ℝ) ^ (-53 : ℤ) +
              ((2 : ℝ) * 8 + (2 : ℝ) * 3) * (2 : ℝ) ^ (-53 : ℤ))) := by
          rw [← hu_eq]; exact mul_le_mul_of_nonneg_right hH_le (by positivity)
      _ ≤ 1 / 2 := by norm_num
  · calc A.l2CondNumber * (16 * (2 : ℝ) * (4 * ((2 * 2 : ℕ) : ℝ) * ((2 : ℝ) + 3) * u +
        ((2 * 2 : ℕ) : ℝ) * (2 * 16 + 6) * u))
        ≤ (2 : ℝ) ^ (38 : ℕ) * (16 * (2 : ℝ) * (4 * ((2 * 2 : ℕ) : ℝ) * ((2 : ℝ) + 3) *
            (2 : ℝ) ^ (-53 : ℤ) + ((2 * 2 : ℕ) : ℝ) * (2 * 16 + 6) * (2 : ℝ) ^ (-53 : ℤ))) := by
          rw [← hu_eq]; exact mul_le_mul_of_nonneg_right hcond_le (by positivity)
      _ ≤ 1 / 2 := by norm_num

end Fin4Witness

end Papers.arxiv_2609_12307
