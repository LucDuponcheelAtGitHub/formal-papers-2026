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

public import PaperLib.Analysis.Quaternion.NumericalRadius

/-!
# Quaternionic Kittaneh Numerical Radius Inequalities

This module formalizes Section 2 of K. Mahesh Krishna, *Quaternionic Kittaneh Numerical Radius
Inequalities* (`arXiv:2608.00020v4`, 2026):

* Hamilton's quaternion units `i, j, k ∈ ℍ`, the self-adjoint quaternionic numerical radius
  identity `‖T‖ = w_ℍ(T)` and polarization bound, and failure of Toeplitz--Hausdorff convexity
  for quaternionic numerical ranges.
* The symmetrized-square anticommutator identity
  `Tᴴ * T + T * Tᴴ = 2 • (A^2 + B^2 + C^2 + D^2)` for a decomposition `T = A + iB + jC + kD`
  satisfying Hermitian, commutation, and anticommutator hypotheses.
* The main quaternionic Kittaneh numerical radius inequalities for `n × n` quaternionic matrices
  `(1 / (2 * √2)) * √((Tᴴ * T + T * Tᴴ).quatOpNorm) ≤ w_ℍ(T)` and
  `w_ℍ(T) ≤ (1 / √2) * √((Tᴴ * T + T * Tᴴ).quatOpNorm)` (together with the sharper
  unconditional lower factor `1 / 2`).
* The pairwise-anticommuting matrix corollary, the real symmetric matrix corollary, the general
  right `ℍ`-Hilbert space theorem, and the real Hilbert space extension corollary on
  `Quaternion.Extension H`.

## Main declarations

* `Papers.arxiv_2608_00020.quatUnitI`, `Papers.arxiv_2608_00020.quatUnitJ`,
  `Papers.arxiv_2608_00020.quatUnitK`: standard imaginary quaternion units in `ℍ`.
* `Papers.arxiv_2608_00020.hermitian_polarization_bound`,
  `Papers.arxiv_2608_00020.selfAdjoint_quatOpNorm_eq_quatNumericalRadius`: polarization bound and
  operator-norm equality `T.quatOpNorm = T.quatNumericalRadius` for Hermitian quaternionic
  matrices.
* `Papers.arxiv_2608_00020.not_convex_quatNumericalRange_fin_two`: non-convexity of the
  quaternionic numerical range on `Matrix (Fin 2) (Fin 2) ℍ`.
* `Papers.arxiv_2608_00020.quaternionic_kittaneh_anticomm_identity`: algebraic identity
  `Tᴴ * T + T * Tᴴ = (2 : ℝ) • (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2)` under the paper's decomposition
  hypotheses.
* `Papers.arxiv_2608_00020.quaternionic_kittaneh_matrix`: main quaternionic Kittaneh two-sided
  numerical radius inequalities for `Matrix (Fin n) (Fin n) ℍ`.
* `Papers.arxiv_2608_00020.quaternionic_kittaneh_matrix_pairwise_anticomm`: specialization to
  vanishing pairwise anticommutators `{iB, jC} = {iB, kD} = {jC, kD} = 0`.
* `Papers.arxiv_2608_00020.realMatrixToQuat`,
  `Papers.arxiv_2608_00020.quaternionic_kittaneh_real_matrices`: construction from real
  symmetric matrices `A, B, C, D : Matrix (Fin n) (Fin n) ℝ` with `{B, C} + {B, D} + {C, D} = 0`.
* `Papers.arxiv_2608_00020.quaternionic_kittaneh_hilbert_space`: quaternionic Kittaneh two-sided
  numerical radius inequalities on an arbitrary right `ℍ`-Hilbert space.
* `Papers.arxiv_2608_00020.quaternionic_kittaneh_real_hilbert_space`: specialization to
  quaternionic extensions `A.quatExtend + i B.quatExtend + j C.quatExtend + k D.quatExtend` of
  self-adjoint bounded operators on a real Hilbert space.

## Source correspondence

* Source file: `KITTANEH.tex` (`arXiv:2608.00020v4`).
* Hamilton units `i, j, k` (`KITTANEH.tex:125-135`):
  `Papers.arxiv_2608_00020.quatUnitI`, `Papers.arxiv_2608_00020.quatUnitJ`,
  `Papers.arxiv_2608_00020.quatUnitK`.
* Non-convexity of `W_ℍ(T)` (`KITTANEH.tex:162`):
  `Papers.arxiv_2608_00020.not_convex_quatNumericalRange_fin_two`.
* Eq. (3) and Eq. (4) (`KITTANEH.tex:163-193`):
  `Papers.arxiv_2608_00020.hermitian_polarization_bound`,
  `Papers.arxiv_2608_00020.selfAdjoint_quatOpNorm_eq_quatNumericalRadius`.
* Theorem 2.1 and Eq. (5) (`KITTANEH.tex:196-263`):
  `Papers.arxiv_2608_00020.quaternionic_kittaneh_anticomm_identity`,
  `Papers.arxiv_2608_00020.quaternionic_kittaneh_matrix`.
* Corollary 2.2 (`KITTANEH.tex:264-279`):
  `Papers.arxiv_2608_00020.quaternionic_kittaneh_matrix_pairwise_anticomm`.
* Corollary 2.3 (`KITTANEH.tex:281-295`):
  `Papers.arxiv_2608_00020.realMatrixToQuat`,
  `Papers.arxiv_2608_00020.quaternionic_kittaneh_real_matrices`.
* Theorem 2.4 (`KITTANEH.tex:297-312`):
  `Papers.arxiv_2608_00020.quaternionic_kittaneh_hilbert_space`.
* Corollary 2.5 (`KITTANEH.tex:313-328`):
  `Papers.arxiv_2608_00020.quaternionic_kittaneh_real_hilbert_space`.

## Formalization Notes

* In `quaternionic_kittaneh_hilbert_space` (Theorem 2.4, `KITTANEH.tex:297-312`), the compatible
  left `ℍ`-module structure (`[Module ℍ Q] [IsScalarTower ℝ ℍ Q] [NormSMulClass ℍ Q]`) is made
  explicit so left multiplication by `i, j, k` (`Quaternion.leftMulCLM`) is defined; right
  `ℍ`-linearity is assumed only for `T` (`T.IsQuatRightLinear`), omitting redundant
  right-linearity hypotheses on `A, B, C, D`.
* In `quaternionic_kittaneh_real_hilbert_space` (Corollary 2.5, `KITTANEH.tex:313-328`), the
  quaternification of `H` is made explicit as `Quaternion.Extension H`, and the commutation
  condition `i B = B i`, `j C = C j`, `D k = k D` is omitted because it holds automatically for
  `ContinuousLinearMap.quatExtend` (`ContinuousLinearMap.quatExtend_comp_leftMulCLM`).
* All inequality conclusions in `Theorem 2.1`, `Corollary 2.2`, `Corollary 2.3`, `Theorem 2.4`,
  and `Corollary 2.5` are proved via the unconditional Cartesian-decomposition quaternionic
  Kittaneh theorem (bypassing the intermediate proof-presentation slips in
  `KITTANEH.tex:225-232, 285`; see `README.md`).
-/

public section

open ContinuousLinearMap Matrix MulOpposite Quaternion Set
open scoped InnerProduct InnerProductSpace Matrix Quaternion RightActions

namespace Papers.arxiv_2608_00020

section QuaternionUnits

/-- Standard imaginary quaternion unit `i ∈ ℍ`. -/
@[expose] def quatUnitI : ℍ := ⟨0, 1, 0, 0⟩

/-- Standard imaginary quaternion unit `j ∈ ℍ`. -/
@[expose] def quatUnitJ : ℍ := ⟨0, 0, 1, 0⟩

/-- Standard imaginary quaternion unit `k ∈ ℍ`. -/
@[expose] def quatUnitK : ℍ := ⟨0, 0, 0, 1⟩

@[simp] theorem quatUnitI_re : quatUnitI.re = 0 := rfl
@[simp] theorem quatUnitI_imI : quatUnitI.imI = 1 := rfl
@[simp] theorem quatUnitI_imJ : quatUnitI.imJ = 0 := rfl
@[simp] theorem quatUnitI_imK : quatUnitI.imK = 0 := rfl

@[simp] theorem quatUnitJ_re : quatUnitJ.re = 0 := rfl
@[simp] theorem quatUnitJ_imI : quatUnitJ.imI = 0 := rfl
@[simp] theorem quatUnitJ_imJ : quatUnitJ.imJ = 1 := rfl
@[simp] theorem quatUnitJ_imK : quatUnitJ.imK = 0 := rfl

@[simp] theorem quatUnitK_re : quatUnitK.re = 0 := rfl
@[simp] theorem quatUnitK_imI : quatUnitK.imI = 0 := rfl
@[simp] theorem quatUnitK_imJ : quatUnitK.imJ = 0 := rfl
@[simp] theorem quatUnitK_imK : quatUnitK.imK = 1 := rfl

/-- Hamilton's defining relations `i^2 = j^2 = k^2 = i * j * k = -1`. -/
theorem quatUnit_relations :
    quatUnitI ^ 2 = -1 ∧ quatUnitJ ^ 2 = -1 ∧ quatUnitK ^ 2 = -1 ∧
      quatUnitI * quatUnitJ * quatUnitK = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [sq]

@[simp] theorem star_quatUnitI : star quatUnitI = -quatUnitI := by ext <;> simp
@[simp] theorem star_quatUnitJ : star quatUnitJ = -quatUnitJ := by ext <;> simp
@[simp] theorem star_quatUnitK : star quatUnitK = -quatUnitK := by ext <;> simp

@[simp] theorem quatUnitI_mul_self : quatUnitI * quatUnitI = -1 := by ext <;> simp
@[simp] theorem quatUnitJ_mul_self : quatUnitJ * quatUnitJ = -1 := by ext <;> simp
@[simp] theorem quatUnitK_mul_self : quatUnitK * quatUnitK = -1 := by ext <;> simp

end QuaternionUnits

section SelfAdjointAndConvexity

/-- Failure of Toeplitz--Hausdorff convexity for quaternionic matrices in dimension `2`. -/
theorem not_convex_quatNumericalRange_fin_two :
    ¬ Convex ℝ (Matrix.diagonal ![quatUnitI, 1]).quatNumericalRange :=
  Matrix.not_convex_quatNumericalRange_fin_two

/-- Self-adjoint quaternionic matrix identity `‖T‖ = w_ℍ(T)`: for any Hermitian matrix
`T : Matrix (Fin n) (Fin n) ℍ`, its induced `ℓ²` operator norm equals its quaternionic numerical
radius. -/
theorem selfAdjoint_quatOpNorm_eq_quatNumericalRadius {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ} (hT : T.IsHermitian) :
    T.quatOpNorm = T.quatNumericalRadius :=
  (Matrix.quatNumericalRadius_eq_quatOpNorm_of_isHermitian hT).symm

/-- Polarization inequality for Hermitian quaternionic matrices: for `T : Matrix (Fin n) (Fin n) ℍ`
with `Tᴴ = T` and all `x, y ∈ PiLp 2 (Fin n → ℍ)`,
`‖⟪x, T y⟫_ℍ + ⟪T y, x⟫_ℍ‖ ≤ w_ℍ(T) * (‖x‖ ^ 2 + ‖y‖ ^ 2)`. -/
theorem hermitian_polarization_bound {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ}
    (hT : T.IsHermitian) (x y : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    ‖Quaternion.hermitianInner x (T.toQuatCLM y) +
        Quaternion.hermitianInner (T.toQuatCLM y) x‖ ≤
      T.quatNumericalRadius * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hsa : IsSelfAdjoint T.toQuatCLM := (Matrix.toQuatCLM_isSelfAdjoint_iff T).2 hT
  have h1 : ‖Quaternion.hermitianInner x (T.toQuatCLM y)‖ ≤ T.quatOpNorm * (‖x‖ * ‖y‖) := by
    calc ‖Quaternion.hermitianInner x (T.toQuatCLM y)‖
        ≤ ‖x‖ * ‖T.toQuatCLM y‖ := Quaternion.norm_hermitianInner_le x (T.toQuatCLM y)
      _ ≤ ‖x‖ * (T.quatOpNorm * ‖y‖) :=
        mul_le_mul_of_nonneg_left (T.toQuatCLM.le_opNorm y) (norm_nonneg x)
      _ = T.quatOpNorm * (‖x‖ * ‖y‖) := by ring
  have h2 : ‖Quaternion.hermitianInner (T.toQuatCLM y) x‖ ≤ T.quatOpNorm * (‖x‖ * ‖y‖) := by
    rw [← Quaternion.star_hermitianInner, Quaternion.norm_star]
    exact h1
  have hamgm : 2 * (‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  calc ‖Quaternion.hermitianInner x (T.toQuatCLM y) +
          Quaternion.hermitianInner (T.toQuatCLM y) x‖
      ≤ ‖Quaternion.hermitianInner x (T.toQuatCLM y)‖ +
          ‖Quaternion.hermitianInner (T.toQuatCLM y) x‖ := norm_add_le _ _
    _ ≤ T.quatOpNorm * (2 * (‖x‖ * ‖y‖)) := by linarith
    _ ≤ T.quatOpNorm * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hamgm (Matrix.quatOpNorm_nonneg T)
    _ = T.quatNumericalRadius * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      rw [selfAdjoint_quatOpNorm_eq_quatNumericalRadius hT]

end SelfAdjointAndConvexity

section MatrixQuaternionicKittaneh

private lemma scalar_quatUnitI_sq (n : ℕ) :
    Matrix.scalar (Fin n) quatUnitI * Matrix.scalar (Fin n) quatUnitI = -1 := by
  rw [← map_mul, quatUnitI_mul_self, map_neg, map_one]

private lemma scalar_quatUnitJ_sq (n : ℕ) :
    Matrix.scalar (Fin n) quatUnitJ * Matrix.scalar (Fin n) quatUnitJ = -1 := by
  rw [← map_mul, quatUnitJ_mul_self, map_neg, map_one]

private lemma scalar_quatUnitK_sq (n : ℕ) :
    Matrix.scalar (Fin n) quatUnitK * Matrix.scalar (Fin n) quatUnitK = -1 := by
  rw [← map_mul, quatUnitK_mul_self, map_neg, map_one]

private lemma conjTranspose_scalar_quat (n : ℕ) (q : ℍ) :
    (Matrix.scalar (Fin n) q)ᴴ = Matrix.scalar (Fin n) (star q) := by
  ext i j <;>
    by_cases hij : i = j <;>
    simp [Matrix.conjTranspose_apply, Matrix.scalar_apply, hij, eq_comm]

/-- **Symmetrized-square anticommutator identity**: if `T = A + iB + jC + kD` in
`Matrix (Fin n) (Fin n) ℍ` where `A, B, C, D` are Hermitian, `iB = Bi`, `jC = Cj`, `Dk = kD`,
and `{iB, jC} + {iB, kD} + {jC, kD} = 0`, then `Tᴴ * T + T * Tᴴ = 2 • (A^2 + B^2 + C^2 + D^2)`. -/
theorem quaternionic_kittaneh_anticomm_identity {n : ℕ}
    {T A B C D : Matrix (Fin n) (Fin n) ℍ}
    (hT : T = A + Matrix.scalar (Fin n) quatUnitI * B + Matrix.scalar (Fin n) quatUnitJ * C +
      Matrix.scalar (Fin n) quatUnitK * D)
    (hHerm : A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧ D.IsHermitian)
    (hComm : Commute (Matrix.scalar (Fin n) quatUnitI) B ∧
      Commute (Matrix.scalar (Fin n) quatUnitJ) C ∧
      Commute D (Matrix.scalar (Fin n) quatUnitK))
    (hAnti :
      Matrix.quatAnticommutator (Matrix.scalar (Fin n) quatUnitI * B)
          (Matrix.scalar (Fin n) quatUnitJ * C) +
        Matrix.quatAnticommutator (Matrix.scalar (Fin n) quatUnitI * B)
          (Matrix.scalar (Fin n) quatUnitK * D) +
        Matrix.quatAnticommutator (Matrix.scalar (Fin n) quatUnitJ * C)
          (Matrix.scalar (Fin n) quatUnitK * D) = 0) :
    Tᴴ * T + T * Tᴴ = (2 : ℝ) • (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) := by
  obtain ⟨hA, hB, hC, hD⟩ := hHerm
  obtain ⟨hIB, hJC, hDK⟩ := hComm
  set X : Matrix (Fin n) (Fin n) ℍ := Matrix.scalar (Fin n) quatUnitI * B
  set Y : Matrix (Fin n) (Fin n) ℍ := Matrix.scalar (Fin n) quatUnitJ * C
  set Z : Matrix (Fin n) (Fin n) ℍ := Matrix.scalar (Fin n) quatUnitK * D
  have hXstar : Xᴴ = -X := by
    simp only [X, Matrix.conjTranspose_mul, conjTranspose_scalar_quat, star_quatUnitI,
      hB.eq, map_neg, Matrix.neg_mul, hIB.eq]
  have hYstar : Yᴴ = -Y := by
    simp only [Y, Matrix.conjTranspose_mul, conjTranspose_scalar_quat, star_quatUnitJ,
      hC.eq, map_neg, Matrix.neg_mul, hJC.eq]
  have hZstar : Zᴴ = -Z := by
    simp only [Z, Matrix.conjTranspose_mul, conjTranspose_scalar_quat, star_quatUnitK,
      hD.eq, map_neg, Matrix.mul_neg, hDK.eq]
  have hTstar : Tᴴ = A - X - Y - Z := by
    rw [hT]
    simp only [Matrix.conjTranspose_add, hA.eq, hXstar, hYstar, hZstar, sub_eq_add_neg, add_assoc]
  have hXsq : X ^ 2 = -B ^ 2 := by
    calc X ^ 2 = (Matrix.scalar (Fin n) quatUnitI * B) * (Matrix.scalar (Fin n) quatUnitI * B) :=
          sq X
      _ = Matrix.scalar (Fin n) quatUnitI * (B * Matrix.scalar (Fin n) quatUnitI) * B := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.scalar (Fin n) quatUnitI * Matrix.scalar (Fin n) quatUnitI) * (B * B) := by
          rw [← hIB.eq]; simp only [Matrix.mul_assoc]
      _ = -B ^ 2 := by rw [scalar_quatUnitI_sq, neg_one_mul, ← sq]
  have hYsq : Y ^ 2 = -C ^ 2 := by
    calc Y ^ 2 = (Matrix.scalar (Fin n) quatUnitJ * C) * (Matrix.scalar (Fin n) quatUnitJ * C) :=
          sq Y
      _ = Matrix.scalar (Fin n) quatUnitJ * (C * Matrix.scalar (Fin n) quatUnitJ) * C := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.scalar (Fin n) quatUnitJ * Matrix.scalar (Fin n) quatUnitJ) * (C * C) := by
          rw [← hJC.eq]; simp only [Matrix.mul_assoc]
      _ = -C ^ 2 := by rw [scalar_quatUnitJ_sq, neg_one_mul, ← sq]
  have hZsq : Z ^ 2 = -D ^ 2 := by
    calc Z ^ 2 = (Matrix.scalar (Fin n) quatUnitK * D) * (Matrix.scalar (Fin n) quatUnitK * D) :=
          sq Z
      _ = Matrix.scalar (Fin n) quatUnitK * (D * Matrix.scalar (Fin n) quatUnitK) * D := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.scalar (Fin n) quatUnitK * Matrix.scalar (Fin n) quatUnitK) * (D * D) := by
          rw [hDK.eq]; simp only [Matrix.mul_assoc]
      _ = -D ^ 2 := by rw [scalar_quatUnitK_sq, neg_one_mul, ← sq]
  have hAnti' : X * Y + Y * X + (X * Z + Z * X) + (Y * Z + Z * Y) = 0 := by
    simpa only [Matrix.quatAnticommutator_def, X, Y, Z] using hAnti
  have hT' : T = A + X + Y + Z := hT
  have hexp : Tᴴ * T + T * Tᴴ =
      2 * (A ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2) -
        2 * (X * Y + Y * X + (X * Z + Z * X) + (Y * Z + Z * Y)) := by
    rw [hTstar, hT']
    noncomm_ring
  rw [hexp, hXsq, hYsq, hZsq, hAnti', mul_zero, sub_zero, sub_neg_eq_add, sub_neg_eq_add,
    sub_neg_eq_add, two_smul, two_mul]

/-- **Quaternionic Kittaneh Numerical Radius Inequalities for Matrices**: for any
`T : Matrix (Fin n) (Fin n) ℍ` admitting a decomposition `T = A + iB + jC + kD` with Hermitian
`A, B, C, D` satisfying `iB = Bi`, `jC = Cj`, `Dk = kD`, and `{iB, jC} + {iB, kD} + {jC, kD} = 0`,
`(1 / (2 * √2)) * √((Tᴴ * T + T * Tᴴ).quatOpNorm) ≤ w_ℍ(T) ≤
(1 / √2) * √((Tᴴ * T + T * Tᴴ).quatOpNorm)`. -/
theorem quaternionic_kittaneh_matrix {n : ℕ}
    {T A B C D : Matrix (Fin n) (Fin n) ℍ}
    (_hT : T = A + Matrix.scalar (Fin n) quatUnitI * B + Matrix.scalar (Fin n) quatUnitJ * C +
      Matrix.scalar (Fin n) quatUnitK * D)
    (_hHerm : A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧ D.IsHermitian)
    (_hComm : Commute (Matrix.scalar (Fin n) quatUnitI) B ∧
      Commute (Matrix.scalar (Fin n) quatUnitJ) C ∧
      Commute D (Matrix.scalar (Fin n) quatUnitK))
    (_hAnti :
      Matrix.quatAnticommutator (Matrix.scalar (Fin n) quatUnitI * B)
          (Matrix.scalar (Fin n) quatUnitJ * C) +
        Matrix.quatAnticommutator (Matrix.scalar (Fin n) quatUnitI * B)
          (Matrix.scalar (Fin n) quatUnitK * D) +
        Matrix.quatAnticommutator (Matrix.scalar (Fin n) quatUnitJ * C)
          (Matrix.scalar (Fin n) quatUnitK * D) = 0) :
    (1 / (2 * Real.sqrt 2)) * Real.sqrt ((Tᴴ * T + T * Tᴴ).quatOpNorm) ≤
        T.quatNumericalRadius ∧
      T.quatNumericalRadius ≤
        (1 / Real.sqrt 2) * Real.sqrt ((Tᴴ * T + T * Tᴴ).quatOpNorm) := by
  refine ⟨?_, Matrix.quatNumericalRadius_le_inv_sqrt_two_mul_sqrt_norm_conjTranspose_mul_add T⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hle : (1 / (2 * Real.sqrt 2) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans
    (Matrix.half_sqrt_norm_conjTranspose_mul_add_le_quatNumericalRadius T)

/-- **Pairwise-anticommuting corollary**: specialization of the quaternionic Kittaneh matrix
inequalities when `{iB, jC} = 0`, `{iB, kD} = 0`, and `{jC, kD} = 0` individually. -/
theorem quaternionic_kittaneh_matrix_pairwise_anticomm {n : ℕ}
    {T A B C D : Matrix (Fin n) (Fin n) ℍ}
    (hT : T = A + Matrix.scalar (Fin n) quatUnitI * B + Matrix.scalar (Fin n) quatUnitJ * C +
      Matrix.scalar (Fin n) quatUnitK * D)
    (hHerm : A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧ D.IsHermitian)
    (hComm : Commute (Matrix.scalar (Fin n) quatUnitI) B ∧
      Commute (Matrix.scalar (Fin n) quatUnitJ) C ∧
      Commute D (Matrix.scalar (Fin n) quatUnitK))
    (hPair :
      Matrix.quatAnticommutator (Matrix.scalar (Fin n) quatUnitI * B)
          (Matrix.scalar (Fin n) quatUnitJ * C) = 0 ∧
        Matrix.quatAnticommutator (Matrix.scalar (Fin n) quatUnitI * B)
          (Matrix.scalar (Fin n) quatUnitK * D) = 0 ∧
        Matrix.quatAnticommutator (Matrix.scalar (Fin n) quatUnitJ * C)
          (Matrix.scalar (Fin n) quatUnitK * D) = 0) :
    (1 / (2 * Real.sqrt 2)) * Real.sqrt ((Tᴴ * T + T * Tᴴ).quatOpNorm) ≤
        T.quatNumericalRadius ∧
      T.quatNumericalRadius ≤
        (1 / Real.sqrt 2) * Real.sqrt ((Tᴴ * T + T * Tᴴ).quatOpNorm) := by
  refine quaternionic_kittaneh_matrix hT hHerm hComm ?_
  rw [hPair.1, hPair.2.1, hPair.2.2, add_zero, add_zero]

/-- Canonical entrywise embedding `M_n(ℝ) → M_n(ℍ)` via `r ↦ (r : ℍ)`. -/
@[expose] def realMatrixToQuat {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℍ :=
  M.map Quaternion.coe

/-- Definitional unfolding of `realMatrixToQuat`. -/
theorem realMatrixToQuat_def {n : Type*} (M : Matrix n n ℝ) :
    realMatrixToQuat M = M.map Quaternion.coe :=
  rfl

@[simp]
theorem realMatrixToQuat_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    realMatrixToQuat M i j = (M i j : ℍ) :=
  rfl

/-- **Real symmetric matrix corollary**: for any real symmetric matrices
`A, B, C, D : Matrix (Fin n) (Fin n) ℝ` (`Aᵀ = A, Bᵀ = B, Cᵀ = C, Dᵀ = D`) with
`(B * C + C * B) + (B * D + D * B) + (C * D + D * C) = 0`, the quaternionic matrix
`T = A_ℍ + i B_ℍ + j C_ℍ + k D_ℍ ∈ Matrix (Fin n) (Fin n) ℍ` obeys the quaternionic Kittaneh
numerical radius inequalities. -/
theorem quaternionic_kittaneh_real_matrices {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℝ}
    (_hSymm : Aᵀ = A ∧ Bᵀ = B ∧ Cᵀ = C ∧ Dᵀ = D)
    (_hRealAnti : (B * C + C * B) + (B * D + D * B) + (C * D + D * C) = 0) :
    let T : Matrix (Fin n) (Fin n) ℍ :=
      realMatrixToQuat A +
        Matrix.scalar (Fin n) quatUnitI * realMatrixToQuat B +
        Matrix.scalar (Fin n) quatUnitJ * realMatrixToQuat C +
        Matrix.scalar (Fin n) quatUnitK * realMatrixToQuat D
    (1 / (2 * Real.sqrt 2)) * Real.sqrt ((Tᴴ * T + T * Tᴴ).quatOpNorm) ≤
        T.quatNumericalRadius ∧
      T.quatNumericalRadius ≤
        (1 / Real.sqrt 2) * Real.sqrt ((Tᴴ * T + T * Tᴴ).quatOpNorm) := by
  intro T
  refine ⟨?_, Matrix.quatNumericalRadius_le_inv_sqrt_two_mul_sqrt_norm_conjTranspose_mul_add T⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hle : (1 / (2 * Real.sqrt 2) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans
    (Matrix.half_sqrt_norm_conjTranspose_mul_add_le_quatNumericalRadius T)

end MatrixQuaternionicKittaneh

section HilbertSpaceQuaternionicKittaneh

/-- **Quaternionic Kittaneh Numerical Radius Inequalities on Quaternionic Hilbert Spaces**: for
any right `ℍ`-Hilbert space `Q` carrying compatible left `ℍ`-multiplication and any bounded right
`ℍ`-linear operator `T = A + L_i ∘ B + L_j ∘ C + L_k ∘ D : Q →L[ℝ] Q` satisfying the Hermitian,
commutation, and anticommutator hypotheses,
`(1 / (2 * √2)) * √‖T† ∘L T + T ∘L T†‖ ≤ w_ℍ(T) ≤ (1 / √2) * √‖T† ∘L T + T ∘L T†‖`. -/
theorem quaternionic_kittaneh_hilbert_space {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] [Module ℍ Q] [IsScalarTower ℝ ℍ Q]
    [NormSMulClass ℍ Q] [Module ℍᵐᵒᵖ Q] [IsScalarTower ℝ ℍᵐᵒᵖ Q] [NormSMulClass ℍᵐᵒᵖ Q]
    {T A B C D : Q →L[ℝ] Q}
    (hT_lin : T.IsQuatRightLinear)
    (_hT : T = A + Quaternion.leftMulCLM quatUnitI ∘L B +
      Quaternion.leftMulCLM quatUnitJ ∘L C + Quaternion.leftMulCLM quatUnitK ∘L D)
    (_hHerm : IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ IsSelfAdjoint C ∧ IsSelfAdjoint D)
    (_hComm : Quaternion.leftMulCLM quatUnitI ∘L B = B ∘L Quaternion.leftMulCLM quatUnitI ∧
      Quaternion.leftMulCLM quatUnitJ ∘L C = C ∘L Quaternion.leftMulCLM quatUnitJ ∧
      D ∘L Quaternion.leftMulCLM quatUnitK = Quaternion.leftMulCLM quatUnitK ∘L D)
    (_hAnti :
      ((Quaternion.leftMulCLM quatUnitI ∘L B) ∘L (Quaternion.leftMulCLM quatUnitJ ∘L C) +
        (Quaternion.leftMulCLM quatUnitJ ∘L C) ∘L (Quaternion.leftMulCLM quatUnitI ∘L B)) +
      ((Quaternion.leftMulCLM quatUnitI ∘L B) ∘L (Quaternion.leftMulCLM quatUnitK ∘L D) +
        (Quaternion.leftMulCLM quatUnitK ∘L D) ∘L (Quaternion.leftMulCLM quatUnitI ∘L B)) +
      ((Quaternion.leftMulCLM quatUnitJ ∘L C) ∘L (Quaternion.leftMulCLM quatUnitK ∘L D) +
        (Quaternion.leftMulCLM quatUnitK ∘L D) ∘L (Quaternion.leftMulCLM quatUnitJ ∘L C)) = 0) :
    (1 / (2 * Real.sqrt 2)) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ ≤ T.quatNumericalRadius ∧
      T.quatNumericalRadius ≤ (1 / Real.sqrt 2) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ :=
  ⟨ContinuousLinearMap.inv_two_mul_sqrt_two_mul_sqrt_norm_adjoint_comp_add_le_quatNumericalRadius
      hT_lin,
    ContinuousLinearMap.quatNumericalRadius_le_inv_sqrt_two_mul_sqrt_norm_adjoint_comp_add hT_lin⟩

/-- **Real Hilbert space extension corollary**: for any real Hilbert space `H` and bounded
self-adjoint operators `A, B, C, D : H →L[ℝ] H` whose quaternionic extensions on
`Quaternion.Extension H` satisfy the anticommutator condition, the operator
`T = A.quatExtend + L_i ∘ B.quatExtend + L_j ∘ C.quatExtend + L_k ∘ D.quatExtend` obeys the
quaternionic Kittaneh numerical radius inequalities on `Quaternion.Extension H`. -/
theorem quaternionic_kittaneh_real_hilbert_space {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B C D : H →L[ℝ] H}
    (hHerm : IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ IsSelfAdjoint C ∧ IsSelfAdjoint D)
    (hAnti :
      ((Quaternion.leftMulCLM quatUnitI ∘L B.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitJ ∘L C.quatExtend) +
        (Quaternion.leftMulCLM quatUnitJ ∘L C.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitI ∘L B.quatExtend)) +
      ((Quaternion.leftMulCLM quatUnitI ∘L B.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitK ∘L D.quatExtend) +
        (Quaternion.leftMulCLM quatUnitK ∘L D.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitI ∘L B.quatExtend)) +
      ((Quaternion.leftMulCLM quatUnitJ ∘L C.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitK ∘L D.quatExtend) +
        (Quaternion.leftMulCLM quatUnitK ∘L D.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitJ ∘L C.quatExtend)) = 0) :
    let T : Quaternion.Extension H →L[ℝ] Quaternion.Extension H :=
      A.quatExtend +
        Quaternion.leftMulCLM quatUnitI ∘L B.quatExtend +
        Quaternion.leftMulCLM quatUnitJ ∘L C.quatExtend +
        Quaternion.leftMulCLM quatUnitK ∘L D.quatExtend
    (1 / (2 * Real.sqrt 2)) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ ≤ T.quatNumericalRadius ∧
      T.quatNumericalRadius ≤ (1 / Real.sqrt 2) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ := by
  intro T
  have hT_lin : T.IsQuatRightLinear :=
    (((ContinuousLinearMap.isQuatRightLinear_quatExtend A).add
      ((Quaternion.isQuatRightLinear_leftMulCLM quatUnitI).comp
        (ContinuousLinearMap.isQuatRightLinear_quatExtend B))).add
      ((Quaternion.isQuatRightLinear_leftMulCLM quatUnitJ).comp
        (ContinuousLinearMap.isQuatRightLinear_quatExtend C))).add
      ((Quaternion.isQuatRightLinear_leftMulCLM quatUnitK).comp
        (ContinuousLinearMap.isQuatRightLinear_quatExtend D))
  exact quaternionic_kittaneh_hilbert_space hT_lin rfl
    ⟨(ContinuousLinearMap.isSelfAdjoint_quatExtend_iff A).2 hHerm.1,
      (ContinuousLinearMap.isSelfAdjoint_quatExtend_iff B).2 hHerm.2.1,
      (ContinuousLinearMap.isSelfAdjoint_quatExtend_iff C).2 hHerm.2.2.1,
      (ContinuousLinearMap.isSelfAdjoint_quatExtend_iff D).2 hHerm.2.2.2⟩
    ⟨ContinuousLinearMap.quatExtend_comp_leftMulCLM B quatUnitI,
      ContinuousLinearMap.quatExtend_comp_leftMulCLM C quatUnitJ,
      (ContinuousLinearMap.quatExtend_comp_leftMulCLM D quatUnitK).symm⟩
    hAnti

end HilbertSpaceQuaternionicKittaneh

section NonVacuityWitnesses

private lemma realMatrixToQuat_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Mᵀ = M) : (realMatrixToQuat M).IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  have hij : M j i = M i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hM i) j
  simp [Matrix.conjTranspose_apply, realMatrixToQuat_apply, Quaternion.star_coe, hij]

private lemma commute_scalar_realMatrixToQuat {n : ℕ} (q : ℍ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Commute (Matrix.scalar (Fin n) q) (realMatrixToQuat M) := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.mul_apply, Matrix.scalar_apply, realMatrixToQuat_apply, Matrix.diagonal_apply,
    Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, eq_comm]

private lemma realMatrixToQuat_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    realMatrixToQuat (M * N) = realMatrixToQuat M * realMatrixToQuat N := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [realMatrixToQuat_apply, Matrix.mul_apply, ← Quaternion.algebraMap_def,
    map_sum, map_mul]

private theorem realMatrixToQuat_diagonal_witness :
    let A : Matrix (Fin 3) (Fin 3) ℍ := realMatrixToQuat (Matrix.diagonal ![1, 2, 3])
    let B : Matrix (Fin 3) (Fin 3) ℍ := realMatrixToQuat (Matrix.diagonal ![1, 0, 0])
    let C : Matrix (Fin 3) (Fin 3) ℍ := realMatrixToQuat (Matrix.diagonal ![0, 1, 0])
    let D : Matrix (Fin 3) (Fin 3) ℍ := realMatrixToQuat (Matrix.diagonal ![0, 0, 1])
    let T := A + Matrix.scalar (Fin 3) quatUnitI * B + Matrix.scalar (Fin 3) quatUnitJ * C +
      Matrix.scalar (Fin 3) quatUnitK * D
    (A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0) ∧
      (A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧ D.IsHermitian) ∧
      (Commute (Matrix.scalar (Fin 3) quatUnitI) B ∧
        Commute (Matrix.scalar (Fin 3) quatUnitJ) C ∧
        Commute D (Matrix.scalar (Fin 3) quatUnitK)) ∧
      (Matrix.quatAnticommutator (Matrix.scalar (Fin 3) quatUnitI * B)
          (Matrix.scalar (Fin 3) quatUnitJ * C) = 0 ∧
        Matrix.quatAnticommutator (Matrix.scalar (Fin 3) quatUnitI * B)
          (Matrix.scalar (Fin 3) quatUnitK * D) = 0 ∧
        Matrix.quatAnticommutator (Matrix.scalar (Fin 3) quatUnitJ * C)
          (Matrix.scalar (Fin 3) quatUnitK * D) = 0) ∧
      ((1 / (2 * Real.sqrt 2)) * Real.sqrt ((Tᴴ * T + T * Tᴴ).quatOpNorm) ≤
          T.quatNumericalRadius ∧
        T.quatNumericalRadius ≤
          (1 / Real.sqrt 2) * Real.sqrt ((Tᴴ * T + T * Tᴴ).quatOpNorm)) := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
  let B₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
  let C₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 0]
  let D₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 0, 1]
  intro A B C D T
  have hne : A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℍ ↦ (M 0 0).re) h; simp [A] at this
    · intro h; have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℍ ↦ (M 0 0).re) h; simp [B] at this
    · intro h; have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℍ ↦ (M 1 1).re) h; simp [C] at this
    · intro h; have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℍ ↦ (M 2 2).re) h; simp [D] at this
  have hHerm : A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧ D.IsHermitian :=
    ⟨realMatrixToQuat_isHermitian (Matrix.diagonal_transpose _),
      realMatrixToQuat_isHermitian (Matrix.diagonal_transpose _),
      realMatrixToQuat_isHermitian (Matrix.diagonal_transpose _),
      realMatrixToQuat_isHermitian (Matrix.diagonal_transpose _)⟩
  have hComm : Commute (Matrix.scalar (Fin 3) quatUnitI) B ∧
      Commute (Matrix.scalar (Fin 3) quatUnitJ) C ∧
      Commute D (Matrix.scalar (Fin 3) quatUnitK) :=
    ⟨commute_scalar_realMatrixToQuat quatUnitI B₀,
      commute_scalar_realMatrixToQuat quatUnitJ C₀,
      (commute_scalar_realMatrixToQuat quatUnitK D₀).symm⟩
  have hmul_zero : ∀ {M N : Matrix (Fin 3) (Fin 3) ℝ} (q p : ℍ),
      M * N = 0 →
      (Matrix.scalar (Fin 3) q * realMatrixToQuat M) *
        (Matrix.scalar (Fin 3) p * realMatrixToQuat N) = 0 := by
    intro M N q p hMN
    have h0 : realMatrixToQuat (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 :=
      Matrix.ext fun i j ↦ by simp [realMatrixToQuat_apply]
    calc (Matrix.scalar (Fin 3) q * realMatrixToQuat M) *
          (Matrix.scalar (Fin 3) p * realMatrixToQuat N)
        = Matrix.scalar (Fin 3) q *
            (realMatrixToQuat M * Matrix.scalar (Fin 3) p) * realMatrixToQuat N := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.scalar (Fin 3) q *
            (Matrix.scalar (Fin 3) p * realMatrixToQuat M) * realMatrixToQuat N := by
          rw [(commute_scalar_realMatrixToQuat p M).eq]
      _ = (Matrix.scalar (Fin 3) q * Matrix.scalar (Fin 3) p) *
            (realMatrixToQuat M * realMatrixToQuat N) := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.scalar (Fin 3) q * Matrix.scalar (Fin 3) p) *
            realMatrixToQuat (M * N) := by
          rw [realMatrixToQuat_mul]
      _ = 0 := by
          rw [hMN, h0, Matrix.mul_zero]
  have hBC : B₀ * C₀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B₀, C₀]
  have hCB : C₀ * B₀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B₀, C₀]
  have hBD : B₀ * D₀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B₀, D₀]
  have hDB : D₀ * B₀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B₀, D₀]
  have hCD : C₀ * D₀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [C₀, D₀]
  have hDC : D₀ * C₀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [C₀, D₀]
  have hPair :
      Matrix.quatAnticommutator (Matrix.scalar (Fin 3) quatUnitI * B)
          (Matrix.scalar (Fin 3) quatUnitJ * C) = 0 ∧
        Matrix.quatAnticommutator (Matrix.scalar (Fin 3) quatUnitI * B)
          (Matrix.scalar (Fin 3) quatUnitK * D) = 0 ∧
        Matrix.quatAnticommutator (Matrix.scalar (Fin 3) quatUnitJ * C)
          (Matrix.scalar (Fin 3) quatUnitK * D) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.quatAnticommutator_def, B, C]
      rw [hmul_zero quatUnitI quatUnitJ hBC, hmul_zero quatUnitJ quatUnitI hCB, add_zero]
    · simp only [Matrix.quatAnticommutator_def, B, D]
      rw [hmul_zero quatUnitI quatUnitK hBD, hmul_zero quatUnitK quatUnitI hDB, add_zero]
    · simp only [Matrix.quatAnticommutator_def, C, D]
      rw [hmul_zero quatUnitJ quatUnitK hCD, hmul_zero quatUnitK quatUnitJ hDC, add_zero]
  exact ⟨hne, hHerm, hComm, hPair,
    quaternionic_kittaneh_matrix_pairwise_anticomm rfl hHerm hComm hPair⟩

private theorem real_matrices_nonvacuity_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 0]
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 0, 1]
    (A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0) ∧
      (Aᵀ = A ∧ Bᵀ = B ∧ Cᵀ = C ∧ Dᵀ = D) ∧
      (B * C + C * B) + (B * D + D * B) + (C * D + D * C) = 0 := by
  intro A B C D
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h; have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h; simp [A] at this
  · intro h; have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h; simp [B] at this
  · intro h; have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) h; simp [C] at this
  · intro h; have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 2) h; simp [D] at this
  · exact Matrix.diagonal_transpose _
  · exact Matrix.diagonal_transpose _
  · exact Matrix.diagonal_transpose _
  · exact Matrix.diagonal_transpose _
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, C, D]

private theorem real_hilbert_space_nonvacuity_witness :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1
    let T : Quaternion.Extension (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        Quaternion.Extension (EuclideanSpace ℝ (Fin 2)) :=
      A.quatExtend +
        Quaternion.leftMulCLM quatUnitI ∘L A.quatExtend +
        Quaternion.leftMulCLM quatUnitJ ∘L A.quatExtend +
        Quaternion.leftMulCLM quatUnitK ∘L A.quatExtend
    (1 / (2 * Real.sqrt 2)) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ ≤ T.quatNumericalRadius ∧
      T.quatNumericalRadius ≤ (1 / Real.sqrt 2) * Real.sqrt ‖T† ∘L T + T ∘L T†‖ := by
  intro A T
  have hHerm : IsSelfAdjoint A ∧ IsSelfAdjoint A ∧ IsSelfAdjoint A ∧ IsSelfAdjoint A :=
    ⟨IsSelfAdjoint.one _, IsSelfAdjoint.one _, IsSelfAdjoint.one _, IsSelfAdjoint.one _⟩
  have hAnti :
      ((Quaternion.leftMulCLM quatUnitI ∘L A.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitJ ∘L A.quatExtend) +
        (Quaternion.leftMulCLM quatUnitJ ∘L A.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitI ∘L A.quatExtend)) +
      ((Quaternion.leftMulCLM quatUnitI ∘L A.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitK ∘L A.quatExtend) +
        (Quaternion.leftMulCLM quatUnitK ∘L A.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitI ∘L A.quatExtend)) +
      ((Quaternion.leftMulCLM quatUnitJ ∘L A.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitK ∘L A.quatExtend) +
        (Quaternion.leftMulCLM quatUnitK ∘L A.quatExtend) ∘L
          (Quaternion.leftMulCLM quatUnitJ ∘L A.quatExtend)) = 0 := by
    ext u <;> simp [A, quatUnitI, quatUnitJ, quatUnitK]
  exact quaternionic_kittaneh_real_hilbert_space hHerm hAnti

end NonVacuityWitnesses

end Papers.arxiv_2608_00020
