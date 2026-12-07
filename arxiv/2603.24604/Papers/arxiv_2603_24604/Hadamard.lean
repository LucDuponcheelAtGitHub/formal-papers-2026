module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Xuekang Liu, Bruno Clerckx,
   "Analog Computing with Hybrid Couplers and Phase Shifters", arXiv:2603.24604 (v2),
   https://arxiv.org/abs/2603.24604. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2603_24604.MainTheorem
import Mathlib.Tactic

/-!
# Analog Computing with Hybrid Couplers and Phase Shifters: Hadamard Transform

This module formalizes Section VII and Appendix D of
*"Analog Computing with Hybrid Couplers and Phase Shifters"* (`arXiv:2603.24604v2`), in Lean with
standard Lean axioms.

## Main declarations
- `hadamardTwoReal`, `hadamardMatrixReal`, `hadamardMatrix`: Recursive normalized Hadamard
  matrices $\mathbf{H}_{2^L}$ over $\mathbb{R}$ and $\mathbb{C}$ (Definition 8), with explicit
  examples `hadamardMatrix_two`, `hadamardMatrix_four`, `hadamardMatrix_eight`.
- `hadamardMatrixReal_eq_inv_sqrt_smul`, `hadamardMatrixReal_mul_transpose`,
  `hadamardMatrix_mem_unitaryGroup`: Link to `Matrix.hadamardPowTwo` and
  `Matrix.isHadamard_hadamardPowTwo` (`PaperLib.Combinatorics.BlockDesign.Hadamard`), plus
  unitarity of $\mathbf{H}_{2^L}$.
- `hadamardPerm`, `hadamardLayerD`, `hadamardMatrix_succ_eq`,
  `hadamardMatrix_eq_alternatingLayerProd`: Odd-even Kronecker factorization of $\mathbf{H}_{2^L}$
  (Proposition 4 and Appendix D).
- `hadamardTwo_eq_couplerPhaseBlock`, `hadamardTwo_synthesis`,
  `isPermutationMatrix_hadamardPerm`, `isLayerBlockDiag_hadamardLayerD`,
  `hasCouplerPhaseDecomposition_hadamardMatrix`, `isImplementableNetwork_hadamardMatrix`,
  `hadamardNetwork_milac_computes_hadamard`: Implementability of the $N$-port Hadamard network via
  Theorem 1 (Corollary 4) and MiLAC output computation $\mathbf{v}_2 = \frac{1}{2}\mathbf{H}_N
  \mathbf{u}$.
- `hadamardCouplerCount`, `hadamardCouplerCount_eq_logb`: Hybrid coupler count
  $C^{\mathrm{Hadamard}} = 2^{L-1} L = \frac{N}{2}\log_2 N$.

## Source correspondence
- Section VII, Definition 8: `hadamardTwoReal`, `hadamardMatrixReal`,
  `hadamardMatrix`, `hadamardMatrix_two`, `hadamardMatrix_four`, `hadamardMatrix_eight`.
- Proposition 4 and Appendix D: `hadamardPerm`, `hadamardLayerD`,
  `hadamardMatrix_succ_eq`, `hadamardMatrix_eq_alternatingLayerProd`.
- Corollary 4: `hadamardTwo_eq_couplerPhaseBlock`, `hadamardTwo_synthesis`,
  `isPermutationMatrix_hadamardPerm`, `isLayerBlockDiag_hadamardLayerD`,
  `hasCouplerPhaseDecomposition_hadamardMatrix`, `isImplementableNetwork_hadamardMatrix`,
  `hadamardNetwork_milac_computes_hadamard`, `hadamardCouplerCount`, `hadamardCouplerCount_eq_logb`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2603_24604

open Matrix
open scoped Matrix Kronecker

/-! ### Real Matrix Helpers & Recursive Hadamard Matrices -/

/-- Kronecker product $\mathbf{A} \otimes \mathbf{B} \in \mathbb{R}^{(MN) \times (MN)}$
indexed on `Fin (M * N)` via `finProdFinEquiv`. -/
def kroneckerFinReal {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (M * N)) (Fin (M * N)) ℝ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem kroneckerFinReal_def {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) :
    kroneckerFinReal A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := rfl

@[simp] theorem kroneckerFinReal_apply {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) (i j : Fin (M * N)) :
    kroneckerFinReal A B i j = A i.divNat j.divNat * B i.modNat j.modNat := rfl

@[simp] theorem kroneckerFinReal_mul {M N : ℕ} (A₁ A₂ : Matrix (Fin M) (Fin M) ℝ)
    (B₁ B₂ : Matrix (Fin N) (Fin N) ℝ) :
    kroneckerFinReal A₁ B₁ * kroneckerFinReal A₂ B₂ = kroneckerFinReal (A₁ * A₂) (B₁ * B₂) := by
  dsimp [kroneckerFinReal]; rw [submatrix_mul_equiv, ← mul_kronecker_mul]

@[simp] theorem kroneckerFinReal_transpose {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) : (kroneckerFinReal A B)ᵀ = kroneckerFinReal Aᵀ Bᵀ := by
  ext; rfl

@[simp] theorem kroneckerFinReal_smul_left {M N : ℕ} (c : ℝ) (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) : kroneckerFinReal (c • A) B = c • kroneckerFinReal A B := by
  ext; simp [mul_assoc]

@[simp] theorem kroneckerFinReal_smul_right {M N : ℕ} (c : ℝ) (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) : kroneckerFinReal A (c • B) = c • kroneckerFinReal A B := by
  ext; simp [mul_left_comm]

private theorem kroneckerFinReal_one_right {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    kroneckerFinReal A (1 : Matrix (Fin 1) (Fin 1) ℝ) = castDimReal (Nat.mul_one M).symm A := by
  ext i j
  have hm : i.modNat = j.modNat := Subsingleton.elim _ _
  have hid : i.divNat = Fin.cast (Nat.mul_one M) i := by ext; simp [Fin.divNat]
  have hjd : j.divNat = Fin.cast (Nat.mul_one M) j := by ext; simp [Fin.divNat]
  rw [kroneckerFinReal_apply, castDimReal_apply, hid, hjd, hm, Matrix.one_apply_eq, mul_one]

private theorem map_castDimReal {K N : ℕ} (h : K = N) (A : Matrix (Fin K) (Fin K) ℝ) :
    (castDimReal h A).map Complex.ofReal = castDim h (A.map Complex.ofReal) := by
  subst h; rfl

private theorem map_kroneckerFinReal {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) :
    (kroneckerFinReal A B).map Complex.ofReal =
      kroneckerFin (A.map Complex.ofReal) (B.map Complex.ofReal) := by
  ext; simp [kroneckerFinReal_apply, kroneckerFin_apply]

/-- Normalized $2 \times 2$ real Hadamard matrix $\mathbf{H}_2 = \frac{1}{\sqrt{2}}
\begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$. -/
noncomputable def hadamardTwoReal : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • ![![1, 1], ![1, -1]]

theorem hadamardTwoReal_def :
    hadamardTwoReal = (1 / Real.sqrt 2) • ![![1, 1], ![1, -1]] := rfl

@[simp] theorem hadamardTwoReal_apply (i j : Fin 2) :
    hadamardTwoReal i j = (1 / Real.sqrt 2) * (![![1, 1], ![1, -1]] i j) := rfl

@[simp] theorem hadamardTwoReal_transpose : hadamardTwoRealᵀ = hadamardTwoReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Normalized real Hadamard matrix $\mathbf{H}_{2^L} \in \mathbb{R}^{2^L \times 2^L}$ defined
recursively by $\mathbf{H}_1 = \mathbf{I}_1$, $\mathbf{H}_2$, and $\mathbf{H}_{2^{L+1}} =
\mathbf{H}_2 \otimes \mathbf{H}_{2^L}$. -/
noncomputable def hadamardMatrixReal : (L : ℕ) → Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ
  | 0 => 1
  | L + 1 =>
    castDimReal (by ring : 2 * 2 ^ L = 2 ^ (L + 1))
      (kroneckerFinReal hadamardTwoReal (hadamardMatrixReal L))

theorem hadamardMatrixReal_zero : hadamardMatrixReal 0 = 1 := rfl

theorem hadamardMatrixReal_succ (L : ℕ) :
    hadamardMatrixReal (L + 1) =
      castDimReal (by ring : 2 * 2 ^ L = 2 ^ (L + 1))
        (kroneckerFinReal hadamardTwoReal (hadamardMatrixReal L)) := rfl

theorem hadamardMatrixReal_one : hadamardMatrixReal 1 = hadamardTwoReal := by
  rw [hadamardMatrixReal_succ, hadamardMatrixReal_zero, kroneckerFinReal_one_right]
  rfl

/-- Normalized complex Hadamard matrix $\mathbf{H}_{2^L} \in \mathbb{C}^{2^L \times 2^L}$
obtained by embedding `hadamardMatrixReal L` into $\mathbb{C}$. -/
noncomputable def hadamardMatrix (L : ℕ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  (hadamardMatrixReal L).map Complex.ofReal

theorem hadamardMatrix_def (L : ℕ) :
    hadamardMatrix L = (hadamardMatrixReal L).map Complex.ofReal := rfl

@[simp] theorem hadamardMatrix_apply (L : ℕ) (i j : Fin (2 ^ L)) :
    hadamardMatrix L i j = (hadamardMatrixReal L i j : ℂ) := rfl

theorem hadamardMatrix_zero : hadamardMatrix 0 = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [hadamardMatrixReal_zero]

theorem hadamardMatrix_one : hadamardMatrix 1 = hadamardTwoReal.map Complex.ofReal := by
  rw [hadamardMatrix_def, hadamardMatrixReal_one]

theorem hadamardMatrix_succ (L : ℕ) :
    hadamardMatrix (L + 1) =
      castDim (by ring : 2 * 2 ^ L = 2 ^ (L + 1))
        (kroneckerFin (hadamardMatrix 1) (hadamardMatrix L)) := by
  rw [hadamardMatrix_def, hadamardMatrixReal_succ, map_castDimReal, map_kroneckerFinReal,
    hadamardMatrix_one, hadamardMatrix_def]

/-! ### Link to `Matrix.hadamardPowTwo` (`Matrix.IsHadamard`) and Unitarity -/

private theorem hadamardPowTwo_transpose (L : ℕ) :
    (Matrix.hadamardPowTwo L)ᵀ = Matrix.hadamardPowTwo L := by
  induction L with
  | zero => ext i j; rfl
  | succ m ih =>
    ext i j
    simp only [Matrix.transpose_apply, Matrix.hadamardPowTwo_succ, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.sylvesterDouble_apply]
    have h2 : ∀ a b : Fin 2, Matrix.hadamardTwo a b = Matrix.hadamardTwo b a := by
      intro a b; fin_cases a <;> fin_cases b <;> rfl
    have hm : ∀ a b : Fin (2 ^ m),
        Matrix.hadamardPowTwo m a b = Matrix.hadamardPowTwo m b a := fun a b ↦
      congr_fun (congr_fun ih b) a
    exact congrArg₂ (· * ·) (h2 _ _) (hm _ _)

/-- Scaling relation $\mathbf{H}_{2^L} = \frac{1}{\sqrt{2^L}} \mathbf{H}_{2^L}^{\mathbb{Z}}$
connecting the normalized real Hadamard matrix to `Matrix.hadamardPowTwo`. -/
theorem hadamardMatrixReal_eq_inv_sqrt_smul (L : ℕ) :
    hadamardMatrixReal L =
      (1 / Real.sqrt (2 ^ L : ℕ)) • (Matrix.hadamardPowTwo L).map Int.cast := by
  induction L with
  | zero =>
    ext i j; fin_cases i; fin_cases j
    simp [hadamardMatrixReal_zero, Matrix.hadamardPowTwo_zero, Matrix.hadamardOne_apply]
  | succ m ih =>
    have h2 : hadamardTwoReal = (1 / Real.sqrt 2) • Matrix.hadamardTwo.map Int.cast := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.hadamardTwo_apply]
    have hsqrt : (1 / Real.sqrt 2) * (1 / Real.sqrt (2 ^ m : ℕ)) =
        1 / Real.sqrt (2 ^ (m + 1) : ℕ) := by
      rw [one_div_mul_one_div, ← Real.sqrt_mul (by positivity)]
      congr 2; push_cast; ring
    rw [hadamardMatrixReal_succ, ih, h2, kroneckerFinReal_smul_left, kroneckerFinReal_smul_right,
      smul_smul, hsqrt, castDimReal_smul]
    congr 1; ext i j
    simp [castDimReal_apply, kroneckerFinReal_apply, Matrix.hadamardPowTwo_succ,
      Matrix.reindex_apply, Matrix.sylvesterDouble_apply]

/-- Explicit $2 \times 2$ Hadamard matrix $\mathbf{H}_2$. -/
theorem hadamardMatrix_two :
    hadamardMatrix 1 = (1 / Real.sqrt 2 : ℂ) • ![![1, 1], ![1, -1]] := by
  rw [hadamardMatrix_one]
  ext i j
  change (hadamardTwoReal i j : ℂ) = (1 / Real.sqrt 2 : ℂ) * (![![1, 1], ![1, -1]] i j)
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit $4 \times 4$ Hadamard matrix $\mathbf{H}_4$. -/
theorem hadamardMatrix_four :
    hadamardMatrix 2 = (1 / Real.sqrt 4 : ℂ) •
      ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]] := by
  let M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℤ :=
    ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]]
  have hZ : Matrix.hadamardPowTwo 2 = M := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h4 : Real.sqrt (2 ^ 2 : ℕ) = Real.sqrt 4 := by norm_num
  ext i j
  have hR := congr_fun (congr_fun (hadamardMatrixReal_eq_inv_sqrt_smul 2) i) j
  rw [hZ] at hR
  rw [hadamardMatrix_apply, hR]
  change (((1 / Real.sqrt (2 ^ 2 : ℕ)) * (M i j : ℝ) : ℝ) : ℂ) =
    (1 / Real.sqrt 4 : ℂ) * (![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1],
      ![1, -1, -1, 1]] i j)
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, h4]
  fin_cases i <;> fin_cases j <;> simp [M]

/-- Explicit $8 \times 8$ Hadamard matrix $\mathbf{H}_8$. -/
theorem hadamardMatrix_eight :
    hadamardMatrix 3 = (1 / Real.sqrt 8 : ℂ) •
      ![![1,  1,  1,  1,  1,  1,  1,  1],
        ![1, -1,  1, -1,  1, -1,  1, -1],
        ![1,  1, -1, -1,  1,  1, -1, -1],
        ![1, -1, -1,  1,  1, -1, -1,  1],
        ![1,  1,  1,  1, -1, -1, -1, -1],
        ![1, -1,  1, -1, -1,  1, -1,  1],
        ![1,  1, -1, -1, -1, -1,  1,  1],
        ![1, -1, -1,  1, -1,  1,  1, -1]] := by
  let M : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ :=
    ![![1,  1,  1,  1,  1,  1,  1,  1],
      ![1, -1,  1, -1,  1, -1,  1, -1],
      ![1,  1, -1, -1,  1,  1, -1, -1],
      ![1, -1, -1,  1,  1, -1, -1,  1],
      ![1,  1,  1,  1, -1, -1, -1, -1],
      ![1, -1,  1, -1, -1,  1, -1,  1],
      ![1,  1, -1, -1, -1, -1,  1,  1],
      ![1, -1, -1,  1, -1,  1,  1, -1]]
  have hZ : Matrix.hadamardPowTwo 3 = M := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h8 : Real.sqrt (2 ^ 3 : ℕ) = Real.sqrt 8 := by norm_num
  ext i j
  have hR := congr_fun (congr_fun (hadamardMatrixReal_eq_inv_sqrt_smul 3) i) j
  rw [hZ] at hR
  rw [hadamardMatrix_apply, hR]
  change (((1 / Real.sqrt (2 ^ 3 : ℕ)) * (M i j : ℝ) : ℝ) : ℂ) =
    (1 / Real.sqrt 8 : ℂ) *
      (![![1,  1,  1,  1,  1,  1,  1,  1],
         ![1, -1,  1, -1,  1, -1,  1, -1],
         ![1,  1, -1, -1,  1,  1, -1, -1],
         ![1, -1, -1,  1,  1, -1, -1,  1],
         ![1,  1,  1,  1, -1, -1, -1, -1],
         ![1, -1,  1, -1, -1,  1, -1,  1],
         ![1,  1, -1, -1, -1, -1,  1,  1],
         ![1, -1, -1,  1, -1,  1,  1, -1]] i j)
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, h8]
  fin_cases i <;> fin_cases j <;> simp [M]

@[simp] theorem hadamardMatrixReal_transpose (L : ℕ) :
    (hadamardMatrixReal L)ᵀ = hadamardMatrixReal L := by
  rw [hadamardMatrixReal_eq_inv_sqrt_smul, transpose_smul]
  congr 1; ext i j
  simpa using congr_arg (Int.cast : ℤ → ℝ)
    (congr_fun (congr_fun (hadamardPowTwo_transpose L) i) j)

/-- Orthogonality $\mathbf{H}_{2^L} \mathbf{H}_{2^L}^T = \mathbf{I}_{2^L}$ over $\mathbb{R}$. -/
theorem hadamardMatrixReal_mul_transpose (L : ℕ) :
    hadamardMatrixReal L * (hadamardMatrixReal L)ᵀ = 1 := by
  rw [hadamardMatrixReal_eq_inv_sqrt_smul, transpose_smul, smul_mul_smul_comm]
  have hH := (Matrix.isHadamard_hadamardPowTwo L).mul_conjTranspose
  have hU : (Matrix.hadamardPowTwo L).map (Int.castRingHom ℝ) *
      ((Matrix.hadamardPowTwo L).map (Int.castRingHom ℝ))ᵀ =
      ((2 ^ L : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) := by
    have hconj : ((Matrix.hadamardPowTwo L).map (Int.castRingHom ℝ))ᵀ =
        ((Matrix.hadamardPowTwo L)ᴴ).map (Int.castRingHom ℝ) := by ext; simp
    rw [hconj, ← Matrix.map_mul, hH]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  change ((1 / Real.sqrt (2 ^ L : ℕ)) * (1 / Real.sqrt (2 ^ L : ℕ))) •
      ((Matrix.hadamardPowTwo L).map (Int.castRingHom ℝ) *
        ((Matrix.hadamardPowTwo L).map (Int.castRingHom ℝ))ᵀ) = 1
  rw [hU, smul_smul]
  have hsq : Real.sqrt (2 ^ L : ℕ) * Real.sqrt (2 ^ L : ℕ) = (2 ^ L : ℕ) :=
    Real.mul_self_sqrt (by positivity)
  have hne : ((2 ^ L : ℕ) : ℝ) ≠ 0 := by positivity
  have hcoef : (1 / Real.sqrt (2 ^ L : ℕ) * (1 / Real.sqrt (2 ^ L : ℕ))) * ((2 ^ L : ℕ) : ℝ) =
      1 := by
    rw [one_div_mul_one_div, hsq, one_div_mul_cancel hne]
  rw [hcoef, one_smul]

theorem hadamardMatrixReal_transpose_mul (L : ℕ) :
    (hadamardMatrixReal L)ᵀ * hadamardMatrixReal L = 1 := by
  rw [hadamardMatrixReal_transpose]
  simpa [hadamardMatrixReal_transpose] using hadamardMatrixReal_mul_transpose L

@[simp] theorem hadamardMatrixReal_mul_self (L : ℕ) :
    hadamardMatrixReal L * hadamardMatrixReal L = 1 := by
  simpa [hadamardMatrixReal_transpose] using hadamardMatrixReal_mul_transpose L

@[simp] theorem hadamardMatrix_transpose (L : ℕ) : (hadamardMatrix L)ᵀ = hadamardMatrix L := by
  ext i j
  simpa [hadamardMatrix_apply] using congr_fun (congr_fun (hadamardMatrixReal_transpose L) i) j

@[simp] theorem hadamardMatrix_conjTranspose (L : ℕ) :
    (hadamardMatrix L)ᴴ = hadamardMatrix L := by
  ext i j
  simpa [hadamardMatrix_apply] using congr_fun (congr_fun (hadamardMatrixReal_transpose L) i) j

/-- Unitarity $\mathbf{H}_{2^L} \mathbf{H}_{2^L}^H = \mathbf{I}_{2^L}$ over $\mathbb{C}$. -/
theorem hadamardMatrix_mul_conjTranspose (L : ℕ) :
    hadamardMatrix L * (hadamardMatrix L)ᴴ = 1 := by
  rw [hadamardMatrix_conjTranspose, hadamardMatrix_def]
  have hmul : (hadamardMatrixReal L).map Complex.ofRealHom *
      ((hadamardMatrixReal L).map Complex.ofRealHom) =
      (hadamardMatrixReal L * (hadamardMatrixReal L)ᵀ).map Complex.ofRealHom := by
    rw [hadamardMatrixReal_transpose, ← Matrix.map_mul]
  change (hadamardMatrixReal L).map Complex.ofRealHom *
      (hadamardMatrixReal L).map Complex.ofRealHom = 1
  rw [hmul, hadamardMatrixReal_mul_transpose]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem hadamardMatrix_conjTranspose_mul (L : ℕ) :
    (hadamardMatrix L)ᴴ * hadamardMatrix L = 1 := by
  rw [hadamardMatrix_conjTranspose]
  simpa [hadamardMatrix_conjTranspose] using hadamardMatrix_mul_conjTranspose L

@[simp] theorem hadamardMatrix_mul_self (L : ℕ) :
    hadamardMatrix L * hadamardMatrix L = 1 := by
  simpa [hadamardMatrix_conjTranspose] using hadamardMatrix_mul_conjTranspose L

/-- Every normalized $2^L \times 2^L$ Hadamard matrix lies in `Matrix.unitaryGroup`. -/
theorem hadamardMatrix_mem_unitaryGroup (L : ℕ) :
    hadamardMatrix L ∈ Matrix.unitaryGroup (Fin (2 ^ L)) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (hadamardMatrix_mul_conjTranspose L)

/-! ### Odd-Even Kronecker Decomposition of Hadamard Matrices -/

/-- Permutation matrices $\mathbf{P}_\ell^{(L)}$ given by
$\mathbf{P}_\ell = (\mathbf{I}_{2^{L-\ell-1}} \otimes \tilde{\mathbf{P}}_{2^{\ell+1}}^T)
(\mathbf{I}_{2^{L-\ell}} \otimes \tilde{\mathbf{P}}_{2^\ell})$ for $\ell < L$, and
$\mathbf{P}_L = \tilde{\mathbf{P}}_{2^L}$. -/
def hadamardPerm (L ℓ : ℕ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  if h : ℓ < L then
    castDim (by rw [← Nat.pow_add]; congr 1; omega)
      (kroneckerFin (1 : Matrix (Fin (2 ^ (L - ℓ - 1))) (Fin (2 ^ (L - ℓ - 1))) ℂ)
        (oddEvenPerm (2 ^ (ℓ + 1)))ᵀ) *
    castDim (by rw [← Nat.pow_add]; congr 1; omega)
      (kroneckerFin (1 : Matrix (Fin (2 ^ (L - ℓ))) (Fin (2 ^ (L - ℓ))) ℂ)
        (oddEvenPerm (2 ^ ℓ)))
  else if ℓ = L then oddEvenPerm (2 ^ L)
  else 1

theorem hadamardPerm_def (L ℓ : ℕ) :
    hadamardPerm L ℓ =
      if h : ℓ < L then
        castDim (by rw [← Nat.pow_add]; congr 1; omega)
          (kroneckerFin (1 : Matrix (Fin (2 ^ (L - ℓ - 1))) (Fin (2 ^ (L - ℓ - 1))) ℂ)
            (oddEvenPerm (2 ^ (ℓ + 1)))ᵀ) *
        castDim (by rw [← Nat.pow_add]; congr 1; omega)
          (kroneckerFin (1 : Matrix (Fin (2 ^ (L - ℓ))) (Fin (2 ^ (L - ℓ))) ℂ)
            (oddEvenPerm (2 ^ ℓ)))
      else if ℓ = L then oddEvenPerm (2 ^ L)
      else 1 := rfl

theorem hadamardPerm_lt {L ℓ : ℕ} (h : ℓ < L) :
    hadamardPerm L ℓ =
      castDim (by rw [← Nat.pow_add]; congr 1; omega)
        (kroneckerFin (1 : Matrix (Fin (2 ^ (L - ℓ - 1))) (Fin (2 ^ (L - ℓ - 1))) ℂ)
          (oddEvenPerm (2 ^ (ℓ + 1)))ᵀ) *
      castDim (by rw [← Nat.pow_add]; congr 1; omega)
        (kroneckerFin (1 : Matrix (Fin (2 ^ (L - ℓ))) (Fin (2 ^ (L - ℓ))) ℂ)
          (oddEvenPerm (2 ^ ℓ))) := by
  simp only [hadamardPerm, h, ↓reduceDIte]

theorem hadamardPerm_eq (L : ℕ) : hadamardPerm L L = oddEvenPerm (2 ^ L) := by
  simp [hadamardPerm]

@[simp] theorem hadamardPerm_zero (L : ℕ) : hadamardPerm L 0 = 1 := by
  by_cases h : 0 < L
  · have h1 : oddEvenPerm (2 ^ 0) = 1 := oddEvenPerm_one
    have h2 : oddEvenPerm (2 ^ (0 + 1)) = 1 := oddEvenPerm_two
    rw [hadamardPerm_lt h, h1, h2, transpose_one, kroneckerFin_one, kroneckerFin_one,
      castDim_one, castDim_one, mul_one]
  · have hL : L = 0 := by omega
    subst hL; simp [hadamardPerm_eq]

/-- Block-diagonal layer matrix $\mathbf{D} = \mathbf{I}_{2^{L-1}} \otimes \mathbf{H}_2$ for
$L \ge 1$. -/
noncomputable def hadamardLayerD (L : ℕ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  if hL : 1 ≤ L then
    castDim (by rw [← Nat.pow_add, Nat.sub_add_cancel hL])
      (kroneckerFin (1 : Matrix (Fin (2 ^ (L - 1))) (Fin (2 ^ (L - 1))) ℂ) (hadamardMatrix 1))
  else 1

theorem hadamardLayerD_def (L : ℕ) :
    hadamardLayerD L =
      if hL : 1 ≤ L then
        castDim (by rw [← Nat.pow_add, Nat.sub_add_cancel hL])
          (kroneckerFin (1 : Matrix (Fin (2 ^ (L - 1))) (Fin (2 ^ (L - 1))) ℂ) (hadamardMatrix 1))
      else 1 := rfl

theorem hadamardLayerD_of_pos {L : ℕ} (hL : 1 ≤ L) :
    hadamardLayerD L =
      castDim (by rw [← Nat.pow_add, Nat.sub_add_cancel hL])
        (kroneckerFin (1 : Matrix (Fin (2 ^ (L - 1))) (Fin (2 ^ (L - 1))) ℂ)
          (hadamardMatrix 1)) := by
  simp only [hadamardLayerD, hL, ↓reduceDIte]

theorem hadamardLayerD_succ (L : ℕ) :
    hadamardLayerD (L + 1) =
      castDim (by ring : 2 ^ L * 2 ^ 1 = 2 ^ (L + 1))
        (kroneckerFin (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ) (hadamardMatrix 1)) := by
  rw [hadamardLayerD_of_pos (Nat.succ_pos L)]

private theorem castDim_oddEvenPerm {K N : ℕ} (h : K = N) :
    castDim h (oddEvenPerm K) = oddEvenPerm N := by subst h; rfl

private theorem castDim_kroneckerFin_one_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    castDim (Nat.one_mul N) (kroneckerFin (1 : Matrix (Fin 1) (Fin 1) ℂ) A) = A := by
  ext i j
  have hi : (Fin.cast (Nat.one_mul N).symm i).modNat = i := by
    ext; exact Nat.mod_eq_of_lt i.isLt
  have hj : (Fin.cast (Nat.one_mul N).symm j).modNat = j := by
    ext; exact Nat.mod_eq_of_lt j.isLt
  have h1 : (Fin.cast (Nat.one_mul N).symm i).divNat =
      (Fin.cast (Nat.one_mul N).symm j).divNat :=
    Subsingleton.elim _ _
  rw [castDim_apply, kroneckerFin_apply, hi, hj, h1, Matrix.one_apply_eq, one_mul]

private theorem eq_castDim_kroneckerFin_one_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    A = castDim (Nat.one_mul N) (kroneckerFin (1 : Matrix (Fin 1) (Fin 1) ℂ) A) :=
  (castDim_kroneckerFin_one_left A).symm

private theorem castDim_kroneckerFin_one_congr {M₁ M₂ K N : ℕ} (hM : M₁ = M₂)
    (h₁ : M₁ * K = N) (h₂ : M₂ * K = N) (A : Matrix (Fin K) (Fin K) ℂ) :
    castDim h₁ (kroneckerFin (1 : Matrix (Fin M₁) (Fin M₁) ℂ) A) =
      castDim h₂ (kroneckerFin (1 : Matrix (Fin M₂) (Fin M₂) ℂ) A) := by
  subst hM; rfl

private theorem castDim_kroneckerFin_one_nested {M N K P Q : ℕ} (h₁ : M * (N * K) = P)
    (h₂ : N * K = Q) (h₃ : M * Q = P) (A : Matrix (Fin K) (Fin K) ℂ) :
    castDim h₃ (kroneckerFin (1 : Matrix (Fin M) (Fin M) ℂ)
        (castDim h₂ (kroneckerFin (1 : Matrix (Fin N) (Fin N) ℂ) A))) =
      castDim (by rw [← h₁, Nat.mul_assoc])
        (kroneckerFin (1 : Matrix (Fin (M * N)) (Fin (M * N)) ℂ) A) := by
  subst h₂; subst h₁
  simp [kroneckerFin_one_kroneckerFin_one]

private theorem kroneckerFin_one_mul {M N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    kroneckerFin (1 : Matrix (Fin M) (Fin M) ℂ) (A * B) =
      kroneckerFin 1 A * kroneckerFin 1 B := by
  rw [kroneckerFin_mul, Matrix.mul_one]

/-- Recursive Kronecker identity $\mathbf{H}_{2^{L+1}} =
\tilde{\mathbf{P}}_{2^{L+1}} (\mathbf{I}_{2^L} \otimes \mathbf{H}_2)
\tilde{\mathbf{P}}_{2^{L+1}}^T (\mathbf{I}_2 \otimes \mathbf{H}_{2^L})$. -/
theorem hadamardMatrix_succ_eq (L : ℕ) :
    hadamardMatrix (L + 1) =
      oddEvenPerm (2 ^ (L + 1)) * hadamardLayerD (L + 1) * (oddEvenPerm (2 ^ (L + 1)))ᵀ *
        castDim (by ring : 2 * 2 ^ L = 2 ^ (L + 1))
          (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (hadamardMatrix L)) := by
  have hconj := oddEvenPerm_conj_kroneckerFin_one_left (2 ^ L) (hadamardMatrix 1)
  have hconjCast := congr_arg (castDim (by ring : 2 * 2 ^ L = 2 ^ (L + 1))) hconj
  rw [← castDim_mul, ← castDim_mul, ← castDim_transpose, castDim_oddEvenPerm,
    castDim_trans] at hconjCast
  have hLayer : castDim ((Nat.mul_comm (2 ^ L) 2).trans (by ring : 2 * 2 ^ L = 2 ^ (L + 1)))
      (kroneckerFin (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ) (hadamardMatrix 1)) =
      hadamardLayerD (L + 1) := by
    rw [hadamardLayerD_succ]
  rw [hLayer] at hconjCast
  rw [hadamardMatrix_succ]
  have hsplit : kroneckerFin (hadamardMatrix 1) (hadamardMatrix L) =
      kroneckerFin (hadamardMatrix 1) (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ) *
        kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (hadamardMatrix L) := by
    rw [kroneckerFin_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hsplit, ← castDim_mul, ← hconjCast]

private theorem castDim_kroneckerFin_one_alternatingLayerProd {N K : ℕ} (h : 2 * N = K) (M : ℕ)
    (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    castDim h (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (alternatingLayerProd M P D)) =
      alternatingLayerProd M
        (fun ℓ ↦ castDim h (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (P ℓ)))
        (fun ℓ ↦ castDim h (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (D ℓ))) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    simp only [alternatingLayerProd_succ]
    rw [kroneckerFin_one_mul, kroneckerFin_one_mul, ← castDim_mul, ← castDim_mul, ih]

private theorem castDim_kroneckerFin_one_hadamardPerm {L ℓ : ℕ} (hℓ : ℓ < L) :
    castDim (by ring : 2 * 2 ^ L = 2 ^ (L + 1))
        (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (hadamardPerm L ℓ)) =
      hadamardPerm (L + 1) ℓ := by
  have hℓ' : ℓ < L + 1 := Nat.lt_succ_of_lt hℓ
  rw [hadamardPerm_lt hℓ, hadamardPerm_lt hℓ', kroneckerFin_one_mul, ← castDim_mul]
  congr 1
  · rw [castDim_kroneckerFin_one_nested (M := 2) (N := 2 ^ (L - ℓ - 1)) (K := 2 ^ (ℓ + 1))
      (by rw [← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega) _ _ (oddEvenPerm (2 ^ (ℓ + 1)))ᵀ]
    exact castDim_kroneckerFin_one_congr
      (by rw [← Nat.pow_succ']; congr 1; omega) _ _ (oddEvenPerm (2 ^ (ℓ + 1)))ᵀ
  · rw [castDim_kroneckerFin_one_nested (M := 2) (N := 2 ^ (L - ℓ)) (K := 2 ^ ℓ)
      (by rw [← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega) _ _ (oddEvenPerm (2 ^ ℓ))]
    exact castDim_kroneckerFin_one_congr
      (by rw [← Nat.pow_succ']; congr 1; omega) _ _ (oddEvenPerm (2 ^ ℓ))

private theorem castDim_kroneckerFin_one_hadamardLayerD {L : ℕ} (hL : 1 ≤ L) :
    castDim (by ring : 2 * 2 ^ L = 2 ^ (L + 1))
        (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (hadamardLayerD L)) =
      hadamardLayerD (L + 1) := by
  rw [hadamardLayerD_of_pos hL, hadamardLayerD_succ]
  rw [castDim_kroneckerFin_one_nested (M := 2) (N := 2 ^ (L - 1)) (K := 2 ^ 1)
    (by rw [← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega) _ _ (hadamardMatrix 1)]
  exact castDim_kroneckerFin_one_congr
    (by conv_rhs => rw [← Nat.sub_add_cancel hL, Nat.pow_succ']) _ _ (hadamardMatrix 1)

private theorem hadamardPerm_succ_self (L : ℕ) :
    (oddEvenPerm (2 ^ (L + 1)))ᵀ *
        castDim (by ring : 2 * 2 ^ L = 2 ^ (L + 1))
          (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (hadamardPerm L L)) =
      hadamardPerm (L + 1) L := by
  rw [hadamardPerm_eq, hadamardPerm_lt (Nat.lt_succ_self L)]
  congr 1
  · conv_lhs => rw [eq_castDim_kroneckerFin_one_left (oddEvenPerm (2 ^ (L + 1)))ᵀ]
    refine castDim_kroneckerFin_one_congr ?_ _ _ _
    have h0 : L + 1 - L - 1 = 0 := by omega
    rw [h0, pow_zero]
  · refine castDim_kroneckerFin_one_congr ?_ _ _ _
    have h1 : L + 1 - L = 1 := by omega
    rw [h1, pow_one]

/-- Alternating coupler-phase layered decomposition of $\mathbf{H}_{2^L}$ for $L \ge 1$:
$\mathbf{H}_{2^L} = \mathbf{P}_L \mathbf{D} \cdots \mathbf{P}_1 \mathbf{D} \mathbf{P}_0$. -/
theorem hadamardMatrix_eq_alternatingLayerProd (L : ℕ) (hL : 1 ≤ L) :
    hadamardMatrix L =
      alternatingLayerProd L (hadamardPerm L) (fun _ ↦ hadamardLayerD L) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL) with ⟨m, rfl⟩
  clear hL
  induction m with
  | zero =>
    simp only [alternatingLayerProd_one, hadamardPerm_eq, hadamardPerm_zero, mul_one,
      hadamardLayerD_succ]
    change hadamardMatrix 1 = oddEvenPerm 2 *
      castDim (Nat.one_mul 2) (kroneckerFin (1 : Matrix (Fin 1) (Fin 1) ℂ) (hadamardMatrix 1))
    rw [oddEvenPerm_two, one_mul, castDim_kroneckerFin_one_left]
  | succ k ih =>
    rw [hadamardMatrix_succ_eq (k + 1), ih]
    rw [castDim_kroneckerFin_one_alternatingLayerProd]
    rw [alternatingLayerProd_succ (k + 1) (hadamardPerm (k + 2)) (fun _ ↦ hadamardLayerD (k + 2))]
    rw [alternatingLayerProd_succ k]
    have hcongr : alternatingLayerProd k
        (fun ℓ ↦ castDim (by ring : 2 * 2 ^ (k + 1) = 2 ^ (k + 2))
          (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (hadamardPerm (k + 1) ℓ)))
        (fun ℓ ↦ castDim (by ring : 2 * 2 ^ (k + 1) = 2 ^ (k + 2))
          (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (hadamardLayerD (k + 1)))) =
        alternatingLayerProd k (hadamardPerm (k + 2)) (fun _ ↦ hadamardLayerD (k + 2)) :=
      alternatingLayerProd_congr k
        (fun ℓ hℓ ↦ castDim_kroneckerFin_one_hadamardPerm (by omega))
        (fun _ _ _ ↦ castDim_kroneckerFin_one_hadamardLayerD (by omega))
    have hmid : (oddEvenPerm (2 ^ (k + 2)))ᵀ *
        castDim (by ring : 2 * 2 ^ (k + 1) = 2 ^ (k + 2))
          (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (hadamardPerm (k + 1) (k + 1))) =
        hadamardPerm (k + 2) (k + 1) :=
      hadamardPerm_succ_self (k + 1)
    have hD : castDim (by ring : 2 * 2 ^ (k + 1) = 2 ^ (k + 2))
        (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (hadamardLayerD (k + 1))) =
        hadamardLayerD (k + 2) :=
      castDim_kroneckerFin_one_hadamardLayerD (by omega)
    rw [hcongr, hD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (oddEvenPerm (2 ^ (k + 2)))ᵀ, hmid, ← hadamardPerm_eq (k + 2)]
    conv_rhs => rw [alternatingLayerProd_succ k]; simp only [Matrix.mul_assoc]

/-! ### Implementability of the Hadamard Transform, MiLAC Execution, and Coupler Count -/

/-- Equivalence $\mathbf{H}_2 = \mathbf{D}_{\ell, c}(0, 0, 0)$ showing that each $2 \times 2$
Hadamard block is a coupler-phase block with $\theta_{11} = \theta_{12} = \theta_{21} = 0$. -/
theorem hadamardTwo_eq_couplerPhaseBlock :
    hadamardMatrix 1 = castDim (by norm_num) (couplerPhaseBlock 0 0 0) := by
  have hpi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  ext i j
  rw [hadamardMatrix_two]
  change (1 / Real.sqrt 2 : ℂ) * (![![1, 1], ![1, -1]] i j) =
    couplerPhaseBlock 0 0 0 (Fin.cast (by norm_num) i) (Fin.cast (by norm_num) j)
  simp only [couplerPhaseBlock_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero,
    add_zero]
  fin_cases i <;> fin_cases j <;> simp [hpi]

/-- Explicit microwave realization of $\mathbf{H}_2$ using one hybrid coupler and phase shifts
$\alpha = 0$, $\beta = \pi/2$, and $\gamma = -\pi/2$. -/
theorem hadamardTwo_synthesis :
    castDim (by norm_num)
        (diagBlock (phaseShifterTransmission (-Real.pi / 2)) interconnectionTransmission *
          hybridCouplerTransmission *
          diagBlock (phaseShifterTransmission 0) (phaseShifterTransmission (Real.pi / 2))) =
      hadamardMatrix 1 := by
  have h := couplerPhaseBlock_synthesis 0 0 0
  have h1 : (0 - 0 - Real.pi / 2 : ℝ) = -Real.pi / 2 := by ring
  have h2 : (Real.pi / 2 - 0 + 0 + 0 : ℝ) = Real.pi / 2 := by ring
  rw [h1, h2] at h
  rw [hadamardTwo_eq_couplerPhaseBlock, h]

/-- Every permutation factor `hadamardPerm L ℓ` for $\ell \le L$ is a permutation matrix. -/
theorem isPermutationMatrix_hadamardPerm (L ℓ : ℕ) (hℓ : ℓ ≤ L) :
    Matrix.IsPermutationMatrix (hadamardPerm L ℓ) := by
  by_cases h : ℓ < L
  · rw [hadamardPerm_lt h]
    refine isPermutationMatrix_mul
      (isPermutationMatrix_castDim _ (isPermutationMatrix_kroneckerFin isPermutationMatrix_one
        (isPermutationMatrix_transpose (isPermutationMatrix_oddEvenPerm _))))
      (isPermutationMatrix_castDim _ (isPermutationMatrix_kroneckerFin isPermutationMatrix_one
        (isPermutationMatrix_oddEvenPerm _)))
  · have hEq : ℓ = L := by omega
    subst hEq; rw [hadamardPerm_eq]; exact isPermutationMatrix_oddEvenPerm _

/-- Explicit `layerBlockDiag` form of $\mathbf{D} = \mathbf{I}_{2^{L-1}} \otimes \mathbf{H}_2$
with $C = 2^{L-1}$, $S = 0$, and zero phases $\theta_{11} = \theta_{12} = \theta_{21} = 0$. -/
theorem hadamardLayerD_eq_layerBlockDiag (L : ℕ) (hL : 1 ≤ L) :
    hadamardLayerD L =
      layerBlockDiag (2 ^ (L - 1)) 0
        (by rw [Nat.add_zero]; conv_rhs => rw [← Nat.sub_add_cancel hL, Nat.pow_succ'])
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Fin.elim0 := by
  rw [hadamardLayerD_of_pos hL, layerBlockDiag_def]
  have hblock : diagBlock (blockDiagTwo (2 ^ (L - 1)) (fun _ ↦ couplerPhaseBlock 0 0 0))
      (phaseShiftDiag 0 Fin.elim0) =
      castDim (Nat.add_zero _).symm
        (blockDiagTwo (2 ^ (L - 1)) (fun _ ↦ couplerPhaseBlock 0 0 0)) := by
    ext i j
    have hi : i.val < 2 * 2 ^ (L - 1) := by simp
    have hj : j.val < 2 * 2 ^ (L - 1) := by simp
    simp only [diagBlock_apply, castDim_apply, hi, hj, ↓reduceDIte]
    congr 1
  rw [hblock, castDim_trans, blockDiagTwo_const, castDim_trans]
  have h2 : couplerPhaseBlock 0 0 0 = castDim (by norm_num) (hadamardMatrix 1) := by
    rw [hadamardTwo_eq_couplerPhaseBlock, castDim_trans, castDim_rfl]
  rw [h2]
  ext i j
  simp [castDim_apply, kroneckerFin_apply]

/-- Every block-diagonal matrix `hadamardLayerD L` ($1 \le L$) satisfies `IsLayerBlockDiag`. -/
theorem isLayerBlockDiag_hadamardLayerD (L : ℕ) (hL : 1 ≤ L) :
    IsLayerBlockDiag (hadamardLayerD L) := by
  rw [hadamardLayerD_eq_layerBlockDiag L hL]
  exact isLayerBlockDiag_of_layerBlockDiag _ _ _ _ _ _ _

/-- $\mathbf{H}_{2^L}$ admits a coupler-phase layered decomposition (for $L \ge 1$). -/
theorem hasCouplerPhaseDecomposition_hadamardMatrix (L : ℕ) (hL : 1 ≤ L) :
    HasCouplerPhaseDecomposition (hadamardMatrix L) :=
  ⟨L, hadamardPerm L, fun _ ↦ hadamardLayerD L,
    fun ℓ hℓ ↦ isPermutationMatrix_hadamardPerm L ℓ hℓ,
    fun _ _ _ ↦ isLayerBlockDiag_hadamardLayerD L hL,
    hadamardMatrix_eq_alternatingLayerProd L hL⟩

/-- The matched reciprocal $2N$-port microwave network with transmission matrix $\mathbf{H}_N$
($N = 2^L$, $L \ge 1$) is implementable with hybrid couplers and phase shifters. -/
theorem isImplementableNetwork_hadamardMatrix (L : ℕ) (hL : 1 ≤ L) :
    IsImplementableNetwork (matchedReciprocalScattering (hadamardMatrix L)) :=
  (isImplementableNetwork_matchedReciprocal_iff (hadamardMatrix L)).mpr
    (hasCouplerPhaseDecomposition_hadamardMatrix L hL)

/-- An implementable $2N$-port Hadamard network computes $\mathbf{v}_2 = \frac{1}{2}\mathbf{H}_N
\mathbf{u}$ in the multiport MiLAC model ($N = 2^L$, $L \ge 1$). -/
theorem hadamardNetwork_milac_computes_hadamard (L : ℕ) (hL : 1 ≤ L) {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {v₁ v₂ i₁ i₂ a₁ a₂ b₁ b₂ u : Fin (2 ^ L) → ℂ}
    (hv₁ : v₁ = portVoltage a₁ b₁) (hi₁ : i₁ = portCurrent Z₀ a₁ b₁)
    (hOhm₁ : v₁ = u - Z₀ • i₁) (hv₂ : v₂ = portVoltage a₂ b₂)
    (hi₂ : i₂ = portCurrent Z₀ a₂ b₂) (hOhm₂ : v₂ = -(Z₀ • i₂))
    (hS : Sum.elim b₁ b₂ =
      (matchedReciprocalScattering (hadamardMatrix L)).mulVec (Sum.elim a₁ a₂)) :
    IsImplementableNetwork (matchedReciprocalScattering (hadamardMatrix L)) ∧
      v₂ = (2 : ℂ)⁻¹ • (hadamardMatrix L).mulVec u := by
  refine ⟨isImplementableNetwork_hadamardMatrix L hL, ?_⟩
  have h := milac_outputVoltage_eq hZ₀ (matchedReciprocalScattering (hadamardMatrix L))
    hv₁ hi₁ hOhm₁ hv₂ hi₂ hOhm₂ hS
  simpa [matchedReciprocalScattering_def] using h

/-- Total number of hybrid couplers $C^{\mathrm{Hadamard}} = 2^{L-1} L$ required to implement the
$2^L \times 2^L$ Hadamard transform. -/
def hadamardCouplerCount (L : ℕ) : ℕ := L * 2 ^ (L - 1)

theorem hadamardCouplerCount_def (L : ℕ) : hadamardCouplerCount L = L * 2 ^ (L - 1) := rfl

theorem hadamardCouplerCount_eq (L : ℕ) : hadamardCouplerCount L = 2 ^ (L - 1) * L :=
  Nat.mul_comm L (2 ^ (L - 1))

theorem hadamardCouplerCount_eq_sum (L : ℕ) :
    hadamardCouplerCount L = ∑ _ ∈ Finset.Icc 1 L, 2 ^ (L - 1) := by
  simp [hadamardCouplerCount_def, Nat.card_Icc]

theorem two_mul_hadamardCouplerCount (L : ℕ) (hL : 1 ≤ L) :
    2 * hadamardCouplerCount L = L * 2 ^ L := by
  rw [hadamardCouplerCount_def, mul_left_comm]
  congr 1
  conv_rhs => rw [← Nat.sub_add_cancel hL, Nat.pow_succ']

/-- Logarithmic coupler-count formula $C^{\mathrm{Hadamard}} = 2^{L-1} L = \frac{N}{2}\log_2 N$
for $N = 2^L$. -/
theorem hadamardCouplerCount_eq_logb (L : ℕ) :
    (hadamardCouplerCount L : ℝ) = ((2 ^ L : ℕ) : ℝ) / 2 * Real.logb 2 (2 ^ L : ℕ) := by
  have hlog : Real.logb 2 ((2 ^ L : ℕ) : ℝ) = L := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  rw [hlog]
  rcases L with _ | m
  · simp [hadamardCouplerCount_def]
  · rw [hadamardCouplerCount_def]
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one]
    rw [pow_succ']
    ring

end Papers.arxiv_2603_24604
