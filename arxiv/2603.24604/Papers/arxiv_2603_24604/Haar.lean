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
public import Papers.arxiv_2603_24604.MainTheorem
import Mathlib.Tactic

/-!
# Analog Computing with Hybrid Couplers and Phase Shifters: Haar Transform

This module formalizes Section VIII and Appendix E of
*"Analog Computing with Hybrid Couplers and Phase Shifters"* (`arXiv:2603.24604v2`), in Lean with
standard Lean axioms.

## Main declarations
- `haarTwoReal`, `haarMatrixReal`, `haarMatrix`: Recursive normalized $2^L \times 2^L$ real and
  complex Haar matrices (Definition 9).
- `haarMatrix_two`, `haarMatrix_four`, `haarMatrix_eight`: Explicit forms of $\mathbf{W}_2$,
  $\mathbf{W}_4$, and $\mathbf{W}_8$ (`main.tex:1235–1260`).
- `haarMatrixReal_mul_transpose`, `haarMatrixReal_transpose_mul`, `haarMatrix_mem_unitaryGroup`:
  Orthogonality and unitarity of Haar matrices.
- `haarPerm`, `haarDiag`, `haarMatrix_succ_eq_perm_conj`, `haarMatrix_eq_alternatingLayerProd`:
  Alternating permutation and block-diagonal decomposition of $\mathbf{W}_{2^L}$ (Proposition 5
  and Appendix E).
- `isPermutationMatrix_haarPerm`, `isLayerBlockDiag_haarDiag`,
  `hasCouplerPhaseDecomposition_haarMatrix`, `isImplementableNetwork_haarMatrix`,
  `haarNetwork_milac_computes_haar`: Implementability of the Haar transform in the MiLAC
  architecture (Corollary 5).
- `haarCouplerCount_sum`, `haarCouplerCount_le_dft`, `haarCouplerCount_lt_dft`: Hybrid coupler
  count $C^{\mathrm{Haar}} = 2^L - 1$ and strict improvement over $2^{L-1}L$ for $L \ge 2$.

## Source correspondence
- Section VIII, Definition 9: `haarTwoReal`, `haarMatrixReal`,
  `haarMatrix`, `haarMatrix_two`, `haarMatrix_four`, `haarMatrix_eight`.
- Proposition 5 and Appendix E: `haarPerm`, `haarDiag`,
  `haarMatrix_succ_eq_diagBlock_mul_kronecker`, `haarMatrix_succ_eq_perm_conj`,
  `haarMatrix_eq_alternatingLayerProd`.
- Corollary 5: `isPermutationMatrix_haarPerm`,
  `haarDiag_eq_layerBlockDiag`, `isLayerBlockDiag_haarDiag`,
  `hasCouplerPhaseDecomposition_haarMatrix`, `isImplementableNetwork_haarMatrix`,
  `haarNetwork_milac_computes_haar`, `haarCouplerCount_sum`, `haarCouplerCount_le_dft`,
  `haarCouplerCount_lt_dft`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2603_24604

open Matrix
open scoped Matrix Kronecker

/-! ### Normalized Haar Matrices, Explicit Examples, and Unitarity -/

/-- The normalized $2 \times 2$ real Haar matrix $\mathbf{W}_2 = \frac{1}{\sqrt{2}}
\begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$. -/
noncomputable def haarTwoReal : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • ![![1, 1], ![1, -1]]

theorem haarTwoReal_def : haarTwoReal = (1 / Real.sqrt 2) • ![![1, 1], ![1, -1]] := rfl

@[simp] theorem haarTwoReal_apply (i k : Fin 2) :
    haarTwoReal i k = (1 / Real.sqrt 2) * (![![1, 1], ![1, -1]] i k) := rfl

/-- Recursive normalized $2^L \times 2^L$ real Haar matrix $\mathbf{W}_{2^L}$. -/
noncomputable def haarMatrixReal : (L : ℕ) → Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ
  | 0 => 1
  | L + 1 =>
    castDimReal (by ring : 2 ^ L + 2 ^ L = 2 ^ (L + 1))
      ((1 / Real.sqrt 2) •
        (Matrix.fromBlocks (haarMatrixReal L) (haarMatrixReal L) 1 (-1)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm)

@[simp] theorem haarMatrixReal_zero :
    haarMatrixReal 0 = (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℝ) := rfl

theorem haarMatrixReal_succ (L : ℕ) :
    haarMatrixReal (L + 1) =
      castDimReal (by ring : 2 ^ L + 2 ^ L = 2 ^ (L + 1))
        ((1 / Real.sqrt 2) •
          (Matrix.fromBlocks (haarMatrixReal L) (haarMatrixReal L) 1 (-1)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm) := rfl

/-- Complex embedding of the $2^L \times 2^L$ Haar matrix $\mathbf{W}_{2^L}$. -/
noncomputable def haarMatrix (L : ℕ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  (haarMatrixReal L).map Complex.ofReal

theorem haarMatrix_def (L : ℕ) : haarMatrix L = (haarMatrixReal L).map Complex.ofReal := rfl

@[simp] theorem haarMatrix_apply (L : ℕ) (i k : Fin (2 ^ L)) :
    haarMatrix L i k = (haarMatrixReal L i k : ℂ) := rfl

@[simp] theorem haarMatrix_zero :
    haarMatrix 0 = (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) := by
  ext i k; by_cases h : i = k <;> simp [h, Matrix.one_apply]

theorem haarMatrix_succ (L : ℕ) :
    haarMatrix (L + 1) =
      castDim (by ring : 2 ^ L + 2 ^ L = 2 ^ (L + 1))
        ((1 / Real.sqrt 2 : ℂ) •
          (Matrix.fromBlocks (haarMatrix L) (haarMatrix L) 1 (-1)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm) := by
  rw [haarMatrix_def, haarMatrixReal_succ, castDimReal_map_ofReal]
  congr 1; ext i k
  rcases h₁ : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases h₂ : finSumFinEquiv.symm k with k₁ | k₂ <;>
    simp [h₁, h₂, Matrix.one_apply, apply_ite Complex.ofReal]

private theorem finSumFinEquiv_symm_lt {N M : ℕ} (i : Fin (N + M)) (h : i.val < N) :
    finSumFinEquiv.symm i = Sum.inl ⟨i.val, h⟩ := by
  apply finSumFinEquiv.injective; simp

private theorem finSumFinEquiv_symm_not_lt {N M : ℕ} (i : Fin (N + M)) (h : ¬ i.val < N) :
    finSumFinEquiv.symm i = Sum.inr ⟨i.val - N, by omega⟩ := by
  apply finSumFinEquiv.injective
  ext; simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega

private theorem fromBlocks_submatrix_apply {α : Type*} {N M : ℕ}
    (A : Matrix (Fin N) (Fin N) α) (B : Matrix (Fin N) (Fin M) α)
    (C : Matrix (Fin M) (Fin N) α) (D : Matrix (Fin M) (Fin M) α) (i k : Fin (N + M)) :
    (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm i k =
      if hi : i.val < N then
        if hk : k.val < N then A ⟨i.val, hi⟩ ⟨k.val, hk⟩
        else B ⟨i.val, hi⟩ ⟨k.val - N, by omega⟩
      else
        if hk : k.val < N then C ⟨i.val - N, by omega⟩ ⟨k.val, hk⟩
        else D ⟨i.val - N, by omega⟩ ⟨k.val - N, by omega⟩ := by
  dsimp [Matrix.submatrix]
  split_ifs with hi hk hk <;>
    simp [finSumFinEquiv_symm_lt, finSumFinEquiv_symm_not_lt, hi, hk]

theorem haarMatrixReal_one : haarMatrixReal 1 = haarTwoReal := by
  ext i k
  rw [haarMatrixReal_succ 0, castDimReal_apply, Matrix.smul_apply, smul_eq_mul,
    fromBlocks_submatrix_apply, haarMatrixReal_zero]
  simp only [Matrix.one_apply, Fin.ext_iff]
  fin_cases i <;> fin_cases k <;> simp

/-- Explicit $2 \times 2$ Haar matrix $\mathbf{W}_2$. -/
theorem haarMatrix_two :
    haarMatrix 1 = (1 / Real.sqrt 2 : ℂ) • ![![1, 1], ![1, -1]] := by
  ext i k
  change (haarMatrixReal 1 i k : ℂ) = (1 / Real.sqrt 2 : ℂ) * ![![1, 1], ![1, -1]] i k
  rw [haarMatrixReal_one]
  fin_cases i <;> fin_cases k <;> simp

private theorem sqrt_four_eq : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private theorem inv_sqrt_two_mul_self_eq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private theorem half_mul_sqrt_two_eq : (2 : ℝ)⁻¹ * Real.sqrt 2 = (Real.sqrt 2)⁻¹ := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]; linarith

private theorem haarMatrixReal_four :
    haarMatrixReal 2 = (1 / Real.sqrt 4) •
      ![![1, 1, 1, 1], ![1, -1, 1, -1],
        ![Real.sqrt 2, 0, -Real.sqrt 2, 0], ![0, Real.sqrt 2, 0, -Real.sqrt 2]] := by
  ext i k
  rw [haarMatrixReal_succ 1, castDimReal_apply, Matrix.smul_apply, smul_eq_mul,
    fromBlocks_submatrix_apply]
  simp only [haarMatrixReal_one, Matrix.one_apply, Fin.ext_iff]
  fin_cases i <;> fin_cases k <;>
    simp [sqrt_four_eq, inv_sqrt_two_mul_self_eq, half_mul_sqrt_two_eq]

/-- Explicit $4 \times 4$ Haar matrix $\mathbf{W}_4$. -/
theorem haarMatrix_four :
    haarMatrix 2 = (1 / Real.sqrt 4 : ℂ) •
      ![![1, 1, 1, 1], ![1, -1, 1, -1],
        ![(Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ), 0],
        ![0, (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ)]] := by
  ext i k
  change (haarMatrixReal 2 i k : ℂ) =
    (1 / Real.sqrt 4 : ℂ) *
      (![![1, 1, 1, 1], ![1, -1, 1, -1],
        ![(Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ), 0],
        ![0, (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ)]] i k)
  rw [haarMatrixReal_four]
  fin_cases i <;> fin_cases k <;> simp

private theorem haarMatrixReal_eight :
    haarMatrixReal 3 = (1 / Real.sqrt 8) •
      ![![1, 1, 1, 1, 1, 1, 1, 1],
        ![1, -1, 1, -1, 1, -1, 1, -1],
        ![Real.sqrt 2, 0, -Real.sqrt 2, 0, Real.sqrt 2, 0, -Real.sqrt 2, 0],
        ![0, Real.sqrt 2, 0, -Real.sqrt 2, 0, Real.sqrt 2, 0, -Real.sqrt 2],
        ![2, 0, 0, 0, -2, 0, 0, 0],
        ![0, 2, 0, 0, 0, -2, 0, 0],
        ![0, 0, 2, 0, 0, 0, -2, 0],
        ![0, 0, 0, 2, 0, 0, 0, -2]] := by
  ext i k
  rw [haarMatrixReal_succ 2, castDimReal_apply, Matrix.smul_apply, smul_eq_mul,
    fromBlocks_submatrix_apply]
  simp only [haarMatrixReal_four, Matrix.one_apply, Fin.ext_iff]
  fin_cases i <;> fin_cases k <;>
    simp [sqrt_four_eq, sqrt_eight_eq, half_mul_sqrt_two_eq, inv_sqrt_two_mul_self_eq, mul_comm]

/-- Explicit $8 \times 8$ Haar matrix $\mathbf{W}_8$. -/
theorem haarMatrix_eight :
    haarMatrix 3 = (1 / Real.sqrt 8 : ℂ) •
      ![![1, 1, 1, 1, 1, 1, 1, 1],
        ![1, -1, 1, -1, 1, -1, 1, -1],
        ![(Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ), 0,
          (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ), 0],
        ![0, (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ),
          0, (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ)],
        ![2, 0, 0, 0, -2, 0, 0, 0],
        ![0, 2, 0, 0, 0, -2, 0, 0],
        ![0, 0, 2, 0, 0, 0, -2, 0],
        ![0, 0, 0, 2, 0, 0, 0, -2]] := by
  ext i k
  change (haarMatrixReal 3 i k : ℂ) =
    (1 / Real.sqrt 8 : ℂ) *
      (![![1, 1, 1, 1, 1, 1, 1, 1],
        ![1, -1, 1, -1, 1, -1, 1, -1],
        ![(Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ), 0,
          (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ), 0],
        ![0, (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ),
          0, (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ)],
        ![2, 0, 0, 0, -2, 0, 0, 0],
        ![0, 2, 0, 0, 0, -2, 0, 0],
        ![0, 0, 2, 0, 0, 0, -2, 0],
        ![0, 0, 0, 2, 0, 0, 0, -2]] i k)
  rw [haarMatrixReal_eight]
  fin_cases i <;> fin_cases k <;> simp

/-- Orthogonality $\mathbf{W}_{2^L} \mathbf{W}_{2^L}^T = \mathbf{I}_{2^L}$ of the real Haar
matrix. -/
theorem haarMatrixReal_mul_transpose (L : ℕ) :
    haarMatrixReal L * (haarMatrixReal L)ᵀ = 1 := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [haarMatrixReal_succ m, castDimReal_transpose, castDimReal_mul]
    set W := haarMatrixReal m
    have hBlocks :
        Matrix.fromBlocks W W (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) (-1) *
          (Matrix.fromBlocks W W 1 (-1))ᵀ =
          (2 : ℝ) • (1 : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) ℝ) := by
      rw [fromBlocks_transpose, fromBlocks_multiply, ih]
      simp only [transpose_one, transpose_neg, mul_one, mul_neg, one_mul, neg_mul, neg_neg,
        add_neg_cancel]
      rw [← two_smul ℝ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ), ← fromBlocks_one,
        fromBlocks_smul, smul_zero]
    have hSub :
        ((Matrix.fromBlocks W W (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) (-1)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm) *
          ((Matrix.fromBlocks W W (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) (-1)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm)ᵀ =
          (2 : ℝ) • (1 : Matrix (Fin (2 ^ m + 2 ^ m)) (Fin (2 ^ m + 2 ^ m)) ℝ) := by
      rw [Matrix.transpose_submatrix, submatrix_mul_equiv, hBlocks]
      ext i k; simp [Matrix.one_apply]
    have hScalar : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * (2 : ℝ) = 1 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [one_div_mul_one_div, ← sq, h2]; norm_num
    rw [transpose_smul, smul_mul_smul_comm, hSub, smul_smul, hScalar, one_smul, castDimReal_one]

/-- Orthogonality $\mathbf{W}_{2^L}^T \mathbf{W}_{2^L} = \mathbf{I}_{2^L}$ of the real Haar
matrix. -/
theorem haarMatrixReal_transpose_mul (L : ℕ) :
    (haarMatrixReal L)ᵀ * haarMatrixReal L = 1 :=
  Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _) |>.mp (haarMatrixReal_mul_transpose L)

private theorem haarMatrix_conjTranspose_eq_transpose_map (L : ℕ) :
    (haarMatrix L)ᴴ = (haarMatrixReal L)ᵀ.map Complex.ofReal := by
  ext i k; simp [haarMatrix_def]

@[simp] theorem haarMatrix_mul_conjTranspose (L : ℕ) :
    haarMatrix L * (haarMatrix L)ᴴ = 1 := by
  rw [haarMatrix_conjTranspose_eq_transpose_map, haarMatrix_def]
  have hmul : (haarMatrixReal L).map Complex.ofReal * (haarMatrixReal L)ᵀ.map Complex.ofReal =
      (haarMatrixReal L * (haarMatrixReal L)ᵀ).map Complex.ofReal := by
    ext i k; simp [Matrix.mul_apply]
  rw [hmul, haarMatrixReal_mul_transpose L,
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]

@[simp] theorem haarMatrix_conjTranspose_mul (L : ℕ) :
    (haarMatrix L)ᴴ * haarMatrix L = 1 :=
  Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _) |>.mp (haarMatrix_mul_conjTranspose L)

/-- Every normalized $2^L \times 2^L$ Haar matrix lies in `Matrix.unitaryGroup`. -/
theorem haarMatrix_mem_unitaryGroup (L : ℕ) :
    haarMatrix L ∈ Matrix.unitaryGroup (Fin (2 ^ L)) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (haarMatrix_mul_conjTranspose L)

/-! ### Layered Decomposition of the Haar Matrix -/

/-- Permutation layers $\mathbf{P}_\ell$ in the layered decomposition of $\mathbf{W}_{2^L}$. -/
def haarPerm (L ℓ : ℕ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  if h0 : ℓ = 0 then (oddEvenPerm (2 ^ L))ᵀ
  else if h : ℓ < L then
    have hle : 2 ^ (L - ℓ + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    castDim (Nat.add_sub_of_le hle)
      (diagBlock
        (castDim (by ring : 2 ^ (L - ℓ) + 2 ^ (L - ℓ) = 2 ^ (L - ℓ + 1))
          (diagBlock (oddEvenPerm (2 ^ (L - ℓ)))ᵀ 1) *
          oddEvenPerm (2 ^ (L - ℓ + 1)))
        1)
  else 1

theorem haarPerm_zero (L : ℕ) : haarPerm L 0 = (oddEvenPerm (2 ^ L))ᵀ := by
  simp only [haarPerm, ↓reduceDIte]

theorem haarPerm_of_lt {L ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ < L) :
    haarPerm L ℓ =
      castDim (Nat.add_sub_of_le (Nat.pow_le_pow_right (by norm_num) (by omega : L - ℓ + 1 ≤ L)))
        (diagBlock
          (castDim (by ring : 2 ^ (L - ℓ) + 2 ^ (L - ℓ) = 2 ^ (L - ℓ + 1))
            (diagBlock (oddEvenPerm (2 ^ (L - ℓ)))ᵀ 1) *
            oddEvenPerm (2 ^ (L - ℓ + 1)))
          1) := by
  have h0 : ℓ ≠ 0 := by omega
  simp only [haarPerm, h0, hℓ, ↓reduceDIte]

theorem haarPerm_of_le {L ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : L ≤ ℓ) : haarPerm L ℓ = 1 := by
  have h0 : ℓ ≠ 0 := by omega
  have hlt : ¬ ℓ < L := by omega
  simp only [haarPerm, h0, hlt, ↓reduceDIte]

/-- Block-diagonal layers $\mathbf{D}_\ell = \mathrm{diag}(\mathbf{I}_{2^{L-\ell}} \otimes
\mathbf{W}_2, \mathbf{I}_{2^L - 2^{L-\ell+1}})$ in the decomposition of $\mathbf{W}_{2^L}$. -/
noncomputable def haarDiag (L ℓ : ℕ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ L then
    have hle : 2 ^ (L - ℓ + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    castDim (Nat.add_sub_of_le hle)
      (diagBlock
        (castDim (by rw [pow_one, ← Nat.pow_succ] : 2 ^ (L - ℓ) * 2 ^ 1 = 2 ^ (L - ℓ + 1))
          (kroneckerFin (1 : Matrix (Fin (2 ^ (L - ℓ))) (Fin (2 ^ (L - ℓ))) ℂ) (haarMatrix 1)))
        1)
  else 1

theorem haarDiag_of_mem {L ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) :
    haarDiag L ℓ =
      castDim (Nat.add_sub_of_le (Nat.pow_le_pow_right (by norm_num) (by omega : L - ℓ + 1 ≤ L)))
        (diagBlock
          (castDim (by rw [pow_one, ← Nat.pow_succ] : 2 ^ (L - ℓ) * 2 ^ 1 = 2 ^ (L - ℓ + 1))
            (kroneckerFin (1 : Matrix (Fin (2 ^ (L - ℓ))) (Fin (2 ^ (L - ℓ))) ℂ)
              (haarMatrix 1)))
          1) := by
  dsimp only [haarDiag]; split_ifs with h
  · rfl
  · omega

private theorem kroneckerFin_haarTwo_left_one (M : ℕ) :
    castDim (by rw [pow_one, Nat.two_mul] : 2 ^ 1 * M = M + M)
        (kroneckerFin (haarMatrix 1) (1 : Matrix (Fin M) (Fin M) ℂ)) =
      (1 / Real.sqrt 2 : ℂ) •
        (Matrix.fromBlocks (1 : Matrix (Fin M) (Fin M) ℂ) 1 1
          (-1 : Matrix (Fin M) (Fin M) ℂ)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i k
  have hdiv0 : ∀ x : Fin (M + M), x.val < M →
      (Fin.cast (by rw [pow_one, Nat.two_mul] : M + M = 2 ^ 1 * M) x).divNat = 0 :=
    fun x hx ↦ Fin.ext (Nat.div_eq_of_lt hx)
  have hdiv1 : ∀ x : Fin (M + M), ¬ x.val < M →
      (Fin.cast (by rw [pow_one, Nat.two_mul] : M + M = 2 ^ 1 * M) x).divNat = 1 :=
    fun x hx ↦ Fin.ext (by
      have hEq : x.val = (x.val - M) + M := by omega
      change x.val / M = 1
      rw [hEq, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)])
  have hmod0 : ∀ {x : ℕ}, x < M → x % M = x := fun hx ↦ Nat.mod_eq_of_lt hx
  have hmod1 : ∀ x : ℕ, M ≤ x → x < M + M → x % M = x - M := fun x h1 h2 ↦ by
    have hEq : x = (x - M) + M := by omega
    conv_lhs => rw [hEq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hW : ∀ a b : Fin 2, haarMatrix 1 a b =
      if a = 1 ∧ b = 1 then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ) := by
    intro a b; rw [haarMatrix_apply, haarMatrixReal_one]; fin_cases a <;> fin_cases b <;> simp
  have hsmul : ∀ (c : ℂ) (A : Matrix (Fin (M + M)) (Fin (M + M)) ℂ) x y,
      (c • A) x y = c * A x y := fun _ _ _ _ ↦ rfl
  simp only [castDim_apply, kroneckerFin_apply, hsmul,
    fromBlocks_submatrix_apply, hW, Matrix.one_apply, Matrix.neg_apply, Fin.ext_iff]
  by_cases hi : i.val < M <;> by_cases hk : k.val < M
  · simp [hdiv0 i hi, hdiv0 k hk, hmod0 hi, hmod0 hk, hi, hk]
  · simp [hdiv0 i hi, hdiv1 k hk, hmod0 hi, hmod1 k.val (Nat.le_of_not_lt hk) k.isLt, hi, hk]
  · simp [hdiv1 i hi, hdiv0 k hk, hmod1 i.val (Nat.le_of_not_lt hi) i.isLt, hmod0 hk, hi, hk]
  · rw [hdiv1 i hi, hdiv1 k hk]
    have himod : ((Fin.cast (by rw [pow_one, Nat.two_mul] : M + M = 2 ^ 1 * M) i).modNat : ℕ) =
        i.val - M := hmod1 i.val (Nat.le_of_not_lt hi) i.isLt
    have hkmod : ((Fin.cast (by rw [pow_one, Nat.two_mul] : M + M = 2 ^ 1 * M) k).modNat : ℕ) =
        k.val - M := hmod1 k.val (Nat.le_of_not_lt hk) k.isLt
    simp only [hi, hk, ↓reduceDIte, Fin.val_one]
    rw [himod, hkmod]
    by_cases hik : i.val - M = k.val - M <;> simp [hik]

/-- Recursive factorization $\mathbf{W}_{2^{m+1}} = \mathrm{diag}(\mathbf{W}_{2^m},
\mathbf{I}_{2^m}) (\mathbf{W}_2 \otimes \mathbf{I}_{2^m})$. -/
theorem haarMatrix_succ_eq_diagBlock_mul_kronecker (m : ℕ) :
    haarMatrix (m + 1) =
      castDim (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1))
        (diagBlock (haarMatrix m) (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) *
      castDim (by ring : 2 ^ 1 * 2 ^ m = 2 ^ (m + 1))
        (kroneckerFin (haarMatrix 1) (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) := by
  have hcast :
      castDim (by ring : 2 ^ 1 * 2 ^ m = 2 ^ (m + 1))
        (kroneckerFin (haarMatrix 1) (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) =
      castDim (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1))
        (castDim (by rw [pow_one, Nat.two_mul] : 2 ^ 1 * 2 ^ m = 2 ^ m + 2 ^ m)
          (kroneckerFin (haarMatrix 1) (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))) := by
    rw [castDim_trans]
  rw [hcast, castDim_mul, kroneckerFin_haarTwo_left_one, haarMatrix_succ]
  congr 1
  rw [diagBlock_def, mul_smul_comm, submatrix_mul_equiv, fromBlocks_multiply]
  simp

private theorem castDim_oddEvenPerm {K N : ℕ} (h : K = N) :
    castDim h (oddEvenPerm K) = oddEvenPerm N := by
  subst h; rfl

/-- Conjugation identity $\mathbf{W}_{2^{m+1}} = \mathrm{diag}(\mathbf{W}_{2^m},
\mathbf{I}_{2^m}) \tilde{\mathbf{P}}_{2^{m+1}} (\mathbf{I}_{2^m} \otimes \mathbf{W}_2)
\tilde{\mathbf{P}}_{2^{m+1}}^T$. -/
theorem haarMatrix_succ_eq_perm_conj (m : ℕ) :
    haarMatrix (m + 1) =
      castDim (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1))
        (diagBlock (haarMatrix m) (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) *
      (oddEvenPerm (2 ^ (m + 1)) *
        castDim (by rw [pow_one, ← Nat.pow_succ] : 2 ^ m * 2 ^ 1 = 2 ^ (m + 1))
          (kroneckerFin (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (haarMatrix 1)) *
        (oddEvenPerm (2 ^ (m + 1)))ᵀ) := by
  rw [haarMatrix_succ_eq_diagBlock_mul_kronecker]
  congr 1
  have h0 := oddEvenPerm_conj_kroneckerFin_one_left (2 ^ m) (haarMatrix 1)
  have hDim : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
  have h1 := congrArg (castDim hDim) h0
  rw [← castDim_mul, ← castDim_mul, ← castDim_transpose, castDim_trans,
    castDim_oddEvenPerm hDim] at h1
  exact h1.symm

private theorem diagBlock_one_zero {A : ℕ} (X : Matrix (Fin A) (Fin A) ℂ) :
    diagBlock X (1 : Matrix (Fin 0) (Fin 0) ℂ) = castDim (Nat.add_zero A).symm X := by
  ext i k; simp [diagBlock_apply, castDim_apply]

private theorem diagBlock_one_eq_castDim {A B : ℕ} (hB : B = 0) (X : Matrix (Fin A) (Fin A) ℂ) :
    diagBlock X (1 : Matrix (Fin B) (Fin B) ℂ) =
      castDim (by rw [hB, Nat.add_zero] : A + B = A).symm X := by
  subst hB; exact diagBlock_one_zero X

private theorem kroneckerFin_one_left_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    kroneckerFin (1 : Matrix (Fin 1) (Fin 1) ℂ) A = castDim (Nat.one_mul N).symm A := by
  ext i k
  have hi0 : i.divNat = 0 := Fin.ext (Nat.div_eq_of_lt (by omega : i.val < N))
  have hk0 : k.divNat = 0 := Fin.ext (Nat.div_eq_of_lt (by omega : k.val < N))
  have him : i.modNat = Fin.cast (Nat.one_mul N) i :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : i.val < N))
  have hkm : k.modNat = Fin.cast (Nat.one_mul N) k :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : k.val < N))
  rw [kroneckerFin_apply, castDim_apply, hi0, hk0, him, hkm, Matrix.one_apply_eq, one_mul]

private theorem diagBlock_castDim_left {K N M : ℕ} (h : K = N)
    (A : Matrix (Fin K) (Fin K) ℂ) (B : Matrix (Fin M) (Fin M) ℂ) :
    diagBlock (castDim h A) B = castDim (congrArg (· + M) h) (diagBlock A B) := by
  subst h; rfl

private theorem diagBlock_one_cast_eq {A₁ A₂ B₁ B₂ N : ℕ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (h1 : A₁ + B₁ = N) (h2 : A₂ + B₂ = N)
    {X₁ : Matrix (Fin A₁) (Fin A₁) ℂ} {X₂ : Matrix (Fin A₂) (Fin A₂) ℂ}
    (hX : castDim hA X₁ = X₂) :
    castDim h1 (diagBlock X₁ (1 : Matrix (Fin B₁) (Fin B₁) ℂ)) =
      castDim h2 (diagBlock X₂ (1 : Matrix (Fin B₂) (Fin B₂) ℂ)) := by
  subst hA; subst hB; subst hX; rfl

private theorem castDim_diagBlock_castDim_diagBlock_one {A M B K P N : ℕ}
    (h1 : A + M = B) (h2 : B + K = N) (h3 : M + K = P) (h4 : A + P = N)
    (X : Matrix (Fin A) (Fin A) ℂ) :
    castDim h2 (diagBlock (castDim h1 (diagBlock X (1 : Matrix (Fin M) (Fin M) ℂ)))
      (1 : Matrix (Fin K) (Fin K) ℂ)) =
      castDim h4 (diagBlock X (1 : Matrix (Fin P) (Fin P) ℂ)) := by
  subst h1; subst h3
  rw [castDim_rfl, diagBlock_assoc, diagBlock_one, castDim_trans]

private theorem haarPermBlock_cast {d₁ d₂ : ℕ} (hd : d₁ = d₂) :
    castDim (by rw [hd])
      (castDim (by ring : 2 ^ d₁ + 2 ^ d₁ = 2 ^ (d₁ + 1))
        (diagBlock (oddEvenPerm (2 ^ d₁))ᵀ 1) * oddEvenPerm (2 ^ (d₁ + 1))) =
    castDim (by ring : 2 ^ d₂ + 2 ^ d₂ = 2 ^ (d₂ + 1))
      (diagBlock (oddEvenPerm (2 ^ d₂))ᵀ 1) * oddEvenPerm (2 ^ (d₂ + 1)) := by
  subst hd; rfl

private theorem haarDiagBlock_cast {d₁ d₂ : ℕ} (hd : d₁ = d₂) :
    castDim (by rw [hd])
      (castDim (by rw [pow_one, ← Nat.pow_succ] : 2 ^ d₁ * 2 ^ 1 = 2 ^ (d₁ + 1))
        (kroneckerFin (1 : Matrix (Fin (2 ^ d₁)) (Fin (2 ^ d₁)) ℂ) (haarMatrix 1))) =
    castDim (by rw [pow_one, ← Nat.pow_succ] : 2 ^ d₂ * 2 ^ 1 = 2 ^ (d₂ + 1))
      (kroneckerFin (1 : Matrix (Fin (2 ^ d₂)) (Fin (2 ^ d₂)) ℂ) (haarMatrix 1)) := by
  subst hd; rfl

private theorem haarPerm_one_succ {m : ℕ} (hm : 1 ≤ m) :
    haarPerm (m + 1) 1 =
      castDim (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1)) (diagBlock (haarPerm m 0) 1) *
        oddEvenPerm (2 ^ (m + 1)) := by
  rw [haarPerm_of_lt (le_refl 1) (by omega), haarPerm_zero]
  have hsub : (m + 1) - 1 = m := Nat.succ_sub_succ_eq_sub m 0
  have hpow : 2 ^ ((m + 1) - 1 + 1) = 2 ^ (m + 1) := by rw [hsub]
  have h0 : 2 ^ (m + 1) - 2 ^ ((m + 1) - 1 + 1) = 0 := by rw [hpow, Nat.sub_self]
  rw [diagBlock_one_eq_castDim h0, castDim_trans]
  exact haarPermBlock_cast hsub

private theorem haarPerm_succ_succ {m ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ m) :
    haarPerm (m + 1) (ℓ + 1) =
      castDim (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1)) (diagBlock (haarPerm m ℓ) 1) := by
  rcases eq_or_lt_of_le hℓ with rfl | hlt
  · rw [haarPerm_of_le h1 (le_refl _), haarPerm_of_le (by omega) (le_refl _),
      diagBlock_one, castDim_one]
  · rw [haarPerm_of_lt (by omega) (by omega), haarPerm_of_lt h1 hlt]
    have hsub : (m + 1) - (ℓ + 1) = m - ℓ := Nat.succ_sub_succ_eq_sub m ℓ
    have hA : 2 ^ ((m + 1) - (ℓ + 1) + 1) = 2 ^ (m - ℓ + 1) := by rw [hsub]
    have hle : 2 ^ (m - ℓ + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hB : 2 ^ (m + 1) - 2 ^ ((m + 1) - (ℓ + 1) + 1) =
        (2 ^ m - 2 ^ (m - ℓ + 1)) + 2 ^ m := by
      rw [hA, Nat.pow_succ 2 m, Nat.mul_two, Nat.add_sub_assoc hle, Nat.add_comm]
    have h4 : 2 ^ (m - ℓ + 1) + ((2 ^ m - 2 ^ (m - ℓ + 1)) + 2 ^ m) = 2 ^ (m + 1) := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hle, ← Nat.mul_two, ← Nat.pow_succ]
    rw [castDim_diagBlock_castDim_diagBlock_one (h3 := rfl) (h4 := h4)]
    exact diagBlock_one_cast_eq hA hB _ _ (haarPermBlock_cast hsub)

private theorem haarDiag_succ_one (m : ℕ) :
    haarDiag (m + 1) 1 =
      castDim (by rw [pow_one, ← Nat.pow_succ] : 2 ^ m * 2 ^ 1 = 2 ^ (m + 1))
        (kroneckerFin (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (haarMatrix 1)) := by
  rw [haarDiag_of_mem (le_refl 1) (by omega)]
  have hsub : (m + 1) - 1 = m := Nat.succ_sub_succ_eq_sub m 0
  have hpow : 2 ^ ((m + 1) - 1 + 1) = 2 ^ (m + 1) := by rw [hsub]
  have h0 : 2 ^ (m + 1) - 2 ^ ((m + 1) - 1 + 1) = 0 := by rw [hpow, Nat.sub_self]
  rw [diagBlock_one_eq_castDim h0, castDim_trans]
  exact haarDiagBlock_cast hsub

private theorem haarDiag_succ_succ {m ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ m) :
    haarDiag (m + 1) (ℓ + 1) =
      castDim (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1)) (diagBlock (haarDiag m ℓ) 1) := by
  rw [haarDiag_of_mem (by omega) (by omega), haarDiag_of_mem h1 hℓ]
  have hsub : (m + 1) - (ℓ + 1) = m - ℓ := Nat.succ_sub_succ_eq_sub m ℓ
  have hA : 2 ^ ((m + 1) - (ℓ + 1) + 1) = 2 ^ (m - ℓ + 1) := by rw [hsub]
  have hle : 2 ^ (m - ℓ + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : 2 ^ (m + 1) - 2 ^ ((m + 1) - (ℓ + 1) + 1) =
      (2 ^ m - 2 ^ (m - ℓ + 1)) + 2 ^ m := by
    rw [hA, Nat.pow_succ 2 m, Nat.mul_two, Nat.add_sub_assoc hle, Nat.add_comm]
  have h4 : 2 ^ (m - ℓ + 1) + ((2 ^ m - 2 ^ (m - ℓ + 1)) + 2 ^ m) = 2 ^ (m + 1) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hle, ← Nat.mul_two, ← Nat.pow_succ]
  rw [castDim_diagBlock_castDim_diagBlock_one (h3 := rfl) (h4 := h4)]
  exact diagBlock_one_cast_eq hA hB _ _ (haarDiagBlock_cast hsub)

private theorem alternatingLayerProd_mul_right {N : ℕ} (L : ℕ)
    (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin N) (Fin N) ℂ) :
    alternatingLayerProd L (fun ℓ ↦ if ℓ = 0 then P 0 * Q else P ℓ) D =
      alternatingLayerProd L P D * Q := by
  induction L with
  | zero => simp
  | succ m ih =>
    simp only [alternatingLayerProd_succ, Nat.succ_ne_zero, ↓reduceIte, ih, Matrix.mul_assoc]

private theorem diagBlock_mul_one {N M : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    diagBlock (A * B) (1 : Matrix (Fin M) (Fin M) ℂ) = diagBlock A 1 * diagBlock B 1 := by
  rw [diagBlock_mul, Matrix.mul_one]

private theorem castDim_diagBlock_alternatingLayerProd_one {N M K : ℕ} (h : N + M = K) (L : ℕ)
    (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    castDim h (diagBlock (alternatingLayerProd L P D) (1 : Matrix (Fin M) (Fin M) ℂ)) =
      alternatingLayerProd L (fun ℓ ↦ castDim h (diagBlock (P ℓ) 1))
        (fun ℓ ↦ castDim h (diagBlock (D ℓ) 1)) := by
  induction L with
  | zero => rfl
  | succ m ih =>
    rw [alternatingLayerProd_succ, diagBlock_mul_one, diagBlock_mul_one, ← castDim_mul,
      ← castDim_mul, ih, alternatingLayerProd_succ]

/-- Alternating layered decomposition $\mathbf{W}_{2^L} = \mathbf{P}_L \mathbf{D}_L \cdots
\mathbf{P}_1 \mathbf{D}_1 \mathbf{P}_0$ of the $2^L \times 2^L$ Haar matrix for $L \ge 1$. -/
theorem haarMatrix_eq_alternatingLayerProd (L : ℕ) (hL : 1 ≤ L) :
    haarMatrix L = alternatingLayerProd L (haarPerm L) (haarDiag L) := by
  induction L, hL using Nat.le_induction with
  | base =>
    have hperm0 : oddEvenPerm (2 ^ 1) = 1 := oddEvenPerm_two
    rw [alternatingLayerProd_one, haarPerm_of_le (le_refl 1) (le_refl 1),
      haarPerm_zero, hperm0, transpose_one, Matrix.one_mul, Matrix.mul_one,
      haarDiag_succ_one 0, kroneckerFin_one_left_one, castDim_trans, castDim_rfl]
  | succ m hm ih =>
    rw [alternatingLayerProd_succ_right]
    let P' : ℕ → Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
      fun ℓ ↦ castDim (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1)) (diagBlock (haarPerm m ℓ) 1)
    let D' : ℕ → Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
      fun ℓ ↦ castDim (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1)) (diagBlock (haarDiag m ℓ) 1)
    have hcongr :
        alternatingLayerProd m (fun ℓ ↦ haarPerm (m + 1) (ℓ + 1))
            (fun ℓ ↦ haarDiag (m + 1) (ℓ + 1)) =
          alternatingLayerProd m
            (fun ℓ ↦ if ℓ = 0 then P' 0 * oddEvenPerm (2 ^ (m + 1)) else P' ℓ) D' := by
      refine alternatingLayerProd_congr m ?_ ?_
      · intro ℓ hℓ
        rcases ℓ with _ | ℓ'
        · simp [P', haarPerm_one_succ hm]
        · simp [P', haarPerm_succ_succ (by omega) hℓ]
      · intro ℓ h1 h2
        rcases ℓ with _ | ℓ'
        · omega
        · exact haarDiag_succ_succ (by omega) h2
    rw [hcongr, alternatingLayerProd_mul_right, haarDiag_succ_one, haarPerm_zero]
    have hdiag : alternatingLayerProd m P' D' =
        castDim (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1)) (diagBlock (haarMatrix m) 1) := by
      rw [ih, castDim_diagBlock_alternatingLayerProd_one]
    rw [hdiag, haarMatrix_succ_eq_perm_conj]
    simp only [Matrix.mul_assoc]

/-! ### Implementability of the Haar Transform and Coupler Count -/

/-- Every matrix `haarPerm L ℓ` ($0 \le \ell \le L$) is a permutation matrix. -/
theorem isPermutationMatrix_haarPerm (L ℓ : ℕ) (hℓ : ℓ ≤ L) :
    Matrix.IsPermutationMatrix (haarPerm L ℓ) := by
  by_cases h0 : ℓ = 0
  · subst h0; rw [haarPerm_zero]
    exact isPermutationMatrix_transpose (isPermutationMatrix_oddEvenPerm _)
  · rcases eq_or_lt_of_le hℓ with rfl | hlt
    · rw [haarPerm_of_le (by omega) (le_refl _)]
      exact isPermutationMatrix_one
    · rw [haarPerm_of_lt (by omega) hlt]
      refine isPermutationMatrix_castDim _ (isPermutationMatrix_diagBlock
        (isPermutationMatrix_mul
          (isPermutationMatrix_castDim _ (isPermutationMatrix_diagBlock
            (isPermutationMatrix_transpose (isPermutationMatrix_oddEvenPerm _))
            isPermutationMatrix_one))
          (isPermutationMatrix_oddEvenPerm _))
        isPermutationMatrix_one)

private theorem couplerPhaseBlock_zero_eq_haarMatrix_one :
    couplerPhaseBlock 0 0 0 = haarMatrix 1 := by
  ext i k; rw [couplerPhaseBlock_apply, haarMatrix_apply, haarMatrixReal_one]
  fin_cases i <;> fin_cases k <;>
    simp [mul_comm Complex.I ↑Real.pi, Complex.exp_pi_mul_I]

/-- Exact `layerBlockDiag` representation of `haarDiag L ℓ` for $1 \le \ell \le L$ with
$C_\ell = 2^{L - \ell}$, $S_\ell = 2^L - 2^{L - \ell + 1}$, and zero phase shifts. -/
theorem haarDiag_eq_layerBlockDiag (L ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) :
    haarDiag L ℓ =
      layerBlockDiag (2 ^ (L - ℓ)) (2 ^ L - 2 ^ (L - ℓ + 1))
        (by
          have hle : 2 ^ (L - ℓ + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [Nat.pow_succ, Nat.mul_comm] at hle ⊢
          omega)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [haarDiag_of_mem h1 hℓ, layerBlockDiag_def, phaseShiftDiag_zero]
  simp only [couplerPhaseBlock_zero_eq_haarMatrix_one]
  rw [blockDiagTwo_const, diagBlock_castDim_left, castDim_trans,
    diagBlock_castDim_left, castDim_trans]

/-- Every matrix `haarDiag L ℓ` ($1 \le \ell \le L$) satisfies `IsLayerBlockDiag`. -/
theorem isLayerBlockDiag_haarDiag (L ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) :
    IsLayerBlockDiag (haarDiag L ℓ) := by
  rw [haarDiag_eq_layerBlockDiag L ℓ h1 hℓ]
  exact isLayerBlockDiag_of_layerBlockDiag _ _ _ _ _ _ _

/-- Coupler-phase layered decomposition of the $2^L \times 2^L$ Haar matrix ($L \ge 1$). -/
theorem hasCouplerPhaseDecomposition_haarMatrix (L : ℕ) (hL : 1 ≤ L) :
    HasCouplerPhaseDecomposition (haarMatrix L) :=
  ⟨L, haarPerm L, haarDiag L, isPermutationMatrix_haarPerm L, isLayerBlockDiag_haarDiag L,
    haarMatrix_eq_alternatingLayerProd L hL⟩

/-- The matched reciprocal $2N$-port network whose transmission matrix is the Haar matrix
$\mathbf{W}_{2^L}$ ($L \ge 1$) is implementable with hybrid couplers and phase shifters. -/
theorem isImplementableNetwork_haarMatrix (L : ℕ) (hL : 1 ≤ L) :
    IsImplementableNetwork (matchedReciprocalScattering (haarMatrix L)) :=
  (isImplementableNetwork_matchedReciprocal_iff (haarMatrix L)).mpr
    (hasCouplerPhaseDecomposition_haarMatrix L hL)

/-- MiLAC wave transfer theorem for the Haar network: $\mathbf{v}_2 = \frac{1}{2} \mathbf{W}_{2^L}
\mathbf{u}$ ($Z_0 \neq 0$). -/
theorem haarNetwork_milac_computes_haar (L : ℕ) {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {v₁ v₂ i₁ i₂ a₁ a₂ b₁ b₂ u : Fin (2 ^ L) → ℂ}
    (hv₁ : v₁ = portVoltage a₁ b₁) (hi₁ : i₁ = portCurrent Z₀ a₁ b₁)
    (hOhm₁ : v₁ = u - Z₀ • i₁) (hv₂ : v₂ = portVoltage a₂ b₂) (hi₂ : i₂ = portCurrent Z₀ a₂ b₂)
    (hOhm₂ : v₂ = -(Z₀ • i₂))
    (hS : Sum.elim b₁ b₂ = (matchedReciprocalScattering (haarMatrix L)).mulVec (Sum.elim a₁ a₂)) :
    v₂ = (2 : ℂ)⁻¹ • (haarMatrix L).mulVec u := by
  simpa [matchedReciprocalScattering_def] using
    milac_outputVoltage_eq hZ₀ (matchedReciprocalScattering (haarMatrix L))
      hv₁ hi₁ hOhm₁ hv₂ hi₂ hOhm₂ hS

/-- Total number of hybrid couplers required to implement $\mathbf{W}_{2^L}$:
$C^{\mathrm{Haar}} = \sum_{\ell=1}^L 2^{L-\ell} = 2^L - 1$. -/
theorem haarCouplerCount_sum (L : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 L, 2 ^ (L - ℓ) = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, pow_zero]
    have hre : ∑ ℓ ∈ Finset.Icc 1 m, 2 ^ (m + 1 - ℓ) =
        2 * ∑ ℓ ∈ Finset.Icc 1 m, 2 ^ (m - ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓm : ℓ ≤ m := (Finset.mem_Icc.mp hℓ).2
      rw [show m + 1 - ℓ = (m - ℓ) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hre, ih]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

/-- The Haar coupler count $2^L - 1$ never exceeds the DFT/Hadamard count $2^{L-1} L$ for
$L \ge 1$. -/
theorem haarCouplerCount_le_dft (L : ℕ) (hL : 1 ≤ L) :
    2 ^ L - 1 ≤ 2 ^ (L - 1) * L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : (m + 1) - 1 = m := by omega
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hsub, Nat.pow_succ]
    calc 2 ^ m * 2 - 1 = 2 * (2 ^ m - 1) + 1 := by omega
      _ ≤ 2 * (2 ^ (m - 1) * m) + 1 := by omega
      _ = 2 ^ m * m + 1 := by rw [← mul_assoc, ← hpow2]
      _ ≤ 2 ^ m * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega

/-- For $L \ge 2$ ($N \ge 4$), the Haar circuit strictly improves on the DFT/Hadamard coupler
count: $2^L - 1 < 2^{L-1} L$. -/
theorem haarCouplerCount_lt_dft (L : ℕ) (hL : 2 ≤ L) :
    2 ^ L - 1 < 2 ^ (L - 1) * L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : (m + 1) - 1 = m := by omega
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hsub, Nat.pow_succ]
    calc 2 ^ m * 2 - 1 = 2 * (2 ^ m - 1) + 1 := by omega
      _ < 2 * (2 ^ (m - 1) * m) + 1 := by omega
      _ = 2 ^ m * m + 1 := by rw [← mul_assoc, ← hpow2]
      _ ≤ 2 ^ m * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega

end Papers.arxiv_2603_24604
