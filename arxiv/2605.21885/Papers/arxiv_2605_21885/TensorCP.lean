module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiahua Jiang and Carmeliza Navasca, "Proximal Gradient-based Low Rank Tensor Decomposition for
State Dependent Riccati Equation", arXiv:2605.21885, https://arxiv.org/abs/2605.21885. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Third-Order Low-Rank CP Decomposition, Matricizations, and Alternating Least Squares

This module formalizes Section 3 (Low Rank Tensor Decomposition), Algorithm 1 (Alternating
Least-Squares, ALS), and the CP rank upper bound $\hat{R} = \min\{IJ, IK, JK\}$ from Algorithm 2
of Jiahua Jiang and Carmeliza Navasca, *Proximal Gradient-based Low Rank Tensor Decomposition for
State Dependent Riccati Equation* (`arXiv:2605.21885`).

## Main declarations

* `TensorCP.Dim3`, `TensorCP.Tensor3`, `TensorCP.idx3`, `TensorCP.tensor3Equiv`,
  `TensorCP.outerProd3`, `TensorCP.cpReconstruct3`, `TensorCP.isCPDecomp_cpReconstruct3`,
  `TensorCP.isCPDecomp_tensor3_iff`: canonical third-order tensor carrier bridging
  `Fin I → Fin J → Fin K → ℝ` to `Matrix.outerProd`, `Matrix.IsCPDecomp`, and `Matrix.cpRank`,
  and the CP reconstruction $[\alpha; \mathbf{X}, \mathbf{Y}, \mathbf{Z}]_R$.
* `TensorCP.khatriRao`, `TensorCP.khatriRao_gram_apply`: re-exported column-wise Khatri–Rao
  product (`Matrix.khatriRao`) and entrywise Gram–Hadamard product identity.
* `TensorCP.mat1`, `TensorCP.mat2`, `TensorCP.mat3`, `TensorCP.frobeniusNorm_mat1_eq`,
  `TensorCP.frobeniusNorm_mat2_eq`, `TensorCP.frobeniusNorm_mat3_eq`,
  `TensorCP.mat1_cpReconstruct3`, `TensorCP.mat2_cpReconstruct3`,
  `TensorCP.mat3_cpReconstruct3`, `TensorCP.sq_frobeniusNorm_sub_cpReconstruct3_eq_mat1`,
  `TensorCP.sq_frobeniusNorm_sub_cpReconstruct3_eq_mat2`,
  `TensorCP.sq_frobeniusNorm_sub_cpReconstruct3_eq_mat3`: mode-1/2/3 matricizations, exact
  Frobenius norm preservation, CP matricization identities, and least-squares objective
  equivalences.
* `TensorCP.vec3`, `TensorCP.cpDesignMatrix`, `TensorCP.frobeniusNorm_sub_cpReconstruct3_sq`:
  vectorization bridge for the sparse $\alpha$-update subproblem.
* `TensorCP.cpRank_le_min_mul`: third-order CP rank upper bound $\min\{IJ, IK, JK\}$.
* `TensorCP.alsMode1Update`, `TensorCP.alsMode2Update`, `TensorCP.alsMode3Update`,
  `TensorCP.alsStep`, `TensorCP.alsIter`, `TensorCP.frobeniusNorm_alsMode1Update_le`,
  `TensorCP.frobeniusNorm_alsMode2Update_le`, `TensorCP.frobeniusNorm_alsMode3Update_le`,
  `TensorCP.frobeniusNorm_alsStep_le`, `TensorCP.antitone_frobeniusNorm_alsIter`,
  `TensorCP.tendsto_frobeniusNorm_alsIter`: ALS mode updates via the Moore–Penrose pseudoinverse,
  monotone Frobenius error descent, and convergence of the ALS residual sequence.
* `TensorCP.idTensor3FinTwo`, `TensorCP.cpRank_idTensor3FinTwo`,
  `TensorCP.cpRank_idTensor3FinTwo_lt_bound`, `TensorCP.alsStep_idTensor3FinTwo_strict_descent`:
  concrete $2 \times 2 \times 2$ CP rank and ALS descent witnesses.

## Source correspondence

Corresponds to `main.tex`:
* Section 3, Eq. (11) and lines 203–218: `TensorCP.Tensor3`, `TensorCP.outerProd3`,
  `TensorCP.cpReconstruct3`, `TensorCP.khatriRao`, `TensorCP.mat1`, `TensorCP.mat2`,
  `TensorCP.mat3`, `TensorCP.mat1_cpReconstruct3`, `TensorCP.mat2_cpReconstruct3`,
  `TensorCP.mat3_cpReconstruct3`.
* Section 3.1, Eq. (13) (lines 238–244): `TensorCP.vec3`,
  `TensorCP.cpDesignMatrix`, `TensorCP.frobeniusNorm_sub_cpReconstruct3_sq`.
* Section 4.3, Algorithm 1 (lines 286–301): `TensorCP.alsMode1Update`,
  `TensorCP.alsMode2Update`, `TensorCP.alsMode3Update`, `TensorCP.alsStep`, `TensorCP.alsIter`,
  `TensorCP.frobeniusNorm_alsMode1Update_le`, `TensorCP.frobeniusNorm_alsMode2Update_le`,
  `TensorCP.frobeniusNorm_alsMode3Update_le`, `TensorCP.frobeniusNorm_alsStep_le`,
  `TensorCP.antitone_frobeniusNorm_alsIter`, `TensorCP.tendsto_frobeniusNorm_alsIter`.
* Section 4.3, Algorithm 2 (line 306): `TensorCP.cpRank_le_min_mul`.

See `README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2605_21885.TensorCP

open Filter
open scoped Matrix ComplexOrder Topology

/-! ### 1. Canonical third-order tensor carrier and CP reconstruction -/

section Tensor3Carrier

/-- Dimension profile `![I, J, K]` for third-order tensors of size `I × J × K`. -/
abbrev Dim3 (I J K : ℕ) : Fin 3 → ℕ := ![I, J, K]

/-- Canonical third-order real coordinate tensor type `((d : Fin 3) → Fin (Dim3 I J K d)) → ℝ`,
compatible with `Matrix.outerProd`, `Matrix.IsCPDecomp`, `Matrix.cpRank`, and
`Matrix.frobeniusNorm`. -/
abbrev Tensor3 (I J K : ℕ) := ((d : Fin 3) → Fin (Dim3 I J K d)) → ℝ

/-- Packs mode indices `(i, j, k)` into a multi-index `(d : Fin 3) → Fin (Dim3 I J K d)`. -/
@[expose] def idx3 {I J K : ℕ} (i : Fin I) (j : Fin J) (k : Fin K) :
    (d : Fin 3) → Fin (Dim3 I J K d) :=
  Fin.cons i (Fin.cons j (Fin.cons k finZeroElim))
/-- Definitional expansion of `TensorCP.idx3`. -/
theorem idx3_def {I J K : ℕ} (i : Fin I) (j : Fin J) (k : Fin K) :
    idx3 i j k = Fin.cons i (Fin.cons j (Fin.cons k finZeroElim)) := (rfl)
@[simp, grind =] theorem idx3_zero {I J K : ℕ} (i : Fin I) (j : Fin J) (k : Fin K) :
    idx3 i j k 0 = i := (rfl)
@[simp, grind =] theorem idx3_one {I J K : ℕ} (i : Fin I) (j : Fin J) (k : Fin K) :
    idx3 i j k 1 = j := (rfl)
@[simp, grind =] theorem idx3_two {I J K : ℕ} (i : Fin I) (j : Fin J) (k : Fin K) :
    idx3 i j k 2 = k := (rfl)
/-- Every multi-index `θ : (d : Fin 3) → Fin (Dim3 I J K d)` decomposes via `TensorCP.idx3`. -/
theorem idx3_eta {I J K : ℕ} (θ : (d : Fin 3) → Fin (Dim3 I J K d)) :
    idx3 (θ 0) (θ 1) (θ 2) = θ := by funext d; fin_cases d <;> rfl
@[simp] theorem idx3_inj {I J K : ℕ} {i₁ i₂ : Fin I} {j₁ j₂ : Fin J} {k₁ k₂ : Fin K} :
    idx3 i₁ j₁ k₁ = idx3 i₂ j₂ k₂ ↔ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ :=
  ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

/-- Explicit `ℝ`-linear equivalence between curried `I × J × K` arrays and `Tensor3 I J K`. -/
def tensor3Equiv {I J K : ℕ} : (Fin I → Fin J → Fin K → ℝ) ≃ₗ[ℝ] Tensor3 I J K :=
  { toFun := fun A θ ↦ A (θ 0) (θ 1) (θ 2), invFun := fun T i j k ↦ T (idx3 i j k)
    left_inv := fun _ ↦ rfl, right_inv := fun T ↦ funext fun θ ↦ congr_arg T (idx3_eta θ)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Definitional expansion of `TensorCP.tensor3Equiv`. -/
theorem tensor3Equiv_def {I J K : ℕ} :
    (tensor3Equiv (I := I) (J := J) (K := K)) =
      { toFun := fun A θ ↦ A (θ 0) (θ 1) (θ 2), invFun := fun T i j k ↦ T (idx3 i j k)
        left_inv := fun _ ↦ rfl, right_inv := fun T ↦ funext fun θ ↦ congr_arg T (idx3_eta θ)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := (rfl)
@[simp, grind =] theorem tensor3Equiv_apply {I J K : ℕ} (A : Fin I → Fin J → Fin K → ℝ)
    (θ : (d : Fin 3) → Fin (Dim3 I J K d)) : tensor3Equiv A θ = A (θ 0) (θ 1) (θ 2) := (rfl)
@[simp, grind =] theorem tensor3Equiv_symm_apply {I J K : ℕ} (T : Tensor3 I J K)
    (i : Fin I) (j : Fin J) (k : Fin K) : tensor3Equiv.symm T i j k = T (idx3 i j k) := (rfl)

/-- Rank-one third-order outer product `x ∘ y ∘ z : Tensor3 I J K` via `Matrix.outerProd`. -/
def outerProd3 {I J K : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) (z : Fin K → ℝ) : Tensor3 I J K :=
  Matrix.outerProd (Fin.cons x (Fin.cons y (Fin.cons z finZeroElim)))
/-- Definitional expansion of `TensorCP.outerProd3`. -/
theorem outerProd3_def {I J K : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) (z : Fin K → ℝ) :
    outerProd3 x y z = Matrix.outerProd (Fin.cons x (Fin.cons y (Fin.cons z finZeroElim))) := (rfl)
@[simp, grind =] theorem outerProd3_apply {I J K : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ)
    (z : Fin K → ℝ) (θ : (d : Fin 3) → Fin (Dim3 I J K d)) :
    outerProd3 x y z θ = x (θ 0) * y (θ 1) * z (θ 2) := by
  rw [outerProd3_def, Matrix.outerProd_apply, Fin.prod_univ_three]; rfl
/-- Coordinate evaluation of `TensorCP.outerProd3` at packed indices `idx3 i j k`. -/
theorem outerProd3_idx3 {I J K : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) (z : Fin K → ℝ)
    (i : Fin I) (j : Fin J) (k : Fin K) : outerProd3 x y z (idx3 i j k) = x i * y j * z k := by simp

/-- Third-order CP reconstruction `[\alpha; X, Y, Z]_R = ∑ r, \alpha_r x_r \circ y_r \circ z_r`. -/
def cpReconstruct3 {I J K R : ℕ} (α : Fin R → ℝ) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) : Tensor3 I J K :=
  ∑ r : Fin R, α r • outerProd3 (fun i ↦ X i r) (fun j ↦ Y j r) (fun k ↦ Z k r)
/-- Definitional expansion of `TensorCP.cpReconstruct3`. -/
theorem cpReconstruct3_def {I J K R : ℕ} (α : Fin R → ℝ) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    cpReconstruct3 α X Y Z =
      ∑ r : Fin R, α r • outerProd3 (fun i ↦ X i r) (fun j ↦ Y j r) (fun k ↦ Z k r) := (rfl)
@[simp, grind =] theorem cpReconstruct3_apply {I J K R : ℕ} (α : Fin R → ℝ)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (θ : (d : Fin 3) → Fin (Dim3 I J K d)) :
    cpReconstruct3 α X Y Z θ = ∑ r : Fin R, α r * (X (θ 0) r * Y (θ 1) r * Z (θ 2) r) := by
  simp [cpReconstruct3_def, Finset.sum_apply]

/-- Every CP reconstruction `TensorCP.cpReconstruct3 α X Y Z` realizes `Matrix.IsCPDecomp _ R`. -/
theorem isCPDecomp_cpReconstruct3 {I J K R : ℕ} (α : Fin R → ℝ) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    Matrix.IsCPDecomp (cpReconstruct3 α X Y Z) R :=
  Matrix.isCPDecomp_def _ _ |>.mpr ⟨α, fun r ↦ Fin.cons (fun i ↦ X i r)
    (Fin.cons (fun j ↦ Y j r) (Fin.cons (fun k ↦ Z k r) finZeroElim)), rfl⟩

/-- A third-order tensor `T : Tensor3 I J K` admits a length-`R` CP decomposition if and only if
it equals `cpReconstruct3 α X Y Z` for some weights `α` and factor matrices `X, Y, Z`. -/
theorem isCPDecomp_tensor3_iff {I J K R : ℕ} (T : Tensor3 I J K) :
    Matrix.IsCPDecomp T R ↔
      ∃ (α : Fin R → ℝ) (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ)
        (Z : Matrix (Fin K) (Fin R) ℝ), T = cpReconstruct3 α X Y Z := by
  refine ⟨?_, fun ⟨α, X, Y, Z, h⟩ ↦ h ▸ isCPDecomp_cpReconstruct3 α X Y Z⟩
  rw [Matrix.isCPDecomp_def]; rintro ⟨α, u, rfl⟩
  refine ⟨α, Matrix.of fun i r ↦ u r 0 i, Matrix.of fun j r ↦ u r 1 j,
    Matrix.of fun k r ↦ u r 2 k, ?_⟩
  ext θ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.outerProd_apply,
    Fin.prod_univ_three, cpReconstruct3_apply]; rfl

end Tensor3Carrier

/-! ### 2. Column-wise Khatri–Rao product and Gram–Hadamard identity -/

section KhatriRaoAPI

export Matrix (khatriRao khatriRao_def khatriRao_apply khatriRao_zero_left khatriRao_zero_right
  khatriRao_add_left khatriRao_add_right khatriRao_smul_left khatriRao_smul_right
  transpose_khatriRao_mul_khatriRao_of transpose_khatriRao_mul_khatriRao)

/-- Entrywise Gram–Hadamard identity for the column-wise Khatri–Rao product:
`((khatriRao A B)ᵀ * (khatriRao A B)) r s = (Aᵀ * A) r s * (Bᵀ * B) r s`. -/
theorem khatriRao_gram_apply {α β γ R : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    (A : Matrix α γ R) (B : Matrix β γ R) (r s : γ) :
    ((khatriRao A B)ᵀ * (khatriRao A B)) r s = (Aᵀ * A) r s * (Bᵀ * B) r s := by
  rw [transpose_khatriRao_mul_khatriRao, Matrix.of_apply]

end KhatriRaoAPI

/-! ### 3. Mode-1, mode-2, and mode-3 matricizations and CP factorizations -/

section Matricizations

private def mat1Equiv (I J K : ℕ) :
    (Fin I × (Fin K × Fin J)) ≃ ((d : Fin 3) → Fin (Dim3 I J K d)) :=
  { toFun := fun p ↦ idx3 p.1 p.2.2 p.2.1, invFun := fun θ ↦ (θ 0, (θ 2, θ 1))
    left_inv := fun _ ↦ rfl, right_inv := idx3_eta }

private def mat2Equiv (I J K : ℕ) :
    (Fin J × (Fin K × Fin I)) ≃ ((d : Fin 3) → Fin (Dim3 I J K d)) :=
  { toFun := fun p ↦ idx3 p.2.2 p.1 p.2.1, invFun := fun θ ↦ (θ 1, (θ 2, θ 0))
    left_inv := fun _ ↦ rfl, right_inv := idx3_eta }

private def mat3Equiv (I J K : ℕ) :
    (Fin K × (Fin J × Fin I)) ≃ ((d : Fin 3) → Fin (Dim3 I J K d)) :=
  { toFun := fun p ↦ idx3 p.2.2 p.2.1 p.1, invFun := fun θ ↦ (θ 2, (θ 1, θ 0))
    left_inv := fun _ ↦ rfl, right_inv := idx3_eta }

/-- Mode-1 matricization `T_{(1)} : Matrix (Fin I) (Fin K × Fin J) ℝ` with entry
`mat1 T i (k, j) = T (idx3 i j k)`. -/
@[expose] def mat1 {I J K : ℕ} (T : Tensor3 I J K) : Matrix (Fin I) (Fin K × Fin J) ℝ :=
  Matrix.of fun i p ↦ T (idx3 i p.2 p.1)
/-- Definitional expansion of `TensorCP.mat1`. -/
theorem mat1_def {I J K : ℕ} (T : Tensor3 I J K) :
    mat1 T = Matrix.of fun i p ↦ T (idx3 i p.2 p.1) := (rfl)
@[simp, grind =] theorem mat1_apply {I J K : ℕ} (T : Tensor3 I J K) (i : Fin I)
    (p : Fin K × Fin J) : mat1 T i p = T (idx3 i p.2 p.1) := (rfl)
@[simp, grind =] theorem mat1_zero {I J K : ℕ} : mat1 (0 : Tensor3 I J K) = 0 := by ext; simp
@[simp, grind =] theorem mat1_neg {I J K : ℕ} (T : Tensor3 I J K) : mat1 (-T) = -mat1 T := by
  ext; simp
/-- `TensorCP.mat1` commutes with addition. -/
theorem mat1_add {I J K : ℕ} (T S : Tensor3 I J K) : mat1 (T + S) = mat1 T + mat1 S := by ext; simp
/-- `TensorCP.mat1` commutes with subtraction. -/
theorem mat1_sub {I J K : ℕ} (T S : Tensor3 I J K) : mat1 (T - S) = mat1 T - mat1 S := by ext; simp
/-- `TensorCP.mat1` commutes with scalar multiplication. -/
theorem mat1_smul {I J K : ℕ} (c : ℝ) (T : Tensor3 I J K) : mat1 (c • T) = c • mat1 T := by
  ext; simp
/-- Bundled `ℝ`-linear equivalence `Tensor3 I J K ≃ₗ[ℝ] Matrix (Fin I) (Fin K × Fin J) ℝ`. -/
def mat1LinearEquiv (I J K : ℕ) : Tensor3 I J K ≃ₗ[ℝ] Matrix (Fin I) (Fin K × Fin J) ℝ :=
  { toFun := mat1, invFun := fun M θ ↦ M (θ 0) (θ 2, θ 1)
    left_inv := fun T ↦ funext fun θ ↦ congr_arg T (idx3_eta θ), right_inv := fun _ ↦ rfl
    map_add' := mat1_add, map_smul' := mat1_smul }
/-- Definitional expansion of `TensorCP.mat1LinearEquiv`. -/
theorem mat1LinearEquiv_def (I J K : ℕ) :
    mat1LinearEquiv I J K =
      { toFun := mat1, invFun := fun M θ ↦ M (θ 0) (θ 2, θ 1)
        left_inv := fun T ↦ funext fun θ ↦ congr_arg T (idx3_eta θ), right_inv := fun _ ↦ rfl
        map_add' := mat1_add, map_smul' := mat1_smul } := (rfl)
@[simp, grind =] theorem mat1LinearEquiv_apply {I J K : ℕ} (T : Tensor3 I J K) :
    mat1LinearEquiv I J K T = mat1 T := (rfl)

/-- Mode-2 matricization `T_{(2)} : Matrix (Fin J) (Fin K × Fin I) ℝ` with entry
`mat2 T j (k, i) = T (idx3 i j k)`. -/
@[expose] def mat2 {I J K : ℕ} (T : Tensor3 I J K) : Matrix (Fin J) (Fin K × Fin I) ℝ :=
  Matrix.of fun j p ↦ T (idx3 p.2 j p.1)
/-- Definitional expansion of `TensorCP.mat2`. -/
theorem mat2_def {I J K : ℕ} (T : Tensor3 I J K) :
    mat2 T = Matrix.of fun j p ↦ T (idx3 p.2 j p.1) := (rfl)
@[simp, grind =] theorem mat2_apply {I J K : ℕ} (T : Tensor3 I J K) (j : Fin J)
    (p : Fin K × Fin I) : mat2 T j p = T (idx3 p.2 j p.1) := (rfl)
@[simp, grind =] theorem mat2_zero {I J K : ℕ} : mat2 (0 : Tensor3 I J K) = 0 := by ext; simp
@[simp, grind =] theorem mat2_neg {I J K : ℕ} (T : Tensor3 I J K) : mat2 (-T) = -mat2 T := by
  ext; simp
/-- `TensorCP.mat2` commutes with addition. -/
theorem mat2_add {I J K : ℕ} (T S : Tensor3 I J K) : mat2 (T + S) = mat2 T + mat2 S := by ext; simp
/-- `TensorCP.mat2` commutes with subtraction. -/
theorem mat2_sub {I J K : ℕ} (T S : Tensor3 I J K) : mat2 (T - S) = mat2 T - mat2 S := by ext; simp
/-- `TensorCP.mat2` commutes with scalar multiplication. -/
theorem mat2_smul {I J K : ℕ} (c : ℝ) (T : Tensor3 I J K) : mat2 (c • T) = c • mat2 T := by
  ext; simp
/-- Bundled `ℝ`-linear equivalence `Tensor3 I J K ≃ₗ[ℝ] Matrix (Fin J) (Fin K × Fin I) ℝ`. -/
def mat2LinearEquiv (I J K : ℕ) : Tensor3 I J K ≃ₗ[ℝ] Matrix (Fin J) (Fin K × Fin I) ℝ :=
  { toFun := mat2, invFun := fun M θ ↦ M (θ 1) (θ 2, θ 0)
    left_inv := fun T ↦ funext fun θ ↦ congr_arg T (idx3_eta θ), right_inv := fun _ ↦ rfl
    map_add' := mat2_add, map_smul' := mat2_smul }
/-- Definitional expansion of `TensorCP.mat2LinearEquiv`. -/
theorem mat2LinearEquiv_def (I J K : ℕ) :
    mat2LinearEquiv I J K =
      { toFun := mat2, invFun := fun M θ ↦ M (θ 1) (θ 2, θ 0)
        left_inv := fun T ↦ funext fun θ ↦ congr_arg T (idx3_eta θ), right_inv := fun _ ↦ rfl
        map_add' := mat2_add, map_smul' := mat2_smul } := (rfl)
@[simp, grind =] theorem mat2LinearEquiv_apply {I J K : ℕ} (T : Tensor3 I J K) :
    mat2LinearEquiv I J K T = mat2 T := (rfl)

/-- Mode-3 matricization `T_{(3)} : Matrix (Fin K) (Fin J × Fin I) ℝ` with entry
`mat3 T k (j, i) = T (idx3 i j k)`. -/
@[expose] def mat3 {I J K : ℕ} (T : Tensor3 I J K) : Matrix (Fin K) (Fin J × Fin I) ℝ :=
  Matrix.of fun k p ↦ T (idx3 p.2 p.1 k)
/-- Definitional expansion of `TensorCP.mat3`. -/
theorem mat3_def {I J K : ℕ} (T : Tensor3 I J K) :
    mat3 T = Matrix.of fun k p ↦ T (idx3 p.2 p.1 k) := (rfl)
@[simp, grind =] theorem mat3_apply {I J K : ℕ} (T : Tensor3 I J K) (k : Fin K)
    (p : Fin J × Fin I) : mat3 T k p = T (idx3 p.2 p.1 k) := (rfl)
@[simp, grind =] theorem mat3_zero {I J K : ℕ} : mat3 (0 : Tensor3 I J K) = 0 := by ext; simp
@[simp, grind =] theorem mat3_neg {I J K : ℕ} (T : Tensor3 I J K) : mat3 (-T) = -mat3 T := by
  ext; simp
/-- `TensorCP.mat3` commutes with addition. -/
theorem mat3_add {I J K : ℕ} (T S : Tensor3 I J K) : mat3 (T + S) = mat3 T + mat3 S := by ext; simp
/-- `TensorCP.mat3` commutes with subtraction. -/
theorem mat3_sub {I J K : ℕ} (T S : Tensor3 I J K) : mat3 (T - S) = mat3 T - mat3 S := by ext; simp
/-- `TensorCP.mat3` commutes with scalar multiplication. -/
theorem mat3_smul {I J K : ℕ} (c : ℝ) (T : Tensor3 I J K) : mat3 (c • T) = c • mat3 T := by
  ext; simp
/-- Bundled `ℝ`-linear equivalence `Tensor3 I J K ≃ₗ[ℝ] Matrix (Fin K) (Fin J × Fin I) ℝ`. -/
def mat3LinearEquiv (I J K : ℕ) : Tensor3 I J K ≃ₗ[ℝ] Matrix (Fin K) (Fin J × Fin I) ℝ :=
  { toFun := mat3, invFun := fun M θ ↦ M (θ 2) (θ 1, θ 0)
    left_inv := fun T ↦ funext fun θ ↦ congr_arg T (idx3_eta θ), right_inv := fun _ ↦ rfl
    map_add' := mat3_add, map_smul' := mat3_smul }
/-- Definitional expansion of `TensorCP.mat3LinearEquiv`. -/
theorem mat3LinearEquiv_def (I J K : ℕ) :
    mat3LinearEquiv I J K =
      { toFun := mat3, invFun := fun M θ ↦ M (θ 2) (θ 1, θ 0)
        left_inv := fun T ↦ funext fun θ ↦ congr_arg T (idx3_eta θ), right_inv := fun _ ↦ rfl
        map_add' := mat3_add, map_smul' := mat3_smul } := (rfl)
@[simp, grind =] theorem mat3LinearEquiv_apply {I J K : ℕ} (T : Tensor3 I J K) :
    mat3LinearEquiv I J K T = mat3 T := (rfl)

/-- Mode-1 matricization preserves the squared Frobenius norm. -/
theorem sum_sq_mat1 {I J K : ℕ} (T : Tensor3 I J K) :
    (∑ i : Fin I, ∑ p : Fin K × Fin J, mat1 T i p ^ 2) = Matrix.frobeniusInner T T := by
  rw [Matrix.frobeniusInner_def,
    ← Fintype.sum_prod_type (f := fun q : Fin I × (Fin K × Fin J) ↦ mat1 T q.1 q.2 ^ 2)]
  exact Fintype.sum_equiv (mat1Equiv I J K) _ _ fun q ↦ by rw [mat1_apply, sq]; rfl

/-- Mode-2 matricization preserves the squared Frobenius norm. -/
theorem sum_sq_mat2 {I J K : ℕ} (T : Tensor3 I J K) :
    (∑ j : Fin J, ∑ p : Fin K × Fin I, mat2 T j p ^ 2) = Matrix.frobeniusInner T T := by
  rw [Matrix.frobeniusInner_def,
    ← Fintype.sum_prod_type (f := fun q : Fin J × (Fin K × Fin I) ↦ mat2 T q.1 q.2 ^ 2)]
  exact Fintype.sum_equiv (mat2Equiv I J K) _ _ fun q ↦ by rw [mat2_apply, sq]; rfl

/-- Mode-3 matricization preserves the squared Frobenius norm. -/
theorem sum_sq_mat3 {I J K : ℕ} (T : Tensor3 I J K) :
    (∑ k : Fin K, ∑ p : Fin J × Fin I, mat3 T k p ^ 2) = Matrix.frobeniusInner T T := by
  rw [Matrix.frobeniusInner_def,
    ← Fintype.sum_prod_type (f := fun q : Fin K × (Fin J × Fin I) ↦ mat3 T q.1 q.2 ^ 2)]
  exact Fintype.sum_equiv (mat3Equiv I J K) _ _ fun q ↦ by rw [mat3_apply, sq]; rfl

/-- Mode-1 matricization preserves the Frobenius norm:
`√(∑ i, ∑ p, (mat1 T i p)^2) = Matrix.frobeniusNorm T`. -/
theorem frobeniusNorm_mat1_eq {I J K : ℕ} (T : Tensor3 I J K) :
    Real.sqrt (∑ i : Fin I, ∑ p : Fin K × Fin J, mat1 T i p ^ 2) = Matrix.frobeniusNorm T := by
  rw [sum_sq_mat1, Matrix.frobeniusNorm_def]
/-- Mode-2 matricization preserves the Frobenius norm:
`√(∑ j, ∑ p, (mat2 T j p)^2) = Matrix.frobeniusNorm T`. -/
theorem frobeniusNorm_mat2_eq {I J K : ℕ} (T : Tensor3 I J K) :
    Real.sqrt (∑ j : Fin J, ∑ p : Fin K × Fin I, mat2 T j p ^ 2) = Matrix.frobeniusNorm T := by
  rw [sum_sq_mat2, Matrix.frobeniusNorm_def]
/-- Mode-3 matricization preserves the Frobenius norm:
`√(∑ k, ∑ p, (mat3 T k p)^2) = Matrix.frobeniusNorm T`. -/
theorem frobeniusNorm_mat3_eq {I J K : ℕ} (T : Tensor3 I J K) :
    Real.sqrt (∑ k : Fin K, ∑ p : Fin J × Fin I, mat3 T k p ^ 2) = Matrix.frobeniusNorm T := by
  rw [sum_sq_mat3, Matrix.frobeniusNorm_def]

section MatrixFrobeniusNorm
open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, `‖mat1 T‖ = Matrix.frobeniusNorm T`. -/
theorem norm_mat1_eq {I J K : ℕ} (T : Tensor3 I J K) : ‖mat1 T‖ = Matrix.frobeniusNorm T := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← frobeniusNorm_mat1_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [Real.norm_eq_abs])
/-- Under `Matrix.Norms.Frobenius`, `‖mat2 T‖ = Matrix.frobeniusNorm T`. -/
theorem norm_mat2_eq {I J K : ℕ} (T : Tensor3 I J K) : ‖mat2 T‖ = Matrix.frobeniusNorm T := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← frobeniusNorm_mat2_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [Real.norm_eq_abs])
/-- Under `Matrix.Norms.Frobenius`, `‖mat3 T‖ = Matrix.frobeniusNorm T`. -/
theorem norm_mat3_eq {I J K : ℕ} (T : Tensor3 I J K) : ‖mat3 T‖ = Matrix.frobeniusNorm T := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← frobeniusNorm_mat3_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [Real.norm_eq_abs])
/-- Under `Matrix.Norms.Frobenius`, `‖mat1 T - mat1 S‖ = Matrix.frobeniusNorm (T - S)`. -/
theorem norm_mat1_sub_eq {I J K : ℕ} (T S : Tensor3 I J K) :
    ‖mat1 T - mat1 S‖ = Matrix.frobeniusNorm (T - S) := by rw [← mat1_sub, norm_mat1_eq]
/-- Under `Matrix.Norms.Frobenius`, `‖mat2 T - mat2 S‖ = Matrix.frobeniusNorm (T - S)`. -/
theorem norm_mat2_sub_eq {I J K : ℕ} (T S : Tensor3 I J K) :
    ‖mat2 T - mat2 S‖ = Matrix.frobeniusNorm (T - S) := by rw [← mat2_sub, norm_mat2_eq]
/-- Under `Matrix.Norms.Frobenius`, `‖mat3 T - mat3 S‖ = Matrix.frobeniusNorm (T - S)`. -/
theorem norm_mat3_sub_eq {I J K : ℕ} (T S : Tensor3 I J K) :
    ‖mat3 T - mat3 S‖ = Matrix.frobeniusNorm (T - S) := by rw [← mat3_sub, norm_mat3_eq]

end MatrixFrobeniusNorm

/-- **Mode-1 CP matricization identity**:
`mat1 (cpReconstruct3 α X Y Z) = X * Matrix.diagonal α * (khatriRao Z Y)ᵀ`. -/
theorem mat1_cpReconstruct3 {I J K R : ℕ} (α : Fin R → ℝ)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    mat1 (cpReconstruct3 α X Y Z) = X * Matrix.diagonal α * (khatriRao Z Y)ᵀ := by
  ext i ⟨k, j⟩
  simp only [mat1_apply, cpReconstruct3_apply, idx3_zero, idx3_one, idx3_two,
    Matrix.mul_apply, Matrix.transpose_apply, khatriRao_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r (fun s _ hsr ↦ by rw [Matrix.diagonal_apply_ne _ hsr, mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ _))), Matrix.diagonal_apply_eq]; ring

/-- **Mode-2 CP matricization identity**:
`mat2 (cpReconstruct3 α X Y Z) = Y * Matrix.diagonal α * (khatriRao Z X)ᵀ`. -/
theorem mat2_cpReconstruct3 {I J K R : ℕ} (α : Fin R → ℝ)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    mat2 (cpReconstruct3 α X Y Z) = Y * Matrix.diagonal α * (khatriRao Z X)ᵀ := by
  ext j ⟨k, i⟩
  simp only [mat2_apply, cpReconstruct3_apply, idx3_zero, idx3_one, idx3_two,
    Matrix.mul_apply, Matrix.transpose_apply, khatriRao_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r (fun s _ hsr ↦ by rw [Matrix.diagonal_apply_ne _ hsr, mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ _))), Matrix.diagonal_apply_eq]; ring

/-- **Mode-3 CP matricization identity**:
`mat3 (cpReconstruct3 α X Y Z) = Z * Matrix.diagonal α * (khatriRao Y X)ᵀ`. -/
theorem mat3_cpReconstruct3 {I J K R : ℕ} (α : Fin R → ℝ)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    mat3 (cpReconstruct3 α X Y Z) = Z * Matrix.diagonal α * (khatriRao Y X)ᵀ := by
  ext k ⟨j, i⟩
  simp only [mat3_apply, cpReconstruct3_apply, idx3_zero, idx3_one, idx3_two,
    Matrix.mul_apply, Matrix.transpose_apply, khatriRao_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r (fun s _ hsr ↦ by rw [Matrix.diagonal_apply_ne _ hsr, mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ _))), Matrix.diagonal_apply_eq]; ring

/-- Unweighted (`α = 1`) mode-1 CP matricization identity. -/
theorem mat1_cpReconstruct3_ones {I J K R : ℕ} (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    mat1 (cpReconstruct3 (fun _ ↦ 1) X Y Z) = X * (khatriRao Z Y)ᵀ := by
  rw [mat1_cpReconstruct3, show Matrix.diagonal (fun _ : Fin R ↦ (1 : ℝ)) = 1 from by ext; simp,
    Matrix.mul_one]
/-- Unweighted (`α = 1`) mode-2 CP matricization identity. -/
theorem mat2_cpReconstruct3_ones {I J K R : ℕ} (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    mat2 (cpReconstruct3 (fun _ ↦ 1) X Y Z) = Y * (khatriRao Z X)ᵀ := by
  rw [mat2_cpReconstruct3, show Matrix.diagonal (fun _ : Fin R ↦ (1 : ℝ)) = 1 from by ext; simp,
    Matrix.mul_one]
/-- Unweighted (`α = 1`) mode-3 CP matricization identity. -/
theorem mat3_cpReconstruct3_ones {I J K R : ℕ} (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    mat3 (cpReconstruct3 (fun _ ↦ 1) X Y Z) = Z * (khatriRao Y X)ᵀ := by
  rw [mat3_cpReconstruct3, show Matrix.diagonal (fun _ : Fin R ↦ (1 : ℝ)) = 1 from by ext; simp,
    Matrix.mul_one]

/-- Mode-1 squared Frobenius error equivalence for Algorithm 1 and Algorithm 2 subproblems. -/
theorem sq_frobeniusNorm_sub_cpReconstruct3_eq_mat1 {I J K R : ℕ} (T : Tensor3 I J K)
    (α : Fin R → ℝ) (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ)
    (Z : Matrix (Fin K) (Fin R) ℝ) :
    Matrix.frobeniusNorm (T - cpReconstruct3 α X Y Z) ^ 2 =
      ∑ i : Fin I, ∑ p : Fin K × Fin J,
        (mat1 T - X * Matrix.diagonal α * (khatriRao Z Y)ᵀ) i p ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, ← sum_sq_mat1, mat1_sub, mat1_cpReconstruct3]

/-- Mode-2 squared Frobenius error equivalence for Algorithm 1 and Algorithm 2 subproblems. -/
theorem sq_frobeniusNorm_sub_cpReconstruct3_eq_mat2 {I J K R : ℕ} (T : Tensor3 I J K)
    (α : Fin R → ℝ) (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ)
    (Z : Matrix (Fin K) (Fin R) ℝ) :
    Matrix.frobeniusNorm (T - cpReconstruct3 α X Y Z) ^ 2 =
      ∑ j : Fin J, ∑ p : Fin K × Fin I,
        (mat2 T - Y * Matrix.diagonal α * (khatriRao Z X)ᵀ) j p ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, ← sum_sq_mat2, mat2_sub, mat2_cpReconstruct3]

/-- Mode-3 squared Frobenius error equivalence for Algorithm 1 and Algorithm 2 subproblems. -/
theorem sq_frobeniusNorm_sub_cpReconstruct3_eq_mat3 {I J K R : ℕ} (T : Tensor3 I J K)
    (α : Fin R → ℝ) (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ)
    (Z : Matrix (Fin K) (Fin R) ℝ) :
    Matrix.frobeniusNorm (T - cpReconstruct3 α X Y Z) ^ 2 =
      ∑ k : Fin K, ∑ p : Fin J × Fin I,
        (mat3 T - Z * Matrix.diagonal α * (khatriRao Y X)ᵀ) k p ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, ← sum_sq_mat3, mat3_sub, mat3_cpReconstruct3]

/-- Mode-1 matricization rank lower bound on `Matrix.cpRank`. -/
theorem rank_mat1_le_cpRank {I J K : ℕ} (T : Tensor3 I J K) : (mat1 T).rank ≤ Matrix.cpRank T := by
  set r := Matrix.cpRank T
  rcases (isCPDecomp_tensor3_iff T).mp (Matrix.isCPDecomp_cpRank T) with ⟨α, X, Y, Z, hT⟩
  calc (mat1 T).rank = (mat1 (cpReconstruct3 α X Y Z)).rank := congrArg (fun S ↦ (mat1 S).rank) hT
    _ = (X * Matrix.diagonal α * (khatriRao Z Y)ᵀ).rank := by rw [mat1_cpReconstruct3]
    _ ≤ (X * Matrix.diagonal α).rank := Matrix.rank_mul_le_left _ _
    _ ≤ X.rank := Matrix.rank_mul_le_left X (Matrix.diagonal α)
    _ ≤ r := by simpa using X.rank_le_card_width

/-- Mode-2 matricization rank lower bound on `Matrix.cpRank`. -/
theorem rank_mat2_le_cpRank {I J K : ℕ} (T : Tensor3 I J K) : (mat2 T).rank ≤ Matrix.cpRank T := by
  set r := Matrix.cpRank T
  rcases (isCPDecomp_tensor3_iff T).mp (Matrix.isCPDecomp_cpRank T) with ⟨α, X, Y, Z, hT⟩
  calc (mat2 T).rank = (mat2 (cpReconstruct3 α X Y Z)).rank := congrArg (fun S ↦ (mat2 S).rank) hT
    _ = (Y * Matrix.diagonal α * (khatriRao Z X)ᵀ).rank := by rw [mat2_cpReconstruct3]
    _ ≤ (Y * Matrix.diagonal α).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Y.rank := Matrix.rank_mul_le_left Y (Matrix.diagonal α)
    _ ≤ r := by simpa using Y.rank_le_card_width

/-- Mode-3 matricization rank lower bound on `Matrix.cpRank`. -/
theorem rank_mat3_le_cpRank {I J K : ℕ} (T : Tensor3 I J K) : (mat3 T).rank ≤ Matrix.cpRank T := by
  set r := Matrix.cpRank T
  rcases (isCPDecomp_tensor3_iff T).mp (Matrix.isCPDecomp_cpRank T) with ⟨α, X, Y, Z, hT⟩
  calc (mat3 T).rank = (mat3 (cpReconstruct3 α X Y Z)).rank := congrArg (fun S ↦ (mat3 S).rank) hT
    _ = (Z * Matrix.diagonal α * (khatriRao Y X)ᵀ).rank := by rw [mat3_cpReconstruct3]
    _ ≤ (Z * Matrix.diagonal α).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Z.rank := Matrix.rank_mul_le_left Z (Matrix.diagonal α)
    _ ≤ r := by simpa using Z.rank_le_card_width

end Matricizations

/-! ### 4. Vectorization equivalence for the sparse weight subproblem -/

section Vectorization

private def prod3Equiv (I J K : ℕ) :
    (Fin I × Fin J × Fin K) ≃ ((d : Fin 3) → Fin (Dim3 I J K d)) :=
  { toFun := fun p ↦ idx3 p.1 p.2.1 p.2.2, invFun := fun θ ↦ (θ 0, θ 1, θ 2)
    left_inv := fun _ ↦ rfl, right_inv := idx3_eta }

/-- Vectorization `vec3 T : EuclideanSpace ℝ (Fin I × Fin J × Fin K)` of a third-order tensor. -/
def vec3 {I J K : ℕ} (T : Tensor3 I J K) : EuclideanSpace ℝ (Fin I × Fin J × Fin K) :=
  WithLp.toLp 2 fun p ↦ T (idx3 p.1 p.2.1 p.2.2)
/-- Definitional expansion of `TensorCP.vec3`. -/
theorem vec3_def {I J K : ℕ} (T : Tensor3 I J K) :
    vec3 T = WithLp.toLp 2 fun p ↦ T (idx3 p.1 p.2.1 p.2.2) := (rfl)
@[simp, grind =] theorem vec3_apply {I J K : ℕ} (T : Tensor3 I J K)
    (p : Fin I × Fin J × Fin K) : vec3 T p = T (idx3 p.1 p.2.1 p.2.2) := (rfl)
@[simp, grind =] theorem vec3_zero {I J K : ℕ} : vec3 (0 : Tensor3 I J K) = 0 := by ext; simp
/-- `TensorCP.vec3` commutes with addition. -/
theorem vec3_add {I J K : ℕ} (T S : Tensor3 I J K) : vec3 (T + S) = vec3 T + vec3 S := by ext; simp
/-- `TensorCP.vec3` commutes with subtraction. -/
theorem vec3_sub {I J K : ℕ} (T S : Tensor3 I J K) : vec3 (T - S) = vec3 T - vec3 S := by ext; simp
/-- `TensorCP.vec3` preserves the Frobenius/Euclidean norm: `‖vec3 T‖ = Matrix.frobeniusNorm T`. -/
theorem norm_vec3_eq {I J K : ℕ} (T : Tensor3 I J K) : ‖vec3 T‖ = Matrix.frobeniusNorm T := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.frobeniusNorm_nonneg T)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  exact Fintype.sum_equiv (prod3Equiv I J K) _ _ fun _ ↦ by
    rw [vec3_apply, Real.norm_eq_abs, sq_abs, sq]; rfl

/-- Design matrix `Q : Matrix (Fin R) (Fin I × Fin J × Fin K) ℝ` whose `r`-th row is the
vectorization of `X(:, r) ∘ Y(:, r) ∘ Z(:, r)`. -/
def cpDesignMatrix {I J K R : ℕ} (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    Matrix (Fin R) (Fin I × Fin J × Fin K) ℝ :=
  Matrix.of fun r p ↦ X p.1 r * Y p.2.1 r * Z p.2.2 r
/-- Definitional expansion of `TensorCP.cpDesignMatrix`. -/
theorem cpDesignMatrix_def {I J K R : ℕ} (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    cpDesignMatrix X Y Z = Matrix.of fun r p ↦ X p.1 r * Y p.2.1 r * Z p.2.2 r := (rfl)
@[simp, grind =] theorem cpDesignMatrix_apply {I J K R : ℕ} (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (r : Fin R) (p : Fin I × Fin J × Fin K) :
    cpDesignMatrix X Y Z r p = X p.1 r * Y p.2.1 r * Z p.2.2 r := (rfl)

/-- Each row `r` of `TensorCP.cpDesignMatrix X Y Z` is the vectorization of the `r`-th rank-one
outer product `outerProd3 (X.col r) (Y.col r) (Z.col r)`. -/
theorem cpDesignMatrix_row_eq_vec3 {I J K R : ℕ} (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (r : Fin R) :
    WithLp.toLp 2 (cpDesignMatrix X Y Z r) = vec3 (outerProd3 (X.col r) (Y.col r) (Z.col r)) := by
  ext p; simp [Matrix.col_apply]

/-- Applying `(cpDesignMatrix X Y Z)ᵀ.toEuclideanLin` to `WithLp.toLp 2 α` yields the
vectorized CP reconstruction `vec3 (cpReconstruct3 α X Y Z)`. -/
theorem transpose_cpDesignMatrix_toEuclideanLin {I J K R : ℕ} (α : Fin R → ℝ)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    (cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (WithLp.toLp 2 α) =
      vec3 (cpReconstruct3 α X Y Z) := by
  ext p; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, cpDesignMatrix_apply, vec3_apply, cpReconstruct3_apply,
    idx3_zero, idx3_one, idx3_two, PiLp.toLp_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Vectorized objective equivalence for the sparse weight subproblem:
`Matrix.frobeniusNorm (T - cpReconstruct3 α X Y Z) ^ 2 =
  ‖(cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (WithLp.toLp 2 α) - vec3 T‖ ^ 2`. -/
theorem frobeniusNorm_sub_cpReconstruct3_sq {I J K R : ℕ} (T : Tensor3 I J K) (α : Fin R → ℝ)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    Matrix.frobeniusNorm (T - cpReconstruct3 α X Y Z) ^ 2 =
      ‖(cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (WithLp.toLp 2 α) - vec3 T‖ ^ 2 := by
  rw [transpose_cpDesignMatrix_toEuclideanLin, norm_sub_rev, ← vec3_sub, norm_vec3_eq]

end Vectorization

/-! ### 5. Exact third-order CP rank upper bound -/

section CPRankUpperBound

/-- Mode-1/2 fiber decomposition gives `Matrix.cpRank T ≤ I * J`. -/
theorem cpRank_le_mul_left_mid {I J K : ℕ} (T : Tensor3 I J K) : Matrix.cpRank T ≤ I * J := by
  refine Matrix.cpRank_le_of_isCPDecomp ((isCPDecomp_tensor3_iff T).mpr ⟨fun _ ↦ 1,
    Matrix.of fun i t ↦ if i = (finProdFinEquiv.symm t).1 then 1 else 0,
    Matrix.of fun j t ↦ if j = (finProdFinEquiv.symm t).2 then 1 else 0,
    Matrix.of fun k t ↦ T (idx3 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 k), ?_⟩)
  apply tensor3Equiv.symm.injective; ext i₀ j₀ k₀
  simp only [tensor3Equiv_symm_apply, cpReconstruct3_apply, idx3_zero, idx3_one, idx3_two,
    one_mul, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

/-- Mode-1/3 fiber decomposition gives `Matrix.cpRank T ≤ I * K`. -/
theorem cpRank_le_mul_left_right {I J K : ℕ} (T : Tensor3 I J K) : Matrix.cpRank T ≤ I * K := by
  refine Matrix.cpRank_le_of_isCPDecomp ((isCPDecomp_tensor3_iff T).mpr ⟨fun _ ↦ 1,
    Matrix.of fun i t ↦ if i = (finProdFinEquiv.symm t).1 then 1 else 0,
    Matrix.of fun j t ↦ T (idx3 (finProdFinEquiv.symm t).1 j (finProdFinEquiv.symm t).2),
    Matrix.of fun k t ↦ if k = (finProdFinEquiv.symm t).2 then 1 else 0, ?_⟩)
  apply tensor3Equiv.symm.injective; ext i₀ j₀ k₀
  simp only [tensor3Equiv_symm_apply, cpReconstruct3_apply, idx3_zero, idx3_one, idx3_two,
    one_mul, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hi.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

/-- Mode-2/3 fiber decomposition gives `Matrix.cpRank T ≤ J * K`. -/
theorem cpRank_le_mul_mid_right {I J K : ℕ} (T : Tensor3 I J K) : Matrix.cpRank T ≤ J * K := by
  refine Matrix.cpRank_le_of_isCPDecomp ((isCPDecomp_tensor3_iff T).mpr ⟨fun _ ↦ 1,
    Matrix.of fun i t ↦ T (idx3 i (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2),
    Matrix.of fun j t ↦ if j = (finProdFinEquiv.symm t).1 then 1 else 0,
    Matrix.of fun k t ↦ if k = (finProdFinEquiv.symm t).2 then 1 else 0, ?_⟩)
  apply tensor3Equiv.symm.injective; ext i₀ j₀ k₀
  simp only [tensor3Equiv_symm_apply, cpReconstruct3_apply, idx3_zero, idx3_one, idx3_two,
    one_mul, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hj.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

/-- **Exact third-order CP rank upper bound**: every `I × J × K` real tensor satisfies
`Matrix.cpRank T ≤ min (I * J) (min (I * K) (J * K))`. -/
theorem cpRank_le_min_mul {I J K : ℕ} (T : Tensor3 I J K) :
    Matrix.cpRank T ≤ min (I * J) (min (I * K) (J * K)) :=
  le_min (cpRank_le_mul_left_mid T)
    (le_min (cpRank_le_mul_left_right T) (cpRank_le_mul_mid_right T))

end CPRankUpperBound

/-! ### 6. Alternating Least-Squares (ALS) updates, monotone descent, and convergence -/

section ALS

/-- ALS mode-1 least-squares update `X* = T_{(1)} ((Z ⊙ Y)⁺)ᵀ`. -/
noncomputable def alsMode1Update {I J K R : ℕ} (T : Tensor3 I J K)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) : Matrix (Fin I) (Fin R) ℝ :=
  mat1 T * (khatriRao Z Y).pinvᵀ
/-- Definitional expansion of `TensorCP.alsMode1Update`. -/
theorem alsMode1Update_def {I J K R : ℕ} (T : Tensor3 I J K)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    alsMode1Update T Y Z = mat1 T * (khatriRao Z Y).pinvᵀ := (rfl)
@[simp, grind =] theorem alsMode1Update_apply {I J K R : ℕ} (T : Tensor3 I J K)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (i : Fin I) (r : Fin R) :
    alsMode1Update T Y Z i r = ∑ p : Fin K × Fin J, mat1 T i p * (khatriRao Z Y).pinv r p := by
  simp [alsMode1Update_def, Matrix.mul_apply]

/-- ALS mode-2 least-squares update `Y* = T_{(2)} ((Z ⊙ X)⁺)ᵀ`. -/
noncomputable def alsMode2Update {I J K R : ℕ} (T : Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) : Matrix (Fin J) (Fin R) ℝ :=
  mat2 T * (khatriRao Z X).pinvᵀ
/-- Definitional expansion of `TensorCP.alsMode2Update`. -/
theorem alsMode2Update_def {I J K R : ℕ} (T : Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    alsMode2Update T X Z = mat2 T * (khatriRao Z X).pinvᵀ := (rfl)
@[simp, grind =] theorem alsMode2Update_apply {I J K R : ℕ} (T : Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (j : Fin J) (r : Fin R) :
    alsMode2Update T X Z j r = ∑ p : Fin K × Fin I, mat2 T j p * (khatriRao Z X).pinv r p := by
  simp [alsMode2Update_def, Matrix.mul_apply]

/-- ALS mode-3 least-squares update `Z* = T_{(3)} ((Y ⊙ X)⁺)ᵀ`. -/
noncomputable def alsMode3Update {I J K R : ℕ} (T : Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) : Matrix (Fin K) (Fin R) ℝ :=
  mat3 T * (khatriRao Y X).pinvᵀ
/-- Definitional expansion of `TensorCP.alsMode3Update`. -/
theorem alsMode3Update_def {I J K R : ℕ} (T : Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) :
    alsMode3Update T X Y = mat3 T * (khatriRao Y X).pinvᵀ := (rfl)
@[simp, grind =] theorem alsMode3Update_apply {I J K R : ℕ} (T : Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (k : Fin K) (r : Fin R) :
    alsMode3Update T X Y k r = ∑ p : Fin J × Fin I, mat3 T k p * (khatriRao Y X).pinv r p := by
  simp [alsMode3Update_def, Matrix.mul_apply]

/-- One full Gauss–Seidel sweep of Alternating Least-Squares (Algorithm 1): sequentially updates
`X'`, then `Y'`, then `Z'`. -/
noncomputable def alsStep {I J K R : ℕ} (T : Tensor3 I J K)
    (factors : Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ) :
    Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ :=
  let X' := alsMode1Update T factors.2.1 factors.2.2
  let Y' := alsMode2Update T X' factors.2.2
  (X', Y', alsMode3Update T X' Y')
/-- Definitional expansion of `TensorCP.alsStep`. -/
theorem alsStep_def {I J K R : ℕ} (T : Tensor3 I J K)
    (factors : Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ) :
    alsStep T factors =
      let X' := alsMode1Update T factors.2.1 factors.2.2
      let Y' := alsMode2Update T X' factors.2.2
      (X', Y', alsMode3Update T X' Y') := (rfl)

/-- `n`-step iterate of Alternating Least-Squares starting from `init`. -/
noncomputable def alsIter {I J K R : ℕ} (T : Tensor3 I J K)
    (init : Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ) :
    ℕ → Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ
  | 0 => init
  | n + 1 => alsStep T (alsIter T init n)
@[simp, grind =] theorem alsIter_zero {I J K R : ℕ} (T : Tensor3 I J K)
    (init : Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ) :
    alsIter T init 0 = init := (rfl)
@[simp, grind =] theorem alsIter_succ {I J K R : ℕ} (T : Tensor3 I J K)
    (init : Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ)
    (n : ℕ) : alsIter T init (n + 1) = alsStep T (alsIter T init n) := (rfl)

private lemma sum_sq_sub_mul_pinv_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (M : Matrix m n ℝ) (B : Matrix n r ℝ) (X : Matrix m r ℝ) :
    (∑ i : m, ∑ p : n, (M - (M * B.pinvᵀ) * Bᵀ) i p ^ 2) ≤
      ∑ i : m, ∑ p : n, (M - X * Bᵀ) i p ^ 2 := by
  classical
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let b : EuclideanSpace ℝ n := WithLp.toLp 2 (M i)
  let x : EuclideanSpace ℝ r := WithLp.toLp 2 (X i)
  have hsol : ‖B.toEuclideanLin (B.pinv.toEuclideanLin b) - b‖ ^ 2 ≤
      ‖B.toEuclideanLin x - b‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Matrix.isLeastSquaresSol_pinv B b x) 2
  have hrow_opt : ∀ p : n,
      (B.toEuclideanLin (B.pinv.toEuclideanLin b) - b) p = ((M * B.pinvᵀ) * Bᵀ - M) i p := by
    intro p; simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, b, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hsum : (∑ j : r, B p j * ∑ q : n, B.pinv j q * M i q) =
        ∑ j : r, ∑ q : n, M i q * B.pinv j q * B p j := Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hsum2 : (∑ j : r, (∑ q : n, M i q * B.pinv j q) * B p j) =
        ∑ j : r, ∑ q : n, M i q * B.pinv j q * B p j :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    rw [hsum, ← hsum2]
  have hrow_x : ∀ p : n, (B.toEuclideanLin x - b) p = (X * Bᵀ - M) i p := fun p ↦ by
    simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, x, b, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact congrArg (· - M i p) (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsol
  have hlhs : (∑ p : n, ‖(B.toEuclideanLin (B.pinv.toEuclideanLin b) - b) p‖ ^ 2) =
      ∑ p : n, (M - (M * B.pinvᵀ) * Bᵀ) i p ^ 2 := Finset.sum_congr rfl fun p _ ↦ by
    rw [hrow_opt p, Real.norm_eq_abs, sq_abs]; simp only [Matrix.sub_apply]; ring
  have hrhs : (∑ p : n, ‖(B.toEuclideanLin x - b) p‖ ^ 2) =
      ∑ p : n, (M - X * Bᵀ) i p ^ 2 := Finset.sum_congr rfl fun p _ ↦ by
    rw [hrow_x p, Real.norm_eq_abs, sq_abs]; simp only [Matrix.sub_apply]; ring
  linarith

/-- Global optimality of the mode-1 ALS update: for every `X`, `alsMode1Update T Y Z` achieves a
Frobenius approximation error at most that of `X`. -/
theorem frobeniusNorm_alsMode1Update_le {I J K R : ℕ} (T : Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    Matrix.frobeniusNorm (T - cpReconstruct3 (fun _ ↦ 1) (alsMode1Update T Y Z) Y Z) ≤
      Matrix.frobeniusNorm (T - cpReconstruct3 (fun _ ↦ 1) X Y Z) := by
  refine (sq_le_sq₀ (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)).mp ?_
  rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, ← sum_sq_mat1, ← sum_sq_mat1,
    mat1_sub, mat1_sub, mat1_cpReconstruct3_ones, mat1_cpReconstruct3_ones, alsMode1Update_def]
  exact sum_sq_sub_mul_pinv_le (mat1 T) (khatriRao Z Y) X

/-- Global optimality of the mode-2 ALS update: for every `Y`, `alsMode2Update T X Z` achieves a
Frobenius approximation error at most that of `Y`. -/
theorem frobeniusNorm_alsMode2Update_le {I J K R : ℕ} (T : Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    Matrix.frobeniusNorm (T - cpReconstruct3 (fun _ ↦ 1) X (alsMode2Update T X Z) Z) ≤
      Matrix.frobeniusNorm (T - cpReconstruct3 (fun _ ↦ 1) X Y Z) := by
  refine (sq_le_sq₀ (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)).mp ?_
  rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, ← sum_sq_mat2, ← sum_sq_mat2,
    mat2_sub, mat2_sub, mat2_cpReconstruct3_ones, mat2_cpReconstruct3_ones, alsMode2Update_def]
  exact sum_sq_sub_mul_pinv_le (mat2 T) (khatriRao Z X) Y

/-- Global optimality of the mode-3 ALS update: for every `Z`, `alsMode3Update T X Y` achieves a
Frobenius approximation error at most that of `Z`. -/
theorem frobeniusNorm_alsMode3Update_le {I J K R : ℕ} (T : Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    Matrix.frobeniusNorm (T - cpReconstruct3 (fun _ ↦ 1) X Y (alsMode3Update T X Y)) ≤
      Matrix.frobeniusNorm (T - cpReconstruct3 (fun _ ↦ 1) X Y Z) := by
  refine (sq_le_sq₀ (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)).mp ?_
  rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, ← sum_sq_mat3, ← sum_sq_mat3,
    mat3_sub, mat3_sub, mat3_cpReconstruct3_ones, mat3_cpReconstruct3_ones, alsMode3Update_def]
  exact sum_sq_sub_mul_pinv_le (mat3 T) (khatriRao Y X) Z

/-- **Monotone error descent of a full ALS sweep**: `alsStep T` never increases the Frobenius
approximation error `‖T - cpReconstruct3 1 X Y Z‖_F`. -/
theorem frobeniusNorm_alsStep_le {I J K R : ℕ} (T : Tensor3 I J K)
    (factors : Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ) :
    Matrix.frobeniusNorm (T - cpReconstruct3 (fun _ ↦ 1)
      (alsStep T factors).1 (alsStep T factors).2.1 (alsStep T factors).2.2) ≤
      Matrix.frobeniusNorm (T - cpReconstruct3 (fun _ ↦ 1)
        factors.1 factors.2.1 factors.2.2) := by
  rcases factors with ⟨X, Y, Z⟩; dsimp only [alsStep]
  exact (frobeniusNorm_alsMode3Update_le T _ _ Z).trans
    ((frobeniusNorm_alsMode2Update_le T _ Y Z).trans (frobeniusNorm_alsMode1Update_le T X Y Z))

/-- The Frobenius approximation error sequence along `TensorCP.alsIter` is antitone. -/
theorem antitone_frobeniusNorm_alsIter {I J K R : ℕ} (T : Tensor3 I J K)
    (init : Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ) :
    Antitone fun n ↦ Matrix.frobeniusNorm
      (T - cpReconstruct3 (fun _ ↦ 1)
        (alsIter T init n).1 (alsIter T init n).2.1 (alsIter T init n).2.2) :=
  antitone_nat_of_succ_le fun n ↦ frobeniusNorm_alsStep_le T (alsIter T init n)

/-- **ALS objective convergence**: the Frobenius approximation error sequence along `alsIter`
converges to a nonnegative limit `L : ℝ`. -/
theorem tendsto_frobeniusNorm_alsIter {I J K R : ℕ} (T : Tensor3 I J K)
    (init : Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n ↦ Matrix.frobeniusNorm
        (T - cpReconstruct3 (fun _ ↦ 1)
          (alsIter T init n).1 (alsIter T init n).2.1 (alsIter T init n).2.2))
        atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun n ↦ Matrix.frobeniusNorm
    (T - cpReconstruct3 (fun _ ↦ 1)
      (alsIter T init n).1 (alsIter T init n).2.1 (alsIter T init n).2.2)
  have hbdd : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Matrix.frobeniusNorm_nonneg _⟩
  exact ⟨⨅ n, f n, le_ciInf fun _ ↦ Matrix.frobeniusNorm_nonneg _,
    tendsto_atTop_ciInf (antitone_frobeniusNorm_alsIter T init) hbdd⟩

end ALS

/-! ### 7. Concrete `2 × 2 × 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- The `2 × 2 × 2` real diagonal identity tensor equal to `1` when `(θ 0).1 = (θ 1).1 = (θ 2).1`
and `0` otherwise. -/
def idTensor3FinTwo : Tensor3 2 2 2 :=
  fun θ ↦ if (θ 0 : ℕ) = (θ 1 : ℕ) ∧ (θ 1 : ℕ) = (θ 2 : ℕ) then 1 else 0
/-- Definitional expansion of `TensorCP.idTensor3FinTwo`. -/
theorem idTensor3FinTwo_def :
    idTensor3FinTwo = fun θ : (d : Fin 3) → Fin (Dim3 2 2 2 d) ↦
      if (θ 0 : ℕ) = (θ 1 : ℕ) ∧ (θ 1 : ℕ) = (θ 2 : ℕ) then (1 : ℝ) else 0 := (rfl)
@[simp, grind =] theorem idTensor3FinTwo_apply (θ : (d : Fin 3) → Fin (Dim3 2 2 2 d)) :
    idTensor3FinTwo θ = if (θ 0 : ℕ) = (θ 1 : ℕ) ∧ (θ 1 : ℕ) = (θ 2 : ℕ) then 1 else 0 := (rfl)

private lemma idTensor3FinTwo_eq_cpReconstruct3 :
    idTensor3FinTwo = cpReconstruct3 (fun _ ↦ 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  apply (mat1LinearEquiv 2 2 2).injective; ext i ⟨k, j⟩
  rw [mat1LinearEquiv_apply, mat1LinearEquiv_apply, mat1_cpReconstruct3_ones]
  fin_cases i <;> fin_cases k <;> fin_cases j <;>
    simp [mat1_apply, idTensor3FinTwo_apply, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rank_mat1_idTensor3FinTwo : (mat1 idTensor3FinTwo).rank = 2 := by
  let S : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := Matrix.of fun p r ↦ if p = (r, r) then 1 else 0
  have hmul : mat1 idTensor3FinTwo * S = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i r; simp only [Matrix.mul_apply, mat1_apply, idTensor3FinTwo_apply, S, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases r <;> simp [Fin.sum_univ_two]
  have hge : 2 ≤ (mat1 idTensor3FinTwo).rank :=
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (mat1 idTensor3FinTwo * S).rank := congrArg Matrix.rank hmul.symm
      _ ≤ (mat1 idTensor3FinTwo).rank := Matrix.rank_mul_le_left _ _
  have hle : (mat1 idTensor3FinTwo).rank ≤ 2 := by
    simpa using (mat1 idTensor3FinTwo).rank_le_card_height
  omega

/-- Concrete `2 × 2 × 2` sharpness witness: `idTensor3FinTwo` has CP rank exactly `2`. -/
theorem cpRank_idTensor3FinTwo : Matrix.cpRank idTensor3FinTwo = 2 := by
  have hle : Matrix.cpRank idTensor3FinTwo ≤ 2 :=
    Matrix.cpRank_le_of_isCPDecomp
      (idTensor3FinTwo_eq_cpReconstruct3 ▸ isCPDecomp_cpReconstruct3 _ _ _ _)
  have hge : 2 ≤ Matrix.cpRank idTensor3FinTwo := by
    simpa [rank_mat1_idTensor3FinTwo] using rank_mat1_le_cpRank idTensor3FinTwo
  omega

/-- Sharpness against the upper bound `\hat{R} = \min\{IJ, IK, JK\}`:
`Matrix.cpRank idTensor3FinTwo = 2 < 4 = min (2 * 2) (min (2 * 2) (2 * 2))`. -/
theorem cpRank_idTensor3FinTwo_lt_bound :
    Matrix.cpRank idTensor3FinTwo < min (2 * 2) (min (2 * 2) (2 * 2)) := by
  rw [cpRank_idTensor3FinTwo]; norm_num

/-- Negative CP-rank witness: `idTensor3FinTwo` admits no length-`1` CP decomposition. -/
theorem not_isCPDecomp_idTensor3FinTwo_one : ¬ Matrix.IsCPDecomp idTensor3FinTwo 1 := fun h ↦ by
  have hle := Matrix.cpRank_le_of_isCPDecomp h; rw [cpRank_idTensor3FinTwo] at hle; omega

private lemma isMoorePenrose_pinv_helper {A : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ}
    {G : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ}
    (h1 : A * G * A = A) (h2 : G * A * G = G)
    (h3 : (A * G).IsHermitian) (h4 : (G * A).IsHermitian) : A.pinv = G :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ⟨h1, h2, h3, h4⟩)

private lemma pinv_khatriRao_witness_one :
    (khatriRao (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun j r : Fin 2 ↦ if j = 0 ∨ r = 1 then (1 : ℝ) else 0)).pinv =
      Matrix.of fun r (p : Fin 2 × Fin 2) ↦
        if r = 0 then (if p = (0, 0) then 1 else 0)
        else (if p.1 = 1 then (1 : ℝ) / 2 else 0) :=
  isMoorePenrose_pinv_helper
    (by ext ⟨k, j⟩ r; fin_cases k <;> fin_cases j <;> fin_cases r <;>
          simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num)
    (by ext r ⟨k, j⟩; fin_cases r <;> fin_cases k <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num)
    (Matrix.IsHermitian.ext fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ ↦ by
      fin_cases k₁ <;> fin_cases j₁ <;> fin_cases k₂ <;> fin_cases j₂ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])
    (Matrix.IsHermitian.ext fun r₁ r₂ ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;>
        simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two])

private lemma pinv_khatriRao_witness_two :
    (khatriRao (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun i r : Fin 2 ↦
        if i = 0 ∧ r = 0 then (1 : ℝ) else if i = 1 ∧ r = 1 then (1 : ℝ) / 2 else 0)).pinv =
      Matrix.of fun r (p : Fin 2 × Fin 2) ↦
        if r = 0 ∧ p = (0, 0) then 1 else if r = 1 ∧ p = (1, 1) then 2 else 0 :=
  isMoorePenrose_pinv_helper
    (by ext ⟨k, i⟩ r; fin_cases k <;> fin_cases i <;> fin_cases r <;>
          simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two])
    (by ext r ⟨k, i⟩; fin_cases r <;> fin_cases k <;> fin_cases i <;>
          simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two])
    (Matrix.IsHermitian.ext fun ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ ↦ by
      fin_cases k₁ <;> fin_cases i₁ <;> fin_cases k₂ <;> fin_cases i₂ <;> simp [Matrix.mul_apply])
    (Matrix.IsHermitian.ext fun r₁ r₂ ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type])

private lemma pinv_khatriRao_witness_three :
    (khatriRao
      (Matrix.of fun j r : Fin 2 ↦
        if j = 0 ∧ r = 0 then (1 : ℝ) else if j = 1 ∧ r = 1 then (2 : ℝ) else 0)
      (Matrix.of fun i r : Fin 2 ↦
        if i = 0 ∧ r = 0 then (1 : ℝ) else if i = 1 ∧ r = 1 then (1 : ℝ) / 2 else 0)).pinv =
      Matrix.of fun r (p : Fin 2 × Fin 2) ↦
        if r = 0 ∧ p = (0, 0) then 1 else if r = 1 ∧ p = (1, 1) then 1 else 0 :=
  isMoorePenrose_pinv_helper
    (by ext ⟨j, i⟩ r; fin_cases j <;> fin_cases i <;> fin_cases r <;>
          simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two])
    (by ext r ⟨j, i⟩; fin_cases r <;> fin_cases j <;> fin_cases i <;>
          simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two])
    (Matrix.IsHermitian.ext fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ ↦ by
      fin_cases j₁ <;> fin_cases i₁ <;> fin_cases j₂ <;> fin_cases i₂ <;> simp [Matrix.mul_apply])
    (Matrix.IsHermitian.ext fun r₁ r₂ ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type])

/-- Concrete `2 × 2 × 2` non-vacuity and strict-descent witness for ALS: starting from a perturbed
non-diagonal initialization `(1, Y₀, 1)`, one mode-1 update strictly decreases the Frobenius error
from `1` to `√(1 / 2)` and one full `alsStep` strictly decreases the error to `0`. -/
theorem alsStep_idTensor3FinTwo_strict_descent :
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j r ↦ if j = 0 ∨ r = 1 then 1 else 0
    let Z₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X₁ := alsMode1Update idTensor3FinTwo Y₀ Z₀
    let S₁ := alsStep idTensor3FinTwo (X₀, Y₀, Z₀)
    Matrix.frobeniusNorm (idTensor3FinTwo - cpReconstruct3 (fun _ ↦ 1) X₀ Y₀ Z₀) = 1 ∧
      Matrix.frobeniusNorm (idTensor3FinTwo - cpReconstruct3 (fun _ ↦ 1) X₁ Y₀ Z₀) < 1 ∧
      Matrix.frobeniusNorm
        (idTensor3FinTwo - cpReconstruct3 (fun _ ↦ 1) S₁.1 S₁.2.1 S₁.2.2) = 0 := by
  intro X₀ Y₀ Z₀ X₁ S₁
  have hX₁ : X₁ = Matrix.of fun i r : Fin 2 ↦
      if i = 0 ∧ r = 0 then (1 : ℝ) else if i = 1 ∧ r = 1 then (1 : ℝ) / 2 else 0 := by
    ext i r; dsimp only [X₁]; rw [alsMode1Update_apply]; simp only [Y₀, Z₀]
    rw [pinv_khatriRao_witness_one]
    fin_cases i <;> fin_cases r <;>
      simp [mat1_apply, idTensor3FinTwo_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hY₁ : alsMode2Update idTensor3FinTwo X₁ Z₀ = Matrix.of fun j r : Fin 2 ↦
      if j = 0 ∧ r = 0 then (1 : ℝ) else if j = 1 ∧ r = 1 then (2 : ℝ) else 0 := by
    ext j r; rw [alsMode2Update_apply, hX₁]; simp only [Z₀]; rw [pinv_khatriRao_witness_two]
    fin_cases j <;> fin_cases r <;> simp [mat2_apply, idTensor3FinTwo_apply]
  have hZ₁ : alsMode3Update idTensor3FinTwo X₁ (alsMode2Update idTensor3FinTwo X₁ Z₀) = 1 := by
    ext k r; rw [alsMode3Update_apply, hY₁, hX₁, pinv_khatriRao_witness_three]
    fin_cases k <;> fin_cases r <;> simp [mat3_apply, idTensor3FinTwo_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.frobeniusNorm_def, ← sum_sq_mat1, mat1_sub, mat1_cpReconstruct3_ones]
    have hsum : (∑ i : Fin 2, ∑ p : Fin 2 × Fin 2,
        (mat1 idTensor3FinTwo - X₀ * (khatriRao Z₀ Y₀)ᵀ) i p ^ 2) = 1 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply, mat1_apply,
        idTensor3FinTwo_apply, idx3_zero, idx3_one, idx3_two, Matrix.mul_apply,
        Matrix.transpose_apply, khatriRao_apply, X₀, Y₀, Z₀, Matrix.one_apply, Matrix.of_apply]
      norm_num
    rw [hsum, Real.sqrt_one]
  · rw [Matrix.frobeniusNorm_def, ← sum_sq_mat1, mat1_sub, mat1_cpReconstruct3_ones]
    have hsum : (∑ i : Fin 2, ∑ p : Fin 2 × Fin 2,
        (mat1 idTensor3FinTwo - X₁ * (khatriRao Z₀ Y₀)ᵀ) i p ^ 2) = 1 / 2 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply, mat1_apply,
        idTensor3FinTwo_apply, idx3_zero, idx3_one, idx3_two, Matrix.mul_apply,
        Matrix.transpose_apply, khatriRao_apply, hX₁, Y₀, Z₀, Matrix.one_apply, Matrix.of_apply]
      norm_num
    rw [hsum, Real.sqrt_lt' one_pos]; norm_num
  · rw [Matrix.frobeniusNorm_eq_zero, sub_eq_zero]
    have hS1 : S₁.1 = X₁ := rfl
    have hS2 : S₁.2.1 = alsMode2Update idTensor3FinTwo X₁ Z₀ := rfl
    have hS3 : S₁.2.2 = alsMode3Update idTensor3FinTwo X₁
      (alsMode2Update idTensor3FinTwo X₁ Z₀) := rfl
    rw [hS1, hS2, hS3, hZ₁, hY₁, hX₁]
    apply (mat1LinearEquiv 2 2 2).injective; ext i ⟨k, j⟩
    rw [mat1LinearEquiv_apply, mat1LinearEquiv_apply, mat1_cpReconstruct3_ones]
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [mat1_apply, idTensor3FinTwo_apply, Matrix.mul_apply]

/-- Concrete `2 × 2 × 2` non-identity verification of the three mode matricization identities
`mat1_cpReconstruct3`, `mat2_cpReconstruct3`, and `mat3_cpReconstruct3`. -/
theorem mat123_cpReconstruct3_fin_two_witness :
    let α : Fin 2 → ℝ := ![2, 3]
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i r ↦ (i.1 : ℝ) + 2 * (r.1 : ℝ) + 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j r ↦ if j = 0 ∨ r = 1 then 1 else -1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k r ↦ (k.1 : ℝ) - (r.1 : ℝ) + 1
    mat1 (cpReconstruct3 α X Y Z) = X * Matrix.diagonal α * (khatriRao Z Y)ᵀ ∧
      mat2 (cpReconstruct3 α X Y Z) = Y * Matrix.diagonal α * (khatriRao Z X)ᵀ ∧
      mat3 (cpReconstruct3 α X Y Z) = Z * Matrix.diagonal α * (khatriRao Y X)ᵀ :=
  ⟨mat1_cpReconstruct3 _ _ _ _, mat2_cpReconstruct3 _ _ _ _, mat3_cpReconstruct3 _ _ _ _⟩

end Witnesses

end Papers.arxiv_2605_21885.TensorCP
