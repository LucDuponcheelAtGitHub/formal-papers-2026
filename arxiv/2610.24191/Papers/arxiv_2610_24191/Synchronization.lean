module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2610_24191.Basic

/-!
# Orthogonal Group Synchronization Reformulation of Orbit-Space Fréchet Means

This file formalizes block matrix extraction, Frobenius inner products, and the orthogonal
group-synchronization reformulations from Section 4 (`Relaxations.tex`) of Mixon, Needham, and
Willey, *Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under
standard Lean axioms:

* Block matrix extraction `blockExtract`, stacked sample Gram matrix `stackedDataGram`, explicit
  Frobenius inner product `frobInner`, and the all-ones block identity `allOnesBlockId`.
* Rewriting orbit-space Fréchet means as solutions to the orthogonal synchronization block program
  `syncBlockObjective` for compact and finite subgroups $G \le O(d)$.
* Matrix-sample extension $X_i \in \mathbb{R}^{d \times p}$ (`syncMatrixBlockObjective`) with
  left action of $G \le O(d)$, and the pairwise group synchronization Frobenius norm expansion.

## Main declarations

* `blockExtract`, `stackedDataVec`, `stackedDataGram`, `frobInner`, `allOnesBlockId`
* `syncBlockObjective`, `isFrechetMeanMetric_orthMatSubgroup_iff`,
  `isFrechetMeanMetric_of_max_syncBlockObjective`,
  `isFrechetMeanMetric_orthMatSubgroup_iff_of_finite`,
  `isFrechetMeanMetric_of_max_syncBlockObjective_of_finite`
* `matSampleToMatrix`, `orthMatLeftLIE`, `orthMatLeftSubgroup`, `syncMatrixBlockObjective`,
  `isFrechetMeanMetric_orthMatLeftSubgroup_iff`, `sum_frobInner_sub_orthMat_mul_transpose`

## Source correspondence

* `\label{theorem:rewriting}`, `\label{eqn:block}` and matrix-sample extension
  (`Relaxations.tex`): `syncBlockObjective`, `isFrechetMeanMetric_orthMatSubgroup_iff`,
  `isFrechetMeanMetric_of_max_syncBlockObjective`, `syncMatrixBlockObjective`,
  `isFrechetMeanMetric_orthMatLeftSubgroup_iff`.
* `\label{eqn:synch}` (`Relaxations.tex`): `sum_frobInner_sub_orthMat_mul_transpose`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Kronecker InnerProductSpace Topology

/-! ## Block Matrix and Frobenius Inner Product Conventions on `Fin n × Fin d` -/

/-- Extract the $(i, j)$-th $d \times d$ block $Y_{[i,j]}$ of an $nd \times nd$ matrix indexed by
`Fin n × Fin d`. -/
def blockExtract {n d : ℕ} (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (i j : Fin n) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ Y (i, a) (j, b)

theorem blockExtract_def {n d : ℕ} (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    blockExtract Y = fun i j ↦ Matrix.of fun a b ↦ Y (i, a) (j, b) := by rfl

@[simp, grind =]
theorem blockExtract_apply {n d : ℕ} (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (i j : Fin n) (a b : Fin d) :
    blockExtract Y i j a b = Y (i, a) (j, b) := by rfl

theorem blockMatrix_ext {n d : ℕ} {X Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (h : ∀ i j : Fin n, blockExtract X i j = blockExtract Y i j) : X = Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrFun (congrFun (h i j) a) b

@[simp]
theorem blockExtract_zero {n d : ℕ} (i j : Fin n) :
    blockExtract (0 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) i j = 0 := by
  ext a b; rfl

@[simp]
theorem blockExtract_add {n d : ℕ} (X Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (i j : Fin n) :
    blockExtract (X + Y) i j = blockExtract X i j + blockExtract Y i j := by
  ext a b; rfl

@[simp]
theorem blockExtract_sub {n d : ℕ} (X Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (i j : Fin n) :
    blockExtract (X - Y) i j = blockExtract X i j - blockExtract Y i j := by
  ext a b; rfl

@[simp]
theorem blockExtract_neg {n d : ℕ} (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (i j : Fin n) :
    blockExtract (-Y) i j = -blockExtract Y i j := by
  ext a b; rfl

@[simp]
theorem blockExtract_smul {n d : ℕ} (c : ℝ) (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (i j : Fin n) :
    blockExtract (c • Y) i j = c • blockExtract Y i j := by
  ext a b; rfl

theorem blockExtract_sum {ι : Type*} {n d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (i j : Fin n) :
    blockExtract (∑ u ∈ s, f u) i j = ∑ u ∈ s, blockExtract (f u) i j := by
  ext a b
  simp [Matrix.sum_apply]

@[simp]
theorem blockExtract_transpose {n d : ℕ} (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (i j : Fin n) :
    blockExtract Yᵀ i j = (blockExtract Y j i)ᵀ := by
  ext a b; rfl

theorem blockExtract_symm_of_isSymm {n d : ℕ} {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (hY : Y.IsSymm) (i j : Fin n) :
    blockExtract Y j i = (blockExtract Y i j)ᵀ := by
  rw [← blockExtract_transpose, hY.eq]

@[simp]
theorem blockExtract_one_self {n d : ℕ} (i : Fin n) :
    blockExtract (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) i i = 1 := by
  ext a b
  simp [Matrix.one_apply]

theorem blockExtract_one_of_ne {n d : ℕ} {i j : Fin n} (hij : i ≠ j) :
    blockExtract (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) i j = 0 := by
  ext a b
  simp [hij]

@[simp]
theorem blockExtract_kronecker {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin n) :
    blockExtract (A ⊗ₖ B) i j = A i j • B := by
  ext a b
  simp [Matrix.kroneckerMap_apply]

theorem trace_eq_sum_blockExtract_trace {n d : ℕ}
    (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    Y.trace = ∑ i : Fin n, (blockExtract Y i i).trace := by
  simp only [Matrix.trace, Matrix.diag, blockExtract_apply]
  exact Fintype.sum_prod_type _

/-- Stacked sample vector $[x_1; \dots; x_n] \in \mathbb{R}^{n d}$ indexed by `Fin n × Fin d`. -/
def stackedDataVec {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n × Fin d → ℝ :=
  fun p ↦ (x p.1).ofLp p.2

theorem stackedDataVec_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    stackedDataVec x = fun p ↦ (x p.1).ofLp p.2 := by rfl

@[simp, grind =]
theorem stackedDataVec_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p : Fin n × Fin d) :
    stackedDataVec x p = (x p.1).ofLp p.2 := by rfl

/-- Rank-one outer-product Gram matrix $x x^\top \in \mathbb{R}^{n d \times n d}$ of the stacked
data vector, whose $(i, j)$ block is $x_i x_j^\top$. -/
def stackedDataGram {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.vecMulVec (stackedDataVec x) (stackedDataVec x)

theorem stackedDataGram_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    stackedDataGram x = Matrix.vecMulVec (stackedDataVec x) (stackedDataVec x) := by rfl

@[simp, grind =]
theorem stackedDataGram_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p q : Fin n × Fin d) :
    stackedDataGram x p q = (x p.1).ofLp p.2 * (x q.1).ofLp q.2 := by rfl

@[simp]
theorem blockExtract_stackedDataGram {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) :
    blockExtract (stackedDataGram x) i j = Matrix.vecMulVec (x i).ofLp (x j).ofLp := by
  ext a b; rfl

theorem isSymm_stackedDataGram {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (stackedDataGram x).IsSymm := by
  ext p q
  simp [mul_comm]

theorem posSemidef_stackedDataGram {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (stackedDataGram x).PosSemidef := by
  let R : Matrix (Fin 1) (Fin n × Fin d) ℝ := Matrix.of fun _ p ↦ stackedDataVec x p
  have hRR : Rᴴ * R = stackedDataGram x := by
    ext p q
    simp [R, Matrix.mul_apply, stackedDataGram_apply]
  exact hRR ▸ Matrix.posSemidef_conjTranspose_mul_self R

theorem trace_stackedDataGram {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (stackedDataGram x).trace = ∑ i : Fin n, ‖x i‖ ^ 2 := by
  rw [trace_eq_sum_blockExtract_trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockExtract_stackedDataGram, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, sq]

/-- Frobenius inner product $\langle A, B \rangle_F = \mathrm{Tr}(A^\top B)$ on real matrices. -/
def frobInner {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) : ℝ :=
  (Aᵀ * B).trace

theorem frobInner_def {ι κ : Type*} [Fintype ι] [Fintype κ] :
    frobInner (ι := ι) (κ := κ) = fun A B : Matrix ι κ ℝ ↦ (Aᵀ * B).trace := by rfl

@[simp, grind =]
theorem frobInner_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner A B = (Aᵀ * B).trace := by rfl

theorem frobInner_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner A B = ∑ r : ι, ∑ c : κ, A r c * B r c := by
  simp only [frobInner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobInner_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

theorem frobInner_zero_left {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) :
    frobInner 0 B = 0 := by simp

theorem frobInner_zero_right {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobInner A 0 = 0 := by simp

theorem frobInner_add_left {ι κ : Type*} [Fintype ι] [Fintype κ] (A₁ A₂ B : Matrix ι κ ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp [Matrix.add_mul]

theorem frobInner_add_right {ι κ : Type*} [Fintype ι] [Fintype κ] (A B₁ B₂ : Matrix ι κ ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp [Matrix.mul_add]

theorem frobInner_sub_left {ι κ : Type*} [Fintype ι] [Fintype κ] (A₁ A₂ B : Matrix ι κ ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp [Matrix.sub_mul]

theorem frobInner_sub_right {ι κ : Type*} [Fintype ι] [Fintype κ] (A B₁ B₂ : Matrix ι κ ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp [Matrix.mul_sub]

theorem frobInner_neg_left {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner (-A) B = -frobInner A B := by simp

theorem frobInner_neg_right {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner A (-B) = -frobInner A B := by simp

theorem frobInner_smul_left {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ) (A B : Matrix ι κ ℝ) :
    frobInner (c • A) B = c * frobInner A B := by simp

theorem frobInner_smul_right {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ) (A B : Matrix ι κ ℝ) :
    frobInner A (c • B) = c * frobInner A B := by simp

theorem frobInner_sum_left {α ι κ : Type*} [Fintype ι] [Fintype κ] (s : Finset α)
    (f : α → Matrix ι κ ℝ) (B : Matrix ι κ ℝ) :
    frobInner (∑ a ∈ s, f a) B = ∑ a ∈ s, frobInner (f a) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, frobInner_add_left, ih, Finset.sum_insert ha]

theorem frobInner_sum_right {α ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (s : Finset α) (f : α → Matrix ι κ ℝ) :
    frobInner A (∑ a ∈ s, f a) = ∑ a ∈ s, frobInner A (f a) := by
  rw [frobInner_comm, frobInner_sum_left]
  exact Finset.sum_congr rfl fun a _ ↦ frobInner_comm _ _

theorem frobInner_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner Aᵀ Bᵀ = frobInner A B := by
  simp only [frobInner_eq_sum, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobInner_one_left {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    frobInner 1 A = A.trace := by simp

theorem frobInner_one_right {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    frobInner A 1 = A.trace := by
  rw [frobInner_comm, frobInner_one_left]

theorem frobInner_self_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem frobInner_kronecker {ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι₁] [Fintype κ₁] [Fintype ι₂]
    [Fintype κ₂] (A C : Matrix ι₁ κ₁ ℝ) (B D : Matrix ι₂ κ₂ ℝ) :
    frobInner (A ⊗ₖ B) (C ⊗ₖ D) = frobInner A C * frobInner B D := by
  simp only [frobInner_eq_sum, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]
  calc ∑ i₂ : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂, A i₁ k₁ * B i₂ k₂ * (C i₁ k₁ * D i₂ k₂)
      = ∑ k₁ : κ₁, ∑ i₂ : ι₂, ∑ k₂ : κ₂, (A i₁ k₁ * C i₁ k₁) * (B i₂ k₂ * D i₂ k₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
          Finset.sum_congr rfl fun k₂ _ ↦ by ring
    _ = ∑ k₁ : κ₁, A i₁ k₁ * C i₁ k₁ * ∑ i₂ : ι₂, ∑ k₂ : κ₂, B i₂ k₂ * D i₂ k₂ := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        simp_rw [← Finset.mul_sum]
    _ = (∑ x : κ₁, A i₁ x * C i₁ x) * ∑ i₂ : ι₂, ∑ k₂ : κ₂, B i₂ k₂ * D i₂ k₂ := by
        rw [← Finset.sum_mul]
    _ = ∑ i₂ : ι₂, (∑ x : κ₁, A i₁ x * C i₁ x) * ∑ k₂ : κ₂, B i₂ k₂ * D i₂ k₂ := by
        rw [Finset.mul_sum]

/-- Blockwise decomposition of the Frobenius inner product on `Fin n × Fin d`. -/
theorem frobInner_eq_sum_blockExtract {n d : ℕ}
    (M Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    frobInner M Y =
      ∑ i : Fin n, ∑ j : Fin n, frobInner (blockExtract M i j) (blockExtract Y i j) := by
  simp only [frobInner_eq_sum, Fintype.sum_prod_type, blockExtract_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_comm

/-- Nonnegativity of the Frobenius inner product of two positive semidefinite matrices. -/
theorem frobInner_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ frobInner A B := by
  classical
  have hsymm : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  rw [frobInner_apply, hsymm]
  have hspec := hA.isHermitian.spectral_theorem
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let ev : ι → ℝ := hA.isHermitian.eigenvalues
  have hev : ∀ i : ι, 0 ≤ ev i := hA.eigenvalues_nonneg
  have hA_eq : A = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
  have htr : (A * B).trace = (Matrix.diagonal ev * (Uᵀ * B * U)).trace := by
    rw [hA_eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp [Matrix.mul_assoc]
  have hBconj : (Uᵀ * B * U).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hB.mul_mul_conjTranspose_same Uᵀ
  have hdiag : (Matrix.diagonal ev * (Uᵀ * B * U)).trace =
      ∑ i : ι, ev i * (Uᵀ * B * U) i i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [htr, hdiag]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev i) ?_
  have hquad := hBconj.re_dotProduct_nonneg (Pi.single i (1 : ℝ))
  simpa [Matrix.mulVec, dotProduct, star_trivial, Pi.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ] using hquad

theorem frobInner_vecMulVec_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    frobInner M (Matrix.vecMulVec u.ofLp v.ofLp) =
      ⟪u, WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℝ := by
  rw [frobInner_eq_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, RCLike.conj_to_real, Matrix.mulVec,
    dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

theorem frobInner_vecMulVec_left {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (M : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (Matrix.vecMulVec u.ofLp v.ofLp) M =
      ⟪u, WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℝ := by
  rw [frobInner_comm, frobInner_vecMulVec_right]

/-- The all-ones block identity $\mathbf{1}_n \mathbf{1}_n^\top \otimes I_d$, whose every
$d \times d$ block is the identity matrix $I_d$. -/
def allOnesBlockId (n d : ℕ) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  (Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem allOnesBlockId_def (n d : ℕ) :
    allOnesBlockId n d =
      (Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

@[simp]
theorem blockExtract_allOnesBlockId (n d : ℕ) (i j : Fin n) :
    blockExtract (allOnesBlockId n d) i j = 1 := by
  simp [allOnesBlockId_def]

theorem isSymm_allOnesBlockId (n d : ℕ) : (allOnesBlockId n d).IsSymm := by
  apply blockMatrix_ext
  intro i j
  simp

/-! ## Rewriting Fréchet Means as Orthogonal Synchronization Programs -/

/-- Block synchronization objective $\sum_{i, j=1}^n \langle x_i x_j^\top, g_i^\top g_j \rangle_F$
for tuple candidates $g_1, \dots, g_n \in \mathbb{R}^{d \times d}$. -/
def syncBlockObjective {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (g : Fin n → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    frobInner (Matrix.vecMulVec (x i).ofLp (x j).ofLp) ((g i)ᵀ * g j)

theorem syncBlockObjective_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    syncBlockObjective x = fun g ↦ ∑ i : Fin n, ∑ j : Fin n,
      frobInner (Matrix.vecMulVec (x i).ofLp (x j).ofLp) ((g i)ᵀ * g j) := by rfl

@[simp, grind =]
theorem syncBlockObjective_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (g : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    syncBlockObjective x g = ∑ i : Fin n, ∑ j : Fin n,
      frobInner (Matrix.vecMulVec (x i).ofLp (x j).ofLp) ((g i)ᵀ * g j) := by rfl

private theorem frobInner_vecMulVec_transpose_mul {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (Matrix.vecMulVec u.ofLp v.ofLp) (Aᵀ * B) =
      ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), WithLp.toLp 2 (B *ᵥ v.ofLp)⟫_ℝ := by
  rw [frobInner_vecMulVec_left, ← Matrix.mulVec_mulVec, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.mulVec, dotProduct]
  calc ∑ a : Fin d, (∑ b : Fin d, Aᵀ a b * ∑ c : Fin d, B b c * v.ofLp c) * u.ofLp a
      = ∑ a : Fin d, ∑ b : Fin d, A b a * (∑ c : Fin d, B b c * v.ofLp c) * u.ofLp a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        rfl
    _ = ∑ b : Fin d, ∑ a : Fin d, (∑ c : Fin d, B b c * v.ofLp c) * (A b a * u.ofLp a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ b : Fin d, (∑ c : Fin d, B b c * v.ofLp c) * ∑ a : Fin d, A b a * u.ofLp a := by
        refine Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm

/-- For orthogonal matrices $g_1, \dots, g_n \in O(d)$, the block synchronization objective equals
the double sum of Euclidean inner products $\sum_{i, j} \langle g_i x_i, g_j x_j \rangle$. -/
theorem syncBlockObjective_eq_sum_inner {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (g : Fin n → Matrix.orthogonalGroup (Fin d) ℝ) :
    syncBlockObjective x (fun i ↦ (g i).1) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪orthMatToLIE (g i) (x i), orthMatToLIE (g j) (x j)⟫_ℝ := by
  rw [syncBlockObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobInner_vecMulVec_transpose_mul, orthMatToLIE_apply, orthMatToLIE_apply]

/-- For orthogonal matrices $g_1, \dots, g_n \in O(d)$, the block synchronization objective equals
$\|\sum_{i=1}^n g_i x_i\|^2$. -/
theorem syncBlockObjective_eq_norm_sum_sq {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (g : Fin n → Matrix.orthogonalGroup (Fin d) ℝ) :
    syncBlockObjective x (fun i ↦ (g i).1) =
      ‖∑ i : Fin n, orthMatToLIE (g i) (x i)‖ ^ 2 := by
  rw [syncBlockObjective_eq_sum_inner, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ (inner_sum _ _ _).symm

/-- Pairwise squared-distance expansion around `syncBlockObjective` for orthogonal orbit
representatives. -/
theorem sum_norm_sub_orthMatToLIE_sq {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (g : Fin n → Matrix.orthogonalGroup (Fin d) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, ‖orthMatToLIE (g i) (x i) - orthMatToLIE (g j) (x j)‖ ^ 2 =
      2 * (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) -
        2 * syncBlockObjective x (fun i ↦ (g i).1) := by
  have hterm : ∀ i j : Fin n,
      ‖orthMatToLIE (g i) (x i) - orthMatToLIE (g j) (x j)‖ ^ 2 =
        ‖x i‖ ^ 2 + ‖x j‖ ^ 2 -
          2 * ⟪orthMatToLIE (g i) (x i), orthMatToLIE (g j) (x j)⟫_ℝ := fun i j ↦ by
    rw [@norm_sub_sq_real (EuclideanSpace ℝ (Fin d)), LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← syncBlockObjective_eq_sum_inner]
  ring

private theorem isFrechetMeanMetric_sync_aux
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (ρ : Matrix.orthogonalGroup (Fin d) ℝ →* (V ≃ₗᵢ[ℝ] V))
    (H : Subgroup (V ≃ₗᵢ[ℝ] V)) (hHG : H = G.map ρ)
    (hAtt : ∀ (m v : V), ∃ g ∈ G, ‖m - ρ g v‖ = orbitDist H m v)
    (x : Fin n → V) (obj : (Fin n → Matrix (Fin d) (Fin d) ℝ) → ℝ)
    (hObj : ∀ g : Fin n → Matrix.orthogonalGroup (Fin d) ℝ,
      obj (fun i ↦ (g i).1) = ∑ i : Fin n, ∑ j : Fin n, ⟪ρ (g i) (x i), ρ (g j) (x j)⟫_ℝ)
    (hn : 0 < n) (q : OrbitSpace H V) :
    IsFrechetMeanMetric (fun i ↦ orbitMk H (x i)) q ↔
      ∃ g : Fin n → G,
        (∀ h : Fin n → G,
          obj (fun i ↦ (h i).1.1) ≤ obj (fun i ↦ (g i).1.1)) ∧
        q = orbitMk H (euclideanMean fun i ↦ ρ (g i).1 (x i)) := by
  subst hHG
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hmean : ∀ g : Fin n → Matrix.orthogonalGroup (Fin d) ℝ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ρ (g i) (x i) - euclideanMean (fun j ↦ ρ (g j) (x j))‖ ^ 2 =
        (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) - ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (g i).1) := by
    intro g
    have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖ρ (g i) (x i) - ρ (g j) (x j)‖ ^ 2 =
        2 * (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) - 2 * obj (fun i ↦ (g i).1) := by
      have hterm : ∀ i j : Fin n, ‖ρ (g i) (x i) - ρ (g j) (x j)‖ ^ 2 =
          ‖x i‖ ^ 2 + ‖x j‖ ^ 2 - 2 * ⟪ρ (g i) (x i), ρ (g j) (x j)⟫_ℝ := fun i j ↦ by
        rw [@norm_sub_sq_real V, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        ← hObj g]
      ring
    rw [← symmetrized_mean_sq_norm_sub hn, hsum]; field_simp
  have hupper : ∀ h : Fin n → G,
      frechetFunctional (G.map ρ) x (euclideanMean fun i ↦ ρ (h i).1 (x i)) ≤
        (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) - ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (h i).1.1) := by
    intro h; rw [← hmean (fun i ↦ (h i).1), frechetFunctional_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [← orbitDist_sq, norm_sub_rev]
    exact pow_le_pow_left₀ (orbitDist_nonneg _ _ _)
      (orbitDist_le_norm_sub_smul (G.map ρ) _ (x i)
        ⟨ρ (h i).1, Subgroup.mem_map.mpr ⟨(h i).1, (h i).2, rfl⟩⟩) 2
  have hatt : ∀ m : V, ∃ gm : Fin n → G,
      frechetFunctional (G.map ρ) x m =
        ‖m - euclideanMean (fun i ↦ ρ (gm i).1 (x i))‖ ^ 2 +
          ((n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) - ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (gm i).1.1)) := by
    intro m
    have hex : ∀ i : Fin n, ∃ g : G, ‖m - ρ g.1 (x i)‖ = orbitDist (G.map ρ) m (x i) := fun i ↦ by
      obtain ⟨g, hgG, hg⟩ := hAtt m (x i); exact ⟨⟨g, hgG⟩, hg⟩
    choose gm hgm using hex; refine ⟨gm, ?_⟩; rw [frechetFunctional_apply]
    have hsum : ∑ i : Fin n, (⨅ g : G.map ρ, ‖m - (g : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2) =
        ∑ i : Fin n, ‖m - ρ (gm i).1 (x i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← orbitDist_sq, hgm i]
    rw [hsum, mean_sq_norm_sub_eq hn (fun i ↦ ρ (gm i).1 (x i)) m, hmean (fun i ↦ (gm i).1)]
  constructor
  · intro hq
    obtain ⟨m, rfl⟩ := orbitMk_surjective (G.map ρ) q
    rw [isFrechetMeanMetric_orbitMk_iff] at hq; obtain ⟨gm, hgm⟩ := hatt m
    have hle : ∀ h : Fin n → G,
        ‖m - euclideanMean (fun i ↦ ρ (gm i).1 (x i))‖ ^ 2 +
          ((n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) - ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (gm i).1.1)) ≤
          (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) - ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (h i).1.1) :=
      fun h ↦ hgm ▸ (hq _).trans (hupper h)
    have hself := hle gm
    have hnorm0 : ‖m - euclideanMean (fun i ↦ ρ (gm i).1 (x i))‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hmeq : m = euclideanMean (fun i ↦ ρ (gm i).1 (x i)) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    refine ⟨gm, fun h ↦ ?_, congrArg (orbitMk (G.map ρ)) hmeq⟩
    have hh := hle h; rw [hnorm0, zero_add] at hh
    exact le_of_mul_le_mul_left (by linarith : ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (h i).1.1) ≤
      ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (gm i).1.1)) (inv_pos.mpr hn2)
  · rintro ⟨g, hgmax, rfl⟩
    rw [isFrechetMeanMetric_orbitMk_iff]; intro m; obtain ⟨gm, hgm⟩ := hatt m
    have hinv : ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (gm i).1.1) ≤
        ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (g i).1.1) :=
      mul_le_mul_of_nonneg_left (hgmax gm) (inv_nonneg.mpr hn2.le)
    calc frechetFunctional (G.map ρ) x (euclideanMean fun i ↦ ρ (g i).1 (x i))
        ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) -
            ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (g i).1.1) := hupper g
      _ ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) -
            ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (gm i).1.1) := by linarith
      _ ≤ ‖m - euclideanMean (fun i ↦ ρ (gm i).1 (x i))‖ ^ 2 +
            ((n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) -
              ((n : ℝ) ^ 2)⁻¹ * obj (fun i ↦ (gm i).1.1)) := by
          linarith [sq_nonneg ‖m - euclideanMean (fun i ↦ ρ (gm i).1 (x i))‖]
      _ = frechetFunctional (G.map ρ) x m := hgm.symm

/-- Characterization of orbit-space Fréchet means for any compact matrix subgroup $G \le O(d)$: a
point in $\mathbb{R}^d / G$ is a Fréchet mean of $[x_1], \dots, [x_n]$ ($n > 0$) if and only if it
is the orbit of $\frac{1}{n} \sum_{i=1}^n g_i x_i$ for a tuple $(g_1, \dots, g_n) \in G^n$
maximizing `syncBlockObjective`. -/
theorem isFrechetMeanMetric_orthMatSubgroup_iff {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (q : OrbitSpace (orthMatSubgroup G) (EuclideanSpace ℝ (Fin d))) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i)) q ↔
      ∃ g : Fin n → G,
        (∀ h : Fin n → G,
          syncBlockObjective x (fun i ↦ (h i).1.1) ≤
            syncBlockObjective x (fun i ↦ (g i).1.1)) ∧
        q = orbitMk (orthMatSubgroup G)
          (euclideanMean fun i ↦ orthMatToLIE (g i).1 (x i)) :=
  isFrechetMeanMetric_sync_aux orthMatToLIE (orthMatSubgroup G) (orthMatSubgroup_def G)
    (exists_orthMat_orbitDist_eq hG) x (syncBlockObjective x)
    (syncBlockObjective_eq_sum_inner x) hn q

/-- Direct sufficiency direction (holding for all $n \in \mathbb{N}$): any maximizer of
`syncBlockObjective` over a compact subgroup $G \le O(d)$ yields an orbit-space Fréchet mean via
its aligned Euclidean mean. -/
theorem isFrechetMeanMetric_of_max_syncBlockObjective {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : Fin n → G)
    (hg : ∀ h : Fin n → G,
      syncBlockObjective x (fun i ↦ (h i).1.1) ≤ syncBlockObjective x (fun i ↦ (g i).1.1)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean fun i ↦ orthMatToLIE (g i).1 (x i))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isFrechetMeanMetric_iff]
    intro m
    simp [frechetFunctionalMetric_apply]
  · exact (isFrechetMeanMetric_orthMatSubgroup_iff hG hn x _).mpr ⟨g, hg, rfl⟩

/-- Finite-group specialization of `isFrechetMeanMetric_orthMatSubgroup_iff`: every finite subgroup
$G \le O(d)$ is compact, so orbit-space Fréchet means correspond to maximizers of
`syncBlockObjective`. -/
theorem isFrechetMeanMetric_orthMatSubgroup_iff_of_finite {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (q : OrbitSpace (orthMatSubgroup G) (EuclideanSpace ℝ (Fin d))) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i)) q ↔
      ∃ g : Fin n → G,
        (∀ h : Fin n → G,
          syncBlockObjective x (fun i ↦ (h i).1.1) ≤
            syncBlockObjective x (fun i ↦ (g i).1.1)) ∧
        q = orbitMk (orthMatSubgroup G)
          (euclideanMean fun i ↦ orthMatToLIE (g i).1 (x i)) :=
  isFrechetMeanMetric_orthMatSubgroup_iff
    (Set.toFinite (G : Set (Matrix.orthogonalGroup (Fin d) ℝ))).isCompact hn x q

/-- Finite-group sufficiency specialization of `isFrechetMeanMetric_of_max_syncBlockObjective`
(holding for all $n \in \mathbb{N}$). -/
theorem isFrechetMeanMetric_of_max_syncBlockObjective_of_finite {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : Fin n → G)
    (hg : ∀ h : Fin n → G,
      syncBlockObjective x (fun i ↦ (h i).1.1) ≤ syncBlockObjective x (fun i ↦ (g i).1.1)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean fun i ↦ orthMatToLIE (g i).1 (x i))) :=
  isFrechetMeanMetric_of_max_syncBlockObjective
    (Set.toFinite (G : Set (Matrix.orthogonalGroup (Fin d) ℝ))).isCompact x g hg

/-! ### Left Orthogonal Action Extension to Matrix Samples $X_i \in \mathbb{R}^{d \times p}$ -/

/-- View a $d \times p$ sample in `EuclideanSpace ℝ (Fin d × Fin p)` (equipped with the Frobenius
norm and inner product) as a $d \times p$ real matrix. -/
def matSampleToMatrix {d p : ℕ} (X : EuclideanSpace ℝ (Fin d × Fin p)) :
    Matrix (Fin d) (Fin p) ℝ :=
  Matrix.of fun a k ↦ X.ofLp (a, k)

theorem matSampleToMatrix_def {d p : ℕ} (X : EuclideanSpace ℝ (Fin d × Fin p)) :
    matSampleToMatrix X = Matrix.of fun a k ↦ X.ofLp (a, k) := by rfl

@[simp, grind =]
theorem matSampleToMatrix_apply {d p : ℕ} (X : EuclideanSpace ℝ (Fin d × Fin p))
    (a : Fin d) (k : Fin p) :
    matSampleToMatrix X a k = X.ofLp (a, k) := by rfl

theorem frobInner_matSampleToMatrix_eq_inner {d p : ℕ}
    (X Y : EuclideanSpace ℝ (Fin d × Fin p)) :
    frobInner (matSampleToMatrix X) (matSampleToMatrix Y) = ⟪X, Y⟫_ℝ := by
  rw [frobInner_eq_sum, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Isometric action of $g \in O(d)$ on `EuclideanSpace ℝ (Fin d × Fin p)` by left matrix
multiplication $X \mapsto g X$. -/
noncomputable def orthMatLeftLIE {d p : ℕ} :
    Matrix.orthogonalGroup (Fin d) ℝ →*
      (EuclideanSpace ℝ (Fin d × Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin p)) where
  toFun g := LinearIsometryEquiv.ofLinearIsometry
    { toFun := fun X ↦ WithLp.toLp 2 fun q ↦ (g.1 * matSampleToMatrix X) q.1 q.2
      map_add' := fun X Y ↦ by
        ext ⟨a, k⟩
        simp [matSampleToMatrix_apply, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r X ↦ by
        ext ⟨a, k⟩
        simp [matSampleToMatrix_apply, Matrix.mul_apply, mul_left_comm, Finset.mul_sum]
      norm_map' := fun X ↦ by
        have hsq : ‖WithLp.toLp 2 (fun q : Fin d × Fin p ↦
            (g.1 * matSampleToMatrix X) q.1 q.2)‖ ^ 2 = ‖X‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.mul_apply,
            matSampleToMatrix_apply]
          rw [Finset.sum_comm]
          calc ∑ k : Fin p, ∑ a : Fin d,
                (∑ b : Fin d, g.1 a b * X.ofLp (b, k)) *
                  (∑ c : Fin d, g.1 a c * X.ofLp (c, k))
              = ∑ k : Fin p, ∑ b : Fin d, ∑ c : Fin d,
                  (∑ a : Fin d, g.1 a b * g.1 a c) *
                    (X.ofLp (b, k) * X.ofLp (c, k)) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hexp : ∀ a : Fin d,
                    (∑ b : Fin d, g.1 a b * X.ofLp (b, k)) *
                      (∑ c : Fin d, g.1 a c * X.ofLp (c, k)) =
                    ∑ b : Fin d, ∑ c : Fin d,
                      (g.1 a b * g.1 a c) * (X.ofLp (b, k) * X.ofLp (c, k)) := fun a ↦ by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun b _ ↦ ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun c _ ↦ by ring
                simp_rw [hexp]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
            _ = ∑ k : Fin p, ∑ b : Fin d, X.ofLp (b, k) * X.ofLp (b, k) := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                have horth : ∀ c : Fin d,
                    (∑ a : Fin d, g.1 a b * g.1 a c) = if b = c then 1 else 0 := fun c ↦ by
                  have hg := congrFun (congrFun
                    ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp g.2) b) c
                  simpa [Matrix.mul_apply, Matrix.one_apply] using hg
                simp_rw [horth]
                rw [Finset.sum_eq_single b] <;> simp (config := { contextual := true }) [Ne.symm]
            _ = ∑ a : Fin d, ∑ k : Fin p, X.ofLp (a, k) * X.ofLp (a, k) := Finset.sum_comm
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    { toFun := fun X ↦ WithLp.toLp 2 fun q ↦ (g.1ᵀ * matSampleToMatrix X) q.1 q.2
      map_add' := fun X Y ↦ by
        ext ⟨a, k⟩
        simp [matSampleToMatrix_apply, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r X ↦ by
        ext ⟨a, k⟩
        simp [matSampleToMatrix_apply, Matrix.mul_apply, mul_left_comm, Finset.mul_sum] }
    (by
      ext X ⟨a, k⟩
      change ((g.1 * (g.1ᵀ * matSampleToMatrix X)) a k) = X.ofLp (a, k)
      rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp g.2,
        Matrix.one_mul, matSampleToMatrix_apply])
    (by
      ext X ⟨a, k⟩
      change ((g.1ᵀ * (g.1 * matSampleToMatrix X)) a k) = X.ofLp (a, k)
      rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp g.2,
        Matrix.one_mul, matSampleToMatrix_apply])
  map_one' := by
    ext X ⟨a, k⟩
    change ((1 : Matrix (Fin d) (Fin d) ℝ) * matSampleToMatrix X) a k = X.ofLp (a, k); simp
  map_mul' g h := by
    ext X ⟨a, k⟩
    change ((g.1 * h.1 * matSampleToMatrix X) a k) = ((g.1 * (h.1 * matSampleToMatrix X)) a k)
    rw [Matrix.mul_assoc]

@[simp, grind =]
theorem matSampleToMatrix_orthMatLeftLIE {d p : ℕ}
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (X : EuclideanSpace ℝ (Fin d × Fin p)) :
    matSampleToMatrix (orthMatLeftLIE g X) = g.1 * matSampleToMatrix X := by
  ext a k; rfl

/-- Left action subgroup of $G \le O(d)$ on $d \times p$ matrix samples in
`EuclideanSpace ℝ (Fin d × Fin p)`. -/
noncomputable def orthMatLeftSubgroup {d : ℕ} (p : ℕ)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    Subgroup (EuclideanSpace ℝ (Fin d × Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin p)) :=
  G.map (orthMatLeftLIE (d := d) (p := p))

theorem orthMatLeftSubgroup_def {d : ℕ} (p : ℕ)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    orthMatLeftSubgroup p G = G.map (orthMatLeftLIE (d := d) (p := p)) := by rfl

/-- Matrix-sample synchronization objective
$\sum_{i, j=1}^n \langle X_i X_j^\top, g_i^\top g_j \rangle_F$ for $X_i \in \mathbb{R}^{d \times p}$
with left action of $O(d)$. -/
def syncMatrixBlockObjective {n d p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p))
    (g : Fin n → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    frobInner (matSampleToMatrix (X i) * (matSampleToMatrix (X j))ᵀ) ((g i)ᵀ * g j)

theorem syncMatrixBlockObjective_def {n d p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) :
    syncMatrixBlockObjective X = fun g ↦ ∑ i : Fin n, ∑ j : Fin n,
      frobInner (matSampleToMatrix (X i) * (matSampleToMatrix (X j))ᵀ) ((g i)ᵀ * g j) := by rfl

@[simp, grind =]
theorem syncMatrixBlockObjective_apply {n d p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p))
    (g : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    syncMatrixBlockObjective X g = ∑ i : Fin n, ∑ j : Fin n,
      frobInner (matSampleToMatrix (X i) * (matSampleToMatrix (X j))ᵀ) ((g i)ᵀ * g j) := by rfl

theorem syncMatrixBlockObjective_eq_sum_inner {n d p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p))
    (g : Fin n → Matrix.orthogonalGroup (Fin d) ℝ) :
    syncMatrixBlockObjective X (fun i ↦ (g i).1) =
      ∑ i : Fin n, ∑ j : Fin n,
        ⟪orthMatLeftLIE (g i) (X i), orthMatLeftLIE (g j) (X j)⟫_ℝ := by
  rw [syncMatrixBlockObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← frobInner_matSampleToMatrix_eq_inner, matSampleToMatrix_orthMatLeftLIE,
    matSampleToMatrix_orthMatLeftLIE, frobInner_apply, frobInner_apply, Matrix.transpose_mul,
    Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, Matrix.transpose_mul]
  rw [Matrix.transpose_transpose]

private theorem exists_orthMatLeft_orbitDist_eq {d p : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (X Y : EuclideanSpace ℝ (Fin d × Fin p)) :
    ∃ g ∈ G, ‖X - orthMatLeftLIE g Y‖ = orbitDist (orthMatLeftSubgroup p G) X Y := by
  have hpi : Continuous (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      fun q : Fin d × Fin p ↦ (g.1 * matSampleToMatrix Y) q.1 q.2) := by
    refine continuous_pi fun q ↦ ?_
    simp only [Matrix.mul_apply]
    classical
    suffices ∀ s : Finset (Fin d), Continuous (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
        ∑ b ∈ s, g.1 q.1 b * matSampleToMatrix Y b q.2) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert b s hbs ih =>
        simp only [Finset.sum_insert hbs]
        exact ((continuous_subtype_val.matrix_elem q.1 b).mul continuous_const).add ih
  have hcont : Continuous (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ ‖X - orthMatLeftLIE g Y‖) :=
    (continuous_const.sub ((EuclideanSpace.equiv (Fin d × Fin p) ℝ).symm.continuous.comp hpi)).norm
  obtain ⟨g, hgG, hgmin⟩ := hG.exists_isMinOn ⟨1, G.one_mem⟩ hcont.continuousOn
  refine ⟨g, hgG, le_antisymm ?_
    (orbitDist_le_norm_sub_smul (orthMatLeftSubgroup p G) X Y ⟨orthMatLeftLIE g, g, hgG, rfl⟩)⟩
  rw [orbitDist_apply]; refine le_ciInf ?_; rintro ⟨e, h, hhG, rfl⟩; exact hgmin hhG

/-- Matrix-sample extension of the synchronization rewriting theorem: for any compact subgroup
$G \le O(d)$ acting on the left of $\mathbb{R}^{d \times p}$, a point in
$\mathbb{R}^{d \times p} / G$ is a Fréchet mean of $[X_1], \dots, [X_n]$ ($n > 0$) if and only if
it is the orbit of $\frac{1}{n} \sum_{i=1}^n g_i X_i$ for a tuple $(g_1, \dots, g_n) \in G^n$
maximizing `syncMatrixBlockObjective`. -/
theorem isFrechetMeanMetric_orthMatLeftSubgroup_iff {d p n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p))
    (q : OrbitSpace (orthMatLeftSubgroup p G) (EuclideanSpace ℝ (Fin d × Fin p))) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatLeftSubgroup p G) (X i)) q ↔
      ∃ g : Fin n → G,
        (∀ h : Fin n → G,
          syncMatrixBlockObjective X (fun i ↦ (h i).1.1) ≤
            syncMatrixBlockObjective X (fun i ↦ (g i).1.1)) ∧
        q = orbitMk (orthMatLeftSubgroup p G)
          (euclideanMean fun i ↦ orthMatLeftLIE (g i).1 (X i)) :=
  isFrechetMeanMetric_sync_aux orthMatLeftLIE (orthMatLeftSubgroup p G)
    (orthMatLeftSubgroup_def p G)
    (exists_orthMatLeft_orbitDist_eq hG) X (syncMatrixBlockObjective X)
    (syncMatrixBlockObjective_eq_sum_inner X) hn q

/-- Frobenius norm expansion for orthogonal group synchronization:
$\sum_{i, j=1}^n \|g_{ij} - g_i g_j^\top\|_F^2 = \sum_{i, j=1}^n \|g_{ij}\|_F^2 + n^2 d
  - 2 \sum_{i, j=1}^n \langle g_{ij}, g_i g_j^\top \rangle_F$. -/
theorem sum_frobInner_sub_orthMat_mul_transpose {n d : ℕ}
    (M : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin n → Matrix.orthogonalGroup (Fin d) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n,
        frobInner (M i j - (g i).1 * (g j).1ᵀ) (M i j - (g i).1 * (g j).1ᵀ) =
      (∑ i : Fin n, ∑ j : Fin n, frobInner (M i j) (M i j)) + ((n : ℝ) ^ 2 * d) -
        2 * ∑ i : Fin n, ∑ j : Fin n, frobInner (M i j) ((g i).1 * (g j).1ᵀ) := by
  have horth_frob : ∀ i j : Fin n,
      frobInner ((g i).1 * (g j).1ᵀ) ((g i).1 * (g j).1ᵀ) = (d : ℝ) := fun i j ↦ by
    have hi : (g i).1ᵀ * (g i).1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (g i).2
    have hj : (g j).1 * (g j).1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (g j).2
    rw [frobInner_apply, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (g i).1ᵀ, hi, Matrix.one_mul, hj, Matrix.trace_one, Fintype.card_fin]
  have hterm : ∀ i j : Fin n,
      frobInner (M i j - (g i).1 * (g j).1ᵀ) (M i j - (g i).1 * (g j).1ᵀ) =
        frobInner (M i j) (M i j) + (d : ℝ) -
          2 * frobInner (M i j) ((g i).1 * (g j).1ᵀ) := fun i j ↦ by
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_comm ((g i).1 * (g j).1ᵀ) (M i j), horth_frob]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring


end Papers.arxiv_2610_24191
