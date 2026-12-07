module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.ProximalGap
public import Papers.arxiv_2603_29128.AdaptiveStepSize

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Elastic-Net Support Vector Machine Saddle-Point Model and Assumption Verification

Formalization of the two-block convex elastic-net regularized Support Vector Machine (`SVM`)
min-max saddle-point formulation, its equivalence to a generalized Minty variational inequality
instance `(P)` on the canonical two-block Euclidean carrier, the reciprocal row/column
$\ell_2$-norm block-diagonal rescaling matrix $\boldsymbol{\Lambda}$, and verification that all
standing problem assumptions (`MonotoneSolvableVI`, `BlockStronglyConvexReg`, and
`LocalBlockLipschitzOp`) hold jointly (`arXiv:2603.29128v1`, Section 6.1).

## Main declarations

- `Papers.arxiv_2603_29128.svmDim`, `Papers.arxiv_2603_29128.svmPair`,
  `Papers.arxiv_2603_29128.svmScaledMatrix`, `Papers.arxiv_2603_29128.svmOnes`,
  `Papers.arxiv_2603_29128.svmOperator`: two-block dimension profile $(d_x, n)$, primal-dual
  pair assembly, label-scaled feature matrix $\bar{\mathbf{A}} = [b_1 \mathbf{A}_1, \dots,
  b_n \mathbf{A}_n]$, and skew-symmetric affine saddle-point operator
  $\mathbf{F}(\mathbf{x}, \mathbf{y}) = \frac{1}{n}(\bar{\mathbf{A}}\mathbf{y},
  \mathbf{1} - \bar{\mathbf{A}}^\top \mathbf{x})$.
- `Papers.arxiv_2603_29128.svmPrimalReg`, `Papers.arxiv_2603_29128.svmDualReg`,
  `Papers.arxiv_2603_29128.svmBlockReg`, `Papers.arxiv_2603_29128.svmLagrangian`,
  `Papers.arxiv_2603_29128.IsSVMSaddlePoint`, `Papers.arxiv_2603_29128.svmPrimalObj`,
  `Papers.arxiv_2603_29128.isGMVISolution_svm_iff_isSVMSaddlePoint`,
  `Papers.arxiv_2603_29128.isGreatest_svmLagrangian_Icc`: elastic-net primal regularizer,
  dual $[-1, 0]^n$ box indicator, min-max saddle-point equivalence with `IsGMVISolution`, and
  hinge-loss primal objective obtained by maximizing over $\mathbf{y} \in [-1, 0]^n$.
- `Papers.arxiv_2603_29128.svmRowNorm`, `Papers.arxiv_2603_29128.svmColNorm`,
  `Papers.arxiv_2603_29128.svmDiagWeights`, `Papers.arxiv_2603_29128.svmLipschitzMatrix`:
  row and column $\ell_2$-norms of $\bar{\mathbf{A}}$, reciprocal diagonal scaling weights
  $\boldsymbol{\Lambda}$, and exact block-Lipschitz Gram matrices.
- `Papers.arxiv_2603_29128.isPosBlockDiag_svmDiagWeights`,
  `Papers.arxiv_2603_29128.isMonotoneOperatorOn_svmOperator`,
  `Papers.arxiv_2603_29128.blockStronglyConvexReg_svmBlockReg`,
  `Papers.arxiv_2603_29128.localBlockLipschitzOp_svmOperator`,
  `Papers.arxiv_2603_29128.weightedNorm_delayedCyclicOp_svmOperator_le`,
  `Papers.arxiv_2603_29128.aducaOmega_mem_Ioo_of_pos`,
  `Papers.arxiv_2603_29128.validHyperparams_ablation_regimes`,
  `Papers.arxiv_2603_29128.svm_joint_standing_assumptions_nonvacuous`: verification of all
  standing assumptions on the elastic-net SVM model, cyclic delayed-operator Lipschitz bound,
  Section 6.2 attenuation and hyperparameter regimes, and joint non-vacuity on an explicit
  non-degenerate $2 \times 2$ binary-classification instance under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- `Eq. (SVM)` (`main.tex:1378-1382, 1412`): `svmDim`, `svmPair`, `svmScaledMatrix`,
  `svmOperator`, `svmPrimalReg`, `svmDualReg`, `svmDualReg_eq_sum_indicator`, `svmBlockReg`,
  `svmLagrangian`, `IsSVMSaddlePoint`, `isGMVISolution_svm_iff_isSVMSaddlePoint`, `svmPrimalObj`,
  `isGreatest_svmLagrangian_Icc`, `isMonotoneOperatorOn_svmOperator`,
  `blockStronglyConvexReg_svmBlockReg`.
- `Eq. (6.1)` and `Eq. (6.2)` (`main.tex:1383-1416`):
  `svmRowNorm`, `svmColNorm`, `svmDiagWeights`, `isPosBlockDiag_svmDiagWeights`,
  `svmLipschitzMatrix`, `weightedNorm_svmOperator_sub_eq`,
  `truncateFirstBlocks_svmLipschitzMatrix_one`, `weightedNorm_delayedCyclicOp_svmOperator_le`,
  `localBlockLipschitzOp_svmOperator`, `svm_joint_standing_assumptions_nonvacuous`.
- Section 6.2 (`main.tex:1418-1446`): `aducaOmega_mem_Ioo_of_pos`,
  `validHyperparams_ablation_regimes`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open Filter Set Topology BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Two-Block SVM Carrier, Scaled Feature Matrix, and Saddle-Point Operator -/

/-- Block-dimension profile $(d_x, n)$ for the two-block SVM saddle-point formulation
($m = 2$). -/
abbrev svmDim (dx n : ℕ) : Fin 2 → ℕ
  | 0 => dx
  | 1 => n

/-- Equality between `svmDim dx n` and the vector literal `![dx, n]`. -/
theorem svmDim_eq_vec (dx n : ℕ) : svmDim dx n = ![dx, n] := by
  ext i; fin_cases i <;> rfl

theorem svmDim_zero (dx n : ℕ) : svmDim dx n 0 = dx := by rfl

theorem svmDim_one (dx n : ℕ) : svmDim dx n 1 = n := by rfl

@[simp]
private lemma ofLp_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := rfl

private lemma sum_blockIdx_svmDim {dx n : ℕ} (f : BlockIdx (svmDim dx n) → ℝ) :
    (∑ p : BlockIdx (svmDim dx n), f p) =
      (∑ j : Fin dx, f ⟨0, j⟩) + ∑ i : Fin n, f ⟨1, i⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]

/-- Assembly of a primal vector $\mathbf{x} \in \mathbb{R}^{d_x}$ and dual vector
$\mathbf{y} \in \mathbb{R}^n$ into `TotalVec (svmDim dx n)`. -/
def svmPair {dx n : ℕ} (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin n)) :
    TotalVec (svmDim dx n) :=
  blockReassemble fun (i : Fin 2) ↦ match i with
    | 0 => x
    | 1 => y

theorem svmPair_def {dx n : ℕ} (x : EuclideanSpace ℝ (Fin dx))
    (y : EuclideanSpace ℝ (Fin n)) :
    svmPair x y = blockReassemble fun (i : Fin 2) ↦ match i with | 0 => x | 1 => y := by rfl

@[simp, grind =]
theorem blockExtract_svmPair_zero {dx n : ℕ} (x : EuclideanSpace ℝ (Fin dx))
    (y : EuclideanSpace ℝ (Fin n)) :
    blockExtract (svmPair x y) 0 = x := by
  rw [svmPair_def, blockExtract_blockReassemble]

@[simp, grind =]
theorem blockExtract_svmPair_one {dx n : ℕ} (x : EuclideanSpace ℝ (Fin dx))
    (y : EuclideanSpace ℝ (Fin n)) :
    blockExtract (svmPair x y) 1 = y := by
  rw [svmPair_def, blockExtract_blockReassemble]

@[simp, grind =]
theorem svmPair_blockExtract {dx n : ℕ} (u : TotalVec (svmDim dx n)) :
    svmPair (blockExtract u 0) (blockExtract u 1) = u := by
  apply totalVec_ext_block
  intro i
  fin_cases i
  · exact blockExtract_svmPair_zero _ _
  · exact blockExtract_svmPair_one _ _

/-- Inner product expansion on `TotalVec (svmDim dx n)` across the primal and dual blocks. -/
theorem inner_totalVec_svmDim {dx n : ℕ} (u v : TotalVec (svmDim dx n)) :
    ⟪u, v⟫_ℝ = ⟪blockExtract u 0, blockExtract v 0⟫_ℝ +
      ⟪blockExtract u 1, blockExtract v 1⟫_ℝ := by
  rw [inner_eq_sum_blockExtract, Fin.sum_univ_two]

/-- Label-scaled feature matrix $\bar{\mathbf{A}} = [b_1 \mathbf{A}_1, \dots, b_n \mathbf{A}_n]
\in \mathbb{R}^{d_x \times n}$ with entries $\bar{A}_{j, i} = b_i A_{i, j}$. -/
def svmScaledMatrix {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) :
    Matrix (Fin dx) (Fin n) ℝ :=
  Matrix.of fun j i ↦ b i * A i j

theorem svmScaledMatrix_def {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) :
    svmScaledMatrix A b = Matrix.of fun j i ↦ b i * A i j := by rfl

@[simp, grind =]
theorem svmScaledMatrix_apply {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (j : Fin dx) (i : Fin n) :
    svmScaledMatrix A b j i = b i * A i j := by rfl

/-- All-ones vector $\mathbf{1} \in \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def svmOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

theorem svmOnes_def (n : ℕ) :
    svmOnes n = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by rfl

@[simp, grind =]
theorem svmOnes_ofLp (n : ℕ) (i : Fin n) : (svmOnes n).ofLp i = 1 := by rfl

/-- Saddle-point operator
$\mathbf{F}(\mathbf{x}, \mathbf{y}) =
\frac{1}{n}(\bar{\mathbf{A}}\mathbf{y}, \mathbf{1} - \bar{\mathbf{A}}^\top \mathbf{x})$ on
`TotalVec (svmDim dx n)`. -/
def svmOperator {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (u : TotalVec (svmDim dx n)) : TotalVec (svmDim dx n) :=
  (n : ℝ)⁻¹ • svmPair
    ((svmScaledMatrix A b).toEuclideanLin (blockExtract u 1))
    (svmOnes n - (svmScaledMatrix A b)ᵀ.toEuclideanLin (blockExtract u 0))

theorem svmOperator_def {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (u : TotalVec (svmDim dx n)) :
    svmOperator A b u =
      (n : ℝ)⁻¹ • svmPair
        ((svmScaledMatrix A b).toEuclideanLin (blockExtract u 1))
        (svmOnes n - (svmScaledMatrix A b)ᵀ.toEuclideanLin (blockExtract u 0)) := by rfl

@[simp]
theorem blockExtract_svmOperator_zero {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) (u : TotalVec (svmDim dx n)) :
    blockExtract (svmOperator A b u) 0 =
      (n : ℝ)⁻¹ • (svmScaledMatrix A b).toEuclideanLin (blockExtract u 1) := by
  rw [svmOperator_def, blockExtract_smul, blockExtract_svmPair_zero]

@[simp]
theorem blockExtract_svmOperator_one {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) (u : TotalVec (svmDim dx n)) :
    blockExtract (svmOperator A b u) 1 =
      (n : ℝ)⁻¹ • (svmOnes n - (svmScaledMatrix A b)ᵀ.toEuclideanLin (blockExtract u 0)) := by
  rw [svmOperator_def, blockExtract_smul, blockExtract_svmPair_one]

/-- Coordinate formula for the primal block $\mathbf{F}^0(\mathbf{x}, \mathbf{y}) =
\frac{1}{n}\bar{\mathbf{A}}\mathbf{y}$. -/
theorem blockExtract_svmOperator_zero_ofLp {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) (u : TotalVec (svmDim dx n)) (j : Fin dx) :
    (blockExtract (svmOperator A b u) 0).ofLp j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, b i * A i j * (blockExtract u 1).ofLp i := by
  rw [blockExtract_svmOperator_zero]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ofLp_toEuclideanLin,
    Matrix.mulVec, dotProduct, svmScaledMatrix_apply]

/-- Coordinate formula for the dual block $\mathbf{F}^1(\mathbf{x}, \mathbf{y}) =
\frac{1}{n}(\mathbf{1} - \bar{\mathbf{A}}^\top \mathbf{x})$. -/
theorem blockExtract_svmOperator_one_ofLp {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) (u : TotalVec (svmDim dx n)) (i : Fin n) :
    (blockExtract (svmOperator A b u) 1).ofLp i =
      (n : ℝ)⁻¹ * (1 - ∑ j : Fin dx, b i * A i j * (blockExtract u 0).ofLp j) := by
  rw [blockExtract_svmOperator_one]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    svmOnes_ofLp, ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    svmScaledMatrix_apply]

/-! ### Block Regularizers, Min-Max Saddle-Point Equivalence, and Primal Hinge Objective -/

/-- Elastic-net primal regularizer
$g^0(\mathbf{x}) = \lambda_1 \|\mathbf{x}\|_1 + \frac{\lambda_2}{2}\|\mathbf{x}\|_2^2$ coerced into
`EReal`. -/
def svmPrimalReg {dx : ℕ} (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) : EReal :=
  ((lam₁ * ∑ j : Fin dx, |x.ofLp j| + (lam₂ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)

theorem svmPrimalReg_def {dx : ℕ} (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    svmPrimalReg lam₁ lam₂ x =
      ((lam₁ * ∑ j : Fin dx, |x.ofLp j| + (lam₂ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Dual box-indicator regularizer $g^1(\mathbf{y}) = \sum_{i=1}^n \iota_{[-1, 0]}(y_i)$ taking the
value `0` on $[-1, 0]^n$ and `⊤` outside $[-1, 0]^n$. -/
def svmDualReg (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : EReal :=
  if ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0 then 0 else ⊤

theorem svmDualReg_def (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    svmDualReg n y = if ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0 then 0 else ⊤ := by rfl

@[simp]
theorem svmDualReg_ne_top_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    svmDualReg n y ≠ ⊤ ↔ ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0 := by
  rw [svmDualReg_def]
  split_ifs with h
  · exact iff_of_true EReal.zero_ne_top h
  · exact iff_of_false (fun ht ↦ ht rfl) h

/-- Equivalence between `svmDualReg n y` and the coordinate-wise sum of convex indicators
$\sum_{i=1}^n \iota_{[-1, 0]}(y_i)$. -/
theorem svmDualReg_eq_sum_indicator (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    svmDualReg n y = ∑ i : Fin n, if y.ofLp i ∈ Set.Icc (-1 : ℝ) 0 then (0 : EReal) else ⊤ := by
  rw [svmDualReg_def]
  by_cases hy : ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0
  · simp [hy]
  · simp only [hy, ↓reduceIte]
    push Not at hy
    obtain ⟨i₀, hi₀⟩ := hy
    symm
    rw [← top_le_iff]
    have hsum_ge : (if y.ofLp i₀ ∈ Set.Icc (-1 : ℝ) 0 then (0 : EReal) else ⊤) ≤
        ∑ i : Fin n, if y.ofLp i ∈ Set.Icc (-1 : ℝ) 0 then (0 : EReal) else ⊤ := by
      refine Finset.single_le_sum
        (f := fun i : Fin n ↦ if y.ofLp i ∈ Set.Icc (-1 : ℝ) 0 then (0 : EReal) else ⊤)
        (fun i _ ↦ ?_) (Finset.mem_univ i₀)
      split_ifs <;> simp
    simpa only [hi₀, ↓reduceIte] using hsum_ge

/-- Combined two-block regularizer family $(g^0, g^1)$ for the elastic-net SVM model. -/
def svmBlockReg (dx n : ℕ) (lam₁ lam₂ : ℝ) : ∀ i : Fin 2, BlockVec (svmDim dx n) i → EReal
  | 0 => svmPrimalReg lam₁ lam₂
  | 1 => svmDualReg n

theorem svmBlockReg_def (dx n : ℕ) (lam₁ lam₂ : ℝ) :
    svmBlockReg dx n lam₁ lam₂ = fun (i : Fin 2) ↦ match i with
      | 0 => svmPrimalReg lam₁ lam₂
      | 1 => svmDualReg n := by rfl

@[simp, grind =]
theorem svmBlockReg_zero (dx n : ℕ) (lam₁ lam₂ : ℝ) :
    svmBlockReg dx n lam₁ lam₂ 0 = svmPrimalReg lam₁ lam₂ := by rfl

@[simp, grind =]
theorem svmBlockReg_one (dx n : ℕ) (lam₁ lam₂ : ℝ) :
    svmBlockReg dx n lam₁ lam₂ 1 = svmDualReg n := by rfl

/-- Real-valued min-max Lagrangian of the elastic-net SVM problem on
$\mathbb{R}^{d_x} \times [-1, 0]^n$:
$\mathcal{L}(\mathbf{x}, \mathbf{y}) = \frac{1}{n}\sum_{i=1}^n y_i(-1 + b_i \mathbf{A}_i^\top
\mathbf{x}) + \lambda_1 \|\mathbf{x}\|_1 + \frac{\lambda_2}{2}\|\mathbf{x}\|_2^2$. -/
def svmLagrangian {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, y.ofLp i * (-1 + ∑ j : Fin dx, b i * A i j * x.ofLp j)) +
    (lam₁ * ∑ j : Fin dx, |x.ofLp j| + (lam₂ / 2) * ‖x‖ ^ 2)

theorem svmLagrangian_def {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin n)) :
    svmLagrangian A b lam₁ lam₂ x y =
      (n : ℝ)⁻¹ * (∑ i : Fin n, y.ofLp i * (-1 + ∑ j : Fin dx, b i * A i j * x.ofLp j)) +
        (lam₁ * ∑ j : Fin dx, |x.ofLp j| + (lam₂ / 2) * ‖x‖ ^ 2) := by rfl

/-- Min-max saddle-point optimality for the elastic-net SVM problem on
$\mathbb{R}^{d_x} \times [-1, 0]^n$: $\mathbf{y}^* \in [-1, 0]^n$ and
$\mathcal{L}(\mathbf{x}^*, \mathbf{y}) \le \mathcal{L}(\mathbf{x}^*, \mathbf{y}^*) \le
\mathcal{L}(\mathbf{x}, \mathbf{y}^*)$ for all $\mathbf{x} \in \mathbb{R}^{d_x}$ and
$\mathbf{y} \in [-1, 0]^n$. -/
def IsSVMSaddlePoint {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (xStar : EuclideanSpace ℝ (Fin dx))
    (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin n, yStar.ofLp i ∈ Set.Icc (-1 : ℝ) 0) ∧
    (∀ y : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0) →
      svmLagrangian A b lam₁ lam₂ xStar y ≤ svmLagrangian A b lam₁ lam₂ xStar yStar) ∧
    (∀ x : EuclideanSpace ℝ (Fin dx),
      svmLagrangian A b lam₁ lam₂ xStar yStar ≤ svmLagrangian A b lam₁ lam₂ x yStar)

theorem isSVMSaddlePoint_def {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (xStar : EuclideanSpace ℝ (Fin dx))
    (yStar : EuclideanSpace ℝ (Fin n)) :
    IsSVMSaddlePoint A b lam₁ lam₂ xStar yStar =
      ((∀ i : Fin n, yStar.ofLp i ∈ Set.Icc (-1 : ℝ) 0) ∧
        (∀ y : EuclideanSpace ℝ (Fin n),
          (∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0) →
          svmLagrangian A b lam₁ lam₂ xStar y ≤ svmLagrangian A b lam₁ lam₂ xStar yStar) ∧
        (∀ x : EuclideanSpace ℝ (Fin dx),
          svmLagrangian A b lam₁ lam₂ xStar yStar ≤ svmLagrangian A b lam₁ lam₂ x yStar)) := by rfl

private lemma inner_svmOperator_pair_sub {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) (x xStar : EuclideanSpace ℝ (Fin dx))
    (y yStar : EuclideanSpace ℝ (Fin n)) :
    ⟪svmOperator A b (svmPair x y), svmPair x y - svmPair xStar yStar⟫_ℝ =
      (n : ℝ)⁻¹ * (∑ i : Fin n, yStar.ofLp i * (-1 + ∑ j : Fin dx, b i * A i j * x.ofLp j)) -
        (n : ℝ)⁻¹ * (∑ i : Fin n, y.ofLp i * (-1 + ∑ j : Fin dx, b i * A i j * xStar.ofLp j)) := by
  rw [inner_totalVec_svmDim, blockExtract_sub, blockExtract_sub, blockExtract_svmPair_zero,
    blockExtract_svmPair_zero, blockExtract_svmPair_one, blockExtract_svmPair_one]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    WithLp.ofLp_sub, Pi.sub_apply, blockExtract_svmOperator_zero_ofLp,
    blockExtract_svmOperator_one_ofLp, blockExtract_svmPair_zero, blockExtract_svmPair_one]
  have h0 : ∑ j : Fin dx, (x.ofLp j - xStar.ofLp j) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, b i * A i j * y.ofLp i) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, y.ofLp i *
        ∑ j : Fin dx, b i * A i j * (x.ofLp j - xStar.ofLp j) := by
    rw [Finset.mul_sum]
    calc
      ∑ j : Fin dx, (x.ofLp j - xStar.ofLp j) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, b i * A i j * y.ofLp i)
        = ∑ j : Fin dx, ∑ i : Fin n,
            (n : ℝ)⁻¹ * y.ofLp i * (b i * A i j * (x.ofLp j - xStar.ofLp j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = ∑ i : Fin n, ∑ j : Fin dx,
            (n : ℝ)⁻¹ * y.ofLp i * (b i * A i j * (x.ofLp j - xStar.ofLp j)) := Finset.sum_comm
      _ = ∑ i : Fin n, (n : ℝ)⁻¹ *
            (y.ofLp i * ∑ j : Fin dx, b i * A i j * (x.ofLp j - xStar.ofLp j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]; ring
  rw [h0]
  have h1 : ∑ i : Fin n, (y.ofLp i - yStar.ofLp i) *
      ((n : ℝ)⁻¹ * (1 - ∑ j : Fin dx, b i * A i j * x.ofLp j)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (y.ofLp i - yStar.ofLp i) * (1 - ∑ j : Fin dx, b i * A i j * x.ofLp j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [h1, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : ∑ j : Fin dx, b i * A i j * (x.ofLp j - xStar.ofLp j) =
      (∑ j : Fin dx, b i * A i j * x.ofLp j) - ∑ j : Fin dx, b i * A i j * xStar.ofLp j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hlin]; ring

/-- Equivalence between solving the generalized Minty variational inequality `(P)` for the SVM
instance and being a min-max saddle point of the elastic-net SVM Lagrangian on
$\mathbb{R}^{d_x} \times [-1, 0]^n$. -/
theorem isGMVISolution_svm_iff_isSVMSaddlePoint {dx n : ℕ}
    (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) (lam₁ lam₂ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin dx)) (yStar : EuclideanSpace ℝ (Fin n)) :
    IsGMVISolution (svmOperator A b) (blockSumEReal (svmBlockReg dx n lam₁ lam₂))
      (svmPair xStar yStar) ↔ IsSVMSaddlePoint A b lam₁ lam₂ xStar yStar := by
  have hprop : TauCeti.IsProper (blockSumEReal (svmBlockReg dx n lam₁ lam₂)) := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun u ↦ ?_, ⟨0, ?_⟩⟩
    · rw [blockSumEReal_def, Fin.sum_univ_two, svmBlockReg_zero, svmBlockReg_one,
        svmPrimalReg_def, svmDualReg_def]
      split_ifs
      · rw [add_zero]; exact EReal.coe_ne_bot _
      · rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact top_ne_bot
    · have h0 : ∀ i : Fin n, (blockExtract (0 : TotalVec (svmDim dx n)) 1).ofLp i ∈
          Set.Icc (-1 : ℝ) 0 := by
        intro i; rw [blockExtract_zero]; exact ⟨by norm_num, le_rfl⟩
      rw [blockSumEReal_def, Fin.sum_univ_two, svmBlockReg_zero, svmBlockReg_one,
        svmPrimalReg_def, svmDualReg_def, ite_eq_left_iff.mpr (fun hc ↦ absurd h0 hc), add_zero]
      exact EReal.coe_ne_top _
  have hdom (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin n)) :
      blockSumEReal (svmBlockReg dx n lam₁ lam₂) (svmPair x y) ≠ ⊤ ↔
        ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0 := by
    rw [blockSumEReal_def, Fin.sum_univ_two, blockExtract_svmPair_zero, blockExtract_svmPair_one,
      svmBlockReg_zero, svmBlockReg_one, svmPrimalReg_def, svmDualReg_def]
    split_ifs with hy
    · rw [add_zero]; exact iff_of_true (EReal.coe_ne_top _) hy
    · rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact iff_of_false (fun ht ↦ ht rfl) hy
  have hval (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin n))
      (hy : ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0) :
      (blockSumEReal (svmBlockReg dx n lam₁ lam₂) (svmPair x y)).toReal =
        lam₁ * ∑ j : Fin dx, |x.ofLp j| + (lam₂ / 2) * ‖x‖ ^ 2 := by
    rw [blockSumEReal_def, Fin.sum_univ_two, blockExtract_svmPair_zero, blockExtract_svmPair_one,
      svmBlockReg_zero, svmBlockReg_one, svmPrimalReg_def, svmDualReg_def,
      ite_eq_left_iff.mpr (fun hc ↦ absurd hy hc), add_zero, EReal.toReal_coe]
  rw [isGMVISolution_iff_dom hprop, hdom, isSVMSaddlePoint_def]
  constructor
  · rintro ⟨hyStar, hvi⟩
    refine ⟨hyStar, fun y hy ↦ ?_, fun x ↦ ?_⟩
    · have h := hvi (svmPair xStar y) ((hdom xStar y).mpr hy)
      rw [inner_svmOperator_pair_sub, hval xStar y hy, hval xStar yStar hyStar] at h
      rw [svmLagrangian_def, svmLagrangian_def]; linarith
    · have h := hvi (svmPair x yStar) ((hdom x yStar).mpr hyStar)
      rw [inner_svmOperator_pair_sub, hval x yStar hyStar, hval xStar yStar hyStar] at h
      rw [svmLagrangian_def, svmLagrangian_def]; linarith
  · rintro ⟨hyStar, hmax, hmin⟩
    refine ⟨hyStar, fun u hu ↦ ?_⟩
    rw [← svmPair_blockExtract u] at hu ⊢
    set x := blockExtract u 0
    set y := blockExtract u 1
    have hy : ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0 := (hdom x y).mp hu
    have h1 := hmax y hy
    have h2 := hmin x
    rw [inner_svmOperator_pair_sub, hval x y hy, hval xStar yStar hyStar]
    rw [svmLagrangian_def, svmLagrangian_def] at h1 h2
    linarith

/-- Elastic-net hinge-loss primal SVM objective obtained by maximizing `svmLagrangian` over
$\mathbf{y} \in [-1, 0]^n$:
$f(\mathbf{x}) = \frac{1}{n}\sum_{i=1}^n \max(0, 1 - b_i \mathbf{A}_i^\top \mathbf{x}) +
\lambda_1 \|\mathbf{x}\|_1 + \frac{\lambda_2}{2}\|\mathbf{x}\|_2^2$. -/
def svmPrimalObj {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, max 0 (1 - ∑ j : Fin dx, b i * A i j * x.ofLp j)) +
    (lam₁ * ∑ j : Fin dx, |x.ofLp j| + (lam₂ / 2) * ‖x‖ ^ 2)

theorem svmPrimalObj_def {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    svmPrimalObj A b lam₁ lam₂ x =
      (n : ℝ)⁻¹ * (∑ i : Fin n, max 0 (1 - ∑ j : Fin dx, b i * A i j * x.ofLp j)) +
        (lam₁ * ∑ j : Fin dx, |x.ofLp j| + (lam₂ / 2) * ‖x‖ ^ 2) := by rfl

/-- Maximizing `svmLagrangian A b lam₁ lam₂ x y` over $\mathbf{y} \in [-1, 0]^n$ attains the exact
maximum `svmPrimalObj A b lam₁ lam₂ x`. -/
theorem isGreatest_svmLagrangian_Icc {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    IsGreatest
      {val : ℝ | ∃ y : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0) ∧ val = svmLagrangian A b lam₁ lam₂ x y}
      (svmPrimalObj A b lam₁ lam₂ x) := by
  constructor
  · let yOpt : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ if 0 ≤ 1 - ∑ j : Fin dx, b i * A i j * x.ofLp j then -1 else 0
    refine ⟨yOpt, fun i ↦ ?_, ?_⟩
    · simp only [yOpt]; split_ifs <;> constructor <;> norm_num
    · rw [svmPrimalObj_def, svmLagrangian_def]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [yOpt]
      split_ifs with hi
      · rw [max_eq_right hi]; ring
      · rw [max_eq_left (le_of_not_ge hi)]; ring
  · rintro _ ⟨y, hy, rfl⟩
    rw [svmLagrangian_def, svmPrimalObj_def]
    have hsum : ∑ i : Fin n, y.ofLp i * (-1 + ∑ j : Fin dx, b i * A i j * x.ofLp j) ≤
        ∑ i : Fin n, max 0 (1 - ∑ j : Fin dx, b i * A i j * x.ofLp j) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨hlo, hhi⟩ := hy i
      set margin := 1 - ∑ j : Fin dx, b i * A i j * x.ofLp j
      have hrew : -1 + ∑ j : Fin dx, b i * A i j * x.ofLp j = -margin := by
        simp only [margin]; ring
      rw [hrew]
      by_cases hm : 0 ≤ margin
      · rw [max_eq_right hm]; nlinarith
      · rw [max_eq_left (le_of_not_ge hm)]; nlinarith
    have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    linarith [mul_le_mul_of_nonneg_left hsum hn]

/-! ### Row/Column Euclidean Norms and Block-Diagonal Scaling Matrix -/

/-- Euclidean $\ell_2$-norm $\|\bar{\mathbf{A}}_{j, :}\|_2$ of the $j$-th row of
`svmScaledMatrix A b`. -/
def svmRowNorm {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) (j : Fin dx) : ℝ :=
  Real.sqrt (∑ i : Fin n, svmScaledMatrix A b j i ^ 2)

theorem svmRowNorm_def {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (j : Fin dx) :
    svmRowNorm A b j = Real.sqrt (∑ i : Fin n, svmScaledMatrix A b j i ^ 2) := by rfl

/-- Euclidean $\ell_2$-norm $\|\bar{\mathbf{A}}_{:, i}\|_2$ of the $i$-th column of
`svmScaledMatrix A b`. -/
def svmColNorm {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin dx, svmScaledMatrix A b j i ^ 2)

theorem svmColNorm_def {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (i : Fin n) :
    svmColNorm A b i = Real.sqrt (∑ j : Fin dx, svmScaledMatrix A b j i ^ 2) := by rfl

/-- Reciprocal row and column $\ell_2$-norm diagonal rescaling weights
$(\boldsymbol{\Lambda}_{\mathbf{x}}, \boldsymbol{\Lambda}_{\mathbf{y}})$ with unit fallback on
zero rows or columns. -/
def svmDiagWeights {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) :
    ∀ k : Fin 2, Fin (svmDim dx n k) → ℝ
  | 0 => fun j ↦ if 0 < svmRowNorm A b j then (svmRowNorm A b j)⁻¹ else 1
  | 1 => fun i ↦ if 0 < svmColNorm A b i then (svmColNorm A b i)⁻¹ else 1

theorem svmDiagWeights_def {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) :
    svmDiagWeights A b = fun (k : Fin 2) ↦ match k with
      | 0 => fun j ↦ if 0 < svmRowNorm A b j then (svmRowNorm A b j)⁻¹ else 1
      | 1 => fun i ↦ if 0 < svmColNorm A b i then (svmColNorm A b i)⁻¹ else 1 := by rfl

@[simp, grind =]
theorem svmDiagWeights_zero {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (j : Fin dx) :
    svmDiagWeights A b 0 j =
      if 0 < svmRowNorm A b j then (svmRowNorm A b j)⁻¹ else 1 := by rfl

@[simp, grind =]
theorem svmDiagWeights_one {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (i : Fin n) :
    svmDiagWeights A b 1 i =
      if 0 < svmColNorm A b i then (svmColNorm A b i)⁻¹ else 1 := by rfl

/-! ### Verification of Standing Assumptions on the Elastic-Net SVM Model -/

/-- Strict positivity of all diagonal entries of `svmDiagWeights A b`. -/
theorem isPosBlockDiag_svmDiagWeights {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) : IsPosBlockDiag (svmDiagWeights A b) := by
  rw [isPosBlockDiag_iff]
  intro k
  fin_cases k
  · intro j
    change 0 < svmDiagWeights A b 0 j
    rw [svmDiagWeights_zero]
    split_ifs with h
    · exact inv_pos.mpr h
    · exact zero_lt_one
  · intro i
    change 0 < svmDiagWeights A b 1 i
    rw [svmDiagWeights_one]
    split_ifs with h
    · exact inv_pos.mpr h
    · exact zero_lt_one

/-- Skew-symmetry of the bilinear coupling in `svmOperator`:
$\langle \mathbf{F}(\mathbf{u}) - \mathbf{F}(\mathbf{v}), \mathbf{u} - \mathbf{v} \rangle = 0$
for all $\mathbf{u}, \mathbf{v}$. -/
theorem inner_svmOperator_sub_self {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ)
    (u v : TotalVec (svmDim dx n)) :
    ⟪svmOperator A b u - svmOperator A b v, u - v⟫_ℝ = 0 := by
  rw [inner_totalVec_svmDim]
  simp only [blockExtract_sub, blockExtract_svmOperator_zero, blockExtract_svmOperator_one]
  have h0 : (n : ℝ)⁻¹ • (svmScaledMatrix A b).toEuclideanLin (blockExtract u 1) -
      (n : ℝ)⁻¹ • (svmScaledMatrix A b).toEuclideanLin (blockExtract v 1) =
      (n : ℝ)⁻¹ • (svmScaledMatrix A b).toEuclideanLin (blockExtract u 1 - blockExtract v 1) := by
    rw [← smul_sub, ← map_sub]
  have hsub : (svmOnes n - (svmScaledMatrix A b)ᵀ.toEuclideanLin (blockExtract u 0)) -
      (svmOnes n - (svmScaledMatrix A b)ᵀ.toEuclideanLin (blockExtract v 0)) =
      -((svmScaledMatrix A b)ᵀ.toEuclideanLin (blockExtract u 0 - blockExtract v 0)) := by
    rw [map_sub]; abel
  have h1 : (n : ℝ)⁻¹ • (svmOnes n - (svmScaledMatrix A b)ᵀ.toEuclideanLin (blockExtract u 0)) -
      (n : ℝ)⁻¹ • (svmOnes n - (svmScaledMatrix A b)ᵀ.toEuclideanLin (blockExtract v 0)) =
      -((n : ℝ)⁻¹ • (svmScaledMatrix A b)ᵀ.toEuclideanLin
        (blockExtract u 0 - blockExtract v 0)) := by
    rw [← smul_sub, hsub, smul_neg]
  rw [h0, h1, real_inner_smul_left, inner_neg_left, real_inner_smul_left, real_inner_comm,
    Matrix.inner_toEuclideanLin_eq_inner_transpose]
  ring

/-- Global monotonicity of `svmOperator A b` on `TotalVec (svmDim dx n)`. -/
theorem isMonotoneOperatorOn_svmOperator {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) : GameTheory.IsMonotoneOperatorOn Set.univ (svmOperator A b) := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro u _ v _
  rw [inner_svmOperator_sub_self]

private lemma convexOn_svmPrimalRegReal {dx : ℕ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin dx) ↦
      lam₁ * (∑ j : Fin dx, |x.ofLp j|) + (lam₂ / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hl1 : ∑ j : Fin dx, |(a • x + b • y).ofLp j| ≤
      a * (∑ j : Fin dx, |x.ofLp j|) + b * (∑ j : Fin dx, |y.ofLp j|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      |a * x.ofLp j + b * y.ofLp j| ≤ |a * x.ofLp j| + |b * y.ofLp j| := abs_add_le _ _
      _ = a * |x.ofLp j| + b * |y.ofLp j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hb_eq : b = 1 - a := by linarith
  have hcomb := norm_sq_affine_comb x y a
  rw [← hb_eq] at hcomb
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  have hl2 : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl1 hlam₁]

private lemma isClosed_svmDualBox (n : ℕ) :
    IsClosed {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0} := by
  have heq : {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0} =
      ⋂ i : Fin n, (EuclideanSpace.proj i) ⁻¹' Set.Icc (-1 : ℝ) 0 := by
    ext y; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- Standing block-separable regularity and weighted convexity (`μ = 0`) for the elastic-net SVM
regularizer `svmBlockReg dx n lam₁ lam₂` whenever $\lambda_1 \ge 0$ and $\lambda_2 \ge 0$. -/
theorem blockStronglyConvexReg_svmBlockReg {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    BlockStronglyConvexReg (svmDiagWeights A b) (svmBlockReg dx n lam₁ lam₂) 0 where
  posDiag := isPosBlockDiag_svmDiagWeights A b
  mu_nonneg := le_rfl
  proper i := by
    fin_cases i
    · dsimp only [svmBlockReg]
      exact TauCeti.isProper_coe _
    · dsimp only [svmBlockReg]
      rw [TauCeti.isProper_iff]
      refine ⟨fun y ↦ ?_, ⟨0, ?_⟩⟩
      · rw [svmDualReg_def]; split_ifs <;> simp
      · have h0 : ∀ k : Fin n, (0 : EuclideanSpace ℝ (Fin n)).ofLp k ∈ Set.Icc (-1 : ℝ) 0 :=
          fun _ ↦ ⟨by norm_num, le_rfl⟩
        rw [svmDualReg_def, ite_eq_left_iff.mpr (fun hc ↦ absurd h0 hc)]
        exact EReal.zero_ne_top
  convex_epigraph i := by
    fin_cases i
    · dsimp only [svmBlockReg]
      have h1 := (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
        (u := fun x : EuclideanSpace ℝ (Fin dx) ↦
          lam₁ * (∑ j : Fin dx, |x.ofLp j|) + (lam₂ / 2) * ‖x‖ ^ 2)).mp
        (convexOn_svmPrimalRegReal hlam₁ hlam₂)
      simpa only [Set.mem_univ, ↓reduceIte, svmPrimalReg_def] using h1
    · dsimp only [svmBlockReg]
      let Ω : Set (EuclideanSpace ℝ (Fin n)) :=
        {y | ∀ k : Fin n, y.ofLp k ∈ Set.Icc (-1 : ℝ) 0}
      have hconvΩ : Convex ℝ Ω := by
        intro y₁ hy₁ y₂ hy₂ a c ha hc hac k
        exact (convex_Icc (-1 : ℝ) 0) (hy₁ k) (hy₂ k) ha hc hac
      have hcvx : ConvexOn ℝ Ω (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) :=
        ⟨hconvΩ, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
      have h1 := (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Ω)
        (u := fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))).mp hcvx
      simpa only [Ω, Set.mem_ofPred_eq, EReal.coe_zero, svmDualReg_def] using h1
  lsc i := by
    fin_cases i
    · dsimp only [svmBlockReg]
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin dx) ↦
          lam₁ * (∑ j : Fin dx, |x.ofLp j|) + (lam₂ / 2) * ‖x‖ ^ 2) := by
        rw [← continuousOn_univ]
        exact (convexOn_svmPrimalRegReal hlam₁ hlam₂).continuousOn isOpen_univ
      exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
    · dsimp only [svmBlockReg]
      let Ω : Set (EuclideanSpace ℝ (Fin n)) :=
        {y | ∀ k : Fin n, y.ofLp k ∈ Set.Icc (-1 : ℝ) 0}
      have hclosed : IsClosed Ω := isClosed_svmDualBox n
      intro y a ha
      by_cases ha0 : a < 0
      · refine Filter.Eventually.of_forall fun z ↦ lt_of_lt_of_le ha0 ?_
        rw [svmDualReg_def]; split_ifs <;> simp
      · have hy : y ∉ Ω := fun hyΩ ↦ ha0 (by
          have hy' : ∀ i : Fin n, y.ofLp i ∈ Set.Icc (-1 : ℝ) 0 := hyΩ
          change a < svmDualReg n y at ha
          rwa [svmDualReg_def, ite_eq_left_iff.mpr (fun hc ↦ absurd hy' hc)] at ha)
        have hatop : a < ⊤ := lt_of_lt_of_le ha le_top
        filter_upwards [hclosed.isOpen_compl.mem_nhds hy] with z hz
        have hz' : ¬ ∀ k : Fin n, z.ofLp k ∈ Set.Icc (-1 : ℝ) 0 := hz
        simpa only [svmDualReg_def, hz', ↓reduceIte] using hatop
  subgrad_strongConvex i u v ζ hζ hu := by
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (BlockVec (svmDim dx n) i)) hζ hu
    rw [innerₗ_apply_apply, real_inner_comm] at hsub
    linarith

private def svmLipFactor0 {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) :
    Matrix (Fin dx) (BlockIdx (svmDim dx n)) ℝ :=
  Matrix.of fun j p ↦
    match p with
    | ⟨0, _⟩ => 0
    | ⟨1, i⟩ => (n : ℝ)⁻¹ * Real.sqrt ((svmDiagWeights A b 0 j)⁻¹) * svmScaledMatrix A b j i

private def svmLipFactor1 {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) :
    Matrix (Fin n) (BlockIdx (svmDim dx n)) ℝ :=
  Matrix.of fun i p ↦
    match p with
    | ⟨0, j⟩ => -((n : ℝ)⁻¹ * Real.sqrt ((svmDiagWeights A b 1 i)⁻¹) * svmScaledMatrix A b j i)
    | ⟨1, _⟩ => 0

/-- Exact block-wise Lipschitz Gram matrices $(\mathbf{Q}^0, \mathbf{Q}^1)$ for `svmOperator A b`
with respect to `svmDiagWeights A b`. -/
def svmLipschitzMatrix {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ) (b : Fin n → ℝ) :
    Fin 2 → Matrix (BlockIdx (svmDim dx n)) (BlockIdx (svmDim dx n)) ℝ
  | 0 => (svmLipFactor0 A b)ᵀ * svmLipFactor0 A b
  | 1 => (svmLipFactor1 A b)ᵀ * svmLipFactor1 A b

/-- Positive semidefiniteness of `svmLipschitzMatrix A b k` for every block
$k \in \mathrm{Fin}\, 2$. -/
theorem posSemidef_svmLipschitzMatrix {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) (k : Fin 2) : (svmLipschitzMatrix A b k).PosSemidef := by
  fin_cases k
  · simpa only [svmLipschitzMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (svmLipFactor0 A b)
  · simpa only [svmLipschitzMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (svmLipFactor1 A b)

/-- Exact global Mahalanobis seminorm identity
$\|\mathbf{F}^k(\mathbf{u}) - \mathbf{F}^k(\mathbf{v})\|_{\boldsymbol{\Lambda}_k^{-1}} =
\|\mathbf{u} - \mathbf{v}\|_{\mathbf{Q}^k}$ for `svmOperator A b`. -/
theorem weightedNorm_svmOperator_sub_eq {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) (k : Fin 2) (u v : TotalVec (svmDim dx n)) :
    Matrix.weightedNorm (blockDiagInv (svmDiagWeights A b) k)
      (blockOp (svmOperator A b) k u - blockOp (svmOperator A b) k v) =
      Matrix.weightedNorm (svmLipschitzMatrix A b k) (u - v) := by
  have hlam := isPosBlockDiag_svmDiagWeights A b
  have hlam' := isPosBlockDiag_iff.mp hlam
  have hsq : Matrix.weightedNorm (blockDiagInv (svmDiagWeights A b) k)
        (blockOp (svmOperator A b) k u - blockOp (svmOperator A b) k v) ^ 2 =
      Matrix.weightedNorm (svmLipschitzMatrix A b k) (u - v) ^ 2 := by
    rw [weightedNorm_blockDiagInv_sq hlam]
    fin_cases k
    · change ∑ j : Fin dx, (svmDiagWeights A b 0 j)⁻¹ *
          (blockOp (svmOperator A b) 0 u - blockOp (svmOperator A b) 0 v).ofLp j ^ 2 =
        Matrix.weightedNorm ((svmLipFactor0 A b)ᵀ * svmLipFactor0 A b) (u - v) ^ 2
      rw [Matrix.weightedNorm_eq_norm_toEuclideanLin rfl, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hcoord : ((svmLipFactor0 A b).toEuclideanLin (u - v)).ofLp j =
          Real.sqrt ((svmDiagWeights A b 0 j)⁻¹) *
            (blockOp (svmOperator A b) 0 u - blockOp (svmOperator A b) 0 v).ofLp j := by
        rw [blockOp_def, blockOp_def, WithLp.ofLp_sub, Pi.sub_apply,
          blockExtract_svmOperator_zero_ofLp, blockExtract_svmOperator_zero_ofLp]
        simp only [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, sum_blockIdx_svmDim,
          svmLipFactor0, Matrix.of_apply, zero_mul, sub_self, Finset.sum_const_zero, zero_add,
          WithLp.ofLp_sub, Pi.sub_apply, svmScaledMatrix_apply, blockExtract_ofLp, mul_sub,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hcoord, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hlam' 0 j).le)]
    · change ∑ i : Fin n, (svmDiagWeights A b 1 i)⁻¹ *
          (blockOp (svmOperator A b) 1 u - blockOp (svmOperator A b) 1 v).ofLp i ^ 2 =
        Matrix.weightedNorm ((svmLipFactor1 A b)ᵀ * svmLipFactor1 A b) (u - v) ^ 2
      rw [Matrix.weightedNorm_eq_norm_toEuclideanLin rfl, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hcoord : ((svmLipFactor1 A b).toEuclideanLin (u - v)).ofLp i =
          Real.sqrt ((svmDiagWeights A b 1 i)⁻¹) *
            (blockOp (svmOperator A b) 1 u - blockOp (svmOperator A b) 1 v).ofLp i := by
        rw [blockOp_def, blockOp_def, WithLp.ofLp_sub, Pi.sub_apply,
          blockExtract_svmOperator_one_ofLp, blockExtract_svmOperator_one_ofLp]
        simp only [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, sum_blockIdx_svmDim,
          svmLipFactor1, Matrix.of_apply, zero_mul, sub_self, Finset.sum_const_zero, add_zero,
          svmScaledMatrix_apply, WithLp.ofLp_sub, Pi.sub_apply, blockExtract_ofLp,
          sub_sub_sub_cancel_left, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hcoord, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hlam' 1 i).le)]
  nlinarith [Matrix.weightedNorm_nonneg (blockDiagInv (svmDiagWeights A b) k)
      (blockOp (svmOperator A b) k u - blockOp (svmOperator A b) k v),
    Matrix.weightedNorm_nonneg (svmLipschitzMatrix A b k) (u - v)]

/-- Vanishing of the block-truncated Lipschitz matrix $\widehat{\mathbf{Q}}^1$ on the dual block,
reflecting that $\mathbf{F}^1(\mathbf{x}, \mathbf{y})$ depends only on the already-updated primal
block $\mathbf{x}$. -/
theorem truncateFirstBlocks_svmLipschitzMatrix_one {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) :
    truncateFirstBlocks (svmLipschitzMatrix A b 1) 1 = 0 := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  rw [truncateFirstBlocks_apply, Matrix.zero_apply]
  split_ifs with h
  · obtain ⟨hk₁, hk₂⟩ := h
    obtain rfl : k₁ = 1 := le_antisymm (Fin.is_le k₁) hk₁
    obtain rfl : k₂ = 1 := le_antisymm (Fin.is_le k₂) hk₂
    change ((svmLipFactor1 A b)ᵀ * svmLipFactor1 A b) ⟨1, l₁⟩ ⟨1, l₂⟩ = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [svmLipFactor1]
  · rfl

/-- Verification of `LocalBlockLipschitzOp` for `svmOperator A b` with respect to
`svmDiagWeights A b` for every feature matrix `A` and label vector `b`. -/
theorem localBlockLipschitzOp_svmOperator {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) : LocalBlockLipschitzOp (svmDiagWeights A b) (svmOperator A b) := by
  rw [localBlockLipschitzOp_def]
  intro C _
  exact ⟨svmLipschitzMatrix A b, posSemidef_svmLipschitzMatrix A b,
    fun k u _ v _ ↦ (weightedNorm_svmOperator_sub_eq A b k u v).le⟩

/-- Cyclic delayed-operator bound on the two-block SVM model: because $\widehat{\mathbf{Q}}^1 = 0$,
the delayed cyclic discrepancy $\|\mathbf{F}(\mathbf{u}) -
\widetilde{\mathbf{F}}(\mathbf{u}, \mathbf{v})\|_{\boldsymbol{\Lambda}^{-1}}$ is controlled solely
by the primal-block Gram matrix $\mathbf{Q}^0$. -/
theorem weightedNorm_delayedCyclicOp_svmOperator_le {dx n : ℕ} (A : Matrix (Fin n) (Fin dx) ℝ)
    (b : Fin n → ℝ) (u v : TotalVec (svmDim dx n)) :
    Matrix.weightedNorm (concatDiagInv (svmDiagWeights A b))
      (svmOperator A b u - delayedCyclicOp (svmOperator A b) u v) ≤
      Matrix.weightedNorm (svmLipschitzMatrix A b 0) (u - v) := by
  have hsq := weightedNorm_delayedCyclicOp_sq_le_sum_truncateFirstBlocks
    (isPosBlockDiag_svmDiagWeights A b) (posSemidef_svmLipschitzMatrix A b)
    (fun k ↦ (weightedNorm_svmOperator_sub_eq A b k u (cyclicHybrid u v k)).le)
  have htrunc0 : truncateFirstBlocks (svmLipschitzMatrix A b 0) 0 = svmLipschitzMatrix A b 0 := by
    ext p q
    simp [truncateFirstBlocks_apply]
  have hnorm0 : Matrix.weightedNorm (0 : Matrix (BlockIdx (svmDim dx n))
      (BlockIdx (svmDim dx n)) ℝ) (u - v) = 0 := by
    simp [Matrix.weightedNorm_def]
  rw [Fin.sum_univ_two, htrunc0, truncateFirstBlocks_svmLipschitzMatrix_one, hnorm0] at hsq
  have hsq' : Matrix.weightedNorm (concatDiagInv (svmDiagWeights A b))
      (svmOperator A b u - delayedCyclicOp (svmOperator A b) u v) ^ 2 ≤
      Matrix.weightedNorm (svmLipschitzMatrix A b 0) (u - v) ^ 2 := by linarith
  nlinarith [Matrix.weightedNorm_nonneg (concatDiagInv (svmDiagWeights A b))
      (svmOperator A b u - delayedCyclicOp (svmOperator A b) u v),
    Matrix.weightedNorm_nonneg (svmLipschitzMatrix A b 0) (u - v)]

/-- Strict attenuation interval $\omega_k \in (\rho\beta, 1)$ whenever $\mu > 0$ and $a_k > 0$. -/
theorem aducaOmega_mem_Ioo_of_pos {β γ ρ μ aVal : ℝ} (hp : ValidHyperparams β γ ρ)
    (hμ : 0 < μ) (ha : 0 < aVal) :
    aducaOmega ρ β μ aVal ∈ Set.Ioo (ρ * β) 1 := by
  refine ⟨rho_mul_beta_lt_aducaOmega hp hμ.le ha, ?_⟩
  rw [aducaOmega_eq_one_sub hμ.le ha.le]
  have hsub : 0 < 1 - ρ * β := sub_pos.mpr hp.rho_mul_beta_lt_one
  have hpos : 0 < (1 - ρ * β) * μ * aVal / (1 + μ * aVal) := by positivity
  linarith

/-- Admissibility of all three ablation hyperparameter triples
$(\beta, \gamma, \rho) \in \{(7/10, 1/20, 13/10), (4/5, 1/5, 6/5), (9/10, 3/10, 11/10)\}$. -/
theorem validHyperparams_ablation_regimes :
    ValidHyperparams (7 / 10) (1 / 20) (13 / 10) ∧
      ValidHyperparams (4 / 5) (1 / 5) (6 / 5) ∧
      ValidHyperparams (9 / 10) (3 / 10) (11 / 10) := by
  have h5 : Real.sqrt 5 < 12 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, validHyperparams_default, ?_⟩ <;>
    · rw [validHyperparams_iff]
      refine ⟨by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Non-Degenerate Two-Block SVM Witness and Joint Assumption Satisfaction -/

/-- Concrete $2 \times 2$ binary-classification feature matrix
$\mathbf{A} = \mathrm{diag}(1, -1)$ with one positive-class and one negative-class example. -/
def svmWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- Concrete binary class labels $\mathbf{b} = (1, -1) \in \{\pm 1\}^2$. -/
def svmWitnessLabels : Fin 2 → ℝ := ![1, -1]

/-- Closed-form saddle-point solution $\mathbf{u}^* = ((1, 1), (-1/2500, -1/2500))$ for the
$2 \times 2$ elastic-net SVM instance with regularization parameters
$\lambda_1 = 10^{-4}$ and $\lambda_2 = 10^{-4}$. -/
def svmWitnessSol : TotalVec (svmDim 2 2) :=
  svmPair (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 fun _ ↦ (-1 / 2500 : ℝ))

/-- Exact GMVI optimality of `svmWitnessSol` for the concrete $2 \times 2$ elastic-net SVM
instance with $\lambda_1 = 10^{-4}$ and $\lambda_2 = 10^{-4}$. -/
theorem isGMVISolution_svmWitnessSol :
    IsGMVISolution (svmOperator svmWitnessMatrix svmWitnessLabels)
      (blockSumEReal (svmBlockReg 2 2 (1 / 10000) (1 / 10000))) svmWitnessSol := by
  rw [svmWitnessSol, isGMVISolution_svm_iff_isSVMSaddlePoint, isSVMSaddlePoint_def]
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun y _ ↦ ?_, fun x ↦ ?_⟩
  · simp only [svmLagrangian_def, Fin.sum_univ_two, svmWitnessMatrix, svmWitnessLabels,
      Matrix.diagonal_apply]
    norm_num
  · simp only [svmLagrangian_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_two, svmWitnessMatrix, svmWitnessLabels, Matrix.diagonal_apply]
    norm_num
    have ha0 : x.ofLp 0 ≤ |x.ofLp 0| := le_abs_self _
    have ha1 : x.ofLp 1 ≤ |x.ofLp 1| := le_abs_self _
    have hs0 : 0 ≤ (x.ofLp 0 - 1) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ (x.ofLp 1 - 1) ^ 2 := sq_nonneg _
    nlinarith

/-- Joint non-vacuity of `MonotoneSolvableVI`, `BlockStronglyConvexReg`, and
`LocalBlockLipschitzOp` on the same non-degenerate two-block ($m = 2$, $d_x = 2$, $n = 2$)
elastic-net SVM instance with $\lambda_1 = 10^{-4}$ and $\lambda_2 = 10^{-4}$, where the operator
is non-constant, the regularizer takes both finite nonzero values and `⊤`, and both primal and
dual components of the closed-form GMVI solution are nonzero. -/
theorem svm_joint_standing_assumptions_nonvacuous :
    let A := svmWitnessMatrix
    let b := svmWitnessLabels
    let lam := svmDiagWeights A b
    let F := svmOperator A b
    let gBlock := svmBlockReg 2 2 (1 / 10000) (1 / 10000)
    let g := blockSumEReal gBlock
    MonotoneSolvableVI F g ∧
      BlockStronglyConvexReg lam gBlock 0 ∧
      LocalBlockLipschitzOp lam F ∧
      blockExtract svmWitnessSol 0 ≠ 0 ∧
      blockExtract svmWitnessSol 1 ≠ 0 ∧
      F 0 ≠ F svmWitnessSol ∧
      (∃ u, g u ≠ ⊤ ∧ g u ≠ 0) ∧
      (∃ u, g u = ⊤) := by
  dsimp only
  refine ⟨⟨isMonotoneOperatorOn_svmOperator _ _, ⟨svmWitnessSol, isGMVISolution_svmWitnessSol⟩⟩,
    blockStronglyConvexReg_svmBlockReg _ _ (by norm_num) (by norm_num),
    localBlockLipschitzOp_svmOperator _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    norm_num [svmWitnessSol] at h
  · intro h1
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h1
    norm_num [svmWitnessSol] at h
  · intro hF
    have h := congrArg (fun u : TotalVec (svmDim 2 2) ↦ (blockExtract u 0).ofLp (0 : Fin 2)) hF
    rw [blockExtract_svmOperator_zero_ofLp, blockExtract_svmOperator_zero_ofLp] at h
    norm_num [Fin.sum_univ_two, svmWitnessSol, svmWitnessMatrix, svmWitnessLabels] at h
  · refine ⟨svmWitnessSol, ?_, ?_⟩
    · have hy : ∀ i : Fin 2,
          (WithLp.toLp 2 fun _ : Fin 2 ↦ (-1 / 2500 : ℝ)).ofLp i ∈ Set.Icc (-1 : ℝ) 0 :=
        fun _ ↦ ⟨by norm_num, by norm_num⟩
      rw [blockSumEReal_def, Fin.sum_univ_two, svmWitnessSol, blockExtract_svmPair_zero,
        blockExtract_svmPair_one, svmBlockReg_zero, svmBlockReg_one, svmPrimalReg_def,
        svmDualReg_def, ite_eq_left_iff.mpr (fun hc ↦ absurd hy hc), add_zero]
      exact EReal.coe_ne_top _
    · have hy : ∀ i : Fin 2,
          (WithLp.toLp 2 fun _ : Fin 2 ↦ (-1 / 2500 : ℝ)).ofLp i ∈ Set.Icc (-1 : ℝ) 0 :=
        fun _ ↦ ⟨by norm_num, by norm_num⟩
      rw [blockSumEReal_def, Fin.sum_univ_two, svmWitnessSol, blockExtract_svmPair_zero,
        blockExtract_svmPair_one, svmBlockReg_zero, svmBlockReg_one, svmPrimalReg_def,
        svmDualReg_def, ite_eq_left_iff.mpr (fun hc ↦ absurd hy hc), add_zero]
      refine EReal.coe_ne_zero.mpr ?_
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      norm_num
  · refine ⟨svmPair 0 (svmOnes 2), ?_⟩
    rw [blockSumEReal_def, Fin.sum_univ_two, blockExtract_svmPair_zero, blockExtract_svmPair_one,
      svmBlockReg_zero, svmBlockReg_one, svmPrimalReg_def, svmDualReg_def]
    have hnot : ¬ ∀ i : Fin 2, (svmOnes 2).ofLp i ∈ Set.Icc (-1 : ℝ) 0 := by
      intro h; have := (h 0).2; norm_num [svmOnes_ofLp] at this
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

end Papers.arxiv_2603_29128

end
