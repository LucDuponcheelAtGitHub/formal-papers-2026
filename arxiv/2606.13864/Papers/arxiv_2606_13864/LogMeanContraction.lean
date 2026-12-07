module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "The
   Generalized Fisher Transformation: Finite-Sample Properties and Inference", arXiv:2606.13864
   (v1), https://arxiv.org/abs/2606.13864. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import Papers.arxiv_2606_13864.Basic

/-!
# Logarithmic-Mean Contraction and Matrix-Exponential Jacobian

This module formalizes the logarithmic mean of two positive real numbers, its geometric-mean lower
bound and arithmetic-mean upper bound, the spectral representation
$A_C = \partial\mathrm{vec}(C) / \partial\mathrm{vec}(\log C) = (Q \otimes Q)\Xi(Q' \otimes Q')$
(`eq:Aeig`) of the matrix-exponential Jacobian, commutation of $A_C$ and $A_C^{-1}$ with the
commutation matrix $K_n$ and symmetrizer $N_n$, and Lemma A.2 (`lem:logmean`),
$A_C^{-1}(C \otimes C)A_C^{-1} \preceq I_{n^2}$ and
$\|A_C^{-1}(C^{1/2} \otimes C^{1/2})\|_2 \le 1$, from `arXiv:2606.13864v1` (*The Generalized Fisher
Transformation: Finite-Sample Properties and Inference* by Ilya Archakov and Peter Reinhard Hansen).

## Main declarations

* `Papers.«arxiv-2606.13864».logMean`, `Papers.«arxiv-2606.13864».sqrt_mul_le_logMean`,
  `Papers.«arxiv-2606.13864».logMean_le_add_div_two`,
  `Papers.«arxiv-2606.13864».mul_div_logMean_sq_le_one`,
  `Papers.«arxiv-2606.13864».one_sub_mul_div_logMean_sq_bounds`,
  `Papers.«arxiv-2606.13864».add_div_two_mul_logMean_sub_one_bounds`: logarithmic mean and its
  geometric, arithmetic, and quadratic defect bounds.
* `Papers.«arxiv-2606.13864».symmEigenvectorMatrix`, `Papers.«arxiv-2606.13864».symmEigenvalues`,
  `Papers.«arxiv-2606.13864».xiMatrix`, `Papers.«arxiv-2606.13864».xiInvMatrix`,
  `Papers.«arxiv-2606.13864».expJacobian`, `Papers.«arxiv-2606.13864».contractionDiag`: spectral
  representation $A_C = (Q \otimes Q)\Xi(Q' \otimes Q')$ and diagonal contraction matrix $D_C$.
* `Papers.«arxiv-2606.13864».expJacobian_inv_mul_kronecker_mul_inv_le_one`,
  `Papers.«arxiv-2606.13864».posSemidef_one_sub_expJacobian_inv_mul_kronecker_mul_inv`,
  `Papers.«arxiv-2606.13864».l2_opNorm_expJacobian_inv_mul_covSqrt_kronecker_le_one`: Lemma A.2
  (`lem:logmean`), $A_C^{-1}(C \otimes C)A_C^{-1} \preceq I_{n^2}$ and
  $\|A_C^{-1}(C^{1/2} \otimes C^{1/2})\|_2 \le 1$.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Appendix A (Lemma A.2, Eq. (5), lines 791–821) and lines 838, 848:
    spectral representation of $A_C$, commutation with $K_n$ and $N_n$, and the logarithmic-mean
    contraction $A_C^{-1}(C \otimes C)A_C^{-1} \preceq I_{n^2}$.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Kronecker MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_13864

/-! ### 1. Logarithmic mean and geometric/arithmetic mean inequalities (`lem:logmean`) -/

/-- The logarithmic mean of two real numbers $a$ and $b$, equal to $a$ when $a = b$ and to
$(a - b) / (\log a - \log b)$ when $a \ne b$ (reusing canonical `Real.logMean`). -/
abbrev logMean : ℝ → ℝ → ℝ := Real.logMean

theorem logMean_def (a b : ℝ) :
    logMean a b = if a = b then a else (a - b) / (Real.log a - Real.log b) :=
  Real.logMean_def a b

/-- The logarithmic mean of $a$ with itself is $a$. -/
theorem logMean_self (a : ℝ) : logMean a a = a :=
  Real.logMean_self a

/-- For $a \ne b$, the logarithmic mean equals $(a - b) / (\log a - \log b)$. -/
theorem logMean_of_ne {a b : ℝ} (h : a ≠ b) :
    logMean a b = (a - b) / (Real.log a - Real.log b) :=
  Real.logMean_of_ne h

/-- The logarithmic mean is symmetric in its two arguments. -/
theorem logMean_comm (a b : ℝ) : logMean a b = logMean b a :=
  Real.logMean_comm a b

/-- For $0 < a$ and $0 < b$, the logarithmic mean $\mathrm{logMean}(a, b)$ is strictly positive. -/
theorem logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b :=
  Real.logMean_pos ha hb

/-- The logarithmic mean of two positive real numbers is bounded below by their geometric mean:
$\sqrt{a b} \le \mathrm{logMean}(a, b)$. -/
theorem sqrt_mul_le_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) ≤ logMean a b :=
  Real.sqrt_mul_le_logMean ha hb

/-- The logarithmic mean of two positive real numbers is bounded above by their arithmetic mean:
$\mathrm{logMean}(a, b) \le (a + b) / 2$. -/
theorem logMean_le_add_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b ≤ (a + b) / 2 :=
  Real.logMean_le_arithMean ha hb

/-- For $0 < a$ and $0 < b$, the logarithmic-mean contraction ratio $a b / \mathrm{logMean}(a, b)^2$
is strictly positive. -/
theorem zero_lt_mul_div_logMean_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b / (logMean a b) ^ 2 := by
  have hpos : 0 < logMean a b := logMean_pos ha hb
  positivity

/-- For $0 < a$ and $0 < b$, the logarithmic-mean contraction ratio satisfies
$a b / \mathrm{logMean}(a, b)^2 \le 1$. -/
theorem mul_div_logMean_sq_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b / (logMean a b) ^ 2 ≤ 1 := by
  have hpos : 0 < logMean a b := logMean_pos ha hb
  have hle : Real.sqrt (a * b) ≤ logMean a b := sqrt_mul_le_logMean ha hb
  rw [div_le_one (sq_pos_of_pos hpos)]
  have hsq : (Real.sqrt (a * b)) ^ 2 ≤ (logMean a b) ^ 2 :=
     pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rwa [Real.sq_sqrt (mul_pos ha hb).le] at hsq

/-- Quadratic upper bound on the logarithmic-mean contraction defect: for $0 < a$ and $0 < b$,
$0 \le 1 - a b / \mathrm{logMean}(a, b)^2 \le (a - b)^2 / (4 a b)$. -/
theorem one_sub_mul_div_logMean_sq_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ 1 - a * b / (logMean a b) ^ 2 ∧
      1 - a * b / (logMean a b) ^ 2 ≤ (a - b) ^ 2 / (4 * a * b) := by
  refine ⟨sub_nonneg.mpr (mul_div_logMean_sq_le_one ha hb), ?_⟩
  have hLM_pos : 0 < logMean a b := logMean_pos ha hb
  have hAM : logMean a b ≤ (a + b) / 2 := logMean_le_add_div_two ha hb
  have hsq : (logMean a b) ^ 2 ≤ ((a + b) / 2) ^ 2 :=
    pow_le_pow_left₀ hLM_pos.le hAM 2
  have hdiv : a * b / ((a + b) / 2) ^ 2 ≤ a * b / (logMean a b) ^ 2 :=
    div_le_div_of_nonneg_left (mul_pos ha hb).le (sq_pos_of_pos hLM_pos) hsq
  have h1 : 1 - a * b / (logMean a b) ^ 2 ≤ 1 - a * b / ((a + b) / 2) ^ 2 := by linarith
  have hadd_pos : 0 < a + b := add_pos ha hb
  have h2 : 1 - a * b / ((a + b) / 2) ^ 2 = (a - b) ^ 2 / (a + b) ^ 2 := by
    field_simp [hadd_pos.ne']
    ring
  have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by
    have : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    linarith
  have h3 : (a - b) ^ 2 / (a + b) ^ 2 ≤ (a - b) ^ 2 / (4 * a * b) :=
    div_le_div_of_nonneg_left (sq_nonneg (a - b)) (by positivity) h4ab
  exact h1.trans (h2.le.trans h3)

/-- Quadratic upper bound on the arithmetic-to-logarithmic mean ratio defect: for $0 < a$ and
$0 < b$, $0 \le (a + b) / (2\,\mathrm{logMean}(a, b)) - 1 \le (a - b)^2 / (4 a b)$. -/
theorem add_div_two_mul_logMean_sub_one_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a + b) / (2 * logMean a b) - 1 ∧
      (a + b) / (2 * logMean a b) - 1 ≤ (a - b) ^ 2 / (4 * a * b) := by
  have hLM_pos : 0 < logMean a b := logMean_pos ha hb
  have hAM : logMean a b ≤ (a + b) / 2 := logMean_le_add_div_two ha hb
  have hGM : Real.sqrt (a * b) ≤ logMean a b := sqrt_mul_le_logMean ha hb
  have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hnn : 0 ≤ (a + b) / (2 * logMean a b) - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨hnn, ?_⟩
  have h1 : (a + b) / (2 * logMean a b) ≤ (a + b) / (2 * Real.sqrt (a * b)) :=
    div_le_div_of_nonneg_left (add_pos ha hb).le (by positivity) (by linarith)
  let u : ℝ := (a + b) / (2 * Real.sqrt (a * b))
  have hu_ge : 1 ≤ u := by
    dsimp [u]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hu_sq : u ^ 2 - 1 = (a - b) ^ 2 / (4 * a * b) := by
    dsimp [u]
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos ha hb).le]
    have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
    field_simp [hab]
    ring
  have hu_le : u - 1 ≤ u ^ 2 - 1 := by nlinarith
  calc (a + b) / (2 * logMean a b) - 1
    _ ≤ u - 1 := sub_le_sub_right h1 1
    _ ≤ u ^ 2 - 1 := hu_le
    _ = (a - b) ^ 2 / (4 * a * b) := hu_sq

/-! ### 2. Spectral representation of $A_C = \partial\mathrm{vec}(C)/\partial\mathrm{vec}(\log C)$
(`eq:Aeig`, lines 803–809) and Lemma A.2 (`lem:logmean`, lines 791–821) -/

/-- Orthogonal eigenvector matrix $Q$ of a symmetric matrix $C \in \mathbb{R}^{n \times n}$,
extracted from `Matrix.IsHermitian.eigenvectorUnitary` when $C$ is symmetric and defaulting to
$I_n$ otherwise. -/
@[expose]
def symmEigenvectorMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if h : C.IsHermitian then (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) else 1

theorem symmEigenvectorMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    symmEigenvectorMatrix C =
      if h : C.IsHermitian then (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) else 1 :=
  rfl

/-- Real eigenvalue vector $\lambda$ of a symmetric matrix $C \in \mathbb{R}^{n \times n}$,
extracted from `Matrix.IsHermitian.eigenvalues` when $C$ is symmetric and defaulting to $1$
otherwise. -/
@[expose]
def symmEigenvalues {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  if h : C.IsHermitian then h.eigenvalues else fun _ ↦ 1

theorem symmEigenvalues_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    symmEigenvalues C = if h : C.IsHermitian then h.eigenvalues else fun _ ↦ 1 :=
  rfl

theorem symmEigenvalues_of_isHermitian {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) :
    symmEigenvalues C = hC.eigenvalues := by
  dsimp [symmEigenvalues]
  split_ifs
  rfl

/-- The eigenvector matrix $Q = \mathrm{symmEigenvectorMatrix}(C)$ satisfies $Q' Q = I_n$. -/
@[simp, grind =]
theorem symmEigenvectorMatrix_transpose_mul_self {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (symmEigenvectorMatrix C)ᵀ * symmEigenvectorMatrix C = 1 := by
  dsimp [symmEigenvectorMatrix]
  split_ifs with h
  · simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  · simp

/-- The eigenvector matrix $Q = \mathrm{symmEigenvectorMatrix}(C)$ satisfies $Q Q' = I_n$. -/
@[simp, grind =]
theorem symmEigenvectorMatrix_mul_transpose_self {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    symmEigenvectorMatrix C * (symmEigenvectorMatrix C)ᵀ = 1 := by
  dsimp [symmEigenvectorMatrix]
  split_ifs with h
  · simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self h.eigenvectorUnitary
  · simp

/-- Spectral decomposition $C = Q\,\mathrm{diag}(\lambda)\,Q'$ for any symmetric matrix $C$. -/
theorem spectral_decomposition {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian) :
    C = symmEigenvectorMatrix C * Matrix.diagonal (symmEigenvalues C) *
      (symmEigenvectorMatrix C)ᵀ := by
  simp only [symmEigenvectorMatrix, symmEigenvalues, hC, ↓reduceDIte]
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using hC.spectral_theorem

/-- Diagonalization identity $Q' C Q = \mathrm{diag}(\lambda)$ for a symmetric matrix $C$. -/
theorem transpose_mul_self_mul_symmEigenvectorMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) :
    (symmEigenvectorMatrix C)ᵀ * C * symmEigenvectorMatrix C =
      Matrix.diagonal (symmEigenvalues C) := by
  nth_rw 2 [spectral_decomposition hC]
  calc (symmEigenvectorMatrix C)ᵀ *
        (symmEigenvectorMatrix C * Matrix.diagonal (symmEigenvalues C) *
          (symmEigenvectorMatrix C)ᵀ) * symmEigenvectorMatrix C
    _ = ((symmEigenvectorMatrix C)ᵀ * symmEigenvectorMatrix C) *
          Matrix.diagonal (symmEigenvalues C) *
          ((symmEigenvectorMatrix C)ᵀ * symmEigenvectorMatrix C) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (symmEigenvalues C) := by
      rw [symmEigenvectorMatrix_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Every eigenvalue of the identity matrix $I_n$ equals $1$. -/
@[simp, grind =]
theorem symmEigenvalues_one (n : ℕ) (i : Fin n) :
    symmEigenvalues (1 : Matrix (Fin n) (Fin n) ℝ) i = 1 := by
  have h := congrArg (fun M ↦ M i i)
    (transpose_mul_self_mul_symmEigenvectorMatrix (Matrix.isHermitian_one (n := Fin n) (α := ℝ)))
  simpa using h.symm

/-- For a positive-definite matrix $C$, every eigenvalue $\lambda_i$ is strictly positive. -/
theorem symmEigenvalues_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) (i : Fin n) :
    0 < symmEigenvalues C i := by
  rw [symmEigenvalues_of_isHermitian hC.isHermitian]
  exact hC.eigenvalues_pos i

/-- The Kronecker product $Q \otimes Q$ of $Q = \mathrm{symmEigenvectorMatrix}(C)$ with itself
satisfies $(Q' \otimes Q')(Q \otimes Q) = I_{n^2}$. -/
@[simp, grind =]
theorem symmEigenvectorMatrix_kronecker_transpose_mul_self {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) *
      (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) = 1 := by
  rw [← Matrix.mul_kronecker_mul, symmEigenvectorMatrix_transpose_mul_self,
    Matrix.one_kronecker_one]

/-- The Kronecker product $Q \otimes Q$ of $Q = \mathrm{symmEigenvectorMatrix}(C)$ with itself
satisfies $(Q \otimes Q)(Q' \otimes Q') = I_{n^2}$. -/
@[simp, grind =]
theorem symmEigenvectorMatrix_kronecker_mul_transpose_self {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) :
    (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) *
      ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) = 1 := by
  rw [← Matrix.mul_kronecker_mul, symmEigenvectorMatrix_mul_transpose_self,
    Matrix.one_kronecker_one]

/-- Any square real matrix $U$ satisfying $U' U = I$ has Euclidean spectral norm at most $1$. -/
theorem l2_opNorm_le_one_of_transpose_mul_self_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hU : Uᵀ * U = 1) :
    ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ ^ 2 ≤ 1 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      conjTranspose_eq_transpose_of_trivial, hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- Conjugation by an orthogonal matrix $U$ ($U' U = I$, $U U' = I$) preserves the Euclidean
spectral norm. -/
theorem l2_opNorm_orthog_conj {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (M : Matrix m m ℝ) :
    ‖U * M * Uᵀ‖ = ‖M‖ := by
  have hU1 : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self_eq_one hUtU
  have hUt1 : ‖Uᵀ‖ ≤ 1 :=
    l2_opNorm_le_one_of_transpose_mul_self_eq_one (by simpa using hUUt)
  refine le_antisymm ?_ ?_
  · calc ‖U * M * Uᵀ‖
      _ ≤ ‖U * M‖ * ‖Uᵀ‖ := Matrix.l2_opNorm_mul (U * M) Uᵀ
      _ ≤ (‖U‖ * ‖M‖) * ‖Uᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul U M) (norm_nonneg _)
      _ ≤ (1 * ‖M‖) * 1 := by
        gcongr
      _ = ‖M‖ := by ring
  · have hM : M = Uᵀ * (U * M * Uᵀ) * U := by
      calc M
        _ = (Uᵀ * U) * M * (Uᵀ * U) := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * M * Uᵀ) * U := by simp [Matrix.mul_assoc]
    conv_lhs => rw [hM]
    calc ‖Uᵀ * (U * M * Uᵀ) * U‖
      _ ≤ ‖Uᵀ * (U * M * Uᵀ)‖ * ‖U‖ := Matrix.l2_opNorm_mul _ U
      _ ≤ (‖Uᵀ‖ * ‖U * M * Uᵀ‖) * ‖U‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Uᵀ _) (norm_nonneg _)
      _ ≤ (1 * ‖U * M * Uᵀ‖) * 1 := by
        gcongr
      _ = ‖U * M * Uᵀ‖ := by ring

/-- The $n^2 \times n^2$ diagonal logarithmic-mean multiplier matrix $\Xi$ from `eq:Aeig`
(lines 804–809), with diagonal entries $\Xi_{(i, j)} = \mathrm{logMean}(\lambda_i, \lambda_j)$. -/
@[expose]
def xiMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.diagonal fun ij ↦ logMean (symmEigenvalues C ij.1) (symmEigenvalues C ij.2)

theorem xiMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    xiMatrix C =
      Matrix.diagonal fun ij ↦ logMean (symmEigenvalues C ij.1) (symmEigenvalues C ij.2) :=
  rfl

/-- The $n^2 \times n^2$ diagonal inverse logarithmic-mean matrix $\Xi^{-1}$ with diagonal entries
$\Xi_{(i, j)}^{-1} = (\mathrm{logMean}(\lambda_i, \lambda_j))^{-1}$. -/
@[expose]
def xiInvMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.diagonal fun ij ↦ (logMean (symmEigenvalues C ij.1) (symmEigenvalues C ij.2))⁻¹

theorem xiInvMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    xiInvMatrix C =
      Matrix.diagonal fun ij ↦ (logMean (symmEigenvalues C ij.1) (symmEigenvalues C ij.2))⁻¹ :=
  rfl

/-- For a positive-definite matrix $C$, $\Xi\,\Xi^{-1} = I_{n^2}$. -/
@[simp, grind =]
theorem xiMatrix_mul_xiInvMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    xiMatrix C * xiInvMatrix C = 1 := by
  rw [xiMatrix, xiInvMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext ij
  exact mul_inv_cancel₀
    (logMean_pos (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2)).ne'

/-- For a positive-definite matrix $C$, $\Xi^{-1}\,\Xi = I_{n^2}$. -/
@[simp, grind =]
theorem xiInvMatrix_mul_xiMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    xiInvMatrix C * xiMatrix C = 1 := by
  rw [xiMatrix, xiInvMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext ij
  exact inv_mul_cancel₀
    (logMean_pos (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2)).ne'

/-- At $C = I_n$, the logarithmic-mean diagonal matrix $\Xi$ is the identity matrix $I_{n^2}$. -/
@[simp, grind =]
theorem xiMatrix_one (n : ℕ) :
    xiMatrix (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [xiMatrix, ← Matrix.diagonal_one]
  congr 1
  ext ⟨i, j⟩
  simp

/-- The $n^2 \times n^2$ matrix-exponential Jacobian
$A_C = \partial\mathrm{vec}(C)/\partial\mathrm{vec}(\log C) = (Q \otimes Q)\Xi(Q' \otimes Q')$
(`eq:Aeig`, lines 803–809). -/
@[expose]
def expJacobian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiMatrix C *
    ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ)

theorem expJacobian_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    expJacobian C =
      (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiMatrix C *
        ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) :=
  rfl

/-- At $C = I_n$, the matrix-exponential Jacobian is the identity: $A_{I_n} = I_{n^2}$. -/
@[simp, grind =]
theorem expJacobian_one (n : ℕ) :
    expJacobian (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [expJacobian, xiMatrix_one, Matrix.mul_one,
    symmEigenvectorMatrix_kronecker_mul_transpose_self]

/-- The matrix-exponential Jacobian $A_C$ is symmetric: $A_C' = A_C$. -/
@[simp, grind =]
theorem expJacobian_transpose {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (expJacobian C)ᵀ = expJacobian C := by
  rw [expJacobian, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_kronecker,
    Matrix.transpose_kronecker, Matrix.transpose_transpose, xiMatrix, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- The matrix-exponential Jacobian $A_C$ is Hermitian. -/
theorem isHermitian_expJacobian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (expJacobian C).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, expJacobian_transpose]

/-- The matrix-exponential Jacobian $A_C$ is symmetric (`IsSymm`). -/
theorem isSymm_expJacobian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (expJacobian C).IsSymm :=
  expJacobian_transpose C

/-- Spectral formula for the inverse of $A_C$ when $C$ is positive definite:
$A_C^{-1} = (Q \otimes Q)\Xi^{-1}(Q' \otimes Q')$. -/
theorem expJacobian_inv_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    (expJacobian C)⁻¹ =
      (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiInvMatrix C *
        ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
  refine Matrix.inv_eq_right_inv ?_
  calc expJacobian C *
        ((symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiInvMatrix C *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ))
    _ = (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) *
          (xiMatrix C *
            (((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) *
              (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C)) *
            xiInvMatrix C) *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
      simp only [expJacobian_def, Matrix.mul_assoc]
    _ = 1 := by
      rw [symmEigenvectorMatrix_kronecker_transpose_mul_self, Matrix.mul_one,
        xiMatrix_mul_xiInvMatrix hC, Matrix.mul_one,
        symmEigenvectorMatrix_kronecker_mul_transpose_self]

/-- For a positive-definite matrix $C$, $A_C A_C^{-1} = I_{n^2}$. -/
theorem expJacobian_mul_inv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    expJacobian C * (expJacobian C)⁻¹ = 1 := by
  rw [expJacobian_inv_eq hC]
  calc expJacobian C *
        ((symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiInvMatrix C *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ))
    _ = (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) *
          (xiMatrix C *
            (((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) *
              (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C)) *
            xiInvMatrix C) *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
      simp only [expJacobian_def, Matrix.mul_assoc]
    _ = 1 := by
      rw [symmEigenvectorMatrix_kronecker_transpose_mul_self, Matrix.mul_one,
        xiMatrix_mul_xiInvMatrix hC, Matrix.mul_one,
        symmEigenvectorMatrix_kronecker_mul_transpose_self]

/-- For a positive-definite matrix $C$, $A_C^{-1} A_C = I_{n^2}$. -/
theorem expJacobian_inv_mul {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    (expJacobian C)⁻¹ * expJacobian C = 1 := by
  rw [expJacobian_inv_eq hC]
  calc ((symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiInvMatrix C *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ)) * expJacobian C
    _ = (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) *
          (xiInvMatrix C *
            (((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) *
              (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C)) *
            xiMatrix C) *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
      simp only [expJacobian_def, Matrix.mul_assoc]
    _ = 1 := by
      rw [symmEigenvectorMatrix_kronecker_transpose_mul_self, Matrix.mul_one,
        xiInvMatrix_mul_xiMatrix hC, Matrix.mul_one,
        symmEigenvectorMatrix_kronecker_mul_transpose_self]

/-- The inverse of $A_C$ is symmetric: $(A_C^{-1})' = A_C^{-1}$. -/
@[simp, grind =]
theorem expJacobian_inv_transpose {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ((expJacobian C)⁻¹)ᵀ = (expJacobian C)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, expJacobian_transpose]

/-- The inverse of $A_C$ is Hermitian. -/
theorem isHermitian_expJacobian_inv {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ((expJacobian C)⁻¹).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, expJacobian_inv_transpose]

/-- For a positive-definite matrix $C$, the matrix-exponential Jacobian $A_C$ is positive
definite. -/
theorem posDef_expJacobian {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    (expJacobian C).PosDef := by
  have hxi : (xiMatrix C).PosDef :=
    Matrix.PosDef.diagonal fun ij ↦
      logMean_pos (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2)
  have hu : IsUnit (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) :=
    isUnit_iff_exists.mpr
      ⟨(symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ,
        symmEigenvectorMatrix_kronecker_mul_transpose_self C,
        symmEigenvectorMatrix_kronecker_transpose_mul_self C⟩
  have hform :
      expJacobian C =
        (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiMatrix C *
          star (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) := by
    rw [expJacobian, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_kronecker]
  rw [hform]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hxi

/-- For a positive-definite matrix $C$, the inverse Jacobian $A_C^{-1}$ is positive definite. -/
theorem posDef_expJacobian_inv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ((expJacobian C)⁻¹).PosDef :=
  (posDef_expJacobian hC).inv

/-- Any diagonal matrix on $\mathrm{Fin}\,n \times \mathrm{Fin}\,n$ whose diagonal is invariant
under `Prod.swap` commutes with the commutation matrix $K_n$. -/
private lemma commMatrix_mul_diagonal_of_swap_eq {n : ℕ} {d : Fin n × Fin n → ℝ}
    (hd : ∀ ij : Fin n × Fin n, d ij.swap = d ij) :
    commMatrix n * Matrix.diagonal d = Matrix.diagonal d * commMatrix n := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [commMatrix_def, Matrix.kroneckerComm_mul, Matrix.mul_kroneckerComm, submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, id_eq, Matrix.diagonal_apply]
  by_cases h : (j, i) = (k, l)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simpa using hd (i, j)
  · have h' : ¬(i, j) = (l, k) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact h rfl
    simp [h, h']

/-- The commutation matrix $K_n$ commutes with $\Xi$. -/
theorem commMatrix_mul_xiMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    commMatrix n * xiMatrix C = xiMatrix C * commMatrix n :=
  commMatrix_mul_diagonal_of_swap_eq fun _ ↦ logMean_comm _ _

/-- The commutation matrix $K_n$ commutes with $\Xi^{-1}$. -/
theorem commMatrix_mul_xiInvMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    commMatrix n * xiInvMatrix C = xiInvMatrix C * commMatrix n :=
  commMatrix_mul_diagonal_of_swap_eq fun _ ↦ congrArg Inv.inv (logMean_comm _ _)

/-- The commutation matrix $K_n$ commutes with $A_C$: $K_n A_C = A_C K_n$
(Proof of Theorem 1, line 838). -/
theorem commMatrix_mul_expJacobian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    commMatrix n * expJacobian C = expJacobian C * commMatrix n := by
  dsimp [expJacobian]
  calc commMatrix n *
        ((symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiMatrix C *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ))
    _ = (commMatrix n * (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C)) * xiMatrix C *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
      simp [Matrix.mul_assoc]
    _ = (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * (commMatrix n * xiMatrix C) *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
      rw [commMatrix_mul_kronecker_self]; simp [Matrix.mul_assoc]
    _ = (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiMatrix C *
          (commMatrix n * ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ)) := by
      rw [commMatrix_mul_xiMatrix]; simp [Matrix.mul_assoc]
    _ = (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * xiMatrix C *
          ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) * commMatrix n := by
      rw [commMatrix_mul_kronecker_self]; simp [Matrix.mul_assoc]

/-- The symmetrizer $N_n$ commutes with $A_C$: $N_n A_C = A_C N_n$
(Proof of Theorem 1, line 838). -/
theorem symmMatrix_mul_expJacobian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    symmMatrix n * expJacobian C = expJacobian C * symmMatrix n := by
  rw [symmMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, commMatrix_mul_expJacobian]

/-- The commutation matrix $K_n$ commutes with $A_C^{-1}$: $K_n A_C^{-1} = A_C^{-1} K_n$. -/
theorem commMatrix_mul_expJacobian_inv {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    commMatrix n * (expJacobian C)⁻¹ = (expJacobian C)⁻¹ * commMatrix n := by
  have hK : (commMatrix n)⁻¹ = commMatrix n := Matrix.inv_eq_right_inv (commMatrix_mul_self n)
  have hconj : commMatrix n * expJacobian C * commMatrix n = expJacobian C := by
    rw [commMatrix_mul_expJacobian, Matrix.mul_assoc, commMatrix_mul_self, Matrix.mul_one]
  have hinv := congrArg Inv.inv hconj
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hK] at hinv
  calc commMatrix n * (expJacobian C)⁻¹
    _ = commMatrix n * (expJacobian C)⁻¹ * (commMatrix n * commMatrix n) := by
      rw [commMatrix_mul_self, Matrix.mul_one]
    _ = (commMatrix n * ((expJacobian C)⁻¹ * commMatrix n)) * commMatrix n := by
      simp [Matrix.mul_assoc]
    _ = (expJacobian C)⁻¹ * commMatrix n := by rw [hinv]

/-- The symmetrizer $N_n$ commutes with $A_C^{-1}$: $N_n A_C^{-1} = A_C^{-1} N_n$
(Proof of Theorem 1, line 848). -/
theorem symmMatrix_mul_expJacobian_inv {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    symmMatrix n * (expJacobian C)⁻¹ = (expJacobian C)⁻¹ * symmMatrix n := by
  rw [symmMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, commMatrix_mul_expJacobian_inv]

/-- The $n^2 \times n^2$ diagonal logarithmic-mean contraction matrix $D_C$ from Lemma A.2
(line 815), with diagonal entries $[D_C]_{(i, j)} = \lambda_i \lambda_j / \Xi_{(i, j)}^2$. -/
@[expose]
def contractionDiag {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.diagonal fun ij ↦
    (symmEigenvalues C ij.1 * symmEigenvalues C ij.2) /
      (logMean (symmEigenvalues C ij.1) (symmEigenvalues C ij.2)) ^ 2

theorem contractionDiag_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    contractionDiag C =
      Matrix.diagonal fun ij ↦
        (symmEigenvalues C ij.1 * symmEigenvalues C ij.2) /
          (logMean (symmEigenvalues C ij.1) (symmEigenvalues C ij.2)) ^ 2 :=
  rfl

/-- Spectral decomposition of $C \otimes C$ for a symmetric matrix $C$:
$C \otimes C = (Q \otimes Q)\,\mathrm{diag}(\lambda_i \lambda_j)\,(Q' \otimes Q')$. -/
theorem kronecker_self_eq_spectral {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian) :
    C ⊗ₖ C =
      (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) *
        Matrix.diagonal (fun ij : Fin n × Fin n ↦
          symmEigenvalues C ij.1 * symmEigenvalues C ij.2) *
        ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
  have hdiag :
      Matrix.diagonal (symmEigenvalues C) ⊗ₖ Matrix.diagonal (symmEigenvalues C) =
        Matrix.diagonal (fun ij : Fin n × Fin n ↦
          symmEigenvalues C ij.1 * symmEigenvalues C ij.2) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  conv_lhs => rw [spectral_decomposition hC]
  rw [← hdiag, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

/-- Spectral factorization of $A_C^{-1}(C \otimes C)A_C^{-1}$ from the proof of Lemma A.2
(lines 811–815):
$A_C^{-1}(C \otimes C)A_C^{-1} = (Q \otimes Q) D_C (Q' \otimes Q')$. -/
theorem expJacobian_inv_mul_kronecker_mul_inv_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) :
    (expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ =
      (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) * contractionDiag C *
        ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
  rw [expJacobian_inv_eq hC, kronecker_self_eq_spectral hC.isHermitian]
  set Q2 := symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C
  set Q2t := (symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ
  have hQtQ : Q2t * Q2 = 1 := symmEigenvectorMatrix_kronecker_transpose_mul_self C
  have hmid :
      xiInvMatrix C *
          Matrix.diagonal (fun ij : Fin n × Fin n ↦
            symmEigenvalues C ij.1 * symmEigenvalues C ij.2) *
          xiInvMatrix C =
        contractionDiag C := by
    rw [xiInvMatrix, contractionDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext ij
    rw [div_eq_mul_inv, sq]
    ring
  calc (Q2 * xiInvMatrix C * Q2t) *
        (Q2 *
          Matrix.diagonal (fun ij : Fin n × Fin n ↦
            symmEigenvalues C ij.1 * symmEigenvalues C ij.2) *
          Q2t) *
        (Q2 * xiInvMatrix C * Q2t)
    _ = Q2 *
          (xiInvMatrix C * (Q2t * Q2) *
            Matrix.diagonal (fun ij : Fin n × Fin n ↦
              symmEigenvalues C ij.1 * symmEigenvalues C ij.2) *
            (Q2t * Q2) * xiInvMatrix C) *
          Q2t := by
      simp [Matrix.mul_assoc]
    _ = Q2 * contractionDiag C * Q2t := by
      rw [hQtQ, Matrix.mul_one, Matrix.mul_one, hmid]

/-- Spectral factorization of $I_{n^2} - A_C^{-1}(C \otimes C)A_C^{-1}$ for a positive-definite
matrix $C$. -/
theorem one_sub_expJacobian_inv_mul_kronecker_mul_inv_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) :
    1 - (expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ =
      (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) *
        (1 - contractionDiag C) *
        ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
  rw [expJacobian_inv_mul_kronecker_mul_inv_eq hC, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, symmEigenvectorMatrix_kronecker_mul_transpose_self]

/-- For a positive-definite matrix $C$, the difference
$I_{n^2} - A_C^{-1}(C \otimes C)A_C^{-1}$ is positive semidefinite. -/
theorem posSemidef_one_sub_expJacobian_inv_mul_kronecker_mul_inv {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    (1 - (expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹).PosSemidef := by
  rw [one_sub_expJacobian_inv_mul_kronecker_mul_inv_eq hC]
  have hdiag : (1 - contractionDiag C).PosSemidef := by
    rw [← Matrix.diagonal_one, contractionDiag_def, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun ij ↦
      sub_nonneg.mpr
        (mul_div_logMean_sq_le_one (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2))
  simpa [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_kronecker] using
    hdiag.mul_mul_conjTranspose_same (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C)

/-- **Lemma A.2 (`lem:logmean`, Loewner partial order form)**: for any positive-definite matrix
$C$, $A_C^{-1}(C \otimes C)A_C^{-1} \preceq I_{n^2}$. -/
theorem expJacobian_inv_mul_kronecker_mul_inv_le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) :
    (expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ ≤ 1 := by
  rw [Matrix.le_iff]
  exact posSemidef_one_sub_expJacobian_inv_mul_kronecker_mul_inv hC

/-- The Euclidean spectral norm of $A_C^{-1}(C \otimes C)A_C^{-1}$ is at most $1$ for any
positive-definite matrix $C$. -/
theorem l2_opNorm_expJacobian_inv_mul_kronecker_mul_inv_le_one {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ‖(expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹‖ ≤ 1 := by
  rw [expJacobian_inv_mul_kronecker_mul_inv_eq hC,
    ← Matrix.transpose_kronecker (symmEigenvectorMatrix C) (symmEigenvectorMatrix C),
    l2_opNorm_orthog_conj (U := symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C)
      (symmEigenvectorMatrix_kronecker_transpose_mul_self C)
      (symmEigenvectorMatrix_kronecker_mul_transpose_self C),
    contractionDiag_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ij ↦ ?_
  have hpos :=
    zero_lt_mul_div_logMean_sq (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2)
  have hle := mul_div_logMean_sq_le_one (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2)
  rw [Real.norm_of_nonneg hpos.le]
  exact hle

/-- Spectral norm consequence of Lemma A.2 used in the proof of Theorem 1 (line 848):
for any positive-definite matrix $C$,
$\|A_C^{-1}(C^{1/2} \otimes C^{1/2})\|_2 \le 1$. -/
theorem l2_opNorm_expJacobian_inv_mul_covSqrt_kronecker_le_one {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ‖(expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)‖ ≤ 1 := by
  set M := (expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)
  have hsym_sqrt : (Matrix.covSqrt C)ᵀ = Matrix.covSqrt C := (Matrix.isSymm_covSqrt C).eq
  have hsq_sqrt :
      (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) = C ⊗ₖ C := by
    rw [← Matrix.mul_kronecker_mul, hC.posSemidef.covSqrt_mul_self]
  have hMMt : M * Mᴴ = (expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ := by
    dsimp [M]
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_kronecker,
      hsym_sqrt, expJacobian_inv_transpose]
    calc (expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) *
          ((Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) * (expJacobian C)⁻¹)
      _ = (expJacobian C)⁻¹ *
            ((Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)) *
            (expJacobian C)⁻¹ := by
        simp [Matrix.mul_assoc]
      _ = (expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ := by rw [hsq_sqrt]
  have hsq : ‖M‖ ^ 2 ≤ 1 := by
    calc ‖M‖ ^ 2
      _ = ‖Mᴴ‖ * ‖Mᴴ‖ := by rw [sq, Matrix.l2_opNorm_conjTranspose]
      _ = ‖(Mᴴ)ᴴ * Mᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ).symm
      _ = ‖M * Mᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
      _ ≤ 1 := by rw [hMMt]; exact l2_opNorm_expJacobian_inv_mul_kronecker_mul_inv_le_one hC
  nlinarith [norm_nonneg M]

end Papers.arxiv_2606_13864
