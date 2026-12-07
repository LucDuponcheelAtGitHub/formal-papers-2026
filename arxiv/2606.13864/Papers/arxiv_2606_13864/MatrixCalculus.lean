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

public import PaperLib.Analysis.Matrix.SpectralFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2606_13864.CovarianceAndInference
public import Papers.arxiv_2606_13864.SpectralBound
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Matrix Fréchet Calculus, Exponential/Logarithm Jacobians, and Asymptotic Covariance Continuity

This module supplies the genuine Fréchet-derivative calculus and continuity backbone for
`arXiv:2606.13864v1` (*The Generalized Fisher Transformation: Finite-Sample Properties and
Inference* by Ilya Archakov and Peter Reinhard Hansen), connecting the algebraic spectral formulas
of `LogMeanContraction`, `SpectralBound`, and `CovarianceAndInference` to true Fréchet derivatives
and continuity on `EuclideanSpace` and `Matrix`:

1. **Vectorization and symmetrization bridge**: `vecToEuclid`, `euclidToMat`, and `symmPart`,
   together with round-trip, linearity, continuity, and measurability APIs.
2. **Matrix exponential and $A_C = \partial\mathrm{vec}(C)/\partial\mathrm{vec}(\log C)$**:
   equality `matrixExp L = NormedSpace.exp L` for symmetric matrices, Duhamel integral evaluation
   `(TauCeti.expFDeriv ℝ (matrixLog C) H).vec = expJacobian C *ᵥ H.vec`, and the full Fréchet
   derivative of `v ↦ vecToEuclid (NormedSpace.exp (euclidToMat v))` at `vecToEuclid (log C)`.
3. **Matrix logarithm and GFT Fréchet derivative**: evaluation of the Daleckii–Krein derivative
   `Matrix.daleckiiKreinCLM Real.log` as `(expJacobian C)⁻¹` on vectorized symmetric matrices, and
   the full Fréchet derivative of `v ↦ gftVec (symmPart (euclidToMat v))` with Jacobian
   $E_l A_C^{-1} N_n$.
4. **Full Fréchet derivatives of `covToCorr`, `rhoVec`, and `phiVec`**: Fréchet differentiability
   on `EuclideanSpace` at any positive-definite correlation matrix $C$, with Jacobians $P_C$,
   $E_l$, and $D_\varrho E_l$.
5. **Continuity of asymptotic covariances and sharpness limits ($C \to I_n$)**: local continuity
   of $\log$, $A_C$, $A_C^{-1}$, $V_\varrho$, $V_\phi$, $V_\gamma$, and $\Pi_C$ (under standard
   Lean axioms), and the sharpness limits $A_{I_n + \Delta} \to I_{n^2}$,
   $\Pi_{I_n + \Delta} \to \Pi_{I_n}$, and $\|\Pi_{I_n + \Delta}\|_2 \to 1$ as $\Delta \to 0$.

## Main declarations

* `Papers.«arxiv-2606.13864».vecToEuclid`, `Papers.«arxiv-2606.13864».euclidToMat`,
  `Papers.«arxiv-2606.13864».symmPart`: vectorization and symmetrization maps on matrices.
* `Papers.«arxiv-2606.13864».matrixExp_eq_exp`,
  `Papers.«arxiv-2606.13864».expFDeriv_matrixLog_vec`,
  `Papers.«arxiv-2606.13864».hasFDerivAt_vecToEuclid_exp_matrixLog`: matrix exponential
  identification and Fréchet derivative $A_C = \partial\mathrm{vec}(C)/\partial\mathrm{vec}(\log C)$
  (`eq:Aeig`).
* `Papers.«arxiv-2606.13864».daleckiiKreinCLM_log_vec`,
  `Papers.«arxiv-2606.13864».hasFDerivAt_gftVec_symmPart`: Daleckii–Krein Fréchet derivative of
  matrix logarithm and GFT coordinate mapping.
* `Papers.«arxiv-2606.13864».hasFDerivAt_covToCorr_vecToEuclid`,
  `Papers.«arxiv-2606.13864».hasFDerivAt_rhoVec_euclid`,
  `Papers.«arxiv-2606.13864».hasFDerivAt_phiVec_euclid`: Fréchet derivatives of `covToCorr`,
  `rhoVec`, and `phiVec` on `EuclideanSpace`.
* `Papers.«arxiv-2606.13864».continuousAt_matrixLog_symmPart`,
  `Papers.«arxiv-2606.13864».continuousAt_expJacobian_symmPart`,
  `Papers.«arxiv-2606.13864».continuousAt_expJacobian_inv_symmPart`,
  `Papers.«arxiv-2606.13864».continuousAt_avarRho`,
  `Papers.«arxiv-2606.13864».continuousAt_avarPhi`,
  `Papers.«arxiv-2606.13864».continuousAt_avarGft_symmPart`,
  `Papers.«arxiv-2606.13864».continuousAt_piMatrix_symmPart`,
  `Papers.«arxiv-2606.13864».tendsto_expJacobian_one`,
  `Papers.«arxiv-2606.13864».tendsto_piMatrix_one`,
  `Papers.«arxiv-2606.13864».tendsto_l2_opNorm_piMatrix_one`: continuity of asymptotic
  covariances and sharpness limits as $C \to I_n$.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 4.1 & Appendix A (Theorem 1, Eq. (5), lines 607–633, 803–859):
    Fréchet derivative $A_C = \partial\mathrm{vec}(C)/\partial\mathrm{vec}(\log C)$, inverse
    Jacobian $A_C^{-1}$, and sharpness limits $A_C \to I_{n^2}$ and $\|\Pi_C\|_2 \to 1$ as
    $C \to I_n$.
  * Section 5.1 (Eq. (3), lines 663–676) & Appendix B (Eq. (1),
    lines 893–932): delta-method Fréchet derivatives for $\mathrm{covToCorr}$, $\varrho$, $\phi$,
    and $\gamma$, and continuity of plug-in asymptotic covariance matrices.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Kronecker MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2606_13864

/-! ### 1. Vectorization and Symmetrization Bridge on `EuclideanSpace` -/

/-- Column-major vectorization of an $n \times n$ real matrix into
`EuclideanSpace ℝ (Fin n × Fin n)`. -/
def vecToEuclid {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 M.vec

theorem vecToEuclid_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    vecToEuclid M = WithLp.toLp 2 M.vec := by
  rfl

@[simp, grind =]
theorem vecToEuclid_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n × Fin n) :
    vecToEuclid M p = M p.2 p.1 := by
  rfl

/-- Inverse of `vecToEuclid`, reshaping a vector in `EuclideanSpace ℝ (Fin n × Fin n)` into an
$n \times n$ real matrix in column-major order. -/
def euclidToMat {n : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (j, i)

theorem euclidToMat_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    euclidToMat v = Matrix.of fun i j ↦ v (j, i) := by
  rfl

@[simp, grind =]
theorem euclidToMat_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin n)) (i j : Fin n) :
    euclidToMat v i j = v (j, i) := by
  rfl

@[simp, grind =]
theorem euclidToMat_vecToEuclid {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    euclidToMat (vecToEuclid M) = M := by
  ext i j
  rfl

@[simp, grind =]
theorem vecToEuclid_euclidToMat {n : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    vecToEuclid (euclidToMat v) = v := by
  ext ⟨j, i⟩
  rfl

@[simp, grind =]
theorem euclidToMat_vec {n : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    (euclidToMat v).vec = v.ofLp := by
  ext ⟨j, i⟩
  rfl

@[simp, grind =]
theorem vecToEuclid_zero {n : ℕ} :
    vecToEuclid (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext ⟨j, i⟩
  rfl

@[simp, grind =]
theorem vecToEuclid_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    vecToEuclid (A + B) = vecToEuclid A + vecToEuclid B := by
  ext ⟨j, i⟩
  rfl

@[simp, grind =]
theorem vecToEuclid_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    vecToEuclid (A - B) = vecToEuclid A - vecToEuclid B := by
  ext ⟨j, i⟩
  rfl

@[simp, grind =]
theorem vecToEuclid_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    vecToEuclid (c • A) = c • vecToEuclid A := by
  ext ⟨j, i⟩
  rfl

@[simp, grind =]
theorem euclidToMat_zero {n : ℕ} :
    euclidToMat (0 : EuclideanSpace ℝ (Fin n × Fin n)) = 0 := by
  ext i j
  rfl

@[simp, grind =]
theorem euclidToMat_add {n : ℕ} (u v : EuclideanSpace ℝ (Fin n × Fin n)) :
    euclidToMat (u + v) = euclidToMat u + euclidToMat v := by
  ext i j
  rfl

@[simp, grind =]
theorem euclidToMat_sub {n : ℕ} (u v : EuclideanSpace ℝ (Fin n × Fin n)) :
    euclidToMat (u - v) = euclidToMat u - euclidToMat v := by
  ext i j
  rfl

@[simp, grind =]
theorem euclidToMat_smul {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    euclidToMat (c • v) = c • euclidToMat v := by
  ext i j
  rfl

/-- `vecToEuclid` is continuous on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_vecToEuclid (n : ℕ) :
    Continuous (vecToEuclid (n := n)) := by
  have hpi : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.vec) :=
    continuous_pi fun p ↦ (continuous_apply p.1).comp (continuous_apply p.2)
  exact (EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm.continuous.comp hpi

/-- `vecToEuclid` is Borel measurable on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem measurable_vecToEuclid (n : ℕ) :
    Measurable (vecToEuclid (n := n)) :=
  (continuous_vecToEuclid n).measurable

/-- `euclidToMat` is continuous on `EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem continuous_euclidToMat (n : ℕ) :
    Continuous (euclidToMat (n := n)) :=
  continuous_matrix fun i j ↦
    (continuous_apply (j, i)).comp (EuclideanSpace.equiv (Fin n × Fin n) ℝ).continuous

/-- `euclidToMat` is Borel measurable on `EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem measurable_euclidToMat (n : ℕ) :
    Measurable (euclidToMat (n := n)) :=
  (continuous_euclidToMat n).measurable

/-- Continuous linear map version of `vecToEuclid`. -/
def vecToEuclidCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) where
  toFun := vecToEuclid
  map_add' := vecToEuclid_add
  map_smul' := vecToEuclid_smul
  cont := continuous_vecToEuclid n

@[simp, grind =]
theorem vecToEuclidCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    vecToEuclidCLM n M = vecToEuclid M := by
  rfl

/-- Continuous linear map version of `euclidToMat`. -/
def euclidToMatCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := euclidToMat
  map_add' := euclidToMat_add
  map_smul' := euclidToMat_smul
  cont := continuous_euclidToMat n

@[simp, grind =]
theorem euclidToMatCLM_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    euclidToMatCLM n v = euclidToMat v := by
  rfl

/-- Symmetric part $\tfrac{1}{2}(M + M')$ of an $n \times n$ real matrix $M$. -/
def symmPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

theorem symmPart_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    symmPart M = (1 / 2 : ℝ) • (M + Mᵀ) := by
  rfl

@[simp, grind =]
theorem symmPart_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symmPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by
  rfl

/-- The symmetric part of any real square matrix is symmetric (`IsSymm`). -/
theorem symmPart_isSymm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (symmPart M).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmPart_apply]
  ring

/-- The symmetric part of any real square matrix is Hermitian. -/
theorem symmPart_isHermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (symmPart M).IsHermitian :=
  symmPart_isSymm M

/-- A Hermitian (symmetric) real matrix equals its own symmetric part. -/
theorem symmPart_eq_self_of_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    symmPart M = M := by
  ext i j
  have hji : M j i = M i j := by simpa using congrFun (congrFun hM i) j
  simp only [symmPart_apply, hji]
  ring

/-- A symmetric real matrix equals its own symmetric part. -/
theorem symmPart_eq_self_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    symmPart M = M :=
  symmPart_eq_self_of_isHermitian hM

/-- Vectorizing the symmetric part corresponds to multiplying by the symmetrizer $N_n$:
$\mathrm{vec}(\tfrac{1}{2}(M + M')) = N_n\,\mathrm{vec}(M)$. -/
theorem vec_symmPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (symmPart M).vec = symmMatrix n *ᵥ M.vec := by
  rw [symmMatrix_mulVec_vec, symmPart_def]

@[simp, grind =]
theorem symmPart_zero {n : ℕ} : symmPart (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem symmPart_one {n : ℕ} : symmPart (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  symmPart_eq_self_of_isHermitian Matrix.isHermitian_one

@[simp, grind =]
theorem symmPart_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    symmPart (A + B) = symmPart A + symmPart B := by
  ext i j
  simp only [symmPart_apply, Matrix.add_apply]
  ring

@[simp, grind =]
theorem symmPart_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    symmPart (c • A) = c • symmPart A := by
  ext i j
  simp only [symmPart_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `symmPart` is continuous on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_symmPart (n : ℕ) :
    Continuous (symmPart (n := n)) :=
  (continuous_id.add continuous_id.matrix_transpose).const_smul (1 / 2 : ℝ)

/-- Continuous linear map sending a matrix to its symmetric part in `selfAdjoint`. -/
def symmPartSelfAdjointCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) where
  toFun M := ⟨symmPart M, Matrix.isHermitian_iff_isSelfAdjoint.mp (symmPart_isHermitian M)⟩
  map_add' A B := Subtype.ext (symmPart_add A B)
  map_smul' c A := Subtype.ext (symmPart_smul c A)
  cont := (continuous_symmPart n).subtype_mk _

@[simp, grind =]
theorem symmPartSelfAdjointCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (symmPartSelfAdjointCLM n M : Matrix (Fin n) (Fin n) ℝ) = symmPart M := by
  rfl

/-! ### 2. Matrix Exponential Bridge and True Fréchet Derivative
$A_C = \partial\mathrm{vec}(C)/\partial\mathrm{vec}(\log C)$ -/

section ExponentialCalculus

open scoped Matrix.Norms.L2Operator

/-- Entry extraction as a continuous linear map on `Matrix (Fin n) (Fin n) ℝ`. -/
private def entryCLM (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma entryCLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    entryCLM n i j M = M i j :=
  rfl

/-- Two-sided matrix multiplication `X ↦ A * X * B` as a continuous linear map. -/
private def mulLeftRightCLM (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun X := A * X * B
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
  cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

private lemma mulLeftRightCLM_apply {n : ℕ} (A B X : Matrix (Fin n) (Fin n) ℝ) :
    mulLeftRightCLM n A B X = A * X * B :=
  rfl

/-- The Banach-algebra exponential of a real diagonal matrix is the diagonal matrix of scalar
exponentials. -/
private lemma exp_diagonal {n : ℕ} (d : Fin n → ℝ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.exp (d i)) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (Matrix.diagonal d) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (Matrix.diagonal d))
  ext i j
  have hev := (entryCLM n i j).map_tsum hsum
  change entryCLM n i j (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (Matrix.diagonal d) ^ k) = _
  rw [hev]
  simp only [entryCLM_apply, Matrix.diagonal_pow, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Pi.pow_apply]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    refine tsum_congr fun k ↦ ?_
    simp [smul_eq_mul]
  · simp [hij]

/-- Orthogonal conjugation commutes with the matrix exponential `NormedSpace.exp`. -/
private lemma exp_orthog_conj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQQt : Q * Qᵀ = 1) (hQtQ : Qᵀ * Q = 1) (D : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (Q * D * Qᵀ) = Q * NormedSpace.exp D * Qᵀ := by
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := TauCeti.normedAlgebraRatOfReal
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨Q, Qᵀ, hQQt, hQtQ⟩
  simpa [u] using NormedSpace.exp_units_conj u D

/-- Spectral formula for the matrix logarithm of a positive-definite matrix:
$\log C = Q\,\mathrm{diag}(\log \lambda)\,Q'$. -/
private lemma matrixLog_spectral {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    matrixLog C =
      symmEigenvectorMatrix C *
        Matrix.diagonal (fun i ↦ Real.log (symmEigenvalues C i)) *
        (symmEigenvectorMatrix C)ᵀ := by
  have hH := hC.isHermitian
  rw [matrixLog_def, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp only [symmEigenvectorMatrix_def, symmEigenvalues_def, hH, ↓reduceDIte,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def]
  rfl

/-- For any symmetric real matrix $L$, the functional-calculus exponential `matrixExp L` coincides
with the power-series Banach-algebra exponential `NormedSpace.exp L`. -/
theorem matrixExp_eq_exp {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian) :
    matrixExp L = NormedSpace.exp L := by
  have hcfc :
      matrixExp L =
        symmEigenvectorMatrix L *
          Matrix.diagonal (fun i ↦ Real.exp (symmEigenvalues L i)) *
          (symmEigenvectorMatrix L)ᵀ := by
    rw [matrixExp_def, hL.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [symmEigenvectorMatrix_def, symmEigenvalues_def, hL, ↓reduceDIte,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def]
    rfl
  rw [hcfc, ← exp_diagonal, ← exp_orthog_conj (symmEigenvectorMatrix_mul_transpose_self L)
    (symmEigenvectorMatrix_transpose_mul_self L), ← spectral_decomposition hL]

/-- Scaling the matrix logarithm and exponentiating yields $Q\,\mathrm{diag}(\lambda^s)\,Q'$. -/
private lemma exp_smul_matrixLog {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) (s : ℝ) :
    NormedSpace.exp (s • matrixLog C) =
      symmEigenvectorMatrix C *
        Matrix.diagonal (fun i ↦ (symmEigenvalues C i) ^ s) *
        (symmEigenvectorMatrix C)ᵀ := by
  have hsmul :
      s • matrixLog C =
        symmEigenvectorMatrix C *
          Matrix.diagonal (fun i ↦ s * Real.log (symmEigenvalues C i)) *
          (symmEigenvectorMatrix C)ᵀ := by
    rw [matrixLog_spectral hC, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hdiag :
      Matrix.diagonal (fun i ↦ Real.exp (s * Real.log (symmEigenvalues C i))) =
        Matrix.diagonal (fun i ↦ (symmEigenvalues C i) ^ s) := by
    congr 1
    ext i
    rw [Real.rpow_def_of_pos (symmEigenvalues_pos hC i), mul_comm]
  rw [hsmul, exp_orthog_conj (symmEigenvectorMatrix_mul_transpose_self C)
    (symmEigenvectorMatrix_transpose_mul_self C), exp_diagonal, hdiag]

/-- **Duhamel Fréchet derivative identity**: for any positive-definite matrix $C$ and tangent
matrix $H$, vectorizing `TauCeti.expFDeriv ℝ (matrixLog C) H` yields $A_C\,\mathrm{vec}(H)$,
establishing $A_C = \partial\mathrm{vec}(C)/\partial\mathrm{vec}(\log C)$. -/
theorem expFDeriv_matrixLog_vec {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    (TauCeti.expFDeriv ℝ (matrixLog C) H).vec = expJacobian C *ᵥ H.vec := by
  set Q := symmEigenvectorMatrix C
  set d := symmEigenvalues C
  set B := Qᵀ * H * Q
  let F : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    Matrix.diagonal (fun i ↦ (d i) ^ (1 - t)) * B * Matrix.diagonal (fun i ↦ (d i) ^ t)
  have hF_cont : Continuous F := by
    refine Continuous.matrix_mul ?_ ?_
    · refine Continuous.matrix_mul ?_ continuous_const
      refine continuous_matrix fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        exact Continuous.rpow continuous_const (continuous_const.sub continuous_id)
          (fun _ ↦ Or.inl (symmEigenvalues_pos hC i).ne')
      · simp only [Matrix.diagonal_apply_ne _ hij]
        exact continuous_const
    · refine continuous_matrix fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        exact Continuous.rpow continuous_const continuous_id
          (fun _ ↦ Or.inl (symmEigenvalues_pos hC i).ne')
      · simp only [Matrix.diagonal_apply_ne _ hij]
        exact continuous_const
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 1 :=
    hF_cont.intervalIntegrable 0 1
  have hduhamel :
      TauCeti.expFDeriv ℝ (matrixLog C) H = Q * (∫ t in (0 : ℝ)..1, F t) * Qᵀ := by
    rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) (matrixLog C) H]
    have hcongr :
        (∫ t in (0 : ℝ)..1,
            NormedSpace.exp ((1 - t) • matrixLog C) * H *
              NormedSpace.exp (t • matrixLog C)) =
          ∫ t in (0 : ℝ)..1, mulLeftRightCLM n Q Qᵀ (F t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [exp_smul_matrixLog hC (1 - t), exp_smul_matrixLog hC t, mulLeftRightCLM_apply]
      simp only [F, B, Q, d, Matrix.mul_assoc]
    rw [hcongr]
    exact (mulLeftRightCLM n Q Qᵀ).intervalIntegral_comp_comm hF_int
  have hM_entry : ∀ i j : Fin n,
      (∫ t in (0 : ℝ)..1, F t) i j = logMean (d i) (d j) * B i j := by
    intro i j
    have hev := (entryCLM n i j).intervalIntegral_comp_comm hF_int
    change entryCLM n i j (∫ t in (0 : ℝ)..1, F t) = _
    rw [← hev]
    have hpt :
        (∫ t in (0 : ℝ)..1, entryCLM n i j (F t)) =
          ∫ t in (0 : ℝ)..1, (d i ^ (1 - t) * d j ^ t) * B i j := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [entryCLM_apply]
      simp only [F, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [hpt, intervalIntegral.integral_mul_const,
      ← Real.logMean_eq_integral (symmEigenvalues_pos hC i) (symmEigenvalues_pos hC j)]
  have hvec_int : (∫ t in (0 : ℝ)..1, F t).vec = xiMatrix C *ᵥ B.vec := by
    ext ⟨j, i⟩
    simp only [Matrix.vec, hM_entry i j, xiMatrix_def, Matrix.mulVec_diagonal]
    rw [logMean_comm]
  rw [hduhamel, expJacobian_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : (Qᵀ ⊗ₖ Qᵀ) *ᵥ H.vec = B.vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  have h2 : (Q ⊗ₖ Q) *ᵥ (∫ t in (0 : ℝ)..1, F t).vec =
      (Q * (∫ t in (0 : ℝ)..1, F t) * Qᵀ).vec :=
    Matrix.kronecker_mulVec_vec Q (∫ t in (0 : ℝ)..1, F t) Q
  rw [h1, ← hvec_int, h2]

/-- **Full Fréchet derivative of the vectorized matrix exponential at $\log C$**:
on `EuclideanSpace ℝ (Fin n × Fin n)`, the map
$v \mapsto \mathrm{vec}(\exp(\mathrm{mat}(v)))$ has Fréchet derivative $A_C$ at
$\mathrm{vec}(\log C)$. -/
theorem hasFDerivAt_vecToEuclid_exp_matrixLog {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦
        vecToEuclid (NormedSpace.exp (euclidToMat v)))
      (LinearMap.toContinuousLinearMap (expJacobian C).toEuclideanLin)
      (vecToEuclid (matrixLog C)) := by
  have h1 : HasFDerivAt (euclidToMatCLM n) (euclidToMatCLM n) (vecToEuclid (matrixLog C)) :=
    (euclidToMatCLM n).hasFDerivAt
  have h2 : HasFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (TauCeti.expFDeriv ℝ (euclidToMat (vecToEuclid (matrixLog C))))
      (euclidToMat (vecToEuclid (matrixLog C))) :=
    TauCeti.hasFDerivAt_exp (𝕂 := ℝ) _
  have h3 : HasFDerivAt (vecToEuclidCLM n) (vecToEuclidCLM n)
      (NormedSpace.exp (euclidToMat (vecToEuclid (matrixLog C)))) :=
    (vecToEuclidCLM n).hasFDerivAt
  have hcomp := h3.comp (vecToEuclid (matrixLog C)) (h2.comp (vecToEuclid (matrixLog C)) h1)
  convert hcomp using 1
  · funext v
    simp only [Function.comp_apply, vecToEuclidCLM_apply]
  · ext h p
    simp only [ContinuousLinearMap.comp_apply, vecToEuclidCLM_apply, euclidToMatCLM_apply,
      euclidToMat_vecToEuclid, LinearMap.coe_toContinuousLinearMap']
    change ((expJacobian C).toEuclideanLin h).ofLp p =
      (TauCeti.expFDeriv ℝ (matrixLog C) (euclidToMat h)).vec p
    rw [expFDeriv_matrixLog_vec hC (euclidToMat h), euclidToMat_vec]
    rfl

end ExponentialCalculus

/-! ### 3. True Fréchet Derivative of Matrix Logarithm and GFT Map -/

/-- For real numbers $a, b$, the divided difference `dslope Real.log a b` equals the reciprocal
of the logarithmic mean $(\mathrm{logMean}(a, b))^{-1}$. -/
private lemma dslope_log_eq_inv_logMean (a b : ℝ) :
    dslope Real.log a b = (logMean a b)⁻¹ := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same, Real.deriv_log, logMean_self]
  · rw [dslope_of_ne Real.log hne, slope_def_field, logMean_of_ne hne.symm, inv_div]
    have h1 : a - b = -(b - a) := by ring
    have h2 : Real.log a - Real.log b = -(Real.log b - Real.log a) := by ring
    rw [h1, h2, neg_div_neg_eq]

/-- **Daleckii–Krein derivative of the matrix logarithm**: for any positive-definite matrix $C$
and symmetric perturbation $H$, vectorizing `Matrix.daleckiiKreinCLM Real.log ⟨C, hC.isHermitian⟩ H`
equals $A_C^{-1}\,\mathrm{vec}(H)$. -/
theorem daleckiiKreinCLM_log_vec {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (H : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (Matrix.daleckiiKreinCLM Real.log ⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩
        H).vec =
      (expJacobian C)⁻¹ *ᵥ (H : Matrix (Fin n) (Fin n) ℝ).vec := by
  have hH : C.IsHermitian := hC.isHermitian
  set Q := symmEigenvectorMatrix C
  have hQ_eq : (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Q := by
    simp only [Q, symmEigenvectorMatrix_def, hH, ↓reduceDIte]
  rw [Matrix.daleckiiKreinCLM_apply]
  dsimp only
  simp only [conjTranspose_eq_transpose_of_trivial]
  rw [hQ_eq, expJacobian_inv_eq hC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : (Qᵀ ⊗ₖ Qᵀ) *ᵥ (H : Matrix (Fin n) (Fin n) ℝ).vec =
      (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q).vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  rw [h1]
  have h2 :
      ((Matrix.dividedDiffMatrix Real.log C hH).map (algebraMap ℝ ℝ) ⊙
          (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q)).vec =
        xiInvMatrix C *ᵥ (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q).vec := by
    ext ⟨j, i⟩
    simp only [Matrix.vec, Matrix.hadamard_apply, Matrix.map_apply,
      Matrix.dividedDiffMatrix_apply, xiInvMatrix_def, Matrix.mulVec_diagonal]
    rw [← symmEigenvalues_of_isHermitian hH, dslope_log_eq_inv_logMean, logMean_comm]
    rfl
  rw [← h2, Matrix.kronecker_mulVec_vec]

/-- Continuous linear map extracting `WithLp.toLp 2 (vecl M)` from an $n \times n$ matrix $M$. -/
private def veclEuclidCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (StrictLowerTri n) where
  toFun M := WithLp.toLp 2 (vecl M)
  map_add' A B := by ext p; rfl
  map_smul' c A := by ext p; rfl
  cont :=
    (EuclideanSpace.equiv (StrictLowerTri n) ℝ).symm.continuous.comp
      (continuous_pi fun p ↦ (continuous_apply p.1.2).comp (continuous_apply p.1.1))

private lemma veclEuclidCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    veclEuclidCLM n M = WithLp.toLp 2 (vecl M) :=
  rfl

/-- For a positive-definite real matrix $C$, its real spectrum lies inside $(0, \infty)$. -/
private lemma spectrum_subset_Ioi_of_posDef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) :
    spectrum ℝ C ⊆ Set.Ioi (0 : ℝ) := by
  intro x hx
  rw [hC.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hC.eigenvalues_pos i

/-- `Real.log` is $C^1$ on $(0, \infty)$. -/
private lemma contDiffOn_one_log_Ioi : ContDiffOn ℝ 1 Real.log (Set.Ioi (0 : ℝ)) :=
  (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx).of_le le_top

/-- **Full Fréchet derivative of the GFT coordinate map $\gamma(\mathrm{symm}(M))$**:
at any positive-definite matrix $C$, the map
$v \mapsto \gamma(\mathrm{symm}(\mathrm{mat}(v)))$ on `EuclideanSpace` has Fréchet derivative
$E_l A_C^{-1} N_n$. -/
theorem hasFDerivAt_gftVec_symmPart {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦
        WithLp.toLp 2 (gftVec (symmPart (euclidToMat v))))
      (LinearMap.toContinuousLinearMap
        (elimMatrix n * (expJacobian C)⁻¹ * symmMatrix n).toEuclideanLin)
      (vecToEuclid C) := by
  open scoped Matrix.Norms.L2Operator in
  let L_in : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
    (symmPartSelfAdjointCLM n).comp (euclidToMatCLM n)
  have hLin_C :
      L_in (vecToEuclid C) =
        ⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩ := by
    apply Subtype.ext
    simpa [L_in] using symmPart_eq_self_of_isHermitian hC.isHermitian
  have h1 : HasFDerivAt L_in L_in (vecToEuclid C) := L_in.hasFDerivAt
  have h2 :
      HasFDerivAt (Matrix.spectralFun Real.log)
        (Matrix.daleckiiKreinCLM Real.log
          ⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩)
        ⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩ :=
    Matrix.hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi (0 : ℝ))
      contDiffOn_one_log_Ioi (spectrum_subset_Ioi_of_posDef hC)
  have h2' :
      HasFDerivAt (Matrix.spectralFun Real.log)
        (Matrix.daleckiiKreinCLM Real.log
          ⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩)
        (L_in (vecToEuclid C)) := by
    rw [hLin_C]
    exact h2
  have h3 : HasFDerivAt (veclEuclidCLM n) (veclEuclidCLM n)
      (Matrix.spectralFun Real.log (L_in (vecToEuclid C))) :=
    (veclEuclidCLM n).hasFDerivAt
  have hcomp := h3.comp (vecToEuclid C) (h2'.comp (vecToEuclid C) h1)
  convert hcomp using 1
  · funext v
    simp only [Function.comp_apply, veclEuclidCLM_apply, Matrix.spectralFun_def, L_in,
      ContinuousLinearMap.comp_apply, symmPartSelfAdjointCLM_apply, euclidToMatCLM_apply,
      gftVec_def, matrixLog_def]
  · ext h p
    simp only [ContinuousLinearMap.comp_apply, veclEuclidCLM_apply,
      LinearMap.coe_toContinuousLinearMap']
    change ((elimMatrix n * (expJacobian C)⁻¹ * symmMatrix n).toEuclideanLin h).ofLp p =
      vecl (Matrix.daleckiiKreinCLM Real.log
        ⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩ (L_in h)) p
    rw [← elimMatrix_mulVec_vec, daleckiiKreinCLM_log_vec hC (L_in h)]
    change ((elimMatrix n * (expJacobian C)⁻¹ * symmMatrix n) *ᵥ h.ofLp) p =
      (elimMatrix n *ᵥ ((expJacobian C)⁻¹ *ᵥ (symmPart (euclidToMat h)).vec)) p
    rw [vec_symmPart, euclidToMat_vec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-! ### 4. Full Fréchet Derivatives of `covToCorr`, `rhoVec`, and `phiVec` on `EuclideanSpace` -/

/-- Scalar Fréchet derivative of $v \mapsto (v_p)^{-1/2}$ at any point $v_0$ with $v_0(p) = 1$. -/
private lemma hasFDerivAt_inv_sqrt_proj {ι : Type*} [Finite ι] (p : ι)
    {v₀ : EuclideanSpace ℝ ι} (hv₀ : v₀ p = 1) :
    HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ (Real.sqrt (v p))⁻¹)
      ((-(1 / 2 : ℝ)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) p) v₀ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 : ℝ))) (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).sqrt one_ne_zero
  have hinv : HasDerivAt (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (-(1 / 2 : ℝ)) (v₀ p) := by
    rw [hv₀]
    have h := hsq.inv (by simp)
    convert h using 1
    simp only [Real.sqrt_one]
    ring
  have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ v p)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) p) v₀ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) p).hasFDerivAt
  have hcomp := hinv.comp_hasFDerivAt v₀ hproj
  convert hcomp using 1
  ext h
  simp

/-- **Full Fréchet derivative of `covToCorr` on `EuclideanSpace`**: at any positive-definite
correlation matrix $C$, the map $v \mapsto \mathrm{vec}(\mathrm{covToCorr}(\mathrm{mat}(v)))$
has Fréchet derivative $P_C = \mathrm{corrJacobian}(C)$. -/
theorem hasFDerivAt_covToCorr_vecToEuclid {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦
        vecToEuclid (Matrix.covToCorr (euclidToMat v)))
      (LinearMap.toContinuousLinearMap (corrJacobian C).toEuclideanLin)
      (vecToEuclid C) := by
  have hcoord : ∀ p : Fin n × Fin n,
      HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦
          (Matrix.covToCorr (euclidToMat v)).vec p)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) p -
          ((1 / 2 : ℝ) * C p.2 p.1) •
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.2, p.2) +
              PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.1, p.1)))
        (vecToEuclid C) := by
    intro ⟨j, i⟩
    have hi :
        HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ (Real.sqrt (v (i, i)))⁻¹)
          ((-(1 / 2 : ℝ)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (i, i))
          (vecToEuclid C) :=
      hasFDerivAt_inv_sqrt_proj (i, i) (hC.isStandardized i)
    have hj :
        HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ (Real.sqrt (v (j, j)))⁻¹)
          ((-(1 / 2 : ℝ)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (j, j))
          (vecToEuclid C) :=
      hasFDerivAt_inv_sqrt_proj (j, j) (hC.isStandardized j)
    have hij :
        HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ v (j, i))
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (j, i)) (vecToEuclid C) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (j, i)).hasFDerivAt
    have hprod := (hi.mul hij).mul hj
    convert hprod using 1
    · ext v
      simp [Matrix.vec, Matrix.covToCorr_apply]
    · ext h
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, Pi.mul_apply, PiLp.proj_apply, vecToEuclid_apply, hC.isStandardized i,
        hC.isStandardized j, Real.sqrt_one, inv_one, one_mul, smul_eq_mul]
      ring
  have hpi :
      HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ (Matrix.covToCorr (euclidToMat v)).vec)
        (ContinuousLinearMap.pi fun p ↦
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) p -
            ((1 / 2 : ℝ) * C p.2 p.1) •
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.2, p.2) +
                PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.1, p.1)))
        (vecToEuclid C) :=
    hasFDerivAt_pi.mpr hcoord
  have htoLp := (EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt
    (x := (Matrix.covToCorr (euclidToMat (vecToEuclid C))).vec)
  have hcomp := htoLp.comp (vecToEuclid C) hpi
  convert hcomp using 1
  · funext v
    rfl
  · ext h ⟨j, i⟩
    change ((corrJacobian C).toEuclideanLin h).ofLp (j, i) =
      ((ContinuousLinearMap.pi fun p ↦
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) p -
          ((1 / 2 : ℝ) * C p.2 p.1) •
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.2, p.2) +
              PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.1, p.1))) h) (j, i)
    simp only [ContinuousLinearMap.pi_apply, sub_apply, add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
    have heq : ((corrJacobian C).toEuclideanLin h).ofLp (j, i) =
        (corrJacobian C *ᵥ (euclidToMat h).vec) (j, i) := by
      rw [euclidToMat_vec]
      rfl
    rw [heq, corrJacobian_mulVec_vec_apply hC.isSymm (euclidToMat h) (j, i)]
    simp only [euclidToMat_apply]
    ring

/-- **Full Fréchet derivative of `rhoVec` on `EuclideanSpace`**: for any matrix $C$, the linear
coordinate map $v \mapsto \varrho(\mathrm{mat}(v))$ has Fréchet derivative $E_l$. -/
theorem hasFDerivAt_rhoVec_euclid {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ WithLp.toLp 2 (rhoVec (euclidToMat v)))
      (LinearMap.toContinuousLinearMap (elimMatrix n).toEuclideanLin)
      (vecToEuclid C) := by
  have hfun :
      (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ WithLp.toLp 2 (rhoVec (euclidToMat v))) =
        LinearMap.toContinuousLinearMap (elimMatrix n).toEuclideanLin := by
    ext v p
    change rhoVec (euclidToMat v) p = (elimMatrix n *ᵥ v.ofLp) p
    rw [rhoVec_def, ← euclidToMat_vec v, elimMatrix_mulVec_vec]
  rw [hfun]
  exact (LinearMap.toContinuousLinearMap (elimMatrix n).toEuclideanLin).hasFDerivAt

/-- Scalar derivative of Fisher's $z$-transformation: for $|r| < 1$,
$\phi'(r) = (1 - r^2)^{-1}$. -/
theorem hasDerivAt_fisherScalar {r : ℝ} (hr : |r| < 1) :
    HasDerivAt fisherScalar ((1 - r ^ 2)⁻¹) r := by
  have h1 : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  have h2 : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
  have h3 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
  have hdiv := hnum.div hden h2.ne'
  have hlog := hdiv.log (div_pos h1 h2).ne'
  have hmul := hlog.const_mul (1 / 2 : ℝ)
  convert hmul using 1
  · ext x
    rfl
  · simp only [Pi.div_apply]
    field_simp [h1.ne', h2.ne', h3]
    ring

/-- **Full Fréchet derivative of `phiVec` on `EuclideanSpace`**: at any positive-definite
correlation matrix $C$, the map $v \mapsto \phi(\mathrm{mat}(v))$ has Fréchet derivative
$D_\varrho E_l$. -/
theorem hasFDerivAt_phiVec_euclid {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ WithLp.toLp 2 (phiVec (euclidToMat v)))
      (LinearMap.toContinuousLinearMap (fisherJacobianDiag C * elimMatrix n).toEuclideanLin)
      (vecToEuclid C) := by
  have hcoord : ∀ p : StrictLowerTri n,
      HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ phiVec (euclidToMat v) p)
        ((1 - C p.1.1 p.1.2 ^ 2)⁻¹ •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.1.2, p.1.1))
        (vecToEuclid C) := by
    intro p
    have hlt : |C p.1.1 p.1.2| < 1 := hC.abs_apply_lt_one p.row_ne_col
    have hcomp := (hasDerivAt_fisherScalar hlt).comp_hasFDerivAt (vecToEuclid C)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.1.2, p.1.1)).hasFDerivAt
    convert hcomp using 1
    ext h
    simp
  have hpi :
      HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ phiVec (euclidToMat v))
        (ContinuousLinearMap.pi fun p : StrictLowerTri n ↦
          (1 - C p.1.1 p.1.2 ^ 2)⁻¹ •
            PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.1.2, p.1.1))
        (vecToEuclid C) :=
    hasFDerivAt_pi.mpr hcoord
  have htoLp := (EuclideanSpace.equiv (StrictLowerTri n) ℝ).symm.toContinuousLinearMap.hasFDerivAt
    (x := phiVec (euclidToMat (vecToEuclid C)))
  have hcomp := htoLp.comp (vecToEuclid C) hpi
  convert hcomp using 1
  · funext v
    rfl
  · ext h p
    change ((fisherJacobianDiag C * elimMatrix n) *ᵥ h.ofLp) p =
      ((ContinuousLinearMap.pi fun q : StrictLowerTri n ↦
        (1 - C q.1.1 q.1.2 ^ 2)⁻¹ •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (q.1.2, q.1.1)) h) p
    rw [← Matrix.mulVec_mulVec, ← euclidToMat_vec h, elimMatrix_mulVec_vec,
      fisherJacobianDiag_def, Matrix.mulVec_diagonal]
    simp [rhoVec_apply, vecl_apply, euclidToMat_apply]

/-! ### 5. Continuity of Asymptotic Covariances and Sharpness Limits ($C \to I_n$) -/

/-- Continuity of the matrix logarithm composed with symmetrization at any positive-definite
matrix $C$. -/
theorem continuousAt_matrixLog_symmPart {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ matrixLog (symmPart M)) C := by
  open scoped Matrix.Norms.L2Operator in
  have hC_sa :
      symmPartSelfAdjointCLM n C =
        ⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩ :=
    Subtype.ext (symmPart_eq_self_of_isHermitian hC.isHermitian)
  have hlog :
      HasFDerivAt (Matrix.spectralFun Real.log)
        (Matrix.daleckiiKreinCLM Real.log
          ⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩)
        (symmPartSelfAdjointCLM n C) := by
    rw [hC_sa]
    exact Matrix.hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi (0 : ℝ))
      contDiffOn_one_log_Ioi (spectrum_subset_Ioi_of_posDef hC)
  have hcomp := (hlog.comp C (symmPartSelfAdjointCLM n).hasFDerivAt).continuousAt
  convert hcomp using 1
  funext M
  rw [Function.comp_apply, Matrix.spectralFun_def, symmPartSelfAdjointCLM_apply, matrixLog_def]

section ContinuityL2Op

open scoped Matrix.Norms.L2Operator

/-- Positive definiteness is locally preserved under `symmPart` near any positive-definite
matrix $C$. -/
private lemma eventually_posDef_symmPart {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) :
    ∀ᶠ M in 𝓝 C, (symmPart M).PosDef := by
  rcases isEmpty_or_nonempty (Fin n) with hE | hNE
  · refine Filter.Eventually.of_forall fun M ↦ ?_
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (symmPart_isHermitian M) fun x hx ↦ ?_
    exact False.elim (hx (Subsingleton.elim x 0))
  · have hH := hC.isHermitian
    let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    have hμ_pos : 0 < μ := by
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
      rw [show μ = hH.eigenvalues i₀ from hi₀]
      exact hC.eigenvalues_pos i₀
    have hcont : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖symmPart M - C‖) C :=
      ((continuous_symmPart n).sub continuous_const).norm.continuousAt
    have hlt : ∀ᶠ M in 𝓝 C, ‖symmPart M - C‖ < μ := by
      have h0 : ‖symmPart C - C‖ < μ := by
        rw [symmPart_eq_self_of_isHermitian hH, sub_self, norm_zero]
        exact hμ_pos
      exact hcont.eventually (gt_mem_nhds h0)
    filter_upwards [hlt] with M hM
    have hMH : (symmPart M).IsHermitian := symmPart_isHermitian M
    refine hMH.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
    have hweyl : |hMH.eigenvalues i - hH.eigenvalues i| ≤ ‖symmPart M - C‖ :=
      Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm hMH hH
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i)
    have hμ_le : μ ≤ hH.eigenvalues i := Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
    linarith [(abs_le.mp hweyl).1]

/-- For a fixed tangent matrix $H$, the map $X \mapsto \mathrm{expFDeriv}_{\mathbb{R}}(X)(H)$ is
continuous on `Matrix (Fin n) (Fin n) ℝ`. -/
private lemma continuous_expFDeriv_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ TauCeti.expFDeriv ℝ X H) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := TauCeti.normedAlgebraRatOfReal
  have heq :
      (fun X : Matrix (Fin n) (Fin n) ℝ ↦ TauCeti.expFDeriv ℝ X H) =
        fun X ↦ ∫ t in (0 : ℝ)..1,
          NormedSpace.exp ((1 - t) • X) * H * NormedSpace.exp (t • X) := by
    funext X
    exact TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) X H
  rw [heq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  fun_prop

/-- Continuity of the matrix-exponential Jacobian $M \mapsto A_{\mathrm{symm}(M)}$ at any
positive-definite matrix $C$. -/
theorem continuousAt_expJacobian_symmPart {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) :
    ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ expJacobian (symmPart M)) C := by
  rw [ContinuousAt]
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  let Eq : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (Pi.single q (1 : ℝ) : Fin n × Fin n → ℝ) (j, i)
  have hEq_vec : Eq.vec = Pi.single q (1 : ℝ) := by
    ext ⟨j, i⟩
    rfl
  have hcont_rhs :
      ContinuousAt
        (fun M : Matrix (Fin n) (Fin n) ℝ ↦
          (TauCeti.expFDeriv ℝ (matrixLog (symmPart M)) Eq).vec p) C := by
    have h1 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦
        (TauCeti.expFDeriv ℝ X Eq).vec p) := by
      change Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (TauCeti.expFDeriv ℝ X Eq) p.2 p.1)
      exact ((continuous_apply p.1).comp (continuous_apply p.2)).comp
        (continuous_expFDeriv_apply Eq)
    exact h1.continuousAt.comp (continuousAt_matrixLog_symmPart hC)
  have hcont_lhs : ContinuousAt
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ expJacobian (symmPart M) p q) C := by
    refine hcont_rhs.congr ?_
    filter_upwards [eventually_posDef_symmPart hC] with M hM
    rw [expFDeriv_matrixLog_vec hM Eq, hEq_vec, Matrix.mulVec_single_one]
    rfl
  exact hcont_lhs.tendsto

end ContinuityL2Op

/-- Matrix inversion is continuous at any matrix with unit determinant. -/
private lemma continuousAt_matrix_inv {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : IsUnit A.det) :
    ContinuousAt (fun M : Matrix m m ℝ ↦ M⁻¹) A := by
  have hdet_cont : Continuous (Matrix.det : Matrix m m ℝ → ℝ) :=
    continuous_id.matrix_det
  have hadj_cont : Continuous (Matrix.adjugate : Matrix m m ℝ → Matrix m m ℝ) := by
    refine continuous_matrix fun i j ↦ ?_
    rw [show (fun M : Matrix m m ℝ ↦ M.adjugate i j) =
        fun M ↦ (M.updateRow j (Pi.single i 1)).det by
      ext M
      exact Matrix.adjugate_apply M i j]
    refine hdet_cont.comp (continuous_matrix fun a b ↦ ?_)
    by_cases h : a = j
    · subst h
      simp only [Matrix.updateRow_self]
      exact continuous_const
    · simp only [Matrix.updateRow_ne h]
      exact (continuous_apply b).comp (continuous_apply a)
  have hinv_det : ContinuousAt (fun M : Matrix m m ℝ ↦ (M.det)⁻¹) A :=
    (continuousAt_inv₀ hA.ne_zero).comp hdet_cont.continuousAt
  have heq : (fun M : Matrix m m ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact hinv_det.smul hadj_cont.continuousAt

/-- Continuity of the inverse matrix-exponential Jacobian $M \mapsto A_{\mathrm{symm}(M)}^{-1}$
at any positive-definite matrix $C$. -/
theorem continuousAt_expJacobian_inv_symmPart {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) :
    ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (expJacobian (symmPart M))⁻¹) C := by
  have hdet_unit : IsUnit (expJacobian C).det := by
    have hmul : (expJacobian C).det * ((expJacobian C)⁻¹).det = 1 := by
      rw [← Matrix.det_mul, expJacobian_mul_inv hC, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul)
  have hinv : ContinuousAt (fun X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ ↦ X⁻¹)
      (expJacobian (symmPart C)) := by
    rw [symmPart_eq_self_of_isHermitian hC.isHermitian]
    exact continuousAt_matrix_inv hdet_unit
  exact ContinuousAt.comp (g := fun X ↦ X⁻¹) (f := fun M ↦ expJacobian (symmPart M))
    hinv (continuousAt_expJacobian_symmPart hC)

/-- Continuity of the Kronecker product `M ↦ A ⊗ₖ M` for constant $A$. -/
private lemma continuous_kronecker_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ A ⊗ₖ M) :=
  continuous_matrix fun p q ↦
    continuous_const.mul ((continuous_apply q.2).comp (continuous_apply p.2))

/-- Continuity of the Kronecker square `M ↦ M ⊗ₖ M`. -/
private lemma continuous_kronecker_self (n : ℕ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⊗ₖ M) :=
  continuous_matrix fun p q ↦
    ((continuous_apply q.1).comp (continuous_apply p.1)).mul
      ((continuous_apply q.2).comp (continuous_apply p.2))

/-- Continuity of the correlation Jacobian $M \mapsto P_M$. -/
private lemma continuous_corrJacobian (n : ℕ) :
    Continuous (corrJacobian (n := n)) := by
  have heq :
      corrJacobian (n := n) = fun M ↦
        1 - (1 / 2 : ℝ) •
          ((1 + commMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) * diagSelectMatrix n) := by
    ext M p q
    rfl
  rw [heq]
  exact continuous_const.sub
    (((continuous_const.matrix_mul (continuous_kronecker_right 1)).matrix_mul
      continuous_const).const_smul (1 / 2 : ℝ))

/-- Continuity of the elliptical asymptotic correlation covariance $M \mapsto V_M$. -/
private lemma continuous_asymptoticCovCorr (n : ℕ) (κ : ℝ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ asymptoticCovCorr M κ) := by
  have heq :
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ asymptoticCovCorr M κ) = fun M ↦
        (1 + κ) • (corrJacobian M * (M ⊗ₖ M) * (1 + commMatrix n) * (corrJacobian M)ᵀ) := by
    ext M p q
    rfl
  rw [heq]
  exact ((((continuous_corrJacobian n).matrix_mul (continuous_kronecker_self n)).matrix_mul
    continuous_const).matrix_mul (continuous_corrJacobian n).matrix_transpose).const_smul (1 + κ)

/-- Continuity of the raw correlation asymptotic covariance matrix $M \mapsto V_\varrho(M)$ at
every matrix $C$. -/
theorem continuousAt_avarRho {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    ContinuousAt (fun M ↦ avarRho M κ) C := by
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarRho M κ) := by
    have heq :
        (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarRho M κ) =
          fun M ↦ elimMatrix n * asymptoticCovCorr M κ * (elimMatrix n)ᵀ := by
      ext M p q
      rfl
    rw [heq]
    exact (continuous_const.matrix_mul (continuous_asymptoticCovCorr n κ)).matrix_mul
      continuous_const
  exact hcont.continuousAt

/-- Matrix multiplication of two functions continuous at a point is continuous at that point. -/
private lemma continuousAt_matrix_mul {X l m k : Type*} [TopologicalSpace X]
    [Fintype m] {f : X → Matrix l m ℝ} {g : X → Matrix m k ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ f y * g y) x := by
  have hmul : Continuous (fun p : Matrix l m ℝ × Matrix m k ℝ ↦ p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact hmul.continuousAt.comp (hf.prodMk hg)

/-- Continuity of the element-wise Fisher asymptotic covariance matrix $M \mapsto V_\phi(M)$ at
any positive-definite correlation matrix $C$. -/
theorem continuousAt_avarPhi {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (κ : ℝ) :
    ContinuousAt (fun M ↦ avarPhi M κ) C := by
  have hdiag : ContinuousAt (fisherJacobianDiag (n := n)) C := by
    rw [ContinuousAt]
    refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
    by_cases hpq : p = q
    · subst hpq
      have hpos : 0 < 1 - C p.1.1 p.1.2 ^ 2 := hC.one_sub_sq_vecl_pos p
      have hsub : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ 1 - M p.1.1 p.1.2 ^ 2) C :=
        continuousAt_const.sub
          ((((continuous_apply p.1.2).comp (continuous_apply p.1.1)).pow 2).continuousAt)
      have hinv : ContinuousAt
          (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (1 - M p.1.1 p.1.2 ^ 2)⁻¹) C :=
        hsub.inv₀ hpos.ne'
      simpa only [fisherJacobianDiag_apply_same] using hinv.tendsto
    · have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ fisherJacobianDiag M p q) = fun _ ↦ 0 := by
        ext M
        exact fisherJacobianDiag_apply_of_ne M hpq
      rw [heq, fisherJacobianDiag_apply_of_ne C hpq]
      exact tendsto_const_nhds
  have heq :
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarPhi M κ) =
        fun M ↦ fisherJacobianDiag M * avarRho M κ * fisherJacobianDiag M := by
    ext M p q
    rfl
  rw [heq]
  exact continuousAt_matrix_mul (continuousAt_matrix_mul hdiag (continuousAt_avarRho C κ)) hdiag

/-- Continuity of the GFT asymptotic covariance matrix $M \mapsto V_\gamma(\mathrm{symm}(M))$ at
any positive-definite matrix $C$. -/
theorem continuousAt_avarGft_symmPart {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (κ : ℝ) :
    ContinuousAt (fun M ↦ avarGft (symmPart M) κ) C := by
  have heq :
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarGft (symmPart M) κ) =
        fun M ↦ elimMatrix n * (expJacobian (symmPart M))⁻¹ * asymptoticCovCorr (symmPart M) κ *
          (expJacobian (symmPart M))⁻¹ * (elimMatrix n)ᵀ := by
    ext M p q
    rfl
  rw [heq]
  have hinv := continuousAt_expJacobian_inv_symmPart hC
  have hvc : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ asymptoticCovCorr (symmPart M) κ)
      C :=
    ((continuous_asymptoticCovCorr n κ).comp (continuous_symmPart n)).continuousAt
  exact continuousAt_matrix_mul
    (continuousAt_matrix_mul
      (continuousAt_matrix_mul
        (continuousAt_matrix_mul continuousAt_const hinv) hvc) hinv)
    continuousAt_const

/-- Continuity of the conjugated correlation Jacobian $M \mapsto \Pi_{\mathrm{symm}(M)}$ at any
positive-definite matrix $C$. -/
theorem continuousAt_piMatrix_symmPart {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ContinuousAt (fun M ↦ piMatrix (symmPart M)) C := by
  have heq :
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ piMatrix (symmPart M)) =
        fun M ↦ (expJacobian (symmPart M))⁻¹ * corrJacobian (symmPart M) *
          expJacobian (symmPart M) := by
    ext M p q
    rfl
  rw [heq]
  have hinv := continuousAt_expJacobian_inv_symmPart hC
  have hP : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ corrJacobian (symmPart M)) C :=
    ((continuous_corrJacobian n).comp (continuous_symmPart n)).continuousAt
  have hA := continuousAt_expJacobian_symmPart hC
  exact continuousAt_matrix_mul (continuousAt_matrix_mul hinv hP) hA

/-- **Sharpness limit $A_{I_n + \Delta} \to I_{n^2}$ as $\Delta \to 0$** over symmetric
zero-diagonal perturbations $\Delta$. -/
theorem tendsto_expJacobian_one (n : ℕ) :
    Tendsto
      (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        expJacobian (1 + Δ.1))
      (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)
      (𝓝 1) := by
  let g : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} →
      Matrix (Fin n) (Fin n) ℝ := fun Δ ↦ 1 + Δ.1
  have hg : Tendsto g (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩) (𝓝 1) := by
    have hcont : Continuous g := continuous_const.add continuous_subtype_val
    simpa [g] using
      (hcont.continuousAt (x := ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)).tendsto
  have hA : Tendsto (fun M : Matrix (Fin n) (Fin n) ℝ ↦ expJacobian (symmPart M)) (𝓝 1) (𝓝 1) := by
    simpa [symmPart_one, expJacobian_one] using
      (continuousAt_expJacobian_symmPart (Matrix.PosDef.one (n := Fin n))).tendsto
  refine (hA.comp hg).congr fun Δ ↦ ?_
  have hsym : (1 + Δ.1).IsSymm := Matrix.isSymm_one.add Δ.2.1
  simp only [Function.comp_apply, g, symmPart_eq_self_of_isSymm hsym]

/-- **Sharpness limit $\Pi_{I_n + \Delta} \to \Pi_{I_n}$ as $\Delta \to 0$** over symmetric
zero-diagonal perturbations $\Delta$. -/
theorem tendsto_piMatrix_one (n : ℕ) :
    Tendsto
      (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        piMatrix (1 + Δ.1))
      (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)
      (𝓝 (piMatrix (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let g : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} →
      Matrix (Fin n) (Fin n) ℝ := fun Δ ↦ 1 + Δ.1
  have hg : Tendsto g (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩) (𝓝 1) := by
    have hcont : Continuous g := continuous_const.add continuous_subtype_val
    simpa [g] using
      (hcont.continuousAt (x := ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)).tendsto
  have hpi :
      Tendsto (fun M : Matrix (Fin n) (Fin n) ℝ ↦ piMatrix (symmPart M))
        (𝓝 1) (𝓝 (piMatrix (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    simpa [symmPart_one] using
      (continuousAt_piMatrix_symmPart (Matrix.PosDef.one (n := Fin n))).tendsto
  refine (hpi.comp hg).congr fun Δ ↦ ?_
  have hsym : (1 + Δ.1).IsSymm := Matrix.isSymm_one.add Δ.2.1
  simp only [Function.comp_apply, g, symmPart_eq_self_of_isSymm hsym]

section SharpnessNorm

open scoped Matrix.Norms.L2Operator

/-- **Sharpness spectral-norm limit $\|\Pi_{I_n + \Delta}\|_2 \to 1$ as $\Delta \to 0$** for
$n \ge 2$ over symmetric zero-diagonal perturbations $\Delta$. -/
theorem tendsto_l2_opNorm_piMatrix_one {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        ‖piMatrix (1 + Δ.1)‖)
      (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)
      (𝓝 1) := by
  have h := continuous_norm.continuousAt.tendsto.comp (tendsto_piMatrix_one n)
  rw [l2_opNorm_piMatrix_one hn] at h
  exact h

end SharpnessNorm

end Papers.arxiv_2606_13864
