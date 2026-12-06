module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Saxton, Katarzyna Saxton, "Some
   remarks on structured Keyfitz-Kranzer systems", arXiv:2607.28860,
   https://arxiv.org/abs/2607.28860, DOI: https://doi.org/10.1007/s10659-026-10220-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Linear Algebra and Hyperbolic Structure of Keyfitz–Kranzer Systems

Formalization of the flux Jacobian, characteristic polynomial, eigenvalue spectrum, coincidence
locus $\Sigma$, and right/left eigenvector completeness and deficiency for the $n$-dimensional
Keyfitz–Kranzer system $u_t + (\phi(u) u)_x = 0$ from Section 1 of Ralph Saxton and Katarzyna
Saxton, *Some remarks on structured Keyfitz-Kranzer systems* (`arXiv:2607.28860`,
`Ohio-finref4.tex`, lines 105–188).

## Main declarations

- **Flux, Jacobian, and spectrum (`\re{KK}`, `\re{A}`, `\re{char}`, `\re{eival}`)**:
  `kkFlux`, `kkJacobianLin`, `hasFDerivAt_kkFlux`, `fderiv_kkFlux`, `kkJacobianMatrix`,
  `toEuclideanCLM_kkJacobianMatrix`, `toMatrix_kkJacobianLin`, `kkLambda`, `kkMu`,
  `kkJacobianMatrix_charpoly`, `kkJacobianMatrix_charpoly_eval`.
- **Coincidence locus $\Sigma$ and eigenvectors (`\re{n-1}`, `\re{n}`, `\re{Sigma}`)**:
  `kkSigma`, `kkJacobianLin_apply_eq_kkLambda_smul_of_mem_orthogonal`,
  `kkJacobianLin_apply_eq_kkMu_smul_of_mem_span`, `adjoint_kkJacobianLin_apply`,
  `isCompl_span_orthogonal_of_notMem_kkSigma`, `exists_rightEigenvector_basis_of_notMem_kkSigma`,
  `exists_leftEigenvector_basis_of_notMem_kkSigma`,
  `kkJacobianLin_eq_smul_id_of_gradient_eq_zero`,
  `not_exists_rightEigenvector_basis_on_kkSigma`, `not_exists_leftEigenvector_basis_on_kkSigma`.
- **Two-dimensional witnesses**: `witnessPhiTwo`, `witnessPhiTwo_offSigma_complete`,
  `witnessPhiTwo_onSigma_deficient`.

## Source correspondence

- `Ohio-finref4.tex`:
  Section 1 (`lines 105–188`, `\re{KK}`, `\re{A}`, `\re{char}`, `\re{eival}`, `\re{n-1}`,
  `\re{n}`, `\re{Sigma}`).

## Formalization Notes

None for this module. Routine domain hypotheses made explicit in Lean: `1 ≤ n` for
$(\lambda - \phi)^{n-1}$ in `\re{char}` and `u ≠ 0` for eigenvector deficiency on $\Sigma$.
-/

@[expose] public section

noncomputable section

open Filter Metric Module Set Submodule
open scoped Gradient InnerProductSpace Matrix Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2607_28860

section FluxAndJacobian

variable {n : ℕ}

/-- Keyfitz–Kranzer flux vector field $u \mapsto \phi(u)\, u$ on $\mathbb{R}^n$ (`\re{KK}`). -/
def kkFlux (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := φ u • u

/-- Definitional unfolding of `kkFlux`. -/
theorem kkFlux_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    kkFlux φ u = φ u • u := rfl

@[simp]
theorem kkFlux_zero (φ : EuclideanSpace ℝ (Fin n) → ℝ) : kkFlux φ 0 = 0 := by simp [kkFlux]

@[simp]
theorem kkFlux_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : kkFlux φ u i = φ u * u i := rfl

/-- Flux Jacobian linear operator $\mathcal{A}(u) = u \otimes \nabla_u \phi(u) + \phi(u) I$
on $\mathbb{R}^n$ (`\re{A}`). -/
def kkJacobianLin (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient φ u)).smulRight u +
    φ u • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `kkJacobianLin`. -/
theorem kkJacobianLin_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    kkJacobianLin φ u =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient φ u)).smulRight u +
        φ u • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := rfl

@[simp]
theorem kkJacobianLin_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    kkJacobianLin φ u v = ⟪gradient φ u, v⟫_ℝ • u + φ u • v := rfl

@[simp]
theorem kkJacobianLin_zero (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    kkJacobianLin φ 0 = φ 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext v i; simp

/-- Where `φ` is differentiable at `u`, the Fréchet derivative of `kkFlux φ` is
`kkJacobianLin φ u` (`\re{A}`). -/
theorem hasFDerivAt_kkFlux {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ u) : HasFDerivAt (kkFlux φ) (kkJacobianLin φ u) u := by
  refine (hφ.hasGradientAt.hasFDerivAt.smul (hasFDerivAt_id u)).congr_fderiv ?_
  ext v; simp [kkJacobianLin_apply, add_comm]

/-- Where `φ` is differentiable at `u`, `fderiv ℝ (kkFlux φ) u = kkJacobianLin φ u`. -/
theorem fderiv_kkFlux {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ u) :
    fderiv ℝ (kkFlux φ) u = kkJacobianLin φ u := (hasFDerivAt_kkFlux hφ).fderiv

/-- Flux Jacobian matrix $u \otimes \nabla_u \phi(u) + \phi(u) I_n \in M_n(\mathbb{R})$
(`\re{A}`). -/
def kkJacobianMatrix (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec u.ofLp (gradient φ u).ofLp + φ u • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `kkJacobianMatrix`. -/
theorem kkJacobianMatrix_def (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    kkJacobianMatrix φ u =
      Matrix.vecMulVec u.ofLp (gradient φ u).ofLp + φ u • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

@[simp]
theorem kkJacobianMatrix_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    kkJacobianMatrix φ u i j = u i * gradient φ u j + if i = j then φ u else 0 := by
  simp [kkJacobianMatrix, Matrix.vecMulVec_apply, Matrix.one_apply]

@[simp]
theorem kkJacobianMatrix_mulVec (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    kkJacobianMatrix φ u *ᵥ v.ofLp = (kkJacobianLin φ u v).ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, kkJacobianMatrix_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, kkJacobianLin_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

@[simp]
theorem vecMul_kkJacobianMatrix (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u l : EuclideanSpace ℝ (Fin n)) :
    l.ofLp ᵥ* kkJacobianMatrix φ u = (⟪u, l⟫_ℝ • gradient φ u + φ u • l).ofLp := by
  ext j
  simp only [Matrix.vecMul, dotProduct, kkJacobianMatrix_apply, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  · ring

/-- `Matrix.toEuclideanCLM` identifies `kkJacobianMatrix φ u` with `kkJacobianLin φ u`. -/
@[simp]
theorem toEuclideanCLM_kkJacobianMatrix (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (kkJacobianMatrix φ u) = kkJacobianLin φ u := by
  ext v i
  simp [Matrix.ofLp_toEuclideanCLM]

/-- `Matrix.toEuclideanLin` identifies `kkJacobianMatrix φ u` with `kkJacobianLin φ u`. -/
theorem toEuclideanLin_kkJacobianMatrix (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (kkJacobianMatrix φ u) =
      (kkJacobianLin φ u : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_kkJacobianMatrix]

/-- In the standard basis `EuclideanSpace.basisFun (Fin n) ℝ`, the matrix of `kkJacobianLin φ u`
is `kkJacobianMatrix φ u`. -/
theorem toMatrix_kkJacobianLin (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (kkJacobianLin φ u : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      kkJacobianMatrix φ u := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  change (kkJacobianLin φ u (EuclideanSpace.single j 1)) i = kkJacobianMatrix φ u i j
  simp only [kkJacobianLin_apply, kkJacobianMatrix_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.single_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, mul_comm]

/-- First (multiplicity $n - 1$) eigenvalue $\lambda(u) = \phi(u)$ (`\re{eival}`). -/
def kkLambda (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ := φ u

/-- Definitional unfolding of `kkLambda`. -/
theorem kkLambda_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    kkLambda φ u = φ u := rfl

theorem kkLambda_eq_self (φ : EuclideanSpace ℝ (Fin n) → ℝ) : kkLambda φ = φ := rfl

@[simp]
theorem gradient_kkLambda (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    gradient (kkLambda φ) u = gradient φ u := rfl

/-- Last eigenvalue $\mu(u) = \phi(u) + \langle u, \nabla_u \phi(u) \rangle$ (`\re{eival}`). -/
def kkMu (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  φ u + ⟪u, gradient φ u⟫_ℝ

/-- Definitional unfolding of `kkMu`. -/
theorem kkMu_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    kkMu φ u = φ u + ⟪u, gradient φ u⟫_ℝ := rfl

@[simp]
theorem kkMu_zero (φ : EuclideanSpace ℝ (Fin n) → ℝ) : kkMu φ 0 = φ 0 := by simp [kkMu]

@[simp]
theorem kkMu_sub_kkLambda (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    kkMu φ u - kkLambda φ u = ⟪u, gradient φ u⟫_ℝ := by simp [kkMu, kkLambda]

/-- Characteristic polynomial of the Keyfitz–Kranzer Jacobian matrix (`\re{char}`): for `1 ≤ n`,
`(kkJacobianMatrix φ u).charpoly = (X - C (kkLambda φ u)) ^ (n - 1) * (X - C (kkMu φ u))`. -/
theorem kkJacobianMatrix_charpoly (hn : 1 ≤ n) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (kkJacobianMatrix φ u).charpoly =
      (Polynomial.X - Polynomial.C (kkLambda φ u)) ^ (n - 1) *
        (Polynomial.X - Polynomial.C (kkMu φ u)) := by
  have hmat : kkJacobianMatrix φ u =
      Matrix.vecMulVec u.ofLp (gradient φ u).ofLp - Matrix.scalar (Fin n) (-φ u) := by
    ext i j
    by_cases h : i = j <;> simp [h, kkJacobianMatrix_apply, Matrix.vecMulVec_apply,
      Matrix.scalar_apply]
  have hdot : u.ofLp ⬝ᵥ (gradient φ u).ofLp = ⟪u, gradient φ u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hmat, Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec, Fintype.card_fin, hdot,
    Polynomial.smul_eq_C_mul, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_neg, ← sub_eq_add_neg]
  conv_lhs => enter [1, 2]; rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm]
  rw [pow_succ, kkLambda_def, kkMu_def, Polynomial.C_add]
  ring

/-- Evaluation of the characteristic polynomial of `kkJacobianMatrix φ u` (`\re{char}`,
`\re{eival}`). -/
theorem kkJacobianMatrix_charpoly_eval (hn : 1 ≤ n) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (kkJacobianMatrix φ u).charpoly.eval t =
      (t - kkLambda φ u) ^ (n - 1) * (t - kkMu φ u) := by
  rw [kkJacobianMatrix_charpoly hn]; simp

/-- `kkMu φ u` is a root of `(kkJacobianMatrix φ u).charpoly` when `1 ≤ n` (`\re{eival}`). -/
theorem isRoot_kkJacobianMatrix_charpoly_kkMu (hn : 1 ≤ n) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (kkJacobianMatrix φ u).charpoly.IsRoot (kkMu φ u) := by
  simp [Polynomial.IsRoot, kkJacobianMatrix_charpoly_eval hn]

/-- `kkLambda φ u` is a root of `(kkJacobianMatrix φ u).charpoly` when `2 ≤ n` (`\re{eival}`). -/
theorem isRoot_kkJacobianMatrix_charpoly_kkLambda (hn : 2 ≤ n) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (kkJacobianMatrix φ u).charpoly.IsRoot (kkLambda φ u) := by
  simp [Polynomial.IsRoot, kkJacobianMatrix_charpoly_eval (by omega : 1 ≤ n),
    zero_pow (by omega : n - 1 ≠ 0)]

end FluxAndJacobian

section DegeneracyAndEigenvectors

variable {n : ℕ}

/-- Degeneracy locus $\Sigma = \{u \in \mathbb{R}^n : u \cdot \nabla_u \phi(u) = 0\}$ on which
$\lambda = \mu$ (`\re{Sigma}`). -/
def kkSigma (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ⟪u, gradient φ u⟫_ℝ = 0}

/-- Definitional unfolding of `kkSigma`. -/
theorem kkSigma_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    kkSigma φ = {u | ⟪u, gradient φ u⟫_ℝ = 0} := rfl

@[simp]
theorem mem_kkSigma_iff (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ kkSigma φ ↔ ⟪u, gradient φ u⟫_ℝ = 0 := Iff.rfl

theorem zero_mem_kkSigma (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ kkSigma φ := by simp

theorem kkMu_eq_kkLambda_iff (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    kkMu φ u = kkLambda φ u ↔ u ∈ kkSigma φ := by
  rw [← sub_eq_zero, kkMu_sub_kkLambda, mem_kkSigma_iff]

theorem mem_kkSigma_of_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (h : gradient φ u = 0) : u ∈ kkSigma φ := by simp [h]

theorem ne_zero_and_gradient_ne_zero_of_notMem_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∉ kkSigma φ) : u ≠ 0 ∧ gradient φ u ≠ 0 := by
  rw [mem_kkSigma_iff] at hu
  exact ⟨fun h ↦ hu (by simp [h]), fun h ↦ hu (by simp [h])⟩

/-! #### Right and left eigenvectors (`\re{n-1}`, `\re{n}`) -/

theorem kkLambda_sub_kkJacobianLin_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (kkLambda φ u • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        kkJacobianLin φ u) v = -(⟪gradient φ u, v⟫_ℝ • u) := by
  simp [kkLambda_def]

theorem kkJacobianLin_apply_eq_kkLambda_smul_iff (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    kkJacobianLin φ u v = kkLambda φ u • v ↔ ⟪gradient φ u, v⟫_ℝ • u = 0 := by
  simp only [kkJacobianLin_apply, kkLambda_def]
  exact ⟨fun h ↦ by simpa [add_sub_cancel_right, sub_self] using congrArg (· - φ u • v) h,
    fun h ↦ by rw [h, zero_add]⟩

/-- Every vector in $(\nabla_u \phi(u))^\perp$ is a right eigenvector of `kkJacobianLin φ u` with
eigenvalue `kkLambda φ u` (`\re{n-1}`). -/
theorem kkJacobianLin_apply_eq_kkLambda_smul_of_mem_orthogonal
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {u v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ (ℝ ∙ gradient φ u)ᗮ) :
    kkJacobianLin φ u v = kkLambda φ u • v := by
  rw [kkJacobianLin_apply_eq_kkLambda_smul_iff,
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv), zero_smul]

theorem kkJacobianMatrix_mulVec_of_mem_orthogonal (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {u v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (ℝ ∙ gradient φ u)ᗮ) :
    kkJacobianMatrix φ u *ᵥ v.ofLp = kkLambda φ u • v.ofLp := by
  rw [kkJacobianMatrix_mulVec, kkJacobianLin_apply_eq_kkLambda_smul_of_mem_orthogonal φ hv]; rfl

theorem mem_orthogonal_of_kkJacobianLin_apply_eq_kkLambda_smul
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u v : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hv : kkJacobianLin φ u v = kkLambda φ u • v) :
    v ∈ (ℝ ∙ gradient φ u)ᗮ := by
  rw [kkJacobianLin_apply_eq_kkLambda_smul_iff, smul_eq_zero] at hv
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hv.resolve_right hu)

theorem kkMu_sub_kkJacobianLin_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (kkMu φ u • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        kkJacobianLin φ u) v =
      ⟪u, gradient φ u⟫_ℝ • v - ⟪gradient φ u, v⟫_ℝ • u := by
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    kkMu_def, kkJacobianLin_apply, add_smul]
  module

theorem kkJacobianLin_apply_eq_kkMu_smul_iff (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    kkJacobianLin φ u v = kkMu φ u • v ↔
      ⟪gradient φ u, v⟫_ℝ • u = ⟪u, gradient φ u⟫_ℝ • v := by
  simp only [kkJacobianLin_apply, kkMu_def, add_smul]
  exact ⟨fun h ↦ by simpa [add_sub_cancel_right] using congrArg (· - φ u • v) h,
    fun h ↦ by rw [h, add_comm]⟩

/-- Every scalar multiple of `u` is a right eigenvector of `kkJacobianLin φ u` with eigenvalue
`kkMu φ u` (`\re{n}`). -/
theorem kkJacobianLin_apply_eq_kkMu_smul_of_mem_span (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {u v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ ℝ ∙ u) :
    kkJacobianLin φ u v = kkMu φ u • v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [kkJacobianLin_apply_eq_kkMu_smul_iff, inner_smul_right, real_inner_comm (gradient φ u) u,
    smul_smul, mul_comm]

theorem kkJacobianMatrix_mulVec_self (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    kkJacobianMatrix φ u *ᵥ u.ofLp = (kkMu φ u • u).ofLp := by
  rw [kkJacobianMatrix_mulVec,
    kkJacobianLin_apply_eq_kkMu_smul_of_mem_span φ (Submodule.mem_span_singleton_self u)]

theorem mem_span_of_kkJacobianLin_apply_eq_kkMu_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∉ kkSigma φ)
    (hv : kkJacobianLin φ u v = kkMu φ u • v) : v ∈ ℝ ∙ u := by
  rw [mem_kkSigma_iff] at hu; rw [kkJacobianLin_apply_eq_kkMu_smul_iff] at hv
  refine Submodule.mem_span_singleton.mpr ⟨⟪gradient φ u, v⟫_ℝ / ⟪u, gradient φ u⟫_ℝ, ?_⟩
  apply smul_right_injective (EuclideanSpace ℝ (Fin n)) hu
  dsimp only; rw [smul_smul, mul_div_cancel₀ _ hu, hv]

@[simp]
theorem adjoint_kkJacobianLin_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u l : EuclideanSpace ℝ (Fin n)) :
    (kkJacobianLin φ u).adjoint l = ⟪u, l⟫_ℝ • gradient φ u + φ u • l := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, kkJacobianLin_apply, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_add_right, inner_smul_right,
    inner_smul_right, real_inner_comm l u]
  ring

theorem adjoint_kkJacobianLin_apply_eq_kkLambda_smul_iff (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u l : EuclideanSpace ℝ (Fin n)) :
    (kkJacobianLin φ u).adjoint l = kkLambda φ u • l ↔ ⟪u, l⟫_ℝ • gradient φ u = 0 := by
  simp only [adjoint_kkJacobianLin_apply, kkLambda_def]
  exact ⟨fun h ↦ by simpa [add_sub_cancel_right, sub_self] using congrArg (· - φ u • l) h,
    fun h ↦ by rw [h, zero_add]⟩

theorem adjoint_kkJacobianLin_apply_eq_kkLambda_smul_of_mem_orthogonal
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {u l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ (ℝ ∙ u)ᗮ) :
    (kkJacobianLin φ u).adjoint l = kkLambda φ u • l := by
  rw [adjoint_kkJacobianLin_apply_eq_kkLambda_smul_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hl, zero_smul]

theorem vecMul_kkJacobianMatrix_of_mem_orthogonal (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {u l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ (ℝ ∙ u)ᗮ) :
    l.ofLp ᵥ* kkJacobianMatrix φ u = kkLambda φ u • l.ofLp := by
  rw [vecMul_kkJacobianMatrix, ← adjoint_kkJacobianLin_apply,
    adjoint_kkJacobianLin_apply_eq_kkLambda_smul_of_mem_orthogonal φ hl]; rfl

theorem adjoint_kkJacobianLin_apply_eq_kkMu_smul_iff (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u l : EuclideanSpace ℝ (Fin n)) :
    (kkJacobianLin φ u).adjoint l = kkMu φ u • l ↔
      ⟪u, l⟫_ℝ • gradient φ u = ⟪u, gradient φ u⟫_ℝ • l := by
  simp only [adjoint_kkJacobianLin_apply, kkMu_def, add_smul]
  exact ⟨fun h ↦ by simpa [add_sub_cancel_right] using congrArg (· - φ u • l) h,
    fun h ↦ by rw [h, add_comm]⟩

theorem adjoint_kkJacobianLin_apply_eq_kkMu_smul_of_mem_span_gradient
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {u l : EuclideanSpace ℝ (Fin n)}
    (hl : l ∈ ℝ ∙ gradient φ u) :
    (kkJacobianLin φ u).adjoint l = kkMu φ u • l := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hl
  rw [adjoint_kkJacobianLin_apply_eq_kkMu_smul_iff, inner_smul_right, smul_smul, mul_comm]

theorem vecMul_kkJacobianMatrix_gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (gradient φ u).ofLp ᵥ* kkJacobianMatrix φ u = (kkMu φ u • gradient φ u).ofLp := by
  rw [vecMul_kkJacobianMatrix, ← adjoint_kkJacobianLin_apply,
    adjoint_kkJacobianLin_apply_eq_kkMu_smul_of_mem_span_gradient φ
      (Submodule.mem_span_singleton_self (gradient φ u))]

theorem mem_span_gradient_of_adjoint_kkJacobianLin_apply_eq_kkMu_smul
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u l : EuclideanSpace ℝ (Fin n)} (hu : u ∉ kkSigma φ)
    (hl : (kkJacobianLin φ u).adjoint l = kkMu φ u • l) : l ∈ ℝ ∙ gradient φ u := by
  rw [mem_kkSigma_iff] at hu; rw [adjoint_kkJacobianLin_apply_eq_kkMu_smul_iff] at hl
  refine Submodule.mem_span_singleton.mpr ⟨⟪u, l⟫_ℝ / ⟪u, gradient φ u⟫_ℝ, ?_⟩
  apply smul_right_injective (EuclideanSpace ℝ (Fin n)) hu
  dsimp only; rw [smul_smul, mul_div_cancel₀ _ hu, hl]

/-! #### Complete eigenvectors off `Σ` and when `gradient φ u = 0` -/

private lemma isCompl_span_orthogonal_of_inner_ne_zero {v₀ v₁ : EuclideanSpace ℝ (Fin n)}
    (h : ⟪v₀, v₁⟫_ℝ ≠ 0) : IsCompl (ℝ ∙ v₀) (ℝ ∙ v₁)ᗮ := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rintro _ ⟨hx1, hx2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    have hc : c * ⟪v₁, v₀⟫_ℝ = 0 := by
      simpa [inner_smul_right] using Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx2
    have hcu : c = 0 := (mul_eq_zero.mp hc).resolve_right (by simpa [real_inner_comm] using h)
    simp [hcu]
  · intro w _
    let c : ℝ := ⟪v₁, w⟫_ℝ / ⟪v₀, v₁⟫_ℝ
    rw [show w = c • v₀ + (w - c • v₀) from (add_sub_cancel _ _).symm]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v₀)) ?_
    have hcomm : ⟪v₁, v₀⟫_ℝ = ⟪v₀, v₁⟫_ℝ := real_inner_comm _ _
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      hcomm]
    simp [c, h]

/-- Off `Σ`, `ℝ ∙ u` and `(ℝ ∙ gradient φ u)ᗮ` are complementary subspaces. -/
theorem isCompl_span_orthogonal_of_notMem_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∉ kkSigma φ) :
    IsCompl (ℝ ∙ u) (ℝ ∙ gradient φ u)ᗮ :=
  isCompl_span_orthogonal_of_inner_ne_zero hu

/-- Off `Σ`, `ℝ ∙ gradient φ u` and `(ℝ ∙ u)ᗮ` are complementary subspaces (for left
eigenvectors). -/
theorem isCompl_span_gradient_orthogonal_of_notMem_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∉ kkSigma φ) :
    IsCompl (ℝ ∙ gradient φ u) (ℝ ∙ u)ᗮ :=
  isCompl_span_orthogonal_of_inner_ne_zero (by simpa [real_inner_comm] using hu)

private lemma pos_of_ne_zero {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subsingleton.elim v 0) hv
  · exact hn

/-- Dimension of the orthogonal complement `(ℝ ∙ v)ᗮ` of a nonzero vector `v` in `ℝⁿ`. -/
theorem finrank_orthogonal_span_singleton_eq {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ = n - 1 := by
  have hn : 1 ≤ n := pos_of_ne_zero hv
  refine Submodule.finrank_add_finrank_orthogonal' ?_
  rw [finrank_span_singleton hv, finrank_euclideanSpace_fin]
  omega

private lemma exists_eigenvector_basis_of_compl
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {v₀ v₁ : EuclideanSpace ℝ (Fin n)} {lam mu : ℝ}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hcompl : IsCompl (ℝ ∙ v₀) (ℝ ∙ v₁)ᗮ)
    (hmu : T v₀ = mu • v₀) (hlam : ∀ v ∈ (ℝ ∙ v₁)ᗮ, T v = lam • v) :
    ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), ∃ i₀ : Fin n,
      b i₀ = v₀ ∧ T (b i₀) = mu • b i₀ ∧ ∀ i ≠ i₀, T (b i) = lam • b i := by
  have hn : 1 ≤ n := pos_of_ne_zero hv₀
  let bW : Module.Basis (Fin (n - 1)) ℝ (ℝ ∙ v₁)ᗮ :=
    (Module.finBasis ℝ (ℝ ∙ v₁)ᗮ).reindex (finCongr (finrank_orthogonal_span_singleton_eq hv₁))
  let w : Fin (n - 1 + 1) → EuclideanSpace ℝ (Fin n) := Fin.cases v₀ (fun j ↦ (bW j : _))
  have hw : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    change c 0 • v₀ + ∑ j : Fin (n - 1), c j.succ • w j.succ = 0 at hc
    have hmem1 : c 0 • v₀ ∈ ℝ ∙ v₀ :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀)
    have hmem2 : ∑ j : Fin (n - 1), c j.succ • w j.succ ∈ (ℝ ∙ v₁)ᗮ :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bW j).2
    have hmem2' : c 0 • v₀ ∈ (ℝ ∙ v₁)ᗮ := by
      rw [eq_neg_of_add_eq_zero_left hc]; exact Submodule.neg_mem _ hmem2
    have hbot : c 0 • v₀ = 0 :=
      (Submodule.mem_bot (R := ℝ)).mp
        (hcompl.disjoint.eq_bot ▸ Submodule.mem_inf.mpr ⟨hmem1, hmem2'⟩)
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hbot).resolve_right hv₀
    have hsumW : (∑ j : Fin (n - 1), c j.succ • bW j) = 0 := by
      apply Subtype.ext; simpa [w, hc0] using hc
    exact Fin.forall_fin_succ.mpr
      ⟨hc0, Fintype.linearIndependent_iff.mp bW.linearIndependent _ hsumW⟩
  let b₀ : Module.Basis (Fin (n - 1 + 1)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank' w hw (by simp; omega)
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b₀.reindex e
  have h0 : e.symm ⟨0, hn⟩ = (0 : Fin (n - 1 + 1)) := by ext; rfl
  have hb0 : b ⟨0, hn⟩ = v₀ := by
    dsimp [b, b₀]
    rw [Module.Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank', h0]
    rfl
  refine ⟨b, ⟨0, hn⟩, hb0, ?_, fun i hi ↦ ?_⟩
  · rw [hb0]; exact hmu
  · apply hlam
    dsimp [b, b₀]
    rw [Module.Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank']
    have hk0 : e.symm i ≠ 0 := fun hk ↦ hi (e.symm.injective (hk.trans h0.symm))
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hk0
    rw [hj]
    exact SetLike.coe_mem _

/-- Off `Σ`, `kkJacobianLin φ u` admits a complete basis of right eigenvectors (one `μ`-eigenvector
`u` and `n - 1` `λ`-eigenvectors in `(ℝ ∙ gradient φ u)ᗮ`). -/
theorem exists_rightEigenvector_basis_of_notMem_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∉ kkSigma φ) :
    ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∃ i₀ : Fin n, b i₀ = u ∧ kkJacobianLin φ u (b i₀) = kkMu φ u • b i₀ ∧
        ∀ i ≠ i₀, kkJacobianLin φ u (b i) = kkLambda φ u • b i := by
  obtain ⟨hu0, hg0⟩ := ne_zero_and_gradient_ne_zero_of_notMem_kkSigma hu
  exact exists_eigenvector_basis_of_compl hu0 hg0
    (isCompl_span_orthogonal_of_notMem_kkSigma hu)
    (kkJacobianLin_apply_eq_kkMu_smul_of_mem_span φ (Submodule.mem_span_singleton_self u))
    (fun _ hv ↦ kkJacobianLin_apply_eq_kkLambda_smul_of_mem_orthogonal φ hv)

/-- Off `Σ`, `(kkJacobianLin φ u).adjoint` admits a complete basis of left eigenvectors (one
`μ`-eigenvector `gradient φ u` and `n - 1` `λ`-eigenvectors in `(ℝ ∙ u)ᗮ`). -/
theorem exists_leftEigenvector_basis_of_notMem_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∉ kkSigma φ) :
    ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∃ i₀ : Fin n, b i₀ = gradient φ u ∧
        (kkJacobianLin φ u).adjoint (b i₀) = kkMu φ u • b i₀ ∧
        ∀ i ≠ i₀, (kkJacobianLin φ u).adjoint (b i) = kkLambda φ u • b i := by
  obtain ⟨hu0, hg0⟩ := ne_zero_and_gradient_ne_zero_of_notMem_kkSigma hu
  exact exists_eigenvector_basis_of_compl hg0 hu0
    (isCompl_span_gradient_orthogonal_of_notMem_kkSigma hu)
    (adjoint_kkJacobianLin_apply_eq_kkMu_smul_of_mem_span_gradient φ
      (Submodule.mem_span_singleton_self (gradient φ u)))
    (fun _ hl ↦ adjoint_kkJacobianLin_apply_eq_kkLambda_smul_of_mem_orthogonal φ hl)

/-- When `gradient φ u = 0`, the Jacobian reduces to `kkLambda φ u • id`, so every vector is an
eigenvector. -/
theorem kkJacobianLin_eq_smul_id_of_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hgrad : gradient φ u = 0) :
    kkJacobianLin φ u = kkLambda φ u • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext v i; simp [hgrad, kkLambda_def]

theorem kkJacobianLin_apply_of_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hgrad : gradient φ u = 0) (v : EuclideanSpace ℝ (Fin n)) :
    kkJacobianLin φ u v = kkLambda φ u • v := by
  rw [kkJacobianLin_eq_smul_id_of_gradient_eq_zero hgrad]; rfl

/-! #### Eigenvector deficiency on `Σ` (`u ∈ kkSigma φ`, `u ≠ 0`, `gradient φ u ≠ 0`) -/

private lemma rankOne_add_smul_eigenvector_on_orth {a b v : EuclideanSpace ℝ (Fin n)} {lam c : ℝ}
    (horth : ⟪a, b⟫_ℝ = 0) (hb : b ≠ 0) (hv : v ≠ 0) (heig : ⟪a, v⟫_ℝ • b + lam • v = c • v) :
    c = lam ∧ v ∈ (ℝ ∙ a)ᗮ := by
  have h1 : (c - lam) • v = ⟪a, v⟫_ℝ • b := by rw [sub_smul, ← heig, add_sub_cancel_right]
  have hinner := congrArg (fun w ↦ ⟪a, w⟫_ℝ) h1
  rw [inner_smul_right, inner_smul_right, horth, mul_zero] at hinner
  have hc : c = lam := by
    rcases mul_eq_zero.mp hinner with hcf | hav
    · exact sub_eq_zero.mp hcf
    · rw [hav, zero_smul, smul_eq_zero] at h1; exact sub_eq_zero.mp (h1.resolve_right hv)
  refine ⟨hc, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_⟩
  rw [hc, sub_self, zero_smul, eq_comm, smul_eq_zero] at h1
  exact h1.resolve_right hb

private lemma not_exists_basis_subset_orthogonal
    (T : EuclideanSpace ℝ (Fin n) → ℝ → Prop) {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0)
    (hsub : ∀ v, v ≠ 0 → (∃ c, T v c) → v ∈ (ℝ ∙ a)ᗮ) :
    ¬ ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), ∀ i, ∃ c, T (b i) c := by
  rintro ⟨b, hb⟩
  have hle : ⊤ ≤ (ℝ ∙ a)ᗮ := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hsub (b i) (b.ne_zero i) (hb i)
  have htop : (ℝ ∙ a)ᗮ = ⊤ := top_unique hle
  rw [Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot] at htop
  exact ha htop

theorem kkJacobianLin_apply_eq_kkMu_smul_iff_of_mem_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hSigma : u ∈ kkSigma φ) (hu : u ≠ 0) :
    kkJacobianLin φ u v = kkMu φ u • v ↔ v ∈ (ℝ ∙ gradient φ u)ᗮ := by
  rw [(kkMu_eq_kkLambda_iff φ u).mpr hSigma]
  exact ⟨mem_orthogonal_of_kkJacobianLin_apply_eq_kkLambda_smul hu,
    kkJacobianLin_apply_eq_kkLambda_smul_of_mem_orthogonal φ⟩

theorem eq_kkLambda_and_mem_orthogonal_of_kkJacobianLin_eigenvector_on_kkSigma
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u v : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hSigma : u ∈ kkSigma φ) (hu : u ≠ 0) (hv : v ≠ 0)
    (heig : kkJacobianLin φ u v = c • v) :
    c = kkLambda φ u ∧ v ∈ (ℝ ∙ gradient φ u)ᗮ :=
  rankOne_add_smul_eigenvector_on_orth (by simpa [real_inner_comm] using hSigma) hu hv heig

/-- On `Σ`, if `u ≠ 0` and `gradient φ u ≠ 0`, `kkJacobianLin φ u` admits no basis of right
eigenvectors (every eigenvector lies in the proper `(n - 1)`-dimensional subspace
`(ℝ ∙ gradient φ u)ᗮ`). -/
theorem not_exists_rightEigenvector_basis_on_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hSigma : u ∈ kkSigma φ) (hu : u ≠ 0)
    (hgrad : gradient φ u ≠ 0) :
    ¬ ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        ∀ i, ∃ c : ℝ, kkJacobianLin φ u (b i) = c • b i :=
  not_exists_basis_subset_orthogonal (fun v c ↦ kkJacobianLin φ u v = c • v) hgrad
    fun _ hv ⟨_, hc⟩ ↦
      (eq_kkLambda_and_mem_orthogonal_of_kkJacobianLin_eigenvector_on_kkSigma hSigma hu hv hc).2

theorem adjoint_kkJacobianLin_apply_eq_kkMu_smul_iff_of_mem_kkSigma
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u l : EuclideanSpace ℝ (Fin n)}
    (hSigma : u ∈ kkSigma φ) (hgrad : gradient φ u ≠ 0) :
    (kkJacobianLin φ u).adjoint l = kkMu φ u • l ↔ l ∈ (ℝ ∙ u)ᗮ := by
  rw [(kkMu_eq_kkLambda_iff φ u).mpr hSigma, adjoint_kkJacobianLin_apply_eq_kkLambda_smul_iff,
    smul_eq_zero, Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact ⟨fun h ↦ h.resolve_right hgrad, fun h ↦ Or.inl h⟩

theorem eq_kkLambda_and_mem_orthogonal_of_adjoint_eigenvector_on_kkSigma
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u l : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hSigma : u ∈ kkSigma φ) (hgrad : gradient φ u ≠ 0) (hl : l ≠ 0)
    (heig : (kkJacobianLin φ u).adjoint l = c • l) :
    c = kkLambda φ u ∧ l ∈ (ℝ ∙ u)ᗮ := by
  rw [adjoint_kkJacobianLin_apply] at heig
  exact rankOne_add_smul_eigenvector_on_orth hSigma hgrad hl heig

/-- On `Σ`, if `u ≠ 0` and `gradient φ u ≠ 0`, `(kkJacobianLin φ u).adjoint` admits no basis of
left eigenvectors (every left eigenvector lies in the proper `(n - 1)`-dimensional subspace
`(ℝ ∙ u)ᗮ`). -/
theorem not_exists_leftEigenvector_basis_on_kkSigma {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hSigma : u ∈ kkSigma φ) (hu : u ≠ 0)
    (hgrad : gradient φ u ≠ 0) :
    ¬ ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        ∀ i, ∃ c : ℝ, (kkJacobianLin φ u).adjoint (b i) = c • b i :=
  not_exists_basis_subset_orthogonal (fun l c ↦ (kkJacobianLin φ u).adjoint l = c • l) hu
    fun _ hl ⟨_, hc⟩ ↦
      (eq_kkLambda_and_mem_orthogonal_of_adjoint_eigenvector_on_kkSigma hSigma hgrad hl hc).2

end DegeneracyAndEigenvectors

section TwoDimWitnesses

private lemma ne_zero_of_coord {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (i : Fin n) (hi : v i ≠ 0) :
    v ≠ 0 := fun h ↦ hi (by simp [h])

/-- Quadratic-plus-linear scalar function `φ₂(u) = u₀² + u₁` on `ℝ²`. -/
def witnessPhiTwo (u : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 ^ 2 + u 1

/-- Definitional unfolding of `witnessPhiTwo`. -/
theorem witnessPhiTwo_def (u : EuclideanSpace ℝ (Fin 2)) :
    witnessPhiTwo u = u 0 ^ 2 + u 1 := rfl

@[simp]
theorem witnessPhiTwo_apply (u : EuclideanSpace ℝ (Fin 2)) :
    witnessPhiTwo u = u 0 ^ 2 + u 1 := rfl

theorem gradient_witnessPhiTwo (u : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessPhiTwo u = !₂[2 * u 0, 1] := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u := by
    simpa [smul_eq_mul, mul_comm] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)).pow 2
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)
  exact (hasGradientAt_iff_hasFDerivAt.mpr ((h1.add h2).congr_fderiv (by
    ext v; simp [Fin.sum_univ_two, PiLp.inner_apply]; ring))).gradient

/-- Off `Σ` at `u = !₂[1, 1]` in `ℝ²`, `witnessPhiTwo` has complete right and left eigenvector
bases (`λ = 2`, `μ = 5`). -/
theorem witnessPhiTwo_offSigma_complete :
    (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∉ kkSigma witnessPhiTwo ∧
      (∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
        ∃ i₀ : Fin 2, b i₀ = !₂[1, 1] ∧
          kkJacobianLin witnessPhiTwo !₂[1, 1] (b i₀) =
            kkMu witnessPhiTwo !₂[1, 1] • b i₀ ∧
          ∀ i ≠ i₀, kkJacobianLin witnessPhiTwo !₂[1, 1] (b i) =
            kkLambda witnessPhiTwo !₂[1, 1] • b i) ∧
      (∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
        ∃ i₀ : Fin 2, b i₀ = gradient witnessPhiTwo !₂[1, 1] ∧
          (kkJacobianLin witnessPhiTwo !₂[1, 1]).adjoint (b i₀) =
            kkMu witnessPhiTwo !₂[1, 1] • b i₀ ∧
          ∀ i ≠ i₀, (kkJacobianLin witnessPhiTwo !₂[1, 1]).adjoint (b i) =
            kkLambda witnessPhiTwo !₂[1, 1] • b i) := by
  have hnot : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∉ kkSigma witnessPhiTwo := by
    rw [mem_kkSigma_iff, gradient_witnessPhiTwo]
    norm_num [PiLp.inner_apply, Fin.sum_univ_two]
  exact ⟨hnot, exists_rightEigenvector_basis_of_notMem_kkSigma hnot,
    exists_leftEigenvector_basis_of_notMem_kkSigma hnot⟩

/-- On `Σ` at `u = !₂[1, -2]` in `ℝ²`, `witnessPhiTwo` has nonzero gradient `!₂[2, 1]` and
suffers both right and left eigenvector deficiency. -/
theorem witnessPhiTwo_onSigma_deficient :
    (!₂[1, -2] : EuclideanSpace ℝ (Fin 2)) ∈ kkSigma witnessPhiTwo ∧
      (!₂[1, -2] : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      gradient witnessPhiTwo !₂[1, -2] ≠ 0 ∧
      (¬ ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
        ∀ i, ∃ c : ℝ, kkJacobianLin witnessPhiTwo !₂[1, -2] (b i) = c • b i) ∧
      (¬ ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
        ∀ i, ∃ c : ℝ, (kkJacobianLin witnessPhiTwo !₂[1, -2]).adjoint (b i) = c • b i) := by
  have hSigma : (!₂[1, -2] : EuclideanSpace ℝ (Fin 2)) ∈ kkSigma witnessPhiTwo := by
    rw [mem_kkSigma_iff, gradient_witnessPhiTwo]
    norm_num [PiLp.inner_apply, Fin.sum_univ_two]
  have hu := ne_zero_of_coord (v := (!₂[1, -2] : EuclideanSpace ℝ (Fin 2))) 0 (by norm_num)
  have hgrad : gradient witnessPhiTwo !₂[1, -2] ≠ 0 := by
    rw [gradient_witnessPhiTwo]; exact ne_zero_of_coord 0 (by norm_num)
  exact ⟨hSigma, hu, hgrad, not_exists_rightEigenvector_basis_on_kkSigma hSigma hu hgrad,
    not_exists_leftEigenvector_basis_on_kkSigma hSigma hu hgrad⟩

end TwoDimWitnesses

end Papers.arxiv_2607_28860
