module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noel Thomas, "No Subspace to Track:
   Non-Identifiability and Optimizer State in Low-Rank Training", arXiv:2607.05872 (v2),
   https://arxiv.org/abs/2607.05872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2607_05872.SubspaceGeometry

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# MMSE First-Moment Transport and Spectral Coverage

MMSE linear first-moment transport across subspace rotations under isotropic Gaussian gradients,
Gaussian and general second-moment spectral coverage, and an anisotropic Gaussian counterexample
from Noel Thomas, *No Subspace to Track: Non-Identifiability and Optimizer State in Low-Rank
Training* (`arXiv:2607.05872v2`).

## Main declarations
- `Papers.«arxiv-2607.05872».projectedMoment`,
  `Papers.«arxiv-2607.05872».orth_decomp_projectedMoment`,
  `Papers.«arxiv-2607.05872».projectedMoment_eq_crossGram_add_compl`
- `Papers.«arxiv-2607.05872».mmse_first_moment_transport_decomp`,
  `Papers.«arxiv-2607.05872».mmse_first_moment_transport_le`,
  `Papers.«arxiv-2607.05872».mmse_first_moment_transport_eq_iff`
- `Papers.«arxiv-2607.05872».energyCaptureVec`,
  `Papers.«arxiv-2607.05872».integral_proj_norm_sq_of_secondMoment`,
  `Papers.«arxiv-2607.05872».coverage_ratio_of_expectations_of_secondMoment`,
  `Papers.«arxiv-2607.05872».coverage_ratio_of_expectations`,
  `Papers.«arxiv-2607.05872».coverage_ratio_of_expectations_le_top_eigenvectors`,
  `Papers.«arxiv-2607.05872».integral_energyCaptureVec_isotropicGaussian`
- `Papers.«arxiv-2607.05872».anisotropic_coverage_expectation_lt_spectral_ratio`,
  `Papers.«arxiv-2607.05872».counterexample_prop_coverage_fin2`

## Source correspondence
- `sections/appendix.tex`: Appendix C (`\label{app:mmse}`, `\label{prop:mmse}`, lines 126–145)
  and Appendix D (`\label{app:coverage}`, `\label{prop:coverage}`, lines 147–165).
- `sections/energy.tex`: spectral coverage (`\label{sec:energy}`, `\label{eq:coverage}`,
  lines 8–17).

## Formalization notes
In `arXiv:2607.05872v2` (`sections/energy.tex`, Eq. `\label{eq:coverage}`;
`sections/appendix.tex`, `\label{prop:coverage}`), the statement asserts
`𝔼_g[γ_g] = (∑_{i=1}^r λ_i) / (∑_{i=1}^n λ_i)`, whereas the proof computes the ratio of
expectations `(𝔼_g[‖U Uᵀ g‖^2]) / (𝔼_g[‖g‖^2])`. The literal expectation of the ratio equals
`r / n` in the isotropic Gaussian case (`integral_energyCaptureVec_isotropicGaussian`), while for
anisotropic centered Gaussians with `0 < λ₂ < λ₁` it satisfies
`𝔼_g[γ_g] < λ₁ / (λ₁ + λ₂)` (`anisotropic_coverage_expectation_lt_spectral_ratio`,
`counterexample_prop_coverage_fin2`).
-/

public section

open Matrix MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace Matrix.Norms.Frobenius ENNReal NNReal

namespace Papers.arxiv_2607_05872

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "𝒩₀(" S ")" => multivariateGaussian 0 S

section TransportAndCoverage
variable {k m n r : ℕ}

/-! ### Projected first moment and orthogonal residual decomposition -/

/-- Projected gradient vector `Uᵀ g` in `EuclideanSpace ℝ (Fin r)` inside an `m × r` basis `U`. -/
noncomputable def projectedMoment (U : Matrix (Fin m) (Fin r) ℝ) (g : E(m)) : E(r) :=
  Uᵀ.toEuclideanLin g
lemma projectedMoment_def (U : Matrix (Fin m) (Fin r) ℝ) (g : E(m)) :
    projectedMoment U g = Uᵀ.toEuclideanLin g := by unfold projectedMoment; rfl
@[simp] lemma projectedMoment_apply (U : Matrix (Fin m) (Fin r) ℝ) (g : E(m)) (i : Fin r) :
    projectedMoment U g i = ∑ j : Fin m, U j i * g j := by
  simp [projectedMoment_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
@[simp] lemma projectedMoment_zero_right (U : Matrix (Fin m) (Fin r) ℝ) :
    projectedMoment U 0 = 0 := by simp [projectedMoment_def]
private lemma mul_toEuclideanLin_eq {α β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm
private lemma frobenius_sq_eq_trace {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq]
  simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A
private lemma measurable_toEuclideanLin (M : Matrix (Fin k) (Fin m) ℝ) :
    Measurable (M.toEuclideanLin : E(m) → E(k)) :=
  (LinearMap.toContinuousLinearMap M.toEuclideanLin).continuous.measurable
private lemma posSemidef_mul_mul_transpose {α β : Type*} [Finite α] [Fintype β]
    {S : Matrix β β ℝ} (hS : S.PosSemidef) (M : Matrix α β ℝ) : (M * S * Mᵀ).PosSemidef := by
  simpa using hS.mul_mul_conjTranspose_same M
private lemma orthogonalGroup_transpose_mul (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Q.1ᵀ * Q.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
/-- Decomposition `g = U_old (U_oldᵀ g) + (1 - U_old * U_oldᵀ) g` of any vector `g`. -/
theorem orth_decomp_projectedMoment (U_old : Matrix (Fin m) (Fin r) ℝ) (g : E(m)) :
    g = U_old.toEuclideanLin (projectedMoment U_old g) + (1 - U_old * U_oldᵀ).toEuclideanLin g := by
  rw [projectedMoment_def, ← mul_toEuclideanLin_eq, ← LinearMap.add_apply, ← map_add]; simp
/-- Transport decomposition `U_newᵀ g = (U_newᵀ U_old) (U_oldᵀ g) + U_newᵀ (1 - U_old U_oldᵀ) g`. -/
theorem projectedMoment_eq_crossGram_add_compl (U_new U_old : Matrix (Fin m) (Fin r) ℝ)
    (g : E(m)) : projectedMoment U_new g = (crossGram U_new U_old).toEuclideanLin
      (projectedMoment U_old g) + (U_newᵀ * (1 - U_old * U_oldᵀ)).toEuclideanLin g := by
  conv_lhs => rw [orth_decomp_projectedMoment U_old g]
  rw [projectedMoment_def, map_add, ← mul_toEuclideanLin_eq, ← mul_toEuclideanLin_eq, crossGram_def]
private lemma norm_sub_mul_transpose_sq_of_isOrthonormalCols
    {U_new U_old : Matrix (Fin m) (Fin r) ℝ} (hold : U_old.IsOrthonormalCols)
    (A : Matrix (Fin r) (Fin r) ℝ) : ‖U_newᵀ - A * U_oldᵀ‖ ^ 2 =
      ‖crossGram U_new U_old - A‖ ^ 2 + ‖U_newᵀ * (1 - U_old * U_oldᵀ)‖ ^ 2 := by
  set X := (crossGram U_new U_old - A) * U_oldᵀ; set Y := U_newᵀ * (1 - U_old * U_oldᵀ)
  have hYXt : Y * Xᵀ = 0 := by
    simp only [X, Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 - U_old * U_oldᵀ), Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc
      U_old, Matrix.isOrthonormalCols_iff.mp hold, Matrix.mul_one, sub_self, Matrix.zero_mul,
      Matrix.mul_zero]
  rw [show U_newᵀ - A * U_oldᵀ = X + Y by simp only [X, Y, Matrix.sub_mul, crossGram_def,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel, norm_add_sq_real,
    show ⟪X, Y⟫_ℝ = 0 by rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm, hYXt, Matrix.trace_zero],
    hold.frobenius_norm_mul_transpose_right]; ring

/-! ### Multivariate Gaussian pushforward and second-moment calculus -/

private lemma map_toEuclideanLin_multivariateGaussian (M : Matrix (Fin k) (Fin m) ℝ)
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) :
    (𝒩₀(S)).map M.toEuclideanLin = 𝒩₀(M * S * Mᵀ) := by
  let L := LinearMap.toContinuousLinearMap M.toEuclideanLin; change (𝒩₀(S)).map L = 𝒩₀(M * S * Mᵀ)
  refine IsGaussian.ext (by simp [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
    integral_id_multivariateGaussian]) ?_
  ext x y; rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
    covarianceBilin_multivariateGaussian (posSemidef_mul_mul_transpose hS M)]
  have hadj (u : E(k)) : L.adjoint u = Mᵀ.toEuclideanLin u := ext_inner_right ℝ fun z ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪u, M.toEuclideanLin z⟫_ℝ = _
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [hadj x, hadj y]; change (Mᵀ *ᵥ x.ofLp) ⬝ᵥ S *ᵥ (Mᵀ *ᵥ y.ofLp) = _
  rw [Matrix.mulVec_transpose M, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- Expected squared Euclidean norm `∫ ‖g‖^2 ∂𝒩(0, S) = tr(S)` for positive semidefinite `S`. -/
theorem integral_norm_sq_multivariateGaussian {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∫ g : E(n), ‖g‖ ^ 2 ∂(𝒩₀(S)) = S.trace := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [integral_finsetSum Finset.univ fun i _ ↦ by
    simpa [EuclideanSpace.coe_proj] using ((EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ)
      i).comp_memLp' IsGaussian.memLp_two_id).integrable_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : E(n))) hS (i := i)
  rw [← (integral_map hmp.measurable.aemeasurable (by fun_prop) :
    ∫ t : ℝ, t ^ 2 ∂((𝒩₀(S)).map (fun g ↦ g i)) = _), hmp.map_eq]
  simpa [Matrix.diag, Real.coe_toNNReal (S i i) hS.diag_nonneg] using
    TauCeti.Probability.integral_sq_gaussianReal 0 (S i i).toNNReal
/-- Squared norm of `M.toEuclideanLin g` is integrable under centered `multivariateGaussian`. -/
theorem integrable_norm_sq_toEuclideanLin_multivariateGaussian (M : Matrix (Fin k) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    Integrable (fun g : E(m) ↦ ‖M.toEuclideanLin g‖ ^ 2) (𝒩₀(S)) :=
  ((LinearMap.toContinuousLinearMap M.toEuclideanLin).comp_memLp'
    IsGaussian.memLp_two_id).integrable_norm_pow (by decide)
/-- Second moment `∫ ‖M g‖^2 ∂𝒩(0, S) = tr(M S Mᵀ)` for positive semidefinite `S`. -/
theorem integral_norm_sq_toEuclideanLin_multivariateGaussian (M : Matrix (Fin k) (Fin m) ℝ)
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) :
    ∫ g : E(m), ‖M.toEuclideanLin g‖ ^ 2 ∂(𝒩₀(S)) = (M * S * Mᵀ).trace := by
  rw [← (integral_map (measurable_toEuclideanLin M).aemeasurable (by fun_prop) : ∫ y : E(k),
    ‖y‖ ^ 2 ∂((𝒩₀(S)).map (M.toEuclideanLin : E(m) → E(k))) = _),
    map_toEuclideanLin_multivariateGaussian M hS]
  exact integral_norm_sq_multivariateGaussian (posSemidef_mul_mul_transpose hS M)
/-- Isotropic Gaussian second-moment identity `∫ ‖M g‖^2 ∂𝒩(0, σ^2 I_m) = σ^2 ‖M‖_F^2`. -/
theorem integral_norm_sq_toEuclideanLin_isotropicGaussian (M : Matrix (Fin k) (Fin m) ℝ) (σ : ℝ) :
    ∫ g : E(m), ‖M.toEuclideanLin g‖ ^ 2 ∂(𝒩₀((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))) =
      σ ^ 2 * ‖M‖ ^ 2 := by
  rw [integral_norm_sq_toEuclideanLin_multivariateGaussian M (.smul .one (sq_nonneg σ)),
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm M Mᵀ, ← frobenius_sq_eq_trace]

/-! ### MMSE linear first-moment transport and uniqueness -/

/-- Under any centered Gaussian `𝒩(0, S)`, `(U_newᵀ (1 - U_old U_oldᵀ)) g` has zero mean. -/
theorem integral_compl_projectedMoment_eq_zero (U_new U_old : Matrix (Fin m) (Fin r) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    ∫ g : E(m), (U_newᵀ * (1 - U_old * U_oldᵀ)).toEuclideanLin g ∂(𝒩₀(S)) = 0 := by
  change ∫ g : E(m), LinearMap.toContinuousLinearMap _ g ∂(𝒩₀(S)) = 0
  rw [ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id,
    integral_id_multivariateGaussian, map_zero]
/-- Under `g ~ 𝒩(0, σ^2 I_m)` and orthonormal `U_old`, `B (U_oldᵀ g)` is orthogonal in `L^2` to
the complement residual `(U_newᵀ (1 - U_old U_oldᵀ)) g`. -/
theorem integral_inner_projectedMoment_compl_isotropicGaussian
    {U_new U_old : Matrix (Fin m) (Fin r) ℝ} (hold : U_old.IsOrthonormalCols)
    (B : Matrix (Fin r) (Fin r) ℝ) (σ : ℝ) :
    ∫ g : E(m), ⟪B.toEuclideanLin (projectedMoment U_old g),
        (U_newᵀ * (1 - U_old * U_oldᵀ)).toEuclideanLin g⟫_ℝ
        ∂(𝒩₀((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))) = 0 := by
  let X := B * U_oldᵀ; let Y := U_newᵀ * (1 - U_old * U_oldᵀ)
  have hpol (g : E(m)) : ⟪B.toEuclideanLin (projectedMoment U_old g), Y.toEuclideanLin g⟫_ℝ =
      (‖(X + Y).toEuclideanLin g‖ ^ 2 - ‖X.toEuclideanLin g‖ ^ 2 -
        ‖Y.toEuclideanLin g‖ ^ 2) / 2 := by
    rw [projectedMoment_def, ← mul_toEuclideanLin_eq B U_oldᵀ g]
    change ⟪X.toEuclideanLin g, _⟫_ℝ = _; rw [map_add, LinearMap.add_apply, norm_add_sq_real]; ring
  have hi (M : Matrix (Fin r) (Fin m) ℝ) := integrable_norm_sq_toEuclideanLin_multivariateGaussian M
    ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
  have hsub : Integrable (fun g : E(m) ↦ ‖(X + Y).toEuclideanLin g‖ ^ 2 - ‖X.toEuclideanLin g‖ ^ 2)
      (𝒩₀((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))) := (hi (X + Y)).sub (hi X)
  change ∫ g : E(m), ⟪B.toEuclideanLin (projectedMoment U_old g), Y.toEuclideanLin g⟫_ℝ ∂_ = 0
  simp_rw [hpol]; rw [MeasureTheory.integral_div, integral_sub hsub (hi Y),
    integral_sub (hi (X + Y)) (hi X), integral_norm_sq_toEuclideanLin_isotropicGaussian (X + Y) σ,
    integral_norm_sq_toEuclideanLin_isotropicGaussian X σ,
    integral_norm_sq_toEuclideanLin_isotropicGaussian Y σ]
  have heq := norm_sub_mul_transpose_sq_of_isOrthonormalCols (U_new := U_new) hold
    (crossGram U_new U_old - B)
  rw [sub_sub_cancel, show U_newᵀ - (crossGram U_new U_old - B) * U_oldᵀ = X + Y by simp only
    [X, Y, Matrix.sub_mul, crossGram_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel]
    at heq; rw [heq, show ‖X‖ = ‖B‖ from hold.frobenius_norm_mul_transpose_right B]; ring
/-- Bias-variance MSE decomposition for linear first-moment transport under `g ~ 𝒩(0, σ^2 I_m)`
when `U_old` has orthonormal columns. -/
theorem mmse_first_moment_transport_decomp {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hold : U_old.IsOrthonormalCols) (σ : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    (∫ g : E(m), ‖projectedMoment U_new g - A.toEuclideanLin (projectedMoment U_old g)‖ ^ 2
        ∂(𝒩₀((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))) =
      σ ^ 2 * ‖crossGram U_new U_old - A‖ ^ 2 + σ ^ 2 * ‖U_newᵀ * (1 - U_old * U_oldᵀ)‖ ^ 2 := by
  simp_rw [show ∀ g, projectedMoment U_new g - A.toEuclideanLin (projectedMoment U_old g) =
    (U_newᵀ - A * U_oldᵀ).toEuclideanLin g from fun g ↦ by rw [projectedMoment_def,
      projectedMoment_def, ← mul_toEuclideanLin_eq, ← LinearMap.sub_apply, ← map_sub]]
  rw [integral_norm_sq_toEuclideanLin_isotropicGaussian (U_newᵀ - A * U_oldᵀ) σ,
    norm_sub_mul_transpose_sq_of_isOrthonormalCols hold A, mul_add]
/-- At `A = crossGram U_new U_old`, MSE equals `σ^2 ‖U_newᵀ (1 - U_old U_oldᵀ)‖_F^2`. -/
theorem mmse_first_moment_transport_at_crossGram {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hold : U_old.IsOrthonormalCols) (σ : ℝ) :
    (∫ g : E(m), ‖projectedMoment U_new g - (crossGram U_new U_old).toEuclideanLin
        (projectedMoment U_old g)‖ ^ 2 ∂(𝒩₀((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))) =
      σ ^ 2 * ‖U_newᵀ * (1 - U_old * U_oldᵀ)‖ ^ 2 := by
  rw [mmse_first_moment_transport_decomp hold σ (crossGram U_new U_old), sub_self, norm_zero]; ring
/-- For orthonormal `U_new, U_old`, `‖U_newᵀ (1 - U_old U_oldᵀ)‖_F^2 = r - reproducibleRank`. -/
theorem norm_transpose_mul_compl_sq_eq_sub_reproducibleRank
    {U_new U_old : Matrix (Fin m) (Fin r) ℝ} (hnew : U_new.IsOrthonormalCols)
    (hold : U_old.IsOrthonormalCols) :
    ‖U_newᵀ * (1 - U_old * U_oldᵀ)‖ ^ 2 = (r : ℝ) - reproducibleRank U_new U_old := by
  have h0 := norm_sub_mul_transpose_sq_of_isOrthonormalCols (U_new := U_new) hold 0
  rw [Matrix.zero_mul, sub_zero, sub_zero, ← reproducibleRank_def, frobenius_sq_eq_trace,
    Matrix.transpose_transpose, Matrix.trace_mul_comm, Matrix.isOrthonormalCols_iff.mp hnew,
    Matrix.trace_one, Fintype.card_fin] at h0; linarith
/-- Global optimality of `crossGram U_new U_old` among linear estimators under `𝒩(0, σ^2 I_m)`. -/
theorem mmse_first_moment_transport_le {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hold : U_old.IsOrthonormalCols) (σ : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    (∫ g : E(m), ‖projectedMoment U_new g - (crossGram U_new U_old).toEuclideanLin
        (projectedMoment U_old g)‖ ^ 2 ∂(𝒩₀((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))) ≤
      ∫ g : E(m), ‖projectedMoment U_new g - A.toEuclideanLin (projectedMoment U_old g)‖ ^ 2
        ∂(𝒩₀((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))) := by
  rw [mmse_first_moment_transport_at_crossGram hold σ, mmse_first_moment_transport_decomp hold σ A]
  nlinarith [sq_nonneg σ, sq_nonneg ‖crossGram U_new U_old - A‖]
/-- For `σ ≠ 0` and orthonormal `U_old`, `A` attains minimum MSE iff `A = crossGram U_new U_old`. -/
theorem mmse_first_moment_transport_eq_iff {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hold : U_old.IsOrthonormalCols) {σ : ℝ} (hσ : σ ≠ 0) (A : Matrix (Fin r) (Fin r) ℝ) :
    (∫ g : E(m), ‖projectedMoment U_new g - A.toEuclideanLin (projectedMoment U_old g)‖ ^ 2
        ∂(𝒩₀((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))) =
      (∫ g : E(m), ‖projectedMoment U_new g - (crossGram U_new U_old).toEuclideanLin
          (projectedMoment U_old g)‖ ^ 2 ∂(𝒩₀((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))) ↔
      A = crossGram U_new U_old := by
  rw [mmse_first_moment_transport_decomp hold σ A, mmse_first_moment_transport_at_crossGram hold σ,
    add_eq_right, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    or_iff_right hσ, eq_comm]

/-! ### Vector energy capture and spectral coverage (ratio of expectations) -/

/-- Fraction of squared norm `‖(U * Uᵀ) g‖^2 / ‖g‖^2` retained by projection onto `U`. -/
noncomputable def energyCaptureVec (U : Matrix (Fin n) (Fin r) ℝ) (g : E(n)) : ℝ :=
  ‖(U * Uᵀ).toEuclideanLin g‖ ^ 2 / ‖g‖ ^ 2
lemma energyCaptureVec_def (U : Matrix (Fin n) (Fin r) ℝ) (g : E(n)) :
    energyCaptureVec U g = ‖(U * Uᵀ).toEuclideanLin g‖ ^ 2 / ‖g‖ ^ 2 := by
  unfold energyCaptureVec; rfl
@[simp] lemma energyCaptureVec_zero_right (U : Matrix (Fin n) (Fin r) ℝ) :
    energyCaptureVec U 0 = 0 := by simp [energyCaptureVec_def]
private lemma measurable_energyCaptureVec (U : Matrix (Fin n) (Fin r) ℝ) :
    Measurable (energyCaptureVec U) := by unfold energyCaptureVec; fun_prop
private lemma norm_replicateCol_fin1_sq (v : Fin n → ℝ) :
    ‖Matrix.replicateCol (Fin 1) v‖ ^ 2 = ‖(WithLp.toLp 2 v : E(n))‖ ^ 2 := by
  rw [frobenius_sq_eq_trace, EuclideanSpace.real_norm_sq_eq, Matrix.trace, Fin.sum_univ_one]
  simp [Matrix.diag, Matrix.mul_apply, Matrix.replicateCol_apply, sq]
/-- `energyCaptureVec U g` equals `energyCapture U (Matrix.replicateCol (Fin 1) g.ofLp)`. -/
theorem energyCaptureVec_eq_energyCapture_col (U : Matrix (Fin n) (Fin r) ℝ) (g : E(n)) :
    energyCaptureVec U g = energyCapture U (Matrix.replicateCol (Fin 1) g.ofLp) := by
  rw [energyCaptureVec_def, energyCapture_def, ← Matrix.replicateCol_mulVec,
    norm_replicateCol_fin1_sq, norm_replicateCol_fin1_sq]; rfl
/-- For any orthonormal frame `U`, `energyCaptureVec U g` lies in `[0, 1]`. -/
theorem energyCaptureVec_bounds {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (g : E(n)) : 0 ≤ energyCaptureVec U g ∧ energyCaptureVec U g ≤ 1 :=
  energyCaptureVec_eq_energyCapture_col U g ▸ ⟨energyCapture_nonneg U _, energyCapture_le_one hU _⟩
/-- For an orthonormal frame `U`, `energyCaptureVec U g = ‖projectedMoment U g‖^2 / ‖g‖^2`. -/
theorem energyCaptureVec_eq_proj_div {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (g : E(n)) : energyCaptureVec U g = ‖projectedMoment U g‖ ^ 2 / ‖g‖ ^ 2 := by
  rw [energyCaptureVec_def, mul_toEuclideanLin_eq, hU.norm_toEuclideanLin, projectedMoment_def]
/-- Expected squared projected norm `∫ ‖(U * Uᵀ) g‖^2 ∂𝒩(0, S) = tr(U Uᵀ S U Uᵀ)`. -/
theorem integral_proj_norm_sq_multivariateGaussian_proj_trace {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (U : Matrix (Fin n) (Fin r) ℝ) :
    ∫ g : E(n), ‖(U * Uᵀ).toEuclideanLin g‖ ^ 2 ∂(𝒩₀(S)) = (U * Uᵀ * S * (U * Uᵀ)).trace := by
  rw [integral_norm_sq_toEuclideanLin_multivariateGaussian (U * Uᵀ) hS, Matrix.transpose_mul,
    Matrix.transpose_transpose]
/-- For orthonormal `U` and PSD `S`, `∫ ‖(U * Uᵀ) g‖^2 ∂𝒩(0, S) = tr(Uᵀ S U)`. -/
theorem integral_proj_norm_sq_multivariateGaussian {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    ∫ g : E(n), ‖(U * Uᵀ).toEuclideanLin g‖ ^ 2 ∂(𝒩₀(S)) = (Uᵀ * S * U).trace := by
  rw [show (fun g : E(n) ↦ ‖(U * Uᵀ).toEuclideanLin g‖ ^ 2) = fun g ↦ ‖Uᵀ.toEuclideanLin g‖ ^ 2
    from funext fun g ↦ by rw [mul_toEuclideanLin_eq, hU.norm_toEuclideanLin],
    integral_norm_sq_toEuclideanLin_multivariateGaussian Uᵀ hS, Matrix.transpose_transpose]
/-- The first `r` columns of any `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` are orthonormal. -/
theorem isOrthonormalCols_submatrix_castLE (hr : r ≤ n) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Q.1.submatrix id (Fin.castLE hr)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hr).eq_iff] using
    congrArg (· (Fin.castLE hr i) (Fin.castLE hr j)) (orthogonalGroup_transpose_mul Q)
private lemma posSemidef_orthogonal_conj_diagonal (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i) :
    (Q.1 * Matrix.diagonal lam * Q.1ᵀ).PosSemidef :=
  posSemidef_mul_mul_transpose (Matrix.posSemidef_diagonal_iff.mpr hlam) Q.1
private lemma trace_top_eigenvectors_eq (hr : r ≤ n) (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) :
    let S := Q.1 * Matrix.diagonal lam * Q.1ᵀ; let U := Q.1.submatrix id (Fin.castLE hr)
    (Uᵀ * S * U).trace = ∑ i : Fin r, lam (Fin.castLE hr i) := by
  intro S U
  have hQtU : Q.1ᵀ * U = Matrix.of fun a j ↦ if a = Fin.castLE hr j then (1 : ℝ) else 0 := by
    ext a j; simpa [U, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (· a (Fin.castLE hr j)) (orthogonalGroup_transpose_mul Q)
  rw [show Uᵀ * S * U = (Q.1ᵀ * U)ᵀ * Matrix.diagonal lam * (Q.1ᵀ * U) by
      simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
    hQtU, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag, Matrix.mul_apply]
private lemma trace_orthogonal_conj_diagonal (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) : (Q.1 * Matrix.diagonal lam * Q.1ᵀ).trace = ∑ i : Fin n, lam i := by
  rw [Matrix.trace_mul_comm (Q.1 * Matrix.diagonal lam) Q.1ᵀ, ← Matrix.mul_assoc Q.1ᵀ,
    orthogonalGroup_transpose_mul Q, Matrix.one_mul, Matrix.trace_diagonal]
private lemma trace_transpose_mul_le_sum_top_eigenvalues (hr : r ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (hanti : Antitone lam)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols) :
    (Vᵀ * (Q.1 * Matrix.diagonal lam * Q.1ᵀ) * V).trace ≤ ∑ i : Fin r, lam (Fin.castLE hr i) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [Matrix.trace]
  let S := Q.1 * Matrix.diagonal lam * Q.1ᵀ; let W : Matrix (Fin n) (Fin r) ℝ := Q.1ᵀ * V
  have hW : W.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    have hQQt : Q.1 * Q.1ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.mem_unitaryGroup_iff.mp Q.2
    dsimp only [W]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q.1 Q.1ᵀ V, hQQt, Matrix.one_mul, Matrix.isOrthonormalCols_iff.mp hV]
  obtain ⟨W_perp, _, _, hWsum⟩ := Matrix.exists_isOrthonormalCols_compl hW
  let w : Fin n → ℝ := fun a ↦ ∑ j : Fin r, (W a j) ^ 2
  have hw_le (a : Fin n) : w a ≤ 1 := by
    have hd := congrArg (· a a) hWsum; simp only [Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, ← sq] at hd
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin (n - r)) _ ↦ sq_nonneg (W_perp a j)]
  have hw_sum : ∑ a : Fin n, w a = (r : ℝ) := by
    have hcol (j : Fin r) : ∑ a : Fin n, W a j ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, sq] using
        congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M j j) (Matrix.isOrthonormalCols_iff.mp hW)
    dsimp only [w]; rw [Finset.sum_comm]; simp [hcol]
  have htr : (Vᵀ * S * V).trace = ∑ a : Fin n, lam a * w a := by
    rw [show Vᵀ * S * V = Wᵀ * (Matrix.diagonal lam * W) by simp only [S, W,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc], Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    rw [Finset.sum_comm]; simp only [w, Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let c := lam ⟨r - 1, by omega⟩
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have hsum_le : ∑ a : Fin n, (lam a - c) * w a ≤ ∑ i : Fin r, (lam (Fin.castLE hr i) - c) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin r, (lam (e (Sum.inl i)) - c) * w (e (Sum.inl i)) ≤
        ∑ i : Fin r, (lam (Fin.castLE hr i) - c) := Finset.sum_le_sum fun i _ ↦ by
      rw [show e (Sum.inl i) = Fin.castLE hr i from Fin.ext (by simp [e])]
      exact (mul_le_mul_of_nonneg_left (hw_le _)
        (sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (by omega))))).trans_eq (mul_one _)
    have h2 : ∑ j : Fin (n - r), (lam (e (Sum.inr j)) - c) * w (e (Sum.inr j)) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (hanti (Fin.mk_le_mk.mpr (by dsimp [e]; omega)))) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  simp only [sub_mul, Finset.sum_sub_distrib, mul_comm c, ← Finset.sum_mul, hw_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  change (Vᵀ * S * V).trace ≤ _; linarith
/-- For any second-moment law `P` with `𝔼[g gᵀ] = S`, `∫ ‖M g‖^2 ∂P = tr(M S Mᵀ)`. -/
theorem integral_norm_sq_toEuclideanLin_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {g : Ω → E(n)} (hg_meas : AEStronglyMeasurable g P)
    (hg_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ a b : Fin n, ∫ ω, (g ω).ofLp a * (g ω).ofLp b ∂P = S a b)
    (M : Matrix (Fin k) (Fin n) ℝ) :
    ∫ ω, ‖M.toEuclideanLin (g ω)‖ ^ 2 ∂P = (M * S * Mᵀ).trace := by
  have hcm (a : Fin n) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) a).comp_aestronglyMeasurable hg_meas
  have hpint (a b : Fin n) : Integrable (fun ω ↦ (g ω).ofLp a * (g ω).ofLp b) P :=
    hg_int.mono' ((hcm a).mul (hcm b)) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have ha : |(g ω).ofLp a| ≤ ‖g ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g ω) a
      have hb : |(g ω).ofLp b| ≤ ‖g ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g ω) b
      exact (mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)).trans_eq (sq ‖g ω‖).symm)
  have hrow_int (c : Fin k) : Integrable (fun ω ↦ ((M.toEuclideanLin (g ω)).ofLp c) ^ 2) P := by
    have hpt (ω : Ω) : ((M.toEuclideanLin (g ω)).ofLp c) ^ 2 =
        ∑ a : Fin n, ∑ b : Fin n, (M c a * M c b) * ((g ω).ofLp a * (g ω).ofLp b) := by
      rw [show (M.toEuclideanLin (g ω)).ofLp c = ∑ a : Fin n, M c a * (g ω).ofLp a by
          simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct], sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpt]
    exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hpint a b).const_mul _
  simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [integral_finsetSum Finset.univ fun c _ ↦ hrow_int c]
  rw [Matrix.trace]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpt (ω : Ω) : ((M.toEuclideanLin (g ω)).ofLp c) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, (M c a * M c b) * ((g ω).ofLp a * (g ω).ofLp b) := by
    rw [show (M.toEuclideanLin (g ω)).ofLp c = ∑ a : Fin n, M c a * (g ω).ofLp a by
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct], sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (hpint a b).const_mul _]
  simp_rw [Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ (hpint a b).const_mul _,
    integral_const_mul, hS, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- For orthonormal `U` and second-moment law `𝔼[g gᵀ] = S`, `∫ ‖(U Uᵀ) g‖^2 ∂P = tr(Uᵀ S U)`. -/
theorem integral_proj_norm_sq_of_secondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g : Ω → E(n)} (hg_meas : AEStronglyMeasurable g P)
    (hg_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ a b : Fin n, ∫ ω, (g ω).ofLp a * (g ω).ofLp b ∂P = S a b)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    ∫ ω, ‖(U * Uᵀ).toEuclideanLin (g ω)‖ ^ 2 ∂P = (Uᵀ * S * U).trace := by
  rw [show (fun ω ↦ ‖(U * Uᵀ).toEuclideanLin (g ω)‖ ^ 2) = fun ω ↦ ‖Uᵀ.toEuclideanLin (g ω)‖ ^ 2
      from funext fun ω ↦ by rw [mul_toEuclideanLin_eq, hU.norm_toEuclideanLin],
    integral_norm_sq_toEuclideanLin_of_secondMoment P hg_meas hg_int S hS Uᵀ,
    Matrix.transpose_transpose]
/-- Ratio-of-expectations coverage identity for any distribution with second-moment matrix
`S = Q * diagonal lam * Qᵀ`. -/
theorem coverage_ratio_of_expectations_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {g : Ω → E(n)} (hg_meas : AEStronglyMeasurable g P)
    (hg_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) (hr : r ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (hpos : 0 < ∑ i : Fin n, lam i)
    (hS : ∀ a b : Fin n,
      ∫ ω, (g ω).ofLp a * (g ω).ofLp b ∂P = (Q.1 * Matrix.diagonal lam * Q.1ᵀ) a b) :
    let U := Q.1.submatrix id (Fin.castLE hr)
    (∫ ω, ‖(U * Uᵀ).toEuclideanLin (g ω)‖ ^ 2 ∂P) / (∫ ω, ‖g ω‖ ^ 2 ∂P) =
      (∑ i : Fin r, lam (Fin.castLE hr i)) / (∑ i : Fin n, lam i) := by
  intro U; set S := Q.1 * Matrix.diagonal lam * Q.1ᵀ
  have hnum : ∫ ω, ‖(U * Uᵀ).toEuclideanLin (g ω)‖ ^ 2 ∂P = ∑ i : Fin r, lam (Fin.castLE hr i) :=
    (integral_proj_norm_sq_of_secondMoment P hg_meas hg_int S hS
      (isOrthonormalCols_submatrix_castLE hr Q)).trans (trace_top_eigenvectors_eq hr Q lam)
  have hden : ∫ ω, ‖g ω‖ ^ 2 ∂P = ∑ i : Fin n, lam i := by
    have h1 := integral_norm_sq_toEuclideanLin_of_secondMoment P hg_meas hg_int S hS
      (1 : Matrix (Fin n) (Fin n) ℝ)
    simpa [S, trace_orthogonal_conj_diagonal Q lam] using h1
  rw [div_eq_div_iff (by rw [hden]; exact hpos.ne') hpos.ne', hnum, hden]
/-- Variational optimality of top-`r` eigenvectors for the ratio of expectations under any
distribution with second-moment matrix `S = Q * diagonal lam * Qᵀ` (`Antitone lam`). -/
theorem coverage_ratio_of_expectations_le_top_eigenvectors_of_secondMoment {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {g : Ω → E(n)} (hg_meas : AEStronglyMeasurable g P)
    (hg_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) (hr : r ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (hanti : Antitone lam)
    (hpos : 0 < ∑ i : Fin n, lam i)
    (hS : ∀ a b : Fin n,
      ∫ ω, (g ω).ofLp a * (g ω).ofLp b ∂P = (Q.1 * Matrix.diagonal lam * Q.1ᵀ) a b)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols) :
    (∫ ω, ‖(V * Vᵀ).toEuclideanLin (g ω)‖ ^ 2 ∂P) / (∫ ω, ‖g ω‖ ^ 2 ∂P) ≤
      (∑ i : Fin r, lam (Fin.castLE hr i)) / (∑ i : Fin n, lam i) := by
  set S := Q.1 * Matrix.diagonal lam * Q.1ᵀ
  have hden : ∫ ω, ‖g ω‖ ^ 2 ∂P = ∑ i : Fin n, lam i := by
    have h1 := integral_norm_sq_toEuclideanLin_of_secondMoment P hg_meas hg_int S hS
      (1 : Matrix (Fin n) (Fin n) ℝ)
    simpa [S, trace_orthogonal_conj_diagonal Q lam] using h1
  rw [hden, integral_proj_norm_sq_of_secondMoment P hg_meas hg_int S hS hV]
  exact div_le_div_of_nonneg_right (trace_transpose_mul_le_sum_top_eigenvalues hr Q hanti hV)
    hpos.le
/-- Numerator and denominator Gaussian expectations for `S = Q * diagonal lam * Qᵀ` and top-`r`
column slice `U = Q.1.submatrix id (Fin.castLE hr)`. -/
theorem integral_proj_and_norm_sq_of_eigenbasis (hr : r ≤ n) (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i) :
    let S := Q.1 * Matrix.diagonal lam * Q.1ᵀ; let U := Q.1.submatrix id (Fin.castLE hr)
    (∫ g : E(n), ‖(U * Uᵀ).toEuclideanLin g‖ ^ 2 ∂(𝒩₀(S)) = ∑ i : Fin r, lam (Fin.castLE hr i)) ∧
      (∫ g : E(n), ‖g‖ ^ 2 ∂(𝒩₀(S)) = ∑ i : Fin n, lam i) := by
  intro S U; have hS := posSemidef_orthogonal_conj_diagonal Q hlam
  refine ⟨?_, ?_⟩
  · rw [integral_proj_norm_sq_multivariateGaussian hS (isOrthonormalCols_submatrix_castLE hr Q)]
    exact trace_top_eigenvectors_eq hr Q lam
  · rw [integral_norm_sq_multivariateGaussian hS]
    exact trace_orthogonal_conj_diagonal Q lam
/-- Ratio-of-expectations spectral coverage identity `(𝔼[‖(U Uᵀ) g‖^2]) / (𝔼[‖g‖^2]) =
(∑_{i=0}^{r-1} lam i) / (∑_{i=0}^{n-1} lam i)` for `S = Q * diagonal lam * Qᵀ`. -/
theorem coverage_ratio_of_expectations (hr : r ≤ n) (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i) (hpos : 0 < ∑ i : Fin n, lam i) :
    let S := Q.1 * Matrix.diagonal lam * Q.1ᵀ; let U := Q.1.submatrix id (Fin.castLE hr)
    (∫ g : E(n), ‖(U * Uᵀ).toEuclideanLin g‖ ^ 2 ∂(𝒩₀(S))) / (∫ g : E(n), ‖g‖ ^ 2 ∂(𝒩₀(S))) =
      (∑ i : Fin r, lam (Fin.castLE hr i)) / (∑ i : Fin n, lam i) := by
  intro S U; obtain ⟨hnum, hden⟩ := integral_proj_and_norm_sq_of_eigenbasis hr Q hlam
  change _ = _ at hnum hden; rw [div_eq_div_iff (by rw [hden]; exact hpos.ne') hpos.ne', hnum, hden]
/-- Variational optimality of the top-`r` eigenvector frame for the ratio of expectations when
`lam` is antitone and nonnegative with `0 < ∑ i, lam i`. -/
theorem coverage_ratio_of_expectations_le_top_eigenvectors (hr : r ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i)
    (hanti : Antitone lam) (hpos : 0 < ∑ i : Fin n, lam i)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols) :
    let S := Q.1 * Matrix.diagonal lam * Q.1ᵀ
    (∫ g : E(n), ‖(V * Vᵀ).toEuclideanLin g‖ ^ 2 ∂(𝒩₀(S))) / (∫ g : E(n), ‖g‖ ^ 2 ∂(𝒩₀(S))) ≤
      (∑ i : Fin r, lam (Fin.castLE hr i)) / (∑ i : Fin n, lam i) := by
  intro S; obtain ⟨_, hden⟩ := integral_proj_and_norm_sq_of_eigenbasis hr Q hlam
  change _ = _ at hden; rw [hden, integral_proj_norm_sq_multivariateGaussian
    (posSemidef_orthogonal_conj_diagonal Q hlam) hV]
  exact div_le_div_of_nonneg_right (trace_transpose_mul_le_sum_top_eigenvalues hr Q hanti hV)
    hpos.le

/-! ### Isotropic exactness and anisotropic counterexample to expectation of ratio -/

private lemma integral_map_toEuclideanLin_stdGaussian (A : Matrix (Fin n) (Fin n) ℝ)
    {F : E(n) → ℝ} (hF : Measurable F) : ∫ g : E(n), F g ∂(𝒩₀(A * Aᵀ)) =
      ∫ x : Fin n → ℝ, F (A.toEuclideanLin (WithLp.toLp 2 x))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  rw [← show (stdGaussian E(n)).map A.toEuclideanLin = 𝒩₀(A * Aᵀ) by simpa
      [multivariateGaussian_zero_one] using map_toEuclideanLin_multivariateGaussian A .one,
    ← map_pi_eq_stdGaussian, Measure.map_map (measurable_toEuclideanLin A) (by fun_prop),
    integral_map ((measurable_toEuclideanLin A).comp (by fun_prop)).aemeasurable
      hF.aestronglyMeasurable]; rfl
private lemma integral_pi_gaussianReal_swap (a b : Fin n) (F : (Fin n → ℝ) → ℝ) :
    ∫ x : Fin n → ℝ, F (fun c ↦ x (Equiv.swap a b c)) ∂(Measure.pi fun _ : Fin n ↦
      gaussianReal 0 1) = ∫ x : Fin n → ℝ, F x ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  rw [← (measurePreserving_piCongrLeft (μ := fun _ : Fin n ↦ gaussianReal 0 1)
    (Equiv.swap a b)).integral_comp']
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only [Function.comp_apply]; congr 1; ext c; simp [MeasurableEquiv.piCongrLeft])
private lemma integrable_coord_sq_div_sum_sq_pi_gaussianReal (i : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2 / ∑ c : Fin n, (x c) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := .of_mem_Icc 0 1 (by fun_prop)
  (.of_forall fun x ↦ ⟨div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    div_le_one_of_le₀ (Finset.single_le_sum (fun c _ ↦ sq_nonneg (x c)) (Finset.mem_univ i))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩)
private lemma integral_coord_sq_div_sum_sq_pi_gaussianReal (hn : 1 ≤ n) (i : Fin n) :
    ∫ x : Fin n → ℝ, (x i) ^ 2 / ∑ c : Fin n, (x c) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 1 / (n : ℝ) := by
  let π : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hswap (a b : Fin n) : ∫ x : Fin n → ℝ, (x a) ^ 2 / ∑ c : Fin n, (x c) ^ 2 ∂π =
      ∫ x : Fin n → ℝ, (x b) ^ 2 / ∑ c : Fin n, (x c) ^ 2 ∂π := by
    rw [← integral_pi_gaussianReal_swap a b (fun x ↦ (x a) ^ 2 / ∑ c : Fin n, (x c) ^ 2)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Equiv.swap_apply_left,
      Equiv.sum_comp (Equiv.swap a b) fun c ↦ (x c) ^ 2])
  have hae : ∀ᵐ x : Fin n → ℝ ∂π, (∑ c : Fin n, (x c) ^ 2) ≠ 0 := by
    let i₀ : Fin n := ⟨0, by omega⟩; rw [ae_iff]
    refine measure_mono_null (t := Function.eval i₀ ⁻¹' ({0} : Set ℝ)) (fun x hx ↦ ?_) ?_
    · simp only [Set.mem_ofPred_eq, not_not, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hx i₀ (Finset.mem_univ i₀))
    · have _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      rw [← Measure.map_apply (measurable_pi_apply i₀) (measurableSet_singleton 0),
        (measurePreserving_eval _ i₀).map_eq, measure_singleton]
  have hsum : (n : ℝ) * ∫ x : Fin n → ℝ, (x i) ^ 2 / ∑ c : Fin n, (x c) ^ 2 ∂π = 1 :=
    calc (n : ℝ) * _ = ∑ j : Fin n, ∫ x : Fin n → ℝ, (x j) ^ 2 / ∑ c : Fin n, (x c) ^ 2 ∂π := by
          simp_rw [fun j ↦ hswap j i]; simp
      _ = ∫ x : Fin n → ℝ, (∑ j : Fin n, (x j) ^ 2) / ∑ c : Fin n, (x c) ^ 2 ∂π := by
          rw [← integral_finsetSum _ fun j _ ↦ integrable_coord_sq_div_sum_sq_pi_gaussianReal j]
          exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Finset.sum_div])
      _ = 1 := by rw [integral_congr_ae (hae.mono fun x hx ↦ div_self hx), integral_const,
          probReal_univ, one_smul]
  exact eq_div_of_mul_eq (Nat.cast_pos.mpr hn).ne' (by linarith)

/-- Exact isotropic expectation-of-ratio coverage: for `1 ≤ n`, `r ≤ n`, `0 < lam₀`, and
orthonormal `U`, `∫ g, energyCaptureVec U g ∂𝒩(0, lam₀ I_n) = r / n`. -/
theorem integral_energyCaptureVec_isotropicGaussian (hn : 1 ≤ n) (hr : r ≤ n)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    ∫ g : E(n), energyCaptureVec U g ∂(𝒩₀(lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      (r : ℝ) / (n : ℝ) := by
  obtain ⟨U_perp, _, hUtUp, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hU
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let W : Matrix (Fin n) (Fin r ⊕ Fin (n - r)) ℝ := Matrix.of fun i s ↦ Sum.elim (U i) (U_perp i) s
  let Qmat : Matrix (Fin n) (Fin n) ℝ := W.submatrix id e.symm
  have hQQt : Qmat * Qmatᵀ = 1 := by
    ext i₁ i₂; rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
    rw [show ∑ c : Fin n, Qmat i₁ c * Qmat i₂ c = ∑ s, W i₁ s * W i₂ s from
      Equiv.sum_comp e.symm fun s ↦ W i₁ s * W i₂ s, Fintype.sum_sum_type]
    simpa [W, Matrix.add_apply, Matrix.mul_apply] using congrArg (· i₁ i₂) hsum
  have hQorth : Qmat.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr (mul_eq_one_comm.mp hQQt)
  have hUtQ : Uᵀ * Qmat = Matrix.of fun j c ↦ if e (Sum.inl j) = c then (1 : ℝ) else 0 := by
    ext j c; obtain ⟨s, rfl⟩ := e.surjective c; refine s.casesOn (fun j' ↦ ?_) (fun j' ↦ ?_)
    · simpa [Qmat, W, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff, eq_comm] using
        congrArg (· j j') (Matrix.isOrthonormalCols_iff.mp hU)
    · simpa [Qmat, W, Matrix.mul_apply, e.injective.eq_iff] using congrArg (· j j') hUtUp
  let A : Matrix (Fin n) (Fin n) ℝ := √lam₀ • Qmat
  rw [← show A * Aᵀ = lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ) by simp [A, Matrix.transpose_smul,
      smul_smul, Real.mul_self_sqrt hlam₀.le, hQQt],
    integral_map_toEuclideanLin_stdGaussian A (measurable_energyCaptureVec U)]
  simp_rw [fun x : Fin n → ℝ ↦ show energyCaptureVec U (A.toEuclideanLin (WithLp.toLp 2 x)) =
      ∑ j : Fin r, (x (e (Sum.inl j))) ^ 2 / ∑ c : Fin n, (x c) ^ 2 by
    have hAz : A.toEuclideanLin (WithLp.toLp 2 x) = √lam₀ • Qmat.toEuclideanLin (WithLp.toLp 2 x) :=
      by ext i; simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [energyCaptureVec_eq_proj_div hU, projectedMoment_def, hAz, map_smul,
      ← mul_toEuclideanLin_eq]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hlam₀.le,
      hQorth.norm_toEuclideanLin, mul_div_mul_left _ _ hlam₀.ne']
    rw [show ‖(Uᵀ * Qmat).toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 =
        ∑ j : Fin r, (x (e (Sum.inl j))) ^ 2 by
      rw [hUtQ, EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct], EuclideanSpace.real_norm_sq_eq,
      Finset.sum_div]]
  rw [integral_finsetSum _ fun j _ ↦ integrable_coord_sq_div_sum_sq_pi_gaussianReal _]
  simp_rw [integral_coord_sq_div_sum_sq_pi_gaussianReal hn]; simp [div_eq_mul_inv]

private lemma gaussianReal_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1).real (Set.Icc a b) :=
  ENNReal.toReal_pos (fun hz ↦ (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr
    (sub_pos.mpr hab)).ne' : volume (Set.Icc a b) ≠ 0)
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero hz)) (measure_ne_top _ _)

/-- For `0 < lam₂ < lam₁`, the top-`1` coordinate projection `U = [1; 0]` under
`𝒩(0, diagonal ![lam₁, lam₂])` has `𝔼[energyCaptureVec U g] < lam₁ / (lam₁ + lam₂)`. -/
theorem anisotropic_coverage_expectation_lt_spectral_ratio {lam₁ lam₂ : ℝ}
    (h₂ : 0 < lam₂) (h₁₂ : lam₂ < lam₁) :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    ∫ g : E(2), energyCaptureVec U g ∂(𝒩₀(Matrix.diagonal ![lam₁, lam₂])) <
      lam₁ / (lam₁ + lam₂) := by
  intro U; have h₁ := h₂.trans h₁₂; have hsum_pos := add_pos h₁ h₂
  have hU : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![√lam₁, √lam₂]
  have hDDt : D * Dᵀ = Matrix.diagonal ![lam₁, lam₂] := by
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; congr 1; ext i
    fin_cases i <;> [exact Real.mul_self_sqrt h₁.le; exact Real.mul_self_sqrt h₂.le]
  let π : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let f : ℝ → ℝ → ℝ := fun x y ↦ (lam₁ * x ^ 2) / (lam₁ * x ^ 2 + lam₂ * y ^ 2)
  have hfi (a b : Fin 2) : Integrable (fun z : Fin 2 → ℝ ↦ f (z a) (z b)) π := .of_mem_Icc 0 1
    (by dsimp [f]; fun_prop) (.of_forall fun z ↦ ⟨div_nonneg (by positivity) (by positivity),
      div_le_one_of_le₀ (by linarith [mul_nonneg h₂.le (sq_nonneg (z b))]) (by positivity)⟩)
  have hint_eq : ∫ g : E(2), energyCaptureVec U g ∂(𝒩₀(Matrix.diagonal ![lam₁, lam₂])) =
      ∫ z : Fin 2 → ℝ, f (z 0) (z 1) ∂π := by
    rw [← hDDt, integral_map_toEuclideanLin_stdGaussian D (measurable_energyCaptureVec U)]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only; rw [energyCaptureVec_eq_proj_div hU, projectedMoment_def]
      simp [f, U, D, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le])
  let gap : (Fin 2 → ℝ) → ℝ := fun z ↦ 2 * lam₁ / (lam₁ + lam₂) - (f (z 0) (z 1) + f (z 1) (z 0))
  have hsum_int : Integrable (fun z : Fin 2 → ℝ ↦ f (z 0) (z 1) + f (z 1) (z 0)) π :=
    (hfi 0 1).add (hfi 1 0)
  have hgap_ident (x y : ℝ) (hxy : x ^ 2 + y ^ 2 ≠ 0) : 2 * lam₁ / (lam₁ + lam₂) - (f x y + f y x)
      = lam₁ * lam₂ * (lam₁ - lam₂) * (x ^ 2 - y ^ 2) ^ 2 / ((lam₁ + lam₂) *
        (lam₁ * x ^ 2 + lam₂ * y ^ 2) * (lam₁ * y ^ 2 + lam₂ * x ^ 2)) := by
    have hxy_pos := lt_of_le_of_ne (add_nonneg (sq_nonneg x) (sq_nonneg y)) hxy.symm
    have hd₁ : 0 < lam₁ * x ^ 2 + lam₂ * y ^ 2 := by nlinarith [sq_nonneg x, mul_pos h₂ hxy_pos]
    have hd₂ : 0 < lam₁ * y ^ 2 + lam₂ * x ^ 2 := by nlinarith [sq_nonneg y, mul_pos h₂ hxy_pos]
    dsimp only [f]; field_simp [hsum_pos.ne', hd₁.ne', hd₂.ne']; ring
  have hgap_nonneg (z : Fin 2 → ℝ) : 0 ≤ gap z := by
    dsimp only [gap]; by_cases hz : (z 0) ^ 2 + (z 1) ^ 2 = 0
    · have hz0 : z 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])
      have hz1 : z 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])
      rw [show 2 * lam₁ / (lam₁ + lam₂) - (f (z 0) (z 1) + f (z 1) (z 0)) =
        2 * lam₁ / (lam₁ + lam₂) by simp [f, hz0, hz1]]; positivity
    · rw [hgap_ident (z 0) (z 1) hz]; have hdiff := sub_nonneg.mpr h₁₂.le; positivity
  let Bbox : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc (1 : ℝ) 2, Set.Icc (0 : ℝ) (1 / 2)]
  let c : ℝ := lam₁ * lam₂ * (lam₁ - lam₂) * (9 / 16) / (16 * (lam₁ + lam₂) ^ 3)
  have hgap_on_B {z : Fin 2 → ℝ} (hz : z ∈ Bbox) : c ≤ gap z := by
    have hz0 : z 0 ∈ Set.Icc (1 : ℝ) 2 := by simpa using hz 0 (Set.mem_univ 0)
    have hz1 : z 1 ∈ Set.Icc (0 : ℝ) (1 / 2) := by simpa using hz 1 (Set.mem_univ 1)
    have hx : 1 ≤ (z 0) ^ 2 ∧ (z 0) ^ 2 ≤ 4 := ⟨by nlinarith [hz0.1], by nlinarith [hz0.1, hz0.2]⟩
    have hy : (z 1) ^ 2 ≤ 1 / 4 := by nlinarith [hz1.1, hz1.2]
    have hdiff := sub_nonneg.mpr h₁₂.le; dsimp only [gap]
    rw [hgap_ident (z 0) (z 1) (by linarith [sq_nonneg (z 1)])]
    have hd₁ : 0 < lam₁ * (z 0) ^ 2 + lam₂ * (z 1) ^ 2 := by nlinarith [sq_nonneg (z 1)]
    have hd₂ : 0 < lam₁ * (z 1) ^ 2 + lam₂ * (z 0) ^ 2 := by nlinarith [sq_nonneg (z 1)]
    have hprod := mul_le_mul (by nlinarith : lam₁ * (z 0) ^ 2 + lam₂ * (z 1) ^ 2 ≤
      4 * (lam₁ + lam₂)) (by nlinarith : lam₁ * (z 1) ^ 2 + lam₂ * (z 0) ^ 2 ≤
      4 * (lam₁ + lam₂)) hd₂.le (by positivity)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
      (by positivity) (by nlinarith [hsum_pos])
  have hgap_pos : 0 < ∫ z : Fin 2 → ℝ, gap z ∂π := by
    have hB_meas : MeasurableSet Bbox := .univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
    have hB_pos : 0 < π.real Bbox := by
      rw [Measure.real, show π Bbox = gaussianReal 0 1 (Set.Icc 1 2) * gaussianReal 0 1
        (Set.Icc 0 (1 / 2)) by simp [π, Bbox, Measure.pi_pi, Fin.prod_univ_two], ENNReal.toReal_mul]
      exact mul_pos (gaussianReal_Icc_pos (by norm_num)) (gaussianReal_Icc_pos (by norm_num))
    have hmono := integral_mono ((integrable_const c).indicator hB_meas)
      ((integrable_const (2 * lam₁ / (lam₁ + lam₂))).sub hsum_int) fun z ↦ by
        dsimp only [Set.indicator]; split_ifs with hz <;> [exact hgap_on_B hz; exact hgap_nonneg z]
    rw [integral_indicator_const c hB_meas, smul_eq_mul] at hmono
    exact lt_of_lt_of_le (mul_pos hB_pos (by have hdiff := sub_pos.mpr h₁₂; dsimp [c]; positivity))
      hmono
  have hsymm : ∫ z : Fin 2 → ℝ, f (z 1) (z 0) ∂π = ∫ z : Fin 2 → ℝ, f (z 0) (z 1) ∂π := by
    dsimp only [π]; simpa using integral_pi_gaussianReal_swap (0 : Fin 2) 1 (fun z ↦ f (z 0) (z 1))
  have hgap_eval : ∫ z : Fin 2 → ℝ, gap z ∂π =
      2 * (lam₁ / (lam₁ + lam₂)) - 2 * ∫ z : Fin 2 → ℝ, f (z 0) (z 1) ∂π := by
    dsimp only [gap]; rw [integral_sub (integrable_const _) hsum_int,
      integral_add (hfi 0 1) (hfi 1 0), integral_const, probReal_univ, one_smul, hsymm]; ring
  rw [hint_eq]; linarith

/-- Concrete `n = 2, r = 1` Gaussian counterexample (`S = diagonal ![4, 1]`, `U = [1; 0]`) with
`g ≠ 0` almost surely, ratio of expectations equal to `4 / 5`, and literal expectation of ratio
`< 4 / 5`. -/
theorem counterexample_prop_coverage_fin2 :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    S.PosDef ∧ Antitone (![4, 1] : Fin 2 → ℝ) ∧ (U.IsOrthonormalCols ∧ S * U = (4 : ℝ) • U) ∧
      (∀ᵐ g ∂(𝒩₀(S)), g ≠ 0) ∧
      (∫ g : E(2), ‖(U * Uᵀ).toEuclideanLin g‖ ^ 2 ∂(𝒩₀(S))) /
        (∫ g : E(2), ‖g‖ ^ 2 ∂(𝒩₀(S))) = 4 / 5 ∧
      ∫ g : E(2), energyCaptureVec U g ∂(𝒩₀(S)) < 4 / 5 := by
  intro S U
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hU_sub : U = (1 : Matrix.orthogonalGroup (Fin 2) ℝ).1.submatrix id
      (Fin.castLE (by decide : 1 ≤ 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.one_apply]
  have hne0 : ∀ᵐ g ∂(𝒩₀(S)), g ≠ 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : E(2))) hS_pd.posSemidef
      (i := (0 : Fin 2))
    have hv : (S 0 0).toNNReal ≠ 0 := by simp [S]
    have _ := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv
    have hmp_map : (𝒩₀(S)).map (fun g : E(2) ↦ g 0) = gaussianReal 0 (S 0 0).toNNReal := by
      simpa using hmp.map_eq
    rw [ae_iff]
    refine measure_mono_null (t := (fun g : E(2) ↦ g 0) ⁻¹' {(0 : ℝ)}) (fun g hg ↦ ?_) ?_
    · simp only [Set.mem_ofPred_eq, not_not] at hg
      rw [Set.mem_preimage, Set.mem_singleton_iff, hg]; rfl
    · rw [← Measure.map_apply (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
        (measurableSet_singleton (0 : ℝ)), hmp_map, measure_singleton]
  refine ⟨hS_pd, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    ⟨hU_sub ▸ isOrthonormalCols_submatrix_castLE (by decide : 1 ≤ 2) 1,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [S, U, Matrix.mul_apply]⟩, hne0, ?_, ?_⟩
  · have hcov := coverage_ratio_of_expectations (hr := (by decide : 1 ≤ 2)) 1 (lam := ![4, 1])
      (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
    dsimp only at hcov; rw [show (1 : Matrix.orthogonalGroup (Fin 2) ℝ).1 * Matrix.diagonal ![4, 1]
      * (1 : Matrix.orthogonalGroup (Fin 2) ℝ).1ᵀ = S by simp [S], ← hU_sub] at hcov
    rw [hcov]; norm_num [Fin.sum_univ_two]
  · simpa [S, U, show (4 : ℝ) / (4 + 1) = 4 / 5 by norm_num] using
      anisotropic_coverage_expectation_lt_spectral_ratio (lam₁ := 4) (lam₂ := 1) zero_lt_one
        (by norm_num)

end TransportAndCoverage

end Papers.arxiv_2607_05872
