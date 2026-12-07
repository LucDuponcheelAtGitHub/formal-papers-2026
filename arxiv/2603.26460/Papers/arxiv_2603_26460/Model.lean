module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.MultivariateLaplace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bivariate Causal Linear Gaussian SEM: Model, Likelihoods, and Observational Equivalence

This module formalizes the mathematical model, distributions, observational non-identifiability
diffeomorphism, sufficient statistics, log-likelihoods, marginal likelihoods, and model posteriors
for the two-node heteroscedastic Linear Gaussian Structural Equation Model (SEM) studied in
Valentinian Lungu, Anish Dhir, Mark van der Wilk, and Ioannis Kontoyiannis, *The relative value of
interventional and observational samples in Bayesian Causal Linear Gaussian Models*
(`arXiv:2603.26460`).

Following the canonical structural convention used across the paper's densities, MLEs, and
posteriors:
- `CausalStructure.S1` denotes $X(2) \to X(1)$ ($X(1) = w X(2) + \epsilon_1, X(2) = \epsilon_2$),
- `CausalStructure.S2` denotes $X(1) \to X(2)$ ($X(1) = \epsilon_1, X(2) = w X(1) + \epsilon_2$),
- `CausalStructure.S3` denotes the empty graph ($X(1) = \epsilon_1, X(2) = \epsilon_2$).

Under a hard intervention $\mathrm{do}(Y(2) = y)$, the first coordinate $Y(1)$ has law
$N(w y, \tau_1^2)$ under `S1` and $N(0, \tau_1^2)$ under `S2` and `S3`.

## Main declarations

- **Causal structures and covariances**: `CausalStructure`, `structureMatrix`, `causalMap`,
  `noiseCov`, `obsCov` (`obsCov_S1`, `obsCov_S2`, `obsCov_S3`, `obsCov_det`, `obsCov_posDef`).
- **Observational and interventional laws and densities**: `obsLaw`, `obsDensity`,
  `obsLaw_eq_multivariateGaussian`, `obsLaw_eq_withDensity`, `obsDensity_S1_eq`,
  `obsDensity_S2_eq`, `obsDensity_S3_eq`, `intervLaw`, `intervDensity`.
- **Observational equivalence**: `gamma`, `gammaInv`, `gammaInv_gamma`, `gamma_gammaInv`,
  `obsCov_S2_gamma`, `obsLaw_S2_gamma`, `obsDensity_S2_gamma`, `gammaJacDet`, `gammaInvJacDet`,
  `gammaFDeriv`, `gammaInvFDeriv`, `hasFDerivAt_gamma`, `hasFDerivAt_gammaInv`,
  `det_gammaFDeriv`, `abs_gammaJacDet`, `abs_gammaInvJacDet_gamma`.
- **Sufficient statistics, likelihoods, and posteriors**: `suffS1X`, `suffS2X`, `suffS12X`,
  `suffS1Y`, `suffS2Y`, `suffS12Y`, `obsLogLik`, `intLogLik`, `mixLogLik`, `paramDomain3`,
  `paramDomain2`, `obsMarginalLik`, `mixMarginalLik`, `obsPosterior`, `mixPosterior`.

## Source correspondence

Corresponds to `arXiv:2603.26460`:
- Section 3 (model setup, non-identifiability lemma, map $\gamma$, Bayesian model posterior);
- Section 4 (interventional distribution under $\mathrm{do}(Y(2) = y)$, mixed-data posterior);
- Appendix A.1 (observational covariance, sufficient statistics, and log-likelihood expansions);
- Appendix B.1 (push-forward Jacobian formula for $\gamma$).

## Formalization Notes

None in this module's model definitions (note that Section 3 prose in the source swaps the $S^1$
and $S^2$ edge labels relative to all covariance, likelihood, MLE, and interventional equations
throughout the paper, and the displayed $S^Y_1$ sum limit in Appendix A.1 uses $n$ where $m$ is
intended; we follow the canonical mathematical convention).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2603_26460

/-! ### 1. Causal Structures, Linear Maps, Covariances, Laws, and Densities -/

/-- The three directed acyclic graph structures on two nodes:
- `S1` denotes $X(2) \to X(1)$,
- `S2` denotes $X(1) \to X(2)$,
- `S3` denotes the empty graph with independent coordinates. -/
inductive CausalStructure : Type
  | S1 | S2 | S3
  deriving DecidableEq, Repr

instance : Inhabited CausalStructure := ⟨.S1⟩

instance : Fintype CausalStructure where
  elems := {.S1, .S2, .S3}
  complete x := by cases x <;> simp

/-- There are exactly three bivariate DAG structures. -/
@[simp]
theorem card_causalStructure : Fintype.card CausalStructure = 3 := by decide

/-- Sum of a real-valued function over all three causal structures. -/
theorem finset_sum_causalStructure (f : CausalStructure → ℝ) :
    ∑ S : CausalStructure, f S = f .S1 + f .S2 + f .S3 := by
  have h1 : CausalStructure.S1 ∉ ({CausalStructure.S2, CausalStructure.S3} :
      Finset CausalStructure) := by decide
  have h2 : CausalStructure.S2 ∉ ({CausalStructure.S3} : Finset CausalStructure) := by decide
  change Finset.sum {CausalStructure.S1, CausalStructure.S2, CausalStructure.S3} f =
    f .S1 + f .S2 + f .S3
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

/-- Binary adjacency structure matrix associated with each bivariate DAG. -/
def structureMatrix : CausalStructure → Matrix (Fin 2) (Fin 2) ℝ
  | .S1 => !![0, 1; 0, 0]
  | .S2 => !![0, 0; 1, 0]
  | .S3 => 0

@[simp] theorem structureMatrix_S1 : structureMatrix .S1 = !![0, 1; 0, 0] := by rfl
@[simp] theorem structureMatrix_S2 : structureMatrix .S2 = !![0, 0; 1, 0] := by rfl
@[simp] theorem structureMatrix_S3 : structureMatrix .S3 = 0 := by rfl

/-- Definitional unfolding of `structureMatrix`. -/
theorem structureMatrix_def (S : CausalStructure) :
    structureMatrix S = match S with
      | .S1 => !![0, 1; 0, 0]
      | .S2 => !![0, 0; 1, 0]
      | .S3 => 0 := by cases S <;> rfl

private lemma structureMatrix_sq (S : CausalStructure) :
    structureMatrix S * structureMatrix S = 0 := by
  cases S <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Linear structural map $(I - w S)^{-1} = I + w S$ sending exogenous noise $\epsilon$ to the
observed vector $X$. -/
def causalMap (S : CausalStructure) (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  match S with
  | .S1 => !![1, w; 0, 1]
  | .S2 => !![1, 0; w, 1]
  | .S3 => 1

@[simp] theorem causalMap_S1 (w : ℝ) : causalMap .S1 w = !![1, w; 0, 1] := by rfl
@[simp] theorem causalMap_S2 (w : ℝ) : causalMap .S2 w = !![1, 0; w, 1] := by rfl
@[simp] theorem causalMap_S3 (w : ℝ) : causalMap .S3 w = 1 := by rfl

/-- `causalMap S w` equals `1 + w • structureMatrix S`. -/
theorem causalMap_eq_one_add (S : CausalStructure) (w : ℝ) :
    causalMap S w = 1 + w • structureMatrix S := by
  cases S <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- `1 - w • structureMatrix S` is a right inverse to `causalMap S w`. -/
theorem causalMap_mul_one_sub (S : CausalStructure) (w : ℝ) :
    causalMap S w * (1 - w • structureMatrix S) = 1 := by
  rw [causalMap_eq_one_add, add_mul, one_mul, mul_sub, mul_one]
  simp only [smul_mul_assoc, mul_smul_comm, structureMatrix_sq, smul_zero, sub_zero]
  abel

/-- `1 - w • structureMatrix S` is a left inverse to `causalMap S w`. -/
theorem one_sub_mul_causalMap (S : CausalStructure) (w : ℝ) :
    (1 - w • structureMatrix S) * causalMap S w = 1 := by
  rw [causalMap_eq_one_add, sub_mul, one_mul, mul_add, mul_one]
  simp only [smul_mul_assoc, mul_smul_comm, structureMatrix_sq, smul_zero, add_zero]
  abel

/-- Every structural map has unit determinant. -/
@[simp]
theorem causalMap_det (S : CausalStructure) (w : ℝ) : (causalMap S w).det = 1 := by
  cases S <;> simp [Matrix.det_fin_two]

/-- Vector multiplication by `causalMap S w` is injective. -/
theorem causalMap_vecMul_injective (S : CausalStructure) (w : ℝ) :
    Function.Injective (causalMap S w).vecMul := by
  intro u v huv
  have h1 : (u ᵥ* causalMap S w) ᵥ* (1 - w • structureMatrix S) =
      (v ᵥ* causalMap S w) ᵥ* (1 - w • structureMatrix S) := congrArg (· ᵥ* _) huv
  simpa [Matrix.vecMul_vecMul, causalMap_mul_one_sub] using h1

/-- Diagonal covariance matrix $\mathrm{diag}(\tau_1^2, \tau_2^2)$ of the exogenous noise. -/
def noiseCov (τ₁Sq τ₂Sq : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![τ₁Sq, τ₂Sq]

theorem noiseCov_def (τ₁Sq τ₂Sq : ℝ) :
    noiseCov τ₁Sq τ₂Sq = Matrix.diagonal ![τ₁Sq, τ₂Sq] := by rfl

@[simp]
theorem noiseCov_det (τ₁Sq τ₂Sq : ℝ) : (noiseCov τ₁Sq τ₂Sq).det = τ₁Sq * τ₂Sq := by
  simp [noiseCov, Matrix.det_diagonal, Fin.prod_univ_two]

/-- `noiseCov τ₁Sq τ₂Sq` is positive semidefinite iff both noise variances are nonnegative. -/
theorem noiseCov_posSemidef_iff {τ₁Sq τ₂Sq : ℝ} :
    (noiseCov τ₁Sq τ₂Sq).PosSemidef ↔ 0 ≤ τ₁Sq ∧ 0 ≤ τ₂Sq := by
  rw [noiseCov, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]; simp

/-- `noiseCov τ₁Sq τ₂Sq` is positive definite iff both noise variances are strictly positive. -/
theorem noiseCov_posDef_iff {τ₁Sq τ₂Sq : ℝ} :
    (noiseCov τ₁Sq τ₂Sq).PosDef ↔ 0 < τ₁Sq ∧ 0 < τ₂Sq := by
  rw [noiseCov, Matrix.posDef_diagonal_iff, Fin.forall_fin_two]; simp

/-- Observational covariance matrix
$\Sigma_{S, w, \tau_1^2, \tau_2^2} = (I - w S)^{-1} \mathrm{diag}(\tau_1^2, \tau_2^2)
(I - w S)^{-\top}$. -/
def obsCov (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  causalMap S w * noiseCov τ₁Sq τ₂Sq * (causalMap S w).transpose

theorem obsCov_def (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) :
    obsCov S w τ₁Sq τ₂Sq = causalMap S w * noiseCov τ₁Sq τ₂Sq * (causalMap S w).transpose := by rfl

/-- Explicit observational covariance matrix under structure `S1` ($X(2) \to X(1)$). -/
@[simp]
theorem obsCov_S1 (w τ₁Sq τ₂Sq : ℝ) :
    obsCov .S1 w τ₁Sq τ₂Sq = !![w ^ 2 * τ₂Sq + τ₁Sq, w * τ₂Sq; w * τ₂Sq, τ₂Sq] := by
  rw [obsCov_def, noiseCov_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm,
      mul_left_comm, pow_two, add_comm]

/-- Explicit observational covariance matrix under structure `S2` ($X(1) \to X(2)$). -/
@[simp]
theorem obsCov_S2 (w τ₁Sq τ₂Sq : ℝ) :
    obsCov .S2 w τ₁Sq τ₂Sq = !![τ₁Sq, w * τ₁Sq; w * τ₁Sq, w ^ 2 * τ₁Sq + τ₂Sq] := by
  rw [obsCov_def, noiseCov_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm,
      mul_left_comm, pow_two, add_comm]

/-- Explicit observational covariance matrix under the independence structure `S3`. -/
@[simp]
theorem obsCov_S3 (w τ₁Sq τ₂Sq : ℝ) :
    obsCov .S3 w τ₁Sq τ₂Sq = !![τ₁Sq, 0; 0, τ₂Sq] := by
  rw [obsCov_def, noiseCov_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Determinant of the observational covariance matrix equals $\tau_1^2 \tau_2^2$. -/
@[simp]
theorem obsCov_det (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) :
    (obsCov S w τ₁Sq τ₂Sq).det = τ₁Sq * τ₂Sq := by
  rw [obsCov_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    causalMap_det, noiseCov_det]
  ring

/-- `obsCov` is positive semidefinite whenever both noise variances are nonnegative. -/
theorem obsCov_posSemidef (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) :
    (obsCov S w τ₁Sq τ₂Sq).PosSemidef := by
  rw [obsCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (noiseCov_posSemidef_iff.mpr ⟨hτ₁, hτ₂⟩).mul_mul_conjTranspose_same (causalMap S w)

/-- `obsCov` is positive definite whenever both noise variances are strictly positive. -/
theorem obsCov_posDef (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    (obsCov S w τ₁Sq τ₂Sq).PosDef := by
  rw [obsCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (noiseCov_posDef_iff.mpr ⟨hτ₁, hτ₂⟩).mul_mul_conjTranspose_same
    (causalMap_vecMul_injective S w)

private lemma obsCov_inv_eq (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : τ₁Sq ≠ 0) (hτ₂ : τ₂Sq ≠ 0) :
    (obsCov S w τ₁Sq τ₂Sq)⁻¹ =
      (1 - w • structureMatrix S).transpose * noiseCov τ₁Sq⁻¹ τ₂Sq⁻¹ *
        (1 - w • structureMatrix S) := by
  refine Matrix.inv_eq_right_inv ?_
  have hD : noiseCov τ₁Sq τ₂Sq * noiseCov τ₁Sq⁻¹ τ₂Sq⁻¹ = 1 := by
    rw [noiseCov_def, noiseCov_def, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hτ₁, hτ₂]
  have hL := causalMap_mul_one_sub S w
  have hR : (causalMap S w).transpose * (1 - w • structureMatrix S).transpose = 1 := by
    rw [← Matrix.transpose_mul, one_sub_mul_causalMap, Matrix.transpose_one]
  calc
    obsCov S w τ₁Sq τ₂Sq * ((1 - w • structureMatrix S).transpose *
          noiseCov τ₁Sq⁻¹ τ₂Sq⁻¹ * (1 - w • structureMatrix S))
        = (causalMap S w * noiseCov τ₁Sq τ₂Sq *
            ((causalMap S w).transpose * (1 - w • structureMatrix S).transpose)) *
            noiseCov τ₁Sq⁻¹ τ₂Sq⁻¹ * (1 - w • structureMatrix S) := by
          simp only [obsCov_def, Matrix.mul_assoc]
    _ = causalMap S w * (noiseCov τ₁Sq τ₂Sq * noiseCov τ₁Sq⁻¹ τ₂Sq⁻¹) *
          (1 - w • structureMatrix S) := by
          rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, hL]

private lemma inner_obsCov_inv_eq (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : τ₁Sq ≠ 0) (hτ₂ : τ₂Sq ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (obsCov S w τ₁Sq τ₂Sq)⁻¹.toEuclideanLin x⟫ =
      ((1 - w • structureMatrix S).toEuclideanLin x 0) ^ 2 / τ₁Sq +
        ((1 - w • structureMatrix S).toEuclideanLin x 1) ^ 2 / τ₂Sq := by
  rw [obsCov_inv_eq S w hτ₁ hτ₂]
  set L : Matrix (Fin 2) (Fin 2) ℝ := 1 - w • structureMatrix S
  have hassoc : (L.transpose * noiseCov τ₁Sq⁻¹ τ₂Sq⁻¹ * L).toEuclideanLin x =
      L.transpose.toEuclideanLin
        ((noiseCov τ₁Sq⁻¹ τ₂Sq⁻¹).toEuclideanLin (L.toEuclideanLin x)) := by
    simp [Matrix.mul_assoc]
  rw [hassoc, ← Matrix.conjTranspose_eq_transpose_of_trivial L,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    PiLp.inner_apply, Fin.sum_univ_two, noiseCov_def]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, div_eq_mul_inv]
  ring

/-- Observational law $P_{m(S, \theta)}$ on $\mathbb{R}^2$ as the linear pushforward of the
exogenous Gaussian noise law $N_2(0, \mathrm{diag}(\tau_1^2, \tau_2^2))$. -/
def obsLaw (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (multivariateGaussian 0 (noiseCov τ₁Sq τ₂Sq)).map
    (causalMap S w).toEuclideanLin.toContinuousLinearMap

theorem obsLaw_def (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) :
    obsLaw S w τ₁Sq τ₂Sq =
      (multivariateGaussian 0 (noiseCov τ₁Sq τ₂Sq)).map
        (causalMap S w).toEuclideanLin.toContinuousLinearMap := by rfl

instance instIsProbabilityMeasureObsLaw (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) :
    IsProbabilityMeasure (obsLaw S w τ₁Sq τ₂Sq) := by
  rw [obsLaw_def]; infer_instance

/-- The observational law equals the centered multivariate Gaussian law with covariance
`obsCov S w τ₁Sq τ₂Sq`. -/
theorem obsLaw_eq_multivariateGaussian (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) :
    obsLaw S w τ₁Sq τ₂Sq = multivariateGaussian 0 (obsCov S w τ₁Sq τ₂Sq) := by
  have hS : (noiseCov τ₁Sq τ₂Sq).PosSemidef := noiseCov_posSemidef_iff.mpr ⟨hτ₁, hτ₂⟩
  have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) hS (causalMap S w) 0
  simpa [obsLaw_def, obsCov_def] using h

/-- Observational Gaussian density $f(x \mid \theta, S)$ on $\mathbb{R}^2$. -/
def obsDensity (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  multivariateGaussianPDFReal 0 (obsCov S w τ₁Sq τ₂Sq) x

theorem obsDensity_def (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    obsDensity S w τ₁Sq τ₂Sq x = multivariateGaussianPDFReal 0 (obsCov S w τ₁Sq τ₂Sq) x := by rfl

theorem obsDensity_nonneg (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ obsDensity S w τ₁Sq τ₂Sq x :=
  multivariateGaussianPDFReal_nonneg _ _ _

theorem obsDensity_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < obsDensity S w τ₁Sq τ₂Sq x := by
  rw [obsDensity_def]
  refine multivariateGaussianPDFReal_pos ?_ 0 x
  rw [obsCov_det]; exact mul_pos hτ₁ hτ₂

@[fun_prop]
theorem measurable_obsDensity (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) :
    Measurable (obsDensity S w τ₁Sq τ₂Sq) := by
  have hfun : obsDensity S w τ₁Sq τ₂Sq =
      fun x ↦ multivariateGaussianPDFReal 0 (obsCov S w τ₁Sq τ₂Sq) x := by
    ext x; exact obsDensity_def S w τ₁Sq τ₂Sq x
  rw [hfun]; exact measurable_multivariateGaussianPDFReal 0 (obsCov S w τ₁Sq τ₂Sq)

/-- When both variances are strictly positive, `obsLaw` is Lebesgue measure on
`EuclideanSpace ℝ (Fin 2)` weighted by `obsDensity`. -/
theorem obsLaw_eq_withDensity (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    obsLaw S w τ₁Sq τ₂Sq =
      volume.withDensity (fun x ↦ ENNReal.ofReal (obsDensity S w τ₁Sq τ₂Sq x)) := by
  rw [obsLaw_eq_multivariateGaussian S w hτ₁.le hτ₂.le,
    multivariateGaussian_eq_withDensity (obsCov_posDef S w hτ₁ hτ₂) 0]
  congr 1; ext x
  rw [multivariateGaussianPDF_def, obsDensity_def]

private lemma obsDensity_eq_prod_gaussianPDFReal (S : CausalStructure) (w : ℝ)
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (x : EuclideanSpace ℝ (Fin 2)) :
    obsDensity S w τ₁Sq τ₂Sq x =
      gaussianPDFReal 0 (Real.toNNReal τ₁Sq) ((1 - w • structureMatrix S).toEuclideanLin x 0) *
        gaussianPDFReal 0 (Real.toNNReal τ₂Sq)
          ((1 - w • structureMatrix S).toEuclideanLin x 1) := by
  rw [obsDensity_def, multivariateGaussianPDFReal_def]
  simp only [sub_zero, Fintype.card_fin, Nat.cast_ofNat, obsCov_det]
  rw [inner_obsCov_inv_eq S w hτ₁.ne' hτ₂.ne' x]
  simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal _ hτ₁.le,
    Real.coe_toNNReal _ hτ₂.le]
  have hpi_rpow : (2 * π) ^ (-(2 : ℝ) / 2) = (2 * π)⁻¹ := by
    rw [show (-(2 : ℝ) / 2) = -1 by ring, Real.rpow_neg_one]
  have hdet_rpow : (τ₁Sq * τ₂Sq) ^ (-(1 : ℝ) / 2) = (√τ₁Sq * √τ₂Sq)⁻¹ := by
    rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (mul_pos hτ₁ hτ₂).le,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hτ₁.le]
  have hpref : (√(2 * π * τ₁Sq))⁻¹ * (√(2 * π * τ₂Sq))⁻¹ =
      (2 * π)⁻¹ * (√τ₁Sq * √τ₂Sq)⁻¹ := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) τ₁Sq,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) τ₂Sq, ← mul_inv]
    have hsq : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
    calc
      (√(2 * π) * √τ₁Sq * (√(2 * π) * √τ₂Sq))⁻¹
          = ((√(2 * π) * √(2 * π)) * (√τ₁Sq * √τ₂Sq))⁻¹ := by ring_nf
      _ = (2 * π * (√τ₁Sq * √τ₂Sq))⁻¹ := by rw [hsq]
      _ = (2 * π)⁻¹ * (√τ₁Sq * √τ₂Sq)⁻¹ := by rw [mul_inv]
  rw [hpi_rpow, hdet_rpow, ← hpref]
  have hexp_eq :
      -((1 - w • structureMatrix S).toEuclideanLin x 0 ^ 2 / τ₁Sq +
          (1 - w • structureMatrix S).toEuclideanLin x 1 ^ 2 / τ₂Sq) / 2 =
        -((1 - w • structureMatrix S).toEuclideanLin x 0) ^ 2 / (2 * τ₁Sq) +
          -((1 - w • structureMatrix S).toEuclideanLin x 1) ^ 2 / (2 * τ₂Sq) := by ring
  rw [hexp_eq, Real.exp_add]; ring

/-- Conditional Gaussian density factorization for `S1`:
$f(x \mid \theta, S^1) = \phi_{\tau_1^2}(x(1) - w x(2)) \phi_{\tau_2^2}(x(2))$. -/
theorem obsDensity_S1_eq (w : ℝ) {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (x : EuclideanSpace ℝ (Fin 2)) :
    obsDensity .S1 w τ₁Sq τ₂Sq x =
      gaussianPDFReal (w * x 1) (Real.toNNReal τ₁Sq) (x 0) *
        gaussianPDFReal 0 (Real.toNNReal τ₂Sq) (x 1) := by
  rw [obsDensity_eq_prod_gaussianPDFReal .S1 w hτ₁ hτ₂ x]
  have hy0 : (1 - w • structureMatrix .S1).toEuclideanLin x 0 = x 0 - w * x 1 := by
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hy1 : (1 - w • structureMatrix .S1).toEuclideanLin x 1 = x 1 := by
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  simp only [hy0, hy1, gaussianPDFReal_def, sub_zero]

/-- Conditional Gaussian density factorization for `S2`:
$f(x \mid \theta, S^2) = \phi_{\tau_1^2}(x(1)) \phi_{\tau_2^2}(x(2) - w x(1))$. -/
theorem obsDensity_S2_eq (w : ℝ) {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (x : EuclideanSpace ℝ (Fin 2)) :
    obsDensity .S2 w τ₁Sq τ₂Sq x =
      gaussianPDFReal 0 (Real.toNNReal τ₁Sq) (x 0) *
        gaussianPDFReal (w * x 0) (Real.toNNReal τ₂Sq) (x 1) := by
  rw [obsDensity_eq_prod_gaussianPDFReal .S2 w hτ₁ hτ₂ x]
  have hy0 : (1 - w • structureMatrix .S2).toEuclideanLin x 0 = x 0 := by
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hy1 : (1 - w • structureMatrix .S2).toEuclideanLin x 1 = x 1 - w * x 0 := by
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  simp only [hy0, hy1, gaussianPDFReal_def, sub_zero]

/-- Product Gaussian density factorization for the independence model `S3`:
$f(x \mid \theta, S^3) = \phi_{\tau_1^2}(x(1)) \phi_{\tau_2^2}(x(2))$. -/
theorem obsDensity_S3_eq (w : ℝ) {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (x : EuclideanSpace ℝ (Fin 2)) :
    obsDensity .S3 w τ₁Sq τ₂Sq x =
      gaussianPDFReal 0 (Real.toNNReal τ₁Sq) (x 0) *
        gaussianPDFReal 0 (Real.toNNReal τ₂Sq) (x 1) := by
  rw [obsDensity_eq_prod_gaussianPDFReal .S3 w hτ₁ hτ₂ x]; simp

/-- Under `S3`, the observational density does not depend on the edge weight `w`. -/
@[simp]
theorem obsDensity_S3_indep_w (w τ₁Sq τ₂Sq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    obsDensity .S3 w τ₁Sq τ₂Sq x = obsDensity .S3 0 τ₁Sq τ₂Sq x := by
  simp [obsDensity_def]

/-- Interventional distribution of $Y(1)$ given $\mathrm{do}(Y(2) = y)$:
$N(w y, \tau_1^2)$ under `S1` and $N(0, \tau_1^2)$ under `S2` and `S3`. -/
def intervLaw (S : CausalStructure) (w τ₁Sq y : ℝ) : Measure ℝ :=
  gaussianReal (if S = .S1 then w * y else 0) (Real.toNNReal τ₁Sq)

theorem intervLaw_def (S : CausalStructure) (w τ₁Sq y : ℝ) :
    intervLaw S w τ₁Sq y =
      gaussianReal (if S = .S1 then w * y else 0) (Real.toNNReal τ₁Sq) := by rfl

@[simp] theorem intervLaw_S1 (w τ₁Sq y : ℝ) :
    intervLaw .S1 w τ₁Sq y = gaussianReal (w * y) (Real.toNNReal τ₁Sq) := by simp [intervLaw_def]
@[simp] theorem intervLaw_S2 (w τ₁Sq y : ℝ) :
    intervLaw .S2 w τ₁Sq y = gaussianReal 0 (Real.toNNReal τ₁Sq) := by simp [intervLaw_def]
@[simp] theorem intervLaw_S3 (w τ₁Sq y : ℝ) :
    intervLaw .S3 w τ₁Sq y = gaussianReal 0 (Real.toNNReal τ₁Sq) := by simp [intervLaw_def]

instance instIsProbabilityMeasureIntervLaw (S : CausalStructure) (w τ₁Sq y : ℝ) :
    IsProbabilityMeasure (intervLaw S w τ₁Sq y) := by rw [intervLaw_def]; infer_instance

/-- Interventional Gaussian density of $Y(1)$ given $\mathrm{do}(Y(2) = y)$. -/
def intervDensity (S : CausalStructure) (w τ₁Sq y y₁ : ℝ) : ℝ :=
  gaussianPDFReal (if S = .S1 then w * y else 0) (Real.toNNReal τ₁Sq) y₁

theorem intervDensity_def (S : CausalStructure) (w τ₁Sq y y₁ : ℝ) :
    intervDensity S w τ₁Sq y y₁ =
      gaussianPDFReal (if S = .S1 then w * y else 0) (Real.toNNReal τ₁Sq) y₁ := by rfl

@[simp] theorem intervDensity_S1 (w τ₁Sq y y₁ : ℝ) :
    intervDensity .S1 w τ₁Sq y y₁ = gaussianPDFReal (w * y) (Real.toNNReal τ₁Sq) y₁ := by
  simp [intervDensity_def]
@[simp] theorem intervDensity_S2 (w τ₁Sq y y₁ : ℝ) :
    intervDensity .S2 w τ₁Sq y y₁ = gaussianPDFReal 0 (Real.toNNReal τ₁Sq) y₁ := by
  simp [intervDensity_def]
@[simp] theorem intervDensity_S3 (w τ₁Sq y y₁ : ℝ) :
    intervDensity .S3 w τ₁Sq y y₁ = gaussianPDFReal 0 (Real.toNNReal τ₁Sq) y₁ := by
  simp [intervDensity_def]

theorem intervDensity_nonneg (S : CausalStructure) (w τ₁Sq y y₁ : ℝ) :
    0 ≤ intervDensity S w τ₁Sq y y₁ := gaussianPDFReal_nonneg _ _ _

theorem intervDensity_pos (S : CausalStructure) (w : ℝ) {τ₁Sq : ℝ} (hτ₁ : 0 < τ₁Sq)
    (y y₁ : ℝ) : 0 < intervDensity S w τ₁Sq y y₁ := by
  rw [intervDensity_def]
  exact gaussianPDFReal_pos _ _ _ (ne_of_gt (Real.toNNReal_pos.mpr hτ₁))

@[fun_prop]
theorem measurable_intervDensity (S : CausalStructure) (w τ₁Sq y : ℝ) :
    Measurable (intervDensity S w τ₁Sq y) := by
  have hfun : intervDensity S w τ₁Sq y =
      fun y₁ ↦ gaussianPDFReal (if S = .S1 then w * y else 0) (Real.toNNReal τ₁Sq) y₁ := by
    ext y₁; exact intervDensity_def S w τ₁Sq y y₁
  rw [hfun]; exact measurable_gaussianPDFReal _ _

/-- For `0 < τ₁Sq`, `intervLaw` is Lebesgue measure on `ℝ` weighted by `intervDensity`. -/
theorem intervLaw_eq_withDensity (S : CausalStructure) (w : ℝ) {τ₁Sq : ℝ} (hτ₁ : 0 < τ₁Sq)
    (y : ℝ) :
    intervLaw S w τ₁Sq y =
      volume.withDensity (fun y₁ ↦ ENNReal.ofReal (intervDensity S w τ₁Sq y y₁)) := by
  rw [intervLaw_def, gaussianReal_of_var_ne_zero _ (ne_of_gt (Real.toNNReal_pos.mpr hτ₁))]
  congr 1

/-! ### 2. Observational Equivalence `gamma` and Jacobian -/

/-- Parameter transformation $\gamma : \Theta \to \Theta$ matching the observational distribution
under `S2` to that of `S1`:
$\gamma(w, \tau_1^2, \tau_2^2) = \bigl(\frac{w\tau_2^2}{w^2\tau_2^2 + \tau_1^2},\,
w^2\tau_2^2 + \tau_1^2,\, \frac{\tau_1^2\tau_2^2}{w^2\tau_2^2 + \tau_1^2}\bigr)$. -/
def gamma (θ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (θ.1 * θ.2.2 / (θ.1 ^ 2 * θ.2.2 + θ.2.1),
    θ.1 ^ 2 * θ.2.2 + θ.2.1,
    θ.2.1 * θ.2.2 / (θ.1 ^ 2 * θ.2.2 + θ.2.1))

theorem gamma_def (θ : ℝ × ℝ × ℝ) :
    gamma θ =
      (θ.1 * θ.2.2 / (θ.1 ^ 2 * θ.2.2 + θ.2.1),
        θ.1 ^ 2 * θ.2.2 + θ.2.1,
        θ.2.1 * θ.2.2 / (θ.1 ^ 2 * θ.2.2 + θ.2.1)) := by rfl

/-- Inverse parameter transformation $\gamma^{-1} : \Theta \to \Theta$ mapping `S2` parameters back
to `S1` parameters. -/
def gammaInv (θ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (θ.1 * θ.2.1 / (θ.1 ^ 2 * θ.2.1 + θ.2.2),
    θ.2.1 * θ.2.2 / (θ.1 ^ 2 * θ.2.1 + θ.2.2),
    θ.1 ^ 2 * θ.2.1 + θ.2.2)

theorem gammaInv_def (θ : ℝ × ℝ × ℝ) :
    gammaInv θ =
      (θ.1 * θ.2.1 / (θ.1 ^ 2 * θ.2.1 + θ.2.2),
        θ.2.1 * θ.2.2 / (θ.1 ^ 2 * θ.2.1 + θ.2.2),
        θ.1 ^ 2 * θ.2.1 + θ.2.2) := by rfl

private def swap23 : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun θ := (θ.1, θ.2.2, θ.2.1)
  invFun θ := (θ.1, θ.2.2, θ.2.1)
  left_inv θ := by rcases θ with ⟨a, b, c⟩; rfl
  right_inv θ := by rcases θ with ⟨a, b, c⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
private lemma swap23_apply (θ : ℝ × ℝ × ℝ) : swap23 θ = (θ.1, θ.2.2, θ.2.1) := rfl

private lemma gammaInv_eq_conj_gamma (θ : ℝ × ℝ × ℝ) :
    gammaInv θ = swap23 (gamma (swap23 θ)) := by
  simp only [gammaInv_def, gamma_def, swap23_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl); ring

/-- `gamma` preserves strict positivity of both variance coordinates. -/
theorem gamma_pos {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    0 < (gamma θ).2.1 ∧ 0 < (gamma θ).2.2 := by
  rw [gamma_def]
  have hv : 0 < θ.1 ^ 2 * θ.2.2 + θ.2.1 := by positivity
  exact ⟨hv, div_pos (mul_pos h₁ h₂) hv⟩

/-- `gammaInv` preserves strict positivity of both variance coordinates. -/
theorem gammaInv_pos {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    0 < (gammaInv θ).2.1 ∧ 0 < (gammaInv θ).2.2 := by
  rw [gammaInv_eq_conj_gamma]; exact (gamma_pos h₂ h₁).symm

/-- `gammaInv` is a left inverse to `gamma` on the positive-variance parameter domain. -/
theorem gammaInv_gamma {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    gammaInv (gamma θ) = θ := by
  rcases θ with ⟨w, τ₁, τ₂⟩
  dsimp only at h₁ h₂
  have hv : w ^ 2 * τ₂ + τ₁ ≠ 0 := by positivity
  have hτ₂ : τ₂ ≠ 0 := h₂.ne'
  rw [gamma_def, gammaInv_def]; dsimp only
  have hden : (w * τ₂ / (w ^ 2 * τ₂ + τ₁)) ^ 2 * (w ^ 2 * τ₂ + τ₁) +
      τ₁ * τ₂ / (w ^ 2 * τ₂ + τ₁) = τ₂ := by field_simp
  rw [hden]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · field_simp
  · field_simp

/-- `gamma` is a left inverse to `gammaInv` on the positive-variance parameter domain. -/
theorem gamma_gammaInv {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    gamma (gammaInv θ) = θ := by
  have hswap := gammaInv_gamma (θ := swap23 θ) (by simpa using h₂) (by simpa using h₁)
  rw [gammaInv_eq_conj_gamma] at hswap ⊢
  have h := congrArg swap23 hswap
  simpa using h

/-- **Observational covariance equivalence**: the `S2` covariance at `gamma θ` equals the `S1`
covariance at `θ`. -/
theorem obsCov_S2_gamma {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    obsCov .S2 (gamma θ).1 (gamma θ).2.1 (gamma θ).2.2 = obsCov .S1 θ.1 θ.2.1 θ.2.2 := by
  have hv : θ.1 ^ 2 * θ.2.2 + θ.2.1 ≠ 0 := by positivity
  rw [obsCov_S2, obsCov_S1, gamma_def]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    field_simp

/-- **Observational non-identifiability (law level)**: `obsLaw .S2` at `gamma θ` equals
`obsLaw .S1` at `θ`. -/
theorem obsLaw_S2_gamma {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    obsLaw .S2 (gamma θ).1 (gamma θ).2.1 (gamma θ).2.2 = obsLaw .S1 θ.1 θ.2.1 θ.2.2 := by
  obtain ⟨hg₁, hg₂⟩ := gamma_pos h₁ h₂
  rw [obsLaw_eq_multivariateGaussian .S2 _ hg₁.le hg₂.le,
    obsLaw_eq_multivariateGaussian .S1 _ h₁.le h₂.le, obsCov_S2_gamma h₁ h₂]

/-- **Observational non-identifiability (density level)**: `obsDensity .S2` at `gamma θ` equals
`obsDensity .S1` at `θ` pointwise on $\mathbb{R}^2$. -/
theorem obsDensity_S2_gamma {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    obsDensity .S2 (gamma θ).1 (gamma θ).2.1 (gamma θ).2.2 x =
      obsDensity .S1 θ.1 θ.2.1 θ.2.2 x := by
  rw [obsDensity_def, obsDensity_def, obsCov_S2_gamma h₁ h₂]

/-- Observational covariance equivalence via `gammaInv`. -/
theorem obsCov_S1_gammaInv {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    obsCov .S1 (gammaInv θ).1 (gammaInv θ).2.1 (gammaInv θ).2.2 =
      obsCov .S2 θ.1 θ.2.1 θ.2.2 := by
  obtain ⟨hg₁, hg₂⟩ := gammaInv_pos h₁ h₂
  rw [← obsCov_S2_gamma hg₁ hg₂, gamma_gammaInv h₁ h₂]

/-- Observational density equivalence via `gammaInv`. -/
theorem obsDensity_S1_gammaInv {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    obsDensity .S1 (gammaInv θ).1 (gammaInv θ).2.1 (gammaInv θ).2.2 x =
      obsDensity .S2 θ.1 θ.2.1 θ.2.2 x := by
  rw [obsDensity_def, obsDensity_def, obsCov_S1_gammaInv h₁ h₂]

/-- Jacobian determinant of `gamma` at `θ = (w, τ₁², τ₂²)`:
$\det J_\gamma(\theta) = \frac{\tau_2^2}{w^2\tau_2^2 + \tau_1^2}$. -/
def gammaJacDet (θ : ℝ × ℝ × ℝ) : ℝ :=
  θ.2.2 / (θ.1 ^ 2 * θ.2.2 + θ.2.1)

theorem gammaJacDet_def (θ : ℝ × ℝ × ℝ) :
    gammaJacDet θ = θ.2.2 / (θ.1 ^ 2 * θ.2.2 + θ.2.1) := by rfl

/-- Jacobian determinant of `gammaInv` at `θ = (w, τ₁², τ₂²)`:
$\det J_{\gamma^{-1}}(\theta) = \frac{\tau_1^2}{w^2\tau_1^2 + \tau_2^2}$. -/
def gammaInvJacDet (θ : ℝ × ℝ × ℝ) : ℝ :=
  θ.2.1 / (θ.1 ^ 2 * θ.2.1 + θ.2.2)

theorem gammaInvJacDet_def (θ : ℝ × ℝ × ℝ) :
    gammaInvJacDet θ = θ.2.1 / (θ.1 ^ 2 * θ.2.1 + θ.2.2) := by rfl

theorem gammaJacDet_pos {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    0 < gammaJacDet θ := by rw [gammaJacDet_def]; positivity

theorem gammaInvJacDet_pos {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    0 < gammaInvJacDet θ := by rw [gammaInvJacDet_def]; positivity

/-- Absolute value of the Jacobian determinant of `gamma` on the positive-variance domain. -/
theorem abs_gammaJacDet {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    |gammaJacDet θ| = θ.2.2 / (θ.1 ^ 2 * θ.2.2 + θ.2.1) :=
  abs_of_pos (gammaJacDet_pos h₁ h₂)

/-- Absolute value of the Jacobian determinant of `gammaInv` evaluated at `gamma θ`. -/
theorem abs_gammaInvJacDet_gamma {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    |gammaInvJacDet (gamma θ)| = (θ.1 ^ 2 * θ.2.2 + θ.2.1) / θ.2.2 := by
  obtain ⟨hg₁, hg₂⟩ := gamma_pos h₁ h₂
  rw [abs_of_pos (gammaInvJacDet_pos hg₁ hg₂), gammaInvJacDet_def, gamma_def]
  have hv : θ.1 ^ 2 * θ.2.2 + θ.2.1 ≠ 0 := by positivity
  have h₂' : θ.2.2 ≠ 0 := h₂.ne'
  dsimp only; field_simp

/-- Product of `gammaJacDet θ` and `gammaInvJacDet (gamma θ)` equals `1`. -/
theorem gammaJacDet_mul_gammaInvJacDet_gamma {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    gammaJacDet θ * gammaInvJacDet (gamma θ) = 1 := by
  obtain ⟨hg₁, hg₂⟩ := gamma_pos h₁ h₂
  have h1 := abs_gammaJacDet h₁ h₂
  have h2 := abs_gammaInvJacDet_gamma h₁ h₂
  rw [abs_of_pos (gammaJacDet_pos h₁ h₂)] at h1
  rw [abs_of_pos (gammaInvJacDet_pos hg₁ hg₂)] at h2
  rw [h1, h2]
  have hv : θ.1 ^ 2 * θ.2.2 + θ.2.1 ≠ 0 := by positivity
  have h₂' : θ.2.2 ≠ 0 := h₂.ne'
  field_simp

private def prod3CLE : (ℝ × ℝ × ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
private lemma prod3CLE_apply (p : ℝ × ℝ × ℝ) : prod3CLE p = ![p.1, p.2.1, p.2.2] := rfl

@[simp]
private lemma prod3CLE_symm_apply (v : Fin 3 → ℝ) : prod3CLE.symm v = (v 0, v 1, v 2) := rfl

private def gammaJacMatrix (θ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := θ.1 ^ 2 * θ.2.2 + θ.2.1
  !![θ.2.2 * (θ.2.1 - θ.1 ^ 2 * θ.2.2) / v ^ 2, -θ.1 * θ.2.2 / v ^ 2, θ.1 * θ.2.1 / v ^ 2;
     2 * θ.1 * θ.2.2, 1, θ.1 ^ 2;
     -2 * θ.1 * θ.2.1 * θ.2.2 ^ 2 / v ^ 2, θ.1 ^ 2 * θ.2.2 ^ 2 / v ^ 2, θ.2.1 ^ 2 / v ^ 2]

/-- Explicit Fréchet derivative of `gamma` at `θ`. -/
def gammaFDeriv (θ : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  prod3CLE.symm.toContinuousLinearMap.comp
    ((Matrix.toLin' (gammaJacMatrix θ)).toContinuousLinearMap.comp
      prod3CLE.toContinuousLinearMap)

/-- Explicit Fréchet derivative of `gammaInv` at `θ`. -/
def gammaInvFDeriv (θ : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  swap23.toContinuousLinearMap.comp
    ((gammaFDeriv (swap23 θ)).comp swap23.toContinuousLinearMap)

/-- Application of `gammaInvFDeriv θ` to a tangent vector `dp`. -/
theorem gammaInvFDeriv_apply (θ dp : ℝ × ℝ × ℝ) :
    gammaInvFDeriv θ dp =
      let p := gammaFDeriv (θ.1, θ.2.2, θ.2.1) (dp.1, dp.2.2, dp.2.1)
      (p.1, p.2.2, p.2.1) := by
  simp only [gammaInvFDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    swap23_apply]

private lemma gammaFDeriv_apply (θ dp : ℝ × ℝ × ℝ) :
    let v := θ.1 ^ 2 * θ.2.2 + θ.2.1
    gammaFDeriv θ dp =
      ((θ.2.2 * (θ.2.1 - θ.1 ^ 2 * θ.2.2) / v ^ 2) * dp.1 +
          (-θ.1 * θ.2.2 / v ^ 2) * dp.2.1 + (θ.1 * θ.2.1 / v ^ 2) * dp.2.2,
        2 * θ.1 * θ.2.2 * dp.1 + dp.2.1 + θ.1 ^ 2 * dp.2.2,
        (-2 * θ.1 * θ.2.1 * θ.2.2 ^ 2 / v ^ 2) * dp.1 +
          (θ.1 ^ 2 * θ.2.2 ^ 2 / v ^ 2) * dp.2.1 + (θ.2.1 ^ 2 / v ^ 2) * dp.2.2) := by
  dsimp only
  simp only [gammaFDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    prod3CLE_apply, prod3CLE_symm_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, gammaJacMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.isValue]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Fréchet differentiability of `gamma` away from $w^2 \tau_2^2 + \tau_1^2 = 0$. -/
theorem hasFDerivAt_gamma (θ : ℝ × ℝ × ℝ) (hv : θ.1 ^ 2 * θ.2.2 + θ.2.1 ≠ 0) :
    HasFDerivAt gamma (gammaFDeriv θ) θ := by
  let L1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1) L1 θ := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) L2 θ := hasFDerivAt_fst.comp θ hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) L3 θ := hasFDerivAt_snd.comp θ hasFDerivAt_snd
  have hv_deriv := ((h1.pow 2).mul h3).add h2
  have hv_inv := (hasFDerivAt_inv hv).comp θ hv_deriv
  have hg1 := (h1.mul h3).mul hv_inv
  have hg3 := (h2.mul h3).mul hv_inv
  have hfun : gamma = fun p ↦ (p.1 * p.2.2 * (p.1 ^ 2 * p.2.2 + p.2.1)⁻¹,
      p.1 ^ 2 * p.2.2 + p.2.1, p.2.1 * p.2.2 * (p.1 ^ 2 * p.2.2 + p.2.1)⁻¹) := by
    ext p <;> simp [gamma_def, div_eq_mul_inv]
  rw [hfun]
  refine (hg1.prodMk (hv_deriv.prodMk hg3)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro dp
  simp only [gammaFDeriv_apply, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, Pi.add_apply,
    Pi.mul_apply, Function.comp_apply, smul_eq_mul, L1, L2, L3, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  refine Prod.ext (by field_simp; ring) (Prod.ext (by ring) (by field_simp; ring))

/-- Determinant of `gammaFDeriv θ` equals `gammaJacDet θ`. -/
theorem det_gammaFDeriv (θ : ℝ × ℝ × ℝ) (hv : θ.1 ^ 2 * θ.2.2 + θ.2.1 ≠ 0) :
    (gammaFDeriv θ).det = gammaJacDet θ := by
  have hlin : (gammaFDeriv θ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) =
      (prod3CLE.toLinearEquiv.symm : (Fin 3 → ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) ∘ₗ
        (Matrix.toLin' (gammaJacMatrix θ) ∘ₗ (prod3CLE.toLinearEquiv.symm.symm :
          (ℝ × ℝ × ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) := LinearMap.ext fun _ ↦ rfl
  rw [ContinuousLinearMap.det, hlin, LinearMap.det_conj _ prod3CLE.toLinearEquiv.symm,
    LinearMap.det_toLin']
  simp only [gammaJacMatrix, Matrix.det_fin_three, gammaJacDet_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.isValue]
  generalize hv_eq : θ.1 ^ 2 * θ.2.2 + θ.2.1 = v at hv ⊢
  field_simp; rw [← hv_eq]; ring

/-- Fréchet differentiability of `gammaInv` away from $w^2 \tau_1^2 + \tau_2^2 = 0$. -/
theorem hasFDerivAt_gammaInv (θ : ℝ × ℝ × ℝ) (hv : θ.1 ^ 2 * θ.2.1 + θ.2.2 ≠ 0) :
    HasFDerivAt gammaInv (gammaInvFDeriv θ) θ := by
  have hfun : gammaInv = fun p ↦ swap23 (gamma (swap23 p)) := funext gammaInv_eq_conj_gamma
  rw [hfun]
  have hcomp := swap23.hasFDerivAt.comp θ
    ((hasFDerivAt_gamma (swap23 θ) (by simpa using hv)).comp θ swap23.hasFDerivAt)
  exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Determinant of `gammaInvFDeriv θ` equals `gammaInvJacDet θ`. -/
theorem det_gammaInvFDeriv (θ : ℝ × ℝ × ℝ) (hv : θ.1 ^ 2 * θ.2.1 + θ.2.2 ≠ 0) :
    (gammaInvFDeriv θ).det = gammaInvJacDet θ := by
  have hlin : (gammaInvFDeriv θ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) =
      (swap23.toLinearEquiv : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) ∘ₗ
        ((gammaFDeriv (swap23 θ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) ∘ₗ
          (swap23.toLinearEquiv.symm : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ))) :=
    LinearMap.ext fun _ ↦ rfl
  rw [ContinuousLinearMap.det, hlin, LinearMap.det_conj _ swap23.toLinearEquiv]
  have h := det_gammaFDeriv (swap23 θ) (by simpa using hv)
  rw [ContinuousLinearMap.det] at h
  rw [h, gammaJacDet_def, gammaInvJacDet_def]; simp

/-! ### 3. Sufficient Statistics, Log-Likelihoods, Marginal Likelihoods, and Posteriors -/

/-- Observational sufficient statistic $S_1^X = \sum_{i=0}^{n-1} X_i(1)^2$. -/
def suffS1X (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (x i 0) ^ 2

/-- Observational sufficient statistic $S_2^X = \sum_{i=0}^{n-1} X_i(2)^2$. -/
def suffS2X (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (x i 1) ^ 2

/-- Observational cross-product statistic $S_{12}^X = \sum_{i=0}^{n-1} X_i(1) X_i(2)$. -/
def suffS12X (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x i 0 * x i 1

/-- Interventional sufficient statistic $S_1^Y = \sum_{j=0}^{m-1} Y_j(1)^2$. -/
def suffS1Y (y₁ : ℕ → ℝ) (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, (y₁ j) ^ 2

/-- Interventional sufficient statistic $S_2^Y = m y^2$. -/
def suffS2Y (y : ℝ) (m : ℕ) : ℝ := (m : ℝ) * y ^ 2

/-- Interventional cross-product statistic $S_{12}^Y = y \sum_{j=0}^{m-1} Y_j(1)$. -/
def suffS12Y (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) : ℝ := y * ∑ j ∈ Finset.range m, y₁ j

theorem suffS1X_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    suffS1X x n = ∑ i ∈ Finset.range n, (x i 0) ^ 2 := by rfl
theorem suffS2X_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    suffS2X x n = ∑ i ∈ Finset.range n, (x i 1) ^ 2 := by rfl
theorem suffS12X_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    suffS12X x n = ∑ i ∈ Finset.range n, x i 0 * x i 1 := by rfl
theorem suffS1Y_def (y₁ : ℕ → ℝ) (m : ℕ) :
    suffS1Y y₁ m = ∑ j ∈ Finset.range m, (y₁ j) ^ 2 := by rfl
theorem suffS2Y_def (y : ℝ) (m : ℕ) : suffS2Y y m = (m : ℝ) * y ^ 2 := by rfl
theorem suffS12Y_def (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    suffS12Y y₁ y m = y * ∑ j ∈ Finset.range m, y₁ j := by rfl

theorem suffS1X_nonneg (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : 0 ≤ suffS1X x n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem suffS2X_nonneg (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : 0 ≤ suffS2X x n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem suffS1Y_nonneg (y₁ : ℕ → ℝ) (m : ℕ) : 0 ≤ suffS1Y y₁ m :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem suffS2Y_nonneg (y : ℝ) (m : ℕ) : 0 ≤ suffS2Y y m := by rw [suffS2Y_def]; positivity

/-- Cauchy–Schwarz inequality for observational sufficient statistics:
$(S_{12}^X)^2 \le S_1^X S_2^X$. -/
theorem suffS12X_sq_le (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    (suffS12X x n) ^ 2 ≤ suffS1X x n * suffS2X x n := by
  simpa [suffS12X_def, suffS1X_def, suffS2X_def] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun i ↦ x i 0) (fun i ↦ x i 1)

/-- Cauchy–Schwarz inequality for mixed observational and interventional sufficient statistics:
$(S_{12}^X + S_{12}^Y)^2 \le (S_1^X + S_1^Y)(S_2^X + S_2^Y)$. -/
theorem suffS12_add_sq_le (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    (suffS12X x n + suffS12Y y₁ y m) ^ 2 ≤
      (suffS1X x n + suffS1Y y₁ m) * (suffS2X x n + suffS2Y y m) := by
  let s : Finset (Fin n ⊕ Fin m) := Finset.univ
  let a : Fin n ⊕ Fin m → ℝ := Sum.elim (fun i ↦ x i 0) (fun j ↦ y₁ j)
  let b : Fin n ⊕ Fin m → ℝ := Sum.elim (fun i ↦ x i 1) (fun _ ↦ y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have h1 : ∑ k ∈ s, a k * b k = suffS12X x n + suffS12Y y₁ y m := by
    simp only [s, a, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ x k 0 * x k 1) n,
      Fin.sum_univ_eq_sum_range (fun j ↦ y₁ j * y) m, ← Finset.sum_mul, mul_comm _ y]
    rfl
  have h2 : ∑ k ∈ s, a k ^ 2 = suffS1X x n + suffS1Y y₁ m := by
    simp only [s, a, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (x k 0) ^ 2) n,
      Fin.sum_univ_eq_sum_range (fun j ↦ (y₁ j) ^ 2) m]
    rfl
  have h3 : ∑ k ∈ s, b k ^ 2 = suffS2X x n + suffS2Y y m := by
    simp only [s, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (x k 1) ^ 2) n]
    simp [suffS2X_def, suffS2Y_def]
  rwa [h1, h2, h3] at hcs

private lemma sum_sq_sub_mul_obs_S1 (w : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    ∑ i ∈ Finset.range n, (x i 0 - w * x i 1) ^ 2 =
      suffS1X x n - 2 * w * suffS12X x n + w ^ 2 * suffS2X x n := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow,
    ← Finset.mul_sum, suffS1X_def, suffS2X_def, suffS12X_def]
  have hmid : ∑ i ∈ Finset.range n, 2 * x i 0 * (w * x i 1) =
      2 * w * ∑ i ∈ Finset.range n, x i 0 * x i 1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hmid]

private lemma sum_sq_sub_mul_obs_S2 (w : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    ∑ i ∈ Finset.range n, (x i 1 - w * x i 0) ^ 2 =
      suffS2X x n - 2 * w * suffS12X x n + w ^ 2 * suffS1X x n := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow,
    ← Finset.mul_sum, suffS1X_def, suffS2X_def, suffS12X_def]
  have hmid : ∑ i ∈ Finset.range n, 2 * x i 1 * (w * x i 0) =
      2 * w * ∑ i ∈ Finset.range n, x i 0 * x i 1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hmid]

private lemma sum_sq_sub_mul_int (w y : ℝ) (y₁ : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (y₁ j - w * y) ^ 2 =
      suffS1Y y₁ m - 2 * w * suffS12Y y₁ y m + w ^ 2 * suffS2Y y m := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, suffS1Y_def, suffS2Y_def, suffS12Y_def]
  have hmid : ∑ j ∈ Finset.range m, 2 * y₁ j * (w * y) =
      2 * w * (y * ∑ j ∈ Finset.range m, y₁ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hmid]; ring

/-- Observational log-likelihood $\ell_n(\theta \mid S) = \sum_{i=0}^{n-1} \log f(X_i \mid S,
\theta)$. -/
def obsLogLik (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.log (obsDensity S w τ₁Sq τ₂Sq (x i))

/-- Interventional log-likelihood
$\ell_m(\theta \mid S) = \sum_{j=0}^{m-1} \log f_{\mathrm{int}}(Y_j(1) \mid \mathrm{do}(Y(2) = y),
\theta, S)$. -/
def intLogLik (S : CausalStructure) (w τ₁Sq y : ℝ) (y₁ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.log (intervDensity S w τ₁Sq y (y₁ j))

/-- Mixed observational-plus-interventional log-likelihood
$\ell_{n,m}(\theta \mid S) = \ell_n(\theta \mid S) + \ell_m(\theta \mid S)$. -/
def mixLogLik (S : CausalStructure) (w τ₁Sq τ₂Sq y : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) : ℝ :=
  obsLogLik S w τ₁Sq τ₂Sq x n + intLogLik S w τ₁Sq y y₁ m

theorem obsLogLik_def (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsLogLik S w τ₁Sq τ₂Sq x n =
      ∑ i ∈ Finset.range n, Real.log (obsDensity S w τ₁Sq τ₂Sq (x i)) := by rfl
theorem intLogLik_def (S : CausalStructure) (w τ₁Sq y : ℝ) (y₁ : ℕ → ℝ) (m : ℕ) :
    intLogLik S w τ₁Sq y y₁ m =
      ∑ j ∈ Finset.range m, Real.log (intervDensity S w τ₁Sq y (y₁ j)) := by rfl
theorem mixLogLik_def (S : CausalStructure) (w τ₁Sq τ₂Sq y : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    mixLogLik S w τ₁Sq τ₂Sq y x n y₁ m =
      obsLogLik S w τ₁Sq τ₂Sq x n + intLogLik S w τ₁Sq y y₁ m := by rfl

/-- Observational log-likelihood equivalence between `S2` at `gamma θ` and `S1` at `θ`. -/
theorem obsLogLik_S2_gamma {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsLogLik .S2 (gamma θ).1 (gamma θ).2.1 (gamma θ).2.2 x n =
      obsLogLik .S1 θ.1 θ.2.1 θ.2.2 x n := by
  simp only [obsLogLik_def, obsDensity_S2_gamma h₁ h₂]

private lemma log_gaussianPDFReal_eq (μ : ℝ) {v : ℝ} (hv : 0 < v) (z : ℝ) :
    Real.log (gaussianPDFReal μ (Real.toNNReal v) z) =
      -(1 / 2 : ℝ) * Real.log (2 * π) - (1 / 2 : ℝ) * Real.log v - (z - μ) ^ 2 / (2 * v) := by
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ hv.le, Real.log_mul (by positivity) (by positivity),
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_mul (by positivity) hv.ne',
    Real.log_exp]
  ring

private lemma sum_log_gaussianPDFReal_pair {μ₁ μ₂ : ℕ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (z₁ z₂ : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        Real.log (gaussianPDFReal (μ₁ i) (Real.toNNReal v₁) (z₁ i) *
          gaussianPDFReal (μ₂ i) (Real.toNNReal v₂) (z₂ i)) =
      -(n : ℝ) * Real.log (2 * π) - (n : ℝ) / 2 * Real.log (v₁ * v₂) -
        (∑ i ∈ Finset.range n, (z₁ i - μ₁ i) ^ 2) / (2 * v₁) -
        (∑ i ∈ Finset.range n, (z₂ i - μ₂ i) ^ 2) / (2 * v₂) := by
  have hterm : ∀ i ∈ Finset.range n,
      Real.log (gaussianPDFReal (μ₁ i) (Real.toNNReal v₁) (z₁ i) *
        gaussianPDFReal (μ₂ i) (Real.toNNReal v₂) (z₂ i)) =
      -Real.log (2 * π) - (1 / 2 : ℝ) * (Real.log v₁ + Real.log v₂) -
        (z₁ i - μ₁ i) ^ 2 / (2 * v₁) - (z₂ i - μ₂ i) ^ 2 / (2 * v₂) := by
    intro i _
    have hp₁ : gaussianPDFReal (μ₁ i) (Real.toNNReal v₁) (z₁ i) ≠ 0 :=
      (gaussianPDFReal_pos _ _ _ (ne_of_gt (Real.toNNReal_pos.mpr hv₁))).ne'
    have hp₂ : gaussianPDFReal (μ₂ i) (Real.toNNReal v₂) (z₂ i) ≠ 0 :=
      (gaussianPDFReal_pos _ _ _ (ne_of_gt (Real.toNNReal_pos.mpr hv₂))).ne'
    rw [Real.log_mul hp₁ hp₂, log_gaussianPDFReal_eq (μ₁ i) hv₁ (z₁ i),
      log_gaussianPDFReal_eq (μ₂ i) hv₂ (z₂ i)]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div]
  rw [Real.log_mul hv₁.ne' hv₂.ne']; ring

section ObsMixLogLik

variable (w : ℝ) {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
  (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
include hτ₁ hτ₂

/-- Exact sufficient-statistic expansion of `obsLogLik` under `S1`. -/
theorem obsLogLik_S1_eq :
    obsLogLik .S1 w τ₁Sq τ₂Sq x n =
      -(n : ℝ) * Real.log (2 * π) - (n : ℝ) / 2 * Real.log (τ₁Sq * τ₂Sq) -
        (suffS1X x n - 2 * w * suffS12X x n + w ^ 2 * suffS2X x n) / (2 * τ₁Sq) -
        suffS2X x n / (2 * τ₂Sq) := by
  rw [obsLogLik_def]; simp_rw [obsDensity_S1_eq w hτ₁ hτ₂]
  rw [sum_log_gaussianPDFReal_pair hτ₁ hτ₂ (fun i ↦ x i 0) (fun i ↦ x i 1) n]
  simp only [sub_zero, sum_sq_sub_mul_obs_S1, suffS2X_def]

/-- Exact sufficient-statistic expansion of `obsLogLik` under `S2`. -/
theorem obsLogLik_S2_eq :
    obsLogLik .S2 w τ₁Sq τ₂Sq x n =
      -(n : ℝ) * Real.log (2 * π) - (n : ℝ) / 2 * Real.log (τ₁Sq * τ₂Sq) -
        suffS1X x n / (2 * τ₁Sq) -
        (suffS2X x n - 2 * w * suffS12X x n + w ^ 2 * suffS1X x n) / (2 * τ₂Sq) := by
  rw [obsLogLik_def]; simp_rw [obsDensity_S2_eq w hτ₁ hτ₂]
  rw [sum_log_gaussianPDFReal_pair hτ₁ hτ₂ (fun i ↦ x i 0) (fun i ↦ x i 1) n]
  simp only [sub_zero, sum_sq_sub_mul_obs_S2, suffS1X_def]

/-- Exact sufficient-statistic expansion of `obsLogLik` under `S3`. -/
theorem obsLogLik_S3_eq :
    obsLogLik .S3 w τ₁Sq τ₂Sq x n =
      -(n : ℝ) * Real.log (2 * π) - (n : ℝ) / 2 * Real.log (τ₁Sq * τ₂Sq) -
        suffS1X x n / (2 * τ₁Sq) - suffS2X x n / (2 * τ₂Sq) := by
  rw [obsLogLik_def]; simp_rw [obsDensity_S3_eq w hτ₁ hτ₂]
  rw [sum_log_gaussianPDFReal_pair hτ₁ hτ₂ (fun i ↦ x i 0) (fun i ↦ x i 1) n]
  simp only [sub_zero, suffS1X_def, suffS2X_def]

end ObsMixLogLik

theorem exp_obsLogLik_eq_prod (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    Real.exp (obsLogLik S w τ₁Sq τ₂Sq x n) =
      ∏ i ∈ Finset.range n, obsDensity S w τ₁Sq τ₂Sq (x i) := by
  rw [obsLogLik_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (obsDensity_pos S w hτ₁ hτ₂ (x i))

section IntLogLik

variable (w : ℝ) {τ₁Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (y : ℝ) (y₁ : ℕ → ℝ) (m : ℕ)
include hτ₁

/-- Exact sufficient-statistic expansion of `intLogLik` under `S1`. -/
theorem intLogLik_S1_eq :
    intLogLik .S1 w τ₁Sq y y₁ m =
      -(m : ℝ) / 2 * Real.log (2 * π) - (m : ℝ) / 2 * Real.log τ₁Sq -
        (suffS1Y y₁ m - 2 * w * suffS12Y y₁ y m + w ^ 2 * suffS2Y y m) / (2 * τ₁Sq) := by
  rw [intLogLik_def]; simp_rw [intervDensity_S1, log_gaussianPDFReal_eq (w * y) hτ₁]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, sum_sq_sub_mul_int]; ring

/-- Exact sufficient-statistic expansion of `intLogLik` under `S2`. -/
theorem intLogLik_S2_eq :
    intLogLik .S2 w τ₁Sq y y₁ m =
      -(m : ℝ) / 2 * Real.log (2 * π) - (m : ℝ) / 2 * Real.log τ₁Sq -
        suffS1Y y₁ m / (2 * τ₁Sq) := by
  rw [intLogLik_def]; simp_rw [intervDensity_S2, log_gaussianPDFReal_eq 0 hτ₁]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, sub_zero, suffS1Y_def]; ring

/-- Exact sufficient-statistic expansion of `intLogLik` under `S3`. -/
theorem intLogLik_S3_eq :
    intLogLik .S3 w τ₁Sq y y₁ m =
      -(m : ℝ) / 2 * Real.log (2 * π) - (m : ℝ) / 2 * Real.log τ₁Sq -
        suffS1Y y₁ m / (2 * τ₁Sq) := by
  rw [intLogLik_def]; simp_rw [intervDensity_S3, log_gaussianPDFReal_eq 0 hτ₁]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, sub_zero, suffS1Y_def]; ring

end IntLogLik

theorem exp_intLogLik_eq_prod (S : CausalStructure) (w : ℝ) {τ₁Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (y : ℝ) (y₁ : ℕ → ℝ) (m : ℕ) :
    Real.exp (intLogLik S w τ₁Sq y y₁ m) =
      ∏ j ∈ Finset.range m, intervDensity S w τ₁Sq y (y₁ j) := by
  rw [intLogLik_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log (intervDensity_pos S w hτ₁ y (y₁ j))

section MixLogLik

variable (w : ℝ) {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
  (y : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ)
include hτ₁ hτ₂

/-- Exact sufficient-statistic expansion of `mixLogLik` under `S1`. -/
theorem mixLogLik_S1_eq :
    mixLogLik .S1 w τ₁Sq τ₂Sq y x n y₁ m =
      -((n : ℝ) + (m : ℝ) / 2) * Real.log (2 * π) -
        ((n : ℝ) + (m : ℝ)) / 2 * Real.log τ₁Sq - (n : ℝ) / 2 * Real.log τ₂Sq -
        (suffS1X x n + suffS1Y y₁ m - 2 * w * (suffS12X x n + suffS12Y y₁ y m) +
          w ^ 2 * (suffS2X x n + suffS2Y y m)) / (2 * τ₁Sq) -
        suffS2X x n / (2 * τ₂Sq) := by
  rw [mixLogLik_def, obsLogLik_S1_eq w hτ₁ hτ₂, intLogLik_S1_eq w hτ₁,
    Real.log_mul hτ₁.ne' hτ₂.ne']; ring

/-- Exact sufficient-statistic expansion of `mixLogLik` under `S2`. -/
theorem mixLogLik_S2_eq :
    mixLogLik .S2 w τ₁Sq τ₂Sq y x n y₁ m =
      -((n : ℝ) + (m : ℝ) / 2) * Real.log (2 * π) -
        ((n : ℝ) + (m : ℝ)) / 2 * Real.log τ₁Sq - (n : ℝ) / 2 * Real.log τ₂Sq -
        (suffS1X x n + suffS1Y y₁ m) / (2 * τ₁Sq) -
        (suffS2X x n - 2 * w * suffS12X x n + w ^ 2 * suffS1X x n) / (2 * τ₂Sq) := by
  rw [mixLogLik_def, obsLogLik_S2_eq w hτ₁ hτ₂, intLogLik_S2_eq w hτ₁,
    Real.log_mul hτ₁.ne' hτ₂.ne']; ring

/-- Exact sufficient-statistic expansion of `mixLogLik` under `S3`. -/
theorem mixLogLik_S3_eq :
    mixLogLik .S3 w τ₁Sq τ₂Sq y x n y₁ m =
      -((n : ℝ) + (m : ℝ) / 2) * Real.log (2 * π) -
        ((n : ℝ) + (m : ℝ)) / 2 * Real.log τ₁Sq - (n : ℝ) / 2 * Real.log τ₂Sq -
        (suffS1X x n + suffS1Y y₁ m) / (2 * τ₁Sq) - suffS2X x n / (2 * τ₂Sq) := by
  rw [mixLogLik_def, obsLogLik_S3_eq w hτ₁ hτ₂, intLogLik_S3_eq w hτ₁,
    Real.log_mul hτ₁.ne' hτ₂.ne']; ring

end MixLogLik

theorem exp_mixLogLik_eq_prod (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    Real.exp (mixLogLik S w τ₁Sq τ₂Sq y x n y₁ m) =
      (∏ i ∈ Finset.range n, obsDensity S w τ₁Sq τ₂Sq (x i)) *
        (∏ j ∈ Finset.range m, intervDensity S w τ₁Sq y (y₁ j)) := by
  rw [mixLogLik_def, Real.exp_add, exp_obsLogLik_eq_prod S w hτ₁ hτ₂ x n,
    exp_intLogLik_eq_prod S w hτ₁ y y₁ m]

/-- Canonical open 3-dimensional parameter domain $\Theta = \mathbb{R} \times (0, \infty)^2$ in
`EuclideanSpace ℝ (Fin 3)` for structures `S1` and `S2`. -/
def paramDomain3 : Set (EuclideanSpace ℝ (Fin 3)) := {θ | 0 < θ 1 ∧ 0 < θ 2}
/-- Canonical open 2-dimensional parameter domain $(0, \infty)^2$ in `EuclideanSpace ℝ (Fin 2)` for
the independence structure `S3`. -/
def paramDomain2 : Set (EuclideanSpace ℝ (Fin 2)) := {θ | 0 < θ 0 ∧ 0 < θ 1}
/-- Product-space presentation $\mathbb{R} \times (0, \infty)^2$ of `paramDomain3`. -/
def paramDomain3Prod : Set (ℝ × ℝ × ℝ) := {θ | 0 < θ.2.1 ∧ 0 < θ.2.2}
/-- Product-space presentation $(0, \infty)^2$ of `paramDomain2`. -/
def paramDomain2Prod : Set (ℝ × ℝ) := {θ | 0 < θ.1 ∧ 0 < θ.2}

@[simp] theorem mem_paramDomain3 (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ paramDomain3 ↔ 0 < θ 1 ∧ 0 < θ 2 := by rfl
@[simp] theorem mem_paramDomain2 (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ paramDomain2 ↔ 0 < θ 0 ∧ 0 < θ 1 := by rfl
@[simp] theorem mem_paramDomain3Prod (θ : ℝ × ℝ × ℝ) :
    θ ∈ paramDomain3Prod ↔ 0 < θ.2.1 ∧ 0 < θ.2.2 := by rfl
@[simp] theorem mem_paramDomain2Prod (θ : ℝ × ℝ) :
    θ ∈ paramDomain2Prod ↔ 0 < θ.1 ∧ 0 < θ.2 := by rfl

theorem isOpen_paramDomain3 : IsOpen paramDomain3 :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)
theorem measurableSet_paramDomain3 : MeasurableSet paramDomain3 := isOpen_paramDomain3.measurableSet
theorem isOpen_paramDomain2 : IsOpen paramDomain2 :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
theorem measurableSet_paramDomain2 : MeasurableSet paramDomain2 := isOpen_paramDomain2.measurableSet
theorem isOpen_paramDomain3Prod : IsOpen paramDomain3Prod :=
  (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
theorem measurableSet_paramDomain3Prod : MeasurableSet paramDomain3Prod :=
  isOpen_paramDomain3Prod.measurableSet
theorem isOpen_paramDomain2Prod : IsOpen paramDomain2Prod :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
theorem measurableSet_paramDomain2Prod : MeasurableSet paramDomain2Prod :=
  isOpen_paramDomain2Prod.measurableSet

theorem preimage_euclideanFinThreeProdEquiv_paramDomain3Prod :
    Asymptotics.euclideanFinThreeProdEquiv ⁻¹' paramDomain3Prod = paramDomain3 := by
  ext θ; simp [mem_paramDomain3, mem_paramDomain3Prod]

theorem preimage_euclideanFinTwoProdEquiv_paramDomain2Prod :
    Asymptotics.euclideanFinTwoProdEquiv ⁻¹' paramDomain2Prod = paramDomain2 := by
  ext θ; simp [mem_paramDomain2, mem_paramDomain2Prod]

private def euclidean3ProdCLE : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ where
  toFun θ := (θ 0, θ 1, θ 2)
  invFun p := WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  left_inv θ := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isAddHaarMeasure_volume_prod3 :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) := by
  have heq : (Asymptotics.euclideanFinThreeProdEquiv :
        EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ) = euclidean3ProdCLE :=
    funext fun θ ↦ Asymptotics.euclideanFinThreeProdEquiv_apply θ
  rw [← Asymptotics.volume_preserving_euclideanFinThreeProdEquiv.map_eq, heq]
  exact Measure.MapLinearEquiv.isAddHaarMeasure (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    euclidean3ProdCLE.toLinearEquiv

theorem gamma_bijOn_paramDomain3Prod :
    Set.BijOn gamma paramDomain3Prod paramDomain3Prod := by
  refine ⟨fun _ ⟨h₁, h₂⟩ ↦ gamma_pos h₁ h₂, ?_, ?_⟩
  · intro x hx y hy hxy
    have h := congrArg gammaInv hxy
    rwa [gammaInv_gamma hx.1 hx.2, gammaInv_gamma hy.1 hy.2] at h
  · intro y hy; exact ⟨gammaInv y, gammaInv_pos hy.1 hy.2, gamma_gammaInv hy.1 hy.2⟩

theorem gamma_image_paramDomain3Prod :
    gamma '' paramDomain3Prod = paramDomain3Prod :=
  gamma_bijOn_paramDomain3Prod.image_eq

private lemma setIntegral_euclidean3_eq_prod (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ θ in paramDomain3, f (θ 0, θ 1, θ 2) = ∫ θ in paramDomain3Prod, f θ := by
  have hmp := Asymptotics.volume_preserving_euclideanFinThreeProdEquiv
  have hme := Asymptotics.euclideanFinThreeProdEquiv.measurableEmbedding
  have hcongr : ∫ θ in paramDomain3, f (θ 0, θ 1, θ 2) =
      ∫ θ in paramDomain3, f (Asymptotics.euclideanFinThreeProdEquiv θ) :=
    setIntegral_congr_fun measurableSet_paramDomain3 fun θ _ ↦ by
      rw [Asymptotics.euclideanFinThreeProdEquiv_apply]
  rw [hcongr, ← preimage_euclideanFinThreeProdEquiv_paramDomain3Prod]
  symm; rw [← hmp.map_eq]; exact hme.setIntegral_map f paramDomain3Prod

private lemma setIntegral_euclidean2_eq_prod (f : ℝ × ℝ → ℝ) :
    ∫ θ in paramDomain2, f (θ 0, θ 1) = ∫ θ in paramDomain2Prod, f θ := by
  have hmp := Asymptotics.volume_preserving_euclideanFinTwoProdEquiv
  have hme := Asymptotics.euclideanFinTwoProdEquiv.measurableEmbedding
  have hcongr : ∫ θ in paramDomain2, f (θ 0, θ 1) =
      ∫ θ in paramDomain2, f (Asymptotics.euclideanFinTwoProdEquiv θ) :=
    setIntegral_congr_fun measurableSet_paramDomain2 fun θ _ ↦ by
      rw [Asymptotics.euclideanFinTwoProdEquiv_apply]
  rw [hcongr, ← preimage_euclideanFinTwoProdEquiv_paramDomain2Prod]
  symm; rw [← hmp.map_eq]; exact hme.setIntegral_map f paramDomain2Prod

/-- Observational marginal likelihood
$f(\mathcal{D}_{\mathrm{obs}} \mid S) = \int_\Theta f(\mathcal{D}_{\mathrm{obs}} \mid S, \theta)
\pi(\theta \mid S)\, d\theta$, integrated over `paramDomain3` for `S1, S2` and `paramDomain2` for
`S3`. -/
def obsMarginalLik (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : CausalStructure → ℝ
  | .S1 => ∫ θ in paramDomain3,
      (∏ i ∈ Finset.range n, obsDensity .S1 (θ 0) (θ 1) (θ 2) (x i)) * prior12 .S1 (θ 0, θ 1, θ 2)
  | .S2 => ∫ θ in paramDomain3,
      (∏ i ∈ Finset.range n, obsDensity .S2 (θ 0) (θ 1) (θ 2) (x i)) * prior12 .S2 (θ 0, θ 1, θ 2)
  | .S3 => ∫ θ in paramDomain2,
      (∏ i ∈ Finset.range n, obsDensity .S3 0 (θ 0) (θ 1) (x i)) * prior3 (θ 0, θ 1)

section MarginalAndPosterior

variable (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
  (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)

/-- Definitional unfolding of `obsMarginalLik`. -/
theorem obsMarginalLik_def (S : CausalStructure) :
    obsMarginalLik prior12 prior3 x n S = match S with
      | .S1 => ∫ θ in paramDomain3,
          (∏ i ∈ Finset.range n, obsDensity .S1 (θ 0) (θ 1) (θ 2) (x i)) *
            prior12 .S1 (θ 0, θ 1, θ 2)
      | .S2 => ∫ θ in paramDomain3,
          (∏ i ∈ Finset.range n, obsDensity .S2 (θ 0) (θ 1) (θ 2) (x i)) *
            prior12 .S2 (θ 0, θ 1, θ 2)
      | .S3 => ∫ θ in paramDomain2,
          (∏ i ∈ Finset.range n, obsDensity .S3 0 (θ 0) (θ 1) (x i)) *
            prior3 (θ 0, θ 1) := by cases S <;> rfl

theorem obsMarginalLik_S1_def : obsMarginalLik prior12 prior3 x n .S1 =
    ∫ θ in paramDomain3, (∏ i ∈ Finset.range n, obsDensity .S1 (θ 0) (θ 1) (θ 2) (x i)) *
      prior12 .S1 (θ 0, θ 1, θ 2) := by rfl
theorem obsMarginalLik_S2_def : obsMarginalLik prior12 prior3 x n .S2 =
    ∫ θ in paramDomain3, (∏ i ∈ Finset.range n, obsDensity .S2 (θ 0) (θ 1) (θ 2) (x i)) *
      prior12 .S2 (θ 0, θ 1, θ 2) := by rfl
theorem obsMarginalLik_S3_def : obsMarginalLik prior12 prior3 x n .S3 =
    ∫ θ in paramDomain2, (∏ i ∈ Finset.range n, obsDensity .S3 0 (θ 0) (θ 1) (x i)) *
      prior3 (θ 0, θ 1) := by rfl

theorem obsMarginalLik_S1_eq_exp : obsMarginalLik prior12 prior3 x n .S1 =
    ∫ θ in paramDomain3,
      Real.exp (obsLogLik .S1 (θ 0) (θ 1) (θ 2) x n) * prior12 .S1 (θ 0, θ 1, θ 2) := by
  rw [obsMarginalLik_S1_def]
  exact setIntegral_congr_fun measurableSet_paramDomain3 fun θ hθ ↦ by
    rw [exp_obsLogLik_eq_prod .S1 (θ 0) hθ.1 hθ.2 x n]

theorem obsMarginalLik_S2_eq_exp : obsMarginalLik prior12 prior3 x n .S2 =
    ∫ θ in paramDomain3,
      Real.exp (obsLogLik .S2 (θ 0) (θ 1) (θ 2) x n) * prior12 .S2 (θ 0, θ 1, θ 2) := by
  rw [obsMarginalLik_S2_def]
  exact setIntegral_congr_fun measurableSet_paramDomain3 fun θ hθ ↦ by
    rw [exp_obsLogLik_eq_prod .S2 (θ 0) hθ.1 hθ.2 x n]

theorem obsMarginalLik_S3_eq_exp : obsMarginalLik prior12 prior3 x n .S3 =
    ∫ θ in paramDomain2,
      Real.exp (obsLogLik .S3 0 (θ 0) (θ 1) x n) * prior3 (θ 0, θ 1) := by
  rw [obsMarginalLik_S3_def]
  exact setIntegral_congr_fun measurableSet_paramDomain2 fun θ hθ ↦ by
    rw [exp_obsLogLik_eq_prod .S3 0 hθ.1 hθ.2 x n]

theorem obsMarginalLik_S1_eq_prod : obsMarginalLik prior12 prior3 x n .S1 =
    ∫ θ in paramDomain3Prod,
      (∏ i ∈ Finset.range n, obsDensity .S1 θ.1 θ.2.1 θ.2.2 (x i)) * prior12 .S1 θ := by
  rw [obsMarginalLik_S1_def]
  exact setIntegral_euclidean3_eq_prod
    (fun θ ↦ (∏ i ∈ Finset.range n, obsDensity .S1 θ.1 θ.2.1 θ.2.2 (x i)) * prior12 .S1 θ)

theorem obsMarginalLik_S2_eq_prod : obsMarginalLik prior12 prior3 x n .S2 =
    ∫ θ in paramDomain3Prod,
      (∏ i ∈ Finset.range n, obsDensity .S2 θ.1 θ.2.1 θ.2.2 (x i)) * prior12 .S2 θ := by
  rw [obsMarginalLik_S2_def]
  exact setIntegral_euclidean3_eq_prod
    (fun θ ↦ (∏ i ∈ Finset.range n, obsDensity .S2 θ.1 θ.2.1 θ.2.2 (x i)) * prior12 .S2 θ)

theorem obsMarginalLik_S3_eq_prod : obsMarginalLik prior12 prior3 x n .S3 =
    ∫ θ in paramDomain2Prod,
      (∏ i ∈ Finset.range n, obsDensity .S3 0 θ.1 θ.2 (x i)) * prior3 θ := by
  rw [obsMarginalLik_S3_def]
  exact setIntegral_euclidean2_eq_prod
    (fun θ ↦ (∏ i ∈ Finset.range n, obsDensity .S3 0 θ.1 θ.2 (x i)) * prior3 θ)

/-- Change-of-variables push-forward identity for the observational marginal likelihood under `S2`:
pulling back along `gamma` expresses `obsMarginalLik ... .S2` with the `S1` likelihood weighted by
the push-forward prior `gammaJacDet θ * prior12 .S2 (gamma θ)`. -/
theorem obsMarginalLik_S2_eq_pushforward :
    obsMarginalLik prior12 prior3 x n .S2 =
      ∫ θ in paramDomain3Prod,
        (∏ i ∈ Finset.range n, obsDensity .S1 θ.1 θ.2.1 θ.2.2 (x i)) *
          (gammaJacDet θ * prior12 .S2 (gamma θ)) := by
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) :=
    isAddHaarMeasure_volume_prod3
  conv_lhs =>
    rw [obsMarginalLik_S2_eq_prod, ← gamma_image_paramDomain3Prod,
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        measurableSet_paramDomain3Prod
        (fun θ hθ ↦ (hasFDerivAt_gamma θ (by positivity [hθ.1, hθ.2])).hasFDerivWithinAt)
        gamma_bijOn_paramDomain3Prod.injOn]
  refine setIntegral_congr_fun measurableSet_paramDomain3Prod fun θ hθ ↦ ?_
  have hv : θ.1 ^ 2 * θ.2.2 + θ.2.1 ≠ 0 := by positivity [hθ.1, hθ.2]
  have hdet : |(gammaFDeriv θ).det| = gammaJacDet θ := by
    rw [det_gammaFDeriv θ hv, abs_of_pos (gammaJacDet_pos hθ.1 hθ.2)]
  rw [smul_eq_mul, hdet]
  have hprod : ∏ i ∈ Finset.range n, obsDensity .S2 (gamma θ).1 (gamma θ).2.1 (gamma θ).2.2 (x i) =
      ∏ i ∈ Finset.range n, obsDensity .S1 θ.1 θ.2.1 θ.2.2 (x i) :=
    Finset.prod_congr rfl fun i _ ↦ obsDensity_S2_gamma hθ.1 hθ.2 (x i)
  rw [hprod]; ring

end MarginalAndPosterior

/-- Mixed observational-plus-interventional marginal likelihood
$f(\mathcal{D}_{\mathrm{mix}} \mid S) = \int_\Theta f(\mathcal{D}_{\mathrm{obs}} \mid S, \theta)
f(\mathcal{D}_{\mathrm{int}} \mid S, \theta) \pi(\theta \mid S)\, d\theta$. -/
def mixMarginalLik (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    CausalStructure → ℝ
  | .S1 => ∫ θ in paramDomain3,
      (∏ i ∈ Finset.range n, obsDensity .S1 (θ 0) (θ 1) (θ 2) (x i)) *
        (∏ j ∈ Finset.range m, intervDensity .S1 (θ 0) (θ 1) y (y₁ j)) *
        prior12 .S1 (θ 0, θ 1, θ 2)
  | .S2 => ∫ θ in paramDomain3,
      (∏ i ∈ Finset.range n, obsDensity .S2 (θ 0) (θ 1) (θ 2) (x i)) *
        (∏ j ∈ Finset.range m, intervDensity .S2 (θ 0) (θ 1) y (y₁ j)) *
        prior12 .S2 (θ 0, θ 1, θ 2)
  | .S3 => ∫ θ in paramDomain2,
      (∏ i ∈ Finset.range n, obsDensity .S3 0 (θ 0) (θ 1) (x i)) *
        (∏ j ∈ Finset.range m, intervDensity .S3 0 (θ 0) y (y₁ j)) *
        prior3 (θ 0, θ 1)

section MixMarginal

variable (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
  (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)

/-- Definitional unfolding of `mixMarginalLik`. -/
theorem mixMarginalLik_def (S : CausalStructure) :
    mixMarginalLik prior12 prior3 x n y₁ y m S = match S with
      | .S1 => ∫ θ in paramDomain3,
          (∏ i ∈ Finset.range n, obsDensity .S1 (θ 0) (θ 1) (θ 2) (x i)) *
            (∏ j ∈ Finset.range m, intervDensity .S1 (θ 0) (θ 1) y (y₁ j)) *
            prior12 .S1 (θ 0, θ 1, θ 2)
      | .S2 => ∫ θ in paramDomain3,
          (∏ i ∈ Finset.range n, obsDensity .S2 (θ 0) (θ 1) (θ 2) (x i)) *
            (∏ j ∈ Finset.range m, intervDensity .S2 (θ 0) (θ 1) y (y₁ j)) *
            prior12 .S2 (θ 0, θ 1, θ 2)
      | .S3 => ∫ θ in paramDomain2,
          (∏ i ∈ Finset.range n, obsDensity .S3 0 (θ 0) (θ 1) (x i)) *
            (∏ j ∈ Finset.range m, intervDensity .S3 0 (θ 0) y (y₁ j)) *
            prior3 (θ 0, θ 1) := by cases S <;> rfl

theorem mixMarginalLik_S1_def : mixMarginalLik prior12 prior3 x n y₁ y m .S1 =
    ∫ θ in paramDomain3, (∏ i ∈ Finset.range n, obsDensity .S1 (θ 0) (θ 1) (θ 2) (x i)) *
      (∏ j ∈ Finset.range m, intervDensity .S1 (θ 0) (θ 1) y (y₁ j)) *
      prior12 .S1 (θ 0, θ 1, θ 2) := by rfl
theorem mixMarginalLik_S2_def : mixMarginalLik prior12 prior3 x n y₁ y m .S2 =
    ∫ θ in paramDomain3, (∏ i ∈ Finset.range n, obsDensity .S2 (θ 0) (θ 1) (θ 2) (x i)) *
      (∏ j ∈ Finset.range m, intervDensity .S2 (θ 0) (θ 1) y (y₁ j)) *
      prior12 .S2 (θ 0, θ 1, θ 2) := by rfl
theorem mixMarginalLik_S3_def : mixMarginalLik prior12 prior3 x n y₁ y m .S3 =
    ∫ θ in paramDomain2, (∏ i ∈ Finset.range n, obsDensity .S3 0 (θ 0) (θ 1) (x i)) *
      (∏ j ∈ Finset.range m, intervDensity .S3 0 (θ 0) y (y₁ j)) *
      prior3 (θ 0, θ 1) := by rfl

theorem mixMarginalLik_S1_eq_exp : mixMarginalLik prior12 prior3 x n y₁ y m .S1 =
    ∫ θ in paramDomain3, Real.exp (mixLogLik .S1 (θ 0) (θ 1) (θ 2) y x n y₁ m) *
      prior12 .S1 (θ 0, θ 1, θ 2) := by
  rw [mixMarginalLik_S1_def]
  exact setIntegral_congr_fun measurableSet_paramDomain3 fun θ hθ ↦ by
    rw [exp_mixLogLik_eq_prod .S1 (θ 0) hθ.1 hθ.2 y x n y₁ m]

theorem mixMarginalLik_S2_eq_exp : mixMarginalLik prior12 prior3 x n y₁ y m .S2 =
    ∫ θ in paramDomain3, Real.exp (mixLogLik .S2 (θ 0) (θ 1) (θ 2) y x n y₁ m) *
      prior12 .S2 (θ 0, θ 1, θ 2) := by
  rw [mixMarginalLik_S2_def]
  exact setIntegral_congr_fun measurableSet_paramDomain3 fun θ hθ ↦ by
    rw [exp_mixLogLik_eq_prod .S2 (θ 0) hθ.1 hθ.2 y x n y₁ m]

theorem mixMarginalLik_S3_eq_exp : mixMarginalLik prior12 prior3 x n y₁ y m .S3 =
    ∫ θ in paramDomain2,
      Real.exp (mixLogLik .S3 0 (θ 0) (θ 1) y x n y₁ m) * prior3 (θ 0, θ 1) := by
  rw [mixMarginalLik_S3_def]
  exact setIntegral_congr_fun measurableSet_paramDomain2 fun θ hθ ↦ by
    rw [exp_mixLogLik_eq_prod .S3 0 hθ.1 hθ.2 y x n y₁ m]

theorem mixMarginalLik_S1_eq_prod : mixMarginalLik prior12 prior3 x n y₁ y m .S1 =
    ∫ θ in paramDomain3Prod,
      (∏ i ∈ Finset.range n, obsDensity .S1 θ.1 θ.2.1 θ.2.2 (x i)) *
        (∏ j ∈ Finset.range m, intervDensity .S1 θ.1 θ.2.1 y (y₁ j)) * prior12 .S1 θ := by
  rw [mixMarginalLik_S1_def]
  exact setIntegral_euclidean3_eq_prod
    (fun θ ↦ (∏ i ∈ Finset.range n, obsDensity .S1 θ.1 θ.2.1 θ.2.2 (x i)) *
      (∏ j ∈ Finset.range m, intervDensity .S1 θ.1 θ.2.1 y (y₁ j)) * prior12 .S1 θ)

theorem mixMarginalLik_S2_eq_prod : mixMarginalLik prior12 prior3 x n y₁ y m .S2 =
    ∫ θ in paramDomain3Prod,
      (∏ i ∈ Finset.range n, obsDensity .S2 θ.1 θ.2.1 θ.2.2 (x i)) *
        (∏ j ∈ Finset.range m, intervDensity .S2 θ.1 θ.2.1 y (y₁ j)) * prior12 .S2 θ := by
  rw [mixMarginalLik_S2_def]
  exact setIntegral_euclidean3_eq_prod
    (fun θ ↦ (∏ i ∈ Finset.range n, obsDensity .S2 θ.1 θ.2.1 θ.2.2 (x i)) *
      (∏ j ∈ Finset.range m, intervDensity .S2 θ.1 θ.2.1 y (y₁ j)) * prior12 .S2 θ)

theorem mixMarginalLik_S3_eq_prod : mixMarginalLik prior12 prior3 x n y₁ y m .S3 =
    ∫ θ in paramDomain2Prod,
      (∏ i ∈ Finset.range n, obsDensity .S3 0 θ.1 θ.2 (x i)) *
        (∏ j ∈ Finset.range m, intervDensity .S3 0 θ.1 y (y₁ j)) * prior3 θ := by
  rw [mixMarginalLik_S3_def]
  exact setIntegral_euclidean2_eq_prod
    (fun θ ↦ (∏ i ∈ Finset.range n, obsDensity .S3 0 θ.1 θ.2 (x i)) *
      (∏ j ∈ Finset.range m, intervDensity .S3 0 θ.1 y (y₁ j)) * prior3 θ)

end MixMarginal

/-- Observational posterior probability $\pi(S \mid \mathcal{D}_{\mathrm{obs}})$ under the uniform
model prior $\pi(S) = 1/3$ over $\{S^1, S^2, S^3\}$. -/
def obsPosterior (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (S : CausalStructure) : ℝ :=
  obsMarginalLik prior12 prior3 x n S /
    (obsMarginalLik prior12 prior3 x n .S1 +
      obsMarginalLik prior12 prior3 x n .S2 +
      obsMarginalLik prior12 prior3 x n .S3)

/-- Mixed-data posterior probability $\pi(S \mid \mathcal{D}_{\mathrm{mix}})$ under the uniform
model prior $\pi(S) = 1/3$ over $\{S^1, S^2, S^3\}$. -/
def mixPosterior (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)
    (S : CausalStructure) : ℝ :=
  mixMarginalLik prior12 prior3 x n y₁ y m S /
    (mixMarginalLik prior12 prior3 x n y₁ y m .S1 +
      mixMarginalLik prior12 prior3 x n y₁ y m .S2 +
      mixMarginalLik prior12 prior3 x n y₁ y m .S3)

section PosteriorProps

variable (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
  (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)

theorem obsPosterior_def (S : CausalStructure) : obsPosterior prior12 prior3 x n S =
    obsMarginalLik prior12 prior3 x n S / (obsMarginalLik prior12 prior3 x n .S1 +
      obsMarginalLik prior12 prior3 x n .S2 + obsMarginalLik prior12 prior3 x n .S3) := by rfl
theorem mixPosterior_def (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) (S : CausalStructure) :
    mixPosterior prior12 prior3 x n y₁ y m S = mixMarginalLik prior12 prior3 x n y₁ y m S /
      (mixMarginalLik prior12 prior3 x n y₁ y m .S1 +
        mixMarginalLik prior12 prior3 x n y₁ y m .S2 +
        mixMarginalLik prior12 prior3 x n y₁ y m .S3) := by rfl

theorem obsPosterior_sum_eq_one
    (hden : obsMarginalLik prior12 prior3 x n .S1 + obsMarginalLik prior12 prior3 x n .S2 +
      obsMarginalLik prior12 prior3 x n .S3 ≠ 0) :
    ∑ S : CausalStructure, obsPosterior prior12 prior3 x n S = 1 := by
  rw [finset_sum_causalStructure]; simp only [obsPosterior_def]; field_simp [hden]

theorem mixPosterior_sum_eq_one (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)
    (hden : mixMarginalLik prior12 prior3 x n y₁ y m .S1 +
      mixMarginalLik prior12 prior3 x n y₁ y m .S2 +
      mixMarginalLik prior12 prior3 x n y₁ y m .S3 ≠ 0) :
    ∑ S : CausalStructure, mixPosterior prior12 prior3 x n y₁ y m S = 1 := by
  rw [finset_sum_causalStructure]; simp only [mixPosterior_def]; field_simp [hden]

theorem obsPosterior_S1_eq_inv (h1 : obsMarginalLik prior12 prior3 x n .S1 ≠ 0) :
    obsPosterior prior12 prior3 x n .S1 =
      (1 + obsMarginalLik prior12 prior3 x n .S2 / obsMarginalLik prior12 prior3 x n .S1 +
        obsMarginalLik prior12 prior3 x n .S3 / obsMarginalLik prior12 prior3 x n .S1)⁻¹ := by
  rw [obsPosterior_def]; field_simp [h1]

theorem mixPosterior_S1_eq_inv (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)
    (h1 : mixMarginalLik prior12 prior3 x n y₁ y m .S1 ≠ 0) :
    mixPosterior prior12 prior3 x n y₁ y m .S1 =
      (1 + mixMarginalLik prior12 prior3 x n y₁ y m .S2 /
          mixMarginalLik prior12 prior3 x n y₁ y m .S1 +
        mixMarginalLik prior12 prior3 x n y₁ y m .S3 /
          mixMarginalLik prior12 prior3 x n y₁ y m .S1)⁻¹ := by
  rw [mixPosterior_def]; field_simp [h1]

theorem mixPosterior_S2_eq_inv (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ)
    (h2 : mixMarginalLik prior12 prior3 x n y₁ y m .S2 ≠ 0) :
    mixPosterior prior12 prior3 x n y₁ y m .S2 =
      (1 + mixMarginalLik prior12 prior3 x n y₁ y m .S1 /
          mixMarginalLik prior12 prior3 x n y₁ y m .S2 +
        mixMarginalLik prior12 prior3 x n y₁ y m .S3 /
          mixMarginalLik prior12 prior3 x n y₁ y m .S2)⁻¹ := by
  rw [mixPosterior_def]; field_simp [h2]; ring

end PosteriorProps

end Papers.arxiv_2603_26460
