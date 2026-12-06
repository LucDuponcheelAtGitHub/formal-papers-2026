module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Keripale, Ponkrshnan Thiagarajan,
   Susanta Ghosh, "Bayesian 3D Steerable CNNs: Enabling Equivariance and Uncertainty
   Quantification Simultaneously", arXiv:2606.15479 (v1), https://arxiv.org/abs/2606.15479.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2606_15479.SteerableEquivariance
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Variational Inference, KL Divergence, and Uncertainty Decomposition

Formalizes Section 4.1 (Eqs. (6)–(10)) and Section 4.2 (Eq. (11) and Expected Calibration Error) of
*Bayesian 3D Steerable CNNs: Enabling Equivariance and Uncertainty Quantification
Simultaneously* (`arXiv:2606.15479v1`), together with an intended-domain instantiation on 3D
$\mathrm{O}(3)$-steerable isotropic kernels.

## Main declarations

- `Papers.arxiv_2606_15479.meanFieldGaussianPosterior` & `isotropicGaussianPrior`: mean-field
  Gaussian variational posterior $q(\mathbf{w} \mid \boldsymbol{\mu}, \boldsymbol{\rho}) =
  \prod_{b} \mathcal{N}(w_b; \mu_b, \mathrm{softplus}(\rho_b)^2)$ (Eq. (6)) and isotropic
  prior $p(\mathbf{w}) = \mathcal{N}(\mathbf{0}, \sigma_p^2 \mathbf{I})$.
- `Papers.arxiv_2606_15479.toReal_klDiv_meanFieldGaussianPosterior`: closed-form KL divergence
  $\mathrm{KL}[q \,\|\, p] = \frac{1}{2} \sum_b [2\log(\sigma_p / \sigma_b) - 1 +
  \sigma_b^2 / \sigma_p^2 + \mu_b^2 / \sigma_p^2]$ (Eq. (8)).
- `Papers.arxiv_2606_15479.reparameterization_map_eq_posterior`: reparameterization trick
  (Eq. (9)), proving that pushing forward $\mathcal{N}(\mathbf{0}, \mathbf{I})$
  under $\boldsymbol{\varepsilon} \mapsto \boldsymbol{\mu} + \boldsymbol{\varepsilon} \odot
  \boldsymbol{\sigma}$ recovers `meanFieldGaussianPosterior`.
- `Papers.arxiv_2606_15479.elboObjective` & `batchTrainLoss`: Evidence Lower Bound (Eq. (7))
  and per-batch training loss (Eq. (10)).
- `Papers.arxiv_2606_15479.aleatoricCovariance`, `epistemicCovariance`,
  `totalPredictiveCovariance`, and `aleatoric_add_epistemic_eq_total`: decomposition of total
  predictive covariance $\mathrm{diag}(\bar{p}) - \bar{p}\bar{p}^T$ into positive semidefinite
  aleatoric and epistemic components (Eq. (11)), with additive scalar traces
  `totalScalarUncertainty_eq_add`.
- `Papers.arxiv_2606_15479.expectedCalibrationError`: Expected Calibration Error (ECE) on binned
  predictions (Section 4.2) and `[0, 1]` bounds.
- `Papers.arxiv_2606_15479.radialVectorBasisKernel_isSteerable` &
  `bayesianIsotropicKernel_prob_steerable`: concrete 3D $\mathrm{O}(3)$-steerable instantiation
  showing joint satisfiability on a non-degenerate domain object.

## Source correspondence

- `main.tex:254-258` (Eq. (6)): `variationalStd`, `meanFieldGaussianPosterior`.
- `main.tex:263-279` (Eqs. (7)–(8)): `isotropicGaussianPrior`,
  `klDiv_meanFieldGaussianPosterior_ne_top`, `toReal_klDiv_meanFieldGaussianPosterior`,
  `elboObjective`.
- `main.tex:284-297` (Eqs. (9)–(10)): `reparameterizeWeights`,
  `reparameterization_map_eq_posterior`, `batchTrainLoss`, `elbo_eq_neg_batchTrainLoss_of_one`.
- `main.tex:304-311` (Eq. (11)): `aleatoricCovariance`, `epistemicCovariance`,
  `totalPredictiveCovariance`, `aleatoric_add_epistemic_eq_total`,
  `aleatoricCovariance_posSemidef`, `epistemicCovariance_posSemidef`,
  `totalScalarUncertainty_eq_add`.
- `main.tex:315-316` (Expected Calibration Error): `expectedCalibrationError`,
  `expectedCalibrationError_nonneg`, `expectedCalibrationError_le_one`.
-/

public section

namespace Papers.arxiv_2606_15479

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal Matrix

/-! ### Mean-Field Gaussian Variational Posterior, KL Divergence, and Reparameterization -/

section VariationalInference

/-- Standard deviation $\sigma_b = \mathrm{softplus}(\rho_b) = \log(1 + e^{\rho_b}) > 0$
(`eq:posterior`). -/
@[expose]
noncomputable def variationalStd {B : Type*} (ρ : B → ℝ) (b : B) : ℝ :=
  Real.log (1 + Real.exp (ρ b))

theorem variationalStd_pos {B : Type*} (ρ : B → ℝ) (b : B) : 0 < variationalStd ρ b :=
  Real.log_pos (by linarith [Real.exp_pos (ρ b)])

/-- Nonnegative variance parameter $\sigma_b^2 \in \mathbb{R}_{\ge 0}$. -/
@[expose]
noncomputable def variationalVar {B : Type*} (ρ : B → ℝ) (b : B) : ℝ≥0 :=
  ⟨(variationalStd ρ b) ^ 2, sq_nonneg _⟩

theorem variationalVar_ne_zero {B : Type*} (ρ : B → ℝ) (b : B) : variationalVar ρ b ≠ 0 := by
  intro h
  have hval : (variationalStd ρ b) ^ 2 = 0 := congrArg NNReal.toReal h
  exact (variationalStd_pos ρ b).ne' (sq_eq_zero_iff.mp hval)

/-- Nonnegative prior variance $\sigma_p^2 \in \mathbb{R}_{\ge 0}$. -/
@[expose]
def priorVar (σp : ℝ) : ℝ≥0 :=
  ⟨σp ^ 2, sq_nonneg σp⟩

theorem priorVar_ne_zero {σp : ℝ} (hσp : 0 < σp) : priorVar σp ≠ 0 := by
  intro h
  have hval : σp ^ 2 = 0 := congrArg NNReal.toReal h
  exact hσp.ne' (sq_eq_zero_iff.mp hval)

variable {B : Type*} [Fintype B]

/-- Mean-field Gaussian variational posterior (`eq:posterior`):
$q(\mathbf{w} \mid \boldsymbol{\mu}, \boldsymbol{\rho}) =
\prod_{b \in B} \mathcal{N}(w_b;\, \mu_b,\, \sigma_b^2)$. -/
@[expose]
noncomputable def meanFieldGaussianPosterior (μ ρ : B → ℝ) : Measure (B → ℝ) :=
  Measure.pi fun b ↦ gaussianReal (μ b) (variationalVar ρ b)

instance instIsProbabilityMeasurePosterior (μ ρ : B → ℝ) :
    IsProbabilityMeasure (meanFieldGaussianPosterior μ ρ) :=
  Measure.pi.instIsProbabilityMeasure fun b ↦ gaussianReal (μ b) (variationalVar ρ b)

/-- Isotropic zero-mean Gaussian prior $p(\mathbf{w}) = \mathcal{N}(\mathbf{0}, \sigma_p^2
\mathbf{I})$ (`main.tex:268`). -/
@[expose]
noncomputable def isotropicGaussianPrior (σp : ℝ) : Measure (B → ℝ) :=
  Measure.pi fun _ : B ↦ gaussianReal 0 (priorVar σp)

/-- Finiteness of $\mathrm{KL}[q(\mathbf{w} \mid \boldsymbol{\mu}, \boldsymbol{\rho}) \,\|\,
p(\mathbf{w})]$ whenever $\sigma_p > 0$. -/
theorem klDiv_meanFieldGaussianPosterior_ne_top (μ ρ : B → ℝ) {σp : ℝ} (hσp : 0 < σp) :
    klDiv (meanFieldGaussianPosterior μ ρ) (isotropicGaussianPrior σp) ≠ ∞ :=
  klDiv_pi_gaussianReal_ne_top μ (fun _ ↦ 0) (variationalVar_ne_zero ρ)
    (fun _ ↦ priorVar_ne_zero hσp)

/-- **Closed-form KL divergence** (`eq:kl`, `main.tex:270-279`):
$$\mathrm{KL}[q(\mathbf{w} \mid \boldsymbol{\mu}, \boldsymbol{\rho}) \,\|\, p(\mathbf{w})]
= \frac{1}{2} \sum_{b \in B} \left(2 \log \frac{\sigma_p}{\sigma_b} - 1 +
\frac{\sigma_b^2}{\sigma_p^2} + \frac{\mu_b^2}{\sigma_p^2}\right)$$
for $\sigma_p > 0$ and $\sigma_b = \mathrm{softplus}(\rho_b)$. -/
theorem toReal_klDiv_meanFieldGaussianPosterior (μ ρ : B → ℝ) {σp : ℝ} (hσp : 0 < σp) :
    (klDiv (meanFieldGaussianPosterior μ ρ) (isotropicGaussianPrior σp)).toReal =
      (1 / 2 : ℝ) * ∑ b : B,
        (2 * Real.log (σp / variationalStd ρ b) - 1 +
          (variationalStd ρ b) ^ 2 / σp ^ 2 + (μ b) ^ 2 / σp ^ 2) := by
  rw [meanFieldGaussianPosterior, isotropicGaussianPrior,
    toReal_klDiv_pi_gaussianReal μ (fun _ ↦ 0) (variationalVar_ne_zero ρ)
      (fun _ ↦ priorVar_ne_zero hσp)]
  congr 1
  · norm_num
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : ((priorVar σp : ℝ≥0) : ℝ) = σp ^ 2 := rfl
    have h2 : ((variationalVar ρ b : ℝ≥0) : ℝ) = (variationalStd ρ b) ^ 2 := rfl
    have hlog : Real.log (σp ^ 2 / (variationalStd ρ b) ^ 2) =
        2 * Real.log (σp / variationalStd ρ b) := by
      rw [← div_pow, Real.log_pow]
      norm_num
    rw [h1, h2, sub_zero, hlog]
    ring

/-- Reparameterization map $\mathbf{w}(\boldsymbol{\varepsilon}) = \boldsymbol{\mu} +
\boldsymbol{\varepsilon} \odot \boldsymbol{\sigma}$ (`eq:reparametrization`). -/
@[expose]
noncomputable def reparameterizeWeights (μ ρ ε : B → ℝ) : B → ℝ :=
  fun b ↦ μ b + ε b * variationalStd ρ b

/-- **Reparameterization trick** (`eq:reparametrization`, `main.tex:284-286`): pushing forward the
standard normal product measure $\mathcal{N}(\mathbf{0}, \mathbf{I})$ along
$\boldsymbol{\varepsilon} \mapsto \boldsymbol{\mu} + \boldsymbol{\varepsilon} \odot
\boldsymbol{\sigma}$ yields the exact variational posterior
`meanFieldGaussianPosterior μ ρ`. -/
theorem reparameterization_map_eq_posterior (μ ρ : B → ℝ) :
    (Measure.pi fun _ : B ↦ gaussianReal 0 1).map (reparameterizeWeights μ ρ) =
      meanFieldGaussianPosterior μ ρ := by
  have hmeas : ∀ b : B, Measurable (fun x : ℝ ↦ μ b + x * variationalStd ρ b) :=
    fun b ↦ by fun_prop
  have hpi :
      (Measure.pi fun _ : B ↦ gaussianReal 0 1).map
          (fun ε : B → ℝ ↦ fun b ↦ μ b + ε b * variationalStd ρ b) =
        Measure.pi fun b ↦ (gaussianReal 0 1).map (fun x : ℝ ↦ μ b + x * variationalStd ρ b) :=
    Measure.pi_map_pi fun b ↦ (hmeas b).aemeasurable
  change (Measure.pi fun _ : B ↦ gaussianReal 0 1).map
      (fun ε : B → ℝ ↦ fun b ↦ μ b + ε b * variationalStd ρ b) = _
  rw [hpi, meanFieldGaussianPosterior]
  refine congrArg Measure.pi (funext fun b ↦ ?_)
  have hlin : (fun x : ℝ ↦ μ b + x * variationalStd ρ b) =
      (fun x : ℝ ↦ μ b + variationalStd ρ b * x) :=
    funext fun x ↦ by ring
  rw [hlin, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp only [mul_zero, add_zero, mul_one]
  rfl

/-- Evidence Lower Bound (`eq:elbo`):
$\mathcal{L}_{\mathrm{ELBO}}(\boldsymbol{\theta}) =
\mathbb{E}_{q(\mathbf{w} \mid \boldsymbol{\theta})}[\log p(\mathcal{D} \mid \mathbf{w})] -
\mathrm{KL}[q(\mathbf{w} \mid \boldsymbol{\theta}) \,\|\, p(\mathbf{w})]$. -/
@[expose]
noncomputable def elboObjective (logLik : (B → ℝ) → ℝ) (μ ρ : B → ℝ) (σp : ℝ) : ℝ :=
  (∫ w, logLik w ∂(meanFieldGaussianPosterior μ ρ)) -
    (klDiv (meanFieldGaussianPosterior μ ρ) (isotropicGaussianPrior σp)).toReal

/-- Per-batch training objective (`eq:loss`):
$\mathcal{L}_{\mathrm{train}} = \mathcal{L}_{\mathrm{CE}} + \beta \cdot
\mathrm{KL}_{\mathrm{total}}$. -/
@[expose]
def batchTrainLoss (ceLoss klTotal β : ℝ) : ℝ :=
  ceLoss + β * klTotal

/-- When the log-likelihood expectation is estimated by $-\mathcal{L}_{\mathrm{CE}}$ and
$\beta = 1$, minimizing `batchTrainLoss` is identical to maximizing `elboObjective`. -/
theorem elbo_eq_neg_batchTrainLoss_of_one (expectedLogLik klTotal : ℝ) :
    expectedLogLik - klTotal = -batchTrainLoss (-expectedLogLik) klTotal 1 := by
  simp only [batchTrainLoss, one_mul]
  ring

end VariationalInference

/-! ### Predictive Uncertainty Decomposition and Expected Calibration Error -/

section UncertaintyQuantification

/-- Empirical mean predictive probability vector $\bar{p} = \frac{1}{|N|} \sum_{n \in N}
\hat{p}_n$ (`main.tex:301`). -/
@[expose]
noncomputable def meanPredictiveProb {N C : Type*} [Fintype N] (pHat : N → C → ℝ) (c : C) : ℝ :=
  (Fintype.card N : ℝ)⁻¹ * ∑ n : N, pHat n c

/-- Categorical covariance matrix $\mathrm{diag}(p) - p p^T$ of a probability vector $p$. -/
@[expose]
def categoricalCovMatrix {C : Type*} [DecidableEq C] (p : C → ℝ) : Matrix C C ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

/-- Aleatoric predictive covariance (`eq:uncertainty`):
$\Sigma_{\mathrm{ale}} = \frac{1}{|N|} \sum_{n \in N} (\mathrm{diag}(\hat{p}_n) - \hat{p}_n
\hat{p}_n^T)$. -/
@[expose]
noncomputable def aleatoricCovariance {N C : Type*} [Fintype N] [DecidableEq C]
    (pHat : N → C → ℝ) : Matrix C C ℝ :=
  (Fintype.card N : ℝ)⁻¹ • ∑ n : N, categoricalCovMatrix (pHat n)

/-- Epistemic predictive covariance (`eq:uncertainty`):
$\Sigma_{\mathrm{epi}} = \frac{1}{|N|} \sum_{n \in N} (\hat{p}_n - \bar{p})(\hat{p}_n -
\bar{p})^T$. -/
@[expose]
noncomputable def epistemicCovariance {N C : Type*} [Fintype N] (pHat : N → C → ℝ) :
    Matrix C C ℝ :=
  (Fintype.card N : ℝ)⁻¹ •
    ∑ n : N, Matrix.vecMulVec (pHat n - meanPredictiveProb pHat) (pHat n - meanPredictiveProb pHat)

/-- Total predictive categorical covariance $\mathrm{diag}(\bar{p}) - \bar{p}\bar{p}^T$. -/
@[expose]
noncomputable def totalPredictiveCovariance {N C : Type*} [Fintype N] [DecidableEq C]
    (pHat : N → C → ℝ) : Matrix C C ℝ :=
  categoricalCovMatrix (meanPredictiveProb pHat)

/-- **Law of total covariance decomposition** (`eq:uncertainty`, `main.tex:304-307`):
$\Sigma_{\mathrm{ale}} + \Sigma_{\mathrm{epi}} = \mathrm{diag}(\bar{p}) - \bar{p}\bar{p}^T$. -/
theorem aleatoric_add_epistemic_eq_total {N C : Type*} [Fintype N] [Nonempty N] [DecidableEq C]
    (pHat : N → C → ℝ) :
    aleatoricCovariance pHat + epistemicCovariance pHat = totalPredictiveCovariance pHat := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [aleatoricCovariance, epistemicCovariance, totalPredictiveCovariance,
    categoricalCovMatrix, meanPredictiveProb, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul]
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hterm : ∀ n : N,
      ((if i = j then pHat n i else 0) - pHat n i * pHat n j) +
        (pHat n i - (Fintype.card N : ℝ)⁻¹ * ∑ m : N, pHat m i) *
          (pHat n j - (Fintype.card N : ℝ)⁻¹ * ∑ m : N, pHat m j) =
      (if i = j then pHat n i else 0) -
        pHat n i * ((Fintype.card N : ℝ)⁻¹ * ∑ m : N, pHat m j) -
        ((Fintype.card N : ℝ)⁻¹ * ∑ m : N, pHat m i) * pHat n j +
        ((Fintype.card N : ℝ)⁻¹ * ∑ m : N, pHat m i) *
          ((Fintype.card N : ℝ)⁻¹ * ∑ m : N, pHat m j) := fun n ↦ by ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    field_simp [hcard]
    ring
  · simp only [hij, ↓reduceIte]
    field_simp [hcard]
    simp

/-- Each categorical covariance $\mathrm{diag}(p) - p p^T$ is positive semidefinite for any
simplex vector $p \in \Delta^{C-1}$. -/
theorem categoricalCovMatrix_posSemidef {C : Type*} [Fintype C] [DecidableEq C] {p : C → ℝ}
    (hpNonneg : ∀ c, 0 ≤ p c) (hpSum : ∑ c : C, p c = 1) :
    (categoricalCovMatrix p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, categoricalCovMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, mul_comm]
  · set m : ℝ := ∑ c : C, p c * v c
    have hquad : star v ⬝ᵥ (categoricalCovMatrix p).mulVec v =
        ∑ c : C, p c * (v c - m) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, categoricalCovMatrix, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.vecMulVec_apply, ite_mul, zero_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hcross : ∑ i : C, v i * ∑ j : C, p i * p j * v j = m ^ 2 := by
        calc
          ∑ i : C, v i * ∑ j : C, p i * p j * v j =
              ∑ i : C, (p i * v i) * ∑ j : C, p j * v j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = m ^ 2 := by
                rw [← Finset.sum_mul, sq]
      simp only [mul_sub, Finset.sum_sub_distrib, hcross]
      have hexpand : ∑ c : C, p c * (v c - m) ^ 2 =
          (∑ c : C, p c * v c ^ 2) - 2 * m * (∑ c : C, p c * v c) + m ^ 2 * ∑ c : C, p c := by
        have hterm : ∀ c : C,
            p c * (v c - m) ^ 2 = p c * v c ^ 2 - 2 * m * (p c * v c) + m ^ 2 * p c :=
          fun c ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      rw [hexpand, hpSum]
      dsimp only [m]
      have hsq : (∑ x : C, v x * (p x * v x)) = ∑ x : C, p x * v x ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsq]
      ring
    rw [hquad]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hpNonneg c) (sq_nonneg _)

/-- Aleatoric covariance $\Sigma_{\mathrm{ale}}$ is symmetric positive semidefinite. -/
theorem aleatoricCovariance_posSemidef {N C : Type*} [Fintype N] [Fintype C] [DecidableEq C]
    {pHat : N → C → ℝ}
    (hpNonneg : ∀ n c, 0 ≤ pHat n c) (hpSum : ∀ n, ∑ c : C, pHat n c = 1) :
    (aleatoricCovariance pHat).PosSemidef := by
  rw [aleatoricCovariance]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Matrix.posSemidef_sum Finset.univ fun n _ ↦ ?_
  exact categoricalCovMatrix_posSemidef (hpNonneg n) (hpSum n)

/-- Epistemic covariance $\Sigma_{\mathrm{epi}}$ is symmetric positive semidefinite. -/
theorem epistemicCovariance_posSemidef {N C : Type*} [Fintype N] [Finite C] (pHat : N → C → ℝ) :
    (epistemicCovariance pHat).PosSemidef := by
  rw [epistemicCovariance]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Matrix.posSemidef_sum Finset.univ fun n _ ↦ ?_
  exact Matrix.posSemidef_vecMulVec_self_star (pHat n - meanPredictiveProb pHat)

/-- Scalar aleatoric uncertainty $u_{\mathrm{ale}} = \mathrm{tr}(\Sigma_{\mathrm{ale}})$
(`main.tex:310`). -/
@[expose]
noncomputable def aleatoricScalarUncertainty {N C : Type*} [Fintype N] [Fintype C] [DecidableEq C]
    (pHat : N → C → ℝ) : ℝ :=
  Matrix.trace (aleatoricCovariance pHat)

/-- Scalar epistemic uncertainty $u_{\mathrm{epi}} = \mathrm{tr}(\Sigma_{\mathrm{epi}})$
(`main.tex:310`). -/
@[expose]
noncomputable def epistemicScalarUncertainty {N C : Type*} [Fintype N] [Fintype C]
    (pHat : N → C → ℝ) : ℝ :=
  Matrix.trace (epistemicCovariance pHat)

/-- Total scalar predictive uncertainty
$u_{\mathrm{total}} = \mathrm{tr}(\Sigma_{\mathrm{total}})$ (`main.tex:362`). -/
@[expose]
noncomputable def totalScalarUncertainty {N C : Type*} [Fintype N] [Fintype C] [DecidableEq C]
    (pHat : N → C → ℝ) : ℝ :=
  Matrix.trace (totalPredictiveCovariance pHat)

/-- Additivity of scalar uncertainty traces: $u_{\mathrm{total}} = u_{\mathrm{ale}} +
u_{\mathrm{epi}}$. -/
theorem totalScalarUncertainty_eq_add {N C : Type*} [Fintype N] [Nonempty N] [Fintype C]
    [DecidableEq C] (pHat : N → C → ℝ) :
    totalScalarUncertainty pHat =
      aleatoricScalarUncertainty pHat + epistemicScalarUncertainty pHat := by
  rw [totalScalarUncertainty, ← aleatoric_add_epistemic_eq_total, Matrix.trace_add,
    aleatoricScalarUncertainty, epistemicScalarUncertainty]

/-- Nonnegativity of scalar aleatoric and epistemic uncertainties. -/
theorem aleatoricScalarUncertainty_nonneg {N C : Type*} [Fintype N] [Fintype C] [DecidableEq C]
    {pHat : N → C → ℝ}
    (hpNonneg : ∀ n c, 0 ≤ pHat n c) (hpSum : ∀ n, ∑ c : C, pHat n c = 1) :
    0 ≤ aleatoricScalarUncertainty pHat :=
  (aleatoricCovariance_posSemidef hpNonneg hpSum).trace_nonneg

theorem epistemicScalarUncertainty_nonneg {N C : Type*} [Fintype N] [Fintype C]
    (pHat : N → C → ℝ) :
    0 ≤ epistemicScalarUncertainty pHat :=
  (epistemicCovariance_posSemidef pHat).trace_nonneg

/-- Expected Calibration Error (`main.tex:315`):
$\mathrm{ECE} = \sum_{m \in M} \frac{|B_m|}{n} |\mathrm{acc}(B_m) - \mathrm{conf}(B_m)|$. -/
@[expose]
noncomputable def expectedCalibrationError {M : Type*} [Fintype M] (n : ℕ)
    (binCount : M → ℕ) (binAcc binConf : M → ℝ) : ℝ :=
  ∑ m : M, ((binCount m : ℝ) / (n : ℝ)) * |binAcc m - binConf m|

theorem expectedCalibrationError_nonneg {M : Type*} [Fintype M] (n : ℕ)
    (binCount : M → ℕ) (binAcc binConf : M → ℝ) :
    0 ≤ expectedCalibrationError n binCount binAcc binConf := by
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (abs_nonneg _)
  positivity

theorem expectedCalibrationError_le_one {M : Type*} [Fintype M] {n : ℕ} (hn : 0 < n)
    (binCount : M → ℕ) (binAcc binConf : M → ℝ)
    (hPart : ∑ m : M, binCount m = n)
    (hAcc : ∀ m, binAcc m ∈ Set.Icc (0 : ℝ) 1)
    (hConf : ∀ m, binConf m ∈ Set.Icc (0 : ℝ) 1) :
    expectedCalibrationError n binCount binAcc binConf ≤ 1 := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    expectedCalibrationError n binCount binAcc binConf ≤
        ∑ m : M, ((binCount m : ℝ) / (n : ℝ)) * 1 := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [abs_le]
          constructor <;> linarith [(hAcc m).1, (hAcc m).2, (hConf m).1, (hConf m).2]
    _ = 1 := by
          simp only [mul_one, ← Finset.sum_div]
          have hsum : (∑ m : M, (binCount m : ℝ)) = (n : ℝ) := by
            exact_mod_cast hPart
          rw [hsum, div_self hnPos.ne']

end UncertaintyQuantification

/-! ### Intended-Domain Instantiation: 3D O(3)-Steerable Isotropic Kernel Basis -/

section ConcreteInstantiation

/-- A radial scalar basis function $\phi(\|x\|_2^2)\, I_3$ on $\mathbb{R}^3$ transforming in the
3D vector representation $\rho : \mathrm{O}(3) \to \mathrm{GL}_3(\mathbb{R})$ satisfies the
steerability constraint (`eq:kernel_constraint`), and any Bayesian posterior over radial basis
coefficients yields $\mathrm{O}(3)$-steerable kernels with probability $1$. -/
@[expose]
noncomputable def radialVectorBasisKernel {B : Type*} (ϕ : B → ℝ → ℝ) (b : B)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ϕ b (‖x‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem radialVectorBasisKernel_isSteerable {G : Type*} [Group G]
    [MulAction G (EuclideanSpace ℝ (Fin 3))]
    (hNorm : ∀ (g : G) (x : EuclideanSpace ℝ (Fin 3)), ‖g • x‖ = ‖x‖)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {B : Type*} (ϕ : B → ℝ → ℝ) (b : B) :
    IsSteerableKernel ρ ρ (radialVectorBasisKernel ϕ b) := by
  intro g x
  simp only [radialVectorBasisKernel, hNorm g x, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
  congr 1
  have hinv : (ρ g).val * (ρ g⁻¹).val = 1 := by
    rw [map_inv]
    exact Units.mul_inv (ρ g)
  exact hinv.symm

theorem bayesianIsotropicKernel_prob_steerable {G : Type*} [Group G]
    [MulAction G (EuclideanSpace ℝ (Fin 3))]
    (hNorm : ∀ (g : G) (x : EuclideanSpace ℝ (Fin 3)), ‖g • x‖ = ‖x‖)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {B : Type*} [Fintype B] (ϕ : B → ℝ → ℝ) (μ ρVar : B → ℝ) :
    (meanFieldGaussianPosterior μ ρVar)
      {w : B → ℝ | IsSteerableKernel ρ ρ (steerableBasisKernel (radialVectorBasisKernel ϕ) w)} =
        1 :=
  prop_equivariance_prob ρ ρ (radialVectorBasisKernel_isSteerable hNorm ρ ϕ)
    (meanFieldGaussianPosterior μ ρVar)

end ConcreteInstantiation

end Papers.arxiv_2606_15479
