/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Storror Carter, "Parameterising
   Gaussian Graphical Models", arXiv:2609.00288 (v1), https://arxiv.org/abs/2609.00288v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.Gaussian
public import Papers.arxiv_2609_00288.VarianceInflation
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Distributions.Wishart.Agreement
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic

import PaperLib.Analysis.Matrix.LogDet
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.Wishart.Diagonal
import TauCeti.Probability.Distributions.Wishart.Inverse.Marginal
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments
import TauCeti.Probability.Distributions.Wishart.Moments

/-!
# Gaussian Graphical Model Equivalence, Log-Likelihoods, Global MLEs, and Sampling Laws

This module formalizes the Gaussian graphical model equivalence, affine scaling laws,
log-likelihood identities, global MLEs, and finite-sample Wishart / chi-squared / inverse-Wishart
distributional facts from Sections 1–4 of Jack Storror Carter, *Parameterising Gaussian Graphical
Models* (`arXiv:2609.00288v1`):

1. **GGM conditional independence and Markov equivalence**: zero-entry equivalences for `\Theta`,
   `\Delta`, and `K`, measure-theoretic `CondIndepFun` and `IsPairwiseMarkov` characterizations in
   terms of `\Delta` and `K` via `PaperLib.Probability.GraphicalModel.Gaussian`, and affine
   diagonal scaling of `multivariateGaussian`.
2. **Five log-likelihoods and exact equivalences**: `covLogLik`, `precLogLik`,
`diagPartCorrLogLik`, `varPartCorrLogLik`, and
   `varInvCorrLogLik`, together with the i.i.d. centered Gaussian density
   product identity `prod_multivariateGaussianPDFReal_zero_eq_exp_precLogLik`.
3. **Exact global MLEs**: `covLogLik Sigma S ≤ covLogLik S S` (iff `Sigma = S`) and
   `precLogLik Θ S ≤ precLogLik S⁻¹ S` (iff `Θ = S⁻¹`).
4. **Finite-sample Wishart, chi-squared, inverse-Wishart, and rank-deficiency laws**: unbiasedness
   and `2 * (Σ i i)^2 / n` diagonal variance of `sampleCov` (independent of `p`), probability `1`
   vs `0` of positive definiteness for `n ≥ p` vs `n < p`, and the scaled inverse-Wishart /
   inverse-gamma mean and variance of `S⁻¹`.

## Main declarations

- `varPartCorrToPrec_eq_zero_iff`, `invCorrOfPartCorr_eq_zero_iff`,
  `condIndepFun_multivariateGaussian_iff_negPartialCorr_eq_zero`,
  `isPairwiseMarkov_multivariateGaussian_iff_negPartialCorr`,
  `map_scaleMatrix_multivariateGaussian`
- `covLogLik`, `precLogLik`, `diagPartCorrLogLik`, `varPartCorrLogLik`, `varInvCorrLogLik`
- `precLogLik_inv_eq_covLogLik`, `diagPartCorrLogLik_eq_precLogLik`,
  `varPartCorrLogLik_eq_precLogLik`, `varInvCorrLogLik_eq_varPartCorrLogLik`,
  `prod_multivariateGaussianPDFReal_zero_eq_exp_precLogLik`
- `covLogLik_le_self`, `covLogLik_eq_self_iff`, `precLogLik_le_inv`, `precLogLik_eq_inv_iff`
- `sampleCov`, `hasLaw_sampleCov_smul_wishartGramMeasure`, `sampleCov_mean`,
  `sampleCov_diag_law`, `sampleCov_diag_mean`, `sampleCov_diag_variance`,
  `wishartGramMeasure_posDef_prob_one_of_le`, `wishartGramMeasure_posDef_prob_zero_of_lt`,
  `inverseWishart_scaled_mean`, `inverseWishart_diag_law`, `inverseWishart_scaled_diag_mean`,
  `inverseWishart_scaled_diag_variance`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00288v1`):
- Section 1 (`lines 55–99`)
- Section 2 (`lines 103–127`)
- Section 3 (`lines 128–149`)
- Section 4 (`lines 162–169`)

## Formalization Notes

None for the identities and distributional results formalized here (uniform-sign condition
`0 < b_i * b_j` versus `b_i ≠ 0` for `cov2cor` and `\Delta` invariance is handled in
`Parameterisations.lean` and `SingularAndErrata.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00288

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. GGM Conditional Independence, Markov Equivalence, and Scaling -/

section GraphicalModelBasic

variable {V : Type*}

/-- Negative partial correlation entries share exact zero patterns with precision entries. -/
theorem negPartialCorr_eq_zero_iff {Θ : Matrix V V ℝ} (hΘ : Θ.PosDef) (i j : V) :
    negPartialCorr Θ i j = 0 ↔ Θ i j = 0 := by
  rw [negPartialCorr_apply]
  have hsq : Real.sqrt (Θ i i * Θ j j) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hΘ.diag_pos hΘ.diag_pos)).ne'
  exact div_eq_zero_iff.trans (or_iff_left hsq)

end GraphicalModelBasic

section GraphicalModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Inverse correlation matrix entries `K = \psi^{1/2} \Delta \psi^{1/2}` share exact zero patterns
with `\Delta`. -/
theorem invCorrOfPartCorr_eq_zero_iff {Δ : Matrix V V ℝ} (hΔ : Δ.PosDef) (i j : V) :
    invCorrOfPartCorr Δ i j = 0 ↔ Δ i j = 0 := by
  rw [invCorrOfPartCorr_apply hΔ]
  have hi : 0 < vif Δ i := by rw [vif_def]; exact hΔ.inv.diag_pos
  have hj : 0 < vif Δ j := by rw [vif_def]; exact hΔ.inv.diag_pos
  have hsq : Real.sqrt (vif Δ i * vif Δ j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hi hj)).ne'
  exact mul_eq_zero.trans (or_iff_left hsq)

/-- Reconstructed precision entries `(varPartCorrToPrec \sigma^2 \Delta)_{ij}` vanish if and
only if `\Delta_{ij} = 0`. -/
theorem varPartCorrToPrec_eq_zero_iff {σSq : V → ℝ} (hσ : ∀ i, 0 < σSq i) {Δ : Matrix V V ℝ}
    (hΔ : Δ.PosDef) (i j : V) :
    varPartCorrToPrec σSq Δ i j = 0 ↔ Δ i j = 0 := by
  rw [prec_offDiag_decomposition σSq hΔ i j]
  have hden : Real.sqrt (σSq i) * Real.sqrt (σSq j) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (hσ i)).ne' (Real.sqrt_pos.mpr (hσ j)).ne'
  have hi : 0 < vif Δ i := by rw [vif_def]; exact hΔ.inv.diag_pos
  have hj : 0 < vif Δ j := by rw [vif_def]; exact hΔ.inv.diag_pos
  have hnum : Real.sqrt (vif Δ i * vif Δ j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hi hj)).ne'
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero, or_iff_left hnum]

/-- **Conditional independence via negative partial correlation**: for `i ≠ j` and `S.PosDef`,
coordinates `x i` and `x j` are conditionally independent given `restCoords i j x` under
`multivariateGaussian m S` if and only if `\Delta_{ij} = 0`. -/
theorem condIndepFun_multivariateGaussian_iff_negPartialCorr_eq_zero
    (m : EuclideanSpace ℝ V) {S : Matrix V V ℝ} (hS : S.PosDef) {i j : V} (hij : i ≠ j) :
    CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
      (measurable_restCoords i j).comap_le
      (fun x : EuclideanSpace ℝ V ↦ x i) (fun x : EuclideanSpace ℝ V ↦ x j)
      (multivariateGaussian m S) ↔ negPartialCorr S⁻¹ i j = 0 := by
  rw [condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero m hS hij,
    negPartialCorr_eq_zero_iff hS.inv]

/-- **Conditional independence via inverse correlation matrix `K`**: for `i ≠ j` and `S.PosDef`,
coordinates `x i` and `x j` are conditionally independent given `restCoords i j x` under
`multivariateGaussian m S` if and only if `K_{ij} = 0` where `K = invCorrOfPartCorr \Delta`. -/
theorem condIndepFun_multivariateGaussian_iff_invCorr_eq_zero
    (m : EuclideanSpace ℝ V) {S : Matrix V V ℝ} (hS : S.PosDef) {i j : V} (hij : i ≠ j) :
    CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
      (measurable_restCoords i j).comap_le
      (fun x : EuclideanSpace ℝ V ↦ x i) (fun x : EuclideanSpace ℝ V ↦ x j)
      (multivariateGaussian m S) ↔ invCorrOfPartCorr (negPartialCorr S⁻¹) i j = 0 := by
  have hΔ : (negPartialCorr S⁻¹).PosDef := (PosDef.isCorrelationMatrix_negPartialCorr hS.inv).posDef
  rw [condIndepFun_multivariateGaussian_iff_negPartialCorr_eq_zero m hS hij,
    invCorrOfPartCorr_eq_zero_iff hΔ]

/-- **Pairwise Markov equivalence via `\Delta`**: `multivariateGaussian m S` satisfies
`IsPairwiseMarkov G` if and only if `\Delta_{ij} = 0` for every non-adjacent distinct pair. -/
theorem isPairwiseMarkov_multivariateGaussian_iff_negPartialCorr
    (G : SimpleGraph V) (m : EuclideanSpace ℝ V) {S : Matrix V V ℝ} (hS : S.PosDef) :
    IsPairwiseMarkov G
      (blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S)) ↔
      ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → negPartialCorr S⁻¹ i j = 0 := by
  rw [isPairwiseMarkov_multivariateGaussian_iff_inv_mem_graphPosDefCone G m hS,
    mem_graphPosDefCone]
  refine ⟨fun ⟨_, hz⟩ i j hij hnadj ↦ (negPartialCorr_eq_zero_iff hS.inv i j).mpr (hz hij hnadj),
    fun hz ↦ ⟨hS.inv, fun i j hij hnadj ↦
      (negPartialCorr_eq_zero_iff hS.inv i j).mp (hz hij hnadj)⟩⟩

/-- **Affine diagonal scaling law**: for `X ~ N(m, \Sigma)` and `Y = a + \diag(b) X`,
`Y ~ N(a + \diag(b) m, scaleMatrix b \Sigma)`. -/
theorem map_scaleMatrix_multivariateGaussian (m : EuclideanSpace ℝ V) {sigmaMat : Matrix V V ℝ}
    (hS : sigmaMat.PosSemidef) (a : EuclideanSpace ℝ V) (b : V → ℝ) :
    (multivariateGaussian m sigmaMat).map (fun x ↦ a + (diagonal b).toEuclideanLin x) =
      multivariateGaussian (a + (diagonal b).toEuclideanLin m) (scaleMatrix b sigmaMat) := by
  have hfun : (fun x : EuclideanSpace ℝ V ↦ a + (diagonal b).toEuclideanLin x) =
      fun x ↦ (diagonal b).toEuclideanLin x + a := funext fun x ↦ add_comm a _
  rw [hfun, map_affine_multivariateGaussian m hS (diagonal b) a,
    add_comm ((diagonal b).toEuclideanLin m), diagonal_transpose, scaleMatrix_def]

end GraphicalModel

/-! ### 2. Log-Likelihoods Across All Five Parameterisations -/

section LogLikelihoods

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariance log-likelihood `l(\Sigma \mid S) := -\log \det \Sigma - \tr(S \Sigma^{-1})`. -/
def covLogLik (sigmaMat S : Matrix ι ι ℝ) : ℝ :=
  -Real.log sigmaMat.det - (S * sigmaMat⁻¹).trace

/-- Unfolding lemma for `covLogLik`. -/
theorem covLogLik_def (sigmaMat S : Matrix ι ι ℝ) :
    covLogLik sigmaMat S = -Real.log sigmaMat.det - (S * sigmaMat⁻¹).trace :=
  (rfl)

/-- Precision log-likelihood `l(\Theta \mid S) := \log \det \Theta - \tr(S \Theta)`
(Eq. (1), `main.tex:131–133`). -/
def precLogLik (Θ S : Matrix ι ι ℝ) : ℝ :=
  Real.log Θ.det - (S * Θ).trace

/-- Unfolding lemma for `precLogLik`. -/
theorem precLogLik_def (Θ S : Matrix ι ι ℝ) :
    precLogLik Θ S = Real.log Θ.det - (S * Θ).trace :=
  (rfl)

/-- `(\theta, \Delta)` log-likelihood:
`l(\theta, \Delta \mid S) = \sum_i \log \theta_i + \log \det \Delta - \tr(S \Theta)`. -/
def diagPartCorrLogLik (θ : ι → ℝ) (Δ S : Matrix ι ι ℝ) : ℝ :=
  (∑ i, Real.log (θ i)) + Real.log Δ.det - (S * diagPartCorrToPrec θ Δ).trace

/-- Unfolding lemma for `diagPartCorrLogLik`. -/
theorem diagPartCorrLogLik_def (θ : ι → ℝ) (Δ S : Matrix ι ι ℝ) :
    diagPartCorrLogLik θ Δ S =
      (∑ i, Real.log (θ i)) + Real.log Δ.det - (S * diagPartCorrToPrec θ Δ).trace :=
  (rfl)

/-- `(\sigma^2, \Delta)` log-likelihood: `-\sum_i \log \sigma_i^2 + \sum_i \log \psi_i +
\log \det \Delta - \tr(S \Theta(\sigma^2, \Delta))`. -/
def varPartCorrLogLik (σSq : ι → ℝ) (Δ S : Matrix ι ι ℝ) : ℝ :=
  -(∑ i, Real.log (σSq i)) + (∑ i, Real.log (vif Δ i)) + Real.log Δ.det -
    (S * varPartCorrToPrec σSq Δ).trace

/-- Unfolding lemma for `varPartCorrLogLik`. -/
theorem varPartCorrLogLik_def (σSq : ι → ℝ) (Δ S : Matrix ι ι ℝ) :
    varPartCorrLogLik σSq Δ S =
      -(∑ i, Real.log (σSq i)) + (∑ i, Real.log (vif Δ i)) + Real.log Δ.det -
        (S * varPartCorrToPrec σSq Δ).trace :=
  (rfl)

/-- `(\sigma^2, K)` log-likelihood (Eq. (2), `main.tex:165–167`):
`-\sum_i \log \sigma_i^2 + \log \det K - \tr(S \sigma^{-1} K \sigma^{-1})`. -/
def varInvCorrLogLik (σSq : ι → ℝ) (K S : Matrix ι ι ℝ) : ℝ :=
  -(∑ i, Real.log (σSq i)) + Real.log K.det -
    (S * (diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) * K *
      diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹))).trace

/-- Unfolding lemma for `varInvCorrLogLik`. -/
theorem varInvCorrLogLik_def (σSq : ι → ℝ) (K S : Matrix ι ι ℝ) :
    varInvCorrLogLik σSq K S =
      -(∑ i, Real.log (σSq i)) + Real.log K.det -
        (S * (diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) * K *
          diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹))).trace :=
  (rfl)

private lemma log_det_diagonal_sqrt_mul {d : ι → ℝ} (hd : ∀ i, 0 < d i) {M : Matrix ι ι ℝ}
    (hM : 0 < M.det) :
    Real.log (diagonal (fun i ↦ Real.sqrt (d i)) * M * diagonal (fun i ↦ Real.sqrt (d i))).det =
      (∑ i, Real.log (d i)) + Real.log M.det := by
  have hdet_eq :
      (diagonal (fun i ↦ Real.sqrt (d i)) * M * diagonal (fun i ↦ Real.sqrt (d i))).det =
        (∏ i, d i) * M.det := by
    rw [det_mul, det_mul, det_diagonal, mul_assoc, mul_comm M.det, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (hd i).le
  have hprod_ne : (∏ i : ι, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'
  rw [hdet_eq, Real.log_mul hprod_ne hM.ne', Real.log_prod fun i _ ↦ (hd i).ne']

private lemma log_det_diagonal_inv_sqrt_mul {d : ι → ℝ} (hd : ∀ i, 0 < d i) {M : Matrix ι ι ℝ}
    (hM : 0 < M.det) :
    Real.log (diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * M *
        diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)).det =
      -(∑ i, Real.log (d i)) + Real.log M.det := by
  have hdet_eq :
      (diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * M *
          diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)).det =
        (∏ i, (d i)⁻¹) * M.det := by
    rw [det_mul, det_mul, det_diagonal, mul_assoc, mul_comm M.det, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_inv, Real.mul_self_sqrt (hd i).le]
  have hprod_ne : (∏ i : ι, (d i)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hd i).ne'
  rw [hdet_eq, Real.log_mul hprod_ne hM.ne', Real.log_prod fun i _ ↦ inv_ne_zero (hd i).ne']
  simp only [Real.log_inv, Finset.sum_neg_distrib]

/-- `precLogLik \Sigma^{-1} S = covLogLik \Sigma S`. -/
theorem precLogLik_inv_eq_covLogLik (sigmaMat S : Matrix ι ι ℝ) :
    precLogLik sigmaMat⁻¹ S = covLogLik sigmaMat S := by
  rw [precLogLik_def, covLogLik_def, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]

/-- `diagPartCorrLogLik \theta \Delta S = precLogLik (diagPartCorrToPrec \theta \Delta) S`. -/
theorem diagPartCorrLogLik_eq_precLogLik {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {Δ : Matrix ι ι ℝ}
    (hΔ : Δ.PosDef) (S : Matrix ι ι ℝ) :
    diagPartCorrLogLik θ Δ S = precLogLik (diagPartCorrToPrec θ Δ) S := by
  rw [diagPartCorrLogLik_def, precLogLik_def, diagPartCorrToPrec_def, varCorrToCov_def,
    log_det_diagonal_sqrt_mul hθ hΔ.det_pos]

/-- `varPartCorrLogLik \sigma^2 \Delta S = precLogLik (varPartCorrToPrec \sigma^2 \Delta) S`. -/
theorem varPartCorrLogLik_eq_precLogLik {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {Δ : Matrix ι ι ℝ}
    (hΔ : Δ.PosDef) (S : Matrix ι ι ℝ) :
    varPartCorrLogLik σSq Δ S = precLogLik (varPartCorrToPrec σSq Δ) S := by
  have hvif_pos : ∀ i, 0 < vif Δ i := fun i ↦ by rw [vif_def]; exact hΔ.inv.diag_pos
  have hK_posDef : (invCorrOfPartCorr Δ).PosDef := invCorrOfPartCorr_posDef hΔ
  have hK_logdet : Real.log (invCorrOfPartCorr Δ).det =
      (∑ i, Real.log (vif Δ i)) + Real.log Δ.det := by
    rw [invCorrOfPartCorr_def, log_det_diagonal_sqrt_mul hvif_pos hΔ.det_pos]
  rw [varPartCorrLogLik_def, precLogLik_def, varPartCorrToPrec_def,
    log_det_diagonal_inv_sqrt_mul hσ hK_posDef.det_pos, hK_logdet]
  ring

/-- `varInvCorrLogLik \sigma^2 (invCorrOfPartCorr \Delta) S` equals `varPartCorrLogLik`. -/
theorem varInvCorrLogLik_eq_varPartCorrLogLik (σSq : ι → ℝ) {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef)
    (S : Matrix ι ι ℝ) :
    varInvCorrLogLik σSq (invCorrOfPartCorr Δ) S = varPartCorrLogLik σSq Δ S := by
  have hvif_pos : ∀ i, 0 < vif Δ i := fun i ↦ by rw [vif_def]; exact hΔ.inv.diag_pos
  rw [varInvCorrLogLik_def, varPartCorrLogLik_def, varPartCorrToPrec_def, invCorrOfPartCorr_def,
    log_det_diagonal_sqrt_mul hvif_pos hΔ.det_pos]
  ring

/-- `varInvCorrLogLik \sigma^2 (invCorrOfPartCorr \Delta) S` equals `precLogLik` of the
reconstructed precision matrix. -/
theorem varInvCorrLogLik_eq_precLogLik {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {Δ : Matrix ι ι ℝ}
    (hΔ : Δ.PosDef) (S : Matrix ι ι ℝ) :
    varInvCorrLogLik σSq (invCorrOfPartCorr Δ) S = precLogLik (varPartCorrToPrec σSq Δ) S :=
  (varInvCorrLogLik_eq_varPartCorrLogLik σSq hΔ S).trans
    (varPartCorrLogLik_eq_precLogLik hσ hΔ S)

end LogLikelihoods

/-! ### 3. Exact Global MLEs via `log det` Concavity -/

section GlobalMLE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Global precision MLE**: `l(\Theta \mid S) \le l(S^{-1} \mid S)` for all positive-definite
`\Theta` and `S`. -/
theorem precLogLik_le_inv {Θ S : Matrix ι ι ℝ} (hΘ : Θ.PosDef) (hS : S.PosDef) :
    precLogLik Θ S ≤ precLogLik S⁻¹ S := by
  have hlog := Matrix.log_det_le_add_trace_mul_sub hS.inv hΘ
  have hS_inv : (S⁻¹)⁻¹ = S := Matrix.nonsing_inv_nonsing_inv S hS.det_pos.ne'.isUnit
  have htr : ((S⁻¹)⁻¹ * (Θ - S⁻¹)).trace = (S * Θ).trace - Fintype.card ι := by
    rw [hS_inv, Matrix.mul_sub, Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit,
      Matrix.trace_sub, Matrix.trace_one]
  have hmle : precLogLik S⁻¹ S = Real.log S⁻¹.det - Fintype.card ι := by
    rw [precLogLik_def, Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit, Matrix.trace_one]
  rw [precLogLik_def, hmle]
  linarith

/-- **Uniqueness of the precision MLE**: `l(\Theta \mid S) = l(S^{-1} \mid S)` if and only if
`\Theta = S^{-1}`. -/
theorem precLogLik_eq_inv_iff {Θ S : Matrix ι ι ℝ} (hΘ : Θ.PosDef) (hS : S.PosDef) :
    precLogLik Θ S = precLogLik S⁻¹ S ↔ Θ = S⁻¹ := by
  have hS_inv : (S⁻¹)⁻¹ = S := Matrix.nonsing_inv_nonsing_inv S hS.det_pos.ne'.isUnit
  have htr : ((S⁻¹)⁻¹ * (Θ - S⁻¹)).trace = (S * Θ).trace - Fintype.card ι := by
    rw [hS_inv, Matrix.mul_sub, Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit,
      Matrix.trace_sub, Matrix.trace_one]
  have hmle : precLogLik S⁻¹ S = Real.log S⁻¹.det - Fintype.card ι := by
    rw [precLogLik_def, Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit, Matrix.trace_one]
  rw [precLogLik_def, hmle]
  have heq_iff := Matrix.log_det_eq_add_trace_mul_sub_iff hS.inv hΘ
  rw [htr] at heq_iff
  constructor
  · intro h
    exact (heq_iff.mp (by linarith)).symm
  · rintro rfl
    have h1 := heq_iff.mpr rfl
    linarith

/-- **Global covariance MLE**: `l(\Sigma \mid S) \le l(S \mid S)` for all positive-definite
`\Sigma` and `S`. -/
theorem covLogLik_le_self {sigmaMat S : Matrix ι ι ℝ} (hSigma : sigmaMat.PosDef) (hS : S.PosDef) :
    covLogLik sigmaMat S ≤ covLogLik S S := by
  rw [← precLogLik_inv_eq_covLogLik sigmaMat S, ← precLogLik_inv_eq_covLogLik S S]
  exact precLogLik_le_inv hSigma.inv hS

/-- **Uniqueness of the covariance MLE**: `l(\Sigma \mid S) = l(S \mid S)` iff `\Sigma = S`. -/
theorem covLogLik_eq_self_iff {sigmaMat S : Matrix ι ι ℝ} (hSigma : sigmaMat.PosDef)
    (hS : S.PosDef) :
    covLogLik sigmaMat S = covLogLik S S ↔ sigmaMat = S := by
  rw [← precLogLik_inv_eq_covLogLik sigmaMat S, ← precLogLik_inv_eq_covLogLik S S,
    precLogLik_eq_inv_iff hSigma.inv hS]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg Inv.inv h⟩
  calc
    sigmaMat = (sigmaMat⁻¹)⁻¹ :=
        (Matrix.nonsing_inv_nonsing_inv sigmaMat hSigma.det_pos.ne'.isUnit).symm
    _ = (S⁻¹)⁻¹ := by rw [h]
    _ = S := Matrix.nonsing_inv_nonsing_inv S hS.det_pos.ne'.isUnit

end GlobalMLE

/-! ### 4. Sample Covariance, Gaussian Density Link, and Wishart / Inverse-Wishart Laws -/

section SampleCovarianceAndWishart

/-- Sample covariance matrix `S := n^{-1} \sum_{k=1}^n x_k x_k^\top` built directly from
`TauCeti.Probability.wishartGram`. -/
def sampleCov {κ : Type*} [Fintype κ] {p : ℕ} (X : κ → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (Fintype.card κ : ℝ)⁻¹ • (wishartGram X : Matrix (Fin p) (Fin p) ℝ)

/-- Unapplied definition of `sampleCov`. -/
theorem sampleCov_def {κ : Type*} [Fintype κ] {p : ℕ} (X : κ → EuclideanSpace ℝ (Fin p)) :
    sampleCov X = (Fintype.card κ : ℝ)⁻¹ • (wishartGram X : Matrix (Fin p) (Fin p) ℝ) :=
  (rfl)

/-- Sum-of-outer-products formula `sampleCov X = n^{-1} \sum_k x_k x_k^\top`. -/
theorem sampleCov_eq_inv_card_smul_sum {κ : Type*} [Fintype κ] {p : ℕ}
    (X : κ → EuclideanSpace ℝ (Fin p)) :
    sampleCov X = (Fintype.card κ : ℝ)⁻¹ • ∑ r, Matrix.vecMulVec (X r).ofLp (X r).ofLp := by
  rw [sampleCov_def, coe_wishartGram]

/-- `sampleCov X` is positive semidefinite for any sample `X`. -/
theorem posSemidef_sampleCov {κ : Type*} [Fintype κ] {p : ℕ} (X : κ → EuclideanSpace ℝ (Fin p)) :
    (sampleCov X).PosSemidef := by
  rw [sampleCov_def]
  exact (posSemidef_coe_wishartGram X).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Exact link between the i.i.d. centered multivariate Gaussian joint density product and
`precLogLik \Sigma^{-1} (sampleCov X)`. -/
theorem prod_multivariateGaussianPDFReal_zero_eq_exp_precLogLik {κ : Type*} [Fintype κ]
    [Nonempty κ] {p : ℕ} {sigmaMat : Matrix (Fin p) (Fin p) ℝ} (hS : sigmaMat.PosDef)
    (X : κ → EuclideanSpace ℝ (Fin p)) :
    (∏ k : κ, multivariateGaussianPDFReal 0 sigmaMat (X k)) =
      ((2 * Real.pi) ^ (-(p : ℝ) / 2)) ^ Fintype.card κ *
        Real.exp (((Fintype.card κ : ℝ) / 2) * precLogLik sigmaMat⁻¹ (sampleCov X)) := by
  rw [prod_multivariateGaussianPDFReal_zero_eq_exp_trace]
  simp only [Fintype.card_fin]
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_eq : (∑ k : κ, Matrix.vecMulVec (X k).ofLp (X k).ofLp) =
      (Fintype.card κ : ℝ) • sampleCov X := by
    rw [sampleCov_eq_inv_card_smul_sum, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  have hdet_pow : (sigmaMat.det ^ (-(1 : ℝ) / 2)) ^ Fintype.card κ =
      Real.exp (((Fintype.card κ : ℝ) / 2) * Real.log sigmaMat⁻¹.det) := by
    have hdet_pos : 0 < sigmaMat.det := hS.det_pos
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le, Real.rpow_def_of_pos hdet_pos,
      det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
    congr 1
    ring
  have htrace_eq : -(sigmaMat⁻¹ * ∑ k : κ, Matrix.vecMulVec (X k).ofLp (X k).ofLp).trace / 2 =
      ((Fintype.card κ : ℝ) / 2) * (-(sampleCov X * sigmaMat⁻¹).trace) := by
    rw [hsum_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm sigmaMat⁻¹ (sampleCov X)]
    ring
  rw [mul_pow, hdet_pow, htrace_eq, mul_assoc, ← Real.exp_add, precLogLik_def]
  congr 2
  ring

/-- For an i.i.d. `N(0, \Sigma)` sample of size `n`, `n \cdot sampleCov` has law
`wishartGramMeasure n \Sigma`. -/
theorem hasLaw_sampleCov_smul_wishartGramMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {sigmaMat : Matrix (Fin p) (Fin p) ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian 0 sigmaMat) P) (hindep : iIndepFun X P) :
    HasLaw (fun ω ↦ wishartGram fun r ↦ X r ω) (wishartGramMeasure n sigmaMat) P :=
  hasLaw_wishartGram_gaussian hX hindep

/-- Entrywise unbiasedness of the sample covariance matrix: `E[(S_{ij})] = \Sigma_{ij}` for
`n > 0` and `\Sigma \succeq 0`. -/
theorem sampleCov_mean {n p : ℕ} (hn : 0 < n) {sigmaMat : Matrix (Fin p) (Fin p) ℝ}
    (hS : sigmaMat.PosSemidef) (i j : Fin p) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        (n : ℝ)⁻¹ * (A : Matrix (Fin p) (Fin p) ℝ) i j ∂wishartGramMeasure n sigmaMat =
      sigmaMat i j := by
  rw [integral_const_mul, integral_coe_apply_wishartGramMeasure hS n i j,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- The diagonal entry `(n \cdot S)_{ii}` has a rescaled chi-squared distribution
`\Sigma_{ii} \chi^2_n`. -/
theorem sampleCov_diag_law (n : ℕ) {p : ℕ} {sigmaMat : Matrix (Fin p) (Fin p) ℝ}
    (hS : sigmaMat.PosSemidef) (i : Fin p) :
    (wishartGramMeasure n sigmaMat).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (A : Matrix (Fin p) (Fin p) ℝ) i i) =
      (chiSquaredMeasure n).map (sigmaMat i i * ·) :=
  map_coe_apply_wishartGramMeasure n hS i

/-- Mean of the diagonal sample covariance entry `S_{ii}` is `\Sigma_{ii}` (`n > 0`). -/
theorem sampleCov_diag_mean {n p : ℕ} (hn : 0 < n) {sigmaMat : Matrix (Fin p) (Fin p) ℝ}
    (hS : sigmaMat.PosSemidef) (i : Fin p) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        (n : ℝ)⁻¹ * (A : Matrix (Fin p) (Fin p) ℝ) i i ∂wishartGramMeasure n sigmaMat =
      sigmaMat i i :=
  sampleCov_mean hn hS i i

/-- **Dimension-free variance of `S_{ii}`**: `Var(S_{ii}) = 2 \Sigma_{ii}^2 / n`, independent of
the ambient dimension `p`. -/
theorem sampleCov_diag_variance {n p : ℕ} (hn : 0 < n) {sigmaMat : Matrix (Fin p) (Fin p) ℝ}
    (hS : sigmaMat.PosSemidef) (i : Fin p) :
    Var[fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (n : ℝ)⁻¹ * (A : Matrix (Fin p) (Fin p) ℝ) i i; wishartGramMeasure n sigmaMat] =
      2 * (sigmaMat i i) ^ 2 / n := by
  have hm : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (A : Matrix (Fin p) (Fin p) ℝ) i i := selfAdjoint.measurable_coe_apply i i
  have hmap1 : Var[fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (A : Matrix (Fin p) (Fin p) ℝ) i i; wishartGramMeasure n sigmaMat] =
      Var[id; (wishartGramMeasure n sigmaMat).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (A : Matrix (Fin p) (Fin p) ℝ) i i)] := by
    rw [variance_map measurable_id.aemeasurable hm.aemeasurable]; rfl
  have hmap2 : Var[id; (chiSquaredMeasure n).map (sigmaMat i i * ·)] =
      sigmaMat i i ^ 2 * Var[id; chiSquaredMeasure n] := by
    rw [variance_map measurable_id.aemeasurable (measurable_const_mul _).aemeasurable]
    exact variance_const_mul (sigmaMat i i) id (chiSquaredMeasure n)
  rw [variance_const_mul, hmap1, sampleCov_diag_law n hS i, hmap2,
    variance_id_chiSquaredMeasure (Nat.cast_nonneg n)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]

/-- When `n \ge p` and `\Sigma \succ 0`, `S` is positive definite with probability `1`. -/
theorem wishartGramMeasure_posDef_prob_one_of_le {n p : ℕ} (hp : p ≤ n)
    {sigmaMat : Matrix (Fin p) (Fin p) ℝ} (hS : sigmaMat.PosDef) :
    wishartGramMeasure n sigmaMat
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosDef} = 1 := by
  have hae := ae_posDef_wishartGramMeasure hS hp
  let E : Set (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
    {A | (A : Matrix (Fin p) (Fin p) ℝ).PosDef}
  have hmeas : MeasurableSet E :=
    TauCeti.measurableSet_setOfPred_posDef.preimage continuous_subtype_val.measurable
  have hcompl : wishartGramMeasure n sigmaMat (Eᶜ) = 0 := MeasureTheory.ae_iff.mp hae
  change wishartGramMeasure n sigmaMat E = 1
  rw [← compl_compl E, MeasureTheory.measure_compl hmeas.compl (measure_ne_top _ _),
    hcompl, measure_univ, tsub_zero]

/-- When `n < p`, `S` is positive definite with probability `0`. -/
theorem wishartGramMeasure_posDef_prob_zero_of_lt {n p : ℕ} (hn : n < p)
    (sigmaMat : Matrix (Fin p) (Fin p) ℝ) :
    wishartGramMeasure n sigmaMat
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosDef} = 0 := by
  have hsub :
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosDef} ⊆
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        ¬ (A : Matrix (Fin p) (Fin p) ℝ).rank ≤ min n sigmaMat.rank} := by
    intro A hpd hrank
    have hfull : (A : Matrix (Fin p) (Fin p) ℝ).rank = p := by
      simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hpd.det_pos.ne'
    have hmin : min n sigmaMat.rank ≤ n := min_le_left n sigmaMat.rank
    omega
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.ae_iff.mp (ae_rank_le_wishartGramMeasure n sigmaMat))

/-- Pushing forward a nonsingular Wishart matrix (`n \ge p`) along matrix inversion yields the
inverse-Wishart law with scale `\Sigma^{-1}` (`S^{-1} / n \sim W^{-1}_p(\Theta, n)`). -/
theorem wishartGramMeasure_map_symmetricInv {n p : ℕ} (hp : p ≤ n)
    {sigmaMat : Matrix (Fin p) (Fin p) ℝ} (hS : sigmaMat.PosDef) :
    (wishartGramMeasure n sigmaMat).map TauCeti.symmetricInv =
      inverseWishartMeasure n sigmaMat⁻¹ := by
  have hSinv : sigmaMat⁻¹⁻¹ = sigmaMat :=
    Matrix.nonsing_inv_nonsing_inv sigmaMat hS.det_pos.ne'.isUnit
  rw [wishartGramMeasure_eq_nonsingularWishartMeasure hS hp, inverseWishartMeasure_def, hSinv]

/-- Entrywise expectation of `S^{-1}` modeled as `n \cdot B` (`B ~ W^{-1}_p(n, \Theta)`):
`E[(S^{-1})_{ij}] = \frac{n}{n - p - 1} \Theta_{ij}` for `n > p + 1`. -/
theorem inverseWishart_scaled_mean {p : ℕ} {n : ℝ} (hn : (p : ℝ) + 1 < n)
    {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ.PosDef) (i j : Fin p) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        n * (B : Matrix (Fin p) (Fin p) ℝ) i j ∂inverseWishartMeasure n Θ =
      (n / (n - p - 1)) * Θ i j := by
  have hint := integrable_id_inverseWishartMeasure hΘ hn
  have hid := integral_id_inverseWishartMeasure hΘ hn
  have hcont1 : Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M i) :=
    continuous_apply i
  have hcont2 : Continuous (fun v : Fin p → ℝ ↦ v j) := continuous_apply j
  let L : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →L[ℝ] ℝ :=
    { toFun := fun B ↦ (B : Matrix (Fin p) (Fin p) ℝ) i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := hcont2.comp (hcont1.comp continuous_subtype_val) }
  have hL_int : ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      (B : Matrix (Fin p) (Fin p) ℝ) i j ∂inverseWishartMeasure n Θ =
      (n - p - 1)⁻¹ * Θ i j := by
    have hcomp := L.integral_comp_comm hint
    have hcomp' : ∫ B, (B : Matrix (Fin p) (Fin p) ℝ) i j ∂inverseWishartMeasure n Θ =
        L (∫ B, B ∂inverseWishartMeasure n Θ) := hcomp
    rw [hcomp', hid]
    rfl
  rw [integral_const_mul, hL_int, div_eq_mul_inv, mul_assoc]

/-- Diagonal entries of `B ~ W^{-1}_p(n, \Theta)` follow `IG((n - p + 1)/2, \Theta_{ii}/2)`. -/
theorem inverseWishart_diag_law {p : ℕ} (n : ℝ) {Θ : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : Θ.PosDef) (i : Fin p) :
    (inverseWishartMeasure n Θ).map
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (B : Matrix (Fin p) (Fin p) ℝ) i i) =
      inverseGammaMeasure ((n - p + 1) / 2) (Θ i i / 2) :=
  map_coe_apply_inverseWishartMeasure hΘ i

/-- Expectation of `(S^{-1})_{ii} = n B_{ii}` is `\frac{n}{n - p - 1} \Theta_{ii}` for
`n > p + 1`. -/
theorem inverseWishart_scaled_diag_mean {p : ℕ} {n : ℝ} (hn : (p : ℝ) + 1 < n)
    {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ.PosDef) (i : Fin p) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        n * (B : Matrix (Fin p) (Fin p) ℝ) i i ∂inverseWishartMeasure n Θ =
      (n / (n - p - 1)) * Θ i i :=
  inverseWishart_scaled_mean hn hΘ i i

/-- Variance of `(S^{-1})_{ii} = n B_{ii}` is
`\frac{2 n^2}{(n - p - 1)^2 (n - p - 3)} \Theta_{ii}^2` for `n > p + 3`. -/
theorem inverseWishart_scaled_diag_variance {p : ℕ} {n : ℝ} (hn : (p : ℝ) + 3 < n)
    {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ.PosDef) (i : Fin p) :
    Var[fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        n * (B : Matrix (Fin p) (Fin p) ℝ) i i; inverseWishartMeasure n Θ] =
      2 * n ^ 2 / ((n - p - 1) ^ 2 * (n - p - 3)) * (Θ i i) ^ 2 := by
  have hm : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ) i i := selfAdjoint.measurable_coe_apply i i
  have hmap : Var[fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ) i i; inverseWishartMeasure n Θ] =
      Var[id; (inverseWishartMeasure n Θ).map
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (B : Matrix (Fin p) (Fin p) ℝ) i i)] := by
    rw [variance_map measurable_id.aemeasurable hm.aemeasurable]; rfl
  rw [variance_const_mul, hmap, inverseWishart_diag_law n hΘ i,
    variance_id_inverseGammaMeasure (half_pos hΘ.diag_pos) (by linarith)]
  have h1 : n - p - 1 ≠ 0 := by linarith
  have h2 : n - p - 3 ≠ 0 := by linarith
  have hsub1 : (n - p + 1) / 2 - 1 = (n - p - 1) / 2 := by ring
  have hsub2 : (n - p + 1) / 2 - 2 = (n - p - 3) / 2 := by ring
  rw [hsub1, hsub2]
  field_simp [h1, h2]

end SampleCovarianceAndWishart

end Papers.arxiv_2609_00288
