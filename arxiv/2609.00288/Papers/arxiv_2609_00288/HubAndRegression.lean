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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_00288.LogLikelihood

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Penalised Likelihoods, Scale Invariance, Extreme Hub Graph, and Regression

Formalization of Sections 1, 5, 6.3, 7, and 8 of Jack Storror Carter, *Parameterising Gaussian
Graphical Models* (`arXiv:2609.00288v1`) under standard Lean axioms:

1. **Penalised likelihood objectives and estimators**: `penPrecObj`, `IsPenPrecEstimator`,
   `penDiagPartCorrObj`, `IsPenDiagPartCorrEstimator`, `penVifPartCorrObj`,
   `IsPenVifPartCorrEstimator`, `penPartCorrObj`, and `IsPenPartCorrEstimator` (PCGLASSO).
2. **Scale invariance vs. GLASSO scale non-invariance**: `penPrecObj_scaleMatrix`,
   `varPartCorrLogLik_scaleMatrix`, `penVifPartCorrObj_scaleMatrix`,
   `isPenVifPartCorrEstimator_scaleMatrix_iff`, `penDiagPartCorrObj_log_scaleMatrix`,
   `isPenDiagPartCorrEstimator_log_scaleMatrix_iff`, `isPenPrecEstimator_diag_iff_two`, and
   `glasso_not_scale_invariant`.
3. **VIF/variance monotonicity & extreme hub graph**: `abs_varPartCorrToPrec_mono_vif`,
   `abs_varPartCorrToPrec_anti_sigmaSq`, `pen_varPartCorrToPrec_mono_vif`,
   `pen_varPartCorrToPrec_anti_sigmaSq`, `pen_varPartCorrToPrec_mono_vif_of_signMono`,
   `pen_varPartCorrToPrec_anti_sigmaSq_of_signMono`, `prec_diag_mono_vif`,
   `prec_diag_eq_inv_sigmaSq_of_indep`, `varPartCorrToPrec_eq_self_iff_vif_eq_sigmaSq`,
   `hubNegPartialCorr`, `isCorrelationMatrix_hubNegPartialCorr`, `hubNegPartialCorr_inv_apply`,
   `vif_hubNegPartialCorr_zero`, `vif_hubNegPartialCorr_ne_zero`, `hubNegPartialCorr_ten_vifs`,
   and `hubNegPartialCorr_ten_rescale_diag`.
4. **Linear regression reformulation**: `regCoeff`, `regErrorVar`, `regCoeff_eq_schur`,
   `gaussianCondMean_single_eq_sum_regCoeff`, `regErrorVar_inv_eq_gaussianCondCov`,
   `regCoeff_varPartCorrToPrec`, `regErrorVar_varPartCorrToPrec`, and `regCoeff_standardized`.

## Main declarations

- `penPrecObj`, `IsPenPrecEstimator`, `penDiagPartCorrObj`, `IsPenDiagPartCorrEstimator`,
  `penVifPartCorrObj`, `IsPenVifPartCorrEstimator`, `penPartCorrObj`, `IsPenPartCorrEstimator`
- `precLogLik_scaleMatrix`, `penPrecObj_scaleMatrix`, `varPartCorrLogLik_scaleMatrix`,
  `penVifPartCorrObj_scaleMatrix`, `isPenVifPartCorrEstimator_scaleMatrix_iff`,
  `penDiagPartCorrObj_log_scaleMatrix`, `isPenDiagPartCorrEstimator_log_scaleMatrix_iff`,
  `isPenPrecEstimator_diag_iff_two`, `glasso_not_scale_invariant`
- `abs_varPartCorrToPrec_mono_vif`, `pen_varPartCorrToPrec_mono_vif`,
  `pen_varPartCorrToPrec_anti_sigmaSq`, `pen_varPartCorrToPrec_mono_vif_of_signMono`,
  `pen_varPartCorrToPrec_anti_sigmaSq_of_signMono`, `varPartCorrToPrec_eq_self_iff_vif_eq_sigmaSq`,
  `hubNegPartialCorr`, `isCorrelationMatrix_hubNegPartialCorr`, `vif_hubNegPartialCorr_zero`,
  `vif_hubNegPartialCorr_ne_zero`, `hubNegPartialCorr_ten_vifs`
- `regCoeff`, `regErrorVar`, `regCoeff_eq_schur`, `gaussianCondMean_single_eq_sum_regCoeff`,
  `regErrorVar_inv_eq_gaussianCondCov`, `regCoeff_varPartCorrToPrec`,
  `regErrorVar_varPartCorrToPrec`, `regCoeff_standardized`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00288v1`): Section 1
(`lines 68, 73`), Section 5 (`lines 173–195`), Section 6.3
(`lines 232–238`), Section 7 (`lines 244, 254, 257`), Section 8
(`lines 270–274`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00288

open Matrix

private lemma diagonal_mul_diagonal_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ} (hb : ∀ i, b i ≠ 0) :
    diagonal b * diagonal (fun i ↦ (b i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hb i)]
  · simp [hij]

private lemma trace_scaleMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ} (hb : ∀ i, b i ≠ 0) (S Θ : Matrix ι ι ℝ) :
    (scaleMatrix b S * scaleMatrix (fun i ↦ (b i)⁻¹) Θ).trace = (S * Θ).trace := by
  rw [scaleMatrix_def, scaleMatrix_def]
  have h1 : diagonal b * S * diagonal b *
      (diagonal (fun i ↦ (b i)⁻¹) * Θ * diagonal (fun i ↦ (b i)⁻¹)) =
      diagonal b * (S * Θ * diagonal (fun i ↦ (b i)⁻¹)) := by
    calc diagonal b * S * diagonal b *
          (diagonal (fun i ↦ (b i)⁻¹) * Θ * diagonal (fun i ↦ (b i)⁻¹))
        = diagonal b * S * (diagonal b * diagonal (fun i ↦ (b i)⁻¹)) *
            Θ * diagonal (fun i ↦ (b i)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = diagonal b * (S * Θ * diagonal (fun i ↦ (b i)⁻¹)) := by
          rw [diagonal_mul_diagonal_inv hb, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : diagonal (fun i ↦ (b i)⁻¹) * diagonal b = 1 := by
    simpa only [inv_inv] using diagonal_mul_diagonal_inv (fun i ↦ inv_ne_zero (hb i))
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc (S * Θ), h2, Matrix.mul_one]

/-! ### 1. Penalised Likelihood Objectives and Estimators -/

section PenalizedObjectives

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Penalised precision log-likelihood objective
`l(\Theta \mid S) - \sum_i \mathrm{pen}_D(\Theta_{ii}) - \sum_{i < j} \mathrm{pen}(\Theta_{ij})`. -/
def penPrecObj (penD pen : ℝ → ℝ) (Θ S : Matrix ι ι ℝ) : ℝ :=
  precLogLik Θ S - ∑ i, penD (Θ i i) -
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), pen (Θ i j)

/-- Unfolding lemma for `penPrecObj`. -/
theorem penPrecObj_def (penD pen : ℝ → ℝ) (Θ S : Matrix ι ι ℝ) :
    penPrecObj penD pen Θ S =
      precLogLik Θ S - ∑ i, penD (Θ i i) -
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), pen (Θ i j) := (rfl)

/-- Rewriting `penPrecObj` using `Finset.Ioi` when `LocallyFiniteOrderTop ι` is available. -/
theorem penPrecObj_eq_sum_Ioi [LocallyFiniteOrderTop ι] (penD pen : ℝ → ℝ)
    (Θ S : Matrix ι ι ℝ) :
    penPrecObj penD pen Θ S =
      precLogLik Θ S - ∑ i, penD (Θ i i) - ∑ i, ∑ j ∈ Finset.Ioi i, pen (Θ i j) := by
  rw [penPrecObj_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i from by ext; simp]

/-- A matrix `\hat{\Theta} \succ 0` is a penalised precision estimator for `S` if it maximizes
`penPrecObj penD pen · S` over positive-definite matrices. -/
def IsPenPrecEstimator (penD pen : ℝ → ℝ) (S Θhat : Matrix ι ι ℝ) : Prop :=
  Θhat.PosDef ∧ ∀ Θ, Θ.PosDef → penPrecObj penD pen Θ S ≤ penPrecObj penD pen Θhat S

/-- Characterization of `IsPenPrecEstimator`. -/
@[simp, grind =]
theorem isPenPrecEstimator_iff (penD pen : ℝ → ℝ) (S Θhat : Matrix ι ι ℝ) :
    IsPenPrecEstimator penD pen S Θhat ↔
      Θhat.PosDef ∧ ∀ Θ, Θ.PosDef → penPrecObj penD pen Θ S ≤ penPrecObj penD pen Θhat S :=
  Iff.rfl

/-- Penalised `(\theta, \Delta)` log-likelihood objective
`l(\theta, \Delta \mid S) - \sum_i \mathrm{pen}_D(\theta_i) -`
`\sum_{i < j} \mathrm{pen}(\Delta_{ij})`. -/
def penDiagPartCorrObj (penD pen : ℝ → ℝ) (θ : ι → ℝ) (Δ S : Matrix ι ι ℝ) : ℝ :=
  diagPartCorrLogLik θ Δ S - ∑ i, penD (θ i) -
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), pen (Δ i j)

/-- Unfolding lemma for `penDiagPartCorrObj`. -/
theorem penDiagPartCorrObj_def (penD pen : ℝ → ℝ) (θ : ι → ℝ) (Δ S : Matrix ι ι ℝ) :
    penDiagPartCorrObj penD pen θ Δ S =
      diagPartCorrLogLik θ Δ S - ∑ i, penD (θ i) -
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), pen (Δ i j) := (rfl)

/-- A pair `(\hat{\theta}, \hat{\Delta})` is a penalised `(\theta, \Delta)` estimator for `S`. -/
def IsPenDiagPartCorrEstimator (penD pen : ℝ → ℝ) (S : Matrix ι ι ℝ)
    (θHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ) : Prop :=
  (∀ i, 0 < θHat i) ∧ IsCorrelationMatrix ΔHat ∧
    ∀ θ Δ, (∀ i, 0 < θ i) → IsCorrelationMatrix Δ →
      penDiagPartCorrObj penD pen θ Δ S ≤ penDiagPartCorrObj penD pen θHat ΔHat S

/-- Characterization of `IsPenDiagPartCorrEstimator`. -/
@[simp, grind =]
theorem isPenDiagPartCorrEstimator_iff (penD pen : ℝ → ℝ) (S : Matrix ι ι ℝ)
    (θHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ) :
    IsPenDiagPartCorrEstimator penD pen S θHat ΔHat ↔
      (∀ i, 0 < θHat i) ∧ IsCorrelationMatrix ΔHat ∧
        ∀ θ Δ, (∀ i, 0 < θ i) → IsCorrelationMatrix Δ →
          penDiagPartCorrObj penD pen θ Δ S ≤ penDiagPartCorrObj penD pen θHat ΔHat S :=
  Iff.rfl

/-- Penalised `(\sigma^2, \Delta)` log-likelihood objective with VIF penalty `penD` and partial
correlation penalty `pen`. -/
def penVifPartCorrObj (penD pen : ℝ → ℝ) (σSq : ι → ℝ) (Δ S : Matrix ι ι ℝ) : ℝ :=
  varPartCorrLogLik σSq Δ S - ∑ i, penD (vif Δ i) -
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), pen (Δ i j)

/-- Unfolding lemma for `penVifPartCorrObj`. -/
theorem penVifPartCorrObj_def (penD pen : ℝ → ℝ) (σSq : ι → ℝ) (Δ S : Matrix ι ι ℝ) :
    penVifPartCorrObj penD pen σSq Δ S =
      varPartCorrLogLik σSq Δ S - ∑ i, penD (vif Δ i) -
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), pen (Δ i j) := (rfl)

/-- A pair `(\hat{\sigma}^2, \hat{\Delta})` is a penalised `(\sigma^2, \Delta)` estimator. -/
def IsPenVifPartCorrEstimator (penD pen : ℝ → ℝ) (S : Matrix ι ι ℝ)
    (σSqHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ) : Prop :=
  (∀ i, 0 < σSqHat i) ∧ IsCorrelationMatrix ΔHat ∧
    ∀ σSq Δ, (∀ i, 0 < σSq i) → IsCorrelationMatrix Δ →
      penVifPartCorrObj penD pen σSq Δ S ≤ penVifPartCorrObj penD pen σSqHat ΔHat S

/-- Characterization of `IsPenVifPartCorrEstimator`. -/
@[simp, grind =]
theorem isPenVifPartCorrEstimator_iff (penD pen : ℝ → ℝ) (S : Matrix ι ι ℝ)
    (σSqHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ) :
    IsPenVifPartCorrEstimator penD pen S σSqHat ΔHat ↔
      (∀ i, 0 < σSqHat i) ∧ IsCorrelationMatrix ΔHat ∧
        ∀ σSq Δ, (∀ i, 0 < σSq i) → IsCorrelationMatrix Δ →
          penVifPartCorrObj penD pen σSq Δ S ≤ penVifPartCorrObj penD pen σSqHat ΔHat S :=
  Iff.rfl

/-- Partial-correlation penalised log-likelihood objective (`penD = 0`, e.g. PCGLASSO). -/
def penPartCorrObj (pen : ℝ → ℝ) (σSq : ι → ℝ) (Δ S : Matrix ι ι ℝ) : ℝ :=
  penVifPartCorrObj (fun _ ↦ 0) pen σSq Δ S

/-- Unfolding lemma for `penPartCorrObj`. -/
theorem penPartCorrObj_def (pen : ℝ → ℝ) (σSq : ι → ℝ) (Δ S : Matrix ι ι ℝ) :
    penPartCorrObj pen σSq Δ S = penVifPartCorrObj (fun _ ↦ 0) pen σSq Δ S := (rfl)

/-- Explicit expression for `penPartCorrObj` in terms of `varPartCorrLogLik`. -/
theorem penPartCorrObj_eq_varPartCorrLogLik (pen : ℝ → ℝ) (σSq : ι → ℝ) (Δ S : Matrix ι ι ℝ) :
    penPartCorrObj pen σSq Δ S =
      varPartCorrLogLik σSq Δ S - ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), pen (Δ i j) := by
  simp [penPartCorrObj_def, penVifPartCorrObj_def]

/-- Estimator predicate for off-diagonal partial correlation penalisation (`penD = 0`). -/
def IsPenPartCorrEstimator (pen : ℝ → ℝ) (S : Matrix ι ι ℝ)
    (σSqHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ) : Prop :=
  IsPenVifPartCorrEstimator (fun _ ↦ 0) pen S σSqHat ΔHat

/-- Characterization of `IsPenPartCorrEstimator`. -/
@[simp, grind =]
theorem isPenPartCorrEstimator_iff (pen : ℝ → ℝ) (S : Matrix ι ι ℝ)
    (σSqHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ) :
    IsPenPartCorrEstimator pen S σSqHat ΔHat ↔
      (∀ i, 0 < σSqHat i) ∧ IsCorrelationMatrix ΔHat ∧
        ∀ σSq Δ, (∀ i, 0 < σSq i) → IsCorrelationMatrix Δ →
          penPartCorrObj pen σSq Δ S ≤ penPartCorrObj pen σSqHat ΔHat S :=
  Iff.rfl

/-- Bridge between `(σ^2, Δ)` PCGLASSO and `(θ, Δ)` PCGLASSO (`θ_i = ψ_i / σ_i^2`). -/
theorem penPartCorrObj_eq_penDiagPartCorrObj (pen : ℝ → ℝ) {σSq : ι → ℝ}
    (hσ : ∀ i, 0 < σSq i) {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) (S : Matrix ι ι ℝ) :
    penPartCorrObj pen σSq Δ S =
      penDiagPartCorrObj (fun _ ↦ 0) pen (fun i ↦ vif Δ i / σSq i) Δ S := by
  have hvif : ∀ i, 0 < vif Δ i := fun i ↦ by rw [vif_def]; exact hΔ.posDef.inv.diag_pos
  have hθ : ∀ i, 0 < vif Δ i / σSq i := fun i ↦ div_pos (hvif i) (hσ i)
  have hprec : diagPartCorrToPrec (fun i ↦ vif Δ i / σSq i) Δ = varPartCorrToPrec σSq Δ := by
    ext i j
    rw [diagPartCorrToPrec_apply, prec_offDiag_decomposition σSq hΔ.posDef,
      Real.sqrt_div (hvif i).le, Real.sqrt_div (hvif j).le, Real.sqrt_mul (hvif i).le]; ring
  rw [penPartCorrObj_eq_varPartCorrLogLik, penDiagPartCorrObj_def]
  simp only [Finset.sum_const_zero, sub_zero]
  rw [varPartCorrLogLik_eq_precLogLik hσ hΔ.posDef S,
    diagPartCorrLogLik_eq_precLogLik hθ hΔ.posDef S, hprec]

end PenalizedObjectives

/-! ### 2. Scale Invariance vs. GLASSO Scale Non-Invariance -/

section LogLikScaleInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive diagonal rescaling of `precLogLik`:
`l(b^{-1} \Theta b^{-1} \mid b S b) = l(\Theta \mid S) - 2 \sum_i \log b_i`. -/
theorem precLogLik_scaleMatrix {Θ : Matrix ι ι ℝ} (hΘ : Θ.det ≠ 0) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) (S : Matrix ι ι ℝ) :
    precLogLik (scaleMatrix (fun i ↦ (b i)⁻¹) Θ) (scaleMatrix b S) =
      precLogLik Θ S - 2 * ∑ i, Real.log (b i) := by
  have hb_ne : ∀ i, b i ≠ 0 := fun i ↦ (hb i).ne'
  have hdet : (scaleMatrix (fun i ↦ (b i)⁻¹) Θ).det =
      (∏ i, (b i)⁻¹) * Θ.det * (∏ i, (b i)⁻¹) := by
    rw [scaleMatrix_def, det_mul, det_mul, det_diagonal]
  have hprod_ne : (∏ i : ι, (b i)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hb_ne i)
  have hlog : Real.log (scaleMatrix (fun i ↦ (b i)⁻¹) Θ).det =
      Real.log Θ.det - 2 * ∑ i, Real.log (b i) := by
    rw [hdet, Real.log_mul (mul_ne_zero hprod_ne hΘ) hprod_ne, Real.log_mul hprod_ne hΘ,
      Real.log_prod fun i _ ↦ inv_ne_zero (hb_ne i)]
    simp only [Real.log_inv, Finset.sum_neg_distrib]; ring
  rw [precLogLik_def, precLogLik_def, hlog, trace_scaleMatrix_mul hb_ne S Θ]; ring

/-- Positive diagonal rescaling of `varPartCorrLogLik` shifts by `-2 \sum_i \log b_i`. -/
theorem varPartCorrLogLik_scaleMatrix {b σSq : ι → ℝ} (hb : ∀ i, 0 < b i) (hσ : ∀ i, 0 < σSq i)
    {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) (S : Matrix ι ι ℝ) :
    varPartCorrLogLik (fun i ↦ b i ^ 2 * σSq i) Δ (scaleMatrix b S) =
      varPartCorrLogLik σSq Δ S - 2 * ∑ i, Real.log (b i) := by
  have hσ' : ∀ i, 0 < b i ^ 2 * σSq i := fun i ↦ mul_pos (sq_pos_of_pos (hb i)) (hσ i)
  have hprec : varPartCorrToPrec (fun i ↦ b i ^ 2 * σSq i) Δ =
      scaleMatrix (fun i ↦ (b i)⁻¹) (varPartCorrToPrec σSq Δ) := by
    ext i j
    rw [prec_offDiag_decomposition _ hΔ, scaleMatrix_apply, prec_offDiag_decomposition σSq hΔ,
      Real.sqrt_mul (sq_nonneg (b i)), Real.sqrt_mul (sq_nonneg (b j)),
      Real.sqrt_sq (hb i).le, Real.sqrt_sq (hb j).le]; ring
  rw [varPartCorrLogLik_eq_precLogLik hσ' hΔ (scaleMatrix b S), hprec,
    precLogLik_scaleMatrix (varPartCorrToPrec_posDef hσ hΔ).det_pos.ne' hb S,
    varPartCorrLogLik_eq_precLogLik hσ hΔ S]

end LogLikScaleInvariance

section ScaleInvariance

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Positive diagonal rescaling formula for `penPrecObj`. -/
theorem penPrecObj_scaleMatrix (penD pen : ℝ → ℝ) {Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef)
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) (S : Matrix ι ι ℝ) :
    penPrecObj penD pen (scaleMatrix (fun i ↦ (b i)⁻¹) Θ) (scaleMatrix b S) =
      precLogLik Θ S - 2 * ∑ i, Real.log (b i) -
        ∑ i, penD (Θ i i / b i ^ 2) -
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), pen (Θ i j / (b i * b j)) := by
  have hdiag : (∑ i, penD (scaleMatrix (fun k ↦ (b k)⁻¹) Θ i i)) =
      ∑ i, penD (Θ i i / b i ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [scaleMatrix_apply]; congr 1; ring
  have hoff : (∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        pen (scaleMatrix (fun k ↦ (b k)⁻¹) Θ i j)) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), pen (Θ i j / (b i * b j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [scaleMatrix_apply]; congr 1; ring
  rw [penPrecObj_def, precLogLik_scaleMatrix hΘ.det_pos.ne' hb S, hdiag, hoff]

/-- Positive diagonal rescaling shifts `penVifPartCorrObj` by `-2 \sum_i \log b_i`. -/
theorem penVifPartCorrObj_scaleMatrix (penD pen : ℝ → ℝ) {b σSq : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hσ : ∀ i, 0 < σSq i) {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) (S : Matrix ι ι ℝ) :
    penVifPartCorrObj penD pen (fun i ↦ b i ^ 2 * σSq i) Δ (scaleMatrix b S) =
      penVifPartCorrObj penD pen σSq Δ S - 2 * ∑ i, Real.log (b i) := by
  rw [penVifPartCorrObj_def, penVifPartCorrObj_def, varPartCorrLogLik_scaleMatrix hb hσ hΔ S]; ring

/-- **Scale invariance of penalized `(\sigma^2, \Delta)` estimators**: `\hat{\Delta}` (and hence
the selected graph) is invariant under positive diagonal rescaling `b_i > 0`. -/
theorem isPenVifPartCorrEstimator_scaleMatrix_iff (penD pen : ℝ → ℝ) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) (S : Matrix ι ι ℝ) (σSqHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ) :
    IsPenVifPartCorrEstimator penD pen (scaleMatrix b S) (fun i ↦ b i ^ 2 * σSqHat i) ΔHat ↔
      IsPenVifPartCorrEstimator penD pen S σSqHat ΔHat := by
  constructor
  · rintro ⟨hσHat', hΔHat, hmax⟩
    have hσHat : ∀ i, 0 < σSqHat i := fun i ↦ pos_of_mul_pos_right (hσHat' i) (sq_nonneg (b i))
    refine ⟨hσHat, hΔHat, fun σSq Δ hσ hΔ ↦ ?_⟩
    have hle := hmax (fun i ↦ b i ^ 2 * σSq i) Δ
      (fun i ↦ mul_pos (sq_pos_of_pos (hb i)) (hσ i)) hΔ
    rw [penVifPartCorrObj_scaleMatrix penD pen hb hσ hΔ.posDef S,
      penVifPartCorrObj_scaleMatrix penD pen hb hσHat hΔHat.posDef S] at hle
    linarith
  · rintro ⟨hσHat, hΔHat, hmax⟩
    refine ⟨fun i ↦ mul_pos (sq_pos_of_pos (hb i)) (hσHat i), hΔHat, fun σSq Δ hσ hΔ ↦ ?_⟩
    have hσ_un : ∀ i, 0 < (b i)⁻¹ ^ 2 * σSq i :=
      fun i ↦ mul_pos (sq_pos_of_pos (inv_pos.mpr (hb i))) (hσ i)
    have hσ_eq : (fun i ↦ b i ^ 2 * ((b i)⁻¹ ^ 2 * σSq i)) = σSq := by
      ext i; field_simp [(hb i).ne']
    have hle := hmax (fun i ↦ (b i)⁻¹ ^ 2 * σSq i) Δ hσ_un hΔ
    have hobj1 := penVifPartCorrObj_scaleMatrix penD pen hb hσ_un hΔ.posDef S
    rw [hσ_eq] at hobj1
    have hobj2 := penVifPartCorrObj_scaleMatrix penD pen hb hσHat hΔHat.posDef S
    linarith

/-- Positive diagonal rescaling shifts `penPartCorrObj` by `-2 \sum_i \log b_i`. -/
theorem penPartCorrObj_scaleMatrix (pen : ℝ → ℝ) {b σSq : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hσ : ∀ i, 0 < σSq i) {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) (S : Matrix ι ι ℝ) :
    penPartCorrObj pen (fun i ↦ b i ^ 2 * σSq i) Δ (scaleMatrix b S) =
      penPartCorrObj pen σSq Δ S - 2 * ∑ i, Real.log (b i) :=
  penVifPartCorrObj_scaleMatrix (fun _ ↦ 0) pen hb hσ hΔ S

/-- **Scale invariance of PCGLASSO**: `\hat{\Delta}` is invariant under `b_i > 0`. -/
theorem isPenPartCorrEstimator_scaleMatrix_iff (pen : ℝ → ℝ) {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (S : Matrix ι ι ℝ) (σSqHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ) :
    IsPenPartCorrEstimator pen (scaleMatrix b S) (fun i ↦ b i ^ 2 * σSqHat i) ΔHat ↔
      IsPenPartCorrEstimator pen S σSqHat ΔHat :=
  isPenVifPartCorrEstimator_scaleMatrix_iff (fun _ ↦ 0) pen hb S σSqHat ΔHat

/-- Logarithmic diagonal penalty shift: with `penD t = c * Real.log t`, rescaling
`S ↦ b S b` and `θ_i ↦ (b_i)⁻¹ ^ 2 * θ_i` shifts `penDiagPartCorrObj` by
`2 * (c - 1) * ∑ i, Real.log (b i)`. -/
theorem penDiagPartCorrObj_log_scaleMatrix (c : ℝ) (pen : ℝ → ℝ) {b θ : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hθ : ∀ i, 0 < θ i) (Δ S : Matrix ι ι ℝ) :
    penDiagPartCorrObj (fun t ↦ c * Real.log t) pen (fun i ↦ (b i)⁻¹ ^ 2 * θ i) Δ
        (scaleMatrix b S) =
      penDiagPartCorrObj (fun t ↦ c * Real.log t) pen θ Δ S +
        2 * (c - 1) * ∑ i, Real.log (b i) := by
  have hb_ne : ∀ i, b i ≠ 0 := fun i ↦ (hb i).ne'
  have hlog_entry : ∀ i, Real.log ((b i)⁻¹ ^ 2 * θ i) = Real.log (θ i) - 2 * Real.log (b i) :=
    fun i ↦ by
      rw [Real.log_mul (sq_pos_of_pos (inv_pos.mpr (hb i))).ne' (hθ i).ne', Real.log_pow,
        Real.log_inv]
      push_cast; ring
  have hsum_log : (∑ i, Real.log ((b i)⁻¹ ^ 2 * θ i)) =
      (∑ i, Real.log (θ i)) - 2 * ∑ i, Real.log (b i) := by
    simp_rw [hlog_entry, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_pen : (∑ i, c * Real.log ((b i)⁻¹ ^ 2 * θ i)) =
      (∑ i, c * Real.log (θ i)) - 2 * c * ∑ i, Real.log (b i) := by
    simp_rw [hlog_entry, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hprec : diagPartCorrToPrec (fun i ↦ (b i)⁻¹ ^ 2 * θ i) Δ =
      scaleMatrix (fun i ↦ (b i)⁻¹) (diagPartCorrToPrec θ Δ) := by
    ext i j
    rw [diagPartCorrToPrec_apply, scaleMatrix_apply, diagPartCorrToPrec_apply,
      Real.sqrt_mul (sq_nonneg (b i)⁻¹), Real.sqrt_mul (sq_nonneg (b j)⁻¹),
      Real.sqrt_sq (inv_pos.mpr (hb i)).le, Real.sqrt_sq (inv_pos.mpr (hb j)).le]; ring
  rw [penDiagPartCorrObj_def, diagPartCorrLogLik_def, penDiagPartCorrObj_def,
    diagPartCorrLogLik_def, hprec, trace_scaleMatrix_mul hb_ne S, hsum_log, hsum_pen]; ring

/-- **Scale invariance under logarithmic diagonal penalty** (`penD t = c * Real.log t`). -/
theorem isPenDiagPartCorrEstimator_log_scaleMatrix_iff (c : ℝ) (pen : ℝ → ℝ) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) (S : Matrix ι ι ℝ) (θHat : ι → ℝ) (ΔHat : Matrix ι ι ℝ) :
    IsPenDiagPartCorrEstimator (fun t ↦ c * Real.log t) pen (scaleMatrix b S)
        (fun i ↦ (b i)⁻¹ ^ 2 * θHat i) ΔHat ↔
      IsPenDiagPartCorrEstimator (fun t ↦ c * Real.log t) pen S θHat ΔHat := by
  constructor
  · rintro ⟨hθHat', hΔHat, hmax⟩
    have hθHat : ∀ i, 0 < θHat i := fun i ↦ pos_of_mul_pos_right (hθHat' i) (sq_nonneg (b i)⁻¹)
    refine ⟨hθHat, hΔHat, fun θ Δ hθ hΔ ↦ ?_⟩
    have hle := hmax (fun i ↦ (b i)⁻¹ ^ 2 * θ i) Δ
      (fun i ↦ mul_pos (sq_pos_of_pos (inv_pos.mpr (hb i))) (hθ i)) hΔ
    rw [penDiagPartCorrObj_log_scaleMatrix c pen hb hθ Δ S,
      penDiagPartCorrObj_log_scaleMatrix c pen hb hθHat ΔHat S] at hle
    linarith
  · rintro ⟨hθHat, hΔHat, hmax⟩
    refine ⟨fun i ↦ mul_pos (sq_pos_of_pos (inv_pos.mpr (hb i))) (hθHat i), hΔHat,
      fun θ Δ hθ hΔ ↦ ?_⟩
    have hθ_un : ∀ i, 0 < b i ^ 2 * θ i := fun i ↦ mul_pos (sq_pos_of_pos (hb i)) (hθ i)
    have hθ_eq : (fun i ↦ (b i)⁻¹ ^ 2 * (b i ^ 2 * θ i)) = θ := by
      ext i; field_simp [(hb i).ne']
    have hle := hmax (fun i ↦ b i ^ 2 * θ i) Δ hθ_un hΔ
    have hobj1 := penDiagPartCorrObj_log_scaleMatrix c pen hb hθ_un Δ S
    rw [hθ_eq] at hobj1
    have hobj2 := penDiagPartCorrObj_log_scaleMatrix c pen hb hθHat ΔHat S
    linarith

private lemma finTwo_posDef_of_diag_offDiag {a d t : ℝ} (ha : 0 < a) (hdet : t ^ 2 < a * d) :
    (Matrix.of ![![a, t], ![t, d]]).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, t], ![t, d]]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
  have hq : star x ⬝ᵥ M.mulVec x =
      a * (x 0 + (t / a) * x 1) ^ 2 + (d - t ^ 2 / a) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [ha.ne']; ring
  have hrem : 0 < d - t ^ 2 / a := by rw [sub_pos, div_lt_iff₀ ha]; linarith
  rw [hq]
  by_cases hx1 : x 1 = 0
  · rw [hx1]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; exact mul_pos ha (sq_pos_of_ne_zero (hx_ne.resolve_right (not_not.mpr hx1)))
  · linarith [mul_nonneg ha.le (sq_nonneg (x 0 + (t / a) * x 1)),
      mul_pos hrem (sq_pos_of_ne_zero hx1)]

private lemma penPrecObj_glasso_finTwo_eq (lam : ℝ) (Θ S : Matrix (Fin 2) (Fin 2) ℝ) :
    penPrecObj (fun _ ↦ 0) (fun x ↦ lam * |x|) Θ S =
      Real.log Θ.det - (S 0 0 * Θ 0 0 + S 0 1 * Θ 1 0 + S 1 0 * Θ 0 1 + S 1 1 * Θ 1 1) -
        lam * |Θ 0 1| := by
  have hoff : (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), lam * |Θ i j|) =
      lam * |Θ 0 1| := by
    rw [Fin.sum_univ_two,
      show Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} from by
        ext j; fin_cases j <;> decide,
      show Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ from by
        ext j; fin_cases j <;> decide]
    simp
  have htr : (S * Θ).trace = S 0 0 * Θ 0 0 + S 0 1 * Θ 1 0 + S 1 0 * Θ 0 1 + S 1 1 * Θ 1 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [penPrecObj_def, precLogLik_def, hoff, htr]; simp

private lemma penPrecObj_glasso_finTwo_sub_diag {S Θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) (hΘ : Θ.PosDef) (lam : ℝ) :
    let Θ₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ (S i i)⁻¹
    Θ₀.PosDef ∧ Θ₀⁻¹ = diagonal (fun i ↦ S i i) ∧
      penPrecObj (fun _ ↦ 0) (fun x ↦ lam * |x|) Θ S -
          penPrecObj (fun _ ↦ 0) (fun x ↦ lam * |x|) Θ₀ S =
        (Real.log Θ.det - Real.log Θ₀.det - (Θ₀⁻¹ * (Θ - Θ₀)).trace) +
          (-(2 * S 0 1 * Θ 0 1) - lam * |Θ 0 1|) := by
  intro Θ₀
  have hΘ₀ : Θ₀.PosDef := Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr hS.diag_pos
  have hS10 : S 1 0 = S 0 1 := by simpa [star_trivial] using hS.isHermitian.apply 0 1
  have hΘ10 : Θ 1 0 = Θ 0 1 := by simpa [star_trivial] using hΘ.isHermitian.apply 0 1
  have hΘ₀_inv : Θ₀⁻¹ = diagonal fun i ↦ S i i := Matrix.inv_eq_right_inv (by
    simpa only [inv_inv] using diagonal_mul_diagonal_inv (b := fun i : Fin 2 ↦ (S i i)⁻¹)
      fun _ ↦ inv_ne_zero hS.diag_pos.ne')
  have htr_diff : (Θ₀⁻¹ * (Θ - Θ₀)).trace = S 0 0 * Θ 0 0 + S 1 1 * Θ 1 1 - 2 := by
    rw [hΘ₀_inv]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, Θ₀, Fin.sum_univ_two]
    rw [mul_sub, mul_sub, mul_inv_cancel₀ hS.diag_pos.ne', mul_inv_cancel₀ hS.diag_pos.ne']; ring
  have hobj_0 : penPrecObj (fun _ ↦ 0) (fun x ↦ lam * |x|) Θ₀ S = Real.log Θ₀.det - 2 := by
    rw [penPrecObj_glasso_finTwo_eq]; simp [Θ₀, mul_inv_cancel₀ hS.diag_pos.ne']; norm_num
  refine ⟨hΘ₀, hΘ₀_inv, ?_⟩
  rw [penPrecObj_glasso_finTwo_eq, hobj_0, htr_diff, hS10, hΘ10]; ring

private lemma glasso_finTwo_pen_nonpos {a lam x : ℝ} (hle : 2 * |a| ≤ lam) :
    -(2 * a * x) - lam * |x| ≤ 0 := by
  have h1 : -(2 * a * x) ≤ 2 * |a| * |x| := by
    simpa [abs_mul, mul_assoc] using neg_le_abs (2 * a * x)
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (abs_nonneg x)]

/-- When `2 * |S 0 1| ≤ lam`, `diagonal (fun i ↦ (S i i)⁻¹)` is the unique GLASSO maximizer
(without diagonal penalty) for positive-definite `2×2` `S`. -/
theorem isPenPrecEstimator_eq_diag_of_two_le {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {lam : ℝ} (hle : 2 * |S 0 1| ≤ lam) {Θhat : Matrix (Fin 2) (Fin 2) ℝ}
    (hhat : IsPenPrecEstimator (fun _ ↦ 0) (fun x ↦ lam * |x|) S Θhat) :
    Θhat = diagonal fun i ↦ (S i i)⁻¹ := by
  by_contra hne
  obtain ⟨hΘ₀, _, hsub⟩ := penPrecObj_glasso_finTwo_sub_diag hS hhat.1 lam
  have hlog := Matrix.log_det_lt_add_trace_mul_sub hΘ₀ hhat.1 (Ne.symm hne)
  have hpen := glasso_finTwo_pen_nonpos (x := Θhat 0 1) hle
  exact absurd (hhat.2 _ hΘ₀) (by linarith : ¬ _ ≤ _)

private lemma exists_perturbation_gt_diag {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {lam : ℝ} (hlt : lam < 2 * |S 0 1|) :
    ∃ Θ : Matrix (Fin 2) (Fin 2) ℝ, Θ.PosDef ∧
      penPrecObj (fun _ ↦ 0) (fun x ↦ lam * |x|) (diagonal fun i ↦ (S i i)⁻¹) S <
        penPrecObj (fun _ ↦ 0) (fun x ↦ lam * |x|) Θ S := by
  let Θ₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ (S i i)⁻¹
  let C : ℝ := S 0 0 * S 1 1
  have hS00 : 0 < S 0 0 := hS.diag_pos
  have hS11 : 0 < S 1 1 := hS.diag_pos
  have hC : 0 < C := mul_pos hS00 hS11
  let δ : ℝ := 2 * |S 0 1| - lam
  have hδ : 0 < δ := sub_pos.mpr hlt
  let ε : ℝ := min (1 / (2 * Real.sqrt C)) (δ / (4 * C))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hCε2 : C * ε ^ 2 ≤ 1 / 4 := by
    have h1 : ε ^ 2 ≤ (1 / (2 * Real.sqrt C)) ^ 2 :=
      sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans hε_pos.le) (min_le_left _ _)
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hC.le] at h1
    calc C * ε ^ 2 ≤ C * (1 / (2 ^ 2 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = 1 / 4 := by field_simp [hC.ne']; norm_num
  let t : ℝ := if 0 ≤ S 0 1 then -ε else ε
  have ht_abs : |t| = ε := by by_cases hs : 0 ≤ S 0 1 <;> simp [t, hs, abs_of_pos hε_pos]
  have ht_sq : t ^ 2 = ε ^ 2 := by by_cases hs : 0 ≤ S 0 1 <;> simp [t, hs]
  have ht_sign : -(2 * S 0 1 * t) = 2 * |S 0 1| * ε := by
    by_cases hs : 0 ≤ S 0 1
    · simp [t, hs, abs_of_nonneg hs]
    · simp [t, hs, abs_of_neg (lt_of_not_ge hs)]
  let Θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(S 0 0)⁻¹, t], ![t, (S 1 1)⁻¹]]
  have hΘ_pd : Θ.PosDef := by
    refine finTwo_posDef_of_diag_offDiag (inv_pos.mpr hS00) ?_
    have hinv_eq : (S 0 0)⁻¹ * (S 1 1)⁻¹ = C⁻¹ := by
      dsimp only [C]; rw [_root_.mul_inv_rev, mul_comm]
    rw [ht_sq, hinv_eq, show ε ^ 2 = C⁻¹ * (C * ε ^ 2) by field_simp [hC.ne']]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (by linarith : C * ε ^ 2 < 1) (inv_pos.mpr hC)
  obtain ⟨_, hΘ₀_inv, hsub⟩ := penPrecObj_glasso_finTwo_sub_diag hS hΘ_pd lam
  have hdet_Θ : Θ.det = (S 0 0)⁻¹ * (S 1 1)⁻¹ * (1 - C * ε ^ 2) := by
    rw [Matrix.det_fin_two]
    simp only [Θ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← sq, ht_sq]
    dsimp only [C]; field_simp [hS00.ne', hS11.ne']
  have hdet_Θ₀ : Θ₀.det = (S 0 0)⁻¹ * (S 1 1)⁻¹ := by rw [Matrix.det_fin_two]; simp [Θ₀]
  have h1Cε : 0 < 1 - C * ε ^ 2 := by linarith
  have hlog_lb : Real.log Θ.det - Real.log Θ₀.det ≥ -2 * C * ε ^ 2 := by
    rw [hdet_Θ, hdet_Θ₀,
      Real.log_mul (mul_ne_zero (inv_ne_zero hS00.ne') (inv_ne_zero hS11.ne')) h1Cε.ne']
    have hlog1 := Real.one_sub_inv_le_log_of_pos h1Cε
    have halg : -2 * C * ε ^ 2 ≤ 1 - (1 - C * ε ^ 2)⁻¹ := by
      rw [show 1 - (1 - C * ε ^ 2)⁻¹ = -(C * ε ^ 2) / (1 - C * ε ^ 2) by
        field_simp [h1Cε.ne']; ring, le_div_iff₀ h1Cε]
      nlinarith [mul_nonneg hC.le (sq_nonneg ε)]
    linarith
  have htr0 : (Θ₀⁻¹ * (Θ - Θ₀)).trace = 0 := by
    rw [hΘ₀_inv]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Θ, Θ₀, Fin.sum_univ_two]
  have h2Cε : 2 * C * ε ≤ δ / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans_eq (by field_simp [hC.ne']; ring)
  have hcomb : 0 < ε * (δ - 2 * C * ε) := mul_pos hε_pos (by linarith)
  rw [show Θ 0 1 = t from rfl, ht_abs, htr0, sub_zero] at hsub
  have hmul : -2 * C * ε ^ 2 + (2 * |S 0 1| * ε - lam * ε) = ε * (δ - 2 * C * ε) := by
    dsimp only [δ]; ring
  exact ⟨Θ, hΘ_pd, by linarith [hsub, hlog_lb, ht_sign]⟩

/-- **Exact `2×2` GLASSO diagonal-selection threshold**: for `S.PosDef` and GLASSO without
diagonal penalty (`penD = 0`, `pen x = lam * |x|`), `diagonal (fun i ↦ (S i i)⁻¹)` is a
maximizer iff `2 * |S 0 1| ≤ lam`. -/
theorem isPenPrecEstimator_diag_iff_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (lam : ℝ) :
    IsPenPrecEstimator (fun _ ↦ 0) (fun x ↦ lam * |x|) S (diagonal fun i ↦ (S i i)⁻¹) ↔
      2 * |S 0 1| ≤ lam := by
  constructor
  · intro hmax; by_contra hlt; push Not at hlt
    obtain ⟨Θ, hΘ, hgt⟩ := exists_perturbation_gt_diag hS hlt
    exact absurd (hmax.2 Θ hΘ) hgt.not_ge
  · intro hle
    have hΘ₀ : (diagonal fun i : Fin 2 ↦ (S i i)⁻¹).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr hS.diag_pos
    refine ⟨hΘ₀, fun Θ hΘ ↦ ?_⟩
    obtain ⟨_, _, hsub⟩ := penPrecObj_glasso_finTwo_sub_diag hS hΘ lam
    have hlog := Matrix.log_det_le_add_trace_mul_sub hΘ₀ hΘ
    have hpen := glasso_finTwo_pen_nonpos (x := Θ 0 1) hle
    linarith

/-- If `lam < 2 * |S 0 1|` (`S.PosDef`), any GLASSO maximizer `Θhat` has `Θhat 0 1 ≠ 0`. -/
theorem isPenPrecEstimator_offDiag_ne_zero_of_lt_two {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {lam : ℝ} (hlt : lam < 2 * |S 0 1|) {Θhat : Matrix (Fin 2) (Fin 2) ℝ}
    (hhat : IsPenPrecEstimator (fun _ ↦ 0) (fun x ↦ lam * |x|) S Θhat) :
    Θhat 0 1 ≠ 0 := by
  intro hzero
  obtain ⟨hΘ₀, _, hsub⟩ := penPrecObj_glasso_finTwo_sub_diag hS hhat.1 lam
  have hlog := Matrix.log_det_le_add_trace_mul_sub hΘ₀ hhat.1
  have hle_0 : penPrecObj (fun _ ↦ 0) (fun x ↦ lam * |x|) Θhat S ≤
      penPrecObj (fun _ ↦ 0) (fun x ↦ lam * |x|) (diagonal fun i ↦ (S i i)⁻¹) S := by
    rw [hzero] at hsub; simp only [mul_zero, neg_zero, abs_zero, sub_zero, add_zero] at hsub
    linarith
  obtain ⟨Θ, hΘ, hgt⟩ := exists_perturbation_gt_diag hS hlt
  exact absurd (hhat.2 Θ hΘ) (lt_of_le_of_lt hle_0 hgt).not_ge

/-- **GLASSO scale non-invariance witness**: for `S = ![![1, 1/2], ![1/2, 1]]` and `λ = 3/2`,
unscaled `S` uniquely selects the diagonal precision matrix (`Θhat 0 1 = 0`), whereas after
positive diagonal rescaling `b = ![1, 2]`, `scaleMatrix b S` admits no diagonal GLASSO maximizer
(every maximizer satisfies `Θhat 0 1 ≠ 0`). -/
theorem glasso_not_scale_invariant :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]
    let b : Fin 2 → ℝ := ![1, 2]
    let lam : ℝ := 3 / 2
    S.PosDef ∧ (scaleMatrix b S).PosDef ∧
      IsPenPrecEstimator (fun _ ↦ 0) (fun x ↦ lam * |x|) S (diagonal fun i ↦ (S i i)⁻¹) ∧
      (∀ Θhat, IsPenPrecEstimator (fun _ ↦ 0) (fun x ↦ lam * |x|) S Θhat → Θhat 0 1 = 0) ∧
      ¬ IsPenPrecEstimator (fun _ ↦ 0) (fun x ↦ lam * |x|) (scaleMatrix b S)
          (diagonal fun i ↦ (scaleMatrix b S i i)⁻¹) ∧
      (∀ Θhat, IsPenPrecEstimator (fun _ ↦ 0) (fun x ↦ lam * |x|) (scaleMatrix b S) Θhat →
        Θhat 0 1 ≠ 0) := by
  intro S b lam
  have hS : S.PosDef := finTwo_posDef_of_diag_offDiag one_pos (by norm_num)
  have hb_ne : ∀ i : Fin 2, b i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [b]
  have hbS : (scaleMatrix b S).PosDef := PosDef.scaleMatrix hS hb_ne
  have hS01 : 2 * |S 0 1| ≤ lam := by
    have h : S 0 1 = 1 / 2 := rfl
    rw [h]; norm_num [lam]
  have hbS01 : lam < 2 * |(scaleMatrix b S) 0 1| := by
    have h : (scaleMatrix b S) 0 1 = 1 := by simp [scaleMatrix_apply, S, b]
    rw [h]; norm_num [lam]
  refine ⟨hS, hbS, (isPenPrecEstimator_diag_iff_two hS lam).mpr hS01, ?_, ?_, ?_⟩
  · intro Θhat hhat; rw [isPenPrecEstimator_eq_diag_of_two_le hS hS01 hhat]; simp
  · rw [isPenPrecEstimator_diag_iff_two hbS lam]; linarith
  · intro Θhat hhat; exact isPenPrecEstimator_offDiag_ne_zero_of_lt_two hbS hbS01 hhat

end ScaleInvariance

/-! ### 3. VIF and Variance Monotonicity and Extreme Hub Graph -/

section MonotonicityAndHub

section Monotonicity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An even penalty nondecreasing on `[0, ∞)` preserves `|x| ≤ |y|` ordering. -/
theorem pen_le_of_abs_le_of_even_monotoneOn {pen : ℝ → ℝ} (heven : ∀ x, pen (-x) = pen x)
    (hmono : MonotoneOn pen (Set.Ici 0)) {x y : ℝ} (hxy : |x| ≤ |y|) : pen x ≤ pen y := by
  have hx_eq : pen x = pen |x| := by rcases abs_choice x with h | h <;> [rw [h]; rw [h, heven]]
  have hy_eq : pen y = pen |y| := by rcases abs_choice y with h | h <;> [rw [h]; rw [h, heven]]
  rw [hx_eq, hy_eq]
  exact hmono (abs_nonneg x) (abs_nonneg y) hxy

/-- Monotonicity of `|varPartCorrToPrec σSq Δ i j|` in `|Δ i j|`, `vif Δ i`, and `vif Δ j`. -/
theorem abs_varPartCorrToPrec_mono_vif {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k)
    {Δ₁ Δ₂ : Matrix ι ι ℝ} (hΔ₁ : Δ₁.PosDef) (hΔ₂ : Δ₂.PosDef) {i j : ι}
    (habs : |Δ₁ i j| ≤ |Δ₂ i j|) (hi : vif Δ₁ i ≤ vif Δ₂ i) (hj : vif Δ₁ j ≤ vif Δ₂ j) :
    |varPartCorrToPrec σSq Δ₁ i j| ≤ |varPartCorrToPrec σSq Δ₂ i j| := by
  have hv1j : 0 < vif Δ₁ j := by rw [vif_def]; exact hΔ₁.inv.diag_pos
  have hv2i : 0 < vif Δ₂ i := by rw [vif_def]; exact hΔ₂.inv.diag_pos
  have hden : 0 < Real.sqrt (σSq i) * Real.sqrt (σSq j) :=
    mul_pos (Real.sqrt_pos.mpr (hσ i)) (Real.sqrt_pos.mpr (hσ j))
  rw [prec_offDiag_decomposition σSq hΔ₁, prec_offDiag_decomposition σSq hΔ₂]
  simp only [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hden]
  exact div_le_div_of_nonneg_right (mul_le_mul habs (Real.sqrt_le_sqrt
    (mul_le_mul hi hj hv1j.le hv2i.le)) (Real.sqrt_nonneg _) (abs_nonneg _)) hden.le

/-- Anti-monotonicity of `|varPartCorrToPrec σSq Δ i j|` in marginal variances `σSq i`, `σSq j`. -/
theorem abs_varPartCorrToPrec_anti_sigmaSq {σSq₁ σSq₂ : ι → ℝ} (hσ₁ : ∀ k, 0 < σSq₁ k)
    (hσ₂ : ∀ k, 0 < σSq₂ k) {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) {i j : ι}
    (hi : σSq₂ i ≤ σSq₁ i) (hj : σSq₂ j ≤ σSq₁ j) :
    |varPartCorrToPrec σSq₁ Δ i j| ≤ |varPartCorrToPrec σSq₂ Δ i j| := by
  have hden₁ : 0 < Real.sqrt (σSq₁ i) * Real.sqrt (σSq₁ j) :=
    mul_pos (Real.sqrt_pos.mpr (hσ₁ i)) (Real.sqrt_pos.mpr (hσ₁ j))
  have hden₂ : 0 < Real.sqrt (σSq₂ i) * Real.sqrt (σSq₂ j) :=
    mul_pos (Real.sqrt_pos.mpr (hσ₂ i)) (Real.sqrt_pos.mpr (hσ₂ j))
  have hden_le : Real.sqrt (σSq₂ i) * Real.sqrt (σSq₂ j) ≤
      Real.sqrt (σSq₁ i) * Real.sqrt (σSq₁ j) :=
    mul_le_mul (Real.sqrt_le_sqrt hi) (Real.sqrt_le_sqrt hj)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [prec_offDiag_decomposition σSq₁ hΔ, prec_offDiag_decomposition σSq₂ hΔ]
  simp only [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hden₁,
    abs_of_pos hden₂]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hden₂ hden_le

/-- Monotonicity of a symmetric, `[0, ∞)`-nondecreasing precision penalty in VIFs. -/
theorem pen_varPartCorrToPrec_mono_vif {pen : ℝ → ℝ} (heven : ∀ x, pen (-x) = pen x)
    (hmono : MonotoneOn pen (Set.Ici 0)) {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k)
    {Δ₁ Δ₂ : Matrix ι ι ℝ} (hΔ₁ : Δ₁.PosDef) (hΔ₂ : Δ₂.PosDef) {i j : ι}
    (habs : |Δ₁ i j| ≤ |Δ₂ i j|) (hi : vif Δ₁ i ≤ vif Δ₂ i) (hj : vif Δ₁ j ≤ vif Δ₂ j) :
    pen (varPartCorrToPrec σSq Δ₁ i j) ≤ pen (varPartCorrToPrec σSq Δ₂ i j) :=
  pen_le_of_abs_le_of_even_monotoneOn heven hmono
    (abs_varPartCorrToPrec_mono_vif hσ hΔ₁ hΔ₂ habs hi hj)

/-- Anti-monotonicity of a symmetric, `[0, ∞)`-nondecreasing precision penalty in `σSq`. -/
theorem pen_varPartCorrToPrec_anti_sigmaSq {pen : ℝ → ℝ} (heven : ∀ x, pen (-x) = pen x)
    (hmono : MonotoneOn pen (Set.Ici 0)) {σSq₁ σSq₂ : ι → ℝ} (hσ₁ : ∀ k, 0 < σSq₁ k)
    (hσ₂ : ∀ k, 0 < σSq₂ k) {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) {i j : ι}
    (hi : σSq₂ i ≤ σSq₁ i) (hj : σSq₂ j ≤ σSq₁ j) :
    pen (varPartCorrToPrec σSq₁ Δ i j) ≤ pen (varPartCorrToPrec σSq₂ Δ i j) :=
  pen_le_of_abs_le_of_even_monotoneOn heven hmono
    (abs_varPartCorrToPrec_anti_sigmaSq hσ₁ hσ₂ hΔ hi hj)

/-- Monotonicity of a sign-monotone precision penalty (antitone on `(-∞, 0]`, monotone on
`[0, ∞)`) with respect to VIFs under same-sign ordering on `\Delta_{ij}`. -/
theorem pen_varPartCorrToPrec_mono_vif_of_signMono {pen : ℝ → ℝ}
    (hanti : AntitoneOn pen (Set.Iic 0)) (hmono : MonotoneOn pen (Set.Ici 0))
    {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k) {Δ₁ Δ₂ : Matrix ι ι ℝ}
    (hΔ₁ : Δ₁.PosDef) (hΔ₂ : Δ₂.PosDef) {i j : ι}
    (hΔij : (0 ≤ Δ₁ i j ∧ 0 ≤ Δ₂ i j ∧ Δ₁ i j ≤ Δ₂ i j) ∨
      (Δ₁ i j ≤ 0 ∧ Δ₂ i j ≤ 0 ∧ Δ₂ i j ≤ Δ₁ i j))
    (hi : vif Δ₁ i ≤ vif Δ₂ i) (hj : vif Δ₁ j ≤ vif Δ₂ j) :
    pen (varPartCorrToPrec σSq Δ₁ i j) ≤ pen (varPartCorrToPrec σSq Δ₂ i j) := by
  have hv1j : 0 < vif Δ₁ j := by rw [vif_def]; exact hΔ₁.inv.diag_pos
  have hv2i : 0 < vif Δ₂ i := by rw [vif_def]; exact hΔ₂.inv.diag_pos
  have hden : 0 < Real.sqrt (σSq i) * Real.sqrt (σSq j) :=
    mul_pos (Real.sqrt_pos.mpr (hσ i)) (Real.sqrt_pos.mpr (hσ j))
  have hv_le : Real.sqrt (vif Δ₁ i * vif Δ₁ j) ≤ Real.sqrt (vif Δ₂ i * vif Δ₂ j) :=
    Real.sqrt_le_sqrt (mul_le_mul hi hj hv1j.le hv2i.le)
  rw [prec_offDiag_decomposition σSq hΔ₁, prec_offDiag_decomposition σSq hΔ₂]
  rcases hΔij with ⟨h1, h2, h12⟩ | ⟨h1, h2, h21⟩
  · have hp1 : 0 ≤ Δ₁ i j * Real.sqrt (vif Δ₁ i * vif Δ₁ j) /
        (Real.sqrt (σSq i) * Real.sqrt (σSq j)) :=
      div_nonneg (mul_nonneg h1 (Real.sqrt_nonneg _)) hden.le
    have hp2 : 0 ≤ Δ₂ i j * Real.sqrt (vif Δ₂ i * vif Δ₂ j) /
        (Real.sqrt (σSq i) * Real.sqrt (σSq j)) :=
      div_nonneg (mul_nonneg h2 (Real.sqrt_nonneg _)) hden.le
    have hle : Δ₁ i j * Real.sqrt (vif Δ₁ i * vif Δ₁ j) /
          (Real.sqrt (σSq i) * Real.sqrt (σSq j)) ≤
        Δ₂ i j * Real.sqrt (vif Δ₂ i * vif Δ₂ j) /
          (Real.sqrt (σSq i) * Real.sqrt (σSq j)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul h12 hv_le (Real.sqrt_nonneg _) h2) hden.le
    exact hmono hp1 hp2 hle
  · have hp1 : Δ₁ i j * Real.sqrt (vif Δ₁ i * vif Δ₁ j) /
        (Real.sqrt (σSq i) * Real.sqrt (σSq j)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 (Real.sqrt_nonneg _))
        hden.le
    have hp2 : Δ₂ i j * Real.sqrt (vif Δ₂ i * vif Δ₂ j) /
        (Real.sqrt (σSq i) * Real.sqrt (σSq j)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h2 (Real.sqrt_nonneg _))
        hden.le
    have hneg : (-Δ₁ i j) * Real.sqrt (vif Δ₁ i * vif Δ₁ j) /
          (Real.sqrt (σSq i) * Real.sqrt (σSq j)) ≤
        (-Δ₂ i j) * Real.sqrt (vif Δ₂ i * vif Δ₂ j) /
          (Real.sqrt (σSq i) * Real.sqrt (σSq j)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (neg_le_neg h21) hv_le (Real.sqrt_nonneg _) (neg_nonneg.mpr h2)) hden.le
    have hle : Δ₂ i j * Real.sqrt (vif Δ₂ i * vif Δ₂ j) /
          (Real.sqrt (σSq i) * Real.sqrt (σSq j)) ≤
        Δ₁ i j * Real.sqrt (vif Δ₁ i * vif Δ₁ j) /
          (Real.sqrt (σSq i) * Real.sqrt (σSq j)) := by
      simp only [neg_mul, neg_div] at hneg; linarith
    exact hanti hp2 hp1 hle

/-- Anti-monotonicity of a sign-monotone precision penalty (antitone on `(-∞, 0]`, monotone on
`[0, ∞)`) with respect to marginal variances `σSq`. -/
theorem pen_varPartCorrToPrec_anti_sigmaSq_of_signMono {pen : ℝ → ℝ}
    (hanti : AntitoneOn pen (Set.Iic 0)) (hmono : MonotoneOn pen (Set.Ici 0))
    {σSq₁ σSq₂ : ι → ℝ} (hσ₁ : ∀ k, 0 < σSq₁ k) (hσ₂ : ∀ k, 0 < σSq₂ k)
    {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) {i j : ι}
    (hi : σSq₂ i ≤ σSq₁ i) (hj : σSq₂ j ≤ σSq₁ j) :
    pen (varPartCorrToPrec σSq₁ Δ i j) ≤ pen (varPartCorrToPrec σSq₂ Δ i j) := by
  have hden₁ : 0 < Real.sqrt (σSq₁ i) * Real.sqrt (σSq₁ j) :=
    mul_pos (Real.sqrt_pos.mpr (hσ₁ i)) (Real.sqrt_pos.mpr (hσ₁ j))
  have hden₂ : 0 < Real.sqrt (σSq₂ i) * Real.sqrt (σSq₂ j) :=
    mul_pos (Real.sqrt_pos.mpr (hσ₂ i)) (Real.sqrt_pos.mpr (hσ₂ j))
  have hden_le : Real.sqrt (σSq₂ i) * Real.sqrt (σSq₂ j) ≤
      Real.sqrt (σSq₁ i) * Real.sqrt (σSq₁ j) :=
    mul_le_mul (Real.sqrt_le_sqrt hi) (Real.sqrt_le_sqrt hj)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [prec_offDiag_decomposition σSq₁ hΔ, prec_offDiag_decomposition σSq₂ hΔ]
  rcases le_total 0 (Δ i j) with hpos | hneg
  · have hp1 : 0 ≤ Δ i j * Real.sqrt (vif Δ i * vif Δ j) /
        (Real.sqrt (σSq₁ i) * Real.sqrt (σSq₁ j)) :=
      div_nonneg (mul_nonneg hpos (Real.sqrt_nonneg _)) hden₁.le
    have hp2 : 0 ≤ Δ i j * Real.sqrt (vif Δ i * vif Δ j) /
        (Real.sqrt (σSq₂ i) * Real.sqrt (σSq₂ j)) :=
      div_nonneg (mul_nonneg hpos (Real.sqrt_nonneg _)) hden₂.le
    have hle := div_le_div_of_nonneg_left
      (mul_nonneg hpos (Real.sqrt_nonneg (vif Δ i * vif Δ j))) hden₂ hden_le
    exact hmono hp1 hp2 hle
  · have hp1 : Δ i j * Real.sqrt (vif Δ i * vif Δ j) /
        (Real.sqrt (σSq₁ i) * Real.sqrt (σSq₁ j)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg _))
        hden₁.le
    have hp2 : Δ i j * Real.sqrt (vif Δ i * vif Δ j) /
        (Real.sqrt (σSq₂ i) * Real.sqrt (σSq₂ j)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg _))
        hden₂.le
    have hle_neg := div_le_div_of_nonneg_left
      (mul_nonneg (neg_nonneg.mpr hneg) (Real.sqrt_nonneg (vif Δ i * vif Δ j))) hden₂ hden_le
    have hle : Δ i j * Real.sqrt (vif Δ i * vif Δ j) /
          (Real.sqrt (σSq₂ i) * Real.sqrt (σSq₂ j)) ≤
        Δ i j * Real.sqrt (vif Δ i * vif Δ j) /
          (Real.sqrt (σSq₁ i) * Real.sqrt (σSq₁ j)) := by
      simp only [neg_mul, neg_div] at hle_neg; linarith
    exact hanti hp2 hp1 hle

/-- Monotonicity of the precision diagonal `\theta_i = \psi_i / \sigma_i^2` in `\psi_i`. -/
theorem prec_diag_mono_vif {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k) {Δ₁ Δ₂ : Matrix ι ι ℝ}
    (hΔ₁ : IsCorrelationMatrix Δ₁) (hΔ₂ : IsCorrelationMatrix Δ₂) {i : ι}
    (hi : vif Δ₁ i ≤ vif Δ₂ i) :
    varPartCorrToPrec σSq Δ₁ i i ≤ varPartCorrToPrec σSq Δ₂ i i := by
  rw [prec_diag_decomposition hσ hΔ₁, prec_diag_decomposition hσ hΔ₂]
  exact div_le_div_of_nonneg_right hi (hσ i).le

/-- Diagonal lower bound `\theta_i \ge (\sigma_i^2)^{-1}`. -/
theorem inv_sigmaSq_le_prec_diag {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k) {Δ : Matrix ι ι ℝ}
    (hΔ : IsCorrelationMatrix Δ) (i : ι) :
    (σSq i)⁻¹ ≤ varPartCorrToPrec σSq Δ i i := by
  rw [prec_diag_decomposition hσ hΔ, ← one_div]
  exact div_le_div_of_nonneg_right (one_le_vif hΔ i) (hσ i).le

/-- `\theta_i = (\sigma_i^2)^{-1}` iff `\psi_i = 1`. -/
theorem prec_diag_eq_inv_sigmaSq_iff_vif_eq_one {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k)
    {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) (i : ι) :
    varPartCorrToPrec σSq Δ i i = (σSq i)⁻¹ ↔ vif Δ i = 1 := by
  rw [prec_diag_decomposition hσ hΔ, ← one_div, div_eq_div_iff (hσ i).ne' (hσ i).ne']
  exact ⟨fun h ↦ mul_right_cancel₀ (hσ i).ne' h, fun h ↦ by rw [h]⟩

/-- `\theta_i = (\sigma_i^2)^{-1}` iff `\Delta_{ij} = 0` for all `j \ne i`. -/
theorem prec_diag_eq_inv_sigmaSq_of_indep {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k) {Δ : Matrix ι ι ℝ}
    (hΔ : IsCorrelationMatrix Δ) (i : ι) :
    varPartCorrToPrec σSq Δ i i = (σSq i)⁻¹ ↔ ∀ j, j ≠ i → Δ i j = 0 :=
  (prec_diag_eq_inv_sigmaSq_iff_vif_eq_one hσ hΔ i).trans (vif_eq_one_iff hΔ i)

/-- **Idealised `\Theta = \Delta` characterization** (Section 5, line 191): for `\sigma^2 > 0`
and correlation matrix `\Delta`, `varPartCorrToPrec \sigma^2 \Delta = \Delta` holds iff
`\psi_i = \sigma_i^2` for every `i`. -/
theorem varPartCorrToPrec_eq_self_iff_vif_eq_sigmaSq {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k)
    {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) :
    varPartCorrToPrec σSq Δ = Δ ↔ ∀ i, vif Δ i = σSq i := by
  constructor
  · intro heq i
    have hii : varPartCorrToPrec σSq Δ i i = Δ i i := congrFun (congrFun heq i) i
    rw [prec_diag_decomposition hσ hΔ i, hΔ.diag i, div_eq_one_iff_eq (hσ i).ne'] at hii
    exact hii
  · intro hvif
    ext i j
    rw [prec_offDiag_decomposition σSq hΔ.posDef, hvif i, hvif j, Real.sqrt_mul (hσ i).le]
    have hsi : Real.sqrt (σSq i) ≠ 0 := (Real.sqrt_pos.mpr (hσ i)).ne'
    have hsj : Real.sqrt (σSq j) ≠ 0 := (Real.sqrt_pos.mpr (hσ j)).ne'
    field_simp [hsi, hsj]

end Monotonicity

section ExtremeHub

/-- Extreme `p`-dimensional hub partial correlation matrix (Section 5, line 178): diagonal `1`,
hub row/column `(0, j)` and `(j, 0)` for `j ≠ 0` equal to `-1 / \sqrt{p}`, and `0` elsewhere. -/
def hubNegPartialCorr (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if i.1 = 0 ∨ j.1 = 0 then -(Real.sqrt p)⁻¹ else 0

/-- Unapplied definition of `hubNegPartialCorr`. -/
theorem hubNegPartialCorr_def (p : ℕ) :
    hubNegPartialCorr p = Matrix.of fun i j ↦
      if i = j then 1 else if i.1 = 0 ∨ j.1 = 0 then -(Real.sqrt p)⁻¹ else 0 := (rfl)

/-- Entrywise formula for `hubNegPartialCorr`. -/
@[simp, grind =]
theorem hubNegPartialCorr_apply (p : ℕ) (i j : Fin p) :
    hubNegPartialCorr p i j =
      if i = j then 1 else if i.1 = 0 ∨ j.1 = 0 then -(Real.sqrt p)⁻¹ else 0 := (rfl)

/-- For every `p ≥ 2`, `hubNegPartialCorr p` is a valid correlation matrix. -/
theorem isCorrelationMatrix_hubNegPartialCorr {p : ℕ} (hp : 2 ≤ p) :
    IsCorrelationMatrix (hubNegPartialCorr p) := by
  rw [isCorrelationMatrix_iff]
  refine ⟨?_, fun i ↦ by simp⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, hubNegPartialCorr_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, Ne.symm hij, or_comm]
  · let _ : NeZero p := ⟨by omega⟩
    let E : Finset (Fin p) := Finset.univ.erase 0
    let s : ℝ := ∑ j ∈ E, x j
    have hp_pos : (0 : ℝ) < p := by positivity
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hrow0 : (hubNegPartialCorr p).mulVec x 0 = x 0 - (Real.sqrt p)⁻¹ * s := by
      rw [Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p))]
      have hsum : (∑ j ∈ E, hubNegPartialCorr p 0 j * x j) = -(Real.sqrt p)⁻¹ * s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have hj0 : (0 : Fin p) ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [hj0]
      change hubNegPartialCorr p 0 0 * x 0 + ∑ j ∈ E, hubNegPartialCorr p 0 j * x j = _
      rw [hsum]; simp [sub_eq_add_neg]
    have hrow_ne : ∀ i ∈ E,
        (hubNegPartialCorr p).mulVec x i = -(Real.sqrt p)⁻¹ * x 0 + x i := fun i hiE ↦ by
      have hi : i ≠ 0 := Finset.ne_of_mem_erase hiE
      rw [Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p)),
        ← Finset.add_sum_erase E _ hiE]
      have hrest : (∑ j ∈ E.erase i, hubNegPartialCorr p i j * x j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          have hj0 : j ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [hji, hi, hj0]
      change hubNegPartialCorr p i 0 * x 0 + (hubNegPartialCorr p i i * x i +
        ∑ j ∈ E.erase i, hubNegPartialCorr p i j * x j) = _
      rw [hrest]; simp [hi]
    have hquad : star x ⬝ᵥ (hubNegPartialCorr p).mulVec x =
        x 0 ^ 2 - 2 * (Real.sqrt p)⁻¹ * x 0 * s + ∑ i ∈ E, x i ^ 2 := by
      have hstar : star x = x := funext fun _ ↦ star_trivial _
      rw [hstar, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p))]
      have htail : (∑ i ∈ E, x i * (hubNegPartialCorr p).mulVec x i) =
          -(Real.sqrt p)⁻¹ * x 0 * s + ∑ i ∈ E, x i ^ 2 := by
        calc ∑ i ∈ E, x i * (hubNegPartialCorr p).mulVec x i
            = ∑ i ∈ E, (-(Real.sqrt p)⁻¹ * x 0 * x i + x i ^ 2) :=
              Finset.sum_congr rfl fun i hi ↦ by rw [hrow_ne i hi]; ring
          _ = -(Real.sqrt p)⁻¹ * x 0 * s + ∑ i ∈ E, x i ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      change x 0 * (hubNegPartialCorr p).mulVec x 0 + ∑ i ∈ E, x i * _ = _
      rw [hrow0, htail]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ)) x
    have hcard : (E.card : ℝ) = (p : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
    have hsum_ge : s ^ 2 / ((p : ℝ) - 1) ≤ ∑ i ∈ E, x i ^ 2 :=
      (div_le_iff₀ hpm1_pos).mpr (by rw [mul_comm]; exact hcs)
    let A : ℝ := (x 0 - (Real.sqrt p)⁻¹ * s) ^ 2
    let B : ℝ := (∑ i ∈ E, x i ^ 2) - s ^ 2 / ((p : ℝ) - 1)
    let C : ℝ := s ^ 2 / (((p : ℝ) - 1) * p)
    have hsplit : star x ⬝ᵥ (hubNegPartialCorr p).mulVec x = A + B + C := by
      rw [hquad]; dsimp only [A, B, C]
      have hsq : ((Real.sqrt p)⁻¹) ^ 2 * s ^ 2 = (p : ℝ)⁻¹ * s ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hp_pos.le]
      have hfr : s ^ 2 / ((p : ℝ) - 1) - (p : ℝ)⁻¹ * s ^ 2 = s ^ 2 / (((p : ℝ) - 1) * p) := by
        field_simp [hpm1_pos.ne', hp_pos.ne']; ring
      linarith [hsq, hfr, show (x 0 - (Real.sqrt p)⁻¹ * s) ^ 2 =
        x 0 ^ 2 - 2 * (Real.sqrt p)⁻¹ * x 0 * s + ((Real.sqrt p)⁻¹) ^ 2 * s ^ 2 from by ring]
    have hA : 0 ≤ A := sq_nonneg _
    have hB : 0 ≤ B := sub_nonneg.mpr hsum_ge
    have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (mul_pos hpm1_pos hp_pos).le
    by_contra hle; push Not at hle; rw [hsplit] at hle
    have hs0 : s = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
      (le_antisymm (by linarith) hC)).resolve_right (mul_pos hpm1_pos hp_pos).ne')
    have hx0 : x 0 = 0 := by
      have hA0 : A = 0 := le_antisymm (by linarith) hA
      simpa [A, hs0] using hA0
    have hsum0 : (∑ i ∈ E, x i ^ 2) = 0 := by
      have hB0 : B = 0 := le_antisymm (by linarith) hB
      simpa [B, hs0] using hB0
    apply hx; ext i; by_cases hi0 : i = 0
    · simp [hi0, hx0]
    · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).mp
        hsum0 i (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩))

/-- Explicit entrywise formula for `(hubNegPartialCorr p)⁻¹` (`p ≥ 2`). -/
theorem hubNegPartialCorr_inv_apply {p : ℕ} (hp : 2 ≤ p) (i j : Fin p) :
    (hubNegPartialCorr p)⁻¹ i j =
      if i.1 = 0 ∧ j.1 = 0 then (p : ℝ)
      else if i.1 = 0 ∨ j.1 = 0 then Real.sqrt p
      else if i = j then 2
      else 1 := by
  let _ : NeZero p := ⟨by omega⟩
  let E : Finset (Fin p) := Finset.univ.erase 0
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun a b ↦
    if a.1 = 0 ∧ b.1 = 0 then (p : ℝ) else if a.1 = 0 ∨ b.1 = 0 then Real.sqrt p
    else if a = b then 2 else 1
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsqrt_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hsqrt_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
  have hinv_mul_sqrt : (Real.sqrt p)⁻¹ * Real.sqrt p = 1 := inv_mul_cancel₀ hsqrt_ne
  have hmul : hubNegPartialCorr p * M = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p))]
        have h1 : (∑ c ∈ E, hubNegPartialCorr p 0 c * M c 0) = ∑ _ ∈ E, (-1 : ℝ) :=
          Finset.sum_congr rfl fun c hc ↦ by
            have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
            simp [M, hc0, Ne.symm hc0, hinv_mul_sqrt]
        have hrest : (∑ c ∈ E, hubNegPartialCorr p 0 c * M c 0) = -((p : ℝ) - 1) := by
          rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          ring
        change hubNegPartialCorr p 0 0 * M 0 0 + ∑ c ∈ E, hubNegPartialCorr p 0 c * M c 0 = _
        rw [hrest]; simp [M]
      · have hbE : b ∈ E := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p)),
          ← Finset.add_sum_erase E _ hbE]
        have hcard : ((E.erase b).card : ℝ) = (p : ℝ) - 2 := by
          rw [Finset.card_erase_of_mem hbE, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, Fintype.card_fin, show p - 1 - 1 = p - 2 from rfl,
            Nat.cast_sub hp, Nat.cast_ofNat]
        have h1 : (∑ c ∈ E.erase b, hubNegPartialCorr p 0 c * M c b) =
            ∑ _ ∈ E.erase b, (-(Real.sqrt p)⁻¹) :=
          Finset.sum_congr rfl fun c hc ↦ by
            have hcb : c ≠ b := Finset.ne_of_mem_erase hc
            have hc0 : c ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
            simp [M, hc0, Ne.symm hc0, hb, hcb]
        have hrest : (∑ c ∈ E.erase b, hubNegPartialCorr p 0 c * M c b) =
            -((p : ℝ) - 2) * (Real.sqrt p)⁻¹ := by
          rw [h1, Finset.sum_const, nsmul_eq_mul, hcard]; ring
        change hubNegPartialCorr p 0 0 * M 0 b +
            (hubNegPartialCorr p 0 b * M b b + ∑ c ∈ E.erase b, _) = _
        rw [hrest]; simp [M, hb, Ne.symm hb]; field_simp [hsqrt_ne]; rw [hsqrt_sq]; ring
    · have haE : a ∈ E := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p)),
        ← Finset.add_sum_erase E _ haE]
      have hrest : (∑ c ∈ E.erase a, hubNegPartialCorr p a c * M c b) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have hca : a ≠ c := (Finset.ne_of_mem_erase hc).symm
          have hc0 : c ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
          simp [hca, ha, hc0]
      change hubNegPartialCorr p a 0 * M 0 b +
          (hubNegPartialCorr p a a * M a b + ∑ c ∈ E.erase a, _) = _
      rw [hrest, add_zero]
      by_cases hb : b = 0
      · subst hb; simp [M, ha]; field_simp [hsqrt_ne]; rw [hsqrt_sq]; ring
      · by_cases hab : a = b
        · subst hab; simp [M, ha, hinv_mul_sqrt]; norm_num
        · simp [M, ha, hb, hab, hinv_mul_sqrt]
  rw [Matrix.inv_eq_right_inv hmul]; rfl

/-- The hub variable (`0`) in `hubNegPartialCorr p` has variance inflation factor `p`. -/
theorem vif_hubNegPartialCorr_zero {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    vif (hubNegPartialCorr p) 0 = p := by
  rw [vif_def, hubNegPartialCorr_inv_apply hp]; simp

/-- Every non-hub variable (`i ≠ 0`) in `hubNegPartialCorr p` has variance inflation factor `2`. -/
theorem vif_hubNegPartialCorr_ne_zero {p : ℕ} [NeZero p] (hp : 2 ≤ p) (i : Fin p) (hi : i ≠ 0) :
    vif (hubNegPartialCorr p) i = 2 := by
  rw [vif_def, hubNegPartialCorr_inv_apply hp]
  simp [Fin.val_eq_zero_iff.not.mpr hi]

/-- In dimension `p = 10` (Section 5, line 178), `ψ_0 = 10` and `ψ_i = 2` for `i ≠ 0`. -/
theorem hubNegPartialCorr_ten_vifs :
    vif (hubNegPartialCorr 10) 0 = 10 ∧
      ∀ i : Fin 10, i ≠ 0 → vif (hubNegPartialCorr 10) i = 2 :=
  ⟨by simpa using vif_hubNegPartialCorr_zero (p := 10) (by norm_num),
    vif_hubNegPartialCorr_ne_zero (by norm_num)⟩

/-- Rescaling remark (Section 5, line 178): starting from `\Theta = hubNegPartialCorr 10`,
multiplying coordinate `1` by `10` produces `\theta_1 = 0.01`. -/
theorem hubNegPartialCorr_ten_rescale_diag :
    let Θ : Matrix (Fin 10) (Fin 10) ℝ := hubNegPartialCorr 10
    let b : Fin 10 → ℝ := fun i ↦ if i = 1 then 10 else 1
    (∀ i, Θ i i = 1) ∧ (∀ i, 0 < b i) ∧
      scaleMatrix (fun i ↦ (b i)⁻¹) Θ 1 1 = 0.01 := by
  intro Θ b
  refine ⟨fun i ↦ by simp [Θ], fun i ↦ by dsimp only [b]; split_ifs <;> norm_num, ?_⟩
  simp only [scaleMatrix_apply, Θ, b, ↓reduceIte, hubNegPartialCorr_apply]; norm_num

end ExtremeHub

end MonotonicityAndHub

/-! ### 4. Linear Regression Reformulation -/

section LinearRegression

variable {ι : Type*}

/-- Linear regression coefficient `\beta_j^{(i)} = -\Theta_{ij} / \Theta_{ii}` (Sec. 8). -/
def regCoeff (Θ : Matrix ι ι ℝ) (i j : ι) : ℝ := -(Θ i j) / Θ i i

/-- Unapplied definition of `regCoeff`. -/
theorem regCoeff_def (Θ : Matrix ι ι ℝ) : regCoeff Θ = fun i j ↦ -(Θ i j) / Θ i i := (rfl)

/-- Entrywise formula for `regCoeff`. -/
@[simp, grind =]
theorem regCoeff_apply (Θ : Matrix ι ι ℝ) (i j : ι) : regCoeff Θ i j = -(Θ i j) / Θ i i := (rfl)

/-- Conditional residual error variance `\mathrm{Var}(\epsilon_i) = \Theta_{ii}^{-1}` (Sec. 8). -/
def regErrorVar (Θ : Matrix ι ι ℝ) (i : ι) : ℝ := (Θ i i)⁻¹

/-- Unapplied definition of `regErrorVar`. -/
theorem regErrorVar_def (Θ : Matrix ι ι ℝ) : regErrorVar Θ = fun i ↦ (Θ i i)⁻¹ := (rfl)

/-- Entrywise formula for `regErrorVar`. -/
@[simp, grind =]
theorem regErrorVar_apply (Θ : Matrix ι ι ℝ) (i : ι) : regErrorVar Θ i = (Θ i i)⁻¹ := (rfl)

section RegressionProps

variable [Fintype ι] [DecidableEq ι]

/-- **Schur-complement equality for regression coefficients**: `S_{-i,-i}^{-1} S_{-i,i}` equals
`(regCoeff S⁻¹ i k)` on `{v : ι // v ≠ i}` for `S.PosDef`. -/
theorem regCoeff_eq_schur {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    (S.submatrix (↑) (↑) : Matrix {v // v ≠ i} {v // v ≠ i} ℝ)⁻¹ *ᵥ (fun k ↦ S i k.1) =
      fun k ↦ regCoeff S⁻¹ i k.1 := by
  let S₂₂ : Matrix {v // v ≠ i} {v // v ≠ i} ℝ := S.submatrix (↑) (↑)
  have hS₂₂ : S₂₂.PosDef := hS.submatrix Subtype.coe_injective
  have hS_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit
  have hΘii : S⁻¹ i i ≠ 0 := hS.inv.diag_pos.ne'
  have hmulVec : S₂₂ *ᵥ (fun k ↦ regCoeff S⁻¹ i k.1) = fun k ↦ S i k.1 := by
    ext k
    have h0 : (S⁻¹ * S) i k.1 = 0 := by rw [hS_mul, Matrix.one_apply_ne k.2.symm]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h0
    have hsum_sub : (∑ m : {v : ι // v ≠ i}, S⁻¹ i m.1 * S m.1 k.1) =
        ∑ m ∈ Finset.univ.erase i, S⁻¹ i m * S m k.1 :=
      Finset.sum_bij (fun m _ ↦ m.1)
        (fun m _ ↦ Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_erase.mp hm).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have hsum_eq : (∑ m : {v : ι // v ≠ i}, S⁻¹ i m.1 * S m.1 k.1) = -(S⁻¹ i i * S i k.1) := by
      rw [hsum_sub]; linarith
    rw [Matrix.mulVec, dotProduct]
    have hsym : ∀ m : {v : ι // v ≠ i}, S k.1 m.1 = S m.1 k.1 := fun m ↦ by
      simpa [star_trivial] using hS.isHermitian.apply m.1 k.1
    calc ∑ m : {v : ι // v ≠ i}, S₂₂ k m * regCoeff S⁻¹ i m.1
        = ∑ m : {v : ι // v ≠ i}, (-(S⁻¹ i i)⁻¹) * (S⁻¹ i m.1 * S m.1 k.1) :=
          Finset.sum_congr rfl fun m _ ↦ by
            simp only [S₂₂, Matrix.submatrix_apply, regCoeff_apply, hsym m]; ring
      _ = (-(S⁻¹ i i)⁻¹) * ∑ m : {v : ι // v ≠ i}, S⁻¹ i m.1 * S m.1 k.1 := by
          rw [← Finset.mul_sum]
      _ = S i k.1 := by rw [hsum_eq]; field_simp [hΘii]
  have hinv_act := congrArg (S₂₂⁻¹ *ᵥ ·) hmulVec
  simpa [S₂₂, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S₂₂ hS₂₂.det_pos.ne'.isUnit] using
    hinv_act.symm

/-- **Gaussian conditional expectation via regression coefficients** via
`EuclideanSpace.gaussianCondMean_of_posDef`. -/
theorem gaussianCondMean_single_eq_sum_regCoeff (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (i : ι) (x₂ : EuclideanSpace ℝ {v // v ≠ i}) :
    let S_sp : Matrix (Unit ⊕ {v // v ≠ i}) (Unit ⊕ {v // v ≠ i}) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ S i i) (Matrix.of fun _ k ↦ S i k.1)
        (Matrix.of fun k _ ↦ S k.1 i) (S.submatrix (↑) (↑))
    let m_sp : EuclideanSpace ℝ (Unit ⊕ {v // v ≠ i}) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ m i) (fun k ↦ m k.1))
    (m_sp.gaussianCondMean S_sp x₂) () =
      m i + ∑ k : {v // v ≠ i}, regCoeff S⁻¹ i k.1 * (x₂ k - m k.1) := by
  intro S_sp m_sp
  have hsub : S_sp.submatrix Sum.inr Sum.inr = S.submatrix (↑) (↑) := by ext a b; rfl
  have hS₂₂ : (S_sp.submatrix Sum.inr Sum.inr).PosDef := by
    rw [hsub]; exact hS.submatrix Subtype.coe_injective
  have hS₂₂_symm : ∀ a b : {v // v ≠ i},
      (S.submatrix (↑) (↑) : Matrix {v // v ≠ i} {v // v ≠ i} ℝ)⁻¹ a b =
        (S.submatrix (↑) (↑) : Matrix {v // v ≠ i} {v // v ≠ i} ℝ)⁻¹ b a := fun a b ↦ by
    simpa [star_trivial] using (hS.submatrix Subtype.coe_injective).inv.isHermitian.apply b a
  have hrow : ∀ k : {v // v ≠ i},
      (S_sp.submatrix Sum.inl Sum.inr * (S_sp.submatrix Sum.inr Sum.inr)⁻¹) () k =
        regCoeff S⁻¹ i k.1 := fun k ↦ by
    have hsch := congrFun (regCoeff_eq_schur hS i) k
    rw [← hsch, Matrix.mul_apply, hsub, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change S i a.1 * _ = _
    rw [hS₂₂_symm a k, mul_comm]
  have hlin : ∀ v : EuclideanSpace ℝ {v // v ≠ i},
      ((S_sp.submatrix Sum.inl Sum.inr * (S_sp.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin v) () =
        ∑ k : {v // v ≠ i}, regCoeff S⁻¹ i k.1 * v k := fun v ↦ by
    have hmul : ((S_sp.submatrix Sum.inl Sum.inr *
          (S_sp.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin v).ofLp =
        (S_sp.submatrix Sum.inl Sum.inr * (S_sp.submatrix Sum.inr Sum.inr)⁻¹).mulVec v.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2)
        (S_sp.submatrix Sum.inl Sum.inr * (S_sp.submatrix Sum.inr Sum.inr)⁻¹) v
    change ((S_sp.submatrix Sum.inl Sum.inr *
        (S_sp.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin v).ofLp () = _
    rw [hmul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hrow k]
  rw [EuclideanSpace.gaussianCondMean_of_posDef m_sp hS₂₂ x₂]
  change m i + ((S_sp.submatrix Sum.inl Sum.inr *
      (S_sp.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
        (x₂ - (EuclideanSpace.sumEquivProd m_sp).2)) () = _
  rw [hlin]
  congr 1

/-- Conditional error variance `(Θ_{ii})^{-1}` coincides with `Matrix.gaussianCondCov () ()`. -/
theorem regErrorVar_inv_eq_gaussianCondCov {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    regErrorVar S⁻¹ i =
      (S.submatrix (splitCoordEquiv i) (splitCoordEquiv i)).gaussianCondCov () () := by
  rw [regErrorVar_apply, gaussianCondCov_single_eq_inv_prec hS i]

/-- **Regression coefficients in `(\sigma^2, \Delta)`** (Section 8, line 272):
`\beta_j^{(i)} = -\Delta_{ij} \sqrt{(\sigma_i^2 \psi_j) / (\sigma_j^2 \psi_i)}`. -/
theorem regCoeff_varPartCorrToPrec {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k) {Δ : Matrix ι ι ℝ}
    (hΔ : IsCorrelationMatrix Δ) (i j : ι) :
    regCoeff (varPartCorrToPrec σSq Δ) i j =
      -Δ i j * Real.sqrt (σSq i * vif Δ j / (σSq j * vif Δ i)) := by
  have hvi : 0 < vif Δ i := by rw [vif_def]; exact hΔ.posDef.inv.diag_pos
  have hvj : 0 < vif Δ j := by rw [vif_def]; exact hΔ.posDef.inv.diag_pos
  rw [regCoeff_apply, prec_offDiag_decomposition σSq hΔ.posDef i j,
    prec_diag_decomposition hσ hΔ i,
    show Real.sqrt (σSq i * vif Δ j / (σSq j * vif Δ i)) =
        (Real.sqrt (σSq i) * Real.sqrt (vif Δ j)) /
          (Real.sqrt (σSq j) * Real.sqrt (vif Δ i)) by
      rw [Real.sqrt_div (mul_pos (hσ i) hvj).le, Real.sqrt_mul (hσ i).le,
        Real.sqrt_mul (hσ j).le],
    Real.sqrt_mul hvi.le (vif Δ j)]
  have hs_si : Real.sqrt (σSq i) ≠ 0 := (Real.sqrt_pos.mpr (hσ i)).ne'
  have hs_sj : Real.sqrt (σSq j) ≠ 0 := (Real.sqrt_pos.mpr (hσ j)).ne'
  have hs_vi : Real.sqrt (vif Δ i) ≠ 0 := (Real.sqrt_pos.mpr hvi).ne'
  have hs_vj : Real.sqrt (vif Δ j) ≠ 0 := (Real.sqrt_pos.mpr hvj).ne'
  field_simp [hs_si, hs_sj, hs_vi, hs_vj]
  rw [Real.sq_sqrt (hσ i).le, Real.sq_sqrt hvi.le]; ring

/-- **Conditional error variance in `(\sigma^2, \Delta)`** (Section 8, line 272):
`\mathrm{Var}(\epsilon_i) = \sigma_i^2 / \psi_i`. -/
theorem regErrorVar_varPartCorrToPrec {σSq : ι → ℝ} (hσ : ∀ k, 0 < σSq k) {Δ : Matrix ι ι ℝ}
    (hΔ : IsCorrelationMatrix Δ) (i : ι) :
    regErrorVar (varPartCorrToPrec σSq Δ) i = σSq i / vif Δ i := by
  rw [regErrorVar_apply, prec_diag_decomposition hσ hΔ i, inv_div]

/-- Standardized regression coefficient (`\sigma_k^2 = 1` for all `k`):
`\beta_j^{(i)} = -\Delta_{ij} \sqrt{\psi_j / \psi_i}`. -/
theorem regCoeff_standardized {σSq : ι → ℝ} (hstd : ∀ k, σSq k = 1) {Δ : Matrix ι ι ℝ}
    (hΔ : IsCorrelationMatrix Δ) (i j : ι) :
    regCoeff (varPartCorrToPrec σSq Δ) i j = -Δ i j * Real.sqrt (vif Δ j / vif Δ i) := by
  have hσ : ∀ k, 0 < σSq k := fun k ↦ by rw [hstd k]; exact one_pos
  rw [regCoeff_varPartCorrToPrec hσ hΔ i j, hstd i, hstd j, one_mul, one_mul]

end RegressionProps

end LinearRegression

end Papers.arxiv_2609_00288
