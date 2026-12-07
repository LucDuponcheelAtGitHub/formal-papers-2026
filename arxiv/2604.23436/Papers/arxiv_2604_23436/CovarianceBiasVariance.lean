module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.AsymptoticNormality
public import Papers.arxiv_2604_23436.FourthMomentRates

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stationary Covariance Bias-Variance Decomposition and Non-Circular Lemma 4.5 Setup

This module formalizes the stationary vs. approximation decomposition of the scaled iterate errors
(`\eqref{equ:cov_decomposition}`, `\eqref{appen:A4:equ2}`), shared scalar product-sum damping
estimates, and non-circular derivation of the limiting spectral and Lyapunov bounds under Lemma 4.5
hypotheses (`main.tex:517–533`) for Wang–Du–Na (`arXiv:2604.23436v2`), proved under standard Lean
axioms.

## Source correspondence

- Appendix B.10 (`appendix.tex`, lines 1515–1526, 1595–1604): `covTermL1`, `covTermL2`,
  `covTermL1Tilde`, `covTermL1Hat`, `covTermL1_eq_add`, `scaled_iterate_error_eq_L1_add_L2`.
- Appendix B.11 (`appendix.tex`, lines 1715–1765): `avg_stepSize_le`,
  `exists_scalarStepProd_pow_bound`, `abs_scalarStepProd_split_le`,
  `abs_scalarStepProd_le_uniform`, `sum_sq_symm_le`.
- Section 4.2 (`main.tex`, lines 517–533): `lemma45_resOp_and_sketch_props`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Covariance Error Decomposition Terms $\mathcal{L}_{1,i}$, $\mathcal{L}_{2,i}$,
$\tilde{\mathcal{L}}_{1,i}$, and $\hat{\mathcal{L}}_{1,i}$ -/

section CovarianceErrorDecomp

variable {Ω Ξ : Type*} {d s τ : ℕ}

/-- **Martingale-noise scaled iterate error term** $\mathcal{L}_{1,i} = \mathcal{I}_{2,i} +
\mathcal{I}_{4,i} = \varphi_{i-1}^{-1/2} \sum_{k=0}^{i-1} \varphi_k \Pi_{i,k+1}
\boldsymbol{\theta}_k$ (`\eqref{equ:cov_decomposition}`, `appendix.tex:1521`). -/
noncomputable def covTermL1 (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
    ∑ k ∈ Finset.range i, stepSize C_φ φ k •
      (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i (k + 1)).toEuclideanLin
        (newtonNoise μ_S τ f x g B S k ω)

/-- Definitional expansion of `covTermL1`. -/
theorem covTermL1_def (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) (ω : Ω) :
    covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω =
      (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
        ∑ k ∈ Finset.range i, stepSize C_φ φ k •
          (stepTransProd (stepSize C_φ φ)
            (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i (k + 1)).toEuclideanLin
            (newtonNoise μ_S τ f x g B S k ω) := by rfl

/-- **Deterministic/remainder scaled iterate error term** $\mathcal{L}_{2,i} = \mathcal{I}_{1,i} +
\mathcal{I}_{3,i} = \varphi_{i-1}^{-1/2} (\Pi_{i,0} \Delta_0 + \sum_{k=0}^{i-1} \varphi_k
\Pi_{i,k+1} \boldsymbol{\delta}_k)$ (`\eqref{equ:cov_decomposition}`, `appendix.tex:1521`). -/
noncomputable def covTermL2 (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
    ((stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i 0).toEuclideanLin (x 0 ω - xStar) +
      ∑ k ∈ Finset.range i, stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ)
          (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i (k + 1)).toEuclideanLin
          (newtonRemainder μ_S τ f H xStar x B k ω))

/-- Definitional expansion of `covTermL2`. -/
theorem covTermL2_def (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (i : ℕ) (ω : Ω) :
    covTermL2 μ_S τ f H xStar C_φ φ x B i ω =
      (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
        ((stepTransProd (stepSize C_φ φ)
            (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i 0).toEuclideanLin (x 0 ω - xStar) +
          ∑ k ∈ Finset.range i, stepSize C_φ φ k •
            (stepTransProd (stepSize C_φ φ)
              (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i (k + 1)).toEuclideanLin
              (newtonRemainder μ_S τ f H xStar x B k ω)) := by rfl

/-- **Stationary martingale approximation term** $\tilde{\mathcal{L}}_{1,i} =
\varphi_{i-1}^{-1/2} \sum_{k=0}^{i-1} \varphi_k \Pi_{i,k+1} \tilde{\boldsymbol{\theta}}_k$
(`\eqref{appen:A4:equ2}`, `appendix.tex:1602`). -/
noncomputable def covTermL1Tilde (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (C_φ φ : ℝ) (ξ : ℕ → Ω → Ξ) (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ)
    (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
    ∑ k ∈ Finset.range i, stepSize C_φ φ k •
      (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i (k + 1)).toEuclideanLin
        (stationaryNewtonNoise μ_S τ H F xStar ξ S k ω)

/-- Definitional expansion of `covTermL1Tilde`. -/
theorem covTermL1Tilde_def (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (C_φ φ : ℝ) (ξ : ℕ → Ω → Ξ) (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ)
    (i : ℕ) (ω : Ω) :
    covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω =
      (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
        ∑ k ∈ Finset.range i, stepSize C_φ φ k •
          (stepTransProd (stepSize C_φ φ)
            (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i (k + 1)).toEuclideanLin
            (stationaryNewtonNoise μ_S τ H F xStar ξ S k ω) := by rfl

/-- **Residual noise approximation error** $\hat{\mathcal{L}}_{1,i} =
\varphi_{i-1}^{-1/2} \sum_{k=0}^{i-1} \varphi_k \Pi_{i,k+1} \hat{\boldsymbol{\theta}}_k$
with $\hat{\boldsymbol{\theta}}_k = \boldsymbol{\theta}_k - \tilde{\boldsymbol{\theta}}_k$
(`\eqref{appen:A4:equ2}`, `appendix.tex:1602`). -/
noncomputable def covTermL1Hat (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (C_φ φ : ℝ) (ξ : ℕ → Ω → Ξ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
    ∑ k ∈ Finset.range i, stepSize C_φ φ k •
      (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i (k + 1)).toEuclideanLin
        (newtonNoise μ_S τ f x g B S k ω - stationaryNewtonNoise μ_S τ H F xStar ξ S k ω)

/-- Definitional expansion of `covTermL1Hat`. -/
theorem covTermL1Hat_def (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (C_φ φ : ℝ) (ξ : ℕ → Ω → Ξ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) (ω : Ω) :
    covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω =
      (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
        ∑ k ∈ Finset.range i, stepSize C_φ φ k •
          (stepTransProd (stepSize C_φ φ)
            (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i (k + 1)).toEuclideanLin
            (newtonNoise μ_S τ f x g B S k ω -
              stationaryNewtonNoise μ_S τ H F xStar ξ S k ω) := by rfl

/-- Decomposition $\mathcal{L}_{1,i} = \tilde{\mathcal{L}}_{1,i} + \hat{\mathcal{L}}_{1,i}$
(`\eqref{appen:A4:equ2}`, `appendix.tex:1602`). -/
theorem covTermL1_eq_add (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (C_φ φ : ℝ) (ξ : ℕ → Ω → Ξ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) (ω : Ω) :
    covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω =
      covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω +
        covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω := by
  rw [covTermL1_def, covTermL1Tilde_def, covTermL1Hat_def, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_add, ← map_add, add_sub_cancel]

/-- Scaled iterate error identity $\varphi_{i-1}^{-1/2} (x_i - x^\star) =
\mathcal{L}_{1,i} + \mathcal{L}_{2,i}$ (`appendix.tex:1517`). -/
theorem scaled_iterate_error_eq_L1_add_L2 {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hBstar : IsUnit (H xStar)) {C_φ φ : ℝ}
    {B₀ : Matrix (Fin d) (Fin d) ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (i : ℕ) (ω : Ω) :
    (1 / Real.sqrt (stepSize C_φ φ (i - 1))) • (x i ω - xStar) =
      covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω +
        covTermL2 μ_S τ f H xStar C_φ φ x B i ω := by
  let _ : MeasurableSpace PUnit.{1} := ⊤
  have h4 := scaled_iterate_error_eq_sum_I1_I4 (0 : Measure[m0] Ω) ℱ (0 : Measure PUnit.{1})
    (f := f) (fun _ _ ↦ (0 : ℝ)) hBstar htraj i ω
  have hL1 : errorTermI2 (0 : Measure[m0] Ω) ℱ (0 : Measure PUnit.{1}) μ_S τ f H
        (fun _ _ ↦ (0 : ℝ)) xStar C_φ φ x g B S i ω +
      errorTermI4 (0 : Measure[m0] Ω) ℱ (0 : Measure PUnit.{1}) μ_S τ f H
        (fun _ _ ↦ (0 : ℝ)) xStar C_φ φ x g B S i ω =
      covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω := by
    rw [errorTermI2_def, errorTermI4_def, covTermL1_def, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_add, ← map_add]
    congr 2
    set E := noiseCovTruncEvent (0 : Measure[m0] Ω) ℱ (0 : Measure PUnit.{1}) μ_S τ f H
      (fun _ _ ↦ (0 : ℝ)) xStar x g B S k
    by_cases hω : ω ∈ E <;> simp [hω]
  have hL2 : errorTermI1 μ_S τ H xStar C_φ φ x i ω +
      errorTermI3 μ_S τ f H xStar C_φ φ x B i ω =
      covTermL2 μ_S τ f H xStar C_φ φ x B i ω := by
    rw [errorTermI1_def, errorTermI3_def, covTermL2_def, ← smul_add]
  rw [h4, ← hL1, ← hL2]; abel

end CovarianceErrorDecomp

/-! ### 2. Shared Step-Size Averages and Scalar Product Damping Helpers -/

section DampingHelpers

/-- Average step-size bound for $\varphi \in (0, 1)$ (`appendix.tex:1797`):
`(1 / t) * ∑_{i < t} stepSize C_φ φ i ≤ C * stepSize C_φ φ t` for all `t ≥ 1`. -/
theorem avg_stepSize_le {C_φ φ : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, stepSize C_φ φ i ≤ C * stepSize C_φ φ t := by
  refine ⟨(2 : ℝ) ^ φ / (1 - φ), div_pos (Real.rpow_pos_of_pos zero_lt_two φ) (sub_pos.mpr hφ1),
    fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsum := sum_rpow_neg_le_div hφ0.le hφ1 t
  have hpow_le : ((t : ℝ) + 1) ^ φ ≤ (2 : ℝ) ^ φ * (t : ℝ) ^ φ :=
    (Real.rpow_le_rpow (by positivity) (by linarith : (t : ℝ) + 1 ≤ 2 * (t : ℝ)) hφ0.le).trans_eq
      (Real.mul_rpow (by norm_num) ht_pos.le)
  have hratio : (t : ℝ) ^ (-φ) ≤ (2 : ℝ) ^ φ * ((t : ℝ) + 1) ^ (-φ) := by
    have hp1 : 0 < (t : ℝ) ^ φ := Real.rpow_pos_of_pos ht_pos φ
    have hp2 : 0 < ((t : ℝ) + 1) ^ φ := Real.rpow_pos_of_pos (by positivity) φ
    rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ hp2, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hp1]
    exact hpow_le
  have htr : (1 / (t : ℝ)) * (t : ℝ) ^ (1 - φ) = (t : ℝ) ^ (-φ) := by
    rw [Real.rpow_sub ht_pos, Real.rpow_one, Real.rpow_neg ht_pos.le]; field_simp [ht_pos.ne']
  have hsum_eq : ∑ i ∈ Finset.range t, stepSize C_φ φ i =
      C_φ * ∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-φ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stepSize_def, Real.rpow_neg (by positivity), div_eq_mul_inv]
  calc (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, stepSize C_φ φ i
      = (1 / (t : ℝ)) * (C_φ * ∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-φ)) := by rw [hsum_eq]
    _ ≤ (1 / (t : ℝ)) * (C_φ * ((1 / (1 - φ)) * (t : ℝ) ^ (1 - φ))) := by gcongr
    _ = (C_φ / (1 - φ)) * (t : ℝ) ^ (-φ) := by rw [← htr]; ring
    _ ≤ (C_φ / (1 - φ)) * ((2 : ℝ) ^ φ * ((t : ℝ) + 1) ^ (-φ)) := by gcongr
    _ = ((2 : ℝ) ^ φ / (1 - φ)) * stepSize C_φ φ t := by
        rw [stepSize_def, Real.rpow_neg (by positivity), div_eq_mul_inv]; ring

/-- Damping polynomial-rate bound for a shifted scalar transition product:
if `C_φ > 0`, `φ ∈ (0, 1)`, `lam > 0`, and `∀ l ≥ j₀, stepSize C_φ φ l * lam ≤ 1`, then for any
exponent `p : ℝ`,
`∃ M > 0, ∀ i, scalarStepProd (stepSize C_φ φ) lam j₀ i ≤ M * (stepSize C_φ φ i) ^ p`. -/
theorem exists_scalarStepProd_pow_bound {C_φ φ lam p : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hlam : 0 < lam) {j₀ : ℕ} (hj₀ : ∀ l ≥ j₀, stepSize C_φ φ l * lam ≤ 1) :
    ∃ M > 0, ∀ i : ℕ,
      scalarStepProd (stepSize C_φ φ) lam j₀ i ≤ M * (stepSize C_φ φ i) ^ p := by
  let u : ℕ → ℝ := fun i ↦ scalarStepProd (stepSize C_φ φ) lam j₀ i
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by
    dsimp [u]
    by_cases hji : j₀ ≤ i
    · exact scalarStepProd_nonneg fun l hl ↦ hj₀ l (Finset.mem_Ico.mp hl).1
    · rw [scalarStepProd_of_ge _ _ (Nat.le_of_not_ge hji)]; exact zero_le_one
  have hrec : ∀ i ≥ j₀,
      u (i + 1) ≤ (1 - lam * stepSize C_φ φ i) * u i + 0 * (stepSize C_φ φ i) ^ (p + 1) :=
    fun i hi ↦ by
      dsimp [u]; rw [scalarStepProd_succ_right _ _ hi, zero_mul, add_zero, mul_comm, mul_comm lam]
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_stepSize_pow_of_rec hu_nn hC hφ0 hφ1 hlam le_rfl hrec
  refine ⟨M₀ + 1, by linarith, fun i ↦ ?_⟩
  have hpos := Real.rpow_nonneg (stepSize_nonneg (φ := φ) hC.le i) p
  have hmul := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : M₀ ≤ M₀ + 1) hpos
  linarith [hM₀ i]

private lemma finset_one_le_prod_real {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hs1 := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma finset_prod_le_prod_real {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hsg := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

private lemma finset_prod_le_prod_of_subset_real {α : Type*} {s t : Finset α}
    (hst : s ⊆ t) {f : α → ℝ} (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  classical
  have heq : ∏ x ∈ t, f x = (∏ x ∈ s, f x) * ∏ x ∈ t \ s, f x := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hst]
  rw [heq]
  have hs0 : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx ↦ zero_le_one.trans (hf x (hst hx))
  have hd1 : 1 ≤ ∏ x ∈ t \ s, f x :=
    finset_one_le_prod_real (t \ s) fun x hx ↦ hf x (Finset.mem_sdiff.mp hx).1
  exact le_mul_of_one_le_right hs0 hd1

/-- Uniform split bound on `|scalarStepProd (stepSize C_φ φ) eig m n|` across eigenvalues
`lam_m ≤ eig ≤ lam_M` (`0 < lam_m`), isolating finite factors `< j₀`. -/
theorem abs_scalarStepProd_split_le {C_φ φ lam_m lam_M eig : ℝ} (hC : 0 < C_φ)
    (hlam_pos : 0 < lam_m) (hlam_lo : lam_m ≤ eig) (hlam_hi : eig ≤ lam_M) {j₀ : ℕ}
    (hj₀ : ∀ l ≥ j₀, stepSize C_φ φ l * lam_M ≤ 1) (m n : ℕ) :
    |scalarStepProd (stepSize C_φ φ) eig m n| ≤
      (∏ l ∈ Finset.range j₀, (1 + stepSize C_φ φ l * lam_M)) *
        scalarStepProd (stepSize C_φ φ) lam_m (max m j₀) n := by
  let C_pref : ℝ := ∏ l ∈ Finset.range j₀, (1 + stepSize C_φ φ l * lam_M)
  have hfac_ge1 : ∀ l, 1 ≤ 1 + stepSize C_φ φ l * lam_M := fun l ↦ by
    have : 0 ≤ stepSize C_φ φ l * lam_M := mul_nonneg (stepSize_nonneg hC.le l) (by linarith)
    linarith
  have hC_ge1 : 1 ≤ C_pref := finset_one_le_prod_real _ fun l _ ↦ hfac_ge1 l
  have htail_nn : ∀ {k}, j₀ ≤ k →
      0 ≤ scalarStepProd (stepSize C_φ φ) lam_m k n := fun {k} hk ↦
    scalarStepProd_nonneg fun l hl ↦ by
      have := hj₀ l (hk.trans (Finset.mem_Ico.mp hl).1)
      have := stepSize_nonneg (φ := φ) hC.le l
      nlinarith
  have htail_le : ∀ {k}, j₀ ≤ k →
      |scalarStepProd (stepSize C_φ φ) eig k n| ≤
        scalarStepProd (stepSize C_φ φ) lam_m k n := fun {k} hk ↦ by
    rw [scalarStepProd_def, scalarStepProd_def, Finset.abs_prod]
    refine finset_prod_le_prod_real _ (fun _ _ ↦ abs_nonneg _) fun l hl ↦ ?_
    have h1 := hj₀ l (hk.trans (Finset.mem_Ico.mp hl).1)
    have h2 := stepSize_nonneg (φ := φ) hC.le l
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have hpref_le : ∀ r ≤ j₀, |scalarStepProd (stepSize C_φ φ) eig m r| ≤ C_pref := fun r hr ↦ by
    rw [scalarStepProd_def, Finset.abs_prod]
    calc ∏ l ∈ Finset.Ico m r, |1 - stepSize C_φ φ l * eig|
        ≤ ∏ l ∈ Finset.Ico m r, (1 + stepSize C_φ φ l * lam_M) :=
          finset_prod_le_prod_real _ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ by
            have := stepSize_nonneg (φ := φ) hC.le l
            exact (abs_sub _ _).trans (by rw [abs_one, abs_mul, abs_of_nonneg this,
              abs_of_nonneg (by linarith)]; nlinarith)
      _ ≤ C_pref := finset_prod_le_prod_of_subset_real
          (fun l hl ↦ Finset.mem_range.mpr ((Finset.mem_Ico.mp hl).2.trans_le hr))
          (fun l _ ↦ hfac_ge1 l)
  by_cases hmn : m ≤ n
  · by_cases hmj : j₀ ≤ m
    · rw [max_eq_left hmj]
      exact (htail_le hmj).trans (le_mul_of_one_le_left (htail_nn hmj) hC_ge1)
    · have hlt : m < j₀ := Nat.lt_of_not_le hmj
      rw [max_eq_right hlt.le]
      by_cases hnj : n ≤ j₀
      · rw [scalarStepProd_of_ge _ _ hnj, mul_one]; exact hpref_le n hnj
      · have hj_n : j₀ ≤ n := Nat.le_of_not_le hnj
        rw [← scalarStepProd_mul_split _ _ hlt.le hj_n, abs_mul]
        exact mul_le_mul (hpref_le j₀ le_rfl) (htail_le le_rfl) (abs_nonneg _) (by positivity)
  · have hnm : n ≤ m := Nat.le_of_not_le hmn
    rw [scalarStepProd_of_ge _ _ hnm, abs_one,
      scalarStepProd_of_ge _ _ (hnm.trans (le_max_left m j₀)), mul_one]
    exact hC_ge1

/-- Uniform unshifted scalar transition bound: for `C_φ > 0`, `φ > 0`, `0 < lam_m ≤ lam_M`,
letting `lam_lo := min lam_m (1 / (2 * C_φ))`, we have `0 < lam_lo`,
`stepSize C_φ φ l * lam_lo ≤ 1 / 2` for all `l`, and a constant `C_sp > 0` such that
`|scalarStepProd (stepSize C_φ φ) eig m n| ≤ C_sp * scalarStepProd (stepSize C_φ φ) lam_lo m n`
for all `eig ∈ [lam_m, lam_M]` and all `m, n : ℕ`. -/
theorem abs_scalarStepProd_le_uniform {C_φ φ lam_m lam_M : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ)
    (hlam_pos : 0 < lam_m) (hlam_le : lam_m ≤ lam_M) :
    let lam_lo := min lam_m (1 / (2 * C_φ))
    0 < lam_lo ∧ (∀ l : ℕ, stepSize C_φ φ l * lam_lo ≤ 1 / 2) ∧
      ∃ C_sp > 0, ∀ eig : ℝ, lam_m ≤ eig → eig ≤ lam_M → ∀ m n : ℕ,
        |scalarStepProd (stepSize C_φ φ) eig m n| ≤
          C_sp * scalarStepProd (stepSize C_φ φ) lam_lo m n := by
  intro lam_lo
  have hlam_lo_pos : 0 < lam_lo := lt_min hlam_pos (by positivity)
  have hstep_le : ∀ l : ℕ, stepSize C_φ φ l * lam_lo ≤ 1 / 2 := fun l ↦ by
    have h1 : stepSize C_φ φ l ≤ C_φ :=
      (stepSize_antitone hC.le hφ0.le (Nat.zero_le l)).trans_eq (by simp [stepSize_def])
    have h2 : lam_lo ≤ 1 / (2 * C_φ) := min_le_right _ _
    calc stepSize C_φ φ l * lam_lo ≤ C_φ * (1 / (2 * C_φ)) :=
          mul_le_mul h1 h2 hlam_lo_pos.le hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  have hlim : Tendsto (fun l : ℕ ↦ stepSize C_φ φ l * lam_M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (stepSize_tendsto_zero (C_φ := C_φ) hφ0).mul_const lam_M
  obtain ⟨j₀, hj₀⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let C₁ : ℝ := 2 * (1 + C_φ * lam_M)
  have hC₁_ge1 : 1 ≤ C₁ := by
    dsimp [C₁]; linarith [mul_nonneg hC.le (hlam_pos.trans_le hlam_le).le]
  refine ⟨hlam_lo_pos, hstep_le, C₁ ^ j₀, pow_pos (by linarith) j₀, fun eig hlo hhi m n ↦ ?_⟩
  rw [scalarStepProd_def, scalarStepProd_def, Finset.abs_prod]
  let w : ℕ → ℝ := fun l ↦ if l < j₀ then C₁ else 1
  have hw_ge1 : ∀ l, 1 ≤ w l := fun l ↦ by
    dsimp [w]; split_ifs
    · exact hC₁_ge1
    · exact le_rfl
  have hfac : ∀ l ∈ Finset.Ico m n,
      |1 - stepSize C_φ φ l * eig| ≤ w l * (1 - stepSize C_φ φ l * lam_lo) := fun l _ ↦ by
    have hφl_nn := stepSize_nonneg (φ := φ) hC.le l
    have hφl_le : stepSize C_φ φ l ≤ C_φ :=
      (stepSize_antitone hC.le hφ0.le (Nat.zero_le l)).trans_eq (by simp [stepSize_def])
    have hlo_half : 1 / 2 ≤ 1 - stepSize C_φ φ l * lam_lo := by linarith [hstep_le l]
    dsimp [w]
    by_cases hlj : l < j₀
    · simp only [hlj, ↓reduceIte]
      have habs : |1 - stepSize C_φ φ l * eig| ≤ 1 + C_φ * lam_M :=
        (abs_sub _ _).trans (by
          rw [abs_one, abs_mul, abs_of_nonneg hφl_nn,
            abs_of_nonneg (hlam_pos.trans_le hlo).le]
          nlinarith [hlam_pos.trans_le hlo])
      dsimp [C₁]; nlinarith
    · simp only [hlj, ↓reduceIte, one_mul]
      have h1 := (hj₀ l (Nat.not_lt.mp hlj)).le
      have hlam_lo_eig : lam_lo ≤ eig := (min_le_left _ _).trans hlo
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
  calc ∏ l ∈ Finset.Ico m n, |1 - stepSize C_φ φ l * eig|
      ≤ ∏ l ∈ Finset.Ico m n, (w l * (1 - stepSize C_φ φ l * lam_lo)) :=
        finset_prod_le_prod_real _ (fun _ _ ↦ abs_nonneg _) hfac
    _ = (∏ l ∈ Finset.Ico m n, w l) * ∏ l ∈ Finset.Ico m n, (1 - stepSize C_φ φ l * lam_lo) :=
        Finset.prod_mul_distrib
    _ ≤ (∏ _l ∈ Finset.range j₀, C₁) *
          ∏ l ∈ Finset.Ico m n, (1 - stepSize C_φ φ l * lam_lo) := by
        refine mul_le_mul_of_nonneg_right ?_
          (Finset.prod_nonneg fun l _ ↦ by linarith [hstep_le l])
        calc ∏ l ∈ Finset.Ico m n, w l
            ≤ ∏ l ∈ Finset.Ico m n ∪ Finset.range j₀, w l :=
              finset_prod_le_prod_of_subset_real Finset.subset_union_left (fun l _ ↦ hw_ge1 l)
          _ = ∏ l ∈ Finset.range j₀, w l := by
              refine (Finset.prod_subset Finset.subset_union_right fun l _ hl ↦ ?_).symm
              have hnot : ¬ l < j₀ := fun h ↦ hl (Finset.mem_range.mpr h)
              simp [w, hnot]
          _ = ∏ _l ∈ Finset.range j₀, C₁ :=
              Finset.prod_congr rfl fun l hl ↦ by simp [w, Finset.mem_range.mp hl]
    _ = C₁ ^ j₀ * ∏ l ∈ Finset.Ico m n, (1 - stepSize C_φ φ l * lam_lo) := by
        rw [Finset.prod_const, Finset.card_range]

/-- Double-sum symmetry bound over `Finset.range t ×ˢ Finset.range t`. -/
theorem sum_sq_symm_le (t : ℕ) {g : ℕ → ℕ → ℝ} (hg_nn : ∀ m₁ m₂, 0 ≤ g m₁ m₂)
    (hg_symm : ∀ m₁ m₂, g m₁ m₂ = g m₂ m₁) :
    ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂ ≤
      2 * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ := by
  have hpt : ∀ m₁ ∈ Finset.range t, ∀ m₂ ∈ Finset.range t,
      g m₁ m₂ ≤ (if m₂ ≤ m₁ then g m₁ m₂ else 0) + (if m₁ ≤ m₂ then g m₁ m₂ else 0) := by
    intro m₁ _ m₂ _
    by_cases h : m₂ ≤ m₁
    · simp only [h, ↓reduceIte]; linarith [show 0 ≤ if m₁ ≤ m₂ then g m₁ m₂ else 0 by
        split_ifs <;> [exact hg_nn m₁ m₂; exact le_rfl]]
    · have h' : m₁ ≤ m₂ := Nat.le_of_not_le h
      simp only [h, h', ↓reduceIte, zero_add]; exact le_rfl
  have h1 : ∀ m₁, ∑ m₂ ∈ Finset.range t, (if m₂ ≤ m₁ then g m₁ m₂ else 0) ≤
      ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ := fun m₁ ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m₂ hm₂ ↦ ?_) (fun _ _ _ ↦ hg_nn _ _)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm₂).2)
  have h2 : ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, (if m₁ ≤ m₂ then g m₁ m₂ else 0) ≤
      ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m₂ _ ↦ ?_
    simpa only [hg_symm m₂] using h1 m₂
  calc ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂
      ≤ ∑ m₁ ∈ Finset.range t,
          ∑ m₂ ∈ Finset.range t, ((if m₂ ≤ m₁ then g m₁ m₂ else 0) +
            (if m₁ ≤ m₂ then g m₁ m₂ else 0)) :=
        Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum (hpt m₁ hm₁)
    _ = (∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, (if m₂ ≤ m₁ then g m₁ m₂ else 0)) +
          (∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, (if m₁ ≤ m₂ then g m₁ m₂ else 0)) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ (∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂) +
          (∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂) :=
        add_le_add (Finset.sum_le_sum fun m₁ _ ↦ h1 m₁) h2
    _ = 2 * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ := by ring

end DampingHelpers

/-! ### 3. Non-Circular Spectral and Lyapunov Prerequisites Under Lemma 4.5 -/

section NonCircularLemma45

private lemma le_one_add_sq_real {r : ℝ} (hr : 0 ≤ r) : r ≤ 1 + r ^ 2 := by
  by_cases hr1 : r ≤ 1 <;> nlinarith

/-- Non-circular derivation of symmetry, `SketchAssumption ... 1`, `γ_S • 1 ≤ Z^\star`,
spectral bounds on $\mathcal{R} = I - K^\star$, positive semidefiniteness of $\Gamma^\star$ and
$\Sigma^\star$, and uniform fourth-moment bounds for $\tilde{\boldsymbol{\theta}}_k$ under
Lemma 4.5 hypotheses (`main.tex:517–533`). -/
theorem lemma45_resOp_and_sketch_props {Ω Ξ : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {d s τ : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    let R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
    let GammaStar := sketchedNoiseCov μ_ξ μ_S τ H F xStar
    let SigmaStar := newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ
    B₀.IsSymm ∧
      SketchAssumption P ℱ g H_est B S μ_S γ_S (1 + Υ_S) 1 ∧
      γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id ∧
      (sketchExpectedMarginalOp μ_S τ (H xStar)).IsSymm ∧
      ‖sketchExpectedMarginalOp μ_S τ (H xStar)‖ ≤ γ_H / (2 * Υ_H) ∧
      R.IsSymm ∧ 1 / 2 < limitingResidualMinEig μ_S τ (H xStar) ∧
      limitingResidualMinEig μ_S τ (H xStar) ≤ 3 / 2 ∧
      limitingResidualMinEig μ_S τ (H xStar) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R ∧
      R ≤ (3 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (R - lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
      GammaStar.PosSemidef ∧ SigmaStar.PosSemidef ∧ SigmaStar.IsSymm ∧
      (∃ C_θ4 > 0, ∀ k,
        Integrable (fun ω ↦ ‖stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ^ 4) P ∧
        ∫ ω, ‖stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ^ 4 ∂P ≤ C_θ4) := by
  intro R GammaStar SigmaStar
  have : IsProbabilityMeasure μ_ξ := hModel.1; have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1; have hγH := hf.1; have hγS := hSketch.2.1; have hΥS := hSketch.2.2.1
  have hB₀s : B₀.IsSymm := (posDef_of_smul_one_le hγH hB₀.1).isHermitian.isSymm
  have hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    fun t ω ↦ (hModel.hessianEst_bounds t ω).2
  have hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t) := fun t ↦ (hHess.2.2.2 t).2.1.measurable
  have hS_m : Measurable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ (‖M‖ * ‖M.pinv‖) ^ (1 : ℝ)) :=
    ((continuous_norm.measurable.mul
      (continuous_norm.measurable.comp Matrix.measurable_pinv)).pow_const 1)
  have hS_int1 : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ (‖M‖ * ‖M.pinv‖) ^ (1 : ℝ)) μ_S :=
    ((integrable_const (1 : ℝ)).add hSketch.2.2.2.2.1).mono' hS_m.aestronglyMeasurable
      (Eventually.of_forall fun M ↦ by
        have hnn : 0 ≤ ‖M‖ * ‖M.pinv‖ := by positivity
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn 1), Real.rpow_one]
        simpa only [Pi.add_apply, Real.rpow_two] using le_one_add_sq_real hnn)
  have hS_bd1 : (∫ M : Matrix (Fin d) (Fin s) ℝ, (‖M‖ * ‖M.pinv‖) ^ (1 : ℝ) ∂μ_S) ≤ 1 + Υ_S := by
    have hle := integral_mono hS_int1 ((integrable_const (1 : ℝ)).add hSketch.2.2.2.2.1)
      fun M ↦ by
        have hnn : 0 ≤ ‖M‖ * ‖M.pinv‖ := by positivity
        rw [Real.rpow_one]
        simpa only [Pi.add_apply, Real.rpow_two] using le_one_add_sq_real hnn
    simp only [Pi.add_apply] at hle
    rw [integral_add (integrable_const 1) hSketch.2.2.2.2.1, integral_const, probReal_univ,
      one_smul] at hle
    linarith [hSketch.2.2.2.2.2.1]
  have hSketch1 : SketchAssumption P ℱ g H_est B S μ_S γ_S (1 + Υ_S) 1 :=
    ⟨hSketch.1, hγS, by linarith, zero_le_one, hS_int1, hS_bd1, hSketch.2.2.2.2.2.2⟩
  have hZstar_symm : (expectedSketchProj μ_S (H xStar) id).IsSymm :=
    isSymm_expectedSketchProj (hf.2.2.2.1.2 xStar).2
  have hInt_c : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S := by
    simpa only [Real.rpow_one] using hS_int1
  have hΥ_c : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ 1 + Υ_S := by
    simpa only [Real.rpow_one] using hS_bd1
  obtain ⟨M_B, hMB_pos, hMB_bd⟩ := second_moment_hessianAvg_rate hf hxStar hGrad hHess
    hSketch htraj hB₀ hH_est hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hZstar_lo : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hZstar_symm.sub (isSymm_one.smul γ_S))) fun v ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    set vv : ℝ := v ⬝ᵥ v
    have hvv_nn : 0 ≤ vv := by
      have : ‖WithLp.toLp 2 v‖ ^ 2 = vv := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, vv]
      linarith [sq_nonneg ‖WithLp.toLp 2 v‖]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set L_z : ℝ := 2 * (1 + Υ_S) / γ_H
    have hLz_pos : 0 < L_z := by positivity
    set δ : ℝ := ε / (L_z * (vv + 1))
    have hδ_pos : 0 < δ := by positivity
    have hlim : Tendsto (fun t ↦ M_B * stepSize C_φ φ t) atTop (𝓝 0) := by
      simpa only [mul_zero] using (stepSize_tendsto_zero (C_φ := C_φ) (by linarith)).const_mul M_B
    obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds (sq_pos_of_pos hδ_pos))).exists
    have hB_meas_t : Measurable[ℱ t] (B t) := htraj.measurable_hessianAvg hH_meas t
    have hB2_int : Integrable (fun ω ↦ ‖B t ω - H xStar‖ ^ 2) P := by
      have hsm : StronglyMeasurable[m0] (fun ω ↦ B t ω - H xStar) :=
        (measurable_mat_sub ((hB_meas_t).mono (ℱ.le t) le_rfl)
          (measurable_const (a := H xStar))).stronglyMeasurable
      refine (integrable_const ((Υ_H + ‖H xStar‖) ^ 2)).mono'
        (hsm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hBt : ‖B t ω‖ ≤ Υ_H := by
        rw [htraj.2.1 t ω]
        exact (hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀
          (fun i ↦ hModel.hessianEst_bounds i ω) t).2.2.2.2.2.1
      exact (sq_le_sq₀ (norm_nonneg _) (by have := hγH.trans hf.2.1; positivity)).mpr
        ((norm_sub_le _ _).trans (add_le_add hBt le_rfl))
    have hex_ω : ∃ ω, ‖B t ω - H xStar‖ < δ ∧
        γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (B t ω) id := by
      by_contra hno
      push Not at hno
      let G : Set Ω :=
        {ω | γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (B t ω) id}
      let E : Set Ω := {ω | δ ^ 2 ≤ ‖B t ω - H xStar‖ ^ 2}
      have hGE : G ⊆ E := fun ω hω ↦ by
        simp only [G, E, Set.mem_ofPred_eq] at hω ⊢
        refine (sq_le_sq₀ hδ_pos.le (norm_nonneg _)).mpr ?_
        by_contra hlt
        push Not at hlt
        exact hno ω hlt hω
      have hGc : P Gᶜ = 0 := ae_iff.mp (hSketch.2.2.2.2.2.2 t).2.2.2.2
      have hG1 : (1 : ℝ≥0∞) ≤ P G := by
        have hu := measure_union_le (μ := P) G Gᶜ
        rw [Set.union_compl_self, measure_univ, hGc, add_zero] at hu
        exact hu
      have hE_real : 1 ≤ P.real E := by
        have := ENNReal.toReal_mono (measure_ne_top P E) (hG1.trans (measure_mono hGE))
        simpa [Measure.real] using this
      have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hB2_int (δ ^ 2)
      have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      have hlt : δ ^ 2 * 1 < δ ^ 2 * 1 := by
        calc δ ^ 2 * 1 ≤ δ ^ 2 * P.real E := mul_le_mul_of_nonneg_left hE_real hδ2_pos.le
          _ ≤ ∫ ω, ‖B t ω - H xStar‖ ^ 2 ∂P := hmk
          _ ≤ M_B * stepSize C_φ φ t := hMB_bd t
          _ < δ ^ 2 := ht
          _ = δ ^ 2 * 1 := (mul_one _).symm
      exact lt_irrefl _ hlt
    obtain ⟨ω, hB_lt, hZ_ω⟩ := hex_ω
    have hB_ω := hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀
      (fun i ↦ hModel.hessianEst_bounds i ω) t
    rw [← htraj.2.1 t ω] at hB_ω
    have hZ_diff : ‖expectedSketchProj μ_S (B t ω) id - expectedSketchProj μ_S (H xStar) id‖ ≤
        L_z * δ :=
      (norm_expectedSketchProj_sub_le hγH hB_ω.1 (hf.2.2.2.1.2 xStar).2 hB_ω.2.1
        (hf.2.2.2.2.1 xStar).1 hInt_c hΥ_c).trans
        (mul_le_mul_of_nonneg_left hB_lt.le hLz_pos.le)
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hu_sq : ‖u‖ ^ 2 = vv := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [u, dotProduct, sq, vv]
    have hquad_lo : γ_S * vv ≤ v ⬝ᵥ (expectedSketchProj μ_S (B t ω) id *ᵥ v) := by
      simpa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, vv, sub_nonneg] using (Matrix.le_iff.mp hZ_ω).dotProduct_mulVec_nonneg v
    have hquad_diff : v ⬝ᵥ (expectedSketchProj μ_S (B t ω) id *ᵥ v) -
        v ⬝ᵥ (expectedSketchProj μ_S (H xStar) id *ᵥ v) ≤ L_z * δ * vv := by
      set M := expectedSketchProj μ_S (B t ω) id - expectedSketchProj μ_S (H xStar) id
      have heq : v ⬝ᵥ (expectedSketchProj μ_S (B t ω) id *ᵥ v) -
          v ⬝ᵥ (expectedSketchProj μ_S (H xStar) id *ᵥ v) = ⟪u, M.toEuclideanLin u⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm _ u.ofLp]
        change _ = v ⬝ᵥ (M *ᵥ v)
        rw [Matrix.sub_mulVec, dotProduct_sub]
      rw [heq]
      refine (real_inner_le_norm u (M.toEuclideanLin u)).trans ?_
      calc ‖u‖ * ‖M.toEuclideanLin u‖
          ≤ ‖u‖ * (‖M‖ * ‖u‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec u) (norm_nonneg u)
        _ = ‖M‖ * ‖u‖ ^ 2 := by ring
        _ ≤ (L_z * δ) * vv := by rw [hu_sq]; exact mul_le_mul_of_nonneg_right hZ_diff hvv_nn
    have hε_eq : L_z * δ * (vv + 1) = ε := by
      dsimp [δ]; field_simp [hLz_pos.ne', (by linarith : vv + 1 ≠ 0)]
    have hLzδ_nn : 0 ≤ L_z * δ := mul_nonneg hLz_pos.le hδ_pos.le
    nlinarith
  have hx0_rpow : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ (4 : ℝ)) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx0
  obtain ⟨hK_le, hR_symm, hlam_gt, hlam_le, hR_lo, hR_hi⟩ :=
    resOp_bounds hf hxStar hGrad (by norm_num) hSketch1 htraj hB₀s hB₀
      hH_meas hModel.hessianEst_bounds (fun t ↦ (hHess.2.2.2 t).2.2.2.1)
      hCφ hφ1 hφ2.le hx0_rpow hτ hτ_cond
  have hKs_symm : (sketchExpectedMarginalOp μ_S τ (H xStar)).IsSymm :=
    isSymm_expectedMarginalOp (isSymm_expectedSketchProj (μ_S := μ_S) (hf.2.2.2.1.2 xStar).2)
      _ _ _ τ
  have hR_pd : (R - lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    posDef_resOp_sub_lyapunovZeta hCφ (by linarith) hR_lo (fun h ↦ absurd h hφ2.ne)
  have hGamma_psd : GammaStar.PosSemidef :=
    posSemidef_sketchedNoiseCov (hf.2.2.2.1.2 xStar).2 hγS hZstar_lo
      (hModel.memLp_two_grad_xStar hGrad (by norm_num) htraj.1)
  have hSigma_psd : SigmaStar.PosSemidef := posSemidef_lyapunovCov hR_pd hGamma_psd
  have hSigma_symm : SigmaStar.IsSymm := hSigma_psd.isHermitian.isSymm
  have hθ4 := integral_norm_stationaryNewtonNoise_pow_four_le hModel hGrad hSketch htraj.1 hZstar_lo
  exact ⟨hB₀s, hSketch1, hZstar_lo, hKs_symm, hK_le, hR_symm, hlam_gt, hlam_le, hR_lo, hR_hi,
    hR_pd, hGamma_psd, hSigma_psd, hSigma_symm, hθ4⟩

end NonCircularLemma45

end Papers.arxiv_2604_23436
