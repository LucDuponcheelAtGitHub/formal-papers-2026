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

public import Papers.arxiv_2604_23436.LocalConvergenceRates
public import Papers.arxiv_2604_23436.NoiseCovarianceLimit

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Error Decomposition and Almost-Sure Claims (a), (d) for Sketched Online Newton

This module formalizes the predictable truncation event, 4-term scaled iterate error
decomposition (`\eqref{equ:At}`, `\eqref{equ:error_decomposition}`, `appendix.tex:963–986`),
trajectory measurability and moment properties, and Claims (a) and (d)
(`appendix.tex:997–1016, 1239–1246`) of Wang–Du–Na (`arXiv:2604.23436v2`), proved under
standard Lean axioms:

1. **Truncation and decomposition**: `condNewtonNoiseCov`, `noiseCovTruncEvent`,
   `measurableSet_noiseCovTruncEvent`, `errorTermI1`–`errorTermI4`,
   `scaled_iterate_error_eq_sum_I1_I4`.
2. **Trajectory properties and Claims (a), (d)**: `trajectory_properties`,
   `tendsto_errorTermI1_ae`, `tendsto_errorTermI4_ae`, plus shared measurability and step-size
   perturbation helpers.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

section ErrorDecomposition

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}

/-- **Conditional martingale-difference noise covariance**
$\Gamma_{i-1} = \mathbb{E}[\boldsymbol{\theta}_i \boldsymbol{\theta}_i^\top \mid \mathcal{F}_{i-1}]$
(`\eqref{equ:At}`, `appendix.tex:969`), where Lean `ℱ i` models $\mathcal{F}_{i-1}$. -/
noncomputable def condNewtonNoiseCov (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) :
    Ω → Matrix (Fin d) (Fin d) ℝ :=
  P[fun ω ↦ Matrix.vecMulVec (newtonNoise μ_S τ f x g B S i ω).ofLp
    (newtonNoise μ_S τ f x g B S i ω).ofLp | ℱ i]

/-- Definitional expansion of `condNewtonNoiseCov`. -/
theorem condNewtonNoiseCov_def (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) :
    condNewtonNoiseCov P ℱ μ_S τ f x g B S i =
      P[fun ω ↦ Matrix.vecMulVec (newtonNoise μ_S τ f x g B S i ω).ofLp
        (newtonNoise μ_S τ f x g B S i ω).ofLp | ℱ i] := by rfl

/-- **Predictable conditional-covariance truncation event**
$\mathcal{A}_{i-1} = \{\|\Gamma_{i-1}\| \le 2\|\Gamma^\star\| \vee 1\}$ (`\eqref{equ:At}`,
`appendix.tex:971`), indexed at `i` so Lean `ℱ i` matches $\mathcal{F}_{i-1}$. -/
def noiseCovTruncEvent (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0) (μ_ξ : Measure Ξ)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) : Set Ω :=
  {ω | ‖condNewtonNoiseCov P ℱ μ_S τ f x g B S i ω‖ ≤
    max (2 * ‖sketchedNoiseCov μ_ξ μ_S τ H F xStar‖) 1}

/-- Definitional expansion of `noiseCovTruncEvent`. -/
theorem noiseCovTruncEvent_def (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0) (μ_ξ : Measure Ξ)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) :
    noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i =
      {ω | ‖condNewtonNoiseCov P ℱ μ_S τ f x g B S i ω‖ ≤
        max (2 * ‖sketchedNoiseCov μ_ξ μ_S τ H F xStar‖) 1} := by rfl

/-- Predictable measurability of `noiseCovTruncEvent` (`appendix.tex:1019`):
`noiseCovTruncEvent ... i` is `ℱ i`-measurable for every `i : ℕ`. -/
theorem measurableSet_noiseCovTruncEvent (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (μ_ξ : Measure Ξ) (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (i : ℕ) :
    MeasurableSet[ℱ i] (noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i) := by
  rw [noiseCovTruncEvent_def, condNewtonNoiseCov_def]
  exact stronglyMeasurable_condExp.norm.measurableSet_le stronglyMeasurable_const

/-- **Initial-condition damping term**
$\mathcal{I}_{1,t} \coloneqq \varphi_{t-1}^{-1/2} \Pi_{t,0}(x_0 - x^\star)$
(`\eqref{equ:error_decomposition}`, `appendix.tex:983–984`). -/
noncomputable def errorTermI1 (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (1 / Real.sqrt (stepSize C_φ φ (t - 1))) •
    (stepTransProd (stepSize C_φ φ)
      (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t 0).toEuclideanLin (x 0 ω - xStar)

/-- Definitional expansion of `errorTermI1`. -/
theorem errorTermI1_def (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    errorTermI1 μ_S τ H xStar C_φ φ x t ω =
      (1 / Real.sqrt (stepSize C_φ φ (t - 1))) •
        (stepTransProd (stepSize C_φ φ)
          (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t 0).toEuclideanLin
          (x 0 ω - xStar) := by rfl

/-- **Truncated martingale-array main term**
$\mathcal{I}_{2,t} \coloneqq \varphi_{t-1}^{-1/2} \sum_{i=0}^{t-1} \varphi_i \Pi_{t,i+1}
\boldsymbol{\theta}_i \mathbf{1}_{\mathcal{A}_{i-1}}$
(`\eqref{equ:error_decomposition}`, `appendix.tex:983–984`). -/
noncomputable def errorTermI2 (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0) (μ_ξ : Measure Ξ)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / Real.sqrt (stepSize C_φ φ (t - 1))) •
    ∑ i ∈ Finset.range t, stepSize C_φ φ i •
      (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
        ((noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i).indicator
          (newtonNoise μ_S τ f x g B S i) ω)

/-- Definitional expansion of `errorTermI2`. -/
theorem errorTermI2_def (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0) (μ_ξ : Measure Ξ)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (t : ℕ) (ω : Ω) :
    errorTermI2 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S t ω =
      (1 / Real.sqrt (stepSize C_φ φ (t - 1))) •
        ∑ i ∈ Finset.range t, stepSize C_φ φ i •
          (stepTransProd (stepSize C_φ φ)
            (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
            ((noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i).indicator
              (newtonNoise μ_S τ f x g B S i) ω) := by rfl

/-- **Higher-order remainder accumulation term**
$\mathcal{I}_{3,t} \coloneqq \varphi_{t-1}^{-1/2} \sum_{i=0}^{t-1} \varphi_i \Pi_{t,i+1}
\boldsymbol{\delta}_i$ (`\eqref{equ:error_decomposition}`, `appendix.tex:983–984`). -/
noncomputable def errorTermI3 (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (1 / Real.sqrt (stepSize C_φ φ (t - 1))) •
    ∑ i ∈ Finset.range t, stepSize C_φ φ i •
      (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
        (newtonRemainder μ_S τ f H xStar x B i ω)

/-- Definitional expansion of `errorTermI3`. -/
theorem errorTermI3_def (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) (ω : Ω) :
    errorTermI3 μ_S τ f H xStar C_φ φ x B t ω =
      (1 / Real.sqrt (stepSize C_φ φ (t - 1))) •
        ∑ i ∈ Finset.range t, stepSize C_φ φ i •
          (stepTransProd (stepSize C_φ φ)
            (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
            (newtonRemainder μ_S τ f H xStar x B i ω) := by rfl

/-- **Complementary truncation tail term**
$\mathcal{I}_{4,t} \coloneqq \varphi_{t-1}^{-1/2} \sum_{i=0}^{t-1} \varphi_i \Pi_{t,i+1}
\boldsymbol{\theta}_i \mathbf{1}_{\mathcal{A}_{i-1}^c}$
(`\eqref{equ:error_decomposition}`, `appendix.tex:983–984`). -/
noncomputable def errorTermI4 (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0) (μ_ξ : Measure Ξ)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / Real.sqrt (stepSize C_φ φ (t - 1))) •
    ∑ i ∈ Finset.range t, stepSize C_φ φ i •
      (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
        ((noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i)ᶜ.indicator
          (newtonNoise μ_S τ f x g B S i) ω)

/-- Definitional expansion of `errorTermI4`. -/
theorem errorTermI4_def (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0) (μ_ξ : Measure Ξ)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) (C_φ φ : ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (t : ℕ) (ω : Ω) :
    errorTermI4 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S t ω =
      (1 / Real.sqrt (stepSize C_φ φ (t - 1))) •
        ∑ i ∈ Finset.range t, stepSize C_φ φ i •
          (stepTransProd (stepSize C_φ φ)
            (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
            ((noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i)ᶜ.indicator
              (newtonNoise μ_S τ f x g B S i) ω) := by rfl

/-- Matrix multiplication acts by composition under `Matrix.toEuclideanLin`. -/
theorem mul_toEuclideanLin_apply {d : ℕ} (A C : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (C.toEuclideanLin v) = (A * C).toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  change A *ᵥ (C *ᵥ v.ofLp) = (A * C) *ᵥ v.ofLp
  rw [mulVec_mulVec]

private lemma iterate_sub_eq_unrolled {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hBstar : IsUnit (H xStar)) {φ_seq : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ} {ω : Ω} (t : ℕ)
    (hstep : ∀ i < t, x (i + 1) ω =
      x i ω + φ_seq i • onlineNewtonDir μ_S τ (B i ω) (g i ω) (fun j ↦ S i j ω)) :
    x t ω - xStar =
      (stepTransProd φ_seq (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t 0).toEuclideanLin
          (x 0 ω - xStar) +
        ∑ i ∈ Finset.range t, φ_seq i • (stepTransProd φ_seq
          (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
          (newtonNoise μ_S τ f x g B S i ω + newtonRemainder μ_S τ f H xStar x B i ω) := by
  set R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  induction t with
  | zero => simp
  | succ k ih =>
    rw [iterate_sub_eq_linear_recursion (f := f) hBstar (hstep k (Nat.lt_succ_self k)),
      ih fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi), map_add, map_sum, mul_toEuclideanLin_apply,
      ← stepTransProd_succ_of_le φ_seq R (Nat.zero_le k), Finset.sum_range_succ, stepTransProd_self]
    have hsum_eq :
        ∑ i ∈ Finset.range k, (1 - φ_seq k • R).toEuclideanLin
          (φ_seq i • (stepTransProd φ_seq R k (i + 1)).toEuclideanLin
            (newtonNoise μ_S τ f x g B S i ω + newtonRemainder μ_S τ f H xStar x B i ω)) =
        ∑ i ∈ Finset.range k, φ_seq i • (stepTransProd φ_seq R (k + 1) (i + 1)).toEuclideanLin
          (newtonNoise μ_S τ f x g B S i ω + newtonRemainder μ_S τ f H xStar x B i ω) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [map_smul, mul_toEuclideanLin_apply,
          ← stepTransProd_succ_of_le φ_seq R (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
    rw [hsum_eq, show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
        (newtonNoise μ_S τ f x g B S k ω + newtonRemainder μ_S τ f H xStar x B k ω) =
      newtonNoise μ_S τ f x g B S k ω + newtonRemainder μ_S τ f H xStar x B k ω by simp, smul_add]
    abel

/-- **Scaled 4-term iterate error decomposition (`\eqref{equ:error_decomposition}`,
`appendix.tex:982–985`)**:
$\varphi_{t-1}^{-1/2} (x_t - x^\star) =
\mathcal{I}_{1,t} + \mathcal{I}_{2,t} + \mathcal{I}_{3,t} + \mathcal{I}_{4,t}$. -/
theorem scaled_iterate_error_eq_sum_I1_I4 (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (μ_ξ : Measure Ξ) {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) {xStar : EuclideanSpace ℝ (Fin d)}
    (hBstar : IsUnit (H xStar)) {C_φ φ : ℝ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (t : ℕ) (ω : Ω) :
    (1 / Real.sqrt (stepSize C_φ φ (t - 1))) • (x t ω - xStar) =
      errorTermI1 μ_S τ H xStar C_φ φ x t ω +
        errorTermI2 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S t ω +
        errorTermI3 μ_S τ f H xStar C_φ φ x B t ω +
        errorTermI4 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S t ω := by
  rw [iterate_sub_eq_unrolled (f := f) hBstar t (fun i _ ↦ htraj.2.2 i ω),
    errorTermI1_def, errorTermI2_def, errorTermI3_def, errorTermI4_def]
  have hsum :
      ∑ i ∈ Finset.range t, stepSize C_φ φ i • (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
        (newtonNoise μ_S τ f x g B S i ω + newtonRemainder μ_S τ f H xStar x B i ω) =
      ∑ i ∈ Finset.range t, stepSize C_φ φ i • (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
        ((noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i).indicator
          (newtonNoise μ_S τ f x g B S i) ω) +
      ∑ i ∈ Finset.range t, stepSize C_φ φ i • (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
        (newtonRemainder μ_S τ f H xStar x B i ω) +
      ∑ i ∈ Finset.range t, stepSize C_φ φ i • (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
        ((noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i)ᶜ.indicator
          (newtonNoise μ_S τ f x g B S i) ω) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set A_i := noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i
    have hsplit : newtonNoise μ_S τ f x g B S i ω =
        A_i.indicator (newtonNoise μ_S τ f x g B S i) ω +
          A_iᶜ.indicator (newtonNoise μ_S τ f x g B S i) ω := by
      by_cases hω : ω ∈ A_i <;> simp [hω]
    rw [hsplit, map_add, map_add, smul_add, smul_add]; abel
  rw [hsum, smul_add, smul_add, smul_add]; abel

end ErrorDecomposition

section TrajectoryAndClaimsAD

private lemma measurable_comp_fun {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f (g x)) := by
  simpa only [Function.comp_def] using hf.comp hg

private lemma measurable_comp₂ {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : β → γ → δ}
    (hf : Measurable (Function.uncurry f)) {g : α → β} {h : α → γ}
    (hg : Measurable g) (hh : Measurable h) : Measurable (fun x ↦ f (g x) (h x)) :=
  hf.comp (hg.prodMk hh)

/-- Pointwise matrix subtraction preserves measurability. -/
theorem measurable_mat_sub {X : Type*} [MeasurableSpace X] {m n : ℕ}
    {A B : X → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x - B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

/-- Matrix inversion on `Matrix (Fin d) (Fin d) ℝ` is measurable. -/
theorem measurable_matrix_inv_fin {d : ℕ} :
    Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  rw [show (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
      fun M ↦ M.det⁻¹ • M.adjugate by ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  have hadj : Continuous (Matrix.adjugate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.adjugate_apply]
      refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
      by_cases h : r = j
      · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne h]; fun_prop
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul hadj.measurable

/-- Applying `Matrix.toEuclideanLin` preserves measurability of matrix-vector pairs. -/
theorem measurable_toEuclideanLin_apply {X : Type*} [MeasurableSpace X] {d : ℕ}
    {M : X → Matrix (Fin d) (Fin d) ℝ} {v : X → EuclideanSpace ℝ (Fin d)}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun x ↦ (M x).toEuclideanLin (v x)) := by
  have hv' := measurable_comp_fun (f := WithLp.ofLp) (PiLp.continuous_ofLp 2 _).measurable hv
  have hmv : Measurable (fun x ↦ M x *ᵥ (v x).ofLp) :=
    Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).mul
        ((measurable_pi_apply j).comp hv')
  exact measurable_comp_fun (f := WithLp.toLp 2) (PiLp.continuous_toLp 2 _).measurable hmv

/-- Domination of squares by `1 + r ^ q` for `q ≥ 2` and `r ≥ 0`. -/
theorem sq_le_one_add_rpow {r q : ℝ} (hr : 0 ≤ r) (hq : 2 ≤ q) : r ^ 2 ≤ 1 + r ^ q := by
  by_cases hr1 : r ≤ 1
  · nlinarith [Real.rpow_nonneg hr q]
  · push Not at hr1
    have hle := Real.rpow_le_rpow_of_exponent_le hr1.le hq
    rw [Real.rpow_two] at hle; linarith

/-- Spectral-operator-norm upper bound from symmetric Loewner bounds `γ_H • 1 ≤ M ≤ Υ_H • 1`. -/
theorem norm_le_of_smul_bounds {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H : ℝ}
    (hγH : 0 < γ_H) (hγΥ : γ_H ≤ Υ_H) (hlo : γ_H • 1 ≤ M) (hhi : M ≤ Υ_H • 1) : ‖M‖ ≤ Υ_H := by
  have hpd := posDef_of_smul_one_le hγH hlo
  have heq : ‖M‖ = hpd.posSemidef.isHermitian.isSymm.maxEigenvalue :=
    hpd.posSemidef.maxEigenvalue_eq_l2_opNorm.symm
  rw [heq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; linarith
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    refine hpd.posSemidef.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
      using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg c

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}
  {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ}
  {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
  {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L q_g C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

private lemma condExp_hessianEst_ae_eq [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    {t : ℕ} (hx : Measurable[ℱ t] (x t)) :
    P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω) := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have hf := hModel.2.1.1
  rcases hModel.2.2.2.2.2.2 t with ⟨hξ_m, hξ_law, hind_ξ, _, _, hH_eq⟩
  have hHest_int : Integrable (H_est t) P :=
    Integrable.of_bound
      ((hModel.measurable_hessianEst_at hx).mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable Υ_H
      (Eventually.of_forall fun ω ↦ norm_le_of_smul_bounds hf.1 hf.2.1.le
        (hModel.hessianEst_bounds t ω).2.1 (hModel.hessianEst_bounds t ω).2.2)
  have heq : H_est t = fun ω ↦ HF (x t ω) (ξ t ω) := funext hH_eq
  rw [heq] at hHest_int ⊢
  filter_upwards [condExp_comp_indep_eq_integral (P := P) (m := ℱ t) (ℱ.le t) hx
    (hξ_m.mono (ℱ.le (t + 1)) le_rfl) hind_ξ (Φ := HF)
    hModel.2.2.2.1.stronglyMeasurable hHest_int] with ω hω
  rw [hω, hξ_law, ← (hModel.2.2.2.2.2.1 (x t ω)).2]

omit [MeasurableSpace Ξ] in
private lemma gradNoiseMomentBound_two_pt
    (hStoch : IsStochasticObjective f H F HF γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (y : EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    ‖gradient (fun u ↦ F u z) y - gradient f y‖ ^ (2 : ℝ) ≤
      8 * Υ_H ^ 2 * ‖y - xStar‖ ^ 2 + 2 * ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 := by
  have hf := hStoch.1
  have hΥH : 0 < Υ_H := hf.1.trans hf.2.1
  rw [Real.rpow_two]
  have h1 := hStoch.gradient_realization_lipschitz z xStar y
  have h2 : ‖gradient f y‖ ≤ Υ_H * ‖y - xStar‖ := by
    simpa only [hxStar, sub_zero] using gradient_lipschitz hf xStar y
  have htri : ‖gradient (fun u ↦ F u z) y - gradient f y‖ ≤
      2 * Υ_H * ‖y - xStar‖ + ‖gradient (fun u ↦ F u z) xStar‖ := by
    have ha := norm_sub_le (gradient (fun u ↦ F u z) y) (gradient f y)
    have hb := norm_add_le (gradient (fun u ↦ F u z) y - gradient (fun u ↦ F u z) xStar)
      (gradient (fun u ↦ F u z) xStar)
    rw [sub_add_cancel] at hb; linarith
  have hsq_le : (2 * Υ_H * ‖y - xStar‖ + ‖gradient (fun u ↦ F u z) xStar‖) ^ 2 ≤
      8 * Υ_H ^ 2 * ‖y - xStar‖ ^ 2 + 2 * ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 := by
    nlinarith [sq_nonneg (2 * Υ_H * ‖y - xStar‖ - ‖gradient (fun u ↦ F u z) xStar‖)]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans hsq_le

private lemma gradNoiseMomentBound_two_at_step [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hx_meas : ∀ t, Measurable[ℱ t] (x t))
    (hsq_star_int : Integrable (fun z ↦ ‖gradient (fun u ↦ F u z) xStar‖ ^ 2) μ_ξ) (t : ℕ) :
    Integrable (g t) P ∧ StronglyMeasurable[ℱ (t + 1)] (g t) ∧
      Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ (2 : ℝ)) P ∧
      P[g t | ℱ t] =ᵐ[P] (fun ω ↦ gradient f (x t ω)) ∧
      P[fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ (2 : ℝ) | ℱ t] ≤ᵐ[P] fun ω ↦
        (8 * Υ_H ^ 2 + 1) * ‖x t ω - xStar‖ ^ (2 : ℝ) +
          (2 * (∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 ∂μ_ξ) + 1) := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have hf := hModel.2.1.1
  rcases hGrad.2.2.2 t with ⟨hg_int, hg_sm, hg_rpow_int, hg_ce, _⟩
  rcases hModel.2.2.2.2.2.2 t with ⟨hξ_m, hξ_law, hind_ξ, _, hg_eq, _⟩
  have hdiff_m0 : Measurable[m0] (fun ω ↦ g t ω - gradient f (x t ω)) :=
    (hg_sm.measurable.mono (ℱ.le (t + 1)) le_rfl).sub
      (hf.2.2.2.1.continuous_gradient.measurable.comp ((hx_meas t).mono (ℱ.le t) le_rfl))
  have hsq_int : Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ (2 : ℝ)) P :=
    ((integrable_const (1 : ℝ)).add hg_rpow_int).mono'
      (hdiff_m0.norm.pow_const (2 : ℝ)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) 2), Real.rpow_two]
        exact sq_le_one_add_rpow (norm_nonneg _) hq2)
  refine ⟨hg_int, hg_sm, hsq_int, hg_ce, ?_⟩
  let Φ : EuclideanSpace ℝ (Fin d) → Ξ → ℝ :=
    fun y z ↦ ‖gradient (fun u ↦ F u z) y - gradient f y‖ ^ (2 : ℝ)
  have hΦ_m : Measurable (Function.uncurry Φ) :=
    (hModel.2.2.1.sub
      (hf.2.2.2.1.continuous_gradient.measurable.comp measurable_fst)).norm.pow_const (2 : ℝ)
  have hΦ_eq : (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ (2 : ℝ)) =
      fun ω ↦ Φ (x t ω) (ξ t ω) := funext fun ω ↦ by dsimp [Φ]; rw [hg_eq ω]
  rw [hΦ_eq] at hsq_int ⊢
  filter_upwards [condExp_comp_indep_eq_integral (P := P) (m := ℱ t) (ℱ.le t) (hx_meas t)
    (hξ_m.mono (ℱ.le (t + 1)) le_rfl) hind_ξ (Φ := Φ) hΦ_m.stronglyMeasurable hsq_int] with ω hω
  change P[fun ω' ↦ Φ (x t ω') (ξ t ω') | ℱ t] ω ≤ _
  rw [hω, hξ_law, Real.rpow_two]
  set y := x t ω
  have hpt : ∀ z : Ξ, Φ y z ≤
      8 * Υ_H ^ 2 * ‖y - xStar‖ ^ 2 + 2 * ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 :=
    gradNoiseMomentBound_two_pt hModel.2.1 hxStar y
  have hrhs_int : Integrable
      (fun z ↦ 8 * Υ_H ^ 2 * ‖y - xStar‖ ^ 2 + 2 * ‖gradient (fun u ↦ F u z) xStar‖ ^ 2) μ_ξ :=
    (integrable_const _).add (hsq_star_int.const_mul 2)
  have hΦy_m : Measurable (Φ y) :=
    measurable_comp₂ (f := Φ) hΦ_m (measurable_const (a := y)) measurable_id
  have hΦy_int : Integrable (Φ y) μ_ξ :=
    hrhs_int.mono' hΦy_m.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      dsimp only [Φ]; rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) 2)]; exact hpt z)
  have hint_le : ∫ z, Φ y z ∂μ_ξ ≤
      8 * Υ_H ^ 2 * ‖y - xStar‖ ^ 2 + 2 * ∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 ∂μ_ξ :=
    (integral_mono hΦy_int hrhs_int hpt).trans_eq <| by
      rw [integral_add (integrable_const _) (hsq_star_int.const_mul 2), integral_const,
        probReal_univ, one_smul, integral_const_mul]
  exact hint_le.trans (by nlinarith [sq_nonneg ‖y - xStar‖])

private lemma gradNoiseMomentBound_two_of_sampleModel [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hx_meas : ∀ t, Measurable[ℱ t] (x t)) :
    ∃ C1 C2 : ℝ, GradNoiseMomentBound P ℱ f xStar x g 2 C1 C2 := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have hΥH : 0 < Υ_H := hModel.2.1.1.1.trans hModel.2.1.1.2.1
  have hL2_star := hModel.memLp_two_grad_xStar hGrad hq2 (hx_meas 0)
  have hsq_star_int : Integrable (fun z ↦ ‖gradient (fun u ↦ F u z) xStar‖ ^ 2) μ_ξ :=
    (memLp_two_iff_integrable_sq_norm hL2_star.aestronglyMeasurable).mp hL2_star
  set C1 : ℝ := 8 * Υ_H ^ 2 + 1
  set C2 : ℝ := 2 * (∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 ∂μ_ξ) + 1
  have hnn : 0 ≤ ∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 ∂μ_ξ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact ⟨C1, C2, by norm_num, by positivity, by positivity,
    gradNoiseMomentBound_two_at_step hModel hxStar hGrad hq2 hx_meas hsq_star_int⟩

/-- Bundled filtration measurability, Hessian bounds, unbiasedness, and moment properties along
an online Newton trajectory. -/
theorem trajectory_properties [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) :
    (∀ t, Measurable[ℱ t] (x t)) ∧ (∀ t, Measurable[ℱ (t + 1)] (H_est t)) ∧
      (∀ t, Measurable[ℱ t] (B t)) ∧
      (∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω ∧ B t ω ≤ Υ_H • 1) ∧
      (∀ t, P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω)) ∧
      (∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ q_g) P) ∧
      (∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 2) P) ∧
      (∃ C1 C2 : ℝ, GradNoiseMomentBound P ℱ f xStar x g 2 C1 C2) ∧
      Integrable (fun ω ↦ f (x 0 ω) - f xStar) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  have hx_meas : ∀ n, Measurable[ℱ n] (x n) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact htraj.1
      | succ k =>
        have hxk := ih k (Nat.lt_succ_self k)
        have hgk := hModel.measurable_gradEst_at hxk
        have hBk : Measurable[ℱ k] (B k) := by
          rw [show B k = fun ω ↦ hessianAvg B₀ (fun i ↦ H_est i ω) k from funext (htraj.2.1 k)]
          cases k with
          | zero => exact measurable_const
          | succ m =>
            refine @measurable_comp_fun Ω _ _ (ℱ (m + 1)) _ _
              (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) • M) _
              ((continuous_const (y := ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))).smul
                continuous_id).measurable ?_
            simp_rw [← Finset.sum_apply]
            exact Finset.sum_induction _ (Measurable[ℱ (m + 1)]) (fun _ _ ha hb ↦ ha.add hb)
              measurable_const fun i hi ↦ (hModel.measurable_hessianEst_at
                (ih i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))).mono
                (ℱ.mono (Finset.mem_range.mp hi)) le_rfl
        rw [show x (k + 1) = fun ω ↦ x k ω + stepSize C_φ φ k •
            onlineNewtonDir μ_S τ (B k ω) (g k ω) (fun j ↦ S k j ω) from funext (htraj.2.2 k)]
        exact (hxk.mono (ℱ.mono (Nat.le_succ k)) le_rfl).add (((measurable_onlineNewtonDir μ_S τ
          ).comp (((hBk.mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk hgk).prodMk
            (@Measurable.of_eval _ _ _ (ℱ (k + 1)) _ _ fun j ↦ (hSketch.2.2.2.2.2.2 k).2.2.1 j))
          ).const_smul (stepSize C_φ φ k))
  have hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t) :=
    fun t ↦ hModel.measurable_hessianEst_at (hx_meas t)
  have hB_meas := htraj.measurable_hessianAvg hH_meas
  have hB_bd : ∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω ∧ B t ω ≤ Υ_H • 1 := fun t ω ↦ by
    have hb := hessianAvg_bounds hf.1 hf.2.1.le hB₀s hB₀ (fun i ↦ hModel.hessianEst_bounds i ω) t
    rw [htraj.2.1 t ω]; exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  have hH_unb : ∀ t, P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω) :=
    fun t ↦ condExp_hessianEst_ae_eq hModel (hx_meas t)
  have hx_rq := integrable_norm_iterate_sub_rpow hf hxStar hGrad hSketch htraj hB₀s hB₀ hH_meas
    hModel.hessianEst_bounds hx0
  have hx_2 : ∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 2) P := fun t ↦
    ((integrable_const (1 : ℝ)).add (hx_rq t)).mono'
      ((((hx_meas t).mono (ℱ.le t) le_rfl).sub measurable_const).norm.pow_const 2
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_one_add_rpow (norm_nonneg _) hq2)
  have hInt0 : Integrable (fun ω ↦ f (x 0 ω) - f xStar) P :=
    ((hx_2 0).const_mul (Υ_H / 2)).mono'
      ((hf.2.2.2.1.continuous.measurable.comp (htraj.1.mono (ℱ.le 0) le_rfl)).sub
        measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hb := objective_gap_and_grad_bounds hf hxStar (x 0 ω)
        rw [Real.norm_of_nonneg ((mul_nonneg (div_nonneg hf.1.le zero_le_two)
          (sq_nonneg _)).trans hb.1)]
        exact hb.2.2.2)
  exact ⟨hx_meas, hH_meas, hB_meas, hB_bd, hH_unb, hx_rq, hx_2,
    gradNoiseMomentBound_two_of_sampleModel hModel hxStar hGrad hq2 hx_meas, hInt0⟩

/-- **Appendix B.6 Claim (a) (`appendix.tex:989, 997–1016`)**:
$\mathcal{I}_{1,t} \xrightarrow{\text{a.s.}} 0$ as $t \to \infty$. -/
theorem tendsto_errorTermI1_ae [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hC_harm : φ = 1 → 1 / (2 * limitingResidualMinEig μ_S τ (H xStar)) < C_φ)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ errorTermI1 μ_S τ H xStar C_φ φ x t ω) atTop (𝓝 0) := by
  obtain ⟨_, hH_meas, _, _, hH_unb, _, _, _, _⟩ :=
    trajectory_properties hModel hxStar hGrad hq_g hSketch htraj hB₀s hB₀ hx0
  obtain ⟨_, hR_symm, hlam_half, hlam_le, hR_lo, hR_hi⟩ :=
    resOp_bounds hModel.2.1.1 hxStar hGrad hq_g hSketch htraj hB₀s hB₀ hH_meas
      hModel.hessianEst_bounds hH_unb hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hdamp := tendsto_norm_stepTransProd_div_sqrt_stepSize_zero hCφ hφ1 hφ2 (by linarith)
    hlam_le hC_harm hR_symm hR_lo hR_hi 0
  refine Eventually.of_forall fun ω ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hmaj : Tendsto (fun t ↦
      (‖stepTransProd (stepSize C_φ φ) (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t 0‖ /
        Real.sqrt (stepSize C_φ φ (t - 1))) * ‖x 0 ω - xStar‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hdamp.mul_const ‖x 0 ω - xStar‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hmaj
  rw [sub_zero, errorTermI1_def, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), one_div_mul_eq_div]
  exact (div_le_div_of_nonneg_right (Matrix.l2_opNorm_mulVec _ (x 0 ω - xStar))
    (Real.sqrt_nonneg _)).trans_eq (div_mul_eq_mul_div _ _ _).symm

private lemma tendsto_errorTermI4_ae_pathwise {Ω : Type*} {d : ℕ} {C_φ φ lam_m lam_M : ℝ}
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1) (hlam_half : 1 / 2 < lam_m)
    (hlam_le : lam_m ≤ lam_M) (hC_harm : φ = 1 → 1 / (2 * lam_m) < C_φ)
    {R Γs : Matrix (Fin d) (Fin d) ℝ} (hR_symm : R.IsSymm)
    (hR_lo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hR_hi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) {Γ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {A_ev : ℕ → Set Ω} (hA_iff : ∀ i ω, ω ∈ A_ev i ↔ ‖Γ i ω‖ ≤ max (2 * ‖Γs‖) 1)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hΓω : Tendsto (fun t ↦ Γ t ω) atTop (𝓝 Γs)) :
    Tendsto (fun t ↦ (1 / Real.sqrt (stepSize C_φ φ (t - 1))) • ∑ i ∈ Finset.range t,
      stepSize C_φ φ i • (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin
        ((A_ev i)ᶜ.indicator (θ i) ω)) atTop (𝓝 0) := by
  have hthr : ‖Γs‖ < max (2 * ‖Γs‖) 1 := by
    rcases eq_or_lt_of_le (norm_nonneg Γs) with h0 | hpos
    · exact (h0.symm ▸ zero_lt_one).trans_le (le_max_right _ _)
    · exact (by linarith : ‖Γs‖ < 2 * ‖Γs‖).trans_le (le_max_left _ _)
  obtain ⟨J, hJ⟩ :=
    (((continuous_norm.tendsto Γs).comp hΓω).eventually (gt_mem_nhds hthr)).exists_forall_of_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum_lim : Tendsto (fun t ↦ ∑ i ∈ Finset.range J,
      (stepSize C_φ φ i * ‖(A_ev i)ᶜ.indicator (θ i) ω‖) *
        (‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖ /
          Real.sqrt (stepSize C_φ φ (t - 1)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i ∈ Finset.range J, (0 : ℝ) from Finset.sum_const_zero.symm]
    exact tendsto_finsetSum (Finset.range J) fun i _ ↦ by
      simpa only [mul_zero] using (tendsto_norm_stepTransProd_div_sqrt_stepSize_zero hCφ hφ1 hφ2
        (by linarith) hlam_le hC_harm hR_symm hR_lo hR_hi (i + 1)).const_mul
        (stepSize C_φ φ i * ‖(A_ev i)ᶜ.indicator (θ i) ω‖)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_lim
  filter_upwards [eventually_ge_atTop J] with t ht
  rw [sub_zero]
  have htrim : ∑ i ∈ Finset.range t, stepSize C_φ φ i •
        (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin
          ((A_ev i)ᶜ.indicator (θ i) ω) =
      ∑ i ∈ Finset.range J, stepSize C_φ φ i •
        (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin
          ((A_ev i)ᶜ.indicator (θ i) ω) := by
    refine (Finset.sum_subset (Finset.range_mono ht) fun i _ hiJ ↦ ?_).symm
    have hmem : ω ∈ A_ev i :=
      (hA_iff i ω).mpr (hJ i (Nat.le_of_not_lt (mt Finset.mem_range.mpr hiJ))).le
    simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), map_zero, smul_zero]
  rw [htrim, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
  have hterm_le : ∀ i, ‖stepSize C_φ φ i • (stepTransProd (stepSize C_φ φ) R t
      (i + 1)).toEuclideanLin ((A_ev i)ᶜ.indicator (θ i) ω)‖ ≤
      (stepSize C_φ φ i * ‖(A_ev i)ᶜ.indicator (θ i) ω‖) *
        ‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖ := fun i ↦ by
    have hs_nn : 0 ≤ stepSize C_φ φ i := stepSize_nonneg (φ := φ) hCφ.le i
    rw [norm_smul, Real.norm_of_nonneg hs_nn]
    have hmv := Matrix.l2_opNorm_mulVec (stepTransProd (stepSize C_φ φ) R t (i + 1))
      ((A_ev i)ᶜ.indicator (θ i) ω)
    exact (mul_le_mul_of_nonneg_left hmv hs_nn).trans_eq (by ring)
  calc (1 / Real.sqrt (stepSize C_φ φ (t - 1))) * ‖∑ i ∈ Finset.range J, stepSize C_φ φ i •
        (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin
          ((A_ev i)ᶜ.indicator (θ i) ω)‖
      ≤ (1 / Real.sqrt (stepSize C_φ φ (t - 1))) * ∑ i ∈ Finset.range J,
          (stepSize C_φ φ i * ‖(A_ev i)ᶜ.indicator (θ i) ω‖) *
            ‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          hterm_le i)) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    _ = ∑ i ∈ Finset.range J, (stepSize C_φ φ i * ‖(A_ev i)ᶜ.indicator (θ i) ω‖) *
          (‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖ / Real.sqrt (stepSize C_φ φ (t - 1))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [one_div_mul_eq_div, mul_div_assoc]

/-- **Appendix B.6 Claim (d) (`appendix.tex:992, 1239–1246`)**:
$\mathcal{I}_{4,t} \xrightarrow{\text{a.s.}} 0$ as $t \to \infty$. -/
theorem tendsto_errorTermI4_ae [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hC_harm : φ = 1 → 1 / (2 * limitingResidualMinEig μ_S τ (H xStar)) < C_φ)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ errorTermI4 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S t ω)
      atTop (𝓝 0) := by
  obtain ⟨_, hH_meas, _, _, hH_unb, _, _, _, _⟩ :=
    trajectory_properties hModel hxStar hGrad hq_g hSketch htraj hB₀s hB₀ hx0
  obtain ⟨_, hR_symm, hlam_half, hlam_le, hR_lo, hR_hi⟩ :=
    resOp_bounds hModel.2.1.1 hxStar hGrad hq_g hSketch htraj hB₀s hB₀ hH_meas
      hModel.hessianEst_bounds hH_unb hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hLemB6 := tendsto_condExp_newtonNoise_cov_ae hModel hxStar hGrad hq_g hSketch htraj hB₀s
    hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  filter_upwards [hLemB6] with ω hΓω
  have hΓω' : Tendsto (fun t ↦ condNewtonNoiseCov P ℱ μ_S τ f x g B S t ω) atTop
      (𝓝 (sketchedNoiseCov μ_ξ μ_S τ H F xStar)) := by
    refine hΓω.congr fun t ↦ ?_
    rw [condNewtonNoiseCov_def]
  have hpath := tendsto_errorTermI4_ae_pathwise hCφ hφ1 hφ2 hlam_half hlam_le hC_harm hR_symm
    hR_lo hR_hi (Γ := condNewtonNoiseCov P ℱ μ_S τ f x g B S)
    (A_ev := noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S)
    (fun i ω' ↦ by rw [noiseCovTruncEvent_def]; rfl) (θ := newtonNoise μ_S τ f x g B S) hΓω'
  refine hpath.congr fun t ↦ ?_
  rw [errorTermI4_def]

end TrajectoryAndClaimsAD

section StepSizeAndMatrixHelpers

/-- Entrywise bound `|M p q| ≤ ‖M‖` in the Euclidean operator norm. -/
theorem abs_entry_le_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) :
    |M p q| ≤ ‖M‖ := by
  let e_q : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single q 1)
  have heq : ‖e_q‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp [e_q, Pi.single_apply]
  have hmpq : (M.toEuclideanLin e_q).ofLp p = M p q := by
    change (M *ᵥ e_q.ofLp) p = M p q
    simp [Matrix.mulVec, dotProduct, e_q, Pi.single_apply]
  have hsq : (M p q) ^ 2 ≤ ‖M.toEuclideanLin e_q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← hmpq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun i : Fin d ↦ ‖(M.toEuclideanLin e_q).ofLp i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
  exact ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rwa [sq_abs])).trans
    ((M.l2_opNorm_mulVec e_q).trans (mul_le_of_le_one_right (norm_nonneg _) heq))

/-- Step-size ratio drift `(φ_k / φ_{k+1} - 1) / φ_{k+1} → 2 ζ`. -/
theorem tendsto_stepSize_ratio_drift {C_φ φ : ℝ} (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ)
    (hφ2 : φ ≤ 1) :
    Tendsto (fun k : ℕ ↦
      (stepSize C_φ φ k / stepSize C_φ φ (k + 1) - 1) / stepSize C_φ φ (k + 1))
      atTop (𝓝 (2 * lyapunovZeta C_φ φ)) := by
  rcases eq_or_lt_of_le hφ2 with rfl | hφ_lt
  · rw [lyapunovZeta_one,
      show 2 * (1 / (2 * C_φ)) = (1 / C_φ) * (1 + 0) by field_simp [hCφ.ne']; ring]
    have hinv : Tendsto (fun k : ℕ ↦ (1 / C_φ) * (1 + ((k : ℝ) + 1)⁻¹)) atTop
        (𝓝 ((1 / C_φ) * (1 + 0))) :=
      ((tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_add 1
        ).const_mul (1 / C_φ)
    refine hinv.congr fun k ↦ ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [stepSize_def, stepSize_def, Real.rpow_one, Real.rpow_one]
    push_cast; field_simp [hCφ.ne', hk1.ne', (by positivity : (k : ℝ) + 1 + 1 ≠ 0)]; ring
  · rw [lyapunovZeta_of_ne_one (ne_of_lt hφ_lt), mul_zero]
    have hn_slope : Tendsto (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) * (stepSize C_φ φ k / stepSize C_φ φ (k + 1) - 1))) atTop (𝓝 φ) := by
      have h2 := ((tendsto_nat_mul_one_sub_stepSize_ratio (φ := φ) hCφ.ne').comp
        (tendsto_add_atTop_nat 1)).neg
      rw [neg_neg] at h2
      refine h2.congr fun k ↦ ?_
      dsimp only [Function.comp_def]; rw [Nat.add_sub_cancel]; push_cast; ring
    have hn_inv : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) * stepSize C_φ φ (k + 1))⁻¹)
        atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_mul_stepSize_atTop hCφ hφ_lt).comp (tendsto_add_atTop_nat 1))
    have hmul : Tendsto (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) * (stepSize C_φ φ k / stepSize C_φ φ (k + 1) - 1)) *
          (((k + 1 : ℕ) : ℝ) * stepSize C_φ φ (k + 1))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hn_slope.mul hn_inv
    refine hmul.congr fun k ↦ ?_
    have hk : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have ha : stepSize C_φ φ (k + 1) ≠ 0 := (stepSize_pos hCφ (k + 1)).ne'
    field_simp [hk, ha]

end StepSizeAndMatrixHelpers

end Papers.arxiv_2604_23436
