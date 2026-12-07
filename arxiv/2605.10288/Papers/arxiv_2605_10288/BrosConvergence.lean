module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.BrosUniformScaling
public import Papers.arxiv_2605_10288.WitnessExecution

import Mathlib.Tactic.Positivity

/-!
# End-to-End BROS Convergence, Rank-Uniform Scaling, and Stochastic Witness Verification

This module lifts the convergence guarantees of `Convergence.lean` from `BrosFilteredProcess` onto
the multilayer stochastic execution model `BrosExecution` (`BrosExecution.lean`), establishes
explicit rank-uniform projection-ratio scaling for Theorem 1, and jointly instantiates the full
convergence and independent random-stopping bounds on the non-degenerate stochastic witness
`witnessExecution` (`WitnessExecution.lean`) from *BROS: Bias-Corrected Randomized Subspaces for
Memory-Efficient Single-Loop Bilevel Optimization* (`arXiv:2605.10288v2`):

* Remark 1, Theorem 2, and
  Corollary 1 lifted directly onto `BrosExecution` via
  `BrosExecution.toBrosFilteredProcess`.
* Theorem 1 for a single
  `BrosExecution`, a rank-uniform version quantifying all base constants before the layer ranks $r$
  and the probability space $(\Omega, P, \mathcal F)$ with explicit $\omega_P$ scaling, and a
  fixed-coupling version where $(c_1, c_2, c_3)$ depend only on ambient dimensions and noise bounds.
* Joint non-vacuity verification `witness_joint_bros_main` on `witnessExecution` with nontrivial
  projection ratio $\omega_P = 2 > 1$, strictly positive initial stationarity gap
  $\mathbb{E}[\|\nabla\Phi(x^0)\|^2] = 4 > 0$, independent uniform stopping time
  `witnessStoppingTime`, and explicit $(1 + \omega_P^4) K^{-1/2}$ and
  $(1 + \omega_P^4)^2 \varepsilon^{-2}$ complexity guarantees.

## Source correspondence

* Remark 1:
  `BrosExecution.exists_coupling_constants_rho0_le_one_eighth`.
* Theorem 2: `BrosExecution.avg_expLyapunov_le`,
  `BrosExecution.avg_expGradSq_le`, `BrosExecution.integral_stopping_hypergrad_sq_le`.
* Corollary 1:
  `BrosExecution.avg_expGradSq_le_explicitConstStepsize`,
  `BrosExecution.integral_stopping_hypergrad_sq_le_inv_sqrt`,
  `BrosExecution.stopping_sample_complexity_eps_sq`.
* Theorem 1:
  `BrosExecution.avg_expGradSq_le_omegaP_scaled`, `exists_rankUniform_constants_bros_main`,
  `exists_fixedCoupling_constants_bros_main`.
* Joint non-vacuity on `witnessExecution`: `witness_joint_bros_main`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace Papers.arxiv_2605_10288

namespace Papers.arxiv_2605_10288

/-! ### 1. Main Convergence Conclusion Predicate -/

section MainConclusionHelpers

/-- Common three-part convergence conclusion of Theorem 1 for a
`BrosExecution` `E` with coupling constants `(c₁, c₂, c₃)`, base ceiling `α_bar`, upper ratio
`ω_upper`, projection ratio `ω_P`, and rate constants `C₀, C₁`. -/
@[expose] def BrosMainConclusion {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {L : ℕ} [NeZero L] {m r n : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
    {M : BilevelSmoothModel X (MatrixBlockSpace m n)}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (E : BrosExecution P ℱ hr2 hr M)
    (ω_P ω_upper c₁ c₂ c₃ α_bar C₀ C₁ : ℝ) : Prop :=
  (∀ (K : ℕ), 0 < K → ∀ α > 0, α ≤ α_bar / (1 + ω_upper ^ 3) →
    (∀ k : ℕ, E.α k = α) → (∀ k : ℕ, E.β k = c₁ * α) →
    (∀ k : ℕ, E.γ k = c₂ * α) → (∀ k : ℕ, E.θ k = c₃ * α) →
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, E.toBrosFilteredProcess.expGradSq k ≤
      2 * (C₀ * (1 + ω_P ^ 2) / ((K : ℝ) * α) + C₁ * (1 + ω_P ^ 4) * α)) ∧
  (∀ (K : ℕ) (hK : 1 ≤ K),
    (1 + ω_upper ^ 3) ^ 2 / α_bar ^ 2 ≤ (K : ℝ) →
    let α := explicitConstStepsize (α_bar / (1 + ω_upper ^ 3)) K
    (∀ k : ℕ, E.α k = α) → (∀ k : ℕ, E.β k = c₁ * α) →
    (∀ k : ℕ, E.γ k = c₂ * α) → (∀ k : ℕ, E.θ k = c₃ * α) →
    ∀ {R : Ω → Fin K}, Measurable R → P.map R = uniformFinMeasure K hK →
    (∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) →
    ∫ ω, ‖M.hypergrad (E.x (R ω) ω)‖ ^ 2 ∂P ≤
      2 * (C₀ + C₁) * (1 + ω_P ^ 4) / Real.sqrt (K : ℝ)) ∧
  (∀ {ε : ℝ}, 0 < ε → ∀ (K : ℕ) (hK : 1 ≤ K),
    max ((1 + ω_upper ^ 3) ^ 2 / α_bar ^ 2)
      (4 * (C₀ + C₁) ^ 2 * (1 + ω_P ^ 4) ^ 2 / ε ^ 2) ≤ (K : ℝ) →
    let α := explicitConstStepsize (α_bar / (1 + ω_upper ^ 3)) K
    (∀ k : ℕ, E.α k = α) → (∀ k : ℕ, E.β k = c₁ * α) →
    (∀ k : ℕ, E.γ k = c₂ * α) → (∀ k : ℕ, E.θ k = c₃ * α) →
    ∀ {R : Ω → Fin K}, Measurable R → P.map R = uniformFinMeasure K hK →
    (∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) →
    ∫ ω, ‖M.hypergrad (E.x (R ω) ω)‖ ^ 2 ∂P ≤ ε)

theorem brosMainConclusion_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {L : ℕ} [NeZero L] {m r n : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
    {M : BilevelSmoothModel X (MatrixBlockSpace m n)}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (E : BrosExecution P ℱ hr2 hr M)
    (ω_P ω_upper c₁ c₂ c₃ α_bar C₀ C₁ : ℝ) :
    BrosMainConclusion E ω_P ω_upper c₁ c₂ c₃ α_bar C₀ C₁ =
      ((∀ (K : ℕ), 0 < K → ∀ α > 0, α ≤ α_bar / (1 + ω_upper ^ 3) →
        (∀ k : ℕ, E.α k = α) → (∀ k : ℕ, E.β k = c₁ * α) →
        (∀ k : ℕ, E.γ k = c₂ * α) → (∀ k : ℕ, E.θ k = c₃ * α) →
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, E.toBrosFilteredProcess.expGradSq k ≤
          2 * (C₀ * (1 + ω_P ^ 2) / ((K : ℝ) * α) + C₁ * (1 + ω_P ^ 4) * α)) ∧
      (∀ (K : ℕ) (hK : 1 ≤ K),
        (1 + ω_upper ^ 3) ^ 2 / α_bar ^ 2 ≤ (K : ℝ) →
        let α := explicitConstStepsize (α_bar / (1 + ω_upper ^ 3)) K
        (∀ k : ℕ, E.α k = α) → (∀ k : ℕ, E.β k = c₁ * α) →
        (∀ k : ℕ, E.γ k = c₂ * α) → (∀ k : ℕ, E.θ k = c₃ * α) →
        ∀ {R : Ω → Fin K}, Measurable R → P.map R = uniformFinMeasure K hK →
        (∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) →
        ∫ ω, ‖M.hypergrad (E.x (R ω) ω)‖ ^ 2 ∂P ≤
          2 * (C₀ + C₁) * (1 + ω_P ^ 4) / Real.sqrt (K : ℝ)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ (K : ℕ) (hK : 1 ≤ K),
        max ((1 + ω_upper ^ 3) ^ 2 / α_bar ^ 2)
          (4 * (C₀ + C₁) ^ 2 * (1 + ω_P ^ 4) ^ 2 / ε ^ 2) ≤ (K : ℝ) →
        let α := explicitConstStepsize (α_bar / (1 + ω_upper ^ 3)) K
        (∀ k : ℕ, E.α k = α) → (∀ k : ℕ, E.β k = c₁ * α) →
        (∀ k : ℕ, E.γ k = c₂ * α) → (∀ k : ℕ, E.θ k = c₃ * α) →
        ∀ {R : Ω → Fin K}, Measurable R → P.map R = uniformFinMeasure K hK →
        (∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) →
        ∫ ω, ‖M.hypergrad (E.x (R ω) ω)‖ ^ 2 ∂P ≤ ε)) := rfl

end MainConclusionHelpers

/-! ### 2. Remark 1, Theorem 2, Corollary 1, and Theorem 1 Lifted onto `BrosExecution` -/

namespace BrosExecution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [FiniteDimensional ℝ X]
  {L : ℕ} [NeZero L] {m r n : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
  {M : BilevelSmoothModel X (MatrixBlockSpace m n)} (E : BrosExecution P ℱ hr2 hr M)

/-- Helper exposing the closed-form value of `E.toBrosFilteredProcess.Λ_S`. -/
theorem toBrosFilteredProcess_Λ_S_eq :
    E.toBrosFilteredProcess.Λ_S =
      LambdaS (LambdaH L (barCorrCoeffA m r) (barCorrCoeffB m r) (barCorrCoeffC m r)
        (LambdaA (maxProjRatio m r) E.σ_g2 M.L_g1)
        (LambdaB (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1)
        (LambdaC (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1)) := rfl

/-- Remark 1 for `BrosExecution`: there exist coupling constants
$c_1, c_2, c_3 > 0$ satisfying $\rho_0 \le 1 / 8$. -/
theorem exists_coupling_constants_rho0_le_one_eighth :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0,
      M.rho0 c₁ c₂ c₃ E.toBrosFilteredProcess.σ_S2 ≤ 1 / 8 :=
  M.exists_coupling_constants_rho0_le_one_eighth E.toBrosFilteredProcess.σ_S2

section Theorem2Lifted

variable {c₁ c₂ c₃ α Φ_star : ℝ}
  (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
  (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
  (hρ₀ : M.rho0 c₁ c₂ c₃ E.toBrosFilteredProcess.σ_S2 ≤ 1 / 8)
  (hα₀ : 0 < α)
  (hα_bar : α ≤ M.barAlpha c₁ c₂ c₃ (maxProjRatio m r) E.σ_g2
    (sigmaS2 (maxProjRatio m r) M.L_f1) E.toBrosFilteredProcess.Λ_S)
  (hα : ∀ k : ℕ, E.α k = α) (hβ : ∀ k : ℕ, E.β k = c₁ * α)
  (hγ : ∀ k : ℕ, E.γ k = c₂ * α) (hθ : ∀ k : ℕ, E.θ k = c₃ * α)

include hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ

/-- Theorem 2 lifted to `BrosExecution`:
average expected Lyapunov stationarity rate. -/
theorem avg_expLyapunov_le {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, E.toBrosFilteredProcess.expLyapunov k ≤
      M.rateC0 c₁ c₂ c₃ (maxProjRatio m r) E.σ_g2 (sigmaS2 (maxProjRatio m r) M.L_f1)
          (E.toBrosFilteredProcess.errY 0) (E.toBrosFilteredProcess.errZ 0)
          (E.toBrosFilteredProcess.errH 0)
          ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) / ((K : ℝ) * α) +
        M.rateC1 c₁ c₂ c₃ (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
          (sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0) (sigmaS2 (maxProjRatio m r) M.L_f1)
          E.toBrosFilteredProcess.Λ_S * α :=
  E.toBrosFilteredProcess.avg_expLyapunov_le hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ hK

/-- Theorem 2 lifted to `BrosExecution`:
average expected squared hypergradient norm rate. -/
theorem avg_expGradSq_le {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, E.toBrosFilteredProcess.expGradSq k ≤
      2 * (M.rateC0 c₁ c₂ c₃ (maxProjRatio m r) E.σ_g2 (sigmaS2 (maxProjRatio m r) M.L_f1)
            (E.toBrosFilteredProcess.errY 0) (E.toBrosFilteredProcess.errZ 0)
            (E.toBrosFilteredProcess.errH 0)
            ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) / ((K : ℝ) * α) +
          M.rateC1 c₁ c₂ c₃ (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
            (sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0) (sigmaS2 (maxProjRatio m r) M.L_f1)
            E.toBrosFilteredProcess.Λ_S * α) :=
  E.toBrosFilteredProcess.avg_expGradSq_le hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ hK

/-- Theorem 2 lifted to `BrosExecution`:
randomized stopping bound for an independent uniform random iterate
$R \sim \mathrm{Unif}(\mathrm{Fin}\,K)$. -/
theorem integral_stopping_hypergrad_sq_le {K : ℕ} (hK : 1 ≤ K) {R : Ω → Fin K}
    (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (E.x (R ω) ω)‖ ^ 2 ∂P ≤
      2 * (M.rateC0 c₁ c₂ c₃ (maxProjRatio m r) E.σ_g2 (sigmaS2 (maxProjRatio m r) M.L_f1)
            (E.toBrosFilteredProcess.errY 0) (E.toBrosFilteredProcess.errZ 0)
            (E.toBrosFilteredProcess.errH 0)
            ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) / ((K : ℝ) * α) +
          M.rateC1 c₁ c₂ c₃ (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
            (sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0) (sigmaS2 (maxProjRatio m r) M.L_f1)
            E.toBrosFilteredProcess.Λ_S * α) :=
  E.toBrosFilteredProcess.integral_stopping_hypergrad_sq_le hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar
    hα hβ hγ hθ hK hR_meas hR_law hR_indep

end Theorem2Lifted

section Corollary1Lifted

variable {c₁ c₂ c₃ α_bar Φ_star : ℝ}
  (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
  (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
  (hρ₀ : M.rho0 c₁ c₂ c₃ E.toBrosFilteredProcess.σ_S2 ≤ 1 / 8)
  (hα_bar_pos : 0 < α_bar)
  (hα_bar_le : α_bar ≤ M.barAlpha c₁ c₂ c₃ (maxProjRatio m r) E.σ_g2
    (sigmaS2 (maxProjRatio m r) M.L_f1) E.toBrosFilteredProcess.Λ_S)
  {K : ℕ} (hK : 1 ≤ K)
  (hα : ∀ k : ℕ, E.α k = explicitConstStepsize α_bar K)
  (hβ : ∀ k : ℕ, E.β k = c₁ * explicitConstStepsize α_bar K)
  (hγ : ∀ k : ℕ, E.γ k = c₂ * explicitConstStepsize α_bar K)
  (hθ : ∀ k : ℕ, E.θ k = c₃ * explicitConstStepsize α_bar K)

include hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos hα_bar_le hK hα hβ hγ hθ

/-- Corollary 1 (`\label{cor:rso_masoba_rate}`, general $K \ge 1$ bound) lifted to
`BrosExecution`. -/
theorem avg_expGradSq_le_explicitConstStepsize :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, E.toBrosFilteredProcess.expGradSq k ≤
      2 * (M.rateC0 c₁ c₂ c₃ (maxProjRatio m r) E.σ_g2 (sigmaS2 (maxProjRatio m r) M.L_f1)
            (E.toBrosFilteredProcess.errY 0) (E.toBrosFilteredProcess.errZ 0)
            (E.toBrosFilteredProcess.errH 0)
            ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) /
            ((K : ℝ) * explicitConstStepsize α_bar K) +
          M.rateC1 c₁ c₂ c₃ (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
            (sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0) (sigmaS2 (maxProjRatio m r) M.L_f1)
            E.toBrosFilteredProcess.Λ_S * explicitConstStepsize α_bar K) :=
  E.toBrosFilteredProcess.avg_expGradSq_le_explicitConstStepsize hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos
    hα_bar_le hK hα hβ hγ hθ

/-- Corollary 1 (`\label{cor:rso_masoba_rate}`, $\mathcal{O}(K^{-1/2})$ random-iterate bound)
lifted to `BrosExecution`. -/
theorem integral_stopping_hypergrad_sq_le_inv_sqrt (hK_ge : 1 / α_bar ^ 2 ≤ (K : ℝ))
    {R : Ω → Fin K} (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (E.x (R ω) ω)‖ ^ 2 ∂P ≤
      2 * (M.rateC0 c₁ c₂ c₃ (maxProjRatio m r) E.σ_g2 (sigmaS2 (maxProjRatio m r) M.L_f1)
            (E.toBrosFilteredProcess.errY 0) (E.toBrosFilteredProcess.errZ 0)
            (E.toBrosFilteredProcess.errH 0)
            ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) +
          M.rateC1 c₁ c₂ c₃ (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
            (sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0) (sigmaS2 (maxProjRatio m r) M.L_f1)
            E.toBrosFilteredProcess.Λ_S) / Real.sqrt (K : ℝ) :=
  E.toBrosFilteredProcess.integral_stopping_hypergrad_sq_le_inv_sqrt hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos
    hα_bar_le hK hα hβ hγ hθ hK_ge hR_meas hR_law hR_indep

/-- Corollary 1 (`\label{cor:rso_masoba_rate}`, $\mathcal{O}(\varepsilon^{-2})$ sample complexity)
lifted to `BrosExecution`. -/
theorem stopping_sample_complexity_eps_sq {ε : ℝ} (hε : 0 < ε)
    (hK_ge : max (1 / α_bar ^ 2)
      (4 * (M.rateC0 c₁ c₂ c₃ (maxProjRatio m r) E.σ_g2 (sigmaS2 (maxProjRatio m r) M.L_f1)
            (E.toBrosFilteredProcess.errY 0) (E.toBrosFilteredProcess.errZ 0)
            (E.toBrosFilteredProcess.errH 0)
            ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) +
          M.rateC1 c₁ c₂ c₃ (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
            (sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0) (sigmaS2 (maxProjRatio m r) M.L_f1)
            E.toBrosFilteredProcess.Λ_S) ^ 2 / ε ^ 2) ≤ (K : ℝ))
    {R : Ω → Fin K} (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (E.x (R ω) ω)‖ ^ 2 ∂P ≤ ε :=
  E.toBrosFilteredProcess.stopping_sample_complexity_eps_sq hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos
    hα_bar_le hK hα hβ hγ hθ hε hK_ge hR_meas hR_law hR_indep

end Corollary1Lifted

section Theorem1SingleExecution

/-- Theorem 1 for any
`BrosExecution`: with explicit $\omega_P$-independent base constants `K_S0, K_S2, K_ΛS` and
`brosBaseBarAlpha`, `brosBaseC0`, `brosBaseC1`, every $0 < \alpha \le
\bar\alpha_{\mathrm{base}} / (1 + \omega_P^3)$ achieves the $(1 + \omega_P^2)/(K \alpha) +
(1 + \omega_P^4) \alpha$ stationarity rate. -/
theorem avg_expGradSq_le_omegaP_scaled
    {errY0 errZ0 errH0 Δ₀ Φ_star α : ℝ} (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    (hY0 : E.toBrosFilteredProcess.errY 0 ≤ errY0)
    (hZ0 : E.toBrosFilteredProcess.errZ 0 ≤ errZ0)
    (hH0 : E.toBrosFilteredProcess.errH 0 ≤ errH0)
    (hΔ₀ : (∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star ≤ Δ₀)
    (hα₀ : 0 < α)
    (hα_bar : α ≤ M.brosBaseBarAlpha E.σ_g2 (sigmaS2SqBase M.L_f1)
      (LambdaSBase L m n E.σ_g2 M.L_g1) / (1 + maxProjRatio m r ^ 3))
    (hα : ∀ k : ℕ, E.α k = α)
    (hβ : ∀ k : ℕ, E.β k =
      (M.brosBaseC1Factor (sigmaS2SqBase M.L_f1) * Real.sqrt (maxProjRatio m r)) * α)
    (hγ : ∀ k : ℕ, E.γ k = M.brosBaseC2 * α)
    (hθ : ∀ k : ℕ, E.θ k = M.brosBaseC3 * α)
    {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, E.toBrosFilteredProcess.expGradSq k ≤
      2 * (M.brosBaseC0 E.σ_g2 (sigmaS2SqBase M.L_f1) errY0 errZ0 errH0 Δ₀ *
            (1 + maxProjRatio m r ^ 2) / ((K : ℝ) * α) +
          M.brosBaseC1 E.σ_f1 E.σ_g1 E.σ_g2 (sigmaS0SqBase E.σ_f2 M.L_f0) (sigmaS2SqBase M.L_f1)
            (LambdaSBase L m n E.σ_g2 M.L_g1) * (1 + maxProjRatio m r ^ 4) * α) :=
  E.toBrosFilteredProcess.avg_expGradSq_le_omegaP_scaled hΦ
    (sigmaS0_sq_le_base_mul_maxProjRatio hr2 hr E.σ_f2 M.L_f0)
    (sigmaS2_sq_le_base_mul_maxProjRatio hr2 hr M.L_f1_pos.le)
    (LambdaS_le_base_mul_one_add_maxProjRatio_cube hr2 hr E.σ_g2 M.L_g1)
    hY0 hZ0 hH0 hΔ₀ hα₀ hα_bar hα hβ hγ hθ hK

end Theorem1SingleExecution

end BrosExecution

/-! ### 3. Rank-Uniform and Fixed-Coupling Forms of Theorem 1 -/

section RankUniformTheorem1

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] {L : ℕ} [NeZero L] {m n : Fin L → ℕ}
  (M : BilevelSmoothModel X (MatrixBlockSpace m n))

private lemma rankUniform_stop_inv_sqrt {Φ_star KS0 KS2 KΛS errY0 errZ0 errH0 Δ₀ αb C₀ C₁ : ℝ}
    (hαb_pos : 0 < αb) (hC0_pos : 0 < C₀) (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    {r : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (E : BrosExecution P ℱ hr2 hr M)
    (hKS0_E : E.toBrosFilteredProcess.σ_S0 ^ 2 ≤ KS0 * maxProjRatio m r)
    (hKS2_E : E.toBrosFilteredProcess.σ_S2 ^ 2 ≤ KS2 * maxProjRatio m r)
    (hKΛ_E : E.toBrosFilteredProcess.Λ_S ≤ KΛS * (1 + maxProjRatio m r ^ 3))
    (hY0 : E.toBrosFilteredProcess.errY 0 ≤ errY0)
    (hZ0 : E.toBrosFilteredProcess.errZ 0 ≤ errZ0)
    (hH0 : E.toBrosFilteredProcess.errH 0 ≤ errH0)
    (hΔ₀ : (∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star ≤ Δ₀)
    (hα_anti : αb ≤ M.brosBaseBarAlpha E.σ_g2 KS2 KΛS)
    (hC0_mono : M.brosBaseC0 E.σ_g2 KS2 errY0 errZ0 errH0 Δ₀ ≤ C₀)
    (hC1_mono : M.brosBaseC1 E.σ_f1 E.σ_g1 E.σ_g2 KS0 KS2 KΛS ≤ C₁)
    {K : ℕ} (hK : 1 ≤ K)
    (hK_ge : (1 + maxProjRatio m r ^ 3) ^ 2 / αb ^ 2 ≤ (K : ℝ))
    (hα : ∀ k : ℕ, E.α k = explicitConstStepsize (αb / (1 + maxProjRatio m r ^ 3)) K)
    (hβ : ∀ k : ℕ, E.β k = (M.brosBaseC1Factor KS2 * Real.sqrt (maxProjRatio m r)) *
      explicitConstStepsize (αb / (1 + maxProjRatio m r ^ 3)) K)
    (hγ : ∀ k : ℕ, E.γ k = M.brosBaseC2 *
      explicitConstStepsize (αb / (1 + maxProjRatio m r ^ 3)) K)
    (hθ : ∀ k : ℕ, E.θ k = M.brosBaseC3 *
      explicitConstStepsize (αb / (1 + maxProjRatio m r ^ 3)) K)
    {R : Ω → Fin K} (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (E.x (R ω) ω)‖ ^ 2 ∂P ≤
      2 * (C₀ + C₁) * (1 + maxProjRatio m r ^ 4) / Real.sqrt (K : ℝ) := by
  have hω : 1 ≤ maxProjRatio m r := E.one_le_maxProjRatio
  have hD_pos : 0 < 1 + maxProjRatio m r ^ 3 := by positivity
  set α_max := αb / (1 + maxProjRatio m r ^ 3)
  have hα_max_pos : 0 < α_max := div_pos hαb_pos hD_pos
  have hinv_eq : 1 / α_max ^ 2 = (1 + maxProjRatio m r ^ 3) ^ 2 / αb ^ 2 := by
    dsimp only [α_max]; rw [div_pow, one_div_div]
  have hα_eq := explicitConstStepsize_eq_inv_sqrt hα_max_pos (by rwa [hinv_eq])
  set α := explicitConstStepsize α_max K
  have hα₀ : 0 < α := explicitConstStepsize_pos hα_max_pos hK
  have hα_bar : α ≤ M.brosBaseBarAlpha E.σ_g2 KS2 KΛS / (1 + maxProjRatio m r ^ 3) :=
    (explicitConstStepsize_le α_max K).trans (div_le_div_of_nonneg_right hα_anti hD_pos.le)
  have hrate := E.toBrosFilteredProcess.integral_stopping_hypergrad_sq_le_omegaP_scaled hΦ
    hKS0_E hKS2_E hKΛ_E hY0 hZ0 hH0 hΔ₀ hα₀ hα_bar hα hβ hγ hθ hK hR_meas hR_law hR_indep
  simp only [BrosExecution.toBrosFilteredProcess_ω_P, BrosExecution.toBrosFilteredProcess_σ_f1,
    BrosExecution.toBrosFilteredProcess_σ_g1, BrosExecution.toBrosFilteredProcess_σ_g2,
    BrosExecution.toBrosFilteredProcess_x] at hrate
  rw [show α = 1 / Real.sqrt (K : ℝ) from hα_eq] at hrate
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 hK_pos
  have hK_mul : (K : ℝ) * (1 / Real.sqrt (K : ℝ)) = Real.sqrt (K : ℝ) := by
    rw [mul_one_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hK_pos.le]
  have hP2_le_P4 : 1 + maxProjRatio m r ^ 2 ≤ 1 + maxProjRatio m r ^ 4 :=
    add_le_add le_rfl (pow_le_pow_right₀ hω (by decide : 2 ≤ 4))
  have hsum_le :
      M.brosBaseC0 E.σ_g2 KS2 errY0 errZ0 errH0 Δ₀ * (1 + maxProjRatio m r ^ 2) +
        M.brosBaseC1 E.σ_f1 E.σ_g1 E.σ_g2 KS0 KS2 KΛS * (1 + maxProjRatio m r ^ 4) ≤
      (C₀ + C₁) * (1 + maxProjRatio m r ^ 4) := by
    have ht1 : M.brosBaseC0 E.σ_g2 KS2 errY0 errZ0 errH0 Δ₀ * (1 + maxProjRatio m r ^ 2) ≤
        C₀ * (1 + maxProjRatio m r ^ 4) :=
      mul_le_mul hC0_mono hP2_le_P4 (by positivity) hC0_pos.le
    have ht2 : M.brosBaseC1 E.σ_f1 E.σ_g1 E.σ_g2 KS0 KS2 KΛS * (1 + maxProjRatio m r ^ 4) ≤
        C₁ * (1 + maxProjRatio m r ^ 4) :=
      mul_le_mul_of_nonneg_right hC1_mono (by positivity)
    linarith only [ht1, ht2]
  have hrhs_eq :
      2 * (M.brosBaseC0 E.σ_g2 KS2 errY0 errZ0 errH0 Δ₀ * (1 + maxProjRatio m r ^ 2) /
            ((K : ℝ) * (1 / Real.sqrt (K : ℝ))) +
          M.brosBaseC1 E.σ_f1 E.σ_g1 E.σ_g2 KS0 KS2 KΛS * (1 + maxProjRatio m r ^ 4) *
            (1 / Real.sqrt (K : ℝ))) =
        2 * (M.brosBaseC0 E.σ_g2 KS2 errY0 errZ0 errH0 Δ₀ * (1 + maxProjRatio m r ^ 2) +
          M.brosBaseC1 E.σ_f1 E.σ_g1 E.σ_g2 KS0 KS2 KΛS * (1 + maxProjRatio m r ^ 4)) /
          Real.sqrt (K : ℝ) := by
    rw [hK_mul]; ring
  rw [hrhs_eq] at hrate
  exact hrate.trans (by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le zero_le_two) hsqrt_pos.le)

private lemma fixedCoupling_stop_inv_sqrt {Φ_star ω_upper c₁ αb C₀ C₁ : ℝ}
    (hc1_pos : 0 < c₁) (hαb_pos : 0 < αb) (hC0_pos : 0 < C₀) (hωu_pos : 0 < ω_upper)
    (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    {r : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (E : BrosExecution P ℱ hr2 hr M)
    (hρ₀ : M.rho0 c₁ M.brosBaseC2 M.brosBaseC3 E.toBrosFilteredProcess.σ_S2 ≤ 1 / 8)
    (hα_ceil : αb / (1 + ω_upper ^ 3) ≤
      M.barAlpha c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
        E.toBrosFilteredProcess.σ_S2 E.toBrosFilteredProcess.Λ_S)
    (hC0_le : M.rateC0 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
      E.toBrosFilteredProcess.σ_S2 (E.toBrosFilteredProcess.errY 0)
      (E.toBrosFilteredProcess.errZ 0) (E.toBrosFilteredProcess.errH 0)
      ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) ≤ C₀ * (1 + maxProjRatio m r ^ 2))
    (hC1_le : M.rateC1 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
      E.toBrosFilteredProcess.σ_S0 E.toBrosFilteredProcess.σ_S2 E.toBrosFilteredProcess.Λ_S ≤
      C₁ * (1 + maxProjRatio m r ^ 4))
    {K : ℕ} (hK : 1 ≤ K) (hK_ge : (1 + ω_upper ^ 3) ^ 2 / αb ^ 2 ≤ (K : ℝ))
    (hα : ∀ k : ℕ, E.α k = explicitConstStepsize (αb / (1 + ω_upper ^ 3)) K)
    (hβ : ∀ k : ℕ, E.β k = c₁ * explicitConstStepsize (αb / (1 + ω_upper ^ 3)) K)
    (hγ : ∀ k : ℕ, E.γ k = M.brosBaseC2 * explicitConstStepsize (αb / (1 + ω_upper ^ 3)) K)
    (hθ : ∀ k : ℕ, E.θ k = M.brosBaseC3 * explicitConstStepsize (αb / (1 + ω_upper ^ 3)) K)
    {R : Ω → Fin K} (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (E.x (R ω) ω)‖ ^ 2 ∂P ≤
      2 * (C₀ + C₁) * (1 + maxProjRatio m r ^ 4) / Real.sqrt (K : ℝ) := by
  have hω : 1 ≤ maxProjRatio m r := E.one_le_maxProjRatio
  have hDu_pos : 0 < 1 + ω_upper ^ 3 := by positivity
  set α_max := αb / (1 + ω_upper ^ 3)
  have hα_max_pos : 0 < α_max := div_pos hαb_pos hDu_pos
  have hinv_eq : 1 / α_max ^ 2 = (1 + ω_upper ^ 3) ^ 2 / αb ^ 2 := by
    dsimp only [α_max]; rw [div_pow, one_div_div]
  have hα_eq := explicitConstStepsize_eq_inv_sqrt hα_max_pos (by rwa [hinv_eq])
  set α := explicitConstStepsize α_max K
  have hα₀ : 0 < α := explicitConstStepsize_pos hα_max_pos hK
  have hα_bar : α ≤ M.barAlpha c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
      E.toBrosFilteredProcess.σ_S2 E.toBrosFilteredProcess.Λ_S :=
    (explicitConstStepsize_le α_max K).trans hα_ceil
  have hrate := E.toBrosFilteredProcess.integral_stopping_hypergrad_sq_le hc1_pos
    M.brosBaseC2_pos M.brosBaseC3_pos hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ hK hR_meas hR_law hR_indep
  simp only [BrosExecution.toBrosFilteredProcess_ω_P, BrosExecution.toBrosFilteredProcess_σ_f1,
    BrosExecution.toBrosFilteredProcess_σ_g1, BrosExecution.toBrosFilteredProcess_σ_g2,
    BrosExecution.toBrosFilteredProcess_x] at hrate
  rw [show α = 1 / Real.sqrt (K : ℝ) from hα_eq] at hrate
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 hK_pos
  have hK_mul : (K : ℝ) * (1 / Real.sqrt (K : ℝ)) = Real.sqrt (K : ℝ) := by
    rw [mul_one_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hK_pos.le]
  have hP2_le_P4 : 1 + maxProjRatio m r ^ 2 ≤ 1 + maxProjRatio m r ^ 4 :=
    add_le_add le_rfl (pow_le_pow_right₀ hω (by decide : 2 ≤ 4))
  have ht1 : M.rateC0 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
      E.toBrosFilteredProcess.σ_S2 (E.toBrosFilteredProcess.errY 0)
      (E.toBrosFilteredProcess.errZ 0) (E.toBrosFilteredProcess.errH 0)
      ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) ≤ C₀ * (1 + maxProjRatio m r ^ 4) :=
    hC0_le.trans (mul_le_mul_of_nonneg_left hP2_le_P4 hC0_pos.le)
  have hsum_le :
      M.rateC0 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
          E.toBrosFilteredProcess.σ_S2 (E.toBrosFilteredProcess.errY 0)
          (E.toBrosFilteredProcess.errZ 0) (E.toBrosFilteredProcess.errH 0)
          ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) +
        M.rateC1 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
          E.toBrosFilteredProcess.σ_S0 E.toBrosFilteredProcess.σ_S2
          E.toBrosFilteredProcess.Λ_S ≤
        (C₀ + C₁) * (1 + maxProjRatio m r ^ 4) := by linarith only [ht1, hC1_le]
  have hrhs_eq :
      2 * (M.rateC0 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
            E.toBrosFilteredProcess.σ_S2 (E.toBrosFilteredProcess.errY 0)
            (E.toBrosFilteredProcess.errZ 0) (E.toBrosFilteredProcess.errH 0)
            ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) /
            ((K : ℝ) * (1 / Real.sqrt (K : ℝ))) +
          M.rateC1 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
            E.toBrosFilteredProcess.σ_S0 E.toBrosFilteredProcess.σ_S2
            E.toBrosFilteredProcess.Λ_S * (1 / Real.sqrt (K : ℝ))) =
        2 * (M.rateC0 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
            E.toBrosFilteredProcess.σ_S2 (E.toBrosFilteredProcess.errY 0)
            (E.toBrosFilteredProcess.errZ 0) (E.toBrosFilteredProcess.errH 0)
            ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) +
          M.rateC1 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
            E.toBrosFilteredProcess.σ_S0 E.toBrosFilteredProcess.σ_S2
            E.toBrosFilteredProcess.Λ_S) / Real.sqrt (K : ℝ) := by
    rw [hK_mul]; ring
  rw [hrhs_eq] at hrate
  exact hrate.trans (by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le zero_le_two) hsqrt_pos.le)

private lemma bros_main_constants_of_bounds
    {Φ_star ω_P ω_upper c₁ αb C₀ C₁ : ℝ}
    (hω : 1 ≤ ω_P) (hω_up : ω_P ≤ ω_upper) (hc1_pos : 0 < c₁) (hαb_pos : 0 < αb)
    (hC0_pos : 0 < C₀) (hC1_pos : 0 < C₁) (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    {r : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (E : BrosExecution P ℱ hr2 hr M)
    (hω_eq : ω_P = maxProjRatio m r)
    (hρ₀ : M.rho0 c₁ M.brosBaseC2 M.brosBaseC3 E.toBrosFilteredProcess.σ_S2 ≤ 1 / 8)
    (hα_ceil : αb / (1 + ω_upper ^ 3) ≤
      M.barAlpha c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
        E.toBrosFilteredProcess.σ_S2 E.toBrosFilteredProcess.Λ_S)
    (hC0_le : M.rateC0 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
      E.toBrosFilteredProcess.σ_S2 (E.toBrosFilteredProcess.errY 0)
      (E.toBrosFilteredProcess.errZ 0) (E.toBrosFilteredProcess.errH 0)
      ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) ≤ C₀ * (1 + maxProjRatio m r ^ 2))
    (hC1_le : M.rateC1 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
      E.toBrosFilteredProcess.σ_S0 E.toBrosFilteredProcess.σ_S2 E.toBrosFilteredProcess.Λ_S ≤
      C₁ * (1 + maxProjRatio m r ^ 4)) :
    BrosMainConclusion E ω_P ω_upper c₁ M.brosBaseC2 M.brosBaseC3 αb C₀ C₁ := by
  subst hω_eq
  have hωu_pos : 0 < ω_upper := lt_of_lt_of_le zero_lt_one (hω.trans hω_up)
  rw [brosMainConclusion_def]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK α hα₀ hα_bar hα hβ hγ hθ
    have hrate := E.toBrosFilteredProcess.avg_expGradSq_le hc1_pos M.brosBaseC2_pos
      M.brosBaseC3_pos hΦ hρ₀ hα₀ (hα_bar.trans hα_ceil) hα hβ hγ hθ hK
    simp only [BrosExecution.toBrosFilteredProcess_ω_P, BrosExecution.toBrosFilteredProcess_σ_f1,
      BrosExecution.toBrosFilteredProcess_σ_g1, BrosExecution.toBrosFilteredProcess_σ_g2,
      BrosExecution.toBrosFilteredProcess_x] at hrate
    have hKα : 0 < (K : ℝ) * α := mul_pos (Nat.cast_pos.2 hK) hα₀
    have h1 : M.rateC0 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
          E.toBrosFilteredProcess.σ_S2 (E.toBrosFilteredProcess.errY 0)
          (E.toBrosFilteredProcess.errZ 0) (E.toBrosFilteredProcess.errH 0)
          ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) / ((K : ℝ) * α) ≤
        C₀ * (1 + maxProjRatio m r ^ 2) / ((K : ℝ) * α) :=
      div_le_div_of_nonneg_right hC0_le hKα.le
    have h2 : M.rateC1 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
          E.toBrosFilteredProcess.σ_S0 E.toBrosFilteredProcess.σ_S2 E.toBrosFilteredProcess.Λ_S *
          α ≤ C₁ * (1 + maxProjRatio m r ^ 4) * α :=
      mul_le_mul_of_nonneg_right hC1_le hα₀.le
    linarith only [hrate, h1, h2]
  · intro K hK hK_ge α hα hβ hγ hθ R hR_meas hR_law hR_indep
    exact fixedCoupling_stop_inv_sqrt M hc1_pos hαb_pos hC0_pos hωu_pos hΦ E hρ₀ hα_ceil
      hC0_le hC1_le hK hK_ge hα hβ hγ hθ hR_meas hR_law hR_indep
  · intro ε hε K hK hK_ge α hα hβ hγ hθ R hR_meas hR_law hR_indep
    have hrate := fixedCoupling_stop_inv_sqrt M hc1_pos hαb_pos hC0_pos hωu_pos hΦ E hρ₀ hα_ceil
      hC0_le hC1_le hK ((le_max_left _ _).trans hK_ge) hα hβ hγ hθ hR_meas hR_law hR_indep
    set A := (C₀ + C₁) * (1 + maxProjRatio m r ^ 4)
    have hA_nn : 0 ≤ A := by positivity
    have hK2 : 4 * A ^ 2 / ε ^ 2 ≤ (K : ℝ) := by
      have h := (le_max_right _ _).trans hK_ge
      rwa [show 4 * (C₀ + C₁) ^ 2 * (1 + maxProjRatio m r ^ 4) ^ 2 / ε ^ 2 =
        4 * A ^ 2 / ε ^ 2 by dsimp only [A]; ring] at h
    rw [show 2 * (C₀ + C₁) * (1 + maxProjRatio m r ^ 4) / Real.sqrt (K : ℝ) =
      2 * A / Real.sqrt (K : ℝ) by dsimp only [A]; ring] at hrate
    exact hrate.trans (inv_sqrt_rate_le_eps_bc hA_nn hε hK2)

private lemma rankUniform_main_of_bounds {Φ_star KS0 KS2 KΛS errY0 errZ0 errH0 Δ₀ αb C₀ C₁ : ℝ}
    (hαb_pos : 0 < αb) (hC0_pos : 0 < C₀) (hC1_pos : 0 < C₁)
    (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    {r : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (E : BrosExecution P ℱ hr2 hr M)
    (hKS0_E : E.toBrosFilteredProcess.σ_S0 ^ 2 ≤ KS0 * maxProjRatio m r)
    (hKS2_E : E.toBrosFilteredProcess.σ_S2 ^ 2 ≤ KS2 * maxProjRatio m r)
    (hKΛ_E : E.toBrosFilteredProcess.Λ_S ≤ KΛS * (1 + maxProjRatio m r ^ 3))
    (hY0 : E.toBrosFilteredProcess.errY 0 ≤ errY0)
    (hZ0 : E.toBrosFilteredProcess.errZ 0 ≤ errZ0)
    (hH0 : E.toBrosFilteredProcess.errH 0 ≤ errH0)
    (hΔ₀ : (∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star ≤ Δ₀)
    (hα_anti : αb ≤ M.brosBaseBarAlpha E.σ_g2 KS2 KΛS)
    (hC0_mono : M.brosBaseC0 E.σ_g2 KS2 errY0 errZ0 errH0 Δ₀ ≤ C₀)
    (hC1_mono : M.brosBaseC1 E.σ_f1 E.σ_g1 E.σ_g2 KS0 KS2 KΛS ≤ C₁) :
    let ω_P := maxProjRatio m r
    let c₁ := M.brosBaseC1Factor KS2 * Real.sqrt ω_P
    BrosMainConclusion E ω_P ω_P c₁ M.brosBaseC2 M.brosBaseC3 αb C₀ C₁ := by
  have hω := E.one_le_maxProjRatio
  have hD_pos : 0 < 1 + maxProjRatio m r ^ 3 := by positivity
  rw [brosMainConclusion_def]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK α hα₀ hα_bar hα hβ hγ hθ
    have hα_bar' : α ≤ M.brosBaseBarAlpha E.σ_g2 KS2 KΛS / (1 + maxProjRatio m r ^ 3) :=
      hα_bar.trans (div_le_div_of_nonneg_right hα_anti hD_pos.le)
    have hrate := E.toBrosFilteredProcess.avg_expGradSq_le_omegaP_scaled hΦ
      hKS0_E hKS2_E hKΛ_E hY0 hZ0 hH0 hΔ₀ hα₀ hα_bar' hα hβ hγ hθ hK
    simp only [BrosExecution.toBrosFilteredProcess_ω_P, BrosExecution.toBrosFilteredProcess_σ_f1,
      BrosExecution.toBrosFilteredProcess_σ_g1, BrosExecution.toBrosFilteredProcess_σ_g2] at hrate
    have hKα : 0 < (K : ℝ) * α := mul_pos (Nat.cast_pos.2 hK) hα₀
    have h1 : M.brosBaseC0 E.σ_g2 KS2 errY0 errZ0 errH0 Δ₀ * (1 + maxProjRatio m r ^ 2) /
          ((K : ℝ) * α) ≤
        C₀ * (1 + maxProjRatio m r ^ 2) / ((K : ℝ) * α) := by gcongr
    have h2 : M.brosBaseC1 E.σ_f1 E.σ_g1 E.σ_g2 KS0 KS2 KΛS * (1 + maxProjRatio m r ^ 4) * α ≤
        C₁ * (1 + maxProjRatio m r ^ 4) * α := by gcongr
    linarith only [hrate, h1, h2]
  · intro K hK hK_ge α hα hβ hγ hθ R hR_meas hR_law hR_indep
    exact rankUniform_stop_inv_sqrt M hαb_pos hC0_pos hΦ E hKS0_E hKS2_E hKΛ_E hY0 hZ0 hH0 hΔ₀
      hα_anti hC0_mono hC1_mono hK hK_ge hα hβ hγ hθ hR_meas hR_law hR_indep
  · intro ε hε K hK hK_ge α hα hβ hγ hθ R hR_meas hR_law hR_indep
    have hrate := rankUniform_stop_inv_sqrt M hαb_pos hC0_pos hΦ E hKS0_E hKS2_E hKΛ_E hY0 hZ0
      hH0 hΔ₀ hα_anti hC0_mono hC1_mono hK ((le_max_left _ _).trans hK_ge)
      hα hβ hγ hθ hR_meas hR_law hR_indep
    set A := (C₀ + C₁) * (1 + maxProjRatio m r ^ 4)
    have hA_nn : 0 ≤ A := by positivity
    have hK2 : 4 * A ^ 2 / ε ^ 2 ≤ (K : ℝ) := by
      have h := (le_max_right _ _).trans hK_ge
      rwa [show 4 * (C₀ + C₁) ^ 2 * (1 + maxProjRatio m r ^ 4) ^ 2 / ε ^ 2 =
        4 * A ^ 2 / ε ^ 2 by dsimp only [A]; ring] at h
    rw [show 2 * (C₀ + C₁) * (1 + maxProjRatio m r ^ 4) / Real.sqrt (K : ℝ) =
      2 * A / Real.sqrt (K : ℝ) by dsimp only [A]; ring] at hrate
    exact hrate.trans (inv_sqrt_rate_le_eps_bc hA_nn hε hK2)

/-- Rank-uniform Theorem 1:
the structural constants `c₁Base, c₂, c₃, α_bar, C₀, C₁ > 0` are quantified **strictly before**
the subspace ranks `r : Fin L → ℕ` (`2 ≤ r ℓ ≤ m ℓ`), the probability space `(Ω, P, ℱ)`, the
`BrosExecution`, the iteration count `K`, and the stepsize `α`, showing that all projection-ratio
dependence enters explicitly through `ω_P = maxProjRatio m r`. -/
theorem exists_rankUniform_constants_bros_main
    (Φ_star σ_f1Max σ_f2Max σ_g1Max σ_g2Max errY0 errZ0 errH0 Δ₀ : ℝ)
    (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x') :
    ∃ c₁Base > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ α_bar > 0, ∃ C₀ > 0, ∃ C₁ > 0,
      ∀ (r : Fin L → ℕ) (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ)
        {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} (E : BrosExecution P ℱ hr2 hr M),
        E.σ_f1 ≤ σ_f1Max → E.σ_f2 ≤ σ_f2Max → E.σ_g1 ≤ σ_g1Max → E.σ_g2 ≤ σ_g2Max →
        E.toBrosFilteredProcess.errY 0 ≤ errY0 →
        E.toBrosFilteredProcess.errZ 0 ≤ errZ0 →
        E.toBrosFilteredProcess.errH 0 ≤ errH0 →
        (∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star ≤ Δ₀ →
        let ω_P := maxProjRatio m r
        let c₁ := c₁Base * Real.sqrt ω_P
        BrosMainConclusion E ω_P ω_P c₁ c₂ c₃ α_bar C₀ C₁ := by
  set KS0 := sigmaS0SqBase σ_f2Max M.L_f0
  set KS2 := sigmaS2SqBase M.L_f1
  set KΛS := LambdaSBase L m n σ_g2Max M.L_g1
  set αb := M.brosBaseBarAlpha σ_g2Max KS2 KΛS
  set C₀ := M.brosBaseC0 σ_g2Max KS2 errY0 errZ0 errH0 Δ₀
  set C₁ := M.brosBaseC1 σ_f1Max σ_g1Max σ_g2Max KS0 KS2 KΛS
  have hαb_pos : 0 < αb := M.brosBaseBarAlpha_pos σ_g2Max KS2 KΛS
  have hC0_pos : 0 < C₀ := M.brosBaseC0_pos σ_g2Max KS2 errY0 errZ0 errH0 Δ₀
  have hC1_pos : 0 < C₁ := M.brosBaseC1_pos σ_f1Max σ_g1Max σ_g2Max KS0 KS2 KΛS
  refine ⟨M.brosBaseC1Factor KS2, M.brosBaseC1Factor_pos KS2, M.brosBaseC2, M.brosBaseC2_pos,
    M.brosBaseC3, M.brosBaseC3_pos, αb, hαb_pos, C₀, hC0_pos, C₁, hC1_pos, ?_⟩
  intro r hr2 hr Ω mΩ P _ ℱ E hf1 hf2 hg1 hg2 hY0 hZ0 hH0 hΔ₀
  have hω_pos : 0 < maxProjRatio m r := lt_of_lt_of_le zero_lt_one E.one_le_maxProjRatio
  have hKS0_E : E.toBrosFilteredProcess.σ_S0 ^ 2 ≤ KS0 * maxProjRatio m r := by
    refine (sigmaS0_sq_le_base_mul_maxProjRatio hr2 hr E.σ_f2 M.L_f0).trans ?_
    have hsf : sigmaS0SqBase E.σ_f2 M.L_f0 ≤ KS0 := by
      rw [sigmaS0SqBase_def]; dsimp only [KS0]; rw [sigmaS0SqBase_def]
      have := E.hσ_f2; gcongr
    exact mul_le_mul_of_nonneg_right hsf hω_pos.le
  have hKS2_E : E.toBrosFilteredProcess.σ_S2 ^ 2 ≤ KS2 * maxProjRatio m r :=
    sigmaS2_sq_le_base_mul_maxProjRatio hr2 hr M.L_f1_pos.le
  have hKΛ_E : E.toBrosFilteredProcess.Λ_S ≤ KΛS * (1 + maxProjRatio m r ^ 3) := by
    refine (LambdaS_le_base_mul_one_add_maxProjRatio_cube hr2 hr E.σ_g2 M.L_g1).trans ?_
    have hL := LambdaSBase_mono_sigma_g2 (m := m) (n := n) M.L_g1 E.hσ_g2 hg2
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  exact rankUniform_main_of_bounds M hαb_pos hC0_pos hC1_pos hΦ E hKS0_E hKS2_E hKΛ_E
    hY0 hZ0 hH0 hΔ₀
    (M.brosBaseBarAlpha_anti_sigma_Lambda E.hσ_g2 hg2 le_rfl)
    (M.brosBaseC0_mono E.hσ_g2 hg2 le_rfl le_rfl le_rfl le_rfl)
    (M.brosBaseC1_mono E.hσ_f1 hf1 E.hσ_g1 hg1 E.hσ_g2 hg2 le_rfl le_rfl)

/-- Fixed-coupling Theorem 1:
here the coupling constants `c₁, c₂, c₃ > 0` themselves (not merely base factors) are quantified
**strictly before** the ranks `r : Fin L → ℕ` (`2 ≤ r ℓ ≤ m ℓ`), the probability space
`(Ω, P, ℱ)`, and the execution `E`, using `ω_upper := maxProjRatio m (fun _ ↦ 2)`
for the stepsize ceiling `α_bar / (1 + ω_upper ^ 3)` and retaining explicit `(1 + ω_P ^ 2)` and
`(1 + ω_P ^ 4)` dependence in the rate. -/
theorem exists_fixedCoupling_constants_bros_main (hm2 : ∀ ℓ, 2 ≤ m ℓ)
    (Φ_star σ_f1Max σ_f2Max σ_g1Max σ_g2Max errY0 errZ0 errH0 Δ₀ : ℝ)
    (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x') :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ α_bar > 0, ∃ C₀ > 0, ∃ C₁ > 0,
      ∀ (r : Fin L → ℕ) (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ)
        {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} (E : BrosExecution P ℱ hr2 hr M),
        E.σ_f1 ≤ σ_f1Max → E.σ_f2 ≤ σ_f2Max → E.σ_g1 ≤ σ_g1Max → E.σ_g2 ≤ σ_g2Max →
        E.toBrosFilteredProcess.errY 0 ≤ errY0 →
        E.toBrosFilteredProcess.errZ 0 ≤ errZ0 →
        E.toBrosFilteredProcess.errH 0 ≤ errH0 →
        (∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star ≤ Δ₀ →
        let ω_P := maxProjRatio m r
        let ω_upper := maxProjRatio m (fun _ ↦ 2)
        BrosMainConclusion E ω_P ω_upper c₁ c₂ c₃ α_bar C₀ C₁ := by
  set ω_upper := maxProjRatio m (fun _ ↦ 2)
  have hωu_ge1 : 1 ≤ ω_upper := one_le_maxProjRatio (fun _ ↦ by decide) hm2
  have hωu_pos : 0 < ω_upper := lt_of_lt_of_le zero_lt_one hωu_ge1
  set KS0 := sigmaS0SqBase σ_f2Max M.L_f0
  set KS2 := sigmaS2SqBase M.L_f1
  set KΛS := LambdaSBase L m n σ_g2Max M.L_g1
  set c₁ := M.brosBaseC1Factor KS2 * Real.sqrt ω_upper
  have hc1_pos : 0 < c₁ := mul_pos (M.brosBaseC1Factor_pos KS2) (Real.sqrt_pos.2 hωu_pos)
  set αb := M.brosBaseBarAlpha σ_g2Max KS2 KΛS
  have hαb_pos : 0 < αb := M.brosBaseBarAlpha_pos σ_g2Max KS2 KΛS
  set C₀ := M.brosBaseC0 σ_g2Max KS2 errY0 errZ0 errH0 Δ₀ * (1 + ω_upper ^ 2)
  have hC0_pos : 0 < C₀ :=
    mul_pos (M.brosBaseC0_pos σ_g2Max KS2 errY0 errZ0 errH0 Δ₀) (by positivity)
  set C₁ := M.brosBaseC1 σ_f1Max σ_g1Max σ_g2Max KS0 KS2 KΛS * (1 + ω_upper)
  have hC1_pos : 0 < C₁ :=
    mul_pos (M.brosBaseC1_pos σ_f1Max σ_g1Max σ_g2Max KS0 KS2 KΛS) (by positivity)
  refine ⟨c₁, hc1_pos, M.brosBaseC2, M.brosBaseC2_pos, M.brosBaseC3, M.brosBaseC3_pos,
    αb, hαb_pos, C₀, hC0_pos, C₁, hC1_pos, ?_⟩
  intro r hr2 hr Ω mΩ P _ ℱ E hf1 hf2 hg1 hg2 hY0 hZ0 hH0 hΔ₀
  have hω : 1 ≤ maxProjRatio m r := E.one_le_maxProjRatio
  have hω_pos : 0 < maxProjRatio m r := lt_of_lt_of_le zero_lt_one hω
  have hω_up : maxProjRatio m r ≤ ω_upper := maxProjRatio_le_two_of_two_le hr2
  have hKS0_E : E.toBrosFilteredProcess.σ_S0 ^ 2 ≤ KS0 * maxProjRatio m r := by
    refine (sigmaS0_sq_le_base_mul_maxProjRatio hr2 hr E.σ_f2 M.L_f0).trans ?_
    have hsf : sigmaS0SqBase E.σ_f2 M.L_f0 ≤ KS0 := by
      rw [sigmaS0SqBase_def]; dsimp only [KS0]; rw [sigmaS0SqBase_def]
      have := E.hσ_f2; gcongr
    exact mul_le_mul_of_nonneg_right hsf hω_pos.le
  have hKS2_E : E.toBrosFilteredProcess.σ_S2 ^ 2 ≤ KS2 * maxProjRatio m r :=
    sigmaS2_sq_le_base_mul_maxProjRatio hr2 hr M.L_f1_pos.le
  have hKΛ_E : E.toBrosFilteredProcess.Λ_S ≤ KΛS * (1 + maxProjRatio m r ^ 3) := by
    refine (LambdaS_le_base_mul_one_add_maxProjRatio_cube hr2 hr E.σ_g2 M.L_g1).trans ?_
    have hL := LambdaSBase_mono_sigma_g2 (m := m) (n := n) M.L_g1 E.hσ_g2 hg2
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  have hρ₀ : M.rho0 c₁ M.brosBaseC2 M.brosBaseC3 E.toBrosFilteredProcess.σ_S2 ≤ 1 / 8 :=
    M.rho0_brosBase_upper_le_one_eighth hω hω_up hKS2_E
  have hα_anti : αb ≤ M.brosBaseBarAlpha E.σ_g2 KS2 KΛS :=
    M.brosBaseBarAlpha_anti_sigma_Lambda E.hσ_g2 hg2 le_rfl
  have hDu_pos : 0 < 1 + ω_upper ^ 3 := by positivity
  have hα_ceil : αb / (1 + ω_upper ^ 3) ≤
      M.barAlpha c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
        E.toBrosFilteredProcess.σ_S2 E.toBrosFilteredProcess.Λ_S :=
    (div_le_div_of_nonneg_right hα_anti hDu_pos.le).trans
      (M.brosBaseBarAlpha_div_upper_le_barAlpha hω hω_up hKS2_E hKΛ_E)
  have hC0_le : M.rateC0 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_g2
      E.toBrosFilteredProcess.σ_S2 (E.toBrosFilteredProcess.errY 0)
      (E.toBrosFilteredProcess.errZ 0) (E.toBrosFilteredProcess.errH 0)
      ((∫ ω, M.bilevelObj (E.x 0 ω) ∂P) - Φ_star) ≤ C₀ * (1 + maxProjRatio m r ^ 2) :=
    M.rateC0_le_brosBaseC0_upper hω hω_up E.hσ_g2 hg2 hKS2_E
      (E.toBrosFilteredProcess.errY_nonneg 0) hY0
      (E.toBrosFilteredProcess.errZ_nonneg 0) hZ0 hH0 hΔ₀
  have hC1_le : M.rateC1 c₁ M.brosBaseC2 M.brosBaseC3 (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
      E.toBrosFilteredProcess.σ_S0 E.toBrosFilteredProcess.σ_S2 E.toBrosFilteredProcess.Λ_S ≤
      C₁ * (1 + maxProjRatio m r ^ 4) :=
    M.rateC1_le_brosBaseC1_upper hω hω_up E.toBrosFilteredProcess.hΛ_S
      E.hσ_f1 hf1 E.hσ_g1 hg1 E.hσ_g2 hg2 hKS0_E hKS2_E hKΛ_E
  exact bros_main_constants_of_bounds M hω hω_up hc1_pos hαb_pos hC0_pos hC1_pos hΦ E rfl
    hρ₀ hα_ceil hC0_le hC1_le

end RankUniformTheorem1

/-! ### 4. Joint Non-Vacuity Verification on `witnessExecution` -/

section WitnessVerification

/-- Joint non-vacuity and end-to-end instantiation of Theorem 1 on the multilayer stochastic
`witnessExecution` (`L = 2`, `m = ![4, 5]`, `r = ![2, 3]`, `n = ![2, 2]`, projection ratio
$\omega_P = 2 > 1$, strictly positive initial stationarity gap
$\mathbb{E}[\|\nabla\Phi(x^0)\|^2] = 4 > 0$, independent uniform stopping time
`witnessStoppingTime`, and explicit $(1 + \omega_P^4) K^{-1/2}$ and
$(1 + \omega_P^4)^2 \varepsilon^{-2}$ complexity bounds). -/
theorem witness_joint_bros_main :
    ∃ α_bar > 0, ∃ C₀ > 0, ∃ C₁ > 0,
      (∀ (K : ℕ) (hK : 1 ≤ K) (α : ℝ), 0 < α → α ≤ α_bar / (1 + (2 : ℝ) ^ 3) →
        let c₁ := witnessModel.brosBaseC1Factor (sigmaS2SqBase witnessModel.L_f1) * Real.sqrt 2
        let E := witnessExecution hK (fun _ ↦ α) (fun _ ↦ c₁ * α)
          (fun _ ↦ witnessModel.brosBaseC2 * α) (fun _ ↦ witnessModel.brosBaseC3 * α)
        E.toBrosFilteredProcess.ω_P = 2 ∧
        0 < E.toBrosFilteredProcess.expGradSq 0 ∧
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, E.toBrosFilteredProcess.expGradSq k ≤
          2 * (C₀ * (1 + (2 : ℝ) ^ 2) / ((K : ℝ) * α) + C₁ * (1 + (2 : ℝ) ^ 4) * α) ∧
        ∫ ω, ‖witnessModel.hypergrad (E.x (witnessStoppingTime ω) ω)‖ ^ 2
            ∂witnessMeasure K hK ≤
          2 * (C₀ * (1 + (2 : ℝ) ^ 2) / ((K : ℝ) * α) + C₁ * (1 + (2 : ℝ) ^ 4) * α)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ (K : ℕ) (hK : 1 ≤ K),
        max ((1 + (2 : ℝ) ^ 3) ^ 2 / α_bar ^ 2)
          (4 * (C₀ + C₁) ^ 2 * (1 + (2 : ℝ) ^ 4) ^ 2 / ε ^ 2) ≤ (K : ℝ) →
        let α := explicitConstStepsize (α_bar / (1 + (2 : ℝ) ^ 3)) K
        let c₁ := witnessModel.brosBaseC1Factor (sigmaS2SqBase witnessModel.L_f1) * Real.sqrt 2
        let E := witnessExecution hK (fun _ ↦ α) (fun _ ↦ c₁ * α)
          (fun _ ↦ witnessModel.brosBaseC2 * α) (fun _ ↦ witnessModel.brosBaseC3 * α)
        ∫ ω, ‖witnessModel.hypergrad (E.x (witnessStoppingTime ω) ω)‖ ^ 2
            ∂witnessMeasure K hK ≤ ε) := by
  set KS0 := sigmaS0SqBase (1 / 2 : ℝ) witnessModel.L_f0
  set KS2 := sigmaS2SqBase witnessModel.L_f1
  set KΛS := LambdaSBase 2 witnessM witnessN (1 / 2 : ℝ) witnessModel.L_g1
  set αb := witnessModel.brosBaseBarAlpha (1 / 2 : ℝ) KS2 KΛS
  set C₀ := witnessModel.brosBaseC0 (1 / 2 : ℝ) KS2 1 1 4 2
  set C₁ := witnessModel.brosBaseC1 (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) KS0 KS2 KΛS
  refine ⟨αb, witnessModel.brosBaseBarAlpha_pos _ _ _, C₀, witnessModel.brosBaseC0_pos _ _ _ _ _ _,
    C₁, witnessModel.brosBaseC1_pos _ _ _ _ _ _, ?_, ?_⟩
  · intro K hK α hα₀ hα_bar
    dsimp only
    set c₁ := witnessModel.brosBaseC1Factor KS2 * Real.sqrt 2
    set E := witnessExecution hK (fun _ ↦ α) (fun _ ↦ c₁ * α)
      (fun _ ↦ witnessModel.brosBaseC2 * α) (fun _ ↦ witnessModel.brosBaseC3 * α)
    have hω_eq : E.toBrosFilteredProcess.ω_P = 2 := witnessExecution_ω_P hK _ _ _ _
    have hσf1 : E.σ_f1 = 1 / 2 := witnessExecution_σ_f1 hK _ _ _ _
    have hσf2 : E.σ_f2 = 1 / 2 := witnessExecution_σ_f2 hK _ _ _ _
    have hσg1 : E.σ_g1 = 1 / 2 := witnessExecution_σ_g1 hK _ _ _ _
    have hσg2 : E.σ_g2 = 1 / 2 := witnessExecution_σ_g2 hK _ _ _ _
    have hKS0 : E.toBrosFilteredProcess.σ_S0 ^ 2 ≤ KS0 * E.toBrosFilteredProcess.ω_P := by
      rw [BrosExecution.toBrosFilteredProcess_σ_S0, BrosExecution.toBrosFilteredProcess_ω_P, hσf2]
      exact (sigmaS0_sq_le_base_mul_maxProjRatio witnessR_ge_two witnessR_le_M _ _).trans_eq
        (by rw [witness_maxProjRatio_eq_two])
    have hKS2 : E.toBrosFilteredProcess.σ_S2 ^ 2 ≤ KS2 * E.toBrosFilteredProcess.ω_P := by
      rw [BrosExecution.toBrosFilteredProcess_σ_S2, BrosExecution.toBrosFilteredProcess_ω_P]
      exact (sigmaS2_sq_le_base_mul_maxProjRatio witnessR_ge_two witnessR_le_M
        witnessModel.L_f1_pos.le).trans_eq (by rw [witness_maxProjRatio_eq_two])
    have hKΛ : E.toBrosFilteredProcess.Λ_S ≤ KΛS * (1 + E.toBrosFilteredProcess.ω_P ^ 3) := by
      rw [BrosExecution.toBrosFilteredProcess_Λ_S, BrosExecution.toBrosFilteredProcess_ω_P, hσg2]
      exact (LambdaS_le_base_mul_one_add_maxProjRatio_cube witnessR_ge_two
        witnessR_le_M _ _).trans_eq (by rw [witness_maxProjRatio_eq_two])
    have hY0 : E.toBrosFilteredProcess.errY 0 ≤ 1 := (witnessExecution_errY_zero hK _ _ _ _).le
    have hZ0 : E.toBrosFilteredProcess.errZ 0 ≤ 1 := (witnessExecution_errZ_zero hK _ _ _ _).le
    have hH0 : E.toBrosFilteredProcess.errH 0 ≤ 4 := (witnessExecution_errH_zero hK _ _ _ _).le
    have hΔ₀ : (∫ ω, witnessModel.bilevelObj (E.x 0 ω) ∂witnessMeasure K hK) - -(1 / 2 : ℝ) ≤ 2 :=
      (witnessExecution_initial_gap hK _ _ _ _).le
    have hα_bar' : α ≤ witnessModel.brosBaseBarAlpha E.toBrosFilteredProcess.σ_g2
        KS2 KΛS / (1 + E.toBrosFilteredProcess.ω_P ^ 3) := by
      simpa only [hω_eq, BrosExecution.toBrosFilteredProcess_σ_g2, hσg2] using hα_bar
    have hα_eq : ∀ k : ℕ, E.toBrosFilteredProcess.α k = α := fun _ ↦ by
      rw [BrosExecution.toBrosFilteredProcess_α, witnessExecution_α]
    have hβ_eq : ∀ k : ℕ, E.toBrosFilteredProcess.β k =
        (witnessModel.brosBaseC1Factor KS2 * Real.sqrt E.toBrosFilteredProcess.ω_P) * α := by
      intro k; rw [BrosExecution.toBrosFilteredProcess_β, witnessExecution_β, hω_eq]
    have hγ_eq : ∀ k : ℕ, E.toBrosFilteredProcess.γ k = witnessModel.brosBaseC2 * α := fun _ ↦ by
      rw [BrosExecution.toBrosFilteredProcess_γ, witnessExecution_γ]
    have hθ_eq : ∀ k : ℕ, E.toBrosFilteredProcess.θ k = witnessModel.brosBaseC3 * α := fun _ ↦ by
      rw [BrosExecution.toBrosFilteredProcess_θ, witnessExecution_θ]
    have havg := E.toBrosFilteredProcess.avg_expGradSq_le_omegaP_scaled
      witnessModel_bilevelObj_lowerBound hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hα₀
      hα_bar' hα_eq hβ_eq hγ_eq hθ_eq (Nat.succ_le_iff.1 hK)
    have hstop := E.toBrosFilteredProcess.integral_stopping_hypergrad_sq_le_omegaP_scaled
      witnessModel_bilevelObj_lowerBound hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hα₀
      hα_bar' hα_eq hβ_eq hγ_eq hθ_eq hK measurable_witnessStoppingTime (map_witnessStoppingTime hK)
      (fun k ↦ indep_filtration_witnessStoppingTime hK k)
    simp only [hω_eq, BrosExecution.toBrosFilteredProcess_σ_f1,
      BrosExecution.toBrosFilteredProcess_σ_g1, BrosExecution.toBrosFilteredProcess_σ_g2,
      BrosExecution.toBrosFilteredProcess_x, hσf1, hσg1, hσg2] at havg hstop
    exact ⟨hω_eq, witnessExecution_expGradSq_zero_pos hK _ _ _ _, havg, hstop⟩
  · intro ε hε K hK hK_ge
    dsimp only
    set α := explicitConstStepsize (αb / (1 + (2 : ℝ) ^ 3)) K
    set c₁ := witnessModel.brosBaseC1Factor KS2 * Real.sqrt 2
    set E := witnessExecution hK (fun _ ↦ α) (fun _ ↦ c₁ * α)
      (fun _ ↦ witnessModel.brosBaseC2 * α) (fun _ ↦ witnessModel.brosBaseC3 * α)
    have hω_eq : E.toBrosFilteredProcess.ω_P = 2 := witnessExecution_ω_P hK _ _ _ _
    have hσf1 : E.σ_f1 = 1 / 2 := witnessExecution_σ_f1 hK _ _ _ _
    have hσf2 : E.σ_f2 = 1 / 2 := witnessExecution_σ_f2 hK _ _ _ _
    have hσg1 : E.σ_g1 = 1 / 2 := witnessExecution_σ_g1 hK _ _ _ _
    have hσg2 : E.σ_g2 = 1 / 2 := witnessExecution_σ_g2 hK _ _ _ _
    have hKS0 : E.toBrosFilteredProcess.σ_S0 ^ 2 ≤ KS0 * E.toBrosFilteredProcess.ω_P := by
      rw [BrosExecution.toBrosFilteredProcess_σ_S0, BrosExecution.toBrosFilteredProcess_ω_P, hσf2]
      exact (sigmaS0_sq_le_base_mul_maxProjRatio witnessR_ge_two witnessR_le_M _ _).trans_eq
        (by rw [witness_maxProjRatio_eq_two])
    have hKS2 : E.toBrosFilteredProcess.σ_S2 ^ 2 ≤ KS2 * E.toBrosFilteredProcess.ω_P := by
      rw [BrosExecution.toBrosFilteredProcess_σ_S2, BrosExecution.toBrosFilteredProcess_ω_P]
      exact (sigmaS2_sq_le_base_mul_maxProjRatio witnessR_ge_two witnessR_le_M
        witnessModel.L_f1_pos.le).trans_eq (by rw [witness_maxProjRatio_eq_two])
    have hKΛ : E.toBrosFilteredProcess.Λ_S ≤ KΛS * (1 + E.toBrosFilteredProcess.ω_P ^ 3) := by
      rw [BrosExecution.toBrosFilteredProcess_Λ_S, BrosExecution.toBrosFilteredProcess_ω_P, hσg2]
      exact (LambdaS_le_base_mul_one_add_maxProjRatio_cube witnessR_ge_two
        witnessR_le_M _ _).trans_eq (by rw [witness_maxProjRatio_eq_two])
    have hY0 : E.toBrosFilteredProcess.errY 0 ≤ 1 := (witnessExecution_errY_zero hK _ _ _ _).le
    have hZ0 : E.toBrosFilteredProcess.errZ 0 ≤ 1 := (witnessExecution_errZ_zero hK _ _ _ _).le
    have hH0 : E.toBrosFilteredProcess.errH 0 ≤ 4 := (witnessExecution_errH_zero hK _ _ _ _).le
    have hΔ₀ : (∫ ω, witnessModel.bilevelObj (E.x 0 ω) ∂witnessMeasure K hK) - -(1 / 2 : ℝ) ≤ 2 :=
      (witnessExecution_initial_gap hK _ _ _ _).le
    have hα_eq : ∀ k : ℕ, E.toBrosFilteredProcess.α k =
        explicitConstStepsize (witnessModel.brosBaseBarAlpha E.toBrosFilteredProcess.σ_g2
          KS2 KΛS / (1 + E.toBrosFilteredProcess.ω_P ^ 3)) K := fun _ ↦ by
      rw [BrosExecution.toBrosFilteredProcess_α, witnessExecution_α,
        BrosExecution.toBrosFilteredProcess_σ_g2, hσg2, hω_eq]
    have hβ_eq : ∀ k : ℕ, E.toBrosFilteredProcess.β k =
        (witnessModel.brosBaseC1Factor KS2 * Real.sqrt E.toBrosFilteredProcess.ω_P) *
          explicitConstStepsize (witnessModel.brosBaseBarAlpha E.toBrosFilteredProcess.σ_g2
            KS2 KΛS / (1 + E.toBrosFilteredProcess.ω_P ^ 3)) K := fun _ ↦ by
      rw [BrosExecution.toBrosFilteredProcess_β, witnessExecution_β,
        BrosExecution.toBrosFilteredProcess_σ_g2, hσg2, hω_eq]
    have hγ_eq : ∀ k : ℕ, E.toBrosFilteredProcess.γ k =
        witnessModel.brosBaseC2 *
          explicitConstStepsize (witnessModel.brosBaseBarAlpha E.toBrosFilteredProcess.σ_g2
            KS2 KΛS / (1 + E.toBrosFilteredProcess.ω_P ^ 3)) K := fun _ ↦ by
      rw [BrosExecution.toBrosFilteredProcess_γ, witnessExecution_γ,
        BrosExecution.toBrosFilteredProcess_σ_g2, hσg2, hω_eq]
    have hθ_eq : ∀ k : ℕ, E.toBrosFilteredProcess.θ k =
        witnessModel.brosBaseC3 *
          explicitConstStepsize (witnessModel.brosBaseBarAlpha E.toBrosFilteredProcess.σ_g2
            KS2 KΛS / (1 + E.toBrosFilteredProcess.ω_P ^ 3)) K := fun _ ↦ by
      rw [BrosExecution.toBrosFilteredProcess_θ, witnessExecution_θ,
        BrosExecution.toBrosFilteredProcess_σ_g2, hσg2, hω_eq]
    have hK_ge' : max ((1 + E.toBrosFilteredProcess.ω_P ^ 3) ^ 2 /
          (witnessModel.brosBaseBarAlpha E.toBrosFilteredProcess.σ_g2 KS2 KΛS) ^ 2)
        (4 * (witnessModel.brosBaseC0 E.toBrosFilteredProcess.σ_g2 KS2 1 1 4 2 +
            witnessModel.brosBaseC1 E.toBrosFilteredProcess.σ_f1 E.toBrosFilteredProcess.σ_g1
              E.toBrosFilteredProcess.σ_g2 KS0 KS2 KΛS) ^ 2 *
          (1 + E.toBrosFilteredProcess.ω_P ^ 4) ^ 2 / ε ^ 2) ≤ (K : ℝ) := by
      simpa only [hω_eq, BrosExecution.toBrosFilteredProcess_σ_f1,
        BrosExecution.toBrosFilteredProcess_σ_g1, BrosExecution.toBrosFilteredProcess_σ_g2,
        hσf1, hσg1, hσg2] using hK_ge
    have hstop := E.toBrosFilteredProcess.omegaP_stopping_sample_complexity_eps_sq
      witnessModel_bilevelObj_lowerBound hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hK
      hα_eq hβ_eq hγ_eq hθ_eq hε hK_ge' measurable_witnessStoppingTime (map_witnessStoppingTime hK)
      (fun k ↦ indep_filtration_witnessStoppingTime hK k)
    simpa only [BrosExecution.toBrosFilteredProcess_x] using hstop

end WitnessVerification

end Papers.arxiv_2605_10288

end
