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

public import Papers.arxiv_2604_23436.CovarianceStationaryRates

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stationary Martingale Covariance Limit and L² Moment Bound (Lemma B.11)

This module formalizes the stationary `L²` moment bound (`\eqref{appen:A4:equ17}`,
`appendix.tex:1630–1649`) and **Lemma B.11** (`\label{appen:A4:lem3}`, `appendix.tex:1606–1611`,
proof `appendix.tex:1663–1780`) of Wang–Du–Na (`arXiv:2604.23436v2`), building on the scalar
variance and coordinatewise MSE rates in `CovarianceStationaryRates`, proved under standard Lean
axioms.

## Source correspondence

- Appendix B.10 (`appendix.tex`, lines 1630–1649): `covTermL1Tilde_sq_bound`,
  `integrable_covTermL1Tilde_outer_sub`.
- Appendix B.11 (`appendix.tex`, lines 1606–1611, 1663–1780): `lemma_cov_stationary_limit`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Stationary `L²` Moment Bound (`\eqref{appen:A4:equ17}`) and Integrability -/

section StationaryL2Bound

private lemma norm_vecMulVec_le_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ ≤ ‖v‖ ^ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
  have h1 := norm_sq_le_sum_sq_entries (Matrix.vecMulVec v.ofLp v.ofLp)
  have h2 : ∑ p : Fin d, ∑ q : Fin d, (Matrix.vecMulVec v.ofLp v.ofLp p q) ^ 2 =
      (‖v‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Matrix.vecMulVec_apply]; ring
  linarith

private lemma norm_toEuclideanLin_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

private lemma measurable_covTermL1Tilde {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {d s τ : ℕ} {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [SFinite μ_S]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L γ_S Υ_S q_S C_φ φ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (i : ℕ) :
    Measurable[m0] (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i) := by
  have heq : covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i =
      fun ω ↦ (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
        ∑ k ∈ Finset.range i,
          stepSize C_φ φ k •
            ((stepTransProd (stepSize C_φ φ)
              (1 - sketchExpectedMarginalOp μ_S τ (H xStar))
              i (k + 1)).toEuclideanLin.toContinuousLinearMap
              (stationaryNewtonNoise μ_S τ H F xStar ξ S k ω)) := by
    ext ω; rw [covTermL1Tilde_def]; rfl
  rw [heq]
  have houter : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 / Real.sqrt (stepSize C_φ φ (i - 1))) • v) :=
    continuous_const_smul (1 / Real.sqrt (stepSize C_φ φ (i - 1)))
  refine houter.measurable.comp (Finset.measurable_sum (Finset.range i) fun k _ ↦ ?_)
  have hk_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ)
          (1 - sketchExpectedMarginalOp μ_S τ (H xStar))
          i (k + 1)).toEuclideanLin.toContinuousLinearMap v) :=
    (ContinuousLinearMap.continuous _).const_smul (stepSize C_φ φ k)
  exact hk_cont.measurable.comp
    ((measurable_stationaryNewtonNoise hModel hSketch k).mono (ℱ.le (k + 1)) le_rfl)

private lemma integral_inner_stationary_cross_zero {Ω Ξ : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {d s τ : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L γ_S Υ_S q_S : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (hxStar : gradient f xStar = 0)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id)
    (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂)
    (hθ2 : ∀ k, Integrable (fun ω ↦ ‖stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ^ 2) P) :
    ∫ ω, ⟪A₁.toEuclideanLin (stationaryNewtonNoise μ_S τ H F xStar ξ S k₁ ω),
        A₂.toEuclideanLin (stationaryNewtonNoise μ_S τ H F xStar ξ S k₂ ω)⟫_ℝ ∂P = 0 := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  let θ := stationaryNewtonNoise μ_S τ H F xStar ξ S
  obtain ⟨hmd, hmean0⟩ := isMartingaleDifference_stationaryNewtonNoise hModel hSketch hxStar hZ
  have hθ_int : ∀ k, Integrable (θ k) P := fun k ↦ (isMartingaleDifference_iff.mp hmd).2.1 k
  have hinner_eq : ∀ ω, ⟪A₁.toEuclideanLin (θ k₁ ω), A₂.toEuclideanLin (θ k₂ ω)⟫_ℝ =
      ∑ p : Fin d, (A₁.toEuclideanLin (θ k₁ ω)).ofLp p * (A₂.toEuclideanLin (θ k₂ ω)).ofLp p :=
    fun ω ↦ by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.inner_apply]
  change ∫ ω, ⟪A₁.toEuclideanLin (θ k₁ ω), A₂.toEuclideanLin (θ k₂ ω)⟫_ℝ ∂P = 0
  simp_rw [hinner_eq]
  have hint_p : ∀ p : Fin d,
      Integrable (fun ω ↦ (A₁.toEuclideanLin (θ k₁ ω)).ofLp p *
        (A₂.toEuclideanLin (θ k₂ ω)).ofLp p) P := fun p ↦ by
    let φ₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj p).comp A₁.toEuclideanLin.toContinuousLinearMap
    let φ₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj p).comp A₂.toEuclideanLin.toContinuousLinearMap
    have hm₁ : Measurable[m0] (fun ω ↦ φ₁ (θ k₁ ω)) :=
      φ₁.continuous.measurable.comp
        ((measurable_stationaryNewtonNoise hModel hSketch k₁).mono (ℱ.le (k₁ + 1)) le_rfl)
    have hm₂ : Measurable[m0] (fun ω ↦ φ₂ (θ k₂ ω)) :=
      φ₂.continuous.measurable.comp
        ((measurable_stationaryNewtonNoise hModel hSketch k₂).mono (ℱ.le (k₂ + 1)) le_rfl)
    have hdom : Integrable (fun ω ↦ (‖φ₁‖ * ‖φ₂‖) * (‖θ k₁ ω‖ ^ 2 + ‖θ k₂ ω‖ ^ 2)) P :=
      ((hθ2 k₁).add (hθ2 k₂)).const_mul (‖φ₁‖ * ‖φ₂‖)
    refine hdom.mono' (hm₁.mul hm₂).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |φ₁ (θ k₁ ω)| ≤ ‖φ₁‖ * ‖θ k₁ ω‖ := φ₁.le_opNorm _
    have h2 : |φ₂ (θ k₂ ω)| ≤ ‖φ₂‖ * ‖θ k₂ ω‖ := φ₂.le_opNorm _
    have h3 : ‖θ k₁ ω‖ * ‖θ k₂ ω‖ ≤ ‖θ k₁ ω‖ ^ 2 + ‖θ k₂ ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖θ k₁ ω‖ - ‖θ k₂ ω‖), norm_nonneg (θ k₁ ω), norm_nonneg (θ k₂ ω)]
    have hprod := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have h4 : (‖φ₁‖ * ‖θ k₁ ω‖) * (‖φ₂‖ * ‖θ k₂ ω‖) =
        (‖φ₁‖ * ‖φ₂‖) * (‖θ k₁ ω‖ * ‖θ k₂ ω‖) := by ring
    exact hprod.trans (h4 ▸ mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [integral_finsetSum _ fun p _ ↦ hint_p p]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  let φ₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj p).comp A₁.toEuclideanLin.toContinuousLinearMap
  let φ₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj p).comp A₂.toEuclideanLin.toContinuousLinearMap
  have hmean_lin : ∀ (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (k : ℕ),
      ∫ ω, L (θ k ω) ∂P = 0 := fun L k ↦ by
    rw [L.integral_comp_comm (hθ_int k), hmean0 k, map_zero]
  have hfact : ∀ (L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {a b : ℕ} (_ : a < b),
      ∫ ω, L₁ (θ a ω) * L₂ (θ b ω) ∂P = 0 := fun L₁ L₂ {a b} hab ↦ by
    have hX : Measurable[ℱ b] (fun ω ↦ L₁ (θ a ω)) :=
      L₁.continuous.measurable.comp
        ((measurable_stationaryNewtonNoise hModel hSketch a).mono
          (ℱ.mono (Nat.succ_le_of_lt hab)) le_rfl)
    have hY_cm : Measurable[MeasurableSpace.comap (θ b) inferInstance] (fun ω ↦ L₂ (θ b ω)) :=
      L₂.continuous.measurable.comp (comap_measurable (θ b))
    have hY_ind : Indep (MeasurableSpace.comap (fun ω ↦ L₂ (θ b ω)) inferInstance) (ℱ b) P :=
      indep_of_indep_of_le_left (indep_stationaryNewtonNoise hModel hSketch b)
        (measurable_iff_comap_le.mp hY_cm)
    have hind : ProbabilityTheory.IndepFun (fun ω ↦ L₁ (θ a ω)) (fun ω ↦ L₂ (θ b ω)) P :=
      indep_of_indep_of_le_left hY_ind.symm (measurable_iff_comap_le.mp hX)
    have hXm : Measurable[m0] (fun ω ↦ L₁ (θ a ω)) := hX.mono (ℱ.le b) le_rfl
    have hYm : Measurable[m0] (fun ω ↦ L₂ (θ b ω)) :=
      L₂.continuous.measurable.comp
        ((measurable_stationaryNewtonNoise hModel hSketch b).mono (ℱ.le (b + 1)) le_rfl)
    have hmul := hind.integral_mul_eq_mul_integral hXm.aestronglyMeasurable
      hYm.aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul
    rw [hmul, hmean_lin L₂ b, mul_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hfact φ₁ φ₂ hlt
  · have hcomm : (fun ω ↦ (A₁.toEuclideanLin (θ k₁ ω)).ofLp p *
        (A₂.toEuclideanLin (θ k₂ ω)).ofLp p) = fun ω ↦ φ₂ (θ k₂ ω) * φ₁ (θ k₁ ω) := by
      ext ω; exact mul_comm _ _
    rw [hcomm]; exact hfact φ₂ φ₁ hgt

/-- **Stationary `L²` moment bound (`\eqref{appen:A4:equ17}`, `appendix.tex:1630–1649`)**:
under the Lemma 4.5 hypotheses, `‖covTermL1Tilde ... i ω‖ ^ 2` is integrable for all `i ≥ 1` and
its Cesàro average `(1 / t) * ∑_{i=1}^t 𝔼[‖L̃_{1,i}‖²]` is uniformly bounded in `t ≥ 1`. -/
theorem covTermL1Tilde_sq_bound {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {d s τ : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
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
    (∀ i : ℕ, 1 ≤ i →
        Integrable (fun ω ↦ ‖covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω‖ ^ 2) P) ∧
      ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
        (1 / (t : ℝ)) *
          ∑ i ∈ Finset.Icc 1 t,
            ∫ ω, ‖covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω‖ ^ 2 ∂P ≤ C := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  obtain ⟨_, _, hZstar_lo, _, _, hR_symm, hlam_gt, hlam_le, hR_lo, hR_hi, _, _, _, _,
      ⟨C_θ4, hCθ4_pos, hθ4⟩⟩ :=
    lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ
      hτ_cond
  let R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  let θ := stationaryNewtonNoise μ_S τ H F xStar ξ S
  let a := stepSize C_φ φ
  have hθ2_int : ∀ k, Integrable (fun ω ↦ ‖θ k ω‖ ^ 2) P := fun k ↦ by
    have hm : Measurable[m0] (θ k) :=
      (measurable_stationaryNewtonNoise hModel hSketch k).mono (ℱ.le (k + 1)) le_rfl
    refine ((integrable_const (1 : ℝ)).add (hθ4 k).1).mono'
      (hm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h4 : ‖θ k ω‖ ^ 4 = (‖θ k ω‖ ^ 2) ^ 2 := by ring
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖θ k ω‖ ^ 2 - 1)]
  have hθ2_bd : ∀ k, ∫ ω, ‖θ k ω‖ ^ 2 ∂P ≤ Real.sqrt C_θ4 := fun k ↦ by
    have hsq := sq_integral_le_integral_sq (hθ2_int k)
      (by simpa only [show ∀ ω, (‖θ k ω‖ ^ 2) ^ 2 = ‖θ k ω‖ ^ 4 from fun _ ↦ by ring] using
        (hθ4 k).1)
    have h4eq : ∫ ω, (‖θ k ω‖ ^ 2) ^ 2 ∂P = ∫ ω, ‖θ k ω‖ ^ 4 ∂P := by
      congr 1; ext ω; ring
    rw [h4eq] at hsq
    have hnn : 0 ≤ ∫ ω, ‖θ k ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact (sq_le_sq₀ hnn (Real.sqrt_nonneg _)).mp
      (hsq.trans ((hθ4 k).2.trans_eq (Real.sq_sqrt hCθ4_pos.le).symm))
  have hL_int : ∀ i : ℕ, 1 ≤ i →
      Integrable (fun ω ↦ ‖covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω‖ ^ 2) P := fun i _ ↦ by
    have hm : Measurable[m0] (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i) :=
      measurable_covTermL1Tilde hModel hSketch i
    let c_i : ℝ := (1 / a (i - 1)) * (i : ℝ)
    let dom : Ω → ℝ := fun ω ↦ c_i * ∑ k ∈ Finset.range i,
      (a k * ‖stepTransProd a R i (k + 1)‖) ^ 2 * ‖θ k ω‖ ^ 2
    have hdom_int : Integrable dom P :=
      (integrable_finsetSum (Finset.range i) fun k _ ↦ (hθ2_int k).const_mul _).const_mul c_i
    refine hdom_int.mono' (hm.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), covTermL1Tilde_def, norm_smul, mul_pow,
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), _root_.one_div_pow,
      Real.sq_sqrt (stepSize_nonneg hCφ.le (i - 1))]
    have hsum_le : ‖∑ k ∈ Finset.range i,
          a k • (stepTransProd a R i (k + 1)).toEuclideanLin (θ k ω)‖ ^ 2 ≤
        (i : ℝ) * ∑ k ∈ Finset.range i,
          (a k * ‖stepTransProd a R i (k + 1)‖) ^ 2 * ‖θ k ω‖ ^ 2 := by
      have htri : ‖∑ k ∈ Finset.range i,
            a k • (stepTransProd a R i (k + 1)).toEuclideanLin (θ k ω)‖ ≤
          ∑ k ∈ Finset.range i, (a k * ‖stepTransProd a R i (k + 1)‖) * ‖θ k ω‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (stepSize_nonneg hCφ.le k), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (norm_toEuclideanLin_le (stepTransProd a R i (k + 1)) (θ k ω))
          (stepSize_nonneg hCφ.le k)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range i) (fun _ ↦ (1 : ℝ))
        (fun k ↦ (a k * ‖stepTransProd a R i (k + 1)‖) * ‖θ k ω‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        at hcs
      calc ‖∑ k ∈ Finset.range i,
              a k • (stepTransProd a R i (k + 1)).toEuclideanLin (θ k ω)‖ ^ 2
          ≤ (∑ k ∈ Finset.range i, (a k * ‖stepTransProd a R i (k + 1)‖) * ‖θ k ω‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦
              mul_nonneg (mul_nonneg (stepSize_nonneg hCφ.le k) (norm_nonneg _))
                (norm_nonneg _))).mpr htri
        _ ≤ (i : ℝ) * ∑ k ∈ Finset.range i,
              ((a k * ‖stepTransProd a R i (k + 1)‖) * ‖θ k ω‖) ^ 2 := hcs
        _ = (i : ℝ) * ∑ k ∈ Finset.range i,
              (a k * ‖stepTransProd a R i (k + 1)‖) ^ 2 * ‖θ k ω‖ ^ 2 := by
            congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [dom, c_i]
    calc (1 / a (i - 1)) * ‖∑ k ∈ Finset.range i,
            a k • (stepTransProd a R i (k + 1)).toEuclideanLin (θ k ω)‖ ^ 2
        ≤ (1 / a (i - 1)) * ((i : ℝ) * ∑ k ∈ Finset.range i,
            (a k * ‖stepTransProd a R i (k + 1)‖) ^ 2 * ‖θ k ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr (stepSize_nonneg hCφ.le (i - 1)))
      _ = _ := by ring
  obtain ⟨M, hM_pos, hM⟩ :=
    exists_bound_inv_stepSize_mul_sum_stepSize_sq_mul_norm_stepTransProd_sq
      hCφ hφ1 hφ2.le (by linarith) hlam_le (fun h ↦ absurd h hφ2.ne) hR_symm hR_lo hR_hi
  have hsingle : ∀ i : ℕ, 1 ≤ i →
      ∫ ω, ‖covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω‖ ^ 2 ∂P ≤ M * Real.sqrt C_θ4 := by
    intro i hi
    let A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ a k • stepTransProd a R i (k + 1)
    have hexp : ∀ ω, ‖covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω‖ ^ 2 =
        (1 / a (i - 1)) * ∑ k₁ ∈ Finset.range i, ∑ k₂ ∈ Finset.range i,
          ⟪(A k₁).toEuclideanLin (θ k₁ ω), (A k₂).toEuclideanLin (θ k₂ ω)⟫_ℝ := fun ω ↦ by
      rw [covTermL1Tilde_def, norm_smul, mul_pow,
        Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), _root_.one_div_pow,
        Real.sq_sqrt (stepSize_nonneg hCφ.le (i - 1)), ← real_inner_self_eq_norm_sq,
        sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp only [A, map_smul, LinearMap.smul_apply]
      rfl
    have hint_pair : ∀ k₁ k₂,
        Integrable (fun ω ↦ ⟪(A k₁).toEuclideanLin (θ k₁ ω),
          (A k₂).toEuclideanLin (θ k₂ ω)⟫_ℝ) P := fun k₁ k₂ ↦ by
      have hm₁ : Measurable[m0] (fun ω ↦ (A k₁).toEuclideanLin (θ k₁ ω)) :=
        (A k₁).toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          ((measurable_stationaryNewtonNoise hModel hSketch k₁).mono (ℱ.le (k₁ + 1)) le_rfl)
      have hm₂ : Measurable[m0] (fun ω ↦ (A k₂).toEuclideanLin (θ k₂ ω)) :=
        (A k₂).toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          ((measurable_stationaryNewtonNoise hModel hSketch k₂).mono (ℱ.le (k₂ + 1)) le_rfl)
      have hdom : Integrable (fun ω ↦ (‖A k₁‖ * ‖A k₂‖) * (‖θ k₁ ω‖ ^ 2 + ‖θ k₂ ω‖ ^ 2)) P :=
        ((hθ2_int k₁).add (hθ2_int k₂)).const_mul (‖A k₁‖ * ‖A k₂‖)
      refine hdom.mono' (hm₁.aestronglyMeasurable.inner hm₂.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h1 := norm_toEuclideanLin_le (A k₁) (θ k₁ ω)
      have h2 := norm_toEuclideanLin_le (A k₂) (θ k₂ ω)
      have h3 : ‖θ k₁ ω‖ * ‖θ k₂ ω‖ ≤ ‖θ k₁ ω‖ ^ 2 + ‖θ k₂ ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖θ k₁ ω‖ - ‖θ k₂ ω‖), norm_nonneg (θ k₁ ω), norm_nonneg (θ k₂ ω)]
      calc ‖(A k₁).toEuclideanLin (θ k₁ ω)‖ * ‖(A k₂).toEuclideanLin (θ k₂ ω)‖
          ≤ (‖A k₁‖ * ‖θ k₁ ω‖) * (‖A k₂‖ * ‖θ k₂ ω‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (‖A k₁‖ * ‖A k₂‖) * (‖θ k₁ ω‖ * ‖θ k₂ ω‖) := by ring
        _ ≤ (‖A k₁‖ * ‖A k₂‖) * (‖θ k₁ ω‖ ^ 2 + ‖θ k₂ ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    simp_rw [hexp]
    rw [integral_const_mul,
      integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_pair k₁ k₂]
    have hdiag : ∀ k₁ ∈ Finset.range i,
        ∫ ω, ∑ k₂ ∈ Finset.range i,
            ⟪(A k₁).toEuclideanLin (θ k₁ ω), (A k₂).toEuclideanLin (θ k₂ ω)⟫_ℝ ∂P =
          ∫ ω, ‖(A k₁).toEuclideanLin (θ k₁ ω)‖ ^ 2 ∂P := fun k₁ hk₁ ↦ by
      rw [integral_finsetSum _ fun k₂ _ ↦ hint_pair k₁ k₂,
        Finset.sum_eq_single k₁ (fun k₂ _ hne ↦
          integral_inner_stationary_cross_zero hModel hSketch hxStar hZstar_lo (A k₁) (A k₂)
            hne.symm hθ2_int) (fun hnot ↦ absurd hk₁ hnot)]
      congr 1; ext ω; exact real_inner_self_eq_norm_sq _
    rw [Finset.sum_congr rfl hdiag]
    have hdiag_le : ∀ k ∈ Finset.range i,
        ∫ ω, ‖(A k).toEuclideanLin (θ k ω)‖ ^ 2 ∂P ≤
          (a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2 * Real.sqrt C_θ4 := fun k _ ↦ by
      have hint_sq : Integrable (fun ω ↦ ‖(A k).toEuclideanLin (θ k ω)‖ ^ 2) P := by
        simpa only [real_inner_self_eq_norm_sq] using hint_pair k k
      calc ∫ ω, ‖(A k).toEuclideanLin (θ k ω)‖ ^ 2 ∂P
          ≤ ∫ ω, ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) * ‖θ k ω‖ ^ 2 ∂P := by
            refine integral_mono hint_sq ((hθ2_int k).const_mul _) fun ω ↦ ?_
            have h1 : ‖(A k).toEuclideanLin (θ k ω)‖ ≤
                a k * ‖stepTransProd a R i (k + 1)‖ * ‖θ k ω‖ := by
              rw [show A k = a k • stepTransProd a R i (k + 1) from rfl, map_smul,
                LinearMap.smul_apply, norm_smul,
                Real.norm_of_nonneg (stepSize_nonneg hCφ.le k), mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (norm_toEuclideanLin_le (stepTransProd a R i (k + 1)) (θ k ω))
                (stepSize_nonneg hCφ.le k)
            calc ‖(A k).toEuclideanLin (θ k ω)‖ ^ 2
                ≤ (a k * ‖stepTransProd a R i (k + 1)‖ * ‖θ k ω‖) ^ 2 :=
                  (sq_le_sq₀ (norm_nonneg _)
                    (mul_nonneg (mul_nonneg (stepSize_nonneg hCφ.le k) (norm_nonneg _))
                      (norm_nonneg _))).mpr h1
              _ = ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) * ‖θ k ω‖ ^ 2 := by ring
        _ = ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) * ∫ ω, ‖θ k ω‖ ^ 2 ∂P :=
            integral_const_mul _ _
        _ ≤ ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) * Real.sqrt C_θ4 := by
            gcongr; exact hθ2_bd k
    have hM_i := hM i hi
    calc (1 / a (i - 1)) * ∑ k ∈ Finset.range i, ∫ ω, ‖(A k).toEuclideanLin (θ k ω)‖ ^ 2 ∂P
        ≤ (1 / a (i - 1)) * ∑ k ∈ Finset.range i,
            ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2 * Real.sqrt C_θ4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ hdiag_le k hk)
            (one_div_nonneg.mpr (stepSize_nonneg hCφ.le (i - 1)))
      _ = ((1 / a (i - 1)) * ∑ k ∈ Finset.range i,
            (a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) * Real.sqrt C_θ4 := by
          rw [← Finset.sum_mul]; ring
      _ ≤ M * Real.sqrt C_θ4 := mul_le_mul_of_nonneg_right hM_i (Real.sqrt_nonneg _)
  refine ⟨hL_int, M * Real.sqrt C_θ4, mul_pos hM_pos (Real.sqrt_pos.mpr hCθ4_pos), fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  calc (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
          ∫ ω, ‖covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω‖ ^ 2 ∂P
      ≤ (1 / (t : ℝ)) * ∑ _i ∈ Finset.Icc 1 t, (M * Real.sqrt C_θ4) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i hi ↦ hsingle i (Finset.mem_Icc.mp hi).1) (by positivity)
    _ = (1 / (t : ℝ)) * ((t : ℝ) * (M * Real.sqrt C_θ4)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = M * Real.sqrt C_θ4 := by field_simp [ht_pos.ne']

/-- Integrability of the `Lemma B.11` integrand for all `t : ℕ` (useful for triangle-inequality
decompositions in covariance estimation). -/
theorem integrable_covTermL1Tilde_outer_sub {Ω Ξ : Type*} {m0 : MeasurableSpace Ω}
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
        γ_H / (4 * Υ_H))
    (t : ℕ) :
    Integrable (fun ω ↦
      ‖(1 / (t : ℝ)) •
          ∑ i ∈ Finset.Icc 1 t,
            Matrix.vecMulVec (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω).ofLp
              (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω).ofLp -
        newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ‖) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hL_int := (covTermL1Tilde_sq_bound hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2
    hx0 hτ hτ_cond).1
  have hvv_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      Matrix.vecMulVec v.ofLp v.ofLp) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  have hterm_int : ∀ i ∈ Finset.Icc 1 t,
      Integrable (fun ω ↦
        Matrix.vecMulVec (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω).ofLp
          (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω).ofLp) P := fun i hi ↦
    (hL_int i (Finset.mem_Icc.mp hi).1).mono'
      (hvv_cont.measurable.comp (measurable_covTermL1Tilde hModel hSketch i)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_vecMulVec_le_sq _)
  exact (((integrable_finsetSum _ hterm_int).smul (1 / (t : ℝ))).sub
    (integrable_const _)).norm

end StationaryL2Bound

/-! ### 2. Lemma B.11 -/

section LemmaB11

/-- **Lemma B.11 (`\label{appen:A4:lem3}`, `appendix.tex:1606–1611`)**: under the Lemma 4.5 /
Theorem 4.6 hypotheses, the stationary martingale outer-product average converges to the
asymptotic covariance $\Sigma^\star$ in `L¹` at rate $O((t \varphi_t)^{-1/2})$:
$$\mathbb{E}\left[\left\|\frac{1}{t}\sum_{i=1}^{t}\tilde{\mathcal{L}}_{1,i}
\tilde{\mathcal{L}}_{1,i}^{\top}-\Sigma^\star\right\|\right] \lesssim
\frac{1}{\sqrt{t\varphi_t}}.$$ -/
theorem lemma_cov_stationary_limit {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {d s τ : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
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
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      ∫ ω, ‖(1 / (t : ℝ)) •
        ∑ i ∈ Finset.Icc 1 t,
          Matrix.vecMulVec (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω).ofLp
            (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω).ofLp -
        newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ‖ ∂P ≤
      C / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  obtain ⟨_, _, hZstar_lo, _, _, hR_symm, hlam_gt, hlam_le, hR_lo, hR_hi, hR_pd, _, _, _,
      ⟨C_θ4, hCθ4_pos, hθ4⟩⟩ :=
    lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ
      hτ_cond
  let R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  let GammaStar := sketchedNoiseCov μ_ξ μ_S τ H F xStar
  let SigmaStar := newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ
  let lam_m := limitingResidualMinEig μ_S τ (H xStar)
  let θ := stationaryNewtonNoise μ_S τ H F xStar ξ S
  let a := stepSize C_φ φ
  -- Spectral diagonalization of R
  have hH : R.IsHermitian := isHermitian_iff_isSymm.mpr hR_symm
  set U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set eig : Fin d → ℝ := hH.eigenvalues
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : R = U * Matrix.diagonal eig * Uᵀ := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hdiag : Uᵀ * R * U = Matrix.diagonal eig := by
    rw [hspec]
    calc Uᵀ * (U * Matrix.diagonal eig * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal eig * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal eig := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  have heig : ∀ p : Fin d, lam_m ≤ eig p ∧ eig p ≤ 3 / 2 := fun p ↦ by
    have hdiag_sub : ∀ c : ℝ, Uᵀ * (R - c • (1 : Matrix (Fin d) (Fin d) ℝ)) * U =
        Matrix.diagonal (fun i ↦ eig i - c) := fun c ↦ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hdiag, hU2]
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hlo_p : lam_m ≤ eig p := by
      have hpsd : (Uᵀ * (R - lam_m • (1 : Matrix (Fin d) (Fin d) ℝ)) * U).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          (Matrix.le_iff.mp hR_lo).conjTranspose_mul_mul_same U
      rw [hdiag_sub lam_m] at hpsd
      have h0 := hpsd.dotProduct_mulVec_nonneg (Pi.single p (1 : ℝ))
      simpa [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using h0
    have hhi_p : eig p ≤ 3 / 2 := by
      have hpsd : (Uᵀ * ((3 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - R) * U).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          (Matrix.le_iff.mp hR_hi).conjTranspose_mul_mul_same U
      have hneg : Uᵀ * ((3 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - R) * U =
          Matrix.diagonal (fun i ↦ 3 / 2 - eig i) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hdiag, hU2]
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hneg] at hpsd
      have h0 := hpsd.dotProduct_mulVec_nonneg (Pi.single p (1 : ℝ))
      have hsub : 0 ≤ 3 / 2 - eig p := by
        simpa [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using h0
      linarith
    exact ⟨hlo_p, hhi_p⟩
  have hzeta0 : lyapunovZeta C_φ φ = 0 := lyapunovZeta_of_ne_one hφ2.ne
  let XiStar : Matrix (Fin d) (Fin d) ℝ := Uᵀ * GammaStar * U
  have hSigma_entry : ∀ p q : Fin d,
      (Uᵀ * SigmaStar * U) p q = XiStar p q / (eig p + eig q) := fun p q ↦ by
    have h := lyapunovCov_hadamard_entry (Γ := GammaStar) hR_pd hU1 hU2 hdiag
      (fun i ↦ by rw [hzeta0]; linarith [(heig i).1]) p q
    simpa only [SigmaStar, newtonAsymptoticCov_def, XiStar, hzeta0, mul_zero, sub_zero] using h
  -- Rotated noise `η` and its properties
  let η : Fin d → ℕ → Ω → ℝ := fun p k ω ↦ (Uᵀ.toEuclideanLin (θ k ω)).ofLp p
  have hcoord_clm : ∀ p : Fin d, Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      (Uᵀ.toEuclideanLin v).ofLp p) := fun p ↦
    ((EuclideanSpace.proj p).comp Uᵀ.toEuclideanLin.toContinuousLinearMap).continuous
  have hη_meas : ∀ p k, Measurable[ℱ (k + 1)] (η p k) := fun p k ↦
    (hcoord_clm p).measurable.comp (measurable_stationaryNewtonNoise hModel hSketch k)
  have hη_comap : ∀ p k, Measurable[MeasurableSpace.comap (θ k) inferInstance] (η p k) :=
    fun p k ↦ (hcoord_clm p).measurable.comp (comap_measurable (θ k))
  have hη_ind : ∀ p k, Indep (MeasurableSpace.comap (η p k) inferInstance) (ℱ k) P := fun p k ↦
    indep_of_indep_of_le_left (indep_stationaryNewtonNoise hModel hSketch k)
      (measurable_iff_comap_le.mp (hη_comap p k))
  obtain ⟨hmd, hmean0⟩ :=
    isMartingaleDifference_stationaryNewtonNoise hModel hSketch hxStar hZstar_lo
  have hη_mean : ∀ p k, ∫ ω, η p k ω ∂P = 0 := fun p k ↦ by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj p).comp Uᵀ.toEuclideanLin.toContinuousLinearMap
    change ∫ ω, L (θ k ω) ∂P = 0
    rw [L.integral_comp_comm ((isMartingaleDifference_iff.mp hmd).2.1 k), hmean0 k, map_zero]
  have hη_cov : ∀ p q k, ∫ ω, η p k ω * η q k ω ∂P = XiStar p q := fun p q k ↦ by
    have hθ2_k : Integrable (fun ω ↦ ‖θ k ω‖ ^ 2) P := by
      have hm : Measurable[m0] (θ k) :=
        (measurable_stationaryNewtonNoise hModel hSketch k).mono (ℱ.le (k + 1)) le_rfl
      refine ((integrable_const (1 : ℝ)).add (hθ4 k).1).mono'
        (hm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h4 : ‖θ k ω‖ ^ 4 = (‖θ k ω‖ ^ 2) ^ 2 := by ring
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖θ k ω‖ ^ 2 - 1)]
    have hvv_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
        Matrix.vecMulVec v.ofLp v.ofLp) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
    have hvv_int : Integrable (fun ω ↦ Matrix.vecMulVec (θ k ω).ofLp (θ k ω).ofLp) P :=
      hθ2_k.mono' (hvv_cont.measurable.comp
        ((measurable_stationaryNewtonNoise hModel hSketch k).mono (ℱ.le (k + 1))
          le_rfl)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ norm_vecMulVec_le_sq _)
    let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (Uᵀ * M * U) p q
          map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c M ↦ by simp }
    have hpt : ∀ ω, η p k ω * η q k ω = L (Matrix.vecMulVec (θ k ω).ofLp (θ k ω).ofLp) :=
      fun ω ↦ (transpose_mul_vecMulVec_mul U (θ k ω) p q).symm
    simp_rw [hpt]
    rw [L.integral_comp_comm hvv_int,
      integral_vecMulVec_stationaryNewtonNoise_eq hModel hGrad (by norm_num) hSketch htraj.1
        hZstar_lo k]
    rfl
  have hUt_norm : ‖Uᵀ‖ ≤ 1 :=
    norm_le_one_of_transpose_mul_eq_one (by rwa [Matrix.transpose_transpose])
  have hη_le : ∀ p k ω, |η p k ω| ≤ ‖θ k ω‖ := fun p k ω ↦ by
    have h1 : |η p k ω| ≤ ‖Uᵀ.toEuclideanLin (θ k ω)‖ := by
      simpa [η, Real.norm_eq_abs] using
        PiLp.norm_apply_le (Uᵀ.toEuclideanLin (θ k ω)) p
    exact h1.trans ((Uᵀ.l2_opNorm_mulVec (θ k ω)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hUt_norm (norm_nonneg (θ k ω))))
  -- Identify rotated iterate `Q` with `(Uᵀ * L̃_{m+1})_p`
  let Q : Fin d → ℕ → Ω → ℝ := fun r m ω ↦
    (1 / Real.sqrt (a m)) *
      ∑ k ∈ Finset.range (m + 1), scalarStepProd a (eig r) (k + 1) (m + 1) * a k * η r k ω
  have hQ_eq : ∀ r m ω,
      (Uᵀ.toEuclideanLin (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S (m + 1) ω)).ofLp r =
        Q r m ω := fun r m ω ↦ by
    rw [covTermL1Tilde_def]
    simp only [Nat.add_sub_cancel, map_smul, map_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply]
    dsimp [Q]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : Uᵀ * stepTransProd a R (m + 1) (k + 1) =
        Matrix.diagonal (fun i ↦ scalarStepProd a (eig i) (k + 1) (m + 1)) * Uᵀ := by
      calc Uᵀ * stepTransProd a R (m + 1) (k + 1)
          = (Uᵀ * stepTransProd a R (m + 1) (k + 1) * U) * Uᵀ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hU1, Matrix.mul_one]
        _ = Matrix.diagonal (fun i ↦ scalarStepProd a (eig i) (k + 1) (m + 1)) * Uᵀ := by
            rw [conj_stepTransProd_eq_diagonal a hU1 hU2 hdiag]
    have hvec : (Uᵀ *ᵥ (stepTransProd a R (m + 1) (k + 1) *ᵥ (θ k ω).ofLp)) r =
        scalarStepProd a (eig r) (k + 1) (m + 1) * η r k ω := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      rfl
    change a k * (Uᵀ *ᵥ (stepTransProd a R (m + 1) (k + 1) *ᵥ (θ k ω).ofLp)) r = _
    rw [hvec]; ring
  -- Apply coordinate bias-variance rate bound for every `(p, q)`
  have hcoord : ∀ p q : Fin d,
      (∀ t : ℕ, 1 ≤ t →
        Integrable (fun ω ↦
          ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω -
            XiStar p q / (eig p + eig q)) ^ 2) P) ∧
      ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
        ∫ ω, ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω -
          XiStar p q / (eig p + eig q)) ^ 2 ∂P ≤ C / ((t : ℝ) * a t) := fun p q ↦
    coord_avg_sq_err_bound hCφ hφ1 hφ2 (by linarith) hlam_le heig hCθ4_pos
      (indep_stationaryNewtonNoise hModel hSketch) hθ4 hη_meas hη_comap hη_ind hη_mean hη_cov
      hη_le p q
  choose C_pq hCpq_pos hCpq_bd using fun p q ↦ (hcoord p q).2
  let C_sq : ℝ := (∑ p : Fin d, ∑ q : Fin d, C_pq p q) + 1
  have hCsq_pos : 0 < C_sq := by
    have hnn : 0 ≤ ∑ p : Fin d, ∑ q : Fin d, C_pq p q :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ (hCpq_pos p q).le
    dsimp [C_sq]; linarith
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hCsq_pos, fun t ht ↦ ?_⟩
  let A_t : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
    (1 / (t : ℝ)) •
      ∑ i ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω).ofLp
          (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω).ofLp - SigmaStar
  have hconj_entry : ∀ ω (p q : Fin d), (Uᵀ * A_t ω * U) p q =
      (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω -
        XiStar p q / (eig p + eig q) := fun ω p q ↦ by
    dsimp [A_t]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hSigma_entry p q,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_sum, Matrix.sum_mul, sum_Icc_one_eq_sum_range, Matrix.sum_apply]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [transpose_mul_vecMulVec_mul, hQ_eq p m ω, hQ_eq q m ω]
  have hnorm_sq_le : ∀ ω, ‖A_t ω‖ ^ 2 ≤
      ∑ p : Fin d, ∑ q : Fin d,
        ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω -
          XiStar p q / (eig p + eig q)) ^ 2 := fun ω ↦ by
    have h1 : ‖A_t ω‖ ^ 2 ≤ ‖Uᵀ * A_t ω * U‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_norm_conj_orthogonal hU1 hU2)
    refine h1.trans ((norm_sq_le_sum_sq_entries (Uᵀ * A_t ω * U)).trans_eq ?_)
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hconj_entry ω p q]
  have hAt_norm_int : Integrable (fun ω ↦ ‖A_t ω‖) P :=
    integrable_covTermL1Tilde_outer_sub hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2
      hx0 hτ hτ_cond t
  have hsum_int : Integrable (fun ω ↦ ∑ p : Fin d, ∑ q : Fin d,
      ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω -
        XiStar p q / (eig p + eig q)) ^ 2) P :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hcoord p q).1 t ht
  have hAt_sq_int : Integrable (fun ω ↦ ‖A_t ω‖ ^ 2) P :=
    hsum_int.mono' (hAt_norm_int.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hnorm_sq_le ω)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have htφ_pos : 0 < (t : ℝ) * a t := mul_pos ht_pos (stepSize_pos hCφ t)
  have hsq_bd : (∫ ω, ‖A_t ω‖ ∂P) ^ 2 ≤ C_sq / ((t : ℝ) * a t) := by
    calc (∫ ω, ‖A_t ω‖ ∂P) ^ 2
        ≤ ∫ ω, ‖A_t ω‖ ^ 2 ∂P := sq_integral_le_integral_sq hAt_norm_int hAt_sq_int
      _ ≤ ∫ ω, ∑ p : Fin d, ∑ q : Fin d,
            ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω -
              XiStar p q / (eig p + eig q)) ^ 2 ∂P :=
          integral_mono hAt_sq_int hsum_int hnorm_sq_le
      _ = ∑ p : Fin d, ∑ q : Fin d,
            ∫ ω, ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω -
              XiStar p q / (eig p + eig q)) ^ 2 ∂P := by
          rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hcoord p q).1 t ht]
          refine Finset.sum_congr rfl fun p _ ↦
            integral_finsetSum _ fun q _ ↦ (hcoord p q).1 t ht
      _ ≤ ∑ p : Fin d, ∑ q : Fin d, (C_pq p q / ((t : ℝ) * a t)) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hCpq_bd p q t ht
      _ = (∑ p : Fin d, ∑ q : Fin d, C_pq p q) / ((t : ℝ) * a t) := by
          simp_rw [← Finset.sum_div]
      _ ≤ C_sq / ((t : ℝ) * a t) :=
          div_le_div_of_nonneg_right (by dsimp [C_sq]; linarith) htφ_pos.le
  have hnn : 0 ≤ ∫ ω, ‖A_t ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  refine (sq_le_sq₀ hnn (by positivity)).mp ?_
  rw [div_pow, Real.sq_sqrt hCsq_pos.le, Real.sq_sqrt htφ_pos.le]
  exact hsq_bd

end LemmaB11

end Papers.arxiv_2604_23436
