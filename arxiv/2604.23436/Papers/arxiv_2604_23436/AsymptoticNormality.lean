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

public import Papers.arxiv_2604_23436.AsymptoticNormalityDecomp
public import Papers.arxiv_2604_23436.AsymptoticNormalityClaims

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Asymptotic Normality of Sketched Online Newton Iterates and Covariance Comparison

Formalizes Appendix B.6 Claim (c) (`appendix.tex:991, 1178–1237`), Theorem 4.3
(`\label{thm:asymptotic_normality}`, `main.tex:454–467`), and Proposition 4.4
(`\label{prop:covariance_comparison}`, `main.tex:469–495`, `appendix.tex:1390–1403`) of
Wang–Du–Na (`arXiv:2604.23436v2`), proved under standard Lean axioms:

1. **Claim (c)** (`tendsto_measureReal_errorTermI3_zero`): $\mathcal{I}_{3,t} \xrightarrow{p} 0$.
2. **Theorem 4.3** (`asymptotic_normality_onlineNewton`): $\Sigma^\star \succeq 0$, Lyapunov
   `\eqref{equ:lyp}`, $\varphi_t^{-1/2}(x_t - x^\star) \xrightarrow{d} \mathcal{N}(0,\Sigma^\star)$.
3. **Proposition 4.4** (`proposition_covariance_comparison_exact`,
   `asymptotic_normality_exact_newton_harmonic_one`, `unaccelSketchProd`,
   `unaccelExpectedSketchProd`, `unaccelNoiseCov`,
   `proposition_covariance_comparison_unaccelerated`): exact-Newton and unaccelerated reductions.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

section ClaimC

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

private lemma aemeasurable_newtonRemainder [SFinite μ_S]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hx_meas : ∀ t, Measurable[ℱ t] (x t)) (hB_meas : ∀ t, Measurable[ℱ t] (B t)) (i : ℕ) :
    AEMeasurable (newtonRemainder μ_S τ f H xStar x B i) P := by
  have hx_i := (hx_meas i).mono (ℱ.le i) le_rfl
  have hB_i := (hB_meas i).mono (ℱ.le i) le_rfl
  have hK_i := (measurable_sketchExpectedMarginalOp μ_S τ).comp hB_i
  have h1K_i := measurable_mat_sub (measurable_const (a := (1 : Matrix (Fin d) (Fin d) ℝ))) hK_i
  have hgf_i := hf.2.2.2.1.continuous_gradient.measurable.comp hx_i
  have hdx_i := hx_i.sub (measurable_const (a := xStar))
  have h1 := measurable_toEuclideanLin_apply (measurable_mat_sub hK_i
    (measurable_const (a := sketchExpectedMarginalOp μ_S τ (H xStar)))) hdx_i
  have h2 := measurable_toEuclideanLin_apply h1K_i
    (measurable_toEuclideanLin_apply (measurable_const (a := (H xStar)⁻¹))
      (hgf_i.sub (measurable_toEuclideanLin_apply (measurable_const (a := H xStar)) hdx_i)))
  have h3 := measurable_toEuclideanLin_apply h1K_i
    (measurable_toEuclideanLin_apply (measurable_mat_sub (measurable_matrix_inv_fin.comp hB_i)
      (measurable_const (a := (H xStar)⁻¹))) hgf_i)
  rw [show newtonRemainder μ_S τ f H xStar x B i = fun ω ↦
      ((sketchExpectedMarginalOp μ_S τ (B i ω) -
          sketchExpectedMarginalOp μ_S τ (H xStar)).toEuclideanLin (x i ω - xStar) -
        (1 - sketchExpectedMarginalOp μ_S τ (B i ω)).toEuclideanLin ((H xStar)⁻¹.toEuclideanLin
          (gradient f (x i ω) - (H xStar).toEuclideanLin (x i ω - xStar)))) -
        (1 - sketchExpectedMarginalOp μ_S τ (B i ω)).toEuclideanLin
          (((B i ω)⁻¹ - (H xStar)⁻¹).toEuclideanLin (gradient f (x i ω))) from
      funext fun ω ↦ newtonRemainder_def μ_S τ f H xStar x B i ω]
  exact ((h1.sub h2).sub h3).aestronglyMeasurable.aemeasurable

private lemma aemeasurable_errorTermI3 [SFinite μ_S]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (C_φ φ : ℝ)
    (hx_meas : ∀ t, Measurable[ℱ t] (x t)) (hB_meas : ∀ t, Measurable[ℱ t] (B t)) (t : ℕ) :
    AEMeasurable (errorTermI3 μ_S τ f H xStar C_φ φ x B t) P := by
  rw [show errorTermI3 μ_S τ f H xStar C_φ φ x B t = fun ω ↦
      (1 / Real.sqrt (stepSize C_φ φ (t - 1))) • ∑ i ∈ Finset.range t, stepSize C_φ φ i •
        (stepTransProd (stepSize C_φ φ)
          (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
          (newtonRemainder μ_S τ f H xStar x B i ω) from
      funext fun ω ↦ errorTermI3_def μ_S τ f H xStar C_φ φ x B t ω]
  refine AEMeasurable.const_smul (Finset.aemeasurable_fun_sum (Finset.range t) fun i _ ↦ ?_)
    (1 / Real.sqrt (stepSize C_φ φ (t - 1)))
  have hL : Continuous ((stepTransProd (stepSize C_φ φ)
      (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t
      (i + 1)).toEuclideanLin.toContinuousLinearMap) := ContinuousLinearMap.continuous _
  exact (hL.measurable.comp_aemeasurable
    (aemeasurable_newtonRemainder hf hx_meas hB_meas i)).const_smul (stepSize C_φ φ i)

private lemma aemeasurable_errorTermI1 (hx0_m : Measurable[ℱ 0] (x 0)) (t : ℕ) :
    AEMeasurable (errorTermI1 μ_S τ H xStar C_φ φ x t) P := by
  rw [show errorTermI1 μ_S τ H xStar C_φ φ x t = fun ω ↦ (1 / Real.sqrt (stepSize C_φ φ (t - 1))) •
      (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t 0).toEuclideanLin (x 0 ω - xStar) from
      funext fun ω ↦ errorTermI1_def μ_S τ H xStar C_φ φ x t ω]
  have hL : Continuous ((stepTransProd (stepSize C_φ φ)
      (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t 0).toEuclideanLin.toContinuousLinearMap) :=
    ContinuousLinearMap.continuous _
  exact ((hL.measurable.comp ((hx0_m.mono (ℱ.le 0) le_rfl).sub
    (measurable_const (a := xStar)))).const_smul
    (1 / Real.sqrt (stepSize C_φ φ (t - 1)))).aemeasurable

private lemma aemeasurable_errorTermI4
    (hθ_sm : ∀ i, StronglyMeasurable[ℱ (i + 1)] (newtonNoise μ_S τ f x g B S i)) (t : ℕ) :
    AEMeasurable (errorTermI4 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S t) P := by
  rw [show errorTermI4 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S t = fun ω ↦
      (1 / Real.sqrt (stepSize C_φ φ (t - 1))) • ∑ i ∈ Finset.range t, stepSize C_φ φ i •
        (stepTransProd (stepSize C_φ φ)
          (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
          ((noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i)ᶜ.indicator
            (newtonNoise μ_S τ f x g B S i) ω) from
      funext fun ω ↦ errorTermI4_def P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S t ω]
  refine AEMeasurable.const_smul (Finset.aemeasurable_fun_sum (Finset.range t) fun i _ ↦ ?_)
    (1 / Real.sqrt (stepSize C_φ φ (t - 1)))
  have hind_sm := ((hθ_sm i).indicator ((ℱ.mono (Nat.le_succ i)) _
    (measurableSet_noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S i).compl)).mono
    (ℱ.le (i + 1))
  exact ((ContinuousLinearMap.continuous ((stepTransProd (stepSize C_φ φ)
    (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t
    (i + 1)).toEuclideanLin.toContinuousLinearMap)).measurable.comp_aemeasurable
    hind_sm.aemeasurable).const_smul (stepSize C_φ φ i)

private lemma integrable_hessianAvg_sub_sq [IsFiniteMeasure P]
    (hγH : 0 < γ_H) (hγΥ : γ_H ≤ Υ_H) (BStar : Matrix (Fin d) (Fin d) ℝ)
    (hB_meas : ∀ t, Measurable[ℱ t] (B t))
    (hB_bd : ∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω ∧ B t ω ≤ Υ_H • 1) (i : ℕ) :
    Integrable (fun ω ↦ ‖B i ω - BStar‖ ^ 2) P := by
  have hsm : StronglyMeasurable[m0] (fun ω ↦ B i ω - BStar) :=
    (measurable_mat_sub ((hB_meas i).mono (ℱ.le i) le_rfl)
      (measurable_const (a := BStar))).stronglyMeasurable
  refine (integrable_const ((Υ_H + ‖BStar‖) ^ 2)).mono'
    (hsm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hBt := norm_le_of_smul_bounds hγH hγΥ (hB_bd i ω).2.1 (hB_bd i ω).2.2
  exact (sq_le_sq₀ (norm_nonneg _) (by have := hγH.trans_le hγΥ; positivity)).mpr
    ((norm_sub_le _ _).trans (add_le_add hBt le_rfl))

private lemma localized_newtonRemainder_integral_le {C_δ C_u C_B : ℝ}
    (hCδ_pos : 0 < C_δ) (hB_bd' : ∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω)
    (hZ_ae : ∀ t, ∀ᵐ ω ∂P, γ_S • 1 ≤ expectedSketchProj μ_S (B t ω) id)
    (hKt_half : ∀ t, ∀ᵐ ω ∂P, ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2)
    (hδ_bd : ∀ (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
      (t : ℕ) (ω : Ω), (B t ω).IsSymm → γ_H • 1 ≤ B t ω →
      γ_S • 1 ≤ expectedSketchProj μ_S (B t ω) id →
      ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2 →
      ‖newtonRemainder μ_S τ f H xStar x B t ω‖ ≤
        C_δ * ‖x t ω - xStar‖ ^ 2 + C_δ * ‖B t ω - H xStar‖ * ‖x t ω - xStar‖)
    (hδ_aem : ∀ i, AEMeasurable (newtonRemainder μ_S τ f H xStar x B i) P)
    (hx_2 : ∀ i, Integrable (fun ω ↦ ‖x i ω - xStar‖ ^ 2) P)
    (hB2_int : ∀ i, Integrable (fun ω ↦ ‖B i ω - H xStar‖ ^ 2) P)
    {E : ℕ → Set Ω} (hE_m0 : ∀ t, MeasurableSet (E t))
    (hrates : ∀ t,
      ∫ ω, (E t).indicator (fun ω' ↦ ‖x t ω' - xStar‖ ^ 2) ω ∂P ≤ C_u * stepSize C_φ φ t ∧
      ∫ ω, (E t).indicator (fun ω' ↦ ‖B t ω' - H xStar‖ ^ 2) ω ∂P ≤ C_B * stepSize C_φ φ t)
    (i : ℕ) :
    Integrable (fun ω ↦ (E i).indicator (fun ω' ↦ ‖newtonRemainder μ_S τ f H xStar x B i ω'‖) ω)
        P ∧
      ∫ ω, (E i).indicator (fun ω' ↦ ‖newtonRemainder μ_S τ f H xStar x B i ω'‖) ω ∂P ≤
        C_δ * (3 / 2 * C_u + 1 / 2 * C_B) * stepSize C_φ φ i := by
  have hpt : ∀ᵐ ω ∂P, (E i).indicator (fun ω' ↦ ‖newtonRemainder μ_S τ f H xStar x B i ω'‖) ω ≤
      C_δ * (E i).indicator (fun ω' ↦ ‖x i ω' - xStar‖ ^ 2) ω +
      (C_δ / 2) * ((E i).indicator (fun ω' ↦ ‖B i ω' - H xStar‖ ^ 2) ω +
        (E i).indicator (fun ω' ↦ ‖x i ω' - xStar‖ ^ 2) ω) := by
    filter_upwards [hZ_ae i, hKt_half i] with ω hZl hKw
    by_cases hω : ω ∈ E i
    · simp only [Set.indicator_of_mem hω]
      have h1 := hδ_bd x B i ω (hB_bd' i ω).1 (hB_bd' i ω).2 hZl hKw
      nlinarith [sq_nonneg (‖B i ω - H xStar‖ - ‖x i ω - xStar‖)]
    · simp [hω]
  have hx_i := (hx_2 i).indicator (hE_m0 i)
  have hB_i := (hB2_int i).indicator (hE_m0 i)
  have hrhs_int : Integrable (fun ω ↦ C_δ * (E i).indicator (fun ω' ↦ ‖x i ω' - xStar‖ ^ 2) ω +
      (C_δ / 2) * ((E i).indicator (fun ω' ↦ ‖B i ω' - H xStar‖ ^ 2) ω +
        (E i).indicator (fun ω' ↦ ‖x i ω' - xStar‖ ^ 2) ω)) P :=
    (hx_i.const_mul C_δ).add ((hB_i.add hx_i).const_mul (C_δ / 2))
  have hδ_loc_int : Integrable (fun ω ↦
      (E i).indicator (fun ω' ↦ ‖newtonRemainder μ_S τ f H xStar x B i ω'‖) ω) P :=
    hrhs_int.mono' (((hδ_aem i).aestronglyMeasurable.norm).indicator (hE_m0 i))
      (hpt.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]; exact hω)
  refine ⟨hδ_loc_int, ?_⟩
  have hint := integral_mono_ae hδ_loc_int hrhs_int hpt
  rw [integral_add (by exact hx_i.const_mul C_δ) (by exact (hB_i.add hx_i).const_mul (C_δ / 2)),
    integral_const_mul, integral_const_mul, integral_add (by exact hB_i) (by exact hx_i)] at hint
  linarith [hrates i, mul_le_mul_of_nonneg_left (hrates i).1 hCδ_pos.le,
    mul_le_mul_of_nonneg_left (add_le_add (hrates i).2 (hrates i).1)
      (div_nonneg hCδ_pos.le zero_le_two)]

private lemma localized_Srem_integrable (hCφ : 0 < C_φ)
    (hδ_aem : ∀ i, AEMeasurable (newtonRemainder μ_S τ f H xStar x B i) P)
    {E : ℕ → Set Ω} (hE_m0 : ∀ t, MeasurableSet (E t)) (hE_mono : ∀ {a b : ℕ}, a ≤ b → E b ⊆ E a)
    (hδ_loc_int : ∀ i, Integrable (fun ω ↦
      (E i).indicator (fun ω' ↦ ‖newtonRemainder μ_S τ f H xStar x B i ω'‖) ω) P) (t : ℕ) :
    Integrable (fun ω ↦ (E t).indicator (fun ω' ↦
      ‖∑ i ∈ Finset.range t, stepSize C_φ φ i • (stepTransProd (stepSize C_φ φ)
        (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) t (i + 1)).toEuclideanLin
          (newtonRemainder μ_S τ f H xStar x B i ω')‖) ω) P := by
  set R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  have hdom_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range t,
      (stepSize C_φ φ i * ‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖) *
        (E i).indicator (fun ω' ↦ ‖newtonRemainder μ_S τ f H xStar x B i ω'‖) ω) P :=
    integrable_finsetSum _ fun i _ ↦ (hδ_loc_int i).const_mul _
  have hS_aem : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.range t, stepSize C_φ φ i •
      (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin
        (newtonRemainder μ_S τ f H xStar x B i ω)) P :=
    (Finset.aemeasurable_fun_sum (Finset.range t) fun i _ ↦
      ((ContinuousLinearMap.continuous ((stepTransProd (stepSize C_φ φ) R t
        (i + 1)).toEuclideanLin.toContinuousLinearMap)).measurable.comp_aemeasurable
        (hδ_aem i)).const_smul (stepSize C_φ φ i)).aestronglyMeasurable
  refine hdom_int.mono' (hS_aem.norm.indicator (hE_m0 t)) (Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ E t
  · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hs_nn := stepSize_nonneg (φ := φ) hCφ.le i
    rw [Set.indicator_of_mem (hE_mono (Nat.le_of_lt (Finset.mem_range.mp hi)) hω), norm_smul,
      Real.norm_of_nonneg hs_nn]
    exact (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec
      (stepTransProd (stepSize C_φ φ) R t (i + 1)) (newtonRemainder μ_S τ f H xStar x B i ω))
      hs_nn).trans_eq (mul_assoc _ _ _).symm
  · rw [Set.indicator_of_notMem hω, norm_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (stepSize_nonneg hCφ.le i)
      (norm_nonneg _)) (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω)

private lemma tendsto_sqrt_stepSize_pred_div_sqrt_stepSize {C_φ φ : ℝ} (hCφ : 0 < C_φ) :
    Tendsto (fun t : ℕ ↦
      Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t)) atTop (𝓝 1) := by
  have h2 : Tendsto (fun t ↦ stepSize C_φ φ (t - 1) / stepSize C_φ φ t) atTop (𝓝 1) :=
    ((stepSize_ratio_tendsto_one (φ := φ) hCφ.ne').comp (tendsto_sub_atTop_nat 1)).congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht; simp [Nat.sub_add_cancel ht])
  have hsq := Real.continuous_sqrt.tendsto 1 |>.comp h2; rw [Real.sqrt_one] at hsq
  exact hsq.congr' (Eventually.of_forall fun t ↦ Real.sqrt_div (stepSize_nonneg hCφ.le _) _)

private lemma tendsto_sqrt_stepSize_ratio_sub_one_div_stepSize
    {C_φ φ : ℝ} (hCφ : 0 < C_φ) (hφ2 : φ ≤ 1) :
    Tendsto (fun t : ℕ ↦
      (Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t) - 1) /
        stepSize C_φ φ t) atTop (𝓝 (lyapunovZeta C_φ φ)) := by
  have hlin_sqrt : Tendsto (fun t : ℕ ↦
      (t : ℝ) * (Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t) - 1))
      atTop (𝓝 (φ / 2)) := by
    have hnum : Tendsto (fun t : ℕ ↦ -(t : ℝ) * (1 - stepSize C_φ φ (t - 1) / stepSize C_φ φ t))
        atTop (𝓝 φ) := by
      simpa only [neg_neg] using
        (tendsto_nat_mul_one_sub_stepSize_ratio (φ := φ) hCφ.ne').neg.congr fun t ↦ by ring
    have hden : Tendsto (fun t : ℕ ↦
        Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t) + 1) atTop (𝓝 2) := by
      simpa [one_add_one_eq_two] using
        (tendsto_sqrt_stepSize_pred_div_sqrt_stepSize (φ := φ) hCφ).add_const (1 : ℝ)
    refine (hnum.div hden two_ne_zero).congr' (Eventually.of_forall fun t ↦ ?_)
    have ha1 := stepSize_pos (φ := φ) hCφ (t - 1); have ha2 := stepSize_pos (φ := φ) hCφ t
    set s := Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t)
    have hs_sq : s ^ 2 = stepSize C_φ φ (t - 1) / stepSize C_φ φ t := by
      rw [div_pow, Real.sq_sqrt ha1.le, Real.sq_sqrt ha2.le]
    have hd : s + 1 ≠ 0 := by positivity
    dsimp only [Pi.div_apply]; rw [← hs_sq, div_eq_iff hd]; ring
  rcases eq_or_lt_of_le hφ2 with rfl | hφ_lt
  · rw [lyapunovZeta_one]
    have hinv : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) / (C_φ * (t : ℝ))) atTop (𝓝 (1 / C_φ)) := by
      have h1 := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_add
        (1 : ℝ)).div_const C_φ
      rw [add_zero] at h1
      refine h1.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      dsimp only [Function.comp_def]; field_simp [(by exact_mod_cast ht : (0 : ℝ) < t).ne', hCφ.ne']
    have hmul := hlin_sqrt.mul hinv
    rw [show (1 / 2 : ℝ) * (1 / C_φ) = 1 / (2 * C_φ) by ring] at hmul
    refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    rw [show stepSize C_φ 1 t = C_φ / ((t : ℝ) + 1) by rw [stepSize_def, Real.rpow_one]]
    field_simp [(by exact_mod_cast ht : (0 : ℝ) < t).ne', hCφ.ne']
  · rw [lyapunovZeta_of_ne_one (ne_of_lt hφ_lt)]
    have hhm := hlin_sqrt.mul (tendsto_inv_atTop_zero.comp (tendsto_mul_stepSize_atTop hCφ hφ_lt))
    rw [mul_zero] at hhm; refine hhm.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    dsimp only [Function.comp_def]
    field_simp [(by exact_mod_cast ht : (0 : ℝ) < t).ne', (stepSize_pos (φ := φ) hCφ t).ne']

private lemma tendsto_f_seq_zero_of_stepSize_div_sqrt_rec
    {e_seq : ℕ → ℝ} (he_nn : ∀ t, 0 ≤ e_seq t) {C_φ φ lam_m K_e : ℝ}
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1) (hlam_pos : 0 < lam_m) (hKe_nn : 0 ≤ K_e)
    (hC_harm : φ = 1 → 1 / (2 * lam_m) < C_φ) {t_step : ℕ}
    (he_rec : ∀ t ≥ t_step, e_seq (t + 1) ≤ (1 - lam_m * stepSize C_φ φ t) * e_seq t +
      K_e * (stepSize C_φ φ t) ^ 2) :
    Tendsto (fun t ↦ e_seq t / Real.sqrt (stepSize C_φ φ (t - 1))) atTop (𝓝 0) := by
  let f_seq : ℕ → ℝ := fun t ↦ e_seq t / Real.sqrt (stepSize C_φ φ (t - 1))
  have hf_nn : ∀ t, 0 ≤ f_seq t := fun t ↦ div_nonneg (he_nn t) (Real.sqrt_nonneg _)
  have hratio_sqrt := tendsto_sqrt_stepSize_pred_div_sqrt_stepSize (φ := φ) hCφ
  have hcontract_lim := tendsto_sqrt_stepSize_ratio_sub_one_div_stepSize hCφ hφ2
  set c_e : ℝ := (lam_m - lyapunovZeta C_φ φ) / 2
  have hce_pos : 0 < c_e := by
    dsimp only [c_e]; refine half_pos (sub_pos.mpr ?_); by_cases hφ : φ = 1
    · subst hφ; rw [lyapunovZeta_one, div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (by positivity)).mp (hC_harm rfl)]
    · rwa [lyapunovZeta_of_ne_one hφ]
  have hcoef_lim : Tendsto (fun t ↦
      lam_m * (Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t)) -
        (Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t) - 1) /
          stepSize C_φ φ t) atTop (𝓝 (lam_m - lyapunovZeta C_φ φ)) := by
    simpa only [mul_one] using (hratio_sqrt.const_mul lam_m).sub hcontract_lim
  obtain ⟨t_f, htf⟩ := ((eventually_ge_atTop (max t_step 1)).and (hcoef_lim.eventually
    (lt_mem_nhds (by dsimp [c_e] at hce_pos ⊢; linarith :
      c_e < lam_m - lyapunovZeta C_φ φ)))).exists_forall_of_atTop
  have hf_rec : ∀ t ≥ t_f, f_seq (t + 1) ≤ (1 - c_e * stepSize C_φ φ t) * f_seq t +
      (2 * K_e) * (stepSize C_φ φ t) ^ ((1 / 2 : ℝ) + 1) := fun t ht ↦ by
    obtain ⟨ht_ge, hc_gt⟩ := htf t ht
    have ha_pos := stepSize_pos (φ := φ) hCφ t; have hapred_pos := stepSize_pos (φ := φ) hCφ (t - 1)
    have hst := Real.sqrt_pos.mpr ha_pos; have hsp := Real.sqrt_pos.mpr hapred_pos
    have hdiv := div_le_div_of_nonneg_right (he_rec t ((le_max_left t_step 1).trans ht_ge)) hst.le
    dsimp only [f_seq]; rw [Nat.add_sub_cancel]; rw [add_div] at hdiv
    have hterm1 : (1 - lam_m * stepSize C_φ φ t) * e_seq t / Real.sqrt (stepSize C_φ φ t) =
        ((1 - lam_m * stepSize C_φ φ t) *
          (Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t))) *
            (e_seq t / Real.sqrt (stepSize C_φ φ (t - 1))) := by field_simp [hst.ne', hsp.ne']
    have hfactor : (1 - lam_m * stepSize C_φ φ t) *
        (Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t)) ≤
        1 - c_e * stepSize C_φ φ t := by
      set s := Real.sqrt (stepSize C_φ φ (t - 1)) / Real.sqrt (stepSize C_φ φ t)
      rw [show (1 - lam_m * stepSize C_φ φ t) * s = 1 - stepSize C_φ φ t *
        (lam_m * s - (s - 1) / stepSize C_φ φ t) by field_simp [ha_pos.ne']; ring]
      nlinarith [hc_gt, ha_pos]
    have hterm2 : K_e * (stepSize C_φ φ t) ^ 2 / Real.sqrt (stepSize C_φ φ t) ≤
        (2 * K_e) * (stepSize C_φ φ t) ^ ((1 / 2 : ℝ) + 1) := by
      rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub ha_pos,
        show (2 : ℝ) - 1 / 2 = (1 / 2 : ℝ) + 1 by norm_num]
      nlinarith [Real.rpow_nonneg ha_pos.le ((1 / 2 : ℝ) + 1)]
    rw [hterm1] at hdiv
    exact hdiv.trans (add_le_add (mul_le_mul_of_nonneg_right hfactor (div_nonneg (he_nn t) hsp.le))
      hterm2)
  have hfinish : ∀ (M_f p : ℝ), 0 < p → (∀ t, f_seq t ≤ M_f * (stepSize C_φ φ t) ^ p) →
      Tendsto f_seq atTop (𝓝 0) := fun M_f p hp hMf ↦ by
    have hr := (Real.continuous_rpow_const hp.le).tendsto 0; rw [Real.zero_rpow hp.ne'] at hr
    exact squeeze_zero hf_nn hMf (by simpa only [Function.comp_def, mul_zero] using
      (hr.comp (stepSize_tendsto_zero (C_φ := C_φ) (φ := φ) (by linarith))).const_mul M_f)
  rcases eq_or_lt_of_le hφ2 with rfl | hφ_lt
  · set p : ℝ := min (1 / 2 : ℝ) ((c_e * C_φ) / 2)
    have hp_pos : 0 < p := lt_min (by norm_num) (by positivity)
    obtain ⟨N₁, hN₁⟩ := ((stepSize_tendsto_zero (C_φ := C_φ) (φ := 1) one_pos).eventually
      (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
    have hf_rec1 : ∀ t ≥ max t_f N₁, f_seq (t + 1) ≤ (1 - c_e * stepSize C_φ 1 t) * f_seq t +
        (2 * K_e) * (stepSize C_φ 1 t) ^ (p + 1) := fun t ht ↦
      (hf_rec t ((le_max_left t_f N₁).trans ht)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (stepSize_pos hCφ t)
          (hN₁ t ((le_max_right t_f N₁).trans ht)).le
          (by linarith [min_le_left (1 / 2 : ℝ) ((c_e * C_φ) / 2)])) (by positivity)))
    obtain ⟨M_f, _, hMf⟩ := exists_bound_stepSize_one_pow_of_rec hf_nn hCφ hp_pos
      ((min_le_right _ _).trans_lt (half_lt_self (mul_pos hce_pos hCφ)))
      (K := 2 * K_e) (by positivity) hf_rec1
    exact hfinish M_f p hp_pos hMf
  · obtain ⟨M_f, _, hMf⟩ := exists_bound_stepSize_pow_of_rec hf_nn hCφ (by linarith) hφ_lt
      hce_pos (K := 2 * K_e) (p := 1 / 2) (by positivity) hf_rec
    exact hfinish M_f (1 / 2) (by norm_num) hMf

/-- **Appendix B.6 Claim (c) (`appendix.tex:991, 1178–1237`)**:
$\mathcal{I}_{3,t} \xrightarrow{p} 0$ as $t \to \infty$, i.e., for every `δ > 0`,
`P.real {ω | δ ≤ ‖errorTermI3 ... t ω‖} → 0`. -/
theorem tendsto_measureReal_errorTermI3_zero [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 < q_g)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 2 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hC_harm : φ = 1 → 1 / (2 * limitingResidualMinEig μ_S τ (H xStar)) < C_φ)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun t ↦ P.real {ω | δ ≤ ‖errorTermI3 μ_S τ f H xStar C_φ φ x B t ω‖})
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ_S := hSketch.1; have hf := hModel.2.1.1
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hγS := hSketch.2.1; have hΥS := hSketch.2.2.1
  obtain ⟨hx_meas, hH_meas, hB_meas, hB_bd, hH_unb, _, hx_2, ⟨_, _, hGrad2⟩, hInt0⟩ :=
    trajectory_properties hModel hxStar hGrad hq_g.le hSketch htraj hB₀s hB₀ hx0
  have hx_ae := (tendsto_iterate_ae_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hModel.hessianEst_bounds hCφ hφ1 hφ2 hInt0 hτ hτ_cond).2
  have hB_ae := (tendsto_hessianAvg_and_sketchOps_ae hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hModel.hessianEst_bounds hH_unb hCφ hφ1 hφ2 hInt0 hτ hτ_cond).1
  have hZstar_lo : γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id :=
    expectedSketchProj_lo_of_ae_tendsto hSketch hγH (hf.2.2.2.1.2 xStar).2
      (hf.2.2.2.2.1 xStar).1 (fun t ω ↦ ⟨(hB_bd t ω).1, (hB_bd t ω).2.1⟩) hB_ae
  obtain ⟨_, hR_symm, hlam_half, hlam_le, hR_lo, hR_hi⟩ :=
    resOp_bounds hf hxStar hGrad hq_g.le hSketch htraj hB₀s hB₀ hH_meas
      hModel.hessianEst_bounds hH_unb hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨r₀, hr₀_pos, hloc_rates⟩ := exists_localized_l2_iterate_and_hessian_rates hf hxStar
    hGrad hq_g hHess hSketch htraj hB₀s hB₀ hModel.hessianEst_bounds hCφ hφ1 hφ2
    hC_harm hx0 hτ hτ_cond
  obtain ⟨C_δ, hCδ_pos, hδ_bd⟩ := norm_newtonRemainder_le (Ω := Ω) hf hxStar hγS hΥS
    (by simpa only [Real.rpow_one] using hSketch.2.2.2.2.1)
    (by simpa only [Real.rpow_one] using hSketch.2.2.2.2.2.1) hZstar_lo τ
  have hKt_half : ∀ t, ∀ᵐ ω ∂P, ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2 := fun t ↦ by
    filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2, hτ_cond t] with ω hZl hτw
    refine (norm_sketchExpectedMarginalOp_le_of_tau_cond (hB_bd t ω).1 hγS hγH hΥH hZl hτ
      hτw).trans ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hf.2.1]
  set R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  set lam_m := limitingResidualMinEig μ_S τ (H xStar)
  have hδ_aem : ∀ i, AEMeasurable (newtonRemainder μ_S τ f H xStar x B i) P :=
    aemeasurable_newtonRemainder hf hx_meas hB_meas
  refine tendsto_measureReal_norm_ge_zero_of_localized_L1
    (aemeasurable_errorTermI3 (μ_S := μ_S) hf C_φ φ hx_meas hB_meas) fun η hη ↦ ?_
  set r : ℝ := r₀ / 2; have hr_mem : r ∈ Set.Ioo 0 r₀ := ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩
  obtain ⟨k, hk_tail⟩ := exists_localizeStopTime_tail_le
    (fun s ↦ ((hx_meas s).mono (ℱ.le s) le_rfl).aemeasurable)
    (fun s ↦ ((hB_meas s).mono (ℱ.le s) le_rfl).aemeasurable) hx_ae hB_ae hr_mem.1 (by linarith)
  obtain ⟨C_u, _, C_B, _, hrates⟩ := hloc_rates r hr_mem k
  let E : ℕ → Set Ω := fun t ↦ {ω | (t : ℕ∞) < localizeStopTime x B xStar (H xStar) k r ω}
  have hE_m0 : ∀ t, MeasurableSet (E t) := fun t ↦ (ℱ.le t) _
    (measurableSet_lt_localizeStopTime hx_meas hB_meas xStar (H xStar) k r t)
  have hB2_int := integrable_hessianAvg_sub_sq (P := P) hγH hf.2.1.le (H xStar) hB_meas hB_bd
  have hδ_props := fun i ↦ localized_newtonRemainder_integral_le hCδ_pos
    (fun t ω ↦ ⟨(hB_bd t ω).1, (hB_bd t ω).2.1⟩) (fun t ↦ (hSketch.2.2.2.2.2.2 t).2.2.2.2)
    hKt_half hδ_bd hδ_aem hx_2 hB2_int hE_m0 hrates i
  let S_rem : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ ∑ i ∈ Finset.range t,
    stepSize C_φ φ i • (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin
      (newtonRemainder μ_S τ f H xStar x B i ω)
  let e_seq : ℕ → ℝ := fun t ↦ ∫ ω, (E t).indicator (fun ω' ↦ ‖S_rem t ω'‖) ω ∂P
  have hS_loc_int := fun t ↦ localized_Srem_integrable (φ := φ) hCφ hδ_aem hE_m0
    (fun h ↦ lt_localizeStopTime_mono h) (fun i ↦ (hδ_props i).1) t
  obtain ⟨t_step, ht_step⟩ :=
    (((stepSize_tendsto_zero (C_φ := C_φ) (φ := φ) (by linarith)).mul_const (3 / 2 : ℝ)).eventually
      (gt_mem_nhds (by rw [zero_mul]; exact zero_lt_one))).exists_forall_of_atTop
  have he_nn : ∀ t, 0 ≤ e_seq t := fun t ↦
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω
  set K_e : ℝ := C_δ * (3 / 2 * C_u + 1 / 2 * C_B)
  have he_rec : ∀ t ≥ t_step, e_seq (t + 1) ≤ (1 - lam_m * stepSize C_φ φ t) * e_seq t +
      K_e * (stepSize C_φ φ t) ^ 2 := fun t ht ↦ by
    have h1R_le := norm_one_sub_smul_le hR_symm hR_lo hR_hi hlam_le (stepSize_nonneg hCφ.le t)
      (ht_step t ht).le
    have hpt : ∀ ω, (E (t + 1)).indicator (fun ω' ↦ ‖S_rem (t + 1) ω'‖) ω ≤
        (1 - lam_m * stepSize C_φ φ t) * (E t).indicator (fun ω' ↦ ‖S_rem t ω'‖) ω +
        stepSize C_φ φ t * (E t).indicator
          (fun ω' ↦ ‖newtonRemainder μ_S τ f H xStar x B t ω'‖) ω := fun ω ↦ by
      refine (Set.indicator_le_indicator_of_subset
        (show E (t + 1) ⊆ E t from lt_localizeStopTime_mono (Nat.le_succ t))
        (fun _ ↦ norm_nonneg _) ω).trans ?_
      by_cases hω : ω ∈ E t
      · simp only [Set.indicator_of_mem hω]
        have hprev : ∑ i ∈ Finset.range t, stepSize C_φ φ i •
            (stepTransProd (stepSize C_φ φ) R (t + 1) (i + 1)).toEuclideanLin
              (newtonRemainder μ_S τ f H xStar x B i ω) =
            (1 - stepSize C_φ φ t • R).toEuclideanLin (S_rem t ω) := by
          dsimp only [S_rem]; rw [map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [map_smul, mul_toEuclideanLin_apply, ← stepTransProd_succ_of_le (stepSize C_φ φ) R
            (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
        dsimp only [S_rem]
        rw [Finset.sum_range_succ, stepTransProd_self,
          show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
            (newtonRemainder μ_S τ f H xStar x B t ω) =
            newtonRemainder μ_S τ f H xStar x B t ω by simp, hprev]
        have htri := (norm_add_le ((1 - stepSize C_φ φ t • R).toEuclideanLin (S_rem t ω))
          (stepSize C_φ φ t • newtonRemainder μ_S τ f H xStar x B t ω)).trans (add_le_add
          ((Matrix.l2_opNorm_mulVec (1 - stepSize C_φ φ t • R) (S_rem t ω)).trans
            (mul_le_mul_of_nonneg_right h1R_le (norm_nonneg _))) le_rfl)
        rw [norm_smul, Real.norm_of_nonneg (stepSize_nonneg (φ := φ) hCφ.le t),
          ← mul_comm lam_m (stepSize C_φ φ t)] at htri
        exact htri
      · simp [hω]
    have hint := integral_mono (hS_loc_int (t + 1))
      (((hS_loc_int t).const_mul (1 - lam_m * stepSize C_φ φ t)).add
        ((hδ_props t).1.const_mul (stepSize C_φ φ t))) hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_add ((hS_loc_int t).const_mul _) ((hδ_props t).1.const_mul _),
      integral_const_mul, integral_const_mul] at hint
    exact hint.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hδ_props t).2
      (stepSize_nonneg (φ := φ) hCφ.le t)).trans_eq (by ring)))
  have hf_zero := tendsto_f_seq_zero_of_stepSize_div_sqrt_rec he_nn hCφ hφ1 hφ2 (by linarith)
    (by positivity) hC_harm he_rec
  have heq : ∀ t, (E t).indicator (fun ω ↦ ‖errorTermI3 μ_S τ f H xStar C_φ φ x B t ω‖) =
      fun ω ↦ (1 / Real.sqrt (stepSize C_φ φ (t - 1))) *
        (E t).indicator (fun ω' ↦ ‖S_rem t ω'‖) ω := fun t ↦ by
    ext ω; by_cases hω : ω ∈ E t
    · simp only [Set.indicator_of_mem hω, errorTermI3_def, S_rem, R, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
    · simp only [Set.indicator_of_notMem hω, mul_zero]
  refine ⟨E, Eventually.of_forall fun t ↦ (integrable_indicator_iff (hE_m0 t)).mp
      (by rw [heq]; exact (hS_loc_int t).const_mul _),
    Eventually.of_forall fun t ↦ by
      rw [compl_lt_localizeStopTime_eq] at *; exact (hk_tail t).trans (half_le_self hη.le),
    hf_zero.congr fun t ↦ by
      rw [← integral_indicator (hE_m0 t), heq, integral_const_mul, one_div_mul_eq_div]⟩

end ClaimC

/-! ### Theorem 4.3 (`thm:asymptotic_normality`) and Proposition 4.4
(`prop:covariance_comparison`) -/

section Theorem43AndProp44

/-- **Theorem 4.3 (`\label{thm:asymptotic_normality}`, `main.tex:457–467`)**:
under the local convergence assumptions (`q_g > 2`, `q_H = 2`, `q_S = 1`, `τ ≥ 2` with
`hτ_cond`, `φ ∈ (1/2, 1]`, and `C_φ > 1 / (2 λ_min(I - K⋆))` when `φ = 1`) and
`IsSampleRealizationModel`, the rescaled online Newton error satisfies
`φ_t^{-1/2} (x_t - x^\star) \xrightarrow{d} \mathcal{N}(0, \Sigma^\star)`,
where $\Sigma^\star = \text{newtonAsymptoticCov}$ is symmetric positive semidefinite and is the
unique symmetric solution to the continuous Lyapunov equation `\eqref{equ:lyp}`:
`((1 - K^\star) - \zeta I) \Sigma^\star + \Sigma^\star ((1 - K^\star) - \zeta I) = \Gamma^\star`.
-/
theorem asymptotic_normality_onlineNewton
    {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L q_g C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 < q_g)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 2 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hC_harm : φ = 1 → 1 / (2 * limitingResidualMinEig μ_S τ (H xStar)) < C_φ)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    let R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
    let GammaStar := sketchedNoiseCov μ_ξ μ_S τ H F xStar
    let SigmaStar := newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ
    TendstoInDistribution
        (fun t ω ↦ (1 / Real.sqrt (stepSize C_φ φ t)) • (x t ω - xStar)) atTop
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 SigmaStar) ∧
      (SigmaStar.PosSemidef ∧ SigmaStar.IsSymm) ∧
      (R - lyapunovZeta C_φ φ • 1) * SigmaStar + SigmaStar * (R - lyapunovZeta C_φ φ • 1) =
        GammaStar ∧
      (∀ X : Matrix (Fin d) (Fin d) ℝ,
        X.IsSymm ∧ (R - lyapunovZeta C_φ φ • 1) * X + X * (R - lyapunovZeta C_φ φ • 1) =
          GammaStar → X = SigmaStar) := by
  have : IsProbabilityMeasure μ_ξ := hModel.1; have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  obtain ⟨hx_meas, hH_meas, hB_meas, hB_bd, hH_unb, _, _, ⟨_, _, hGrad2⟩, hInt0⟩ :=
    trajectory_properties hModel hxStar hGrad hq_g.le hSketch htraj hB₀s hB₀ hx0
  have hZstar_lo : γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id :=
    expectedSketchProj_xStar_lo_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀
      hH_meas hModel.hessianEst_bounds hH_unb hCφ hφ1 hφ2 hInt0 hτ hτ_cond
  obtain ⟨_, _, _, _, hR_lo, _⟩ := resOp_bounds hf hxStar hGrad hq_g.le hSketch htraj hB₀s hB₀
    hH_meas hModel.hessianEst_bounds hH_unb hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hBstar_unit := (posDef_of_smul_one_le hf.1 (hf.2.2.2.2.1 xStar).1).isUnit
  have hθ_md := isMartingaleDifference_newtonNoise (τ := τ) hf hGrad hSketch hx_meas hB_meas
    hH_meas (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1)
  have hI2 := tendstoInDistribution_errorTermI2 hModel hxStar hGrad hq_g hSketch htraj hB₀s hB₀
    hCφ hφ1 hφ2 hC_harm hx0 hτ hτ_cond
  have hI3 := tendsto_measureReal_errorTermI3_zero hModel hxStar hGrad hq_g hHess hSketch htraj
    hB₀s hB₀ hCφ hφ1 hφ2 hC_harm hx0 hτ hτ_cond
  have hI1_aem : ∀ t, AEMeasurable (errorTermI1 μ_S τ H xStar C_φ φ x t) P :=
    aemeasurable_errorTermI1 htraj.1
  have hI3_aem := aemeasurable_errorTermI3 (P := P) hf (μ_S := μ_S) (τ := τ)
    (xStar := xStar) C_φ φ hx_meas hB_meas
  have hI4_aem : ∀ t, AEMeasurable (errorTermI4 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S t) P :=
    aemeasurable_errorTermI4 fun i ↦ hθ_md.stronglyMeasurable_succ i
  have hsum_d : TendstoInDistribution (fun t ω ↦
      (1 / Real.sqrt (stepSize C_φ φ (t - 1))) • (x t ω - xStar)) atTop
      (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0
        (newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ)) := by
    refine (tendstoInDistribution_add_of_tendsto_measureReal_norm_ge_zero
      (tendstoInDistribution_add_of_tendsto_measureReal_norm_ge_zero
        (tendstoInDistribution_add_of_tendsto_measureReal_norm_ge_zero hI2 hI1_aem
          (tendsto_measureReal_norm_ge_zero_of_ae hI1_aem (tendsto_errorTermI1_ae hModel hxStar
            hGrad hq_g.le hSketch htraj hB₀s hB₀ hCφ hφ1 hφ2 hC_harm hx0 hτ hτ_cond)))
        hI3_aem hI3) hI4_aem (tendsto_measureReal_norm_ge_zero_of_ae hI4_aem
          (tendsto_errorTermI4_ae hModel hxStar hGrad hq_g.le hSketch htraj hB₀s hB₀
            hCφ hφ1 hφ2 hC_harm hx0 hτ hτ_cond))).congr
      (fun t ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [scaled_iterate_error_eq_sum_I1_I4 P ℱ μ_ξ F hBstar_unit htraj t ω]; abel
  have hΓ_psd : (sketchedNoiseCov μ_ξ μ_S τ H F xStar).PosSemidef :=
    posSemidef_sketchedNoiseCov (τ := τ) (hf.2.2.2.1.2 xStar).2 hSketch.2.1 hZstar_lo
      (hModel.memLp_two_grad_xStar hGrad hq_g.le htraj.1)
  have hRζ_pd := posDef_resOp_sub_lyapunovZeta hCφ (by linarith) hR_lo hC_harm
  have hspec := lyapunovCov_spec hRζ_pd hΓ_psd.isHermitian.isSymm
  rw [← newtonAsymptoticCov_def] at hspec
  refine ⟨(tendstoInDistribution_smul_of_tendsto_one hsum_d
    (tendsto_sqrt_stepSize_pred_div_sqrt_stepSize (φ := φ) hCφ)).congr
      (fun t ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl,
    ⟨by rw [newtonAsymptoticCov_def]; exact posSemidef_lyapunovCov hRζ_pd hΓ_psd, hspec.1.1⟩,
    hspec.1.2, hspec.2⟩
  dsimp only; rw [smul_smul]; congr 1
  field_simp [(Real.sqrt_pos.mpr (stepSize_pos (φ := φ) hCφ (t - 1))).ne',
    (Real.sqrt_pos.mpr (stepSize_pos (φ := φ) hCφ t)).ne']

/-- **Proposition 4.4(a), covariance formulas (`\label{prop:covariance_comparison}`,
`main.tex:478`, `appendix.tex:1392`)**:
when the Newton system is solved exactly ($K^\star = \tilde{K}^\star = 0$ a.e.),
$\Gamma^\star = \Omega^\star$, so $\Sigma^\star = \frac{1}{2} \Omega^\star$ for $\varphi \neq 1$
and $\Sigma^\star = \frac{C_\varphi}{2 C_\varphi - 1} \Omega^\star$ for $\varphi = 1$ with
$C_\varphi > 1/2$. -/
theorem proposition_covariance_comparison_exact
    {Ξ : Type*} [MeasurableSpace Ξ] {d s τ : ℕ}
    {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [IsProbabilityMeasure μ_S]
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)} (C_φ φ : ℝ)
    (hK_zero : sketchExpectedMarginalOp μ_S τ (H xStar) = 0)
    (hKtilde_zero : ∀ᵐ S_tuple ∂(Measure.pi fun _ : Fin τ ↦ μ_S),
      sketchMarginalOpOfTuple μ_S τ (H xStar) S_tuple = 0) :
    sketchedNoiseCov μ_ξ μ_S τ H F xStar = avgSgdCov μ_ξ H F xStar ∧
      (φ ≠ 1 → newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ =
        (1 / 2 : ℝ) • avgSgdCov μ_ξ H F xStar) ∧
      (φ = 1 → 1 / 2 < C_φ → newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ =
        (C_φ / (2 * C_φ - 1)) • avgSgdCov μ_ξ H F xStar) := by
  have hΓ_eq : sketchedNoiseCov μ_ξ μ_S τ H F xStar = avgSgdCov μ_ξ H F xStar := by
    rw [sketchedNoiseCov_def, integral_congr_ae (hKtilde_zero.mono fun S_tuple hSt ↦ by
      rw [hSt, sub_zero, transpose_one, Matrix.one_mul, Matrix.mul_one]),
      integral_const, probReal_univ, one_smul]
  exact ⟨hΓ_eq,
    fun hφ ↦ by rw [newtonAsymptoticCov_def, hK_zero, sub_zero, hΓ_eq]
                exact lyapunovCov_exact_newton_subharmonic (avgSgdCov μ_ξ H F xStar) hφ,
    fun hφ hC ↦ by subst hφ; rw [newtonAsymptoticCov_def, hK_zero, sub_zero, hΓ_eq]
                   exact lyapunovCov_exact_newton_harmonic (avgSgdCov μ_ξ H F xStar) hC⟩

/-- **Proposition 4.4(a), optimal harmonic case (`\label{prop:covariance_comparison}`,
`main.tex:479–481`, `appendix.tex:1392–1396`)**:
for exact Newton ($K^\star = \tilde{K}^\star = 0$ a.e.) at $\varphi = C_\varphi = 1$,
$\sqrt{t} \cdot (x_t - x^\star) \xrightarrow{d} \mathcal{N}(0, \Omega^\star)$. -/
theorem asymptotic_normality_exact_newton_harmonic_one
    {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L q_g C_g1 C_g2 C_H1 C_H2 γ_S Υ_S : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 < q_g)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 2 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize 1 1) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H))
    (hK_zero : sketchExpectedMarginalOp μ_S τ (H xStar) = 0)
    (hKtilde_zero : ∀ᵐ S_tuple ∂(Measure.pi fun _ : Fin τ ↦ μ_S),
      sketchMarginalOpOfTuple μ_S τ (H xStar) S_tuple = 0) :
    TendstoInDistribution (fun (t : ℕ) ω ↦ Real.sqrt (t : ℝ) • (x t ω - xStar)) atTop
      (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 (avgSgdCov μ_ξ H F xStar)) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  obtain ⟨_, hH_meas, _, _, hH_unb, _, _, _, _⟩ :=
    trajectory_properties hModel hxStar hGrad hq_g.le hSketch htraj hB₀s hB₀ hx0
  obtain ⟨_, _, hlam_half, _, _, _⟩ := resOp_bounds hModel.2.1.1 hxStar hGrad hq_g.le hSketch htraj
    hB₀s hB₀ hH_meas hModel.hessianEst_bounds hH_unb one_pos (by norm_num) le_rfl hx0
    hτ hτ_cond
  have hbase := (asymptotic_normality_onlineNewton hModel hxStar hGrad hq_g hHess hSketch htraj
    hB₀s hB₀ one_pos (by norm_num) le_rfl
    (fun _ ↦ (div_lt_one (by linarith)).mpr (by linarith)) hx0 hτ hτ_cond).1
  have hcov := (proposition_covariance_comparison_exact (Ξ := Ξ) (μ_ξ := μ_ξ) (F := F) 1 1
    hK_zero hKtilde_zero).2.2 rfl (by norm_num)
  norm_num at hcov; rw [hcov] at hbase
  have h2 : Tendsto (fun t : ℕ ↦ (t : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 1) :=
    (by simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_add
      (1 : ℝ)).inv₀ (by norm_num) : Tendsto (fun t : ℕ ↦ (1 : ℝ) / (1 + (t : ℝ)⁻¹)) atTop
      (𝓝 1)).congr' (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
                        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
                        field_simp [ht_pos.ne'])
  have hsq := (Real.continuous_sqrt.tendsto 1).comp h2; rw [Real.sqrt_one] at hsq
  have hratio : Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ) / Real.sqrt ((t : ℝ) + 1)) atTop (𝓝 1) :=
    hsq.congr' (Eventually.of_forall fun t ↦ Real.sqrt_div (Nat.cast_nonneg t) ((t : ℝ) + 1))
  refine (tendstoInDistribution_smul_of_tendsto_one hbase hratio).congr
    (fun t ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  rw [smul_smul, show 1 / Real.sqrt (stepSize 1 1 t) = Real.sqrt ((t : ℝ) + 1) by
      rw [stepSize_def, Real.rpow_one, one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div,
        inv_inv], div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- **Unaccelerated sketching product**
$\tilde{\mathcal{C}}^\star = \prod_{j=0}^{\tau-1}
(I - B^\star S_j (S_j^\top (B^\star)^2 S_j)^\dagger S_j^\top B^\star)$ (`main.tex:487`). -/
noncomputable def unaccelSketchProd {d s : ℕ} (τ : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
    (S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  sketchComplProd (fun j ↦ if h : j < τ then sketchProj B (S_tuple ⟨j, h⟩) else 0) τ

/-- Definitional expansion of `unaccelSketchProd`. -/
theorem unaccelSketchProd_def {d s : ℕ} (τ : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
    (S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ) :
    unaccelSketchProd τ B S_tuple =
      sketchComplProd (fun j ↦ if h : j < τ then sketchProj B (S_tuple ⟨j, h⟩) else 0) τ := by rfl

/-- **Expected unaccelerated sketching product**
$\mathcal{C}^\star = \mathbb{E}[\tilde{\mathcal{C}}^\star]$ (`main.tex:486`). -/
noncomputable def unaccelExpectedSketchProd {d s : ℕ}
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∫ S_tuple, unaccelSketchProd τ B S_tuple ∂(Measure.pi fun _ : Fin τ ↦ μ_S)

/-- Definitional expansion of `unaccelExpectedSketchProd`. -/
theorem unaccelExpectedSketchProd_def {d s : ℕ}
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) :
    unaccelExpectedSketchProd μ_S τ B =
      ∫ S_tuple, unaccelSketchProd τ B S_tuple ∂(Measure.pi fun _ : Fin τ ↦ μ_S) := by rfl

/-- **Unaccelerated sketching noise covariance**
$\mathcal{G}^\star = \mathbb{E}[(I - \tilde{\mathcal{C}}^\star) \Omega^\star
(I - \tilde{\mathcal{C}}^\star)^\top]$ (`main.tex:486`). -/
noncomputable def unaccelNoiseCov {Ξ : Type*} [MeasurableSpace Ξ] {d s : ℕ}
    (μ_ξ : Measure Ξ) (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∫ S_tuple, (1 - unaccelSketchProd τ (H xStar) S_tuple) * avgSgdCov μ_ξ H F xStar *
    (1 - unaccelSketchProd τ (H xStar) S_tuple)ᵀ ∂(Measure.pi fun _ : Fin τ ↦ μ_S)

/-- Definitional expansion of `unaccelNoiseCov`. -/
theorem unaccelNoiseCov_def {Ξ : Type*} [MeasurableSpace Ξ] {d s : ℕ}
    (μ_ξ : Measure Ξ) (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    unaccelNoiseCov μ_ξ μ_S τ H F xStar =
      ∫ S_tuple, (1 - unaccelSketchProd τ (H xStar) S_tuple) * avgSgdCov μ_ξ H F xStar *
        (1 - unaccelSketchProd τ (H xStar) S_tuple)ᵀ ∂(Measure.pi fun _ : Fin τ ↦ μ_S) := by rfl

/-- **Proposition 4.4(b) (`\label{prop:covariance_comparison}`, `main.tex:482–488`,
`appendix.tex:1398–1402`)**:
when $\gamma^\star = 1$, $K^\star = \mathcal{C}^\star = (I - Z^\star)^\tau$,
$\Gamma^\star = \mathcal{G}^\star$, and $\Sigma^\star$ is the unique symmetric solution to the
unaccelerated Lyapunov equation `\eqref{equ:unacc:cov}`:
`((I - \mathcal{C}^\star) - \zeta I) \Sigma^\star + \Sigma^\star ((I - \mathcal{C}^\star) -
\zeta I) = \mathcal{G}^\star`. -/
theorem proposition_covariance_comparison_unaccelerated
    {Ξ : Type*} [MeasurableSpace Ξ] {d s τ : ℕ}
    {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [IsProbabilityMeasure μ_S]
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {γ_S C_φ φ : ℝ} (hBs : (H xStar).IsSymm) (hγS : 0 < γ_S)
    (hZstar_lo : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id)
    (hL2 : MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ)
    (hRζ_pd : ((1 - sketchExpectedMarginalOp μ_S τ (H xStar)) -
      lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef)
    (hγ_one : sketchParamGamma μ_S (H xStar) = 1) :
    let C_star := unaccelExpectedSketchProd μ_S τ (H xStar)
    let G_star := unaccelNoiseCov μ_ξ μ_S τ H F xStar
    let SigmaStar := newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ
    (sketchExpectedMarginalOp μ_S τ (H xStar) = C_star ∧
        C_star = (1 - expectedSketchProj μ_S (H xStar) id) ^ τ) ∧
      sketchedNoiseCov μ_ξ μ_S τ H F xStar = G_star ∧
      SigmaStar = lyapunovCov (1 - C_star) G_star C_φ φ ∧
      (SigmaStar.IsSymm ∧
        ((1 - C_star) - lyapunovZeta C_φ φ • 1) * SigmaStar +
          SigmaStar * ((1 - C_star) - lyapunovZeta C_φ φ • 1) = G_star) ∧
      (∀ X : Matrix (Fin d) (Fin d) ℝ,
        X.IsSymm ∧ ((1 - C_star) - lyapunovZeta C_φ φ • 1) * X +
          X * ((1 - C_star) - lyapunovZeta C_φ φ • 1) = G_star → X = SigmaStar) := by
  have hKtilde_eq : ∀ S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ,
      sketchMarginalOpOfTuple μ_S τ (H xStar) S_tuple = unaccelSketchProd τ (H xStar) S_tuple :=
    fun S_tuple ↦ by
      rw [show sketchMarginalOpOfTuple μ_S τ (H xStar) S_tuple =
          sketchMarginalOp (sketchParamAlpha μ_S (H xStar)) (sketchParamBeta μ_S (H xStar))
            (sketchParamGamma μ_S (H xStar))
            (fun j ↦ if h : j < τ then sketchProj (H xStar) (S_tuple ⟨j, h⟩) else 0) τ from rfl,
        hγ_one, sketchMarginalOp_gamma_one, unaccelSketchProd_def]
  have hK_eq : sketchExpectedMarginalOp μ_S τ (H xStar) =
      unaccelExpectedSketchProd μ_S τ (H xStar) := by
    rw [← integral_sketchMarginalOpOfTuple_pi hBs τ, unaccelExpectedSketchProd_def]
    simp_rw [hKtilde_eq]
  have hK_pow : unaccelExpectedSketchProd μ_S τ (H xStar) =
      (1 - expectedSketchProj μ_S (H xStar) id) ^ τ := by
    rw [← hK_eq, show sketchExpectedMarginalOp μ_S τ (H xStar) =
        expectedMarginalOp (sketchParamAlpha μ_S (H xStar)) (sketchParamBeta μ_S (H xStar))
          (sketchParamGamma μ_S (H xStar)) (expectedSketchProj μ_S (H xStar) id) τ from rfl,
      hγ_one, expectedMarginalOp_gamma_one]
  have hΓ_eq : sketchedNoiseCov μ_ξ μ_S τ H F xStar = unaccelNoiseCov μ_ξ μ_S τ H F xStar := by
    rw [sketchedNoiseCov_def, unaccelNoiseCov_def]; simp_rw [hKtilde_eq]
  have hSigma_eq : newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ =
      lyapunovCov (1 - unaccelExpectedSketchProd μ_S τ (H xStar))
        (unaccelNoiseCov μ_ξ μ_S τ H F xStar) C_φ φ := by rw [newtonAsymptoticCov_def, hK_eq, hΓ_eq]
  have hΓ_symm : (unaccelNoiseCov μ_ξ μ_S τ H F xStar).IsSymm := by
    rw [← hΓ_eq]; exact isSymm_sketchedNoiseCov hBs hγS hZstar_lo hL2
  have hspec := lyapunovCov_spec (by rwa [← hK_eq] : ((1 - unaccelExpectedSketchProd μ_S τ
      (H xStar)) - lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef) hΓ_symm
  rw [← hSigma_eq] at hspec; exact ⟨⟨hK_eq, hK_pow⟩, hΓ_eq, hSigma_eq, hspec.1, hspec.2⟩

end Theorem43AndProp44

end Papers.arxiv_2604_23436
