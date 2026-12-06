module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Scarlatti, "Second order mixed
   moment inequalities based on Gram matrices", arXiv:2606.21636,
   https://arxiv.org/abs/2606.21636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_21636.GramInequality

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Generalized Cramér–Rao Lower Bounds for Biased Estimators

This module formalizes Section 3 (Equations 11–17) of Sergio Scarlatti, *"Second order mixed
moment inequalities based on Gram matrices"* (`arXiv:2606.21636v1`, June 2026):

* Differentiation under the integral sign for the score and bias derivative (Equation 11).
* Ordinary biased Cramér–Rao bound and Walker's lower bound (Equation 12).
* Generalized $m$-auxiliary-variable Cramér–Rao lower bound (Equation 14).
* Specialization to $N = 3$ ($m = 1$) and dominance over the Lupu–Tănase bound (Equations 15–16).
* Optimality of Walker's bound for linear shrinkage estimators (Equation 17).

## Main declarations

* `score_integral_zero`: $E_\theta[U_\theta] = 0$ under differentiation under the integral sign.
* `integral_err_mul_score_eq_one_add_deriv_bias`: Equation (11),
  $E_\theta[A_\theta U_\theta] = 1 + b'(\theta)$.
* `biased_cramer_rao_bound`, `walker_cramer_rao_bound`: Equation (12).
* `generalized_aux_cramer_rao_bound`: Equation (14).
* `aux_one_dim_cramer_rao_bound`, `lupu_tanase_aux_cramer_rao_bound`,
  `aux_one_dim_dominates_lupu_tanase`, `aux_one_dim_unit_reduces_to_walker`: Equations (15)–(16).
* `walker_shrinkage_mse_eq`, `walker_shrinkage_bias_eq`, `walker_shrinkage_deriv_bias_eq`,
  `walker_shrinkage_attains_walker_bound`: Equation (17).

## Source correspondence

* Equation (11) (`Sesca_Gram_CR.tex`, lines 310–313).
* Equation (12) (`Sesca_Gram_CR.tex`, lines 314–321).
* Equation (14) (`Sesca_Gram_CR.tex`, lines 322–354).
* Equations (15)–(16) (`Sesca_Gram_CR.tex`, lines 355–397).
* Equation (17) (`Sesca_Gram_CR.tex`, lines 398–402).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_21636

section DerivativeIdentity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Dominated differentiation under the integral sign for a parametric density family
$f : \mathbb{R} \to \Omega \to \mathbb{R}$: wraps Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` on a punctured/open neighborhood of $\theta$. -/
theorem hasDerivAt_integral_density_of_dominated
    {μ : Measure Ω} {f df : ℝ → Ω → ℝ} {θ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ ϑ in 𝓝 θ, AEStronglyMeasurable (f ϑ) μ)
    (hf_int : Integrable (f θ) μ)
    (hdf_meas : AEStronglyMeasurable (df θ) μ)
    {bound : Ω → ℝ}
    (h_bound : ∀ᵐ ω ∂μ, ∀ ϑ ∈ s, ‖df ϑ ω‖ ≤ bound ω)
    (bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ ϑ ∈ s, HasDerivAt (fun x ↦ f x ω) (df ϑ ω) ϑ) :
    HasDerivAt (fun ϑ ↦ ∫ ω, f ϑ ω ∂μ) (∫ ω, df θ ω ∂μ) θ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hf_meas hf_int hdf_meas
    h_bound bound_int h_diff).2

private lemma integral_withDensity_ofReal {μ : Measure Ω} {f g : Ω → ℝ}
    (hf_nonneg : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hf_meas : Measurable f) :
    ∫ ω, g ω ∂(μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) = ∫ ω, f ω * g ω ∂μ := by
  have hcoe : (fun ω ↦ ENNReal.ofReal (f ω)) = fun ω ↦ (Real.toNNReal (f ω) : ℝ≥0∞) := rfl
  rw [hcoe, integral_withDensity_eq_integral_smul hf_meas.real_toNNReal g]
  refine integral_congr_ae ?_
  filter_upwards [hf_nonneg] with ω hω
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (f ω) hω]

private lemma real_univ_withDensity_ofReal {μ : Measure Ω} {f : Ω → ℝ}
    (hf_nonneg : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hf_meas : Measurable f) :
    (μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))).real Set.univ = ∫ ω, f ω ∂μ := by
  rw [Measure.real, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← integral_eq_lintegral_of_nonneg_ae hf_nonneg hf_meas.aestronglyMeasurable]

/-- Under differentiation under the integral sign of $\int f(\vartheta, \omega)\,\mathrm{d}\mu = 1$
on a neighborhood of $\theta$, the score $U_\theta = \partial_\theta \log f(\theta, \cdot)$ has
expectation zero: $E_\theta[U_\theta] = 0$. -/
theorem score_integral_zero
    {μ : Measure Ω} {P : ℝ → Measure Ω} {f : ℝ → Ω → ℝ} {θ : ℝ}
    (hP : ∀ᶠ ϑ in 𝓝 θ, P ϑ = μ.withDensity (fun ω ↦ ENNReal.ofReal (f ϑ ω)))
    (hprob : ∀ᶠ ϑ in 𝓝 θ, IsProbabilityMeasure (P ϑ))
    (hf_pos : ∀ᶠ ϑ in 𝓝 θ, ∀ᵐ ω ∂μ, 0 < f ϑ ω)
    (hf_meas : ∀ᶠ ϑ in 𝓝 θ, Measurable (f ϑ))
    (h_diff_f : HasDerivAt (fun ϑ ↦ ∫ ω, f ϑ ω ∂μ)
      (∫ ω, deriv (fun x ↦ f x ω) θ ∂μ) θ) :
    ∫ ω, scoreAt f θ ω ∂(P θ) = 0 := by
  have h_const : (fun ϑ ↦ ∫ ω, f ϑ ω ∂μ) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hP, hprob, hf_pos, hf_meas] with ϑ hPϑ hprobϑ hf_posϑ hf_measϑ
    have := hprobϑ
    have h1 : (P ϑ).real Set.univ = 1 := probReal_univ
    rwa [hPϑ, real_univ_withDensity_ofReal (hf_posϑ.mono fun _ h ↦ h.le) hf_measϑ] at h1
  have h_deriv_zero : ∫ ω, deriv (fun x ↦ f x ω) θ ∂μ = 0 :=
    (h_diff_f.congr_of_eventuallyEq h_const.symm).unique (hasDerivAt_const θ (1 : ℝ))
  rw [hP.self_of_nhds,
    integral_withDensity_ofReal (hf_pos.self_of_nhds.mono fun _ h ↦ h.le) hf_meas.self_of_nhds]
  have h_pt : (fun ω ↦ f θ ω * scoreAt f θ ω) =ᵐ[μ] fun ω ↦ deriv (fun x ↦ f x ω) θ := by
    filter_upwards [hf_pos.self_of_nhds] with ω hω
    rw [scoreAt_def, mul_div_cancel₀ _ hω.ne']
  rw [integral_congr_ae h_pt, h_deriv_zero]

/-- **Equation (11)**: under differentiation under the integral sign for
$f(\vartheta, \omega)$ and $T(\omega) f(\vartheta, \omega)$ on a neighborhood of $\theta$,
$$E_\theta[A_\theta U_\theta] = 1 + b'(\theta).$$ -/
theorem integral_err_mul_score_eq_one_add_deriv_bias
    {μ : Measure Ω} {P : ℝ → Measure Ω} {f : ℝ → Ω → ℝ} {T : Ω → ℝ} {θ : ℝ}
    (hP : ∀ᶠ ϑ in 𝓝 θ, P ϑ = μ.withDensity (fun ω ↦ ENNReal.ofReal (f ϑ ω)))
    (hprob : ∀ᶠ ϑ in 𝓝 θ, IsProbabilityMeasure (P ϑ))
    (hf_pos : ∀ᶠ ϑ in 𝓝 θ, ∀ᵐ ω ∂μ, 0 < f ϑ ω)
    (hf_meas : ∀ᶠ ϑ in 𝓝 θ, Measurable (f ϑ))
    (h_int_T : ∀ᶠ ϑ in 𝓝 θ, Integrable T (P ϑ))
    (h_int_deriv_f : Integrable (fun ω ↦ deriv (fun x ↦ f x ω) θ) μ)
    (h_int_Tf_deriv : Integrable (fun ω ↦ T ω * deriv (fun x ↦ f x ω) θ) μ)
    (h_diff_f : HasDerivAt (fun ϑ ↦ ∫ ω, f ϑ ω ∂μ)
      (∫ ω, deriv (fun x ↦ f x ω) θ ∂μ) θ)
    (h_diff_Tf : HasDerivAt (fun ϑ ↦ ∫ ω, T ω * f ϑ ω ∂μ)
      (∫ ω, T ω * deriv (fun x ↦ f x ω) θ ∂μ) θ) :
    ∫ ω, estError T θ ω * scoreAt f θ ω ∂(P θ) = 1 + deriv (estBias P T) θ := by
  have hU_zero := score_integral_zero hP hprob hf_pos hf_meas h_diff_f
  have hbias_eq : estBias P T =ᶠ[𝓝 θ]
      (fun ϑ ↦ (∫ ω, T ω * f ϑ ω ∂μ) - ϑ * (∫ ω, f ϑ ω ∂μ)) := by
    filter_upwards [hP, hprob, hf_pos, hf_meas, h_int_T] with
      ϑ hPϑ hprobϑ hf_posϑ hf_measϑ hTϑ
    have := hprobϑ
    rw [estBias_def]
    have hsub : (fun ω ↦ estError T ϑ ω) = (fun ω ↦ T ω - ϑ) := rfl
    rw [hsub, integral_sub hTϑ (integrable_const ϑ), integral_const, smul_eq_mul, mul_comm ϑ]
    congr 1
    · rw [hPϑ, integral_withDensity_ofReal (hf_posϑ.mono fun _ h ↦ h.le) hf_measϑ]
      refine integral_congr_ae ?_
      filter_upwards with ω
      ring
    · rw [hPϑ, real_univ_withDensity_ofReal (hf_posϑ.mono fun _ h ↦ h.le) hf_measϑ]
  have h_deriv_zero : ∫ ω, deriv (fun x ↦ f x ω) θ ∂μ = 0 := by
    have h1 := hU_zero
    rw [hP.self_of_nhds,
      integral_withDensity_ofReal (hf_pos.self_of_nhds.mono fun _ h ↦ h.le)
        hf_meas.self_of_nhds] at h1
    have h_pt : (fun ω ↦ f θ ω * scoreAt f θ ω) =ᵐ[μ] fun ω ↦ deriv (fun x ↦ f x ω) θ := by
      filter_upwards [hf_pos.self_of_nhds] with ω hω
      rw [scoreAt_def, mul_div_cancel₀ _ hω.ne']
    rwa [integral_congr_ae h_pt] at h1
  have h_bias_deriv : HasDerivAt (estBias P T) ((∫ ω, T ω * deriv (fun x ↦ f x ω) θ ∂μ) - 1) θ := by
    have hprod := (hasDerivAt_id θ).mul h_diff_f
    have hsub := h_diff_Tf.sub hprod
    have hsub' := hsub.congr_of_eventuallyEq hbias_eq
    have h_univ : ∫ ω, f θ ω ∂μ = 1 := by
      have : IsProbabilityMeasure (P θ) := hprob.self_of_nhds
      have h1 : (P θ).real Set.univ = 1 := probReal_univ
      rwa [hP.self_of_nhds,
        real_univ_withDensity_ofReal (hf_pos.self_of_nhds.mono fun _ h ↦ h.le)
          hf_meas.self_of_nhds] at h1
    convert hsub' using 1
    rw [h_deriv_zero, h_univ, id_eq]
    ring
  have h_db : deriv (estBias P T) θ = (∫ ω, T ω * deriv (fun x ↦ f x ω) θ ∂μ) - 1 :=
    h_bias_deriv.deriv
  rw [hP.self_of_nhds,
    integral_withDensity_ofReal (hf_pos.self_of_nhds.mono fun _ h ↦ h.le) hf_meas.self_of_nhds]
  have h_pt2 : (fun ω ↦ f θ ω * (estError T θ ω * scoreAt f θ ω)) =ᵐ[μ]
      fun ω ↦ T ω * deriv (fun x ↦ f x ω) θ - θ * deriv (fun x ↦ f x ω) θ := by
    filter_upwards [hf_pos.self_of_nhds] with ω hω
    rw [estError_apply, scoreAt_def]
    calc f θ ω * ((T ω - θ) * (deriv (fun x ↦ f x ω) θ / f θ ω))
        = (T ω - θ) * (f θ ω * (deriv (fun x ↦ f x ω) θ / f θ ω)) := by ring
      _ = (T ω - θ) * deriv (fun x ↦ f x ω) θ := by rw [mul_div_cancel₀ _ hω.ne']
      _ = T ω * deriv (fun x ↦ f x ω) θ - θ * deriv (fun x ↦ f x ω) θ := by ring
  rw [integral_congr_ae h_pt2, integral_sub h_int_Tf_deriv (h_int_deriv_f.const_mul θ),
    integral_const_mul, h_deriv_zero, mul_zero, sub_zero]
  linarith

end DerivativeIdentity

section GeneralCramerRao

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Ordinary biased Cramér–Rao inequality** (`Sesca_Gram_CR.tex`, line 314):
$E_\theta[A_\theta^2] \ge (1 + b'(\theta))^2 / I(\theta)$. -/
theorem biased_cramer_rao_bound
    {P : ℝ → Measure Ω} {T : Ω → ℝ} {U : ℝ → Ω → ℝ} {θ db : ℝ}
    (hA : MemLp (estError T θ) 2 (P θ))
    (hU : MemLp (U θ) 2 (P θ))
    (h_corr : ∫ ω, estError T θ ω * U θ ω ∂(P θ) = 1 + db)
    (hI : 0 < fisherInfoFromScore P U θ) :
    (1 + db) ^ 2 / fisherInfoFromScore P U θ ≤ estMSE P T θ := by
  let Alp := hA.toLp (estError T θ)
  let Ulp := hU.toLp (U θ)
  have hAU : ⟪Alp, Ulp⟫_ℝ = 1 + db := by
    rw [lp_inner_eq_integral, ← h_corr]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp, hU.coeFn_toLp] with ω hωA hωU
    simp [Alp, Ulp, hωA, hωU]
  have hAA : ⟪Alp, Alp⟫_ℝ = estMSE P T θ := by
    rw [lp_inner_eq_integral, estMSE_def]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp] with ω hωA
    simp [Alp, hωA, sq]
  have hUU : ⟪Ulp, Ulp⟫_ℝ = fisherInfoFromScore P U θ := by
    rw [lp_inner_eq_integral, fisherInfoFromScore_def]
    refine integral_congr_ae ?_
    filter_upwards [hU.coeFn_toLp] with ω hωU
    simp [Ulp, hωU, sq]
  have hcs : ⟪Alp, Ulp⟫_ℝ ^ 2 ≤ ⟪Alp, Alp⟫_ℝ * ⟪Ulp, Ulp⟫_ℝ := by
    calc ⟪Alp, Ulp⟫_ℝ ^ 2
        = |⟪Alp, Ulp⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖Alp‖ * ‖Ulp‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm Alp Ulp
      _ = ‖Alp‖ ^ 2 * ‖Ulp‖ ^ 2 := by ring
      _ = ⟪Alp, Alp⟫_ℝ * ⟪Ulp, Ulp⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [hAU, hAA, hUU] at hcs
  rwa [div_le_iff₀ hI]

/-- **Equation (12)** (Walker's biased Cramér–Rao bound):
$$\mathrm{MSE}(T) = E_\theta[A_\theta^2] \ge b(\theta)^2 + \frac{(1 + b'(\theta))^2}{I(\theta)}.$$
Derived from the $N = 3$ residual Gram inequality applied to $(A_\theta, U_\theta, 1)$. -/
theorem walker_cramer_rao_bound
    {P : ℝ → Measure Ω} {T : Ω → ℝ} {U : ℝ → Ω → ℝ} {θ db : ℝ}
    [IsProbabilityMeasure (P θ)]
    (hA : MemLp (estError T θ) 2 (P θ))
    (hU : MemLp (U θ) 2 (P θ))
    (hU0 : ∫ ω, U θ ω ∂(P θ) = 0)
    (h_corr : ∫ ω, estError T θ ω * U θ ω ∂(P θ) = 1 + db)
    (hI : 0 < fisherInfoFromScore P U θ) :
    walkerLowerBound (estBias P T θ) db (fisherInfoFromScore P U θ) ≤ estMSE P T θ := by
  let Alp := hA.toLp (estError T θ)
  let Ulp := hU.toLp (U θ)
  have h1_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 (P θ) := memLp_const (1 : ℝ)
  let oneLp : Lp ℝ 2 (P θ) := h1_mem.toLp (fun _ ↦ (1 : ℝ))
  let X : Fin 3 → Lp ℝ 2 (P θ) := ![Alp, Ulp, oneLp]
  have h11 : ⟪oneLp, oneLp⟫_ℝ = 1 := by
    rw [lp_inner_eq_integral]
    have hae : (fun ω ↦ oneLp ω * oneLp ω) =ᵐ[P θ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [h1_mem.coeFn_toLp] with ω _
      simp [oneLp]
    rw [integral_congr_ae hae]
    simp
  have hA1 : ⟪Alp, oneLp⟫_ℝ = estBias P T θ := by
    rw [lp_inner_eq_integral, estBias_def]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp, h1_mem.coeFn_toLp] with ω hωA _
    simp [Alp, oneLp, hωA]
  have hU1 : ⟪Ulp, oneLp⟫_ℝ = 0 := by
    rw [lp_inner_eq_integral, ← hU0]
    refine integral_congr_ae ?_
    filter_upwards [hU.coeFn_toLp, h1_mem.coeFn_toLp] with ω hωU _
    simp [Ulp, oneLp, hωU]
  have hAU : ⟪Alp, Ulp⟫_ℝ = 1 + db := by
    rw [lp_inner_eq_integral, ← h_corr]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp, hU.coeFn_toLp] with ω hωA hωU
    simp [Alp, Ulp, hωA, hωU]
  have hAA : ⟪Alp, Alp⟫_ℝ = estMSE P T θ := by
    rw [lp_inner_eq_integral, estMSE_def]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp] with ω hωA
    simp [Alp, hωA, sq]
  have hUU : ⟪Ulp, Ulp⟫_ℝ = fisherInfoFromScore P U θ := by
    rw [lp_inner_eq_integral, fisherInfoFromScore_def]
    refine integral_congr_ae ?_
    filter_upwards [hU.coeFn_toLp] with ω hωU
    simp [Ulp, hωU, sq]
  have hk : 0 < ⟪X 2, X 2⟫_ℝ := by
    change 0 < ⟪oneLp, oneLp⟫_ℝ
    rw [h11]
    exact zero_lt_one
  have hGS := gramBlock_singleton_posDef (X := X) hk
  have h5 := gram_residual_sq_le hGS 0 1
  rw [gramProjInner_singleton hk 0 1, gramResidualSq_singleton hk 0,
    gramResidualSq_singleton hk 1] at h5
  have hX0 : X 0 = Alp := rfl
  have hX1 : X 1 = Ulp := rfl
  have hX2 : X 2 = oneLp := rfl
  rw [hX0, hX1, hX2, h11, hA1, hU1, hAU, hAA, hUU] at h5
  norm_num at h5
  rw [walkerLowerBound_def]
  have hdiv : (1 + db) ^ 2 / fisherInfoFromScore P U θ ≤ estMSE P T θ - estBias P T θ ^ 2 := by
    rw [div_le_iff₀ hI]
    exact h5
  linarith

/-- **Equation (14)** (generalized auxiliary-variable Cramér–Rao bound):
for $m$ square-integrable auxiliary random variables $H = (H_1, \dots, H_m)^T$ with positive
definite Gram matrix $M_\theta = E_\theta[H H^T]$ and $I(\theta) - u_\theta^T M_\theta^{-1} u_\theta
> 0$,
$$E_\theta[A_\theta^2] \ge a_\theta^T M_\theta^{-1} a_\theta +
\frac{(1 + b'(\theta) - a_\theta^T M_\theta^{-1} u_\theta)^2}
{I(\theta) - u_\theta^T M_\theta^{-1} u_\theta}.$$ -/
theorem generalized_aux_cramer_rao_bound
    {m : Type*} [Fintype m] [DecidableEq m]
    {P : ℝ → Measure Ω} {T : Ω → ℝ} {U : ℝ → Ω → ℝ} {H : m → Ω → ℝ} {θ db : ℝ}
    (hA : MemLp (estError T θ) 2 (P θ))
    (hU : MemLp (U θ) 2 (P θ))
    (hH : ∀ r, MemLp (H r) 2 (P θ))
    (hM : (auxGramMatrix P H θ).PosDef)
    (h_corr : ∫ ω, estError T θ ω * U θ ω ∂(P θ) = 1 + db)
    (h_schur : 0 < fisherInfoFromScore P U θ -
      auxCrossScore P U H θ ⬝ᵥ (auxGramMatrix P H θ)⁻¹ *ᵥ auxCrossScore P U H θ) :
    generalCRLowerBound (auxGramMatrix P H θ) (auxCrossErr P T H θ) (auxCrossScore P U H θ)
      db (fisherInfoFromScore P U θ) ≤ estMSE P T θ := by
  let Alp := hA.toLp (estError T θ)
  let Ulp := hU.toLp (U θ)
  let Hlp : m → Lp ℝ 2 (P θ) := fun r ↦ (hH r).toLp (H r)
  let X : Fin 2 ⊕ m → Lp ℝ 2 (P θ) := Sum.elim ![Alp, Ulp] Hlp
  let S : Finset (Fin 2 ⊕ m) := Finset.univ.image Sum.inr
  let e : m ≃ S :=
    { toFun := fun r ↦ ⟨Sum.inr r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
      invFun := fun s ↦ match s with
        | ⟨Sum.inr r, _⟩ => r
        | ⟨Sum.inl _, hs⟩ => False.elim (by simp [S] at hs)
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ by
        rcases s with ⟨x, hx⟩
        cases x with
        | inl i => simp [S] at hx
        | inr r => rfl }
  have he_val : ∀ r : m, (e r).1 = Sum.inr r := fun _ ↦ rfl
  have hblock_eq : (gramBlock X S).submatrix e e = auxGramMatrix P H θ := by
    ext r s
    simp only [Matrix.submatrix_apply, gramBlock_apply, he_val, X, Sum.elim_inr,
      auxGramMatrix_apply, lp_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hH r).coeFn_toLp, (hH s).coeFn_toLp] with ω hωr hωs
    simp [Hlp, hωr, hωs]
  have hGS : (gramBlock X S).PosDef := by
    have hsub := hM.submatrix e.symm.injective
    have heq : (auxGramMatrix P H θ).submatrix e.symm e.symm = gramBlock X S := by
      rw [← hblock_eq]
      ext a b
      simp
    rwa [heq] at hsub
  have ha_eq : ∀ r : m, gramCrossVec X S (Sum.inl 0) (e r) = auxCrossErr P T H θ r := by
    intro r
    simp only [gramCrossVec_apply, he_val, X, Sum.elim_inl, Matrix.cons_val_zero, Sum.elim_inr,
      auxCrossErr_apply, lp_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp, (hH r).coeFn_toLp] with ω hωA hωr
    simp [Alp, Hlp, hωA, hωr]
  have hu_eq : ∀ r : m, gramCrossVec X S (Sum.inl 1) (e r) = auxCrossScore P U H θ r := by
    intro r
    simp only [gramCrossVec_apply, he_val, X, Sum.elim_inl, Matrix.cons_val_one,
      Sum.elim_inr, auxCrossScore_apply, lp_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hU.coeFn_toLp, (hH r).coeFn_toLp] with ω hωU hωr
    simp [Ulp, Hlp, hωU, hωr]
  have hinv_eq : ((gramBlock X S)⁻¹).submatrix e e = (auxGramMatrix P H θ)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← hblock_eq]
    ext r s
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun k ↦ gramBlock X S (e r) k * (gramBlock X S)⁻¹ k (e s))]
    have hmul1 :
        (gramBlock X S * (gramBlock X S)⁻¹) (e r) (e s) = (1 : Matrix S S ℝ) (e r) (e s) := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGS.det_pos.ne')]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hmul1
  have hquad : ∀ (v₁ v₂ : S → ℝ) (w₁ w₂ : m → ℝ),
      (∀ r, v₁ (e r) = w₁ r) → (∀ r, v₂ (e r) = w₂ r) →
      v₁ ⬝ᵥ (gramBlock X S)⁻¹ *ᵥ v₂ = w₁ ⬝ᵥ (auxGramMatrix P H θ)⁻¹ *ᵥ w₂ := by
    intro v₁ v₂ w₁ w₂ hv1 hv2
    rw [dotProduct, dotProduct, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hv1 r]
    congr 1
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hij : (gramBlock X S)⁻¹ (e r) (e s) = (auxGramMatrix P H θ)⁻¹ r s := by
      have := congrFun (congrFun hinv_eq r) s
      simpa using this
    rw [hij, hv2 s]
  have hproj_AU : gramProjInner X S (Sum.inl 0) (Sum.inl 1) =
      auxCrossErr P T H θ ⬝ᵥ (auxGramMatrix P H θ)⁻¹ *ᵥ auxCrossScore P U H θ :=
    hquad _ _ _ _ ha_eq hu_eq
  have hproj_AA : gramProjInner X S (Sum.inl 0) (Sum.inl 0) =
      auxCrossErr P T H θ ⬝ᵥ (auxGramMatrix P H θ)⁻¹ *ᵥ auxCrossErr P T H θ :=
    hquad _ _ _ _ ha_eq ha_eq
  have hproj_UU : gramProjInner X S (Sum.inl 1) (Sum.inl 1) =
      auxCrossScore P U H θ ⬝ᵥ (auxGramMatrix P H θ)⁻¹ *ᵥ auxCrossScore P U H θ :=
    hquad _ _ _ _ hu_eq hu_eq
  have hAU : ⟪X (Sum.inl 0), X (Sum.inl 1)⟫_ℝ = 1 + db := by
    simp only [X, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
      lp_inner_eq_integral, ← h_corr]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp, hU.coeFn_toLp] with ω hωA hωU
    simp [Alp, Ulp, hωA, hωU]
  have hAA : ⟪X (Sum.inl 0), X (Sum.inl 0)⟫_ℝ = estMSE P T θ := by
    simp only [X, Sum.elim_inl, Matrix.cons_val_zero, lp_inner_eq_integral, estMSE_def]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp] with ω hωA
    simp [Alp, hωA, sq]
  have hUU : ⟪X (Sum.inl 1), X (Sum.inl 1)⟫_ℝ = fisherInfoFromScore P U θ := by
    simp only [X, Sum.elim_inl, Matrix.cons_val_one, lp_inner_eq_integral,
      fisherInfoFromScore_def]
    refine integral_congr_ae ?_
    filter_upwards [hU.coeFn_toLp] with ω hωU
    simp [Ulp, hωU, sq]
  have h5 := gram_residual_sq_le hGS (Sum.inl 0) (Sum.inl 1)
  rw [gramResidualSq_def, gramResidualSq_def, hAU, hAA, hUU,
    hproj_AU, hproj_AA, hproj_UU] at h5
  rw [generalCRLowerBound_def]
  have hdiv :
      (1 + db - auxCrossErr P T H θ ⬝ᵥ (auxGramMatrix P H θ)⁻¹ *ᵥ auxCrossScore P U H θ) ^ 2 /
        (fisherInfoFromScore P U θ -
          auxCrossScore P U H θ ⬝ᵥ (auxGramMatrix P H θ)⁻¹ *ᵥ auxCrossScore P U H θ) ≤
      estMSE P T θ - auxCrossErr P T H θ ⬝ᵥ (auxGramMatrix P H θ)⁻¹ *ᵥ auxCrossErr P T H θ := by
    rwa [div_le_iff₀ h_schur]
  linarith

end GeneralCramerRao

section OneDimAuxAndShrinkage

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Equation (15)**: specialization of Equation (14) to $N = 3$ ($m = 1$, single
auxiliary variable $Z$ with $S_Z = E_\theta[Z^2] > 0$, $a = E_\theta[A_\theta Z]$,
$b = E_\theta[U_\theta Z]$, $c = E_\theta[A_\theta U_\theta] = 1 + b'(\theta)$):
$$\mathrm{MSE}(T) \ge \frac{a^2}{S_Z} + \frac{(S_Z c - a b)^2}{S_Z (I(\theta) S_Z - b^2)}.$$ -/
theorem aux_one_dim_cramer_rao_bound
    {P : ℝ → Measure Ω} {T : Ω → ℝ} {U : ℝ → Ω → ℝ} {Z : Ω → ℝ} {θ db : ℝ}
    (hA : MemLp (estError T θ) 2 (P θ))
    (hU : MemLp (U θ) 2 (P θ))
    (hZ : MemLp Z 2 (P θ))
    (hSZ : 0 < ∫ ω, Z ω ^ 2 ∂(P θ))
    (h_corr : ∫ ω, estError T θ ω * U θ ω ∂(P θ) = 1 + db)
    (h_denom : 0 < fisherInfoFromScore P U θ * (∫ ω, Z ω ^ 2 ∂(P θ)) -
      (∫ ω, U θ ω * Z ω ∂(P θ)) ^ 2) :
    let SZ := ∫ ω, Z ω ^ 2 ∂(P θ)
    let a := ∫ ω, estError T θ ω * Z ω ∂(P θ)
    let b := ∫ ω, U θ ω * Z ω ∂(P θ)
    let c := 1 + db
    a ^ 2 / SZ + (SZ * c - a * b) ^ 2 / (SZ * (fisherInfoFromScore P U θ * SZ - b ^ 2)) ≤
      estMSE P T θ := by
  intro SZ a b c
  let H : Unit → Ω → ℝ := fun _ ↦ Z
  have hM_entry : auxGramMatrix P H θ () () = SZ := by
    simp [auxGramMatrix_apply, H, SZ, sq]
  have hM : (auxGramMatrix P H θ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext r s; cases r; cases s; rfl
    · have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun r ↦ by cases r; exact h)
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, hM_entry]
      have : 0 < x () * (SZ * x ()) := by
        have : x () * (SZ * x ()) = SZ * x () ^ 2 := by ring
        rw [this]
        exact mul_pos hSZ (sq_pos_of_ne_zero hx0)
      exact this
  have hM_inv : (auxGramMatrix P H θ)⁻¹ () () = SZ⁻¹ := by
    have hmul : (auxGramMatrix P H θ) * Matrix.of (fun _ _ : Unit ↦ (SZ⁻¹ : ℝ)) = 1 := by
      ext r s; cases r; cases s
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq, hM_entry,
        mul_inv_cancel₀ hSZ.ne']
    have hinv : (auxGramMatrix P H θ)⁻¹ = Matrix.of (fun _ _ : Unit ↦ (SZ⁻¹ : ℝ)) :=
      Matrix.inv_eq_right_inv hmul
    simp [hinv]
  have ha_eq : auxCrossErr P T H θ () = a := by simp [auxCrossErr_apply, H, a]
  have hu_eq : auxCrossScore P U H θ () = b := by simp [auxCrossScore_apply, H, b]
  have heq_schur : fisherInfoFromScore P U θ - b * (SZ⁻¹ * b) =
      (fisherInfoFromScore P U θ * SZ - b ^ 2) / SZ := by
    have hb : b * (SZ⁻¹ * b) = b ^ 2 / SZ := by
      calc b * (SZ⁻¹ * b) = b ^ 2 * SZ⁻¹ := by ring
        _ = b ^ 2 / SZ := rfl
    rw [hb, sub_div, mul_div_cancel_right₀ _ hSZ.ne']
  have h_schur : 0 < fisherInfoFromScore P U θ -
      auxCrossScore P U H θ ⬝ᵥ (auxGramMatrix P H θ)⁻¹ *ᵥ auxCrossScore P U H θ := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, hu_eq, hM_inv]
    rw [heq_schur]
    exact div_pos h_denom hSZ
  have h14 := generalized_aux_cramer_rao_bound hA hU (fun _ ↦ hZ) hM h_corr h_schur
  rw [generalCRLowerBound_def] at h14
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique] at h14
  change auxCrossErr P T H θ () * ((auxGramMatrix P H θ)⁻¹ () () * auxCrossErr P T H θ ()) +
    (1 + db -
        auxCrossErr P T H θ () * ((auxGramMatrix P H θ)⁻¹ () () * auxCrossScore P U H θ ())) ^ 2 /
      (fisherInfoFromScore P U θ -
        auxCrossScore P U H θ () * ((auxGramMatrix P H θ)⁻¹ () () * auxCrossScore P U H θ ())) ≤
    estMSE P T θ at h14
  rw [ha_eq, hu_eq, hM_inv] at h14
  have h_alg : a * (SZ⁻¹ * a) + (1 + db - a * (SZ⁻¹ * b)) ^ 2 /
      (fisherInfoFromScore P U θ - b * (SZ⁻¹ * b)) =
      a ^ 2 / SZ + (SZ * c - a * b) ^ 2 / (SZ * (fisherInfoFromScore P U θ * SZ - b ^ 2)) := by
    have ha2 : a * (SZ⁻¹ * a) = a ^ 2 / SZ := by rw [div_eq_mul_inv (a ^ 2 : ℝ) SZ]; ring
    have hab : a * (SZ⁻¹ * b) = a * b / SZ := by rw [div_eq_mul_inv (a * b : ℝ) SZ]; ring
    rw [ha2, hab, heq_schur]
    dsimp [c]
    have hnum : 1 + db - a * b / SZ = (SZ * (1 + db) - a * b) / SZ := by
      rw [sub_div, mul_div_cancel_left₀ _ hSZ.ne']
    rw [hnum, div_pow, div_div, sq SZ, mul_assoc SZ SZ, mul_div_cancel₀ _ hSZ.ne']
  rwa [h_alg] at h14

/-- **Dominance over Lupu–Tănase** (`Sesca_Gram_CR.tex`, lines 393–397): since
$|S_Z c - a b| \ge ||S_Z c| - |a b|| \ge \max(0, S_Z |c| - |a b|)$, Equation (15) is always
at least as sharp as the Lupu–Tănase bound (Equation 16). -/
theorem aux_one_dim_dominates_lupu_tanase
    {SZ a b c I : ℝ} (hSZ : 0 < SZ) (h_denom : 0 < I * SZ - b ^ 2) :
    a ^ 2 / SZ + (max 0 (SZ * |c| - |a * b|)) ^ 2 / (SZ * (I * SZ - b ^ 2)) ≤
      a ^ 2 / SZ + (SZ * c - a * b) ^ 2 / (SZ * (I * SZ - b ^ 2)) := by
  have h_nonneg : 0 ≤ max 0 (SZ * |c| - |a * b|) := le_max_left 0 _
  have h_le_abs : max 0 (SZ * |c| - |a * b|) ≤ |SZ * c - a * b| := by
    refine max_le (abs_nonneg _) ?_
    have h1 : |SZ * c| - |a * b| ≤ |SZ * c - a * b| := abs_sub_abs_le_abs_sub _ _
    rwa [abs_mul, abs_of_pos hSZ] at h1
  have h_sq : (max 0 (SZ * |c| - |a * b|)) ^ 2 ≤ (SZ * c - a * b) ^ 2 := by
    calc (max 0 (SZ * |c| - |a * b|)) ^ 2
        ≤ |SZ * c - a * b| ^ 2 := by gcongr
      _ = (SZ * c - a * b) ^ 2 := sq_abs _
  have h_pos_denom : 0 < SZ * (I * SZ - b ^ 2) := mul_pos hSZ h_denom
  gcongr

/-- **Equation (16)**: the Lupu–Tănase auxiliary-variable Cramér–Rao bound follows
immediately from `aux_one_dim_cramer_rao_bound` and `aux_one_dim_dominates_lupu_tanase`. -/
theorem lupu_tanase_aux_cramer_rao_bound
    {P : ℝ → Measure Ω} {T : Ω → ℝ} {U : ℝ → Ω → ℝ} {Z : Ω → ℝ} {θ db : ℝ}
    (hA : MemLp (estError T θ) 2 (P θ))
    (hU : MemLp (U θ) 2 (P θ))
    (hZ : MemLp Z 2 (P θ))
    (hSZ : 0 < ∫ ω, Z ω ^ 2 ∂(P θ))
    (h_corr : ∫ ω, estError T θ ω * U θ ω ∂(P θ) = 1 + db)
    (h_denom : 0 < fisherInfoFromScore P U θ * (∫ ω, Z ω ^ 2 ∂(P θ)) -
      (∫ ω, U θ ω * Z ω ∂(P θ)) ^ 2) :
    let SZ := ∫ ω, Z ω ^ 2 ∂(P θ)
    let a := ∫ ω, estError T θ ω * Z ω ∂(P θ)
    let b := ∫ ω, U θ ω * Z ω ∂(P θ)
    let c := 1 + db
    a ^ 2 / SZ + (max 0 (SZ * |c| - |a * b|)) ^ 2 /
      (SZ * (fisherInfoFromScore P U θ * SZ - b ^ 2)) ≤ estMSE P T θ := by
  intro SZ a b c
  exact (aux_one_dim_dominates_lupu_tanase hSZ h_denom).trans
    (aux_one_dim_cramer_rao_bound hA hU hZ hSZ h_corr h_denom)

/-- **Specialization of Equations (15)–(16) to $Z = 1$** (`Sesca_Gram_CR.tex`, line 397): when
$Z = 1$ on a probability space, $S_Z = 1$, $a = b(\theta)$, and $b = E_\theta[U_\theta] = 0$, so
both bounds reduce identically to Walker's lower bound
$b(\theta)^2 + (1 + b'(\theta))^2 / I(\theta)$. -/
theorem aux_one_dim_unit_reduces_to_walker
    {P : ℝ → Measure Ω} {T : Ω → ℝ} {U : ℝ → Ω → ℝ} {θ db : ℝ}
    [IsProbabilityMeasure (P θ)]
    (hU0 : ∫ ω, U θ ω ∂(P θ) = 0)
    (hI : fisherInfoFromScore P U θ ≠ 0) :
    let Z : Ω → ℝ := fun _ ↦ 1
    let SZ := ∫ ω, Z ω ^ 2 ∂(P θ)
    let a := ∫ ω, estError T θ ω * Z ω ∂(P θ)
    let b := ∫ ω, U θ ω * Z ω ∂(P θ)
    let c := 1 + db
    a ^ 2 / SZ + (SZ * c - a * b) ^ 2 / (SZ * (fisherInfoFromScore P U θ * SZ - b ^ 2)) =
      walkerLowerBound (estBias P T θ) db (fisherInfoFromScore P U θ) := by
  intro Z SZ a b c
  have hSZ : SZ = 1 := by simp [SZ, Z]
  have ha : a = estBias P T θ := by simp [a, Z, estBias_def]
  have hb : b = 0 := by simpa [b, Z] using hU0
  rw [hSZ, ha, hb, walkerLowerBound_def]
  dsimp [c]
  field_simp [hI]
  ring

/-- **Equation (17)**: for Walker's linear shrinkage estimator
$T = w \widehat{\theta} + (1 - w) \mu$ where $\widehat{\theta}$ is unbiased
($E_\theta[\widehat{\theta}] = \theta$) and achieves the unbiased Cramér–Rao bound
$\mathrm{Var}_\theta(\widehat{\theta}) = 1 / I$, the exact MSE is
$(1 - w)^2 (\mu - \theta)^2 + w^2 / I$ (attaining Walker's lower bound in
`walker_shrinkage_attains_walker_bound`). -/
theorem walker_shrinkage_mse_eq
    {P : ℝ → Measure Ω} {θhat : Ω → ℝ} {θ w μ I : ℝ}
    [IsProbabilityMeasure (P θ)]
    (hθhat : MemLp θhat 2 (P θ))
    (h_unbiased : ∫ ω, θhat ω ∂(P θ) = θ)
    (h_var : Var[θhat; P θ] = 1 / I) :
    let T : Ω → ℝ := fun ω ↦ w * θhat ω + (1 - w) * μ
    estMSE P T θ = (1 - w) ^ 2 * (μ - θ) ^ 2 + w ^ 2 / I := by
  intro T
  have h_err : ∀ ω, estError T θ ω = w * (θhat ω - θ) + (1 - w) * (μ - θ) := by
    intro ω
    simp only [estError_apply, T]
    ring
  have h_int1 : Integrable (fun ω ↦ (θhat ω - θ) ^ 2) (P θ) := by
    have hsub : MemLp (fun ω ↦ θhat ω - θ) 2 (P θ) := hθhat.sub (memLp_const θ)
    simpa [sq] using hsub.integrable_sq
  have h_int2 : Integrable (fun ω ↦ θhat ω - θ) (P θ) :=
    (hθhat.integrable (by norm_num)).sub (integrable_const θ)
  have h_center : ∫ ω, (θhat ω - θ) ∂(P θ) = 0 := by
    rw [integral_sub (hθhat.integrable (by norm_num)) (integrable_const θ), h_unbiased]
    simp
  have h_sq_var : ∫ ω, (θhat ω - θ) ^ 2 ∂(P θ) = 1 / I := by
    have hv := variance_eq_integral hθhat.aemeasurable
    rw [h_unbiased] at hv
    linarith
  rw [estMSE_def]
  have h_expand : (fun ω ↦ estError T θ ω ^ 2) =
      fun ω ↦ w ^ 2 * (θhat ω - θ) ^ 2 + 2 * w * (1 - w) * (μ - θ) * (θhat ω - θ) +
        (1 - w) ^ 2 * (μ - θ) ^ 2 := by
    ext ω
    rw [h_err ω]
    ring
  rw [h_expand, integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul]
  · simp [h_sq_var, h_center]
    ring
  · exact h_int1.const_mul _
  · exact h_int2.const_mul _
  · exact (h_int1.const_mul _).add (h_int2.const_mul _)
  · exact integrable_const _

/-- Bias of Walker's linear shrinkage estimator $T = w \widehat{\theta} + (1 - w) \mu$ when
$\widehat{\theta}$ is unbiased at $\theta$: $b(\theta) = (1 - w)(\mu - \theta)$. -/
theorem walker_shrinkage_bias_eq
    {P : ℝ → Measure Ω} {θhat : Ω → ℝ} {θ w μ : ℝ}
    [IsProbabilityMeasure (P θ)]
    (hθhat : Integrable θhat (P θ))
    (h_unbiased : ∫ ω, θhat ω ∂(P θ) = θ) :
    let T : Ω → ℝ := fun ω ↦ w * θhat ω + (1 - w) * μ
    estBias P T θ = (1 - w) * (μ - θ) := by
  intro T
  rw [estBias_def]
  have h_eq : (fun ω ↦ estError T θ ω) =
      fun ω ↦ w * θhat ω + ((1 - w) * μ - θ) := by
    ext ω
    simp only [estError_apply, T]
    ring
  rw [h_eq, integral_add (hθhat.const_mul w) (integrable_const _), integral_const_mul,
    h_unbiased, integral_const, probReal_univ, one_smul]
  ring

/-- Derivative of the bias of Walker's linear shrinkage estimator
$T = w \widehat{\theta} + (1 - w) \mu$ when $\widehat{\theta}$ is locally unbiased on a
neighborhood of $\theta$: $b'(\theta) = -(1 - w)$. -/
theorem walker_shrinkage_deriv_bias_eq
    {P : ℝ → Measure Ω} {θhat : Ω → ℝ} {θ w μ : ℝ}
    (hprob : ∀ᶠ ϑ in 𝓝 θ, IsProbabilityMeasure (P ϑ))
    (hθhat_int : ∀ᶠ ϑ in 𝓝 θ, Integrable θhat (P ϑ))
    (h_unbiased : ∀ᶠ ϑ in 𝓝 θ, ∫ ω, θhat ω ∂(P ϑ) = ϑ) :
    let T : Ω → ℝ := fun ω ↦ w * θhat ω + (1 - w) * μ
    deriv (estBias P T) θ = -(1 - w) := by
  intro T
  have hbias_nhds : estBias P T =ᶠ[𝓝 θ] fun ϑ ↦ (1 - w) * (μ - ϑ) := by
    filter_upwards [hprob, hθhat_int, h_unbiased] with ϑ hprobϑ hθhatϑ h_unbϑ
    have := hprobϑ
    exact walker_shrinkage_bias_eq hθhatϑ h_unbϑ
  have hderiv : HasDerivAt (fun ϑ ↦ (1 - w) * (μ - ϑ)) (-(1 - w)) θ := by
    have h1 : HasDerivAt (fun ϑ ↦ μ - ϑ) (-1) θ := (hasDerivAt_id θ).const_sub μ
    simpa [mul_neg, mul_one] using h1.const_mul (1 - w)
  exact (hderiv.congr_of_eventuallyEq hbias_nhds).deriv

/-- **Equation (17) optimality**: Walker's shrinkage estimator
$T = w \widehat{\theta} + (1 - w) \mu$ attains equality in Walker's lower bound
$b(\theta)^2 + (1 + b'(\theta))^2 / I(\theta)$. -/
theorem walker_shrinkage_attains_walker_bound
    {P : ℝ → Measure Ω} {θhat : Ω → ℝ} {θ w μ I : ℝ}
    (hprob : ∀ᶠ ϑ in 𝓝 θ, IsProbabilityMeasure (P ϑ))
    (hθhat : MemLp θhat 2 (P θ))
    (hθhat_int : ∀ᶠ ϑ in 𝓝 θ, Integrable θhat (P ϑ))
    (h_unbiased : ∀ᶠ ϑ in 𝓝 θ, ∫ ω, θhat ω ∂(P ϑ) = ϑ)
    (h_var : Var[θhat; P θ] = 1 / I) :
    let T : Ω → ℝ := fun ω ↦ w * θhat ω + (1 - w) * μ
    estMSE P T θ = walkerLowerBound (estBias P T θ) (deriv (estBias P T) θ) I := by
  intro T
  have := hprob.self_of_nhds
  have h_unb_at : ∫ ω, θhat ω ∂(P θ) = θ := h_unbiased.self_of_nhds
  have hb : estBias P T θ = (1 - w) * (μ - θ) :=
    walker_shrinkage_bias_eq (hθhat.integrable (by norm_num)) h_unb_at
  have hdb : deriv (estBias P T) θ = -(1 - w) :=
    walker_shrinkage_deriv_bias_eq hprob hθhat_int h_unbiased
  rw [hb, hdb, walker_shrinkage_mse_eq hθhat h_unb_at h_var, walkerLowerBound_def]
  have h1 : 1 + -(1 - w) = w := by ring
  rw [h1]
  ring

end OneDimAuxAndShrinkage

end Papers.arxiv_2606_21636
