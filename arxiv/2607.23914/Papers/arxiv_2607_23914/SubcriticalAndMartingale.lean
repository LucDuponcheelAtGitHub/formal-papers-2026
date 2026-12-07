module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Papers.arxiv_2607_23914.FiltrationAndProb
public import Papers.arxiv_2607_23914.ComponentIndependence
public import Papers.arxiv_2607_23914.SphereInitLimit
public import Papers.arxiv_2607_23914.MainRecursion
public import Papers.arxiv_2607_23914.SphericalRecursion
public import Papers.arxiv_2607_23914.MomentBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Negative-Drift Failure, Subcritical Phase, and Martingale Simplification

Asymptotic failure under negative drift (`thm:alpha0`), the subcritical phase (`thm:subcritical`),
martingale simplification (`lemma:martingale_simplified`), and scaled error-term negligibility for
`lemma:exact_behavior_rho_subcritical`, established for both ordinary and spherical Oja's
algorithm in Apratim Dey, *The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$*
(`arXiv:2607.23914v2`).

## Main declarations

* `thm_alpha0`, `thm_alpha0_spherical`: $\rho_{n_d} \stackrel{p}{\to} 0$ whenever $\alpha < 0$.
* `thm_subcritical`, `spherical_subcritical`: $\rho_{n_d} \stackrel{p}{\to} 0$ for
  $\gamma < \gamma_*$.
* `integral_sq_martingale_diff_sum_le`, `integral_sq_spherical_martingale_diff_sum_le`,
  `lemma_martingale_simplified`, `spherical_martingale_simplified`: finite-$d$ $L^2$ bound and
  convergence in probability of $(1/d)\sum c_d^{n-1-k}(M_k - \tilde M_k)$.
* `oja_scaled_error_terms_tendstoInProb`, `spherical_scaled_error_terms_tendstoInProb`:
  $e^{\alpha t_d}$-scaled negligibility of cubic, martingale-error, and remainder sums.

## Source correspondence

* `sections/main_results.tex` (`thm:alpha0`, `thm:subcritical`),
  `sections/proofs.tex` (proof of `thm:alpha0`, `lemma:martingale_simplified`,
  proof of `thm:subcritical`, `lemma:exact_behavior_rho_subcritical`).
-/

public section

namespace Papers.arxiv_2607_23914

open MeasureTheory ProbabilityTheory Filter Topology Real TauCeti TauCeti.Probability
open scoped RealInnerProductSpace NNReal ENNReal

universe u

private lemma measurable_overlap_sf (sph : Bool) {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hv : Measurable vHat₀) (hX : ∀ j, Measurable (X j))
    (k : ℕ) : Measurable[streamingFiltration vHat₀ X hv hX k] (fun ω ↦
      if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
      else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) := by
  have hm_iter : Measurable[streamingFiltration vHat₀ X hv hX k] (fun ω ↦
      if sph then sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k
      else ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) := by
    cases sph
    · simpa only [Bool.false_eq_true, ↓reduceIte] using
        measurable_ojaIterate_streamingFiltration δ vHat₀ X hv hX k
    · simpa only [↓reduceIte] using
        measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hv hX k
  have hEq : (fun ω ↦ if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
      else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) = fun ω ↦
      ⟪((if sph then sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k
        else ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d)), v₀⟫ := by
    ext ω; cases sph <;> simp only [Bool.false_eq_true, ↓reduceIte, ojaOverlap_def,
      sphericalOjaOverlap_def]
  rw [hEq]
  let _ : MeasurableSpace Ω := streamingFiltration vHat₀ X hv hX k
  exact continuous_inner.measurable.comp
    ((continuous_subtype_val.measurable.comp hm_iter).prodMk measurable_const)

private lemma abs_variant_overlap_le_one (sph : Bool) {d : ℕ} (δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : |if sph then sphericalOjaOverlap δ v₀ vHat₀ X k else ojaOverlap δ v₀ vHat₀ X k| ≤ 1 :=
  by cases sph
     · exact abs_ojaOverlap_le_one δ hv₀ vHat₀ X k
     · exact abs_sphericalOjaOverlap_le_one δ hv₀ vHat₀ X k


/-! ### 3. Negative-Drift Failure (`thm:alpha0`) and Subcritical Phase (`thm:subcritical`) -/

private lemma variant_overlap_tendstoInProb_of_sq_bound (sph : Bool) {δ : ℝ}
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvm : ∀ d, Measurable (vHat₀ d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ d j, Measurable (X d j))
    {n : ℕ → ℕ} {g : {d : ℕ // 2 ≤ d} → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hbd : ∀ᶠ d in atTop, ∫ ω, (if sph then
        sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)
      else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)) ^ 2 ∂P d ≤ g d) :
    TendstoInProb P (fun d ω ↦ if sph then
        sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)
      else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)) atTop 0 := by
  refine tendstoInProb_of_tendsto_integral_sq
    (Eventually.of_forall fun d ↦ by
      simpa only [sub_zero] using integrable_pow_of_abs_le_one
        ((measurable_overlap_sf sph δ (v₀ d) (hvm d) (hXm d) (n d)).mono
          ((streamingFiltration (vHat₀ d) (X d) (hvm d) (hXm d)).le (n d)) le_rfl)
        (fun ω ↦ abs_variant_overlap_le_one sph δ (hv₀ d) _ _ (n d)) 2)
    (squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (by filter_upwards [hbd] with d hd; simpa only [sub_zero] using hd) hg)

private lemma variant_thm_alpha0 (sph : Bool) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hα : alpha θ δ < 0) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvm : ∀ d, Measurable (vHat₀ d))
    (hvl : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ d j, Measurable (X d j))
    (hXi : ∀ d, iIndepFun (X d) (P d))
    (hv0i : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hXl : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    (n : ℕ → ℕ) :
    TendstoInProb P (fun d ω ↦ if sph then
        sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)
      else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)) atTop 0 := by
  have hδ2 : 2 * θ ^ 2 < δ := by rw [alpha_def] at hα; nlinarith [hδ]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |alpha θ δ|)
  have hg : ∀ {C : ℝ}, Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ C / (d : ℝ)) atTop (𝓝 0) := fun {C} ↦
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop).comp tendsto_coe_dim_atTop
  cases sph
  · obtain ⟨C, _, hC⟩ := ojaOverlap_sq_moment_bound_neg_alpha.{u} hθ hδ hδ2
    refine variant_overlap_tendstoInProb_of_sq_bound false hv₀ hvm hXm (hg (C := C)) ?_
    filter_upwards [tendsto_coe_dim_atTop.eventually (eventually_ge_atTop N)] with d hd
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      hC d.2 (lt_of_lt_of_le hN (by exact_mod_cast hd))
        (hv₀ d) (hvm d) (hvl d) (hXm d) (hXi d) (hv0i d) (hXl d) (n d)
  · obtain ⟨C, _, hC⟩ := sphericalOjaOverlap_sq_moment_bound_neg_alpha.{u} hθ hδ hδ2
    refine variant_overlap_tendstoInProb_of_sq_bound true hv₀ hvm hXm (hg (C := C)) ?_
    filter_upwards [tendsto_coe_dim_atTop.eventually (eventually_ge_atTop N)] with d hd
    simpa only [↓reduceIte] using
      hC d.2 (lt_of_lt_of_le hN (by exact_mod_cast hd))
        (hv₀ d) (hvm d) (hvl d) (hXm d) (hXi d) (hv0i d) (hXl d) (n d)

/-- Formalization of `thm:alpha0` (`sections/main_results.tex:78-83`): when $\alpha < 0$
(equivalently $\delta > 2\theta^2$), the ordinary Oja overlap satisfies
$\langle \hat v_{n_d}, v_0 \rangle \stackrel{p}{\to} 0$ for any sample schedule $n_d$. -/
theorem thm_alpha0 {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hα : alpha θ δ < 0)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)] {P : ∀ d, Measure (Ω d)}
    [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    (n : ℕ → ℕ) :
    TendstoInProb P
      (fun d ω ↦ ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)) atTop 0 :=
  variant_thm_alpha0 false hθ hδ hα hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep hv₀_indep hX_law n

/-- Spherical Oja counterpart of `thm:alpha0`: when $\alpha < 0$,
$\langle \hat v_{n_d}^{\mathrm{sph}}, v_0 \rangle \stackrel{p}{\to} 0$ for any schedule $n_d$. -/
theorem thm_alpha0_spherical {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hα : alpha θ δ < 0)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)] {P : ∀ d, Measure (Ω d)}
    [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    (n : ℕ → ℕ) :
    TendstoInProb P
      (fun d ω ↦ sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)) atTop 0 :=
  variant_thm_alpha0 true hθ hδ hα hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep hv₀_indep hX_law n

private lemma variant_subcritical (sph : Bool) {θ δ γ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) (hγ_lt : γ < gammaStar θ δ)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvm : ∀ d, Measurable (vHat₀ d))
    (hvl : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ d j, Measurable (X d j))
    (hXi : ∀ d, iIndepFun (X d) (P d))
    (hv0i : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hXl : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ} (hγ : Tendsto (fun d : ℕ ↦ (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 γ)) :
    TendstoInProb P (fun d ω ↦ if sph then
        sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)
      else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)) atTop 0 := by
  have hα := alpha_pos hδ hδ2; have h2αγ := two_mul_alpha_mul_gammaStar hα.ne'
  have hsq : ∃ C > 0, ∀ d : {d : ℕ // 2 ≤ d}, ∫ ω, (if sph then
        sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)
      else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)) ^ 2 ∂P d ≤
        C * Real.exp (2 * alpha θ δ * (n d : ℝ) / (d : ℝ)) / (d : ℝ) := by
    cases sph
    · obtain ⟨C, hC_pos, hC⟩ := ojaOverlap_sq_moment_bound_pos_alpha.{u} hθ hδ hδ2
      exact ⟨C, hC_pos, fun d ↦ by
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hC d.2 (hv₀ d) (hvm d) (hvl d) (hXm d) (hXi d) (hv0i d) (hXl d) (n d)⟩
    · obtain ⟨C, hC_pos, hC⟩ := sphericalOjaOverlap_sq_moment_bound_pos_alpha.{u} hθ hδ hδ2
      exact ⟨C, hC_pos, fun d ↦ by
        simpa only [↓reduceIte] using
          hC d.2 (hv₀ d) (hvm d) (hvl d) (hXm d) (hXi d) (hv0i d) (hXl d) (n d)⟩
  obtain ⟨C, hC_pos, hC⟩ := hsq
  set γ₁ := (γ + gammaStar θ δ) / 2
  have hγ₁_lt : γ₁ < gammaStar θ δ := by linarith [show γ₁ = (γ + gammaStar θ δ) / 2 from rfl]
  have hγ₁_gt : γ < γ₁ := by linarith [show γ₁ = (γ + gammaStar θ δ) / 2 from rfl]
  have hexp_neg : 2 * alpha θ δ * γ₁ - 1 < 0 := by
    linarith [mul_lt_mul_of_pos_left hγ₁_lt (mul_pos two_pos hα)]
  have hg : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ C * (d : ℝ) ^ (2 * alpha θ δ * γ₁ - 1))
      atTop (𝓝 0) := by
    have hr := (tendsto_rpow_neg_atTop (show 0 < -(2 * alpha θ δ * γ₁ - 1) by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_coe_dim_atTop)
    have hr' : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ (d : ℝ) ^ (2 * alpha θ δ * γ₁ - 1))
        atTop (𝓝 0) :=
      hr.congr fun d ↦ by simp only [Function.comp_def, neg_neg]
    simpa only [mul_zero] using hr'.const_mul C
  refine variant_overlap_tendstoInProb_of_sq_bound sph hv₀ hvm hXm hg ?_
  filter_upwards [(hγ.comp tendsto_coe_dim_atTop).eventually (gt_mem_nhds hγ₁_gt),
    tendsto_coe_dim_atTop.eventually (eventually_ge_atTop 3)] with d hnd hd3
  change (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) < γ₁ at hnd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < (d : ℕ))
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < (d : ℕ)))
  have hexp_arg : 2 * alpha θ δ * (n d : ℝ) / (d : ℝ) ≤ 2 * alpha θ δ * γ₁ * Real.log (d : ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (((div_lt_iff₀ (mul_pos hd_pos hlog)).mp hnd).le) (by positivity : 0 ≤ 2 * alpha θ δ))
      hd_pos.le).trans_eq (by field_simp [hd_pos.ne'])
  calc _ ≤ C * Real.exp (2 * alpha θ δ * (n d : ℝ) / (d : ℝ)) / (d : ℝ) := hC d
    _ ≤ C * Real.exp (2 * alpha θ δ * γ₁ * Real.log (d : ℝ)) / (d : ℝ) := by gcongr
    _ = C * (d : ℝ) ^ (2 * alpha θ δ * γ₁ - 1) := by
        rw [mul_div_assoc, Real.rpow_sub hd_pos, Real.rpow_one, Real.rpow_def_of_pos hd_pos,
          mul_comm (Real.log (d : ℝ))]

/-- Formalization of `thm:subcritical` (`sections/main_results.tex:95-100`): when $\alpha > 0$
and $n_d / (d \log d) \to \gamma < \gamma_*$, the ordinary Oja overlap satisfies
$\rho_{n_d} \stackrel{p}{\to} 0$. -/
theorem thm_subcritical {θ δ γ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    (hγ_lt : γ < gammaStar θ δ) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ} (hγ : Tendsto (fun d : ℕ ↦ (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 γ)) :
    TendstoInProb P
      (fun d ω ↦ ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)) atTop 0 :=
  variant_subcritical false hθ hδ hδ2 hγ_lt hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
    hv₀_indep hX_law hγ

/-- Spherical Oja counterpart of `thm:subcritical`: when $\alpha > 0$ and
$n_d / (d \log d) \to \gamma < \gamma_*$, $\rho_{n_d}^{\mathrm{sph}} \stackrel{p}{\to} 0$. -/
theorem spherical_subcritical {θ δ γ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    (hγ_lt : γ < gammaStar θ δ) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ} (hγ : Tendsto (fun d : ℕ ↦ (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 γ)) :
    TendstoInProb P
      (fun d ω ↦ sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)) atTop 0 :=
  variant_subcritical true hθ hδ hδ2 hγ_lt hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
    hv₀_indep hX_law hγ

/-! ### 4. Martingale Simplification (`lemma:martingale_simplified`) -/

private lemma integral_sq_martingale_diff_sum_abstract {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 2 ≤ d)
    {α K₂ CS : ℝ} (hα : 0 < α) (hK₂ : 0 ≤ K₂) (hCS : 0 ≤ CS) {ρ S QS : ℕ → Ω → ℝ}
    (hρ_F : ∀ k, Measurable[ℱ k] (ρ k)) (hρ_le : ∀ k ω, |ρ k ω| ≤ 1)
    (hS_F : ∀ k, Measurable[ℱ (k + 1)] (S k)) (hS_env : ∀ k ω, |S k ω| ≤ |ρ k ω| * QS k ω)
    (horth : ∀ k (Z : Ω → ℝ), Measurable[ℱ k] Z → (∃ B, ∀ ω, |Z ω| ≤ B) → ∫ ω, Z ω * S k ω ∂P = 0)
    (hind : ∀ k, IndepFun (fun ω ↦ ρ k ω ^ 2) (fun ω ↦ QS k ω ^ 2) P)
    (hQS2 : ∀ k, Integrable (fun ω ↦ QS k ω ^ 2) P ∧ ∫ ω, QS k ω ^ 2 ∂P ≤ CS)
    (hρ2 : ∀ k, ∫ ω, ρ k ω ^ 2 ∂P ≤ K₂ * Real.exp (2 * α * (k : ℝ) / (d : ℝ)) / (d : ℝ)) (n : ℕ) :
    Integrable (fun ω ↦ ((1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
      (1 + α / (d : ℝ)) ^ (n - 1 - k) * S k ω) ^ 2) P ∧
    ∫ ω, ((1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
        (1 + α / (d : ℝ)) ^ (n - 1 - k) * S k ω) ^ 2 ∂P ≤
      (K₂ * CS) * (n : ℝ) * Real.exp (2 * α * (n : ℝ) / (d : ℝ)) / (d : ℝ) ^ 3 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hS2 : ∀ k, Integrable (fun ω ↦ S k ω ^ 2) P ∧
      ∫ ω, S k ω ^ 2 ∂P ≤ CS * K₂ * Real.exp (2 * α * (k : ℝ) / (d : ℝ)) / (d : ℝ) := fun k ↦ by
    have hρ2_i : Integrable (fun ω ↦ ρ k ω ^ 2) P :=
      integrable_pow_of_abs_le_one ((hρ_F k).mono (ℱ.le k) le_rfl) (hρ_le k) 2
    have hprod := (hind k).integrable_mul hρ2_i (hQS2 k).1
    have hpt : ∀ ω, S k ω ^ 2 ≤ ρ k ω ^ 2 * QS k ω ^ 2 := fun ω ↦ by
      rw [← sq_abs (S k ω)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hS_env k ω) 2).trans_eq (by rw [mul_pow, sq_abs])
    have hS2_i : Integrable (fun ω ↦ S k ω ^ 2) P :=
      hprod.mono' (((hS_F k).mono (ℱ.le _) le_rfl).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
    refine ⟨hS2_i, (integral_mono hS2_i hprod hpt).trans ?_⟩
    simp only [Pi.mul_apply]
    rw [(hind k).integral_fun_mul_eq_mul_integral hρ2_i.aestronglyMeasurable
      (hQS2 k).1.aestronglyMeasurable]
    exact (mul_le_mul (hρ2 k) (hQS2 k).2 (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (QS k ω))
      (by positivity)).trans_eq (by ring)
  let w : ℕ → ℝ := fun k ↦ (1 + α / (d : ℝ)) ^ (n - 1 - k)
  obtain ⟨hsum_i, hsum_eq⟩ := integral_sq_sum_martingale_eq ℱ S w hS_F (fun k ↦ (hS2 k).1) horth n
  have hsc : (fun ω ↦ ((1 / (d : ℝ)) * ∑ k ∈ Finset.range n, w k * S k ω) ^ 2) =
      fun ω ↦ (1 / (d : ℝ) ^ 2) * (∑ k ∈ Finset.range n, w k * S k ω) ^ 2 := funext fun _ ↦ by ring
  rw [hsc]; refine ⟨hsum_i.const_mul _, ?_⟩; rw [integral_const_mul, hsum_eq]
  have hterm : ∀ k ∈ Finset.range n, w k ^ 2 * (∫ ω, S k ω ^ 2 ∂P) ≤
      CS * K₂ * Real.exp (2 * α * (n : ℝ) / (d : ℝ)) / (d : ℝ) := fun k hk ↦ by
    have hkn : k < n := Finset.mem_range.mp hk
    have hw2 : w k ^ 2 ≤ Real.exp (2 * α * ((n - 1 - k : ℕ) : ℝ) / (d : ℝ)) := by
      have h2 := pow_le_pow_left₀ (by positivity) (one_add_div_pow_le_exp hα hd_pos (n - 1 - k)) 2
      rwa [← Real.exp_nat_mul, show (2 : ℕ) * (α * ((n - 1 - k : ℕ) : ℝ) / (d : ℝ)) =
        2 * α * ((n - 1 - k : ℕ) : ℝ) / (d : ℝ) by push_cast; ring] at h2
    have hexp : Real.exp (2 * α * ((n - 1 - k : ℕ) : ℝ) / (d : ℝ)) *
        Real.exp (2 * α * (k : ℝ) / (d : ℝ)) ≤ Real.exp (2 * α * (n : ℝ) / (d : ℝ)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hadd : ((n - 1 - k : ℕ) : ℝ) + (k : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : n - 1 - k + k ≤ n)
      rw [show 2 * α * ((n - 1 - k : ℕ) : ℝ) / (d : ℝ) + 2 * α * (k : ℝ) / (d : ℝ) =
        2 * α * (((n - 1 - k : ℕ) : ℝ) + (k : ℝ)) / (d : ℝ) by ring]; gcongr
    calc w k ^ 2 * (∫ ω, S k ω ^ 2 ∂P)
        ≤ Real.exp (2 * α * ((n - 1 - k : ℕ) : ℝ) / (d : ℝ)) *
            (CS * K₂ * Real.exp (2 * α * (k : ℝ) / (d : ℝ)) / (d : ℝ)) :=
          mul_le_mul hw2 (hS2 k).2 (integral_nonneg fun _ ↦ sq_nonneg _) (Real.exp_pos _).le
      _ = (CS * K₂ / (d : ℝ)) * (Real.exp (2 * α * ((n - 1 - k : ℕ) : ℝ) / (d : ℝ)) *
            Real.exp (2 * α * (k : ℝ) / (d : ℝ))) := by ring
      _ ≤ (CS * K₂ / (d : ℝ)) * Real.exp (2 * α * (n : ℝ) / (d : ℝ)) := by gcongr
      _ = CS * K₂ * Real.exp (2 * α * (n : ℝ) / (d : ℝ)) / (d : ℝ) := by ring
  have hsum_le : ∑ k ∈ Finset.range n, w k ^ 2 * (∫ ω, S k ω ^ 2 ∂P) ≤
      (n : ℝ) * (CS * K₂ * Real.exp (2 * α * (n : ℝ) / (d : ℝ)) / (d : ℝ)) :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  calc (1 / (d : ℝ) ^ 2) * ∑ k ∈ Finset.range n, w k ^ 2 * (∫ ω, S k ω ^ 2 ∂P)
      ≤ (1 / (d : ℝ) ^ 2) *
          ((n : ℝ) * (CS * K₂ * Real.exp (2 * α * (n : ℝ) / (d : ℝ)) / (d : ℝ))) := by gcongr
    _ = (K₂ * CS) * (n : ℝ) * Real.exp (2 * α * (n : ℝ) / (d : ℝ)) / (d : ℝ) ^ 3 := by ring

/-- Explicit finite-$d$ $L^2$ bound for the ordinary Oja martingale difference error sum
$(1/d) \sum_{k=0}^{n-1} c_d^{n-1-k}(M_k - \tilde M_k)$. -/
theorem integral_sq_martingale_diff_sum_le {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ n : ℕ,
      Integrable (fun ω ↦ ((1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
        (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
          (ojaMartingaleDiff hd θ δ v₀ (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) -
            ojaSimpleMartingaleDiff hd δ v₀ (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k)
              (X k ω))) ^ 2) P ∧
      ∫ ω, ((1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
        (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
          (ojaMartingaleDiff hd θ δ v₀ (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) -
            ojaSimpleMartingaleDiff hd δ v₀ (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k)
              (X k ω))) ^ 2 ∂P ≤
        C * (n : ℝ) * Real.exp (2 * alpha θ δ * (n : ℝ) / (d : ℝ)) / (d : ℝ) ^ 3 := by
  obtain ⟨K₂, hK₂, hρ2⟩ := ojaOverlap_sq_moment_bound_pos_alpha.{u} hθ hδ hδ2
  obtain ⟨CS, hCS, hQS2⟩ := ojaMartingaleDiffSubEnv_moment_bound.{u} θ δ 2
  refine ⟨K₂ * CS, mul_pos hK₂ hCS, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl n
  have hq : Measurable fun q : ℝ × ℝ × ℝ ↦ (|q.1|, |q.2.1|, q.2.2 / (d : ℝ)) := by fun_prop
  exact integral_sq_martingale_diff_sum_abstract (ℱ := streamingFiltration vHat₀ X hvm hXm)
    hd (alpha_pos hδ hδ2) hK₂.le hCS.le (fun k ↦ measurable_overlap_sf false δ v₀ hvm hXm k)
    (fun k ω ↦ abs_ojaOverlap_le_one δ hv₀ _ _ k)
    (fun k ↦ (measurable_ojaMartingaleDiff hd θ δ v₀ hvm hXm k).sub
      (measurable_ojaSimpleMartingaleDiff hd δ v₀ hvm hXm k))
    (fun k ω ↦ by rw [ojaOverlap_def]; exact abs_ojaMartingaleDiff_sub_simple_le hd θ δ hv₀ _ _)
    (fun k Z hZm hZb ↦ integral_mul_ojaMartingaleDiff_sub_simple_eq_zero hd θ δ hv₀ hvm hXm hXi
      hv0i (hXl k) hZm hZb)
    (fun k ↦ (indepFun_past_triple hd θ hv₀ hvm hXm hXi hv0i (hXl k)
      (measurable_ojaIterate_streamingFiltration δ vHat₀ X hvm hXm k)
      ((measurable_overlap_sf false δ v₀ hvm hXm k).pow_const 2)).comp
        measurable_id (((measurable_ojaMartingaleDiffSubEnv θ δ).comp hq).pow_const 2))
    (fun k ↦ hQS2 hd hv₀ hvm hXm hXi hv0i k (hXl k))
    (fun k ↦ hρ2 hd hv₀ hvm hvl hXm hXi hv0i hXl k) n

/-- Explicit finite-$d$ $L^2$ bound for the spherical Oja martingale difference error sum
$(1/d) \sum_{k=0}^{n-1} c_d^{n-1-k}(M_k^{\mathrm{sph}} - \tilde M_k^{\mathrm{sph}})$. -/
theorem integral_sq_spherical_martingale_diff_sum_le {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ n : ℕ,
      Integrable (fun ω ↦ ((1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
        (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
          (sphericalOjaMartingaleDiff hd θ δ v₀
              (sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) -
            sphericalOjaSimpleMartingaleDiff hd δ v₀
              (sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω))) ^ 2) P ∧
      ∫ ω, ((1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
        (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
          (sphericalOjaMartingaleDiff hd θ δ v₀
              (sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) -
            sphericalOjaSimpleMartingaleDiff hd δ v₀
              (sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω))) ^ 2 ∂P ≤
        C * (n : ℝ) * Real.exp (2 * alpha θ δ * (n : ℝ) / (d : ℝ)) / (d : ℝ) ^ 3 := by
  obtain ⟨K₂, hK₂, hρ2⟩ := sphericalOjaOverlap_sq_moment_bound_pos_alpha.{u} hθ hδ hδ2
  obtain ⟨CS, hCS, hQS2⟩ := sphericalOjaMartingaleDiffSubEnv_moment_bound.{u} θ δ 2
  refine ⟨K₂ * CS, mul_pos hK₂ hCS, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl n
  let ℱ := streamingFiltration vHat₀ X hvm hXm
  have hq : Measurable fun q : ℝ × ℝ × ℝ ↦ (|q.1|, |q.2.1|, q.2.2 / (d : ℝ)) := by fun_prop
  have hsimple_m : ∀ k, Measurable[ℱ (k + 1)] (fun ω ↦ sphericalOjaSimpleMartingaleDiff hd δ v₀
      (sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) := fun k ↦ by
    have hEq : (fun ω ↦ sphericalOjaSimpleMartingaleDiff hd δ v₀
        (sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) = fun ω ↦ δ * ⟪X k ω, v₀⟫ *
        ⟪X k ω, orthoUnitVec hd v₀ (sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k)⟫ :=
      funext fun ω ↦ sphericalOjaSimpleMartingaleDiff_def hd δ v₀ _ _
    rw [hEq]
    have hXk := measurable_sample_streamingFiltration vHat₀ X hvm hXm (Nat.lt_succ_self k)
    have huk := (measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvm hXm k).mono
      (ℱ.mono (Nat.le_succ k)) le_rfl
    exact ((continuous_inner.measurable.comp (hXk.prodMk measurable_const)).const_mul δ).mul
      (continuous_inner.measurable.comp (hXk.prodMk ((measurable_orthoUnitVec hd v₀).comp huk)))
  have hSubEnv_m : Measurable fun p : ℝ × ℝ × ℝ ↦
      sphericalOjaMartingaleDiffSubEnv θ δ p.1 p.2.1 p.2.2 := by
    have hEq : (fun p : ℝ × ℝ × ℝ ↦ sphericalOjaMartingaleDiffSubEnv θ δ p.1 p.2.1 p.2.2) =
        fun p ↦ sphericalOjaMartingaleEnv θ δ p.1 p.2.1 p.2.2 :=
      funext fun p ↦ by rw [sphericalOjaMartingaleDiffSubEnv_def, sphericalOjaMartingaleEnv_def]
    rw [hEq]; exact measurable_sphericalOjaMartingaleEnv θ δ
  exact integral_sq_martingale_diff_sum_abstract (ℱ := ℱ) hd (alpha_pos hδ hδ2) hK₂.le hCS.le
    (fun k ↦ measurable_overlap_sf true δ v₀ hvm hXm k)
    (fun k ω ↦ abs_sphericalOjaOverlap_le_one δ hv₀ _ _ k)
    (fun k ↦ (measurable_sphericalOjaMartingaleDiff hd θ δ v₀ hvm hXm k).sub (hsimple_m k))
    (fun k ω ↦ by
      rw [sphericalOjaOverlap_def]
      exact abs_sphericalOjaMartingaleDiff_sub_simple_le hd θ δ hv₀ _ _)
    (fun k Z hZm hZb ↦ integral_mul_sphericalOjaMartingaleDiff_sub_simple_eq_zero hd θ δ hv₀ hvm
      hXm hXi hv0i (hXl k) hZm hZb)
    (fun k ↦ (indepFun_past_triple hd θ hv₀ hvm hXm hXi hv0i (hXl k)
      (measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvm hXm k)
      ((measurable_overlap_sf true δ v₀ hvm hXm k).pow_const 2)).comp
        measurable_id ((hSubEnv_m.comp hq).pow_const 2))
    (fun k ↦ hQS2 hd hv₀ hvm hXm hXi hv0i (hXl k))
    (fun k ↦ hρ2 hd hv₀ hvm hvl hXm hXi hv0i hXl k) n

private lemma tendstoInProb_of_martingale_diff_bound {θ δ C : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    (hC : 0 < C) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)] {n : ℕ → ℕ}
    (hlim : Filter.limsup (fun d : ℕ ↦
      ((n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) : EReal)) atTop ≤ (gammaStar θ δ : EReal))
    {F : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → ℝ}
    (hF : ∀ d, Integrable (fun ω ↦ F d ω ^ 2) (P d) ∧
      ∫ ω, F d ω ^ 2 ∂P d ≤
        C * (n d : ℝ) * Real.exp (2 * alpha θ δ * (n d : ℝ) / (d : ℝ)) / (d : ℝ) ^ 3) :
    TendstoInProb P F atTop 0 := by
  have hα := alpha_pos hδ hδ2; have hγ := gammaStar_pos hδ hδ2
  have h2αγ := two_mul_alpha_mul_gammaStar hα.ne'
  have hev_nat : ∀ᶠ d : ℕ in atTop,
      (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) < (3 / 2 : ℝ) * gammaStar θ δ := by
    have hlt : (gammaStar θ δ : EReal) < (((3 / 2 : ℝ) * gammaStar θ δ : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    filter_upwards [Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hlt)] with d hd
    exact EReal.coe_lt_coe_iff.mp hd
  have hdom : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
      C * ((3 / 2 : ℝ) * gammaStar θ δ) * (Real.log (d : ℝ) / (d : ℝ) ^ ((1 : ℝ) / 2)))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
        Real.log (d : ℝ) / (d : ℝ) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
      (((isLittleO_log_rpow_atTop
        (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).comp tendsto_coe_dim_atTop).congr fun _ ↦ rfl
    simpa only [mul_zero] using hbase.const_mul (C * ((3 / 2 : ℝ) * gammaStar θ δ))
  refine tendstoInProb_of_tendsto_integral_sq
    (Eventually.of_forall fun d ↦ by simpa only [sub_zero] using (hF d).1)
    (squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hdom)
  filter_upwards [tendsto_coe_dim_atTop.eventually hev_nat,
    tendsto_coe_dim_atTop.eventually (eventually_ge_atTop 3)] with d hnd hd3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < (d : ℕ))
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < (d : ℕ)))
  have hn_le : (n d : ℝ) ≤ (3 / 2 : ℝ) * gammaStar θ δ * ((d : ℝ) * Real.log (d : ℝ)) :=
    ((div_lt_iff₀ (mul_pos hd_pos hlog)).mp hnd).le
  have hexp_le : Real.exp (2 * alpha θ δ * (n d : ℝ) / (d : ℝ)) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hd_pos]; refine Real.exp_le_exp.mpr ?_
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn_le (by positivity : 0 ≤ 2 * alpha θ δ)) hd_pos.le).trans_eq ?_
    calc 2 * alpha θ δ * ((3 / 2 : ℝ) * gammaStar θ δ * ((d : ℝ) * Real.log (d : ℝ))) / (d : ℝ)
        = (2 * alpha θ δ * gammaStar θ δ) * (Real.log (d : ℝ) * (3 / 2 : ℝ)) := by
          field_simp [hd_pos.ne']
      _ = Real.log (d : ℝ) * ((3 : ℝ) / 2) := by rw [h2αγ, one_mul]
  have hpow : (d : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / (d : ℝ) ^ 3 = 1 / (d : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (d : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) ^ ((5 : ℝ) / 2) :=
      calc (d : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2)
          = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ ((5 : ℝ) / 2) := by rw [← Real.rpow_add hd_pos]; norm_num
    rw [h1, ← Real.rpow_natCast (d : ℝ) 3,
      div_eq_div_iff (Real.rpow_pos_of_pos hd_pos _).ne' (Real.rpow_pos_of_pos hd_pos _).ne',
      one_mul, ← Real.rpow_add hd_pos]; congr 1; norm_num
  simp only [sub_zero]
  calc ∫ ω, F d ω ^ 2 ∂P d
      ≤ C * (n d : ℝ) * Real.exp (2 * alpha θ δ * (n d : ℝ) / (d : ℝ)) / (d : ℝ) ^ 3 := (hF d).2
    _ ≤ C * ((3 / 2 : ℝ) * gammaStar θ δ * ((d : ℝ) * Real.log (d : ℝ))) *
          (d : ℝ) ^ ((3 : ℝ) / 2) / (d : ℝ) ^ 3 := by gcongr
    _ = C * ((3 / 2 : ℝ) * gammaStar θ δ) * Real.log (d : ℝ) *
          ((d : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / (d : ℝ) ^ 3) := by ring
    _ = C * ((3 / 2 : ℝ) * gammaStar θ δ) * (Real.log (d : ℝ) / (d : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [hpow]; ring

/-- Formalization of `lemma:martingale_simplified` (`sections/proofs.tex:148-177`): when
$\alpha > 0$ and $\limsup_{d \to \infty} n_d / (d \log d) \le \gamma_*$, the weighted martingale
error sum $(1/d) \sum_{k=0}^{n_d - 1} c_d^{n_d - 1 - k}(M_k - \tilde M_k)$ converges to $0$ in
probability. -/
theorem lemma_martingale_simplified {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)] {P : ∀ d, Measure (Ω d)}
    [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ} (hlim : Filter.limsup
      (fun d : ℕ ↦ ((n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) : EReal)) atTop ≤
      (gammaStar θ δ : EReal)) :
    TendstoInProb P (fun d ω ↦
      (1 / (d : ℝ)) * ∑ k ∈ Finset.range (n d), (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) *
        (ojaMartingaleDiff d.2 θ δ (v₀ d)
            (ojaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω) -
          ojaSimpleMartingaleDiff d.2 δ (v₀ d)
            (ojaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))) atTop 0 := by
  obtain ⟨C, hC_pos, hC⟩ := integral_sq_martingale_diff_sum_le.{u} hθ hδ hδ2
  exact tendstoInProb_of_martingale_diff_bound hδ hδ2 hC_pos hlim fun d ↦
    hC d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d) (hX_indep d)
      (hv₀_indep d) (hX_law d) (n d)

/-- Spherical Oja counterpart of `lemma:martingale_simplified`: when $\alpha > 0$ and
$\limsup_{d \to \infty} n_d / (d \log d) \le \gamma_*$, the weighted spherical martingale error
sum converges to $0$ in probability. -/
theorem spherical_martingale_simplified {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ} (hlim : Filter.limsup
      (fun d : ℕ ↦ ((n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) : EReal)) atTop ≤
      (gammaStar θ δ : EReal)) :
    TendstoInProb P (fun d ω ↦
      (1 / (d : ℝ)) * ∑ k ∈ Finset.range (n d), (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) *
        (sphericalOjaMartingaleDiff d.2 θ δ (v₀ d)
            (sphericalOjaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω) -
          sphericalOjaSimpleMartingaleDiff d.2 δ (v₀ d)
            (sphericalOjaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))) atTop 0 := by
  obtain ⟨C, hC_pos, hC⟩ := integral_sq_spherical_martingale_diff_sum_le.{u} hθ hδ hδ2
  exact tendstoInProb_of_martingale_diff_bound hδ hδ2 hC_pos hlim fun d ↦
    hC d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d) (hX_indep d)
      (hv₀_indep d) (hX_law d) (n d)

/-! ### 5. Scaled Error-Term Negligibility (`lemma:exact_behavior_rho_subcritical`) -/

private lemma integral_abs_weighted_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℝ} {n : ℕ} {w : ℕ → ℝ} {f : ℕ → Ω → ℝ} (hw : ∀ k ∈ Finset.range n, 0 ≤ w k)
    (hf : ∀ k ∈ Finset.range n, Integrable (f k) P) :
    Integrable (fun ω ↦ |s * ∑ k ∈ Finset.range n, w k * f k ω|) P ∧
    ∫ ω, |s * ∑ k ∈ Finset.range n, w k * f k ω| ∂P ≤
      |s| * ∑ k ∈ Finset.range n, w k * ∫ ω, |f k ω| ∂P := by
  have h1 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ w k * f k ω) P :=
    fun k hk ↦ (hf k hk).const_mul (w k)
  have h2 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ w k * |f k ω|) P :=
    fun k hk ↦ (hf k hk).abs.const_mul (w k)
  have hL : Integrable (fun ω ↦ |s * ∑ k ∈ Finset.range n, w k * f k ω|) P :=
    ((integrable_finsetSum _ h1).const_mul s).abs
  refine ⟨hL, (integral_mono hL ((integrable_finsetSum _ h2).const_mul |s|) fun ω ↦ by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk ↦ ?_)) (abs_nonneg s)
    rw [abs_mul, abs_of_nonneg (hw k hk)]).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum _ h2]
  exact congrArg (|s| * ·) (Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _)

private lemma scaled_error_terms_abstract {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {ρ M Mtilde R : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → ℝ}
    {C₃ CS CR : ℝ} (hC₃ : 0 < C₃) (hCS : 0 < CS) (hCR : 0 < CR)
    (hunfold : ∀ (d : {d : ℕ // 2 ≤ d}) (n : ℕ) (ω : Ω d),
      ρ d n ω - (1 + alpha θ δ / (d : ℝ)) ^ n * ρ d 0 ω -
        (1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) * Mtilde d k ω =
      -(beta θ δ / (d : ℝ)) * ∑ k ∈ Finset.range n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) * ρ d k ω ^ 3 +
        (1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) * (M d k ω - Mtilde d k ω) +
        (1 / (d : ℝ) ^ 2) * ∑ k ∈ Finset.range n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) * R d k ω)
    (hρ_meas : ∀ (d : {d : ℕ // 2 ≤ d}) (k : ℕ), Measurable (ρ d k))
    (hρ_le : ∀ (d : {d : ℕ // 2 ≤ d}) (k : ℕ) (ω : Ω d), |ρ d k ω| ≤ 1)
    (hρ3 : ∀ (d : {d : ℕ // 2 ≤ d}) (k : ℕ), ∫ ω, |ρ d k ω| ^ 3 ∂P d ≤
      C₃ * Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ ((3 : ℝ) / 2))
    (hS : ∀ (d : {d : ℕ // 2 ≤ d}) (n : ℕ),
      Integrable (fun ω ↦ ((1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
        (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) * (M d k ω - Mtilde d k ω)) ^ 2) (P d) ∧
      ∫ ω, ((1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
        (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) * (M d k ω - Mtilde d k ω)) ^ 2 ∂P d ≤
        CS * (n : ℝ) * Real.exp (2 * alpha θ δ * (n : ℝ) / (d : ℝ)) / (d : ℝ) ^ 3)
    (hR_meas : ∀ (d : {d : ℕ // 2 ≤ d}) (k : ℕ), Measurable (R d k))
    (hR1 : ∀ (d : {d : ℕ // 2 ≤ d}) (k : ℕ),
      Integrable (fun ω ↦ |R d k ω|) (P d) ∧ ∫ ω, |R d k ω| ∂P d ≤ CR)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop) {n : ℕ → ℕ}
    (hn : ∀ᶠ d : ℕ in atTop,
      |(n d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ))| ≤ 1) :
    TendstoInProb P (fun d ω ↦
      Real.exp (alpha θ δ * t d) *
        (ρ d (n d) ω - (1 + alpha θ δ / (d : ℝ)) ^ (n d) * ρ d 0 ω -
          (1 / (d : ℝ)) * ∑ k ∈ Finset.range (n d),
            (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * Mtilde d k ω)) atTop 0 := by
  have hα := alpha_pos hδ hδ2; have hβ := beta_pos hθ hδ; have hγ := gammaStar_pos hδ hδ2
  have hαγ : alpha θ δ * gammaStar θ δ = 1 / 2 := by linarith [two_mul_alpha_mul_gammaStar hα.ne']
  have ht_dim : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ t d) atTop atTop :=
    ht_top.comp tendsto_coe_dim_atTop
  have hαn_le : ∀ᶠ d : {d : ℕ // 2 ≤ d} in atTop,
      alpha θ δ * (n d : ℝ) / (d : ℝ) ≤
        Real.log (d : ℝ) / 2 - alpha θ δ * t d + alpha θ δ / 2 := by
    filter_upwards [tendsto_coe_dim_atTop.eventually hn] with d hnd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < (d : ℕ))
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (n d : ℝ) ≤ gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ) + 1 by
        linarith [(abs_le.mp hnd).2]) hα.le) hd_pos.le
    have hαd : alpha θ δ / (d : ℝ) ≤ alpha θ δ / 2 :=
      div_le_div_of_nonneg_left hα.le (by norm_num) (by exact_mod_cast d.2)
    have heq : alpha θ δ * (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ) + 1) /
        (d : ℝ) = Real.log (d : ℝ) / 2 - alpha θ δ * t d + alpha θ δ / (d : ℝ) :=
      calc _ = (alpha θ δ * gammaStar θ δ) * Real.log (d : ℝ) - alpha θ δ * t d +
              alpha θ δ / (d : ℝ) := by field_simp [hd_pos.ne']
        _ = _ := by rw [hαγ]; ring
    linarith
  have hn_ub : ∀ᶠ d : {d : ℕ // 2 ≤ d} in atTop,
      (n d : ℝ) ≤ (gammaStar θ δ + 1) * (d : ℝ) * Real.log (d : ℝ) := by
    filter_upwards [tendsto_coe_dim_atTop.eventually hn, ht_dim.eventually (Ioi_mem_atTop 0),
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp
        tendsto_coe_dim_atTop).eventually (Ici_mem_atTop 1)] with d hnd htd hlog1
    change 1 ≤ Real.log (d : ℝ) at hlog1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < (d : ℕ))
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ (d : ℕ))
    nlinarith [(abs_le.mp hnd).2, mul_pos htd hd_pos]
  let T1 : ∀ d, Ω d → ℝ := fun d ω ↦ (Real.exp (alpha θ δ * t d) * -(beta θ δ / (d : ℝ))) *
    ∑ k ∈ Finset.range (n d), (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * ρ d k ω ^ 3
  let T2 : ∀ d, Ω d → ℝ := fun d ω ↦ Real.exp (alpha θ δ * t d) *
    ((1 / (d : ℝ)) * ∑ k ∈ Finset.range (n d),
      (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * (M d k ω - Mtilde d k ω))
  let T3 : ∀ d, Ω d → ℝ := fun d ω ↦ (Real.exp (alpha θ δ * t d) * (1 / (d : ℝ) ^ 2)) *
    ∑ k ∈ Finset.range (n d), (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * R d k ω
  have hT1 : TendstoInProb P T1 atTop 0 := by
    have hw : ∀ d, Integrable (fun ω ↦ |T1 d ω|) (P d) ∧
        ∫ ω, |T1 d ω| ∂P d ≤ |Real.exp (alpha θ δ * t d) * -(beta θ δ / (d : ℝ))| *
          ∑ k ∈ Finset.range (n d),
            (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * ∫ ω, |ρ d k ω ^ 3| ∂P d := fun d ↦
      integral_abs_weighted_sum_le (fun _ _ ↦ pow_nonneg (by positivity) _)
        (fun k _ ↦ integrable_pow_of_abs_le_one (hρ_meas d k) (hρ_le d k) 3)
    have hT1_dom : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
        (beta θ δ * C₃ * Real.exp (3 * alpha θ δ / 2) / (2 * alpha θ δ)) *
          Real.exp (-(2 * alpha θ δ * t d))) atTop (𝓝 0) := by
      have hbase : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
          Real.exp (-(2 * alpha θ δ * t d))) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (ht_dim.const_mul_atTop (mul_pos two_pos hα)))).congr fun _ ↦ rfl
      simpa only [mul_zero] using
        hbase.const_mul (beta θ δ * C₃ * Real.exp (3 * alpha θ δ / 2) / (2 * alpha θ δ))
    refine tendstoInProb_of_tendsto_integral_abs
      (Eventually.of_forall fun d ↦ by simpa only [sub_zero] using (hw d).1)
      (squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        ?_ hT1_dom)
    filter_upwards [hαn_le] with d hnd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < (d : ℕ))
    have hd32 : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hd_pos _
    have hsum : ∑ k ∈ Finset.range (n d),
        (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * ∫ ω, |ρ d k ω ^ 3| ∂P d ≤
        (C₃ * Real.exp (alpha θ δ * (n d : ℝ) / (d : ℝ)) / (d : ℝ) ^ ((3 : ℝ) / 2)) *
          ∑ k ∈ Finset.range (n d), Real.exp (2 * alpha θ δ / (d : ℝ) * (k : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkn : k < n d := Finset.mem_range.mp hk
      simp_rw [abs_pow]
      have hexp : Real.exp (alpha θ δ * ((n d - 1 - k : ℕ) : ℝ) / (d : ℝ)) *
          Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ)) ≤
          Real.exp (alpha θ δ * (n d : ℝ) / (d : ℝ)) *
            Real.exp (2 * alpha θ δ / (d : ℝ) * (k : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hsub : ((n d - 1 - k : ℕ) : ℝ) + (k : ℝ) ≤ (n d : ℝ) := by
          exact_mod_cast (by omega : n d - 1 - k + k ≤ n d)
        have hm : alpha θ δ * ((n d - 1 - k : ℕ) : ℝ) / (d : ℝ) ≤
            alpha θ δ * ((n d : ℝ) - (k : ℝ)) / (d : ℝ) := by gcongr; linarith
        linarith [show alpha θ δ * ((n d : ℝ) - (k : ℝ)) / (d : ℝ) +
          3 * alpha θ δ * (k : ℝ) / (d : ℝ) =
          alpha θ δ * (n d : ℝ) / (d : ℝ) + 2 * alpha θ δ / (d : ℝ) * (k : ℝ) by ring]
      calc (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * ∫ ω, |ρ d k ω| ^ 3 ∂P d
          ≤ Real.exp (alpha θ δ * ((n d - 1 - k : ℕ) : ℝ) / (d : ℝ)) *
              (C₃ * Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul (one_add_div_pow_le_exp hα hd_pos _) (hρ3 d k)
              (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3) (Real.exp_pos _).le
        _ = (C₃ / (d : ℝ) ^ ((3 : ℝ) / 2)) *
              (Real.exp (alpha θ δ * ((n d - 1 - k : ℕ) : ℝ) / (d : ℝ)) *
                Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ))) := by ring
        _ ≤ (C₃ / (d : ℝ) ^ ((3 : ℝ) / 2)) * (Real.exp (alpha θ δ * (n d : ℝ) / (d : ℝ)) *
              Real.exp (2 * alpha θ δ / (d : ℝ) * (k : ℝ))) := by gcongr
        _ = _ := by ring
    have h3e : Real.exp (alpha θ δ * t d) * Real.exp (alpha θ δ * (n d : ℝ) / (d : ℝ)) *
        Real.exp (2 * alpha θ δ / (d : ℝ) * (n d : ℝ)) ≤
        Real.exp (3 * alpha θ δ / 2) * (d : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-(2 * alpha θ δ * t d)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos hd_pos, ← Real.exp_add,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        rw [show alpha θ δ * t d + alpha θ δ * (n d : ℝ) / (d : ℝ) +
          2 * alpha θ δ / (d : ℝ) * (n d : ℝ) =
          alpha θ δ * t d + 3 * (alpha θ δ * (n d : ℝ) / (d : ℝ)) by ring]; linarith)
    have habs : |Real.exp (alpha θ δ * t d) * -(beta θ δ / (d : ℝ))| =
        Real.exp (alpha θ δ * t d) * (beta θ δ / (d : ℝ)) := by
      rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (div_pos hβ hd_pos)]
    simp only [sub_zero]
    calc ∫ ω, |T1 d ω| ∂P d
        ≤ Real.exp (alpha θ δ * t d) * (beta θ δ / (d : ℝ)) *
            ((C₃ * Real.exp (alpha θ δ * (n d : ℝ) / (d : ℝ)) / (d : ℝ) ^ ((3 : ℝ) / 2)) *
              (Real.exp (2 * alpha θ δ / (d : ℝ) * (n d : ℝ)) / (2 * alpha θ δ / (d : ℝ)))) :=
          (habs ▸ (hw d).2).trans (mul_le_mul_of_nonneg_left
            (hsum.trans (mul_le_mul_of_nonneg_left
              (sum_exp_range_le (div_pos (mul_pos two_pos hα) hd_pos) (n d)) (by positivity)))
            (by positivity))
      _ = (beta θ δ * C₃ / (2 * alpha θ δ * (d : ℝ) ^ ((3 : ℝ) / 2))) *
            (Real.exp (alpha θ δ * t d) * Real.exp (alpha θ δ * (n d : ℝ) / (d : ℝ)) *
              Real.exp (2 * alpha θ δ / (d : ℝ) * (n d : ℝ))) := by
            field_simp [hd_pos.ne', hα.ne', hd32.ne']
      _ ≤ (beta θ δ * C₃ / (2 * alpha θ δ * (d : ℝ) ^ ((3 : ℝ) / 2))) *
            (Real.exp (3 * alpha θ δ / 2) * (d : ℝ) ^ ((3 : ℝ) / 2) *
              Real.exp (-(2 * alpha θ δ * t d))) := by gcongr
      _ = (beta θ δ * C₃ * Real.exp (3 * alpha θ δ / 2) / (2 * alpha θ δ)) *
            Real.exp (-(2 * alpha θ δ * t d)) := by field_simp [hα.ne', hd32.ne']
  have hT2 : TendstoInProb P T2 atTop 0 := by
    have hT2_sq : ∀ d, (fun ω ↦ (T2 d ω - 0) ^ 2) = fun ω ↦ Real.exp (2 * alpha θ δ * t d) *
        ((1 / (d : ℝ)) * ∑ k ∈ Finset.range (n d),
          (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * (M d k ω - Mtilde d k ω)) ^ 2 :=
      fun d ↦ funext fun ω ↦ by
        dsimp only [T2]; rw [sub_zero, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hT2_dom : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
        (CS * (gammaStar θ δ + 1) * Real.exp (alpha θ δ)) * (Real.log (d : ℝ) / (d : ℝ)))
        atTop (𝓝 0) := by
      have hbase : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
        (((isLittleO_log_rpow_atTop
          (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
            tendsto_natCast_atTop_atTop).comp tendsto_coe_dim_atTop).congr fun d ↦ by
          simp only [Function.comp_apply, Real.rpow_one]
      simpa only [mul_zero] using
        hbase.const_mul (CS * (gammaStar θ δ + 1) * Real.exp (alpha θ δ))
    refine tendstoInProb_of_tendsto_integral_sq
      (Eventually.of_forall fun d ↦ by rw [hT2_sq]; exact (hS d _).1.const_mul _)
      (squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ?_ hT2_dom)
    filter_upwards [hαn_le, hn_ub] with d hnd hnub
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < (d : ℕ))
    rw [hT2_sq, integral_const_mul]
    have hexp : Real.exp (2 * alpha θ δ * t d) *
        Real.exp (2 * alpha θ δ * (n d : ℝ) / (d : ℝ)) ≤ Real.exp (alpha θ δ) * (d : ℝ) := by
      rw [← Real.exp_add]; conv_rhs => rw [← Real.exp_log hd_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith [show 2 * alpha θ δ * (n d : ℝ) / (d : ℝ) =
          2 * (alpha θ δ * (n d : ℝ) / (d : ℝ)) by ring])
    calc Real.exp (2 * alpha θ δ * t d) * _
        ≤ Real.exp (2 * alpha θ δ * t d) *
            (CS * (n d : ℝ) * Real.exp (2 * alpha θ δ * (n d : ℝ) / (d : ℝ)) / (d : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (hS d (n d)).2 (Real.exp_pos _).le
      _ = (CS * (n d : ℝ) / (d : ℝ) ^ 3) *
            (Real.exp (2 * alpha θ δ * t d) * Real.exp (2 * alpha θ δ * (n d : ℝ) / (d : ℝ))) :=
          by ring
      _ ≤ (CS * ((gammaStar θ δ + 1) * (d : ℝ) * Real.log (d : ℝ)) / (d : ℝ) ^ 3) *
            (Real.exp (alpha θ δ) * (d : ℝ)) := by gcongr
      _ = (CS * (gammaStar θ δ + 1) * Real.exp (alpha θ δ)) * (Real.log (d : ℝ) / (d : ℝ)) := by
            field_simp [hd_pos.ne']
  have hT3 : TendstoInProb P T3 atTop 0 := by
    have hw : ∀ d, Integrable (fun ω ↦ |T3 d ω|) (P d) ∧
        ∫ ω, |T3 d ω| ∂P d ≤ |Real.exp (alpha θ δ * t d) * (1 / (d : ℝ) ^ 2)| *
          ∑ k ∈ Finset.range (n d),
            (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * ∫ ω, |R d k ω| ∂P d := fun d ↦
      integral_abs_weighted_sum_le (fun _ _ ↦ pow_nonneg (by positivity) _)
        (fun k _ ↦ (hR1 d k).1.mono' (hR_meas d k).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]))
    have hT3_dom : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
        (CR * Real.exp (alpha θ δ / 2) / alpha θ δ) * (d : ℝ) ^ (-((1 : ℝ) / 2)))
        atTop (𝓝 0) := by
      have hbase : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ (d : ℝ) ^ (-((1 : ℝ) / 2))) atTop (𝓝 0) :=
        (((tendsto_rpow_neg_atTop
          (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).comp tendsto_natCast_atTop_atTop).comp
            tendsto_coe_dim_atTop).congr fun _ ↦ rfl
      simpa only [mul_zero] using hbase.const_mul (CR * Real.exp (alpha θ δ / 2) / alpha θ δ)
    refine tendstoInProb_of_tendsto_integral_abs
      (Eventually.of_forall fun d ↦ by simpa only [sub_zero] using (hw d).1)
      (squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        ?_ hT3_dom)
    filter_upwards [hαn_le] with d hnd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < (d : ℕ))
    have hsum : ∑ k ∈ Finset.range (n d),
        (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * ∫ ω, |R d k ω| ∂P d ≤
        CR * ∑ k ∈ Finset.range (n d), Real.exp (alpha θ δ / (d : ℝ) * (k : ℝ)) := by
      rw [(Finset.sum_range_reflect (fun k ↦ Real.exp (alpha θ δ / (d : ℝ) * (k : ℝ))) (n d)).symm,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦
        (mul_le_mul (one_add_div_pow_le_exp hα hd_pos _) (hR1 d k).2
          (integral_nonneg fun _ ↦ abs_nonneg _) (Real.exp_pos _).le).trans_eq (by
            rw [mul_comm]; congr 2; ring)
    have hexp : Real.exp (alpha θ δ * t d) * Real.exp (alpha θ δ / (d : ℝ) * (n d : ℝ)) ≤
        Real.exp (alpha θ δ / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hd_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith [show alpha θ δ / (d : ℝ) * (n d : ℝ) = alpha θ δ * (n d : ℝ) / (d : ℝ) by ring])
    have hd_rpow : (d : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ) = (d : ℝ) ^ (-((1 : ℝ) / 2)) :=
      calc (d : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ)
          = (d : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ (-((1 : ℝ) / 2)) := by rw [← Real.rpow_sub hd_pos]; norm_num
    have habs : |Real.exp (alpha θ δ * t d) * (1 / (d : ℝ) ^ 2)| =
        Real.exp (alpha θ δ * t d) * (1 / (d : ℝ) ^ 2) := by
      rw [abs_of_pos (mul_pos (Real.exp_pos _) (div_pos one_pos (sq_pos_of_pos hd_pos)))]
    simp only [sub_zero]
    calc ∫ ω, |T3 d ω| ∂P d
        ≤ Real.exp (alpha θ δ * t d) * (1 / (d : ℝ) ^ 2) *
            (CR * (Real.exp (alpha θ δ / (d : ℝ) * (n d : ℝ)) / (alpha θ δ / (d : ℝ)))) :=
          (habs ▸ (hw d).2).trans (mul_le_mul_of_nonneg_left
            (hsum.trans (mul_le_mul_of_nonneg_left
              (sum_exp_range_le (div_pos hα hd_pos) (n d)) hCR.le)) (by positivity))
      _ = (CR / (alpha θ δ * (d : ℝ))) *
            (Real.exp (alpha θ δ * t d) * Real.exp (alpha θ δ / (d : ℝ) * (n d : ℝ))) := by
            field_simp [hd_pos.ne', hα.ne']
      _ ≤ (CR / (alpha θ δ * (d : ℝ))) *
            (Real.exp (alpha θ δ / 2) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
      _ = (CR * Real.exp (alpha θ δ / 2) / alpha θ δ) * ((d : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ)) := by
            ring
      _ = (CR * Real.exp (alpha θ δ / 2) / alpha θ δ) * (d : ℝ) ^ (-((1 : ℝ) / 2)) := by
            rw [hd_rpow]
  have hsum : TendstoInProb P (fun d ω ↦ T1 d ω + T2 d ω + T3 d ω) atTop 0 := by
    simpa only [add_zero] using (hT1.add hT2).add hT3
  rw [tendstoInProb_iff] at hsum ⊢; intro ε hε; refine (hsum ε hε).congr' ?_
  filter_upwards with d; congr 1; ext ω
  have heq : Real.exp (alpha θ δ * t d) *
      (ρ d (n d) ω - (1 + alpha θ δ / (d : ℝ)) ^ (n d) * ρ d 0 ω -
        (1 / (d : ℝ)) * ∑ k ∈ Finset.range (n d),
          (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) * Mtilde d k ω) =
      T1 d ω + T2 d ω + T3 d ω := by
    rw [hunfold d (n d) ω]; dsimp only [T1, T2, T3]; ring
  simp only [Set.mem_ofPred_eq, heq]

/-- Scaled error-term negligibility for ordinary Oja at the subcritical boundary
$n_d = \gamma_* d \log d - t_d d + O(1)$ (`sections/proofs.tex:255-277`). -/
theorem oja_scaled_error_terms_tendstoInProb {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop) {n : ℕ → ℕ}
    (hn : ∀ᶠ d : ℕ in atTop,
      |(n d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ))| ≤ 1) :
    TendstoInProb P (fun d ω ↦
      Real.exp (alpha θ δ * t d) *
        (ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d) -
          (1 + alpha θ δ / (d : ℝ)) ^ (n d) *
            ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) 0 -
          (1 / (d : ℝ)) * ∑ k ∈ Finset.range (n d), (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) *
            ojaSimpleMartingaleDiff d.2 δ (v₀ d)
              (ojaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))) atTop 0 := by
  obtain ⟨C₃, hC₃, h3⟩ := lemma_uniform_bounds_rho_pos_alpha.{u} hθ hδ hδ2
  obtain ⟨CS, hCS, hS⟩ := integral_sq_martingale_diff_sum_le.{u} hθ hδ hδ2
  obtain ⟨CR, hCR, hR⟩ := ojaRemainder_moment_bound.{u} θ hδ.le 1
  exact scaled_error_terms_abstract (P := P)
    (ρ := fun d k ω ↦ ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k)
    (M := fun d k ω ↦ ojaMartingaleDiff d.2 θ δ (v₀ d)
      (ojaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))
    (Mtilde := fun d k ω ↦ ojaSimpleMartingaleDiff d.2 δ (v₀ d)
      (ojaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))
    (R := fun d k ω ↦ ojaRemainder d.2 θ δ (v₀ d)
      (ojaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))
    hθ hδ hδ2 hC₃ hCS hCR
    (fun d m ω ↦ by
      have hu := ojaOverlap_unfolded_zero d.2 θ δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) m
      have hsp : ∀ f g : ℕ → ℝ, ∑ k ∈ Finset.range m,
          (1 + alpha θ δ / (d : ℝ)) ^ (m - 1 - k) * (f k - g k) =
          (∑ k ∈ Finset.range m, (1 + alpha θ δ / (d : ℝ)) ^ (m - 1 - k) * f k) -
          (∑ k ∈ Finset.range m, (1 + alpha θ δ / (d : ℝ)) ^ (m - 1 - k) * g k) := fun f g ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsp]; linarith)
    (fun d k ↦ (measurable_overlap_sf false δ (v₀ d) (hvHat₀_meas d) (hX_meas d) k).mono
      ((streamingFiltration (vHat₀ d) (X d) (hvHat₀_meas d) (hX_meas d)).le k) le_rfl)
    (fun d k ω ↦ abs_ojaOverlap_le_one δ (hv₀ d) _ _ k)
    (fun d k ↦ h3 d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d)
      (hX_indep d) (hv₀_indep d) (hX_law d) k)
    (fun d m ↦ hS d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d) (hX_indep d)
      (hv₀_indep d) (hX_law d) m)
    (fun d k ↦ (measurable_ojaRemainder d.2 θ δ (v₀ d) (hvHat₀_meas d) (hX_meas d) k).mono
      ((streamingFiltration (vHat₀ d) (X d) (hvHat₀_meas d) (hX_meas d)).le _) le_rfl)
    (fun d k ↦ by
      simpa only [pow_one] using
        hR d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) k (hX_law d k))
    ht_top hn

/-- Scaled error-term negligibility for spherical Oja at the subcritical boundary
$n_d = \gamma_* d \log d - t_d d + O(1)$. -/
theorem spherical_scaled_error_terms_tendstoInProb {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop) {n : ℕ → ℕ}
    (hn : ∀ᶠ d : ℕ in atTop,
      |(n d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ))| ≤ 1) :
    TendstoInProb P (fun d ω ↦
      Real.exp (alpha θ δ * t d) *
        (sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d) -
          (1 + alpha θ δ / (d : ℝ)) ^ (n d) *
            sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) 0 -
          (1 / (d : ℝ)) * ∑ k ∈ Finset.range (n d), (1 + alpha θ δ / (d : ℝ)) ^ (n d - 1 - k) *
            sphericalOjaSimpleMartingaleDiff d.2 δ (v₀ d)
              (sphericalOjaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))) atTop 0 := by
  obtain ⟨C₃, hC₃, h3⟩ := spherical_uniform_bounds_rho_pos_alpha.{u} hθ hδ hδ2
  obtain ⟨CS, hCS, hS⟩ := integral_sq_spherical_martingale_diff_sum_le.{u} hθ hδ hδ2
  obtain ⟨CR, hCR, hR⟩ := sphericalOjaRemainder_moment_bound.{u} θ δ 1
  exact scaled_error_terms_abstract (P := P)
    (ρ := fun d k ω ↦ sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k)
    (M := fun d k ω ↦ sphericalOjaMartingaleDiff d.2 θ δ (v₀ d)
      (sphericalOjaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))
    (Mtilde := fun d k ω ↦ sphericalOjaSimpleMartingaleDiff d.2 δ (v₀ d)
      (sphericalOjaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))
    (R := fun d k ω ↦ sphericalOjaRemainder d.2 θ δ (v₀ d)
      (sphericalOjaIterate δ (vHat₀ d ω) (fun j ↦ X d j ω) k) (X d k ω))
    hθ hδ hδ2 hC₃ hCS hCR
    (fun d m ω ↦ by
      have hu := sphericalOjaOverlap_unfolded_zero d.2 θ δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) m
      dsimp only at hu
      have hsp : ∀ f g : ℕ → ℝ, ∑ k ∈ Finset.range m,
          (1 + alpha θ δ / (d : ℝ)) ^ (m - 1 - k) * (f k - g k) =
          (∑ k ∈ Finset.range m, (1 + alpha θ δ / (d : ℝ)) ^ (m - 1 - k) * f k) -
          (∑ k ∈ Finset.range m, (1 + alpha θ δ / (d : ℝ)) ^ (m - 1 - k) * g k) := fun f g ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsp]; linarith)
    (fun d k ↦ (measurable_overlap_sf true δ (v₀ d) (hvHat₀_meas d) (hX_meas d) k).mono
      ((streamingFiltration (vHat₀ d) (X d) (hvHat₀_meas d) (hX_meas d)).le k) le_rfl)
    (fun d k ω ↦ abs_sphericalOjaOverlap_le_one δ (hv₀ d) _ _ k)
    (fun d k ↦ h3 d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d)
      (hX_indep d) (hv₀_indep d) (hX_law d) k)
    (fun d m ↦ hS d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d) (hX_indep d)
      (hv₀_indep d) (hX_law d) m)
    (fun d k ↦ (measurable_sphericalOjaRemainder d.2 θ δ (v₀ d) (hvHat₀_meas d) (hX_meas d) k).mono
      ((streamingFiltration (vHat₀ d) (X d) (hvHat₀_meas d) (hX_meas d)).le _) le_rfl)
    (fun d k ↦ by
      simpa only [pow_one] using
        hR d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d k))
    ht_top hn

end Papers.arxiv_2607_23914
