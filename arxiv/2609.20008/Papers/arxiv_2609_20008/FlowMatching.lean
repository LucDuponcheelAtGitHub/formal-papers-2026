module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_20008.MarginalizationAndMeanField
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Travelling Pair Flow Matching: Variance Decomposition and Two-Particle CFM

This module formalizes the Hilbert-space conditional regression variance decompositions and the
two-particle conditional flow matching loss of Section 5.2 (Training loss design) and Appendix A.8
of Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang, *Dynamic Generalized Gromov-Wasserstein
Optimal Transport* (`arXiv:2609.20008v2`), under standard Lean axioms, building on
`Papers.«arxiv-2609.20008».MarginalizationAndMeanField`.

## Main declarations

* `norm_sub_sq_eq_norm_sub_sq_add_variance`, `integral_norm_sub_sq_eq_add_const`,
  `integral_cfm_eq_marginal_add_const_of_condExp`: pointwise and integrated Hilbert-space
  conditional regression variance decompositions via conditional expectation.
* `pairCFMLoss`, `pairMarginalLoss`, `pairVarianceConst`,
  `integral_inner_pairMarginalVelocity_eq`,
  `pairCFMLoss_eq_pairMarginalLoss_add_const_of_pairMarginalVelocity`,
  `isMinOn_pairCFMLoss_of_pairMarginalVelocity`, `solve_dynamic_qot_of_pairCFM_minimizer`:
  two-particle CFM/marginal losses, projection identity and loss decomposition for
  `(pairMarginalVelocity₁, pairMarginalVelocity₂)`, and generation of dynamic QOT flows.

## Source correspondence

* Section 3 (Eqs. (5)–(6) `\label{eq:FM}`, `\label{eq:CFM}`), Section 5.2 (Eq. (21)
  `\label{eq:pair loss}`, Theorem 5.4 `\label{thm:solve dynamic QOT}`), & Appendix A.8
  (Eqs. (69)–(70)) ↔ `integral_cfm_eq_marginal_add_const_of_condExp`, `pairCFMLoss`,
  `pairMarginalLoss`, `integral_inner_pairMarginalVelocity_eq`,
  `pairCFMLoss_eq_pairMarginalLoss_add_const_of_pairMarginalVelocity`,
  `isMinOn_pairCFMLoss_of_pairMarginalVelocity`, `solve_dynamic_qot_of_pairCFM_minimizer`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_20008

/-! ### Section 5.2 & Appendix A.8: Conditional Regression and Two-Particle Flow Matching -/

section TrainingLossDesign

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- For a jointly measurable family of `C¹` curves `x : Ω → ℝ → E`, `(ω, t) ↦ deriv (x ω) t` is
jointly measurable. -/
theorem measurable_uncurry_deriv [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} [MeasurableSpace Ω] {x : Ω → ℝ → E} (hx : Measurable (Function.uncurry x))
    (hxc : ∀ ω, ContDiff ℝ 1 (x ω)) : Measurable (Function.uncurry fun ω : Ω ↦ deriv (x ω)) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let F : ℕ → Ω × ℝ → E := fun n p ↦ (δ n)⁻¹ • (x p.1 (p.2 + δ n) - x p.1 p.2)
  have hFm (n : ℕ) : Measurable (F n) :=
    ((hx.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hx).const_smul
      (δ n)⁻¹
  have hFlim (p : Ω × ℝ) : Tendsto (fun n ↦ F n p) atTop (𝓝 (deriv (x p.1) p.2)) := by
    have hd : HasDerivAt (x p.1) (deriv (x p.1) p.2) p.2 :=
      ((hxc p.1).differentiable one_ne_zero p.2).hasDerivAt
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ • (x p.1 (p.2 + h) - x p.1 p.2))
        (𝓝[≠] 0) (𝓝 (deriv (x p.1) p.2)) := by
      simpa [slope_def_module] using hd.tendsto_slope_zero
    exact hsl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (.of_forall fun n ↦ one_div_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)))
  exact measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hFlim)

omit [MeasurableSpace E] in
/-- On a finite measure space, square-integrability of `‖f‖` implies `Integrable f μ`. -/
theorem integrable_of_norm_sq_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf_asm : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf_sq).mono' hf_asm (.of_forall fun a ↦ ?_)
  change ‖f a‖ ≤ 1 + ‖f a‖ ^ 2; nlinarith [sq_nonneg (‖f a‖ - 1)]

omit [MeasurableSpace E] in
/-- Square-integrability of `f` and `g` implies integrability of `a ↦ inner ℝ (f a) (g a)`. -/
private lemma integrable_inner_of_norm_sq_integrable [InnerProductSpace ℝ E] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f g : α → E} (hf_asm : AEStronglyMeasurable f μ)
    (hg_asm : AEStronglyMeasurable g μ) (hf_sq : Integrable (fun a ↦ ‖f a‖ ^ 2) μ)
    (hg_sq : Integrable (fun a ↦ ‖g a‖ ^ 2) μ) :
    Integrable (fun a ↦ inner ℝ (f a) (g a)) μ := by
  refine ((hf_sq.add hg_sq).div_const 2).mono'
    (continuous_inner.comp_aestronglyMeasurable (hf_asm.prodMk hg_asm)) (.of_forall fun a ↦ ?_)
  change ‖inner ℝ (f a) (g a)‖ ≤ (‖f a‖ ^ 2 + ‖g a‖ ^ 2) / 2
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (f a) (g a); nlinarith [sq_nonneg (‖f a‖ - ‖g a‖)]

omit [MeasurableSpace E] in
/-- Square-integrability of `f` and `g` implies square-integrability of `f - g`. -/
private lemma integrable_sub_sq_of_norm_sq_integrable {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f g : α → E} (hf_asm : AEStronglyMeasurable f μ)
    (hg_asm : AEStronglyMeasurable g μ) (hf_sq : Integrable (fun a ↦ ‖f a‖ ^ 2) μ)
    (hg_sq : Integrable (fun a ↦ ‖g a‖ ^ 2) μ) : Integrable (fun a ↦ ‖f a - g a‖ ^ 2) μ := by
  refine ((hf_sq.const_mul 2).add (hg_sq.const_mul 2)).mono'
    ((hf_asm.sub hg_asm).norm.pow 2) (.of_forall fun a ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖f a - g a‖ ^ 2 ≤ 2 * ‖f a‖ ^ 2 + 2 * ‖g a‖ ^ 2
  have hle : ‖f a - g a‖ ≤ ‖f a‖ + ‖g a‖ := norm_sub_le (f a) (g a)
  nlinarith [norm_nonneg (f a - g a), sq_nonneg (‖f a‖ - ‖g a‖)]

omit [MeasurableSpace E] in
/-- Contraction of $L^2$ norms under conditional expectation: if `g =ᵐ[μ] μ[f | m]` and `‖f‖²` is
integrable, then `‖g‖²` is integrable. -/
theorem integrable_norm_sq_of_ae_eq_condExp [NormedSpace ℝ E] [CompleteSpace E]
    {α : Type*} {m m₀ : MeasurableSpace α} {μ : Measure α} {f g : α → E}
    (hg : g =ᵐ[μ] μ[f | m]) (hg_asm : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) : Integrable (fun a ↦ ‖g a‖ ^ 2) μ := by
  refine ⟨hg_asm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (fun a ↦ ‖‖g a‖ ^ 2‖ₑ) =ᵐ[μ] fun a ↦ ‖(μ[f | m]) a‖ₑ ^ (2 : ℝ) :=
    hg.mono fun a ha ↦ by
      change ‖‖g a‖ ^ 2‖ₑ = ‖(μ[f | m]) a‖ₑ ^ (2 : ℝ)
      rw [ha, Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, ← ENNReal.rpow_natCast]; rfl
  rw [lintegral_congr_ae hcongr]
  refine (TauCeti.MeasureTheory.lintegral_enorm_condExp_rpow_le (μ := μ) (m := m) f
    (by norm_num : (1 : ℝ) ≤ 2)).trans_lt ?_
  have hcongr_f : (fun a ↦ ‖f a‖ₑ ^ (2 : ℝ)) = fun a ↦ ‖‖f a‖ ^ 2‖ₑ := by
    ext a; rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ← ENNReal.rpow_natCast]; rfl
  rw [hcongr_f]; exact hf_sq.2

omit [MeasurableSpace E] in
/-- Pointwise Hilbert-space squared-error decomposition. -/
theorem norm_sub_sq_eq_norm_sub_sq_add_variance [InnerProductSpace ℝ E] (a b c : E) :
    ‖a - c‖ ^ 2 = (‖a - b‖ ^ 2 - 2 * inner ℝ a c + 2 * inner ℝ a b) + (‖c‖ ^ 2 - ‖b‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_sub_sq_real]; ring

omit [MeasurableSpace E] in
/-- **General Hilbert-Space Conditional Regression Variance Decomposition**: if `u_θ`, `u_marg`,
and `u_target` satisfy $\int \langle u_{\theta}, u_{\mathrm{target}} \rangle \, \mathrm{d}\nu =
\int \langle u_{\theta}, u_{\mathrm{marg}} \rangle \, \mathrm{d}\nu$, then
$\int \|u_{\theta} - u_{\mathrm{target}}\|^2 \, \mathrm{d}\nu =
\int \|u_{\theta} - u_{\mathrm{marg}}\|^2 \, \mathrm{d}\nu +
(\int \|u_{\mathrm{target}}\|^2 \, \mathrm{d}\nu - \int \|u_{\mathrm{marg}}\|^2 \,
\mathrm{d}\nu)$. -/
theorem integral_norm_sub_sq_eq_add_const [InnerProductSpace ℝ E]
    {S : Type*} [MeasurableSpace S] (ν : Measure S) {u_θ u_marg u_target : S → E}
    (h_sub_marg : Integrable (fun s ↦ ‖u_θ s - u_marg s‖ ^ 2) ν)
    (h_inner_target : Integrable (fun s ↦ inner ℝ (u_θ s) (u_target s)) ν)
    (h_inner_marg : Integrable (fun s ↦ inner ℝ (u_θ s) (u_marg s)) ν)
    (h_sq_target : Integrable (fun s ↦ ‖u_target s‖ ^ 2) ν)
    (h_sq_marg : Integrable (fun s ↦ ‖u_marg s‖ ^ 2) ν)
    (hproj : ∫ s, inner ℝ (u_θ s) (u_target s) ∂ν = ∫ s, inner ℝ (u_θ s) (u_marg s) ∂ν) :
    ∫ s, ‖u_θ s - u_target s‖ ^ 2 ∂ν = (∫ s, ‖u_θ s - u_marg s‖ ^ 2 ∂ν) +
      ((∫ s, ‖u_target s‖ ^ 2 ∂ν) - ∫ s, ‖u_marg s‖ ^ 2 ∂ν) := by
  have h1 : Integrable (fun s ↦ 2 * inner ℝ (u_θ s) (u_target s)) ν := h_inner_target.const_mul 2
  have h2 : Integrable (fun s ↦ 2 * inner ℝ (u_θ s) (u_marg s)) ν := h_inner_marg.const_mul 2
  have h12 : Integrable (fun s ↦ ‖u_θ s - u_marg s‖ ^ 2 - 2 * inner ℝ (u_θ s) (u_target s)) ν :=
    h_sub_marg.sub h1
  have h123 : Integrable (fun s ↦ (‖u_θ s - u_marg s‖ ^ 2 - 2 * inner ℝ (u_θ s) (u_target s)) +
      2 * inner ℝ (u_θ s) (u_marg s)) ν := h12.add h2
  have h45 : Integrable (fun s ↦ ‖u_target s‖ ^ 2 - ‖u_marg s‖ ^ 2) ν := h_sq_target.sub h_sq_marg
  have hpt : (fun s ↦ ‖u_θ s - u_target s‖ ^ 2) = fun s ↦
      ((‖u_θ s - u_marg s‖ ^ 2 - 2 * inner ℝ (u_θ s) (u_target s)) +
        2 * inner ℝ (u_θ s) (u_marg s)) + (‖u_target s‖ ^ 2 - ‖u_marg s‖ ^ 2) :=
    funext fun s ↦ norm_sub_sq_eq_norm_sub_sq_add_variance (u_θ s) (u_marg s) (u_target s)
  rw [hpt, integral_add h123 h45, integral_add h12 h2, integral_sub h_sub_marg h1,
    integral_sub h_sq_target h_sq_marg, integral_const_mul, integral_const_mul, hproj]; ring

private lemma condExp_inner_eq_of_ae_eq_condExp [InnerProductSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {α S : Type*} [MeasurableSpace α]
    [MeasurableSpace S] (μ : Measure α) (G : α → S) (u_θ u_marg : S → E) (hu_θ : Measurable u_θ)
    {u_target : α → E} (hu_t_int : Integrable u_target μ)
    (h_inner : Integrable (fun r ↦ inner ℝ (u_θ (G r)) (u_target r)) μ)
    (h_cond : (fun r ↦ u_marg (G r)) =ᵐ[μ] μ[u_target | MeasurableSpace.comap G inferInstance]) :
    μ[fun r ↦ inner ℝ (u_θ (G r)) (u_target r) | MeasurableSpace.comap G inferInstance] =ᵐ[μ]
      fun r ↦ inner ℝ (u_θ (G r)) (u_marg (G r)) := by
  have hu_mG : StronglyMeasurable[MeasurableSpace.comap G inferInstance] (fun r ↦ u_θ (G r)) :=
    hu_θ.stronglyMeasurable.comp_measurable (comap_measurable G)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ (E := E))
    hu_mG.aestronglyMeasurable h_inner hu_t_int
  have hfn : (fun r ↦ (innerSL ℝ (E := E) (u_θ (G r))) (u_target r)) =
      fun r ↦ inner ℝ (u_θ (G r)) (u_target r) := funext fun r ↦ innerSL_apply_apply ℝ _ _
  rw [hfn] at hpull
  filter_upwards [hpull, h_cond] with r hr₁ hr₂; rw [hr₁, innerSL_apply_apply ℝ, ← hr₂]

/-- Product-measure Hilbert-space conditional regression variance decomposition from a
conditional expectation identity `u_marg r.1 (γ r.2 r.1) =ᵐ[ν] ν[u_target | comap G]`. -/
theorem integral_norm_sub_sq_prod_eq_of_condExp [InnerProductSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (q : Measure Ω) [IsFiniteMeasure q] (γ : Ω → ℝ → S)
    (hγ : Measurable (Function.uncurry γ)) {u_θ u_marg : ℝ → S → E} {u_target : ℝ × Ω → E}
    (hu_θ_meas : Measurable (Function.uncurry u_θ))
    (hu_marg_sm : StronglyMeasurable (Function.uncurry u_marg))
    (hu_t_asm : AEStronglyMeasurable u_target ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hu_t_sq : Integrable (fun r ↦ ‖u_target r‖ ^ 2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hu_θ_sq : Integrable (fun r ↦ ‖u_θ r.1 (γ r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (h_condExp : (fun r : ℝ × Ω ↦ u_marg r.1 (γ r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[u_target |
        MeasurableSpace.comap (fun r : ℝ × Ω ↦ (r.1, γ r.2 r.1)) inferInstance]) :
    (∫ r, ‖u_θ r.1 (γ r.2 r.1) - u_target r‖ ^ 2 ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) =
      (∫ r, ‖u_θ r.1 (γ r.2 r.1) - u_marg r.1 (γ r.2 r.1)‖ ^ 2
          ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) +
        ((∫ r, ‖u_target r‖ ^ 2 ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) -
          ∫ r, ‖u_marg r.1 (γ r.2 r.1)‖ ^ 2 ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) ∧
    Integrable (fun r ↦ ‖u_θ r.1 (γ r.2 r.1) - u_target r‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) ∧
    Integrable (fun r ↦ ‖u_θ r.1 (γ r.2 r.1) - u_marg r.1 (γ r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) ∧
    Integrable (fun r ↦ ‖u_marg r.1 (γ r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) := by
  let ν := (volume.restrict (Ioo (0 : ℝ) 1)).prod q
  have hG : Measurable fun r : ℝ × Ω ↦ (r.1, γ r.2 r.1) :=
    measurable_fst.prodMk (hγ.comp measurable_swap)
  have hu_θ_asm : AEStronglyMeasurable (fun r ↦ u_θ r.1 (γ r.2 r.1)) ν :=
    (hu_θ_meas.stronglyMeasurable.comp_measurable hG).aestronglyMeasurable
  have hu_m_asm : AEStronglyMeasurable (fun r ↦ u_marg r.1 (γ r.2 r.1)) ν :=
    (hu_marg_sm.comp_measurable hG).aestronglyMeasurable
  have hu_m_sq := integrable_norm_sq_of_ae_eq_condExp h_condExp hu_m_asm hu_t_sq
  have h_sub_m := integrable_sub_sq_of_norm_sq_integrable hu_θ_asm hu_m_asm hu_θ_sq hu_m_sq
  have h_inner_t := integrable_inner_of_norm_sq_integrable hu_θ_asm hu_t_asm hu_θ_sq hu_t_sq
  have hce := condExp_inner_eq_of_ae_eq_condExp ν (fun r ↦ (r.1, γ r.2 r.1))
    (Function.uncurry u_θ) (Function.uncurry u_marg) hu_θ_meas
    (integrable_of_norm_sq_integrable hu_t_asm hu_t_sq) h_inner_t h_condExp
  have hproj : (∫ r, inner ℝ (u_θ r.1 (γ r.2 r.1)) (u_target r) ∂ν) =
      ∫ r, inner ℝ (u_θ r.1 (γ r.2 r.1)) (u_marg r.1 (γ r.2 r.1)) ∂ν := by
    rw [← integral_condExp hG.comap_le]; exact integral_congr_ae hce
  exact ⟨integral_norm_sub_sq_eq_add_const ν h_sub_m h_inner_t
      (integrable_inner_of_norm_sq_integrable hu_θ_asm hu_m_asm hu_θ_sq hu_m_sq)
      hu_t_sq hu_m_sq hproj,
    integrable_sub_sq_of_norm_sq_integrable hu_θ_asm hu_t_asm hu_θ_sq hu_t_sq, h_sub_m, hu_m_sq⟩

omit [NormedAddCommGroup E] [MeasurableSpace E] in
/-- Fubini/pushforward reduction of product integrals along `γ : Ω → ℝ → S`. -/
theorem integral_prod_comp_eq_integral_map {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (q : Measure Ω) [SFinite q] (γ : Ω → ℝ → S)
    (hγ : Measurable (Function.uncurry γ)) {F : ℝ → S → ℝ}
    (hF : StronglyMeasurable (Function.uncurry F))
    (hF_int : Integrable (fun r : ℝ × Ω ↦ F r.1 (γ r.2 r.1))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (∫ r : ℝ × Ω, F r.1 (γ r.2 r.1) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ s, F t s ∂(q.map (fun ω ↦ γ ω t)) := by
  rw [integral_prod (fun r : ℝ × Ω ↦ F r.1 (γ r.2 r.1)) hF_int]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
    (integral_map (hγ.comp measurable_prodMk_right).aemeasurable
      (hF.comp_measurable measurable_prodMk_left).aestronglyMeasurable).symm

omit [NormedAddCommGroup E] [MeasurableSpace E] in
/-- Iterated time-slice integral of a difference equals the difference of product integrals. -/
theorem integral_prod_sub_eq {Ω : Type*} [MeasurableSpace Ω] (q : Measure Ω) [SFinite q]
    {f g : ℝ × Ω → ℝ} (hf : Integrable f ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hg : Integrable g ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (∫ t in Ioo (0 : ℝ) 1, ((∫ ω, f (t, ω) ∂q) - ∫ ω, g (t, ω) ∂q)) =
      (∫ r, f r ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) -
        ∫ r, g r ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod q) := by
  rw [integral_sub hf.integral_prod_left hg.integral_prod_left, integral_prod f hf,
    integral_prod g hg]

/-- **General Iterated Conditional-Expectation Flow-Matching Variance Decomposition**: converts
`condExp` equality on `(Ioo 0 1).prod q` into equality between the iterated conditional loss and
the iterated marginal loss plus the `θ`-independent conditional variance constant. -/
theorem integral_cfm_eq_marginal_add_const_of_condExp [InnerProductSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (q : Measure Ω) [IsFiniteMeasure q] (γ : Ω → ℝ → S)
    (hγ : Measurable (Function.uncurry γ)) {u_θ u_marg : ℝ → S → E} {u_target : ℝ → Ω → E}
    (hu_θ_meas : Measurable (Function.uncurry u_θ))
    (hu_marg_sm : StronglyMeasurable (Function.uncurry u_marg))
    (hu_t_asm : AEStronglyMeasurable (Function.uncurry u_target)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hu_t_sq : Integrable (fun r : ℝ × Ω ↦ ‖u_target r.1 r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hu_θ_sq : Integrable (fun r : ℝ × Ω ↦ ‖u_θ r.1 (γ r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (h_condExp : (fun r : ℝ × Ω ↦ u_marg r.1 (γ r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[Function.uncurry u_target |
        MeasurableSpace.comap (fun r : ℝ × Ω ↦ (r.1, γ r.2 r.1)) inferInstance]) :
    (∫ t in Ioo (0 : ℝ) 1, ∫ ω, ‖u_θ t (γ ω t) - u_target t ω‖ ^ 2 ∂q) =
      (∫ t in Ioo (0 : ℝ) 1, ∫ s, ‖u_θ t s - u_marg t s‖ ^ 2 ∂(q.map (fun ω ↦ γ ω t))) +
        ∫ t in Ioo (0 : ℝ) 1, ((∫ ω, ‖u_target t ω‖ ^ 2 ∂q) -
          ∫ s, ‖u_marg t s‖ ^ 2 ∂(q.map (fun ω ↦ γ ω t))) := by
  let ν := (volume.restrict (Ioo (0 : ℝ) 1)).prod q
  obtain ⟨hd, hst, hsm, hum_sq⟩ := integral_norm_sub_sq_prod_eq_of_condExp q γ hγ
    hu_θ_meas hu_marg_sm (u_target := Function.uncurry u_target)
    hu_t_asm hu_t_sq hu_θ_sq h_condExp
  have h1 : (∫ t in Ioo (0 : ℝ) 1, ∫ ω, ‖u_θ t (γ ω t) - u_target t ω‖ ^ 2 ∂q) =
      ∫ r, ‖u_θ r.1 (γ r.2 r.1) - Function.uncurry u_target r‖ ^ 2 ∂ν :=
    (integral_prod (fun r ↦ ‖u_θ r.1 (γ r.2 r.1) - Function.uncurry u_target r‖ ^ 2) hst).symm
  have h2 : (∫ t in Ioo (0 : ℝ) 1, ∫ s, ‖u_θ t s - u_marg t s‖ ^ 2 ∂(q.map (fun ω ↦ γ ω t))) =
      ∫ r, ‖u_θ r.1 (γ r.2 r.1) - u_marg r.1 (γ r.2 r.1)‖ ^ 2 ∂ν :=
    (integral_prod_comp_eq_integral_map q γ hγ
      (F := fun t s ↦ ‖u_θ t s - u_marg t s‖ ^ 2)
      ((hu_θ_meas.sub hu_marg_sm.measurable).norm.pow_const 2).stronglyMeasurable hsm).symm
  have h3 : (∫ t in Ioo (0 : ℝ) 1, ((∫ ω, ‖u_target t ω‖ ^ 2 ∂q) -
        ∫ s, ‖u_marg t s‖ ^ 2 ∂(q.map (fun ω ↦ γ ω t)))) =
      (∫ r, ‖Function.uncurry u_target r‖ ^ 2 ∂ν) -
        ∫ r, ‖u_marg r.1 (γ r.2 r.1)‖ ^ 2 ∂ν := by
    have hm (t : ℝ) : (∫ s, ‖u_marg t s‖ ^ 2 ∂(q.map (fun ω ↦ γ ω t))) =
        ∫ ω, ‖u_marg t (γ ω t)‖ ^ 2 ∂q :=
      integral_map (hγ.comp measurable_prodMk_right).aemeasurable
        ((hu_marg_sm.comp_measurable measurable_prodMk_left).norm.pow 2).aestronglyMeasurable
    simp_rw [hm]
    exact integral_prod_sub_eq q (f := fun r : ℝ × Ω ↦ ‖Function.uncurry u_target r‖ ^ 2)
      hu_t_sq hum_sq
  rw [h1, h2, h3, hd]

/-! #### Two-Particle Conditional Flow Matching and Dynamic QOT -/

/-- Two-particle conditional flow matching loss $\mathcal{L}_{\mathrm{pair}}(\bm{\theta})$. -/
def pairCFMLoss [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E) (u₁_θ u₂_θ : ℝ → E × E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ ω, (‖u₁_θ t (x ω t, y ω t) - deriv (x ω) t‖ ^ 2 +
    ‖u₂_θ t (x ω t, y ω t) - deriv (y ω) t‖ ^ 2) ∂q

@[grind =]
theorem pairCFMLoss_def [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E) (u₁_θ u₂_θ : ℝ → E × E → E) :
    pairCFMLoss q x y u₁_θ u₂_θ = ∫ t in Ioo (0 : ℝ) 1, ∫ ω,
      (‖u₁_θ t (x ω t, y ω t) - deriv (x ω) t‖ ^ 2 +
        ‖u₂_θ t (x ω t, y ω t) - deriv (y ω) t‖ ^ 2) ∂q := rfl

/-- Two-particle marginal flow matching loss
$\mathcal{L}_{\mathrm{pair\text{-}marginal}}(\bm{\theta})$. -/
def pairMarginalLoss (π : ℝ → Measure (E × E)) (u₁_marg u₂_marg u₁_θ u₂_θ : ℝ → E × E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ p, (‖u₁_θ t p - u₁_marg t p‖ ^ 2 + ‖u₂_θ t p - u₂_marg t p‖ ^ 2) ∂(π t)

@[grind =]
theorem pairMarginalLoss_def (π : ℝ → Measure (E × E)) (u₁_marg u₂_marg u₁_θ u₂_θ : ℝ → E × E → E) :
    pairMarginalLoss π u₁_marg u₂_marg u₁_θ u₂_θ = ∫ t in Ioo (0 : ℝ) 1,
      ∫ p, (‖u₁_θ t p - u₁_marg t p‖ ^ 2 + ‖u₂_θ t p - u₂_marg t p‖ ^ 2) ∂(π t) := rfl

/-- `pairMarginalLoss` is always non-negative. -/
theorem pairMarginalLoss_nonneg (π : ℝ → Measure (E × E))
    (u₁_marg u₂_marg u₁_θ u₂_θ : ℝ → E × E → E) :
    0 ≤ pairMarginalLoss π u₁_marg u₂_marg u₁_θ u₂_θ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `pairMarginalLoss` vanishes at `(u₁_θ, u₂_θ) = (u₁_marg, u₂_marg)`. -/
@[simp]
theorem pairMarginalLoss_self (π : ℝ → Measure (E × E)) (u₁_marg u₂_marg : ℝ → E × E → E) :
    pairMarginalLoss π u₁_marg u₂_marg u₁_marg u₂_marg = 0 := by simp [pairMarginalLoss_def]

/-- The $\bm{\theta}$-independent conditional velocity variance constant for two-particle flow
matching. -/
def pairVarianceConst [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E) (u₁_marg u₂_marg : ℝ → E × E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ((∫ ω, (‖deriv (x ω) t‖ ^ 2 + ‖deriv (y ω) t‖ ^ 2) ∂q) -
    ∫ p, (‖u₁_marg t p‖ ^ 2 + ‖u₂_marg t p‖ ^ 2) ∂(pairMarginalFlow q x y t))

@[grind =]
theorem pairVarianceConst_def [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E) (u₁_marg u₂_marg : ℝ → E × E → E) :
    pairVarianceConst q x y u₁_marg u₂_marg = ∫ t in Ioo (0 : ℝ) 1,
      ((∫ ω, (‖deriv (x ω) t‖ ^ 2 + ‖deriv (y ω) t‖ ^ 2) ∂q) -
        ∫ p, (‖u₁_marg t p‖ ^ 2 + ‖u₂_marg t p‖ ^ 2) ∂(pairMarginalFlow q x y t)) := rfl

/-- Conditional expectation characterization of `(pairMarginalVelocity₁, pairMarginalVelocity₂)`
on `(Ioo 0 1).prod q`. -/
theorem ae_eq_condExp_pairMarginalVelocity [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (hx_int : Integrable (fun r ↦ deriv (x r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (fun r ↦ pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ deriv (x r.2) r.1 |
        MeasurableSpace.comap (fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))) inferInstance] ∧
    (fun r ↦ pairMarginalVelocity₂ q x y r.1 (x r.2 r.1, y r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ deriv (y r.2) r.1 |
        MeasurableSpace.comap (fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))) inferInstance] := by
  let ν := (volume.restrict (Ioo (0 : ℝ) 1)).prod q
  let G : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  let W : ℝ × ((E × E) × (E × E)) → E × E := fun r ↦ (deriv (x r.2) r.1, deriv (y r.2) r.1)
  have hG : Measurable G := measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap)
  have hW_int : Integrable W ν := hx_int.prodMk hy_int
  have hcond_W : ν[W | MeasurableSpace.comap G inferInstance] =ᵐ[ν]
      fun r ↦ (pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1),
        pairMarginalVelocity₂ q x y r.1 (x r.2 r.1, y r.2 r.1)) :=
    (ProbabilityTheory.condExp_ae_eq_integral_condDistrib' hG hW_int).trans
      (.of_forall fun r ↦ (pairMarginalVelocity_prodMk q x y r.1 (x r.2 r.1, y r.2 r.1)).symm)
  have hfst_eq : (⇑(ContinuousLinearMap.fst ℝ E E) ∘ W) = fun r ↦ deriv (x r.2) r.1 := rfl
  have hsnd_eq : (⇑(ContinuousLinearMap.snd ℝ E E) ∘ W) = fun r ↦ deriv (y r.2) r.1 := rfl
  have h1 := (ContinuousLinearMap.fst ℝ E E).comp_condExp_comm hW_int
    (m := MeasurableSpace.comap G inferInstance)
  have h2 := (ContinuousLinearMap.snd ℝ E E).comp_condExp_comm hW_int
    (m := MeasurableSpace.comap G inferInstance)
  rw [hfst_eq] at h1; rw [hsnd_eq] at h2
  refine ⟨?_, ?_⟩
  · filter_upwards [h1, hcond_W] with r hr₁ hr₂
    dsimp only [Function.comp_apply] at hr₁; rw [← hr₁, hr₂]; rfl
  · filter_upwards [h2, hcond_W] with r hr₁ hr₂
    dsimp only [Function.comp_apply] at hr₁; rw [← hr₁, hr₂]; rfl

/-- Strong joint measurability of `pairMarginalVelocity₁ q x y`. -/
theorem stronglyMeasurable_pairMarginalVelocity₁ [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q] (x y : (E × E) × (E × E) → ℝ → E) :
    StronglyMeasurable (Function.uncurry (pairMarginalVelocity₁ q x y)) :=
  (ContinuousLinearMap.fst ℝ E E).continuous.comp_stronglyMeasurable
    ((measurable_snd (α := ℝ × (E × E))).stronglyMeasurable.integral_condDistrib)

/-- Strong joint measurability of `pairMarginalVelocity₂ q x y`. -/
theorem stronglyMeasurable_pairMarginalVelocity₂ [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q] (x y : (E × E) × (E × E) → ℝ → E) :
    StronglyMeasurable (Function.uncurry (pairMarginalVelocity₂ q x y)) :=
  (ContinuousLinearMap.snd ℝ E E).continuous.comp_stronglyMeasurable
    ((measurable_snd (α := ℝ × (E × E))).stronglyMeasurable.integral_condDistrib)

/-- **Conditional Projection Identity for Two-Particle Marginal Velocities**: for any jointly
measurable fields `(u₁_θ, u₂_θ)` on `ℝ × (E × E)`, the expected inner product against the
conditional trajectory derivatives `(deriv x, deriv y)` equals the expected inner product against
`(pairMarginalVelocity₁, pairMarginalVelocity₂)` under `pairMarginalFlow`. -/
theorem integral_inner_pairMarginalVelocity_eq [InnerProductSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    {u₁_θ u₂_θ : ℝ → E × E → E}
    (hu₁_meas : Measurable (Function.uncurry u₁_θ))
    (hu₂_meas : Measurable (Function.uncurry u₂_θ))
    (hx_int : Integrable (fun r ↦ deriv (x r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (h_inner₁ : Integrable (fun r ↦ inner ℝ (u₁_θ r.1 (x r.2 r.1, y r.2 r.1)) (deriv (x r.2) r.1))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (h_inner₂ : Integrable (fun r ↦ inner ℝ (u₂_θ r.1 (x r.2 r.1, y r.2 r.1)) (deriv (y r.2) r.1))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (∫ t in Ioo (0 : ℝ) 1, ∫ ω, (inner ℝ (u₁_θ t (x ω t, y ω t)) (deriv (x ω) t) +
        inner ℝ (u₂_θ t (x ω t, y ω t)) (deriv (y ω) t)) ∂q) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ p, (inner ℝ (u₁_θ t p) (pairMarginalVelocity₁ q x y t p) +
        inner ℝ (u₂_θ t p) (pairMarginalVelocity₂ q x y t p)) ∂(pairMarginalFlow q x y t) := by
  let ν := (volume.restrict (Ioo (0 : ℝ) 1)).prod q
  let G : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  have hG : Measurable G := measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap)
  have hcond := ae_eq_condExp_pairMarginalVelocity q hxy hx_int hy_int
  have hce₁ := condExp_inner_eq_of_ae_eq_condExp ν G (Function.uncurry u₁_θ)
    (Function.uncurry (pairMarginalVelocity₁ q x y)) hu₁_meas hx_int h_inner₁ hcond.1
  have hce₂ := condExp_inner_eq_of_ae_eq_condExp ν G (Function.uncurry u₂_θ)
    (Function.uncurry (pairMarginalVelocity₂ q x y)) hu₂_meas hy_int h_inner₂ hcond.2
  have hJ₁_int : Integrable (fun r ↦ inner ℝ (u₁_θ r.1 (x r.2 r.1, y r.2 r.1))
      (pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1))) ν :=
    integrable_condExp.congr (by dsimp only [Function.uncurry, G] at hce₁; exact hce₁)
  have hJ₂_int : Integrable (fun r ↦ inner ℝ (u₂_θ r.1 (x r.2 r.1, y r.2 r.1))
      (pairMarginalVelocity₂ q x y r.1 (x r.2 r.1, y r.2 r.1))) ν :=
    integrable_condExp.congr (by dsimp only [Function.uncurry, G] at hce₂; exact hce₂)
  have h_inner_sum : Integrable (fun r ↦ inner ℝ (u₁_θ r.1 (x r.2 r.1, y r.2 r.1))
      (deriv (x r.2) r.1) + inner ℝ (u₂_θ r.1 (x r.2 r.1, y r.2 r.1)) (deriv (y r.2) r.1)) ν :=
    h_inner₁.add h_inner₂
  have h_sm_sum : StronglyMeasurable (Function.uncurry fun t p ↦
      inner ℝ (u₁_θ t p) (pairMarginalVelocity₁ q x y t p) +
        inner ℝ (u₂_θ t p) (pairMarginalVelocity₂ q x y t p)) :=
    (continuous_inner.comp_stronglyMeasurable
      (hu₁_meas.stronglyMeasurable.prodMk (stronglyMeasurable_pairMarginalVelocity₁ q x y))).add
      (continuous_inner.comp_stronglyMeasurable
        (hu₂_meas.stronglyMeasurable.prodMk (stronglyMeasurable_pairMarginalVelocity₂ q x y)))
  have hI₁ : (∫ r, inner ℝ (u₁_θ r.1 (x r.2 r.1, y r.2 r.1)) (deriv (x r.2) r.1) ∂ν) =
      ∫ r, inner ℝ (u₁_θ r.1 (x r.2 r.1, y r.2 r.1))
        (pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1)) ∂ν :=
    (integral_condExp hG.comap_le).symm.trans (integral_congr_ae hce₁)
  have hI₂ : (∫ r, inner ℝ (u₂_θ r.1 (x r.2 r.1, y r.2 r.1)) (deriv (y r.2) r.1) ∂ν) =
      ∫ r, inner ℝ (u₂_θ r.1 (x r.2 r.1, y r.2 r.1))
        (pairMarginalVelocity₂ q x y r.1 (x r.2 r.1, y r.2 r.1)) ∂ν :=
    (integral_condExp hG.comap_le).symm.trans (integral_congr_ae hce₂)
  have hsum : (∫ r, (inner ℝ (u₁_θ r.1 (x r.2 r.1, y r.2 r.1)) (deriv (x r.2) r.1) +
        inner ℝ (u₂_θ r.1 (x r.2 r.1, y r.2 r.1)) (deriv (y r.2) r.1)) ∂ν) =
      ∫ r, (inner ℝ (u₁_θ r.1 (x r.2 r.1, y r.2 r.1))
          (pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1)) +
        inner ℝ (u₂_θ r.1 (x r.2 r.1, y r.2 r.1))
          (pairMarginalVelocity₂ q x y r.1 (x r.2 r.1, y r.2 r.1))) ∂ν := by
    rw [integral_add h_inner₁ h_inner₂, hI₁, hI₂, ← integral_add hJ₁_int hJ₂_int]
  rw [← integral_prod _ h_inner_sum, hsum,
    integral_prod_comp_eq_integral_map q (fun ω t ↦ (x ω t, y ω t))
      (hxy.1.prodMk hxy.2.1) h_sm_sum (hJ₁_int.add hJ₂_int)]
  simp_rw [pairMarginalFlow_def]

/-- **Pair Flow Matching Loss Decomposition for Marginal Velocity Pair**: directly for the
canonical conditional-mean velocities `(pairMarginalVelocity₁, pairMarginalVelocity₂)` without
any assumed projection identity,
$\mathcal{L}_{\mathrm{pair}}(\bm{\theta}) =
\mathcal{L}_{\mathrm{pair\text{-}marginal}}(\bm{\theta}) + C_{\mathrm{pair}}$. -/
theorem pairCFMLoss_eq_pairMarginalLoss_add_const_of_pairMarginalVelocity
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    {u₁_θ u₂_θ : ℝ → E × E → E}
    (hu₁_meas : Measurable (Function.uncurry u₁_θ))
    (hu₂_meas : Measurable (Function.uncurry u₂_θ))
    (hx_sq : Integrable (fun r ↦ ‖deriv (x r.2) r.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_sq : Integrable (fun r ↦ ‖deriv (y r.2) r.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hu₁_sq : Integrable (fun r ↦ ‖u₁_θ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hu₂_sq : Integrable (fun r ↦ ‖u₂_θ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    pairCFMLoss q x y u₁_θ u₂_θ =
      pairMarginalLoss (pairMarginalFlow q x y)
        (pairMarginalVelocity₁ q x y) (pairMarginalVelocity₂ q x y) u₁_θ u₂_θ +
        pairVarianceConst q x y (pairMarginalVelocity₁ q x y) (pairMarginalVelocity₂ q x y) := by
  let ν := (volume.restrict (Ioo (0 : ℝ) 1)).prod q
  let u₁ₘ := pairMarginalVelocity₁ q x y
  let u₂ₘ := pairMarginalVelocity₂ q x y
  have hdx_m : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (x r.2) r.1 :=
    (measurable_uncurry_deriv hxy.1 fun ω ↦ (hxy.2.2 ω).1).comp measurable_swap
  have hdy_m : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (y r.2) r.1 :=
    (measurable_uncurry_deriv hxy.2.1 fun ω ↦ (hxy.2.2 ω).2.1).comp measurable_swap
  have hcond := ae_eq_condExp_pairMarginalVelocity q hxy
    (integrable_of_norm_sq_integrable hdx_m.aestronglyMeasurable hx_sq)
    (integrable_of_norm_sq_integrable hdy_m.aestronglyMeasurable hy_sq)
  have hum₁_sm := stronglyMeasurable_pairMarginalVelocity₁ q x y
  have hum₂_sm := stronglyMeasurable_pairMarginalVelocity₂ q x y
  obtain ⟨hd₁, hst₁, hsm₁, hum₁_sq⟩ := integral_norm_sub_sq_prod_eq_of_condExp q
    (fun ω t ↦ (x ω t, y ω t)) (hxy.1.prodMk hxy.2.1) hu₁_meas hum₁_sm
    hdx_m.aestronglyMeasurable hx_sq hu₁_sq hcond.1
  obtain ⟨hd₂, hst₂, hsm₂, hum₂_sq⟩ := integral_norm_sub_sq_prod_eq_of_condExp q
    (fun ω t ↦ (x ω t, y ω t)) (hxy.1.prodMk hxy.2.1) hu₂_meas hum₂_sm
    hdy_m.aestronglyMeasurable hy_sq hu₂_sq hcond.2
  have hsum : (∫ r, (‖u₁_θ r.1 (x r.2 r.1, y r.2 r.1) - deriv (x r.2) r.1‖ ^ 2 +
        ‖u₂_θ r.1 (x r.2 r.1, y r.2 r.1) - deriv (y r.2) r.1‖ ^ 2) ∂ν) =
      (∫ r, (‖u₁_θ r.1 (x r.2 r.1, y r.2 r.1) - u₁ₘ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2 +
          ‖u₂_θ r.1 (x r.2 r.1, y r.2 r.1) - u₂ₘ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2) ∂ν) +
        ((∫ r, (‖deriv (x r.2) r.1‖ ^ 2 + ‖deriv (y r.2) r.1‖ ^ 2) ∂ν) -
          ∫ r, (‖u₁ₘ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2 +
            ‖u₂ₘ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2) ∂ν) := by
    rw [integral_add hst₁ hst₂, hd₁, hd₂]
    linarith [integral_add hsm₁ hsm₂, integral_add hx_sq hy_sq, integral_add hum₁_sq hum₂_sq]
  have h_cf_eq : pairCFMLoss q x y u₁_θ u₂_θ = ∫ r,
      (‖u₁_θ r.1 (x r.2 r.1, y r.2 r.1) - deriv (x r.2) r.1‖ ^ 2 +
        ‖u₂_θ r.1 (x r.2 r.1, y r.2 r.1) - deriv (y r.2) r.1‖ ^ 2) ∂ν :=
    (integral_prod _ (hst₁.add hst₂)).symm
  have h_ml_eq : pairMarginalLoss (pairMarginalFlow q x y) u₁ₘ u₂ₘ u₁_θ u₂_θ =
      ∫ r, (‖u₁_θ r.1 (x r.2 r.1, y r.2 r.1) - u₁ₘ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2 +
        ‖u₂_θ r.1 (x r.2 r.1, y r.2 r.1) - u₂ₘ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2) ∂ν := by
    rw [pairMarginalLoss_def]; simp_rw [pairMarginalFlow_def]
    have hsm_sum : StronglyMeasurable (Function.uncurry fun t p ↦
        ‖u₁_θ t p - u₁ₘ t p‖ ^ 2 + ‖u₂_θ t p - u₂ₘ t p‖ ^ 2) :=
      ((continuous_fst.add continuous_snd).measurable.comp
        (((hu₁_meas.sub hum₁_sm.measurable).norm.pow_const 2).prodMk
          ((hu₂_meas.sub hum₂_sm.measurable).norm.pow_const 2))).stronglyMeasurable
    exact (integral_prod_comp_eq_integral_map q (fun ω t ↦ (x ω t, y ω t))
      (hxy.1.prodMk hxy.2.1) hsm_sum (hsm₁.add hsm₂)).symm
  have h_vc_eq : pairVarianceConst q x y u₁ₘ u₂ₘ =
      (∫ r, (‖deriv (x r.2) r.1‖ ^ 2 + ‖deriv (y r.2) r.1‖ ^ 2) ∂ν) -
        ∫ r, (‖u₁ₘ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2 +
          ‖u₂ₘ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2) ∂ν := by
    rw [pairVarianceConst_def]
    have heq_map (t : ℝ) : ∫ p, (‖u₁ₘ t p‖ ^ 2 + ‖u₂ₘ t p‖ ^ 2) ∂(pairMarginalFlow q x y t) =
        ∫ ω, (‖u₁ₘ t (x ω t, y ω t)‖ ^ 2 + ‖u₂ₘ t (x ω t, y ω t)‖ ^ 2) ∂q := by
      rw [pairMarginalFlow_def]
      exact integral_map ((hxy.1.prodMk hxy.2.1).comp measurable_prodMk_right).aemeasurable
        (((hum₁_sm.norm.pow 2).add (hum₂_sm.norm.pow 2)).comp_measurable
          measurable_prodMk_left).aestronglyMeasurable
    simp_rw [heq_map]; exact integral_prod_sub_eq q (hx_sq.add hy_sq) (hum₁_sq.add hum₂_sq)
  rw [h_cf_eq, h_ml_eq, h_vc_eq, hsum]

private theorem isMinOn_pairCFMLoss [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E) (u₁_marg u₂_marg u₁_θ u₂_θ : ℝ → E × E → E)
    (heq_θ : pairCFMLoss q x y u₁_θ u₂_θ =
      pairMarginalLoss (pairMarginalFlow q x y) u₁_marg u₂_marg u₁_θ u₂_θ +
        pairVarianceConst q x y u₁_marg u₂_marg)
    (heq_marg : pairCFMLoss q x y u₁_marg u₂_marg =
      pairMarginalLoss (pairMarginalFlow q x y) u₁_marg u₂_marg u₁_marg u₂_marg +
        pairVarianceConst q x y u₁_marg u₂_marg) :
    pairCFMLoss q x y u₁_marg u₂_marg ≤ pairCFMLoss q x y u₁_θ u₂_θ ∧
      pairCFMLoss q x y u₁_marg u₂_marg = pairVarianceConst q x y u₁_marg u₂_marg := by
  have hself : pairCFMLoss q x y u₁_marg u₂_marg = pairVarianceConst q x y u₁_marg u₂_marg := by
    rw [heq_marg, pairMarginalLoss_self, zero_add]
  refine ⟨?_, hself⟩
  rw [hself, heq_θ]
  linarith [pairMarginalLoss_nonneg (pairMarginalFlow q x y) u₁_marg u₂_marg u₁_θ u₂_θ]

/-- **Minimality of `(pairMarginalVelocity₁, pairMarginalVelocity₂)` for `pairCFMLoss`**: without
any assumed projection identity, `(pairMarginalVelocity₁, pairMarginalVelocity₂)` minimizes
`pairCFMLoss q x y` over all jointly measurable square-integrable velocity pairs. -/
theorem isMinOn_pairCFMLoss_of_pairMarginalVelocity
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (u₁_θ u₂_θ : ℝ → E × E → E)
    (hu₁_meas : Measurable (Function.uncurry u₁_θ))
    (hu₂_meas : Measurable (Function.uncurry u₂_θ))
    (hx_sq : Integrable (fun r ↦ ‖deriv (x r.2) r.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_sq : Integrable (fun r ↦ ‖deriv (y r.2) r.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hu₁_sq : Integrable (fun r ↦ ‖u₁_θ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hu₂_sq : Integrable (fun r ↦ ‖u₂_θ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    pairCFMLoss q x y (pairMarginalVelocity₁ q x y) (pairMarginalVelocity₂ q x y) ≤
        pairCFMLoss q x y u₁_θ u₂_θ ∧
      pairCFMLoss q x y (pairMarginalVelocity₁ q x y) (pairMarginalVelocity₂ q x y) =
        pairVarianceConst q x y (pairMarginalVelocity₁ q x y) (pairMarginalVelocity₂ q x y) := by
  have hG : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, (x r.2 r.1, y r.2 r.1)) :=
    measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap)
  have hdx_m : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (x r.2) r.1 :=
    (measurable_uncurry_deriv hxy.1 fun ω ↦ (hxy.2.2 ω).1).comp measurable_swap
  have hdy_m : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (y r.2) r.1 :=
    (measurable_uncurry_deriv hxy.2.1 fun ω ↦ (hxy.2.2 ω).2.1).comp measurable_swap
  have hcond := ae_eq_condExp_pairMarginalVelocity q hxy
    (integrable_of_norm_sq_integrable hdx_m.aestronglyMeasurable hx_sq)
    (integrable_of_norm_sq_integrable hdy_m.aestronglyMeasurable hy_sq)
  have hum₁_sm := stronglyMeasurable_pairMarginalVelocity₁ q x y
  have hum₂_sm := stronglyMeasurable_pairMarginalVelocity₂ q x y
  exact isMinOn_pairCFMLoss q x y (pairMarginalVelocity₁ q x y) (pairMarginalVelocity₂ q x y)
    u₁_θ u₂_θ
    (pairCFMLoss_eq_pairMarginalLoss_add_const_of_pairMarginalVelocity
      q hxy hu₁_meas hu₂_meas hx_sq hy_sq hu₁_sq hu₂_sq)
    (pairCFMLoss_eq_pairMarginalLoss_add_const_of_pairMarginalVelocity
      q hxy hum₁_sm.measurable hum₂_sm.measurable hx_sq hy_sq
      (integrable_norm_sq_of_ae_eq_condExp hcond.1
        (hum₁_sm.comp_measurable hG).aestronglyMeasurable hx_sq)
      (integrable_norm_sq_of_ae_eq_condExp hcond.2
        (hum₂_sm.comp_measurable hG).aestronglyMeasurable hy_sq))

/-- **Solving Dynamic QOT via Travelling Pair Flow Matching**: when $q = \gamma \otimes \gamma$
for an optimal static QOT coupling $\gamma \in \Pi(\mu_0, \mu_1)$ and `(x, y)` is an optimal
travelling pair family attaining `pathAction L` for a velocity-convex, velocity-coercive
Lagrangian `L`, the marginal velocity pair
`(pairMarginalVelocity₁ (γ.prod γ) x y, pairMarginalVelocity₂ (γ.prod γ) x y)` generates the
probability flow `π = pairMarginalFlow (γ.prod γ) x y` of dynamic QOT. -/
theorem solve_dynamic_qot_of_pairCFM_minimizer [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] {L : ℝ → E → E → E → E → ℝ≥0∞} (hconv : IsVelocityConvexLagrangian L)
    (hcoerc : IsVelocityCoerciveLagrangian L) {μ₀ μ₁ : Measure E} [IsFiniteMeasure μ₀]
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    (hγ_opt : ∫⁻ w : (E × E) × (E × E), pathAction L w.1 w.2 ∂(γ.prod γ) = qotStatic L μ₀ μ₁)
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (hxy_opt : ∀ w, pairCurveAction L (x w) (y w) = pathAction L w.1 w.2)
    (hint : ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) 1, ‖(deriv (x ω) t, deriv (y ω) t)‖ₑ) ∂(γ.prod γ) < ∞) :
    have : IsFiniteMeasure γ := hγ.isFiniteMeasure
    let q := γ.prod γ
    let π := pairMarginalFlow q x y
    let u₁ := pairMarginalVelocity₁ q x y
    let u₂ := pairMarginalVelocity₂ q x y
    IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂ ∧
      TauCeti.IsContinuityEquation π (fun t p ↦ (u₁ t p, u₂ t p)) 0 1 ∧
      (∫⁻ t in Ioo (0 : ℝ) 1,
        ∫⁻ w, L t (x w t) (y w t) (deriv (x w) t) (deriv (y w) t) ∂q) = qotDynamic L μ₀ μ₁ ∧
      qotDynamic L μ₀ μ₁ = qotStatic L μ₀ μ₁ ∧ qotBB L μ₀ μ₁ ≤ qotDynamic L μ₀ μ₁ := by
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  have hL := hconv.isMeasurableLagrangian
  have hSD := qotStatic_eq_qotDynamic hL ⟨x, y, hxy, hxy_opt⟩ μ₀ μ₁
  have hdx := (measurable_uncurry_deriv hxy.1 fun ω ↦ (hxy.2.2 ω).1).comp measurable_swap
  have hdy := (measurable_uncurry_deriv hxy.2.1 fun ω ↦ (hxy.2.2 ω).2.1).comp measurable_swap
  have hmeas : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦
      L r.1 (x r.2 r.1) (y r.2 r.1) (deriv (x r.2) r.1) (deriv (y r.2) r.1) :=
    hL.comp (measurable_fst.prodMk ((hxy.1.comp measurable_swap).prodMk
      ((hxy.2.1.comp measurable_swap).prodMk (hdx.prodMk hdy))))
  have hact_eq : (∫⁻ t in Ioo (0 : ℝ) 1,
      ∫⁻ w, L t (x w t) (y w t) (deriv (x w) t) (deriv (y w) t) ∂(γ.prod γ)) =
      qotDynamic L μ₀ μ₁ := by
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    change (∫⁻ w, pairCurveAction L (x w) (y w) ∂(γ.prod γ)) = qotDynamic L μ₀ μ₁
    simp_rw [hxy_opt]; rw [hγ_opt, hSD]
  exact ⟨isAdmissibleBBFlow_pairMarginalFlow hγ hxy hint,
    isContinuityEquation_pairMarginalFlow (γ.prod γ) hxy hint,
    hact_eq, hSD.symm, qotBB_le_qotDynamic hconv hcoerc μ₀ μ₁⟩

end TrainingLossDesign

end Papers.arxiv_2609_20008
