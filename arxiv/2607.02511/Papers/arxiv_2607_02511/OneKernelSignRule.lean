module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02511.OrdersAndRegularity

/-!
# The One-Kernel Sign Rule

This module formalizes the one-kernel probabilistic sign rule for positive weight integrals and
series in Lean with standard axioms, building on `OrdersAndRegularity.lean`.

## Main declarations

* `Papers.arxiv_2607_02511.integrable_lambdaKernel_inducedLaw`,
  `Papers.arxiv_2607_02511.hasDerivAt_log_weightIntegral`,
  `Papers.arxiv_2607_02511.deriv_log_weightIntegral_eq_integral_lambdaKernel`,
  `Papers.arxiv_2607_02511.hasLaw_deriv_log_weightIntegral`:
  score identity expressing $\partial_\lambda \log \Phi(\lambda, \theta)$ as the expectation of
  $K_\lambda$ under $P_\theta$.
* `Papers.arxiv_2607_02511.deriv_log_div_weightIntegral_eq_sub_integral`,
  `Papers.arxiv_2607_02511.monotoneOn_div_weightIntegral_of_stochasticLe`,
  `Papers.arxiv_2607_02511.antitoneOn_div_weightIntegral_of_stochasticLe`:
  quotient log-derivative expectation difference and quotient monotonicity under the usual
  stochastic order.
* `Papers.arxiv_2607_02511.hasDerivAt_integral_inducedLaw`,
  `Papers.arxiv_2607_02511.deriv_integral_inducedLaw_eq_add_covariance`:
  differentiation formula for parameter-dependent expectations under the induced law.
* `Papers.arxiv_2607_02511.oneKernel_sign_rule`,
  `Papers.arxiv_2607_02511.oneKernel_quotient_sign_rule`,
  `Papers.arxiv_2607_02511.biernacki_krzyz_sign_rule`:
  one-kernel sign rules for parameter quotients and the Biernacki–Krzyż form.

## Source correspondence

* Subsection 2.2, The one-kernel Sign Rule:
  * Proposition: `integrable_lambdaKernel_inducedLaw`,
    `hasDerivAt_log_weightIntegral`, `deriv_log_weightIntegral_eq_integral_lambdaKernel`,
    `hasLaw_deriv_log_weightIntegral`.
  * Corollary:
    `deriv_log_div_weightIntegral_eq_sub_integral`,
    `hasLaw_deriv_log_div_weightIntegral_eq_sub_integral`.
  * Theorem: `monotoneOn_div_weightIntegral_of_stochasticLe`,
    `antitoneOn_div_weightIntegral_of_stochasticLe`.
  * Proposition:
    `hasDerivAt_integral_inducedLaw`, `deriv_integral_inducedLaw_eq_add_covariance`,
    `hasLaw_deriv_integral_inducedLaw_eq_add_covariance`.
  * Theorem: `oneKernel_sign_rule`, `oneKernel_quotient_sign_rule`.
  * Corollary: `biernacki_krzyz_sign_rule`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. The One-Kernel Sign Rule -/

section OneKernelSignRule

private theorem differentiableAt_weight_of_hasParamRegularity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} {Λ : Set ℝ} (hΛ : IsOpen Λ) {v : ℝ → α → ℝ}
    (hv : HasParamRegularity μ J Λ v) {l : ℝ} (hl : l ∈ Λ) {t : α} (ht : t ∈ J) :
    DifferentiableAt ℝ (fun r ↦ v r t) l :=
  ((hv.hasDerivDomination.contDiffOn t ht).differentiableOn one_ne_zero l hl).differentiableAt
    (hΛ.mem_nhds hl)

private theorem weightIntegral_pos_of_hasParamRegularity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    {w : ℝ → ℝ → α → ℝ} {θ : ℝ} (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t))
    {l : ℝ} (hl : l ∈ Λ) :
    0 < weightIntegral μ J w l θ :=
  weightIntegral_pos hJ hμJ (hw.integrableOn l hl) (hw.pos l hl)

private theorem hasDerivAt_weightIntegral_of_hasParamRegularity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {w : ℝ → ℝ → α → ℝ} {θ : ℝ} (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t))
    {l : ℝ} (hl : l ∈ Λ) :
    IntegrableOn (fun t ↦ lambdaKernel w l θ t * w l θ t) J μ ∧
      HasDerivAt (fun r ↦ weightIntegral μ J w r θ)
        (∫ t in J, lambdaKernel w l θ t * w l θ t ∂μ) l := by
  obtain ⟨hint, hderiv⟩ := hw.hasDerivDomination.hasDerivAt_setIntegral hJ hΛ hl
  have hcongr : EqOn (fun t ↦ deriv (fun s ↦ w s θ t) l)
      (fun t ↦ lambdaKernel w l θ t * w l θ t) J := fun t ht ↦
    deriv_weight_eq_lambdaKernel_mul (hw.pos l hl t ht)
      (differentiableAt_weight_of_hasParamRegularity hΛ hw hl ht)
  have hint' : IntegrableOn (fun t ↦ lambdaKernel w l θ t * w l θ t) J μ :=
    hint.congr_fun hcongr hJ
  have hderiv' : HasDerivAt (fun r ↦ weightIntegral μ J w r θ)
      (∫ t in J, lambdaKernel w l θ t * w l θ t ∂μ) l := by
    rw [← setIntegral_congr_fun hJ hcongr]
    exact hderiv
  exact ⟨hint', hderiv'⟩

/-- Under parameter regularity, the $\lambda$-kernel $K_\lambda$ is integrable with respect to the
induced probability law $P_\theta$. -/
theorem integrable_lambdaKernel_inducedLaw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {w : ℝ → ℝ → α → ℝ} {θ : ℝ} (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t))
    {l : ℝ} (hl : l ∈ Λ) :
    Integrable (lambdaKernel w l θ) (inducedLaw μ J w l θ) := by
  have hΦ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw hl
  have hint_prod := (hasDerivAt_weightIntegral_of_hasParamRegularity hJ hΛ hw hl).1
  exact (integrable_inducedLaw_iff hJ hΦ (fun t ht ↦ (hw.pos l hl t ht).le)
    (hw.integrableOn l hl).aestronglyMeasurable).mpr hint_prod

/-- Score identity (`HasDerivAt` form): $\lambda \mapsto \log \Phi(\lambda, \theta)$ is
differentiable at $\lambda \in \Lambda$ with derivative $\int K_\lambda(t)\,\mathrm{d}P_\theta(t)$.
-/
theorem hasDerivAt_log_weightIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {w : ℝ → ℝ → α → ℝ} {θ : ℝ} (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t))
    {l : ℝ} (hl : l ∈ Λ) :
    HasDerivAt (fun r ↦ Real.log (weightIntegral μ J w r θ))
      (∫ t, lambdaKernel w l θ t ∂(inducedLaw μ J w l θ)) l := by
  have hΦ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw hl
  have hderiv := (hasDerivAt_weightIntegral_of_hasParamRegularity hJ hΛ hw hl).2
  have hlog := hderiv.log hΦ.ne'
  have heq : (∫ t in J, lambdaKernel w l θ t * w l θ t ∂μ) / weightIntegral μ J w l θ =
      ∫ t, lambdaKernel w l θ t ∂(inducedLaw μ J w l θ) := by
    rw [integral_inducedLaw hJ (hw.integrableOn l hl).aestronglyMeasurable
      (fun t ht ↦ (hw.pos l hl t ht).le) hΦ.le]
    ring
  rwa [heq] at hlog

/-- Score identity: $\partial_\lambda \log \Phi(\lambda, \theta) =
\int K_\lambda(t)\,\mathrm{d}P_\theta(t)$. -/
theorem deriv_log_weightIntegral_eq_integral_lambdaKernel {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    (hΛ : IsOpen Λ) {w : ℝ → ℝ → α → ℝ} {θ : ℝ}
    (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t)) {l : ℝ} (hl : l ∈ Λ) :
    deriv (fun r ↦ Real.log (weightIntegral μ J w r θ)) l =
      ∫ t, lambdaKernel w l θ t ∂(inducedLaw μ J w l θ) :=
  (hasDerivAt_log_weightIntegral hJ hμJ hΛ hw hl).deriv

/-- Random-variable (`HasLaw`) form of the score identity: if $X \sim P_\theta$, then
$\partial_\lambda \log \Phi(\lambda, \theta) = \mathbb{E}[K_\lambda(X)]$. -/
theorem hasLaw_deriv_log_weightIntegral {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P_amb : Measure Ω} {X : Ω → α} {μ : Measure α} {J : Set α} (hJ : MeasurableSet J)
    (hμJ : 0 < μ J) {Λ : Set ℝ} (hΛ : IsOpen Λ) {w : ℝ → ℝ → α → ℝ} {θ : ℝ}
    (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t)) {l : ℝ} (hl : l ∈ Λ)
    (hX : HasLaw X (inducedLaw μ J w l θ) P_amb) :
    deriv (fun r ↦ Real.log (weightIntegral μ J w r θ)) l =
      ∫ v, lambdaKernel w l θ (X v) ∂P_amb := by
  have hint := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw hl
  have hmap : ∫ v, lambdaKernel w l θ (X v) ∂P_amb =
      ∫ t, lambdaKernel w l θ t ∂(inducedLaw μ J w l θ) := by
    rw [← hX.map_eq, integral_map hX.aemeasurable (hX.map_eq ▸ hint.aestronglyMeasurable)]
  rw [hmap]
  exact deriv_log_weightIntegral_eq_integral_lambdaKernel hJ hμJ hΛ hw hl

/-- Quotient log-derivative expectation difference: when $K_\lambda$ agrees for $\theta_1$ and
$\theta_2$ on $J$, $\partial_\lambda \log(\Phi(\lambda, \theta_1) / \Phi(\lambda, \theta_2)) =
\int K_\lambda\,\mathrm{d}P_{\theta_1} - \int K_\lambda\,\mathrm{d}P_{\theta_2}$. -/
theorem deriv_log_div_weightIntegral_eq_sub_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    (hΛ : IsOpen Λ) {w : ℝ → ℝ → α → ℝ} {θ₁ θ₂ : ℝ}
    (hw₁ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₁ t))
    (hw₂ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₂ t)) {l : ℝ} (hl : l ∈ Λ)
    (hk : ∀ t ∈ J, lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t) :
    deriv (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) l =
      ∫ t, lambdaKernel w l θ₁ t ∂(inducedLaw μ J w l θ₁) -
        ∫ t, lambdaKernel w l θ₁ t ∂(inducedLaw μ J w l θ₂) := by
  have hd₁ := hasDerivAt_log_weightIntegral hJ hμJ hΛ hw₁ hl
  have hd₂ := hasDerivAt_log_weightIntegral hJ hμJ hΛ hw₂ hl
  have hlog_eq :
      (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) =ᶠ[𝓝 l]
        fun r ↦ Real.log (weightIntegral μ J w r θ₁) -
          Real.log (weightIntegral μ J w r θ₂) := by
    filter_upwards [hΛ.mem_nhds hl] with r hr
    exact Real.log_div (weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₁ hr).ne'
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₂ hr).ne'
  rw [hlog_eq.deriv_eq, (hd₁.fun_sub hd₂).deriv]
  have hae₂ : lambdaKernel w l θ₁ =ᵐ[inducedLaw μ J w l θ₂] lambdaKernel w l θ₂ := by
    have hmem : ∀ᵐ t ∂(inducedLaw μ J w l θ₂), t ∈ J := by
      rw [ae_iff]
      exact inducedLaw_compl_eq_zero hJ w l θ₂
    filter_upwards [hmem] with t ht using hk t ht
  rw [integral_congr_ae hae₂]

/-- Random-variable (`HasLaw`) form of `deriv_log_div_weightIntegral_eq_sub_integral`. -/
theorem hasLaw_deriv_log_div_weightIntegral_eq_sub_integral {α Ω₁ Ω₂ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁_amb : Measure Ω₁}
    {P₂_amb : Measure Ω₂} {X₁ : Ω₁ → α} {X₂ : Ω₂ → α} {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {w : ℝ → ℝ → α → ℝ} {θ₁ θ₂ : ℝ}
    (hw₁ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₁ t))
    (hw₂ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₂ t)) {l : ℝ} (hl : l ∈ Λ)
    (hk : ∀ t ∈ J, lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hX₁ : HasLaw X₁ (inducedLaw μ J w l θ₁) P₁_amb)
    (hX₂ : HasLaw X₂ (inducedLaw μ J w l θ₂) P₂_amb) :
    deriv (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) l =
      ∫ v, lambdaKernel w l θ₁ (X₁ v) ∂P₁_amb -
        ∫ v, lambdaKernel w l θ₁ (X₂ v) ∂P₂_amb := by
  have hint₁ := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw₁ hl
  have hint₂_k := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw₂ hl
  have hae₂ : lambdaKernel w l θ₁ =ᵐ[inducedLaw μ J w l θ₂] lambdaKernel w l θ₂ := by
    have hmem : ∀ᵐ t ∂(inducedLaw μ J w l θ₂), t ∈ J := by
      rw [ae_iff]
      exact inducedLaw_compl_eq_zero hJ w l θ₂
    filter_upwards [hmem] with t ht using hk t ht
  have hint₂ : Integrable (lambdaKernel w l θ₁) (inducedLaw μ J w l θ₂) :=
    hint₂_k.congr hae₂.symm
  have h1 : ∫ v, lambdaKernel w l θ₁ (X₁ v) ∂P₁_amb =
      ∫ t, lambdaKernel w l θ₁ t ∂(inducedLaw μ J w l θ₁) := by
    rw [← hX₁.map_eq, integral_map hX₁.aemeasurable (hX₁.map_eq ▸ hint₁.aestronglyMeasurable)]
  have h2 : ∫ v, lambdaKernel w l θ₁ (X₂ v) ∂P₂_amb =
      ∫ t, lambdaKernel w l θ₁ t ∂(inducedLaw μ J w l θ₂) := by
    rw [← hX₂.map_eq, integral_map hX₂.aemeasurable (hX₂.map_eq ▸ hint₂.aestronglyMeasurable)]
  rw [h1, h2]
  exact deriv_log_div_weightIntegral_eq_sub_integral hJ hμJ hΛ hw₁ hw₂ hl hk

private theorem continuousOn_and_differentiableOn_log_div {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    (hΛ : IsOpen Λ) {w : ℝ → ℝ → α → ℝ} {θ₁ θ₂ : ℝ}
    (hw₁ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₁ t))
    (hw₂ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₂ t)) :
    ContinuousOn
        (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) Λ ∧
      DifferentiableOn ℝ
        (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) Λ := by
  have hdiff : DifferentiableOn ℝ
      (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) Λ := by
    intro l hl
    have hlog₁ := hasDerivAt_log_weightIntegral hJ hμJ hΛ hw₁ hl
    have hlog₂ := hasDerivAt_log_weightIntegral hJ hμJ hΛ hw₂ hl
    have hlog_eq :
        (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) =ᶠ[𝓝 l]
          fun r ↦ Real.log (weightIntegral μ J w r θ₁) -
            Real.log (weightIntegral μ J w r θ₂) := by
      filter_upwards [hΛ.mem_nhds hl] with r hr
      exact Real.log_div (weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₁ hr).ne'
        (weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₂ hr).ne'
    have hd : DifferentiableAt ℝ
        (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) l :=
      ((hlog₁.fun_sub hlog₂).differentiableAt).congr_of_eventuallyEq hlog_eq
    exact hd.differentiableWithinAt
  exact ⟨hdiff.continuousOn, hdiff⟩

private theorem monotoneOn_of_monotoneOn_log_pos {Λ : Set ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ l ∈ Λ, 0 < f l) (hf_mono : MonotoneOn (fun l ↦ Real.log (f l)) Λ) :
    MonotoneOn f Λ := fun l₁ hl₁ l₂ hl₂ hle ↦
  (Real.log_le_log_iff (hf_pos l₁ hl₁) (hf_pos l₂ hl₂)).mp (hf_mono hl₁ hl₂ hle)

private theorem antitoneOn_of_antitoneOn_log_pos {Λ : Set ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ l ∈ Λ, 0 < f l) (hf_anti : AntitoneOn (fun l ↦ Real.log (f l)) Λ) :
    AntitoneOn f Λ := fun l₁ hl₁ l₂ hl₂ hle ↦
  (Real.log_le_log_iff (hf_pos l₂ hl₂) (hf_pos l₁ hl₁)).mp (hf_anti hl₁ hl₂ hle)

/-- Quotient monotonicity under usual stochastic order: if $K_\lambda$ is independent of
$\theta$, $K_\lambda$ is nondecreasing on $J$, and $P_{\theta_2} \le_{\mathrm{st}} P_{\theta_1}$
for every $\lambda \in \Lambda$, then $\lambda \mapsto \Phi(\lambda, \theta_1) /
\Phi(\lambda, \theta_2)$ is nondecreasing on $\Lambda$. -/
theorem monotoneOn_div_weightIntegral_of_stochasticLe {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J)
    {Λ : Set ℝ} (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) {w : ℝ → ℝ → α → ℝ} {θ₁ θ₂ : ℝ}
    (hw₁ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₁ t))
    (hw₂ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₂ t))
    (hk : ∀ l ∈ Λ, ∀ t ∈ J, lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hk_mono : ∀ l ∈ Λ, MonotoneOn (lambdaKernel w l θ₁) J)
    (hst : ∀ l ∈ Λ, StochasticLe J (inducedLaw μ J w l θ₂) (inducedLaw μ J w l θ₁)) :
    MonotoneOn (fun l ↦ weightIntegral μ J w l θ₁ / weightIntegral μ J w l θ₂) Λ := by
  obtain ⟨hcont, hdiff⟩ := continuousOn_and_differentiableOn_log_div hJ hμJ hΛ hw₁ hw₂
  have hlog_mono : MonotoneOn
      (fun l ↦ Real.log (weightIntegral μ J w l θ₁ / weightIntegral μ J w l θ₂)) Λ := by
    refine monotoneOn_of_deriv_nonneg hΛconv hcont (hdiff.mono interior_subset) fun l hl ↦ ?_
    have hlΛ : l ∈ Λ := interior_subset hl
    rw [deriv_log_div_weightIntegral_eq_sub_integral hJ hμJ hΛ hw₁ hw₂ hlΛ (hk l hlΛ), sub_nonneg]
    have hΦ₁ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₁ hlΛ
    have hΦ₂ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₂ hlΛ
    have : IsProbabilityMeasure (inducedLaw μ J w l θ₁) :=
      isProbabilityMeasure_inducedLaw hJ (hw₁.integrableOn l hlΛ) hΦ₁
        (fun t ht ↦ (hw₁.pos l hlΛ t ht).le)
    have : IsProbabilityMeasure (inducedLaw μ J w l θ₂) :=
      isProbabilityMeasure_inducedLaw hJ (hw₂.integrableOn l hlΛ) hΦ₂
        (fun t ht ↦ (hw₂.pos l hlΛ t ht).le)
    have hint₁ := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw₁ hlΛ
    have hint₂_k := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw₂ hlΛ
    have hae₂ : lambdaKernel w l θ₁ =ᵐ[inducedLaw μ J w l θ₂] lambdaKernel w l θ₂ := by
      have hmem : ∀ᵐ t ∂(inducedLaw μ J w l θ₂), t ∈ J := by
        rw [ae_iff]
        exact inducedLaw_compl_eq_zero hJ w l θ₂
      filter_upwards [hmem] with t ht using hk l hlΛ t ht
    have hint₂ := hint₂_k.congr hae₂.symm
    exact integral_le_of_stochasticLe_of_monotoneOn hJ (inducedLaw_compl_eq_zero hJ w l θ₂)
      (inducedLaw_compl_eq_zero hJ w l θ₁) (hst l hlΛ) (hk_mono l hlΛ) hint₂ hint₁
  exact monotoneOn_of_monotoneOn_log_pos
    (fun l hl ↦ div_pos (weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₁ hl)
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₂ hl)) hlog_mono

/-- Quotient antitonicity under usual stochastic order: if $K_\lambda$ is independent of
$\theta$, $K_\lambda$ is nonincreasing on $J$, and $P_{\theta_2} \le_{\mathrm{st}} P_{\theta_1}$
for every $\lambda \in \Lambda$, then $\lambda \mapsto \Phi(\lambda, \theta_1) /
\Phi(\lambda, \theta_2)$ is nonincreasing on $\Lambda$. -/
theorem antitoneOn_div_weightIntegral_of_stochasticLe {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J)
    {Λ : Set ℝ} (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) {w : ℝ → ℝ → α → ℝ} {θ₁ θ₂ : ℝ}
    (hw₁ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₁ t))
    (hw₂ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₂ t))
    (hk : ∀ l ∈ Λ, ∀ t ∈ J, lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hk_anti : ∀ l ∈ Λ, AntitoneOn (lambdaKernel w l θ₁) J)
    (hst : ∀ l ∈ Λ, StochasticLe J (inducedLaw μ J w l θ₂) (inducedLaw μ J w l θ₁)) :
    AntitoneOn (fun l ↦ weightIntegral μ J w l θ₁ / weightIntegral μ J w l θ₂) Λ := by
  obtain ⟨hcont, hdiff⟩ := continuousOn_and_differentiableOn_log_div hJ hμJ hΛ hw₁ hw₂
  have hlog_anti : AntitoneOn
      (fun l ↦ Real.log (weightIntegral μ J w l θ₁ / weightIntegral μ J w l θ₂)) Λ := by
    refine antitoneOn_of_deriv_nonpos hΛconv hcont (hdiff.mono interior_subset) fun l hl ↦ ?_
    have hlΛ : l ∈ Λ := interior_subset hl
    rw [deriv_log_div_weightIntegral_eq_sub_integral hJ hμJ hΛ hw₁ hw₂ hlΛ (hk l hlΛ), sub_nonpos]
    have hΦ₁ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₁ hlΛ
    have hΦ₂ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₂ hlΛ
    have : IsProbabilityMeasure (inducedLaw μ J w l θ₁) :=
      isProbabilityMeasure_inducedLaw hJ (hw₁.integrableOn l hlΛ) hΦ₁
        (fun t ht ↦ (hw₁.pos l hlΛ t ht).le)
    have : IsProbabilityMeasure (inducedLaw μ J w l θ₂) :=
      isProbabilityMeasure_inducedLaw hJ (hw₂.integrableOn l hlΛ) hΦ₂
        (fun t ht ↦ (hw₂.pos l hlΛ t ht).le)
    have hint₁ := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw₁ hlΛ
    have hint₂_k := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw₂ hlΛ
    have hae₂ : lambdaKernel w l θ₁ =ᵐ[inducedLaw μ J w l θ₂] lambdaKernel w l θ₂ := by
      have hmem : ∀ᵐ t ∂(inducedLaw μ J w l θ₂), t ∈ J := by
        rw [ae_iff]
        exact inducedLaw_compl_eq_zero hJ w l θ₂
      filter_upwards [hmem] with t ht using hk l hlΛ t ht
    have hint₂ := hint₂_k.congr hae₂.symm
    exact integral_ge_of_stochasticLe_of_antitoneOn hJ (inducedLaw_compl_eq_zero hJ w l θ₂)
      (inducedLaw_compl_eq_zero hJ w l θ₁) (hst l hlΛ) (hk_anti l hlΛ) hint₂ hint₁
  exact antitoneOn_of_antitoneOn_log_pos
    (fun l hl ↦ div_pos (weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₁ hl)
      (weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₂ hl)) hlog_anti

/-- Under dominated regularity of $(r, t) \mapsto h(r, t)\, w_{r, \theta}(t)$, integrability of
$\partial_\lambda h_\lambda$ under $P_\theta$ automatically yields integrability of
$h_\lambda \cdot K_\lambda$ under $P_\theta$. -/
theorem integrable_mul_lambdaKernel_inducedLaw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {w : ℝ → ℝ → α → ℝ} {θ : ℝ} (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t))
    {h : ℝ → α → ℝ} (hhw : HasDerivDomination μ J Λ (fun r t ↦ h r t * w r θ t)) {l : ℝ}
    (hl : l ∈ Λ) (hh_diff : ∀ t ∈ J, DifferentiableAt ℝ (fun r ↦ h r t) l)
    (hdh_int : Integrable (fun t ↦ deriv (fun r ↦ h r t) l) (inducedLaw μ J w l θ)) :
    Integrable (fun t ↦ h l t * lambdaKernel w l θ t) (inducedLaw μ J w l θ) := by
  have hΦ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw hl
  have hhw_deriv_int : IntegrableOn (fun t ↦ deriv (fun r ↦ h r t * w r θ t) l) J μ :=
    (hhw.hasDerivAt_setIntegral hJ hΛ hl).1
  have hdh_on : IntegrableOn (fun t ↦ deriv (fun r ↦ h r t) l * w l θ t) J μ :=
    (integrable_inducedLaw_iff hJ hΦ (fun t ht ↦ (hw.pos l hl t ht).le)
      (hw.integrableOn l hl).aestronglyMeasurable).mp hdh_int
  have hid : EqOn (fun t ↦ deriv (fun r ↦ h r t * w r θ t) l - deriv (fun r ↦ h r t) l * w l θ t)
      (fun t ↦ (h l t * lambdaKernel w l θ t) * w l θ t) J := by
    intro t ht
    have hd_w := differentiableAt_weight_of_hasParamRegularity hΛ hw hl ht
    have hprod := ((hh_diff t ht).hasDerivAt.fun_mul hd_w.hasDerivAt).deriv
    dsimp only at hprod ⊢
    rw [hprod, deriv_weight_eq_lambdaKernel_mul (hw.pos l hl t ht) hd_w]
    ring
  have hint_prod : IntegrableOn (fun t ↦ (h l t * lambdaKernel w l θ t) * w l θ t) J μ :=
    (hhw_deriv_int.sub hdh_on).congr_fun hid hJ
  exact (integrable_inducedLaw_iff hJ hΦ (fun t ht ↦ (hw.pos l hl t ht).le)
    (hw.integrableOn l hl).aestronglyMeasurable).mpr hint_prod

/-- Differentiation of parameter-dependent expectation under the induced law (`HasDerivAt` form):
$\partial_\lambda \mathbb{E}_{P_\theta}[h_\lambda] = \mathbb{E}_{P_\theta}[\partial_\lambda
h_\lambda] + \mathrm{Cov}_{P_\theta}(h_\lambda, K_\lambda)$. -/
theorem hasDerivAt_integral_inducedLaw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {w : ℝ → ℝ → α → ℝ} {θ : ℝ} (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t))
    {h : ℝ → α → ℝ} (hhw : HasDerivDomination μ J Λ (fun r t ↦ h r t * w r θ t)) {l : ℝ}
    (hl : l ∈ Λ) (hh_diff : ∀ t ∈ J, DifferentiableAt ℝ (fun r ↦ h r t) l)
    (hh_int : Integrable (h l) (inducedLaw μ J w l θ))
    (hdh_int : Integrable (fun t ↦ deriv (fun r ↦ h r t) l) (inducedLaw μ J w l θ)) :
    HasDerivAt (fun r ↦ ∫ t, h r t ∂(inducedLaw μ J w r θ))
      (∫ t, deriv (fun r ↦ h r t) l ∂(inducedLaw μ J w l θ) +
        cov[h l, lambdaKernel w l θ; inducedLaw μ J w l θ]) l := by
  let Φ : ℝ → ℝ := fun r ↦ weightIntegral μ J w r θ
  let N : ℝ → ℝ := fun r ↦ ∫ t in J, h r t * w r θ t ∂μ
  have hΦ_pos : 0 < Φ l := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw hl
  have : IsProbabilityMeasure (inducedLaw μ J w l θ) :=
    isProbabilityMeasure_inducedLaw hJ (hw.integrableOn l hl) hΦ_pos
      (fun t ht ↦ (hw.pos l hl t ht).le)
  have hK_int := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw hl
  have hhK_int := integrable_mul_lambdaKernel_inducedLaw hJ hμJ hΛ hw hhw hl hh_diff hdh_int
  have hR_eq : (fun r ↦ ∫ t, h r t ∂(inducedLaw μ J w r θ)) =ᶠ[𝓝 l] fun r ↦ N r / Φ r := by
    filter_upwards [hΛ.mem_nhds hl] with r hr
    have hΦr := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw hr
    rw [integral_inducedLaw hJ (hw.integrableOn r hr).aestronglyMeasurable
      (fun t ht ↦ (hw.pos r hr t ht).le) hΦr.le]
    dsimp [N, Φ]
    ring
  have hN_deriv := (hhw.hasDerivAt_setIntegral hJ hΛ hl).2
  have hΦ_deriv := (hasDerivAt_weightIntegral_of_hasParamRegularity hJ hΛ hw hl).2
  have hquot := hN_deriv.fun_div hΦ_deriv hΦ_pos.ne'
  have hdh_on : IntegrableOn (fun t ↦ deriv (fun r ↦ h r t) l * w l θ t) J μ :=
    (integrable_inducedLaw_iff hJ hΦ_pos (fun t ht ↦ (hw.pos l hl t ht).le)
      (hw.integrableOn l hl).aestronglyMeasurable).mp hdh_int
  have hhK_on : IntegrableOn (fun t ↦ h l t * (lambdaKernel w l θ t * w l θ t)) J μ := by
    have hhK_on0 := (integrable_inducedLaw_iff hJ hΦ_pos (fun t ht ↦ (hw.pos l hl t ht).le)
      (hw.integrableOn l hl).aestronglyMeasurable).mp hhK_int
    exact hhK_on0.congr_fun (fun t _ ↦ mul_assoc _ _ _) hJ
  have hN'_eq : ∫ t in J, deriv (fun s ↦ h s t * w s θ t) l ∂μ =
      (∫ t in J, deriv (fun r ↦ h r t) l * w l θ t ∂μ) +
        ∫ t in J, h l t * (lambdaKernel w l θ t * w l θ t) ∂μ := by
    rw [← integral_add hdh_on hhK_on]
    refine setIntegral_congr_fun hJ fun t ht ↦ ?_
    have hd_w := differentiableAt_weight_of_hasParamRegularity hΛ hw hl ht
    rw [((hh_diff t ht).hasDerivAt.fun_mul hd_w.hasDerivAt).deriv,
      deriv_weight_eq_lambdaKernel_mul (hw.pos l hl t ht) hd_w]
  have hdh_exp : ∫ t, deriv (fun r ↦ h r t) l ∂(inducedLaw μ J w l θ) =
      (∫ t in J, deriv (fun r ↦ h r t) l * w l θ t ∂μ) / Φ l := by
    rw [integral_inducedLaw hJ (hw.integrableOn l hl).aestronglyMeasurable
      (fun t ht ↦ (hw.pos l hl t ht).le) hΦ_pos.le]
    dsimp [Φ]
    ring
  have hh_exp : ∫ t, h l t ∂(inducedLaw μ J w l θ) = N l / Φ l := by
    rw [integral_inducedLaw hJ (hw.integrableOn l hl).aestronglyMeasurable
      (fun t ht ↦ (hw.pos l hl t ht).le) hΦ_pos.le]
    dsimp [N, Φ]
    ring
  have hK_exp : ∫ t, lambdaKernel w l θ t ∂(inducedLaw μ J w l θ) =
      (∫ t in J, lambdaKernel w l θ t * w l θ t ∂μ) / Φ l := by
    rw [integral_inducedLaw hJ (hw.integrableOn l hl).aestronglyMeasurable
      (fun t ht ↦ (hw.pos l hl t ht).le) hΦ_pos.le]
    dsimp [Φ]
    ring
  have hhK_exp : ∫ t, h l t * lambdaKernel w l θ t ∂(inducedLaw μ J w l θ) =
      (∫ t in J, h l t * (lambdaKernel w l θ t * w l θ t) ∂μ) / Φ l := by
    rw [integral_inducedLaw hJ (hw.integrableOn l hl).aestronglyMeasurable
      (fun t ht ↦ (hw.pos l hl t ht).le) hΦ_pos.le]
    dsimp [Φ]
    simp_rw [mul_assoc]
    ring
  have hcov : cov[h l, lambdaKernel w l θ; inducedLaw μ J w l θ] =
      ∫ t, h l t * lambdaKernel w l θ t ∂(inducedLaw μ J w l θ) -
        (∫ t, h l t ∂(inducedLaw μ J w l θ)) *
          (∫ t, lambdaKernel w l θ t ∂(inducedLaw μ J w l θ)) := by
    rw [covariance]
    have hid : (fun t ↦ (h l t - ∫ y, h l y ∂(inducedLaw μ J w l θ)) *
          (lambdaKernel w l θ t - ∫ y, lambdaKernel w l θ y ∂(inducedLaw μ J w l θ))) =
        fun t ↦ h l t * lambdaKernel w l θ t -
          (∫ y, lambdaKernel w l θ y ∂(inducedLaw μ J w l θ)) * h l t -
          (∫ y, h l y ∂(inducedLaw μ J w l θ)) * lambdaKernel w l θ t +
          (∫ y, h l y ∂(inducedLaw μ J w l θ)) *
            (∫ y, lambdaKernel w l θ y ∂(inducedLaw μ J w l θ)) := by
      ext t
      ring
    simp_rw [hid]
    rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    · ring
    · exact hhK_int
    · exact hh_int.const_mul _
    · exact hhK_int.sub (hh_int.const_mul _)
    · exact hK_int.const_mul _
    · exact (hhK_int.sub (hh_int.const_mul _)).sub (hK_int.const_mul _)
    · exact integrable_const _
  have hval : ((∫ t in J, deriv (fun s ↦ h s t * w s θ t) l ∂μ) * Φ l -
      N l * ∫ t in J, lambdaKernel w l θ t * w l θ t ∂μ) / (Φ l) ^ 2 =
      ∫ t, deriv (fun r ↦ h r t) l ∂(inducedLaw μ J w l θ) +
        cov[h l, lambdaKernel w l θ; inducedLaw μ J w l θ] := by
    rw [hN'_eq, hcov, hdh_exp, hhK_exp, hh_exp, hK_exp]
    field_simp [hΦ_pos.ne']
    ring
  exact (hval ▸ hquot).congr_of_eventuallyEq hR_eq

/-- Differentiation of parameter-dependent expectation under the induced law:
$\partial_\lambda \mathbb{E}_{P_\theta}[h_\lambda] = \mathbb{E}_{P_\theta}[\partial_\lambda
h_\lambda] + \mathrm{Cov}_{P_\theta}(h_\lambda, K_\lambda)$. -/
theorem deriv_integral_inducedLaw_eq_add_covariance {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    (hΛ : IsOpen Λ) {w : ℝ → ℝ → α → ℝ} {θ : ℝ}
    (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t)) {h : ℝ → α → ℝ}
    (hhw : HasDerivDomination μ J Λ (fun r t ↦ h r t * w r θ t)) {l : ℝ} (hl : l ∈ Λ)
    (hh_diff : ∀ t ∈ J, DifferentiableAt ℝ (fun r ↦ h r t) l)
    (hh_int : Integrable (h l) (inducedLaw μ J w l θ))
    (hdh_int : Integrable (fun t ↦ deriv (fun r ↦ h r t) l) (inducedLaw μ J w l θ)) :
    deriv (fun r ↦ ∫ t, h r t ∂(inducedLaw μ J w r θ)) l =
      ∫ t, deriv (fun r ↦ h r t) l ∂(inducedLaw μ J w l θ) +
        cov[h l, lambdaKernel w l θ; inducedLaw μ J w l θ] :=
  (hasDerivAt_integral_inducedLaw hJ hμJ hΛ hw hhw hl hh_diff hh_int hdh_int).deriv

/-- Random-variable (`HasLaw`) form of `deriv_integral_inducedLaw_eq_add_covariance`. -/
theorem hasLaw_deriv_integral_inducedLaw_eq_add_covariance {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P_amb : Measure Ω} {X : Ω → α} {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {w : ℝ → ℝ → α → ℝ} {θ : ℝ} (hw : HasParamRegularity μ J Λ (fun l t ↦ w l θ t))
    {h : ℝ → α → ℝ} (hhw : HasDerivDomination μ J Λ (fun r t ↦ h r t * w r θ t)) {l : ℝ}
    (hl : l ∈ Λ) (hh_diff : ∀ t ∈ J, DifferentiableAt ℝ (fun r ↦ h r t) l)
    (hh_int : Integrable (h l) (inducedLaw μ J w l θ))
    (hdh_int : Integrable (fun t ↦ deriv (fun r ↦ h r t) l) (inducedLaw μ J w l θ))
    (hX : HasLaw X (inducedLaw μ J w l θ) P_amb) :
    deriv (fun r ↦ ∫ t, h r t ∂(inducedLaw μ J w r θ)) l =
      ∫ v, deriv (fun r ↦ h r (X v)) l ∂P_amb +
        cov[fun v ↦ h l (X v), fun v ↦ lambdaKernel w l θ (X v); P_amb] := by
  have hK_int := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw hl
  have hint_eq : ∫ v, deriv (fun r ↦ h r (X v)) l ∂P_amb =
      ∫ t, deriv (fun r ↦ h r t) l ∂(inducedLaw μ J w l θ) := by
    rw [← hX.map_eq, integral_map hX.aemeasurable (hX.map_eq ▸ hdh_int.aestronglyMeasurable)]
  have hcov_eq : cov[fun v ↦ h l (X v), fun v ↦ lambdaKernel w l θ (X v); P_amb] =
      cov[h l, lambdaKernel w l θ; inducedLaw μ J w l θ] := by
    have hcov := covariance_map_fun (Z := X) (μ := P_amb)
      (hX.map_eq ▸ hh_int.aestronglyMeasurable) (hX.map_eq ▸ hK_int.aestronglyMeasurable)
      hX.aemeasurable
    rw [hX.map_eq] at hcov
    exact hcov.symm
  rw [hint_eq, hcov_eq]
  exact deriv_integral_inducedLaw_eq_add_covariance hJ hμJ hΛ hw hhw hl hh_diff hh_int hdh_int

private theorem oneKernel_sign_rule_deriv_nonneg {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    (hΛ : IsOpen Λ) {w : ℝ → ℝ → α → ℝ} {θ₁ θ₂ : ℝ}
    (hw₁ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₁ t))
    (hw₂ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₂ t)) {l : ℝ} (hl : l ∈ Λ)
    (hk : ∀ t ∈ J, lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hk_mono : MonotoneOn (lambdaKernel w l θ₁) J ∨ AntitoneOn (lambdaKernel w l θ₁) J)
    (hl_mono : MonotoneOn (weightRatio w l θ₁ θ₂) J ∨ AntitoneOn (weightRatio w l θ₁ θ₂) J) :
    0 ≤ monotonicitySignOn J (lambdaKernel w l θ₁) *
      monotonicitySignOn J (weightRatio w l θ₁ θ₂) *
        deriv (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) l := by
  have hΦ₁ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₁ hl
  have hΦ₂ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₂ hl
  have : IsProbabilityMeasure (inducedLaw μ J w l θ₁) :=
    isProbabilityMeasure_inducedLaw hJ (hw₁.integrableOn l hl) hΦ₁
      (fun t ht ↦ (hw₁.pos l hl t ht).le)
  have : IsProbabilityMeasure (inducedLaw μ J w l θ₂) :=
    isProbabilityMeasure_inducedLaw hJ (hw₂.integrableOn l hl) hΦ₂
      (fun t ht ↦ (hw₂.pos l hl t ht).le)
  have hint₁ := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw₁ hl
  have hint₂_k := integrable_lambdaKernel_inducedLaw hJ hμJ hΛ hw₂ hl
  have hae₂ : lambdaKernel w l θ₁ =ᵐ[inducedLaw μ J w l θ₂] lambdaKernel w l θ₂ := by
    have hmem : ∀ᵐ t ∂(inducedLaw μ J w l θ₂), t ∈ J := by
      rw [ae_iff]
      exact inducedLaw_compl_eq_zero hJ w l θ₂
    filter_upwards [hmem] with t ht using hk t ht
  have hint₂ := hint₂_k.congr hae₂.symm
  have hdiff_eq := deriv_log_div_weightIntegral_eq_sub_integral hJ hμJ hΛ hw₁ hw₂ hl hk
  rw [hdiff_eq]
  rcases hk_mono with hk_inc | hk_dec <;> rcases hl_mono with hl_inc | hl_dec
  · rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn hk_inc with hk1 | ⟨hk0, _⟩
    · rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn hl_inc with hl1 | ⟨hl0, _⟩
      · have hst := stochasticLe_inducedLaw_of_monotoneOn_weightRatio hJ (hw₁.integrableOn l hl)
          (hw₂.integrableOn l hl) hΦ₁ hΦ₂ (fun t ht ↦ (hw₁.pos l hl t ht).le) (hw₂.pos l hl)
          hl_inc
        have hle := integral_le_of_stochasticLe_of_monotoneOn hJ
          (inducedLaw_compl_eq_zero hJ w l θ₂) (inducedLaw_compl_eq_zero hJ w l θ₁)
          hst hk_inc hint₂ hint₁
        rw [hk1, hl1, one_mul, one_mul, sub_nonneg]
        exact hle
      · simp [hl0]
    · simp [hk0]
  · rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn hk_inc with hk1 | ⟨hk0, _⟩
    · rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn hl_dec with hl1 | ⟨hl0, _⟩
      · have hst := stochasticLe_inducedLaw_of_antitoneOn_weightRatio hJ (hw₁.integrableOn l hl)
          (hw₂.integrableOn l hl) hΦ₁ hΦ₂ (hw₁.pos l hl) (hw₂.pos l hl) hl_dec
        have hle := integral_le_of_stochasticLe_of_monotoneOn hJ
          (inducedLaw_compl_eq_zero hJ w l θ₁) (inducedLaw_compl_eq_zero hJ w l θ₂)
          hst hk_inc hint₁ hint₂
        rw [hk1, hl1]
        linarith
      · simp [hl0]
    · simp [hk0]
  · rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn hk_dec with hk1 | ⟨hk0, _⟩
    · rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn hl_inc with hl1 | ⟨hl0, _⟩
      · have hst := stochasticLe_inducedLaw_of_monotoneOn_weightRatio hJ (hw₁.integrableOn l hl)
          (hw₂.integrableOn l hl) hΦ₁ hΦ₂ (fun t ht ↦ (hw₁.pos l hl t ht).le) (hw₂.pos l hl)
          hl_inc
        have hle := integral_ge_of_stochasticLe_of_antitoneOn hJ
          (inducedLaw_compl_eq_zero hJ w l θ₂) (inducedLaw_compl_eq_zero hJ w l θ₁)
          hst hk_dec hint₂ hint₁
        rw [hk1, hl1]
        linarith
      · simp [hl0]
    · simp [hk0]
  · rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn hk_dec with hk1 | ⟨hk0, _⟩
    · rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn hl_dec with hl1 | ⟨hl0, _⟩
      · have hst := stochasticLe_inducedLaw_of_antitoneOn_weightRatio hJ (hw₁.integrableOn l hl)
          (hw₂.integrableOn l hl) hΦ₁ hΦ₂ (hw₁.pos l hl) (hw₂.pos l hl) hl_dec
        have hle := integral_ge_of_stochasticLe_of_antitoneOn hJ
          (inducedLaw_compl_eq_zero hJ w l θ₁) (inducedLaw_compl_eq_zero hJ w l θ₂)
          hst hk_dec hint₁ hint₂
        rw [hk1, hl1]
        linarith
      · simp [hl0]
    · simp [hk0]

/-- One-Kernel Sign Rule (logarithmic derivative form): if $K_\lambda$ agrees for $\theta_1$ and
$\theta_2$ on $J$ and both $K_\lambda$ and the weight ratio $\ell_{\theta_1, \theta_2}$ are
monotone or antitone on $J$, then
$\varepsilon_K\,\varepsilon_\ell\,\partial_\lambda \log(\Phi(\lambda, \theta_1) /
\Phi(\lambda, \theta_2)) \ge 0$. -/
theorem oneKernel_sign_rule {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    (hΛ : IsOpen Λ) {w : ℝ → ℝ → α → ℝ} {θ₁ θ₂ : ℝ}
    (hw₁ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₁ t))
    (hw₂ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₂ t)) {l : ℝ} (hl : l ∈ Λ)
    (hk : ∀ t ∈ J, lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hk_mono : MonotoneOn (lambdaKernel w l θ₁) J ∨ AntitoneOn (lambdaKernel w l θ₁) J)
    (hl_mono : MonotoneOn (weightRatio w l θ₁ θ₂) J ∨ AntitoneOn (weightRatio w l θ₁ θ₂) J) :
    0 ≤ monotonicitySignOn J (lambdaKernel w l θ₁) *
      monotonicitySignOn J (weightRatio w l θ₁ θ₂) *
        deriv (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) l :=
  oneKernel_sign_rule_deriv_nonneg hJ hμJ hΛ hw₁ hw₂ hl hk hk_mono hl_mono

/-- One-Kernel Sign Rule (direct quotient derivative form): under the hypotheses of
`oneKernel_sign_rule`,
$\varepsilon_K\,\varepsilon_\ell\,\partial_\lambda (\Phi(\lambda, \theta_1) /
\Phi(\lambda, \theta_2)) \ge 0$. -/
theorem oneKernel_quotient_sign_rule {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    (hΛ : IsOpen Λ) {w : ℝ → ℝ → α → ℝ} {θ₁ θ₂ : ℝ}
    (hw₁ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₁ t))
    (hw₂ : HasParamRegularity μ J Λ (fun l t ↦ w l θ₂ t)) {l : ℝ} (hl : l ∈ Λ)
    (hk : ∀ t ∈ J, lambdaKernel w l θ₁ t = lambdaKernel w l θ₂ t)
    (hk_mono : MonotoneOn (lambdaKernel w l θ₁) J ∨ AntitoneOn (lambdaKernel w l θ₁) J)
    (hl_mono : MonotoneOn (weightRatio w l θ₁ θ₂) J ∨ AntitoneOn (weightRatio w l θ₁ θ₂) J) :
    0 ≤ monotonicitySignOn J (lambdaKernel w l θ₁) *
      monotonicitySignOn J (weightRatio w l θ₁ θ₂) *
        deriv (fun r ↦ weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂) l := by
  have hΦ₁ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₁ hl
  have hΦ₂ := weightIntegral_pos_of_hasParamRegularity hJ hμJ hw₂ hl
  have hquot_pos : 0 < weightIntegral μ J w l θ₁ / weightIntegral μ J w l θ₂ := div_pos hΦ₁ hΦ₂
  have hd₁ := (hasDerivAt_weightIntegral_of_hasParamRegularity hJ hΛ hw₁ hl).2
  have hd₂ := (hasDerivAt_weightIntegral_of_hasParamRegularity hJ hΛ hw₂ hl).2
  have hquot_diff : DifferentiableAt ℝ
      (fun r ↦ weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂) l :=
    (hd₁.fun_div hd₂ hΦ₂.ne').differentiableAt
  have hlog_eq :
      deriv (fun r ↦ Real.log (weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂)) l =
        deriv (fun r ↦ weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂) l /
          (weightIntegral μ J w l θ₁ / weightIntegral μ J w l θ₂) :=
    deriv.log hquot_diff hquot_pos.ne'
  have hsign := oneKernel_sign_rule hJ hμJ hΛ hw₁ hw₂ hl hk hk_mono hl_mono
  rw [hlog_eq] at hsign
  have hmul : 0 ≤ (monotonicitySignOn J (lambdaKernel w l θ₁) *
        monotonicitySignOn J (weightRatio w l θ₁ θ₂) *
          (deriv (fun r ↦ weightIntegral μ J w r θ₁ / weightIntegral μ J w r θ₂) l /
            (weightIntegral μ J w l θ₁ / weightIntegral μ J w l θ₂))) *
        (weightIntegral μ J w l θ₁ / weightIntegral μ J w l θ₂) :=
    mul_nonneg hsign hquot_pos.le
  rwa [mul_assoc _ (_ / _), div_mul_cancel₀ _ hquot_pos.ne'] at hmul

/-- Generalized Biernacki–Krzyż sign rule: for two regular one-parameter weight families $v_1, v_2$
sharing a common $\lambda$-kernel $K_\lambda$ on $J$, if $K_\lambda$ and $v_1(\lambda, \cdot) /
v_2(\lambda, \cdot)$ are monotone or antitone on $J$, then
$\varepsilon_K\,\varepsilon_\ell\,\partial_\lambda (F_1(\lambda) / F_2(\lambda)) \ge 0$. -/
theorem biernacki_krzyz_sign_rule {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) (hμJ : 0 < μ J) {Λ : Set ℝ}
    (hΛ : IsOpen Λ) {v₁ v₂ : ℝ → α → ℝ} {K : ℝ → α → ℝ}
    (hv₁ : HasParamRegularity μ J Λ v₁) (hv₂ : HasParamRegularity μ J Λ v₂)
    (hK : ∀ l ∈ Λ, ∀ t ∈ J, oneParamKernel v₁ l t = K l t ∧ oneParamKernel v₂ l t = K l t)
    {l : ℝ} (hl : l ∈ Λ)
    (hk_mono : MonotoneOn (K l) J ∨ AntitoneOn (K l) J)
    (hl_mono : MonotoneOn (fun t ↦ v₁ l t / v₂ l t) J ∨
      AntitoneOn (fun t ↦ v₁ l t / v₂ l t) J) :
    0 ≤ monotonicitySignOn J (K l) *
      monotonicitySignOn J (fun t ↦ v₁ l t / v₂ l t) *
        deriv (fun r ↦ oneParamIntegral μ J v₁ r / oneParamIntegral μ J v₂ r) l := by
  let w : ℝ → ℝ → α → ℝ := fun r θ t ↦ if θ = 1 then v₁ r t else v₂ r t
  have hw₁ : HasParamRegularity μ J Λ (fun r t ↦ w r 1 t) := by
    simpa [w] using hv₁
  have hw₂ : HasParamRegularity μ J Λ (fun r t ↦ w r 2 t) := by
    simpa [w, (by norm_num : (2 : ℝ) ≠ 1)] using hv₂
  have hk_w : ∀ t ∈ J, lambdaKernel w l 1 t = lambdaKernel w l 2 t := by
    intro t ht
    have h1 : lambdaKernel w l 1 t = oneParamKernel v₁ l t := by
      rw [lambdaKernel_def, oneParamKernel_def]
      simp [w]
    have h2 : lambdaKernel w l 2 t = oneParamKernel v₂ l t := by
      rw [lambdaKernel_def, oneParamKernel_def]
      simp [w, (by norm_num : (2 : ℝ) ≠ 1)]
    rw [h1, h2, (hK l hl t ht).1, (hK l hl t ht).2]
  have hKl_eq : Set.EqOn (lambdaKernel w l 1) (K l) J := by
    intro t ht
    have h1 : lambdaKernel w l 1 t = oneParamKernel v₁ l t := by
      rw [lambdaKernel_def, oneParamKernel_def]
      simp [w]
    rw [h1, (hK l hl t ht).1]
  have hsignK : monotonicitySignOn J (lambdaKernel w l 1) = monotonicitySignOn J (K l) := by
    have hm : MonotoneOn (lambdaKernel w l 1) J ↔ MonotoneOn (K l) J :=
      ⟨fun h x hx y hy hxy ↦ hKl_eq hx ▸ hKl_eq hy ▸ h hx hy hxy,
        fun h x hx y hy hxy ↦ (hKl_eq hx).symm ▸ (hKl_eq hy).symm ▸ h hx hy hxy⟩
    have ha : AntitoneOn (lambdaKernel w l 1) J ↔ AntitoneOn (K l) J :=
      ⟨fun h x hx y hy hxy ↦ hKl_eq hx ▸ hKl_eq hy ▸ h hx hy hxy,
        fun h x hx y hy hxy ↦ (hKl_eq hx).symm ▸ (hKl_eq hy).symm ▸ h hx hy hxy⟩
    rw [monotonicitySignOn_def, monotonicitySignOn_def]
    classical
    simp only [hm, ha]
  have hk_w_mono : MonotoneOn (lambdaKernel w l 1) J ∨ AntitoneOn (lambdaKernel w l 1) J := by
    rcases hk_mono with h | h
    · exact Or.inl fun x hx y hy hxy ↦ by
        rw [hKl_eq hx, hKl_eq hy]
        exact h hx hy hxy
    · exact Or.inr fun x hx y hy hxy ↦ by
        rw [hKl_eq hx, hKl_eq hy]
        exact h hx hy hxy
  have hwr_eq : (weightRatio w l 1 2) = fun t ↦ v₁ l t / v₂ l t := by
    ext t
    rw [weightRatio_def]
    simp [w, (by norm_num : (2 : ℝ) ≠ 1)]
  have hF_eq : (fun r ↦ weightIntegral μ J w r 1 / weightIntegral μ J w r 2) =
      fun r ↦ oneParamIntegral μ J v₁ r / oneParamIntegral μ J v₂ r := by
    ext r
    rw [weightIntegral_def, weightIntegral_def, oneParamIntegral_def, oneParamIntegral_def]
    simp [w, (by norm_num : (2 : ℝ) ≠ 1)]
  have hres := oneKernel_quotient_sign_rule hJ hμJ hΛ hw₁ hw₂ hl hk_w hk_w_mono
    (by simpa [hwr_eq] using hl_mono)
  rwa [hsignK, hwr_eq, hF_eq] at hres

end OneKernelSignRule


end Papers.arxiv_2607_02511
