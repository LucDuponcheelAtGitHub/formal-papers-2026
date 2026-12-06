module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "A Variance Representation Formula for Hölder's Inequality", arXiv:2607.23255v1,
https://arxiv.org/abs/2607.23255v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_23255.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Moments.Tilted

/-!
# Exponential-Family Variance Identity and Parametric Expectation Derivative

This module connects the exponential interpolation of $F = f^p$ and $G = g^q$ from
`Papers.«arxiv-2607.23255».Defs` to Mathlib's moment-generating, cumulant-generating, and
exponentially tilted measure framework. Restricting to the joint positivity set
$\{x \mid 0 < f(x) \land 0 < g(x)\}$ via the support measure
`Papers.«arxiv-2607.23255».holderSupportMeasure` turns $Z(\theta)$ into the moment-generating
function of $\log G - \log F$ on $(0, 1)$, yielding real-analyticity and convexity of $\log Z$,
the local variance identity $(\log Z)''(\theta) = \mathrm{Var}_{\mu_\theta}(\log G - \log F)$, and
the general parametric expectation derivative formula
$\frac{d}{d\theta} E_{\mu_\theta}(H(\cdot, \theta)) = E_{\mu_\theta}(H_\theta(\cdot, \theta))
+ \mathrm{Cov}_{\mu_\theta}(H(\cdot, \theta), \log G - \log F)$.

## Main declarations

- `Papers.«arxiv-2607.23255».holderSupportMeasure`: finite base measure
  $f(x)^p \mathbf{1}_{\{0 < f \land 0 < g\}}(x)\,d\mu(x)$ generating the exponential family on
  $(0, 1)$.
- `Papers.«arxiv-2607.23255».mgf_holderSupportMeasure`: for $\theta \in (0, 1)$,
  $\mathrm{mgf}(\log G - \log F, \nu, \theta) = Z(\theta)$, with endpoint formulas at $0$ and $1$.
- `Papers.«arxiv-2607.23255».tilted_holderSupportMeasure`: for $\theta \in (0, 1)$,
  $\nu.\mathrm{tilted}(\theta \cdot (\log G - \log F)) = \mu_\theta$.
- `Papers.«arxiv-2607.23255».analyticOnNhd_log_holderPartitionZ`: real analyticity of
  $\theta \mapsto \log Z(\theta)$ on $(0, 1)$.
- `Papers.«arxiv-2607.23255».hasDerivAt_log_holderPartitionZ`: first derivative identity
  $(\log Z)'(\theta) = E_{\mu_\theta}(\log G - \log F)$ on $(0, 1)$.
- `Papers.«arxiv-2607.23255».hasDerivAt_integral_holderInterpMeasure`: general parameter-dependent
  expectation derivative identity $\frac{d}{d\theta} E_{\mu_\theta}(H(\cdot, \theta)) =
  E_{\mu_\theta}(H_\theta(\cdot, \theta)) + \mathrm{Cov}_{\mu_\theta}(H(\cdot, \theta),
  \log G - \log F)$ on $(0, 1)$.
- `Papers.«arxiv-2607.23255».iteratedDeriv_two_log_holderPartitionZ`: fundamental local variance
  identity $(\log Z)''(\theta) = \mathrm{Var}_{\mu_\theta}(\log G - \log F)$ on $(0, 1)$.
- `Papers.«arxiv-2607.23255».convexOn_log_holderPartitionZ`: convexity of
  $\theta \mapsto \log Z(\theta)$ on $[0, 1]$, including boundary jumps when the positivity supports
  of $f$ and $g$ differ.

## Source correspondence

- `A_Variance_Representation_Formula_for_Ho__lder_s_Inequality.tex`,
  Section 2 (`lines 529–708`):
  - Exponential family log-density $\Phi(x, \theta)$ (`lines 529–545`):
    `holderSupportMeasure`, `mgf_holderSupportMeasure`, `tilted_holderSupportMeasure`.
  - First derivative identity $(\log Z)'(\theta) = E_{\mu_\theta}(\log G - \log F)$
    (`lines 554–605`): `hasDerivAt_log_holderPartitionZ`, `deriv_log_holderPartitionZ`.
  - Parameter-dependent expectation derivative identity (`lines 609–670`):
    `hasDerivAt_integral_holderInterpMeasure`.
  - Second derivative variance identity $(\log Z)''(\theta) = \mathrm{Var}_{\mu_\theta}(\log G -
    \log F)$ (`lines 672–708`): `iteratedDeriv_two_log_holderPartitionZ`,
    `convexOn_log_holderPartitionZ` (boundary points $\theta = 0$ and $\theta = 1$ are separated via
    `holderSupportMeasure` so that all interior derivatives are justified without assuming $\log Z$
    is differentiable at $0$ or $1$).
-/

public section

namespace Papers.arxiv_2607_23255

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

section SupportMeasure

variable {α : Type*} [MeasurableSpace α]

/-- Base finite measure $f(x)^p \mathbf{1}_{\{0 < f(x) \land 0 < g(x)\}}\,d\mu(x)$ on the joint
positivity support of $f$ and $g$, representing the exponential family of $F^{1-\theta} G^\theta$
for $\theta \in (0, 1)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def holderSupportMeasure (μ : Measure α) (f g : α → ℝ) (p : ℝ) :
    Measure α :=
  μ.withDensity (fun x ↦
    ENNReal.ofReal (Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x))

theorem holderSupportMeasure_def (μ : Measure α) (f g : α → ℝ) (p : ℝ) :
    holderSupportMeasure μ f g p =
      μ.withDensity (fun x ↦
        ENNReal.ofReal (Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x)) :=
  rfl

@[grind =]
theorem holderSupportMeasure_apply (μ : Measure α) (f g : α → ℝ) (p : ℝ) {s : Set α}
    (hs : MeasurableSet s) :
    holderSupportMeasure μ f g p s =
      ∫⁻ x in s, ENNReal.ofReal (Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x) ∂μ :=
  withDensity_apply _ hs

private lemma nullMeasurableSet_pos_of_rpow_int {μ : Measure α} {h : α → ℝ} {r : ℝ}
    (hr : 0 < r) (hh_nn : ∀ x, 0 ≤ h x) (hhr_int : Integrable (fun x ↦ h x ^ r) μ) :
    NullMeasurableSet {x | 0 < h x} μ := by
  have heq : {x | 0 < h x} = {x | 0 < h x ^ r} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ Real.rpow_pos_of_pos hx r, fun hx ↦ ?_⟩
    rcases (hh_nn x).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hr.ne'] at hx
      exact (lt_irrefl 0 hx).elim
    · exact hpos
  rw [heq]
  exact hhr_int.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ioi

private lemma nullMeasurableSet_joint_pos {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    NullMeasurableSet {x | 0 < f x ∧ 0 < g x} μ := by
  have heq : {x | 0 < f x ∧ 0 < g x} = {x | 0 < f x} ∩ {x | 0 < g x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [heq]
  exact (nullMeasurableSet_pos_of_rpow_int hp hf_nn hfp_int).inter
    (nullMeasurableSet_pos_of_rpow_int hq hg_nn hgq_int)

private lemma integrable_joint_indicator_rpow {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    Integrable (Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p)) μ :=
  hfp_int.indicator₀ (nullMeasurableSet_joint_pos hp hq hf_nn hg_nn hfp_int hgq_int)

private lemma aemeasurable_holderLogRatio_mu {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    AEMeasurable (holderLogRatio f g p q) μ :=
  (Real.measurable_log.comp_aemeasurable hgq_int.aestronglyMeasurable.aemeasurable).sub
    (Real.measurable_log.comp_aemeasurable hfp_int.aestronglyMeasurable.aemeasurable)

private lemma holderSupportMeasure_density_aemeasurable {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    AEMeasurable
      (fun x ↦ ENNReal.ofReal (Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x))
      μ :=
  (integrable_joint_indicator_rpow hp hq hf_nn hg_nn hfp_int
    hgq_int).aestronglyMeasurable.aemeasurable.ennreal_ofReal

omit [MeasurableSpace α] in
private lemma indicator_joint_rpow_nonneg {f g : α → ℝ} {p : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (x : α) :
    0 ≤ Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x := by
  by_cases hx : x ∈ {x | 0 < f x ∧ 0 < g x}
  · rw [Set.indicator_of_mem hx]
    exact Real.rpow_nonneg (hf_nn x) p
  · rw [Set.indicator_of_notMem hx]

private lemma integral_holderSupportMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (φ : α → E) :
    ∫ x, φ x ∂(holderSupportMeasure μ f g p) =
      ∫ x, (Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x) • φ x ∂μ := by
  have h_aem := holderSupportMeasure_density_aemeasurable hp hq hf_nn hg_nn hfp_int hgq_int
  rw [holderSupportMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ h_aem
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (indicator_joint_rpow_nonneg hf_nn x)]

private lemma integrable_holderSupportMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (φ : α → E) :
    Integrable φ (holderSupportMeasure μ f g p) ↔
      Integrable
        (fun x ↦ (Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x) • φ x) μ := by
  have h_aem := holderSupportMeasure_density_aemeasurable hp hq hf_nn hg_nn hfp_int hgq_int
  rw [holderSupportMeasure_def, integrable_withDensity_iff_integrable_smul₀' h_aem
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (indicator_joint_rpow_nonneg hf_nn x)]

/-- The support measure `holderSupportMeasure μ f g p` is finite whenever $f^p, g^q \in L^1(\mu)$
for $p, q > 0$ and $f, g \ge 0$. -/
theorem isFiniteMeasure_holderSupportMeasure {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    IsFiniteMeasure (holderSupportMeasure μ f g p) := by
  refine ⟨?_⟩
  rw [holderSupportMeasure_apply _ _ _ _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrable_joint_indicator_rpow hp hq hf_nn hg_nn hfp_int hgq_int
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (indicator_joint_rpow_nonneg hf_nn))]
  exact ENNReal.ofReal_lt_top

/-- When $\int f g\,d\mu > 0$ (for Hölder conjugates $p, q$ and $f, g \ge 0$ with
$f^p, g^q \in L^1$), the support measure `holderSupportMeasure μ f g p` is nonzero. -/
theorem neZero_holderSupportMeasure {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    NeZero (holderSupportMeasure μ f g p) := by
  refine ⟨fun hzero ↦ ?_⟩
  have hmeas : holderSupportMeasure μ f g p Set.univ = 0 := by rw [hzero]; rfl
  rw [holderSupportMeasure_apply _ _ _ _ MeasurableSet.univ, Measure.restrict_univ] at hmeas
  have hint := integrable_joint_indicator_rpow hpq.pos hpq.symm.pos hf_nn hg_nn hfp_int hgq_int
  have hint_pos : ∫ x, Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x ∂μ = 0 := by
    have hofReal : ENNReal.ofReal
        (∫ x, Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x ∂μ) = 0 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (indicator_joint_rpow_nonneg hf_nn))]
      exact hmeas
    have hint_nn : 0 ≤ ∫ x, Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x ∂μ :=
      integral_nonneg (indicator_joint_rpow_nonneg hf_nn)
    exact (ENNReal.ofReal_eq_zero.mp hofReal).antisymm hint_nn
  have hae : ∀ᵐ x ∂μ, Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x = 0 :=
    (integral_eq_zero_iff_of_nonneg (indicator_joint_rpow_nonneg hf_nn) hint).mp hint_pos
  have hfg_ae : ∀ᵐ x ∂μ, f x * g x = 0 := by
    filter_upwards [hae] with x hx
    rcases (hf_nn x).eq_or_lt with hf0 | hf_pos
    · simp [← hf0]
    rcases (hg_nn x).eq_or_lt with hg0 | hg_pos
    · simp [← hg0]
    have hmem : x ∈ {x | 0 < f x ∧ 0 < g x} := ⟨hf_pos, hg_pos⟩
    rw [Set.indicator_of_mem hmem] at hx
    exact ((Real.rpow_pos_of_pos hf_pos p).ne' hx).elim
  exact hfg_pos.ne' (integral_eq_zero_of_ae hfg_ae)

end SupportMeasure

/-! ### Exponential family, MGF, and tilted measure identifications -/

section ExponentialFamily

variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
private lemma indicator_mul_exp_eq {f g : α → ℝ} {p q θ : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hθ : θ ∈ Set.Ioo 0 1) (x : α) :
    Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x *
        Real.exp (θ * holderLogRatio f g p q x) =
      holderInterpDensity f g p q θ x := by
  by_cases hx : x ∈ {x | 0 < f x ∧ 0 < g x}
  · rw [Set.indicator_of_mem hx, ← holderInterpDensity_eq_mul_exp hx.1 hx.2]
  · rw [Set.indicator_of_notMem hx, zero_mul]
    simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hx
    rcases hx with hf0 | hg0
    · have hfeq : f x = 0 := le_antisymm hf0 (hf_nn x)
      have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.2.ne'
      rw [holderInterpDensity_apply, hfeq, Real.zero_rpow hpq.ne_zero, Real.zero_rpow h1θ, zero_mul]
    · have hgeq : g x = 0 := le_antisymm hg0 (hg_nn x)
      rw [holderInterpDensity_apply, hgeq, Real.zero_rpow hpq.symm.ne_zero, Real.zero_rpow hθ.1.ne',
        mul_zero]

omit [MeasurableSpace α] in
private lemma indicator_mul_exp_zero_eq {f g : α → ℝ} {p q : ℝ} (hp : 0 < p)
    (hf_nn : ∀ x, 0 ≤ f x) (x : α) :
    Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x *
        Real.exp ((0 : ℝ) * holderLogRatio f g p q x) =
      Set.indicator {x | 0 < g x} (fun y ↦ f y ^ p) x := by
  rw [zero_mul, Real.exp_zero, mul_one]
  by_cases hg : 0 < g x
  · rw [Set.indicator_of_mem (s := {x | 0 < g x}) hg]
    by_cases hf : 0 < f x
    · have hmem : x ∈ {x | 0 < f x ∧ 0 < g x} := ⟨hf, hg⟩
      rw [Set.indicator_of_mem hmem]
    · have hfnot : x ∉ {x | 0 < f x ∧ 0 < g x} := fun h ↦ hf h.1
      have hf0 : f x = 0 := le_antisymm (not_lt.mp hf) (hf_nn x)
      rw [Set.indicator_of_notMem hfnot, hf0, Real.zero_rpow hp.ne']
  · have hnot : x ∉ {x | 0 < f x ∧ 0 < g x} := fun h ↦ hg h.2
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hg]

omit [MeasurableSpace α] in
private lemma indicator_mul_exp_one_eq {f g : α → ℝ} {p q : ℝ} (hq : 0 < q)
    (hg_nn : ∀ x, 0 ≤ g x) (x : α) :
    Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x *
        Real.exp ((1 : ℝ) * holderLogRatio f g p q x) =
      Set.indicator {x | 0 < f x} (fun y ↦ g y ^ q) x := by
  by_cases hf : 0 < f x
  · rw [Set.indicator_of_mem (s := {x | 0 < f x}) hf]
    by_cases hg : 0 < g x
    · have hmem : x ∈ {x | 0 < f x ∧ 0 < g x} := ⟨hf, hg⟩
      rw [Set.indicator_of_mem hmem, one_mul, holderLogRatio_apply]
      have hfp : 0 < f x ^ p := Real.rpow_pos_of_pos hf p
      have hgq : 0 < g x ^ q := Real.rpow_pos_of_pos hg q
      rw [Real.exp_sub, Real.exp_log hgq, Real.exp_log hfp, mul_div_cancel₀ _ hfp.ne']
    · have hnot : x ∉ {x | 0 < f x ∧ 0 < g x} := fun h ↦ hg h.2
      have hg0 : g x = 0 := le_antisymm (not_lt.mp hg) (hg_nn x)
      rw [Set.indicator_of_notMem hnot, zero_mul, hg0, Real.zero_rpow hq.ne']
  · have hnot : x ∉ {x | 0 < f x ∧ 0 < g x} := fun h ↦ hf h.1
    rw [Set.indicator_of_notMem hnot, zero_mul, Set.indicator_of_notMem hf]

/-- On the open interval $(0, 1)$, the moment-generating function of $\log G - \log F$ under
`holderSupportMeasure μ f g p` equals the partition function `holderPartitionZ μ f g p q θ`. -/
theorem mgf_holderSupportMeasure {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hθ : θ ∈ Set.Ioo 0 1) :
    mgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p) θ =
      holderPartitionZ μ f g p q θ := by
  rw [mgf, integral_holderSupportMeasure hpq.pos hpq.symm.pos hf_nn hg_nn hfp_int hgq_int,
    holderPartitionZ_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  exact indicator_mul_exp_eq hpq hf_nn hg_nn hθ x

/-- Endpoint evaluation of the moment-generating function at $\theta = 0$:
$\mathrm{mgf}(\log G - \log F, \nu, 0) = \int_{\{0 < g\}} f^p\,d\mu$. -/
theorem mgf_holderSupportMeasure_zero {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    mgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p) 0 =
      ∫ x in {x | 0 < g x}, f x ^ p ∂μ := by
  have hnm := nullMeasurableSet_pos_of_rpow_int hpq.symm.pos hg_nn hgq_int
  rw [mgf, integral_holderSupportMeasure hpq.pos hpq.symm.pos hf_nn hg_nn hfp_int hgq_int,
    ← integral_indicator₀ hnm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  exact indicator_mul_exp_zero_eq hpq.pos hf_nn x

/-- Endpoint evaluation of the moment-generating function at $\theta = 1$:
$\mathrm{mgf}(\log G - \log F, \nu, 1) = \int_{\{0 < f\}} g^q\,d\mu$. -/
theorem mgf_holderSupportMeasure_one {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    mgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p) 1 =
      ∫ x in {x | 0 < f x}, g x ^ q ∂μ := by
  have hnm := nullMeasurableSet_pos_of_rpow_int hpq.pos hf_nn hfp_int
  rw [mgf, integral_holderSupportMeasure hpq.pos hpq.symm.pos hf_nn hg_nn hfp_int hgq_int,
    ← integral_indicator₀ hnm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  exact indicator_mul_exp_one_eq hpq.symm.pos hg_nn x

/-- For every $\theta \in [0, 1]$, the exponential tilt $\exp(\theta (\log G - \log F))$ is
integrable against `holderSupportMeasure μ f g p`. -/
theorem Icc_subset_integrableExpSet_holderLogRatio {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    Set.Icc (0 : ℝ) 1 ⊆
      integrableExpSet (holderLogRatio f g p q) (holderSupportMeasure μ f g p) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have h0_int : Integrable (fun x ↦ Real.exp ((0 : ℝ) * holderLogRatio f g p q x))
      (holderSupportMeasure μ f g p) := by
    have _inst_fin := isFiniteMeasure_holderSupportMeasure hp hq hf_nn hg_nn hfp_int hgq_int
    simpa only [zero_mul, Real.exp_zero] using integrable_const (1 : ℝ)
  have h1_int : Integrable (fun x ↦ Real.exp ((1 : ℝ) * holderLogRatio f g p q x))
      (holderSupportMeasure μ f g p) := by
    rw [integrable_holderSupportMeasure_iff hp hq hf_nn hg_nn hfp_int hgq_int]
    have hint_ind := integrable_joint_indicator_rpow hp hq hf_nn hg_nn hfp_int hgq_int
    have h_aem := aemeasurable_holderLogRatio_mu hfp_int hgq_int
    have hsm : AEStronglyMeasurable
        (fun x ↦ Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x •
          Real.exp ((1 : ℝ) * holderLogRatio f g p q x)) μ :=
      (hint_ind.aestronglyMeasurable.aemeasurable.mul
        (Real.measurable_exp.comp_aemeasurable (h_aem.const_mul 1))).aestronglyMeasurable
    refine hgq_int.mono' hsm (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [indicator_mul_exp_one_eq hq hg_nn x]
    by_cases hf : 0 < f x
    · rw [Set.indicator_of_mem hf, Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn x) q)]
    · rw [Set.indicator_of_notMem hf, norm_zero]
      exact Real.rpow_nonneg (hg_nn x) q
  intro θ hθ
  exact integrable_exp_mul_of_le_of_le h0_int h1_int hθ.1 hθ.2

/-- The interior of `integrableExpSet (holderLogRatio f g p q) (holderSupportMeasure μ f g p)`
contains the open unit interval $(0, 1)$. -/
theorem Ioo_subset_interior_integrableExpSet_holderLogRatio {μ : Measure α} {f g : α → ℝ}
    {p q : ℝ} (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    Set.Ioo (0 : ℝ) 1 ⊆
      interior (integrableExpSet (holderLogRatio f g p q) (holderSupportMeasure μ f g p)) :=
  interior_maximal (fun _ h ↦
    Icc_subset_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
      (Set.Ioo_subset_Icc_self h)) isOpen_Ioo

/-- For interior $\theta \in (0, 1)$, the exponential tilt of `holderSupportMeasure μ f g p` by
$\theta (\log G - \log F)$ equals `holderInterpMeasure μ f g p q θ`. -/
theorem tilted_holderSupportMeasure {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hθ : θ ∈ Set.Ioo 0 1) :
    (holderSupportMeasure μ f g p).tilted (fun x ↦ θ * holderLogRatio f g p q x) =
      holderInterpMeasure μ f g p q θ := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hmgf : ∫ y, Real.exp (θ * holderLogRatio f g p q y) ∂(holderSupportMeasure μ f g p) =
      holderPartitionZ μ f g p q θ :=
    mgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ
  have hd_aem := holderSupportMeasure_density_aemeasurable hp hq hf_nn hg_nn hfp_int hgq_int
  ext s hs
  rw [tilted_apply' _ _ hs, hmgf, holderInterpMeasure_apply _ _ _ _ _ _ hs,
    holderSupportMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀]
  · refine setLIntegral_congr_fun hs (fun x _ ↦ ?_)
    have h1 : 0 ≤ Set.indicator {x | 0 < f x ∧ 0 < g x} (fun y ↦ f y ^ p) x :=
      indicator_joint_rpow_nonneg hf_nn x
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul h1, mul_div_assoc', indicator_mul_exp_eq hpq hf_nn hg_nn hθ x]
  · exact hd_aem.restrict
  · exact hs
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

end ExponentialFamily

/-! ### Analyticity, derivatives, variance identity, and convexity of `log Z` -/

section VarianceAndConvexity

variable {α : Type*} [MeasurableSpace α]

/-- Real analyticity of $\theta \mapsto \log Z(\theta)$ on $(0, 1)$. -/
theorem analyticOnNhd_log_holderPartitionZ {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    AnalyticOnNhd ℝ (fun θ ↦ Real.log (holderPartitionZ μ f g p q θ)) (Set.Ioo 0 1) := by
  have hsub := Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
  have hcgf : AnalyticOnNhd ℝ
      (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)) (Set.Ioo 0 1) :=
    fun θ hθ ↦ analyticAt_cgf (hsub hθ)
  intro θ hθ
  refine (hcgf θ hθ).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
  rw [cgf, mgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int ht]

/-- Under `holderInterpMeasure μ f g p q θ` for $\theta \in (0, 1)$, the logarithmic ratio
`holderLogRatio f g p q` belongs to $L^r(\mu_\theta)$ for every finite $r \in [0, \infty)$. -/
theorem memLp_holderLogRatio_holderInterpMeasure {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hθ : θ ∈ Set.Ioo 0 1) (r : ℝ≥0) :
    MemLp (holderLogRatio f g p q) r (holderInterpMeasure μ f g p q θ) := by
  have hmem :=
    Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int hθ
  rw [← tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ]
  exact memLp_tilted_mul hmem r

/-- First derivative of $\log Z$: for every $\theta \in (0, 1)$,
`HasDerivAt (fun t ↦ Real.log (holderPartitionZ μ f g p q t))
  (∫ x, holderLogRatio f g p q x ∂(holderInterpMeasure μ f g p q θ)) θ`. -/
theorem hasDerivAt_log_holderPartitionZ {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hθ : θ ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t ↦ Real.log (holderPartitionZ μ f g p q t))
      (∫ x, holderLogRatio f g p q x ∂(holderInterpMeasure μ f g p q θ)) θ := by
  have hmem :=
    Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int hθ
  have hcgf : HasDerivAt (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p))
      (deriv (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)) θ) θ :=
    (analyticAt_cgf hmem).differentiableAt.hasDerivAt
  rw [← integral_tilted_mul_self hmem,
    tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ] at hcgf
  refine hcgf.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
  rw [cgf, mgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int ht]

/-- Derivative evaluation for $\log Z$ on $(0, 1)$:
$(\log Z)'(\theta) = E_{\mu_\theta}(\log G - \log F)$. -/
theorem deriv_log_holderPartitionZ {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hθ : θ ∈ Set.Ioo 0 1) :
    deriv (fun t ↦ Real.log (holderPartitionZ μ f g p q t)) θ =
      ∫ x, holderLogRatio f g p q x ∂(holderInterpMeasure μ f g p q θ) :=
  (hasDerivAt_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int hθ).deriv

/-- Derivative of the first derivative of $\log Z$ on $(0, 1)$:
`HasDerivAt (fun t ↦ ∫ x, holderLogRatio f g p q x ∂(holderInterpMeasure μ f g p q t))
  (Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q θ]) θ`. -/
theorem hasDerivAt_integral_holderLogRatio {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hθ : θ ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t ↦ ∫ x, holderLogRatio f g p q x ∂(holderInterpMeasure μ f g p q t))
      Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q θ] θ := by
  have hsub := Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
  have hmem := hsub hθ
  have hana : AnalyticAt ℝ (deriv (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)))
      θ :=
    analyticOnNhd_cgf.deriv θ hmem
  have hderiv : HasDerivAt
      (deriv (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)))
      (iteratedDeriv 2 (cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p)) θ) θ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hana.differentiableAt.hasDerivAt
  rw [← variance_tilted_mul hmem,
    tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
  rw [← integral_tilted_mul_self (hsub ht),
    tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int ht]

/-- Fundamental variance identity for the logarithmic partition function on $(0, 1)$:
$$(\log Z)''(\theta) = \mathrm{Var}_{\mu_\theta}(\log G - \log F).$$ -/
theorem iteratedDeriv_two_log_holderPartitionZ {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hθ : θ ∈ Set.Ioo 0 1) :
    iteratedDeriv 2 (fun t ↦ Real.log (holderPartitionZ μ f g p q t)) θ =
      Var[holderLogRatio f g p q; holderInterpMeasure μ f g p q θ] := by
  have hsub := Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
  have hmem := hsub hθ
  have heq : (fun t ↦ Real.log (holderPartitionZ μ f g p q t)) =ᶠ[𝓝 θ]
      cgf (holderLogRatio f g p q) (holderSupportMeasure μ f g p) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    rw [cgf, mgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int ht]
  rw [heq.iteratedDeriv_eq 2, ← variance_tilted_mul hmem,
    tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ]

/-- General parametric expectation derivative identity along the exponential interpolation family:
for $\theta_0 \in (0, 1)$, $\int f g\,d\mu > 0$, and a family $H(\theta, x)$ differentiable in
$\theta$ near $\theta_0$ with uniformly integrable domination on a neighborhood of $\theta_0$,
$$\frac{d}{d\theta} E_{\mu_\theta}(H(\theta, \cdot))\Big|_{\theta=\theta_0} =
  E_{\mu_{\theta_0}}(H_\theta(\theta_0, \cdot)) +
  \mathrm{Cov}_{\mu_{\theta_0}}(H(\theta_0, \cdot), \log G - \log F).$$ -/
theorem hasDerivAt_integral_holderInterpMeasure {μ : Measure α} {f g : α → ℝ} {p q θ₀ : ℝ}
    {H H' : ℝ → α → ℝ} {s : Set ℝ} {bound : α → ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 1) (hs : s ∈ 𝓝 θ₀)
    (hH_meas : ∀ θ ∈ s, AEStronglyMeasurable (H θ) (holderSupportMeasure μ f g p))
    (hH'_meas : AEStronglyMeasurable (H' θ₀) (holderSupportMeasure μ f g p))
    (hH_bound : ∀ᵐ x ∂(holderSupportMeasure μ f g p), ∀ θ ∈ s,
      |H θ x| ≤ bound x ∧ |H' θ x| ≤ bound x)
    (hbound_int : ∀ θ ∈ s, Integrable (fun x ↦ bound x * Real.exp (θ * holderLogRatio f g p q x))
      (holderSupportMeasure μ f g p))
    (hbound_exp_dom : ∃ δ > 0, Set.Icc (θ₀ - δ) (θ₀ + δ) ⊆ s ∩ Set.Ioo 0 1 ∧
      Integrable (fun x ↦ bound x *
        (Real.exp ((θ₀ - δ) * holderLogRatio f g p q x) +
          Real.exp ((θ₀ + δ) * holderLogRatio f g p q x)) *
        (1 + |holderLogRatio f g p q x|)) (holderSupportMeasure μ f g p))
    (hH_diff : ∀ᵐ x ∂(holderSupportMeasure μ f g p), ∀ θ ∈ s,
      HasDerivAt (fun t ↦ H t x) (H' θ x) θ)
    (hH_L2 : MemLp (H θ₀) 2 (holderInterpMeasure μ f g p q θ₀)) :
    HasDerivAt (fun θ ↦ ∫ x, H θ x ∂(holderInterpMeasure μ f g p q θ))
      ((∫ x, H' θ₀ x ∂(holderInterpMeasure μ f g p q θ₀)) +
        cov[H θ₀, holderLogRatio f g p q; holderInterpMeasure μ f g p q θ₀]) θ₀ := by
  let ν := holderSupportMeasure μ f g p
  let Φ' := holderLogRatio f g p q
  let F : ℝ → α → ℝ := fun θ x ↦ H θ x * Real.exp (θ * Φ' x)
  let F' : ℝ → α → ℝ := fun θ x ↦ (H' θ x + H θ x * Φ' x) * Real.exp (θ * Φ' x)
  have hΦ'_aem : AEMeasurable Φ' ν :=
    (aemeasurable_holderLogRatio_mu hfp_int hgq_int).mono_ac (withDensity_absolutelyContinuous _ _)
  obtain ⟨δ, hδ_pos, hδ_sub, hdom_integrable⟩ := hbound_exp_dom
  let u : Set ℝ := Set.Ioo (θ₀ - δ) (θ₀ + δ)
  have hu_nhds : u ∈ 𝓝 θ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hu_sub_Icc : u ⊆ Set.Icc (θ₀ - δ) (θ₀ + δ) := Set.Ioo_subset_Icc_self
  have hu_sub_s : u ⊆ s := hu_sub_Icc.trans (hδ_sub.trans Set.inter_subset_left)
  have hθ₀_s : θ₀ ∈ s := mem_of_mem_nhds hs
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) ν := by
    refine Filter.mem_of_superset hu_nhds fun θ hθ ↦ ?_
    exact (hH_meas θ (hu_sub_s hθ)).mul
      (Real.measurable_exp.comp_aemeasurable (hΦ'_aem.const_mul θ)).aestronglyMeasurable
  have hF_int : Integrable (F θ₀) ν := by
    have hsm : AEStronglyMeasurable (F θ₀) ν :=
      (hH_meas θ₀ hθ₀_s).mul
        (Real.measurable_exp.comp_aemeasurable (hΦ'_aem.const_mul θ₀)).aestronglyMeasurable
    refine (hbound_int θ₀ hθ₀_s).mono' hsm ?_
    filter_upwards [hH_bound] with x hx
    have hθ_b := (hx θ₀ hθ₀_s).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right hθ_b (Real.exp_pos _).le
  have hF'_meas : AEStronglyMeasurable (F' θ₀) ν :=
    (hH'_meas.add ((hH_meas θ₀ hθ₀_s).mul hΦ'_aem.aestronglyMeasurable)).mul
      (Real.measurable_exp.comp_aemeasurable (hΦ'_aem.const_mul θ₀)).aestronglyMeasurable
  let dom : α → ℝ := fun x ↦ bound x *
    (Real.exp ((θ₀ - δ) * Φ' x) + Real.exp ((θ₀ + δ) * Φ' x)) * (1 + |Φ' x|)
  have h_bound : ∀ᵐ x ∂ν, ∀ θ ∈ u, ‖F' θ x‖ ≤ dom x := by
    filter_upwards [hH_bound] with x hx θ hθ
    have hθs : θ ∈ s := hu_sub_s hθ
    have hθIcc : θ ∈ Set.Icc (θ₀ - δ) (θ₀ + δ) := hu_sub_Icc hθ
    have h1 := (hx θ hθs).1
    have h2 := (hx θ hθs).2
    have hb_nn : 0 ≤ bound x := (abs_nonneg _).trans h1
    have hexp_le : Real.exp (θ * Φ' x) ≤
        Real.exp ((θ₀ - δ) * Φ' x) + Real.exp ((θ₀ + δ) * Φ' x) := by
      rcases le_total 0 (Φ' x) with hpos | hneg
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθIcc.2 hpos)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hθIcc.1 hneg)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hlin : |H' θ x + H θ x * Φ' x| ≤ bound x * (1 + |Φ' x|) := by
      calc |H' θ x + H θ x * Φ' x|
          ≤ |H' θ x| + |H θ x * Φ' x| := abs_add_le _ _
        _ = |H' θ x| + |H θ x| * |Φ' x| := by rw [abs_mul]
        _ ≤ bound x + bound x * |Φ' x| :=
          add_le_add h2 (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        _ = bound x * (1 + |Φ' x|) := by ring
    dsimp only [F', dom]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |H' θ x + H θ x * Φ' x| * Real.exp (θ * Φ' x)
        ≤ (bound x * (1 + |Φ' x|)) *
            (Real.exp ((θ₀ - δ) * Φ' x) + Real.exp ((θ₀ + δ) * Φ' x)) :=
          mul_le_mul hlin hexp_le (Real.exp_pos _).le (mul_nonneg hb_nn (by positivity))
      _ = bound x * (Real.exp ((θ₀ - δ) * Φ' x) + Real.exp ((θ₀ + δ) * Φ' x)) *
            (1 + |Φ' x|) := by ring
  have h_diff : ∀ᵐ x ∂ν, ∀ θ ∈ u, HasDerivAt (fun t ↦ F t x) (F' θ x) θ := by
    filter_upwards [hH_diff] with x hx θ hθ
    have hH_d := hx θ (hu_sub_s hθ)
    have hexp_d : HasDerivAt (fun t ↦ Real.exp (t * Φ' x)) (Real.exp (θ * Φ' x) * Φ' x) θ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * Φ' x) (1 * Φ' x) θ :=
        (hasDerivAt_id θ).mul_const (Φ' x)
      simpa [one_mul] using hlin.exp
    refine (hH_d.mul hexp_d).congr_deriv ?_
    dsimp only [F']
    ring
  have hnum := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hu_nhds hF_meas hF_int hF'_meas
    h_bound hdom_integrable h_diff).2
  have hsub := Ioo_subset_interior_integrableExpSet_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
  have hZ_deriv : HasDerivAt (fun θ ↦ holderPartitionZ μ f g p q θ)
      (∫ x, Φ' x * Real.exp (θ₀ * Φ' x) ∂ν) θ₀ := by
    have hmgf_d := hasDerivAt_mgf (hsub hθ₀)
    refine hmgf_d.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hθ₀] with t ht
    exact (mgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int ht).symm
  have hZ_pos : 0 < holderPartitionZ μ f g p q θ₀ :=
    holderPartitionZ_pos_of_integral_mul_pos hf_nn hg_nn hfp_int hgq_int hfg_pos
      (Set.Ioo_subset_Icc_self hθ₀)
  have hquot := hnum.div hZ_deriv hZ_pos.ne'
  have h_tilt_gen : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ ψ : α → ℝ,
      (∫ x, ψ x * Real.exp (θ * Φ' x) ∂ν) / holderPartitionZ μ f g p q θ =
        ∫ x, ψ x ∂(holderInterpMeasure μ f g p q θ) := fun θ hθ ψ ↦ by
    have hmgf : ∫ x, Real.exp (θ * Φ' x) ∂ν = holderPartitionZ μ f g p q θ :=
      mgf_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ
    rw [← tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ, integral_tilted,
      ← integral_div, hmgf]
    simp only [smul_eq_mul, Φ']
    congr 1
    ext x
    ring
  have h_eq_fn : (fun θ ↦ ∫ x, H θ x ∂(holderInterpMeasure μ f g p q θ)) =ᶠ[𝓝 θ₀]
      (fun θ ↦ (∫ x, F θ x ∂ν) / holderPartitionZ μ f g p q θ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ₀] with θ hθ
    exact (h_tilt_gen θ hθ (H θ)).symm
  refine (hquot.congr_of_eventuallyEq h_eq_fn).congr_deriv ?_
  have h_int_F' : ∫ x, F' θ₀ x ∂ν =
      (∫ x, H' θ₀ x * Real.exp (θ₀ * Φ' x) ∂ν) +
        (∫ x, (H θ₀ x * Φ' x) * Real.exp (θ₀ * Φ' x) ∂ν) := by
    have hH'_int : Integrable (fun x ↦ H' θ₀ x * Real.exp (θ₀ * Φ' x)) ν := by
      have hsm : AEStronglyMeasurable (fun x ↦ H' θ₀ x * Real.exp (θ₀ * Φ' x)) ν :=
        hH'_meas.mul
          (Real.measurable_exp.comp_aemeasurable (hΦ'_aem.const_mul θ₀)).aestronglyMeasurable
      refine (hbound_int θ₀ hθ₀_s).mono' hsm ?_
      filter_upwards [hH_bound] with x hx
      have hθ_b := (hx θ₀ hθ₀_s).2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hθ_b (Real.exp_pos _).le
    have hHΦ_int : Integrable (fun x ↦ (H θ₀ x * Φ' x) * Real.exp (θ₀ * Φ' x)) ν := by
      have hPhi_L2 : MemLp Φ' 2 (holderInterpMeasure μ f g p q θ₀) :=
        memLp_holderLogRatio_holderInterpMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ₀ 2
      have hprod_int : Integrable (fun x ↦ H θ₀ x * Φ' x)
          (holderInterpMeasure μ f g p q θ₀) :=
        hH_L2.integrable_mul hPhi_L2
      rw [← tilted_holderSupportMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ₀,
        integrable_tilted_iff (interior_subset (hsub hθ₀))] at hprod_int
      refine hprod_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [smul_eq_mul]
      ring
    simp_rw [F', add_mul]
    exact integral_add hH'_int hHΦ_int
  have hPhi_L2 : MemLp Φ' 2 (holderInterpMeasure μ f g p q θ₀) :=
    memLp_holderLogRatio_holderInterpMeasure hpq hf_nn hg_nn hfp_int hgq_int hθ₀ 2
  have _inst_prob :=
    isProbabilityMeasure_holderInterpMeasure hf_nn hg_nn hZ_pos
      (integrable_holderInterpDensity hf_nn hg_nn hfp_int hgq_int (Set.Ioo_subset_Icc_self hθ₀))
  have hcov : cov[H θ₀, Φ'; holderInterpMeasure μ f g p q θ₀] =
      (∫ x, (H θ₀ x * Φ' x) ∂(holderInterpMeasure μ f g p q θ₀)) -
        (∫ x, H θ₀ x ∂(holderInterpMeasure μ f g p q θ₀)) *
          (∫ x, Φ' x ∂(holderInterpMeasure μ f g p q θ₀)) := by
    simpa [Pi.mul_apply] using covariance_eq_sub hH_L2 hPhi_L2
  have h1 : (∫ x, H' θ₀ x * Real.exp (θ₀ * Φ' x) ∂ν) * holderPartitionZ μ f g p q θ₀ /
      holderPartitionZ μ f g p q θ₀ ^ 2 =
      ∫ x, H' θ₀ x ∂(holderInterpMeasure μ f g p q θ₀) := by
    rw [pow_two, mul_div_mul_right _ _ hZ_pos.ne', h_tilt_gen θ₀ hθ₀ (H' θ₀)]
  have h2 : (∫ x, (H θ₀ x * Φ' x) * Real.exp (θ₀ * Φ' x) ∂ν) * holderPartitionZ μ f g p q θ₀ /
      holderPartitionZ μ f g p q θ₀ ^ 2 =
      ∫ x, H θ₀ x * Φ' x ∂(holderInterpMeasure μ f g p q θ₀) := by
    rw [pow_two, mul_div_mul_right _ _ hZ_pos.ne', h_tilt_gen θ₀ hθ₀ (fun x ↦ H θ₀ x * Φ' x)]
  have h3 : (∫ x, F θ₀ x ∂ν) / holderPartitionZ μ f g p q θ₀ =
      ∫ x, H θ₀ x ∂(holderInterpMeasure μ f g p q θ₀) := h_tilt_gen θ₀ hθ₀ (H θ₀)
  have h4 : (∫ x, Φ' x * Real.exp (θ₀ * Φ' x) ∂ν) / holderPartitionZ μ f g p q θ₀ =
      ∫ x, Φ' x ∂(holderInterpMeasure μ f g p q θ₀) := h_tilt_gen θ₀ hθ₀ Φ'
  have hsplit :
      ((∫ x, H' θ₀ x * Real.exp (θ₀ * Φ' x) ∂ν +
          ∫ x, (H θ₀ x * Φ' x) * Real.exp (θ₀ * Φ' x) ∂ν) * holderPartitionZ μ f g p q θ₀ -
        (∫ a, F θ₀ a ∂ν) * ∫ x, Φ' x * Real.exp (θ₀ * Φ' x) ∂ν) /
          holderPartitionZ μ f g p q θ₀ ^ 2 =
      (∫ x, H' θ₀ x * Real.exp (θ₀ * Φ' x) ∂ν) * holderPartitionZ μ f g p q θ₀ /
          holderPartitionZ μ f g p q θ₀ ^ 2 +
        ((∫ x, (H θ₀ x * Φ' x) * Real.exp (θ₀ * Φ' x) ∂ν) * holderPartitionZ μ f g p q θ₀ /
            holderPartitionZ μ f g p q θ₀ ^ 2 -
          ((∫ x, F θ₀ x ∂ν) / holderPartitionZ μ f g p q θ₀) *
            ((∫ x, Φ' x * Real.exp (θ₀ * Φ' x) ∂ν) / holderPartitionZ μ f g p q θ₀)) := by
    ring
  rw [hcov, h_int_F', hsplit, h1, h2, h3, h4]

private lemma convexOn_Ioo_log_holderPartitionZ {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    ConvexOn ℝ (Set.Ioo 0 1) (fun θ ↦ Real.log (holderPartitionZ μ f g p q θ)) := by
  let h : ℝ → ℝ := fun θ ↦ Real.log (holderPartitionZ μ f g p q θ)
  let h' : ℝ → ℝ := fun θ ↦ ∫ x, holderLogRatio f g p q x ∂(holderInterpMeasure μ f g p q θ)
  have hana := analyticOnNhd_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int
  have hcont : ContinuousOn h (Set.Ioo 0 1) := hana.continuousOn
  have hdiff : DifferentiableOn ℝ h (interior (Set.Ioo (0 : ℝ) 1)) := by
    rw [isOpen_Ioo.interior_eq]
    exact hana.differentiableOn
  have hmono : MonotoneOn (deriv h) (interior (Set.Ioo (0 : ℝ) 1)) := by
    rw [isOpen_Ioo.interior_eq]
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (0 : ℝ) 1) ?_ ?_ ?_
    · have hc : ContinuousOn h' (Set.Ioo 0 1) := fun θ hθ ↦
        (hasDerivAt_integral_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
          hθ).continuousAt.continuousWithinAt
      refine hc.congr fun θ hθ ↦ ?_
      dsimp only [h, h']
      exact deriv_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int hθ
    · rw [isOpen_Ioo.interior_eq]
      intro θ hθ
      have heq : deriv h =ᶠ[𝓝 θ] h' := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
        exact deriv_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int ht
      have hd := (hasDerivAt_integral_holderLogRatio hpq hf_nn hg_nn hfp_int hgq_int
        hθ).congr_of_eventuallyEq heq
      exact hd.differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro θ hθ
      have h2 : deriv (deriv h) θ = iteratedDeriv 2 h θ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2, iteratedDeriv_two_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int hθ]
      exact variance_nonneg _ _
  exact hmono.convexOn_of_deriv (convex_Ioo (0 : ℝ) 1) hcont hdiff

private lemma setIntegral_pos_le_integral {μ : Measure α} {h : α → ℝ} {s : Set α}
    (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h μ) :
    ∫ x in s, h x ∂μ ≤ ∫ x, h x ∂μ :=
  setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)

/-- Convexity of the logarithmic moment-generating function $\theta \mapsto \log Z(\theta)$ on
$[0, 1]$ (valid even when the supports of $f$ and $g$ differ, because the boundary limits
$\lim_{\theta \to 0^+} Z(\theta) \le Z(0)$ and $\lim_{\theta \to 1^-} Z(\theta) \le Z(1)$). -/
theorem convexOn_log_holderPartitionZ {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun θ ↦ Real.log (holderPartitionZ μ f g p q θ)) := by
  let h : ℝ → ℝ := fun θ ↦ Real.log (holderPartitionZ μ f g p q θ)
  have hIoo : ConvexOn ℝ (Set.Ioo 0 1) h :=
    convexOn_Ioo_log_holderPartitionZ hpq hf_nn hg_nn hfp_int hgq_int
  have hpos_end := integral_pos_set_pos_of_integral_mul_pos hpq hf_nn hg_nn hfp_int hgq_int hfg_pos
  have hlim0 : Tendsto h (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log (∫ x in {x | 0 < g x}, f x ^ p ∂μ))) :=
    (Real.continuousAt_log hpos_end.1.ne').tendsto.comp
      (tendsto_holderPartitionZ_nhdsWithin_zero hpq hf_nn hg_nn hfp_int hgq_int)
  have hlim1 : Tendsto h (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.log (∫ x in {x | 0 < f x}, g x ^ q ∂μ))) :=
    (Real.continuousAt_log hpos_end.2.ne').tendsto.comp
      (tendsto_holderPartitionZ_nhdsWithin_one hpq hf_nn hg_nn hfp_int hgq_int)
  have hle0 : Real.log (∫ x in {x | 0 < g x}, f x ^ p ∂μ) ≤ h 0 := by
    dsimp only [h]
    rw [holderPartitionZ_zero]
    exact Real.log_le_log hpos_end.1
      (setIntegral_pos_le_integral (fun x ↦ Real.rpow_nonneg (hf_nn x) p) hfp_int)
  have hle1 : Real.log (∫ x in {x | 0 < f x}, g x ^ q ∂μ) ≤ h 1 := by
    dsimp only [h]
    rw [holderPartitionZ_one]
    exact Real.log_le_log hpos_end.2
      (setIntegral_pos_le_integral (fun x ↦ Real.rpow_nonneg (hg_nn x) q) hgq_int)
  have hconv_lt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → x < y →
        h (a * x + b * y) ≤ a * h x + b * h y := by
    intro x hx y hy a b ha hb hab hxy
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      ring_nf
      exact le_rfl
    rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      rw [ha1]
      ring_nf
      exact le_rfl
    let z : ℝ := a * x + b * y
    have hxz : x < z := by
      dsimp only [z]
      have hsub : z - x = b * (y - x) := by
        dsimp only [z]
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        ring
      have hpos : 0 < b * (y - x) := mul_pos hb_pos (sub_pos.mpr hxy)
      linarith
    have hzy : z < y := by
      dsimp only [z]
      have hsub : y - z = a * (y - x) := by
        dsimp only [z]
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]
        ring
      have hpos : 0 < a * (y - x) := mul_pos ha_pos (sub_pos.mpr hxy)
      linarith
    have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hxz, hzy.trans_le hy.2⟩
    have hx_approx : ∃ xseq : ℕ → ℝ,
        (∀ n, xseq n ∈ Set.Ioo (0 : ℝ) 1 ∧ xseq n < z) ∧
          Tendsto xseq atTop (nhds x) ∧
          ∃ Lx ≤ h x, Tendsto (fun n ↦ h (xseq n)) atTop (nhds Lx) := by
      rcases hx.1.eq_or_lt with rfl | hx0
      · refine ⟨fun n ↦ z / ((n : ℝ) + 2), fun n ↦ ?_, ?_,
            ⟨Real.log (∫ t in {t | 0 < g t}, f t ^ p ∂μ), hle0, ?_⟩⟩
        · have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hpos : 0 < z / ((n : ℝ) + 2) := div_pos hz_Ioo.1 (by positivity)
          have hltz : z / ((n : ℝ) + 2) < z := div_lt_self hz_Ioo.1 hn1
          exact ⟨⟨hpos, hltz.trans hz_Ioo.2⟩, hltz⟩
        · have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa using tendsto_const_nhds.div_atTop hden
        · refine hlim0.comp (tendsto_nhdsWithin_iff.mpr
            ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩)
          · have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            simpa using tendsto_const_nhds.div_atTop hden
          · exact div_pos hz_Ioo.1 (by positivity)
      · refine ⟨fun _ ↦ x, fun _ ↦ ⟨⟨hx0, hxy.trans_le hy.2⟩, hxz⟩,
          tendsto_const_nhds, ⟨h x, le_rfl, tendsto_const_nhds⟩⟩
    have hy_approx : ∃ yseq : ℕ → ℝ,
        (∀ n, yseq n ∈ Set.Ioo (0 : ℝ) 1 ∧ z < yseq n) ∧
          Tendsto yseq atTop (nhds y) ∧
          ∃ Ly ≤ h y, Tendsto (fun n ↦ h (yseq n)) atTop (nhds Ly) := by
      rcases hy.2.eq_or_lt with rfl | hy1
      · refine ⟨fun n ↦ 1 - (1 - z) / ((n : ℝ) + 2), fun n ↦ ?_, ?_,
            ⟨Real.log (∫ t in {t | 0 < f t}, g t ^ q ∂μ), hle1, ?_⟩⟩
        · have h1z : 0 < 1 - z := sub_pos.mpr hz_Ioo.2
          have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hlt1z : (1 - z) / ((n : ℝ) + 2) < 1 - z := div_lt_self h1z hn1
          have hposd : 0 < (1 - z) / ((n : ℝ) + 2) := div_pos h1z (by positivity)
          exact ⟨⟨by linarith [hz_Ioo.1], by linarith⟩, by linarith⟩
        · have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have hq : Tendsto (fun n : ℕ ↦ (1 - z) / ((n : ℝ) + 2)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hden
          simpa using tendsto_const_nhds.sub hq
        · refine hlim1.comp (tendsto_nhdsWithin_iff.mpr
            ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩)
          · have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have hq : Tendsto (fun n : ℕ ↦ (1 - z) / ((n : ℝ) + 2)) atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop hden
            simpa using tendsto_const_nhds.sub hq
          · have h1z : 0 < 1 - z := sub_pos.mpr hz_Ioo.2
            have hposd : 0 < (1 - z) / ((n : ℝ) + 2) := div_pos h1z (by positivity)
            exact sub_lt_self 1 hposd
      · refine ⟨fun _ ↦ y, fun _ ↦ ⟨⟨hx.1.trans_lt hxy, hy1⟩, hzy⟩,
          tendsto_const_nhds, ⟨h y, le_rfl, tendsto_const_nhds⟩⟩
    obtain ⟨xseq, hx_prop, hx_tend, Lx, hLx_le, hLx_tend⟩ := hx_approx
    obtain ⟨yseq, hy_prop, hy_tend, Ly, hLy_le, hLy_tend⟩ := hy_approx
    let an : ℕ → ℝ := fun n ↦ (yseq n - z) / (yseq n - xseq n)
    let bn : ℕ → ℝ := fun n ↦ (z - xseq n) / (yseq n - xseq n)
    have hpt : ∀ n : ℕ, h z ≤ an n * h (xseq n) + bn n * h (yseq n) := fun n ↦ by
      have hden_pos : 0 < yseq n - xseq n := sub_pos.mpr ((hx_prop n).2.trans (hy_prop n).2)
      have han_nn : 0 ≤ an n := div_nonneg (sub_nonneg.mpr (hy_prop n).2.le) hden_pos.le
      have hbn_nn : 0 ≤ bn n := div_nonneg (sub_nonneg.mpr (hx_prop n).2.le) hden_pos.le
      have hsum : an n + bn n = 1 := by
        dsimp only [an, bn]
        field_simp [hden_pos.ne']
        ring
      have hcomb : an n • xseq n + bn n • yseq n = z := by
        simp only [smul_eq_mul, an, bn]
        field_simp [hden_pos.ne']
        ring
      have hineq := hIoo.2 (hx_prop n).1 (hy_prop n).1 han_nn hbn_nn hsum
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
      exact hineq
    have hyx_pos : 0 < y - x := sub_pos.mpr hxy
    have ha_eq : (y - z) / (y - x) = a := by
      dsimp only [z]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      field_simp [hyx_pos.ne']
      ring
    have hb_eq : (z - x) / (y - x) = b := by
      dsimp only [z]
      have ha_eq' : a = 1 - b := by linarith
      rw [ha_eq']
      field_simp [hyx_pos.ne']
      ring
    have han_tend : Tendsto an atTop (nhds a) := by
      rw [← ha_eq]
      exact (hy_tend.sub tendsto_const_nhds).div (hy_tend.sub hx_tend) hyx_pos.ne'
    have hbn_tend : Tendsto bn atTop (nhds b) := by
      rw [← hb_eq]
      exact (tendsto_const_nhds.sub hx_tend).div (hy_tend.sub hx_tend) hyx_pos.ne'
    have hrhs_tend : Tendsto (fun n ↦ an n * h (xseq n) + bn n * h (yseq n)) atTop
        (nhds (a * Lx + b * Ly)) :=
      (han_tend.mul hLx_tend).add (hbn_tend.mul hLy_tend)
    have hlim_le : h z ≤ a * Lx + b * Ly :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend (Filter.Eventually.of_forall hpt)
    have hcomb_le : a * Lx + b * Ly ≤ a * h x + b * h y := by gcongr
    exact hlim_le.trans hcomb_le
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hconv_lt x hx y hy a b ha hb hab hxy
  · have heq : a * x + b * x = x := by
      calc a * x + b * x = (a + b) * x := by ring
        _ = 1 * x := by rw [hab]
        _ = x := one_mul x
    have hrhs : a * h x + b * h x = h x := by
      calc a * h x + b * h x = (a + b) * h x := by ring
        _ = 1 * h x := by rw [hab]
        _ = h x := one_mul _
    rw [heq, hrhs]
  · simpa only [add_comm] using hconv_lt y hy x hx b a hb ha (by linarith) hyx

end VarianceAndConvexity

end Papers.arxiv_2607_23255
