module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyad Ahmed, Paul Sheridan, Michael
   McIsaac, Aitazaz A. Farooque, "Common TF-IDF variants arise as key components in the test
   statistic of a penalized likelihood-ratio test for word burstiness", arXiv:2604.00672 (v2),
   https://arxiv.org/abs/2604.00672. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gamma.Basic
public import Papers.arxiv_2604_00672.BetaBinomialApprox
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gamma Precision Penalty, Penalized Likelihood Objective, and Unpenalized Ridge

This module formalizes the gamma precision penalty distribution $\mathcal{G}(\mu, \sigma^2)$
(including its measure-theoretic mean and variance), the exact and approximate penalized
beta-binomial collection likelihoods and log-likelihoods, and the precision non-identifiability
(ridge property) of the unpenalized objective from Sections 4.2–4.5 of Ahmed, Sheridan, McIsaac,
and Farooque (`arXiv:2604.00672v2`).

## Main declarations

* `Papers.arxiv_2604_00672.gammaPenaltyMeasure`, `gammaPenaltyPDF`,
  `integral_id_gammaPenaltyMeasure`, and `variance_id_gammaPenaltyMeasure`: gamma distribution
  $\mathcal{G}(\mu, \sigma^2)$ on `ProbabilityTheory.gammaMeasure` and `gammaPDFReal`, with mean
  $\mu$ and variance $\sigma^2$.
* `Papers.arxiv_2604_00672.penalizedLikelihood`, `approxPenalizedLikelihood`, and
  `penalizedLikelihood_div_approx_tendsto_one`: exact and approximate penalized beta-binomial
  likelihoods and asymptotic equivalence as $(\alpha_i, \alpha_{\neg i}) \to (0^+, \infty)$.
* `Papers.arxiv_2604_00672.approxDocLogLik`, `unpenalizedCollLogLik`, and `approxCollLogLik`:
  approximate document, unpenalized collection, and penalized collection log-likelihoods.
* `Papers.arxiv_2604_00672.unpenalizedCollLogLik_score_eq_zero_iff`,
  `unpenalizedCollLogLik_ray_scaling`, `unpenalizedCollLogLik_ray_invariant`, and
  `unpenalizedCollLogLik_strict_increase_on_ray_of_lt`: unpenalized first-order conditions,
  ray scale-invariance when $b_i = n_i$, and absence of a finite maximizer on $(0, \infty)^2$ when
  $b_i < n_i$.

## Source correspondence

* Section 4.2 (`\label{subsec:gamma-penalty}`, Eq. `\label{eq:gamma-penalty}`): gamma penalty
  law $\mathcal{G}(\mu, \sigma^2)$ with $\mathbb{E}[A_{0i}] = \mu$ and
  $\mathbb{V}[A_{0i}] = \sigma^2$.
* Section 4.3 (`\label{subsec:gbb-model-approximation}`, Eqs. `\label{eq:gbb-pmf}`).
* Section 4.4–4.5 (`\label{sec:gbb-mles}`,
  Eqs. `\label{eq:bb-approx-ll}`): log-likelihoods and
  unpenalized precision ridge analysis.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00672

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

section GammaPenalty

/-- Gamma penalty density $f(\alpha_{0i}; \mu, \sigma^2)$ on the precision parameter $\alpha_{0i}$,
defined via `ProbabilityTheory.gammaPDFReal` with shape $\mu^2 / \sigma^2$ and rate
$\mu / \sigma^2$. -/
noncomputable def gammaPenaltyPDF (μ σsq α₀ : ℝ) : ℝ :=
  gammaPDFReal (μ ^ 2 / σsq) (μ / σsq) α₀

/-- Unfolding lemma for `gammaPenaltyPDF`. -/
theorem gammaPenaltyPDF_def (μ σsq α₀ : ℝ) :
    gammaPenaltyPDF μ σsq α₀ = gammaPDFReal (μ ^ 2 / σsq) (μ / σsq) α₀ := by
  rfl

/-- Explicit closed-form expression for `gammaPenaltyPDF` on $\alpha_{0i} \ge 0$. -/
theorem gammaPenaltyPDF_eq_formula (μ σsq : ℝ) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    gammaPenaltyPDF μ σsq α₀ =
      ((μ / σsq) ^ (μ ^ 2 / σsq) / Real.Gamma (μ ^ 2 / σsq)) *
        α₀ ^ (μ ^ 2 / σsq - 1) * Real.exp (-((μ / σsq) * α₀)) := by
  simp only [gammaPenaltyPDF_def, gammaPDFReal, ite_eq_left hα₀]

/-- Positivity of `gammaPenaltyPDF` for positive parameters $\mu, \sigma^2, \alpha_{0i} > 0$. -/
theorem gammaPenaltyPDF_pos {μ σsq α₀ : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq) (hα₀ : 0 < α₀) :
    0 < gammaPenaltyPDF μ σsq α₀ := by
  exact gammaPDFReal_pos (by positivity) (by positivity) hα₀

/-- Logarithm of `gammaPenaltyPDF` for positive parameters $\mu, \sigma^2, \alpha_{0i} > 0$. -/
theorem log_gammaPenaltyPDF_eq {μ σsq α₀ : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq) (hα₀ : 0 < α₀) :
    Real.log (gammaPenaltyPDF μ σsq α₀) =
      (μ ^ 2 / σsq) * Real.log (μ / σsq) + (μ ^ 2 / σsq - 1) * Real.log α₀ -
        (μ / σsq) * α₀ - Real.log (Real.Gamma (μ ^ 2 / σsq)) := by
  rw [gammaPenaltyPDF_eq_formula μ σsq hα₀.le]
  have hshape : 0 < μ ^ 2 / σsq := by positivity
  have hrate : 0 < μ / σsq := by positivity
  have h1 : 0 < (μ / σsq) ^ (μ ^ 2 / σsq) := Real.rpow_pos_of_pos hrate _
  have h2 : 0 < Real.Gamma (μ ^ 2 / σsq) := Real.Gamma_pos_of_pos hshape
  have h3 : 0 < α₀ ^ (μ ^ 2 / σsq - 1) := Real.rpow_pos_of_pos hα₀ _
  have h4 : 0 < Real.exp (-((μ / σsq) * α₀)) := Real.exp_pos _
  rw [Real.log_mul (mul_pos (div_pos h1 h2) h3).ne' h4.ne',
    Real.log_mul (div_pos h1 h2).ne' h3.ne',
    Real.log_div h1.ne' h2.ne',
    Real.log_rpow hrate, Real.log_rpow hα₀, Real.log_exp]
  ring

/-- Gamma probability measure $\mathcal{G}(\mu, \sigma^2)$ for the precision quantity $A_{0i}$,
defined via `ProbabilityTheory.gammaMeasure` with shape $\mu^2 / \sigma^2$ and rate
$\mu / \sigma^2$. -/
noncomputable def gammaPenaltyMeasure (μ σsq : ℝ) : Measure ℝ :=
  gammaMeasure (μ ^ 2 / σsq) (μ / σsq)

/-- Unfolding lemma for `gammaPenaltyMeasure`. -/
theorem gammaPenaltyMeasure_def (μ σsq : ℝ) :
    gammaPenaltyMeasure μ σsq = gammaMeasure (μ ^ 2 / σsq) (μ / σsq) := by
  rfl

/-- For $\mu > 0$ and $\sigma^2 > 0$, `gammaPenaltyMeasure` is a probability measure on $\mathbb{R}$
with Lebesgue density `gammaPenaltyPDF`. -/
theorem isProbabilityMeasure_gammaPenaltyMeasure {μ σsq : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq) :
    IsProbabilityMeasure (gammaPenaltyMeasure μ σsq) := by
  exact isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)

/-- Density representation of `gammaPenaltyMeasure` with respect to Lebesgue measure via
`gammaPenaltyPDF`. -/
theorem gammaPenaltyMeasure_eq_withDensity (μ σsq : ℝ) :
    gammaPenaltyMeasure μ σsq =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gammaPenaltyPDF μ σsq x)) := by
  rfl

/-- Expected value of the precision prior $A_{0i} \sim \mathcal{G}(\mu, \sigma^2)$:
for $\mu > 0$ and $\sigma^2 > 0$, $\mathbb{E}[A_{0i}] = \mu$. -/
theorem integral_id_gammaPenaltyMeasure {μ σsq : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq) :
    (∫ x, x ∂gammaPenaltyMeasure μ σsq) = μ := by
  rw [gammaPenaltyMeasure_def,
    TauCeti.Probability.integral_id_gammaMeasure (by positivity) (by positivity)]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hσ_ne : σsq ≠ 0 := hσ.ne'
  field_simp

/-- Variance of the precision prior $A_{0i} \sim \mathcal{G}(\mu, \sigma^2)$:
for $\mu > 0$ and $\sigma^2 > 0$, $\mathbb{V}[A_{0i}] = \sigma^2$. -/
theorem variance_id_gammaPenaltyMeasure {μ σsq : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq) :
    variance id (gammaPenaltyMeasure μ σsq) = σsq := by
  rw [gammaPenaltyMeasure_def,
    TauCeti.Probability.variance_id_gammaMeasure (by positivity) (by positivity)]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hσ_ne : σsq ≠ 0 := hσ.ne'
  field_simp

end GammaPenalty

section PenalizedLogLikelihood

variable {m d : ℕ}

/-- Exact penalized beta-binomial collection likelihood $L_{\mathrm{pen}}(\mathcal{C}_i)$. -/
noncomputable def penalizedLikelihood (n : Fin m → Fin d → ℕ) (i : Fin m)
    (α_i α_neg μ σsq : ℝ) : ℝ :=
  (∏ j : Fin d, betaBinomialPMF (docLen n j) (n i j) α_i α_neg) *
    gammaPenaltyPDF μ σsq (α_i + α_neg)

/-- Unfolding lemma for `penalizedLikelihood`. -/
theorem penalizedLikelihood_def (n : Fin m → Fin d → ℕ) (i : Fin m)
    (α_i α_neg μ σsq : ℝ) :
    penalizedLikelihood n i α_i α_neg μ σsq =
      (∏ j : Fin d, betaBinomialPMF (docLen n j) (n i j) α_i α_neg) *
        gammaPenaltyPDF μ σsq (α_i + α_neg) := by
  rfl

/-- Approximate penalized beta-binomial collection likelihood obtained by substituting
`betaBinomialApproxPMF` for each document factor. -/
noncomputable def approxPenalizedLikelihood (n : Fin m → Fin d → ℕ) (i : Fin m)
    (α_i α_neg μ σsq : ℝ) : ℝ :=
  (∏ j : Fin d, betaBinomialApproxPMF (docLen n j) (n i j) α_i α_neg) *
    gammaPenaltyPDF μ σsq (α_i + α_neg)

/-- Unfolding lemma for `approxPenalizedLikelihood`. -/
theorem approxPenalizedLikelihood_def (n : Fin m → Fin d → ℕ) (i : Fin m)
    (α_i α_neg μ σsq : ℝ) :
    approxPenalizedLikelihood n i α_i α_neg μ σsq =
      (∏ j : Fin d, betaBinomialApproxPMF (docLen n j) (n i j) α_i α_neg) *
        gammaPenaltyPDF μ σsq (α_i + α_neg) := by
  rfl

/-- Asymptotic equivalence of the exact and approximate penalized collection likelihoods: for
$\mu > 0$ and $\sigma^2 > 0$, their ratio converges to `1` as $\alpha_i \to 0^+$ and
$\alpha_{\neg i} \to \infty$. -/
theorem penalizedLikelihood_div_approx_tendsto_one (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        penalizedLikelihood n i p.1 p.2 μ σsq /
          approxPenalizedLikelihood n i p.1 p.2 μ σsq)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds 1) := by
  have h_eq : ∀ᶠ p : ℝ × ℝ in nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop,
      penalizedLikelihood n i p.1 p.2 μ σsq / approxPenalizedLikelihood n i p.1 p.2 μ σsq =
        (∏ j : Fin d, betaBinomialPMF (docLen n j) (n i j) p.1 p.2) /
          (∏ j : Fin d, betaBinomialApproxPMF (docLen n j) (n i j) p.1 p.2) := by
    have h1 : ∀ᶠ α_i : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < α_i := self_mem_nhdsWithin
    have h2 : ∀ᶠ α_neg : ℝ in atTop, 0 < α_neg := eventually_gt_atTop 0
    filter_upwards [h1.prod_mk h2] with ⟨α_i, α_neg⟩ ⟨ha, hb⟩
    have hpen_ne : gammaPenaltyPDF μ σsq (α_i + α_neg) ≠ 0 :=
      (gammaPenaltyPDF_pos hμ hσ (add_pos ha hb)).ne'
    rw [penalizedLikelihood_def, approxPenalizedLikelihood_def,
      mul_div_mul_right _ _ hpen_ne]
  rw [tendsto_congr' h_eq]
  exact prod_betaBinomialPMF_div_approx_tendsto_one n i

/-- Approximate log-likelihood $\ell(\boldsymbol{\alpha} \mid d_j)$ of document `j` for target
term `i`. -/
noncomputable def approxDocLogLik (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    (α_i α_neg : ℝ) : ℝ :=
  Real.log ((docLen n j).factorial : ℝ) - Real.log ((compCount n i j).factorial : ℝ) +
    (btf n i j : ℝ) * Real.log α_i - (btf n i j : ℝ) * Real.log (n i j : ℝ) +
    (compCount n i j : ℝ) * Real.log α_neg - (docLen n j : ℝ) * Real.log (α_i + α_neg)

/-- Unfolding lemma for `approxDocLogLik`. -/
theorem approxDocLogLik_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    (α_i α_neg : ℝ) :
    approxDocLogLik n i j α_i α_neg =
      Real.log ((docLen n j).factorial : ℝ) - Real.log ((compCount n i j).factorial : ℝ) +
        (btf n i j : ℝ) * Real.log α_i - (btf n i j : ℝ) * Real.log (n i j : ℝ) +
        (compCount n i j : ℝ) * Real.log α_neg - (docLen n j : ℝ) * Real.log (α_i + α_neg) := by
  rfl

/-- Exponentiating `approxDocLogLik` recovers `betaBinomialApproxPMF` for all $\alpha_i > 0$,
$\alpha_{\neg i} > 0$. -/
theorem exp_approxDocLogLik_eq_approxPMF (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d)
    {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) :
    Real.exp (approxDocLogLik n i j α_i α_neg) =
      betaBinomialApproxPMF (docLen n j) (n i j) α_i α_neg := by
  have hab : 0 < α_i + α_neg := add_pos ha hb
  have hfn : (0 : ℝ) < ((docLen n j).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfc : (0 : ℝ) < ((compCount n i j).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [approxDocLogLik_def, betaBinomialApproxPMF_def, ← compCount_def]
  rcases Nat.eq_zero_or_pos (n i j) with h0 | hpos
  · have hb0 : btf n i j = 0 := (btf_eq_zero_iff n i j).mpr h0
    simp only [h0, hb0, Nat.cast_zero, zero_mul, add_zero, sub_zero, lt_self_iff_false,
      ↓reduceIte, pow_zero, mul_one]
    rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log hfn, Real.exp_neg, Real.exp_log hfc, Real.exp_nat_mul, Real.exp_log hb,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hab]
    ring
  · have hb1 : btf n i j = 1 := (btf_eq_one_iff n i j).mpr hpos
    have hnpos : (0 : ℝ) < (n i j : ℝ) := Nat.cast_pos.mpr hpos
    simp only [hpos, hb1, Nat.cast_one, one_mul, ↓reduceIte, pow_one]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log hfn, Real.exp_neg, Real.exp_log hfc, Real.exp_log ha,
      Real.exp_neg, Real.exp_log hnpos, Real.exp_nat_mul, Real.exp_log hb,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hab]
    ring

/-- Unpenalized collection log-likelihood $\sum_{j=1}^d \ell(\boldsymbol{\alpha} \mid d_j)$. -/
noncomputable def unpenalizedCollLogLik (n : Fin m → Fin d → ℕ) (i : Fin m)
    (α_i α_neg : ℝ) : ℝ :=
  ∑ j : Fin d, approxDocLogLik n i j α_i α_neg

/-- Unfolding lemma for `unpenalizedCollLogLik`. -/
theorem unpenalizedCollLogLik_def (n : Fin m → Fin d → ℕ) (i : Fin m) (α_i α_neg : ℝ) :
    unpenalizedCollLogLik n i α_i α_neg = ∑ j : Fin d, approxDocLogLik n i j α_i α_neg := by
  rfl

/-- Penalized collection log-likelihood $\ell(\boldsymbol{\alpha} \mid \mathcal{C}_i)$. -/
noncomputable def approxCollLogLik (n : Fin m → Fin d → ℕ) (i : Fin m)
    (α_i α_neg μ σsq : ℝ) : ℝ :=
  unpenalizedCollLogLik n i α_i α_neg + Real.log (gammaPenaltyPDF μ σsq (α_i + α_neg))

/-- Unfolding lemma for `approxCollLogLik`. -/
theorem approxCollLogLik_def (n : Fin m → Fin d → ℕ) (i : Fin m) (α_i α_neg μ σsq : ℝ) :
    approxCollLogLik n i α_i α_neg μ σsq =
      unpenalizedCollLogLik n i α_i α_neg + Real.log (gammaPenaltyPDF μ σsq (α_i + α_neg)) := by
  rfl

/-- Exponentiating `approxCollLogLik` recovers `approxPenalizedLikelihood` for positive
parameters. -/
theorem exp_approxCollLogLik_eq_approxPenalizedLikelihood (n : Fin m → Fin d → ℕ) (i : Fin m)
    {α_i α_neg μ σsq : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) (hμ : 0 < μ) (hσ : 0 < σsq) :
    Real.exp (approxCollLogLik n i α_i α_neg μ σsq) =
      approxPenalizedLikelihood n i α_i α_neg μ σsq := by
  rw [approxCollLogLik_def, unpenalizedCollLogLik_def, approxPenalizedLikelihood_def,
    Real.exp_add, Real.exp_sum, Real.exp_log (gammaPenaltyPDF_pos hμ hσ (add_pos ha hb))]
  simp only [exp_approxDocLogLik_eq_approxPMF n i _ ha hb]

/-- Parameter-independent data constant in `unpenalizedCollLogLik`. -/
noncomputable def dataLogConst (n : Fin m → Fin d → ℕ) (i : Fin m) : ℝ :=
  ∑ j : Fin d,
    (Real.log ((docLen n j).factorial : ℝ) - Real.log ((compCount n i j).factorial : ℝ) -
      (btf n i j : ℝ) * Real.log (n i j : ℝ))

/-- Unfolding lemma for `dataLogConst`. -/
theorem dataLogConst_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    dataLogConst n i =
      ∑ j : Fin d,
        (Real.log ((docLen n j).factorial : ℝ) - Real.log ((compCount n i j).factorial : ℝ) -
          (btf n i j : ℝ) * Real.log (n i j : ℝ)) := by
  rfl

/-- Collected form of `unpenalizedCollLogLik`:
$$\sum_{j=1}^d \ell(\boldsymbol{\alpha} \mid d_j) =
  C_i + b_i \log \alpha_i + n_{\neg i} \log \alpha_{\neg i} -
  n \log(\alpha_i + \alpha_{\neg i}).$$ -/
theorem unpenalizedCollLogLik_eq_collected (n : Fin m → Fin d → ℕ) (i : Fin m)
    (α_i α_neg : ℝ) :
    unpenalizedCollLogLik n i α_i α_neg =
      dataLogConst n i + (docFreq n i : ℝ) * Real.log α_i +
        (compCollFreq n i : ℝ) * Real.log α_neg -
        (totalFreq n : ℝ) * Real.log (α_i + α_neg) := by
  simp only [unpenalizedCollLogLik_def, approxDocLogLik_def, dataLogConst_def,
    docFreq_def, compCollFreq_def, totalFreq_def, Nat.cast_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

end PenalizedLogLikelihood

section UnpenalizedRidge

variable {m d : ℕ}

/-- Partial derivative of `unpenalizedCollLogLik` with respect to $\alpha_i > 0$ (holding
$\alpha_{\neg i} > 0$ fixed):
$\frac{\partial \ell_{\mathrm{unpen}}}{\partial \alpha_i} =
  \frac{b_i}{\alpha_i} - \frac{n}{\alpha_i + \alpha_{\neg i}}$. -/
theorem hasDerivAt_unpenalizedCollLogLik_fst (n : Fin m → Fin d → ℕ) (i : Fin m)
    {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) :
    HasDerivAt (fun x ↦ unpenalizedCollLogLik n i x α_neg)
      ((docFreq n i : ℝ) / α_i - (totalFreq n : ℝ) / (α_i + α_neg)) α_i := by
  have hab : 0 < α_i + α_neg := add_pos ha hb
  have h_eq : ∀ᶠ x : ℝ in nhds α_i,
      unpenalizedCollLogLik n i x α_neg =
        (dataLogConst n i + (compCollFreq n i : ℝ) * Real.log α_neg) +
          ((docFreq n i : ℝ) * Real.log x -
            (totalFreq n : ℝ) * Real.log (x + α_neg)) := by
    filter_upwards with x
    rw [unpenalizedCollLogLik_eq_collected]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hd_x : HasDerivAt (fun x : ℝ ↦ (docFreq n i : ℝ) * Real.log x)
      ((docFreq n i : ℝ) * α_i⁻¹) α_i :=
    (Real.hasDerivAt_log ha.ne').const_mul _
  have hd_sum : HasDerivAt (fun x : ℝ ↦ (totalFreq n : ℝ) * Real.log (x + α_neg))
      ((totalFreq n : ℝ) * (α_i + α_neg)⁻¹) α_i := by
    simpa [mul_one] using
      ((Real.hasDerivAt_log hab.ne').comp α_i ((hasDerivAt_id α_i).add_const α_neg)).const_mul
        (totalFreq n : ℝ)
  simpa [div_eq_mul_inv] using
    (hd_x.sub hd_sum).const_add (dataLogConst n i + (compCollFreq n i : ℝ) * Real.log α_neg)

/-- Partial derivative of `unpenalizedCollLogLik` with respect to $\alpha_{\neg i} > 0$ (holding
$\alpha_i > 0$ fixed):
$\frac{\partial \ell_{\mathrm{unpen}}}{\partial \alpha_{\neg i}} =
  \frac{n_{\neg i}}{\alpha_{\neg i}} - \frac{n}{\alpha_i + \alpha_{\neg i}}$. -/
theorem hasDerivAt_unpenalizedCollLogLik_snd (n : Fin m → Fin d → ℕ) (i : Fin m)
    {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) :
    HasDerivAt (fun y ↦ unpenalizedCollLogLik n i α_i y)
      ((compCollFreq n i : ℝ) / α_neg - (totalFreq n : ℝ) / (α_i + α_neg)) α_neg := by
  have hab : 0 < α_i + α_neg := add_pos ha hb
  have h_eq : ∀ᶠ y : ℝ in nhds α_neg,
      unpenalizedCollLogLik n i α_i y =
        (dataLogConst n i + (docFreq n i : ℝ) * Real.log α_i) +
          ((compCollFreq n i : ℝ) * Real.log y -
            (totalFreq n : ℝ) * Real.log (α_i + y)) := by
    filter_upwards with y
    rw [unpenalizedCollLogLik_eq_collected]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hd_y : HasDerivAt (fun y : ℝ ↦ (compCollFreq n i : ℝ) * Real.log y)
      ((compCollFreq n i : ℝ) * α_neg⁻¹) α_neg :=
    (Real.hasDerivAt_log hb.ne').const_mul _
  have hd_sum : HasDerivAt (fun y : ℝ ↦ (totalFreq n : ℝ) * Real.log (α_i + y))
      ((totalFreq n : ℝ) * (α_i + α_neg)⁻¹) α_neg := by
    simpa [mul_one] using
      ((Real.hasDerivAt_log hab.ne').comp α_neg ((hasDerivAt_id α_neg).const_add α_i)).const_mul
        (totalFreq n : ℝ)
  simpa [div_eq_mul_inv] using
    (hd_y.sub hd_sum).const_add (dataLogConst n i + (docFreq n i : ℝ) * Real.log α_i)

/-- First-order stationary-point equations for the unpenalized objective on $(0, \infty)^2$:
when $n > 0$, both partial derivatives vanish if and only if
$\alpha_i = \alpha_{0i} \frac{b_i}{n}$ and $\alpha_{\neg i} = \alpha_{0i} \frac{n_{\neg i}}{n}$,
which requires the degenerate non-bursty condition $b_i = n_i$ and leaves $\alpha_{0i} > 0$ free. -/
theorem unpenalizedCollLogLik_score_eq_zero_iff (n : Fin m → Fin d → ℕ) (i : Fin m)
    (hn : 0 < totalFreq n) {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) :
    ((docFreq n i : ℝ) / α_i - (totalFreq n : ℝ) / (α_i + α_neg) = 0 ∧
        (compCollFreq n i : ℝ) / α_neg - (totalFreq n : ℝ) / (α_i + α_neg) = 0) ↔
      (α_i = (α_i + α_neg) * ((docFreq n i : ℝ) / (totalFreq n : ℝ)) ∧
        α_neg = (α_i + α_neg) * ((compCollFreq n i : ℝ) / (totalFreq n : ℝ)) ∧
        docFreq n i = collFreq n i) := by
  have hab : 0 < α_i + α_neg := add_pos ha hb
  have hn' : (0 : ℝ) < (totalFreq n : ℝ) := Nat.cast_pos.mpr hn
  have ha_ne : α_i ≠ 0 := ha.ne'
  have hb_ne : α_neg ≠ 0 := hb.ne'
  have hab_ne : α_i + α_neg ≠ 0 := hab.ne'
  have hn_ne : (totalFreq n : ℝ) ≠ 0 := hn'.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have hα_i : α_i = (α_i + α_neg) * ((docFreq n i : ℝ) / (totalFreq n : ℝ)) := by
      field_simp at h1 ⊢
      linarith
    have hα_neg : α_neg = (α_i + α_neg) * ((compCollFreq n i : ℝ) / (totalFreq n : ℝ)) := by
      field_simp at h2 ⊢
      linarith
    have hsum_cast : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) = (totalFreq n : ℝ) := by
      have hadd : α_i + α_neg =
          (α_i + α_neg) *
            (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / (totalFreq n : ℝ)) := by
        calc
          α_i + α_neg =
              (α_i + α_neg) * ((docFreq n i : ℝ) / (totalFreq n : ℝ)) +
                (α_i + α_neg) * ((compCollFreq n i : ℝ) / (totalFreq n : ℝ)) := by
            linarith [hα_i, hα_neg]
          _ = (α_i + α_neg) *
              (((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / (totalFreq n : ℝ)) := by ring
      have hdiv_one : ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / (totalFreq n : ℝ) = 1 := by
        apply mul_left_cancel₀ hab_ne
        linarith
      exact (div_eq_one_iff_eq hn_ne).mp hdiv_one
    have hsum_nat : docFreq n i + compCollFreq n i = totalFreq n := by exact_mod_cast hsum_cast
    exact ⟨hα_i, hα_neg, (docFreq_add_compCollFreq_eq_totalFreq_iff n i).mp hsum_nat⟩
  · rintro ⟨hα_i, hα_neg, _⟩
    constructor
    · field_simp at hα_i ⊢
      linarith
    · field_simp at hα_neg ⊢
      linarith

/-- Exact radial scaling law for `unpenalizedCollLogLik`: scaling $(\alpha_i, \alpha_{\neg i})$ by
$c > 0$ shifts the unpenalized collection log-likelihood by $(b_i - n_i) \log c$. -/
theorem unpenalizedCollLogLik_ray_scaling (n : Fin m → Fin d → ℕ) (i : Fin m)
    {α_i α_neg c : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) (hc : 0 < c) :
    unpenalizedCollLogLik n i (c * α_i) (c * α_neg) =
      unpenalizedCollLogLik n i α_i α_neg +
        ((docFreq n i : ℝ) - (collFreq n i : ℝ)) * Real.log c := by
  have hab : 0 < α_i + α_neg := add_pos ha hb
  have htot : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
    exact_mod_cast (collFreq_add_compCollFreq n i).symm
  rw [unpenalizedCollLogLik_eq_collected, unpenalizedCollLogLik_eq_collected, htot,
    ← mul_add c α_i α_neg,
    Real.log_mul hc.ne' ha.ne', Real.log_mul hc.ne' hb.ne', Real.log_mul hc.ne' hab.ne']
  ring

/-- **Unpenalized scale invariance (ridge property)**: when $b_i + n_{\neg i} = n$ (i.e.
$b_i = n_i$), scaling $(\alpha_i, \alpha_{\neg i}) \mapsto (c \alpha_i, c \alpha_{\neg i})$ by any
$c > 0$ leaves `unpenalizedCollLogLik` unchanged, demonstrating non-identifiability of the
precision parameter $\alpha_{0i}$ without the gamma penalty. -/
theorem unpenalizedCollLogLik_ray_invariant (n : Fin m → Fin d → ℕ) (i : Fin m)
    (hbn : docFreq n i = collFreq n i) {α_i α_neg c : ℝ}
    (ha : 0 < α_i) (hb : 0 < α_neg) (hc : 0 < c) :
    unpenalizedCollLogLik n i (c * α_i) (c * α_neg) =
      unpenalizedCollLogLik n i α_i α_neg := by
  rw [unpenalizedCollLogLik_ray_scaling n i ha hb hc, hbn, sub_self, zero_mul, add_zero]

/-- Whenever term `i` occurs more than once in at least one document ($b_i < n_i$), shrinking
$(\alpha_i, \alpha_{\neg i})$ along its open ray by any $0 < c < 1$ strictly increases
`unpenalizedCollLogLik`, so the unpenalized objective admits no finite maximizer on
$(0, \infty)^2$. -/
theorem unpenalizedCollLogLik_strict_increase_on_ray_of_lt (n : Fin m → Fin d → ℕ) (i : Fin m)
    (hlt : docFreq n i < collFreq n i) {α_i α_neg c : ℝ}
    (ha : 0 < α_i) (hb : 0 < α_neg) (hc0 : 0 < c) (hc1 : c < 1) :
    unpenalizedCollLogLik n i α_i α_neg <
      unpenalizedCollLogLik n i (c * α_i) (c * α_neg) := by
  rw [unpenalizedCollLogLik_ray_scaling n i ha hb hc0]
  have hdiff_neg : (docFreq n i : ℝ) - (collFreq n i : ℝ) < 0 := by
    have hlt' : (docFreq n i : ℝ) < (collFreq n i : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  have hlog_neg : Real.log c < 0 := Real.log_neg hc0 hc1
  have hprod_pos : 0 < ((docFreq n i : ℝ) - (collFreq n i : ℝ)) * Real.log c :=
    mul_pos_of_neg_of_neg hdiff_neg hlog_neg
  linarith

end UnpenalizedRidge

end Papers.arxiv_2604_00672
