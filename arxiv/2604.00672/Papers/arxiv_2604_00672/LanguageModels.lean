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

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Moments
public import TauCeti.Probability.Distributions.DirichletMultinomial.Aggregation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet-Multinomial and Beta-Binomial Statistical Language Models

This module formalizes the Dirichlet-multinomial and beta-binomial statistical language models,
their compound mixture integral representations, Gamma-function and Beta-function probability
mass formulas, marginalization from vocabulary-level counts to target-complement counts, prior
expectations, and large-precision limits to the multinomial and binomial distributions from
Sections 2.3–2.4 of Ahmed, Sheridan, McIsaac, and Farooque (`arXiv:2604.00672v2`).

## Main declarations

* `Papers.arxiv_2604_00672.dirichletMultinomialPMF`: Dirichlet-multinomial probability mass
  function $\Pr(\boldsymbol{n}_j \mid \boldsymbol{\alpha})$ via
  `TauCeti.Probability.dirichletMultinomialMeasure`.
* `Papers.arxiv_2604_00672.dirichletMultinomialPMF_eq_integral`,
  `dirichletMultinomialPMF_eq_gamma`, and `dirichletPrior_mean_eq`: Dirichlet-multinomial mixture
  integral, Gamma-ratio formula, and Dirichlet prior mean $\alpha_i / \alpha_0$.
* `Papers.arxiv_2604_00672.tendsto_dirichletMultinomialPMF_atTop`: convergence of the
  Dirichlet-multinomial law to `TauCeti.Probability.multinomialMeasure` as precision
  $\alpha_0 \to \infty$ with fixed expected proportions.
* `Papers.arxiv_2604_00672.betaBinomialPMF`, `betaBinomialPMF_eq_integral`,
  `betaBinomialPMF_eq_beta_div`, `betaBinomialPMF_eq_gamma`, and `betaPrior_mean_eq`:
  beta-binomial probability mass function via `TauCeti.Probability.betaBinomialMeasure`, its
  mixture, Beta, and Gamma representations, and Beta prior mean $\alpha_i / \alpha_{0i}$.
* `Papers.arxiv_2604_00672.dirichletMultinomial_targetComplement_law`: marginalization of the
  Dirichlet-multinomial language model to the target-complement beta-binomial law.
* `Papers.arxiv_2604_00672.binomialPMF` and `tendsto_betaBinomialPMF_atTop`: binomial
  probability mass function and large-precision convergence as $\alpha_{0i} \to \infty$.

## Source correspondence

* Section 2.3 (`\label{subsec:dm-model}`, Eq. `\label{eq:dcm}`): Dirichlet-multinomial language
  model, compound Dirichlet/multinomial integral, Gamma-ratio PMF, prior expectation
  $\alpha_i / \alpha_0$, and multinomial limit as $\alpha_0 \to \infty$.
* Section 2.4 (`\label{subsec:bb-model}`, Eq. `\label{eq:bcb-pmf}`): target-complement
  beta-binomial language model, compound Beta/binomial integral, Beta- and Gamma-ratio PMFs,
  prior expectation $\alpha_i / \alpha_{0i}$, and binomial limit as $\alpha_{0i} \to \infty$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00672

open Convexity Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal unitInterval

section RisingFactorialLimit

/-- Rising factorial product $\prod_{s=0}^{r-1} (z + s)$. -/
private def risingProd (z : ℝ) (r : ℕ) : ℝ :=
  ∏ s ∈ Finset.range r, (z + (s : ℝ))

private theorem risingProd_pos {z : ℝ} (hz : 0 < z) (r : ℕ) : 0 < risingProd z r := by
  unfold risingProd
  exact Finset.prod_pos fun s _ ↦ by positivity

private theorem gamma_add_nat_eq_risingProd_mul_gamma {z : ℝ} (hz : 0 < z) (r : ℕ) :
    Real.Gamma (z + (r : ℝ)) = risingProd z r * Real.Gamma z := by
  induction r with
  | zero => simp [risingProd]
  | succ r ih =>
    have hzr : z + ((r + 1 : ℕ) : ℝ) = (z + (r : ℝ)) + 1 := by push_cast; ring
    have hne : z + (r : ℝ) ≠ 0 := by positivity
    rw [hzr, Real.Gamma_add_one hne, ih]
    unfold risingProd
    rw [Finset.prod_range_succ]
    ring

private theorem risingProd_div_pow_tendsto_one (r : ℕ) :
    Tendsto (fun z : ℝ ↦ risingProd z r / z ^ r) atTop (nhds 1) := by
  induction r with
  | zero => simp [risingProd]
  | succ r ih =>
    have h_eq : ∀ᶠ z : ℝ in atTop,
        risingProd z (r + 1) / z ^ (r + 1) =
          (risingProd z r / z ^ r) * (1 + (r : ℝ) / z) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      unfold risingProd
      rw [Finset.prod_range_succ, pow_succ]
      field_simp
    rw [tendsto_congr' h_eq]
    have h2 : Tendsto (fun z : ℝ ↦ 1 + (r : ℝ) / z) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using ih.mul h2

/-- For every natural number `r`, the normalized Gamma quotient
$(\Gamma(r + z) / \Gamma(z)) / z^r$ converges to `1` as $z \to \infty$. -/
theorem tendsto_gamma_add_nat_div_gamma_div_pow_atTop (r : ℕ) :
    Tendsto (fun z : ℝ ↦ (Real.Gamma ((r : ℝ) + z) / Real.Gamma z) / z ^ r)
      atTop (nhds 1) := by
  have h_eq : ∀ᶠ z : ℝ in atTop,
      (Real.Gamma ((r : ℝ) + z) / Real.Gamma z) / z ^ r = risingProd z r / z ^ r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [add_comm (r : ℝ) z, gamma_add_nat_eq_risingProd_mul_gamma hz r,
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hz).ne']
  rw [tendsto_congr' h_eq]
  exact risingProd_div_pow_tendsto_one r

private theorem gamma_scaled_div_pow_tendsto {c : ℝ} (hc : 0 < c) (r : ℕ) :
    Tendsto (fun α₀ : ℝ ↦ (Real.Gamma ((r : ℝ) + c * α₀) / Real.Gamma (c * α₀)) / α₀ ^ r)
      atTop (nhds (c ^ r)) := by
  have h_eq : ∀ᶠ α₀ : ℝ in atTop,
      (Real.Gamma ((r : ℝ) + c * α₀) / Real.Gamma (c * α₀)) / α₀ ^ r =
        c ^ r * ((Real.Gamma ((r : ℝ) + c * α₀) / Real.Gamma (c * α₀)) / (c * α₀) ^ r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α₀ hα₀
    rw [mul_pow]
    field_simp
  rw [tendsto_congr' h_eq]
  have hcomp : Tendsto
      (fun α₀ : ℝ ↦ (Real.Gamma ((r : ℝ) + c * α₀) / Real.Gamma (c * α₀)) / (c * α₀) ^ r)
      atTop (nhds 1) :=
    (tendsto_gamma_add_nat_div_gamma_div_pow_atTop r).comp (tendsto_id.const_mul_atTop hc)
  simpa using hcomp.const_mul (c ^ r)

end RisingFactorialLimit

section DirichletMultinomialModel

/-- Dirichlet-multinomial probability mass function $\Pr(\boldsymbol{k} \mid \boldsymbol{\alpha})$
for a vocabulary of size `m > 0` and document length `n_j`, defined as the singleton real measure
of `TauCeti.Probability.dirichletMultinomialMeasure`. -/
noncomputable def dirichletMultinomialPMF {m : ℕ} [NeZero m]
    (n_j : ℕ) (k : Fin m → ℕ) (α : Fin m → ℝ) : ℝ :=
  (TauCeti.Probability.dirichletMultinomialMeasure n_j α).real {k}

/-- Unfolding lemma for `dirichletMultinomialPMF`. -/
theorem dirichletMultinomialPMF_def {m : ℕ} [NeZero m]
    (n_j : ℕ) (k : Fin m → ℕ) (α : Fin m → ℝ) :
    dirichletMultinomialPMF n_j k α =
      (TauCeti.Probability.dirichletMultinomialMeasure n_j α).real {k} := by
  rfl

/-- Gamma-function representation of the Dirichlet-multinomial probability mass function for a
count vector `k` summing to `n_j` and positive concentrations $\alpha_i > 0$:
$$\Pr(\boldsymbol{k} \mid \boldsymbol{\alpha}) =
  \frac{n_j!}{\prod_{i=1}^m k_i!} \cdot
  \frac{\Gamma(\alpha_0)}{\Gamma(n_j + \alpha_0)} \cdot
  \prod_{i=1}^m \frac{\Gamma(k_i + \alpha_i)}{\Gamma(\alpha_i)}.$$ -/
theorem dirichletMultinomialPMF_eq_gamma {m : ℕ} [NeZero m]
    {α : Fin m → ℝ} (ha : ∀ i, 0 < α i) {n_j : ℕ} {k : Fin m → ℕ}
    (hk : ∑ i, k i = n_j) :
    dirichletMultinomialPMF n_j k α =
      ((n_j.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        (Real.Gamma (∑ i, α i) / Real.Gamma ((n_j : ℝ) + ∑ i, α i)) *
        (∏ i, Real.Gamma ((k i : ℝ) + α i) / Real.Gamma (α i)) := by
  rw [dirichletMultinomialPMF_def,
    TauCeti.Probability.dirichletMultinomialMeasure_real_singleton ha, ite_eq_left hk]
  have hsum_add : (∑ i, α i) + (n_j : ℝ) = (n_j : ℝ) + ∑ i, α i := add_comm _ _
  have hprod : (∏ i, Real.Gamma (α i + (k i : ℝ)) / Real.Gamma (α i)) =
      ∏ i, Real.Gamma ((k i : ℝ) + α i) / Real.Gamma (α i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [add_comm]
  rw [hsum_add, hprod, mul_assoc]

/-- Compound Dirichlet-multinomial mixture integral formula: for positive concentrations
$\alpha_i > 0$ and $\sum_i k_i = n_j$, `dirichletMultinomialPMF` equals the expectation of the
multinomial likelihood over `TauCeti.Probability.dirichletMeasure`. -/
theorem dirichletMultinomialPMF_eq_integral {m : ℕ} [NeZero m]
    {α : Fin m → ℝ} (ha : ∀ i, 0 < α i) {n_j : ℕ} {k : Fin m → ℕ}
    (hk : ∑ i, k i = n_j) :
    dirichletMultinomialPMF n_j k α =
      ∫ θ, ((n_j.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) * (∏ i, (θ i) ^ k i)
        ∂TauCeti.Probability.dirichletMeasure α := by
  rw [dirichletMultinomialPMF_def,
    TauCeti.Probability.dirichletMultinomialMeasure_real_singleton ha, ite_eq_left hk,
    integral_const_mul, TauCeti.Probability.integral_prod_pow_dirichletMeasure ha,
    ← Nat.cast_sum, hk]

/-- Expected term proportion under the Dirichlet prior: for $\alpha_l > 0$,
$\mathbb{E}[\Theta_{ij}] = \alpha_i / \sum_{l=1}^m \alpha_l$. -/
theorem dirichletPrior_mean_eq {m : ℕ}
    {α : Fin m → ℝ} (ha : ∀ l, 0 < α l) (i : Fin m) :
    (∫ θ, θ i ∂TauCeti.Probability.dirichletMeasure α) = α i / ∑ l, α l := by
  exact TauCeti.Probability.integral_eval_dirichletMeasure ha i

private theorem tendsto_prod_fin {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun x : ℝ ↦ ∏ i ∈ s, f i x) atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- As the precision parameter $\alpha_0 \to \infty$ with fixed positive simplex proportions
`p`, the Dirichlet-multinomial probability mass function converges to the classical multinomial
probability mass function on `TauCeti.Probability.multinomialMeasure`. -/
theorem tendsto_dirichletMultinomialPMF_atTop {m : ℕ} [NeZero m]
    (p : StdSimplex ℝ≥0 (Fin m)) (hp : ∀ i, 0 < (p.weights i : ℝ))
    (n_j : ℕ) (k : Fin m → ℕ) :
    Tendsto (fun α₀ : ℝ ↦ dirichletMultinomialPMF n_j k (fun i ↦ (p.weights i : ℝ) * α₀))
      atTop (nhds ((TauCeti.Probability.multinomialMeasure n_j p).real {k})) := by
  rw [TauCeti.Probability.multinomialMeasure_real_singleton]
  split_ifs with hk
  · have hsum_p : ∑ i : Fin m, (p.weights i : ℝ) = 1 := by
      norm_cast
      simp
    have h_eq : ∀ᶠ α₀ : ℝ in atTop,
        dirichletMultinomialPMF n_j k (fun i ↦ (p.weights i : ℝ) * α₀) =
          ((n_j.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            ((∏ i, (Real.Gamma ((k i : ℝ) + (p.weights i : ℝ) * α₀) /
                Real.Gamma ((p.weights i : ℝ) * α₀)) / α₀ ^ k i) /
              ((Real.Gamma ((n_j : ℝ) + α₀) / Real.Gamma α₀) / α₀ ^ n_j)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α₀ hα₀
      have ha : ∀ i : Fin m, 0 < (p.weights i : ℝ) * α₀ := fun i ↦ mul_pos (hp i) hα₀
      have hsum_α : ∑ i : Fin m, (p.weights i : ℝ) * α₀ = α₀ := by
        rw [← Finset.sum_mul, hsum_p, one_mul]
      have hpow_prod : ∏ i : Fin m, α₀ ^ k i = α₀ ^ n_j := by
        rw [Finset.prod_pow_eq_pow_sum, hk]
      have hprod_div :
          (∏ i : Fin m,
              (Real.Gamma ((k i : ℝ) + (p.weights i : ℝ) * α₀) /
                Real.Gamma ((p.weights i : ℝ) * α₀)) / α₀ ^ k i) =
            (∏ i : Fin m,
              Real.Gamma ((k i : ℝ) + (p.weights i : ℝ) * α₀) /
                Real.Gamma ((p.weights i : ℝ) * α₀)) / α₀ ^ n_j := by
        rw [Finset.prod_div_distrib, hpow_prod]
      rw [dirichletMultinomialPMF_eq_gamma ha hk, hsum_α, hprod_div]
      have hg0 : Real.Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
      have hgn : Real.Gamma ((n_j : ℝ) + α₀) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hpow_ne : α₀ ^ n_j ≠ 0 := pow_ne_zero _ hα₀.ne'
      field_simp
    rw [tendsto_congr' h_eq]
    have h_num : Tendsto
        (fun α₀ : ℝ ↦ ∏ i : Fin m,
          (Real.Gamma ((k i : ℝ) + (p.weights i : ℝ) * α₀) /
            Real.Gamma ((p.weights i : ℝ) * α₀)) / α₀ ^ k i)
        atTop (nhds (∏ i : Fin m, (p.weights i : ℝ) ^ k i)) :=
      tendsto_prod_fin Finset.univ fun i _ ↦ gamma_scaled_div_pow_tendsto (hp i) (k i)
    have h_den := tendsto_gamma_add_nat_div_gamma_div_pow_atTop n_j
    have h_lim := (h_num.div h_den one_ne_zero).const_mul
      ((n_j.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ))
    simpa [div_one] using h_lim
  · have h_eq : ∀ᶠ α₀ : ℝ in atTop,
        dirichletMultinomialPMF n_j k (fun i ↦ (p.weights i : ℝ) * α₀) = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α₀ hα₀
      have ha : ∀ i : Fin m, 0 < (p.weights i : ℝ) * α₀ := fun i ↦ mul_pos (hp i) hα₀
      rw [dirichletMultinomialPMF_def,
        TauCeti.Probability.dirichletMultinomialMeasure_real_singleton ha, ite_eq_right hk]
    rw [tendsto_congr' h_eq]
    exact tendsto_const_nhds

end DirichletMultinomialModel

section BetaBinomialModel

/-- Beta-binomial probability mass function $\Pr(k \mid \alpha_i, \alpha_{\neg i})$ for `n_j`
trials, defined as the singleton real measure of `TauCeti.Probability.betaBinomialMeasure`. -/
noncomputable def betaBinomialPMF (n_j k : ℕ) (α_i α_neg : ℝ) : ℝ :=
  (TauCeti.Probability.betaBinomialMeasure n_j α_i α_neg).real {k}

/-- Unfolding lemma for `betaBinomialPMF`. -/
theorem betaBinomialPMF_def (n_j k : ℕ) (α_i α_neg : ℝ) :
    betaBinomialPMF n_j k α_i α_neg =
      (TauCeti.Probability.betaBinomialMeasure n_j α_i α_neg).real {k} := by
  rfl

/-- Binomial probability mass function $\binom{n_j}{k} p^k (1 - p)^{n_j - k}$. -/
def binomialPMF (n_j k : ℕ) (p : ℝ) : ℝ :=
  (n_j.choose k : ℝ) * p ^ k * (1 - p) ^ (n_j - k)

/-- Unfolding lemma for `binomialPMF`. -/
theorem binomialPMF_def (n_j k : ℕ) (p : ℝ) :
    binomialPMF n_j k p = (n_j.choose k : ℝ) * p ^ k * (1 - p) ^ (n_j - k) := by
  rfl

/-- Agreement of `binomialPMF` with `ProbabilityTheory.binomial` for $p \in [0, 1]$. -/
theorem binomialPMF_eq_measureReal (n_j k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialPMF n_j k p = (binomial n_j ⟨p, hp0, hp1⟩).real {k} := by
  rw [binomial_real_singleton, binomialPMF_def]

/-- Beta-function formula for the beta-binomial probability mass function. -/
theorem betaBinomialPMF_eq_beta_div {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg)
    (n_j k : ℕ) :
    betaBinomialPMF n_j k α_i α_neg =
      (n_j.choose k : ℝ) * beta (α_i + k) (α_neg + ((n_j - k : ℕ) : ℝ)) /
        beta α_i α_neg := by
  rw [betaBinomialPMF_def, TauCeti.Probability.betaBinomialMeasure_real_singleton ha hb]
  by_cases hkn : k ≤ n_j
  · rw [Nat.cast_sub hkn]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]

/-- Compound Beta-binomial mixture integral formula: for $\alpha_i, \alpha_{\neg i} > 0$,
`betaBinomialPMF` equals the expectation of `binomialPMF` with respect to
`ProbabilityTheory.betaMeasure`. -/
theorem betaBinomialPMF_eq_integral {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg)
    (n_j k : ℕ) :
    betaBinomialPMF n_j k α_i α_neg =
      ∫ θ, binomialPMF n_j k θ ∂betaMeasure α_i α_neg := by
  rw [betaBinomialPMF_eq_beta_div ha hb]
  simp_rw [binomialPMF_def, mul_assoc]
  rw [integral_const_mul]
  have hak : 0 < α_i + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hbnk : 0 < α_neg + ((n_j - k : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg (n_j - k))
  have hint : ∫ θ : ℝ, θ ^ k * (1 - θ) ^ (n_j - k)
      ∂betaMeasure α_i α_neg =
        beta (α_i + (k : ℝ)) (α_neg + ((n_j - k : ℕ) : ℝ)) / beta α_i α_neg := by
    simpa only [Real.rpow_natCast] using
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure ha hb hak hbnk
  rw [hint, mul_div_assoc]

/-- Gamma-function representation of the beta-binomial probability mass function
for $0 \le k \le n_j$ and $\alpha_i, \alpha_{\neg i} > 0$. -/
theorem betaBinomialPMF_eq_gamma {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg)
    {n_j k : ℕ} (hkn : k ≤ n_j) :
    betaBinomialPMF n_j k α_i α_neg =
      ((n_j.factorial : ℝ) / ((k.factorial : ℝ) * ((n_j - k).factorial : ℝ))) *
        (Real.Gamma (α_i + α_neg) / Real.Gamma ((n_j : ℝ) + (α_i + α_neg))) *
        (Real.Gamma ((k : ℝ) + α_i) / Real.Gamma α_i) *
        (Real.Gamma (((n_j - k : ℕ) : ℝ) + α_neg) / Real.Gamma α_neg) := by
  rw [betaBinomialPMF_eq_beta_div ha hb, beta, beta, Nat.cast_choose (K := ℝ) hkn]
  have h1 : (α_i + (k : ℝ)) + (α_neg + ((n_j - k : ℕ) : ℝ)) =
      (n_j : ℝ) + (α_i + α_neg) := by
    rw [Nat.cast_sub hkn]
    ring
  rw [h1]
  have hk_add : (k : ℝ) + α_i = α_i + (k : ℝ) := add_comm _ _
  have hnk_add : ((n_j - k : ℕ) : ℝ) + α_neg = α_neg + ((n_j - k : ℕ) : ℝ) := add_comm _ _
  rw [hk_add, hnk_add]
  have hg1 : Real.Gamma α_i ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hg2 : Real.Gamma α_neg ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hg3 : Real.Gamma ((n_j : ℝ) + (α_i + α_neg)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-- Under a Dirichlet-multinomial language model with concentration vector $\boldsymbol{\alpha}$,
the marginal count of target term `i` in a document of length $n_j$ follows the beta-binomial law
with parameters $\alpha_i$ and $\alpha_{\neg i} = \sum_{k \ne i} \alpha_k$. -/
theorem dirichletMultinomial_targetComplement_law {m : ℕ} [Nontrivial (Fin m)]
    {α : Fin m → ℝ} (ha : ∀ k, 0 < α k) (n_j : ℕ) (i : Fin m) :
    (TauCeti.Probability.dirichletMultinomialMeasure n_j α).map (fun c ↦ c i) =
      TauCeti.Probability.betaBinomialMeasure n_j (α i) (∑ k with k ≠ i, α k) := by
  exact TauCeti.Probability.map_eval_dirichletMultinomialMeasure ha n_j i

/-- Expected success probability under the Beta prior: for $\alpha_i, \alpha_{\neg i} > 0$,
$\mathbb{E}[\Theta_{ij}] = \alpha_i / (\alpha_i + \alpha_{\neg i})$. -/
theorem betaPrior_mean_eq {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) :
    (∫ θ, θ ∂betaMeasure α_i α_neg) = α_i / (α_i + α_neg) := by
  exact TauCeti.Probability.integral_id_betaMeasure ha hb

/-- As the precision parameter $\alpha_{0i} \to \infty$ while the expected proportion
$p = \alpha_i / \alpha_{0i} \in (0, 1)$ stays fixed, the beta-binomial probability mass function
converges to the binomial probability mass function. -/
theorem tendsto_betaBinomialPMF_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n_j k : ℕ} (hkn : k ≤ n_j) :
    Tendsto (fun α₀ : ℝ ↦ betaBinomialPMF n_j k (p * α₀) ((1 - p) * α₀))
      atTop (nhds (binomialPMF n_j k p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h_eq : ∀ᶠ α₀ : ℝ in atTop,
      betaBinomialPMF n_j k (p * α₀) ((1 - p) * α₀) =
        (n_j.choose k : ℝ) *
          (((Real.Gamma ((k : ℝ) + p * α₀) / Real.Gamma (p * α₀)) / α₀ ^ k) *
            ((Real.Gamma (((n_j - k : ℕ) : ℝ) + (1 - p) * α₀) /
              Real.Gamma ((1 - p) * α₀)) / α₀ ^ (n_j - k)) /
            ((Real.Gamma ((n_j : ℝ) + α₀) / Real.Gamma α₀) / α₀ ^ n_j)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α₀ hα₀
    have ha : 0 < p * α₀ := mul_pos hp0 hα₀
    have hb : 0 < (1 - p) * α₀ := mul_pos h1p hα₀
    have hab : p * α₀ + (1 - p) * α₀ = α₀ := by ring
    rw [betaBinomialPMF_eq_gamma ha hb hkn, Nat.cast_choose (K := ℝ) hkn, hab]
    have hg_a : Real.Gamma (p * α₀) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hg_b : Real.Gamma ((1 - p) * α₀) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    have hg_0 : Real.Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
    have hg_n : Real.Gamma ((n_j : ℝ) + α₀) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpow : α₀ ^ k * α₀ ^ (n_j - k) = α₀ ^ n_j := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hpow_ne : α₀ ^ n_j ≠ 0 := pow_ne_zero _ hα₀.ne'
    field_simp
    exact hpow
  rw [tendsto_congr' h_eq, binomialPMF_def]
  have h_num1 := gamma_scaled_div_pow_tendsto hp0 k
  have h_num2 := gamma_scaled_div_pow_tendsto h1p (n_j - k)
  have h_den := tendsto_gamma_add_nat_div_gamma_div_pow_atTop n_j
  have h_lim := ((h_num1.mul h_num2).div h_den one_ne_zero).const_mul (n_j.choose k : ℝ)
  convert h_lim using 1
  simp only [div_eq_mul_inv, inv_one, mul_one, mul_assoc]

end BetaBinomialModel

end Papers.arxiv_2604_00672
