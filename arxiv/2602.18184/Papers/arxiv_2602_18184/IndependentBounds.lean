module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor,
   "Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random
   Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count
   Data", arXiv:2602.18184 (v2), https://arxiv.org/abs/2602.18184. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2602_18184.Defs
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Independent Negative Binomial Deviation and Kolmogorov Control-Limit Bounds

Formalizes Sections 2 and 3 of Doumas and Spektor (arXiv:2602.18184v2) under standard Lean
axioms, together with a disproof and sharp NB2 repair for the overdispersion
index formula in the caption of Figure 2.

## Main results

* `nb_hasLaw_cast`, `nb_memLp_two`, `nb_expectation_eq`, `nb_variance_eq`: finite second moments,
  expectations, and variances of Negative Binomial random variables.
* `nb_tweedie_variance_eq`, `nb_param_of_tweedie_mean_eq`, `nb_param_of_tweedie_variance_eq`:
  Tweedie-NB2 mean-variance reparameterization `Var(X) = μ + κ μ²` with `κ = 1 / r`.
* `nb_overdispersion_eq`, `disproof_nb_overdispersion_fig2`, `not_nb_overdispersion_fig2`,
  `not_tendsto_nb_overdispersion_atTop`, `nb_overdispersion_tweedie_eq`,
  `tendsto_nb_overdispersion_tweedie_atTop`, `tendsto_nb_tweedie_mgfFactor_atTop`: true
  fixed-`p` overdispersion index `1 + (1 - p) / p`, counterexamples to the Figure 2 caption
  claim `1 + (1 - p) / (r p)` and `r → ∞` limit at fixed `p ∈ (0, 1)`, and the corrected
  fixed-mean Tweedie-NB2 Poisson limit `1 + μ / r → 1` and MGF convergence.
* `markov_deviation_nb_sampleMean_pointwise`, `markov_deviation_nb_sampleMean`: Lemma 2.1
  (`lem:markov_deviation`, `eq:markov_bound`), exponential Chernoff/Markov bound for sample means.
* `kolmogorov_maximal_real`, `kolmogorov_nb_indep`, `kolmogorov_nb_indep_centered`: real
  Kolmogorov maximal inequality via 1D Euclidean embedding and Lemma 3.1 (`lem:kolmogorov_indep`).
* `kolmogorov_tweedie_control_limit`, `kolmogorov_tweedie_control_limit_nb2`: Corollary 3.2
  (`cor:kolmogorov_tweedie`), explicit `1 - α` control-limit guarantee `λ_α = √(V_n / α)`.

## Source correspondence

* `paper_corrected_final_version.tex` §§2–3 (L270–375):
  * Remark `rem:tweedie` (L308–316) & Figure `fig:overdispersion` (L326–332).
  * Lemma 2.1 (`lem:markov_deviation`, `eq:markov_bound`, L274–306).
  * Lemma 3.1 (`lem:kolmogorov_indep`, L343–354).
  * Corollary 3.2 (`cor:kolmogorov_tweedie`, L356–360).

## Formalization notes

* Figure 2 (`fig:overdispersion`, lines 329–330 of `paper_corrected_final_version.tex`): the
  caption states `Var(X) / E[X] = 1 + (1 - p) / (r * p)` and claims `1/r` convergence to `1` as
  `r → ∞`. Under `X ~ NB(r, p)` with `E[X] = r(1 - p)/p` and `Var(X) = r(1 - p)/p²`, the ratio
  is `1 + (1 - p) / p = 1 / p` (independent of `r`). The `1/r` convergence to Poisson behavior
  holds when fixing the mean `μ > 0` with `p(r) = r / (r + μ)` (`1 + μ / r → 1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2602_18184

/-! ### Section 1: Negative Binomial Moments & Tweedie Identities -/

/-- The real cast `(X ω : ℝ)` of a `NegativeBinomial(r, p)` random variable has law equal to the
pushforward of `negativeBinomialMeasure r p` under `Nat.cast`. -/
theorem nb_hasLaw_cast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {r p : ℝ} (hX : HasLaw X (negativeBinomialMeasure r p) P) :
    HasLaw (fun ω ↦ (X ω : ℝ)) ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P :=
  (hasLaw_map measurable_from_nat.aemeasurable).fun_comp hX

/-- Every valid Negative Binomial random variable has finite second moment (`MemLp 2`). -/
theorem nb_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {r p : ℝ} (hX : HasLaw X (negativeBinomialMeasure r p) P)
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    MemLp (fun ω ↦ (X ω : ℝ)) 2 P := by
  have _ : 0 ≤ r ∧ 0 < p ∧ p ≤ 1 := ⟨hr, hp0, hp1⟩
  exact (nb_hasLaw_cast hX).memLp
    (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2)

/-- Expectation of a `NegativeBinomial(r, p)` random variable equals `nbMean r p`. -/
theorem nb_expectation_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {r p : ℝ} (hX : HasLaw X (negativeBinomialMeasure r p) P)
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∫ ω, (X ω : ℝ) ∂P = nbMean r p := by
  rw [nbMean_def]
  exact TauCeti.Probability.integral_of_hasLaw_map_cast_negativeBinomialMeasure
    (nb_hasLaw_cast hX) hr hp0 hp1

/-- Variance of a `NegativeBinomial(r, p)` random variable equals `nbVariance r p`. -/
theorem nb_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {r p : ℝ} (hX : HasLaw X (negativeBinomialMeasure r p) P)
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    variance (fun ω ↦ (X ω : ℝ)) P = nbVariance r p := by
  rw [nbVariance_def]
  exact TauCeti.Probability.variance_of_hasLaw_map_cast_negativeBinomialMeasure
    (nb_hasLaw_cast hX) hr hp0 hp1

/-- Tweedie-NB2 mean-variance identity: `Var(X) = μ + κ * μ ^ 2` where `κ = r⁻¹`. -/
theorem nb_tweedie_variance_eq {r p : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) :
    nbVariance r p = nbMean r p + tweedieDispersion r * (nbMean r p) ^ 2 := by
  rw [nbVariance_def, nbMean_def, tweedieDispersion_def]
  field_simp
  ring

/-- True overdispersion index for `NB(r, p)`: `Var(X) / E[X] = 1 + (1 - p) / p = p⁻¹`, which is
independent of the shape parameter `r`. -/
theorem nb_overdispersion_eq {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    nbVariance r p / nbMean r p = 1 + (1 - p) / p := by
  rw [nbVariance_def, nbMean_def]
  have h1mp : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp [hr.ne', hp0.ne', h1mp]
  ring

/-- Reciprocal form of the `NB(r, p)` overdispersion index: `Var(X) / E[X] = p⁻¹`. -/
theorem nb_overdispersion_eq_inv {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    nbVariance r p / nbMean r p = p⁻¹ := by
  rw [nb_overdispersion_eq hr hp0 hp1]
  field_simp [hp0.ne']
  ring

/-- Counterexample refuting the literal formula `Var(X) / E[X] = 1 + (1 - p) / (r * p)` in the
caption of Figure 2 (`r = 2`, `p = 1/2`). -/
theorem disproof_nb_overdispersion_fig2 :
    nbVariance 2 (1 / 2) / nbMean 2 (1 / 2) ≠ 1 + (1 - 1 / 2) / (2 * (1 / 2)) := by
  rw [nbVariance_def, nbMean_def]
  norm_num

/-- Universal negation of the Figure 2 caption identity `Var(X) / E[X] = 1 + (1 - p) / (r * p)`.
-/
theorem not_nb_overdispersion_fig2 :
    ¬ (∀ r p : ℝ, 0 < r → 0 < p → p < 1 →
      nbVariance r p / nbMean r p = 1 + (1 - p) / (r * p)) := by
  intro h
  exact disproof_nb_overdispersion_fig2
    (h 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num))

/-- At fixed `p ∈ (0, 1)`, the overdispersion index `Var(X) / E[X]` equals `p⁻¹ > 1` and does
not converge to `1` as `r → ∞`. -/
theorem not_tendsto_nb_overdispersion_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ Tendsto (fun r ↦ nbVariance r p / nbMean r p) atTop (𝓝 1) := by
  intro ht
  have hev : (fun r ↦ nbVariance r p / nbMean r p) =ᶠ[atTop] fun _ ↦ p⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact nb_overdispersion_eq_inv hr hp0 hp1
  have hp_inv : Tendsto (fun _ : ℝ ↦ p⁻¹) atTop (𝓝 1) := ht.congr' hev
  have heq : (1 : ℝ) = p⁻¹ := tendsto_nhds_unique hp_inv (tendsto_const_nhds (x := p⁻¹))
  have h1 : 1 < p⁻¹ := (one_lt_inv₀ hp0).mpr hp1
  linarith

/-- Sharp NB2 overdispersion index under fixed mean `μ > 0` (`p(r) = r / (r + μ)`):
`Var(X) / E[X] = 1 + μ / r`. -/
theorem nb_overdispersion_tweedie_eq {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) :
    nbVariance r (r / (r + μ)) / nbMean r (r / (r + μ)) = 1 + μ / r := by
  have hrμ : 0 < r + μ := add_pos hr hμ
  rw [nbVariance_def, nbMean_def]
  have h1 : 1 - r / (r + μ) ≠ 0 := by
    rw [sub_ne_zero]
    exact ((div_lt_one hrμ).mpr (lt_add_of_pos_right r hμ)).ne'
  field_simp [hr.ne', hrμ.ne', h1, hμ.ne']

/-- Corrected Poisson limit of the overdispersion index: holding `μ > 0` fixed with
`p(r) = r / (r + μ)` (`κ = r⁻¹ → 0⁺`), `Var(X) / E[X] → 1` at rate `1 / r`. -/
theorem tendsto_nb_overdispersion_tweedie_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun r ↦ nbVariance r (r / (r + μ)) / nbMean r (r / (r + μ))) atTop (𝓝 1) := by
  have hev : (fun r ↦ nbVariance r (r / (r + μ)) / nbMean r (r / (r + μ))) =ᶠ[atTop]
      fun r ↦ 1 + μ / r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact nb_overdispersion_tweedie_eq hr hμ
  refine Tendsto.congr' hev.symm ?_
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := μ)).div_atTop (tendsto_id (α := ℝ)))

/-- Positivity and unit-interval bounds for the Tweedie-NB2 parameterization `r = κ⁻¹`,
`p = (1 + κ * μ)⁻¹`. -/
theorem nb_param_pos_of_tweedie {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) :
    0 < κ⁻¹ ∧ 0 < (1 + κ * μ)⁻¹ ∧ (1 + κ * μ)⁻¹ < 1 := by
  refine ⟨inv_pos.mpr hκ, inv_pos.mpr (by positivity), ?_⟩
  exact inv_lt_one_of_one_lt₀ (by linarith [mul_pos hκ hμ])

/-- Under `r = κ⁻¹` and `p = (1 + κ * μ)⁻¹`, the NB mean equals `μ`. -/
theorem nb_param_of_tweedie_mean_eq {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) :
    nbMean κ⁻¹ (1 + κ * μ)⁻¹ = μ := by
  rw [nbMean_def]
  have h1 : 1 + κ * μ ≠ 0 := by positivity
  field_simp [hκ.ne', h1]
  ring

/-- Under `r = κ⁻¹` and `p = (1 + κ * μ)⁻¹`, the NB variance equals `μ + κ * μ ^ 2`. -/
theorem nb_param_of_tweedie_variance_eq {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) :
    nbVariance κ⁻¹ (1 + κ * μ)⁻¹ = μ + κ * μ ^ 2 := by
  have h1 : 1 + κ * μ ≠ 0 := by positivity
  rw [nb_tweedie_variance_eq (inv_ne_zero hκ.ne') (inv_ne_zero h1),
    nb_param_of_tweedie_mean_eq hμ hκ, tweedieDispersion_def, inv_inv]

/-- As dispersion `κ = r⁻¹ → 0⁺` with fixed mean `μ > 0`, the NB2 variance converges to the
Poisson variance `μ`. -/
theorem tendsto_nb_tweedie_variance_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun r ↦ nbVariance r (r / (r + μ))) atTop (𝓝 μ) := by
  have hev : (fun r ↦ nbVariance r (r / (r + μ))) =ᶠ[atTop] fun r ↦ μ + μ ^ 2 / r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrμ : 0 < r + μ := add_pos hr hμ
    rw [nbVariance_def]
    field_simp [hr.ne', hrμ.ne']
    ring
  refine Tendsto.congr' hev.symm ?_
  simpa using (tendsto_const_nhds (x := μ)).add
    ((tendsto_const_nhds (x := μ ^ 2)).div_atTop (tendsto_id (α := ℝ)))

/-- As dispersion `κ = r⁻¹ → 0⁺` with fixed mean `μ > 0`, the NB2 moment-generating factor
`(p / (1 - (1 - p) * exp t)) ^ r` with `p(r) = r / (r + μ)` converges to the `Poisson(μ)` MGF
`exp (μ * (exp t - 1))` (`rem:tweedie`, L314–315). -/
theorem tendsto_nb_tweedie_mgfFactor_atTop {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    Tendsto (fun r ↦
        Real.rpow ((r / (r + μ)) / (1 - (1 - r / (r + μ)) * Real.exp t)) r)
      atTop (𝓝 (Real.exp (μ * (Real.exp t - 1)))) := by
  have hev :
      (fun r ↦ Real.rpow ((r / (r + μ)) / (1 - (1 - r / (r + μ)) * Real.exp t)) r) =ᶠ[atTop]
      fun r ↦ ((1 + μ * (1 - Real.exp t) / r) ^ r)⁻¹ := by
    filter_upwards [eventually_gt_atTop (max 0 (μ * (Real.exp t - 1)))] with r hr
    have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hrmu : μ * (Real.exp t - 1) < r := lt_of_le_of_lt (le_max_right _ _) hr
    have hrμ_pos : 0 < r + μ := add_pos hr_pos hμ
    have hnum_pos : 0 < r + μ - μ * Real.exp t := by linarith
    have hbase_pos : 0 < 1 + μ * (1 - Real.exp t) / r := by
      rw [show 1 + μ * (1 - Real.exp t) / r = (r + μ - μ * Real.exp t) / r by
        field_simp [hr_pos.ne']; ring]
      exact div_pos hnum_pos hr_pos
    have hden_ne : 1 - (1 - r / (r + μ)) * Real.exp t ≠ 0 := by
      rw [show 1 - (1 - r / (r + μ)) * Real.exp t = (r + μ - μ * Real.exp t) / (r + μ) by
        field_simp [hrμ_pos.ne']; ring]
      exact (div_pos hnum_pos hrμ_pos).ne'
    have hinv : (r / (r + μ)) / (1 - (1 - r / (r + μ)) * Real.exp t) =
        (1 + μ * (1 - Real.exp t) / r)⁻¹ := by
      field_simp [hr_pos.ne', hrμ_pos.ne', hden_ne]
      ring
    rw [hinv]
    change (1 + μ * (1 - Real.exp t) / r)⁻¹ ^ r = ((1 + μ * (1 - Real.exp t) / r) ^ r)⁻¹
    exact Real.inv_rpow hbase_pos.le r
  refine Tendsto.congr' hev.symm ?_
  have hlim := (Real.tendsto_one_add_div_rpow_exp (μ * (1 - Real.exp t))).inv₀
    (Real.exp_ne_zero _)
  simpa only [← Real.exp_neg, show -(μ * (1 - Real.exp t)) = μ * (Real.exp t - 1) by ring]
    using hlim

/-! ### Section 2: Lemma 2.1 (`lem:markov_deviation`, `eq:markov_bound`) -/

private lemma integrable_exp_mul_sum₀ {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ι → Ω → ℝ} (hind : iIndepFun Y P)
    (hmeas : ∀ i, AEMeasurable (Y i) P) (s : Finset ι) {t : ℝ}
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * Y i ω)) P) :
    Integrable (fun ω ↦ Real.exp (t * (∑ i ∈ s, Y i) ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_apply, Finset.sum_empty, mul_zero, Real.exp_zero]
    exact integrable_const _
  | insert i s hi ih =>
    have ih' := ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    refine IndepFun.integrable_exp_mul_add ?_
      (hint i (Finset.mem_insert_self _ _)) ih'
    exact (hind.indepFun_finsetSum_of_notMem₀ hmeas hi).symm

private lemma pMin_bounds {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    0 < Finset.univ.inf' Finset.univ_nonempty p ∧
      Finset.univ.inf' Finset.univ_nonempty p < 1 ∧
      0 < -Real.log (1 - Finset.univ.inf' Finset.univ_nonempty p) := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty p := hi₀ ▸ hp0 i₀
  have hlt1 : Finset.univ.inf' Finset.univ_nonempty p < 1 := hi₀ ▸ hp1 i₀
  have hlog : 0 < -Real.log (1 - Finset.univ.inf' Finset.univ_nonempty p) := by
    rw [neg_pos]
    exact Real.log_neg (sub_pos.mpr hlt1) (by linarith)
  exact ⟨hpos, hlt1, hlog⟩

private lemma one_sub_mul_exp_lt_one_of_lt_neg_log {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp1 : ∀ i, p i < 1) {t : ℝ}
    (ht : t < -Real.log (1 - Finset.univ.inf' Finset.univ_nonempty p)) (i : Fin n) :
    (1 - p i) * Real.exp t < 1 := by
  set pMin := Finset.univ.inf' Finset.univ_nonempty p
  have hpMin_le : pMin ≤ p i := Finset.inf'_le p (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  have hpMin1 : pMin < 1 := by simpa only [pMin, hi₀] using hp1 i₀
  have h1mpMin_pos : 0 < 1 - pMin := sub_pos.mpr hpMin1
  have hexp : Real.exp t < (1 - pMin)⁻¹ := by
    calc
      Real.exp t < Real.exp (-Real.log (1 - pMin)) := Real.exp_lt_exp.mpr ht
      _ = (1 - pMin)⁻¹ := by rw [Real.exp_neg, Real.exp_log h1mpMin_pos]
  calc
    (1 - p i) * Real.exp t ≤ (1 - pMin) * Real.exp t :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg t)
    _ < (1 - pMin) * (1 - pMin)⁻¹ := mul_lt_mul_of_pos_left hexp h1mpMin_pos
    _ = 1 := mul_inv_cancel₀ h1mpMin_pos.ne'

/-- Pointwise exponential Markov/Chernoff bound for the sample mean of independent heterogeneous
Negative Binomial random variables (`lem:markov_deviation`, `eq:markov_bound`). -/
theorem markov_deviation_nb_sampleMean_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℕ} {r p : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (hX : ∀ i, HasLaw (X i) (negativeBinomialMeasure (r i) (p i)) P)
    (hind : iIndepFun X P) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (-Real.log (1 - Finset.univ.inf' Finset.univ_nonempty p))) :
    P.real {ω | a ≤ sampleMean X ω - ∫ ω', sampleMean X ω' ∂P} ≤
      Real.exp (-t * (n : ℝ) * a - t * ∑ i : Fin n, nbMean (r i) (p i)) *
        ∏ i : Fin n, Real.rpow (p i / (1 - (1 - p i) * Real.exp t)) (r i) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ (X i ω : ℝ)
  have hY_cast : ∀ i,
      HasLaw (Y i) ((negativeBinomialMeasure (r i) (p i)).map (Nat.cast : ℕ → ℝ)) P :=
    fun i ↦ nb_hasLaw_cast (hX i)
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hY_cast i).aemeasurable
  have hY_int : ∀ i, Integrable (Y i) P := fun i ↦
    (nb_memLp_two (hX i) (hr i).le (hp0 i) (hp1 i).le).integrable one_le_two
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = nbMean (r i) (p i) := fun i ↦
    nb_expectation_eq (hX i) (hr i).le (hp0 i) (hp1 i).le
  have hmean_sample : ∫ ω', sampleMean X ω' ∂P =
      (n : ℝ)⁻¹ * ∑ i : Fin n, nbMean (r i) (p i) := by
    have hfun : sampleMean X = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := by
      ext ω; rw [sampleMean_apply]
    rw [hfun, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hY_int i]
    simp_rw [hY_mean]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hevent : {ω | a ≤ sampleMean X ω - ∫ ω', sampleMean X ω' ∂P} =
      {ω | (n : ℝ) * a + ∑ i : Fin n, nbMean (r i) (p i) ≤ (∑ i : Fin n, Y i) ω} := by
    ext ω
    rw [hmean_sample]
    simp only [Set.mem_ofPred_eq, sampleMean_apply, Finset.sum_apply]
    constructor <;> intro h
    · have hmul := mul_le_mul_of_nonneg_left h hn_pos.le
      have hmul' : (n : ℝ) * a ≤
          (∑ i : Fin n, Y i ω) - ∑ i : Fin n, nbMean (r i) (p i) := by
        calc
          (n : ℝ) * a ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω -
              (n : ℝ)⁻¹ * ∑ i : Fin n, nbMean (r i) (p i)) := hmul
          _ = (∑ i : Fin n, Y i ω) - ∑ i : Fin n, nbMean (r i) (p i) := by
            simp only [Y]; field_simp [hn_pos.ne']
      linarith
    · rw [← mul_sub]
      have hmul : (n : ℝ) * a ≤ (∑ i : Fin n, ↑(X i ω)) - ∑ i : Fin n, nbMean (r i) (p i) := by
        simpa only [Y] using (sub_le_sub_iff_right _).mpr h |> fun h' ↦ by linarith
      calc
        a = (n : ℝ)⁻¹ * ((n : ℝ) * a) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ)⁻¹ * ((∑ i : Fin n, ↑(X i ω)) - ∑ i : Fin n, nbMean (r i) (p i)) :=
          mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hn_pos).le
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ measurable_from_nat)
  have hcond : ∀ i, (1 - p i) * Real.exp t < 1 :=
    one_sub_mul_exp_lt_one_of_lt_neg_log hp1 ht.2
  have hexp_int : ∀ i, Integrable (fun ω ↦ Real.exp (t * Y i ω)) P := fun i ↦
    (hY_cast i).integrable_fun_comp
      ((TauCeti.Probability.integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff
        (hr i) (hp0 i) t).mpr (hcond i))
  have hsum_int : Integrable (fun ω ↦ Real.exp (t * (∑ i : Fin n, Y i) ω)) P :=
    integrable_exp_mul_sum₀ hindY hY_meas Finset.univ fun i _ ↦ hexp_int i
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i : Fin n, Y i)
    ((n : ℝ) * a + ∑ i : Fin n, nbMean (r i) (p i)) ht.1.le hsum_int
  have hmgf_sum : mgf (∑ i : Fin n, Y i) P t =
      ∏ i : Fin n, Real.rpow (p i / (1 - (1 - p i) * Real.exp t)) (r i) := by
    rw [hindY.mgf_sum₀ hY_meas Finset.univ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmgf_i : mgf (Y i) P t =
        mgf id ((negativeBinomialMeasure (r i) (p i)).map (Nat.cast : ℕ → ℝ)) t := by
      rw [← (hY_cast i).map_eq, mgf_id_map (hY_cast i).aemeasurable]
    rw [hmgf_i, TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure
      (hr i).le (hp0 i) (hp1 i).le (hcond i)]
  rw [hevent]
  refine hchernoff.trans_eq ?_
  rw [hmgf_sum, show -t * ((n : ℝ) * a + ∑ i : Fin n, nbMean (r i) (p i)) =
    -t * (n : ℝ) * a - t * ∑ i : Fin n, nbMean (r i) (p i) by ring]

/-- Infimum form of the exponential Markov/Chernoff tail bound (`lem:markov_deviation`,
`eq:markov_bound`) on the sample mean of independent heterogeneous Negative Binomial random
variables. -/
theorem markov_deviation_nb_sampleMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℕ} {r p : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (hX : ∀ i, HasLaw (X i) (negativeBinomialMeasure (r i) (p i)) P)
    (hind : iIndepFun X P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ sampleMean X ω - ∫ ω', sampleMean X ω' ∂P} ≤
      sInf {v : ℝ | ∃ t ∈ Set.Ioo 0
          (-Real.log (1 - Finset.univ.inf' Finset.univ_nonempty p)),
        v = Real.exp (-t * (n : ℝ) * a - t * ∑ i : Fin n, nbMean (r i) (p i)) *
          ∏ i : Fin n, Real.rpow (p i / (1 - (1 - p i) * Real.exp t)) (r i)} := by
  set pMin := Finset.univ.inf' Finset.univ_nonempty p
  have hlog : 0 < -Real.log (1 - pMin) := (pMin_bounds hp0 hp1).2.2
  have hS_ne : ({v : ℝ | ∃ t ∈ Set.Ioo 0 (-Real.log (1 - pMin)),
      v = Real.exp (-t * (n : ℝ) * a - t * ∑ i : Fin n, nbMean (r i) (p i)) *
        ∏ i : Fin n, Real.rpow (p i / (1 - (1 - p i) * Real.exp t)) (r i)}).Nonempty := by
    refine ⟨_, (-Real.log (1 - pMin)) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  refine le_csInf hS_ne ?_
  rintro v ⟨t, ht, rfl⟩
  exact markov_deviation_nb_sampleMean_pointwise hr hp0 hp1 hX hind ha ht

/-! ### Section 3: Real Kolmogorov Maximal Inequality & Lemma 3.1 (`lem:kolmogorov_indep`) -/

private def toEuclOne : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma iIndepFun_extend_fin {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Zero E] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Z : Fin n → Ω → E} (hind : iIndepFun Z P) :
    iIndepFun (fun k ω ↦ if h : k < n then Z ⟨k, h⟩ ω else 0) P := by
  classical
  let Z' : ℕ → Ω → E := fun k ω ↦ if h : k < n then Z ⟨k, h⟩ ω else 0
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases h_empty : ∃ k ∈ S, ¬ k < n ∧ (0 : E) ∉ sets k
  · obtain ⟨k₀, hk₀S, hk₀_nlt, hk₀_nmem⟩ := h_empty
    have hpre : Z' k₀ ⁻¹' sets k₀ = ∅ := by
      ext ω
      simp [Z', hk₀_nlt, hk₀_nmem]
    have hinter : (⋂ k ∈ S, Z' k ⁻¹' sets k) = ∅ :=
      Set.eq_empty_of_subset_empty (Set.biInter_subset_of_mem hk₀S |>.trans hpre.subset)
    have hP0 : P (Z' k₀ ⁻¹' sets k₀) = 0 := by rw [hpre, measure_empty]
    rw [hinter, measure_empty, Finset.prod_eq_zero hk₀S hP0]
  · push Not at h_empty
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ S
    have h_univ : ∀ k ∈ S, ¬ k < n → Z' k ⁻¹' sets k = Set.univ := fun k hkS hk_nlt ↦ by
      ext ω
      simp [Z', hk_nlt, h_empty k hkS (Nat.not_lt.mp hk_nlt)]
    have hinter : (⋂ k ∈ S, Z' k ⁻¹' sets k) = ⋂ i ∈ T, Z i ⁻¹' sets (i : ℕ) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, T, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h i hiS
        have := h (i : ℕ) hiS
        simpa [Z', i.isLt] using this
      · intro h k hkS
        by_cases hkn : k < n
        · simpa [Z', hkn] using h ⟨k, hkn⟩ hkS
        · simp [Z', hkn, h_empty k hkS (Nat.not_lt.mp hkn)]
    have hprod : ∏ k ∈ S, P (Z' k ⁻¹' sets k) = ∏ i ∈ T, P (Z i ⁻¹' sets (i : ℕ)) := by
      have hS_split : ∏ k ∈ S, P (Z' k ⁻¹' sets k) =
          ∏ k ∈ S.filter (· < n), P (Z' k ⁻¹' sets k) := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ S) fun k hkS hk_nf ↦ ?_
        have hkn : ¬ k < n := fun hlt ↦ hk_nf (Finset.mem_filter.mpr ⟨hkS, hlt⟩)
        simp [h_univ k hkS hkn]
      rw [hS_split]
      symm
      refine Finset.prod_bij (fun (i : Fin n) _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).1⟩, rfl⟩)
        fun i _ ↦ ?_
      congr 2; ext ω; simp [Z', i.isLt]
    rw [hinter, hprod]
    exact hind.measure_inter_preimage_eq_mul T
      (sets := fun i : Fin n ↦ sets (i : ℕ))
      fun i hi ↦ hsets (i : ℕ) (Finset.mem_filter.mp hi).2

/-- Real Kolmogorov maximal inequality on a finite index type `Fin n`: for mutually independent,
zero-mean, `L²` real random variables `Y_0, ..., Y_{n - 1}` and any `lam > 0`,
`P(|S_k| ≥ lam for some k) ≤ lam⁻² * ∑ i, Var(Y_i)`. -/
theorem kolmogorov_maximal_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hind : iIndepFun Y P) (hLp : ∀ i, MemLp (Y i) 2 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | ∃ k : Fin n, lam ≤ |∑ i ∈ Finset.Iic k, Y i ω|} ≤
      lam⁻¹ ^ 2 * ∑ i : Fin n, variance (Y i) P := by
  let E_Y : Fin n → Ω → EuclideanSpace ℝ (Fin 1) := fun i ω ↦ toEuclOne (Y i ω)
  have hind_E : iIndepFun E_Y P :=
    hind.comp (fun _ ↦ toEuclOne) (fun _ ↦ toEuclOne.continuous.measurable)
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ if h : k < n then E_Y ⟨k, h⟩ ω else 0
  have hind_Z : iIndepFun Z P := iIndepFun_extend_fin hind_E
  have hLp_Z : ∀ k, MemLp (Z k) 2 P := fun k ↦ by
    by_cases hkn : k < n
    · have hEq : Z k = toEuclOne.toContinuousLinearMap ∘ Y ⟨k, hkn⟩ := by
        ext ω; simp [Z, hkn, E_Y]
      rw [hEq]
      exact toEuclOne.toContinuousLinearMap.comp_memLp' (hLp ⟨k, hkn⟩)
    · have hEq : Z k = 0 := by ext ω; simp [Z, hkn]
      rw [hEq]
      exact MemLp.zero
  have hmean_Z : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
    by_cases hkn : k < n
    · have hEq : Z k = fun ω ↦ toEuclOne (Y ⟨k, hkn⟩ ω) := by
        ext ω; simp [Z, hkn, E_Y]
      rw [hEq, toEuclOne.integral_comp_comm, hmean ⟨k, hkn⟩, map_zero]
    · have hEq : Z k = 0 := by ext ω; simp [Z, hkn]
      simp [hEq]
  have hsum_eq : ∀ (k : Fin n) (ω : Ω),
      ∑ i ∈ Finset.range (k.1 + 1), Z i ω = toEuclOne (∑ i ∈ Finset.Iic k, Y i ω) := by
    intro k ω
    rw [map_sum]
    symm
    refine Finset.sum_bij (fun (i : Fin n) _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) k.isLt⟩,
        Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))),
        rfl⟩)
      fun i hi ↦ ?_
    simp [Z, i.isLt, E_Y]
  have hnorm_sum : ∀ (k : Fin n) (ω : Ω),
      ‖∑ i ∈ Finset.range (k.1 + 1), Z i ω‖ = |∑ i ∈ Finset.Iic k, Y i ω| := by
    intro k ω
    rw [hsum_eq k ω, toEuclOne.norm_map, Real.norm_eq_abs]
  have hset : {ω | ∃ k : Fin n, lam ≤ |∑ i ∈ Finset.Iic k, Y i ω|} =
      {ω | ∃ k ≤ n, lam ≤ ‖∑ i ∈ Finset.range k, Z i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k.1 + 1, k.isLt, by rwa [hnorm_sum k ω]⟩
    · rintro ⟨k, hkn, hk⟩
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        subst hk0
        simp only [Finset.range_zero, Finset.sum_empty, norm_zero] at hk
        linarith
      let k' : Fin n := ⟨k - 1, by omega⟩
      have hkeq : k'.1 + 1 = k := by simp [k']; omega
      refine ⟨k', ?_⟩
      rwa [← hnorm_sum k' ω, hkeq]
  have hrhs : ∑ k ∈ Finset.range n, ∫ ω, ‖Z k ω‖ ^ 2 ∂P =
      ∑ i : Fin n, variance (Y i) P := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm_sq : (fun ω ↦ ‖Z i.1 ω‖ ^ 2) = fun ω ↦ (Y i ω) ^ 2 := by
      ext ω
      simp [Z, i.isLt, E_Y, toEuclOne.norm_map]
    rw [hnorm_sq, variance_of_integral_eq_zero (hLp i).aemeasurable (hmean i)]
  rw [hset, ← hrhs]
  exact measureReal_exists_le_norm_sum_range_le hind_Z hLp_Z hmean_Z n hlam

/-- Kolmogorov maximal inequality (`lem:kolmogorov_indep`) for independent heterogeneous
Negative Binomial random variables centered at `nbMean (r i) (p i)`. -/
theorem kolmogorov_nb_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℕ} {r p : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (hX : ∀ i, HasLaw (X i) (negativeBinomialMeasure (r i) (p i)) P)
    (hind : iIndepFun X P) {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | lam ≤ maxAbsPartialSum X (fun i ↦ nbMean (r i) (p i)) ω} ≤
      (1 / lam ^ 2) * ∑ i : Fin n, nbVariance (r i) (p i) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ (X i ω : ℝ) - nbMean (r i) (p i)
  have hindY : iIndepFun Y P :=
    hind.comp (fun i (k : ℕ) ↦ (k : ℝ) - nbMean (r i) (p i))
      (fun _ ↦ measurable_from_nat.sub measurable_const)
  have hLpX : ∀ i, MemLp (fun ω ↦ (X i ω : ℝ)) 2 P := fun i ↦
    nb_memLp_two (hX i) (hr i) (hp0 i) (hp1 i)
  have hLpY : ∀ i, MemLp (Y i) 2 P := fun i ↦ (hLpX i).sub (memLp_const _)
  have hmeanY : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    rw [integral_sub ((hLpX i).integrable one_le_two) (integrable_const _),
      nb_expectation_eq (hX i) (hr i) (hp0 i) (hp1 i), integral_const]
    simp
  have hvarY : ∀ i, variance (Y i) P = nbVariance (r i) (p i) := fun i ↦ by
    have hshift : Y i = fun ω ↦ (X i ω : ℝ) + (-nbMean (r i) (p i)) := by
      ext ω; simp [Y, sub_eq_add_neg]
    rw [hshift, variance_add_const (hLpX i).aestronglyMeasurable,
      nb_variance_eq (hX i) (hr i) (hp0 i) (hp1 i)]
  have hset : {ω | lam ≤ maxAbsPartialSum X (fun i ↦ nbMean (r i) (p i)) ω} =
      {ω | ∃ k : Fin n, lam ≤ |∑ i ∈ Finset.Iic k, Y i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, le_maxAbsPartialSum_iff, centeredPartialSum_apply, Y]
  rw [hset, one_div, ← inv_pow]
  simpa only [hvarY] using kolmogorov_maximal_real hindY hLpY hmeanY hlam

/-- Kolmogorov maximal inequality (`lem:kolmogorov_indep`) centered directly at the Bochner
expectations `∫ ω', (X i ω' : ℝ) ∂P`. -/
theorem kolmogorov_nb_indep_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℕ} {r p : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (hX : ∀ i, HasLaw (X i) (negativeBinomialMeasure (r i) (p i)) P)
    (hind : iIndepFun X P) {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | lam ≤ maxAbsPartialSum X (fun i ↦ ∫ ω', (X i ω' : ℝ) ∂P) ω} ≤
      (1 / lam ^ 2) * ∑ i : Fin n, nbVariance (r i) (p i) := by
  have hE : (fun i ↦ ∫ ω', (X i ω' : ℝ) ∂P) = fun i ↦ nbMean (r i) (p i) :=
    funext fun i ↦ nb_expectation_eq (hX i) (hr i) (hp0 i) (hp1 i)
  rw [hE]
  exact kolmogorov_nb_indep hr hp0 hp1 hX hind hlam

/-! ### Section 4: Corollary 3.2 (`cor:kolmogorov_tweedie`) -/

/-- Tweedie-NB2 control limit `λ_α = √(V_n / α)` (`cor:kolmogorov_tweedie`) guarantees
exceedance probability at most `α` in the `(r, p)` parameterization for any `0 < α`. -/
theorem kolmogorov_tweedie_control_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℕ} {r p : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (hX : ∀ i, HasLaw (X i) (negativeBinomialMeasure (r i) (p i)) P)
    (hind : iIndepFun X P) {alpha : ℝ} (hα0 : 0 < alpha) :
    P.real {ω | tweedieControlLimit
        (tweedieVariance (fun i ↦ nbMean (r i) (p i)) (fun i ↦ tweedieDispersion (r i)))
        alpha ≤ maxAbsPartialSum X (fun i ↦ nbMean (r i) (p i)) ω} ≤ alpha := by
  let μ : Fin n → ℝ := fun i ↦ nbMean (r i) (p i)
  let κ : Fin n → ℝ := fun i ↦ tweedieDispersion (r i)
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ nbMean_pos (hr i) (hp0 i) (hp1 i)
  have hκ_pos : ∀ i, 0 < κ i := fun i ↦ by
    rw [show κ i = (r i)⁻¹ from tweedieDispersion_def (r i)]
    exact inv_pos.mpr (hr i)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hV_pos : 0 < tweedieVariance μ κ := tweedieVariance_pos hn_pos hμ_pos hκ_pos
  have hlam_pos : 0 < tweedieControlLimit (tweedieVariance μ κ) alpha :=
    tweedieControlLimit_pos hV_pos hα0
  have hbound := kolmogorov_nb_indep (fun i ↦ (hr i).le) hp0 (fun i ↦ (hp1 i).le) hX hind hlam_pos
  have hV_eq : ∑ i : Fin n, nbVariance (r i) (p i) = tweedieVariance μ κ := by
    rw [tweedieVariance_def]
    exact Finset.sum_congr rfl fun i _ ↦ nb_tweedie_variance_eq (hr i).ne' (hp0 i).ne'
  have hlam_sq : tweedieControlLimit (tweedieVariance μ κ) alpha ^ 2 =
      tweedieVariance μ κ / alpha := by
    rw [tweedieControlLimit_def, Real.sq_sqrt (div_pos hV_pos hα0).le]
  refine hbound.trans_eq ?_
  rw [hV_eq, hlam_sq]
  field_simp [hV_pos.ne', hα0.ne']

/-- Tweedie-NB2 control limit (`cor:kolmogorov_tweedie`) parameterized directly by NB2 means `μ`
and Tweedie dispersions `κ` for any `0 < α`. -/
theorem kolmogorov_tweedie_control_limit_nb2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℕ} {μ κ : Fin n → ℝ}
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i)
    (hX : ∀ i, HasLaw (X i) (negativeBinomialMeasure (κ i)⁻¹ (1 / (1 + κ i * μ i))) P)
    (hind : iIndepFun X P) {alpha : ℝ} (hα0 : 0 < alpha) :
    P.real {ω | tweedieControlLimit (tweedieVariance μ κ) alpha ≤
        maxAbsPartialSum X μ ω} ≤ alpha := by
  let r : Fin n → ℝ := fun i ↦ (κ i)⁻¹
  let p : Fin n → ℝ := fun i ↦ (1 + κ i * μ i)⁻¹
  have hr : ∀ i, 0 < r i := fun i ↦ (nb_param_pos_of_tweedie (hμ i) (hκ i)).1
  have hp0 : ∀ i, 0 < p i := fun i ↦ (nb_param_pos_of_tweedie (hμ i) (hκ i)).2.1
  have hp1 : ∀ i, p i < 1 := fun i ↦ (nb_param_pos_of_tweedie (hμ i) (hκ i)).2.2
  have hX' : ∀ i, HasLaw (X i) (negativeBinomialMeasure (r i) (p i)) P := fun i ↦ by
    simpa only [one_div] using hX i
  have hμ_eq : (fun i ↦ nbMean (r i) (p i)) = μ :=
    funext fun i ↦ nb_param_of_tweedie_mean_eq (hμ i) (hκ i)
  have hκ_eq : (fun i ↦ tweedieDispersion (r i)) = κ :=
    funext fun i ↦ by rw [tweedieDispersion_def]; exact inv_inv (κ i)
  have hres := kolmogorov_tweedie_control_limit hr hp0 hp1 hX' hind hα0
  rwa [hμ_eq, hκ_eq] at hres

end Papers.arxiv_2602_18184
