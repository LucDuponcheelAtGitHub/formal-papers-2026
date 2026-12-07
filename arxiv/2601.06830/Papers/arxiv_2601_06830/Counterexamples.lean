module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Esteban G. Tabak, "Constrained
   Density Estimation via Optimal Transport", arXiv:2601.06830 (v2),
   https://arxiv.org/abs/2601.06830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06830.Formulation
public import Papers.arxiv_2601_06830.IndicatorAndGeometry
public import Papers.arxiv_2601_06830.SingleRelu
public import Papers.arxiv_2601_06830.MultiRelu
public import Papers.arxiv_2601_06830.AlgorithmAndFinance
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Support
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counterexamples to Unrepaired Statements

This module provides compiling Lean 4 counterexamples on genuine canonical carriers (satisfying all
standing and local assumptions of `arXiv:2601.06830v2`, `Paper_Yinan.tex`) for the mathematical
discrepancies identified in the source text, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06830.swapped_marginal_coupling_infeasible`: marginal swap in Definition 2.
* `Papers.arxiv_2601_06830.monge_minimizer_non_monotone_with_atoms`: non-monotone constrained
  Monge minimizer when the prior has atoms.
* `Papers.arxiv_2601_06830.kl_reversed_order_indicator_top`,
  `Papers.arxiv_2601_06830.kl_reversed_order_relu_suboptimal`,
  `Papers.arxiv_2601_06830.multiRelu_kl_truncated_sum_ne`: reversed KL argument order and
  truncated multi-ReLU KL exponent sum.
* `Papers.arxiv_2601_06830.singleRelu_downward_stepShift_counterexample`,
  `Papers.arxiv_2601_06830.claim3_zero_shift_below_false_of_gt`,
  `Papers.arxiv_2601_06830.singleRelu_discrete_upward_counterexample`,
  `Papers.arxiv_2601_06830.singleRelu_discrete_downward_counterexample`: downward single-ReLU
  two-piece shift failure, Claim 3 zero-shift failure when `x_* > ω`, and discrete-prior remark
  counterexamples.
* `Papers.arxiv_2601_06830.multiRelu_deltaF_tilde_formula_mismatch`,
  `Papers.arxiv_2601_06830.multiRelu_backwardDP_infeasible`,
  `Papers.arxiv_2601_06830.multiRelu_backwardDP_suboptimal`,
  `Papers.arxiv_2601_06830.multiRelu_backwardDP_suboptimal_step1_selects_cand2`: multi-ReLU
  `Δ f̃_k` mismatch, infeasibility / strict suboptimality of the backward dynamic programming
  reduction, and Step 1 selection of Candidate 2.
* `Papers.arxiv_2601_06830.armijo_plus_sign_increases`: strictly increasing step permitted by
  the `+` sign typo in the Armijo condition.

## Source correspondence

* `Paper_Yinan.tex` (`arXiv:2601.06830v2`):
  1. Definition 2 marginal swap (lines 183, 194): `swapped_marginal_coupling_infeasible`.
  2. Lemma 1 (`lemma:monotone_map`, lines 209–216) without atomlessness:
     `monge_minimizer_non_monotone_with_atoms`.
  3. Eq. (6) (`opt:KL_multiple_constraint`, line 222) and eq. (15) (`sol:lambda_k`, line 391):
     `kl_reversed_order_indicator_top`, `kl_reversed_order_relu_suboptimal`,
     `multiRelu_kl_truncated_sum_ne`.
  4. Proposition 2 (`prop: relu_single_constraint`, lines 850–883), Appendix B Claim 3
     (`sol:relu_no_shift`, lines 923–933), and Remark 2 (lines 1079–1088):
     `singleRelu_downward_stepShift_counterexample`, `claim3_zero_shift_below_false_of_gt`,
     `singleRelu_discrete_upward_counterexample`, `singleRelu_discrete_downward_counterexample`.
  5. Proposition 3 (`prop:relu_K`, lines 397–449, 1092–1482):
     `multiRelu_deltaF_tilde_formula_mismatch`, `multiRelu_backwardDP_infeasible`,
     `multiRelu_backwardDP_suboptimal`, `multiRelu_backwardDP_suboptimal_step1_selects_cand2`.
  6. Armijo condition (`alg:step_size_test`, line 562): `armijo_plus_sign_increases`.

## Formalization Notes

* Every theorem in this file witnesses one of the six discrepancies listed above on genuine
  canonical carriers; see `README.md#formalization-notes` for full explanations and pointer
  to the repaired theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_06830

open MeasureTheory ProbabilityTheory Set InformationTheory Filter
open scoped ENNReal NNReal BigOperators Interval

/-! ### Helper lemmas for discrete Dirac sums and uniform measures on intervals -/

section Helpers

private lemma isProbabilityMeasure_twoDirac {a b c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hsum : c₀ + c₁ = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal c₀ • Measure.dirac a + ENNReal.ofReal c₁ • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hc₀ hc₁, hsum, ENNReal.ofReal_one]

private lemma integrable_twoDirac {a b c₀ c₁ : ℝ} (g : ℝ → ℝ) :
    Integrable g (ENNReal.ofReal c₀ • Measure.dirac a + ENNReal.ofReal c₁ • Measure.dirac b) :=
  integrable_add_measure.mpr
    ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top⟩

private lemma integral_twoDirac {a b c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (g : ℝ → ℝ) :
    ∫ x, g x ∂(ENNReal.ofReal c₀ • Measure.dirac a + ENNReal.ofReal c₁ • Measure.dirac b) =
      c₀ * g a + c₁ * g b := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hc₀, ENNReal.toReal_ofReal hc₁]

private lemma setIntegral_Ioi_twoDirac {a b c₀ c₁ xStar : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (g : ℝ → ℝ) :
    ∫ x in Ioi xStar, g x
        ∂(ENNReal.ofReal c₀ • Measure.dirac a + ENNReal.ofReal c₁ • Measure.dirac b) =
      (if xStar < a then c₀ * g a else 0) + (if xStar < b then c₁ * g b else 0) := by
  rw [← integral_indicator measurableSet_Ioi, integral_twoDirac hc₀ hc₁]
  congr 1 <;> [by_cases h : xStar < a; by_cases h : xStar < b] <;> simp [h]

private lemma integrable_threeDirac (a₀ a₁ a₂ : ℝ) (w₀ w₁ w₂ : ℝ≥0∞)
    (hw₀ : w₀ ≠ ⊤) (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤) (g : ℝ → ℝ) :
    Integrable g (w₀ • Measure.dirac a₀ + w₁ • Measure.dirac a₁ + w₂ • Measure.dirac a₂) :=
  integrable_add_measure.mpr ⟨integrable_add_measure.mpr
    ⟨(integrable_dirac (by simp)).smul_measure hw₀, (integrable_dirac (by simp)).smul_measure hw₁⟩,
    (integrable_dirac (by simp)).smul_measure hw₂⟩

private lemma integral_threeDirac (a₀ a₁ a₂ : ℝ) (w₀ w₁ w₂ : ℝ≥0∞)
    (hw₀ : w₀ ≠ ⊤) (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤) (g : ℝ → ℝ) :
    ∫ x, g x ∂(w₀ • Measure.dirac a₀ + w₁ • Measure.dirac a₁ + w₂ • Measure.dirac a₂) =
      w₀.toReal * g a₀ + w₁.toReal * g a₁ + w₂.toReal * g a₂ := by
  have h0 := (integrable_dirac (a := a₀) (f := g) (by simp)).smul_measure (c := w₀) hw₀
  have h1 := (integrable_dirac (a := a₁) (f := g) (by simp)).smul_measure (c := w₁) hw₁
  have h2 := (integrable_dirac (a := a₂) (f := g) (by simp)).smul_measure (c := w₂) hw₂
  rw [integral_add_measure (integrable_add_measure.mpr ⟨h0, h1⟩) h2, integral_add_measure h0 h1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, integral_dirac, integral_dirac, integral_dirac]

private lemma isProbabilityMeasure_smul_volume_Icc {a b c : ℝ} (hab : a ≤ b)
    (hc : c * (b - a) = 1) :
    IsProbabilityMeasure (ENNReal.ofReal c • volume.restrict (Set.Icc a b)) := by
  refine ⟨?_⟩
  have hc0 : 0 ≤ c := by nlinarith [sub_nonneg.mpr hab]
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    ← ENNReal.ofReal_mul hc0, hc, ENNReal.ofReal_one]

private lemma ae_smul_volume_Icc {a b c : ℝ} {p : ℝ → Prop} (hp : ∀ x ∈ Set.Icc a b, p x) :
    ∀ᵐ x ∂(ENNReal.ofReal c • volume.restrict (Set.Icc a b)), p x := by
  rw [ae_iff, smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ (measure_mono_null (s := {x | ¬p x}) (t := (Set.Icc a b)ᶜ)
    (fun x hx hmem ↦ hx (hp x hmem)) ?_)
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

private lemma real_Ici_smul_volume_Icc {a b c x : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hx : x ≤ b) :
    (ENNReal.ofReal c • volume.restrict (Set.Icc a b)).real (Ici x) = c * (b - max a x) := by
  have hinter : Ici x ∩ Icc a b = Icc (max a x) b := by
    ext y; simp only [mem_inter_iff, mem_Ici, mem_Icc, max_le_iff]; tauto
  rw [Measure.real, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ici,
    hinter, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le hab hx))]

private lemma integral_smul_volume_Icc {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (g : ℝ → ℝ) :
    ∫ x, g x ∂(ENNReal.ofReal c • volume.restrict (Set.Icc a b)) = c * ∫ x in a..b, g x := by
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le hab]

private lemma setIntegral_Ici_smul_volume_Icc {a b c u : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (hub : u ≤ b) (g : ℝ → ℝ) :
    ∫ x in Ici u, g x ∂(ENNReal.ofReal c • volume.restrict (Set.Icc a b)) =
      c * ∫ x in max a u..b, g x := by
  have hinter : Icc a b ∩ Ici u = Icc (max a u) b := by
    ext y; simp only [mem_inter_iff, mem_Ici, mem_Icc, max_le_iff]; tauto
  rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc,
    Measure.restrict_restrict measurableSet_Ici, inter_comm, hinter,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le (max_le hab hub)]

private lemma integrable_of_continuousOn_Icc {a b c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    Integrable g (ENNReal.ofReal c • volume.restrict (Set.Icc a b)) :=
  hg.integrableOn_Icc.integrable.smul_measure ENNReal.ofReal_ne_top

private lemma integral_affine_interval (a b m d : ℝ) :
    ∫ x in a..b, (m * x + d) = (m * b ^ 2 / 2 + d * b) - (m * a ^ 2 / 2 + d * a) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ m * t ^ 2 / 2 + d * t) (m * x + d) x :=
    fun x _ ↦ ((((hasDerivAt_pow 2 x).const_mul m).div_const 2).add
      ((hasDerivAt_id x).const_mul d)).congr_deriv (by simp; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul continuous_id).add continuous_const :
      Continuous fun x ↦ m * x + d).intervalIntegrable _ _)

private lemma intervalIntegral_eq_of_ae {a b : ℝ} (hab : a ≤ b) (g f : ℝ → ℝ)
    (hf : Continuous f) (hae : ∀ x ∈ Ioo a b, g x = f x) :
    IntervalIntegrable g volume a b ∧ ∫ x in a..b, g x = ∫ x in a..b, f x := by
  have h : g =ᵐ[volume.restrict (Ι a b)] f := by
    rw [uIoc_of_le hab]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with x hx hb
    exact hae x ⟨hx.1, lt_of_le_of_ne hx.2 hb⟩
  exact ⟨(hf.intervalIntegrable a b).congr_ae h.symm,
    intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict h)⟩

private lemma integral_split3 {a b c d : ℝ} {g : ℝ → ℝ}
    (h1 : IntervalIntegrable g volume a b) (h2 : IntervalIntegrable g volume b c)
    (h3 : IntervalIntegrable g volume c d) :
    ∫ x in a..d, g x = (∫ x in a..b, g x) + (∫ x in b..c, g x) + ∫ x in c..d, g x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma hasFiniteMoment_two_smul_volume_Icc {a b c : ℝ} :
    TauCeti.HasFiniteMoment 2 (ENNReal.ofReal c • volume.restrict (Set.Icc a b)) := by
  let ρ := ENNReal.ofReal c • volume.restrict (Set.Icc a b)
  have _ : IsFiniteMeasure ρ := ⟨by
    simp only [ρ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc a b) ?_
  rw [ae_iff]; change ρ (Set.Icc a b)ᶜ = 0
  simp [ρ, Measure.restrict_apply measurableSet_Icc.compl]

end Helpers

/-! ### 1. Definition 2 marginal swap (lines 183, 194) -/

section MarginalSwap

/-- Swapping the marginals of a coupling makes a consistent expectation-constrained optimal
transport problem infeasible at the constraint marginal, whereas the standard coupling orientation
satisfies both marginals and the expectation constraint. -/
theorem swapped_marginal_coupling_infeasible :
    let ρ : Measure ℝ := Measure.dirac 0
    let f : Fin 1 → ℝ → ℝ := fun _ y ↦ y
    let fBar : Fin 1 → ℝ := fun _ ↦ 1
    IsConsistentConstraints f fBar ∧
      (∀ π : Measure (ℝ × ℝ), π.snd = ρ → ∫ y, f 0 y ∂π.snd ≠ fBar 0) ∧
      (TauCeti.IsCoupling (ρ.prod (Measure.dirac 1)) ρ (Measure.dirac 1) ∧
        ExpectationConstrained f fBar (ρ.prod (Measure.dirac 1)).snd ∧
        ∫ y, f 0 y ∂(ρ.prod (Measure.dirac 1)).snd = fBar 0) := by
  intro ρ f fBar
  have h1 : ExpectationConstrained f fBar (Measure.dirac 1) :=
    ⟨inferInstance, fun _ ↦ integrable_dirac (by simp), fun _ ↦ by simp [f, fBar]⟩
  refine ⟨isConsistentConstraints_iff.mpr ⟨Measure.dirac 1, h1⟩,
    fun π hπ ↦ by rw [hπ]; simp [ρ, f, fBar], ⟨Measure.fst_prod, Measure.snd_prod⟩,
    by rwa [Measure.snd_prod], by rw [Measure.snd_prod]; simp [f, fBar]⟩

end MarginalSwap

/-! ### 2. Lemma 1 without `NullSingletonClass` (`lemma:monotone_map`, lines 209–216) -/

section MonotonicityAtoms

/-- Without the atomless hypothesis on the prior measure, a finite-cost constrained Monge
minimizer on the real line need not be monotone almost everywhere. -/
theorem monge_minimizer_non_monotone_with_atoms :
    let ρ : Measure ℝ :=
      ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 1
    let f : Fin 2 → ℝ → ℝ := fun k y ↦
      if k = 0 then (if y = 10 then 1 else 0) else (if y = 0 then 1 else 0)
    let fBar : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let T : ℝ → ℝ := fun x ↦ if x = 0 then 10 else 0
    IsProbabilityMeasure ρ ∧
      IsConstrainedMongeMinimizer halfSqCost ρ f fBar T ∧
      IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ f fBar T ∧
      TauCeti.transportMapCost halfSqCost ρ T ≠ ⊤ ∧
      TauCeti.transportMapCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ T ≠ ⊤ ∧
      ¬ ∃ S : Set ℝ, MeasurableSet S ∧ ρ Sᶜ = 0 ∧ MonotoneOn T S := by
  intro ρ f fBar T
  have hprob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_twoDirac (by norm_num) (by norm_num) (by norm_num)
  have hf : ∀ k : Fin 2, Measurable (f k) := fun k ↦ by
    fin_cases k <;> dsimp only [f]
    · simp only [Fin.zero_eta, ↓reduceIte]
      exact Measurable.ite (measurableSet_singleton (10 : ℝ)) measurable_const measurable_const
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const
  have hT_meas : Measurable T :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have huniq : ∀ U : ℝ → ℝ, AEMeasurable U ρ →
      ExpectationConstrained f fBar (ρ.map U) → U =ᵐ[ρ] T := by
    intro U hU hUfeas
    have hmap := (expectationConstrained_map_iff hU hf).mp hUfeas
    have h0eq := (hmap 0).2; have h1eq := (hmap 1).2
    rw [integral_twoDirac (by norm_num) (by norm_num)] at h0eq h1eq
    simp only [f, fBar, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      one_ne_zero, ↓reduceIte] at h0eq h1eq
    have hU0 : U 0 = 10 := by
      by_cases ha : U 0 = 10 <;> by_cases hb : U 1 = 10 <;> simp [ha, hb] at h0eq <;>
        norm_num at h0eq; exact ha
    have hU1 : U 1 = 0 := by
      have h0ne : U 0 ≠ 0 := by rw [hU0]; norm_num
      by_cases hb : U 1 = 0
      · exact hb
      · simp [h0ne, hb] at h1eq
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (s := {x | U x ≠ T x}) (t := ({(0 : ℝ), 1} : Set ℝ)ᶜ)
      (fun x hx hmem ↦ hmem.elim (fun h0 ↦ hx (by simp [h0, hU0, T]))
        (fun h1 ↦ hx (by rw [Set.mem_singleton_iff.mp h1, hU1]; norm_num [T]))) (by simp [ρ])
  have hTfeas : ExpectationConstrained f fBar (ρ.map T) := by
    rw [expectationConstrained_map_iff hT_meas.aemeasurable hf]
    refine fun k ↦ ⟨integrable_twoDirac _, ?_⟩
    rw [integral_twoDirac (by norm_num) (by norm_num)]
    fin_cases k <;> simp [f, fBar, T]
  have hfinSq : TauCeti.transportMapCost
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ T ≠ ⊤ := by
    rw [TauCeti.transportMapCost_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩ <;>
      · rw [edist_dist, ENNReal.rpow_two]; exact ENNReal.pow_ne_top (by simp)
  have hfinHalf : TauCeti.transportMapCost halfSqCost ρ T ≠ ⊤ := by
    rw [TauCeti.transportMapCost_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp only [halfSqCost_def]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  refine ⟨hprob, ⟨hT_meas.aemeasurable, hTfeas, fun U hU hUf ↦
      le_of_eq (TauCeti.transportMapCost_congr (huniq U hU hUf).symm _)⟩,
    ⟨hT_meas.aemeasurable, hTfeas, fun U hU hUf ↦
      le_of_eq (TauCeti.transportMapCost_congr (huniq U hU hUf).symm _)⟩,
    hfinHalf, hfinSq, ?_⟩
  rintro ⟨S, _, hSc, hmono⟩
  have hmem : ∀ x : ℝ, 0 < ρ {x} → x ∈ S := fun x hx ↦ by_contra fun h ↦
    absurd (hSc ▸ measure_mono (singleton_subset_iff.mpr h) : ρ {x} ≤ 0) hx.not_ge
  have hleT := hmono (hmem 0 (by simp [ρ])) (hmem 1 (by simp [ρ])) zero_le_one
  simp only [T, ↓reduceIte, one_ne_zero] at hleT; norm_num at hleT

end MonotonicityAtoms

/-! ### 3. KL argument order (eq. (6), line 222) and truncated sum (eq. (15), line 391) -/

section KlOrderAndTruncatedSum

/-- Reversing the KL divergence arguments to `KL(ρ ∥ μ)` makes every feasible measure for the
indicator constraint incur infinite divergence whenever `ρ` assigns positive mass outside the
interval, whereas `klDiv (klIndicatorMeasure ρ a b) ρ` is finite and minimized. -/
theorem kl_reversed_order_indicator_top :
    let ρ : Measure ℝ := ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Set.Icc 0 2)
    let μ : Measure ℝ := klIndicatorMeasure ρ 0 1
    IsProbabilityMeasure ρ ∧
      0 < ρ (Set.Icc 0 1) ∧
      IsKlMinimizer ρ (fun _ : Fin 1 ↦ indicatorOutside 0 1) (fun _ ↦ 0) μ ∧
      klDiv μ ρ < ⊤ ∧
      klDiv ρ μ = ⊤ ∧
      (∀ ν : Measure ℝ,
        ExpectationConstrained (fun _ : Fin 1 ↦ indicatorOutside 0 1) (fun _ ↦ 0) ν →
        klDiv ρ ν = ⊤) := by
  intro ρ μ
  have hprob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_smul_volume_Icc (by norm_num) (by norm_num)
  have hpos : 0 < ρ (Set.Icc 0 1) := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
      show Set.Icc (0 : ℝ) 1 ∩ Set.Icc 0 2 = Set.Icc 0 1 by ext x; simp; grind, Real.volume_Icc]
    norm_num
  have hmin := isKlMinimizer_klIndicatorMeasure hpos
  have hfin : klDiv μ ρ < ⊤ :=
    (klDiv_eq_add_klIndicatorMeasure hpos hmin.feasible).2 ▸ ENNReal.ofReal_lt_top
  have hrev : ∀ ν : Measure ℝ,
      ExpectationConstrained (fun _ : Fin 1 ↦ indicatorOutside 0 1) (fun _ ↦ 0) ν →
      klDiv ρ ν = ⊤ := fun ν hν ↦ by
    have hind : (fun _ : Fin 1 ↦ indicatorOutside 0 1) =
        fun _ : Fin 1 ↦ setIndicatorOutside (Set.Icc 0 1) := by
      ext _ s; exact congrFun (indicatorOutside_eq_setIndicatorOutside 0 1) s
    have hν0 : ν (Set.Icc 0 1)ᶜ = 0 :=
      (expectationConstrained_setIndicatorOutside_iff.mp (hind ▸ hν)).2
    have hsub : Set.Ioc (1 : ℝ) 2 ⊆ (Set.Icc 0 1)ᶜ := fun x hx hmem ↦ by linarith [hx.1, hmem.2]
    have hρpos : 0 < ρ (Set.Icc 0 1)ᶜ := by
      refine (measure_mono hsub).trans_lt' ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
        show Set.Ioc (1 : ℝ) 2 ∩ Set.Icc 0 2 = Set.Ioc 1 2 by ext x; simp; grind, Real.volume_Ioc]
      norm_num
    exact klDiv_of_not_ac fun hac ↦ absurd (hac hν0) hρpos.ne'
  exact ⟨hprob, hpos, hmin, hfin, hrev μ hmin.feasible, hrev⟩

private lemma klDiv_dirac3_exact {q₀ q₂ q₃ : ℝ} (hq₀ : 0 < q₀) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃)
    (hsum : q₀ + q₂ + q₃ = 1) :
    let ρ : Measure ℝ := (3 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 2 + Measure.dirac 3)
    let σ : Measure ℝ :=
      ENNReal.ofReal q₀ • Measure.dirac 0 + ENNReal.ofReal q₂ • Measure.dirac 2 +
        ENNReal.ofReal q₃ • Measure.dirac 3
    klDiv ρ σ = ENNReal.ofReal ((1 / 3 : ℝ) * Real.log (1 / (27 * q₀ * q₂ * q₃))) := by
  intro ρ σ
  have hprob_ρ : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, smul_apply, smul_eq_mul, add_apply, measure_univ]
    norm_num [ENNReal.inv_mul_cancel]⟩
  have hprob_σ : IsProbabilityMeasure σ := ⟨by
    simp only [σ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hq₀.le hq₂.le, ← ENNReal.ofReal_add (add_nonneg hq₀.le hq₂.le) hq₃.le,
      hsum, ENNReal.ofReal_one]⟩
  let d : ℝ → ℝ≥0∞ := fun x ↦
    if x = 0 then ENNReal.ofReal (1 / (3 * q₀))
    else if x = 2 then ENNReal.ofReal (1 / (3 * q₂))
    else if x = 3 then ENNReal.ofReal (1 / (3 * q₃)) else 0
  have hd_meas : Measurable d :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 2) measurable_const
        (Measurable.ite (measurableSet_singleton 3) measurable_const measurable_const))
  have hρ_wd : ρ = σ.withDensity d := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    simp only [σ, ρ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    have hmul : ∀ q : ℝ, 0 < q → ENNReal.ofReal q * ENNReal.ofReal (q⁻¹ * 3⁻¹) = (3 : ℝ≥0∞)⁻¹ :=
      fun q hq ↦ by
        rw [← ENNReal.ofReal_mul hq.le, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul,
          ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h2 : (2 : ℝ) ∈ s <;> by_cases h3 : (3 : ℝ) ∈ s <;>
      simp [h0, h2, h3, d, hmul q₀ hq₀, hmul q₂ hq₂, hmul q₃ hq₃, mul_add]
  have hac : ρ ≪ σ := hρ_wd ▸ withDensity_absolutelyContinuous σ d
  have hrn : ρ.rnDeriv σ =ᵐ[ρ] d := hac.ae_le (hρ_wd ▸ Measure.rnDeriv_withDensity σ hd_meas)
  have hllr : llr ρ σ =ᵐ[ρ] fun x ↦ Real.log (d x).toReal := by
    filter_upwards [hrn] with x hx; rw [llr, hx]
  have hρ_eq : ρ = (3 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (3 : ℝ≥0∞)⁻¹ • Measure.dirac 2 +
      (3 : ℝ≥0∞)⁻¹ • Measure.dirac 3 := by simp only [ρ, smul_add]
  have hint_ρ : Integrable (llr ρ σ) ρ :=
    (hρ_eq ▸ integrable_threeDirac 0 2 3 _ _ _ (by norm_num) (by norm_num) (by norm_num) _).congr
      hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint_ρ, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr, hρ_eq,
    integral_threeDirac 0 2 3 _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  have hd_val : ∀ x : ℝ, 0 < x → (ENNReal.ofReal (1 / (3 * x))).toReal = 1 / (3 * x) :=
    fun x hx ↦ ENNReal.toReal_ofReal (by positivity)
  simp only [d, ↓reduceIte, (by norm_num : (2 : ℝ) ≠ 0), (by norm_num : (3 : ℝ) ≠ 0),
    (by norm_num : (3 : ℝ) ≠ 2), hd_val _ hq₀, hd_val _ hq₂, hd_val _ hq₃,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [← mul_add, ← mul_add, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity), one_div]
  congr 3
  · norm_num
  · field_simp [hq₀.ne', hq₂.ne', hq₃.ne']; ring

/-- Even when `ρ ≪ μ` holds with finite `klDiv ρ μ`, the Gibbs exponential tilt minimizing
`klDiv · ρ` can fail to minimize `klDiv ρ ·`. -/
theorem kl_reversed_order_relu_suboptimal :
    let ρ : Measure ℝ :=
      (3 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 2 + Measure.dirac 3)
    let μ : Measure ℝ := ρ.tilted (fun x ↦ Real.log 2 * reluPayoff 1 x)
    let ν : Measure ℝ :=
      ENNReal.ofReal (41 / 280 : ℝ) • Measure.dirac 0 +
        ENNReal.ofReal (78 / 280 : ℝ) • Measure.dirac 2 +
        ENNReal.ofReal (161 / 280 : ℝ) • Measure.dirac 3
    IsProbabilityMeasure ρ ∧
      Integrable (fun x ↦ Real.exp (Real.log 2 * reluPayoff 1 x)) ρ ∧
      ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff 1) (fun _ ↦ 10 / 7) μ ∧
      IsKlMinimizer ρ (fun _ : Fin 1 ↦ reluPayoff 1) (fun _ ↦ 10 / 7) μ ∧
      ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff 1) (fun _ ↦ 10 / 7) ν ∧
      klDiv ρ ν < klDiv ρ μ ∧ klDiv ρ μ < ⊤ := by
  intro ρ μ ν
  have hρ_eq : ρ = (3 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (3 : ℝ≥0∞)⁻¹ • Measure.dirac 2 +
      (3 : ℝ≥0∞)⁻¹ • Measure.dirac 3 := by simp only [ρ, smul_add]
  have hprob_ρ : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, smul_apply, smul_eq_mul, add_apply, measure_univ]
    norm_num [ENNReal.inv_mul_cancel]⟩
  have hexp : Integrable (fun x ↦ Real.exp (Real.log 2 * reluPayoff 1 x)) ρ :=
    hρ_eq ▸ integrable_threeDirac 0 2 3 _ _ _ (by norm_num) (by norm_num) (by norm_num) _
  have hr0 : reluPayoff 1 0 = 0 := by rw [reluPayoff_def]; norm_num
  have hr2 : reluPayoff 1 2 = 1 := by rw [reluPayoff_def]; norm_num
  have hr3 : reluPayoff 1 3 = 2 := by rw [reluPayoff_def]; norm_num
  have hexp2 : Real.exp (Real.log 2 * 2) = 4 := by
    rw [Real.exp_mul, Real.exp_log two_pos]; norm_num
  have hZ : ∫ x, Real.exp (Real.log 2 * reluPayoff 1 x) ∂ρ = 7 / 3 := by
    rw [hρ_eq, integral_threeDirac 0 2 3 _ _ _ (by norm_num) (by norm_num) (by norm_num),
      hr0, hr2, hr3, mul_zero, mul_one, Real.exp_zero, Real.exp_log two_pos, hexp2]; norm_num
  have hμ_eq : μ = ENNReal.ofReal (1 / 7 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (2 / 7 : ℝ) • Measure.dirac 2 +
      ENNReal.ofReal (4 / 7 : ℝ) • Measure.dirac 3 := by
    ext s hs
    rw [tilted_apply' _ _ hs, ← lintegral_indicator hs]
    simp only [ρ, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
      add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, hZ]
    have hwt : ∀ x r : ℝ, Real.exp (Real.log 2 * reluPayoff 1 x) / (7 / 3) = 3 * r → 0 ≤ r →
        (3 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (Real.log 2 * reluPayoff 1 x) / (7 / 3)) =
          ENNReal.ofReal r := fun x r heq hr ↦ by
      rw [heq, show (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (3 : ℝ)⁻¹ by simp,
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have e0 := hwt 0 (1 / 7) (by rw [hr0, mul_zero, Real.exp_zero]; norm_num) (by norm_num)
    have e2 := hwt 2 (2 / 7) (by rw [hr2, mul_one, Real.exp_log two_pos]; norm_num) (by norm_num)
    have e3 := hwt 3 (4 / 7) (by rw [hr3, hexp2]; norm_num) (by norm_num)
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h2 : (2 : ℝ) ∈ s <;> by_cases h3 : (3 : ℝ) ∈ s <;>
      simp [h0, h2, h3, e0, e2, e3, mul_add]
  have hfeas3 : ∀ w₀ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₂ + w₃ = 1 →
      w₂ + 2 * w₃ = 10 / 7 → ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff 1) (fun _ ↦ 10 / 7)
        (ENNReal.ofReal w₀ • Measure.dirac 0 + ENNReal.ofReal w₂ • Measure.dirac 2 +
          ENNReal.ofReal w₃ • Measure.dirac 3) := fun w₀ w₂ w₃ hw₀ hw₂ hw₃ hsum hmean ↦ by
    rw [expectationConstrained_iff]
    refine ⟨⟨by
        simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add hw₀ hw₂,
          ← ENNReal.ofReal_add (add_nonneg hw₀ hw₂) hw₃, hsum, ENNReal.ofReal_one]⟩,
      fun _ ↦ ⟨integrable_threeDirac 0 2 3 _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top _, ?_⟩⟩
    rw [integral_threeDirac 0 2 3 _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, hr0, hr2, hr3, ENNReal.toReal_ofReal hw₀,
      ENNReal.toReal_ofReal hw₂, ENNReal.toReal_ofReal hw₃]; linarith
  have hμ_feas : ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff 1) (fun _ ↦ 10 / 7) μ :=
    hμ_eq ▸ hfeas3 (1 / 7) (2 / 7) (4 / 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hν_feas : ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff 1) (fun _ ↦ 10 / 7) ν :=
    hfeas3 (41 / 280) (78 / 280) (161 / 280) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hkl_μ : klDiv ρ μ = ENNReal.ofReal ((1 / 3 : ℝ) * Real.log (343 / 216)) := by
    rw [hμ_eq, klDiv_dirac3_exact (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    congr 2; norm_num
  have hkl_ν : klDiv ρ ν = ENNReal.ofReal ((1 / 3 : ℝ) * Real.log (21952000 / 13901706)) := by
    rw [klDiv_dirac3_exact (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    congr 2; norm_num
  have hlt : klDiv ρ ν < klDiv ρ μ := by
    rw [hkl_ν, hkl_μ, ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  exact ⟨hprob_ρ, hexp, hμ_feas, klSingleRelu_minimizer 1 (10 / 7) (Real.log 2) hexp hμ_feas,
    hν_feas, hlt, hkl_μ ▸ ENNReal.ofReal_lt_top⟩

/-- Truncating the dual potential sum in the multi-ReLU KL expectation formula at `i ≤ k`
underestimates the true expectation of `multiRelu ω k` under the exponential tilt when later
multipliers are positive. -/
theorem multiRelu_kl_truncated_sum_ne :
    let ω : Fin 2 → ℝ := ![0, 1]
    let lam : Fin 2 → ℝ := ![0, 1]
    let ρ : Measure ℝ := ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Set.Icc 0 2)
    IsProbabilityMeasure ρ ∧
      (∫ y in Ici (ω 0), Real.exp (lam 0 * (y - ω 0)) * (y - ω 0) ∂ρ) /
          (∫ y, Real.exp (lagrangianPot ω lam y) ∂ρ) <
        ∫ y, multiRelu ω 0 y ∂(ρ.tilted (lagrangianPot ω lam)) ∧
      ∫ y, multiRelu ω 0 y ∂(ρ.tilted (lagrangianPot ω lam)) ≠
        (∫ y in Ici (ω 0), Real.exp (lam 0 * (y - ω 0)) * (y - ω 0) ∂ρ) /
          (∫ y, Real.exp (lagrangianPot ω lam y) ∂ρ) := by
  intro ω lam ρ
  have hprob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_smul_volume_Icc (by norm_num) (by norm_num)
  have hexp : Integrable (fun y ↦ Real.exp (lagrangianPot ω lam y)) ρ :=
    integrable_of_continuousOn_Icc
      (Real.continuous_exp.comp (continuous_lagrangianPot ω lam)).continuousOn
  have hZpos : 0 < ∫ y, Real.exp (lagrangianPot ω lam y) ∂ρ := integral_exp_pos hexp
  have htilted : ∫ y, multiRelu ω 0 y ∂(ρ.tilted (lagrangianPot ω lam)) =
      (∫ y, Real.exp (lagrangianPot ω lam y) * multiRelu ω 0 y ∂ρ) /
        ∫ y, Real.exp (lagrangianPot ω lam y) ∂ρ := by
    rw [integral_tilted]; simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have hLHS_int :
      Integrable ((Ici (ω 0)).indicator fun y ↦ Real.exp (lam 0 * (y - ω 0)) * (y - ω 0)) ρ :=
    (integrable_of_continuousOn_Icc (by fun_prop)).indicator measurableSet_Ici
  have hRHS_int : Integrable (fun y ↦ Real.exp (lagrangianPot ω lam y) * multiRelu ω 0 y) ρ :=
    integrable_of_continuousOn_Icc ((Real.continuous_exp.comp (continuous_lagrangianPot ω lam)).mul
      (continuous_multiRelu ω 0)).continuousOn
  have hpot_eq : ∀ y : ℝ, lagrangianPot ω lam y = max (y - 1) 0 := fun y ↦ by
    simp [lagrangianPot_def, Fin.sum_univ_two, multiRelu_def, ω, lam]
  have hm0_eq : ∀ y : ℝ, multiRelu ω 0 y = max y 0 := fun y ↦ by simp [multiRelu_def, ω]
  have hnn : ∀ᵐ y ∂ρ, 0 ≤ Real.exp (lagrangianPot ω lam y) * multiRelu ω 0 y -
      (Ici (ω 0)).indicator (fun y ↦ Real.exp (lam 0 * (y - ω 0)) * (y - ω 0)) y :=
    ae_smul_volume_Icc fun y hy ↦ by
      have hle : 1 ≤ Real.exp (lagrangianPot ω lam y) :=
        Real.one_le_exp (by rw [hpot_eq]; exact le_max_right _ _)
      simp only [ω, lam, Matrix.cons_val_zero, sub_zero, zero_mul, Real.exp_zero, one_mul,
        indicator_of_mem (mem_Ici.mpr hy.1), hm0_eq, max_eq_left hy.1]
      nlinarith [hy.1]
  have hpos_sub : 0 < ∫ y in Ioo 1 2, (Real.exp (lagrangianPot ω lam y) * multiRelu ω 0 y -
      (Ici (ω 0)).indicator (fun y ↦ Real.exp (lam 0 * (y - ω 0)) * (y - ω 0)) y) ∂ρ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnn)
      (hRHS_int.sub hLHS_int).integrableOn]
    have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support (fun y ↦
        Real.exp (lagrangianPot ω lam y) * multiRelu ω 0 y -
          (Ici (ω 0)).indicator (fun y ↦ Real.exp (lam 0 * (y - ω 0)) * (y - ω 0)) y) ∩
        Ioo 1 2 := fun y hy ↦ ⟨by
      rw [Function.mem_support, ne_eq, sub_eq_zero]
      have hexp1 : 1 < Real.exp (lagrangianPot ω lam y) := by
        rw [hpot_eq, max_eq_left (sub_nonneg.mpr hy.1.le)]
        exact Real.one_lt_exp_iff.mpr (sub_pos.mpr hy.1)
      simp only [ω, lam, Matrix.cons_val_zero, sub_zero, zero_mul, Real.exp_zero, one_mul,
        indicator_of_mem (mem_Ici.mpr (by linarith [hy.1] : (0 : ℝ) ≤ y)), hm0_eq,
        max_eq_left (by linarith [hy.1] : (0 : ℝ) ≤ y)]
      nlinarith [hy.1], hy⟩
    refine (measure_mono hsub).trans_lt' ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo,
      show Ioo (1 : ℝ) 2 ∩ Icc 0 2 = Ioo 1 2 by ext x; simp; grind, Real.volume_Ioo]; norm_num
  have hdiff := hpos_sub.trans_le (setIntegral_le_integral (hRHS_int.sub hLHS_int) hnn)
  rw [integral_sub hRHS_int hLHS_int, integral_indicator measurableSet_Ici] at hdiff
  have hlt : (∫ y in Ici (ω 0), Real.exp (lam 0 * (y - ω 0)) * (y - ω 0) ∂ρ) /
        ∫ y, Real.exp (lagrangianPot ω lam y) ∂ρ <
      ∫ y, multiRelu ω 0 y ∂(ρ.tilted (lagrangianPot ω lam)) := by
    rw [htilted]; exact div_lt_div_of_pos_right (by linarith) hZpos
  exact ⟨hprob, hlt, hlt.ne'⟩

end KlOrderAndTruncatedSum

/-! ### 4. Single-ReLU downward 2-piece failure and discrete Remark 2 counterexamples -/

section SingleReluCounterexamples

private lemma hasFiniteMoment_two_gaussian : TauCeti.HasFiniteMoment 2 (gaussianReal 0 1) := by
  rw [TauCeti.hasFiniteMoment_def]
  exact ⟨0, (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
    aestronglyMeasurable_id (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).2
    (memLp_id_gaussianReal' 2 (by simp))⟩

private lemma measurable_stepShiftMap (xStar lam : ℝ) : Measurable (stepShiftMap xStar lam) := by
  rw [show stepShiftMap xStar lam = fun x ↦ if xStar ≤ x then x + lam else x from
    funext (stepShiftMap_def xStar lam)]
  exact Measurable.ite measurableSet_Ici (measurable_id.add_const lam) measurable_id

/-- In the downward single-ReLU regime on a standard Gaussian prior, Candidate 1 has a unique
solution `(xStar, lam)` with `lam < 0`, yet the two-piece map `stepShiftMap xStar lam` is neither
feasible nor monotone; moreover, at target expectation `0`, no Candidate 1 solution exists. -/
theorem singleRelu_downward_stepShift_counterexample :
    let ρ : Measure ℝ := gaussianReal 0 1
    let fBar : ℝ := priorReluExpectation ρ 0 / 2
    (0 < fBar ∧ fBar < priorReluExpectation ρ 0) ∧
      (∃! p : ℝ × ℝ, IsCandOneSol ρ 0 fBar p.1 p.2) ∧
      (∀ xStar lam : ℝ, IsCandOneSol ρ 0 fBar xStar lam →
        lam < 0 ∧
          fBar < ∫ y, reluPayoff 0 y ∂(ρ.map (stepShiftMap xStar lam)) ∧
          ¬ ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff 0) (fun _ ↦ fBar)
            (ρ.map (stepShiftMap xStar lam)) ∧
          ¬ Monotone (stepShiftMap xStar lam)) ∧
      (¬ ∃ xStar lam : ℝ, IsCandOneSol ρ 0 0 xStar lam) := by
  intro ρ fBar
  have hρ2 : TauCeti.HasFiniteMoment 2 ρ := hasFiniteMoment_two_gaussian
  have hsupp : ρ.support = Set.univ := by simp [ρ, TauCeti.Probability.support_gaussianReal]
  have hprior_pos : 0 < priorReluExpectation ρ 0 := by
    rw [priorReluExpectation_eq_integral]
    have hint := integrable_reluPayoff hρ2 0
    have hpos_sub : 0 < ∫ x in Ioo 0 1, reluPayoff 0 x ∂ρ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (.of_forall fun x ↦ reluPayoff_nonneg 0 x) hint.integrableOn]
      exact (measure_Ioo_pos_of_support_eq_univ hsupp zero_lt_one).trans_le (measure_mono
        fun x hx ↦ ⟨by rw [Function.mem_support, ne_eq, reluPayoff_def, sub_zero,
          max_eq_left hx.1.le]; exact hx.1.ne', hx⟩)
    exact hpos_sub.trans_le
      (setIntegral_le_integral hint (.of_forall fun x ↦ reluPayoff_nonneg 0 x))
  have hfBar_pos : 0 < fBar := half_pos hprior_pos
  have hfBar_lt : fBar < priorReluExpectation ρ 0 := half_lt_self hprior_pos
  refine ⟨⟨hfBar_pos, hfBar_lt⟩, existsUnique_candOneSol hρ2 hsupp hfBar_pos, ?_, ?_⟩
  · intro xStar lam hsol
    rw [isCandOneSol_def] at hsol; obtain ⟨hxStar, hcand⟩ := hsol
    have hlam_neg : lam < 0 := not_le.mp fun h ↦ by
      have hle := (strictMono_candOneVal hρ2 hsupp 0).monotone h
      rw [candOneVal_zero, hcand] at hle; linarith [hfBar_lt]
    have hxStar_pos : 0 < xStar := by linarith
    have hT_meas := measurable_stepShiftMap xStar lam
    have hint_cand : Integrable ((Ici xStar).indicator fun x ↦ x + lam) ρ :=
      ((hρ2.memLp_id.integrable (by norm_num)).add (integrable_const lam)).indicator
        measurableSet_Ici
    have hint_T : Integrable (fun x ↦ reluPayoff 0 (stepShiftMap xStar lam x)) ρ := by
      refine ((hρ2.memLp_id.integrable (by norm_num)).norm.add (integrable_const |lam|)).mono'
        ((measurable_reluPayoff 0).comp hT_meas).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (reluPayoff_nonneg 0 _), reluPayoff_def, sub_zero, stepShiftMap_def,
        Pi.add_apply, Real.norm_eq_abs]
      split_ifs
      · exact max_le ((le_abs_self _).trans (abs_add_le x lam))
          (add_nonneg (abs_nonneg x) (abs_nonneg lam))
      · exact max_le (le_add_of_le_of_nonneg (le_abs_self x) (abs_nonneg lam))
          (add_nonneg (abs_nonneg x) (abs_nonneg lam))
    have hnn : ∀ x : ℝ, 0 ≤ reluPayoff 0 (stepShiftMap xStar lam x) -
        (Ici xStar).indicator (fun x ↦ x + lam) x := fun x ↦ by
      by_cases hx : xStar ≤ x
      · simp [stepShiftMap_def, hx, reluPayoff_def, max_eq_left (by linarith : 0 ≤ x + lam)]
      · simp [stepShiftMap_def, hx, reluPayoff_nonneg]
    have hpos_sub : 0 < ∫ x in Ioo 0 xStar, (reluPayoff 0 (stepShiftMap xStar lam x) -
        (Ici xStar).indicator (fun x ↦ x + lam) x) ∂ρ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hnn)
        (hint_T.sub hint_cand).integrableOn]
      exact (measure_Ioo_pos_of_support_eq_univ hsupp hxStar_pos).trans_le (measure_mono
        fun x hx ↦ ⟨by rw [Function.mem_support, ne_eq, sub_eq_zero]; simp [stepShiftMap_def,
          not_le.mpr hx.2, reluPayoff_def, max_eq_left hx.1.le, hx.1.ne'], hx⟩)
    have hdiff :=
      hpos_sub.trans_le (setIntegral_le_integral (hint_T.sub hint_cand) (.of_forall hnn))
    have hexp_gt : fBar < ∫ y, reluPayoff 0 y ∂(ρ.map (stepShiftMap xStar lam)) := by
      rw [integral_map hT_meas.aemeasurable (measurable_reluPayoff 0).aestronglyMeasurable]
      rw [integral_sub hint_T hint_cand, integral_indicator measurableSet_Ici] at hdiff
      have hcand' : ∫ x in Ici xStar, (x + lam) ∂ρ = fBar := by
        simpa [candOneVal_def, hxStar, sub_zero] using hcand
      linarith
    have hnmono : ¬ Monotone (stepShiftMap xStar lam) := fun h ↦ by
      have hle := h (by linarith : xStar / 2 ≤ xStar)
      simp only [stepShiftMap_def, show ¬ xStar ≤ xStar / 2 by linarith, ↓reduceIte, le_rfl] at hle
      linarith
    exact ⟨hlam_neg, hexp_gt, fun h ↦ by linarith [h.integral_eq 0], hnmono⟩
  · rintro ⟨xStar, lam, hsol⟩
    rw [isCandOneSol_def] at hsol
    have heq0 : ∫ x in Ici (-lam), (x + lam) ∂ρ = 0 := by simpa [candOneVal_def] using hsol.2
    rw [← integral_indicator measurableSet_Ici] at heq0
    have hint : Integrable ((Ici (-lam)).indicator fun x ↦ x + lam) ρ :=
      ((hρ2.memLp_id.integrable (by norm_num)).add (integrable_const lam)).indicator
        measurableSet_Ici
    have hnn : ∀ x : ℝ, 0 ≤ (Ici (-lam)).indicator (fun x ↦ x + lam) x := fun x ↦ by
      rw [indicator_apply]; split_ifs with hx <;> [linarith [mem_Ici.mp hx]; exact le_rfl]
    have hpos_int : 0 < ∫ x in Ioo (-lam + 1) (-lam + 2),
        (Ici (-lam)).indicator (fun x ↦ x + lam) x ∂ρ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hnn) hint.integrableOn]
      exact (measure_Ioo_pos_of_support_eq_univ hsupp (by linarith)).trans_le (measure_mono
        fun x hx ↦ ⟨by
          rw [Function.mem_support, indicator_of_mem (mem_Ici.mpr (by linarith [hx.1]))]
          linarith [hx.1], hx⟩)
    linarith [hpos_int.trans_le (setIntegral_le_integral hint (.of_forall hnn))]

/-- When the monotone crossing threshold satisfies `xStar > ω` in the downward single-ReLU regime,
zeroing the transport shift on `(-∞, xStar]` fails: on a standard Gaussian prior at strike `0` and
target `priorReluExpectation ρ 0 / 2`, the unique Candidate 1 solution `(xStar, lam)` satisfies
`lam < 0` and `xStar = -lam > 0`, the globally optimal downward map `singleReluDownMap 0 lam` has
exact crossing threshold `xStar` yet strictly nonzero shift on `(0, xStar]` of positive prior
measure, and clamping the shift to zero on `(-∞, xStar]` strictly violates the expectation
constraint. -/
theorem claim3_zero_shift_below_false_of_gt :
    let ρ : Measure ℝ := gaussianReal 0 1
    let fBar : ℝ := priorReluExpectation ρ 0 / 2
    (∃! p : ℝ × ℝ, IsCandOneSol ρ 0 fBar p.1 p.2) ∧
      ∀ xStar lam : ℝ, IsCandOneSol ρ 0 fBar xStar lam →
        let TStar : ℝ → ℝ := singleReluDownMap 0 lam
        let T0 : ℝ → ℝ := fun x ↦ if x ≤ xStar then x else TStar x
        lam < 0 ∧ xStar = -lam ∧ 0 < xStar ∧
          IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
            (fun _ ↦ fBar) TStar ∧
          ((∀ x ≤ xStar, TStar x ≤ 0) ∧ (∀ x > xStar, 0 < TStar x)) ∧
          (∀ x ∈ Set.Ioc 0 xStar, TStar x - x = -x ∧ TStar x - x ≠ 0) ∧
          0 < ρ (Set.Ioc 0 xStar) ∧
          fBar < ∫ y, reluPayoff 0 y ∂(ρ.map T0) ∧
          ¬ ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff 0) (fun _ ↦ fBar) (ρ.map T0) := by
  intro ρ fBar
  have hmain := singleRelu_downward_stepShift_counterexample
  have hρ2 : TauCeti.HasFiniteMoment 2 ρ := hasFiniteMoment_two_gaussian
  have hsupp : ρ.support = Set.univ := by simp [ρ, TauCeti.Probability.support_gaussianReal]
  refine ⟨hmain.2.1, fun xStar lam hsol ↦ ?_⟩
  intro TStar T0
  have hpart := hmain.2.2.1 xStar lam hsol
  have hlam_neg : lam < 0 := hpart.1
  rw [isCandOneSol_def] at hsol
  have hxStar : xStar = -lam := by linarith [hsol.1]
  have hxStar_pos : 0 < xStar := by linarith
  have hcon : ∫ x, reluPayoff 0 (TStar x) ∂ρ = fBar := by
    rw [← hsol.2, candOneVal_def, ← integral_indicator measurableSet_Ici]
    congr 1; ext x
    simp only [TStar, singleReluDownMap_def, reluPayoff_def, indicator_apply, mem_Ici, zero_sub,
      sub_zero]
    rcases lt_or_ge x 0 with h1 | h1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        (ite_eq_right_iff (p := -lam ≤ x)).mpr (fun h ↦ by linarith),
        max_eq_right h1.le]
    · rcases lt_trichotomy x (-lam) with h2 | rfl | h2
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h1)),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2.le h),
          (ite_eq_right_iff (p := -lam ≤ x)).mpr (fun h ↦ by linarith), max_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h1)),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
        norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h1)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h2)),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2.le h), max_eq_left (by linarith : 0 ≤ x + lam)]
  have hopt : IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
      (fun _ ↦ fBar) TStar :=
    (singleReluDownMap_optimal hρ2 hlam_neg.le hcon).1
  have hthresh : (∀ x ≤ xStar, TStar x ≤ 0) ∧ (∀ x > xStar, 0 < TStar x) :=
    ⟨fun x hx ↦ by simp only [TStar, singleReluDownMap_def]; split_ifs <;> linarith,
     fun x hx ↦ by simp only [TStar, singleReluDownMap_def]; split_ifs <;> linarith⟩
  have hshift : ∀ x ∈ Set.Ioc 0 xStar, TStar x - x = -x ∧ TStar x - x ≠ 0 := fun x hx ↦ by
    have hval : TStar x = 0 := by
      simp only [TStar, singleReluDownMap_def, not_lt.mpr hx.1.le, ↓reduceIte,
        (show x ≤ 0 - lam by linarith [hx.2])]
    rw [hval]; exact ⟨by ring, by linarith [hx.1]⟩
  have hpos_set : 0 < ρ (Set.Ioc 0 xStar) :=
    (measure_Ioo_pos_of_support_eq_univ hsupp hxStar_pos).trans_le
      (measure_mono Ioo_subset_Ioc_self)
  have hTStar_meas : Measurable TStar := by
    rw [show TStar = fun x ↦ if x < 0 then x else if x ≤ 0 - lam then 0 else x + lam from
      funext (singleReluDownMap_def 0 lam)]
    exact Measurable.ite measurableSet_Iio measurable_id
      (Measurable.ite measurableSet_Iic measurable_const (measurable_id.add_const lam))
  have hT0_meas : Measurable T0 := Measurable.ite measurableSet_Iic measurable_id hTStar_meas
  have hint_bd : ∀ U : ℝ → ℝ, Measurable U → (∀ x, U x = x ∨ U x = x + lam) →
      Integrable (fun x ↦ reluPayoff 0 (U x)) ρ := fun U hUm hU ↦
    ((hρ2.memLp_id.integrable (by norm_num)).norm.add (integrable_const |lam|)).mono'
      ((measurable_reluPayoff 0).comp hUm).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (reluPayoff_nonneg 0 _), reluPayoff_def, sub_zero, Pi.add_apply,
          Real.norm_eq_abs]
        rcases hU x with h | h <;> rw [h]
        · exact max_le (le_add_of_le_of_nonneg (le_abs_self x) (abs_nonneg lam))
            (add_nonneg (abs_nonneg x) (abs_nonneg lam))
        · exact max_le ((le_abs_self _).trans (abs_add_le x lam))
            (add_nonneg (abs_nonneg x) (abs_nonneg lam)))
  have hle_T0 : ∫ y, reluPayoff 0 y ∂(ρ.map (stepShiftMap xStar lam)) ≤
      ∫ y, reluPayoff 0 y ∂(ρ.map T0) := by
    rw [integral_map (measurable_stepShiftMap xStar lam).aemeasurable
        (measurable_reluPayoff 0).aestronglyMeasurable,
      integral_map hT0_meas.aemeasurable (measurable_reluPayoff 0).aestronglyMeasurable]
    refine integral_mono (hint_bd _ (measurable_stepShiftMap xStar lam) fun x ↦ by
        rw [stepShiftMap_def]; split_ifs <;> simp)
      (hint_bd _ hT0_meas fun x ↦ by
        dsimp only [T0, TStar]; rw [singleReluDownMap_def]; split_ifs <;> first | simp | linarith)
      fun x ↦ ?_
    dsimp only [T0, TStar]
    rw [stepShiftMap_def, singleReluDownMap_def, reluPayoff_def, reluPayoff_def, sub_zero, sub_zero]
    split_ifs <;> first | exact le_rfl | exact max_le_max_right 0 (by linarith)
  have hgt_T0 : fBar < ∫ y, reluPayoff 0 y ∂(ρ.map T0) := hpart.2.1.trans_le hle_T0
  exact ⟨hlam_neg, hxStar, hxStar_pos, hopt, hthresh, hshift, hpos_set, hgt_T0,
    fun h ↦ by linarith [h.integral_eq 0]⟩

/-- On a two-point discrete prior in the upward regime, Candidate 2 on discrete priors can
have no solution, while Candidate 1 yields a feasible two-piece shift map that is strictly
suboptimal compared to moving only the upper atom. -/
theorem singleRelu_discrete_upward_counterexample :
    let ρ : Measure ℝ :=
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 10
    let ω : ℝ := 1
    let fBar : ℝ := 111 / 20
    let xStar₁ : ℝ := -11 / 20
    let lam₁ : ℝ := 31 / 20
    let T : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 121 / 10
    IsProbabilityMeasure ρ ∧
      (¬ ∃ xStar lam : ℝ, xStar = ω - lam / 2 ∧
        ∫ x in Ioi xStar, (x - ω + lam) ∂ρ = fBar) ∧
      (xStar₁ = ω - lam₁ ∧ ∫ x in Ioi xStar₁, (x - ω + lam₁) ∂ρ = fBar ∧
        ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
          (ρ.map (stepShiftMap xStar₁ lam₁)) ∧
        TauCeti.transportMapCost halfSqCost ρ (stepShiftMap xStar₁ lam₁) =
          ENNReal.ofReal (961 / 800)) ∧
      (AEMeasurable T ρ ∧
        ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar) (ρ.map T) ∧
        TauCeti.transportMapCost halfSqCost ρ T = ENNReal.ofReal (441 / 400) ∧
        TauCeti.transportMapCost halfSqCost ρ T <
          TauCeti.transportMapCost halfSqCost ρ (stepShiftMap xStar₁ lam₁)) := by
  intro ρ ω fBar xStar₁ lam₁ T
  have hprob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_twoDirac (by norm_num) (by norm_num) (by norm_num)
  have hn2 : ¬ ∃ xStar lam : ℝ, xStar = ω - lam / 2 ∧
      ∫ x in Ioi xStar, (x - ω + lam) ∂ρ = fBar := by
    rintro ⟨xStar, lam, rfl, hval⟩
    rw [setIntegral_Ioi_twoDirac (by norm_num) (by norm_num)] at hval
    by_cases h0 : ω - lam / 2 < 0 <;> by_cases h10 : ω - lam / 2 < 10 <;>
      simp only [h0, h10, ↓reduceIte] at hval <;> simp only [ω, fBar] at h0 h10 hval <;> linarith
  have hc1_eq : ∫ x in Ioi xStar₁, (x - ω + lam₁) ∂ρ = fBar := by
    rw [setIntegral_Ioi_twoDirac (by norm_num) (by norm_num)]
    simp only [xStar₁, lam₁, ω, fBar]; norm_num
  have hS1_feas : ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
      (ρ.map (stepShiftMap xStar₁ lam₁)) := by
    rw [expectationConstrained_map_iff (measurable_stepShiftMap xStar₁ lam₁).aemeasurable
      (fun _ ↦ measurable_reluPayoff ω)]
    refine fun _ ↦ ⟨integrable_twoDirac _, ?_⟩
    rw [integral_twoDirac (by norm_num) (by norm_num)]
    simp [stepShiftMap_def, reluPayoff_def, xStar₁, lam₁, ω, fBar]; norm_num
  have hcost2 : ∀ (U : ℝ → ℝ) (v₀ v₁₀ : ℝ), 0 ≤ v₀ → 0 ≤ v₁₀ →
      halfSqCost (0, U 0) = ENNReal.ofReal v₀ → halfSqCost (10, U 10) = ENNReal.ofReal v₁₀ →
      TauCeti.transportMapCost halfSqCost ρ U = ENNReal.ofReal ((v₀ + v₁₀) / 2) :=
    fun U v₀ v₁₀ hv₀ hv₁₀ e0 e10 ↦ by
      rw [TauCeti.transportMapCost_def, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul,
        e0, e10, ← mul_add, ← ENNReal.ofReal_add hv₀ hv₁₀, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
  have hS1_cost : TauCeti.transportMapCost halfSqCost ρ (stepShiftMap xStar₁ lam₁) =
      ENNReal.ofReal (961 / 800) := by
    rw [hcost2 _ (961 / 800) (961 / 800) (by norm_num) (by norm_num)
      (by simp [halfSqCost_def, stepShiftMap_def, xStar₁, lam₁]; norm_num)
      (by simp [halfSqCost_def, stepShiftMap_def, xStar₁, lam₁]; norm_num)]
    congr 1; norm_num
  have hT_meas : Measurable T :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hT_feas : ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
      (ρ.map T) := by
    rw [expectationConstrained_map_iff hT_meas.aemeasurable (fun _ ↦ measurable_reluPayoff ω)]
    refine fun _ ↦ ⟨integrable_twoDirac _, ?_⟩
    rw [integral_twoDirac (by norm_num) (by norm_num)]
    simp [T, ω, fBar, reluPayoff_def]; norm_num
  have hT_cost : TauCeti.transportMapCost halfSqCost ρ T = ENNReal.ofReal (441 / 400) := by
    rw [hcost2 _ 0 (441 / 200) (by norm_num) (by norm_num)
      (by simp [halfSqCost_def, T]) (by simp [halfSqCost_def, T]; norm_num)]
    congr 1; norm_num
  have hlt : TauCeti.transportMapCost halfSqCost ρ T <
      TauCeti.transportMapCost halfSqCost ρ (stepShiftMap xStar₁ lam₁) := by
    rw [hT_cost, hS1_cost, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
  exact ⟨hprob, hn2, ⟨by simp [xStar₁, lam₁, ω]; norm_num, hc1_eq, hS1_feas, hS1_cost⟩,
    hT_meas.aemeasurable, hT_feas, hT_cost, hlt⟩

/-- On a two-point discrete prior in the downward regime, neither Candidate 1 nor Candidate 2
yields a feasible two-piece shift map `stepShiftMap xStar lam`. -/
theorem singleRelu_discrete_downward_counterexample :
    let ρ : Measure ℝ :=
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 3 +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 10
    let ω : ℝ := 1
    let fBar : ℝ := 1 / 2
    IsProbabilityMeasure ρ ∧
      (∀ xStar lam : ℝ,
        ((xStar = ω - lam ∧ ∫ x in Ioi xStar, (x - ω + lam) ∂ρ = fBar) ∨
          (xStar = ω - lam / 2 ∧ ∫ x in Ioi xStar, (x - ω + lam) ∂ρ = fBar)) →
        ¬ ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
          (ρ.map (stepShiftMap xStar lam))) := by
  intro ρ ω fBar
  have hprob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_twoDirac (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hprob, fun xStar lam hcand hfeas ↦ ?_⟩
  have heq := ((expectationConstrained_map_iff (measurable_stepShiftMap xStar lam).aemeasurable
    (fun _ ↦ measurable_reluPayoff ω)).mp hfeas 0).2
  rw [integral_twoDirac (by norm_num) (by norm_num)] at heq
  rcases hcand with ⟨rfl, hval⟩ | ⟨rfl, hval⟩
  · rw [setIntegral_Ioi_twoDirac (by norm_num) (by norm_num)] at hval
    by_cases h3 : ω - lam < 3 <;> by_cases h10 : ω - lam < 10
    · simp only [h3, h10, ↓reduceIte] at hval; simp only [ω, fBar] at hval h3; linarith
    · simp only [h3, h10, ↓reduceIte] at hval; simp only [ω] at h3 h10; linarith
    · simp only [h3, h10, ↓reduceIte] at hval
      have hlam : lam = -8 := by simp only [ω, fBar] at hval; linarith
      subst hlam; simp [stepShiftMap_def, reluPayoff_def, ω, fBar] at heq; norm_num at heq
    · simp only [h3, h10, ↓reduceIte, ω, fBar] at hval; norm_num at hval
  · rw [setIntegral_Ioi_twoDirac (by norm_num) (by norm_num)] at hval
    by_cases h3 : ω - lam / 2 < 3 <;> by_cases h10 : ω - lam / 2 < 10
    · simp only [h3, h10, ↓reduceIte] at hval; simp only [ω, fBar] at hval h3; linarith
    · simp only [h3, h10, ↓reduceIte] at hval; simp only [ω] at h3 h10; linarith
    · simp only [h3, h10, ↓reduceIte] at hval
      have hlam : lam = -8 := by simp only [ω, fBar] at hval; linarith
      subst hlam; simp [stepShiftMap_def, reluPayoff_def, ω, fBar] at heq; norm_num at heq
    · simp only [h3, h10, ↓reduceIte, ω, fBar] at hval; norm_num at hval

end SingleReluCounterexamples

/-! ### 5. Multi-ReLU Proposition 3 counterexamples (lines 397–449, 1092–1482) -/

section MultiReluCounterexamples

/-- The statement formula and the Step-2 proof formula for `Δ f̃_k` in the multi-ReLU backward
recursion disagree by both sign and endpoint shift. -/
theorem multiRelu_deltaF_tilde_formula_mismatch :
    let ρ : Measure ℝ := ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Set.Icc 0 2)
    let ω : Fin 2 → ℝ := ![0, 1]
    let fBar : Fin 2 → ℝ := ![1, 1 / 2]
    let x2 : ℝ := 1
    let lam : ℝ := 0
    (fBar 0 - fBar 1 + (ω 1 - ω 0) * ρ.real (Ici (x2 - lam)) = 1) ∧
      (fBar 0 - fBar 1 - (ω 1 - ω 0) * ρ.real (Ici x2) = 0) ∧
      (fBar 0 - fBar 1 + (ω 1 - ω 0) * ρ.real (Ici (x2 - lam)) ≠
        fBar 0 - fBar 1 - (ω 1 - ω 0) * ρ.real (Ici x2)) := by
  intro ρ ω fBar x2 lam
  have hr : ρ.real (Ici (1 : ℝ)) = 1 / 2 := by
    rw [real_Ici_smul_volume_Icc (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have h1 : fBar 0 - fBar 1 + (ω 1 - ω 0) * ρ.real (Ici (x2 - lam)) = 1 := by
    simp only [fBar, ω, x2, lam, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, hr]; norm_num
  have h2 : fBar 0 - fBar 1 - (ω 1 - ω 0) * ρ.real (Ici x2) = 0 := by
    simp only [fBar, ω, x2, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, hr]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Even on a uniform continuous prior with consistent multi-ReLU constraints admitted by a
monotone piecewise-constant map, solving the top-strike subproblem in isolation can force
`x₂ < 0` and render the Step-2 backward dynamic-programming equality constraint infeasible for
every nonnegative slack `ι₁ ≥ 0`. -/
theorem multiRelu_backwardDP_infeasible :
    let ρ : Measure ℝ := ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Set.Icc 0 2)
    let ω : Fin 2 → ℝ := ![1, 2]
    let fBar : Fin 2 → ℝ := ![99 / 10, 97 / 10]
    let T : ℝ → ℝ := fun x ↦ if x < 8 / 5 then 1 else if x < 9 / 5 then 2 else 99
    IsProbabilityMeasure ρ ∧
      AEMeasurable T ρ ∧
      ExpectationConstrained (multiRelu ω) fBar (ρ.map T) ∧
      (∀ x2 lam : ℝ,
        ((x2 = ω 1 - lam ∧ candOneVal ρ (ω 1) lam = fBar 1) ∨
          (x2 = ω 1 - lam / 2 ∧ candTwoVal ρ (ω 1) lam = fBar 1)) →
        x2 < 0 ∧ ρ.real (Ici x2) = 1 ∧
          fBar 0 - fBar 1 - (ω 1 - ω 0) * ρ.real (Ici x2) = -4 / 5 ∧
          ∀ (x1 : ℝ) (ι₁ : ℝ → ℝ), (∀ x, 0 ≤ ι₁ x) →
            ∫ x in Ico x1 x2, ι₁ x ∂ρ ≠ fBar 0 - fBar 1 - (ω 1 - ω 0) * ρ.real (Ici x2)) := by
  intro ρ ω fBar T
  have hprob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_smul_volume_Icc (by norm_num) (by norm_num)
  have hT_meas : Measurable T :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hT_feas : ExpectationConstrained (multiRelu ω) fBar (ρ.map T) := by
    rw [expectationConstrained_map_iff hT_meas.aemeasurable (measurable_multiRelu ω)]
    intro k
    have hint : Integrable (fun x ↦ multiRelu ω k (T x)) ρ := by
      refine (integrable_const (99 : ℝ)).mono'
        ((measurable_multiRelu ω k).comp hT_meas).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [multiRelu_def, Real.norm_of_nonneg (le_max_right _ _)]
      fin_cases k <;> simp only [T, ω] <;> split_ifs <;> norm_num
    refine ⟨hint, ?_⟩
    have p1 := intervalIntegral_eq_of_ae (a := 0) (b := 8 / 5) (by norm_num)
      (fun x ↦ multiRelu ω k (T x)) (fun _ ↦ multiRelu ω k 1) continuous_const fun x hx ↦ by
        simp [T, hx.2]
    have p2 := intervalIntegral_eq_of_ae (a := 8 / 5) (b := 9 / 5) (by norm_num)
      (fun x ↦ multiRelu ω k (T x)) (fun _ ↦ multiRelu ω k 2) continuous_const fun x hx ↦ by
        simp [T, not_lt.mpr hx.1.le, hx.2]
    have p3 := intervalIntegral_eq_of_ae (a := 9 / 5) (b := 2) (by norm_num)
      (fun x ↦ multiRelu ω k (T x)) (fun _ ↦ multiRelu ω k 99) continuous_const fun x hx ↦ by
        simp [T, not_lt.mpr (by linarith [hx.1] : (8 / 5 : ℝ) ≤ x), not_lt.mpr hx.1.le]
    rw [integral_smul_volume_Icc (by norm_num) (by norm_num),
      integral_split3 p1.1 p2.1 p3.1, p1.2, p2.2, p3.2, intervalIntegral.integral_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    fin_cases k <;> simp [multiRelu_def, ω, fBar, smul_eq_mul] <;> norm_num
  have hω1 : ω 1 = 2 := rfl; have hf1 : fBar 1 = 97 / 10 := rfl
  refine ⟨hprob, hT_meas.aemeasurable, hT_feas, fun x2 lam hcand ↦ ?_⟩
  have hx2_lt : x2 < 0 := by
    by_contra hx2_ge
    have hx2_nonneg : 0 ≤ x2 := not_lt.mp hx2_ge
    rcases hcand with ⟨rfl, hval⟩ | ⟨rfl, hval⟩
    · have hlam : lam ≤ 2 := by rw [hω1] at hx2_nonneg; linarith
      have hint : Integrable ((Ici (ω 1 - lam)).indicator fun x ↦ x - ω 1 + lam) ρ :=
        (integrable_of_continuousOn_Icc (by fun_prop)).indicator measurableSet_Ici
      have hle := integral_mono_ae hint (integrable_const 2) (ae_smul_volume_Icc fun x hx ↦ by
        rw [indicator_apply]; split_ifs <;> [linarith [hx.2, hω1]; norm_num])
      rw [integral_indicator measurableSet_Ici, ← candOneVal_def, hval, hf1, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at hle; norm_num at hle
    · have hlam : lam ≤ 4 := by rw [hω1] at hx2_nonneg; linarith
      have hint : Integrable ((Ici (ω 1 - lam / 2)).indicator fun x ↦ x - ω 1 + lam) ρ :=
        (integrable_of_continuousOn_Icc (by fun_prop)).indicator measurableSet_Ici
      have hle := integral_mono_ae hint (integrable_const 4) (ae_smul_volume_Icc fun x hx ↦ by
        rw [indicator_apply]; split_ifs <;> [linarith [hx.2, hω1]; norm_num])
      rw [integral_indicator measurableSet_Ici, ← candTwoVal_def, hval, hf1, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at hle; norm_num at hle
  have hreal : ρ.real (Ici x2) = 1 := by
    rw [real_Ici_smul_volume_Icc (by norm_num) (by norm_num) (by linarith), max_eq_left hx2_lt.le]
    norm_num
  have hrhs : fBar 0 - fBar 1 - (ω 1 - ω 0) * ρ.real (Ici x2) = -4 / 5 := by
    rw [hreal]; simp only [fBar, ω]; norm_num
  refine ⟨hx2_lt, hreal, hrhs, fun x1 ι₁ hnn heq ↦ ?_⟩
  have h0 : 0 ≤ ∫ x in Ico x1 x2, ι₁ x ∂ρ :=
    setIntegral_nonneg measurableSet_Ico fun x _ ↦ hnn x
  linarith

private lemma dualOptimalMap_twoRelu_eq (x : ℝ) :
    dualOptimalMap ![0, 1] ![1 / 4, 1 / 2] x =
      if x ≤ -1 / 8 then x else if x ≤ 1 / 2 then x + 1 / 4 else x + 3 / 4 := by
  let ω : Fin 2 → ℝ := ![0, 1]; let lam : Fin 2 → ℝ := ![1 / 4, 1 / 2]
  have hobj : ∀ y : ℝ, pointwiseObj ω lam x y =
      (y - x) ^ 2 / 2 - (1 / 4 : ℝ) * max y 0 - (1 / 2 : ℝ) * max (y - 1) 0 := fun y ↦ by
    simp only [pointwiseObj_def, lagrangianPot_def, Fin.sum_univ_two, multiRelu_def, ω, lam,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, sub_zero]; ring
  have hp0 : ∀ y ≤ 0, pointwiseObj ω lam x y = (y - x) ^ 2 / 2 := fun y hy ↦ by
    rw [hobj, max_eq_right hy, max_eq_right (sub_nonpos.mpr (by linarith))]; ring
  have hp1 : ∀ y, 0 ≤ y → y ≤ 1 →
      pointwiseObj ω lam x y = (y - (x + 1 / 4)) ^ 2 / 2 - x / 4 - 1 / 32 := fun y h0 h1 ↦ by
    rw [hobj, max_eq_left h0, max_eq_right (sub_nonpos.mpr h1)]; ring
  have hp2 : ∀ y, 1 ≤ y →
      pointwiseObj ω lam x y = (y - (x + 3 / 4)) ^ 2 / 2 - 3 * x / 4 + 7 / 32 := fun y h1 ↦ by
    rw [hobj, max_eq_left (by linarith), max_eq_left (sub_nonneg.mpr h1)]; ring
  have hbound : ∀ y₀ : ℝ,
      (∀ y : ℝ, pointwiseObj ω lam x y₀ ≤ pointwiseObj ω lam x y) →
      (∀ y : ℝ, y < y₀ → pointwiseObj ω lam x y₀ < pointwiseObj ω lam x y) →
      dualOptimalMap ω lam x = y₀ := fun y₀ hmin hlt ↦ by
    have hinf := (isMinOn_pointwiseObj_iff ω lam x y₀).mp fun y _ ↦ hmin y
    have hbdd : BddBelow {y : ℝ | pointwiseObj ω lam x y = pointwiseInf ω lam x} :=
      ⟨y₀, fun y hy ↦ not_lt.mp fun h ↦ absurd hy (by rw [← hinf]; exact (hlt y h).ne')⟩
    rw [dualOptimalMap_def]
    exact le_antisymm (csInf_le hbdd hinf) (le_csInf ⟨y₀, hinf⟩ fun y hy ↦
      not_lt.mp fun h ↦ absurd hy (by rw [← hinf]; exact (hlt y h).ne'))
  split_ifs with h1 h2
  · have h0 := hp0 x (by linarith)
    refine hbound x (fun y ↦ ?_) (fun y hy ↦ ?_)
    · rcases le_total y 0 with hy0 | hy0
      · rw [h0, hp0 y hy0]; nlinarith [sq_nonneg (y - x)]
      · rcases le_total y 1 with hy1 | hy1
        · rw [h0, hp1 y hy0 hy1]; nlinarith [sq_nonneg (y - (x + 1 / 4))]
        · rw [h0, hp2 y hy1]; nlinarith [sq_nonneg (y - (x + 3 / 4))]
    · rw [h0, hp0 y (by linarith)]; nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hy.ne)]
  · have h1gt : -1 / 8 < x := not_le.mp h1
    have h0 := hp1 (x + 1 / 4) (by linarith) (by linarith)
    refine hbound (x + 1 / 4) (fun y ↦ ?_) (fun y hy ↦ ?_)
    · rcases le_total y 0 with hy0 | hy0
      · rw [h0, hp0 y hy0]; nlinarith [sq_nonneg (y - x)]
      · rcases le_total y 1 with hy1 | hy1
        · rw [h0, hp1 y hy0 hy1]; nlinarith [sq_nonneg (y - (x + 1 / 4))]
        · rw [h0, hp2 y hy1]; nlinarith [sq_nonneg (y - (x + 3 / 4))]
    · rcases le_total y 0 with hy0 | hy0
      · rw [h0, hp0 y hy0]; nlinarith [sq_nonneg (y - x)]
      · rw [h0, hp1 y hy0 (by linarith)]; nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hy.ne)]
  · have h2gt : 1 / 2 < x := not_le.mp h2
    have h0 := hp2 (x + 3 / 4) (by linarith)
    refine hbound (x + 3 / 4) (fun y ↦ ?_) (fun y hy ↦ ?_)
    · rcases le_total y 0 with hy0 | hy0
      · rw [h0, hp0 y hy0]; nlinarith [sq_nonneg (y - x)]
      · rcases le_total y 1 with hy1 | hy1
        · rw [h0, hp1 y hy0 hy1]; nlinarith [sq_nonneg (y - (x + 1 / 4))]
        · rw [h0, hp2 y hy1]; nlinarith [sq_nonneg (y - (x + 3 / 4))]
    · rcases le_total y 0 with hy0 | hy0
      · rw [h0, hp0 y hy0]; nlinarith [sq_nonneg (y - x)]
      · rcases le_total y 1 with hy1 | hy1
        · rw [h0, hp1 y hy0 hy1]; nlinarith [sq_nonneg (y - (x + 1 / 4))]
        · rw [h0, hp2 y hy1]; nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hy.ne)]

/-- On a uniform continuous prior, the global dual-optimal multi-ReLU transport map `T*` is
uniquely optimal, yet solving the top-strike subproblem in Step 1 fixes a threshold `x₂ > 1/2`
that strictly exceeds the true optimal threshold `1/2`, making every map respecting `x₂`
strictly suboptimal. -/
theorem multiRelu_backwardDP_suboptimal :
    let ρ : Measure ℝ := ENNReal.ofReal (1 / 3 : ℝ) • volume.restrict (Set.Icc (-1) 2)
    let ω : Fin 2 → ℝ := ![0, 1]
    let lamStar : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    let fBar : Fin 2 → ℝ := ![419 / 384, 1 / 2]
    let TStar : ℝ → ℝ := dualOptimalMap ω lamStar
    IsProbabilityMeasure ρ ∧
      ExpectationConstrained (multiRelu ω) fBar (ρ.map TStar) ∧
      IsConstrainedMongeMinimizer halfSqCost ρ (multiRelu ω) fBar TStar ∧
      (∀ S : ℝ → ℝ, AEMeasurable S ρ → ExpectationConstrained (multiRelu ω) fBar (ρ.map S) →
        TauCeti.transportMapCost halfSqCost ρ S ≤ TauCeti.transportMapCost halfSqCost ρ TStar →
        S =ᵐ[ρ] TStar) ∧
      candTwoVal ρ (ω 1) 1 = 5 / 8 ∧
      (∃ x2 lam2 : ℝ, x2 = ω 1 - lam2 / 2 ∧ candTwoVal ρ (ω 1) lam2 = fBar 1) ∧
      (∀ x2 lam2 : ℝ, x2 = ω 1 - lam2 / 2 → candTwoVal ρ (ω 1) lam2 = fBar 1 →
        1 / 2 < x2 ∧
        ∀ S : ℝ → ℝ, AEMeasurable S ρ → ExpectationConstrained (multiRelu ω) fBar (ρ.map S) →
          (∀ x < x2, S x ≤ ω 1) →
          TauCeti.transportMapCost halfSqCost ρ TStar <
            TauCeti.transportMapCost halfSqCost ρ S) := by
  intro ρ ω lamStar fBar TStar
  have hprob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_smul_volume_Icc (by norm_num) (by norm_num)
  have hns : NullSingletonClass ρ := ⟨fun x ↦ by simp [ρ, measure_singleton]⟩
  have hρ2 : TauCeti.HasFiniteMoment 2 ρ := hasFiniteMoment_two_smul_volume_Icc
  have hT_meas : Measurable TStar := measurable_dualOptimalMap ω lamStar
  have hT_eq : ∀ x, TStar x =
      if x ≤ -1 / 8 then x else if x ≤ 1 / 2 then x + 1 / 4 else x + 3 / 4 :=
    dualOptimalMap_twoRelu_eq
  have hω0 : ω 0 = 0 := rfl; have hω1 : ω 1 = 1 := rfl
  have hf0 : fBar 0 = 419 / 384 := rfl; have hf1 : fBar 1 = 1 / 2 := rfl
  have hT_feas : ExpectationConstrained (multiRelu ω) fBar (ρ.map TStar) := by
    rw [expectationConstrained_map_iff hT_meas.aemeasurable (measurable_multiRelu ω)]
    intro k
    have hint : Integrable (fun x ↦ multiRelu ω k (TStar x)) ρ := by
      refine (integrable_const (3 : ℝ)).mono'
        ((measurable_multiRelu ω k).comp hT_meas).aestronglyMeasurable
        (ae_smul_volume_Icc fun x hx ↦ ?_)
      rw [multiRelu_def, Real.norm_of_nonneg (le_max_right _ _), hT_eq x]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, hω0, hω1] <;> split_ifs <;>
        exact max_le (by linarith [hx.1, hx.2]) (by norm_num)
    refine ⟨hint, ?_⟩
    rw [integral_smul_volume_Icc (by norm_num) (by norm_num)]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have p1 := intervalIntegral_eq_of_ae (a := -1) (b := -1 / 8) (by norm_num)
        (fun x ↦ multiRelu ω 0 (TStar x)) (fun _ ↦ 0) continuous_const fun x hx ↦ by
          rw [multiRelu_def, hT_eq x, hω0, sub_zero]
          simp only [hx.2.le, ↓reduceIte, max_eq_right (by linarith [hx.2] : x ≤ 0)]
      have p2 := intervalIntegral_eq_of_ae (a := -1 / 8) (b := 1 / 2) (by norm_num)
        (fun x ↦ multiRelu ω 0 (TStar x)) (fun x ↦ 1 * x + 1 / 4) (by fun_prop) fun x hx ↦ by
          rw [multiRelu_def, hT_eq x, hω0, sub_zero]
          simp only [not_le.mpr hx.1, hx.2.le, ↓reduceIte,
            max_eq_left (by linarith [hx.1] : 0 ≤ x + 1 / 4)]
          ring
      have p3 := intervalIntegral_eq_of_ae (a := 1 / 2) (b := 2) (by norm_num)
        (fun x ↦ multiRelu ω 0 (TStar x)) (fun x ↦ 1 * x + 3 / 4) (by fun_prop) fun x hx ↦ by
          rw [multiRelu_def, hT_eq x, hω0, sub_zero]
          simp only [not_le.mpr (by linarith [hx.1] : -1 / 8 < x), not_le.mpr hx.1, ↓reduceIte,
            max_eq_left (by linarith [hx.1] : 0 ≤ x + 3 / 4)]
          ring
      rw [integral_split3 p1.1 p2.1 p3.1, p1.2, p2.2, p3.2, intervalIntegral.integral_zero,
        zero_add, integral_affine_interval, integral_affine_interval, hf0]; norm_num
    · have p1 := intervalIntegral_eq_of_ae (a := -1) (b := -1 / 8) (by norm_num)
        (fun x ↦ multiRelu ω 1 (TStar x)) (fun _ ↦ 0) continuous_const fun x hx ↦ by
          rw [multiRelu_def, hT_eq x, hω1]
          simp only [hx.2.le, ↓reduceIte, max_eq_right (by linarith [hx.2] : x - 1 ≤ 0)]
      have p2 := intervalIntegral_eq_of_ae (a := -1 / 8) (b := 1 / 2) (by norm_num)
        (fun x ↦ multiRelu ω 1 (TStar x)) (fun _ ↦ 0) continuous_const fun x hx ↦ by
          rw [multiRelu_def, hT_eq x, hω1]
          simp only [not_le.mpr hx.1, hx.2.le, ↓reduceIte,
            max_eq_right (by linarith [hx.2] : x + 1 / 4 - 1 ≤ 0)]
      have p3 := intervalIntegral_eq_of_ae (a := 1 / 2) (b := 2) (by norm_num)
        (fun x ↦ multiRelu ω 1 (TStar x)) (fun x ↦ 1 * x + (-1 / 4)) (by fun_prop) fun x hx ↦ by
          rw [multiRelu_def, hT_eq x, hω1]
          simp only [not_le.mpr (by linarith [hx.1] : -1 / 8 < x), not_le.mpr hx.1, ↓reduceIte,
            max_eq_left (by linarith [hx.1] : 0 ≤ x + 3 / 4 - 1)]
          ring
      rw [integral_split3 p1.1 p2.1 p3.1, p1.2, p2.2, p3.2, intervalIntegral.integral_zero,
        intervalIntegral.integral_zero, zero_add, zero_add, integral_affine_interval, hf1]
      norm_num
  have hT_opt : IsConstrainedMongeMinimizer halfSqCost ρ (multiRelu ω) fBar TStar := by
    have hraw := (dualOptimalMap_isConstrainedMinimizers hρ2 ω lamStar fBar hT_feas).2.1
    rwa [show (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2)) = halfSqCost from
      funext fun z ↦ (halfSqCost_def z).symm] at hraw
  have hT_sq_int : Integrable (fun x ↦ (TStar x - x) ^ 2 / 2) ρ :=
    (integrable_const (9 / 32 : ℝ)).mono'
      (((hT_meas.sub measurable_id).pow_const 2).div_const 2).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity), hT_eq x]; split_ifs <;> norm_num)
  have hcost_real : ∀ U : ℝ → ℝ, Integrable (fun x ↦ (U x - x) ^ 2 / 2) ρ →
      TauCeti.transportMapCost halfSqCost ρ U = ENNReal.ofReal (∫ x, (U x - x) ^ 2 / 2 ∂ρ) :=
    fun U hUint ↦ by
      rw [TauCeti.transportMapCost_def,
        show (fun x ↦ halfSqCost (x, U x)) = fun x ↦ ENNReal.ofReal ((U x - x) ^ 2 / 2) from
          funext fun x ↦ by simp only [halfSqCost_def]; congr 1; ring,
        ← ofReal_integral_eq_lintegral_ofReal hUint (.of_forall fun _ ↦ by positivity)]
  have hT_cost_fin : TauCeti.transportMapCost halfSqCost ρ TStar ≠ ⊤ := by
    rw [hcost_real TStar hT_sq_int]; exact ENNReal.ofReal_ne_top
  have huniq : ∀ S : ℝ → ℝ, AEMeasurable S ρ →
      ExpectationConstrained (multiRelu ω) fBar (ρ.map S) →
      TauCeti.transportMapCost halfSqCost ρ S ≤ TauCeti.transportMapCost halfSqCost ρ TStar →
      S =ᵐ[ρ] TStar := by
    intro S hS hSfeas hSle
    have hS_sq_int : Integrable (fun x ↦ (S x - x) ^ 2 / 2) ρ :=
      ⟨(((hS.sub aemeasurable_id).pow_const 2).div_const 2).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_eNorm]
        have hlt := lt_of_le_of_lt hSle (lt_top_iff_ne_top.mpr hT_cost_fin)
        rw [TauCeti.transportMapCost_def] at hlt
        refine hlt.trans_le' (le_of_eq <| lintegral_congr fun x ↦ ?_)
        rw [Real.eNorm_eq_ofReal (by positivity), halfSqCost_def]; congr 1; ring⟩
    have hS_real_le : ∫ x, (S x - x) ^ 2 / 2 ∂ρ ≤ ∫ x, (TStar x - x) ^ 2 / 2 ∂ρ := by
      rw [hcost_real S hS_sq_int, hcost_real TStar hT_sq_int,
        ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)] at hSle
      exact hSle
    have hS_rel := (expectationConstrained_map_iff hS (measurable_multiRelu ω)).mp hSfeas
    have hT_rel :=
      (expectationConstrained_map_iff hT_meas.aemeasurable (measurable_multiRelu ω)).mp hT_feas
    have hS_pot_int : Integrable (fun x ↦ lagrangianPot ω lamStar (S x)) ρ := by
      simp_rw [lagrangianPot_def]
      exact integrable_finsetSum _ fun k _ ↦ (hS_rel k).1.const_mul (lamStar k)
    have hT_pot_int : Integrable (fun x ↦ lagrangianPot ω lamStar (TStar x)) ρ := by
      simp_rw [lagrangianPot_def]
      exact integrable_finsetSum _ fun k _ ↦ (hT_rel k).1.const_mul (lamStar k)
    have hpot_eq : ∫ x, lagrangianPot ω lamStar (S x) ∂ρ =
        ∫ x, lagrangianPot ω lamStar (TStar x) ∂ρ := by
      simp_rw [lagrangianPot_def,
        integral_finsetSum _ fun k _ ↦ (hS_rel k).1.const_mul (lamStar k),
        integral_finsetSum _ fun k _ ↦ (hT_rel k).1.const_mul (lamStar k), integral_const_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [(hS_rel k).2, (hT_rel k).2]
    have hobj_int : Integrable (fun x ↦ pointwiseObj ω lamStar x (S x) -
        pointwiseObj ω lamStar x (TStar x)) ρ :=
      ((hS_sq_int.sub hS_pot_int).sub (hT_sq_int.sub hT_pot_int)).congr
        (.of_forall fun x ↦ by simp only [Pi.sub_apply, pointwiseObj_def])
    have hdiff_le : ∫ x, (pointwiseObj ω lamStar x (S x) -
        pointwiseObj ω lamStar x (TStar x)) ∂ρ ≤ 0 := by
      have h1 : ∫ x, (pointwiseObj ω lamStar x (S x) -
          pointwiseObj ω lamStar x (TStar x)) ∂ρ =
          (∫ x, (S x - x) ^ 2 / 2 ∂ρ - ∫ x, lagrangianPot ω lamStar (S x) ∂ρ) -
            (∫ x, (TStar x - x) ^ 2 / 2 ∂ρ - ∫ x, lagrangianPot ω lamStar (TStar x) ∂ρ) := by
        rw [integral_sub ((hS_sq_int.sub hS_pot_int).congr (.of_forall fun x ↦
            (pointwiseObj_def _ _ _ _).symm))
          ((hT_sq_int.sub hT_pot_int).congr (.of_forall fun x ↦
            (pointwiseObj_def _ _ _ _).symm)),
          integral_congr_ae (.of_forall fun x ↦ pointwiseObj_def ω lamStar x (S x)),
          integral_congr_ae (.of_forall fun x ↦ pointwiseObj_def ω lamStar x (TStar x)),
          integral_sub hS_sq_int hS_pot_int, integral_sub hT_sq_int hT_pot_int]
      linarith
    have hnn : 0 ≤ᵐ[ρ] fun x ↦ pointwiseObj ω lamStar x (S x) -
        pointwiseObj ω lamStar x (TStar x) :=
      .of_forall fun x ↦ sub_nonneg.mpr (dualOptimalMap_isMinOn ω lamStar x (Set.mem_univ (S x)))
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hobj_int).mp
      (le_antisymm hdiff_le (integral_nonneg_of_ae hnn))
    exact dualOptimalMap_ae_unique ω lamStar (hzero.mono fun x hx ↦
      (isMinOn_pointwiseObj_iff ω lamStar x (S x)).mpr
        (by rw [sub_eq_zero.mp hx, dualOptimalMap_eq_pointwiseInf]))
  have hc2_1 : candTwoVal ρ (ω 1) 1 = 5 / 8 := by
    rw [candTwoVal_def, hω1, setIntegral_Ici_smul_volume_Icc (by norm_num) (by norm_num)
      (by norm_num), show max (-1 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num,
      intervalIntegral.integral_congr (g := fun x ↦ 1 * x + 0) fun x _ ↦ by ring,
      integral_affine_interval]; norm_num
  have hex2 : ∃ x2 lam2 : ℝ, x2 = ω 1 - lam2 / 2 ∧ candTwoVal ρ (ω 1) lam2 = fBar 1 := by
    let lam2 : ℝ := (-4 + 2 * Real.sqrt 10) / 3
    have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hlt10 : 3 < Real.sqrt 10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hgt10 : Real.sqrt 10 < 7 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    refine ⟨ω 1 - lam2 / 2, lam2, rfl, ?_⟩
    rw [candTwoVal_def, hω1, setIntegral_Ici_smul_volume_Icc (by norm_num) (by norm_num)
      (by dsimp only [lam2]; linarith), max_eq_right (by dsimp only [lam2]; linarith),
      intervalIntegral.integral_congr (g := fun x ↦ 1 * x + (lam2 - 1)) fun x _ ↦ by ring,
      integral_affine_interval, hf1]
    dsimp only [lam2]; nlinarith [hsq10]
  refine ⟨hprob, hT_feas, hT_opt, huniq, hc2_1, hex2, fun x2 lam2 hx2 hval ↦ ?_⟩
  have hx2_gt : 1 / 2 < x2 := by
    by_contra hx2_le
    have hx2_le' : x2 ≤ 1 / 2 := not_lt.mp hx2_le
    have hlam2 : 1 ≤ lam2 := by rw [hω1] at hx2; linarith
    have hint2 : Integrable ((Ici x2).indicator fun x ↦ x - ω 1 + lam2) ρ :=
      (integrable_of_continuousOn_Icc (by fun_prop)).indicator measurableSet_Ici
    have hint1 : Integrable ((Ici (1 / 2 : ℝ)).indicator fun x ↦ x) ρ :=
      (integrable_of_continuousOn_Icc (by fun_prop)).indicator measurableSet_Ici
    have hle := integral_mono hint1 hint2 fun x ↦ by
      rw [indicator_apply, indicator_apply]
      split_ifs with h1 h2 h2
      · rw [hω1]; linarith
      · exact absurd (hx2_le'.trans (mem_Ici.mp h1)) (mem_Ici.mpr.mt h2)
      · rw [hω1] at *; linarith [mem_Ici.mp h2]
      · exact le_rfl
    rw [integral_indicator measurableSet_Ici, integral_indicator measurableSet_Ici] at hle
    have hc1 : ∫ x in Ici (1 / 2 : ℝ), x ∂ρ = 5 / 8 := by
      rw [setIntegral_Ici_smul_volume_Icc (by norm_num) (by norm_num) (by norm_num),
        max_eq_right (by norm_num),
        intervalIntegral.integral_congr (g := fun x ↦ 1 * x + 0) fun x _ ↦ by ring,
        integral_affine_interval]; norm_num
    have hc2 : ∫ x in Ici x2, (x - ω 1 + lam2) ∂ρ = candTwoVal ρ (ω 1) lam2 := by
      rw [candTwoVal_def, hx2]
    rw [hc1, hc2, hval, hf1] at hle; norm_num at hle
  refine ⟨hx2_gt, fun S hS hSfeas hSbelow ↦ lt_of_not_ge fun hSle ↦ ?_⟩
  have hSae := huniq S hS hSfeas hSle
  have hpos_int : 0 < ρ (Ioo (1 / 2) (min x2 2)) := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo]
    have hinter : Ioo (1 / 2 : ℝ) (min x2 2) ∩ Icc (-1) 2 = Ioo (1 / 2) (min x2 2) := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Icc, lt_min_iff]
      exact ⟨And.left, fun h ↦ ⟨h, by linarith, h.2.2.le⟩⟩
    rw [hinter, Real.volume_Ioo]
    exact ENNReal.mul_pos (by norm_num)
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hx2_gt (by norm_num : (1 / 2 : ℝ) < 2)))).ne'
  have hsub : Ioo (1 / 2 : ℝ) (min x2 2) ⊆ {x | S x ≠ TStar x} := fun x hx ↦ by
    have hSx : S x ≤ 1 := hω1 ▸ hSbelow x (hx.2.trans_le (min_le_left _ _))
    have hTx : TStar x = x + 3 / 4 := by rw [hT_eq x]; split_ifs <;> linarith [hx.1]
    intro heq; linarith [hx.1]
  exact hpos_int.ne' (measure_mono_null hsub (ae_iff.mp hSae))

/-- For the top-strike single-ReLU subproblem of `multiRelu_backwardDP_suboptimal`, the prior
expectation is `1 / 6 < 1 / 2 = fBar 1`, both Candidate 2 (`lam2 = (-4 + 2 * √10) / 3`,
`x2 = ω 1 - lam2 / 2 > 1 / 2`) and Candidate 1 (`lam1 = √3 - 1`, `x1 = ω 1 - lam1`) match
`fBar 1`, Candidate 2 is globally Monge optimal for the top-strike subproblem, and Candidate 2
achieves strictly lower transport cost than Candidate 1. -/
theorem multiRelu_backwardDP_suboptimal_step1_selects_cand2 :
    let ρ : Measure ℝ := ENNReal.ofReal (1 / 3 : ℝ) • volume.restrict (Set.Icc (-1) 2)
    let ω : Fin 2 → ℝ := ![0, 1]
    let fBar : Fin 2 → ℝ := ![419 / 384, 1 / 2]
    let lam2 : ℝ := (-4 + 2 * Real.sqrt 10) / 3
    let x2 : ℝ := ω 1 - lam2 / 2
    let lam1 : ℝ := Real.sqrt 3 - 1
    let x1 : ℝ := ω 1 - lam1
    (priorReluExpectation ρ (ω 1) = 1 / 6 ∧ priorReluExpectation ρ (ω 1) < fBar 1) ∧
      (0 < lam2 ∧ 1 / 2 < x2 ∧ candTwoVal ρ (ω 1) lam2 = fBar 1 ∧
        IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff (ω 1))
          (fun _ ↦ fBar 1) (stepShiftMap x2 lam2)) ∧
      (candOneVal ρ (ω 1) lam1 = fBar 1 ∧
        TauCeti.transportMapCost halfSqCost ρ (stepShiftMap x2 lam2) <
          TauCeti.transportMapCost halfSqCost ρ (stepShiftMap x1 lam1)) := by
  intro ρ ω fBar lam2 x2 lam1 x1
  have hprob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_smul_volume_Icc (by norm_num) (by norm_num)
  have hρ2 : TauCeti.HasFiniteMoment 2 ρ := hasFiniteMoment_two_smul_volume_Icc
  have hω1 : ω 1 = 1 := rfl; have hf1 : fBar 1 = 1 / 2 := rfl
  have hprior : priorReluExpectation ρ (ω 1) = 1 / 6 := by
    rw [priorReluExpectation_def, hω1, setIntegral_Ici_smul_volume_Icc (by norm_num) (by norm_num)
      (by norm_num), max_eq_right (by norm_num),
      intervalIntegral.integral_congr (g := fun x ↦ 1 * x + (-1)) fun x _ ↦ by ring,
      integral_affine_interval]; norm_num
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hlt10 : 3 < Real.sqrt 10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hgt10 : Real.sqrt 10 < 7 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt3 : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hgt3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlam2_pos : 0 < lam2 := by dsimp only [lam2]; linarith
  have hlam2_lt1 : lam2 < 1 := by dsimp only [lam2]; linarith
  have hx2_gt : 1 / 2 < x2 := by dsimp only [x2]; rw [hω1]; linarith
  have hlam1_pos : 0 < lam1 := by dsimp only [lam1]; linarith
  have hlam1_lt1 : lam1 < 1 := by dsimp only [lam1]; linarith
  have hlam1_lt_lam2 : lam1 < lam2 := by
    dsimp only [lam1, lam2]; nlinarith [hsq3, hsq10, hgt3, hlt10]
  have hc2 : candTwoVal ρ (ω 1) lam2 = fBar 1 := by
    rw [candTwoVal_def, hω1, setIntegral_Ici_smul_volume_Icc (by norm_num) (by norm_num)
      (by linarith), max_eq_right (by linarith),
      intervalIntegral.integral_congr (g := fun x ↦ 1 * x + (lam2 - 1)) fun x _ ↦ by ring,
      integral_affine_interval, hf1]
    dsimp only [lam2]; nlinarith [hsq10]
  have hc1 : candOneVal ρ (ω 1) lam1 = fBar 1 := by
    rw [candOneVal_def, hω1, setIntegral_Ici_smul_volume_Icc (by norm_num) (by norm_num)
      (by linarith), max_eq_right (by linarith),
      intervalIntegral.integral_congr (g := fun x ↦ 1 * x + (lam1 - 1)) fun x _ ↦ by ring,
      integral_affine_interval, hf1]
    dsimp only [lam1]; nlinarith [hsq3]
  have hrelu_step : ∀ a l : ℝ, ω 1 - l ≤ a → a ≤ ω 1 →
      ∫ x, reluPayoff (ω 1) (stepShiftMap a l x) ∂ρ = ∫ x in Ici a, (x - ω 1 + l) ∂ρ :=
    fun a l h1 h2 ↦ by
      rw [← integral_indicator measurableSet_Ici]; congr 1; ext x
      by_cases hx : a ≤ x
      · simp [stepShiftMap_def, hx, reluPayoff_def, max_eq_left (by linarith : 0 ≤ x + l - ω 1)]
        ring
      · simp [stepShiftMap_def, hx, reluPayoff_def, max_eq_right (by linarith : x - ω 1 ≤ 0)]
  have hmap2 : stepShiftMap x2 lam2 = singleReluUpMap (ω 1) lam2 :=
    funext fun x ↦ (singleReluUpMap_def (ω 1) lam2 x).symm
  have hcon2 : ∫ x, reluPayoff (ω 1) (stepShiftMap x2 lam2 x) ∂ρ = fBar 1 :=
    (hrelu_step x2 lam2 (by dsimp only [x2]; linarith) (by dsimp only [x2]; linarith)).trans
      ((candTwoVal_def ρ (ω 1) lam2).symm.trans hc2)
  have hcon1 : ∫ x, reluPayoff (ω 1) (stepShiftMap x1 lam1 x) ∂ρ = fBar 1 :=
    (hrelu_step x1 lam1 le_rfl (by dsimp only [x1]; linarith)).trans
      ((candOneVal_def ρ (ω 1) lam1).symm.trans hc1)
  have hopt2 : IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff (ω 1))
      (fun _ ↦ fBar 1) (stepShiftMap x2 lam2) := by
    rw [hmap2]; exact (singleReluUpMap_optimal hρ2 hlam2_pos.le (by rw [← hmap2]; exact hcon2)).1
  let T₂ := stepShiftMap x2 lam2; let T₁ := stepShiftMap x1 lam1
  have hint_sq : ∀ a l : ℝ, Integrable (fun x ↦ (stepShiftMap a l x - x) ^ 2 / 2) ρ := fun a l ↦
    (integrable_const (l ^ 2 / 2)).mono'
      (Measurable.aestronglyMeasurable
        ((((measurable_stepShiftMap a l).sub measurable_id).pow_const 2).div_const 2))
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity), stepShiftMap_def]
        split_ifs
        · rw [add_sub_cancel_left]
        · rw [sub_self, zero_pow two_ne_zero, zero_div]; positivity)
  have hint_relu : ∀ a l : ℝ, 0 ≤ l →
      Integrable (fun x ↦ reluPayoff (ω 1) (stepShiftMap a l x)) ρ := fun a l hl ↦
    (integrable_const (1 + l)).mono'
      ((measurable_reluPayoff (ω 1)).comp (measurable_stepShiftMap a l)).aestronglyMeasurable
      (ae_smul_volume_Icc fun x hx ↦ by
        rw [Real.norm_of_nonneg (reluPayoff_nonneg _ _), reluPayoff_def, hω1, stepShiftMap_def]
        split_ifs <;> exact max_le (by linarith [hx.2]) (by linarith))
  have hc2_int := hint_sq x2 lam2; have hc1_int := hint_sq x1 lam1
  have hr2_int := hint_relu x2 lam2 hlam2_pos.le; have hr1_int := hint_relu x1 lam1 hlam1_pos.le
  have hL1 : Integrable (fun x ↦ (T₁ x - x) ^ 2 / 2 - lam2 * reluPayoff (ω 1) (T₁ x)) ρ :=
    hc1_int.sub (hr1_int.const_mul lam2)
  have hL2 : Integrable (fun x ↦ (T₂ x - x) ^ 2 / 2 - lam2 * reluPayoff (ω 1) (T₂ x)) ρ :=
    hc2_int.sub (hr2_int.const_mul lam2)
  let g : ℝ → ℝ := fun x ↦
    ((T₁ x - x) ^ 2 / 2 - lam2 * reluPayoff (ω 1) (T₁ x)) -
      ((T₂ x - x) ^ 2 / 2 - lam2 * reluPayoff (ω 1) (T₂ x))
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ sub_nonneg.mpr <| by
    simpa only [g, T₂, hmap2] using (pointwise_lagrangian_singleRelu (ω 1) lam2 x (T₁ x)).1
      hlam2_pos.le
  have hg_int : Integrable g ρ := hL1.sub hL2
  have hg_pos : 0 < ∫ x, g x ∂ρ := by
    refine (setIntegral_le_integral (s := Ioo x2 2) hg_int (.of_forall hg_nn)).trans_lt' ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hg_nn) hg_int.integrableOn]
    have hsub : Ioo x2 2 ⊆ Function.support g ∩ Ioo x2 2 := fun x hx ↦ ⟨by
      have hne : T₁ x ≠ singleReluUpMap (ω 1) lam2 x := by
        rw [← hmap2]; simp only [T₁, stepShiftMap_def, hx.1.le, ↓reduceIte]
        split_ifs <;> linarith
      have hlt := pointwise_lagrangian_singleRelu_nonneg_strict (ω 1) lam2 x (T₁ x) hlam2_pos.le
        hx.1.ne' hne
      rw [Function.mem_support]; dsimp only [g, T₂]; rw [hmap2]; linarith, hx⟩
    refine (measure_mono hsub).trans_lt' ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo,
      show Ioo x2 2 ∩ Icc (-1) 2 = Ioo x2 2 by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Icc]
        exact ⟨And.left, fun h ↦ ⟨h, by linarith, h.2.le⟩⟩, Real.volume_Ioo]
    exact ENNReal.mul_pos (by norm_num)
      (ENNReal.ofReal_pos.mpr (by dsimp only [x2]; rw [hω1]; linarith)).ne'
  have hreal_lt : ∫ x, (T₂ x - x) ^ 2 / 2 ∂ρ < ∫ x, (T₁ x - x) ^ 2 / 2 ∂ρ := by
    have hsub_eq : ∫ x, g x ∂ρ =
        (∫ x, (T₁ x - x) ^ 2 / 2 ∂ρ - lam2 * ∫ x, reluPayoff (ω 1) (T₁ x) ∂ρ) -
          (∫ x, (T₂ x - x) ^ 2 / 2 ∂ρ - lam2 * ∫ x, reluPayoff (ω 1) (T₂ x) ∂ρ) := by
      rw [show ∫ x, g x ∂ρ = (∫ x, ((T₁ x - x) ^ 2 / 2 - lam2 * reluPayoff (ω 1) (T₁ x)) ∂ρ) -
          ∫ x, ((T₂ x - x) ^ 2 / 2 - lam2 * reluPayoff (ω 1) (T₂ x)) ∂ρ from integral_sub hL1 hL2,
        integral_sub hc1_int (hr1_int.const_mul lam2),
        integral_sub hc2_int (hr2_int.const_mul lam2), integral_const_mul, integral_const_mul]
    rw [hsub_eq, hcon1, hcon2] at hg_pos; linarith
  have hcost_eq : ∀ U : ℝ → ℝ, Integrable (fun x ↦ (U x - x) ^ 2 / 2) ρ →
      TauCeti.transportMapCost halfSqCost ρ U = ENNReal.ofReal (∫ x, (U x - x) ^ 2 / 2 ∂ρ) :=
    fun U hU ↦ by
      rw [TauCeti.transportMapCost_def,
        show (fun x ↦ halfSqCost (x, U x)) = fun x ↦ ENNReal.ofReal ((U x - x) ^ 2 / 2) from
          funext fun x ↦ by simp only [halfSqCost_def]; congr 1; ring,
        ← ofReal_integral_eq_lintegral_ofReal hU (.of_forall fun _ ↦ by positivity)]
  refine ⟨⟨hprior, by rw [hprior, hf1]; norm_num⟩, ⟨hlam2_pos, hx2_gt, hc2, hopt2⟩, ⟨hc1, ?_⟩⟩
  rw [hcost_eq T₂ hc2_int, hcost_eq T₁ hc1_int,
    ENNReal.ofReal_lt_ofReal_iff ((integral_nonneg fun _ ↦ by positivity).trans_lt hreal_lt)]
  exact hreal_lt

end MultiReluCounterexamples

/-! ### 6. Armijo `+` sign typo (`alg:step_size_test`, line 562) -/

section ArmijoTypo

/-- Replacing `-` by `+` in the Armijo sufficient-decrease inequality permits step sizes `η > 0`
that strictly increase the objective value at a point of nonzero gradient. -/
theorem armijo_plus_sign_increases :
    let L : ℝ → ℝ := fun y ↦ y ^ 2 / 2
    let y : ℝ := 1
    let g : ℝ := 1
    let α : ℝ := 1 / 2
    let η : ℝ := 5 / 2
    HasDerivAt L g y ∧
      L (y - η * g) ≤ L y + α * η * g ^ 2 ∧
      L y < L (y - η * g) ∧
      ¬ Optimization.SatisfiesArmijo (fun t : ℝ ↦ L (y - t * g)) α η := by
  intro L y g α η
  have hderiv : HasDerivAt L g y := by
    simpa [L, y, g] using (hasDerivAt_pow 2 y).div_const 2
  have hφ : HasDerivAt (fun t : ℝ ↦ L (y - t * g)) (-g ^ 2) 0 := by
    simpa [L, y, g] using
      (((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2).div_const 2 |>.congr_deriv
        (by norm_num)
  have hnot : ¬ Optimization.SatisfiesArmijo (fun t : ℝ ↦ L (y - t * g)) α η := by
    rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hφ]
    dsimp only [L, y, g, α, η]; norm_num
  exact ⟨hderiv, by dsimp only [L, y, g, α, η]; norm_num,
    by dsimp only [L, y, g, α, η]; norm_num, hnot⟩

end ArmijoTypo

end Papers.arxiv_2601_06830
