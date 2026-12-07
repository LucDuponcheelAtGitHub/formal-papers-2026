module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.TwoClusterRecovery
public import Papers.arxiv_2605_09471.ModelSelection

import PaperLib.Probability.Moments.SubgaussianTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Adaptive Two-Cluster Transfer Learning Estimator and Risk Bounds

Formalizes Algorithm 1 (`adaptable-config.tex:424-454`),
Lemma 34 (`supp-sec-4.tex:446-548`), and
Lemma 35 (`supp-sec-4.tex:552-667`, together with its note witness
and sharp repairs) from `arXiv:2605.09471v1` under standard Lean axioms.
Theorem 18 and Corollary 19 are proved in
`TwoClusterRisk.lean`.

## Source correspondence

- `JMLR-sections/adaptable-config.tex`:
  - Algorithm 1 (lines 424–454): `twoClusterPoolSubset`,
    `twoClusterCandidates`, `twoClusterAdaptiveEstimator`.
- `JMLR-supp/supp-sec-4.tex`:
  - Lemma 34 (lines 446–548):
    `threeWayValidationSelector_mse_le`.
  - Lemma 35 (lines 552–667): `arbitrarySubset_pooled_risk_le`,
    `arbitrarySubsetRisk_counterexample`, `arbitrarySubset_pooled_risk_le_of_bias_le`,
    `min_targetOnly_arbitrarySubset_risk_le`.

## Formalization notes

In `supp-sec-4.tex:574-579`, the secondary "In particular"
claim `\mathbb{E}[\|\hat{\theta}_S - \theta_0^\star\|_2^2] \le C (M_{\mathrm{cl}} + \Delta^2)`
for `|S| \ge m / 2` and `m_{\min} \ge c m` can fail when `min(b_1^2, b_2^2) > d \sigma^2`, because
`M_{\mathrm{cl}}` can equal `d \sigma^2` via target-only estimation while pooling a large source
subset retains bias `min(b_1^2, b_2^2)` (`arbitrarySubsetRisk_counterexample`). The repaired
statement holds both under `min(b_1^2, b_2^2) \le d \sigma^2`
(`arbitrarySubset_pooled_risk_le_of_bias_le`) and unconditionally for the minimum risk of `θ₀₁` and
the pooled estimator (`min_targetOnly_arbitrarySubset_risk_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Algorithm 1: Adaptive Two-Cluster Estimator -/

section AlgorithmOne

/-- Pooled candidate estimator `(1 + |S|)⁻¹ • (θ₀₁ + ∑ k ∈ S, θ₃ k)` used in Algorithm 1
(Algorithm 1, `adaptable-config.tex:436-444`). -/
def twoClusterPoolSubset {d m : ℕ} (θ₀₁ : EuclideanSpace ℝ (Fin d))
    (θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  (1 + (S.card : ℝ))⁻¹ • (θ₀₁ + ∑ k ∈ S, θ₃ k)

lemma twoClusterPoolSubset_def {d m : ℕ} (θ₀₁ : EuclideanSpace ℝ (Fin d))
    (θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) :
    twoClusterPoolSubset θ₀₁ θ₃ S = (1 + (S.card : ℝ))⁻¹ • (θ₀₁ + ∑ k ∈ S, θ₃ k) := by
  rfl

@[simp, grind =]
theorem twoClusterPoolSubset_apply {d m : ℕ} (θ₀₁ : EuclideanSpace ℝ (Fin d))
    (θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) :
    twoClusterPoolSubset θ₀₁ θ₃ S = (1 + (S.card : ℝ))⁻¹ • (θ₀₁ + ∑ k ∈ S, θ₃ k) := by
  rfl

/-- Pooling the empty source subset returns `θ₀₁`. -/
theorem twoClusterPoolSubset_empty {d m : ℕ} (θ₀₁ : EuclideanSpace ℝ (Fin d))
    (θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) :
    twoClusterPoolSubset θ₀₁ θ₃ ∅ = θ₀₁ := by
  simp

/-- Joint continuity of `twoClusterPoolSubset` in `(θ₀₁, θ₃)`. -/
@[fun_prop]
theorem continuous_twoClusterPoolSubset {d m : ℕ} (S : Finset (Fin m)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      twoClusterPoolSubset p.1 p.2 S) := by
  simp_rw [twoClusterPoolSubset_def]
  fun_prop

/-- Joint Borel measurability of `twoClusterPoolSubset` in `(θ₀₁, θ₃)`. -/
@[fun_prop]
theorem measurable_twoClusterPoolSubset {d m : ℕ} (S : Finset (Fin m)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      twoClusterPoolSubset p.1 p.2 S) :=
  (continuous_twoClusterPoolSubset S).measurable

/-- Three candidate estimators `![θ₀₁, θ̂(Ĝ₁), θ̂(Ĝ₂)]` formed in Step 4 of Algorithm 1
(Algorithm 1, `adaptable-config.tex:436-444`). -/
def twoClusterCandidates {d m : ℕ} (hd : 1 ≤ d) (θ₀₁ : EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) : Fin 3 → EuclideanSpace ℝ (Fin d) :=
  ![θ₀₁, twoClusterPoolSubset θ₀₁ θ₃ (sampleSplitClusterFirst hd θ₁ θ₂),
    twoClusterPoolSubset θ₀₁ θ₃ (sampleSplitClusterSecond hd θ₁ θ₂)]

lemma twoClusterCandidates_def {d m : ℕ} (hd : 1 ≤ d) (θ₀₁ : EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) :
    twoClusterCandidates hd θ₀₁ θ₁ θ₂ θ₃ =
      ![θ₀₁, twoClusterPoolSubset θ₀₁ θ₃ (sampleSplitClusterFirst hd θ₁ θ₂),
        twoClusterPoolSubset θ₀₁ θ₃ (sampleSplitClusterSecond hd θ₁ θ₂)] := by
  rfl

@[simp, grind =]
theorem twoClusterCandidates_apply {d m : ℕ} (hd : 1 ≤ d) (θ₀₁ : EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin 3) :
    twoClusterCandidates hd θ₀₁ θ₁ θ₂ θ₃ j =
      ![θ₀₁, twoClusterPoolSubset θ₀₁ θ₃ (sampleSplitClusterFirst hd θ₁ θ₂),
        twoClusterPoolSubset θ₀₁ θ₃ (sampleSplitClusterSecond hd θ₁ θ₂)] j := by
  rfl

/-- Composition Borel measurability of `twoClusterCandidates`. -/
theorem measurable_twoClusterCandidates_comp {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (hd : 1 ≤ d) {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)}
    {θ₁ θ₂ θ₃ : Ω → Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂) (hθ₃ : Measurable θ₃) :
    Measurable (fun ω ↦ twoClusterCandidates hd (θ₀₁ ω) (θ₁ ω) (θ₂ ω) (θ₃ ω)) := by
  rw [measurable_pi_iff]
  intro j
  simp_rw [twoClusterCandidates_apply, sampleSplitClusterSecond_def]
  fin_cases j
  · exact hθ₀₁
  · exact measurable_comp_sampleSplitClusterFirst hd hθ₁ hθ₂ (x := fun ω ↦ (θ₀₁ ω, θ₃ ω))
      (F := fun G p ↦ twoClusterPoolSubset p.1 p.2 G)
      fun G ↦ (measurable_twoClusterPoolSubset G).comp (hθ₀₁.prodMk hθ₃)
  · exact measurable_comp_sampleSplitClusterFirst hd hθ₁ hθ₂ (x := fun ω ↦ (θ₀₁ ω, θ₃ ω))
      (F := fun G p ↦ twoClusterPoolSubset p.1 p.2 Gᶜ)
      fun G ↦ (measurable_twoClusterPoolSubset Gᶜ).comp (hθ₀₁.prodMk hθ₃)

/-- Joint Borel measurability of `twoClusterCandidates` on `(θ₀₁, θ₁, θ₂, θ₃)`. -/
@[fun_prop]
theorem measurable_twoClusterCandidates {d m : ℕ} (hd : 1 ≤ d) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      twoClusterCandidates hd p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  measurable_twoClusterCandidates_comp hd measurable_fst measurable_snd.fst
    measurable_snd.snd.fst measurable_snd.snd.snd

/-- Sample-split adaptive two-cluster estimator `\widehat{\theta}_0` from Algorithm 1
(Algorithm 1, `adaptable-config.tex:424-454`). -/
def twoClusterAdaptiveEstimator {d m : ℕ} (hd : 1 ≤ d) (θ₀₁ θ₀₂ : EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  modelSelectionPick (by decide : 1 ≤ 3) (twoClusterCandidates hd θ₀₁ θ₁ θ₂ θ₃) θ₀₂

lemma twoClusterAdaptiveEstimator_def {d m : ℕ} (hd : 1 ≤ d) (θ₀₁ θ₀₂ : EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) :
    twoClusterAdaptiveEstimator hd θ₀₁ θ₀₂ θ₁ θ₂ θ₃ =
      modelSelectionPick (by decide : 1 ≤ 3) (twoClusterCandidates hd θ₀₁ θ₁ θ₂ θ₃) θ₀₂ := by
  rfl

@[simp, grind =]
theorem twoClusterAdaptiveEstimator_apply {d m : ℕ} (hd : 1 ≤ d)
    (θ₀₁ θ₀₂ : EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ θ₃ : Fin m → EuclideanSpace ℝ (Fin d)) :
    twoClusterAdaptiveEstimator hd θ₀₁ θ₀₂ θ₁ θ₂ θ₃ =
      modelSelectionPick (by decide : 1 ≤ 3) (twoClusterCandidates hd θ₀₁ θ₁ θ₂ θ₃) θ₀₂ := by
  rfl

/-- Composition Borel measurability of `twoClusterAdaptiveEstimator`. -/
theorem measurable_twoClusterAdaptiveEstimator_comp {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (hd : 1 ≤ d) {θ₀₁ θ₀₂ : Ω → EuclideanSpace ℝ (Fin d)}
    {θ₁ θ₂ θ₃ : Ω → Fin m → EuclideanSpace ℝ (Fin d)} (hθ₀₁ : Measurable θ₀₁)
    (hθ₀₂ : Measurable θ₀₂) (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂) (hθ₃ : Measurable θ₃) :
    Measurable (fun ω ↦ twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω) (θ₁ ω) (θ₂ ω) (θ₃ ω)) :=
  measurable_modelSelectionPick_comp (by decide : 1 ≤ 3)
    (measurable_twoClusterCandidates_comp hd hθ₀₁ hθ₁ hθ₂ hθ₃) hθ₀₂

/-- Joint Borel measurability of `twoClusterAdaptiveEstimator` on `(θ₀₁, θ₀₂, θ₁, θ₂, θ₃)`. -/
@[fun_prop]
theorem measurable_twoClusterAdaptiveEstimator {d m : ℕ} (hd : 1 ≤ d) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      twoClusterAdaptiveEstimator hd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  measurable_twoClusterAdaptiveEstimator_comp hd measurable_fst measurable_snd.fst
    measurable_snd.snd.fst measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd

end AlgorithmOne

/-! ### 2. Three-Way Validation Selector -/

section ValidationSelector

private lemma fin3_inf'_eq {α : Type*} [LinearOrder α] (f : Fin 3 → α) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (min (f 1) (f 2)) := by
  apply le_antisymm
  · refine le_min (Finset.inf'_le f (Finset.mem_univ 0))
      (le_min (Finset.inf'_le f (Finset.mem_univ 1)) (Finset.inf'_le f (Finset.mem_univ 2)))
  · refine (Finset.le_inf'_iff Finset.univ_nonempty f).mpr fun j _ ↦ ?_
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma log_three_lt_two_adapt : Real.log 3 < 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (3 : ℝ) < Real.exp 2 := by
    have hp := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith
  exact (Real.log_lt_log (by norm_num) h2).trans_eq (Real.log_exp 2)

/-- **Three-way validation selector (Lemma 34,
`supp-sec-4.tex:446-548`)**: whenever the validation target estimator `θ₀₂` is independent of
`(θ₀₁, θ₁, θ₂, θ₃)` and `θ₀₂ - θ₀Star` satisfies directional sub-Gaussian tail bounds `(Cτ, σ₀)`,
the selected candidate estimator achieves MSE at most twice the expected oracle minimum over the
three candidates plus the selection penalty
`32 * (msCalibConst Cτ) ^ 2 * σ₀ ^ 2 * (Real.log 3 + 1)`.
-/
theorem threeWayValidationSelector_mse_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d)
    {θ₀₁ θ₀₂ : Ω → EuclideanSpace ℝ (Fin d)}
    {θ₁ θ₂ θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₀₂ : Measurable θ₀₂)
    (hθ₁ : ∀ k, Measurable (θ₁ k)) (hθ₂ : ∀ k, Measurable (θ₂ k)) (hθ₃ : ∀ k, Measurable (θ₃ k))
    (hindep : IndepFun θ₀₂
      (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω, fun k ↦ θ₃ k ω)) P)
    {θ₀Star : EuclideanSpace ℝ (Fin d)} {Cτ σ₀ : ℝ} (hCτ : 0 < Cτ) (hσ₀ : 0 < σ₀)
    (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      P.real {ω | t < ⟪a, θ₀₂ ω - θ₀Star⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)))
    (hint : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦
      ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j -
        θ₀Star‖ ^ 2)) P) :
    Integrable (fun ω ↦ ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
        (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
          (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2 ∂P ≤
        2 * (∫ ω, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦
          ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j -
            θ₀Star‖ ^ 2) ∂P) +
          32 * (msCalibConst Cτ) ^ 2 * σ₀ ^ 2 * (Real.log 3 + 1) := by
  let Y : Ω → EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ (θ₀₁ ω, fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω, fun k ↦ θ₃ k ω)
  have hY_meas : Measurable Y :=
    hθ₀₁.prodMk ((measurable_pi_iff.mpr hθ₁).prodMk
      ((measurable_pi_iff.mpr hθ₂).prodMk (measurable_pi_iff.mpr hθ₃)))
  let μX := P.map θ₀₂
  let μY := P.map Y
  have _ : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hθ₀₂.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  have hX_tail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      μX.real {x | t < ⟪a, x - θ₀Star⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) :=
    fun a ha t ht ↦ by
      rw [Measure.real, Measure.map_apply hθ₀₂ (measurableSet_lt measurable_const (by fun_prop))]
      exact htail a ha t ht
  let cand : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin 3 → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ twoClusterCandidates hd y.1 y.2.1 y.2.2.1 y.2.2.2
  have hcand_meas : Measurable cand := measurable_twoClusterCandidates hd
  let pen : ℝ := 32 * (msCalibConst Cτ) ^ 2 * σ₀ ^ 2 * (Real.log 3 + 1)
  have hpen_nn : 0 ≤ pen := by
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have := (msCalibConst_pos Cτ).le
    positivity
  let infCand : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ := fun y ↦
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦ ‖cand y j - θ₀Star‖ ^ 2
  have hinf_meas : Measurable infCand := by
    have heq : infCand = fun y ↦ min (‖cand y 0 - θ₀Star‖ ^ 2)
        (min (‖cand y 1 - θ₀Star‖ ^ 2) (‖cand y 2 - θ₀Star‖ ^ 2)) := by
      ext y; exact fin3_inf'_eq _
    rw [heq]
    have hf : ∀ j : Fin 3, Measurable (fun y ↦ ‖cand y j - θ₀Star‖ ^ 2) := fun j ↦
      (((measurable_pi_apply j).comp hcand_meas).sub measurable_const).norm.pow_const 2
    exact (hf 0).min ((hf 1).min (hf 2))
  have hslice : ∀ y,
      ∫⁻ x, ENNReal.ofReal (‖modelSelectionPick (by decide : 1 ≤ 3) (cand y) x - θ₀Star‖ ^ 2)
          ∂μX ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (infCand y) + ENNReal.ofReal pen := fun y ↦ by
    obtain ⟨hint_y, hmse_y⟩ :=
      modelSelection_fixed_mse_le hd (by decide : 1 ≤ 3) (cand y) measurable_id hCτ hσ₀ hX_tail
    simp only [id_eq] at hint_y hmse_y
    have hmin_le : min (Real.log ((3 : ℕ) : ℝ)) (d : ℝ) + 1 ≤ Real.log 3 + 1 := by
      rw [Nat.cast_ofNat]; linarith [min_le_left (Real.log 3) (d : ℝ)]
    have hpen_step : 32 * (msCalibConst Cτ) ^ 2 * σ₀ ^ 2 *
        (min (Real.log ((3 : ℕ) : ℝ)) (d : ℝ) + 1) ≤ pen :=
      mul_le_mul_of_nonneg_left hmin_le (by positivity)
    have hle_y : ∫ x, ‖modelSelectionPick (by decide : 1 ≤ 3) (cand y) x - θ₀Star‖ ^ 2 ∂μX ≤
        2 * infCand y + pen := by
      have h1 : 2 * (Finset.univ.inf' Finset.univ_nonempty
          fun j : Fin 3 ↦ ‖cand y j - θ₀Star‖ ^ 2) = 2 * infCand y := rfl
      linarith [hmse_y]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two ((Finset.le_inf'_iff _ _).mpr
        fun _ _ ↦ sq_nonneg _)) hpen_nn]
    exact ENNReal.ofReal_le_ofReal hle_y
  let F : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d))) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (‖modelSelectionPick (by decide : 1 ≤ 3) (cand p.2) p.1 - θ₀Star‖ ^ 2)
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp
      (((measurable_modelSelectionPick_comp (by decide : 1 ≤ 3)
        (hcand_meas.comp measurable_snd) measurable_fst).sub measurable_const).norm.pow_const 2)
  have hmap_prod : P.map (fun ω ↦ (θ₀₂ ω, Y ω)) = μX.prod μY :=
    (indepFun_iff_map_prod_eq_prod_map_map hθ₀₂.aemeasurable hY_meas.aemeasurable).mp hindep
  have hY_lint : ∫⁻ y, ENNReal.ofReal (infCand y) ∂μY =
      ENNReal.ofReal (∫ ω, infCand (Y ω) ∂P) := by
    change ∫⁻ y, (ENNReal.ofReal ∘ infCand) y ∂(P.map Y) = ENNReal.ofReal (∫ ω, infCand (Y ω) ∂P)
    rw [lintegral_map (ENNReal.measurable_ofReal.comp hinf_meas) hY_meas]
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦
      (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun _ _ ↦ sq_nonneg _)).symm
  have hlint : ∫⁻ ω, ENNReal.ofReal (‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
        (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) ∂P ≤
      ENNReal.ofReal (2 * (∫ ω, infCand (Y ω) ∂P) + pen) := by
    calc ∫⁻ ω, F (θ₀₂ ω, Y ω) ∂P
        = ∫⁻ p, F p ∂(μX.prod μY) := by
            rw [← hmap_prod, lintegral_map hF_meas (hθ₀₂.prodMk hY_meas)]
      _ = ∫⁻ y, ∫⁻ x, F (x, y) ∂μX ∂μY := lintegral_prod_symm F hF_meas.aemeasurable
      _ ≤ ∫⁻ y, ENNReal.ofReal 2 * ENNReal.ofReal (infCand y) + ENNReal.ofReal pen ∂μY :=
            lintegral_mono hslice
      _ = ENNReal.ofReal 2 * (∫⁻ y, ENNReal.ofReal (infCand y) ∂μY) + ENNReal.ofReal pen := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul (ENNReal.ofReal 2)
                (by fun_prop : Measurable fun y ↦ ENNReal.ofReal (infCand y)),
              lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal (2 * (∫ ω, infCand (Y ω) ∂P) + pen) := by
            have hint_nn : 0 ≤ ∫ ω, infCand (Y ω) ∂P :=
              integral_nonneg fun ω ↦
                (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun _ _ ↦ sq_nonneg _
            rw [hY_lint, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity)
              hpen_nn]
  have hEst_meas : Measurable (fun ω ↦ ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
      (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) :=
    ((measurable_twoClusterAdaptiveEstimator_comp hd hθ₀₁ hθ₀₂
      (measurable_pi_iff.mpr hθ₁) (measurable_pi_iff.mpr hθ₂)
      (measurable_pi_iff.mpr hθ₃)).sub measurable_const).norm.pow_const 2
  have hEst_int : Integrable (fun ω ↦ ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
      (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable hEst_meas.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _)).mp (hlint.trans_lt ENNReal.ofReal_lt_top).ne
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ofReal_integral_eq_lintegral_ofReal hEst_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_le
      hlint)
  have hint_nn : 0 ≤ 2 * (∫ ω, infCand (Y ω) ∂P) + pen := by
    have : 0 ≤ ∫ ω, infCand (Y ω) ∂P :=
      integral_nonneg fun ω ↦ (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun _ _ ↦ sq_nonneg _
    positivity
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal hint_nn] at hreal
  exact ⟨hEst_int, hreal⟩

end ValidationSelector

/-! ### 3. Arbitrary Subset Pooling Risk -/

section SubsetRisk

private lemma norm_integral_sq_le_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Integrable X P)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) :
    ‖∫ ω, X ω ∂P‖ ^ 2 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  set μ : EuclideanSpace ℝ (Fin d) := ∫ ω, X ω ∂P
  have hpt : ∀ ω, 2 * ⟪X ω, μ⟫_ℝ - ‖μ‖ ^ 2 ≤ ‖X ω‖ ^ 2 := fun ω ↦ by
    have hnn : 0 ≤ ‖X ω - μ‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hnn
    linarith
  have hin_int : Integrable (fun ω ↦ ⟪X ω, μ⟫_ℝ) P :=
    ((innerSL ℝ μ).integrable_comp hX).congr
      (ae_of_all _ fun ω ↦ by simpa only [coe_innerSL_apply] using real_inner_comm (X ω) μ)
  have hin_val : ∫ ω, ⟪X ω, μ⟫_ℝ ∂P = ‖μ‖ ^ 2 := by
    have hcomm : ∫ ω, ⟪μ, X ω⟫_ℝ ∂P = ⟪μ, μ⟫_ℝ := by
      simpa only [coe_innerSL_apply] using (innerSL ℝ μ).integral_comp_comm hX
    have hcongr : ∫ ω, ⟪X ω, μ⟫_ℝ ∂P = ∫ ω, ⟪μ, X ω⟫_ℝ ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_comm _ _)
    rw [hcongr, hcomm, real_inner_self_eq_norm_sq]
  have hint_lhs : Integrable (fun ω ↦ 2 * ⟪X ω, μ⟫_ℝ - ‖μ‖ ^ 2) P :=
    (hin_int.const_mul 2).sub (integrable_const _)
  have hmono := integral_mono hint_lhs hX2 hpt
  rw [integral_sub (hin_int.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul, hin_val] at hmono
  linarith

private lemma pooledSubset_bias_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)}
    {θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (θ₀Star : EuclideanSpace ℝ (Fin d))
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) (hθ₀₁ : Measurable θ₀₁)
    (hθ₃ : ∀ k, Measurable (θ₃ k))
    (hindep : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P)
    (S : Finset (Fin m)) :
    let bias : EuclideanSpace ℝ (Fin d) := (1 + (S.card : ℝ))⁻¹ • ∑ k ∈ S, (θ k - θ₀Star)
    Integrable (fun ω ↦ ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P ≤
        8 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (S.card : ℝ)) + 2 * ‖bias‖ ^ 2 := by
  intro bias
  let W : Fin (m + 1) → Ω → EuclideanSpace ℝ (Fin d) :=
    Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)
  let T : Finset (Fin (m + 1)) := insert 0 (S.image Fin.succ)
  have h0T : (0 : Fin (m + 1)) ∉ S.image Fin.succ := by simp [Fin.succ_ne_zero]
  have hT_card : T.card = 1 + S.card := by
    rw [Finset.card_insert_of_notMem h0T, Finset.card_image_of_injective S (Fin.succ_injective m),
      add_comm]
  let s1 : ℝ := 1 + (S.card : ℝ)
  have hs1_pos : 0 < s1 := by positivity
  let noise : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ s1⁻¹ • ∑ i ∈ T, W i ω
  have hsplit : ∀ ω, twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star =
      noise ω + bias := fun ω ↦ by
    have hθ_sum : s1 • θ₀Star = θ₀Star + ∑ _k ∈ S, θ₀Star := by
      dsimp only [s1]
      rw [add_smul, one_smul, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    have hsum_W : ∑ i ∈ T, W i ω = (θ₀₁ ω - θ₀Star) + ∑ k ∈ S, (θ₃ k ω - θ k) := by
      dsimp only [T]
      rw [Finset.sum_insert h0T, Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
      rfl
    have hcancel : s1⁻¹ • (s1 • θ₀Star) = θ₀Star := by
      rw [smul_smul, inv_mul_cancel₀ hs1_pos.ne', one_smul]
    calc twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star
        = s1⁻¹ • (θ₀₁ ω + ∑ k ∈ S, θ₃ k ω) - s1⁻¹ • (s1 • θ₀Star) := by
            rw [twoClusterPoolSubset_def, hcancel]
      _ = s1⁻¹ • ((θ₀₁ ω - θ₀Star) + ∑ k ∈ S, (θ₃ k ω - θ₀Star)) := by
            rw [← smul_sub, hθ_sum, add_sub_add_comm, Finset.sum_sub_distrib]
      _ = s1⁻¹ • (((θ₀₁ ω - θ₀Star) + ∑ k ∈ S, (θ₃ k ω - θ k)) + ∑ k ∈ S, (θ k - θ₀Star)) := by
            congr 1
            rw [add_assoc, ← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by abel
      _ = noise ω + bias := by
            rw [smul_add]; simp only [noise, bias, hsum_W, s1]
  have hW_meas : ∀ i : Fin (m + 1), Measurable (W i) := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hθ₀₁.sub measurable_const
    | succ k => exact (hθ₃ k).sub measurable_const
  have hW_tail : ∀ i : Fin (m + 1), ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, W i ω⟫_ℝ) Cτ σ P := fun i a ha ↦ by
    cases i using Fin.cases with
    | zero => exact hsubg₀ a ha
    | succ k => exact hsubg₃ k a ha
  have hW_dir : ∀ i : Fin (m + 1), ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      (∫ ω, ⟪a, W i ω⟫_ℝ ∂P = 0) ∧
        ∀ t > 0, P.real {ω | t < ⟪a, W i ω⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    fun i a ha ↦ ⟨(hW_tail i a ha).integral_eq_zero,
      fun t ht ↦ (hW_tail i a ha).measureReal_gt_le ht⟩
  have hW_sq_le : ∀ i : Fin (m + 1), ∫ ω, ‖W i ω‖ ^ 2 ∂P ≤ 4 * Cτ * (d : ℝ) * σ ^ 2 := fun i ↦
    integral_norm_sq_le_of_directional_tail (hW_meas i).aestronglyMeasurable hCτ hσ (hW_dir i)
  have hcoord_tail : ∀ (i : Fin (m + 1)) (r : Fin d),
      HasCenteredSubgaussianTail (fun ω ↦ (W i ω).ofLp r) Cτ σ P := fun i r ↦ by
    have hnorm : ‖EuclideanSpace.single r (1 : ℝ)‖ = 1 := by simp
    have hsub := hW_tail i (EuclideanSpace.single r (1 : ℝ)) hnorm
    refine hsub.congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [EuclideanSpace.inner_single_left]
  have hcoord_prod_int : ∀ (i j : Fin (m + 1)) (r : Fin d),
      Integrable (fun ω ↦ (W j ω).ofLp r * (W i ω).ofLp r) P := fun i j r ↦ by
    have hsq_i := (hcoord_tail i r).integrable_sq
    have hsq_j := (hcoord_tail j r).integrable_sq
    refine (hsq_j.add hsq_i).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hW_meas j))
        |>.mul (((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
          (hW_meas i))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]; simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|(W j ω).ofLp r| - |(W i ω).ofLp r|),
        sq_abs ((W j ω).ofLp r), sq_abs ((W i ω).ofLp r)]
  have hcross_int : ∀ i j : Fin (m + 1), Integrable (fun ω ↦ ⟪W i ω, W j ω⟫_ℝ) P := fun i j ↦ by
    have hsum : (fun ω ↦ ⟪W i ω, W j ω⟫_ℝ) =
        fun ω ↦ ∑ r : Fin d, (W j ω).ofLp r * (W i ω).ofLp r := by
      ext ω; simp [PiLp.inner_apply]
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun r _ ↦ hcoord_prod_int i j r
  have hcross_zero : ∀ i j : Fin (m + 1), i ≠ j → ∫ ω, ⟪W i ω, W j ω⟫_ℝ ∂P = 0 :=
    fun i j hij ↦ by
      have hind_ij : IndepFun (W i) (W j) P := hindep.indepFun hij
      have hsum : (fun ω ↦ ⟪W i ω, W j ω⟫_ℝ) =
          fun ω ↦ ∑ r : Fin d, (W j ω).ofLp r * (W i ω).ofLp r := by
        ext ω; simp [PiLp.inner_apply]
      rw [hsum, integral_finsetSum Finset.univ fun r _ ↦ hcoord_prod_int i j r]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hcoord_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp r) :=
        ((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).measurable
      have hind_r : IndepFun (fun ω ↦ (W j ω).ofLp r) (fun ω ↦ (W i ω).ofLp r) P :=
        hind_ij.symm.comp hcoord_meas hcoord_meas
      have haesm_j : AEStronglyMeasurable (fun ω ↦ (W j ω).ofLp r) P :=
        (hcoord_meas.comp (hW_meas j)).aestronglyMeasurable
      have haesm_i : AEStronglyMeasurable (fun ω ↦ (W i ω).ofLp r) P :=
        (hcoord_meas.comp (hW_meas i)).aestronglyMeasurable
      rw [hind_r.integral_fun_mul_eq_mul_integral haesm_j haesm_i,
        (hcoord_tail j r).integral_eq_zero, zero_mul]
  have hexpand : (fun ω ↦ ‖∑ i ∈ T, W i ω‖ ^ 2) =
      fun ω ↦ ∑ i ∈ T, ∑ j ∈ T, ⟪W i ω, W j ω⟫_ℝ := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hint_sum : Integrable (fun ω ↦ ‖∑ i ∈ T, W i ω‖ ^ 2) P := by
    rw [hexpand]
    exact integrable_finsetSum T fun i _ ↦ integrable_finsetSum T fun j _ ↦ hcross_int i j
  have hsum_le : ∫ ω, ‖∑ i ∈ T, W i ω‖ ^ 2 ∂P ≤ s1 * (4 * Cτ * (d : ℝ) * σ ^ 2) := by
    rw [hexpand, integral_finsetSum T fun i _ ↦
      integrable_finsetSum T fun j _ ↦ hcross_int i j]
    have hdiag : ∀ i ∈ T,
        ∫ ω, ∑ j ∈ T, ⟪W i ω, W j ω⟫_ℝ ∂P = ∫ ω, ‖W i ω‖ ^ 2 ∂P := fun i hi ↦ by
      rw [integral_finsetSum T fun j _ ↦ hcross_int i j]
      refine (Finset.sum_eq_single i (fun j _ hji ↦ hcross_zero i j hji.symm)
        (fun hni ↦ absurd hi hni)).trans ?_
      exact integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_self_eq_norm_sq _)
    rw [Finset.sum_congr rfl hdiag]
    calc ∑ i ∈ T, ∫ ω, ‖W i ω‖ ^ 2 ∂P
        ≤ ∑ _i ∈ T, 4 * Cτ * (d : ℝ) * σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hW_sq_le i
      _ = s1 * (4 * Cτ * (d : ℝ) * σ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hT_card]; dsimp only [s1]; push_cast; ring
  have hnoise_eq : (fun ω ↦ ‖noise ω‖ ^ 2) =
      fun ω ↦ s1⁻¹ ^ 2 * ‖∑ i ∈ T, W i ω‖ ^ 2 := by
    ext ω; dsimp only [noise]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs1_pos.le), mul_pow]
  have hint_noise : Integrable (fun ω ↦ ‖noise ω‖ ^ 2) P := by
    rw [hnoise_eq]; exact hint_sum.const_mul (s1⁻¹ ^ 2)
  have hnoise_le : ∫ ω, ‖noise ω‖ ^ 2 ∂P ≤ 4 * Cτ * (d : ℝ) * σ ^ 2 / s1 := by
    rw [hnoise_eq, integral_const_mul]
    calc s1⁻¹ ^ 2 * ∫ ω, ‖∑ i ∈ T, W i ω‖ ^ 2 ∂P
        ≤ s1⁻¹ ^ 2 * (s1 * (4 * Cτ * (d : ℝ) * σ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = 4 * Cτ * (d : ℝ) * σ ^ 2 / s1 := by field_simp [hs1_pos.ne']
  have hpt : ∀ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ≤
      2 * ‖noise ω‖ ^ 2 + 2 * ‖bias‖ ^ 2 := fun ω ↦ by
    rw [hsplit ω]
    have htri : ‖noise ω + bias‖ ≤ ‖noise ω‖ + ‖bias‖ := norm_add_le _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖noise ω‖ - ‖bias‖)]
  have hmeas_lhs : Measurable (fun ω ↦
      ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) :=
    (((measurable_twoClusterPoolSubset S).comp (hθ₀₁.prodMk (measurable_pi_iff.mpr hθ₃))).sub
      measurable_const).norm.pow_const 2
  have hint_lhs : Integrable (fun ω ↦
      ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) P :=
    ((hint_noise.const_mul 2).add (integrable_const (2 * ‖bias‖ ^ 2))).mono'
      hmeas_lhs.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hint_lhs, (integral_mono hint_lhs ((hint_noise.const_mul 2).add
    (integrable_const (2 * ‖bias‖ ^ 2))) hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hint_noise.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    show 8 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (S.card : ℝ)) =
      2 * (4 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (S.card : ℝ))) by ring]
  dsimp only [s1] at hnoise_le
  linarith

private lemma clusterSubset_pooled_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)}
    {θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {μ_c θ₀Star : EuclideanSpace ℝ (Fin d)}
    {θ : Fin m → EuclideanSpace ℝ (Fin d)} (S : Finset (Fin m))
    (hθ_c : ∀ k ∈ S, θ k = μ_c) (hθ₀₁ : Measurable θ₀₁) (hθ₃ : ∀ k, Measurable (θ₃ k))
    (hindep : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P) :
    Integrable (fun ω ↦ ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P ≤
        8 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (S.card : ℝ)) + 2 * ‖θ₀Star - μ_c‖ ^ 2 := by
  obtain ⟨hint, hle⟩ := pooledSubset_bias_risk_le θ₀Star θ hθ₀₁ hθ₃ hindep hCτ hσ hsubg₀ hsubg₃ S
  refine ⟨hint, hle.trans ?_⟩
  have hsum : ∑ k ∈ S, (θ k - θ₀Star) = (S.card : ℝ) • (μ_c - θ₀Star) := by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hθ_c k hk], Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have hs1 : (0 : ℝ) < 1 + (S.card : ℝ) := by positivity
  have hbias_le : ‖(1 + (S.card : ℝ))⁻¹ • ∑ k ∈ S, (θ k - θ₀Star)‖ ≤ ‖θ₀Star - μ_c‖ := by
    rw [hsum, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [← div_eq_inv_mul, div_le_one hs1]
    linarith
  have hsq : ‖(1 + (S.card : ℝ))⁻¹ • ∑ k ∈ S, (θ k - θ₀Star)‖ ^ 2 ≤ ‖θ₀Star - μ_c‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbias_le 2
  linarith

/-- **Arbitrary subset pooling risk (Lemma 35,
`supp-sec-4.tex:552-667`)**: for any source subset `S : Finset (Fin m)`, the pooled estimator
`twoClusterPoolSubset` has square-integrable estimation error with MSE bounded by
`8 * Cτ * d * σ^2 / (1 + |S|) + 4 * min (‖θ₀Star - μ₁‖^2) (‖θ₀Star - μ₂‖^2) + 4 * ‖μ₁ - μ₂‖^2`.
-/
theorem arbitrarySubset_pooled_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} (G₁ : Finset (Fin m))
    {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)} {θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    (hθ₀₁ : Measurable θ₀₁) (hθ₃ : ∀ k, Measurable (θ₃ k))
    (hindep : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P)
    (S : Finset (Fin m)) :
    Integrable (fun ω ↦ ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P ≤
        8 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (S.card : ℝ)) +
          4 * min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2) + 4 * ‖μ₁ - μ₂‖ ^ 2 := by
  obtain ⟨hint, hle⟩ := pooledSubset_bias_risk_le θ₀Star θ hθ₀₁ hθ₃ hindep hCτ hσ hsubg₀ hsubg₃ S
  refine ⟨hint, hle.trans ?_⟩
  let S₁ : Finset (Fin m) := S.filter (· ∈ G₁)
  let S₂ : Finset (Fin m) := S.filter (· ∉ G₁)
  have hcard : S₁.card + S₂.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (· ∈ G₁)
  have hS₁_le : (S₁.card : ℝ) ≤ S.card := by exact_mod_cast Nat.le_of_add_right_le hcard.le
  have hS₂_le : (S₂.card : ℝ) ≤ S.card := by exact_mod_cast Nat.le_of_add_left_le hcard.le
  have hsum : ∑ k ∈ S, (θ k - θ₀Star) =
      (S₁.card : ℝ) • (μ₁ - θ₀Star) + (S₂.card : ℝ) • (μ₂ - θ₀Star) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ G₁)]
    congr 1
    · rw [Finset.sum_congr rfl fun k hk ↦ by rw [hθ₁ k (Finset.mem_filter.mp hk).2],
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    · rw [Finset.sum_congr rfl fun k hk ↦ by rw [hθ₂ k (Finset.mem_filter.mp hk).2],
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  set bias : EuclideanSpace ℝ (Fin d) := (1 + (S.card : ℝ))⁻¹ • ∑ k ∈ S, (θ k - θ₀Star)
  have hs1 : (0 : ℝ) < 1 + (S.card : ℝ) := by positivity
  have hbias_le : ‖bias‖ ≤ min ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ + ‖μ₁ - μ₂‖ := by
    rcases le_total ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ with h12 | h21
    · have heq : ∑ k ∈ S, (θ k - θ₀Star) =
          (S.card : ℝ) • (μ₁ - θ₀Star) + (S₂.card : ℝ) • (μ₂ - μ₁) := by
        rw [hsum, ← hcard, Nat.cast_add, add_smul, add_assoc, ← smul_add,
          add_comm (μ₁ - θ₀Star), sub_add_sub_cancel]
      have htri : ‖bias‖ ≤ ((S.card : ℝ) / (1 + (S.card : ℝ))) * ‖μ₁ - θ₀Star‖ +
          ((S₂.card : ℝ) / (1 + (S.card : ℝ))) * ‖μ₂ - μ₁‖ := by
        dsimp only [bias]
        rw [heq, smul_add, smul_smul, smul_smul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
      rw [min_eq_left h12]
      rw [norm_sub_rev μ₁ θ₀Star, norm_sub_rev μ₂ μ₁] at htri
      have hd1 : (S.card : ℝ) / (1 + (S.card : ℝ)) ≤ 1 := (div_le_one hs1).mpr (by linarith)
      have hd2 : (S₂.card : ℝ) / (1 + (S.card : ℝ)) ≤ 1 := (div_le_one hs1).mpr (by linarith)
      nlinarith [norm_nonneg (θ₀Star - μ₁), norm_nonneg (μ₁ - μ₂)]
    · have heq : ∑ k ∈ S, (θ k - θ₀Star) =
          (S.card : ℝ) • (μ₂ - θ₀Star) + (S₁.card : ℝ) • (μ₁ - μ₂) := by
        rw [hsum, ← hcard, Nat.cast_add, add_smul,
          add_right_comm ((S₁.card : ℝ) • (μ₂ - θ₀Star)), ← smul_add,
          add_comm (μ₂ - θ₀Star), sub_add_sub_cancel, add_comm]
      have htri : ‖bias‖ ≤ ((S.card : ℝ) / (1 + (S.card : ℝ))) * ‖μ₂ - θ₀Star‖ +
          ((S₁.card : ℝ) / (1 + (S.card : ℝ))) * ‖μ₁ - μ₂‖ := by
        dsimp only [bias]
        rw [heq, smul_add, smul_smul, smul_smul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
      rw [min_eq_right h21]
      rw [norm_sub_rev μ₂ θ₀Star] at htri
      have hd1 : (S.card : ℝ) / (1 + (S.card : ℝ)) ≤ 1 := (div_le_one hs1).mpr (by linarith)
      have hd2 : (S₁.card : ℝ) / (1 + (S.card : ℝ)) ≤ 1 := (div_le_one hs1).mpr (by linarith)
      nlinarith [norm_nonneg (θ₀Star - μ₂), norm_nonneg (μ₁ - μ₂)]
  have hmin_sq : (min ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖) ^ 2 =
      min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2) := by
    rcases le_total ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ with h12 | h21
    · rw [min_eq_left h12, min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h12 2)]
    · rw [min_eq_right h21, min_eq_right (pow_le_pow_left₀ (norm_nonneg _) h21 2)]
  have hsq : ‖bias‖ ^ 2 ≤ 2 * min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2) + 2 * ‖μ₁ - μ₂‖ ^ 2 := by
    rw [← hmin_sq]
    have hpow := pow_le_pow_left₀ (norm_nonneg bias) hbias_le 2
    nlinarith [sq_nonneg (min ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ - ‖μ₁ - μ₂‖)]
  linarith

/-- **Counterexample to the secondary "In particular" claim in Lemma 35
(`supp-sec-4.tex:574-579`)**: even on a balanced (`m_min = m / 2`), homogeneous (`Δ = 0`),
isotropic Gaussian two-cluster model (`d = 1`, `m ≥ 2`) with `S = Finset.univ` (`|S| = m ≥ m / 2`),
both `twoClusterOracleBenchmark` and `twoClusterOracleRateMin` vanish as `1 / N` while the pooled
MSE remains bounded below by `(m / (1 + m)) ^ 2 ≥ 4 / 9`. -/
theorem arbitrarySubsetRisk_counterexample (m : ℕ) (hm : 2 ≤ m) :
    ∀ {C : ℝ}, 0 < C →
      ∃ (N : ℕ) (G₁ S : Finset (Fin m))
        (μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin 1)) (θ : Fin m → EuclideanSpace ℝ (Fin 1))
        (P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin 1))),
        1 ≤ N ∧
        (1 / 3 : ℝ) * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ) ∧
        (Even m → (1 / 2 : ℝ) * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ)) ∧
        (m : ℝ) / 2 ≤ (S.card : ℝ) ∧
        (∀ k ∈ G₁, θ k = μ₁) ∧ (∀ k ∉ G₁, θ k = μ₂) ∧
        IsProbabilityMeasure P ∧
        iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin 1))
          (Fin.cases (fun ω ↦ ω 0 - θ₀Star) (fun k ω ↦ ω k.succ - θ k)) P ∧
        (∀ a : EuclideanSpace ℝ (Fin 1), ‖a‖ = 1 →
          HasCenteredSubgaussianTail (fun ω ↦ ⟪a, ω 0 - θ₀Star⟫_ℝ)
            (1 / 2) (1 / Real.sqrt (N : ℝ)) P) ∧
        (∀ k (a : EuclideanSpace ℝ (Fin 1)), ‖a‖ = 1 →
          HasCenteredSubgaussianTail (fun ω ↦ ⟪a, ω k.succ - θ k⟫_ℝ)
            (1 / 2) (1 / Real.sqrt (N : ℝ)) P) ∧
        Integrable (fun ω ↦ ‖twoClusterPoolSubset (ω 0) (fun k ↦ ω k.succ) S - θ₀Star‖ ^ 2) P ∧
        C * (twoClusterOracleBenchmark 1 m N 1 ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ + ‖μ₁ - μ₂‖ ^ 2) <
          ∫ ω, ‖twoClusterPoolSubset (ω 0) (fun k ↦ ω k.succ) S - θ₀Star‖ ^ 2 ∂P ∧
        C * (twoClusterOracleRateMin 1 m N 1 ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ + ‖μ₁ - μ₂‖ ^ 2) <
          ∫ ω, ‖twoClusterPoolSubset (ω 0) (fun k ↦ ω k.succ) S - θ₀Star‖ ^ 2 ∂P := by
  intro C hC
  let N : ℕ := Nat.ceil (3 * C) + 1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let G₁ : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < m / 2
  let S : Finset (Fin m) := Finset.univ
  let μ₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let μ₂ : EuclideanSpace ℝ (Fin 1) := μ₁
  let θ₀Star : EuclideanSpace ℝ (Fin 1) := 0
  let θ : Fin m → EuclideanSpace ℝ (Fin 1) := fun _ ↦ μ₁
  let θ_ext : Fin (m + 1) → EuclideanSpace ℝ (Fin 1) := Fin.cases θ₀Star θ
  let P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) :=
    Measure.pi fun j ↦ multivariateGaussian (θ_ext j)
      (((1 : ℝ) ^ 2 / (N : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hG₁_card : G₁.card = m / 2 := by
    have heq : G₁ = Finset.map ⟨fun i : Fin (m / 2) ↦ (⟨i.1, by omega⟩ : Fin m),
        fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩ Finset.univ := by
      ext k
      simp only [G₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by subst hi; exact i.2⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hmin_eq : twoClusterMinSize m G₁ = m / 2 := by
    rw [twoClusterMinSize_def, hG₁_card, min_eq_left (by omega)]
  have hbal3 : (1 / 3 : ℝ) * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ) := by
    rw [hmin_eq]
    have hnat : m ≤ 3 * (m / 2) := by omega
    have hcast : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hbal_even : Even m → (1 / 2 : ℝ) * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ) := by
    rintro ⟨k, hk⟩
    rw [hmin_eq]
    have hnat : m = 2 * (m / 2) := by omega
    have hcast : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hS_card : (m : ℝ) / 2 ≤ (S.card : ℝ) := by
    simp only [S, Finset.card_univ, Fintype.card_fin]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hθ_ball : θ_ext ∈ biasBall 1 m (fun _ ↦ 1) := fun k ↦ by
    simp [θ_ext, θ, μ₁, θ₀Star]
  have hP_mem : P ∈ transferClass 1 m (fun _ ↦ 1) (fun _ ↦ N) 1 (1 / 2) :=
    multivariateGaussian_pi_mem_transferClass hθ_ball zero_lt_one le_rfl (fun _ ↦ hN1)
  have hmean_j : ∀ j : Fin (m + 1), ∫ ω, ω j ∂P = θ_ext j := fun j ↦ by
    let cov := ((1 : ℝ) ^ 2 / (N : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hmp : MeasurePreserving (Function.eval j) P (multivariateGaussian (θ_ext j) cov) :=
      measurePreserving_eval (fun i ↦ multivariateGaussian (θ_ext i) cov) j
    have heq : (∫ ω, ω j ∂P) = ∫ x, x ∂(P.map (Function.eval j)) :=
      (integral_map (μ := P) (φ := Function.eval j) (f := id)
        (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id).symm
    rw [heq, hmp.map_eq]
    exact integral_id_multivariateGaussian
  have hsubg_j : ∀ j (a : EuclideanSpace ℝ (Fin 1)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, ω j - θ_ext j⟫_ℝ)
        (1 / 2) (1 / Real.sqrt (N : ℝ)) P := fun j a ha ↦ by
    simpa only [hmean_j j] using hasCenteredSubgaussianTail_inner_of_mem_transferClass hP_mem j ha
  have hindep : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin 1))
      (Fin.cases (fun ω ↦ ω 0 - θ₀Star) (fun k ω ↦ ω k.succ - θ k)) P := by
    have hpi : iIndepFun (fun j (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) ↦ ω j) P :=
      iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
    have hcongr : Fin.cases
        (motive := fun _ ↦ (Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
        (fun ω ↦ ω 0 - θ₀Star) (fun k ω ↦ ω k.succ - θ k) = fun j ω ↦ ω j - θ_ext j := by
      ext j ω
      cases j using Fin.cases with
      | zero => rfl
      | succ k => rfl
    rw [hcongr]
    exact hpi.comp (fun j x ↦ x - θ_ext j) fun _ ↦ measurable_id.sub measurable_const
  obtain ⟨hint_sq, _⟩ := arbitrarySubset_pooled_risk_le (P := P) G₁
    (θ₀₁ := fun ω ↦ ω 0) (θ₃ := fun k ω ↦ ω k.succ) (μ₁ := μ₁) (μ₂ := μ₂) (θ₀Star := θ₀Star)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (measurable_pi_apply 0) (fun k ↦ measurable_pi_apply k.succ)
    hindep (by norm_num) (div_pos zero_lt_one (Real.sqrt_pos.mpr hN_pos))
    (hsubg_j 0) (fun k ↦ hsubg_j k.succ) S
  have hint_coord : ∀ j : Fin (m + 1), Integrable (fun ω ↦ ω j) P := fun j ↦
    integrable_coord_of_mem_transferClass hP_mem j
  have hint_pool : Integrable (fun ω ↦ twoClusterPoolSubset (ω 0) (fun k ↦ ω k.succ) S) P := by
    simp_rw [twoClusterPoolSubset_def]
    exact ((hint_coord 0).add (integrable_finsetSum S fun k _ ↦ hint_coord k.succ)).smul
      (1 + (S.card : ℝ))⁻¹
  have hint_val : ∫ ω, twoClusterPoolSubset (ω 0) (fun k ↦ ω k.succ) S ∂P =
      ((m : ℝ) / (1 + (m : ℝ))) • μ₁ := by
    simp_rw [twoClusterPoolSubset_def]
    rw [integral_smul, integral_add (hint_coord 0)
        (integrable_finsetSum S fun k _ ↦ hint_coord k.succ),
      integral_finsetSum S fun k _ ↦ hint_coord k.succ, hmean_j 0]
    have hθ_sum : ∑ k ∈ S, ∫ ω, ω k.succ ∂P = (m : ℝ) • μ₁ := by
      simp_rw [hmean_j]
      change ∑ _k ∈ S, μ₁ = (m : ℝ) • μ₁
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℝ]
    rw [hθ_sum, show θ_ext 0 = 0 from rfl, zero_add, smul_smul, Finset.card_univ,
      Fintype.card_fin, div_eq_inv_mul]
  have hnorm_pool : ‖∫ ω, twoClusterPoolSubset (ω 0) (fun k ↦ ω k.succ) S ∂P‖ ^ 2 =
      ((m : ℝ) / (1 + (m : ℝ))) ^ 2 := by
    rw [hint_val, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hμ₁ : ‖μ₁‖ = 1 := by simp [μ₁]
    rw [hμ₁, mul_one]
  have hmse_ge : ((m : ℝ) / (1 + (m : ℝ))) ^ 2 ≤
      ∫ ω, ‖twoClusterPoolSubset (ω 0) (fun k ↦ ω k.succ) S - θ₀Star‖ ^ 2 ∂P := by
    simpa only [θ₀Star, sub_zero, hnorm_pool] using
      norm_integral_sq_le_integral_norm_sq hint_pool (by simpa [θ₀Star] using hint_sq)
  have hm_ratio : (2 / 3 : ℝ) ≤ (m : ℝ) / (1 + (m : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hfour_ninths : (4 / 9 : ℝ) ≤
      ∫ ω, ‖twoClusterPoolSubset (ω 0) (fun k ↦ ω k.succ) S - θ₀Star‖ ^ 2 ∂P := by
    have hsq : (2 / 3 : ℝ) ^ 2 ≤ ((m : ℝ) / (1 + (m : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hm_ratio 2
    linarith
  have hb₁ : ‖θ₀Star - μ₁‖ = 1 := by simp [θ₀Star, μ₁]
  have hΔ : ‖μ₁ - μ₂‖ ^ 2 = 0 := by simp [μ₂]
  have hbench_le : twoClusterOracleBenchmark 1 m N 1 1 1 ≤ 1 / (N : ℝ) := by
    rw [twoClusterOracleBenchmark_def]
    exact (min_le_left _ _).trans_eq (by ring)
  have hrate_le : twoClusterOracleRateMin 1 m N 1 1 1 ≤ 1 / (N : ℝ) := by
    rw [twoClusterOracleRateMin_def]
    exact (min_le_left _ _).trans_eq (by ring)
  have hCN : C * (1 / (N : ℝ)) < 4 / 9 := by
    have hceil : 3 * C < (N : ℝ) := by
      have : 3 * C ≤ (Nat.ceil (3 * C) : ℝ) := Nat.le_ceil _
      push_cast [N]; linarith
    have h1 : C / (N : ℝ) < 1 / 3 := by
      rw [div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    rw [mul_one_div]; linarith
  refine ⟨N, G₁, S, μ₁, μ₂, θ₀Star, θ, P, hN1, hbal3, hbal_even, hS_card,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, hP_prob, hindep, hsubg_j 0, fun k ↦ hsubg_j k.succ,
    hint_sq, ?_, ?_⟩ <;>
    { rw [hb₁, hΔ, add_zero]
      linarith [mul_le_mul_of_nonneg_left hbench_le hC.le,
        mul_le_mul_of_nonneg_left hrate_le hC.le] }

/-- **First sharp repair of Lemma 35 (`supp-sec-4.tex:574-579`)**:
under `|S| ≥ c_s * m`, `m_min ≥ c_bal * m`, `1 ≤ m`, and small-bias condition
`min (‖θ₀Star - μ₁‖^2) (‖θ₀Star - μ₂‖^2) ≤ d * σ^2`, the pooled MSE is bounded by
`(8 * Cτ / min c_s c_bal + 4) * (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
‖μ₁ - μ₂‖^2)`. -/
theorem arbitrarySubset_pooled_risk_le_of_bias_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} (hm : 1 ≤ m) (G₁ : Finset (Fin m))
    {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)} {θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    (hθ₀₁ : Measurable θ₀₁) (hθ₃ : ∀ k, Measurable (θ₃ k))
    (hindep : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P)
    (S : Finset (Fin m)) {c_s c_bal : ℝ} (hc_s : 0 < c_s)
    (hs : c_s * (m : ℝ) ≤ (S.card : ℝ)) (hc_bal : 0 < c_bal)
    (_hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    (hbias : min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2) ≤ (d : ℝ) * σ ^ 2) :
    Integrable (fun ω ↦ ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P ≤
        (8 * Cτ / min c_s c_bal + 4) *
          (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ + ‖μ₁ - μ₂‖ ^ 2) := by
  obtain ⟨hint, hle⟩ := arbitrarySubset_pooled_risk_le G₁ hθ₁ hθ₂ hθ₀₁ hθ₃ hindep hCτ hσ
    hsubg₀ hsubg₃ S
  refine ⟨hint, hle.trans ?_⟩
  set c : ℝ := min c_s c_bal
  have hc_pos : 0 < c := lt_min hc_s hc_bal
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcm_le : c * (m : ℝ) ≤ 1 + (S.card : ℝ) := by
    have hc_le : c ≤ c_s := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hc_le hm_pos.le]
  have hvar_le : 8 * Cτ * (d : ℝ) * σ ^ 2 / (1 + (S.card : ℝ)) ≤
      (8 * Cτ / c) * ((d : ℝ) * σ ^ 2 / (m : ℝ)) := by
    rw [show (8 * Cτ / c) * ((d : ℝ) * σ ^ 2 / (m : ℝ)) =
        8 * Cτ * (d : ℝ) * σ ^ 2 / (c * (m : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos hm_pos) hcm_le
  set B : ℝ := min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2)
  have hB_nn : 0 ≤ B := le_min (sq_nonneg _) (sq_nonneg _)
  have hcore : (8 * Cτ / c) * ((d : ℝ) * σ ^ 2 / (m : ℝ)) + 4 * B ≤
      (8 * Cτ / c + 4) * twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ := by
    rw [twoClusterOracleRateMin_def, Nat.cast_one, div_one, mul_one]
    have h_mul_min :
        (8 * Cτ / c + 4) * min ((d : ℝ) * σ ^ 2) ((d : ℝ) * σ ^ 2 / (m : ℝ) + B) =
          min ((8 * Cτ / c + 4) * ((d : ℝ) * σ ^ 2))
            ((8 * Cτ / c + 4) * ((d : ℝ) * σ ^ 2 / (m : ℝ) + B)) :=
      mul_min_of_nonneg _ _ (by positivity)
    rw [h_mul_min]
    refine le_min ?_ ?_
    · have hdiv_le : (d : ℝ) * σ ^ 2 / (m : ℝ) ≤ (d : ℝ) * σ ^ 2 :=
        div_le_self (by positivity) hm_ge1
      have : (8 * Cτ / c) * ((d : ℝ) * σ ^ 2 / (m : ℝ)) ≤ (8 * Cτ / c) * ((d : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      linarith
    · have h1 : 0 ≤ (8 * Cτ / c) * B := by positivity
      have h2' : 0 ≤ 4 * ((d : ℝ) * σ ^ 2 / (m : ℝ)) := by positivity
      linarith
  have hΔ : 4 * ‖μ₁ - μ₂‖ ^ 2 ≤ (8 * Cτ / c + 4) * ‖μ₁ - μ₂‖ ^ 2 := by
    have : 0 ≤ (8 * Cτ / c) * ‖μ₁ - μ₂‖ ^ 2 := by positivity
    linarith
  linarith

/-- **Second sharp repair of Lemma 35 (`supp-sec-4.tex:574-579`)**:
without any bias assumption, the smaller of the target-only MSE and the arbitrary-subset pooled MSE
is bounded by `(8 * Cτ / min c_s c_bal + 4) * (twoClusterOracleRateMin ... + ‖μ₁ - μ₂‖^2)`. -/
theorem min_targetOnly_arbitrarySubset_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} (hm : 1 ≤ m) (G₁ : Finset (Fin m))
    {θ₀₁ : Ω → EuclideanSpace ℝ (Fin d)} {θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    (hθ₀₁ : Measurable θ₀₁) (hθ₃ : ∀ k, Measurable (θ₃ k))
    (hindep : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P)
    (S : Finset (Fin m)) {c_s c_bal : ℝ} (hc_s : 0 < c_s)
    (hs : c_s * (m : ℝ) ≤ (S.card : ℝ)) (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ)) :
    Integrable (fun ω ↦ ‖θ₀₁ ω - θ₀Star‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2) P ∧
      min (∫ ω, ‖θ₀₁ ω - θ₀Star‖ ^ 2 ∂P)
          (∫ ω, ‖twoClusterPoolSubset (θ₀₁ ω) (fun k ↦ θ₃ k ω) S - θ₀Star‖ ^ 2 ∂P) ≤
        (8 * Cτ / min c_s c_bal + 4) *
          (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ + ‖μ₁ - μ₂‖ ^ 2) := by
  have hdir₀ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      (∫ ω, ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ ∂P = 0) ∧
        ∀ t > 0, P.real {ω | t < ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    fun a ha ↦ ⟨(hsubg₀ a ha).integral_eq_zero, fun t ht ↦ (hsubg₀ a ha).measureReal_gt_le ht⟩
  have hint₀ : Integrable (fun ω ↦ ‖θ₀₁ ω - θ₀Star‖ ^ 2) P :=
    integrable_norm_sq_of_directional_tail (hθ₀₁.sub measurable_const).aestronglyMeasurable
      hCτ hσ hdir₀
  have hle₀ : ∫ ω, ‖θ₀₁ ω - θ₀Star‖ ^ 2 ∂P ≤ 4 * Cτ * (d : ℝ) * σ ^ 2 :=
    integral_norm_sq_le_of_directional_tail (hθ₀₁.sub measurable_const).aestronglyMeasurable
      hCτ hσ hdir₀
  obtain ⟨hintS, _⟩ := arbitrarySubset_pooled_risk_le G₁ hθ₁ hθ₂ hθ₀₁ hθ₃ hindep hCτ hσ
    hsubg₀ hsubg₃ S
  refine ⟨hint₀, hintS, ?_⟩
  by_cases hbias : min (‖θ₀Star - μ₁‖ ^ 2) (‖θ₀Star - μ₂‖ ^ 2) ≤ (d : ℝ) * σ ^ 2
  · exact (min_le_right _ _).trans
      ((arbitrarySubset_pooled_risk_le_of_bias_le hm G₁ hθ₁ hθ₂ hθ₀₁ hθ₃ hindep hCτ hσ
        hsubg₀ hsubg₃ S hc_s hs hc_bal hbal hbias).2)
  · push Not at hbias
    have hc_pos : 0 < min c_s c_bal := lt_min hc_s hc_bal
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hc_bal_le : c_bal ≤ 1 / 2 := by
      have h2 : (2 : ℝ) * (twoClusterMinSize m G₁ : ℝ) ≤ m := by
        exact_mod_cast twoClusterMinSize_le_half m G₁
      nlinarith
    have hc_le : min c_s c_bal ≤ 1 / 2 := (min_le_right _ _).trans hc_bal_le
    have hconst : 4 * Cτ ≤ 8 * Cτ / min c_s c_bal + 4 := by
      have hdiv : 2 ≤ 1 / min c_s c_bal := (le_div_iff₀ hc_pos).mpr (by linarith)
      have hmul : 16 * Cτ ≤ 8 * Cτ / min c_s c_bal := by
        rw [show 8 * Cτ / min c_s c_bal = 8 * Cτ * (1 / min c_s c_bal) by ring]
        nlinarith
      linarith
    have hrate : twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ =
        (d : ℝ) * σ ^ 2 := by
      rw [twoClusterOracleRateMin_def, Nat.cast_one, div_one, mul_one]
      exact min_eq_left (by nlinarith [show 0 ≤ (d : ℝ) * σ ^ 2 / (m : ℝ) by positivity])
    refine (min_le_left _ _).trans (hle₀.trans ?_)
    rw [hrate]
    have h1 : 4 * Cτ * ((d : ℝ) * σ ^ 2) ≤ (8 * Cτ / min c_s c_bal + 4) * ((d : ℝ) * σ ^ 2) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    have h2 : 0 ≤ (8 * Cτ / min c_s c_bal + 4) * ‖μ₁ - μ₂‖ ^ 2 := by positivity
    linarith

end SubsetRisk

end Papers.arxiv_2605_09471

end
