module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17232.TrainingLosses
public import Papers.arxiv_2605_17232.UniformCoupling

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Early-Stopping Total-Variation Bounds and IPM Triangle Helpers

Diagonal-dominance total-variation estimates, early-stopping error bounds for uniform and masked
discrete diffusion forward processes, and integral probability metric (IPM) triangle and TV-to-IPM
comparison inequalities for `arXiv:2605.17232v5` under standard Lean
axioms.

## Main results

* `Papers.arxiv_2605_17232.tvDistVec_le_one_sub_of_ge_mul`,
  `Papers.arxiv_2605_17232.one_sub_exp_neg_mul_le`: diagonal-dominance TV bound and elementary
  exponential inequality.
* `Papers.arxiv_2605_17232.measureReal_coupledX_zero_ne_coupledX_le`,
  `Papers.arxiv_2605_17232.tvDistVec_forwardMarginal_uniform_early_stop_le_one_sub_pow`,
  `Papers.arxiv_2605_17232.tvDistVec_forwardMarginal_uniform_early_stop_le_one_sub_exp`,
  `Papers.arxiv_2605_17232.tvDistVec_forwardMarginal_uniform_early_stop_le`: early-stopping TV
  bounds under uniform transition.
* `Papers.arxiv_2605_17232.tvDistVec_forwardMarginal_masked_early_stop_le_one_sub_exp`,
  `Papers.arxiv_2605_17232.tvDistVec_forwardMarginal_masked_early_stop_le`: early-stopping TV
  bounds under masked transition.
* `Papers.arxiv_2605_17232.ipmDist_triangle`,
  `Papers.arxiv_2605_17232.ipmDist_le_two_mul_tvDistVec`,
  `Papers.arxiv_2605_17232.ipmDist_le_two_mul_tvDistVec_of_osc`: IPM triangle inequality and
  sup-norm / oscillation-bounded TV-to-IPM bounds.

## References

* `main.tex` (`arXiv:2605.17232v5`): `Eq. (49)` (`main.tex:1072`),
  `Lemma G.2` (`main.tex:1862-1867`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix ENNReal NNReal Papers.arxiv_2605_17232
open MeasureTheory ProbabilityTheory Set

/-! ### 1. Diagonal-dominance TV helper and elementary exponential bound -/

section TVDiagonalDominance

/-- Diagonal-dominance total-variation bound: if `p₀, q` are probability distributions on a finite
state space and `α * p₀ x ≤ q x` for all `x`, then `tvDistVec p₀ q ≤ 1 - α`. -/
theorem tvDistVec_le_one_sub_of_ge_mul {Ω : Type*} [Fintype Ω] {p₀ q : Ω → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (hq : ProbabilityTheory.IsProbDist q)
    {α : ℝ} (hdom : ∀ x, α * p₀ x ≤ q x) :
    ProbabilityTheory.tvDistVec p₀ q ≤ 1 - α := by
  have hα1 : α ≤ 1 := by
    have hsum : ∑ x : Ω, α * p₀ x ≤ ∑ x : Ω, q x := Finset.sum_le_sum fun x _ ↦ hdom x
    rw [← Finset.mul_sum, hp₀.sum_eq_one, hq.sum_eq_one, mul_one] at hsum
    exact hsum
  have hpt (x : Ω) : |p₀ x - q x| ≤ (1 - α) * p₀ x + (q x - α * p₀ x) := by
    have h1 : 0 ≤ (1 - α) * p₀ x := mul_nonneg (sub_nonneg.mpr hα1) (hp₀.nonneg x)
    have h2 : 0 ≤ q x - α * p₀ x := sub_nonneg.mpr (hdom x)
    rw [abs_le]
    constructor <;> linarith
  have hsum : ∑ x : Ω, |p₀ x - q x| ≤ 2 * (1 - α) := by
    calc ∑ x : Ω, |p₀ x - q x|
        ≤ ∑ x : Ω, ((1 - α) * p₀ x + (q x - α * p₀ x)) := Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (1 - α) * (∑ x : Ω, p₀ x) + ((∑ x : Ω, q x) - α * ∑ x : Ω, p₀ x) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (1 - α) := by rw [hp₀.sum_eq_one, hq.sum_eq_one]; ring
  rw [ProbabilityTheory.tvDistVec_apply]
  linarith

/-- Elementary exponential inequality `1 - exp (-x) ≤ x` for all `x : ℝ`. -/
theorem one_sub_exp_neg_mul_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

end TVDiagonalDominance

/-! ### 2. Early-stopping TV bound under uniform transition -/

section UniformEarlyStopping

private theorem measurable_natFloor_Icc_delta (δ : ℝ) :
    Measurable (fun μ : Measure ℝ ↦ ⌊(μ (Icc 0 δ)).toNNReal⌋₊) :=
  (Measurable.ennreal_toNNReal (Measure.measurable_coe measurableSet_Icc)).nat_floor

private theorem poissonLaw_natFloor_zero_real_of_le {β : ℝ → ℝ} {T δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s)
    (hint : IntervalIntegrable β volume 0 T) :
    ((scheduleIntensityMeasure β T).poissonLaw).real
        {μ : Measure ℝ | ⌊(μ (Icc 0 δ)).toNNReal⌋₊ = 0} =
      Real.exp (-∫ s in (0 : ℝ)..δ, β s) := by
  have hT : 0 ≤ T := hδ0.trans hδT
  let Λ := scheduleIntensityMeasure β T
  have hΛ_fin : Λ (Icc 0 δ) < ∞ :=
    (scheduleIntensityMeasure_Icc hT hnn hint le_rfl hδ0 hδT) ▸ ENNReal.ofReal_lt_top
  have heq : Λ.poissonLaw.real {μ : Measure ℝ | ⌊(μ (Icc 0 δ)).toNNReal⌋₊ = 0} =
      (poissonMeasure (Λ (Icc 0 δ)).toNNReal).real {0} := by
    simpa using ((TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).hasLaw_natFloor
      measurableSet_Icc hΛ_fin).measureReal_eq (p := (· = 0)) (measurableSet_singleton 0)
  rw [heq, TauCeti.Probability.poissonMeasure_real_singleton_zero,
    show ((Λ (Icc 0 δ)).toNNReal : ℝ) = ∫ s in (0 : ℝ)..δ, β s from
      toReal_scheduleIntensityMeasure_Icc hT hnn hint ⟨hδ0, hδT⟩]

/-- Under the synchronous coupling `syncCouplingMeasure d β T hp₀`, the disagreement probability
between `coupledX 0` and `coupledX δ` is at most `1 - (exp (-∫_0^δ β)) ^ d`. -/
theorem measureReal_coupledX_zero_ne_coupledX_le {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] (d : ℕ) {β : ℝ → ℝ} {T δ : ℝ} (hδ0 : 0 ≤ δ) (hδT : δ ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    (syncCouplingMeasure d β T hp₀).real {ω | coupledX 0 ω ≠ coupledX δ ω} ≤
      1 - (Real.exp (-∫ t in (0 : ℝ)..δ, β t)) ^ d := by
  have hT : 0 ≤ T := hδ0.trans hδT
  let Λ := scheduleIntensityMeasure β T
  let A₀ : Set (Measure ℝ) := {μ : Measure ℝ | ⌊(μ (Icc 0 δ)).toNNReal⌋₊ = 0}
  have hA₀_meas : MeasurableSet A₀ := (measurable_natFloor_Icc_delta δ) (measurableSet_singleton 0)
  let G : Set (Fin d → Measure ℝ) := Set.univ.pi fun _ : Fin d ↦ A₀
  have hG_meas : MeasurableSet G := MeasurableSet.univ_pi fun _ ↦ hA₀_meas
  have hmp_fst : MeasurePreserving Prod.fst (syncCouplingMeasure d β T hp₀)
      (Measure.pi fun _ : Fin d ↦ Λ.poissonLaw) := by
    rw [syncCouplingMeasure_def]; exact MeasureTheory.measurePreserving_fst
  have hae_sub : ({ω : SyncCouplingSpace S d | coupledX 0 ω ≠ coupledX δ ω} :
      Set (SyncCouplingSpace S d)) ≤ᵐ[syncCouplingMeasure d β T hp₀] Prod.fst ⁻¹' Gᶜ := by
    filter_upwards [ae_coupledX_zero d hT hnn hint hp₀] with ω hω0 hne hmem
    refine hne (hω0.trans (funext fun i ↦ ?_))
    rw [coupledX_apply]
    exact (uniformizedSiteState_of_zero _ _ (hmem i (mem_univ i))).symm
  have hpi : (Measure.pi fun _ : Fin d ↦ Λ.poissonLaw).real G =
      (Real.exp (-∫ t in (0 : ℝ)..δ, β t)) ^ d := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    dsimp only [Λ, A₀]
    simp_rw [← measureReal_def, poissonLaw_natFloor_zero_real_of_le hδ0 hδT hnn hint]
    simp
  calc (syncCouplingMeasure d β T hp₀).real {ω | coupledX 0 ω ≠ coupledX δ ω}
      ≤ (syncCouplingMeasure d β T hp₀).real (Prod.fst ⁻¹' Gᶜ) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
    _ = 1 - (Real.exp (-∫ t in (0 : ℝ)..δ, β t)) ^ d := by
        rw [measureReal_def, hmp_fst.measure_preimage hG_meas.compl.nullMeasurableSet,
          ← measureReal_def, measureReal_compl hG_meas, probReal_univ, hpi]

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Early-stopping total-variation bound under uniform transition in product-exponential form
`TV(p₀, p_δ) ≤ 1 - (exp (-∫_0^δ β)) ^ d` for `0 ≤ δ ≤ T`. -/
theorem tvDistVec_forwardMarginal_uniform_early_stop_le_one_sub_pow (d : ℕ) {β : ℝ → ℝ} {T δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s)
    (hint : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (uniformTokGenerator S) d β T p₀ δ) ≤
      1 - (Real.exp (-∫ t in (0 : ℝ)..δ, β t)) ^ d := by
  have hT : 0 ≤ T := hδ0.trans hδT
  have h : ∀ (mS : MeasurableSpace S) (_ : @DiscreteMeasurableSpace S mS),
      ProbabilityTheory.tvDistVec p₀ (forwardMarginal (uniformTokGenerator S) d β T p₀ δ) ≤
        1 - (Real.exp (-∫ t in (0 : ℝ)..δ, β t)) ^ d := by
    intro _ _
    have hlaw0 : HasLaw (coupledX (S := S) (d := d) 0) hp₀.toPMF.toMeasure
        (syncCouplingMeasure d β T hp₀) := by
      have h0 := hasLaw_coupledX d hT hnn hint hp₀ ⟨le_rfl, hT⟩
      have hpmf : (isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint hp₀
          le_rfl).toPMF = hp₀.toPMF := by
        ext x; rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply, forwardMarginal_zero]
      rwa [hpmf] at h0
    have hlawδ := hasLaw_coupledX d hT hnn hint hp₀ ⟨hδ0, hδT⟩
    exact (tvDistVec_le_of_hasLaw hp₀
      (isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint hp₀ hδ0)
      hlaw0 hlawδ).trans (measureReal_coupledX_zero_ne_coupledX_le d hδ0 hδT hnn hint hp₀)
  exact h ⊤ (@DiscreteMeasurableSpace.mk S ⊤ fun _ ↦ trivial)

/-- Early-stopping total-variation bound under uniform transition in exponential form
`TV(p₀, p_δ) ≤ 1 - exp (-d * ∫_0^δ β)` for `0 ≤ δ ≤ T`. -/
theorem tvDistVec_forwardMarginal_uniform_early_stop_le_one_sub_exp (d : ℕ) {β : ℝ → ℝ} {T δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s)
    (hint : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (uniformTokGenerator S) d β T p₀ δ) ≤
      1 - Real.exp (-(d : ℝ) * ∫ t in (0 : ℝ)..δ, β t) := by
  refine (tvDistVec_forwardMarginal_uniform_early_stop_le_one_sub_pow d hδ0 hδT hnn hint
    hp₀).trans_eq ?_
  rw [← Real.exp_nat_mul]; ring_nf

/-- Linear early-stopping total-variation bound under uniform transition
`TV(p₀, p_δ) ≤ d * ∫_0^δ β` for `0 ≤ δ ≤ T`. -/
theorem tvDistVec_forwardMarginal_uniform_early_stop_le (d : ℕ) {β : ℝ → ℝ} {T δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s)
    (hint : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (uniformTokGenerator S) d β T p₀ δ) ≤
      (d : ℝ) * ∫ t in (0 : ℝ)..δ, β t := by
  refine (tvDistVec_forwardMarginal_uniform_early_stop_le_one_sub_exp d hδ0 hδT hnn hint
    hp₀).trans ?_
  rw [show -(d : ℝ) * ∫ t in (0 : ℝ)..δ, β t = -((d : ℝ) * ∫ t in (0 : ℝ)..δ, β t) by ring]
  exact one_sub_exp_neg_mul_le _

/-- Standalone `0 ≤ δ` form (`T = δ`) of the uniform early-stopping product-exponential TV bound. -/
theorem tvDistVec_forwardMarginal_uniform_early_stop_self_le_one_sub_pow (d : ℕ) {β : ℝ → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hnn : ∀ s ∈ Icc 0 δ, 0 ≤ β s)
    (hint : IntervalIntegrable β volume 0 δ) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (uniformTokGenerator S) d β δ p₀ δ) ≤
      1 - (Real.exp (-∫ t in (0 : ℝ)..δ, β t)) ^ d :=
  tvDistVec_forwardMarginal_uniform_early_stop_le_one_sub_pow d hδ0 le_rfl hnn hint hp₀

/-- Standalone `0 ≤ δ` form (`T = δ`) of the uniform early-stopping exponential TV bound. -/
theorem tvDistVec_forwardMarginal_uniform_early_stop_self_le_one_sub_exp (d : ℕ) {β : ℝ → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hnn : ∀ s ∈ Icc 0 δ, 0 ≤ β s)
    (hint : IntervalIntegrable β volume 0 δ) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (uniformTokGenerator S) d β δ p₀ δ) ≤
      1 - Real.exp (-(d : ℝ) * ∫ t in (0 : ℝ)..δ, β t) :=
  tvDistVec_forwardMarginal_uniform_early_stop_le_one_sub_exp d hδ0 le_rfl hnn hint hp₀

/-- Standalone `0 ≤ δ` form (`T = δ`) of the uniform early-stopping linear TV bound. -/
theorem tvDistVec_forwardMarginal_uniform_early_stop_self_le (d : ℕ) {β : ℝ → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hnn : ∀ s ∈ Icc 0 δ, 0 ≤ β s)
    (hint : IntervalIntegrable β volume 0 δ) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (uniformTokGenerator S) d β δ p₀ δ) ≤
      (d : ℝ) * ∫ t in (0 : ℝ)..δ, β t :=
  tvDistVec_forwardMarginal_uniform_early_stop_le d hδ0 le_rfl hnn hint hp₀

end UniformEarlyStopping

/-! ### 3. Early-stopping TV bound under masked transition -/

section MaskedEarlyStopping

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Early-stopping total-variation bound under masked diffusion in exponential form
`TV(p₀, p_δ) ≤ 1 - exp (-d * ∫_0^δ β)` for `0 ≤ δ ≤ T`. -/
theorem tvDistVec_forwardMarginal_masked_early_stop_le_one_sub_exp (m : S) (d : ℕ) {β : ℝ → ℝ}
    {T δ : ℝ} (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (maskedTokGenerator S m) d β T p₀ δ) ≤
      1 - Real.exp (-(d : ℝ) * ∫ t in (0 : ℝ)..δ, β t) := by
  have hT : 0 ≤ T := hδ0.trans hδT
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..δ, β t :=
    intervalIntegral.integral_nonneg hδ0 fun t ht ↦ hnn t ⟨ht.1, ht.2.trans hδT⟩
  let r : ℝ := Real.exp (-∫ t in (0 : ℝ)..δ, β t)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn)
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hentry_nn (u v : S) :
      0 ≤ (1 + (1 - r) • maskedTokGenerator S m) u v := by
    rw [one_add_smul_maskedTokGenerator_apply]
    split_ifs <;> linarith
  have hdom (x : Fin d → S) :
      r ^ d * p₀ x ≤ forwardMarginal (maskedTokGenerator S m) d β T p₀ δ x := by
    rw [forwardMarginal_eq_sum_prod (isMarkovGenerator_maskedTokGenerator m)
      (maskedTokGenerator_mul_self m) d hT hnn hint hδ0 hδT]
    have hdiag : r ^ d ≤ ∏ i : Fin d, (1 + (1 - r) • maskedTokGenerator S m) (x i) (x i) := by
      calc r ^ d = ∏ _i : Fin d, r := by simp
        _ ≤ ∏ i : Fin d, (1 + (1 - r) • maskedTokGenerator S m) (x i) (x i) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hr0) fun i _ ↦ by
              rw [one_add_smul_maskedTokGenerator_apply]
              simp only [↓reduceIte]
              split_ifs <;> linarith
    have hsingle := Finset.single_le_sum (f := fun x₀ : Fin d → S ↦ p₀ x₀ *
        ∏ i : Fin d, (1 + (1 - r) • maskedTokGenerator S m) (x₀ i) (x i))
      (fun x₀ _ ↦ mul_nonneg (hp₀.nonneg x₀) (Finset.prod_nonneg fun i _ ↦ hentry_nn _ _))
      (Finset.mem_univ x)
    calc r ^ d * p₀ x = p₀ x * r ^ d := mul_comm _ _
      _ ≤ p₀ x * ∏ i : Fin d, (1 + (1 - r) • maskedTokGenerator S m) (x i) (x i) :=
          mul_le_mul_of_nonneg_left hdiag (hp₀.nonneg x)
      _ ≤ _ := hsingle
  have hq := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀ hδ0
  refine (tvDistVec_le_one_sub_of_ge_mul hp₀ hq hdom).trans_eq ?_
  dsimp only [r]
  rw [← Real.exp_nat_mul]; ring_nf

/-- Linear early-stopping total-variation bound under masked diffusion
`TV(p₀, p_δ) ≤ d * ∫_0^δ β` for `0 ≤ δ ≤ T`. -/
theorem tvDistVec_forwardMarginal_masked_early_stop_le (m : S) (d : ℕ) {β : ℝ → ℝ}
    {T δ : ℝ} (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (maskedTokGenerator S m) d β T p₀ δ) ≤
      (d : ℝ) * ∫ t in (0 : ℝ)..δ, β t := by
  refine (tvDistVec_forwardMarginal_masked_early_stop_le_one_sub_exp m d hδ0 hδT hnn hint
    hp₀).trans ?_
  rw [show -(d : ℝ) * ∫ t in (0 : ℝ)..δ, β t = -((d : ℝ) * ∫ t in (0 : ℝ)..δ, β t) by ring]
  exact one_sub_exp_neg_mul_le _

/-- Standalone `0 ≤ δ` form (`T = δ`) of the masked early-stopping exponential TV bound. -/
theorem tvDistVec_forwardMarginal_masked_early_stop_self_le_one_sub_exp (m : S) (d : ℕ)
    {β : ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hnn : ∀ t ∈ Icc 0 δ, 0 ≤ β t)
    (hint : IntervalIntegrable β volume 0 δ) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (maskedTokGenerator S m) d β δ p₀ δ) ≤
      1 - Real.exp (-(d : ℝ) * ∫ t in (0 : ℝ)..δ, β t) :=
  tvDistVec_forwardMarginal_masked_early_stop_le_one_sub_exp m d hδ0 le_rfl hnn hint hp₀

/-- Standalone `0 ≤ δ` form (`T = δ`) of the masked early-stopping linear TV bound. -/
theorem tvDistVec_forwardMarginal_masked_early_stop_self_le (m : S) (d : ℕ)
    {β : ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hnn : ∀ t ∈ Icc 0 δ, 0 ≤ β t)
    (hint : IntervalIntegrable β volume 0 δ) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec p₀ (forwardMarginal (maskedTokGenerator S m) d β δ p₀ δ) ≤
      (d : ℝ) * ∫ t in (0 : ℝ)..δ, β t :=
  tvDistVec_forwardMarginal_masked_early_stop_le m d hδ0 le_rfl hnn hint hp₀

end MaskedEarlyStopping

/-! ### 4. IPM triangle inequality and TV-to-IPM comparison bounds -/

section IPMTriangleAndTVBounds

variable {Ω : Type*} [Fintype Ω]

private theorem abs_expectation_sub_le_two_mul_tvDistVec (p q ψ : Ω → ℝ) {C : ℝ}
    (hψ : ‖ψ‖ ≤ C) :
    |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x| ≤ 2 * C * ProbabilityTheory.tvDistVec p q := by
  have heq : ∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x = ∑ x : Ω, (p x - q x) * ψ x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  calc |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x|
      = |∑ x : Ω, (p x - q x) * ψ x| := by rw [heq]
    _ ≤ ∑ x : Ω, |(p x - q x) * ψ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Ω, |p x - q x| * C := Finset.sum_le_sum fun x _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm ψ x).trans hψ) (abs_nonneg _)
    _ = 2 * C * ProbabilityTheory.tvDistVec p q := by
        rw [← Finset.sum_mul, ProbabilityTheory.tvDistVec_apply]; ring

private theorem abs_expectation_sub_le_two_mul_tvDistVec_of_osc {p q : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    {ψ : Ω → ℝ} {a b C : ℝ} (hψ : ∀ x, a ≤ ψ x ∧ ψ x ≤ b) (hosc : b - a ≤ 2 * C) :
    |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x| ≤ 2 * C * ProbabilityTheory.tvDistVec p q := by
  let c : ℝ := (a + b) / 2
  have heq : ∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x = ∑ x : Ω, (p x - q x) * (ψ x - c) := by
    have hshift : ∑ x : Ω, (p x - q x) * c = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self,
        zero_mul]
    calc ∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x
        = ∑ x : Ω, (p x - q x) * ψ x - ∑ x : Ω, (p x - q x) * c := by
          rw [hshift, sub_zero, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : Ω, (p x - q x) * (ψ x - c) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
  calc |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x|
      = |∑ x : Ω, (p x - q x) * (ψ x - c)| := by rw [heq]
    _ ≤ ∑ x : Ω, |(p x - q x) * (ψ x - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Ω, |p x - q x| * C := Finset.sum_le_sum fun x _ ↦ by
        rw [abs_mul]
        have hxc : |ψ x - c| ≤ C := by
          have ⟨hax, hxb⟩ := hψ x
          dsimp only [c]
          rw [abs_le]; constructor <;> linarith
        exact mul_le_mul_of_nonneg_left hxc (abs_nonneg _)
    _ = 2 * C * ProbabilityTheory.tvDistVec p q := by
        rw [← Finset.sum_mul, ProbabilityTheory.tvDistVec_apply]; ring

/-- Triangle inequality for the integral probability metric `ipmDist` under boundedness of the
two right-hand expectation-discrepancy sets. -/
theorem ipmDist_triangle {Psi : Set (Ω → ℝ)} {p q r : Ω → ℝ}
    (hpq : BddAbove ((fun ψ : Ω → ℝ ↦ |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x|) '' Psi))
    (hqr : BddAbove ((fun ψ : Ω → ℝ ↦ |∑ x : Ω, q x * ψ x - ∑ x : Ω, r x * ψ x|) '' Psi)) :
    ipmDist Psi p r ≤ ipmDist Psi p q + ipmDist Psi q r := by
  rcases Psi.eq_empty_or_nonempty with rfl | hne
  · simp [ipmDist_def]
  · refine ipmDist_le hne p r fun ψ hψ ↦ ?_
    have htri : |∑ x : Ω, p x * ψ x - ∑ x : Ω, r x * ψ x| ≤
        |∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x| +
          |∑ x : Ω, q x * ψ x - ∑ x : Ω, r x * ψ x| := by
      have hsplit : ∑ x : Ω, p x * ψ x - ∑ x : Ω, r x * ψ x =
          (∑ x : Ω, p x * ψ x - ∑ x : Ω, q x * ψ x) +
            (∑ x : Ω, q x * ψ x - ∑ x : Ω, r x * ψ x) := by ring
      rw [hsplit]
      exact abs_add_le _ _
    rw [ipmDist_def Psi p q, ipmDist_def Psi q r]
    exact htri.trans (add_le_add (le_csSup hpq ⟨ψ, hψ, rfl⟩) (le_csSup hqr ⟨ψ, hψ, rfl⟩))

/-- TV-to-IPM comparison for sup-norm bounded test function classes: if `‖ψ‖ ≤ C` for all
`ψ ∈ Psi` and `0 ≤ C`, then `ipmDist Psi p q ≤ 2 * C * tvDistVec p q`. -/
theorem ipmDist_le_two_mul_tvDistVec {Psi : Set (Ω → ℝ)} {p q : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C) :
    ipmDist Psi p q ≤ 2 * C * ProbabilityTheory.tvDistVec p q := by
  rw [ipmDist_def]
  refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (by norm_num) hC)
    (ProbabilityTheory.tvDistVec_nonneg p q))
  rintro _ ⟨ψ, hψ, rfl⟩
  exact abs_expectation_sub_le_two_mul_tvDistVec p q ψ (hPsi ψ hψ)

/-- TV-to-IPM comparison for oscillation-bounded test function classes: if `p, q` are probability
distributions, `0 ≤ C`, and every `ψ ∈ Psi` satisfies `a ≤ ψ ≤ b` with `b - a ≤ 2 * C`, then
`ipmDist Psi p q ≤ 2 * C * tvDistVec p q`. -/
theorem ipmDist_le_two_mul_tvDistVec_of_osc {Psi : Set (Ω → ℝ)} {p q : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    {C : ℝ} (hC : 0 ≤ C)
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C) :
    ipmDist Psi p q ≤ 2 * C * ProbabilityTheory.tvDistVec p q := by
  rw [ipmDist_def]
  refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (by norm_num) hC)
    (ProbabilityTheory.tvDistVec_nonneg p q))
  rintro _ ⟨ψ, hψ, rfl⟩
  obtain ⟨a, b, _, hψ_ab, hosc⟩ := hPsi ψ hψ
  exact abs_expectation_sub_le_two_mul_tvDistVec_of_osc hp hq hψ_ab hosc

/-- IPM triangle inequality for sup-norm bounded test function classes. -/
theorem ipmDist_triangle_of_norm_le {Psi : Set (Ω → ℝ)} {p q r : Ω → ℝ} {C : ℝ}
    (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C) :
    ipmDist Psi p r ≤ ipmDist Psi p q + ipmDist Psi q r := by
  refine ipmDist_triangle ⟨2 * C * ProbabilityTheory.tvDistVec p q, ?_⟩
    ⟨2 * C * ProbabilityTheory.tvDistVec q r, ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩; exact abs_expectation_sub_le_two_mul_tvDistVec p q ψ (hPsi ψ hψ)
  · rintro _ ⟨ψ, hψ, rfl⟩; exact abs_expectation_sub_le_two_mul_tvDistVec q r ψ (hPsi ψ hψ)

/-- IPM triangle inequality for oscillation-bounded test function classes on probability
distributions. -/
theorem ipmDist_triangle_of_osc {Psi : Set (Ω → ℝ)} {p q r : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hr : ProbabilityTheory.IsProbDist r) {C : ℝ}
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C) :
    ipmDist Psi p r ≤ ipmDist Psi p q + ipmDist Psi q r := by
  refine ipmDist_triangle ⟨2 * C * ProbabilityTheory.tvDistVec p q, ?_⟩
    ⟨2 * C * ProbabilityTheory.tvDistVec q r, ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨a, b, _, hψ_ab, hosc⟩ := hPsi ψ hψ
    exact abs_expectation_sub_le_two_mul_tvDistVec_of_osc hp hq hψ_ab hosc
  · rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨a, b, _, hψ_ab, hosc⟩ := hPsi ψ hψ
    exact abs_expectation_sub_le_two_mul_tvDistVec_of_osc hq hr hψ_ab hosc

end IPMTriangleAndTVBounds

end Papers.arxiv_2605_17232
