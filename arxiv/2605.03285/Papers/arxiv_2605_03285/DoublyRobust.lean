module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.DoublyRobustCore

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Doubly Robust Identification and Bilinear Bias Expansion

Formalizes Section 2.4 (`thm:dr`, `eqn:if`) and Appendix S2 of *Causal Small Area Estimation
with Survey-only Covariates* (`arXiv:2605.03285`):

- Exact bilinear nuisance-bias representation of $\mathbb{E}[\phi_{ij}(W, \widetilde{\eta})] -
  \tau_j$ (`drScore_expectation_sub_areaATE_eq`) and its $L^2$ Cauchy–Schwarz product-rate bound
  (`abs_drScore_expectation_sub_areaATE_le`).
- Doubly robust identification (Theorem 1, `thm:dr`): `drScore_expectation_eq_of_outcome`,
  `drScore_expectation_eq_of_outcome_integrable`, `drScore_outcome_reduction_eq`,
  `integrable_m_of_integrable_drScore`, `drScore_expectation_eq_of_propensity_area`, and
  `dr_identification`.

## Main declarations

- `Papers.arxiv_2605_03285.drScore_expectation_sub_areaATE_eq`,
  `Papers.arxiv_2605_03285.abs_drScore_expectation_sub_areaATE_le`: exact bilinear bias identity
  and $L^2$ product bound.
- `Papers.arxiv_2605_03285.drScore_expectation_eq_of_outcome`,
  `Papers.arxiv_2605_03285.drScore_expectation_eq_of_outcome_integrable`,
  `Papers.arxiv_2605_03285.drScore_outcome_reduction_eq`,
  `Papers.arxiv_2605_03285.integrable_m_of_integrable_drScore`,
  `Papers.arxiv_2605_03285.drScore_expectation_eq_of_propensity_area`,
  `Papers.arxiv_2605_03285.dr_identification`: Theorem 1 (`thm:dr`) and outcome-only reduction.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 2.4, Theorem 1 & Appendix S2: `drScore_expectation_sub_areaATE_eq`,
  `drScore_expectation_eq_of_outcome`, `drScore_expectation_eq_of_outcome_integrable`,
  `drScore_outcome_reduction_eq`, `drScore_expectation_eq_of_propensity_area`, `dr_identification`.

## Formalization Notes

None in this module.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

/-! ### Exact bilinear remainder of `drScore` -/

section DoublyRobustCore

variable {Ω 𝒳 𝒵 𝒜 : Type*}

section CoreWithMeas

variable [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

private theorem drScore_expectation_sub_areaATE_eq_of_prod
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {δ : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S))
    (hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω))
      (sampledMeasure P S))
    (hπAm₀_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m₀ t (X ω) (Z ω))
      (sampledMeasure P S))
    (hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) (sampledMeasure P S)) :
    (∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P) - areaATE P A Y j =
      P.real {ω | S ω = true} *
        ∫ ω, (πS (X ω) j * areaProb P A j)⁻¹ *
          ((πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) *
              ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
                (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) +
            πA j (X ω) (Z ω) * (e₀ (X ω) (Z ω) - e (X ω) (Z ω)) *
              ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) / e (X ω) (Z ω) +
                (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))))
          ∂(sampledMeasure P S) := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure (sampledMeasure P S) := isProbabilityMeasure_sampledMeasure hS0
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_ce : ∀ t, Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) (sampledMeasure P S) ∧
      (sampledMeasure P S)[Y t | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
        fun ω ↦ m₀ t (X ω) (Z ω) := fun t ↦
    integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS he₀ hm₀ hA2 hov t
  have hm₀_int : ∀ t, Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) (sampledMeasure P S) :=
    fun t ↦ (hm₀_ce t).1
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_meas : Measurable[sigmaXZ X Z] wS := by
    have hπ_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    exact (measurable_sigmaXZ_comp_X X Z (hπ_j.mul measurable_const)).inv
  have hwS_sm : StronglyMeasurable[sigmaXZ X Z] wS := hwS_meas.stronglyMeasurable
  have hwS_bd : ∀ ω, ‖wS ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦
    norm_inv_piS_mul_areaProb_le hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω
  have hY₀_Q : Integrable (Y false) (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₀_int
  have hY₁_Q : Integrable (Y true) (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₁_int
  let u₁ : Ω → ℝ := fun ω ↦ wS ω * πA j (X ω) (Z ω) / e (X ω) (Z ω)
  let u₀ : Ω → ℝ := fun ω ↦ wS ω * πA j (X ω) (Z ω) / (1 - e (X ω) (Z ω))
  have hu₁_sm : StronglyMeasurable[sigmaXZ X Z] u₁ :=
    ((hwS_meas.mul (measurable_sigmaXZ_comp hπA_meas)).div
      (measurable_sigmaXZ_comp he_meas)).stronglyMeasurable
  have hu₀_sm : StronglyMeasurable[sigmaXZ X Z] u₀ :=
    ((hwS_meas.mul (measurable_sigmaXZ_comp hπA_meas)).div
      (measurable_const.sub (measurable_sigmaXZ_comp he_meas))).stronglyMeasurable
  have hrew_score :
      (fun ω ↦ drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) =
      fun ω ↦ boolInd (S ω) *
        (u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω))) -
          u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω))) +
          (wS ω * (m true (X ω) (Z ω) - m false (X ω) (Z ω))) * areaInd j (A ω)) := by
    ext ω; rw [drScore_eq_simplified]; dsimp [u₁, u₀, wS]; ring
  rw [hrew_score, integral_boolInd_mul_eq hS hS0]
  have hATE_rew : areaATE P A Y j =
      P.real {ω | S ω = true} *
        ∫ ω, (wS ω * πA₀ j (X ω) (Z ω)) * (Y true ω - Y false ω) ∂(sampledMeasure P S) := by
    rw [areaATE_eq_sampled_piA_mul_diff hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS hπA₀ hA1 hov hA4 j]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp [wS]; ring
  rw [hATE_rew, ← mul_sub]
  congr 1
  have hwe_mul : ∀ f : Ω → ℝ, Integrable (fun ω ↦ πA j (X ω) (Z ω) * f ω) (sampledMeasure P S) →
      Integrable (fun ω ↦ u₁ ω * f ω) (sampledMeasure P S) ∧
        Integrable (fun ω ↦ u₀ ω * f ω) (sampledMeasure P S) := by
    intro f hf
    have he_m : Measurable (fun ω ↦ e (X ω) (Z ω)) := he_meas.comp (hX.prodMk hZ)
    constructor
    · have hrew : (fun ω ↦ u₁ ω * f ω) =
          fun ω ↦ (wS ω * (e (X ω) (Z ω))⁻¹) * (πA j (X ω) (Z ω) * f ω) := by
        ext ω; dsimp [u₁]; ring
      rw [hrew]
      refine hf.bdd_mul (c := (ε * areaProb P A j)⁻¹ * δ⁻¹)
        ((hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).mul he_m.inv).aestronglyMeasurable ?_
      filter_upwards [he_ov] with ω hω
      have hpos : 0 < e (X ω) (Z ω) := hδ.trans_le hω.1
      rw [norm_mul, Real.norm_eq_abs (e (X ω) (Z ω))⁻¹, abs_inv, abs_of_pos hpos]
      exact mul_le_mul (hwS_bd ω) (inv_anti₀ hδ hω.1) (inv_nonneg.mpr hpos.le) (by positivity)
    · have hrew : (fun ω ↦ u₀ ω * f ω) =
          fun ω ↦ (wS ω * (1 - e (X ω) (Z ω))⁻¹) * (πA j (X ω) (Z ω) * f ω) := by
        ext ω; dsimp [u₀]; ring
      rw [hrew]
      refine hf.bdd_mul (c := (ε * areaProb P A j)⁻¹ * δ⁻¹)
        ((hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).mul
          (measurable_const.sub he_m).inv).aestronglyMeasurable ?_
      filter_upwards [he_ov] with ω hω
      have hpos : 0 < 1 - e (X ω) (Z ω) := by linarith [hω.2]
      have hge : δ ≤ 1 - e (X ω) (Z ω) := by linarith [hω.2]
      rw [norm_mul, Real.norm_eq_abs (1 - e (X ω) (Z ω))⁻¹, abs_inv, abs_of_pos hpos]
      exact mul_le_mul (hwS_bd ω) (inv_anti₀ hδ hge) (inv_nonneg.mpr hpos.le) (by positivity)
  have hu₁Y_int := (hwe_mul (Y true) (hπAY_int true)).1
  have hu₀Y_int := (hwe_mul (Y false) (hπAY_int false)).2
  have hu₁m_int := (hwe_mul _ (hπAm_int true)).1
  have hu₀m_int := (hwe_mul _ (hπAm_int false)).2
  have hu₁m₀_int := (hwe_mul _ (hπAm₀_int true)).1
  have hu₀m₀_int := (hwe_mul _ (hπAm₀_int false)).2
  have hterm1_int : Integrable (fun ω ↦ u₁ ω *
      (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)))) (sampledMeasure P S) := by
    have hrew : (fun ω ↦ u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)))) =
        fun ω ↦ boolInd (T ω) * (u₁ ω * Y true ω - u₁ ω * m true (X ω) (Z ω)) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω, mul_sub]
    rw [hrew]
    exact (hu₁Y_int.sub hu₁m_int).bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (T ω))
  have hterm0_int : Integrable (fun ω ↦ u₀ ω *
      ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω))))
      (sampledMeasure P S) := by
    have hrew : (fun ω ↦ u₀ ω *
        ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)))) =
        fun ω ↦ (1 - boolInd (T ω)) * (u₀ ω * Y false ω - u₀ ω * m false (X ω) (Z ω)) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω, mul_sub]
    rw [hrew]
    exact (hu₀Y_int.sub hu₀m_int).bdd_mul
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_one_sub_boolInd_le_one (T ω))
  let gA : Ω → ℝ := fun ω ↦ wS ω * (m true (X ω) (Z ω) - m false (X ω) (Z ω))
  have hgA_sm : StronglyMeasurable[sigmaXZ X Z] gA :=
    hwS_sm.mul ((stronglyMeasurable_sigmaXZ_comp (hm_meas true)).sub
      (stronglyMeasurable_sigmaXZ_comp (hm_meas false)))
  have htermA_int : Integrable (fun ω ↦ gA ω * areaInd j (A ω)) (sampledMeasure P S) := by
    have hgA_int : Integrable gA (sampledMeasure P S) :=
      ((hm_int true).sub (hm_int false)).bdd_mul
        (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
        (Eventually.of_forall hwS_bd)
    have heq : (fun ω ↦ gA ω * areaInd j (A ω)) = fun ω ↦ areaInd j (A ω) * gA ω := by
      ext ω; ring
    rw [heq]; exact hgA_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have h1_ce := dr_condExp_treated_eq hX hZ hT hY₀_meas hY₁_meas hY₁_Q hS0 he₀
    (hm₀_ce true).2 hA2 hov (hm_meas true) hu₁_sm hu₁Y_int hu₁m_int hu₁m₀_int
  have h0_ce := dr_condExp_control_eq hX hZ hT hY₀_meas hY₁_meas hY₀_Q hS0 he₀
    (hm₀_ce false).2 hA2 hov (hm_meas false) hu₀_sm hu₀Y_int hu₀m_int hu₀m₀_int
  have hA_ce := dr_condExp_area_diff_eq hX hZ hA hS0 hπA₀ j hgA_sm htermA_int
  have hATE_ce := dr_condExp_outcome_diff_eq hX hZ hS0 hY₀_Q hY₁_Q hπA₀ hov
    (fun t ↦ (hm₀_ce t).2) j hwS_sm hwS_bd
  have he0_m : Measurable (fun ω ↦ e₀ (X ω) (Z ω)) :=
    (isSamplePropensity_iff.mp he₀).1.comp (hX.prodMk hZ)
  have hr1_int : Integrable (fun ω ↦ u₁ ω * e₀ (X ω) (Z ω) *
      (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω))) (sampledMeasure P S) := by
    have heq : (fun ω ↦ u₁ ω * e₀ (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω))) =
        fun ω ↦ e₀ (X ω) (Z ω) * (u₁ ω * m₀ true (X ω) (Z ω) - u₁ ω * m true (X ω) (Z ω)) := by
      ext ω; ring
    rw [heq]; exact (hu₁m₀_int.sub hu₁m_int).bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_e₀_le_one hov (X ω) (Z ω))
  have hr0_int : Integrable (fun ω ↦ u₀ ω * (1 - e₀ (X ω) (Z ω)) *
      (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) (sampledMeasure P S) := by
    have heq : (fun ω ↦ u₀ ω * (1 - e₀ (X ω) (Z ω)) *
          (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) =
        fun ω ↦ (1 - e₀ (X ω) (Z ω)) *
          (u₀ ω * m₀ false (X ω) (Z ω) - u₀ ω * m false (X ω) (Z ω)) := by
      ext ω; ring
    rw [heq]; exact (hu₀m₀_int.sub hu₀m_int).bdd_mul
      (measurable_const.sub he0_m).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_one_sub_e₀_le_one hov (X ω) (Z ω))
  have hrA_int : Integrable (fun ω ↦ gA ω * πA₀ j (X ω) (Z ω)) (sampledMeasure P S) := by
    have hgA_int : Integrable gA (sampledMeasure P S) :=
      ((hm_int true).sub (hm_int false)).bdd_mul
        (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
        (Eventually.of_forall hwS_bd)
    have hπ_m := (isSampleAreaProb_iff.mp hπA₀).1 j |>.comp (hX.prodMk hZ)
    have heq : (fun ω ↦ gA ω * πA₀ j (X ω) (Z ω)) =
        fun ω ↦ πA₀ j (X ω) (Z ω) * gA ω := by ext ω; ring
    rw [heq]; exact hgA_int.bdd_mul hπ_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_piA₀_le_one hov j (X ω) (Z ω))
  have hrATE_int : Integrable (fun ω ↦ (wS ω * πA₀ j (X ω) (Z ω)) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) (sampledMeasure P S) := by
    have hg_int : Integrable (fun ω ↦ wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω)))
        (sampledMeasure P S) :=
      ((hm₀_int true).sub (hm₀_int false)).bdd_mul
        (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
        (Eventually.of_forall hwS_bd)
    have hπ_m := (isSampleAreaProb_iff.mp hπA₀).1 j |>.comp (hX.prodMk hZ)
    have heq : (fun ω ↦ (wS ω * πA₀ j (X ω) (Z ω)) *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) =
        fun ω ↦ πA₀ j (X ω) (Z ω) * (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) := by
      ext ω; ring
    rw [heq]; exact hg_int.bdd_mul hπ_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_piA₀_le_one hov j (X ω) (Z ω))
  rw [integral_add (f := fun ω ↦
        u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω))) -
          u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω))))
      (g := fun ω ↦ gA ω * areaInd j (A ω)) (hterm1_int.sub hterm0_int) htermA_int,
    integral_sub (f := fun ω ↦
        u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω))))
      (g := fun ω ↦
        u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω))))
      hterm1_int hterm0_int,
    h1_ce, h0_ce, hA_ce, hATE_ce, ← integral_sub hr1_int hr0_int,
    ← integral_add (f := fun ω ↦
        u₁ ω * e₀ (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
          u₀ ω * (1 - e₀ (X ω) (Z ω)) * (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)))
      (g := fun ω ↦ gA ω * πA₀ j (X ω) (Z ω)) (hr1_int.sub hr0_int) hrA_int,
    ← integral_sub (f := fun ω ↦
        u₁ ω * e₀ (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
          u₀ ω * (1 - e₀ (X ω) (Z ω)) * (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) +
        gA ω * πA₀ j (X ω) (Z ω))
      (g := fun ω ↦ wS ω * πA₀ j (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω)))
      ((hr1_int.sub hr0_int).add hrA_int) hrATE_int]
  refine integral_congr_ae ?_
  filter_upwards [he_ov] with ω hω
  have he_ne : e (X ω) (Z ω) ≠ 0 := (hδ.trans_le hω.1).ne'
  have h1e_ne : 1 - e (X ω) (Z ω) ≠ 0 := by linarith [hω.2]
  dsimp [u₁, u₀, wS, gA]
  field_simp [he_ne, h1e_ne]
  ring

/-- Exact bilinear nuisance-bias representation of `E[drScore] - areaATE`:
$$\mathbb{E}[\phi_{ij}(W, \widetilde{\eta})] - \tau_j = \mathbb{P}(S = 1) \mathbb{E}\bigg[
\frac{(\widetilde{\pi}_A - \pi_A)\{(m_1 - \widetilde{m}_1) - (m_0 - \widetilde{m}_0)\}
+ \widetilde{\pi}_A (e - \widetilde{e}) \big\{\frac{m_1 - \widetilde{m}_1}{\widetilde{e}}
+ \frac{m_0 - \widetilde{m}_0}{1 - \widetilde{e}}\big\}}{\pi_S(X, j) p(j)} \,\bigg|\, S = 1\bigg].$$
-/
theorem drScore_expectation_sub_areaATE_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {δ C : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C)
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S)) :
    (∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P) - areaATE P A Y j =
      P.real {ω | S ω = true} *
        ∫ ω, (πS (X ω) j * areaProb P A j)⁻¹ *
          ((πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) *
              ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
                (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) +
            πA j (X ω) (Z ω) * (e₀ (X ω) (Z ω) - e (X ω) (Z ω)) *
              ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) / e (X ω) (Z ω) +
                (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))))
          ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have hπA_aesm : AEStronglyMeasurable (fun ω ↦ πA j (X ω) (Z ω)) Q :=
    (hπA_meas.comp (hX.prodMk hZ)).aestronglyMeasurable
  have hπA_bd' : ∀ᵐ ω ∂Q, ‖πA j (X ω) (Z ω)‖ ≤ C := by
    filter_upwards [hπA_bd] with ω hω; simpa [Real.norm_eq_abs] using hω
  have hm₀_int : ∀ t, Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) Q := fun t ↦
    (integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS he₀ hm₀ hA2 hov t).1
  have hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω)) Q := fun t ↦
    (hm_int t).bdd_mul (c := C) hπA_aesm hπA_bd'
  have hπAm₀_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m₀ t (X ω) (Z ω)) Q := fun t ↦
    (hm₀_int t).bdd_mul (c := C) hπA_aesm hπA_bd'
  have hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) Q := fun t ↦ by
    have hYt_Q : Integrable (Y t) Q := by
      dsimp only [Q]; rw [sampledMeasure_def]
      cases t
      · exact integrable_cond_of_integrable hY₀_int
      · exact integrable_cond_of_integrable hY₁_int
    exact hYt_Q.bdd_mul (c := C) hπA_aesm hπA_bd'
  exact drScore_expectation_sub_areaATE_eq_of_prod hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas hδ he_ov
    hm_int hπAm_int hπAm₀_int hπAY_int

/-- Cauchy–Schwarz $L^2(P_{S=1})$ product-rate bound for the doubly robust bias remainder, for
any lower bound `ε > 0` on `πS · j` (as afforded by overlap `(A3)`). -/
theorem abs_drScore_expectation_sub_areaATE_le
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {ε δ C_π : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hC_π : 0 ≤ C_π)
    (hπS_lb : ∀ x, ε ≤ πS x j)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C_π)
    (hm_2 : ∀ t, MemLp (fun ω ↦ m t (X ω) (Z ω)) 2 (sampledMeasure P S))
    (hπA_diff : MemLp (fun ω ↦ πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) 2 (sampledMeasure P S))
    (he_diff : MemLp (fun ω ↦ e₀ (X ω) (Z ω) - e (X ω) (Z ω)) 2 (sampledMeasure P S))
    (hm₀_diff : MemLp (fun ω ↦ m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) 2
      (sampledMeasure P S))
    (hm₁_diff : MemLp (fun ω ↦ m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) 2
      (sampledMeasure P S)) :
    |(∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P) - areaATE P A Y j| ≤
      P.real {ω | S ω = true} *
        (ε * areaProb P A j)⁻¹ *
        ((‖hπA_diff.toLp (fun ω ↦ πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω))‖ +
            C_π * δ⁻¹ * ‖he_diff.toLp (fun ω ↦ e₀ (X ω) (Z ω) - e (X ω) (Z ω))‖) *
          (‖hm₁_diff.toLp (fun ω ↦ m₀ true (X ω) (Z ω) - m true (X ω) (Z ω))‖ +
            ‖hm₀_diff.toLp (fun ω ↦ m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))‖)) := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  have heq := drScore_expectation_sub_areaATE_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    (hY₀_2.integrable one_le_two) (hY₁_2.integrable one_le_two) hπS hπA₀ he₀ hm₀ hA1 hA2 hov
    hA4 j hm_meas he_meas hπA_meas hδ he_ov hπA_bd (fun t ↦ (hm_2 t).integrable one_le_two)
  rw [heq, abs_mul, abs_of_nonneg measureReal_nonneg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have h_cs (f g : Ω → ℝ) (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
      ∫ ω, |f ω * g ω| ∂Q ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
    let u : Lp ℝ 2 Q := hf.toLp f
    let v : Lp ℝ 2 Q := hg.toLp g
    have hint_eq : ∫ ω, |f ω * g ω| ∂Q = ⟪|u|, |v|⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_abs u, Lp.coeFn_abs v] with
        ω hfu hgv hau hav
      simp [u, v, hau, hav, hfu, hgv, abs_mul, mul_comm]
    have hnorm_abs (w : Lp ℝ 2 Q) : ‖|w|‖ = ‖w‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      exact eLpNorm_congr_norm_ae (f := ⇑|w|) (g := ⇑w)
        (Lp.aestronglyMeasurable |w|) (Lp.aestronglyMeasurable w) (by
          filter_upwards [Lp.coeFn_abs w] with ω hω
          simp [hω])
    calc ∫ ω, |f ω * g ω| ∂Q
        = ⟪|u|, |v|⟫_ℝ := hint_eq
      _ ≤ |⟪|u|, |v|⟫_ℝ| := le_abs_self _
      _ ≤ ‖|u|‖ * ‖|v|‖ := abs_real_inner_le_norm |u| |v|
      _ = ‖u‖ * ‖v‖ := by rw [hnorm_abs u, hnorm_abs v]
  let dπA : Ω → ℝ := fun ω ↦ πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)
  let de : Ω → ℝ := fun ω ↦ e₀ (X ω) (Z ω) - e (X ω) (Z ω)
  let dm₁ : Ω → ℝ := fun ω ↦ m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)
  let dm₀ : Ω → ℝ := fun ω ↦ m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_le : ∀ ω, |wS ω| ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦ by
    simpa only [Real.norm_eq_abs] using norm_inv_piS_mul_areaProb_le hε j hπS_lb hp_pos ω
  let rhs_integrand : Ω → ℝ := fun ω ↦
    wS ω * (dπA ω * (dm₁ ω - dm₀ ω) +
      πA j (X ω) (Z ω) * de ω * (dm₁ ω / e (X ω) (Z ω) + dm₀ ω / (1 - e (X ω) (Z ω))))
  have hint_ae : ∀ᵐ ω ∂Q, |rhs_integrand ω| ≤ (ε * areaProb P A j)⁻¹ *
      (|dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| +
        (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω|) := by
    filter_upwards [he_ov, hπA_bd] with ω hωe hωπ
    have he1_pos : 0 < e (X ω) (Z ω) := hδ.trans_le hωe.1
    have he0_pos : 0 < 1 - e (X ω) (Z ω) := by linarith [hωe.2]
    have hinv1 : |dm₁ ω / e (X ω) (Z ω)| ≤ δ⁻¹ * |dm₁ ω| := by
      rw [div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos he1_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hωe.1) (abs_nonneg _)
    have hinv0 : |dm₀ ω / (1 - e (X ω) (Z ω))| ≤ δ⁻¹ * |dm₀ ω| := by
      rw [div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos he0_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (by linarith [hωe.2])) (abs_nonneg _)
    have h1 : |dπA ω * (dm₁ ω - dm₀ ω)| ≤ |dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| := by
      rw [mul_sub]; exact abs_sub _ _
    have h2 : |πA j (X ω) (Z ω) * de ω * (dm₁ ω / e (X ω) (Z ω) +
        dm₀ ω / (1 - e (X ω) (Z ω)))| ≤
        (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω| := by
      calc |πA j (X ω) (Z ω) * de ω * (dm₁ ω / e (X ω) (Z ω) + dm₀ ω / (1 - e (X ω) (Z ω)))|
          = |πA j (X ω) (Z ω)| * |de ω| *
              |dm₁ ω / e (X ω) (Z ω) + dm₀ ω / (1 - e (X ω) (Z ω))| := by
              rw [abs_mul, abs_mul]
        _ ≤ C_π * |de ω| * (δ⁻¹ * |dm₁ ω| + δ⁻¹ * |dm₀ ω|) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hωπ (abs_nonneg _))
                ((abs_add_le _ _).trans (add_le_add hinv1 hinv0))
                (abs_nonneg _) (mul_nonneg hC_π (abs_nonneg _))
        _ = (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω| := by
              rw [abs_mul, abs_mul]; ring
    calc |rhs_integrand ω|
        = |wS ω| * |dπA ω * (dm₁ ω - dm₀ ω) +
            πA j (X ω) (Z ω) * de ω *
              (dm₁ ω / e (X ω) (Z ω) + dm₀ ω / (1 - e (X ω) (Z ω)))| := by
            dsimp [rhs_integrand]; exact abs_mul _ _
      _ ≤ (ε * areaProb P A j)⁻¹ * (|dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| +
            (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω|) := by
            refine mul_le_mul (hwS_le ω) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
            linarith [h1, h2]
  have hp1_int : Integrable (fun ω ↦ |dπA ω * dm₁ ω|) Q :=
    (integrable_mul_of_memLp_two hπA_diff hm₁_diff).abs
  have hp2_int : Integrable (fun ω ↦ |dπA ω * dm₀ ω|) Q :=
    (integrable_mul_of_memLp_two hπA_diff hm₀_diff).abs
  have hp3_int : Integrable (fun ω ↦ |de ω * dm₁ ω|) Q :=
    (integrable_mul_of_memLp_two he_diff hm₁_diff).abs
  have hp4_int : Integrable (fun ω ↦ |de ω * dm₀ ω|) Q :=
    (integrable_mul_of_memLp_two he_diff hm₀_diff).abs
  have hRHS_int : Integrable (fun ω ↦ (ε * areaProb P A j)⁻¹ *
      (|dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| +
        (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω|)) Q :=
    (((hp1_int.add hp2_int).add (hp3_int.const_mul _)).add (hp4_int.const_mul _)).const_mul _
  have hrhs_int : Integrable rhs_integrand Q := by
    have hπS_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    have hwS_m : AEStronglyMeasurable wS Q :=
      ((hπS_j.comp hX).mul measurable_const).inv.aestronglyMeasurable
    have hm_πA : AEStronglyMeasurable (fun ω ↦ πA j (X ω) (Z ω)) Q :=
      (hπA_meas.comp (hX.prodMk hZ)).aestronglyMeasurable
    have hm_e : Measurable (fun ω ↦ e (X ω) (Z ω)) := he_meas.comp (hX.prodMk hZ)
    have hsm : AEStronglyMeasurable rhs_integrand Q := by
      have hrew : rhs_integrand = fun ω ↦ wS ω * (dπA ω * (dm₁ ω - dm₀ ω) +
          (πA j (X ω) (Z ω) * de ω) *
            (dm₁ ω * (e (X ω) (Z ω))⁻¹ + dm₀ ω * (1 - e (X ω) (Z ω))⁻¹)) := by
        ext ω; dsimp [rhs_integrand]; simp only [div_eq_mul_inv]
      rw [hrew]
      exact hwS_m.mul ((hπA_diff.aestronglyMeasurable.mul
          (hm₁_diff.aestronglyMeasurable.sub hm₀_diff.aestronglyMeasurable)).add
        ((hm_πA.mul he_diff.aestronglyMeasurable).mul
          ((hm₁_diff.aestronglyMeasurable.mul hm_e.inv.aestronglyMeasurable).add
            (hm₀_diff.aestronglyMeasurable.mul
              (measurable_const.sub hm_e).inv.aestronglyMeasurable))))
    exact hRHS_int.mono' hsm
      (by filter_upwards [hint_ae] with ω hω; simpa [Real.norm_eq_abs] using hω)
  calc |∫ ω, rhs_integrand ω ∂Q|
      ≤ ∫ ω, |rhs_integrand ω| ∂Q := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm rhs_integrand
    _ ≤ ∫ ω, (ε * areaProb P A j)⁻¹ *
          (|dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| +
            (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω|) ∂Q :=
          integral_mono_ae hrhs_int.norm hRHS_int hint_ae
    _ = (ε * areaProb P A j)⁻¹ *
          ((∫ ω, |dπA ω * dm₁ ω| ∂Q + ∫ ω, |dπA ω * dm₀ ω| ∂Q) +
            (C_π * δ⁻¹) * (∫ ω, |de ω * dm₁ ω| ∂Q + ∫ ω, |de ω * dm₀ ω| ∂Q)) := by
          rw [integral_const_mul]
          congr 1
          have hadd1 := integral_add
            (f := fun ω ↦ |dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| + C_π * δ⁻¹ * |de ω * dm₁ ω|)
            (g := fun ω ↦ C_π * δ⁻¹ * |de ω * dm₀ ω|)
            ((hp1_int.add hp2_int).add (hp3_int.const_mul (C_π * δ⁻¹)))
            (hp4_int.const_mul (C_π * δ⁻¹))
          have hadd2 := integral_add
            (f := fun ω ↦ |dπA ω * dm₁ ω| + |dπA ω * dm₀ ω|)
            (g := fun ω ↦ C_π * δ⁻¹ * |de ω * dm₁ ω|)
            (hp1_int.add hp2_int) (hp3_int.const_mul (C_π * δ⁻¹))
          have hadd3 := integral_add
            (f := fun ω ↦ |dπA ω * dm₁ ω|) (g := fun ω ↦ |dπA ω * dm₀ ω|)
            hp1_int hp2_int
          rw [hadd1, hadd2, hadd3, integral_const_mul, integral_const_mul]
          ring
    _ ≤ (ε * areaProb P A j)⁻¹ *
          ((‖hπA_diff.toLp dπA‖ * ‖hm₁_diff.toLp dm₁‖ + ‖hπA_diff.toLp dπA‖ * ‖hm₀_diff.toLp dm₀‖) +
            (C_π * δ⁻¹) * (‖he_diff.toLp de‖ * ‖hm₁_diff.toLp dm₁‖ +
              ‖he_diff.toLp de‖ * ‖hm₀_diff.toLp dm₀‖)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h_cs dπA dm₁ hπA_diff hm₁_diff)
            (h_cs dπA dm₀ hπA_diff hm₀_diff)) (mul_le_mul_of_nonneg_left
            (add_le_add (h_cs de dm₁ he_diff hm₁_diff) (h_cs de dm₀ he_diff hm₀_diff))
            (by positivity))) (by positivity)
    _ = (ε * areaProb P A j)⁻¹ *
          ((‖hπA_diff.toLp dπA‖ + C_π * δ⁻¹ * ‖he_diff.toLp de‖) *
            (‖hm₁_diff.toLp dm₁‖ + ‖hm₀_diff.toLp dm₀‖)) := by ring

end CoreWithMeas

end DoublyRobustCore

/-! ### Theorem 1 (doubly robust identification) and outcome-only reduction -/

section DoublyRobustTheorem

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Doubly robust identification (outcome branch): under `(A1)`–`(A4)` and working overlap
`e ∈ [δ, 1 - δ]` with bounded `πA`, if `m t (X, Z) = m₀ t (X, Z)` a.e. under `sampledMeasure P S`
for `t ∈ {false, true}`, then `areaATE P A Y j = ∫ drScore ∂P`. -/
theorem drScore_expectation_eq_of_outcome
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {δ C : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C)
    (hm_eq : ∀ t, (fun ω ↦ m t (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ m₀ t (X ω) (Z ω)) :
    areaATE P A Y j =
      ∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P := by
  have hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S) := fun t ↦
    (integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS he₀ hm₀ hA2 hov t).1.congr (hm_eq t).symm
  have hsub := drScore_expectation_sub_areaATE_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas hδ he_ov hπA_bd hm_int
  have hzero_int : ∫ ω, (πS (X ω) j * areaProb P A j)⁻¹ *
      ((πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) *
          ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
            (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) +
        πA j (X ω) (Z ω) * (e₀ (X ω) (Z ω) - e (X ω) (Z ω)) *
          ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) / e (X ω) (Z ω) +
            (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))))
      ∂(sampledMeasure P S) = 0 := by
    rw [← (by simp : ∫ _ : Ω, (0 : ℝ) ∂(sampledMeasure P S) = 0)]
    refine integral_congr_ae ?_
    filter_upwards [hm_eq true, hm_eq false] with ω h1 h0
    simp [h1, h0]
  rw [hzero_int, mul_zero] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- Outcome-regression reduction identity (`main.tex`, Section 2.4): under `(A1)`–`(A4)` and
correct outcome regressions `(m₀ true, m₀ false)`, `areaATE P A Y j` equals
`∫ (boolInd S * areaInd j A) / (πS(X, j) * p(j)) * (m₀ true (X, Z) - m₀ false (X, Z)) ∂P`. -/
theorem drScore_outcome_reduction_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    areaATE P A Y j =
      ∫ ω, (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω)) ∂P := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure (sampledMeasure P S) := isProbabilityMeasure_sampledMeasure hS0
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_ce : ∀ t, Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) (sampledMeasure P S) ∧
      (sampledMeasure P S)[Y t | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
        fun ω ↦ m₀ t (X ω) (Z ω) := fun t ↦
    integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS he₀ hm₀ hA2 hov t
  have hY₀_Q : Integrable (Y false) (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₀_int
  have hY₁_Q : Integrable (Y true) (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₁_int
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_meas : Measurable[sigmaXZ X Z] wS := by
    have hπ_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    exact (measurable_sigmaXZ_comp_X X Z (hπ_j.mul measurable_const)).inv
  have hwS_sm : StronglyMeasurable[sigmaXZ X Z] wS := hwS_meas.stronglyMeasurable
  have hwS_bd : ∀ ω, ‖wS ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦
    norm_inv_piS_mul_areaProb_le hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω
  have hL_rew : areaATE P A Y j = P.real {ω | S ω = true} *
      ∫ ω, (wS ω * πA₀ j (X ω) (Z ω)) * (Y true ω - Y false ω) ∂(sampledMeasure P S) := by
    rw [areaATE_eq_sampled_piA_mul_diff hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS hπA₀ hA1 hov hA4 j]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp [wS]; ring
  have hR_rew : ∫ ω, (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω)) ∂P =
      P.real {ω | S ω = true} *
        ∫ ω, (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω)
          ∂(sampledMeasure P S) := by
    have hrew : (fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) =
        fun ω ↦ boolInd (S ω) *
          ((wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω)) := by
      ext ω; dsimp [wS]; ring
    rw [hrew, integral_boolInd_mul_eq hS hS0]
  rw [hL_rew, hR_rew]
  congr 1
  have hL_ce := dr_condExp_outcome_diff_eq hX hZ hS0 hY₀_Q hY₁_Q hπA₀ hov
    (fun t ↦ (hm₀_ce t).2) j hwS_sm hwS_bd
  let gA : Ω → ℝ := fun ω ↦ wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))
  have hgA_sm : StronglyMeasurable[sigmaXZ X Z] gA :=
    hwS_sm.mul ((stronglyMeasurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 true)).sub
      (stronglyMeasurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 false)))
  have hprod_int : Integrable (fun ω ↦ gA ω * areaInd j (A ω)) (sampledMeasure P S) := by
    have hgA_int : Integrable gA (sampledMeasure P S) :=
      ((hm₀_ce true).1.sub (hm₀_ce false).1).bdd_mul
        (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (Eventually.of_forall hwS_bd)
    have heq : (fun ω ↦ gA ω * areaInd j (A ω)) = fun ω ↦ areaInd j (A ω) * gA ω := by
      ext ω; ring
    rw [heq]; exact hgA_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hR_ce := dr_condExp_area_diff_eq hX hZ hA hS0 hπA₀ j hgA_sm hprod_int
  rw [hL_ce, hR_ce]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp [gA]; ring

/-- Doubly robust identification (propensity + area branch): under `(A1)`–`(A4)` and
`sampledMeasure P S`-integrable `m`, if `e (X, Z) = e₀ (X, Z)` and `πA j (X, Z) = πA₀ j (X, Z)`
a.e. under `sampledMeasure P S`, then `areaATE P A Y j = ∫ drScore ∂P`. -/
theorem drScore_expectation_eq_of_propensity_area
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S))
    (he_eq : (fun ω ↦ e (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ e₀ (X ω) (Z ω))
    (hπA_eq : (fun ω ↦ πA j (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ πA₀ j (X ω) (Z ω)) :
    areaATE P A Y j =
      ∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P := by
  obtain ⟨ε, hε, _, hε_πA₀, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  have he_ov : ∀ᵐ ω ∂(sampledMeasure P S), ε ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - ε := by
    filter_upwards [he_eq] with ω hω
    rw [hω]; exact ⟨(hε_e₀ (X ω) (Z ω)).1.le, (hε_e₀ (X ω) (Z ω)).2.le⟩
  have hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ 1 := by
    filter_upwards [hπA_eq] with ω hω
    rw [hω, abs_le]
    exact ⟨by linarith [(hε_πA₀ j (X ω) (Z ω)).1], by linarith [(hε_πA₀ j (X ω) (Z ω)).2]⟩
  have hsub := drScore_expectation_sub_areaATE_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas hε he_ov hπA_bd hm_int
  have hzero_int : ∫ ω, (πS (X ω) j * areaProb P A j)⁻¹ *
      ((πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) *
          ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
            (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) +
        πA j (X ω) (Z ω) * (e₀ (X ω) (Z ω) - e (X ω) (Z ω)) *
          ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) / e (X ω) (Z ω) +
            (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))))
      ∂(sampledMeasure P S) = 0 := by
    rw [← (by simp : ∫ _ : Ω, (0 : ℝ) ∂(sampledMeasure P S) = 0)]
    refine integral_congr_ae ?_
    filter_upwards [he_eq, hπA_eq] with ω h1 h2
    simp [h1, h2]
  rw [hzero_int, mul_zero] at hsub
  exact (sub_eq_zero.mp hsub).symm

private lemma dr_arm_expectation_zero_of_integrable
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (t : Bool) {u : Ω → ℝ} (hu_meas : Measurable[sigmaXZ X Z] u)
    (hu_int : Integrable (fun ω ↦ u ω *
      ((if t then boolInd (T ω) else 1 - boolInd (T ω)) *
        (realizedOutcome T Y ω - m₀ t (X ω) (Z ω)))) (sampledMeasure P S)) :
    ∫ ω, u ω * ((if t then boolInd (T ω) else 1 - boolInd (T ω)) *
      (realizedOutcome T Y ω - m₀ t (X ω) (Z ω))) ∂(sampledMeasure P S) = 0 := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hm₀_ce := integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS he₀ hm₀ hA2 hov t
  have hYt_Q : Integrable (Y t) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; cases t
    · exact integrable_cond_of_integrable hY₀_int
    · exact integrable_cond_of_integrable hY₁_int
  let gM : ℕ → Ω → ℝ := fun M ω ↦ max (-(M : ℝ)) (min (M : ℝ) (u ω))
  have hgM_meas : ∀ M, Measurable[sigmaXZ X Z] (gM M) := fun M ↦
    measurable_const.max (measurable_const.min hu_meas)
  have hgM_bd : ∀ M ω, ‖gM M ω‖ ≤ (M : ℝ) := fun M ω ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgM_le : ∀ M ω, |gM M ω| ≤ |u ω| := fun M ω ↦ by
    dsimp only [gM]; rw [abs_le]
    exact ⟨le_max_of_le_right
        (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg M)) (neg_abs_le _)),
      max_le ((neg_nonpos.mpr (Nat.cast_nonneg M)).trans (abs_nonneg _))
        ((min_le_right _ _).trans (le_abs_self _))⟩
  have hM_zero : ∀ M : ℕ, ∫ ω, gM M ω * ((if t then boolInd (T ω) else 1 - boolInd (T ω)) *
      (realizedOutcome T Y ω - m₀ t (X ω) (Z ω))) ∂Q = 0 := fun M ↦ by
    have hgM_aesm : AEStronglyMeasurable (gM M) Q :=
      ((hgM_meas M).mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
    have hb1 := hYt_Q.bdd_mul hgM_aesm (Eventually.of_forall (hgM_bd M))
    have hb2 := hm₀_ce.1.bdd_mul hgM_aesm (Eventually.of_forall (hgM_bd M))
    cases t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [dr_condExp_control_eq hX hZ hT hY₀_meas hY₁_meas hYt_Q hS0 he₀ hm₀_ce.2 hA2 hov
        ((isOutcomeRegression_iff.mp hm₀).1 false) (hgM_meas M).stronglyMeasurable hb1 hb2 hb2]
      simp
    · simp only [↓reduceIte]
      rw [dr_condExp_treated_eq hX hZ hT hY₀_meas hY₁_meas hYt_Q hS0 he₀ hm₀_ce.2 hA2 hov
        ((isOutcomeRegression_iff.mp hm₀).1 true) (hgM_meas M).stronglyMeasurable hb1 hb2 hb2]
      simp
  have hy_m : Measurable (realizedOutcome (T ·) Y) := by
    have heq : realizedOutcome T Y = fun ω ↦
        boolInd (T ω) * Y true ω + (1 - boolInd (T ω)) * Y false ω := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact ((measurable_boolInd_comp hT).mul hY₁_meas).add
      ((measurable_const.sub (measurable_boolInd_comp hT)).mul hY₀_meas)
  have hfac_m : Measurable (fun ω ↦ (if t then boolInd (T ω) else 1 - boolInd (T ω)) *
      (realizedOutcome T Y ω - m₀ t (X ω) (Z ω))) := by
    have hm_t := ((isOutcomeRegression_iff.mp hm₀).1 t).comp (hX.prodMk hZ)
    have ht_m : Measurable (fun ω ↦ if t then boolInd (T ω) else 1 - boolInd (T ω)) := by
      cases t
      · exact measurable_const.sub (measurable_boolInd_comp hT)
      · exact measurable_boolInd_comp hT
    exact ht_m.mul (hy_m.sub hm_t)
  have hlim : Tendsto (fun M : ℕ ↦ ∫ ω, gM M ω *
      ((if t then boolInd (T ω) else 1 - boolInd (T ω)) *
        (realizedOutcome T Y ω - m₀ t (X ω) (Z ω))) ∂Q) atTop
      (𝓝 (∫ ω, u ω * ((if t then boolInd (T ω) else 1 - boolInd (T ω)) *
        (realizedOutcome T Y ω - m₀ t (X ω) (Z ω))) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ ‖u ω * ((if t then boolInd (T ω) else 1 - boolInd (T ω)) *
        (realizedOutcome T Y ω - m₀ t (X ω) (Z ω)))‖)
      (fun M ↦ (((hgM_meas M).mono (sigmaXZ_le hX hZ) le_rfl).mul hfac_m).aestronglyMeasurable)
      hu_int.norm (fun M ↦ Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hgM_le M ω) (by positivity))
      (Eventually.of_forall fun ω ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |u ω|
        refine tendsto_atTop_of_eventually_const fun M (hM : N ≤ M) ↦ ?_
        have hbd := abs_le.mp (hN.trans (Nat.cast_le.mpr hM))
        congr 2; dsimp only [gM]; rw [min_eq_right hbd.2, max_eq_right hbd.1])
  rw [show (fun M : ℕ ↦ ∫ ω, gM M ω * ((if t then boolInd (T ω) else 1 - boolInd (T ω)) *
      (realizedOutcome T Y ω - m₀ t (X ω) (Z ω))) ∂Q) = fun _ ↦ 0 from funext hM_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Doubly robust identification (outcome branch under score integrability): under `(A1)`–`(A4)`
and `Integrable drScore P`, if `m t (X, Z) = m₀ t (X, Z)` a.e. under `sampledMeasure P S` for
`t ∈ {false, true}`, then `areaATE P A Y j = ∫ drScore ∂P`, without requiring working-model
overlap on `e` or boundedness of `πA`. -/
theorem drScore_expectation_eq_of_outcome_integrable
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    (hdr_int : Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P)
    (hm_eq : ∀ t, (fun ω ↦ m t (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ m₀ t (X ω) (Z ω)) :
    areaATE P A Y j =
      ∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_ce := fun t ↦ integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS he₀ hm₀ hA2 hov t
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_meas : Measurable[sigmaXZ X Z] wS :=
    (measurable_sigmaXZ_comp_X X Z (((isSamplingProb_iff.mp hπS).1.comp
      (measurable_id.prodMk measurable_const)).mul measurable_const)).inv
  have hwS_bd : ∀ ω, ‖wS ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦
    norm_inv_piS_mul_areaProb_le hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω
  let u₁ : Ω → ℝ := fun ω ↦ wS ω * πA j (X ω) (Z ω) / e (X ω) (Z ω)
  let u₀ : Ω → ℝ := fun ω ↦ wS ω * πA j (X ω) (Z ω) / (1 - e (X ω) (Z ω))
  have hu₁_meas : Measurable[sigmaXZ X Z] u₁ :=
    (hwS_meas.mul (measurable_sigmaXZ_comp hπA_meas)).div (measurable_sigmaXZ_comp he_meas)
  have hu₀_meas : Measurable[sigmaXZ X Z] u₀ :=
    (hwS_meas.mul (measurable_sigmaXZ_comp hπA_meas)).div
      (measurable_const.sub (measurable_sigmaXZ_comp he_meas))
  have hdr_Q : Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable hdr_int
  have hS_ae : ∀ᵐ ω ∂Q, S ω = true := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact ae_cond_mem (hS (measurableSet_singleton true))
  have hscore_ae : (fun ω ↦ drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) =ᵐ[Q] fun ω ↦
      u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω))) -
        u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω))) +
        (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω) := by
    filter_upwards [hS_ae, hm_eq true, hm_eq false] with ω hSω h1 h0
    rw [drScore_eq_simplified]; simp only [hSω, boolInd_true, h1, h0]; dsimp [u₁, u₀, wS]; ring
  have hterm2_int : Integrable (fun ω ↦
      (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω)) Q := by
    have hwm_int := ((hm₀_ce true).1.sub (hm₀_ce false).1).bdd_mul
      (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (Eventually.of_forall hwS_bd)
    rw [show (fun ω ↦ (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω)) =
        fun ω ↦ areaInd j (A ω) * (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) from
      funext fun ω ↦ by ring]
    exact hwm_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hdiff_int : Integrable (fun ω ↦
      u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω))) -
        u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)))) Q :=
    ((hdr_Q.congr hscore_ae).sub hterm2_int).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have harm1_int : Integrable (fun ω ↦
      u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)))) Q := by
    have heq : (fun ω ↦ u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)))) =
        fun ω ↦ boolInd (T ω) * (u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω -
          m₀ true (X ω) (Z ω))) - u₀ ω * ((1 - boolInd (T ω)) *
          (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)))) := by
      ext ω; cases hTω : T ω <;> simp [hTω]
    rw [heq]; exact hdiff_int.bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (T ω))
  have harm0_int : Integrable (fun ω ↦
      u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)))) Q := by
    have heq : (fun ω ↦ u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω -
          m₀ false (X ω) (Z ω)))) = fun ω ↦ -(1 - boolInd (T ω)) * (u₁ ω * (boolInd (T ω) *
          (realizedOutcome T Y ω - m₀ true (X ω) (Z ω))) - u₀ ω * ((1 - boolInd (T ω)) *
          (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)))) := by
      ext ω; cases hTω : T ω <;> simp [hTω]
    rw [heq]
    have hneg_m : Measurable (fun ω ↦ -(1 - boolInd (T ω))) :=
      (measurable_const.sub (measurable_boolInd_comp hT)).neg
    exact hdiff_int.bdd_mul hneg_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [norm_neg]; exact norm_one_sub_boolInd_le_one (T ω))
  have harm1_zero := dr_arm_expectation_zero_of_integrable hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS he₀ hm₀ hA2 hov true hu₁_meas (by simpa only [↓reduceIte] using harm1_int)
  have harm0_zero := dr_arm_expectation_zero_of_integrable hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS he₀ hm₀ hA2 hov false hu₀_meas
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using harm0_int)
  have hP_score : ∫ ω, drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P =
      P.real {ω | S ω = true} * ∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂Q := by
    dsimp only [Q]
    conv_lhs =>
      rw [show (fun ω ↦ drScore πS (areaProb P A) m e πA j (realizedOutcome T Y ω) (X ω) (Z ω)
          (T ω) (A ω) (S ω)) = fun ω ↦ boolInd (S ω) * drScore πS (areaProb P A) m e πA j
          (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) from
        funext fun ω ↦ by cases hSω : S ω <;> simp [drScore_def],
        integral_boolInd_mul_eq hS hS0]
  have hQ_score : ∫ ω, drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂Q =
      ∫ ω, (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω) ∂Q := by
    have harm1_zero' : ∫ ω, u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω -
        m₀ true (X ω) (Z ω))) ∂Q = 0 := by
      simpa only [↓reduceIte] using harm1_zero
    have harm0_zero' : ∫ ω, u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω -
        m₀ false (X ω) (Z ω))) ∂Q = 0 := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using harm0_zero
    rw [integral_congr_ae hscore_ae, integral_add hdiff_int hterm2_int,
      integral_sub harm1_int harm0_int, harm1_zero', harm0_zero']
    ring
  have hred := drScore_outcome_reduction_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j
  have hred_rew : ∫ ω, (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω)) ∂P = P.real {ω | S ω = true} *
      ∫ ω, (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω) ∂Q := by
    rw [show (fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) = fun ω ↦ boolInd (S ω) *
        ((wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω)) from
      funext fun ω ↦ by dsimp [wS]; ring, integral_boolInd_mul_eq hS hS0]
  rw [hP_score, hQ_score, ← hred_rew, ← hred]

/-- Under `(A1)`–`(A4)`, if `(e, πA) = (e₀, πA₀)` a.e. under `sampledMeasure P S` and
`drScore` is `P`-integrable, then each working outcome regression `m t (X, Z)` is automatically
`sampledMeasure P S`-integrable. -/
theorem integrable_m_of_integrable_drScore
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (hdr_int : Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P)
    (he_eq : (fun ω ↦ e (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ e₀ (X ω) (Z ω))
    (hπA_eq : (fun ω ↦ πA j (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ πA₀ j (X ω) (Z ω)) :
    ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S) := by
  intro t
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  have hp_le : areaProb P A j ≤ 1 := by rw [areaProb_def]; exact measureReal_le_one
  obtain ⟨ε, hε, hε_πS, hε_πA₀, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  have hdr_Q : Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable hdr_int
  have hYt_Q : Integrable (Y t) Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; cases t
    · exact integrable_cond_of_integrable hY₀_int
    · exact integrable_cond_of_integrable hY₁_int
  let S_t : Set Ω := {ω | A ω ≠ j ∧ T ω = t}
  have hmS_t : MeasurableSet S_t :=
    (hA (measurableSet_singleton j)).compl.inter (hT (measurableSet_singleton t))
  let e_t : Ω → ℝ := fun ω ↦ if t then e₀ (X ω) (Z ω) else 1 - e₀ (X ω) (Z ω)
  let c_t : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹ * (πA₀ j (X ω) (Z ω) / e_t ω)
  have he_t_meas : Measurable[sigmaXZ X Z] e_t := by
    cases t
    · exact measurable_const.sub (measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he₀).1)
    · exact measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he₀).1
  have he_t_Ioo : ∀ ω, e_t ω ∈ Set.Ioo ε (1 - ε) := fun ω ↦ by
    cases t
    · simp only [e_t, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith [(hε_e₀ (X ω) (Z ω)).2], by linarith [(hε_e₀ (X ω) (Z ω)).1]⟩
    · exact hε_e₀ (X ω) (Z ω)
  have hc_t_meas : Measurable c_t := by
    have hπS_m := ((isSamplingProb_iff.mp hπS).1.comp
      (measurable_id.prodMk (measurable_const : Measurable fun _ : 𝒳 ↦ j))).comp hX
    have hπA_m := ((isSampleAreaProb_iff.mp hπA₀).1 j).comp (hX.prodMk hZ)
    exact (hπS_m.mul measurable_const).inv.mul
      (hπA_m.div (he_t_meas.mono (sigmaXZ_le hX hZ) le_rfl))
  have hc_t_lb : ∀ ω, ε ≤ c_t ω := fun ω ↦ by
    have hπS_le : πS (X ω) j ≤ 1 := by linarith [(hε_πS j (X ω)).2]
    have het_le : e_t ω ≤ 1 := by linarith [(he_t_Ioo ω).2]
    have hden_pos : 0 < πS (X ω) j * areaProb P A j * e_t ω :=
      mul_pos (mul_pos (hε.trans (hε_πS j (X ω)).1) hp_pos) (hε.trans (he_t_Ioo ω).1)
    have hden_le : πS (X ω) j * areaProb P A j * e_t ω ≤ 1 := by
      have h12 : πS (X ω) j * areaProb P A j ≤ 1 :=
        (mul_le_mul hπS_le hp_le hp_pos.le zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul h12 het_le (hε.trans (he_t_Ioo ω).1).le zero_le_one).trans_eq (mul_one 1)
    rw [show c_t ω = πA₀ j (X ω) (Z ω) * (πS (X ω) j * areaProb P A j * e_t ω)⁻¹ from by
      dsimp only [c_t]; ring]
    calc ε = ε * 1 := (mul_one ε).symm
      _ ≤ πA₀ j (X ω) (Z ω) * (πS (X ω) j * areaProb P A j * e_t ω)⁻¹ :=
          mul_le_mul (hε_πA₀ j (X ω) (Z ω)).1.le ((one_le_inv₀ hden_pos).mpr hden_le)
            zero_le_one (hε.trans (hε_πA₀ j (X ω) (Z ω)).1).le
  have hc_t_ub : ∀ ω, ‖c_t ω‖ ≤ (ε ^ 2 * areaProb P A j)⁻¹ := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hε.le.trans (hc_t_lb ω))]
    have hden_pos : 0 < πS (X ω) j * e_t ω * areaProb P A j :=
      mul_pos (mul_pos (hε.trans (hε_πS j (X ω)).1) (hε.trans (he_t_Ioo ω).1)) hp_pos
    have hden_lb : ε ^ 2 * areaProb P A j ≤ πS (X ω) j * e_t ω * areaProb P A j := by
      have hsq : ε ^ 2 ≤ πS (X ω) j * e_t ω := by
        rw [sq]; exact mul_le_mul (hε_πS j (X ω)).1.le (he_t_Ioo ω).1.le hε.le
          (hε.trans (hε_πS j (X ω)).1).le
      exact mul_le_mul_of_nonneg_right hsq hp_pos.le
    rw [show c_t ω = πA₀ j (X ω) (Z ω) * (πS (X ω) j * e_t ω * areaProb P A j)⁻¹ from by
      dsimp only [c_t]; ring]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr hden_pos.le) (by linarith [(hε_πA₀ j (X ω)
      (Z ω)).2])).trans (inv_anti₀ (mul_pos (sq_pos_of_pos hε) hp_pos) hden_lb)
  have hS_ae : ∀ᵐ ω ∂Q, S ω = true := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact ae_cond_mem (hS (measurableSet_singleton true))
  have hcm_eq : S_t.indicator (fun ω ↦ c_t ω * m t (X ω) (Z ω)) =ᵐ[Q]
      S_t.indicator (fun ω ↦ c_t ω * Y t ω - (if t then (1 : ℝ) else -1) *
        drScore πS (areaProb P A) m e πA j (realizedOutcome T Y ω)
          (X ω) (Z ω) (T ω) (A ω) (S ω)) := by
    filter_upwards [hS_ae, he_eq, hπA_eq] with ω hSω heω hπAω
    by_cases hω : ω ∈ S_t
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      obtain ⟨hAω, hTω⟩ := hω
      rw [drScore_eq_simplified, hSω, boolInd_true, areaInd_of_ne hAω, heω, hπAω,
        realizedOutcome_apply]
      cases t <;> rw [hTω] <;> simp [e_t, c_t] <;> ring
    · simp only [Set.indicator_of_notMem hω]
  have hm_ind_int : Integrable (S_t.indicator (fun ω ↦ |m t (X ω) (Z ω)|)) Q := by
    have hcm_int : Integrable (S_t.indicator (fun ω ↦ c_t ω * m t (X ω) (Z ω))) Q :=
      (((hYt_Q.bdd_mul hc_t_meas.aestronglyMeasurable (Eventually.of_forall hc_t_ub)).sub
        (hdr_Q.const_mul _)).indicator hmS_t).congr hcm_eq.symm
    refine (hcm_int.norm.const_mul ε⁻¹).mono'
      ((continuous_abs.measurable.comp ((hm_meas t).comp (hX.prodMk hZ))).indicator
        hmS_t).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ S_t
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.norm_eq_abs, abs_abs,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (hε.le.trans (hc_t_lb ω))]
      calc |m t (X ω) (Z ω)| = ε⁻¹ * (ε * |m t (X ω) (Z ω)|) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * (c_t ω * |m t (X ω) (Z ω)|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc_t_lb ω) (abs_nonneg _))
              (by positivity)
    · simp [Set.indicator_of_notMem hω]
  let f_n : ℕ → Ω → ℝ := fun n ω ↦ min |m t (X ω) (Z ω)| (n : ℝ)
  have hf_n_meas : ∀ n, Measurable[sigmaXZ X Z] (f_n n) := fun n ↦
    (continuous_abs.measurable.comp (measurable_sigmaXZ_comp (hm_meas t))).min measurable_const
  have hf_n_int : ∀ n, Integrable (f_n n) Q := fun n ↦ Integrable.of_bound
    ((hf_n_meas n).mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]; exact min_le_right _ _)
  let ind_T : Ω → ℝ := {ω' | T ω' = t}.indicator (fun _ ↦ (1 : ℝ))
  have hind_T_int : Integrable ind_T Q :=
    (integrable_const 1).indicator (hT (measurableSet_singleton t))
  have he_t_ce : Q[ind_T | sigmaXZ X Z] =ᵐ[Q] e_t := by
    cases t
    · rw [show ind_T = fun ω ↦ 1 - boolInd (T ω) from funext fun ω ↦
          (one_sub_boolInd_eq_indicator T ω).symm]
      filter_upwards [condExp_boolInd_eq_one_sub hT (sigmaXZ_le hX hZ),
        (isSamplePropensity_iff.mp he₀).2] with ω hsub heω
      have heω' : Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω = e₀ (X ω) (Z ω) := heω
      simpa [e_t, heω'] using hsub
    · rw [show ind_T = fun ω ↦ boolInd (T ω) from funext fun ω ↦ (boolInd_eq_indicator T ω).symm]
      simpa [e_t] using (isSamplePropensity_iff.mp he₀).2
  have hf_n_bound : ∀ n : ℕ, ∫ ω, f_n n ω ∂Q ≤
      ε⁻¹ ^ 2 * ∫ ω, S_t.indicator (fun ω' ↦ |m t (X ω') (Z ω')|) ω ∂Q := fun n ↦ by
    have hg_meas_sup : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z]
        (fun ω ↦ ind_T ω * f_n n ω) := by
      have hT_m : Measurable[MeasurableSpace.comap
          (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance] ind_T :=
        measurable_const.indicator (((measurable_snd.comp measurable_snd).comp
          (comap_measurable _)) (measurableSet_singleton t))
      exact (hT_m.mono le_sup_left le_rfl).mul ((hf_n_meas n).mono le_sup_right le_rfl)
    have hg_int : Integrable (fun ω ↦ ind_T ω * f_n n ω) Q :=
      (hf_n_int n).bdd_mul hind_T_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
    have hA_drop := integral_sampled_areaInd_mul_eq hX hZ hA hT hY₀_meas hY₁_meas hπA₀ hA4 j
      hg_meas_sup hg_int
    let w_n : Ω → ℝ := fun ω ↦ (1 - πA₀ j (X ω) (Z ω)) * f_n n ω
    have hw_n_sm : StronglyMeasurable[sigmaXZ X Z] w_n :=
      ((measurable_const.sub (measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j))).mul
        (hf_n_meas n)).stronglyMeasurable
    have h1π_bd : ∀ ω, ‖1 - πA₀ j (X ω) (Z ω)‖ ≤ 1 := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hε_πA₀ j (X ω) (Z ω)).2], by linarith [(hε_πA₀ j (X ω) (Z ω)).1]⟩
    have hprod_int : Integrable (fun ω ↦ ind_T ω * w_n ω) Q := by
      rw [show (fun ω ↦ ind_T ω * w_n ω) = fun ω ↦ (1 - πA₀ j (X ω) (Z ω)) *
          (ind_T ω * f_n n ω) from funext fun ω ↦ by dsimp [w_n]; ring]
      exact hg_int.bdd_mul (measurable_const.sub (((isSampleAreaProb_iff.mp hπA₀).1 j).comp
        (hX.prodMk hZ))).aestronglyMeasurable (Eventually.of_forall h1π_bd)
    have hce_mul : Q[fun ω ↦ ind_T ω * w_n ω | sigmaXZ X Z] =ᵐ[Q] fun ω ↦ e_t ω * w_n ω := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_right hw_n_sm hprod_int hind_T_int,
        he_t_ce] with ω hpull hce
      change Q[fun ω ↦ ind_T ω * w_n ω | sigmaXZ X Z] ω = Q[ind_T | sigmaXZ X Z] ω * w_n ω at hpull
      rw [hpull, hce]
    have hSt_eq : ∫ ω, S_t.indicator (fun ω' ↦ f_n n ω') ω ∂Q = ∫ ω, e_t ω * w_n ω ∂Q := by
      have harea_int := hg_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
      have hπA_int : Integrable (fun ω ↦ πA₀ j (X ω) (Z ω) * (ind_T ω * f_n n ω)) Q :=
        hg_int.bdd_mul (c := 1) (((isSampleAreaProb_iff.mp hπA₀).1 j).comp
          (hX.prodMk hZ)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          have h := hε_πA₀ j (X ω) (Z ω)
          exact ⟨by linarith [h.1, hε], by linarith [h.2]⟩)
      rw [show S_t.indicator (fun ω' ↦ f_n n ω') = fun ω ↦ ind_T ω * f_n n ω -
            areaInd j (A ω) * (ind_T ω * f_n n ω) from funext fun ω ↦ by
          by_cases hAω : A ω = j <;> by_cases hTω : T ω = t <;> simp [S_t, ind_T, hAω, hTω],
        integral_sub hg_int harea_int, hA_drop, ← integral_sub hg_int hπA_int,
        show (fun ω ↦ ind_T ω * f_n n ω - πA₀ j (X ω) (Z ω) * (ind_T ω * f_n n ω)) =
          fun ω ↦ ind_T ω * w_n ω from funext fun ω ↦ by dsimp [w_n]; ring,
        ← integral_condExp (sigmaXZ_le hX hZ), integral_congr_ae hce_mul]
    have hε_sq_le : ε ^ 2 * ∫ ω, f_n n ω ∂Q ≤ ∫ ω, e_t ω * w_n ω ∂Q := by
      rw [← integral_const_mul]
      refine integral_mono ((hf_n_int n).const_mul (ε ^ 2)) (integrable_condExp.congr hce_mul)
        fun ω ↦ ?_
      have hπ := hε_πA₀ j (X ω) (Z ω)
      have he1π := mul_le_mul (he_t_Ioo ω).1.le
        (by linarith [hπ.2] : ε ≤ 1 - πA₀ j (X ω) (Z ω)) hε.le (hε.trans (he_t_Ioo ω).1).le
      calc ε ^ 2 * f_n n ω = (ε * ε) * f_n n ω := by ring
        _ ≤ (e_t ω * (1 - πA₀ j (X ω) (Z ω))) * f_n n ω :=
            mul_le_mul_of_nonneg_right he1π (le_min (abs_nonneg _) (Nat.cast_nonneg n))
        _ = e_t ω * w_n ω := by dsimp [w_n]; ring
    have hSt_le : ∫ ω, S_t.indicator (fun ω' ↦ f_n n ω') ω ∂Q ≤
        ∫ ω, S_t.indicator (fun ω' ↦ |m t (X ω') (Z ω')|) ω ∂Q :=
      integral_mono ((hf_n_int n).indicator hmS_t) hm_ind_int fun ω ↦ by
        by_cases hω : ω ∈ S_t
        · simp [Set.indicator_of_mem hω, f_n]
        · simp [Set.indicator_of_notMem hω]
    rw [← hSt_eq] at hε_sq_le
    calc ∫ ω, f_n n ω ∂Q = (ε ^ 2)⁻¹ * (ε ^ 2 * ∫ ω, f_n n ω ∂Q) := by field_simp [hε.ne']
      _ ≤ (ε ^ 2)⁻¹ * ∫ ω, S_t.indicator (fun ω' ↦ |m t (X ω') (Z ω')|) ω ∂Q :=
          mul_le_mul_of_nonneg_left (hε_sq_le.trans hSt_le) (by positivity)
      _ = ε⁻¹ ^ 2 * ∫ ω, S_t.indicator (fun ω' ↦ |m t (X ω') (Z ω')|) ω ∂Q := by rw [inv_pow]
  refine ⟨((hm_meas t).comp (hX.prodMk hZ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun ω ↦ ‖m t (X ω) (Z ω)‖ₑ) =
      fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (f_n n ω) from funext fun ω ↦ by
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    let norm_m := |m t (X ω) (Z ω)|
    let ⟨N, hN⟩ := exists_nat_ge norm_m
    exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (le_min le_rfl hN)),
    lintegral_iSup (fun n ↦ ((hf_n_meas n).mono (sigmaXZ_le hX hZ) le_rfl).ennreal_ofReal)
      (fun _ _ h _ ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h)))]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top
    (r := ε⁻¹ ^ 2 * ∫ ω, S_t.indicator (fun ω' ↦ |m t (X ω') (Z ω')|) ω ∂Q))
  rw [← ofReal_integral_eq_lintegral_ofReal (hf_n_int n)
    (Eventually.of_forall fun ω ↦ le_min (abs_nonneg _) (Nat.cast_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (hf_n_bound n)

/-- **Theorem 1 (`thm:dr`, Doubly Robust Identification)**: Under Assumptions `(A1)`–`(A4)` and
integrability of the working doubly robust score under `P`,
$\tau_j = \mathbb{E}[\phi_{ij}(W_i, \widetilde{\eta})]$ holds if either
$\widetilde{m}_t = m_t$ for $t \in \{0, 1\}$ or $(\widetilde{e}, \widetilde{\pi}_A) = (e, \pi_A)$
a.e. under `sampledMeasure P S`. -/
theorem dr_identification
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    (hdr_int : Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P)
    (hdr : (∀ t, (fun ω ↦ m t (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ m₀ t (X ω) (Z ω)) ∨
      (((fun ω ↦ e (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ e₀ (X ω) (Z ω)) ∧
        ((fun ω ↦ πA j (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ πA₀ j (X ω) (Z ω)))) :
    areaATE P A Y j =
      ∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P := by
  rcases hdr with hm_eq | ⟨he_eq, hπA_eq⟩
  · exact drScore_expectation_eq_of_outcome_integrable hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int
      hY₁_int hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j he_meas hπA_meas hdr_int hm_eq
  · have hm_int := integrable_m_of_integrable_drScore hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int
      hY₁_int hπS hπA₀ he₀ hov hA4 j hm_meas hdr_int he_eq hπA_eq
    exact drScore_expectation_eq_of_propensity_area hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int
      hY₁_int hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas hm_int he_eq hπA_eq

end DoublyRobustTheorem

end

end Papers.arxiv_2605_03285
