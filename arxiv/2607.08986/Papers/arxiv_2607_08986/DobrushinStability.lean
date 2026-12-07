module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08986.CharacteristicFlow
public import Papers.arxiv_2607_08986.KantorovichDuality

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Dobrushin Stability in Wasserstein-1 for Lagrangian Vlasov Solutions

This module formalizes the mild trajectory difference estimate, the integral Grönwall inequality,
windowed Dobrushin stability `dobrushinOn`, and global Dobrushin stability `dobrushin` in the
Wasserstein-1 distance for Lagrangian Vlasov solutions from Joseph K. Miller,
*A Formalization of the Mean-Field Derivation of the Vlasov Equation* (`arXiv:2607.08986v2`).

## Main declarations

* `Papers.arxiv_2607_08986.flow_difference_mild_bound`: mild integral-form bound on the
  phase-space discrepancy between two characteristic trajectories driven by a coupling.
* `Papers.arxiv_2607_08986.gronwall_mild_le`: integral Grönwall inequality via
  `TauCeti.le_mul_exp_of_le_add_mul_integral`.
* `Papers.arxiv_2607_08986.dobrushinOn`: windowed Dobrushin stability estimate on $[0, T]$ with
  explicit rate $C = 2 \max(1, L)$.
* `Papers.arxiv_2607_08986.dobrushin`: global Dobrushin stability estimate for Lagrangian
  Vlasov solutions with finite first moments.
* `Papers.arxiv_2607_08986.dobrushin_uniform`: global Dobrushin stability with the rate constant
  quantified uniformly over all pairs of Lagrangian Vlasov solutions.

## Source correspondence

* Section 1.3, Theorem 1.5 (`\label{thm:dob}`), Section 3.3 lines 900–934, and Appendix A
  lines 1281–1294 -> `flow_difference_mild_bound`, `gronwall_mild_le`, `dobrushinOn`, `dobrushin`,
  `dobrushin_uniform`
-/

public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08986

/-! ### Mild Trajectory Estimate and Integral Grönwall Inequality -/

/-- Dominated integrability and continuity on $[0, T]$ of the coupled trajectory discrepancy
$u(s) = \int \mathrm{dist}(\Phi_1(s, q_1), \Phi_2(s, q_2))\,d\pi(q)$. -/
private theorem exists_dom_coupling_dist {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {f g : ℝ → Measure (PhaseSpace d)}
    {charX₁ charV₁ charX₂ charV₂ : ℝ → PhaseSpace d → PhysSpace d} {T : ℝ} (hT : 0 ≤ T)
    (hflow₁ : IsCharacteristicFlowOn gradW (fun t ↦ spatialMarginal (f t)) charX₁ charV₁ T)
    (hflow₂ : IsCharacteristicFlowOn gradW (fun t ↦ spatialMarginal (g t)) charX₂ charV₂ T)
    (hf_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
    (hg_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (g t))
    {π : Measure (PhaseSpace d × PhaseSpace d)} (hπ : IsCoupling π (f 0) (g 0)) :
    ∃ dom : PhaseSpace d × PhaseSpace d → ℝ,
      Integrable dom π ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ q : PhaseSpace d × PhaseSpace d,
        ‖dist (charX₁ s q.1, charV₁ s q.1) (charX₂ s q.2, charV₂ s q.2)‖ ≤ dom q) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (fun q : PhaseSpace d × PhaseSpace d ↦
          dist (charX₁ s q.1, charV₁ s q.1) (charX₂ s q.2, charV₂ s q.2)) π) ∧
      ContinuousOn (fun s ↦ ∫ q,
        dist (charX₁ s q.1, charV₁ s q.1) (charX₂ s q.2, charV₂ s q.2) ∂π) (Set.Icc 0 T) := by
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hρ₁_prob : ∀ s ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (spatialMarginal (f s)) :=
    fun s hs ↦ (hf_prob s hs).isProbabilityMeasure_spatialMarginal
  have hρ₂_prob : ∀ s ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (spatialMarginal (g s)) :=
    fun s hs ↦ (hg_prob s hs).isProbabilityMeasure_spatialMarginal
  have : IsProbabilityMeasure (f 0) := (hf_prob 0 h0T).isProbabilityMeasure
  have : IsProbabilityMeasure (g 0) := (hg_prob 0 h0T).isProbabilityMeasure
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_le_of_isCharacteristicFlowOn hL hflow₁ hρ₁_prob
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_le_of_isCharacteristicFlowOn hL hflow₂ hρ₂_prob
  let K : ℝ := Real.exp ((max 1 (L : ℝ)) * T)
  let dom : PhaseSpace d × PhaseSpace d → ℝ := fun q ↦ (C₁ + C₂) + K * (‖q.1‖ + ‖q.2‖)
  have hdom_int : Integrable dom π :=
    (integrable_const (C₁ + C₂)).add
      (((hπ.integrable_comp_fst (hf_prob 0 h0T).integrable_norm).add
        (hπ.integrable_comp_snd (hg_prob 0 h0T).integrable_norm)).const_mul K)
  have hdist_le_dom : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ q : PhaseSpace d × PhaseSpace d,
      ‖dist (charX₁ s q.1, charV₁ s q.1) (charX₂ s q.2, charV₂ s q.2)‖ ≤ dom q := by
    intro s hs q
    rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    calc ‖(charX₁ s q.1, charV₁ s q.1) - (charX₂ s q.2, charV₂ s q.2)‖
        ≤ ‖(charX₁ s q.1, charV₁ s q.1)‖ + ‖(charX₂ s q.2, charV₂ s q.2)‖ := norm_sub_le _ _
      _ ≤ (C₁ + K * ‖q.1‖) + (C₂ + K * ‖q.2‖) := add_le_add (hC₁ s hs q.1) (hC₂ s hs q.2)
      _ = dom q := by dsimp [dom]; ring
  have hΦ₁_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, Measurable (fun z ↦ (charX₁ s z, charV₁ s z)) :=
    fun s hs ↦ (lipschitzWith_of_isCharacteristicFlowOn hL hflow₁ hρ₁_prob hs).continuous.measurable
  have hΦ₂_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, Measurable (fun z ↦ (charX₂ s z, charV₂ s z)) :=
    fun s hs ↦ (lipschitzWith_of_isCharacteristicFlowOn hL hflow₂ hρ₂_prob hs).continuous.measurable
  have hdist_int : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun q : PhaseSpace d × PhaseSpace d ↦
        dist (charX₁ s q.1, charV₁ s q.1) (charX₂ s q.2, charV₂ s q.2)) π :=
    fun s hs ↦ hdom_int.mono'
      ((((hΦ₁_meas s hs).comp measurable_fst).dist
        ((hΦ₂_meas s hs).comp measurable_snd)).aestronglyMeasurable)
      (.of_forall (hdist_le_dom s hs))
  refine ⟨dom, hdom_int, hdist_le_dom, hdist_int, ?_⟩
  refine MeasureTheory.continuousOn_of_dominated
    (bound := dom) (fun s hs ↦ (hdist_int s hs).aestronglyMeasurable)
    (fun s hs ↦ .of_forall (hdist_le_dom s hs)) hdom_int ?_
  refine .of_forall fun q s hs ↦ ?_
  exact ((hflow₁.hasDerivWithinAt hs q.1).continuousWithinAt).dist
    ((hflow₂.hasDerivWithinAt hs q.2).continuousWithinAt)

/-- **Mild integral-form bound on the trajectory difference of two characteristic flows.** -/
theorem flow_difference_mild_bound {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {f g : ℝ → Measure (PhaseSpace d)}
    {charX₁ charV₁ charX₂ charV₂ : ℝ → PhaseSpace d → PhysSpace d} {T : ℝ}
    (hflow₁ : IsCharacteristicFlowOn gradW (fun t ↦ spatialMarginal (f t)) charX₁ charV₁ T)
    (hflow₂ : IsCharacteristicFlowOn gradW (fun t ↦ spatialMarginal (g t)) charX₂ charV₂ T)
    (hmap₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, f t = Measure.map (fun z ↦ (charX₁ t z, charV₁ t z)) (f 0))
    (hmap₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, g t = Measure.map (fun z ↦ (charX₂ t z, charV₂ t z)) (g 0))
    (hmeas₁ : ∀ s ∈ Set.Icc (0 : ℝ) T, AEMeasurable (fun z ↦ (charX₁ s z, charV₁ s z)) (f 0))
    (hmeas₂ : ∀ s ∈ Set.Icc (0 : ℝ) T, AEMeasurable (fun z ↦ (charX₂ s z, charV₂ s z)) (g 0))
    (hf_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
    (hg_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (g t))
    {π : Measure (PhaseSpace d × PhaseSpace d)} (hπ : IsCoupling π (f 0) (g 0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (z₁ z₂ : PhaseSpace d) :
    dist (charX₁ t z₁, charV₁ t z₁) (charX₂ t z₂, charV₂ t z₂) ≤
      dist z₁ z₂ +
        ∫ s in (0 : ℝ)..t,
          ((max 1 (L : ℝ)) * dist (charX₁ s z₁, charV₁ s z₁) (charX₂ s z₂, charV₂ s z₂) +
            (L : ℝ) * ∫ q, dist (charX₁ s q.1, charV₁ s q.1) (charX₂ s q.2, charV₂ s q.2) ∂π) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let Φ₁ : ℝ → PhaseSpace d → PhaseSpace d := fun s z ↦ (charX₁ s z, charV₁ s z)
  let Φ₂ : ℝ → PhaseSpace d → PhaseSpace d := fun s z ↦ (charX₂ s z, charV₂ s z)
  have hρ₁_prob : ∀ s ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (spatialMarginal (f s)) :=
    fun s hs ↦ (hf_prob s hs).isProbabilityMeasure_spatialMarginal
  have hρ₂_prob : ∀ s ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (spatialMarginal (g s)) :=
    fun s hs ↦ (hg_prob s hs).isProbabilityMeasure_spatialMarginal
  have hΦ₁_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, Measurable (Φ₁ s) :=
    fun s hs ↦ (lipschitzWith_of_isCharacteristicFlowOn hL hflow₁ hρ₁_prob hs).continuous.measurable
  have hΦ₂_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, Measurable (Φ₂ s) :=
    fun s hs ↦ (lipschitzWith_of_isCharacteristicFlowOn hL hflow₂ hρ₂_prob hs).continuous.measurable
  obtain ⟨_, _, _, _, hu_cont⟩ :=
    exists_dom_coupling_dist hL hT hflow₁ hflow₂ hf_prob hg_prob hπ
  let u : ℝ → ℝ := fun s ↦ ∫ q, dist (Φ₁ s q.1) (Φ₂ s q.2) ∂π
  let Δ : ℝ → PhaseSpace d := fun s ↦ Φ₁ s z₁ - Φ₂ s z₂
  let Δ' : ℝ → PhaseSpace d := fun s ↦
    vlasovField gradW (fun r ↦ spatialMarginal (f r)) s (Φ₁ s z₁) -
      vlasovField gradW (fun r ↦ spatialMarginal (g r)) s (Φ₂ s z₂)
  let b : ℝ → ℝ := fun s ↦ (max 1 (L : ℝ)) * ‖Δ s‖ + (L : ℝ) * u s
  have hΔ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt Δ (Δ' s) (Set.Icc 0 t) s := by
    intro s hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    exact ((hflow₁.hasDerivWithinAt hsT z₁).sub
      (hflow₂.hasDerivWithinAt hsT z₂)).mono (Icc_subset_Icc_right ht.2)
  have hΔ_cont : ContinuousOn Δ (Set.Icc 0 t) := fun s hs ↦ (hΔ_deriv s hs).continuousWithinAt
  have hb_cont : ContinuousOn b (Set.Icc 0 t) :=
    (continuousOn_const.mul hΔ_cont.norm).add
      (continuousOn_const.mul (hu_cont.mono (Icc_subset_Icc_right ht.2)))
  let B : ℝ → ℝ := fun r ↦ ‖Δ 0‖ + ∫ s in (0 : ℝ)..r, b s
  have hB_cont : ContinuousOn B (Set.Icc 0 t) := by
    have hint_u : IntegrableOn b (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]; exact hb_cont.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint_u
    rw [uIcc_of_le ht.1] at hprim
    exact continuousOn_const.add hprim
  have hB_deriv : ∀ s ∈ Set.Ico (0 : ℝ) t, HasDerivWithinAt B (b s) (Set.Ici s) s := by
    intro s hs
    have hint : IntegrableOn b (Icc 0 t) := hb_cont.integrableOn_Icc
    have hmem : Icc 0 t ∈ 𝓝[>] s := Icc_mem_nhdsGT_of_mem hs
    have hsub : uIcc 0 s ⊆ Icc 0 t := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2.le
    have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici s) (t := Set.Ioi s)
      (hint.mono_set hsub).intervalIntegrable
      ((hb_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
        (nhdsWithin_le_of_mem hmem))
      ((hb_cont s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem)
    exact hd.const_add ‖Δ 0‖
  have hΔ_right : ∀ s ∈ Set.Ico (0 : ℝ) t, HasDerivWithinAt Δ (Δ' s) (Set.Ici s) s :=
    fun s hs ↦ (hΔ_deriv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hΔ'_le : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖Δ' s‖ ≤ b s := by
    intro s hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hπ_s : IsCoupling (Measure.map (Prod.map (Φ₁ s) (Φ₂ s)) π) (f s) (g s) := by
      rw [hmap₁ s hsT, hmap₂ s hsT]
      exact hπ.map₀ (hmeas₁ s hsT) (hmeas₂ s hsT)
    have hconv_sub := norm_convolveFunctionMeasure_sub_le_of_isCoupling hL
      (hf_prob s hsT) (hg_prob s hsT) hπ_s (charX₁ s z₁) (charX₂ s z₂)
    have hmap_int : ∫ q, dist q.1 q.2 ∂(Measure.map (Prod.map (Φ₁ s) (Φ₂ s)) π) = u s := by
      have hmeas_prod : Measurable (Prod.map (Φ₁ s) (Φ₂ s)) :=
        (hΦ₁_meas s hsT).prodMap (hΦ₂_meas s hsT)
      rw [integral_map hmeas_prod.aemeasurable continuous_dist.aestronglyMeasurable]; rfl
    rw [hmap_int] at hconv_sub
    dsimp only [Δ', b, Φ₁, Φ₂]
    rw [vlasovField_def, vlasovField_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub]
    refine max_le ?_ ?_
    · have h1 : ‖charV₁ s z₁ - charV₂ s z₂‖ ≤ ‖Δ s‖ := le_max_right _ _
      have h2 : (1 : ℝ) * ‖Δ s‖ ≤ (max 1 (L : ℝ)) * ‖Δ s‖ :=
        mul_le_mul_of_nonneg_right (le_max_left 1 (L : ℝ)) (norm_nonneg _)
      have hu_nn : 0 ≤ (L : ℝ) * u s :=
        mul_nonneg (NNReal.coe_nonneg L) (integral_nonneg fun _ ↦ dist_nonneg)
      linarith
    · rw [neg_sub_neg, norm_sub_rev]
      refine hconv_sub.trans ?_
      have h1 : ‖charX₁ s z₁ - charX₂ s z₂‖ ≤ ‖Δ s‖ := le_max_left _ _
      have h2 : (L : ℝ) * ‖charX₁ s z₁ - charX₂ s z₂‖ ≤ (max 1 (L : ℝ)) * ‖Δ s‖ :=
        calc (L : ℝ) * ‖charX₁ s z₁ - charX₂ s z₂‖
            ≤ (L : ℝ) * ‖Δ s‖ := mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg L)
          _ ≤ (max 1 (L : ℝ)) * ‖Δ s‖ :=
              mul_le_mul_of_nonneg_right (le_max_right 1 (L : ℝ)) (norm_nonneg _)
      linarith
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hΔ_cont hΔ_right
    (by simp [B]) hB_cont hB_deriv hΔ'_le ⟨ht.1, le_rfl⟩
  have hΔ0 : ‖Δ 0‖ = dist z₁ z₂ := by
    simp only [Δ, Φ₁, Φ₂, hflow₁.init_eq, hflow₂.init_eq, dist_eq_norm]
  simpa only [Δ, B, b, u, Φ₁, Φ₂, hΔ0, dist_eq_norm] using hfence

/-- **Integral Grönwall inequality for mild trajectory bounds.** -/
theorem gronwall_mild_le {u : ℝ → ℝ} {T K : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hK : 0 ≤ K)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T, u t ≤ u 0 + ∫ s in (0 : ℝ)..t, K * u s) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, u t ≤ u 0 * Real.exp (K * t) := by
  intro t ht
  have h' : ∀ r ∈ Set.Icc (0 : ℝ) T, u r ≤ u 0 + K * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
    rw [← intervalIntegral.integral_const_mul]; exact h r hr
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hu hK h' t ht

/-! ### Windowed and Global Dobrushin Stability -/

/-- **Windowed Dobrushin stability estimate on $[0, T]$.** Holds for any globally $L$-Lipschitz
interaction kernel `gradW` without requiring `gradW` to be an even potential gradient. -/
theorem dobrushinOn {d : ℕ}
    (gradW : PhysSpace d → PhysSpace d) (L : NNReal) (hL : LipschitzWith L gradW)
    {T : ℝ} (hT : 0 ≤ T)
    (f g : ℝ → Measure (PhaseSpace d))
    (hf : IsLagrangianVlasovSolutionOn gradW f T)
    (hg : IsLagrangianVlasovSolutionOn gradW g T)
    (hf_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
    (hg_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      wasserstein1 (f t) (g t) ≤
        ENNReal.ofReal (Real.exp ((2 * max 1 (L : ℝ)) * t)) * wasserstein1 (f 0) (g 0) := by
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  rcases (isLagrangianVlasovSolutionOn_def gradW f T).mp hf with
    ⟨_, charX₁, charV₁, hflow₁, hmap₁, hmeas₁⟩
  rcases (isLagrangianVlasovSolutionOn_def gradW g T).mp hg with
    ⟨_, charX₂, charV₂, hflow₂, hmap₂, hmeas₂⟩
  let Φ₁ : ℝ → PhaseSpace d → PhaseSpace d := fun s z ↦ (charX₁ s z, charV₁ s z)
  let Φ₂ : ℝ → PhaseSpace d → PhaseSpace d := fun s z ↦ (charX₂ s z, charV₂ s z)
  have hρ₁_prob : ∀ s ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (spatialMarginal (f s)) :=
    fun s hs ↦ (hf_prob s hs).isProbabilityMeasure_spatialMarginal
  have hρ₂_prob : ∀ s ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (spatialMarginal (g s)) :=
    fun s hs ↦ (hg_prob s hs).isProbabilityMeasure_spatialMarginal
  have : IsProbabilityMeasure (f 0) := (hf_prob 0 h0T).isProbabilityMeasure
  have : IsProbabilityMeasure (g 0) := (hg_prob 0 h0T).isProbabilityMeasure
  have hΦ₁_joint := continuousOn_of_isCharacteristicFlowOn hL hflow₁ hρ₁_prob
  have hΦ₂_joint := continuousOn_of_isCharacteristicFlowOn hL hflow₂ hρ₂_prob
  intro t ht
  let M : ℝ := max 1 (L : ℝ)
  have hM_nn : 0 ≤ M := le_max_of_le_left zero_le_one
  have hcouple : ∀ (π : Measure (PhaseSpace d × PhaseSpace d)), IsCoupling π (f 0) (g 0) →
      wasserstein1 (f t) (g t) ≤
        ENNReal.ofReal (Real.exp ((2 * M) * t)) * ∫⁻ q, edist q.1 q.2 ∂π := by
    intro π hπ
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    obtain ⟨dom, hdom_int, hdist_le_dom, hdist_int, hu_cont⟩ :=
      exists_dom_coupling_dist hL hT hflow₁ hflow₂ hf_prob hg_prob hπ
    let u : ℝ → ℝ := fun s ↦ ∫ q, dist (Φ₁ s q.1) (Φ₂ s q.2) ∂π
    have hu_mild : ∀ r ∈ Set.Icc (0 : ℝ) T, u r ≤ u 0 + ∫ s in (0 : ℝ)..r, (2 * M) * u s := by
      intro r hr
      have hpt : ∀ q : PhaseSpace d × PhaseSpace d,
          dist (Φ₁ r q.1) (Φ₂ r q.2) ≤
            dist q.1 q.2 + ∫ s in (0 : ℝ)..r, (M * dist (Φ₁ s q.1) (Φ₂ s q.2) + (L : ℝ) * u s) :=
        fun q ↦ flow_difference_mild_bound hL hflow₁ hflow₂ hmap₁ hmap₂ hmeas₁ hmeas₂
          hf_prob hg_prob hπ hr q.1 q.2
      have hprod_int : Integrable
          (uncurry fun (s : ℝ) (q : PhaseSpace d × PhaseSpace d) ↦ dist (Φ₁ s q.1) (Φ₂ s q.2))
          ((volume.restrict (Set.uIoc 0 r)).prod π) := by
        have hsub_uIoc : Set.uIoc 0 r ⊆ Set.Icc 0 T := by
          rw [Set.uIoc_of_le hr.1]; exact fun s hs ↦ ⟨hs.1.le, hs.2.trans hr.2⟩
        have hcont_joint : ContinuousOn
            (fun p : ℝ × (PhaseSpace d × PhaseSpace d) ↦ dist (Φ₁ p.1 p.2.1) (Φ₂ p.1 p.2.2))
            (Set.Icc 0 T ×ˢ Set.univ) := by
          have hc₁ : ContinuousOn
              (fun p : ℝ × (PhaseSpace d × PhaseSpace d) ↦ Φ₁ p.1 p.2.1)
              (Set.Icc 0 T ×ˢ Set.univ) :=
            hΦ₁_joint.comp
              ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn)
              fun p hp ↦ ⟨hp.1, trivial⟩
          have hc₂ : ContinuousOn
              (fun p : ℝ × (PhaseSpace d × PhaseSpace d) ↦ Φ₂ p.1 p.2.2)
              (Set.Icc 0 T ×ˢ Set.univ) :=
            hΦ₂_joint.comp
              ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn)
              fun p hp ↦ ⟨hp.1, trivial⟩
          exact continuous_dist.comp_continuousOn (hc₁.prodMk hc₂)
        have : Fact (volume (Set.uIoc 0 r) < ⊤) := ⟨measure_Ioc_lt_top⟩
        have hdom_prod : Integrable (fun p : ℝ × (PhaseSpace d × PhaseSpace d) ↦ dom p.2)
            ((volume.restrict (Set.uIoc 0 r)).prod π) :=
          hdom_int.comp_snd (volume.restrict (Set.uIoc 0 r))
        have hprod_eq : (volume.restrict (Set.uIoc 0 r)).prod π =
            (volume.prod π).restrict (Set.uIoc 0 r ×ˢ Set.univ) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [hprod_eq] at hdom_prod ⊢
        refine hdom_prod.mono'
          ((hcont_joint.mono (prod_mono_left hsub_uIoc)).aestronglyMeasurable
            (measurableSet_uIoc.prod MeasurableSet.univ))
          (ae_restrict_of_forall_mem (measurableSet_uIoc.prod MeasurableSet.univ)
            fun p hp ↦ hdist_le_dom p.1 (hsub_uIoc hp.1) p.2)
      have hswap : ∫ q, (∫ s in (0 : ℝ)..r, dist (Φ₁ s q.1) (Φ₂ s q.2)) ∂π =
          ∫ s in (0 : ℝ)..r, u s := (intervalIntegral_integral_swap hprod_int).symm
      have hint_q : ∀ q : PhaseSpace d × PhaseSpace d,
          ∫ s in (0 : ℝ)..r, (M * dist (Φ₁ s q.1) (Φ₂ s q.2) + (L : ℝ) * u s) =
            M * (∫ s in (0 : ℝ)..r, dist (Φ₁ s q.1) (Φ₂ s q.2)) +
              (L : ℝ) * (∫ s in (0 : ℝ)..r, u s) := by
        intro q
        have hc_q : ContinuousOn (fun s ↦ dist (Φ₁ s q.1) (Φ₂ s q.2)) (Set.uIcc 0 r) := by
          rw [Set.uIcc_of_le hr.1]
          have hc_T : ContinuousOn (fun s ↦ dist (Φ₁ s q.1) (Φ₂ s q.2)) (Set.Icc 0 T) :=
            fun s hs ↦
              ((hflow₁.hasDerivWithinAt hs q.1).continuousWithinAt).dist
                ((hflow₂.hasDerivWithinAt hs q.2).continuousWithinAt)
          exact hc_T.mono (Icc_subset_Icc_right hr.2)
        have hc_u : ContinuousOn u (Set.uIcc 0 r) := by
          rw [Set.uIcc_of_le hr.1]; exact hu_cont.mono (Icc_subset_Icc_right hr.2)
        rw [intervalIntegral.integral_add (hc_q.const_mul M).intervalIntegrable
          (hc_u.const_mul (L : ℝ)).intervalIntegrable,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hint_int_q : Integrable
          (fun q : PhaseSpace d × PhaseSpace d ↦
            ∫ s in (0 : ℝ)..r, dist (Φ₁ s q.1) (Φ₂ s q.2)) π := by
        have h1 := hprod_int.integral_prod_right
        have heq_fn : (fun q : PhaseSpace d × PhaseSpace d ↦
            ∫ s in (0 : ℝ)..r, dist (Φ₁ s q.1) (Φ₂ s q.2)) =
            fun q ↦ ∫ s in Set.uIoc 0 r, dist (Φ₁ s q.1) (Φ₂ s q.2) := by
          ext q; rw [intervalIntegral.integral_of_le hr.1, Set.uIoc_of_le hr.1]
        rwa [heq_fn]
      have hu0_int : Integrable (fun q : PhaseSpace d × PhaseSpace d ↦ dist q.1 q.2) π :=
        (hf_prob 0 h0T).integrable_dist_of_isCoupling (hg_prob 0 h0T) hπ
      have hu0_eq : u 0 = ∫ q, dist q.1 q.2 ∂π := by
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        simp only [Φ₁, Φ₂, hflow₁.init_eq, hflow₂.init_eq]
      let g1 : PhaseSpace d × PhaseSpace d → ℝ :=
        fun q ↦ M * (∫ s in (0 : ℝ)..r, dist (Φ₁ s q.1) (Φ₂ s q.2))
      let g2 : PhaseSpace d × PhaseSpace d → ℝ := fun _ ↦ (L : ℝ) * (∫ s in (0 : ℝ)..r, u s)
      have hg1_int : Integrable g1 π := hint_int_q.const_mul M
      have hg2_int : Integrable g2 π := integrable_const _
      have hg12_int : Integrable (fun q ↦ g1 q + g2 q) π := hg1_int.add hg2_int
      have hrhs_int : Integrable (fun q ↦ dist q.1 q.2 + (g1 q + g2 q)) π := hu0_int.add hg12_int
      calc u r ≤ ∫ q, (dist q.1 q.2 + (g1 q + g2 q)) ∂π := by
            refine integral_mono (hdist_int r hr) hrhs_int fun q ↦ ?_
            dsimp [g1, g2]; rw [← hint_q q]; exact hpt q
        _ = u 0 + (M + (L : ℝ)) * ∫ s in (0 : ℝ)..r, u s := by
            rw [integral_add hu0_int hg12_int, integral_add hg1_int hg2_int]
            dsimp [g1, g2]
            rw [integral_const_mul, integral_const, hswap, hu0_eq]
            simp only [probReal_univ, one_smul]; ring
        _ ≤ u 0 + (2 * M) * ∫ s in (0 : ℝ)..r, u s := by
            have hu_int_nn : 0 ≤ ∫ s in (0 : ℝ)..r, u s :=
              intervalIntegral.integral_nonneg hr.1 fun s _ ↦
                integral_nonneg fun _ ↦ dist_nonneg
            have hLM : (L : ℝ) ≤ M := le_max_right 1 (L : ℝ)
            nlinarith
        _ = u 0 + ∫ s in (0 : ℝ)..r, (2 * M) * u s := by
            rw [intervalIntegral.integral_const_mul]
    have hu_gr := gronwall_mild_le hu_cont (by positivity) hu_mild t ht
    have hpush := wasserstein1_pushforward_le_ofReal_integral_of_isCoupling hπ
      (hmeas₁ t ht) (hmeas₂ t ht) (hdist_int t ht)
    rw [← hmap₁ t ht, ← hmap₂ t ht] at hpush
    have hu0_eq : ENNReal.ofReal (u 0) = ∫⁻ q, edist q.1 q.2 ∂π := by
      have hu0_int : Integrable (fun q : PhaseSpace d × PhaseSpace d ↦ dist q.1 q.2) π :=
        (hf_prob 0 h0T).integrable_dist_of_isCoupling (hg_prob 0 h0T) hπ
      have hu0_congr : u 0 = ∫ q, dist q.1 q.2 ∂π := by
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        simp only [Φ₁, Φ₂, hflow₁.init_eq, hflow₂.init_eq]
      rw [hu0_congr, ofReal_integral_eq_lintegral_ofReal hu0_int (.of_forall fun _ ↦ dist_nonneg)]
      exact lintegral_congr fun q ↦ (edist_dist q.1 q.2).symm
    calc wasserstein1 (f t) (g t)
        ≤ ENNReal.ofReal (u t) := hpush
      _ ≤ ENNReal.ofReal (Real.exp ((2 * M) * t) * u 0) := by
          rw [mul_comm (Real.exp _)]; exact ENNReal.ofReal_le_ofReal hu_gr
      _ = ENNReal.ofReal (Real.exp ((2 * M) * t)) * ∫⁻ q, edist q.1 q.2 ∂π := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hu0_eq]
  rw [wasserstein1_eq_coupling (f 0) (g 0) (hf_prob 0 h0T).hasFiniteMoment_one
    (hg_prob 0 h0T).hasFiniteMoment_one, wasserstein1_coupling_def]
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((2 * M) * t))
  have hc_pos : 0 < Real.exp ((2 * M) * t) := Real.exp_pos _
  let c_inv : ℝ≥0∞ := ENNReal.ofReal ((Real.exp ((2 * M) * t))⁻¹)
  have hcc : c_inv * c = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one]
  have hcc' : c * c_inv = 1 := by rw [mul_comm, hcc]
  have hle_iInf : c_inv * wasserstein1 (f t) (g t) ≤
      ⨅ (π : Measure (PhaseSpace d × PhaseSpace d)) (_ : IsCoupling π (f 0) (g 0)),
        ∫⁻ q, edist q.1 q.2 ∂π := by
    refine le_iInf₂ fun π hπ ↦ ?_
    have hmul : c_inv * wasserstein1 (f t) (g t) ≤ c_inv * (c * ∫⁻ q, edist q.1 q.2 ∂π) := by
      gcongr; exact hcouple π hπ
    simpa only [← mul_assoc, hcc, one_mul] using hmul
  calc wasserstein1 (f t) (g t)
      = c * (c_inv * wasserstein1 (f t) (g t)) := by rw [← mul_assoc, hcc', one_mul]
    _ ≤ c * ⨅ (π : Measure (PhaseSpace d × PhaseSpace d)) (_ : IsCoupling π (f 0) (g 0)),
          ∫⁻ q, edist q.1 q.2 ∂π := by gcongr

/-- **Dobrushin stability.** Any two global Lagrangian Vlasov solutions $f, g$ with finite first
moment at every time are stable in $W_1$ at an exponential rate $C = 2 \max(1, L) > 0$, where $L$
is a Lipschitz constant of $\nabla W$ supplied by `AssW W`. -/
theorem dobrushin {d : ℕ} (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (f g : ℝ → Measure (PhaseSpace d))
    (hf : IsLagrangianVlasovSolution gradW f) (hg : IsLagrangianVlasovSolution gradW g)
    (hf_prob : ∀ t, HasFiniteFirstMoment (f t)) (hg_prob : ∀ t, HasFiniteFirstMoment (g t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t →
      wasserstein1 (f t) (g t) ≤
        ENNReal.ofReal (Real.exp (C * t)) * wasserstein1 (f 0) (g 0) := by
  obtain ⟨L, hL_grad⟩ := AssW.exists_lipschitzWith_gradient W
  have hL : LipschitzWith L gradW := by rwa [show gradW = gradient W from funext hgradW]
  refine ⟨2 * max 1 (L : ℝ), by positivity, fun t ht ↦ ?_⟩
  exact dobrushinOn gradW L hL ht f g
    (hf.isLagrangianVlasovSolutionOn t) (hg.isLagrangianVlasovSolutionOn t)
    (fun s _ ↦ hf_prob s) (fun s _ ↦ hg_prob s) t ⟨ht, le_rfl⟩

/-- **Uniform-rate global Dobrushin stability.** There exists a single positive constant $C$
(depending only on the potential $W$) such that any two global Lagrangian Vlasov solutions $f, g$
with finite first moment at every time satisfy $W_1(f_t, g_t) \le e^{C t} W_1(f_0, g_0)$ for
all $t \ge 0$. -/
theorem dobrushin_uniform {d : ℕ} (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f g : ℝ → Measure (PhaseSpace d)),
        IsLagrangianVlasovSolution gradW f → IsLagrangianVlasovSolution gradW g →
        (∀ t, HasFiniteFirstMoment (f t)) → (∀ t, HasFiniteFirstMoment (g t)) →
        ∀ t, 0 ≤ t →
          wasserstein1 (f t) (g t) ≤
            ENNReal.ofReal (Real.exp (C * t)) * wasserstein1 (f 0) (g 0) := by
  obtain ⟨L, hL_grad⟩ := AssW.exists_lipschitzWith_gradient W
  have hL : LipschitzWith L gradW := by rwa [show gradW = gradient W from funext hgradW]
  refine ⟨2 * max 1 (L : ℝ), by positivity, fun f g hf hg hf_prob hg_prob t ht ↦ ?_⟩
  exact dobrushinOn gradW L hL ht f g
    (hf.isLagrangianVlasovSolutionOn t) (hg.isLagrangianVlasovSolutionOn t)
    (fun s _ ↦ hf_prob s) (fun s _ ↦ hg_prob s) t ⟨ht, le_rfl⟩

end Papers.arxiv_2607_08986

end
