module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam P. McGuinness, "Genuine certifiable
   randomness from a black-box", arXiv:2603.00401 (v3), https://arxiv.org/abs/2603.00401.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00401.AntipodalEstimation
public import Papers.arxiv_2603_00401.PhaseHarmonics

/-!
# High-Fidelity Measurement and No Cherry-Picking for Antipodal Estimation

This module formalizes the classical post-processing optimality propositions for antipodal phase
estimation from `arXiv:2603.00401v3` under standard Lean axioms:

1. **High-fidelity measurement**:
   - Convex mixture `disjointOutcomeMix α μ_X μ_Y` of probability measures on a disjoint measurable
     sum space `X ⊕ Y`, proving that any convex combination (`α ∈ [0, 1]`) is a genuine probability
     measure (`isProbabilityMeasure_disjointOutcomeMix`) whose pushforward expected mean squared
     error replaces the `(1 - α)` fallback fraction with the universal no-measurement bound
     `d ^ 2 / 2` (or `1 / 2` on `PhaseCircle` and `[0, 2)`).
   - Strict error increase whenever `α < 1` and the unreduced measurement admits an estimator with
     expected mean squared error strictly below `1 / 2` (or `d ^ 2 / 2`), across measure-theoretic,
     continuous-prior, countable-outcome, discrete-prior, and general diameter-`d` settings.

2. **No cherry-picking**:
   - Antipodal-pair sum and integral identities (`cherry_antipodal_pair_sum_discrete`,
     `cherry_antipodal_pair_sum_continuous`, `cherry_antipodal_pair_sum_general`) and existence of
     post-processing maps `g : X → [0, 2)` whose per-outcome expected squared error is at most half
     the marginal outcome weight and at most `1 / 2` (without requiring finiteness of `X`).
   - Explicit closed-form per-outcome Bayes-optimal phase estimators (`cherryOptPhase`,
     `cherryOptDiscrete`, `cherryOptContinuous`) taking values in `[0, 2)`, achieving the global
     per-outcome minimum over all `r ∈ ℝ`, dominating any normalized selective-discard or
     randomized Markov-kernel post-processing channel, never exceeding the `1 / 2` no-measurement
     bound of any `θ`-independent probability measure, and strictly beating `1 / 2` whenever any
     outcome carries a nonzero first phase harmonic.

## Main declarations

- `Papers.arxiv_2603_00401.disjointOutcomeMix`,
  `Papers.arxiv_2603_00401.isProbabilityMeasure_disjointOutcomeMix`,
  `Papers.arxiv_2603_00401.high_fidelity_disjointOutcomeMix_emse_measure`,
  `Papers.arxiv_2603_00401.high_fidelity_disjointOutcomeMix_strict_increase_measure`
- `Papers.arxiv_2603_00401.high_fidelity_mixed_emse_discrete`,
  `Papers.arxiv_2603_00401.high_fidelity_strict_increase_discrete`,
  `Papers.arxiv_2603_00401.high_fidelity_mixed_emse_continuous`,
  `Papers.arxiv_2603_00401.high_fidelity_strict_increase_continuous`,
  `Papers.arxiv_2603_00401.high_fidelity_mixed_emse_general`,
  `Papers.arxiv_2603_00401.high_fidelity_strict_increase_general`
- `Papers.arxiv_2603_00401.cherry_antipodal_pair_sum_discrete`,
  `Papers.arxiv_2603_00401.cherry_antipodal_pair_sum_continuous`,
  `Papers.arxiv_2603_00401.exists_no_cherry_picking_estimator_discrete`,
  `Papers.arxiv_2603_00401.exists_no_cherry_picking_estimator_continuous`
- `Papers.arxiv_2603_00401.cherryOptPhase`,
  `Papers.arxiv_2603_00401.cherryOptDiscrete`,
  `Papers.arxiv_2603_00401.cherryOptContinuous`,
  `Papers.arxiv_2603_00401.cherryOptDiscrete_le_selective_discard`,
  `Papers.arxiv_2603_00401.cherryOptContinuous_le_selective_discard`,
  `Papers.arxiv_2603_00401.cherryOptContinuous_le_selective_discard_measure`,
  `Papers.arxiv_2603_00401.cherryOptContinuous_emse_le_noMeasEMSE`,
  `Papers.arxiv_2603_00401.cherryOptContinuous_emse_lt_half_of_firstHarmonic`,
  `Papers.arxiv_2603_00401.secondHarmonicOnly_no_subhalf_emse`

## Source correspondence

- Proposition 1 (`\label{prop:fidelity}`, Appendix lines 541–557 and Footnote 11 of
  `arXiv:2603.00401v3`): `disjointOutcomeMix`, `isProbabilityMeasure_disjointOutcomeMix`,
  `high_fidelity_disjointOutcomeMix_emse_measure`,
  `high_fidelity_disjointOutcomeMix_strict_increase_measure`,
  `high_fidelity_disjointOutcomeMix_emse_phaseCircle`, `high_fidelity_mixed_emse_discrete`,
  `high_fidelity_strict_increase_discrete`, `high_fidelity_mixed_emse_continuous`,
  `high_fidelity_strict_increase_continuous`, `high_fidelity_mixed_emse_general`,
  `high_fidelity_strict_increase_general`.
- Proposition 2 (`\label{prop:cherry}`, Appendix lines 560–586 and Footnote 12 of
  `arXiv:2603.00401v3`): `cherry_antipodal_pair_sum_discrete`,
  `cherry_antipodal_pair_sum_continuous`, `cherry_antipodal_pair_sum_general`,
  `exists_no_cherry_picking_estimator_discrete`, `exists_no_cherry_picking_estimator_continuous`,
  `cherryOptPhase`, `cherryOptDiscrete`, `cherryOptContinuous`, `cherryOptDiscrete_le_any`,
  `cherryOptContinuous_le_any`, `cherryOptDiscrete_le_selective_discard`,
  `cherryOptContinuous_le_selective_discard`, `cherryOptContinuous_le_selective_discard_measure`,
  `cherryOptDiscrete_emse_le_half`, `cherryOptContinuous_emse_le_noMeasEMSE`,
  `cherryOptContinuous_emse_lt_half_of_firstHarmonic`, `secondHarmonicOnly_no_subhalf_emse`.

## Formalization notes

- Regarding the concluding remark of Proposition 2 (`Certifiable_randomness_10.tex:586` in
  `arXiv:2603.00401v3`), `cherryOptContinuous_emse_lt_half_of_firstHarmonic` proves strict `< 1 / 2`
  expected mean squared error whenever at least one outcome carries a nonzero first circular
  harmonic, while `secondHarmonicOnly_no_subhalf_emse` proves that mere `θ`-dependence is not
  sufficient: the purely second-harmonic two-outcome distribution
  `p θ 0 = (1 + cos (2 * π * θ)) / 2`, `p θ 1 = (1 - cos (2 * π * θ)) / 2` is genuinely
  `θ`-dependent yet yields expected mean squared error identically equal to `1 / 2` for every
  estimator `g : Fin 2 → ℝ`.
-/

public section

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Papers.arxiv_2603_00401

open scoped Papers.arxiv_2603_00401

/-! ### 1. High-Fidelity Measurement for Antipodal Estimation -/

/-- Convex combination of a measurement outcome measure `μ_X` on `X` with weight `α` and a fallback
outcome measure `μ_Y` on a disjoint measurable space `Y` with weight `1 - α`, realized on the
disjoint union `X ⊕ Y`. -/
noncomputable def disjointOutcomeMix {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (α : ℝ) (μ_X : Measure X) (μ_Y : Measure Y) : Measure (X ⊕ Y) :=
  ENNReal.ofReal α • Measure.map Sum.inl μ_X +
    ENNReal.ofReal (1 - α) • Measure.map Sum.inr μ_Y

theorem disjointOutcomeMix_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (α : ℝ) (μ_X : Measure X) (μ_Y : Measure Y) :
    disjointOutcomeMix α μ_X μ_Y =
      ENNReal.ofReal α • Measure.map Sum.inl μ_X +
        ENNReal.ofReal (1 - α) • Measure.map Sum.inr μ_Y := by rfl

/-- Any convex combination `disjointOutcomeMix α μ_X μ_Y` (`α ∈ [0, 1]`) of two probability
measures on disjoint measurable spaces `X` and `Y` is a probability measure on `X ⊕ Y`. -/
theorem isProbabilityMeasure_disjointOutcomeMix {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ_X : Measure X)
    [IsProbabilityMeasure μ_X] (μ_Y : Measure Y) [IsProbabilityMeasure μ_Y] :
    IsProbabilityMeasure (disjointOutcomeMix α μ_X μ_Y) := by
  refine ⟨?_⟩
  rw [disjointOutcomeMix_def, add_apply, smul_apply, smul_apply,
    Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ,
    Set.preimage_univ, Set.preimage_univ, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hα.1 (sub_nonneg.mpr hα.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Pushing `disjointOutcomeMix α μ_X μ_Y` forward along `Sum.elim g_X g_Y : X ⊕ Y → M` yields the
convex combination of the pushforward estimator measures `Measure.map g_X μ_X` and
`Measure.map g_Y μ_Y`. -/
theorem map_sumElim_disjointOutcomeMix {X Y M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] (α : ℝ) (μ_X : Measure X) (μ_Y : Measure Y)
    {g_X : X → M} (hg_X : Measurable g_X) {g_Y : Y → M} (hg_Y : Measurable g_Y) :
    Measure.map (Sum.elim g_X g_Y) (disjointOutcomeMix α μ_X μ_Y) =
      ENNReal.ofReal α • Measure.map g_X μ_X +
        ENNReal.ofReal (1 - α) • Measure.map g_Y μ_Y := by
  have hmeas : Measurable (Sum.elim g_X g_Y) := hg_X.sumElim hg_Y
  rw [disjointOutcomeMix_def, Measure.map_add _ _ hmeas, Measure.map_smul, Measure.map_smul,
    Measure.map_map hmeas measurable_inl, Measure.map_map hmeas measurable_inr]
  · rfl
  all_goals exact hmeas.aemeasurable

private theorem integrable_dist_sq_of_diam {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (hM : IsAntipodalSpace M) {d : ℝ} (hd : ∀ x : M, dist x (hM.antipode x) = d)
    (μ : Measure M) [IsProbabilityMeasure μ] (θ : M) :
    Integrable (fun m : M ↦ dist θ m ^ 2) μ :=
  Integrable.of_bound (((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable) (d ^ 2)
    (Filter.Eventually.of_forall fun m ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg
        (by rw [← hd θ]; exact (hM.isAntipodalPair_antipode θ).dist_le m) 2)

/-- Measure-theoretic high-fidelity decomposition on any Borel antipodal metric space `M` of
diameter `d`: mixing a measurement kernel `p_X : M → Measure X` (weight `α ∈ [0, 1]`) with a
`θ`-independent fallback probability measure `p_Y : Measure Y` (weight `1 - α`) on a disjoint
measurable space evaluates the fallback expected mean squared error to `d ^ 2 / 2`. -/
theorem high_fidelity_disjointOutcomeMix_emse_measure {M X Y : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace X] [MeasurableSpace Y]
    (hM : IsAntipodalSpace M) {d : ℝ} (hd : ∀ x : M, dist x (hM.antipode x) = d)
    {π : Measure M} (hπ : IsAntipodalMeasure hM.antipode π)
    (p_X : M → Measure X) [∀ θ, IsProbabilityMeasure (p_X θ)]
    (p_Y : Measure Y) [IsProbabilityMeasure p_Y]
    {g_X : X → M} (hg_X : Measurable g_X) {g_Y : Y → M} (hg_Y : Measurable g_Y)
    (h_int : Integrable (fun θ : M ↦ measureMSE dist (Measure.map g_X (p_X θ)) θ) π)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    measureEMSE dist π
        (fun θ ↦ Measure.map (Sum.elim g_X g_Y) (disjointOutcomeMix α (p_X θ) p_Y)) =
      α * measureEMSE dist π (fun θ ↦ Measure.map g_X (p_X θ)) +
        (1 - α) * (d ^ 2 / 2) := by
  let _ : ∀ θ, IsProbabilityMeasure (Measure.map g_X (p_X θ)) := fun θ ↦
    ⟨by rw [Measure.map_apply hg_X MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (Measure.map g_Y p_Y) :=
    ⟨by rw [Measure.map_apply hg_Y MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure π := ((isAntipodalMeasure_iff _ _).mp hπ).1
  have hpoint : ∀ θ : M,
      measureMSE dist
          (Measure.map (Sum.elim g_X g_Y) (disjointOutcomeMix α (p_X θ) p_Y)) θ =
        α * measureMSE dist (Measure.map g_X (p_X θ)) θ +
          (1 - α) * measureMSE dist (Measure.map g_Y p_Y) θ := fun θ ↦ by
    rw [map_sumElim_disjointOutcomeMix α (p_X θ) p_Y hg_X hg_Y, measureMSE_def,
      MeasureTheory.integral_add_measure
        ((integrable_dist_sq_of_diam hM hd (Measure.map g_X (p_X θ)) θ).smul_measure
          ENNReal.ofReal_ne_top)
        ((integrable_dist_sq_of_diam hM hd (Measure.map g_Y p_Y) θ).smul_measure
          ENNReal.ofReal_ne_top),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2),
      smul_eq_mul, smul_eq_mul, ← measureMSE_def, ← measureMSE_def]
  have hY_cont : Continuous (fun θ : M ↦ measureMSE dist (Measure.map g_Y p_Y) θ) := by
    rw [Metric.continuous_iff]
    intro θ₁ ε hε
    have hd0 : 0 ≤ d := hd θ₁ ▸ dist_nonneg
    have hden : 0 < 2 * d + 1 := by linarith
    refine ⟨ε / (2 * d + 1), div_pos hε hden, fun θ₂ hθ₂ ↦ ?_⟩
    have hi₁ := integrable_dist_sq_of_diam hM hd (Measure.map g_Y p_Y) θ₁
    have hi₂ := integrable_dist_sq_of_diam hM hd (Measure.map g_Y p_Y) θ₂
    rw [Real.dist_eq, measureMSE_def, measureMSE_def, ← MeasureTheory.integral_sub hi₂ hi₁]
    have hle : ‖∫ m, (dist θ₂ m ^ 2 - dist θ₁ m ^ 2) ∂Measure.map g_Y p_Y‖ ≤
        ∫ _m, (dist θ₂ θ₁ * (2 * d + 1)) ∂Measure.map g_Y p_Y := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono (hi₂.sub hi₁).norm
          (MeasureTheory.integrable_const _) fun m ↦ ?_)
      rw [Real.norm_eq_abs,
        show dist θ₂ m ^ 2 - dist θ₁ m ^ 2 =
          (dist θ₂ m - dist θ₁ m) * (dist θ₂ m + dist θ₁ m) by ring, abs_mul]
      have hsum : |dist θ₂ m + dist θ₁ m| ≤ 2 * d + 1 := by
        rw [abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
        have h2m : dist θ₂ m ≤ d := by
          rw [← hd θ₂]; exact (hM.isAntipodalPair_antipode θ₂).dist_le m
        have h1m : dist θ₁ m ≤ d := by
          rw [← hd θ₁]; exact (hM.isAntipodalPair_antipode θ₁).dist_le m
        linarith
      exact mul_le_mul (abs_dist_sub_le θ₂ θ₁ m) hsum (abs_nonneg _) dist_nonneg
    rw [MeasureTheory.integral_const, probReal_univ, one_smul] at hle
    rw [← Real.norm_eq_abs]
    linarith [(lt_div_iff₀ hden).mp hθ₂]
  have hY_int : Integrable (fun θ : M ↦ measureMSE dist (Measure.map g_Y p_Y) θ) π :=
    Integrable.of_bound hY_cont.aestronglyMeasurable (d ^ 2)
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (measureMSE_nonneg dist _ θ), measureMSE_def]
        calc
          ∫ m, dist θ m ^ 2 ∂Measure.map g_Y p_Y ≤ ∫ _m, d ^ 2 ∂Measure.map g_Y p_Y :=
            MeasureTheory.integral_mono (integrable_dist_sq_of_diam hM hd _ θ)
              (MeasureTheory.integrable_const _) fun m ↦
              pow_le_pow_left₀ dist_nonneg
                (by rw [← hd θ]; exact (hM.isAntipodalPair_antipode θ).dist_le m) 2
          _ = d ^ 2 := by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
  rw [measureEMSE_def, funext hpoint,
    MeasureTheory.integral_add (h_int.const_mul α) (hY_int.const_mul (1 - α)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    ← measureEMSE_def, ← measureEMSE_def, ← noMeasEMSE_def,
    noMeasEMSE_of_isAntipodalMeasure hM hd hπ (Measure.map g_Y p_Y)]

/-- Measure-theoretic strict high-fidelity bound on a Borel antipodal metric space `M` of diameter
`d`: if `measureEMSE < d ^ 2 / 2` and `α ∈ [0, 1)`, mixing in outcomes from a disjoint measurable
space `Y` strictly increases `measureEMSE`. -/
theorem high_fidelity_disjointOutcomeMix_strict_increase_measure {M X Y : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace X] [MeasurableSpace Y]
    (hM : IsAntipodalSpace M) {d : ℝ} (hd : ∀ x : M, dist x (hM.antipode x) = d)
    {π : Measure M} (hπ : IsAntipodalMeasure hM.antipode π)
    (p_X : M → Measure X) [∀ θ, IsProbabilityMeasure (p_X θ)]
    (p_Y : Measure Y) [IsProbabilityMeasure p_Y]
    {g_X : X → M} (hg_X : Measurable g_X) {g_Y : Y → M} (hg_Y : Measurable g_Y)
    (h_int : Integrable (fun θ : M ↦ measureMSE dist (Measure.map g_X (p_X θ)) θ) π)
    (h_emse : measureEMSE dist π (fun θ ↦ Measure.map g_X (p_X θ)) < d ^ 2 / 2)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    measureEMSE dist π (fun θ ↦ Measure.map g_X (p_X θ)) <
      measureEMSE dist π
        (fun θ ↦ Measure.map (Sum.elim g_X g_Y) (disjointOutcomeMix α (p_X θ) p_Y)) := by
  rw [high_fidelity_disjointOutcomeMix_emse_measure hM hd hπ p_X p_Y hg_X hg_Y h_int
    ⟨hα₀, hα₁.le⟩]
  nlinarith

/-- Specialization of `high_fidelity_disjointOutcomeMix_emse_measure` to the unit antipodal metric
space `PhaseCircle` (`d = 1`, fallback error `1 / 2`). -/
theorem high_fidelity_disjointOutcomeMix_emse_phaseCircle {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {π : Measure PhaseCircle} (hπ : IsAntipodalMeasure PhaseCircle.antipode π)
    (p_X : PhaseCircle → Measure X) [∀ θ, IsProbabilityMeasure (p_X θ)]
    (p_Y : Measure Y) [IsProbabilityMeasure p_Y]
    {g_X : X → PhaseCircle} (hg_X : Measurable g_X)
    {g_Y : Y → PhaseCircle} (hg_Y : Measurable g_Y)
    (h_int : Integrable (fun θ : PhaseCircle ↦ measureMSE dist (Measure.map g_X (p_X θ)) θ) π)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    measureEMSE dist π
        (fun θ ↦ Measure.map (Sum.elim g_X g_Y) (disjointOutcomeMix α (p_X θ) p_Y)) =
      α * measureEMSE dist π (fun θ ↦ Measure.map g_X (p_X θ)) + (1 - α) * (1 / 2) := by
  have hπ' : IsAntipodalMeasure isAntipodalSpace_phaseCircle.antipode π := by
    rwa [funext isAntipodalSpace_phaseCircle_antipode_eq]
  have hd : ∀ x : PhaseCircle, dist x (isAntipodalSpace_phaseCircle.antipode x) = 1 := fun x ↦ by
    rw [isAntipodalSpace_phaseCircle_antipode_eq, PhaseCircle.dist_eq, PhaseCircle.antipode_val,
      antipodalDist_phaseAntipode]
  have h := high_fidelity_disjointOutcomeMix_emse_measure isAntipodalSpace_phaseCircle hd hπ'
    p_X p_Y hg_X hg_Y h_int hα
  norm_num at h
  exact h

/-- Under a discrete antipodal prior `(S, π)` and any outcome space `X` (summed via `tsum`), mixing
with a `θ`-independent fallback distribution `(T, p_Y)` evaluates the fallback term to `1 / 2`. -/
theorem high_fidelity_mixed_emse_tsum_discrete {X : Type*} {S T : Finset ℝ}
    {π p_Y : ℝ → ℝ} (hπ : IsDiscreteAntipodalPrior S π) (p_X : ℝ → X → ℝ) (g_X : X → ℝ)
    (hp_Y : ∑ y ∈ T, p_Y y = 1) (α : ℝ) :
    α * (∑ θ ∈ S, π θ * ∑' x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (∑ θ ∈ S, π θ * ∑ y ∈ T, p_Y y * antipodalDist θ y ^ 2) =
      α * (∑ θ ∈ S, π θ * ∑' x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (1 / 2) := by
  rw [no_measurement_antipodal_emse_discrete hπ hp_Y]

/-- Under a discrete antipodal prior `(S, π)` and finite outcome space `X`, mixing with a
`θ`-independent fallback distribution `(T, p_Y)` evaluates the fallback term to `1 / 2`. -/
theorem high_fidelity_mixed_emse_discrete {X : Type*} [Fintype X] {S T : Finset ℝ}
    {π p_Y : ℝ → ℝ} (hπ : IsDiscreteAntipodalPrior S π) (p_X : ℝ → X → ℝ) (g_X : X → ℝ)
    (hp_Y : ∑ y ∈ T, p_Y y = 1) (α : ℝ) :
    α * (∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (∑ θ ∈ S, π θ * ∑ y ∈ T, p_Y y * antipodalDist θ y ^ 2) =
      α * (∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (1 / 2) := by
  rw [no_measurement_antipodal_emse_discrete hπ hp_Y]

/-- Under a discrete antipodal prior `(S, π)`, if a measurement-based estimator `(p_X, g_X)`
achieves expected mean squared error strictly below `1 / 2`, then any reduction `α < 1` mixing in a
`θ`-independent fallback distribution `(T, p_Y)` strictly increases the expected mean squared
error. -/
theorem high_fidelity_strict_increase_discrete {X : Type*} [Fintype X] {S T : Finset ℝ}
    {π p_Y : ℝ → ℝ} (hπ : IsDiscreteAntipodalPrior S π) (p_X : ℝ → X → ℝ) (g_X : X → ℝ)
    (hp_Y : ∑ y ∈ T, p_Y y = 1) {α : ℝ}
    (h_emse : ∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2 < 1 / 2)
    (hα : α < 1) :
    ∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2 <
      α * (∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (∑ θ ∈ S, π θ * ∑ y ∈ T, p_Y y * antipodalDist θ y ^ 2) := by
  rw [high_fidelity_mixed_emse_discrete hπ p_X g_X hp_Y α]
  nlinarith

/-- Under a continuous antipodal prior `π` and arbitrary outcome space `X` (`tsum`), mixing with
an arbitrary `θ`-independent fallback probability measure `p_Y` on `ℝ` evaluates the fallback term
to `1 / 2`. -/
theorem high_fidelity_mixed_emse_tsum_continuous {X : Type*} {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) (p_X : ℝ → X → ℝ) (g_X : X → ℝ)
    (p_Y : Measure ℝ) [IsProbabilityMeasure p_Y] (α : ℝ) :
    α * (∫ θ in (0 : ℝ)..2, π θ * ∑' x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (∫ θ in (0 : ℝ)..2, π θ * measureMSE antipodalDist p_Y θ) =
      α * (∫ θ in (0 : ℝ)..2, π θ * ∑' x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (1 / 2) := by
  rw [continuous_antipodal_outer_measureMSE_eq_half hπ p_Y]

/-- Under a continuous antipodal prior `π`, mixing a measurement-based estimator `(p_X, g_X)` with
weight `α` and a `θ`-independent fallback distribution `(T, p_Y)` with weight `1 - α` evaluates the
fallback term to `1 / 2`. -/
theorem high_fidelity_mixed_emse_continuous {X : Type*} [Fintype X] {T : Finset ℝ}
    {π p_Y : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π) (p_X : ℝ → X → ℝ) (g_X : X → ℝ)
    (hp_Y : ∑ y ∈ T, p_Y y = 1) (α : ℝ) :
    α * (∫ θ in (0 : ℝ)..2, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (∑ y ∈ T, p_Y y * ∫ θ in (0 : ℝ)..2, π θ * antipodalDist θ y ^ 2) =
      α * (∫ θ in (0 : ℝ)..2, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (1 / 2) := by
  rw [no_measurement_antipodal_emse_continuous hπ hp_Y]

/-- Under a continuous antipodal prior `π`, if `(p_X, g_X)` achieves expected mean squared error
strictly below `1 / 2`, then any reduction `α < 1` mixing in a `θ`-independent fallback
distribution `(T, p_Y)` strictly increases the expected mean squared error. -/
theorem high_fidelity_strict_increase_continuous {X : Type*} [Fintype X] {T : Finset ℝ}
    {π p_Y : ℝ → ℝ} (hπ : IsContinuousAntipodalPrior π) (p_X : ℝ → X → ℝ) (g_X : X → ℝ)
    (hp_Y : ∑ y ∈ T, p_Y y = 1) {α : ℝ}
    (h_emse : ∫ θ in (0 : ℝ)..2, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2 < 1 / 2)
    (hα : α < 1) :
    (∫ θ in (0 : ℝ)..2, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) <
      α * (∫ θ in (0 : ℝ)..2, π θ * ∑ x : X, p_X θ x * antipodalDist θ (g_X x) ^ 2) +
        (1 - α) * (∑ y ∈ T, p_Y y * ∫ θ in (0 : ℝ)..2, π θ * antipodalDist θ y ^ 2) := by
  rw [high_fidelity_mixed_emse_continuous hπ p_X g_X hp_Y α]
  nlinarith

/-- Under a general diameter-`d` antipodal prior `(S, π)` on `M`, mixing a measurement-based
estimator `(p_X, g_X)` with a `θ`-independent fallback distribution `(T, p_Y)` evaluates the
fallback term to `d ^ 2 / 2`. -/
theorem high_fidelity_mixed_emse_general {M X : Type*} [Dist M] [Fintype X] {d : ℝ} {τ : M → M}
    {S T : Finset M} {π p_Y : M → ℝ} (hπ : IsGeneralAntipodalPrior d τ S π)
    (p_X : M → X → ℝ) (g_X : X → M) (hp_Y : ∑ y ∈ T, p_Y y = 1) (α : ℝ) :
    α * (∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * dist θ (g_X x) ^ 2) +
        (1 - α) * (∑ θ ∈ S, π θ * ∑ y ∈ T, p_Y y * dist θ y ^ 2) =
      α * (∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * dist θ (g_X x) ^ 2) +
        (1 - α) * (d ^ 2 / 2) := by
  rw [no_measurement_general_antipodal_emse hπ hp_Y]

/-- Under a general diameter-`d` antipodal prior `(S, π)`, if `(p_X, g_X)` achieves expected mean
squared error strictly below `d ^ 2 / 2`, then any reduction `α < 1` mixing in a `θ`-independent
fallback distribution `(T, p_Y)` strictly increases the expected mean squared error. -/
theorem high_fidelity_strict_increase_general {M X : Type*} [Dist M] [Fintype X] {d : ℝ}
    {τ : M → M} {S T : Finset M} {π p_Y : M → ℝ} (hπ : IsGeneralAntipodalPrior d τ S π)
    (p_X : M → X → ℝ) (g_X : X → M) (hp_Y : ∑ y ∈ T, p_Y y = 1) {α : ℝ}
    (h_emse : ∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * dist θ (g_X x) ^ 2 < d ^ 2 / 2)
    (hα : α < 1) :
    ∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * dist θ (g_X x) ^ 2 <
      α * (∑ θ ∈ S, π θ * ∑ x : X, p_X θ x * dist θ (g_X x) ^ 2) +
        (1 - α) * (∑ θ ∈ S, π θ * ∑ y ∈ T, p_Y y * dist θ y ^ 2) := by
  rw [high_fidelity_mixed_emse_general hπ p_X g_X hp_Y α]
  nlinarith

/-! ### 2. No Cherry-Picking for Antipodal Estimation -/

/-- Discrete antipodal-pair sum identity for a single measurement outcome with probability
`p_i θ`: summing the squared antipodal errors at `r` and at `phaseAntipode r` recovers the marginal
outcome weight `∑ θ ∈ S, π θ * p_i θ`. -/
theorem cherry_antipodal_pair_sum_discrete (S : Finset ℝ) (π p_i : ℝ → ℝ) (r : ℝ) :
    (∑ θ ∈ S, π θ * p_i θ * antipodalDist θ r ^ 2) +
        (∑ θ ∈ S, π θ * p_i θ * antipodalDist θ (phaseAntipode r) ^ 2) =
      ∑ θ ∈ S, π θ * p_i θ := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← mul_add, antipodalDist_sq_add_phaseAntipode_right_sq, mul_one]

/-- General diameter-`d` antipodal-pair sum identity on a pseudo-metric space `M`: for any
antipodal pair `{r, s}` at distance `d`, summing the outcome-weighted squared errors at `r` and `s`
recovers `d ^ 2` times the marginal outcome weight. -/
theorem cherry_antipodal_pair_sum_general {M : Type*} [PseudoMetricSpace M] (S : Finset M)
    (π p_i : M → ℝ) {r s : M} (hrs : IsAntipodalPair r s) :
    (∑ θ ∈ S, π θ * p_i θ * dist θ r ^ 2) + (∑ θ ∈ S, π θ * p_i θ * dist θ s ^ 2) =
      dist r s ^ 2 * ∑ θ ∈ S, π θ * p_i θ := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hpyth := isAntipodalPair_iff.mp hrs θ
  rw [dist_comm r θ, dist_comm s θ] at hpyth
  rw [← mul_add, ← hpyth, mul_comm]

/-- Continuous antipodal-pair integral identity for a single measurement outcome with probability
`p_i θ`: summing the integrated squared antipodal errors at `r` and at `phaseAntipode r` recovers
the marginal outcome integral `∫ θ in 0..2, π θ * p_i θ`. -/
theorem cherry_antipodal_pair_sum_continuous {π p_i : ℝ → ℝ}
    (hint : IntervalIntegrable (fun θ ↦ π θ * p_i θ) volume 0 2) (r : ℝ) :
    (∫ θ in (0 : ℝ)..2, π θ * p_i θ * antipodalDist θ r ^ 2) +
        (∫ θ in (0 : ℝ)..2, π θ * p_i θ * antipodalDist θ (phaseAntipode r) ^ 2) =
      ∫ θ in (0 : ℝ)..2, π θ * p_i θ := by
  have h_cont_r : Continuous (fun θ : ℝ ↦ antipodalDist θ r ^ 2) := by
    simp only [antipodalDist_sq]; fun_prop
  have h_cont_s : Continuous (fun θ : ℝ ↦ antipodalDist θ (phaseAntipode r) ^ 2) := by
    simp only [antipodalDist_sq]; fun_prop
  rw [← intervalIntegral.integral_add (hint.mul_continuousOn h_cont_r.continuousOn)
    (hint.mul_continuousOn h_cont_s.continuousOn)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← mul_add, antipodalDist_sq_add_phaseAntipode_right_sq, mul_one]

/-- Discrete no-cherry-picking existence theorem: for any discrete prior `(S, π)` with non-negative
weights summing to `1` and any measurement outcome probabilities `p_X θ x ∈ [0, 1]` on an arbitrary
outcome space `X`, there exists `g : X → ℝ` taking values in `[0, 2)` whose per-outcome expected
squared error is at most half the marginal outcome probability and at most `1 / 2`. -/
theorem exists_no_cherry_picking_estimator_discrete {X : Type*} {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ_nonneg : ∀ θ ∈ S, 0 ≤ π θ) (hπ_sum : ∑ θ ∈ S, π θ = 1) {p_X : ℝ → X → ℝ}
    (hp_X : ∀ θ ∈ S, ∀ x : X, 0 ≤ p_X θ x ∧ p_X θ x ≤ 1) :
    ∃ g : X → ℝ,
      (∀ x : X, g x ∈ Set.Ico (0 : ℝ) 2) ∧
        (∀ x : X,
          ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ (g x) ^ 2 ≤
            (1 / 2) * (∑ θ ∈ S, π θ * p_X θ x)) ∧
        (∀ x : X, ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ (g x) ^ 2 ≤ 1 / 2) := by
  classical
  let E0 : X → ℝ := fun x ↦ ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ 0 ^ 2
  let E1 : X → ℝ := fun x ↦ ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ (phaseAntipode 0) ^ 2
  let g : X → ℝ := fun x ↦ if E0 x ≤ E1 x then 0 else phaseAntipode 0
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h1_mem : phaseAntipode 0 ∈ Set.Ico (0 : ℝ) 2 := phaseAntipode_mem_Ico h0_mem
  have h_half : ∀ x : X,
      ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ (g x) ^ 2 ≤
        (1 / 2) * (∑ θ ∈ S, π θ * p_X θ x) := fun x ↦ by
    have hpair := cherry_antipodal_pair_sum_discrete S π (fun θ ↦ p_X θ x) 0
    change E0 x + E1 x = ∑ θ ∈ S, π θ * p_X θ x at hpair
    dsimp [g]
    split_ifs with hle
    · change E0 x ≤ (1 / 2) * (∑ θ ∈ S, π θ * p_X θ x); linarith
    · change E1 x ≤ (1 / 2) * (∑ θ ∈ S, π θ * p_X θ x); linarith
  refine ⟨g, fun x ↦ ?_, h_half, fun x ↦ ?_⟩
  · dsimp [g]
    split_ifs
    · exact h0_mem
    · exact h1_mem
  · have h_marg : ∑ θ ∈ S, π θ * p_X θ x ≤ 1 := by
      rw [← hπ_sum]
      exact Finset.sum_le_sum fun θ hθ ↦ mul_le_of_le_one_right (hπ_nonneg θ hθ) (hp_X θ hθ x).2
    linarith [h_half x]

/-- Continuous no-cherry-picking existence theorem: for any continuous prior density `π` on
`[0, 2)` integrating to `1` and any measurement outcome probabilities `p_X θ x ∈ [0, 1]` on an
arbitrary outcome space `X`, there exists `g : X → ℝ` taking values in `[0, 2)` whose per-outcome
expected squared error is at most half the marginal outcome probability and at most `1 / 2`. -/
theorem exists_no_cherry_picking_estimator_continuous {X : Type*} {π : ℝ → ℝ}
    (hπ_nonneg : ∀ θ ∈ Set.Ico (0 : ℝ) 2, 0 ≤ π θ) (hπ_sum : ∫ θ in (0 : ℝ)..2, π θ = 1)
    {p_X : ℝ → X → ℝ}
    (hp_int : ∀ x : X, IntervalIntegrable (fun θ ↦ π θ * p_X θ x) volume 0 2)
    (hp_X : ∀ θ ∈ Set.Ico (0 : ℝ) 2, ∀ x : X, 0 ≤ p_X θ x ∧ p_X θ x ≤ 1) :
    ∃ g : X → ℝ,
      (∀ x : X, g x ∈ Set.Ico (0 : ℝ) 2) ∧
        (∀ x : X,
          ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ (g x) ^ 2 ≤
            (1 / 2) * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x)) ∧
        (∀ x : X, ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ (g x) ^ 2 ≤ 1 / 2) := by
  classical
  let E0 : X → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ 0 ^ 2
  let E1 : X → ℝ :=
    fun x ↦ ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ (phaseAntipode 0) ^ 2
  let g : X → ℝ := fun x ↦ if E0 x ≤ E1 x then 0 else phaseAntipode 0
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h1_mem : phaseAntipode 0 ∈ Set.Ico (0 : ℝ) 2 := phaseAntipode_mem_Ico h0_mem
  have h_half : ∀ x : X,
      ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ (g x) ^ 2 ≤
        (1 / 2) * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x) := fun x ↦ by
    have hpair := cherry_antipodal_pair_sum_continuous (hp_int x) 0
    change E0 x + E1 x = ∫ θ in (0 : ℝ)..2, π θ * p_X θ x at hpair
    dsimp [g]
    split_ifs with hle
    · change E0 x ≤ (1 / 2) * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x); linarith
    · change E1 x ≤ (1 / 2) * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x); linarith
  have hπ_int : IntervalIntegrable π volume 0 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    by_contra h_not_int
    have h_zero : ∫ θ in (0 : ℝ)..2, π θ = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact MeasureTheory.integral_undef h_not_int
    linarith
  refine ⟨g, fun x ↦ ?_, h_half, fun x ↦ ?_⟩
  · dsimp [g]
    split_ifs
    · exact h0_mem
    · exact h1_mem
  · have h_ae : (fun θ ↦ π θ * p_X θ x) ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 2)] π := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      have h_ne2 : ∀ᵐ θ ∂volume, θ ≠ (2 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [h_ne2] with θ hθ2 hθ_icc
      have hθ_ico : θ ∈ Set.Ico (0 : ℝ) 2 := ⟨hθ_icc.1, lt_of_le_of_ne hθ_icc.2 hθ2⟩
      exact mul_le_of_le_one_right (hπ_nonneg θ hθ_ico) (hp_X θ hθ_ico x).2
    have h_marg : ∫ θ in (0 : ℝ)..2, π θ * p_X θ x ≤ 1 := by
      rw [← hπ_sum]
      exact intervalIntegral.integral_mono_ae_restrict (by norm_num) (hp_int x) hπ_int h_ae
    linarith [h_half x]

/-! ### 3. Global Per-Outcome Optimal Estimator and Normalized Selective-Discard Optimality -/

/-- Closed-form phase estimate `modTwoPhase (arg ⟨C₁, S₁⟩ / π) ∈ [0, 2)` aligned with the first
circular harmonic `(C₁, S₁)` of a posterior weight. -/
noncomputable def cherryOptPhase (C₁ S₁ : ℝ) : ℝ :=
  modTwoPhase (Complex.arg ⟨C₁, S₁⟩ / Real.pi)

theorem cherryOptPhase_def (C₁ S₁ : ℝ) :
    cherryOptPhase C₁ S₁ = modTwoPhase (Complex.arg ⟨C₁, S₁⟩ / Real.pi) := by rfl

/-- `cherryOptPhase C₁ S₁` always lies in the canonical phase interval `[0, 2)`. -/
theorem cherryOptPhase_mem_Ico (C₁ S₁ : ℝ) :
    cherryOptPhase C₁ S₁ ∈ Set.Ico (0 : ℝ) 2 := modTwoPhase_mem_Ico _

/-- `cherryOptPhase C₁ S₁` achieves equality in the first-harmonic Cauchy–Schwarz bound:
`cos (π * cherryOptPhase C₁ S₁) * C₁ + sin (π * cherryOptPhase C₁ S₁) * S₁ = √(C₁² + S₁²)`. -/
theorem cos_mul_add_sin_mul_cherryOptPhase (C₁ S₁ : ℝ) :
    Real.cos (Real.pi * cherryOptPhase C₁ S₁) * C₁ +
        Real.sin (Real.pi * cherryOptPhase C₁ S₁) * S₁ =
      Real.sqrt (C₁ ^ 2 + S₁ ^ 2) := by
  let z : ℂ := ⟨C₁, S₁⟩
  have hcos : Real.cos (Real.pi * cherryOptPhase C₁ S₁) = Real.cos (Complex.arg z) := by
    rw [cherryOptPhase_def,
      show Real.pi * modTwoPhase (Complex.arg z / Real.pi) =
        Real.pi * (modTwoPhase (Complex.arg z / Real.pi) - 0) by ring,
      cos_modTwoPhase_sub, sub_zero, mul_div_cancel₀ _ Real.pi_ne_zero]
  have hsin : Real.sin (Real.pi * cherryOptPhase C₁ S₁) = Real.sin (Complex.arg z) := by
    have harg : Real.pi * (Complex.arg z / Real.pi - 2 * ↑⌊Complex.arg z / Real.pi / 2⌋) =
        Complex.arg z - ↑⌊Complex.arg z / Real.pi / 2⌋ * (2 * Real.pi) := by
      calc
        Real.pi * (Complex.arg z / Real.pi - 2 * ↑⌊Complex.arg z / Real.pi / 2⌋) =
            Real.pi * (Complex.arg z / Real.pi) -
              ↑⌊Complex.arg z / Real.pi / 2⌋ * (2 * Real.pi) := by ring
        _ = Complex.arg z - ↑⌊Complex.arg z / Real.pi / 2⌋ * (2 * Real.pi) := by
            rw [mul_div_cancel₀ _ Real.pi_ne_zero]
    rw [cherryOptPhase_def, modTwoPhase_def, harg, Real.sin_sub_int_mul_two_pi]
  rw [hcos, hsin]
  rcases eq_or_ne z 0 with hz | hz
  · have hC : C₁ = 0 := by simpa [z] using congrArg Complex.re hz
    have hS : S₁ = 0 := by simpa [z] using congrArg Complex.im hz
    subst hC hS; simp
  · have hnorm_eq : ‖z‖ = Real.sqrt (C₁ ^ 2 + S₁ ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hz)
    calc
      ‖z‖ * (Real.cos (Complex.arg z) * C₁ + Real.sin (Complex.arg z) * S₁) =
          (‖z‖ * Real.cos (Complex.arg z)) * C₁ + (‖z‖ * Real.sin (Complex.arg z)) * S₁ := by ring
      _ = C₁ ^ 2 + S₁ ^ 2 := by rw [Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z]; ring
      _ = Real.sqrt (C₁ ^ 2 + S₁ ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ = ‖z‖ * Real.sqrt (C₁ ^ 2 + S₁ ^ 2) := by rw [hnorm_eq]; ring

private theorem antipodalDist_sq_eq_firstHarmonic (θ r : ℝ) :
    antipodalDist θ r ^ 2 =
      1 / 2 - (1 / 2) * (Real.cos (Real.pi * r) * Real.cos (Real.pi * θ) +
        Real.sin (Real.pi * r) * Real.sin (Real.pi * θ)) := by
  rw [antipodalDist_sq,
    show Real.sin (Real.pi * (θ - r) / 2) ^ 2 = (1 - Real.cos (Real.pi * (θ - r))) / 2 by
      have h := Real.cos_two_mul (Real.pi * (θ - r) / 2)
      rw [show 2 * (Real.pi * (θ - r) / 2) = Real.pi * (θ - r) by ring, Real.cos_sq'] at h
      linarith,
    show Real.pi * (θ - r) = Real.pi * θ - Real.pi * r by ring, Real.cos_sub]
  ring

/-- Explicit closed-form Bayes-optimal post-processing estimator `g_opt : X → [0, 2)` for a
discrete prior `(S, π)` and measurement probabilities `p_X`. -/
noncomputable def cherryOptDiscrete {X : Type*} (S : Finset ℝ) (π : ℝ → ℝ)
    (p_X : ℝ → X → ℝ) (x : X) : ℝ :=
  cherryOptPhase (∑ θ ∈ S, π θ * p_X θ x * Real.cos (Real.pi * θ))
    (∑ θ ∈ S, π θ * p_X θ x * Real.sin (Real.pi * θ))

theorem cherryOptDiscrete_def {X : Type*} (S : Finset ℝ) (π : ℝ → ℝ)
    (p_X : ℝ → X → ℝ) (x : X) :
    cherryOptDiscrete S π p_X x =
      cherryOptPhase (∑ θ ∈ S, π θ * p_X θ x * Real.cos (Real.pi * θ))
        (∑ θ ∈ S, π θ * p_X θ x * Real.sin (Real.pi * θ)) := by rfl

theorem cherryOptDiscrete_mem_Ico {X : Type*} (S : Finset ℝ) (π : ℝ → ℝ)
    (p_X : ℝ → X → ℝ) (x : X) :
    cherryOptDiscrete S π p_X x ∈ Set.Ico (0 : ℝ) 2 := cherryOptPhase_mem_Ico _ _

/-- Exact per-outcome risk identity for `cherryOptDiscrete`: for every outcome `x`, its discrete
expected squared error equals `(1 / 2) * (M_x - √(C_x² + S_x²))`. -/
theorem cherryOptDiscrete_risk_eq {X : Type*} (S : Finset ℝ) (π : ℝ → ℝ)
    (p_X : ℝ → X → ℝ) (x : X) :
    ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2 =
      (1 / 2) * ((∑ θ ∈ S, π θ * p_X θ x) -
        Real.sqrt ((∑ θ ∈ S, π θ * p_X θ x * Real.cos (Real.pi * θ)) ^ 2 +
          (∑ θ ∈ S, π θ * p_X θ x * Real.sin (Real.pi * θ)) ^ 2)) := by
  let r := cherryOptDiscrete S π p_X x
  have hpoint : ∀ θ : ℝ, π θ * p_X θ x * antipodalDist θ r ^ 2 =
      (1 / 2 : ℝ) * (π θ * p_X θ x) -
        (1 / 2 : ℝ) * (Real.cos (Real.pi * r) * (π θ * p_X θ x * Real.cos (Real.pi * θ)) +
          Real.sin (Real.pi * r) * (π θ * p_X θ x * Real.sin (Real.pi * θ))) := fun θ ↦ by
    rw [antipodalDist_sq_eq_firstHarmonic]; ring
  simp only [r, cherryOptDiscrete_def] at hpoint ⊢
  rw [Finset.sum_congr rfl fun θ _ ↦ hpoint θ, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, cos_mul_add_sin_mul_cherryOptPhase]
  ring

/-- Global per-outcome optimality of `cherryOptDiscrete`: for every outcome `x` and every
candidate estimate `r : ℝ`, `cherryOptDiscrete S π p_X x` achieves lower or equal outcome risk. -/
theorem cherryOptDiscrete_le_any {X : Type*} (S : Finset ℝ) (π : ℝ → ℝ)
    (p_X : ℝ → X → ℝ) (x : X) (r : ℝ) :
    ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2 ≤
      ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ r ^ 2 := by
  have hr : ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ r ^ 2 =
      (1 / 2) * (∑ θ ∈ S, π θ * p_X θ x) -
        (1 / 2) * (Real.cos (Real.pi * r) * (∑ θ ∈ S, π θ * p_X θ x * Real.cos (Real.pi * θ)) +
          Real.sin (Real.pi * r) * (∑ θ ∈ S, π θ * p_X θ x * Real.sin (Real.pi * θ))) := by
    have hpoint : ∀ θ : ℝ, π θ * p_X θ x * antipodalDist θ r ^ 2 =
        (1 / 2 : ℝ) * (π θ * p_X θ x) -
          (1 / 2 : ℝ) * (Real.cos (Real.pi * r) * (π θ * p_X θ x * Real.cos (Real.pi * θ)) +
            Real.sin (Real.pi * r) * (π θ * p_X θ x * Real.sin (Real.pi * θ))) := fun θ ↦ by
      rw [antipodalDist_sq_eq_firstHarmonic]; ring
    rw [Finset.sum_congr rfl fun θ _ ↦ hpoint θ, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [cherryOptDiscrete_risk_eq, hr]
  linarith [cos_mul_add_sin_mul_le_sqrt (Real.pi * r)
    (∑ θ ∈ S, π θ * p_X θ x * Real.cos (Real.pi * θ))
    (∑ θ ∈ S, π θ * p_X θ x * Real.sin (Real.pi * θ))]

/-- Normalized discrete selective-discard optimality: replacing each
measurement outcome `x` with probability `1 - α x` (`α x ∈ [0, 1]`) by any fallback probability
distribution `(T, q x)` (`∑ y ∈ T, q x y = 1`, `0 ≤ q x y`) never achieves lower expected mean
squared error than deterministic post-processing with `cherryOptDiscrete S π p_X`. -/
theorem cherryOptDiscrete_le_selective_discard {X : Type*} [Fintype X]
    (S T : Finset ℝ) (π : ℝ → ℝ) (p_X : ℝ → X → ℝ) {α : X → ℝ}
    (hα : ∀ x : X, α x ∈ Set.Icc (0 : ℝ) 1) {q : X → ℝ → ℝ}
    (hq_nonneg : ∀ x : X, ∀ y ∈ T, 0 ≤ q x y) (hq_sum : ∀ x : X, ∑ y ∈ T, q x y = 1) :
    (∑ x : X, ∑ θ ∈ S, π θ * p_X θ x *
        antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2) ≤
      ∑ x : X, ∑ θ ∈ S, π θ * p_X θ x *
        (α x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2 +
          (1 - α x) * ∑ y ∈ T, q x y * antipodalDist θ y ^ 2) := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let E_opt : ℝ := ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2
  have hdecomp : ∑ θ ∈ S, π θ * p_X θ x *
      (α x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2 +
        (1 - α x) * ∑ y ∈ T, q x y * antipodalDist θ y ^ 2) =
      α x * E_opt + (1 - α x) *
        ∑ y ∈ T, q x y * (∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ y ^ 2) := by
    have h1 : ∀ θ : ℝ, π θ * p_X θ x *
        (α x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2 +
          (1 - α x) * ∑ y ∈ T, q x y * antipodalDist θ y ^ 2) =
        α x * (π θ * p_X θ x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2) +
          (1 - α x) * ∑ y ∈ T, q x y * (π θ * p_X θ x * antipodalDist θ y ^ 2) := fun θ ↦ by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun y _ ↦ by ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 2
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hdecomp]
  have hfb : E_opt ≤ ∑ y ∈ T, q x y * (∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ y ^ 2) := by
    calc
      E_opt = (∑ y ∈ T, q x y) * E_opt := by rw [hq_sum x, one_mul]
      _ = ∑ y ∈ T, q x y * E_opt := Finset.sum_mul T (q x) E_opt
      _ ≤ ∑ y ∈ T, q x y * (∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ y ^ 2) :=
        Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
          (cherryOptDiscrete_le_any S π p_X x y) (hq_nonneg x y hy)
  nlinarith [(hα x).1, (hα x).2, mul_le_mul_of_nonneg_left hfb (sub_nonneg.mpr (hα x).2)]

/-- Under any discrete prior `(S, π)` with weights summing to `1` and normalized measurement
probabilities `∑ x : X, p_X θ x = 1`, `cherryOptDiscrete S π p_X` achieves total expected mean
squared error at most `1 / 2`. -/
theorem cherryOptDiscrete_emse_le_half {X : Type*} [Fintype X] {S : Finset ℝ} {π : ℝ → ℝ}
    (hπ_sum : ∑ θ ∈ S, π θ = 1)
    {p_X : ℝ → X → ℝ} (hp_sum : ∀ θ ∈ S, ∑ x : X, p_X θ x = 1) :
    ∑ θ ∈ S, π θ * (∑ x : X, p_X θ x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2) ≤
      1 / 2 := by
  have hswap :
      ∑ θ ∈ S, π θ * (∑ x : X, p_X θ x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2) =
        ∑ x : X, ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  have hle : ∑ x : X,
      ∑ θ ∈ S, π θ * p_X θ x * antipodalDist θ (cherryOptDiscrete S π p_X x) ^ 2 ≤
        ∑ x : X, (1 / 2 : ℝ) * (∑ θ ∈ S, π θ * p_X θ x) :=
    Finset.sum_le_sum fun x _ ↦ by
      rw [cherryOptDiscrete_risk_eq]
      linarith [Real.sqrt_nonneg ((∑ θ ∈ S, π θ * p_X θ x * Real.cos (Real.pi * θ)) ^ 2 +
        (∑ θ ∈ S, π θ * p_X θ x * Real.sin (Real.pi * θ)) ^ 2)]
  have htot : ∑ x : X, (1 / 2 : ℝ) * (∑ θ ∈ S, π θ * p_X θ x) = 1 / 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∑ θ ∈ S, ∑ x : X, π θ * p_X θ x = 1 := by
      rw [← hπ_sum]
      exact Finset.sum_congr rfl fun θ hθ ↦ by rw [← Finset.mul_sum, hp_sum θ hθ, mul_one]
    rw [h1, mul_one]
  linarith

/-- Explicit closed-form Bayes-optimal post-processing estimator `g_opt : X → [0, 2)` for a
continuous prior density `π` on `[0, 2)` and measurement probabilities `p_X`. -/
noncomputable def cherryOptContinuous {X : Type*} (π : ℝ → ℝ) (p_X : ℝ → X → ℝ) (x : X) : ℝ :=
  cherryOptPhase (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.cos (Real.pi * θ))
    (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.sin (Real.pi * θ))

theorem cherryOptContinuous_def {X : Type*} (π : ℝ → ℝ) (p_X : ℝ → X → ℝ) (x : X) :
    cherryOptContinuous π p_X x =
      cherryOptPhase (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.cos (Real.pi * θ))
        (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.sin (Real.pi * θ)) := by rfl

theorem cherryOptContinuous_mem_Ico {X : Type*} (π : ℝ → ℝ) (p_X : ℝ → X → ℝ) (x : X) :
    cherryOptContinuous π p_X x ∈ Set.Ico (0 : ℝ) 2 := cherryOptPhase_mem_Ico _ _

/-- Exact per-outcome risk identity for `cherryOptContinuous`: for every outcome `x`, its
integrated expected squared error equals `(1 / 2) * (M_x - √(C_x² + S_x²))`. -/
theorem cherryOptContinuous_risk_eq {X : Type*} {π : ℝ → ℝ} {p_X : ℝ → X → ℝ} (x : X)
    (hint : IntervalIntegrable (fun θ ↦ π θ * p_X θ x) volume 0 2) :
    (∫ θ in (0 : ℝ)..2,
        π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) =
      (1 / 2) * ((∫ θ in (0 : ℝ)..2, π θ * p_X θ x) -
        Real.sqrt ((∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.cos (Real.pi * θ)) ^ 2 +
          (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.sin (Real.pi * θ)) ^ 2)) := by
  let r := cherryOptContinuous π p_X x
  have hc := hint.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (Real.pi * θ)).continuousOn
  have hs := hint.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.sin (Real.pi * θ)).continuousOn
  have hfun : (fun θ ↦ π θ * p_X θ x * antipodalDist θ r ^ 2) = fun θ ↦
      (1 / 2 : ℝ) * (π θ * p_X θ x) -
        (1 / 2 : ℝ) * (Real.cos (Real.pi * r) * (π θ * p_X θ x * Real.cos (Real.pi * θ)) +
          Real.sin (Real.pi * r) * (π θ * p_X θ x * Real.sin (Real.pi * θ))) := by
    ext θ; rw [antipodalDist_sq_eq_firstHarmonic]; ring
  simp only [r, cherryOptContinuous_def] at hfun ⊢
  rw [hfun,
    integral_sub (hint.const_mul _) (((hc.const_mul _).add (hs.const_mul _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_add (hc.const_mul _) (hs.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    cos_mul_add_sin_mul_cherryOptPhase]
  ring

/-- Global per-outcome optimality of `cherryOptContinuous`: for every outcome `x` and every
candidate estimate `r : ℝ`, `cherryOptContinuous π p_X x` achieves lower or equal outcome risk. -/
theorem cherryOptContinuous_le_any {X : Type*} {π : ℝ → ℝ} {p_X : ℝ → X → ℝ} (x : X)
    (hint : IntervalIntegrable (fun θ ↦ π θ * p_X θ x) volume 0 2) (r : ℝ) :
    (∫ θ in (0 : ℝ)..2,
        π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) ≤
      ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ r ^ 2 := by
  have hc := hint.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (Real.pi * θ)).continuousOn
  have hs := hint.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.sin (Real.pi * θ)).continuousOn
  have hr : (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ r ^ 2) =
      (1 / 2) * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x) -
        (1 / 2) * (Real.cos (Real.pi * r) *
            (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.cos (Real.pi * θ)) +
          Real.sin (Real.pi * r) *
            (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.sin (Real.pi * θ))) := by
    have hfun : (fun θ ↦ π θ * p_X θ x * antipodalDist θ r ^ 2) = fun θ ↦
        (1 / 2 : ℝ) * (π θ * p_X θ x) -
          (1 / 2 : ℝ) * (Real.cos (Real.pi * r) * (π θ * p_X θ x * Real.cos (Real.pi * θ)) +
            Real.sin (Real.pi * r) * (π θ * p_X θ x * Real.sin (Real.pi * θ))) := by
      ext θ; rw [antipodalDist_sq_eq_firstHarmonic]; ring
    rw [hfun,
      integral_sub (hint.const_mul _) (((hc.const_mul _).add (hs.const_mul _)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_add (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [cherryOptContinuous_risk_eq x hint, hr]
  linarith [cos_mul_add_sin_mul_le_sqrt (Real.pi * r)
    (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.cos (Real.pi * θ))
    (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.sin (Real.pi * θ))]

/-- Normalized continuous selective-discard optimality: replacing each
measurement outcome `x` with probability `1 - α x` (`α x ∈ [0, 1]`) by any fallback probability
distribution `(T, q x)` (`∑ y ∈ T, q x y = 1`, `0 ≤ q x y`) never achieves lower expected mean
squared error than deterministic post-processing with `cherryOptContinuous π p_X`. -/
theorem cherryOptContinuous_le_selective_discard {X : Type*} [Fintype X]
    (T : Finset ℝ) {π : ℝ → ℝ} {p_X : ℝ → X → ℝ}
    (hint : ∀ x : X, IntervalIntegrable (fun θ ↦ π θ * p_X θ x) volume 0 2)
    {α : X → ℝ} (hα : ∀ x : X, α x ∈ Set.Icc (0 : ℝ) 1) {q : X → ℝ → ℝ}
    (hq_nonneg : ∀ x : X, ∀ y ∈ T, 0 ≤ q x y) (hq_sum : ∀ x : X, ∑ y ∈ T, q x y = 1) :
    (∑ x : X, ∫ θ in (0 : ℝ)..2, π θ * p_X θ x *
        antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) ≤
      ∑ x : X,
        (α x * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x *
            antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) +
          (1 - α x) * ∑ y ∈ T, q x y *
            (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ y ^ 2)) := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let E_opt : ℝ :=
    ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2
  have hfb : E_opt ≤
      ∑ y ∈ T, q x y * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ y ^ 2) := by
    calc
      E_opt = (∑ y ∈ T, q x y) * E_opt := by rw [hq_sum x, one_mul]
      _ = ∑ y ∈ T, q x y * E_opt := Finset.sum_mul T (q x) E_opt
      _ ≤ ∑ y ∈ T, q x y * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ y ^ 2) :=
        Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
          (cherryOptContinuous_le_any x (hint x) y) (hq_nonneg x y hy)
  nlinarith [(hα x).1, (hα x).2, mul_le_mul_of_nonneg_left hfb (sub_nonneg.mpr (hα x).2)]

/-- Measure-valued continuous selective-discard optimality: replacing each
measurement outcome `x` with probability `1 - α x` (`α x ∈ [0, 1]`) by any fallback probability
measure `K x` on `ℝ` never achieves lower expected mean squared error than deterministic
post-processing with `cherryOptContinuous π p_X`. -/
theorem cherryOptContinuous_le_selective_discard_measure {X : Type*} [Fintype X]
    {π : ℝ → ℝ} {p_X : ℝ → X → ℝ}
    (hint : ∀ x : X, IntervalIntegrable (fun θ ↦ π θ * p_X θ x) volume 0 2)
    {α : X → ℝ} (hα : ∀ x : X, α x ∈ Set.Icc (0 : ℝ) 1)
    (K : X → Measure ℝ) [∀ x, IsProbabilityMeasure (K x)] :
    (∑ x : X, ∫ θ in (0 : ℝ)..2, π θ * p_X θ x *
        antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) ≤
      ∑ x : X,
        (α x * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x *
            antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) +
          (1 - α x) * ∫ y, (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ y ^ 2) ∂(K x)) := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let E_opt : ℝ :=
    ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2
  let M_x : ℝ := ∫ θ in (0 : ℝ)..2, π θ * p_X θ x
  let C_x : ℝ := ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.cos (Real.pi * θ)
  let S_x : ℝ := ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.sin (Real.pi * θ)
  have hc := (hint x).mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (Real.pi * θ)).continuousOn
  have hs := (hint x).mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.sin (Real.pi * θ)).continuousOn
  have hfun : (fun y : ℝ ↦ ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ y ^ 2) =
      fun y : ℝ ↦ (1 / 2) * M_x -
        (1 / 2) * (Real.cos (Real.pi * y) * C_x + Real.sin (Real.pi * y) * S_x) := by
    ext y
    have hpt : (fun θ ↦ π θ * p_X θ x * antipodalDist θ y ^ 2) = fun θ ↦
        (1 / 2 : ℝ) * (π θ * p_X θ x) -
          (1 / 2 : ℝ) * (Real.cos (Real.pi * y) * (π θ * p_X θ x * Real.cos (Real.pi * θ)) +
            Real.sin (Real.pi * y) * (π θ * p_X θ x * Real.sin (Real.pi * θ))) := by
      ext θ; rw [antipodalDist_sq_eq_firstHarmonic]; ring
    rw [hpt,
      integral_sub ((hint x).const_mul _) (((hc.const_mul _).add (hs.const_mul _)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_add (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint_fb : Integrable
      (fun y : ℝ ↦ ∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ y ^ 2) (K x) := by
    rw [hfun]
    refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable
      (|M_x| + |C_x| + |S_x|) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |Real.cos (Real.pi * y) * C_x| ≤ |C_x| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |Real.sin (Real.pi * y) * S_x| ≤ |S_x| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    have h3 : |(1 / 2 : ℝ) * M_x -
        (1 / 2 : ℝ) * (Real.cos (Real.pi * y) * C_x + Real.sin (Real.pi * y) * S_x)| ≤
        |(1 / 2 : ℝ) * M_x| +
          |(1 / 2 : ℝ) * (Real.cos (Real.pi * y) * C_x + Real.sin (Real.pi * y) * S_x)| :=
      abs_sub _ _
    have h4 : |Real.cos (Real.pi * y) * C_x + Real.sin (Real.pi * y) * S_x| ≤
        |Real.cos (Real.pi * y) * C_x| + |Real.sin (Real.pi * y) * S_x| := abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
    linarith [abs_nonneg M_x, abs_nonneg C_x, abs_nonneg S_x]
  have hfb : E_opt ≤
      ∫ y, (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ y ^ 2) ∂(K x) := by
    calc
      E_opt = ∫ _y, E_opt ∂(K x) := by
        rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
      _ ≤ ∫ y, (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * antipodalDist θ y ^ 2) ∂(K x) :=
        MeasureTheory.integral_mono (MeasureTheory.integrable_const E_opt) hint_fb
          (fun y ↦ cherryOptContinuous_le_any x (hint x) y)
  nlinarith [(hα x).1, (hα x).2, mul_le_mul_of_nonneg_left hfb (sub_nonneg.mpr (hα x).2)]

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume a b ∧
      (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨ht_int, ht_eq⟩
    have hj_int := hf j (Finset.mem_insert_self j t)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_int.add ht_int, by rw [intervalIntegral.integral_add hj_int ht_int, ht_eq]⟩

/-- Under any continuous antipodal prior `π` and normalized measurement probabilities
`∑ x : X, p_X θ x = 1` on `[0, 2)`, `cherryOptContinuous π p_X` achieves expected mean squared
error at most `1 / 2`, hence at most the `noMeasEMSE` of every `θ`-independent probability measure
`p` on `ℝ` (`\label{prop:cherry}`, lines 564–565). -/
theorem cherryOptContinuous_emse_le_noMeasEMSE {X : Type*} [Fintype X] {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) {p_X : ℝ → X → ℝ}
    (hint : ∀ x : X, IntervalIntegrable (fun θ ↦ π θ * p_X θ x) volume 0 2)
    (hp_sum : ∀ θ ∈ Set.Ico (0 : ℝ) 2, ∑ x : X, p_X θ x = 1)
    (p : Measure ℝ) [IsProbabilityMeasure p] :
    (∫ θ in (0 : ℝ)..2,
        π θ * ∑ x : X, p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) ≤
      noMeasEMSE antipodalDist
        ((volume.restrict (Set.Ico (0 : ℝ) 2)).withDensity (fun θ ↦ ENNReal.ofReal (π θ))) p := by
  rw [noMeasEMSE_withDensity_antipodalDist_eq_half hπ p]
  have hint_term : ∀ x : X, IntervalIntegrable
      (fun θ ↦ π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) volume 0 2 :=
    fun x ↦ (hint x).mul_continuousOn
      (by simp only [antipodalDist_sq]; fun_prop :
        Continuous fun θ ↦ antipodalDist θ (cherryOptContinuous π p_X x) ^ 2).continuousOn
  have hswap :
      (∫ θ in (0 : ℝ)..2,
          π θ * ∑ x : X, p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) =
        ∑ x : X, ∫ θ in (0 : ℝ)..2,
          π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2 := by
    have hfn : (fun θ ↦
        π θ * ∑ x : X, p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) =
        fun θ ↦ ∑ x : X,
          π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2 := by
      ext θ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfn, (intervalIntegral_finset_sum Finset.univ fun x _ ↦ hint_term x).2]
  rw [hswap]
  have hle : (∑ x : X, ∫ θ in (0 : ℝ)..2,
      π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) ≤
      ∑ x : X, (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x) :=
    Finset.sum_le_sum fun x _ ↦ by
      rw [cherryOptContinuous_risk_eq x (hint x)]
      linarith [Real.sqrt_nonneg
        ((∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.cos (Real.pi * θ)) ^ 2 +
          (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.sin (Real.pi * θ)) ^ 2)]
  have htot : (∑ x : X, (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x)) = 1 / 2 := by
    rw [← Finset.mul_sum, ← (intervalIntegral_finset_sum Finset.univ fun x _ ↦ hint x).2]
    have hcongr : (∫ θ in (0 : ℝ)..2, ∑ x : X, π θ * p_X θ x) = ∫ θ in (0 : ℝ)..2, π θ :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun θ hθ ↦ by
        rw [← Finset.mul_sum, hp_sum θ ⟨hθ.1.le, hθ.2⟩, mul_one]
    rw [hcongr, ((isContinuousAntipodalPrior_iff π).mp hπ).2.2.1, mul_one]
  linarith

/-- Strict `< 1 / 2` strengthening of Proposition 2 (Remark at line 586): if at least one outcome
`x₀ : X` has a nonzero first circular harmonic under `π`, then `cherryOptContinuous π p_X` achieves
expected mean squared error strictly less than `1 / 2`. -/
theorem cherryOptContinuous_emse_lt_half_of_firstHarmonic {X : Type*} [Fintype X] {π : ℝ → ℝ}
    (hπ : IsContinuousAntipodalPrior π) {p_X : ℝ → X → ℝ}
    (hint : ∀ x : X, IntervalIntegrable (fun θ ↦ π θ * p_X θ x) volume 0 2)
    (hp_sum : ∀ θ ∈ Set.Ico (0 : ℝ) 2, ∑ x : X, p_X θ x = 1) {x₀ : X}
    (h_harm : (∫ θ in (0 : ℝ)..2, π θ * p_X θ x₀ * Real.cos (Real.pi * θ)) ≠ 0 ∨
      (∫ θ in (0 : ℝ)..2, π θ * p_X θ x₀ * Real.sin (Real.pi * θ)) ≠ 0) :
    (∫ θ in (0 : ℝ)..2,
        π θ * ∑ x : X, p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) < 1 / 2 := by
  have hint_term : ∀ x : X, IntervalIntegrable
      (fun θ ↦ π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) volume 0 2 :=
    fun x ↦ (hint x).mul_continuousOn
      (by simp only [antipodalDist_sq]; fun_prop :
        Continuous fun θ ↦ antipodalDist θ (cherryOptContinuous π p_X x) ^ 2).continuousOn
  have hswap :
      (∫ θ in (0 : ℝ)..2,
          π θ * ∑ x : X, p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) =
        ∑ x : X, ∫ θ in (0 : ℝ)..2,
          π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2 := by
    have hfn : (fun θ ↦
        π θ * ∑ x : X, p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) =
        fun θ ↦ ∑ x : X,
          π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2 := by
      ext θ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfn, (intervalIntegral_finset_sum Finset.univ fun x _ ↦ hint_term x).2]
  rw [hswap]
  have hlt : ∑ x : X, (∫ θ in (0 : ℝ)..2,
      π θ * p_X θ x * antipodalDist θ (cherryOptContinuous π p_X x) ^ 2) <
      ∑ x : X, (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x) := by
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · rw [cherryOptContinuous_risk_eq x (hint x)]
      linarith [Real.sqrt_nonneg
        ((∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.cos (Real.pi * θ)) ^ 2 +
          (∫ θ in (0 : ℝ)..2, π θ * p_X θ x * Real.sin (Real.pi * θ)) ^ 2)]
    · rw [cherryOptContinuous_risk_eq x₀ (hint x₀)]
      have hpos : 0 < Real.sqrt
          ((∫ θ in (0 : ℝ)..2, π θ * p_X θ x₀ * Real.cos (Real.pi * θ)) ^ 2 +
            (∫ θ in (0 : ℝ)..2, π θ * p_X θ x₀ * Real.sin (Real.pi * θ)) ^ 2) := by
        apply Real.sqrt_pos.mpr
        rcases h_harm with hc | hs
        · linarith [sq_pos_of_ne_zero hc,
            sq_nonneg (∫ θ in (0 : ℝ)..2, π θ * p_X θ x₀ * Real.sin (Real.pi * θ))]
        · linarith [sq_nonneg (∫ θ in (0 : ℝ)..2, π θ * p_X θ x₀ * Real.cos (Real.pi * θ)),
            sq_pos_of_ne_zero hs]
      linarith
  have htot : (∑ x : X, (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..2, π θ * p_X θ x)) = 1 / 2 := by
    rw [← Finset.mul_sum, ← (intervalIntegral_finset_sum Finset.univ fun x _ ↦ hint x).2]
    have hcongr : (∫ θ in (0 : ℝ)..2, ∑ x : X, π θ * p_X θ x) = ∫ θ in (0 : ℝ)..2, π θ :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun θ hθ ↦ by
        rw [← Finset.mul_sum, hp_sum θ ⟨hθ.1.le, hθ.2⟩, mul_one]
    rw [hcongr, ((isContinuousAntipodalPrior_iff π).mp hπ).2.2.1, mul_one]
  linarith

/-- Sharpness counterexample showing that mere `θ`-dependence of a measurement outcome distribution
is insufficient for achieving expected mean squared error strictly below `1 / 2` under the uniform
prior on `[0, 2)`: the purely second-harmonic two-outcome family
`p θ 0 = (1 + cos (2 * π * θ)) / 2`, `p θ 1 = (1 - cos (2 * π * θ)) / 2` is a genuine
`θ`-dependent probability distribution (`p 0 0 ≠ p (1 / 2) 0`), yet every outcome and every
estimate `r` gives per-outcome risk `1 / 4` and every post-processing estimator `g : Fin 2 → ℝ`
achieves expected mean squared error identically equal to `1 / 2`. -/
theorem secondHarmonicOnly_no_subhalf_emse :
    let p : ℝ → Fin 2 → ℝ := fun θ x ↦
      if x = 0 then (1 + Real.cos (2 * Real.pi * θ)) / 2
      else (1 - Real.cos (2 * Real.pi * θ)) / 2
    ((∀ θ : ℝ, ∀ x : Fin 2, 0 ≤ p θ x ∧ p θ x ≤ 1) ∧ (∀ θ : ℝ, ∑ x : Fin 2, p θ x = 1)) ∧
      p 0 0 ≠ p (1 / 2) 0 ∧
      (∀ (x : Fin 2) (r : ℝ),
        (∫ θ in (0 : ℝ)..2, (1 / 2 : ℝ) * p θ x * antipodalDist θ r ^ 2) = 1 / 4) ∧
      (∀ g : Fin 2 → ℝ,
        (∫ θ in (0 : ℝ)..2,
          (1 / 2 : ℝ) * ∑ x : Fin 2, p θ x * antipodalDist θ (g x) ^ 2) = 1 / 2) := by
  intro p
  have hp_cont : ∀ x : Fin 2, Continuous fun θ ↦ p θ x := fun x ↦ by
    by_cases hx : x = 0
    · have hfn : (fun θ ↦ p θ x) = fun θ ↦ (1 + Real.cos (2 * Real.pi * θ)) / 2 := by
        ext θ; dsimp only [p]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      rw [hfn]; fun_prop
    · have hfn : (fun θ ↦ p θ x) = fun θ ↦ (1 - Real.cos (2 * Real.pi * θ)) / 2 := by
        ext θ; dsimp only [p]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      rw [hfn]; fun_prop
  have hcos_anti : ∀ θ : ℝ,
      Real.cos (2 * Real.pi * phaseAntipode θ) = Real.cos (2 * Real.pi * θ) := fun θ ↦ by
    by_cases hθ : θ < 1
    · rw [phaseAntipode_of_lt_one hθ,
        show 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    · rw [phaseAntipode_of_one_le (not_lt.mp hθ),
        show 2 * Real.pi * θ = 2 * Real.pi * (θ - 1) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  have hp_symm : ∀ (x : Fin 2) (θ : ℝ), p (phaseAntipode θ) x = p θ x := fun x θ ↦ by
    dsimp only [p]; split_ifs <;> rw [hcos_anti]
  have hcos2 : (∫ θ in (0 : ℝ)..2, Real.cos (2 * Real.pi * θ)) = 0 := by
    simpa only [sub_zero] using integral_cos_two_pi_sub 0
  have hcos2_int : IntervalIntegrable (fun θ ↦ Real.cos (2 * Real.pi * θ)) volume 0 2 :=
    (by fun_prop : Continuous fun θ ↦ Real.cos (2 * Real.pi * θ)).intervalIntegrable 0 2
  have hp_int_eq_one : ∀ x : Fin 2, (∫ θ in (0 : ℝ)..2, p θ x) = 1 := fun x ↦ by
    by_cases hx : x = 0
    · have hfn : (fun θ ↦ p θ x) =
          fun θ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * θ) := by
        ext θ; dsimp only [p]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]; ring
      rw [hfn, integral_add intervalIntegrable_const (hcos2_int.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos2, smul_eq_mul]
      norm_num
    · have hfn : (fun θ ↦ p θ x) =
          fun θ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (2 * Real.pi * θ) := by
        ext θ; dsimp only [p]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]; ring
      rw [hfn, integral_sub intervalIntegrable_const (hcos2_int.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos2, smul_eq_mul]
      norm_num
  have hper : ∀ (x : Fin 2) (r : ℝ),
      (∫ θ in (0 : ℝ)..2, (1 / 2 : ℝ) * p θ x * antipodalDist θ r ^ 2) = 1 / 4 := by
    intro x r
    have hcos_vanish : (∫ θ in (0 : ℝ)..2, p θ x * Real.cos (Real.pi * (θ - r))) = 0 :=
      antipodal_integral_cos_pi_sub_eq_zero ((hp_cont x).intervalIntegrable 0 2)
        (fun θ _ ↦ hp_symm x θ) r
    have hfn : (fun θ ↦ (1 / 2 : ℝ) * p θ x * antipodalDist θ r ^ 2) =
        fun θ ↦ (1 / 4 : ℝ) * p θ x - (1 / 4 : ℝ) * (p θ x * Real.cos (Real.pi * (θ - r))) := by
      ext θ
      rw [antipodalDist_sq_eq_firstHarmonic,
        show Real.pi * (θ - r) = Real.pi * θ - Real.pi * r by ring, Real.cos_sub]
      ring
    have hi1 : IntervalIntegrable (fun θ ↦ (1 / 4 : ℝ) * p θ x) volume 0 2 :=
      ((hp_cont x).intervalIntegrable 0 2).const_mul _
    have hi2 : IntervalIntegrable
        (fun θ ↦ (1 / 4 : ℝ) * (p θ x * Real.cos (Real.pi * (θ - r)))) volume 0 2 :=
      (((hp_cont x).mul
        (by fun_prop : Continuous fun θ ↦ Real.cos (Real.pi * (θ - r)))).intervalIntegrable
        0 2).const_mul _
    rw [hfn, integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hp_int_eq_one x, hcos_vanish]
    norm_num
  refine ⟨⟨fun θ x ↦ ?_, fun θ ↦ ?_⟩, ?_, hper, fun g ↦ ?_⟩
  · have hlo := Real.neg_one_le_cos (2 * Real.pi * θ)
    have hhi := Real.cos_le_one (2 * Real.pi * θ)
    dsimp only [p]; split_ifs <;> constructor <;> linarith
  · rw [Fin.sum_univ_two]
    change (1 + Real.cos (2 * Real.pi * θ)) / 2 + (1 - Real.cos (2 * Real.pi * θ)) / 2 = 1
    ring
  · change (1 + Real.cos (2 * Real.pi * 0)) / 2 ≠ (1 + Real.cos (2 * Real.pi * (1 / 2))) / 2
    rw [mul_zero, Real.cos_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    norm_num
  · have hfn : (fun θ ↦ (1 / 2 : ℝ) * ∑ x : Fin 2, p θ x * antipodalDist θ (g x) ^ 2) =
        fun θ ↦ (1 / 2 : ℝ) * p θ 0 * antipodalDist θ (g 0) ^ 2 +
          (1 / 2 : ℝ) * p θ 1 * antipodalDist θ (g 1) ^ 2 := by
      ext θ; rw [Fin.sum_univ_two]; ring
    have hcont_term : ∀ x : Fin 2,
        Continuous fun θ ↦ (1 / 2 : ℝ) * p θ x * antipodalDist θ (g x) ^ 2 := fun x ↦
      (continuous_const.mul (hp_cont x)).mul
        (by simp only [antipodalDist_sq]; fun_prop)
    rw [hfn, integral_add ((hcont_term 0).intervalIntegrable 0 2)
      ((hcont_term 1).intervalIntegrable 0 2), hper 0 (g 0), hper 1 (g 1)]
    norm_num

end Papers.arxiv_2603_00401
