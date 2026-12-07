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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Indicator Constraints, Smoothing Inequalities, and 2D Geometric Projections

This module formalizes the indicator-constraint examples (Section 3.1 and Appendix A), the
smoothing density inequalities (Section 4), and the two-dimensional geometric projection examples
(Section 5.2) of *Constrained Density Estimation via Optimal Transport* (`arXiv:2601.06830v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06830.setIndicatorOutside`,
  `Papers.arxiv_2601_06830.constrainedMinimizers_of_metricProjection`: characterization of
  zero-expectation outer-indicator constraints `1_{Cᶜ} = 0` and general constrained Monge and
  Kantorovich optimality (and uniqueness) for measurable metric projections onto `C`.
* `Papers.arxiv_2601_06830.indicatorOutside`, `Papers.arxiv_2601_06830.intervalProj`,
  `Papers.arxiv_2601_06830.map_intervalProj_eq`,
  `Papers.arxiv_2601_06830.prop_indicator_single_constraint`: Proposition 1
  (`prop:indicator_single_constraint`), pushforward decomposition
  `ρ|_{[a, b]} + c_a δ_a + c_b δ_b`,
  density formulas for `c_a, c_b`, constrained OT optimality, and uniqueness under finite cost.
* `Papers.arxiv_2601_06830.klIndicatorMeasure`,
  `Papers.arxiv_2601_06830.isKlMinimizer_klIndicatorMeasure`: closed-form normalized restriction
  solution for the Kullback–Leibler indicator problem (Section 3.1, eq. (7)) and its uniqueness.
* `Papers.arxiv_2601_06830.SmoothDensityConstraints`,
  `Papers.arxiv_2601_06830.measure_sq_le_mul_of_l2_density_le`,
  `Papers.arxiv_2601_06830.measure_le_mul_of_inv_density_le`: Section 4 smoothing inequalities
  (`ineq:bound_f_mu`) proving anti-accumulation / `NullSingletonClass` bounds and no-gap lower
  bounds on domains `D`.
* `Papers.arxiv_2601_06830.diskSet`, `Papers.arxiv_2601_06830.diskProj`,
  `Papers.arxiv_2601_06830.prop_disk_indicator`, `Papers.arxiv_2601_06830.map_diskProj_eq`,
  `Papers.arxiv_2601_06830.halfPlaneSet`, `Papers.arxiv_2601_06830.halfPlaneProj`,
  `Papers.arxiv_2601_06830.prop_halfPlane_indicator`,
  `Papers.arxiv_2601_06830.map_halfPlaneProj_eq`: two-dimensional disk and half-plane
  constrained OT solutions and boundary-mass decompositions on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `Paper_Yinan.tex` (`arXiv:2601.06830v2`):
  * Section 3.1, `func:support` (lines 230–241): `setIndicatorOutside`, `indicatorOutside`.
  * Section 3.1, eq. (7) (lines 242–250): `klIndicatorMeasure`,
    `klDiv_eq_add_klIndicatorMeasure`, `isKlMinimizer_klIndicatorMeasure`,
    `eq_klIndicatorMeasure_of_isKlMinimizer`, `klIndicatorMeasure_eq_withDensity_normalized`.
  * Section 3.1 and Appendix A, Proposition 1 (`prop:indicator_single_constraint`, `opt:sol`,
    lines 251–269, 824–846): `intervalProj`, `map_intervalProj_eq`,
    `map_intervalProj_eq_of_withDensity`, `prop_indicator_single_constraint`,
    `prop_indicator_single_constraint_measure`, `intervalProj_ae_eq_of_isConstrainedMongeMinimizer`,
    `eq_map_intervalProj_of_isConstrainedKantorovichMinimizer`.
  * Section 4, `ineq:bound_f_mu` (lines 473–485): `SmoothDensityConstraints`,
    `measure_sq_le_mul_of_l2_density_le`, `nullSingletonClass_of_l2_density_le`,
    `measure_le_mul_of_inv_density_le`, `SmoothDensityConstraints.measure_pos_of_pos`.
  * Section 5.2, `eq:exact_measure_circle` (lines 594–624): `diskSet`, `diskProj`,
    `prop_disk_indicator`, `map_diskProj_eq`, `measure_diskSet_compl_eq_of_sphere_null`,
    `halfPlaneSet`, `halfPlaneProj`, `prop_halfPlane_indicator`, `map_halfPlaneProj_eq`,
    `measure_halfPlaneSet_compl_eq_of_line_null`.

## Formalization Notes

* Eq. (6) (`opt:KL_multiple_constraint`, line 222) writes `KL(ρ ∥ μ)` whereas the indicator
  solution in eq. (7) minimizes `KL(μ ∥ ρ)` (`InformationTheory.klDiv μ ρ`).
* In Section 5.2 (`eq:exact_measure_circle`, line 609; half-plane formula, line 620), the boundary
  term `α δ_{∂D}` denotes the non-uniform boundary pushforward `(ρ|_{Dᶜ}).map proj` supported on
  `∂D` with total mass `α` (clarified in the caption of `fig:result_2d_indicator`, line 635).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_06830

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal BigOperators

/-! ### 1. General indicator constraints and metric projection optimality -/

section MetricProjection

/-- Indicator function of the complement of `C`: evaluates to `0` on `C` and `1` on `Cᶜ`. -/
def setIndicatorOutside {E : Type*} (C : Set E) (z : E) : ℝ :=
  Cᶜ.indicator (fun _ ↦ 1) z

/-- Defining identity for `setIndicatorOutside`. -/
theorem setIndicatorOutside_def {E : Type*} (C : Set E) (z : E) :
    setIndicatorOutside C z = Cᶜ.indicator (fun _ ↦ 1) z := by
  rfl

/-- Measurability of `setIndicatorOutside C` for a measurable set `C`. -/
theorem measurable_setIndicatorOutside {E : Type*} [MeasurableSpace E] {C : Set E}
    (hC : MeasurableSet C) : Measurable (setIndicatorOutside C) :=
  measurable_const.indicator hC.compl

/-- A probability measure satisfies the zero-expectation constraint for `setIndicatorOutside C`
if and only if `Cᶜ` has measure zero. -/
theorem expectationConstrained_setIndicatorOutside_iff {E : Type*} [MeasurableSpace E]
    {C : Set E} {μ : Measure E} :
    ExpectationConstrained (fun _ : Fin 1 ↦ setIndicatorOutside C) (fun _ ↦ 0) μ ↔
      IsProbabilityMeasure μ ∧ μ Cᶜ = 0 := by
  rw [expectationConstrained_iff]
  constructor
  · rintro ⟨hprob, h⟩
    refine ⟨hprob, ?_⟩
    obtain ⟨hint, heq⟩ := h 0
    have hnn : 0 ≤ᵐ[μ] setIndicatorOutside C := ae_of_all μ fun z ↦
      indicator_nonneg (fun _ _ ↦ zero_le_one) z
    have hae : setIndicatorOutside C =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq
    have hsub : Cᶜ ⊆ {z | setIndicatorOutside C z ≠ 0} := fun z hz ↦ by
      rw [mem_ofPred_eq, setIndicatorOutside_def, indicator_of_mem hz]
      exact one_ne_zero
    exact measure_mono_null hsub (ae_iff.mp hae)
  · rintro ⟨hprob, hnull⟩
    refine ⟨hprob, fun _ ↦ ?_⟩
    have hae : setIndicatorOutside C =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hnull
      simp only [mem_ofPred_eq, Pi.zero_apply, setIndicatorOutside_def] at hz
      by_contra hzc
      exact hz (indicator_of_notMem hzc _)
    exact ⟨(integrable_zero E ℝ μ).congr hae.symm, by rw [integral_congr_ae hae]; simp⟩

private lemma edist_sq_eq_ofReal_norm_sq {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    edist x y ^ (2 : ℝ) = ENNReal.ofReal (‖x - y‖ ^ 2) := by
  rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- **General metric projection optimality**: if `proj : E → E` is `ρ`-a.e. measurable, takes
values in a measurable set `C`, and minimizes `‖x - ·‖` on `C` pointwise, then `proj` is a
constrained Monge minimizer and `ρ.map proj` is a constrained Kantorovich minimizer for the
squared-distance cost `edist ^ 2` under the constraint `1_{Cᶜ} = 0`. -/
theorem constrainedMinimizers_of_metricProjection {E : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {C : Set E}
    (hC : MeasurableSet C) {proj : E → E} (hproj_meas : AEMeasurable proj ρ)
    (hproj_mem : ∀ x, proj x ∈ C) (hproj_le : ∀ x y, y ∈ C → ‖x - proj x‖ ≤ ‖x - y‖) :
    IsConstrainedMongeMinimizer (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside C) (fun _ ↦ 0) proj ∧
      IsConstrainedKantorovichMinimizer (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside C) (fun _ ↦ 0) (ρ.map proj) := by
  have hprob_map : IsProbabilityMeasure (ρ.map proj) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hproj_meas MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hfeas : ExpectationConstrained (fun _ : Fin 1 ↦ setIndicatorOutside C) (fun _ ↦ 0)
      (ρ.map proj) := by
    rw [expectationConstrained_setIndicatorOutside_iff]
    refine ⟨hprob_map, ?_⟩
    rw [Measure.map_apply_of_aemeasurable hproj_meas hC.compl]
    have hempty : proj ⁻¹' Cᶜ = ∅ := by ext x; simp [hproj_mem x]
    rw [hempty, measure_empty]
  refine isConstrainedMinimizers_of_coupling_lower_bound hproj_meas hfeas ?_
  intro ν π hν hπ
  have hν_null : ν Cᶜ = 0 :=
    (expectationConstrained_setIndicatorOutside_iff.mp hν).2
  have hπ_mem : ∀ᵐ z ∂π, z.2 ∈ C := by
    rw [ae_iff]
    have hpre : {z : E × E | z.2 ∉ C} = Prod.snd ⁻¹' Cᶜ := rfl
    rw [hpre, ← Measure.snd_apply hC.compl, hπ.snd_eq, hν_null]
  have hπ_le : (fun z : E × E ↦ edist z.1 (proj z.1) ^ (2 : ℝ)) ≤ᵐ[π]
      fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ) := by
    filter_upwards [hπ_mem] with z hz
    rw [edist_sq_eq_ofReal_norm_sq, edist_sq_eq_ofReal_norm_sq]
    exact ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hproj_le z.1 z.2 hz))
  have hcost_map : TauCeti.transportMapCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ proj =
      ∫⁻ z : E × E, edist z.1 (proj z.1) ^ (2 : ℝ) ∂π := by
    rw [TauCeti.transportMapCost_def, ← hπ.fst_eq, Measure.fst]
    have hp : AEMeasurable proj (π.map Prod.fst) := by rwa [← Measure.fst, hπ.fst_eq]
    have hm : AEMeasurable (fun x : E ↦ edist x (proj x) ^ (2 : ℝ)) (π.map Prod.fst) :=
      (measurable_id.aemeasurable.edist hp).pow_const 2
    rw [lintegral_map' hm measurable_fst.aemeasurable]
  rw [hcost_map]
  exact lintegral_mono_ae hπ_le

/-- Half-squared-distance version of `constrainedMinimizers_of_metricProjection`. -/
theorem constrainedMinimizers_half_sq_of_metricProjection {E : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {C : Set E}
    (hC : MeasurableSet C) {proj : E → E} (hproj_meas : AEMeasurable proj ρ)
    (hproj_mem : ∀ x, proj x ∈ C) (hproj_le : ∀ x y, y ∈ C → ‖x - proj x‖ ≤ ‖x - y‖) :
    IsConstrainedMongeMinimizer (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside C) (fun _ ↦ 0) proj ∧
      IsConstrainedKantorovichMinimizer (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside C) (fun _ ↦ 0) (ρ.map proj) := by
  have hbase := constrainedMinimizers_of_metricProjection hC hproj_meas hproj_mem hproj_le
  have hcost_eq : (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) =
      fun z : E × E ↦ ((2 : ℝ≥0∞)⁻¹) * (edist z.1 z.2 ^ (2 : ℝ)) := by
    ext z
    rw [edist_sq_eq_ofReal_norm_sq, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos two_pos]
    simp
  rw [hcost_eq]
  have ha0 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  have ha : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  exact ⟨(isConstrainedMongeMinimizer_const_mul_iff ha0 ha).mpr hbase.1,
    (isConstrainedKantorovichMinimizer_const_mul_iff ha0 ha).mpr hbase.2⟩

/-- `ρ`-a.e. uniqueness of Monge minimizers when the metric projection has unique nearest points on
`C` and finite transport cost. -/
theorem constrainedMonge_ae_eq_of_metricProjection {E : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : Measure E} {C : Set E}
    (hC : MeasurableSet C) {proj : E → E}
    (hproj_uniq : ∀ x y, y ∈ C → ‖x - proj x‖ = ‖x - y‖ → y = proj x)
    (hproj_le : ∀ x y, y ∈ C → ‖x - proj x‖ ≤ ‖x - y‖)
    (hfin : TauCeti.transportMapCost
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ proj ≠ ⊤)
    {T : E → E} (hT : AEMeasurable T ρ)
    (hTfeas : ExpectationConstrained (fun _ : Fin 1 ↦ setIndicatorOutside C) (fun _ ↦ 0)
      (ρ.map T))
    (hTle : TauCeti.transportMapCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ T ≤
      TauCeti.transportMapCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ proj) :
    T =ᵐ[ρ] proj := by
  simp only [TauCeti.transportMapCost_def] at hfin hTle
  have hTnull : (ρ.map T) Cᶜ = 0 :=
    (expectationConstrained_setIndicatorOutside_iff.mp hTfeas).2
  have hTmem : ∀ᵐ x ∂ρ, T x ∈ C := by
    rw [ae_iff]
    change ρ (T ⁻¹' Cᶜ) = 0
    rwa [← Measure.map_apply_of_aemeasurable hT hC.compl]
  have hle : (fun x ↦ edist x (proj x) ^ (2 : ℝ)) ≤ᵐ[ρ]
      fun x ↦ edist x (T x) ^ (2 : ℝ) := by
    filter_upwards [hTmem] with x hx
    rw [edist_sq_eq_ofReal_norm_sq, edist_sq_eq_ofReal_norm_sq]
    exact ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hproj_le x (T x) hx))
  have hcost_eq : ∫⁻ x, edist x (proj x) ^ (2 : ℝ) ∂ρ =
      ∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂ρ :=
    le_antisymm (lintegral_mono_ae hle) hTle
  have hT_meas : AEMeasurable (fun x ↦ edist x (T x) ^ (2 : ℝ)) ρ :=
    (measurable_id.aemeasurable.edist hT).pow_const 2
  have hae_cost : (fun x ↦ edist x (proj x) ^ (2 : ℝ)) =ᵐ[ρ]
      fun x ↦ edist x (T x) ^ (2 : ℝ) :=
    (lintegral_eq_iff_ae_eq_of_ae_le hfin hT_meas hle).mp hcost_eq
  filter_upwards [hTmem, hae_cost] with x hx hcx
  simp only [edist_sq_eq_ofReal_norm_sq] at hcx
  have hsq : ‖x - proj x‖ ^ 2 = ‖x - T x‖ ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hcx
  have hnorm_eq : ‖x - proj x‖ = ‖x - T x‖ := by
    nlinarith [norm_nonneg (x - proj x), norm_nonneg (x - T x)]
  exact hproj_uniq x (T x) hx hnorm_eq

/-- Measure-level uniqueness of constrained Kantorovich minimizers on Polish spaces when the
metric projection has unique nearest points on `C` and finite transport cost. -/
theorem constrainedKantorovich_eq_of_metricProjection {E : Type*} [NormedAddCommGroup E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}
    [IsProbabilityMeasure ρ] {C : Set E} (hC : MeasurableSet C) {proj : E → E}
    (hproj_meas : AEMeasurable proj ρ) (hproj_mem : ∀ x, proj x ∈ C)
    (hproj_uniq : ∀ x y, y ∈ C → ‖x - proj x‖ = ‖x - y‖ → y = proj x)
    (hproj_le : ∀ x y, y ∈ C → ‖x - proj x‖ ≤ ‖x - y‖)
    (hfin : TauCeti.transportMapCost
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ proj ≠ ⊤)
    {μ : Measure E}
    (hμ : IsConstrainedKantorovichMinimizer (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      ρ (fun _ : Fin 1 ↦ setIndicatorOutside C) (fun _ ↦ 0) μ) :
    μ = ρ.map proj := by
  let c : E × E → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
  have hμprob : IsProbabilityMeasure μ := hμ.feasible.isProbabilityMeasure
  have hμnull : μ Cᶜ = 0 :=
    (expectationConstrained_setIndicatorOutside_iff.mp hμ.feasible).2
  have hmap_feas : ExpectationConstrained (fun _ : Fin 1 ↦ setIndicatorOutside C) (fun _ ↦ 0)
      (ρ.map proj) :=
    (constrainedMinimizers_of_metricProjection hC hproj_meas hproj_mem hproj_le).2.feasible
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow ρ μ 2
  have hπ_mem : ∀ᵐ z ∂π, z.2 ∈ C := by
    rw [ae_iff]
    have hpre : {z : E × E | z.2 ∉ C} = Prod.snd ⁻¹' Cᶜ := rfl
    rw [hpre, ← Measure.snd_apply hC.compl, hπ.toIsCoupling.snd_eq, hμnull]
  have hle : (fun z : E × E ↦ c (z.1, proj z.1)) ≤ᵐ[π] fun z : E × E ↦ c z := by
    filter_upwards [hπ_mem] with z hz
    simp only [c, edist_sq_eq_ofReal_norm_sq]
    exact ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hproj_le z.1 z.2 hz))
  have hproj_int : ∫⁻ z : E × E, c (z.1, proj z.1) ∂π =
      TauCeti.transportMapCost c ρ proj := by
    rw [TauCeti.transportMapCost_def, ← hπ.toIsCoupling.fst_eq, Measure.fst]
    have hp : AEMeasurable proj (π.map Prod.fst) := by rwa [← Measure.fst, hπ.toIsCoupling.fst_eq]
    have hm : AEMeasurable (fun x : E ↦ c (x, proj x)) (π.map Prod.fst) :=
      (measurable_id.aemeasurable.edist hp).pow_const 2
    rw [lintegral_map' hm measurable_fst.aemeasurable]
  have hπ_le : ∫⁻ z : E × E, c z ∂π ≤ ∫⁻ z : E × E, c (z.1, proj z.1) ∂π := by
    rw [hπ.lintegral_eq, hproj_int]
    refine (hμ.cost_le (ρ.map proj) hmap_feas).trans ?_
    rw [TauCeti.transportMapCost_def]
    exact TauCeti.transportCost_le_lintegral_of_hasLaw ⟨hproj_meas, rfl⟩ c
  have hcost_eq : ∫⁻ z : E × E, c (z.1, proj z.1) ∂π = ∫⁻ z : E × E, c z ∂π :=
    le_antisymm (lintegral_mono_ae hle) hπ_le
  have hc_meas : AEMeasurable c π :=
    ((measurable_edist.comp measurable_id).pow_const 2).aemeasurable
  have hae_cost : (fun z : E × E ↦ c (z.1, proj z.1)) =ᵐ[π] c :=
    (lintegral_eq_iff_ae_eq_of_ae_le (by rwa [hproj_int]) hc_meas hle).mp hcost_eq
  have hae_eq : (fun z : E × E ↦ z.2) =ᵐ[π] fun z : E × E ↦ proj z.1 := by
    filter_upwards [hπ_mem, hae_cost] with z hz hcz
    simp only [c, edist_sq_eq_ofReal_norm_sq] at hcz
    have hsq : ‖z.1 - proj z.1‖ ^ 2 = ‖z.1 - z.2‖ ^ 2 :=
      (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hcz
    have hnorm_eq : ‖z.1 - proj z.1‖ = ‖z.1 - z.2‖ := by
      nlinarith [norm_nonneg (z.1 - proj z.1), norm_nonneg (z.1 - z.2)]
    exact hproj_uniq z.1 z.2 hz hnorm_eq
  have hp_fst : AEMeasurable proj (π.map Prod.fst) := by
    rwa [← Measure.fst, hπ.toIsCoupling.fst_eq]
  have hmap_eq : π.map (fun z : E × E ↦ proj z.1) = (π.map Prod.fst).map proj := by
    calc
      π.map (fun z : E × E ↦ proj z.1)
          = π.map (fun z : E × E ↦ hp_fst.mk proj z.1) := by
            refine Measure.map_congr ?_
            have hcomp : (fun z : E × E ↦ proj z.1) =ᵐ[π] fun z ↦ hp_fst.mk proj z.1 :=
              ae_eq_comp measurable_fst.aemeasurable hp_fst.ae_eq_mk
            exact hcomp
      _ = (π.map Prod.fst).map (hp_fst.mk proj) :=
            (Measure.map_map hp_fst.measurable_mk measurable_fst).symm
      _ = (π.map Prod.fst).map proj := Measure.map_congr hp_fst.ae_eq_mk.symm
  calc
    μ = π.snd := hπ.toIsCoupling.snd_eq.symm
    _ = π.map Prod.snd := rfl
    _ = π.map (fun z : E × E ↦ proj z.1) := Measure.map_congr hae_eq
    _ = (π.map Prod.fst).map proj := hmap_eq
    _ = ρ.map proj := by rw [← Measure.fst, hπ.toIsCoupling.fst_eq]

private lemma map_proj_decomposition {E : Type*} [MeasurableSpace E] (ρ : Measure E) {C : Set E}
    (hC : MeasurableSet C) {proj : E → E} (hproj_meas : Measurable proj)
    (hproj_id : ∀ x ∈ C, proj x = x) :
    ρ.map proj = ρ.restrict C + (ρ.restrict Cᶜ).map proj := by
  ext s hs
  rw [Measure.map_apply hproj_meas hs, add_apply, Measure.restrict_apply hs,
    Measure.map_apply hproj_meas hs, Measure.restrict_apply' hC.compl]
  rw [← measure_inter_add_sdiff (proj ⁻¹' s) hC, sdiff_eq_compl_inter, inter_comm Cᶜ _]
  congr 1
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage]
  exact ⟨fun ⟨hx, hxC⟩ ↦ ⟨by rwa [hproj_id x hxC] at hx, hxC⟩,
    fun ⟨hx, hxC⟩ ↦ ⟨by rwa [hproj_id x hxC], hxC⟩⟩

private lemma map_restrict_compl_boundary_null {E : Type*} [MeasurableSpace E] (ρ : Measure E)
    {C bd : Set E} {proj : E → E} (hproj_meas : Measurable proj) (hbd : MeasurableSet bd)
    (hproj_bd : ∀ x ∈ Cᶜ, proj x ∈ bd) :
    ((ρ.restrict Cᶜ).map proj) bdᶜ = 0 := by
  rw [Measure.map_apply hproj_meas hbd.compl]
  have hempty : (proj ⁻¹' bdᶜ) ∩ Cᶜ = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro hnot hxC
    exact hnot (hproj_bd x hxC)
  rw [Measure.restrict_apply (hbd.compl.preimage hproj_meas), hempty, measure_empty]

private lemma map_restrict_compl_univ {E : Type*} [MeasurableSpace E] (ρ : Measure E)
    {C : Set E} {proj : E → E} (hproj_meas : Measurable proj) :
    ((ρ.restrict Cᶜ).map proj) univ = ρ Cᶜ := by
  rw [Measure.map_apply hproj_meas MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]

end MetricProjection

/-! ### 2. One-dimensional indicator constraint (`prop:indicator_single_constraint`, eq. (7)) -/

section Indicator1D

/-- Indicator function `1_{ℝ \ [a, b]}` of the complement of `[a, b]`. -/
def indicatorOutside (a b s : ℝ) : ℝ :=
  if s ∈ Set.Icc a b then 0 else 1

/-- Defining identity for `indicatorOutside`. -/
theorem indicatorOutside_def (a b s : ℝ) :
    indicatorOutside a b s = if s ∈ Set.Icc a b then 0 else 1 := by
  rfl

/-- `indicatorOutside a b` coincides with `setIndicatorOutside (Set.Icc a b)`. -/
theorem indicatorOutside_eq_setIndicatorOutside (a b : ℝ) :
    indicatorOutside a b = setIndicatorOutside (Set.Icc a b) := by
  ext s
  by_cases hs : s ∈ Set.Icc a b
  · simp [indicatorOutside, setIndicatorOutside, hs]
  · simp [indicatorOutside, setIndicatorOutside, hs]

/-- Measurability of `indicatorOutside a b`. -/
theorem measurable_indicatorOutside (a b : ℝ) : Measurable (indicatorOutside a b) := by
  rw [indicatorOutside_eq_setIndicatorOutside]
  exact measurable_setIndicatorOutside measurableSet_Icc

/-- Nearest-point projection of `ℝ` onto the closed interval `[a, b]`. -/
def intervalProj (a b x : ℝ) : ℝ :=
  max a (min b x)

/-- Defining identity for `intervalProj`. -/
theorem intervalProj_def (a b x : ℝ) :
    intervalProj a b x = max a (min b x) := by
  rfl

/-- `intervalProj a b x` lies in `[a, b]` whenever `a ≤ b`. -/
theorem intervalProj_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalProj a b x ∈ Set.Icc a b := by
  rw [intervalProj_def]
  exact ⟨le_max_left a _, max_le hab (min_le_left b x)⟩

/-- `intervalProj a b` fixes every point of `[a, b]`. -/
theorem intervalProj_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    intervalProj a b x = x := by
  rw [intervalProj_def, min_eq_right hx.2, max_eq_right hx.1]

/-- `intervalProj a b x = a` for `x ≤ a`. -/
theorem intervalProj_eq_left {a b x : ℝ} (hx : x ≤ a) :
    intervalProj a b x = a := by
  rw [intervalProj_def, max_eq_left ((min_le_right b x).trans hx)]

/-- `intervalProj a b x = b` for `a ≤ b` and `b ≤ x`. -/
theorem intervalProj_eq_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    intervalProj a b x = b := by
  rw [intervalProj_def, min_eq_left hx, max_eq_right hab]

/-- Measurability of `intervalProj a b`. -/
theorem measurable_intervalProj (a b : ℝ) : Measurable (intervalProj a b) :=
  measurable_const.max (measurable_const.min measurable_id)

/-- Pointwise squared-distance optimality of `intervalProj a b`. -/
theorem sq_sub_intervalProj_le {a b : ℝ} (hab : a ≤ b) {x y : ℝ} (hy : y ∈ Set.Icc a b) :
    (x - intervalProj a b x) ^ 2 ≤ (x - y) ^ 2 := by
  rcases lt_or_ge x a with hxa | hax
  · rw [intervalProj_eq_left hxa.le]; nlinarith [hy.1]
  · rcases le_or_gt x b with hxb | hbx
    · rw [intervalProj_eq_self ⟨hax, hxb⟩, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [intervalProj_eq_right hab hbx.le]; nlinarith [hy.2]

/-- Pointwise uniqueness of the nearest point `intervalProj a b x` in `[a, b]`. -/
theorem eq_intervalProj_of_sq_sub_eq {a b : ℝ} (hab : a ≤ b) {x y : ℝ} (hy : y ∈ Set.Icc a b)
    (heq : (x - intervalProj a b x) ^ 2 = (x - y) ^ 2) :
    y = intervalProj a b x := by
  rcases lt_or_ge x a with hxa | hax
  · rw [intervalProj_eq_left hxa.le] at heq ⊢; nlinarith [hy.1]
  · rcases le_or_gt x b with hxb | hbx
    · rw [intervalProj_eq_self ⟨hax, hxb⟩] at heq ⊢
      have h0 : (x - y) ^ 2 = 0 := by linarith
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm
    · rw [intervalProj_eq_right hab hbx.le] at heq ⊢; nlinarith [hy.2]

/-- Norm-distance optimality of `intervalProj a b`. -/
theorem norm_sub_intervalProj_le {a b : ℝ} (hab : a ≤ b) {x y : ℝ} (hy : y ∈ Set.Icc a b) :
    ‖x - intervalProj a b x‖ ≤ ‖x - y‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),
    sq_abs, sq_abs]
  exact sq_sub_intervalProj_le hab hy

/-- Extended-distance optimality of `intervalProj a b`. -/
theorem edist_intervalProj_le {a b : ℝ} (hab : a ≤ b) {x y : ℝ} (hy : y ∈ Set.Icc a b) :
    edist x (intervalProj a b x) ≤ edist x y := by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (norm_sub_intervalProj_le hab hy)

/-- Pushforward decomposition: pushing `ρ` forward along `intervalProj a b` restricts `ρ` to
`[a, b]` and concentrates the left and right tails onto `δ_a` and `δ_b`. -/
theorem map_intervalProj_eq (ρ : Measure ℝ) {a b : ℝ} (hab : a ≤ b) :
    ρ.map (intervalProj a b) =
      ρ.restrict (Set.Icc a b) + ρ (Set.Iio a) • Measure.dirac a +
        ρ (Set.Ioi b) • Measure.dirac b := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_intervalProj a b) hs, add_apply, add_apply,
    Measure.restrict_apply hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  rw [← measure_inter_add_sdiff ((intervalProj a b) ⁻¹' s)
    (measurableSet_Icc (a := a) (b := b))]
  have h1 : (intervalProj a b) ⁻¹' s ∩ Set.Icc a b = s ∩ Set.Icc a b := by
    ext x
    simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨hx, hI⟩ ↦ ⟨by rwa [intervalProj_eq_self hI] at hx, hI⟩,
      fun ⟨hx, hI⟩ ↦ ⟨by rwa [intervalProj_eq_self hI], hI⟩⟩
  rw [h1, add_assoc]
  congr 1
  rw [← measure_inter_add_sdiff ((intervalProj a b) ⁻¹' s \ Set.Icc a b)
    (measurableSet_Iio (a := a))]
  have h2 : ((intervalProj a b) ⁻¹' s \ Set.Icc a b) ∩ Set.Iio a =
      if a ∈ s then Set.Iio a else ∅ := by
    by_cases ha : a ∈ s <;> ext x <;> simp only [ha, ↓reduceIte]
    · simp only [mem_inter_iff, mem_sdiff, mem_preimage, mem_Icc, not_and, not_le, mem_Iio]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, fun hax ↦ absurd hax (not_le_of_gt h)⟩, h⟩⟩
      rw [intervalProj_eq_left h.le]; exact ha
    · simp only [mem_empty_iff_false, iff_false, mem_inter_iff, mem_sdiff, mem_preimage,
        mem_Iio, not_and]
      rintro ⟨hx, -⟩ hxa
      rw [intervalProj_eq_left hxa.le] at hx; exact ha hx
  have h3 : ((intervalProj a b) ⁻¹' s \ Set.Icc a b) \ Set.Iio a =
      if b ∈ s then Set.Ioi b else ∅ := by
    by_cases hb : b ∈ s <;> ext x <;> simp only [hb, ↓reduceIte]
    · simp only [mem_sdiff, mem_preimage, mem_Icc, not_and, not_le, mem_Iio, mem_Ioi]
      refine ⟨fun ⟨⟨_, hnot⟩, hxa⟩ ↦ hnot (not_lt.mp hxa), fun hbx ↦ ⟨⟨?_, fun _ ↦ hbx⟩,
        not_lt.mpr (hab.trans hbx.le)⟩⟩
      rw [intervalProj_eq_right hab hbx.le]; exact hb
    · simp only [mem_empty_iff_false, iff_false]
      rintro ⟨⟨hx, hnot⟩, hxa⟩
      simp only [mem_preimage, mem_Icc, not_and, not_le, mem_Iio] at hx hnot hxa
      have hbx : b < x := hnot (not_lt.mp hxa)
      rw [intervalProj_eq_right hab hbx.le] at hx; exact hb hx
  rw [h2, h3]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [ha, hb]

private lemma integrableOn_of_isFiniteMeasure_withDensity_ofReal {p : ℝ → ℝ}
    (hp_meas : AEStronglyMeasurable p volume) (hp_nn : ∀ x, 0 ≤ p x)
    (hfin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x))) (s : Set ℝ) :
    IntegrableOn p s volume := by
  refine ⟨hp_meas.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    ∫⁻ x in s, ‖p x‖ₑ ∂volume = ∫⁻ x in s, ENNReal.ofReal (p x) ∂volume :=
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hp_nn x)
    _ ≤ ∫⁻ x, ENNReal.ofReal (p x) ∂volume := setLIntegral_le_lintegral _ _
    _ < ⊤ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
      exact hfin.measure_univ_lt_top

/-- Density formula `(volume.withDensity (ENNReal.ofReal ∘ p)) s = ENNReal.ofReal (∫ x in s, p x)`
for `0 ≤ p` and finite total mass. -/
theorem measure_withDensity_ofReal_eq {p : ℝ → ℝ} (hp_meas : AEStronglyMeasurable p volume)
    (hp_nn : ∀ x, 0 ≤ p x)
    (hfin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)))
    {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) s =
      ENNReal.ofReal (∫ x in s, p x ∂volume) := by
  rw [withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrableOn_of_isFiniteMeasure_withDensity_ofReal hp_meas hp_nn hfin s)
    (ae_of_all _ hp_nn)).symm

/-- Pushforward decomposition specialized to a prior with Lebesgue density `p ≥ 0`, expressing
the left and right endpoint masses as `∫_{-∞}^a p(z) dz` and `∫_b^∞ p(z) dz`. -/
theorem map_intervalProj_eq_of_withDensity {p : ℝ → ℝ} (hp_meas : AEStronglyMeasurable p volume)
    (hp_nn : ∀ x, 0 ≤ p x) {ρ : Measure ℝ}
    (hρ : ρ = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) [IsFiniteMeasure ρ]
    {a b : ℝ} (hab : a ≤ b) :
    ρ.map (intervalProj a b) =
      ρ.restrict (Set.Icc a b) +
        ENNReal.ofReal (∫ x in Set.Iio a, p x ∂volume) • Measure.dirac a +
        ENNReal.ofReal (∫ x in Set.Ioi b, p x ∂volume) • Measure.dirac b := by
  have hfin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := hρ ▸ ‹_›
  rw [map_intervalProj_eq ρ hab, hρ,
    measure_withDensity_ofReal_eq hp_meas hp_nn hfin measurableSet_Iio,
    measure_withDensity_ofReal_eq hp_meas hp_nn hfin measurableSet_Ioi]

/-- For any probability measure `ρ` on `ℝ` and `a ≤ b`, `intervalProj a b` is a constrained
Monge minimizer and `ρ.map (intervalProj a b)` is a constrained Kantorovich minimizer for both
`edist ^ 2` and `(x - y)^2 / 2` under `∫ indicatorOutside a b dμ = 0`. -/
theorem prop_indicator_single_constraint {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {a b : ℝ}
    (hab : a ≤ b) :
    IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
        ρ (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0) (intervalProj a b) ∧
      IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
        ρ (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0) (ρ.map (intervalProj a b)) ∧
      IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
        ρ (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0) (intervalProj a b) ∧
      IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
        ρ (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0) (ρ.map (intervalProj a b)) := by
  have hind : (fun _ : Fin 1 ↦ indicatorOutside a b) =
      fun _ : Fin 1 ↦ setIndicatorOutside (Set.Icc a b) := by
    ext _ s; exact congrFun (indicatorOutside_eq_setIndicatorOutside a b) s
  rw [hind]
  have h1 := constrainedMinimizers_of_metricProjection (ρ := ρ) measurableSet_Icc
    (measurable_intervalProj a b).aemeasurable (intervalProj_mem_Icc hab)
    (fun _ _ hy ↦ norm_sub_intervalProj_le hab hy)
  have h2 := constrainedMinimizers_half_sq_of_metricProjection (ρ := ρ) measurableSet_Icc
    (measurable_intervalProj a b).aemeasurable (intervalProj_mem_Icc hab)
    (fun _ _ hy ↦ norm_sub_intervalProj_le hab hy)
  refine ⟨h1.1, h1.2, ?_, ?_⟩
  · simpa [Real.norm_eq_abs, sq_abs] using h2.1
  · simpa [Real.norm_eq_abs, sq_abs] using h2.2

/-- Explicit target-measure formula: `ρ|_{[a, b]} + ρ((-∞, a)) δ_a + ρ((b, ∞)) δ_b` is a
constrained Kantorovich minimizer for `(x - y)^2 / 2` under the support constraint `[a, b]`. -/
theorem prop_indicator_single_constraint_measure {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {a b : ℝ} (hab : a ≤ b) :
    IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
      ρ (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0)
      (ρ.restrict (Set.Icc a b) + ρ (Set.Iio a) • Measure.dirac a +
        ρ (Set.Ioi b) • Measure.dirac b) := by
  rw [← map_intervalProj_eq ρ hab]
  exact (prop_indicator_single_constraint hab).2.2.2

/-- `ρ`-a.e. uniqueness of the optimal Monge map `intervalProj a b` under finite optimal cost. -/
theorem intervalProj_ae_eq_of_isConstrainedMongeMinimizer {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {a b : ℝ} (hab : a ≤ b)
    (hfin : TauCeti.transportMapCost
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ (intervalProj a b) ≠ ⊤)
    {T : ℝ → ℝ}
    (hT : IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      ρ (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0) T) :
    T =ᵐ[ρ] intervalProj a b := by
  have hind : (fun _ : Fin 1 ↦ indicatorOutside a b) =
      fun _ : Fin 1 ↦ setIndicatorOutside (Set.Icc a b) := by
    ext _ s; exact congrFun (indicatorOutside_eq_setIndicatorOutside a b) s
  have hopt := prop_indicator_single_constraint (ρ := ρ) hab
  rw [hind] at hT hopt
  refine constrainedMonge_ae_eq_of_metricProjection measurableSet_Icc
    (fun _ _ hy heq ↦ eq_intervalProj_of_sq_sub_eq hab hy ?_)
    (fun _ _ hy ↦ norm_sub_intervalProj_le hab hy) hfin hT.aemeasurable hT.feasible
    (hT.cost_le (intervalProj a b) (measurable_intervalProj a b).aemeasurable hopt.1.feasible)
  have heq' := congrArg (· ^ 2) heq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at heq'
  exact heq'

/-- Measure-level uniqueness of the optimal Kantorovich target `ρ.map (intervalProj a b)` under
finite optimal cost. -/
theorem eq_map_intervalProj_of_isConstrainedKantorovichMinimizer {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {a b : ℝ} (hab : a ≤ b)
    (hfin : TauCeti.transportMapCost
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ (intervalProj a b) ≠ ⊤)
    {μ : Measure ℝ}
    (hμ : IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      ρ (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0) μ) :
    μ = ρ.map (intervalProj a b) := by
  have hind : (fun _ : Fin 1 ↦ indicatorOutside a b) =
      fun _ : Fin 1 ↦ setIndicatorOutside (Set.Icc a b) := by
    ext _ s; exact congrFun (indicatorOutside_eq_setIndicatorOutside a b) s
  rw [hind] at hμ
  refine constrainedKantorovich_eq_of_metricProjection measurableSet_Icc
    (measurable_intervalProj a b).aemeasurable (intervalProj_mem_Icc hab)
    (fun _ _ hy heq ↦ eq_intervalProj_of_sq_sub_eq hab hy ?_)
    (fun _ _ hy ↦ norm_sub_intervalProj_le hab hy) hfin hμ
  have heq' := congrArg (· ^ 2) heq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at heq'
  exact heq'

/-! ### 2b. KL indicator solution (Section 3.1, eq. (7)) -/

/-- Normalized restriction of `ρ` to `[a, b]`: `(ρ [a, b])⁻¹ • ρ|_{[a, b]}`. -/
def klIndicatorMeasure (ρ : Measure ℝ) (a b : ℝ) : Measure ℝ :=
  (ρ (Set.Icc a b))⁻¹ • ρ.restrict (Set.Icc a b)

/-- Defining identity for `klIndicatorMeasure`. -/
theorem klIndicatorMeasure_def (ρ : Measure ℝ) (a b : ℝ) :
    klIndicatorMeasure ρ a b = (ρ (Set.Icc a b))⁻¹ • ρ.restrict (Set.Icc a b) := by
  rfl

/-- `klIndicatorMeasure ρ a b` is a probability measure whenever `0 < ρ [a, b] < ⊤`. -/
theorem isProbabilityMeasure_klIndicatorMeasure {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {a b : ℝ} (hpos : 0 < ρ (Set.Icc a b)) :
    IsProbabilityMeasure (klIndicatorMeasure ρ a b) := by
  refine ⟨?_⟩
  rw [klIndicatorMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top ρ (Set.Icc a b))

/-- `klIndicatorMeasure ρ a b` satisfies the `indicatorOutside a b` expectation constraint. -/
theorem expectationConstrained_klIndicatorMeasure {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {a b : ℝ} (hpos : 0 < ρ (Set.Icc a b)) :
    ExpectationConstrained (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0)
      (klIndicatorMeasure ρ a b) := by
  have hind : (fun _ : Fin 1 ↦ indicatorOutside a b) =
      fun _ : Fin 1 ↦ setIndicatorOutside (Set.Icc a b) := by
    ext _ s; exact congrFun (indicatorOutside_eq_setIndicatorOutside a b) s
  rw [hind, expectationConstrained_setIndicatorOutside_iff]
  refine ⟨isProbabilityMeasure_klIndicatorMeasure hpos, ?_⟩
  rw [klIndicatorMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, mul_zero]

private lemma klIndicatorMeasure_eq_withDensity {ρ : Measure ℝ} {a b : ℝ}
    (hpos : 0 < ρ (Set.Icc a b)) :
    klIndicatorMeasure ρ a b =
      ρ.withDensity ((Set.Icc a b).indicator fun _ ↦ (ρ (Set.Icc a b))⁻¹) := by
  rw [klIndicatorMeasure_def, ← withDensity_indicator_one measurableSet_Icc,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hpos.ne')]
  congr 1
  ext x
  by_cases hx : x ∈ Set.Icc a b <;> simp [hx]

/-- Exact KL divergence and Pythagorean identity for feasible measures relative to
`klIndicatorMeasure ρ a b`. -/
theorem klDiv_eq_add_klIndicatorMeasure {ρ ν : Measure ℝ} [IsProbabilityMeasure ρ]
    {a b : ℝ} (hpos : 0 < ρ (Set.Icc a b))
    (hν : ExpectationConstrained (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0) ν) :
    klDiv ν ρ = klDiv ν (klIndicatorMeasure ρ a b) + klDiv (klIndicatorMeasure ρ a b) ρ ∧
      klDiv (klIndicatorMeasure ρ a b) ρ =
        ENNReal.ofReal (Real.log ((ρ (Set.Icc a b))⁻¹).toReal) := by
  set S : Set ℝ := Set.Icc a b
  set c : ℝ≥0∞ := (ρ S)⁻¹
  set μ : Measure ℝ := klIndicatorMeasure ρ a b
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_klIndicatorMeasure hpos
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top ρ S)
  have hctop : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hpos.ne'
  have hc_real0 : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hc0, hctop⟩
  have hμ_wd : μ = ρ.withDensity (S.indicator fun _ ↦ c) :=
    klIndicatorMeasure_eq_withDensity hpos
  have hμ_ac : μ ≪ ρ := by rw [hμ_wd]; exact withDensity_absolutelyContinuous ρ _
  have hμ_rn_ρ : μ.rnDeriv ρ =ᵐ[ρ] S.indicator fun _ ↦ c := by
    rw [hμ_wd]
    exact Measure.rnDeriv_withDensity ρ (measurable_const.indicator measurableSet_Icc)
  have hμ_null : μ Sᶜ = 0 := by
    rw [show μ = c • ρ.restrict S from rfl, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, mul_zero]
  have hμ_mem : ∀ᵐ x ∂μ, x ∈ S := by rw [ae_iff]; exact hμ_null
  have hllr_μ : llr μ ρ =ᵐ[μ] fun _ ↦ Real.log c.toReal := by
    filter_upwards [hμ_ac.ae_le hμ_rn_ρ, hμ_mem] with x hx hxS
    rw [llr, hx, indicator_of_mem hxS]
  have hμ_int : Integrable (llr μ ρ) μ := (integrable_const _).congr hllr_μ.symm
  have hμ_kl : klDiv μ ρ = ENNReal.ofReal (Real.log c.toReal) := by
    rw [klDiv_of_ac_of_integrable hμ_ac hμ_int, integral_congr_ae hllr_μ, integral_const,
      probReal_univ, smul_eq_mul, one_mul, probReal_univ, add_sub_cancel_right]
  refine ⟨?_, hμ_kl⟩
  have hν_prob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hν_null : ν Sᶜ = 0 := by
    have hind : (fun _ : Fin 1 ↦ indicatorOutside a b) =
        fun _ : Fin 1 ↦ setIndicatorOutside S := by
      ext _ s; exact congrFun (indicatorOutside_eq_setIndicatorOutside a b) s
    rw [hind] at hν
    exact (expectationConstrained_setIndicatorOutside_iff.mp hν).2
  have hν_mem : ∀ᵐ x ∂ν, x ∈ S := by rw [ae_iff]; exact hν_null
  by_cases hν_fin : klDiv ν ρ = ⊤
  · rw [hν_fin]
    by_cases hν_ac_μ : ν ≪ μ
    · by_cases hν_int_μ : Integrable (llr ν μ) ν
      · exfalso
        have hν_ac_ρ : ν ≪ ρ := hν_ac_μ.trans hμ_ac
        have hmul : ν.rnDeriv μ * μ.rnDeriv ρ =ᵐ[ρ] ν.rnDeriv ρ :=
          Measure.rnDeriv_mul_rnDeriv hν_ac_μ
        have hllr_eq : llr ν ρ =ᵐ[ν] fun x ↦ llr ν μ x + Real.log c.toReal := by
          filter_upwards [hν_ac_ρ.ae_le hmul, hν_ac_ρ.ae_le hμ_rn_ρ, hν_mem,
            Measure.rnDeriv_pos hν_ac_μ, hν_ac_μ.ae_le (Measure.rnDeriv_lt_top ν μ)]
            with x hmx hrx hxS hpos_x hlt_x
          rw [llr, ← hmx, Pi.mul_apply, hrx, indicator_of_mem hxS, ENNReal.toReal_mul,
            Real.log_mul (ENNReal.toReal_ne_zero.mpr ⟨hpos_x.ne', hlt_x.ne⟩) hc_real0, llr]
        exact absurd hν_fin
          (klDiv_ne_top hν_ac_ρ ((hν_int_μ.add (integrable_const _)).congr hllr_eq.symm))
      · simp [klDiv_of_not_integrable hν_int_μ]
    · simp [klDiv_of_not_ac hν_ac_μ]
  have hν_ac : ν ≪ ρ := (klDiv_ne_top_iff.mp hν_fin).1
  have hν_int : Integrable (llr ν ρ) ν := (klDiv_ne_top_iff.mp hν_fin).2
  have hν_ac_μ : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun t ht hμt ↦ ?_
    have hμt' : c * ρ (t ∩ S) = 0 := by
      simpa [μ, show μ = c • ρ.restrict S from rfl, Measure.restrict_apply ht] using hμt
    have hρtS : ρ (t ∩ S) = 0 := (mul_eq_zero.mp hμt').resolve_left hc0
    rw [← inter_union_compl t S]
    exact measure_union_null (hν_ac hρtS) (measure_mono_null inter_subset_right hν_null)
  have hmul : ν.rnDeriv μ * μ.rnDeriv ρ =ᵐ[ρ] ν.rnDeriv ρ :=
    Measure.rnDeriv_mul_rnDeriv hν_ac_μ
  have hllr_eq : llr ν μ =ᵐ[ν] fun x ↦ llr ν ρ x - Real.log c.toReal := by
    filter_upwards [hν_ac.ae_le hmul, hν_ac.ae_le hμ_rn_ρ, hν_mem,
      Measure.rnDeriv_pos hν_ac_μ, hν_ac_μ.ae_le (Measure.rnDeriv_lt_top ν μ)]
      with x hmx hrx hxS hpos_x hlt_x
    have hsum : llr ν ρ x = llr ν μ x + Real.log c.toReal := by
      rw [llr, ← hmx, Pi.mul_apply, hrx, indicator_of_mem hxS, ENNReal.toReal_mul,
        Real.log_mul (ENNReal.toReal_ne_zero.mpr ⟨hpos_x.ne', hlt_x.ne⟩) hc_real0, llr]
    linarith
  have hν_int_μ : Integrable (llr ν μ) ν := (hν_int.sub (integrable_const _)).congr hllr_eq.symm
  have hnonneg_μ : 0 ≤ ∫ x, llr ν μ x ∂ν := by
    simpa [probReal_univ] using integral_llr_add_sub_measure_univ_nonneg hν_ac_μ hν_int_μ
  have hc_nonneg : 0 ≤ Real.log c.toReal := by
    apply Real.log_nonneg
    have hle1 : ρ S ≤ 1 := (measure_mono (subset_univ S)).trans_eq measure_univ
    simpa using ENNReal.toReal_mono hctop (ENNReal.one_le_inv.mpr hle1)
  have hint_eq : ∫ x, llr ν μ x ∂ν = (∫ x, llr ν ρ x ∂ν) - Real.log c.toReal := by
    rw [integral_congr_ae hllr_eq, integral_sub hν_int (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  rw [klDiv_of_ac_of_integrable hν_ac hν_int, klDiv_of_ac_of_integrable hν_ac_μ hν_int_μ, hμ_kl]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [← ENNReal.ofReal_add hnonneg_μ hc_nonneg, hint_eq, sub_add_cancel]

/-- When `ρ [a, b] > 0`, the normalized restriction
`klIndicatorMeasure ρ a b = (ρ [a, b])⁻¹ • ρ|_{[a, b]}` minimizes `klDiv · ρ` among all
probability measures supported on `[a, b]`. -/
theorem isKlMinimizer_klIndicatorMeasure {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {a b : ℝ} (hpos : 0 < ρ (Set.Icc a b)) :
    IsKlMinimizer ρ (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0)
      (klIndicatorMeasure ρ a b) := by
  refine ⟨expectationConstrained_klIndicatorMeasure hpos, fun ν hν ↦ ?_⟩
  rw [(klDiv_eq_add_klIndicatorMeasure hpos hν).1]
  exact le_add_self

/-- Uniqueness of the KL indicator minimizer `klIndicatorMeasure ρ a b`. -/
theorem eq_klIndicatorMeasure_of_isKlMinimizer {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {a b : ℝ} (hpos : 0 < ρ (Set.Icc a b)) {ν : Measure ℝ}
    (hν : IsKlMinimizer ρ (fun _ : Fin 1 ↦ indicatorOutside a b) (fun _ ↦ 0) ν) :
    ν = klIndicatorMeasure ρ a b := by
  have hmin := isKlMinimizer_klIndicatorMeasure hpos
  have hpyth := klDiv_eq_add_klIndicatorMeasure hpos hν.feasible
  have hμprob : IsProbabilityMeasure (klIndicatorMeasure ρ a b) :=
    isProbabilityMeasure_klIndicatorMeasure hpos
  have hνprob : IsProbabilityMeasure ν := hν.feasible.isProbabilityMeasure
  have hfin : klDiv (klIndicatorMeasure ρ a b) ρ ≠ ⊤ := by
    rw [hpyth.2]; exact ENNReal.ofReal_ne_top
  have hle : klDiv ν (klIndicatorMeasure ρ a b) + klDiv (klIndicatorMeasure ρ a b) ρ ≤
      0 + klDiv (klIndicatorMeasure ρ a b) ρ := by
    rw [zero_add, ← hpyth.1]
    exact hν.kl_le (klIndicatorMeasure ρ a b) hmin.feasible
  have hzero : klDiv ν (klIndicatorMeasure ρ a b) = 0 :=
    le_antisymm ((WithTop.add_le_add_iff_right hfin).mp hle) bot_le
  exact klDiv_eq_zero_iff.mp hzero

/-- When `ρ` has Lebesgue density `p ≥ 0` assigning positive integral `∫ z in [a, b], p z > 0`,
`klIndicatorMeasure ρ a b` has Lebesgue density `(p y / ∫ z in [a, b], p z) * 1_{[a, b]}(y)`. -/
theorem klIndicatorMeasure_eq_withDensity_normalized {p : ℝ → ℝ}
    (hp_meas : AEStronglyMeasurable p volume) (hp_nn : ∀ x, 0 ≤ p x) {ρ : Measure ℝ}
    (hρ : ρ = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) [IsFiniteMeasure ρ]
    {a b : ℝ} (hpos : 0 < ∫ x in Set.Icc a b, p x ∂volume) :
    klIndicatorMeasure ρ a b = volume.withDensity fun y ↦
      ENNReal.ofReal (if y ∈ Set.Icc a b then p y / ∫ x in Set.Icc a b, p x ∂volume else 0) := by
  have hfin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := hρ ▸ ‹_›
  have hmass : ρ (Set.Icc a b) = ENNReal.ofReal (∫ x in Set.Icc a b, p x ∂volume) := by
    rw [hρ]; exact measure_withDensity_ofReal_eq hp_meas hp_nn hfin measurableSet_Icc
  have hρpos : 0 < ρ (Set.Icc a b) := hmass ▸ ENNReal.ofReal_pos.mpr hpos
  rw [klIndicatorMeasure_eq_withDensity hρpos, hmass, ← ENNReal.ofReal_inv_of_pos hpos, hρ,
    ← withDensity_mul₀ hp_meas.aemeasurable.ennreal_ofReal
      (measurable_const.indicator measurableSet_Icc).aemeasurable]
  congr 1
  ext y
  by_cases hy : y ∈ Set.Icc a b
  · simp [hy, ← ENNReal.ofReal_mul (hp_nn y), div_eq_mul_inv]
  · simp [hy]

end Indicator1D

/-! ### 3. Section 4: Smoothing inequality constraints (`ineq:bound_f_mu`) -/

section SmoothingInequalities

/-- Smoothness inequality constraints (`L²` density bound `M_delta` and inverse-density bound
`M_0` on `D`) for a finite target measure `μ ≪ ν` on `(X, ν)`. -/
structure SmoothDensityConstraints {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (D : Set X) (M_delta M_0 : ℝ) (μ : Measure X) : Prop where
  /-- Target measure is absolutely continuous with respect to `ν`. -/
  ac : μ ≪ ν
  /-- Target measure has finite total mass. -/
  isFiniteMeasure : IsFiniteMeasure μ
  /-- Squared Radon–Nikodym density is integrable against `ν`. -/
  sq_integrable : Integrable (fun y ↦ (μ.rnDeriv ν y).toReal ^ 2) ν
  /-- Global `L^2` bound `∫ p_μ^2 dν ≤ M_delta`. -/
  sq_integral_le : ∫ y, (μ.rnDeriv ν y).toReal ^ 2 ∂ν ≤ M_delta
  /-- Positivity of the Radon–Nikodym density `ν`-a.e. on `D`. -/
  rnDeriv_pos_ae : ∀ᵐ y ∂(ν.restrict D), 0 < μ.rnDeriv ν y
  /-- Finiteness of the Radon–Nikodym density `ν`-a.e. on `D`. -/
  rnDeriv_lt_top_ae : ∀ᵐ y ∂(ν.restrict D), μ.rnDeriv ν y < ⊤
  /-- Integrability of the inverse density on `D`. -/
  inv_integrableOn : IntegrableOn (fun y ↦ ((μ.rnDeriv ν y).toReal)⁻¹) D ν
  /-- Inverse-density integral bound `∫_D p_μ⁻¹ dν ≤ M_0`. -/
  inv_integral_le : ∫ y in D, ((μ.rnDeriv ν y).toReal)⁻¹ ∂ν ≤ M_0

/-- Characterization of `SmoothDensityConstraints` by its defining conditions. -/
theorem smoothDensityConstraints_iff {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {D : Set X} {M_delta M_0 : ℝ} {μ : Measure X} :
    SmoothDensityConstraints ν D M_delta M_0 μ ↔
      μ ≪ ν ∧ IsFiniteMeasure μ ∧
        Integrable (fun y ↦ (μ.rnDeriv ν y).toReal ^ 2) ν ∧
        ∫ y, (μ.rnDeriv ν y).toReal ^ 2 ∂ν ≤ M_delta ∧
        (∀ᵐ y ∂(ν.restrict D), 0 < μ.rnDeriv ν y) ∧
        (∀ᵐ y ∂(ν.restrict D), μ.rnDeriv ν y < ⊤) ∧
        IntegrableOn (fun y ↦ ((μ.rnDeriv ν y).toReal)⁻¹) D ν ∧
        ∫ y in D, ((μ.rnDeriv ν y).toReal)⁻¹ ∂ν ≤ M_0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Anti-accumulation bound: under the `L²` density bound `M_delta`, for any set `A` with
`ν A < ⊤`, `(μ.real A)^2 ≤ M_delta * ν.real A`. -/
theorem measure_sq_le_mul_of_l2_density_le {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [SigmaFinite ν] [IsFiniteMeasure μ] {M_delta : ℝ}
    (hμν : μ ≪ ν) (hsq_int : Integrable (fun y ↦ (μ.rnDeriv ν y).toReal ^ 2) ν)
    (hsq_le : ∫ y, (μ.rnDeriv ν y).toReal ^ 2 ∂ν ≤ M_delta)
    {A : Set X} (hνA : ν A < ⊤) :
    (μ.real A) ^ 2 ≤ M_delta * ν.real A := by
  let νA : Measure X := ν.restrict A
  let _ : IsFiniteMeasure νA := ⟨by simpa [νA] using hνA⟩
  let p : X → ℝ := fun y ↦ (μ.rnDeriv ν y).toReal
  have hp_int : Integrable p νA := Measure.integrable_toReal_rnDeriv.integrableOn
  have hp2_int : Integrable (fun y ↦ p y ^ 2) νA := hsq_int.integrableOn
  have hp_val : ∫ y, p y ∂νA = μ.real A := Measure.setIntegral_toReal_rnDeriv hμν A
  have hp2_le : ∫ y, p y ^ 2 ∂νA ≤ M_delta :=
    (setIntegral_le_integral hsq_int (ae_of_all _ fun y ↦ sq_nonneg (p y))).trans hsq_le
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ν.real A - 2 * t * μ.real A + M_delta := by
    intro t
    have hnonneg : 0 ≤ ∫ y, (t - p y) ^ 2 ∂νA := integral_nonneg fun y ↦ sq_nonneg _
    have hexpand : (fun y ↦ (t - p y) ^ 2) = fun y ↦ (t ^ 2 - 2 * t * p y) + p y ^ 2 := by
      ext y; ring
    have hint1 : Integrable (fun _ : X ↦ t ^ 2) νA := integrable_const _
    have hint2 : Integrable (fun y ↦ 2 * t * p y) νA := hp_int.const_mul (2 * t)
    have hint12 : Integrable (fun y ↦ t ^ 2 - 2 * t * p y) νA := hint1.sub hint2
    rw [hexpand, integral_add hint12 hp2_int, integral_sub hint1 hint2,
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul, integral_const_mul, hp_val]
      at hnonneg
    linarith
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := ν) (s := A)) with h0 | hpos
  · have hν0 : ν A = 0 := (measureReal_eq_zero_iff hνA.ne).mp h0.symm
    have hμ0 : μ.real A = 0 := (measureReal_eq_zero_iff (measure_ne_top μ A)).mpr (hμν hν0)
    rw [← h0, hμ0]
    norm_num
  · have hq := hquad (μ.real A / ν.real A)
    have hmul : (μ.real A / ν.real A) ^ 2 * ν.real A - 2 * (μ.real A / ν.real A) * μ.real A =
        -((μ.real A) ^ 2 / ν.real A) := by
      field_simp [hpos.ne']; ring
    rw [hmul] at hq
    exact (div_le_iff₀ hpos).mp (by linarith)

/-- `SmoothDensityConstraints` implies `(μ.real A)^2 ≤ M_delta * ν.real A`. -/
theorem SmoothDensityConstraints.measure_sq_le_mul {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [SigmaFinite ν] {D : Set X} {M_delta M_0 : ℝ}
    (h : SmoothDensityConstraints ν D M_delta M_0 μ) {A : Set X} (hνA : ν A < ⊤) :
    (μ.real A) ^ 2 ≤ M_delta * ν.real A := by
  have _ : IsFiniteMeasure μ := h.isFiniteMeasure
  exact measure_sq_le_mul_of_l2_density_le h.ac h.sq_integrable h.sq_integral_le hνA

/-- Any finite measure with square-integrable Radon–Nikodym density with respect to an atomless
`σ`-finite measure `ν` is itself atomless (`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_l2_density_le {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [SigmaFinite ν] [NullSingletonClass ν] [IsFiniteMeasure μ]
    (hμν : μ ≪ ν) (hsq_int : Integrable (fun y ↦ (μ.rnDeriv ν y).toReal ^ 2) ν) :
    NullSingletonClass μ := by
  refine ⟨fun x ↦ ?_⟩
  have hνx : ν {x} = 0 := measure_singleton x
  have hbd := measure_sq_le_mul_of_l2_density_le hμν hsq_int le_rfl (A := {x}) (by simp [hνx])
  have hνr : ν.real {x} = 0 := by simp [Measure.real, hνx]
  rw [hνr, mul_zero] at hbd
  have hμr : μ.real {x} = 0 := by nlinarith [sq_nonneg (μ.real {x})]
  exact (measureReal_eq_zero_iff (measure_ne_top μ {x})).mp hμr

/-- `SmoothDensityConstraints` relative to an atomless `σ`-finite reference measure implies
`NullSingletonClass μ`. -/
theorem SmoothDensityConstraints.nullSingletonClass {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [SigmaFinite ν] [NullSingletonClass ν] {D : Set X} {M_delta M_0 : ℝ}
    (h : SmoothDensityConstraints ν D M_delta M_0 μ) :
    NullSingletonClass μ := by
  have _ : IsFiniteMeasure μ := h.isFiniteMeasure
  exact nullSingletonClass_of_l2_density_le h.ac h.sq_integrable

/-- Specialization to Lebesgue measure `volume` on `ℝ`: the `L²` smoothing bound forbids
Dirac atoms (`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_smoothDensityConstraints_volume {μ : Measure ℝ}
    {D : Set ℝ} {M_delta M_0 : ℝ} (h : SmoothDensityConstraints volume D M_delta M_0 μ) :
    NullSingletonClass μ :=
  h.nullSingletonClass

/-- No-gap lower bound: under the inverse-density bound `M_0` on `D`, for any `A ⊆ D` with
`ν A < ⊤`, `(ν.real A)^2 ≤ M_0 * μ.real A`. -/
theorem measure_le_mul_of_inv_density_le {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [SigmaFinite ν] [IsFiniteMeasure μ] {D : Set X} {M_0 : ℝ}
    (hμν : μ ≪ ν)
    (hpos : ∀ᵐ y ∂(ν.restrict D), 0 < μ.rnDeriv ν y)
    (hlt : ∀ᵐ y ∂(ν.restrict D), μ.rnDeriv ν y < ⊤)
    (hinv_int : IntegrableOn (fun y ↦ ((μ.rnDeriv ν y).toReal)⁻¹) D ν)
    (hinv_le : ∫ y in D, ((μ.rnDeriv ν y).toReal)⁻¹ ∂ν ≤ M_0)
    {A : Set X} (hAD : A ⊆ D) (hνA : ν A < ⊤) :
    (ν.real A) ^ 2 ≤ M_0 * μ.real A := by
  let νA : Measure X := ν.restrict A
  let _ : IsFiniteMeasure νA := ⟨by simpa [νA] using hνA⟩
  let p : X → ℝ := fun y ↦ (μ.rnDeriv ν y).toReal
  have hp_int : Integrable p νA := Measure.integrable_toReal_rnDeriv.integrableOn
  have hinv_intA : Integrable (fun y ↦ (p y)⁻¹) νA := hinv_int.mono_set hAD
  have hp_val : ∫ y, p y ∂νA = μ.real A := Measure.setIntegral_toReal_rnDeriv hμν A
  have hinv_leA : ∫ y, (p y)⁻¹ ∂νA ≤ M_0 :=
    (setIntegral_mono_set hinv_int (ae_of_all _ fun y ↦ inv_nonneg.mpr ENNReal.toReal_nonneg)
      (Filter.Eventually.of_forall hAD)).trans hinv_le
  have hres : νA ≤ ν.restrict D := Measure.restrict_mono_set ν hAD
  have hp_posA : ∀ᵐ y ∂νA, 0 < p y := by
    filter_upwards [ae_mono hres hpos, ae_mono hres hlt] with y hy0 hy_top
    exact ENNReal.toReal_pos hy0.ne' hy_top.ne
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * μ.real A - 2 * t * ν.real A + M_0 := by
    intro t
    have hnonneg_ae : (0 : X → ℝ) ≤ᵐ[νA] fun y ↦ t ^ 2 * p y - 2 * t + (p y)⁻¹ := by
      filter_upwards [hp_posA] with y hy
      have hs : (Real.sqrt (p y)) ^ 2 = p y := Real.sq_sqrt hy.le
      have hs0 : Real.sqrt (p y) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
      have hid : (t * Real.sqrt (p y) - (Real.sqrt (p y))⁻¹) ^ 2 =
          t ^ 2 * p y - 2 * t + (p y)⁻¹ := by
        calc
          (t * Real.sqrt (p y) - (Real.sqrt (p y))⁻¹) ^ 2
              = t ^ 2 * (Real.sqrt (p y)) ^ 2 -
                  2 * t * (Real.sqrt (p y) * (Real.sqrt (p y))⁻¹) +
                  ((Real.sqrt (p y)) ^ 2)⁻¹ := by ring
          _ = t ^ 2 * p y - 2 * t + (p y)⁻¹ := by rw [hs, mul_inv_cancel₀ hs0, mul_one]
      rw [← hid]
      exact sq_nonneg _
    have hint1 : Integrable (fun y ↦ t ^ 2 * p y) νA := hp_int.const_mul (t ^ 2)
    have hint2 : Integrable (fun _ : X ↦ 2 * t) νA := integrable_const _
    have hint12 : Integrable (fun y ↦ t ^ 2 * p y - 2 * t) νA := hint1.sub hint2
    have h0 : 0 ≤ ∫ y, ((t ^ 2 * p y - 2 * t) + (p y)⁻¹) ∂νA :=
      integral_nonneg_of_ae hnonneg_ae
    rw [integral_add hint12 hinv_intA, integral_sub hint1 hint2,
      integral_const_mul, hp_val, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul] at h0
    linarith
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with h0 | hpos_μ
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := ν) (s := A)) with hν0 | hpos_ν
    · rw [← h0, ← hν0]; norm_num
    · exfalso
      have hq := hquad ((M_0 + 1) / (2 * ν.real A))
      have hmul : 2 * ((M_0 + 1) / (2 * ν.real A)) * ν.real A = M_0 + 1 := by
        field_simp [hpos_ν.ne']
      rw [← h0, mul_zero, zero_sub, hmul] at hq
      linarith
  · have hq := hquad (ν.real A / μ.real A)
    have hmul : (ν.real A / μ.real A) ^ 2 * μ.real A - 2 * (ν.real A / μ.real A) * ν.real A =
        -((ν.real A) ^ 2 / μ.real A) := by
      field_simp [hpos_μ.ne']; ring
    rw [hmul] at hq
    exact (div_le_iff₀ hpos_μ).mp (by linarith)

/-- `SmoothDensityConstraints` implies `(ν.real A)^2 ≤ M_0 * μ.real A` for `A ⊆ D` with
`ν A < ⊤`. -/
theorem SmoothDensityConstraints.measure_le_mul_inv {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [SigmaFinite ν] {D : Set X} {M_delta M_0 : ℝ}
    (h : SmoothDensityConstraints ν D M_delta M_0 μ)
    {A : Set X} (hAD : A ⊆ D) (hνA : ν A < ⊤) :
    (ν.real A) ^ 2 ≤ M_0 * μ.real A := by
  have _ : IsFiniteMeasure μ := h.isFiniteMeasure
  exact measure_le_mul_of_inv_density_le h.ac h.rnDeriv_pos_ae h.rnDeriv_lt_top_ae
    h.inv_integrableOn h.inv_integral_le hAD hνA

/-- Zero-gap property inside `D`: any subset `A ⊆ D` with `0 < ν A < ⊤` has positive `μ`-measure
under `SmoothDensityConstraints`. -/
theorem SmoothDensityConstraints.measure_pos_of_pos {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [SigmaFinite ν] {D : Set X} {M_delta M_0 : ℝ}
    (h : SmoothDensityConstraints ν D M_delta M_0 μ)
    {A : Set X} (hAD : A ⊆ D) (hν_pos : 0 < ν A) (hν_fin : ν A < ⊤) :
    0 < μ A := by
  have _ : IsFiniteMeasure μ := h.isFiniteMeasure
  have hbd := h.measure_le_mul_inv hAD hν_fin
  have hν_real_pos : 0 < ν.real A := ENNReal.toReal_pos hν_pos.ne' hν_fin.ne
  by_contra hμ_le
  have hμ0 : μ A = 0 := le_antisymm (not_lt.mp hμ_le) bot_le
  have hμr : μ.real A = 0 := by simp [Measure.real, hμ0]
  rw [hμr, mul_zero] at hbd
  nlinarith [sq_pos_of_pos hν_real_pos]

end SmoothingInequalities

/-! ### 4. Section 5.2: Two-dimensional geometric indicator examples -/

section TwoDimensionalGeometry

/-- Closed disk of radius `R` in `ℝ²`: `D_R = {z | ‖z‖ ≤ R}`. -/
def diskSet (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ‖z‖ ≤ R}

/-- Defining identity for `diskSet`. -/
theorem diskSet_def (R : ℝ) :
    diskSet R = {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ ≤ R} := by
  rfl

/-- Coordinate representation of `diskSet R` (`z_1^2 + z_2^2 ≤ R^2`) for `0 ≤ R`. -/
theorem diskSet_eq_sq_add_sq_le {R : ℝ} (hR : 0 ≤ R) :
    diskSet R = {z : EuclideanSpace ℝ (Fin 2) | z 0 ^ 2 + z 1 ^ 2 ≤ R ^ 2} := by
  ext z
  rw [diskSet_def, mem_ofPred_eq, mem_ofPred_eq, ← sq_le_sq₀ (norm_nonneg z) hR,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- `diskSet R` is closed and measurable. -/
theorem measurableSet_diskSet (R : ℝ) : MeasurableSet (diskSet R) := by
  change MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ ≤ R}
  exact measurableSet_le continuous_norm.measurable measurable_const

/-- Radial projection onto the closed disk `diskSet R`. -/
def diskProj (R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ‖z‖ ≤ R then z else (R / ‖z‖) • z

/-- Defining identity for `diskProj`. -/
theorem diskProj_def (R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    diskProj R z = if ‖z‖ ≤ R then z else (R / ‖z‖) • z := by
  rfl

/-- Measurability of `diskProj R`. -/
theorem measurable_diskProj (R : ℝ) : Measurable (diskProj R) := by
  refine Measurable.ite (measurableSet_diskSet R) measurable_id ?_
  exact (measurable_const.div continuous_norm.measurable).smul measurable_id

/-- `diskProj R z` lies in `diskSet R` when `0 ≤ R`. -/
theorem diskProj_mem_diskSet {R : ℝ} (hR : 0 ≤ R) (z : EuclideanSpace ℝ (Fin 2)) :
    diskProj R z ∈ diskSet R := by
  rw [diskSet_def, mem_ofPred_eq, diskProj_def]
  by_cases hz : ‖z‖ ≤ R
  · simp [hz]
  · have hlt : R < ‖z‖ := not_le.mp hz
    have hnorm : ‖z‖ ≠ 0 := (lt_of_le_of_lt hR hlt).ne'
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), norm_smul,
      Real.norm_of_nonneg (div_nonneg hR (norm_nonneg z)), div_mul_cancel₀ _ hnorm]

/-- `diskProj R` fixes `diskSet R` pointwise. -/
theorem diskProj_eq_self {R : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ diskSet R) :
    diskProj R z = z := by
  rw [diskSet_def, mem_ofPred_eq] at hz
  rw [diskProj_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]

/-- Every point outside `diskSet R` is mapped by `diskProj R` onto the boundary circle
`Metric.sphere 0 R`. -/
theorem diskProj_mem_sphere {R : ℝ} (hR : 0 ≤ R) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∉ diskSet R) :
    diskProj R z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
  rw [diskSet_def, mem_ofPred_eq, not_le] at hz
  have hnorm : ‖z‖ ≠ 0 := (lt_of_le_of_lt hR hz).ne'
  rw [Metric.mem_sphere, dist_zero_right, diskProj_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz)), norm_smul,
    Real.norm_of_nonneg (div_nonneg hR (norm_nonneg z)), div_mul_cancel₀ _ hnorm]

private lemma norm_sub_diskProj_of_gt {R : ℝ} (hR : 0 ≤ R) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : R < ‖z‖) : ‖z - diskProj R z‖ = ‖z‖ - R := by
  have hnorm : ‖z‖ ≠ 0 := (lt_of_le_of_lt hR hz).ne'
  have h1c : 0 < 1 - R / ‖z‖ := sub_pos.mpr ((div_lt_one (lt_of_le_of_lt hR hz)).mpr hz)
  rw [diskProj_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz))]
  calc
    ‖z - (R / ‖z‖) • z‖ = ‖(1 - R / ‖z‖) • z‖ := by rw [sub_smul, one_smul]
    _ = |1 - R / ‖z‖| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = (1 - R / ‖z‖) * ‖z‖ := by rw [abs_of_pos h1c]
    _ = ‖z‖ - R := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hnorm]

/-- Nearest-point distance optimality of `diskProj R` on `diskSet R`. -/
theorem norm_sub_diskProj_le {R : ℝ} (hR : 0 ≤ R) {z y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ diskSet R) :
    ‖z - diskProj R z‖ ≤ ‖z - y‖ := by
  by_cases hz : ‖z‖ ≤ R
  · rw [diskProj_eq_self hz, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [norm_sub_diskProj_of_gt hR (not_le.mp hz)]
    have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_le_norm_sub_add z y
    have hyR : ‖y‖ ≤ R := hy
    linarith

/-- Pointwise uniqueness of the nearest point `diskProj R z` in `diskSet R`. -/
theorem eq_diskProj_of_norm_sub_eq {R : ℝ} (hR : 0 ≤ R) {z y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ diskSet R) (heq : ‖z - diskProj R z‖ = ‖z - y‖) :
    y = diskProj R z := by
  by_cases hz : ‖z‖ ≤ R
  · rw [diskProj_eq_self hz, sub_self, norm_zero] at heq
    rw [diskProj_eq_self hz]
    exact (sub_eq_zero.mp (norm_eq_zero.mp heq.symm)).symm
  · have hlt : R < ‖z‖ := not_le.mp hz
    have hnorm : ‖z‖ ≠ 0 := (lt_of_le_of_lt hR hlt).ne'
    have h1c : 0 < 1 - R / ‖z‖ := sub_pos.mpr ((div_lt_one (lt_of_le_of_lt hR hlt)).mpr hlt)
    rw [norm_sub_diskProj_of_gt hR hlt] at heq
    let c : ℝ := R / ‖z‖
    have hc_mul : c * ‖z‖ = R := div_mul_cancel₀ _ hnorm
    have hzy_sq : ‖z - y‖ ^ 2 = (‖z‖ - R) ^ 2 := by rw [← heq]
    have hsub1 : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z y + ‖y‖ ^ 2 := norm_sub_sq_real z y
    have hsub2 : ‖y - c • z‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y (c • z) + ‖c • z‖ ^ 2 :=
      norm_sub_sq_real y (c • z)
    have hinner : inner ℝ y (c • z) = c * inner ℝ z y := by
      rw [real_inner_smul_right, real_inner_comm]
    have hnorm_cz : ‖c • z‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR (norm_nonneg z)), hc_mul]
    have h2in : 2 * inner ℝ z y = 2 * R * ‖z‖ + ‖y‖ ^ 2 - R ^ 2 := by linarith
    have hdiff_sq : ‖y - c • z‖ ^ 2 = (1 - c) * (‖y‖ ^ 2 - R ^ 2) := by
      rw [hsub2, hinner, hnorm_cz]
      have h1 : 2 * (c * inner ℝ z y) = c * (2 * inner ℝ z y) := by ring
      rw [h1, h2in]
      have h2 : c * (2 * R * ‖z‖ + ‖y‖ ^ 2 - R ^ 2) = 2 * R ^ 2 + c * ‖y‖ ^ 2 - c * R ^ 2 := by
        calc
          c * (2 * R * ‖z‖ + ‖y‖ ^ 2 - R ^ 2) = 2 * R * (c * ‖z‖) + c * ‖y‖ ^ 2 - c * R ^ 2 := by
            ring
          _ = 2 * R ^ 2 + c * ‖y‖ ^ 2 - c * R ^ 2 := by rw [hc_mul]; ring
      linarith
    have hyR : ‖y‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg y, hR]) hy
    have hle0 : ‖y - c • z‖ ^ 2 ≤ 0 := by
      rw [hdiff_sq]
      exact mul_nonpos_of_nonneg_of_nonpos h1c.le (sub_nonpos.mpr hyR)
    have h0 : ‖y - c • z‖ = 0 := by nlinarith [norm_nonneg (y - c • z)]
    rw [diskProj_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- On `ℝ²`, `diskProj R` is a constrained Monge minimizer and `ρ.map (diskProj R)` is a
constrained Kantorovich minimizer for `1_{diskSet R ^ c} = 0` under both `edist ^ 2` and
`‖z₁ - z₂‖^2 / 2`. -/
theorem prop_disk_indicator {ρ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure ρ]
    {R : ℝ} (hR : 0 ≤ R) :
    IsConstrainedMongeMinimizer (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        edist z.1 z.2 ^ (2 : ℝ))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside (diskSet R)) (fun _ ↦ 0) (diskProj R) ∧
      IsConstrainedKantorovichMinimizer
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ edist z.1 z.2 ^ (2 : ℝ))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside (diskSet R)) (fun _ ↦ 0) (ρ.map (diskProj R)) ∧
      IsConstrainedMongeMinimizer (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside (diskSet R)) (fun _ ↦ 0) (diskProj R) ∧
      IsConstrainedKantorovichMinimizer
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside (diskSet R)) (fun _ ↦ 0)
        (ρ.map (diskProj R)) := by
  have h1 := constrainedMinimizers_of_metricProjection (ρ := ρ) (measurableSet_diskSet R)
    (measurable_diskProj R).aemeasurable (diskProj_mem_diskSet hR)
    (fun _ _ hy ↦ norm_sub_diskProj_le hR hy)
  have h2 := constrainedMinimizers_half_sq_of_metricProjection (ρ := ρ) (measurableSet_diskSet R)
    (measurable_diskProj R).aemeasurable (diskProj_mem_diskSet hR)
    (fun _ _ hy ↦ norm_sub_diskProj_le hR hy)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Exact pushforward decomposition: `ρ.map (diskProj R) = ρ|_{diskSet R} +`
`(ρ|_{diskSet Rᶜ}).map (diskProj R)`, where the second measure has total mass `ρ (diskSet R)ᶜ`
and is concentrated on `Metric.sphere 0 R`. -/
theorem map_diskProj_eq (ρ : Measure (EuclideanSpace ℝ (Fin 2))) {R : ℝ} (hR : 0 ≤ R) :
    ρ.map (diskProj R) =
      ρ.restrict (diskSet R) + (ρ.restrict (diskSet R)ᶜ).map (diskProj R) ∧
      ((ρ.restrict (diskSet R)ᶜ).map (diskProj R))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ = 0 ∧
      ((ρ.restrict (diskSet R)ᶜ).map (diskProj R)) univ = ρ (diskSet R)ᶜ :=
  ⟨map_proj_decomposition ρ (measurableSet_diskSet R) (measurable_diskProj R)
      (fun _ hz ↦ diskProj_eq_self hz),
    map_restrict_compl_boundary_null ρ (measurable_diskProj R) Metric.isClosed_sphere.measurableSet
      (fun _ hz ↦ diskProj_mem_sphere hR hz),
    map_restrict_compl_univ ρ (measurable_diskProj R)⟩

/-- When `ρ` assigns zero measure to the boundary circle, `ρ (diskSet R)ᶜ` equals
`ρ {z | R ≤ ‖z‖}`. -/
theorem measure_diskSet_compl_eq_of_sphere_null {ρ : Measure (EuclideanSpace ℝ (Fin 2))}
    {R : ℝ} (hsph : ρ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) = 0) :
    ρ (diskSet R)ᶜ = ρ {z : EuclideanSpace ℝ (Fin 2) | R ≤ ‖z‖} := by
  have hsub1 : (diskSet R)ᶜ ⊆ {z : EuclideanSpace ℝ (Fin 2) | R ≤ ‖z‖} := fun z hz ↦ by
    rw [mem_compl_iff, diskSet_def, mem_ofPred_eq, not_le] at hz; exact hz.le
  have hsub2 : {z : EuclideanSpace ℝ (Fin 2) | R ≤ ‖z‖} ⊆
      (diskSet R)ᶜ ∪ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
    intro z hz
    rw [mem_ofPred_eq] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · left; rw [mem_compl_iff, diskSet_def, mem_ofPred_eq, not_le]; exact hlt
    · right; rw [Metric.mem_sphere, dist_zero_right]; exact heq.symm
  refine le_antisymm (measure_mono hsub1) ?_
  calc
    ρ {z : EuclideanSpace ℝ (Fin 2) | R ≤ ‖z‖}
        ≤ ρ ((diskSet R)ᶜ ∪ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) := measure_mono hsub2
    _ ≤ ρ (diskSet R)ᶜ + ρ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) := measure_union_le _ _
    _ = ρ (diskSet R)ᶜ := by rw [hsph, add_zero]

/-- Right half-plane in `ℝ²`: `D_3 = {(z₁, z₂) | R ≤ z₁}`. -/
def halfPlaneSet (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | R ≤ z 0}

/-- Defining identity for `halfPlaneSet`. -/
theorem halfPlaneSet_def (R : ℝ) :
    halfPlaneSet R = {z : EuclideanSpace ℝ (Fin 2) | R ≤ z 0} := by
  rfl

/-- `halfPlaneSet R` is closed and measurable. -/
theorem measurableSet_halfPlaneSet (R : ℝ) : MeasurableSet (halfPlaneSet R) := by
  change MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | R ≤ z 0}
  exact measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable

/-- Orthogonal projection of `ℝ²` onto the half-plane `halfPlaneSet R`. -/
def halfPlaneProj (R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![max R (z 0), z 1]

/-- Defining identity for `halfPlaneProj`. -/
theorem halfPlaneProj_def (R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneProj R z = WithLp.toLp 2 ![max R (z 0), z 1] := by
  rfl

/-- Continuity of `halfPlaneProj R`. -/
theorem continuous_halfPlaneProj (R : ℝ) : Continuous (halfPlaneProj R) := by
  unfold halfPlaneProj
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.max (PiLp.continuous_apply 2 _ 0)
  · exact PiLp.continuous_apply 2 _ 1

/-- Measurability of `halfPlaneProj R`. -/
theorem measurable_halfPlaneProj (R : ℝ) : Measurable (halfPlaneProj R) :=
  (continuous_halfPlaneProj R).measurable

/-- `halfPlaneProj R z` lies in `halfPlaneSet R`. -/
theorem halfPlaneProj_mem_halfPlaneSet (R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneProj R z ∈ halfPlaneSet R := by
  rw [halfPlaneSet_def, mem_ofPred_eq, halfPlaneProj_def]
  exact le_max_left R (z 0)

/-- `halfPlaneProj R` fixes `halfPlaneSet R` pointwise. -/
theorem halfPlaneProj_eq_self {R : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ halfPlaneSet R) :
    halfPlaneProj R z = z := by
  rw [halfPlaneSet_def, mem_ofPred_eq] at hz
  ext i
  fin_cases i
  · simp [halfPlaneProj_def, max_eq_right hz]
  · simp [halfPlaneProj_def]

/-- Every point outside `halfPlaneSet R` is mapped onto `{w | w 0 = R}`. -/
theorem halfPlaneProj_mem_boundary {R : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∉ halfPlaneSet R) :
    halfPlaneProj R z ∈ {w : EuclideanSpace ℝ (Fin 2) | w 0 = R} := by
  rw [halfPlaneSet_def, mem_ofPred_eq, not_le] at hz
  rw [mem_ofPred_eq, halfPlaneProj_def]
  simp [max_eq_left hz.le]

/-- Nearest-point distance optimality of `halfPlaneProj R` on `halfPlaneSet R`. -/
theorem norm_sub_halfPlaneProj_le {R : ℝ} {z y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ halfPlaneSet R) :
    ‖z - halfPlaneProj R z‖ ≤ ‖z - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, halfPlaneProj_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have h1 : (z 0 - max R (z 0)) ^ 2 ≤ (z 0 - y 0) ^ 2 := by
    rcases le_or_gt R (z 0) with hz | hz
    · rw [max_eq_right hz, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left hz.le]; have hy0 : R ≤ y 0 := hy; nlinarith
  exact h1.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Pointwise uniqueness of the nearest point `halfPlaneProj R z` in `halfPlaneSet R`. -/
theorem eq_halfPlaneProj_of_norm_sub_eq {R : ℝ} {z y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ halfPlaneSet R) (heq : ‖z - halfPlaneProj R z‖ = ‖z - y‖) :
    y = halfPlaneProj R z := by
  have hsq : ‖z - halfPlaneProj R z‖ ^ 2 = ‖z - y‖ ^ 2 := by rw [heq]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two] at hsq
  simp only [PiLp.sub_apply, halfPlaneProj_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
  have h0le : (z 0 - max R (z 0)) ^ 2 ≤ (z 0 - y 0) ^ 2 := by
    rcases le_or_gt R (z 0) with hz | hz
    · rw [max_eq_right hz, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left hz.le]; have hy0 : R ≤ y 0 := hy; nlinarith
  have h1_zero : (z 1 - y 1) ^ 2 = 0 := by nlinarith [sq_nonneg (z 1 - y 1)]
  have hy1 : y 1 = z 1 := by linarith [sq_eq_zero_iff.mp h1_zero]
  have h0_eq : (z 0 - max R (z 0)) ^ 2 = (z 0 - y 0) ^ 2 := by linarith
  have hy0 : y 0 = max R (z 0) := by
    rcases le_or_gt R (z 0) with hz | hz
    · rw [max_eq_right hz, sub_self, zero_pow two_ne_zero] at h0_eq
      rw [max_eq_right hz]
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0_eq.symm)).symm
    · rw [max_eq_left hz.le] at h0_eq ⊢
      have hyR : R ≤ y 0 := hy
      nlinarith
  ext i
  fin_cases i
  · simpa [halfPlaneProj_def] using hy0
  · simpa [halfPlaneProj_def] using hy1

/-- On `ℝ²`, `halfPlaneProj R` is a constrained Monge minimizer and `ρ.map (halfPlaneProj R)`
is a constrained Kantorovich minimizer for `1_{halfPlaneSet R ^ c} = 0` under both `edist ^ 2`
and `‖z₁ - z₂‖^2 / 2`. -/
theorem prop_halfPlane_indicator {ρ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure ρ] (R : ℝ) :
    IsConstrainedMongeMinimizer (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        edist z.1 z.2 ^ (2 : ℝ))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside (halfPlaneSet R)) (fun _ ↦ 0)
        (halfPlaneProj R) ∧
      IsConstrainedKantorovichMinimizer
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ edist z.1 z.2 ^ (2 : ℝ))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside (halfPlaneSet R)) (fun _ ↦ 0)
        (ρ.map (halfPlaneProj R)) ∧
      IsConstrainedMongeMinimizer (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside (halfPlaneSet R)) (fun _ ↦ 0)
        (halfPlaneProj R) ∧
      IsConstrainedKantorovichMinimizer
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ρ (fun _ : Fin 1 ↦ setIndicatorOutside (halfPlaneSet R)) (fun _ ↦ 0)
        (ρ.map (halfPlaneProj R)) := by
  have h1 := constrainedMinimizers_of_metricProjection (ρ := ρ) (measurableSet_halfPlaneSet R)
    (measurable_halfPlaneProj R).aemeasurable (halfPlaneProj_mem_halfPlaneSet R)
    (fun _ _ hy ↦ norm_sub_halfPlaneProj_le hy)
  have h2 := constrainedMinimizers_half_sq_of_metricProjection (ρ := ρ)
    (measurableSet_halfPlaneSet R) (measurable_halfPlaneProj R).aemeasurable
    (halfPlaneProj_mem_halfPlaneSet R) (fun _ _ hy ↦ norm_sub_halfPlaneProj_le hy)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Exact pushforward decomposition:
`ρ.map (halfPlaneProj R) = ρ|_{halfPlaneSet R} + (ρ|_{halfPlaneSet Rᶜ}).map (halfPlaneProj R)`,
where the second piece has total mass `ρ (halfPlaneSet R)ᶜ` and is concentrated on
`{w | w 0 = R}`. -/
theorem map_halfPlaneProj_eq (ρ : Measure (EuclideanSpace ℝ (Fin 2))) (R : ℝ) :
    ρ.map (halfPlaneProj R) =
      ρ.restrict (halfPlaneSet R) + (ρ.restrict (halfPlaneSet R)ᶜ).map (halfPlaneProj R) ∧
      ((ρ.restrict (halfPlaneSet R)ᶜ).map (halfPlaneProj R))
        {w : EuclideanSpace ℝ (Fin 2) | w 0 = R}ᶜ = 0 ∧
      ((ρ.restrict (halfPlaneSet R)ᶜ).map (halfPlaneProj R)) univ = ρ (halfPlaneSet R)ᶜ := by
  have hbd : MeasurableSet {w : EuclideanSpace ℝ (Fin 2) | w 0 = R} := by
    change MeasurableSet ((fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) ⁻¹' {R})
    exact (PiLp.continuous_apply 2 _ 0).measurable (measurableSet_singleton R)
  exact ⟨map_proj_decomposition ρ (measurableSet_halfPlaneSet R) (measurable_halfPlaneProj R)
      (fun _ hz ↦ halfPlaneProj_eq_self hz),
    map_restrict_compl_boundary_null ρ (measurable_halfPlaneProj R) hbd
      (fun _ hz ↦ halfPlaneProj_mem_boundary hz),
    map_restrict_compl_univ ρ (measurable_halfPlaneProj R)⟩

/-- When `ρ` assigns zero measure to `{w | w 0 = R}`, `ρ (halfPlaneSet R)ᶜ` equals
`ρ {z | z 0 ≤ R}`. -/
theorem measure_halfPlaneSet_compl_eq_of_line_null {ρ : Measure (EuclideanSpace ℝ (Fin 2))}
    {R : ℝ} (hline : ρ {w : EuclideanSpace ℝ (Fin 2) | w 0 = R} = 0) :
    ρ (halfPlaneSet R)ᶜ = ρ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ R} := by
  have hsub1 : (halfPlaneSet R)ᶜ ⊆ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ R} := fun z hz ↦ by
    rw [mem_compl_iff, halfPlaneSet_def, mem_ofPred_eq, not_le] at hz; exact hz.le
  have hsub2 : {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ R} ⊆
      (halfPlaneSet R)ᶜ ∪ {w : EuclideanSpace ℝ (Fin 2) | w 0 = R} := by
    intro z hz
    rw [mem_ofPred_eq] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · left; rw [mem_compl_iff, halfPlaneSet_def, mem_ofPred_eq, not_le]; exact hlt
    · right; exact heq
  refine le_antisymm (measure_mono hsub1) ?_
  calc
    ρ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ R}
        ≤ ρ ((halfPlaneSet R)ᶜ ∪ {w : EuclideanSpace ℝ (Fin 2) | w 0 = R}) := measure_mono hsub2
    _ ≤ ρ (halfPlaneSet R)ᶜ + ρ {w : EuclideanSpace ℝ (Fin 2) | w 0 = R} := measure_union_le _ _
    _ = ρ (halfPlaneSet R)ᶜ := by rw [hline, add_zero]

end TwoDimensionalGeometry

end Papers.arxiv_2601_06830
