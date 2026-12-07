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

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2605_17232.ForwardProcess

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Per-Site Uniformization and Time-Inhomogeneous Poisson Representation

Per-site uniformization of the single-token uniform CTMC generator, intensity measure
`scheduleIntensityMeasure`, Poisson uniformized jump process `uniformizedSiteState`, initial-value
and right-constant path regularity, and multi-time finite-dimensional Markov cylinder laws for
`arXiv:2605.17232v5` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_17232.scheduleIntensityMeasure`,
  `Papers.arxiv_2605_17232.uniformizedSiteState`: time-inhomogeneous intensity measure and
  per-site Poisson uniformized state trajectory.

## Main results

* `Papers.arxiv_2605_17232.smul_uniformTokGenerator_apply`,
  `Papers.arxiv_2605_17232.departureRate_smul_uniformTokGenerator`,
  `Papers.arxiv_2605_17232.abs_diag_smul_uniformTokGenerator`,
  `Papers.arxiv_2605_17232.maxDepartureRate_smul_uniformTokGenerator_le`,
  `Papers.arxiv_2605_17232.uniformizedChain_smul_uniformTokGenerator`,
  `Papers.arxiv_2605_17232.isStochasticMatrix_uniformizedChain_uniform`: per-site uniformization.
* `Papers.arxiv_2605_17232.ae_uniformizedSiteState_zero`,
  `Papers.arxiv_2605_17232.ae_uniformizedSiteState_right_constant`,
  `Papers.arxiv_2605_17232.uniformizedSiteState_eq_of_measure_Ioc_eq_zero`,
  `Papers.arxiv_2605_17232.uniformizedSiteState_measureReal_eq`,
  `Papers.arxiv_2605_17232.uniformizedSiteState_two_time_measureReal_eq`,
  `Papers.arxiv_2605_17232.uniformizedSiteState_fin_time_measureReal_eq`,
  `Papers.arxiv_2605_17232.uniformizedSiteState_markov_property`: Poisson uniformization and
  multi-time finite-dimensional Markov property.

## References

* `main.tex` (`arXiv:2605.17232v5`): `Eq. (80)` (`main.tex:1664`),
  `Remark F.3` (`main.tex:1737-1746`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### 1. Per-site uniformization of the single-token uniform generator -/

section PerSiteUniformization

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Entrywise rates `b / card S` (`v ≠ w`) and `-(card S - 1) * b / card S` (`v = w`). -/
theorem smul_uniformTokGenerator_apply (b : ℝ) (v w : S) :
    (b • uniformTokGenerator S) v w =
      if v = w then -((Fintype.card S : ℝ) - 1) * b / Fintype.card S else b / Fintype.card S := by
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
  rw [Matrix.smul_apply, smul_eq_mul, uniformTokGenerator_apply]
  by_cases hvw : v = w
  · rw [ite_eq_left hvw, ite_eq_left hvw]; field_simp [hcard]; ring
  · rw [ite_eq_right hvw, ite_eq_right hvw]; ring

/-- Constant per-state exit rate `(card S - 1) * b / card S` of `b • uniformTokGenerator S`. -/
theorem departureRate_smul_uniformTokGenerator (b : ℝ) (v : S) :
    Matrix.departureRate (b • uniformTokGenerator S) v =
      ((Fintype.card S : ℝ) - 1) * b / Fintype.card S := by
  have hpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [Matrix.departureRate_def, Finset.sum_congr rfl fun w hw ↦ by
    rw [smul_uniformTokGenerator_apply, ite_eq_right (Finset.ne_of_mem_erase hw).symm]]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]; ring

/-- For `0 ≤ b`, `|(b • uniformTokGenerator S) v v|` equals the departure rate from `v`. -/
theorem abs_diag_smul_uniformTokGenerator {b : ℝ} (hb : 0 ≤ b) (v : S) :
    |(b • uniformTokGenerator S) v v| = Matrix.departureRate (b • uniformTokGenerator S) v := by
  have : Nonempty S := ⟨v⟩
  have hgen := isMarkovGenerator_uniformTokGenerator (S := S).smul hb
  rw [hgen.diag_eq_neg_departureRate v, abs_neg,
    abs_of_nonneg (Matrix.departureRate_nonneg hgen.isMetzler v)]

/-- Choosing uniformization rate `b` dominates `Matrix.maxDepartureRate` whenever `0 ≤ b`. -/
theorem maxDepartureRate_smul_uniformTokGenerator_le [Nonempty S] {b : ℝ} (hb : 0 ≤ b) :
    Matrix.maxDepartureRate (b • uniformTokGenerator S) ≤ b := by
  rw [Matrix.maxDepartureRate_le_iff]; intro v
  rw [departureRate_smul_uniformTokGenerator, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  nlinarith

/-- Uniformizing `b • uniformTokGenerator S` at rate `b ≠ 0` yields the rank-one uniform matrix. -/
theorem uniformizedChain_smul_uniformTokGenerator {b : ℝ} (hb : b ≠ 0) :
    Matrix.uniformizedChain (b • uniformTokGenerator S) b = fun _ _ ↦ (Fintype.card S : ℝ)⁻¹ := by
  ext v w; rw [Matrix.uniformizedChain_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hb, one_mul, uniformTokGenerator_apply]
  by_cases hvw : v = w <;> simp [hvw]

/-- For `0 < b` on a nonempty vocabulary `S`, the uniformized chain matrix is row-stochastic. -/
theorem isStochasticMatrix_uniformizedChain_uniform [Nonempty S] {b : ℝ} (hb : 0 < b) :
    IsStochasticMatrix (Matrix.uniformizedChain (b • uniformTokGenerator S) b) :=
  Matrix.isStochasticMatrix_uniformizedChain (isMarkovGenerator_uniformTokGenerator.smul hb.le) hb
    fun v ↦ (Matrix.departureRate_le_maxDepartureRate _ v).trans
      (maxDepartureRate_smul_uniformTokGenerator_le hb.le)

end PerSiteUniformization

/-! ### 2. Per-site Poisson uniformization and transition kernel -/

section PoissonUniformization

/-- Time-inhomogeneous Poisson intensity measure on `ℝ` with density `regularizeSchedule β T`. -/
noncomputable def scheduleIntensityMeasure (β : ℝ → ℝ) (T : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (regularizeSchedule β T t))

theorem scheduleIntensityMeasure_def (β : ℝ → ℝ) (T : ℝ) :
    scheduleIntensityMeasure β T =
      volume.withDensity (fun t ↦ ENNReal.ofReal (regularizeSchedule β T t)) := by rfl

/-- `scheduleIntensityMeasure β T` is always `SigmaFinite`. -/
scoped instance instSigmaFiniteScheduleIntensityMeasure (β : ℝ → ℝ) (T : ℝ) :
    SigmaFinite (scheduleIntensityMeasure β T) :=
  scheduleIntensityMeasure_def β T ▸
    SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

private theorem integrable_regularizeSchedule {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) : Integrable (regularizeSchedule β T) volume := by
  refine ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_regularizeSchedule hT hint T)).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Icc 0 T
  · exact indicator_of_mem ht _
  · rw [indicator_of_notMem ht, regularizeSchedule_of_notMem β ht]

/-- `scheduleIntensityMeasure β T` is finite when `0 ≤ T` and `β` is interval integrable. -/
theorem isFiniteMeasure_scheduleIntensityMeasure {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) : IsFiniteMeasure (scheduleIntensityMeasure β T) := by
  rw [scheduleIntensityMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal (integrable_regularizeSchedule hT hint).2

/-- Evaluation of `scheduleIntensityMeasure β T` on `Icc s t` for `0 ≤ s ≤ t ≤ T`. -/
theorem scheduleIntensityMeasure_Icc {β : ℝ → ℝ} {T s t : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u) (hint : IntervalIntegrable β volume 0 T)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    scheduleIntensityMeasure β T (Icc s t) = ENNReal.ofReal (∫ u in s..t, β u) := by
  rw [scheduleIntensityMeasure_def, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_regularizeSchedule hT hint t).mono_set (Icc_subset_Icc_left hs))
      (Filter.Eventually.of_forall fun u ↦ regularizeSchedule_nonneg β T u),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
    intervalIntegral_regularizeSchedule hT hnn hint hs hst ht]

/-- Evaluation of `scheduleIntensityMeasure β T` on `Ioc s t` for `0 ≤ s ≤ t ≤ T`. -/
theorem scheduleIntensityMeasure_Ioc {β : ℝ → ℝ} {T s t : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u) (hint : IntervalIntegrable β volume 0 T)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    scheduleIntensityMeasure β T (Ioc s t) = ENNReal.ofReal (∫ u in s..t, β u) := by
  rw [scheduleIntensityMeasure_def, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (((integrableOn_regularizeSchedule hT hint t).mono_set
      (Icc_subset_Icc_left hs)).mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun u ↦ regularizeSchedule_nonneg β T u),
    ← intervalIntegral.integral_of_le hst,
    intervalIntegral_regularizeSchedule hT hnn hint hs hst ht]

/-- Real cumulative intensity `(scheduleIntensityMeasure β T (Icc 0 t)).toReal` on `[0, T]`. -/
theorem toReal_scheduleIntensityMeasure_Icc {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T) (ht : t ∈ Icc 0 T) :
    (scheduleIntensityMeasure β T (Icc 0 t)).toReal = ∫ s in (0 : ℝ)..t, β s := by
  rw [scheduleIntensityMeasure_Icc hT hnn hint le_rfl ht.1 ht.2]
  exact ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hnn s ⟨hs.1, hs.2.trans ht.2⟩)

/-- Per-site uniformized state at time `t` started at `v₀`, driven by `(N, ξ)`. -/
noncomputable def uniformizedSiteState {S : Type*} (N : Measure ℝ) (ξ : ℕ → S) (v₀ : S) (t : ℝ) :
    S :=
  let k := ⌊(N (Icc 0 t)).toNNReal⌋₊; if k = 0 then v₀ else ξ k

theorem uniformizedSiteState_def {S : Type*} (N : Measure ℝ) (ξ : ℕ → S) (v₀ : S) :
    uniformizedSiteState N ξ v₀ =
      fun t ↦ let k := ⌊(N (Icc 0 t)).toNNReal⌋₊; if k = 0 then v₀ else ξ k := by rfl

@[simp, grind =]
theorem uniformizedSiteState_apply {S : Type*} (N : Measure ℝ) (ξ : ℕ → S) (v₀ : S) (t : ℝ) :
    uniformizedSiteState N ξ v₀ t =
      if ⌊(N (Icc 0 t)).toNNReal⌋₊ = 0 then v₀ else ξ ⌊(N (Icc 0 t)).toNNReal⌋₊ := by rfl

theorem uniformizedSiteState_of_zero {S : Type*} {N : Measure ℝ} (ξ : ℕ → S) (v₀ : S) {t : ℝ}
    (hk : ⌊(N (Icc 0 t)).toNNReal⌋₊ = 0) : uniformizedSiteState N ξ v₀ t = v₀ := by
  rw [uniformizedSiteState_apply, ite_eq_left hk]

theorem uniformizedSiteState_of_ne_zero {S : Type*} {N : Measure ℝ} (ξ : ℕ → S) (v₀ : S) {t : ℝ}
    (hk : ⌊(N (Icc 0 t)).toNNReal⌋₊ ≠ 0) :
    uniformizedSiteState N ξ v₀ t = ξ ⌊(N (Icc 0 t)).toNNReal⌋₊ := by
  rw [uniformizedSiteState_apply, ite_eq_right hk]

/-- Jump-free constancy: if `s ≤ t` and `N (Ioc s t) = 0`, then
`uniformizedSiteState N ξ v₀ t = uniformizedSiteState N ξ v₀ s`. -/
theorem uniformizedSiteState_eq_of_measure_Ioc_eq_zero {S : Type*} {N : Measure ℝ} (ξ : ℕ → S)
    (v₀ : S) {s t : ℝ} (hst : s ≤ t) (hzero : N (Ioc s t) = 0) :
    uniformizedSiteState N ξ v₀ t = uniformizedSiteState N ξ v₀ s := by
  have hmeas : N (Icc 0 t) = N (Icc 0 s) := by
    rcases lt_or_ge t 0 with ht0 | ht0
    · have hs0 : s < 0 := hst.trans_lt ht0
      simp [Icc_eq_empty_of_lt ht0, Icc_eq_empty_of_lt hs0]
    · rcases lt_or_ge s 0 with hs0 | hs0
      · rw [Icc_eq_empty_of_lt hs0, measure_empty]
        have hsub : Icc 0 t ⊆ Ioc s t := fun _ hx ↦ ⟨hs0.trans_le hx.1, hx.2⟩
        exact measure_mono_null hsub hzero
      · have hdisj : Disjoint (Icc 0 s) (Ioc s t) :=
          Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.ne' (le_antisymm hx₁.2 hx₂.1.le)
        rw [← Icc_union_Ioc_eq_Icc hs0 hst, measure_union hdisj measurableSet_Ioc, hzero, add_zero]
  simp only [uniformizedSiteState_apply, hmeas]

private noncomputable abbrev unifResetLaw (S : Type*) [Fintype S] [MeasurableSpace S] :
    Measure (ℕ → S) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S)

private theorem measurable_natFloor_eval {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun μ : Measure ℝ ↦ ⌊(μ A).toNNReal⌋₊) :=
  (Measurable.ennreal_toNNReal (Measure.measurable_coe hA)).nat_floor

private def siteIndexSelect {S : Type*} (v₀ : S) (p : ℕ × (ℕ → S)) : S :=
  if p.1 = 0 then v₀ else p.2 p.1

private theorem measurable_indexChoice {S : Type*} [MeasurableSpace S] :
    Measurable (fun p : ℕ × (ℕ → S) × S ↦ if p.1 = 0 then p.2.2 else p.2.1 p.1) := by
  intro B hB
  have hpre : (fun p : ℕ × (ℕ → S) × S ↦ if p.1 = 0 then p.2.2 else p.2.1 p.1) ⁻¹' B =
      ((Prod.fst ⁻¹' {(0 : ℕ)}) ∩ ((fun p : ℕ × (ℕ → S) × S ↦ p.2.2) ⁻¹' B)) ∪
        ⋃ k : ℕ, (Prod.fst ⁻¹' {k + 1}) ∩ ((fun p : ℕ × (ℕ → S) × S ↦ p.2.1 (k + 1)) ⁻¹' B) := by
    ext ⟨n, ξ, v₀⟩; cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, mem_preimage, mem_union, mem_inter_iff,
        mem_singleton_iff, false_and, false_or, mem_iUnion, Nat.add_right_cancel_iff]
      exact ⟨fun h ↦ ⟨m, rfl, h⟩, fun ⟨k, hkm, hk⟩ ↦ hkm ▸ hk⟩
  exact hpre ▸ MeasurableSet.union
    ((measurable_fst (measurableSet_singleton 0)).inter (measurable_snd.snd hB))
    (MeasurableSet.iUnion fun k ↦ (measurable_fst (measurableSet_singleton (k + 1))).inter
      (((measurable_pi_apply (k + 1)).comp measurable_snd.fst) hB))

private theorem measurable_siteIndexSelect {S : Type*} [MeasurableSpace S] (v₀ : S) :
    Measurable (siteIndexSelect v₀) :=
  measurable_indexChoice.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- Joint measurability of `(N, ξ, v₀) ↦ uniformizedSiteState N ξ v₀ t`. -/
theorem measurable_uniformizedSiteState_prod {S : Type*} [MeasurableSpace S] (t : ℝ) :
    Measurable (fun p : Measure ℝ × (ℕ → S) × S ↦ uniformizedSiteState p.1 p.2.1 p.2.2 t) :=
  measurable_indexChoice.comp
    (((measurable_natFloor_eval measurableSet_Icc).comp measurable_fst).prodMk measurable_snd)

private theorem infinitePi_uniform_eval_singleton {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (k : ℕ) (w : S) :
    unifResetLaw S {ξ : ℕ → S | ξ k = w} = (Fintype.card S : ℝ≥0∞)⁻¹ := by
  have hmp := measurePreserving_eval_infinitePi
    (μ := fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S)) k
  change unifResetLaw S ((fun ξ : ℕ → S ↦ ξ k) ⁻¹' ({w} : Set S)) = _
  rw [hmp.measure_preimage (measurableSet_singleton w).nullMeasurableSet,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ w), Finset.card_univ]

private theorem infinitePi_uniform_siteIndexSelect_singleton {S : Type*} [Fintype S]
    [DecidableEq S] [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (v₀ w : S) (n : ℕ) :
    unifResetLaw S {ξ : ℕ → S | siteIndexSelect v₀ (n, ξ) = w} =
      ({0} : Set ℕ).indicator (fun _ ↦ if v₀ = w then (1 : ℝ≥0∞) else 0) n +
        ({0} : Set ℕ)ᶜ.indicator (fun _ ↦ (Fintype.card S : ℝ≥0∞)⁻¹) n := by
  cases n with
  | zero =>
    simp only [siteIndexSelect, ↓reduceIte, mem_singleton_iff, indicator_of_mem]
    by_cases hvw : v₀ = w <;> simp [hvw]
  | succ m =>
    simp only [siteIndexSelect, Nat.succ_ne_zero, ↓reduceIte, mem_singleton_iff,
      indicator_of_notMem, zero_add, mem_compl_iff, not_false_eq_true, indicator_of_mem]
    exact infinitePi_uniform_eval_singleton (m + 1) w

private theorem prod_poisson_infinitePi_siteIndexSelect_real {S : Type*} [Fintype S]
    [DecidableEq S] [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (r : ℝ≥0) (v₀ w : S) :
    ((poissonMeasure r).prod (unifResetLaw S)).real {p : ℕ × (ℕ → S) | siteIndexSelect v₀ p = w} =
      Real.exp (-(r : ℝ)) * (if v₀ = w then 1 else 0) +
        (1 - Real.exp (-(r : ℝ))) / Fintype.card S := by
  have hprod : ((poissonMeasure r).prod (unifResetLaw S)) {p | siteIndexSelect v₀ p = w} =
      (if v₀ = w then (1 : ℝ≥0∞) else 0) * poissonMeasure r {0} +
        (Fintype.card S : ℝ≥0∞)⁻¹ * poissonMeasure r ({0} : Set ℕ)ᶜ := by
    change ((poissonMeasure r).prod (unifResetLaw S)) (siteIndexSelect v₀ ⁻¹' ({w} : Set S)) = _
    rw [Measure.prod_apply ((measurable_siteIndexSelect v₀) (measurableSet_singleton w)),
      show (fun n : ℕ ↦ unifResetLaw S (Prod.mk n ⁻¹' (siteIndexSelect v₀ ⁻¹' ({w} : Set S)))) = _
        from funext (infinitePi_uniform_siteIndexSelect_singleton v₀ w),
      lintegral_add_left (measurable_const.indicator (measurableSet_singleton 0)),
      lintegral_indicator_const (measurableSet_singleton 0),
      lintegral_indicator_const (measurableSet_singleton 0).compl]
  have hne1 : (if v₀ = w then (1 : ℝ≥0∞) else 0) * poissonMeasure r {0} ≠ ∞ :=
    ENNReal.mul_ne_top (by split_ifs <;> simp) (measure_ne_top _ _)
  have hne2 : (Fintype.card S : ℝ≥0∞)⁻¹ * poissonMeasure r ({0} : Set ℕ)ᶜ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (measure_ne_top _ _)
  rw [measureReal_def, hprod, ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    show (if v₀ = w then (1 : ℝ≥0∞) else 0).toReal = if v₀ = w then (1 : ℝ) else 0 by
      split_ifs <;> simp,
    ← measureReal_def, ← measureReal_def, measureReal_compl (measurableSet_singleton 0),
    probReal_univ, TauCeti.Probability.poissonMeasure_real_singleton_zero,
    mul_comm _ (Real.exp _), div_eq_inv_mul]

private theorem kernel_algebraic_identities {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (I : ℝ) (v₀ w : S) :
    Real.exp (-I) * (if v₀ = w then 1 else 0) + (1 - Real.exp (-I)) / Fintype.card S =
        (1 + (1 - Real.exp (-I)) • uniformTokGenerator S) v₀ w ∧
      (1 + (1 - Real.exp (-I)) • uniformTokGenerator S) v₀ w =
        NormedSpace.exp (I • uniformTokGenerator S) v₀ w := by
  refine ⟨?_, by rw [exp_smul_eq_of_mul_self_eq_neg uniformTokGenerator_mul_self I]⟩
  rw [one_add_smul_uniformTokGenerator_apply]; by_cases hvw : v₀ = w <;> simp [hvw, div_eq_mul_inv]

/-- Per-site transition kernel identity for `uniformizedSiteState` driven by a Poisson random
measure `N` and independent i.i.d. uniform reset variables `ξ`. -/
theorem uniformizedSiteState_measureReal_eq {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T) {N : Ω → Measure ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (scheduleIntensityMeasure β T))
    {ξ : ℕ → Ω → S} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (Measure.uniformOfFinset (Finset.univ : Finset S)) P)
    (hindep : IndepFun N (fun ω k ↦ ξ k ω) P) (v₀ w : S) {t : ℝ} (ht : t ∈ Icc 0 T) :
    P.real {ω | uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ t = w} =
        Real.exp (-∫ s in (0 : ℝ)..t, β s) * (if v₀ = w then 1 else 0) +
          (1 - Real.exp (-∫ s in (0 : ℝ)..t, β s)) / Fintype.card S ∧
      Real.exp (-∫ s in (0 : ℝ)..t, β s) * (if v₀ = w then 1 else 0) +
          (1 - Real.exp (-∫ s in (0 : ℝ)..t, β s)) / Fintype.card S =
        (1 + (1 - Real.exp (-∫ s in (0 : ℝ)..t, β s)) • uniformTokGenerator S) v₀ w ∧
      (1 + (1 - Real.exp (-∫ s in (0 : ℝ)..t, β s)) • uniformTokGenerator S) v₀ w =
        NormedSpace.exp ((∫ s in (0 : ℝ)..t, β s) • uniformTokGenerator S) v₀ w := by
  let Λ := scheduleIntensityMeasure β T
  have hΛ_fin : Λ (Icc 0 t) < ∞ :=
    (scheduleIntensityMeasure_Icc hT hnn hint le_rfl ht.1 ht.2) ▸ ENNReal.ofReal_lt_top
  have hΞ_law := hξ_indep.hasLaw_infinitePi hξ_law
    (aemeasurable_pi_iff.mpr fun k ↦ (hξ_law k).aemeasurable)
  have heval := ((indepFun_iff_hasLaw_prodMk_prod (hN.hasLaw_natFloor measurableSet_Icc hΛ_fin)
    hΞ_law).mp (hindep.comp (measurable_natFloor_eval measurableSet_Icc)
      measurable_id)).measureReal_eq (p := fun p ↦ siteIndexSelect v₀ p = w)
      ((measurable_siteIndexSelect v₀) (measurableSet_singleton w))
  rw [prod_poisson_infinitePi_siteIndexSelect_real, show ((Λ (Icc 0 t)).toNNReal : ℝ) =
      ∫ s in (0 : ℝ)..t, β s from toReal_scheduleIntensityMeasure_Icc hT hnn hint ht] at heval
  exact ⟨heval, kernel_algebraic_identities (∫ s in (0 : ℝ)..t, β s) v₀ w⟩

/-- Two-time Markov transition identity `P.real {X_s = u ∧ X_t = w} = P.real {X_s = u} * K_{s,t}`
for `0 ≤ s ≤ t ≤ T`. -/
theorem uniformizedSiteState_two_time_measureReal_eq {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ r ∈ Icc 0 T, 0 ≤ β r) (hint : IntervalIntegrable β volume 0 T) {N : Ω → Measure ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (scheduleIntensityMeasure β T))
    {ξ : ℕ → Ω → S} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (Measure.uniformOfFinset (Finset.univ : Finset S)) P)
    (hindep : IndepFun N (fun ω k ↦ ξ k ω) P) (v₀ u w : S) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    P.real {ω | uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ s = u ∧
        uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ t = w} =
      P.real {ω | uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ s = u} *
        NormedSpace.exp ((∫ r in s..t, β r) • uniformTokGenerator S) u w := by
  let Λ := scheduleIntensityMeasure β T; let μξ := unifResetLaw S
  have hdisj : Disjoint (Icc 0 s) (Ioc s t) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.ne' (le_antisymm hx₁.2 hx₂.1.le)
  have hΛ₁ : Λ (Icc 0 s) < ∞ :=
    (scheduleIntensityMeasure_Icc hT hnn hint le_rfl hs (hst.trans ht)) ▸ ENNReal.ofReal_lt_top
  have hΛ₂ : Λ (Ioc s t) < ∞ :=
    (scheduleIntensityMeasure_Ioc hT hnn hint hs hst ht) ▸ ENNReal.ofReal_lt_top
  have hΛt : Λ (Icc 0 t) < ∞ :=
    (scheduleIntensityMeasure_Icc hT hnn hint le_rfl (hs.trans hst) ht) ▸ ENNReal.ofReal_lt_top
  let r₁ := (Λ (Icc 0 s)).toNNReal; let r₂ := (Λ (Ioc s t)).toNNReal
  let K₁ : Ω → ℕ := fun ω ↦ ⌊(N ω (Icc 0 s)).toNNReal⌋₊
  let K₂ : Ω → ℕ := fun ω ↦ ⌊(N ω (Ioc s t)).toNNReal⌋₊
  let Ξ : Ω → ℕ → S := fun ω k ↦ ξ k ω
  have hK₁_law := hN.hasLaw_natFloor measurableSet_Icc hΛ₁
  have hK₂_law := hN.hasLaw_natFloor measurableSet_Ioc hΛ₂
  have hK_indep : K₁ ⟂ᵢ[P] K₂ := by
    let B : Fin 2 → Set ℝ := ![Icc 0 s, Ioc s t]
    have hB : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hdisj | exact hdisj.symm
    exact ((hN.iIndepFun (Fin.forall_fin_two.mpr ⟨measurableSet_Icc, measurableSet_Ioc⟩)
      (Fin.forall_fin_two.mpr ⟨hΛ₁, hΛ₂⟩) hB).indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
      measurable_id.ennreal_toNNReal.nat_floor measurable_id.ennreal_toNNReal.nat_floor
  have hΞ_law : HasLaw Ξ μξ P :=
    hξ_indep.hasLaw_infinitePi hξ_law (aemeasurable_pi_iff.mpr fun k ↦ (hξ_law k).aemeasurable)
  have htriple := (indepFun_iff_hasLaw_prodMk_prod
    ((indepFun_iff_hasLaw_prodMk_prod hK₁_law hK₂_law).mp hK_indep) hΞ_law).mp
    (hindep.comp ((measurable_natFloor_eval measurableSet_Icc).prodMk
      (measurable_natFloor_eval measurableSet_Ioc)) measurable_id)
  let E_prod : Set ((ℕ × ℕ) × (ℕ → S)) :=
    {q | siteIndexSelect v₀ (q.1.1, q.2) = u ∧ siteIndexSelect v₀ (q.1.1 + q.1.2, q.2) = w}
  have hE_meas : MeasurableSet E_prod :=
    (((measurable_siteIndexSelect v₀).comp (measurable_fst.fst.prodMk measurable_snd))
      (measurableSet_singleton u)).inter (((measurable_siteIndexSelect v₀).comp
      ((measurable_fst.fst.add measurable_fst.snd).prodMk measurable_snd))
      (measurableSet_singleton w))
  have hae_set : ({ω | uniformizedSiteState (N ω) (Ξ ω) v₀ s = u ∧
      uniformizedSiteState (N ω) (Ξ ω) v₀ t = w} : Set Ω) =ᵐ[P]
      {ω | ((K₁ ω, K₂ ω), Ξ ω) ∈ E_prod} := by
    filter_upwards [hN.ae_natCast_natFloor_eq measurableSet_Icc hΛ₁,
      hN.ae_natCast_natFloor_eq measurableSet_Ioc hΛ₂,
      hN.ae_natCast_natFloor_eq measurableSet_Icc hΛt] with ω h₁ h₂ ht_eq
    have hadd : ⌊(N ω (Icc 0 t)).toNNReal⌋₊ = K₁ ω + K₂ ω := Nat.cast_injective (R := ℝ≥0∞)
      (ht_eq.trans (by rw [← Icc_union_Ioc_eq_Icc hs hst, measure_union hdisj measurableSet_Ioc,
        ← h₁, ← h₂, Nat.cast_add]))
    simp only [Set.mem_ofPred, uniformizedSiteState_apply, E_prod, siteIndexSelect]
    rw [hadd]
  rw [measureReal_congr hae_set, htriple.measureReal_eq (p := (· ∈ E_prod)) hE_meas]
  let a : ℕ → ℝ≥0∞ := fun j ↦ μξ {ξ | siteIndexSelect v₀ (j, ξ) = u}
  let b : ℕ → ℝ≥0∞ := fun m ↦ μξ {ξ | siteIndexSelect u (m, ξ) = w}
  have hslice (p : ℕ × ℕ) : μξ (Prod.mk p ⁻¹' E_prod) = a p.1 * b p.2 := by
    rcases p with ⟨j, m⟩; cases m with
    | zero =>
      by_cases huw : u = w
      · subst huw; have h0 : Prod.mk (j, 0) ⁻¹' E_prod = {ξ | siteIndexSelect v₀ (j, ξ) = u} := by
          ext ξ; simp [E_prod]
        simp [a, b, siteIndexSelect, h0]
      · have h0 : Prod.mk (j, 0) ⁻¹' E_prod = ∅ := by
          ext ξ; simp only [mem_preimage, E_prod, Set.mem_ofPred, Nat.add_zero,
            mem_empty_iff_false, iff_false, not_and]; exact fun h1 h2 ↦ huw (h1.symm.trans h2)
        simp [b, siteIndexSelect, huw, h0]
    | succ k =>
      rw [show b (k + 1) = (Fintype.card S : ℝ≥0∞)⁻¹ from
        infinitePi_uniform_eval_singleton (k + 1) w]
      cases j with
      | zero =>
        by_cases hvu : v₀ = u
        · subst hvu
          have ha0 : a 0 = 1 := by simp [a, siteIndexSelect]
          have h0 : Prod.mk (0, k + 1) ⁻¹' E_prod = {ξ | ξ (k + 1) = w} := by
            ext ξ; simp [E_prod, siteIndexSelect]
          rw [ha0, one_mul, h0]
          exact infinitePi_uniform_eval_singleton (k + 1) w
        · have h0 : Prod.mk (0, k + 1) ⁻¹' E_prod = ∅ := by
            ext ξ; simp [E_prod, siteIndexSelect, hvu]
          simp [a, siteIndexSelect, hvu, h0]
      | succ i =>
        have hmp := Measure.infinitePi_map_eval_prod
          (P := fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S))
          (by omega : i + 1 ≠ i + 1 + (k + 1))
        have hset : Prod.mk (i + 1, k + 1) ⁻¹' E_prod =
            (fun ξ : ℕ → S ↦ (ξ (i + 1), ξ (i + 1 + (k + 1)))) ⁻¹' ({u} ×ˢ {w}) := by
          ext ξ; simp [E_prod, siteIndexSelect]
        rw [hset, ← Measure.map_apply ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
          ((measurableSet_singleton u).prod (measurableSet_singleton w)), hmp, Measure.prod_prod,
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ u),
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ w), Finset.card_univ]
        simp only [a, siteIndexSelect, Nat.succ_ne_zero, ↓reduceIte]
        rw [show μξ {ξ | ξ (i + 1) = u} = (Fintype.card S : ℝ≥0∞)⁻¹ from
          infinitePi_uniform_eval_singleton (i + 1) u]
  have hprod_eval : (((poissonMeasure r₁).prod (poissonMeasure r₂)).prod μξ) {q | q ∈ E_prod} =
      ((poissonMeasure r₁).prod μξ) {q | siteIndexSelect v₀ q = u} *
        ((poissonMeasure r₂).prod μξ) {q | siteIndexSelect u q = w} := by
    change (((poissonMeasure r₁).prod (poissonMeasure r₂)).prod μξ) E_prod =
      ((poissonMeasure r₁).prod μξ) (siteIndexSelect v₀ ⁻¹' ({u} : Set S)) *
        ((poissonMeasure r₂).prod μξ) (siteIndexSelect u ⁻¹' ({w} : Set S))
    rw [Measure.prod_apply hE_meas,
      Measure.prod_apply ((measurable_siteIndexSelect v₀) (measurableSet_singleton u)),
      Measure.prod_apply ((measurable_siteIndexSelect u) (measurableSet_singleton w))]
    simp_rw [hslice]
    exact lintegral_prod_mul Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  rw [measureReal_def, hprod_eval, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hs_eq : P.real {ω | uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ s = u} =
      ((poissonMeasure r₁).prod μξ).real {q | siteIndexSelect v₀ q = u} :=
    ((indepFun_iff_hasLaw_prodMk_prod hK₁_law hΞ_law).mp
      (hindep.comp (measurable_natFloor_eval measurableSet_Icc) measurable_id)).measureReal_eq
      (p := fun q ↦ siteIndexSelect v₀ q = u)
      ((measurable_siteIndexSelect v₀) (measurableSet_singleton u))
  have hr₂_coe : (r₂ : ℝ) = ∫ r in s..t, β r := by
    change (Λ (Ioc s t)).toReal = _; rw [scheduleIntensityMeasure_Ioc hT hnn hint hs hst ht]
    exact ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg hst fun r hr ↦ hnn r ⟨hs.trans hr.1, hr.2.trans ht⟩)
  rw [← hs_eq, prod_poisson_infinitePi_siteIndexSelect_real, hr₂_coe]
  have hid := kernel_algebraic_identities (∫ r in s..t, β r) u w; rw [hid.1, hid.2]

/-- Almost surely under a Poisson random measure `N` with intensity `scheduleIntensityMeasure β T`,
`uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ 0 = v₀`. -/
theorem ae_uniformizedSiteState_zero {S : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hnn : ∀ r ∈ Icc 0 T, 0 ≤ β r)
    (hint : IntervalIntegrable β volume 0 T) {N : Ω → Measure ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (scheduleIntensityMeasure β T))
    (ξ : ℕ → Ω → S) (v₀ : S) :
    ∀ᵐ ω ∂P, uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ 0 = v₀ := by
  let Λ := scheduleIntensityMeasure β T
  have hΛ0 : Λ (Icc 0 0) = 0 := by
    rw [scheduleIntensityMeasure_Icc hT hnn hint le_rfl le_rfl hT, intervalIntegral.integral_same,
      ENNReal.ofReal_zero]
  have hK0_law := hN.hasLaw_natFloor measurableSet_Icc (hΛ0 ▸ ENNReal.zero_lt_top)
  have hzero : P {ω | ⌊(N ω (Icc 0 0)).toNNReal⌋₊ ≠ 0} = 0 := by
    have hm : Measurable (fun ω ↦ ⌊(N ω (Icc 0 0)).toNNReal⌋₊) :=
      (measurable_natFloor_eval measurableSet_Icc).comp hN.measurable
    change P ((fun ω ↦ ⌊(N ω (Icc 0 0)).toNNReal⌋₊) ⁻¹' ({0} : Set ℕ)ᶜ) = 0
    rw [← Measure.map_apply hm (measurableSet_singleton 0).compl, hK0_law.map_eq,
      show (Λ (Icc 0 0)).toNNReal = 0 by rw [hΛ0]; simp,
      TauCeti.Probability.poissonMeasure_zero]
    simp [Measure.dirac_apply']
  have hae : ∀ᵐ ω ∂P, ⌊(N ω (Icc 0 0)).toNNReal⌋₊ = 0 := by
    rw [ae_iff]; simpa only [Classical.not_not] using hzero
  filter_upwards [hae] with ω hω
  exact uniformizedSiteState_of_zero _ v₀ hω

/-- Almost surely under a Poisson random measure `N` with intensity `scheduleIntensityMeasure β T`,
every trajectory `t ↦ uniformizedSiteState (N ω) ξ v₀ t` is right-constant at every `s : ℝ`. -/
theorem ae_uniformizedSiteState_right_constant {S : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hint : IntervalIntegrable β volume 0 T)
    {N : Ω → Measure ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (scheduleIntensityMeasure β T)) :
    ∀ᵐ ω ∂P, ∀ (ξ : ℕ → S) (v₀ : S) (s : ℝ),
      ∃ δ > 0, ∀ t ∈ Icc s (s + δ),
        uniformizedSiteState (N ω) ξ v₀ t = uniformizedSiteState (N ω) ξ v₀ s := by
  have : IsFiniteMeasure (scheduleIntensityMeasure β T) :=
    isFiniteMeasure_scheduleIntensityMeasure hT hint
  have hfin : ∀ᵐ ω ∂P, N ω Set.univ < ∞ :=
    hN.ae_lt_top MeasurableSet.univ (measure_lt_top _ Set.univ)
  have hintVal : ∀ᵐ ω ∂P, (N ω).IsIntegerValued := hN.ae_isIntegerValued
  filter_upwards [hfin, hintVal] with ω hω_fin hω_int ξ v₀ s
  have hanti : Antitone (fun n : ℕ ↦ Ioc s (s + 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
    Ioc_subset_Ioc_right (by gcongr)
  have hinter : (⋂ n : ℕ, Ioc s (s + 1 / ((n : ℝ) + 1))) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro x hx
    simp only [mem_iInter, mem_Ioc] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (hx 0).1)
    linarith [(hx n).2]
  have hne_top : N ω (Ioc s (s + 1 / ((0 : ℕ) + 1 : ℝ))) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
  have htend : Filter.Tendsto (fun n : ℕ ↦ N ω (Ioc s (s + 1 / ((n : ℝ) + 1))))
      Filter.atTop (nhds 0) := by
    have htend0 := MeasureTheory.tendsto_measure_iInter_atTop
      (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, hne_top⟩
    rwa [hinter, measure_empty] at htend0
  obtain ⟨n, hn⟩ := (htend.eventually (eventually_lt_nhds zero_lt_one)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun t ht ↦ ?_⟩
  have hzero : N ω (Ioc s t) = 0 := by
    by_contra hne
    exact absurd ((hω_int.one_le_apply hne).trans (measure_mono (Ioc_subset_Ioc_right ht.2)))
      (not_le_of_gt hn)
  exact uniformizedSiteState_eq_of_measure_Ioc_eq_zero ξ v₀ ht.1 hzero

private noncomputable def stepFactor (S : Type*) [Fintype S] [DecidableEq S]
    (r : ℕ) (u w : S) : ℝ≥0∞ :=
  if r = 0 then (if u = w then 1 else 0) else (Fintype.card S : ℝ≥0∞)⁻¹

private theorem unifResetLaw_siteIndexSelect_eq_stepFactor {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S] (r : ℕ) (u w : S) :
    unifResetLaw S {ξ : ℕ → S | siteIndexSelect u (r, ξ) = w} = stepFactor S r u w := by
  rw [infinitePi_uniform_siteIndexSelect_singleton]; cases r <;> simp [stepFactor]

private theorem sum_Iic_castSucc {m : ℕ} (k : Fin (m + 2) → ℕ) (j : Fin (m + 1)) :
    ∑ i ∈ Finset.Iic j.castSucc, k i = ∑ i ∈ Finset.Iic j, k i.castSucc := by
  symm
  refine Finset.sum_bij (fun i _ ↦ i.castSucc) (fun i hi ↦ Finset.mem_Iic.mpr
    (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hi)))
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
    (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  have hle : i.val ≤ j.val := Fin.le_def.mp (Finset.mem_Iic.mp hi)
  exact ⟨⟨i.val, Nat.lt_of_le_of_lt hle j.isLt⟩, Finset.mem_Iic.mpr hle, rfl⟩

private theorem unifResetLaw_fin_time {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] :
    ∀ (m : ℕ) (v₀ : S) (s : Fin (m + 1) → S) (k : Fin (m + 1) → ℕ),
      unifResetLaw S
          {ξ : ℕ → S |
            ∀ j : Fin (m + 1), siteIndexSelect v₀ (∑ i ∈ Finset.Iic j, k i, ξ) = s j} =
        stepFactor S (k 0) v₀ (s 0) *
          ∏ j : Fin m, stepFactor S (k j.succ) (s j.castSucc) (s j.succ) := by
  intro m
  induction m with
  | zero =>
    intro v₀ s k
    have hIic0 : Finset.Iic (0 : Fin 1) = {0} := by
      ext i; simp [Fin.fin_one_eq_zero i]
    have hset : {ξ : ℕ → S |
        ∀ j : Fin 1, siteIndexSelect v₀ (∑ i ∈ Finset.Iic j, k i, ξ) = s j} =
        {ξ : ℕ → S | siteIndexSelect v₀ (k 0, ξ) = s 0} := by
      ext ξ; simp [Fin.forall_fin_one, hIic0]
    rw [hset, unifResetLaw_siteIndexSelect_eq_stepFactor, Fin.prod_univ_zero, mul_one]
  | succ m ih =>
    intro v₀ s k
    let k' : Fin (m + 1) → ℕ := fun j ↦ k j.castSucc
    let s' : Fin (m + 1) → S := fun j ↦ s j.castSucc
    let M : ℕ := ∑ i ∈ Finset.Iic (Fin.last m), k' i
    let E_init : Set (ℕ → S) :=
      {ξ : ℕ → S | ∀ j : Fin (m + 1), siteIndexSelect v₀ (∑ i ∈ Finset.Iic j, k' i, ξ) = s' j}
    have hIic_univ : Finset.Iic (Fin.last (m + 1)) = Finset.univ := by
      ext i; simp [Fin.le_last]
    have hIic_univ' : Finset.Iic (Fin.last m) = Finset.univ := by
      ext i; simp [Fin.le_last]
    have hM_last : ∑ i ∈ Finset.Iic (Fin.last (m + 1)), k i = M + k (Fin.last (m + 1)) := by
      rw [hIic_univ, Fin.sum_univ_castSucc, ← hIic_univ']
    have hset : {ξ : ℕ → S |
        ∀ j : Fin (m + 2), siteIndexSelect v₀ (∑ i ∈ Finset.Iic j, k i, ξ) = s j} =
        E_init ∩ {ξ : ℕ → S | siteIndexSelect v₀ (M + k (Fin.last (m + 1)), ξ) =
          s (Fin.last (m + 1))} := by
      ext ξ
      simp only [mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨fun j ↦ ?_, hM_last ▸ h (Fin.last (m + 1))⟩,
        fun ⟨hinit, hlast⟩ j ↦ ?_⟩
      · simpa only [sum_Iic_castSucc] using h j.castSucc
      · induction j using Fin.lastCases with
        | last => exact hM_last.symm ▸ hlast
        | cast j' => simpa only [k', s', sum_Iic_castSucc] using hinit j'
    have hprod_split :
        (stepFactor S (k 0) v₀ (s 0) *
          ∏ j : Fin (m + 1), stepFactor S (k j.succ) (s j.castSucc) (s j.succ)) =
        (stepFactor S (k' 0) v₀ (s' 0) *
          ∏ j : Fin m, stepFactor S (k' j.succ) (s' j.castSucc) (s' j.succ)) *
          stepFactor S (k (Fin.last (m + 1))) (s (Fin.last m).castSucc)
            (s (Fin.last (m + 1))) := by
      rw [Fin.prod_univ_castSucc, ← mul_assoc]; rfl
    rw [hset, hprod_split, ← ih v₀ s' k']
    cases hk_last : k (Fin.last (m + 1)) with
    | zero =>
      by_cases hEq : s (Fin.last m).castSucc = s (Fin.last (m + 1))
      · have hinter : E_init ∩ {ξ : ℕ → S |
            siteIndexSelect v₀ (M + 0, ξ) = s (Fin.last (m + 1))} = E_init := by
          ext ξ
          simp only [mem_inter_iff, Set.mem_ofPred_eq, Nat.add_zero, and_iff_left_iff_imp]
          intro hξ; have hlast := hξ (Fin.last m); dsimp only [M, s'] at hlast ⊢
          exact hlast.trans hEq
        rw [hinter, show stepFactor S 0 (s (Fin.last m).castSucc) (s (Fin.last (m + 1))) = 1 by
          simp [stepFactor, hEq], mul_one]
      · have hinter : E_init ∩ {ξ : ℕ → S |
            siteIndexSelect v₀ (M + 0, ξ) = s (Fin.last (m + 1))} = ∅ := by
          ext ξ; simp only [mem_inter_iff, Set.mem_ofPred_eq, Nat.add_zero, mem_empty_iff_false,
            iff_false, not_and]
          intro hξ hlast; have hm := hξ (Fin.last m); dsimp only [M, s'] at hm
          exact hEq (hm.symm.trans hlast)
        rw [hinter, measure_empty, show stepFactor S 0 (s (Fin.last m).castSucc)
          (s (Fin.last (m + 1))) = 0 by simp [stepFactor, hEq], mul_zero]
    | succ r =>
      let N_last := M + (r + 1)
      have hlast_set : {ξ : ℕ → S |
          siteIndexSelect v₀ (M + (r + 1), ξ) = s (Fin.last (m + 1))} =
          {ξ : ℕ → S | ξ N_last = s (Fin.last (m + 1))} := by
        ext ξ; simp [siteIndexSelect, N_last]
      have hle_M (j : Fin (m + 1)) : ∑ i ∈ Finset.Iic j, k' i ≤ M :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr (Fin.le_last j))
      let B₀ : Set (Set.Iic M → S) := {η | ∀ j : Fin (m + 1),
        (if (∑ i ∈ Finset.Iic j, k' i) = 0 then v₀
          else η ⟨∑ i ∈ Finset.Iic j, k' i, hle_M j⟩) = s' j}
      let B₁ : Set (({N_last} : Set ℕ) → S) := {η | η ⟨N_last, rfl⟩ = s (Fin.last (m + 1))}
      have hB₀_eq : B₀ = ⋂ j : Fin (m + 1), {η : Set.Iic M → S |
          (if (∑ i ∈ Finset.Iic j, k' i) = 0 then v₀
            else η ⟨∑ i ∈ Finset.Iic j, k' i, hle_M j⟩) = s' j} := by
        ext η; simp [B₀]
      have hB₀ : MeasurableSet B₀ := by
        rw [hB₀_eq]
        refine MeasurableSet.iInter fun j ↦ ?_
        by_cases hz : (∑ i ∈ Finset.Iic j, k' i) = 0
        · have heq : {η : Set.Iic M → S |
              (if (∑ i ∈ Finset.Iic j, k' i) = 0 then v₀
                else η ⟨∑ i ∈ Finset.Iic j, k' i, hle_M j⟩) = s' j} =
              if v₀ = s' j then Set.univ else ∅ := by
            ext η; simp [hz]
          rw [heq]; split_ifs <;> simp
        · have heq : {η : Set.Iic M → S |
              (if (∑ i ∈ Finset.Iic j, k' i) = 0 then v₀
                else η ⟨∑ i ∈ Finset.Iic j, k' i, hle_M j⟩) = s' j} =
              (fun η : Set.Iic M → S ↦ η ⟨∑ i ∈ Finset.Iic j, k' i, hle_M j⟩) ⁻¹' {s' j} := by
            ext η; simp [hz]
          rw [heq]; exact (measurable_pi_apply _) (measurableSet_singleton (s' j))
      have hB₁_eq : B₁ = (fun η : ({N_last} : Set ℕ) → S ↦
            η ⟨N_last, mem_singleton N_last⟩) ⁻¹' {s (Fin.last (m + 1))} := by
        ext η; simp [B₁]
      have hB₁ : MeasurableSet B₁ :=
        hB₁_eq ▸ (measurable_pi_apply _) (measurableSet_singleton (s (Fin.last (m + 1))))
      have hE₀ : E_init = (fun ξ : ℕ → S ↦ (Set.Iic M).domRestrict ξ) ⁻¹' B₀ := by
        ext ξ; simp [E_init, B₀, siteIndexSelect]
      have hE₁ : {ξ : ℕ → S | ξ N_last = s (Fin.last (m + 1))} =
          (fun ξ : ℕ → S ↦ ({N_last} : Set ℕ).domRestrict ξ) ⁻¹' B₁ := by
        ext ξ; simp [B₁]
      have hdisj : Disjoint (Set.Iic M) ({N_last} : Set ℕ) :=
        Set.disjoint_singleton_right.mpr (by change ¬(M + (r + 1) ≤ M); omega)
      have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S)) hdisj
      rw [hlast_set, hE₀, hE₁, indepFun_iff_measure_inter_preimage_eq_mul.mp hind B₀ B₁ hB₀ hB₁,
        ← hE₀, ← hE₁, infinitePi_uniform_eval_singleton N_last (s (Fin.last (m + 1)))]
      simp [stepFactor]; rfl

private theorem lintegral_poisson_stepFactor {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (q : ℝ≥0) (u w : S) :
    ∫⁻ n : ℕ, stepFactor S n u w ∂(poissonMeasure q) =
      ENNReal.ofReal (NormedSpace.exp ((q : ℝ) • uniformTokGenerator S) u w) := by
  have h1 : ∫⁻ n : ℕ, stepFactor S n u w ∂(poissonMeasure q) =
      ((poissonMeasure q).prod (unifResetLaw S)) {p : ℕ × (ℕ → S) | siteIndexSelect u p = w} := by
    change _ = ((poissonMeasure q).prod (unifResetLaw S)) (siteIndexSelect u ⁻¹' {w})
    rw [Measure.prod_apply ((measurable_siteIndexSelect u) (measurableSet_singleton w))]
    exact lintegral_congr fun n ↦ (unifResetLaw_siteIndexSelect_eq_stepFactor n u w).symm
  rw [h1, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    prod_poisson_infinitePi_siteIndexSelect_real, (kernel_algebraic_identities (q : ℝ) u w).1,
    (kernel_algebraic_identities (q : ℝ) u w).2]

private theorem pi_poisson_infinitePi_siteIndexSelect_fin_time {S : Type*} [Fintype S]
    [DecidableEq S] [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {m : ℕ} (r : Fin (m + 1) → ℝ≥0) (v₀ : S) (s : Fin (m + 1) → S) :
    ((Measure.pi fun i : Fin (m + 1) ↦ poissonMeasure (r i)).prod (unifResetLaw S)).real
        {q : (Fin (m + 1) → ℕ) × (ℕ → S) |
          ∀ j : Fin (m + 1), siteIndexSelect v₀ (∑ i ∈ Finset.Iic j, q.1 i, q.2) = s j} =
      NormedSpace.exp ((r 0 : ℝ) • uniformTokGenerator S) v₀ (s 0) *
        ∏ j : Fin m, NormedSpace.exp ((r j.succ : ℝ) • uniformTokGenerator S)
          (s j.castSucc) (s j.succ) := by
  let E : Set ((Fin (m + 1) → ℕ) × (ℕ → S)) :=
    {q | ∀ j : Fin (m + 1), siteIndexSelect v₀ (∑ i ∈ Finset.Iic j, q.1 i, q.2) = s j}
  have hE_eq : E = ⋂ j : Fin (m + 1),
      ((siteIndexSelect v₀) ∘ (fun q : (Fin (m + 1) → ℕ) × (ℕ → S) ↦
        (∑ i ∈ Finset.Iic j, q.1 i, q.2))) ⁻¹' {s j} := by
    ext q; simp [E]
  have hE_meas : MeasurableSet E := hE_eq ▸ MeasurableSet.iInter fun j ↦
    ((measurable_siteIndexSelect v₀).comp
      ((Finset.measurable_sum (Finset.Iic j) fun i _ ↦
        (measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd))
      (measurableSet_singleton (s j))
  let f : Fin (m + 1) → ℕ → ℝ≥0∞ :=
    Fin.cons (fun n ↦ stepFactor S n v₀ (s 0))
      (fun j n ↦ stepFactor S n (s j.castSucc) (s j.succ))
  have hprod : ((Measure.pi fun i : Fin (m + 1) ↦ poissonMeasure (r i)).prod (unifResetLaw S)) E =
      ENNReal.ofReal (NormedSpace.exp ((r 0 : ℝ) • uniformTokGenerator S) v₀ (s 0)) *
        ∏ j : Fin m, ENNReal.ofReal
          (NormedSpace.exp ((r j.succ : ℝ) • uniformTokGenerator S) (s j.castSucc) (s j.succ)) := by
    rw [Measure.prod_apply hE_meas]
    have hcongr : (fun k : Fin (m + 1) → ℕ ↦ unifResetLaw S (Prod.mk k ⁻¹' E)) =
        fun k ↦ ∏ i : Fin (m + 1), f i (k i) := funext fun k ↦ by
      change unifResetLaw S
        {ξ | ∀ j : Fin (m + 1), siteIndexSelect v₀ (∑ i ∈ Finset.Iic j, k i, ξ) = s j} = _
      rw [unifResetLaw_fin_time m v₀ s k, Fin.prod_univ_succ]; simp [f]
    rw [hcongr, TauCeti.lintegral_fintype_prod_eq_prod (fun i ↦ poissonMeasure (r i))
        fun _ ↦ Measurable.of_discrete, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, f, lintegral_poisson_stepFactor]
  have hexp_nn (q : ℝ≥0) (u w : S) :
      0 ≤ NormedSpace.exp ((q : ℝ) • uniformTokGenerator S) u w := by
    rw [← (kernel_algebraic_identities (q : ℝ) u w).2,
      (kernel_algebraic_identities (q : ℝ) u w).2]
    exact (Matrix.isStochasticMatrix_exp_smul isMarkovGenerator_uniformTokGenerator q.coe_nonneg).1
      u w
  rw [measureReal_def, hprod, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (hexp_nn (r 0) v₀ (s 0))]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦
    ENNReal.toReal_ofReal (hexp_nn (r j.succ) (s j.castSucc) (s j.succ))

/-- General finite-dimensional cylinder factorization implies the multi-time Markov property. -/
theorem markovCylinder_of_finTime {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {T : ℝ} {X : ℝ → Ω → α} (hX : ∀ r ∈ Icc 0 T, AEMeasurable (X r) P)
    {μ₀ : ℝ → α → ℝ} {K : ℝ → ℝ → Matrix α α ℝ}
    (hfin : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ) (_ : Monotone t) (_ : ∀ j, t j ∈ Icc 0 T)
      (s : Fin (m + 1) → α),
      P.real {ω | ∀ j : Fin (m + 1), X (t j) ω = s j} =
        μ₀ (t 0) (s 0) * ∏ j : Fin m, K (t j.castSucc) (t j.succ) (s j.castSucc) (s j.succ))
    {m : ℕ} {t : Fin (m + 1) → ℝ} (ht_mono : Monotone t) (ht_mem : ∀ j, t j ∈ Icc 0 T)
    {t_next : ℝ} (ht_le : t (Fin.last m) ≤ t_next) (ht_next : t_next ∈ Icc 0 T)
    (C : Set (Fin (m + 1) → α)) (u w : α) :
    P.real {ω | (fun j : Fin (m + 1) ↦ X (t j) ω) ∈ C ∧
        X (t (Fin.last m)) ω = u ∧ X t_next ω = w} =
      P.real {ω | (fun j : Fin (m + 1) ↦ X (t j) ω) ∈ C ∧ X (t (Fin.last m)) ω = u} *
        K (t (Fin.last m)) t_next u w := by
  classical
  cases nonempty_fintype α
  let F : Finset (Fin (m + 1) → α) := Finset.univ.filter (fun z ↦ z ∈ C ∧ z (Fin.last m) = u)
  let A (z : Fin (m + 1) → α) : Set Ω := {ω | ∀ j : Fin (m + 1), X (t j) ω = z j}
  let t' : Fin (m + 2) → ℝ := Fin.snoc t t_next
  let A' (z : Fin (m + 1) → α) : Set Ω :=
    {ω | ∀ j : Fin (m + 2), X (t' j) ω = Fin.snoc (α := fun _ ↦ α) z w j}
  have ht'_mono : Monotone t' := fun a b hab ↦ by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact le_rfl
      | cast b' => exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last b'))
    | cast a' =>
      induction b using Fin.lastCases with
      | last =>
        simpa only [t', Fin.snoc_castSucc, Fin.snoc_last] using
          (ht_mono (Fin.le_last a')).trans ht_le
      | cast b' =>
        simpa only [t', Fin.snoc_castSucc] using ht_mono (Fin.castSucc_le_castSucc_iff.mp hab)
  have ht'_mem : ∀ j, t' j ∈ Icc 0 T := fun j ↦ by
    induction j using Fin.lastCases with
    | last => simpa only [t', Fin.snoc_last] using ht_next
    | cast j' => simpa only [t', Fin.snoc_castSucc] using ht_mem j'
  have hA_meas (z : Fin (m + 1) → α) : NullMeasurableSet (A z) P := by
    have hset : A z = ⋂ j : Fin (m + 1), X (t j) ⁻¹' {z j} := by
      ext ω; simp [A]
    exact hset ▸ NullMeasurableSet.iInter fun j ↦
      (hX (t j) (ht_mem j)).nullMeasurableSet_preimage (measurableSet_singleton (z j))
  have hA'_meas (z : Fin (m + 1) → α) : NullMeasurableSet (A' z) P := by
    have hset : A' z = ⋂ j : Fin (m + 2), X (t' j) ⁻¹' {Fin.snoc (α := fun _ ↦ α) z w j} := by
      ext ω; simp [A']
    exact hset ▸ NullMeasurableSet.iInter fun j ↦
      (hX (t' j) (ht'_mem j)).nullMeasurableSet_preimage (measurableSet_singleton _)
  have hA_disj : Set.Pairwise (F : Set (Fin (m + 1) → α)) (Function.onFun (AEDisjoint P) A) :=
    fun z₁ _ z₂ _ hne ↦ Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω h₁ h₂ ↦
      hne (funext fun j ↦ (Set.mem_ofPred.mp h₁ j).symm.trans (Set.mem_ofPred.mp h₂ j)))
  have hA'_disj : Set.Pairwise (F : Set (Fin (m + 1) → α)) (Function.onFun (AEDisjoint P) A') :=
    fun z₁ _ z₂ _ hne ↦ Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω h₁ h₂ ↦
      hne (funext fun j ↦
        (by simpa [t'] using Set.mem_ofPred.mp h₁ j.castSucc : X (t j) ω = z₁ j).symm.trans
        (by simpa [t'] using Set.mem_ofPred.mp h₂ j.castSucc)))
  have hmemF (z : Fin (m + 1) → α) : z ∈ F ↔ z ∈ C ∧ z (Fin.last m) = u := by simp [F]
  have hA_iff (z : Fin (m + 1) → α) (ω : Ω) : ω ∈ A z ↔ ∀ j : Fin (m + 1), X (t j) ω = z j :=
    Iff.rfl
  have hA'_iff (z : Fin (m + 1) → α) (ω : Ω) :
      ω ∈ A' z ↔ (∀ j : Fin (m + 1), X (t j) ω = z j) ∧ X t_next ω = w := by
    simp only [A', Set.mem_ofPred_eq, Fin.forall_fin_succ', t', Fin.snoc_castSucc, Fin.snoc_last]
  have hUnion : {ω | (fun j : Fin (m + 1) ↦ X (t j) ω) ∈ C ∧ X (t (Fin.last m)) ω = u} =
      ⋃ z ∈ F, A z := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, exists_prop, hmemF, hA_iff]
    exact ⟨fun ⟨hC, hu⟩ ↦ ⟨fun j ↦ X (t j) ω, ⟨hC, hu⟩, fun _ ↦ rfl⟩,
      fun ⟨z, ⟨hC, hu⟩, hz⟩ ↦
        ⟨(funext hz : (fun j ↦ X (t j) ω) = z) ▸ hC, (hz (Fin.last m)).trans hu⟩⟩
  have hUnion' : {ω | (fun j : Fin (m + 1) ↦ X (t j) ω) ∈ C ∧
      X (t (Fin.last m)) ω = u ∧ X t_next ω = w} = ⋃ z ∈ F, A' z := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, exists_prop, hmemF, hA'_iff]
    exact ⟨fun ⟨hC, hu, hw⟩ ↦ ⟨fun j ↦ X (t j) ω, ⟨hC, hu⟩, fun _ ↦ rfl, hw⟩,
      fun ⟨z, ⟨hC, hu⟩, hz, hw⟩ ↦
        ⟨(funext hz : (fun j ↦ X (t j) ω) = z) ▸ hC, (hz (Fin.last m)).trans hu, hw⟩⟩
  have hstep (z : Fin (m + 1) → α) (hz : z ∈ F) :
      P.real (A' z) = P.real (A z) * K (t (Fin.last m)) t_next u w := by
    have hzu : z (Fin.last m) = u := (Finset.mem_filter.mp hz).2.2
    rw [show P.real (A' z) = μ₀ (t' 0) (Fin.snoc (α := fun _ ↦ α) z w 0) * ∏ j : Fin (m + 1),
        K (t' j.castSucc) (t' j.succ) (Fin.snoc (α := fun _ ↦ α) z w j.castSucc)
          (Fin.snoc (α := fun _ ↦ α) z w j.succ) from
      hfin (m + 1) t' ht'_mono ht'_mem (Fin.snoc (α := fun _ ↦ α) z w),
      Fin.prod_univ_castSucc, ← mul_assoc]
    simp only [t', Fin.snoc_apply_zero, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last,
      Fin.snoc_last, hzu]
    rw [← hfin m t ht_mono ht_mem z]
  rw [hUnion, hUnion', measureReal_def, measureReal_def,
    measure_biUnion_finset₀ hA'_disj (fun z _ ↦ hA'_meas z),
    measure_biUnion_finset₀ hA_disj (fun z _ ↦ hA_meas z),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
  simp_rw [← measureReal_def]
  rw [Finset.sum_congr rfl fun z hz ↦ hstep z hz, ← Finset.sum_mul]

/-- Multi-time finite-dimensional CTMC cylinder law for `uniformizedSiteState`: for any `m : ℕ`,
monotone times `t : Fin (m + 1) → ℝ` in `[0, T]`, and states `s : Fin (m + 1) → S`, the joint
probability equals the product of the uniformized per-site transition kernels
`NormedSpace.exp ((∫ r in s..t, β r) • uniformTokGenerator S)`. -/
theorem uniformizedSiteState_fin_time_measureReal_eq {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ r ∈ Icc 0 T, 0 ≤ β r) (hint : IntervalIntegrable β volume 0 T) {N : Ω → Measure ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (scheduleIntensityMeasure β T))
    {ξ : ℕ → Ω → S} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (Measure.uniformOfFinset (Finset.univ : Finset S)) P)
    (hindep : IndepFun N (fun ω k ↦ ξ k ω) P) (v₀ : S) {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht_mono : Monotone t) (ht_mem : ∀ j, t j ∈ Icc 0 T) (s : Fin (m + 1) → S) :
    P.real {ω | ∀ j : Fin (m + 1), uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ (t j) = s j} =
      NormedSpace.exp ((∫ r in (0 : ℝ)..t 0, β r) • uniformTokGenerator S) v₀ (s 0) *
        ∏ j : Fin m, NormedSpace.exp ((∫ r in t j.castSucc..t j.succ, β r) •
          uniformTokGenerator S) (s j.castSucc) (s j.succ) := by
  let Λ := scheduleIntensityMeasure β T
  let B : Fin (m + 1) → Set ℝ :=
    Fin.cases (Icc 0 (t 0)) (fun j ↦ Ioc (t j.castSucc) (t j.succ))
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
    induction i using Fin.cases with
    | zero => exact measurableSet_Icc
    | succ j => exact measurableSet_Ioc
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j' =>
        simp only [B, Fin.cases_zero, Fin.cases_succ]
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
          absurd ((hx₁.2.trans (ht_mono (Fin.zero_le j'.castSucc))).trans_lt hx₂.1) (lt_irrefl x)
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        simp only [B, Fin.cases_zero, Fin.cases_succ]
        exact Set.disjoint_right.mpr fun x hx₁ hx₂ ↦
          absurd ((hx₁.2.trans (ht_mono (Fin.zero_le i'.castSucc))).trans_lt hx₂.1) (lt_irrefl x)
      | succ j' =>
        simp only [B, Fin.cases_succ]
        rcases lt_or_gt_of_ne (fun h ↦ hij (congrArg Fin.succ h)) with hlt | hlt
        · have hle : i'.succ ≤ j'.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
          exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
            absurd ((hx₁.2.trans (ht_mono hle)).trans_lt hx₂.1) (lt_irrefl x)
        · have hle : j'.succ ≤ i'.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
          exact Set.disjoint_right.mpr fun x hx₁ hx₂ ↦
            absurd ((hx₁.2.trans (ht_mono hle)).trans_lt hx₂.1) (lt_irrefl x)
  have hB_fin : ∀ i, Λ (B i) < ∞ := fun i ↦ by
    induction i using Fin.cases with
    | zero =>
      simp only [B, Fin.cases_zero]
      exact (scheduleIntensityMeasure_Icc hT hnn hint le_rfl (ht_mem 0).1 (ht_mem 0).2) ▸
        ENNReal.ofReal_lt_top
    | succ j =>
      simp only [B, Fin.cases_succ]
      exact (scheduleIntensityMeasure_Ioc hT hnn hint (ht_mem j.castSucc).1
        (ht_mono j.castSucc_le_succ) (ht_mem j.succ).2) ▸ ENNReal.ofReal_lt_top
  have hΛ_t_fin (j : Fin (m + 1)) : Λ (Icc 0 (t j)) < ∞ :=
    (scheduleIntensityMeasure_Icc hT hnn hint le_rfl (ht_mem j).1 (ht_mem j).2) ▸
      ENNReal.ofReal_lt_top
  have hN_sum (ω : Ω) : ∀ j : Fin (m + 1), N ω (Icc 0 (t j)) = ∑ i ∈ Finset.Iic j, N ω (B i) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have hIic0 : Finset.Iic (0 : Fin (m + 1)) = {0} := by ext i; simp
      simp [hIic0, B]
    | succ j' ih =>
      have hIic_succ : Finset.Iic j'.succ = insert j'.succ (Finset.Iic j'.castSucc) := by
        ext i; simp only [Finset.mem_Iic, Finset.mem_insert]
        constructor
        · intro h; rcases lt_or_eq_of_le h with hlt | heq
          · right; exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hlt)
          · left; exact heq
        · intro h; rcases h with rfl | hle
          · exact le_rfl
          · exact Fin.le_iff_val_le_val.mpr (Nat.le_succ_of_le hle)
      have hnot_mem : j'.succ ∉ Finset.Iic j'.castSucc :=
        Finset.mem_Iic.not.mpr (not_le_of_gt j'.castSucc_lt_succ)
      have hdisj_union : Disjoint (Icc 0 (t j'.castSucc)) (Ioc (t j'.castSucc) (t j'.succ)) :=
        Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.ne' (le_antisymm hx₁.2 hx₂.1.le)
      rw [hIic_succ, Finset.sum_insert hnot_mem, add_comm (N ω (B j'.succ)), ← ih]
      change N ω (Icc 0 (t j'.succ)) =
        N ω (Icc 0 (t j'.castSucc)) + N ω (Ioc (t j'.castSucc) (t j'.succ))
      rw [← measure_union hdisj_union measurableSet_Ioc,
        Icc_union_Ioc_eq_Icc (ht_mem j'.castSucc).1 (ht_mono j'.castSucc_le_succ)]
  let K : Ω → Fin (m + 1) → ℕ := fun ω i ↦ ⌊(N ω (B i)).toNNReal⌋₊
  let Ξ : Ω → ℕ → S := fun ω k ↦ ξ k ω
  let r : Fin (m + 1) → ℝ≥0 := fun i ↦ (Λ (B i)).toNNReal
  have hae_K : ∀ᵐ ω ∂P, ∀ i : Fin (m + 1), (K ω i : ℝ≥0∞) = N ω (B i) :=
    ae_all_iff.mpr fun i ↦ hN.ae_natCast_natFloor_eq (hB_meas i) (hB_fin i)
  have hae_t : ∀ᵐ ω ∂P, ∀ j : Fin (m + 1), (⌊(N ω (Icc 0 (t j))).toNNReal⌋₊ : ℝ≥0∞) =
      N ω (Icc 0 (t j)) :=
    ae_all_iff.mpr fun j ↦ hN.ae_natCast_natFloor_eq measurableSet_Icc (hΛ_t_fin j)
  let E : Set ((Fin (m + 1) → ℕ) × (ℕ → S)) :=
    {q | ∀ j : Fin (m + 1), siteIndexSelect v₀ (∑ i ∈ Finset.Iic j, q.1 i, q.2) = s j}
  have hE_eq : E = ⋂ j : Fin (m + 1),
      ((siteIndexSelect v₀) ∘ (fun q : (Fin (m + 1) → ℕ) × (ℕ → S) ↦
        (∑ i ∈ Finset.Iic j, q.1 i, q.2))) ⁻¹' {s j} := by
    ext q; simp [E]
  have hE_meas : MeasurableSet E := hE_eq ▸ MeasurableSet.iInter fun j ↦
    ((measurable_siteIndexSelect v₀).comp
      ((Finset.measurable_sum (Finset.Iic j) fun i _ ↦
        (measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd))
      (measurableSet_singleton (s j))
  have hae_set : ({ω | ∀ j : Fin (m + 1),
      uniformizedSiteState (N ω) (Ξ ω) v₀ (t j) = s j} : Set Ω) =ᵐ[P]
      {ω | (K ω, Ξ ω) ∈ E} := by
    filter_upwards [hae_K, hae_t] with ω hKω htω
    have hsum_eq (j : Fin (m + 1)) :
        ⌊(N ω (Icc 0 (t j))).toNNReal⌋₊ = ∑ i ∈ Finset.Iic j, K ω i :=
      Nat.cast_injective (R := ℝ≥0∞) (by
        rw [htω j, hN_sum ω j, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hKω i).symm)
    simp only [Set.mem_ofPred, uniformizedSiteState_apply, E, siteIndexSelect]
    refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
    · simpa only [← hsum_eq j] using h j
    · simpa only [hsum_eq j] using h j
  have hK_indep : iIndepFun (fun i ω ↦ K ω i) P :=
    (hN.iIndepFun hB_meas hB_fin hB_disj).comp (fun _ μ ↦ ⌊μ.toNNReal⌋₊)
      fun _ ↦ measurable_id.ennreal_toNNReal.nat_floor
  have hK_law : ∀ i, HasLaw (fun ω ↦ K ω i) (poissonMeasure (r i)) P :=
    fun i ↦ hN.hasLaw_natFloor (hB_meas i) (hB_fin i)
  have hK_pi : HasLaw K (Measure.pi fun i ↦ poissonMeasure (r i)) P :=
    hK_indep.hasLaw_pi hK_law
  have hΞ_law : HasLaw Ξ (unifResetLaw S) P :=
    hξ_indep.hasLaw_infinitePi hξ_law (aemeasurable_pi_iff.mpr fun k ↦ (hξ_law k).aemeasurable)
  have hjoint : HasLaw (fun ω ↦ (K ω, Ξ ω))
      ((Measure.pi fun i ↦ poissonMeasure (r i)).prod (unifResetLaw S)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hK_pi hΞ_law).mp
      (hindep.comp (Measurable.of_eval fun i ↦ measurable_natFloor_eval (hB_meas i)) measurable_id)
  have hr0_coe : (r 0 : ℝ) = ∫ u in (0 : ℝ)..t 0, β u := by
    change (Λ (Icc 0 (t 0))).toReal = _
    exact toReal_scheduleIntensityMeasure_Icc hT hnn hint (ht_mem 0)
  have hrsucc_coe (j : Fin m) : (r j.succ : ℝ) = ∫ u in t j.castSucc..t j.succ, β u := by
    change (Λ (Ioc (t j.castSucc) (t j.succ))).toReal = _
    rw [scheduleIntensityMeasure_Ioc hT hnn hint (ht_mem j.castSucc).1
      (ht_mono j.castSucc_le_succ) (ht_mem j.succ).2]
    exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (ht_mono j.castSucc_le_succ)
      fun u hu ↦ hnn u ⟨(ht_mem j.castSucc).1.trans hu.1, hu.2.trans (ht_mem j.succ).2⟩)
  rw [measureReal_congr hae_set, hjoint.measureReal_eq (p := (· ∈ E)) hE_meas]
  change ((Measure.pi fun i ↦ poissonMeasure (r i)).prod (unifResetLaw S)).real
      {q | ∀ j : Fin (m + 1), siteIndexSelect v₀ (∑ i ∈ Finset.Iic j, q.1 i, q.2) = s j} = _
  rw [pi_poisson_infinitePi_siteIndexSelect_fin_time r v₀ s, hr0_coe]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [hrsucc_coe j]

/-- Multi-time Markov cylinder property for `uniformizedSiteState`: conditional on any cylinder
event `C` of the trajectory at `t 0, …, t (Fin.last m)` and `X_{t (Fin.last m)} = u`, the
probability of transitioning to `w` at `t_next ≥ t (Fin.last m)` multiplies by
`NormedSpace.exp ((∫ r in t (Fin.last m)..t_next, β r) • uniformTokGenerator S) u w`. -/
theorem uniformizedSiteState_markov_property {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ r ∈ Icc 0 T, 0 ≤ β r) (hint : IntervalIntegrable β volume 0 T) {N : Ω → Measure ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (scheduleIntensityMeasure β T))
    {ξ : ℕ → Ω → S} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (Measure.uniformOfFinset (Finset.univ : Finset S)) P)
    (hindep : IndepFun N (fun ω k ↦ ξ k ω) P) (v₀ : S) {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht_mono : Monotone t) (ht_mem : ∀ j, t j ∈ Icc 0 T) {t_next : ℝ}
    (ht_le : t (Fin.last m) ≤ t_next) (ht_next : t_next ∈ Icc 0 T)
    (C : Set (Fin (m + 1) → S)) (u w : S) :
    P.real {ω | (fun j : Fin (m + 1) ↦ uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ (t j)) ∈ C ∧
        uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ (t (Fin.last m)) = u ∧
        uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ t_next = w} =
      P.real {ω | (fun j : Fin (m + 1) ↦
          uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ (t j)) ∈ C ∧
          uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ (t (Fin.last m)) = u} *
        NormedSpace.exp ((∫ r in t (Fin.last m)..t_next, β r) • uniformTokGenerator S) u w := by
  have hX : ∀ r ∈ Icc 0 T,
      AEMeasurable (fun ω ↦ uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ r) P := fun r _ ↦
    (measurable_uniformizedSiteState_prod r).comp_aemeasurable
      (hN.measurable.aemeasurable.prodMk
        ((aemeasurable_pi_iff.mpr fun k ↦ (hξ_law k).aemeasurable).prodMk aemeasurable_const))
  exact markovCylinder_of_finTime
    (X := fun r ω ↦ uniformizedSiteState (N ω) (fun k ↦ ξ k ω) v₀ r) hX
    (μ₀ := fun r x ↦ NormedSpace.exp ((∫ u in (0 : ℝ)..r, β u) • uniformTokGenerator S) v₀ x)
    (K := fun a b ↦ NormedSpace.exp ((∫ r in a..b, β r) • uniformTokGenerator S))
    (fun _ _ htm hm s ↦ uniformizedSiteState_fin_time_measureReal_eq hT hnn hint hN hξ_indep hξ_law
      hindep v₀ htm hm s) ht_mono ht_mem ht_le ht_next C u w

private theorem indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have h0 : (Prod.fst : α × β → α) ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by ext; simp
  have h1 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ univ := by ext; simp
  have h2 : (Prod.snd : α × β → β) ⁻¹' t = univ ×ˢ t := by ext; simp
  rw [h0, h1, h2]
  simp only [Measure.prod_prod, measure_univ, mul_one, one_mul]

private theorem iIndepFun_snd_eval {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    (Λ : Measure ℝ) [SigmaFinite Λ] :
    iIndepFun (fun k (q : Measure ℝ × (ℕ → S)) ↦ q.2 k) (Λ.poissonLaw.prod (unifResetLaw S)) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  have hpre : (⋂ i ∈ s, (fun q : Measure ℝ × (ℕ → S) ↦ q.2 i) ⁻¹' sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ s, (fun ξ : ℕ → S ↦ ξ i) ⁻¹' sets i) := by
    ext q; simp
  have hm_inter : MeasurableSet (⋂ i ∈ s, (fun ξ : ℕ → S ↦ ξ i) ⁻¹' sets i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
  have hind := iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S))) s (sets := sets) hsets
  rw [hpre, MeasureTheory.measurePreserving_snd.measure_preimage hm_inter.nullMeasurableSet, hind]
  exact Finset.prod_congr rfl fun i hi ↦
    (MeasureTheory.measurePreserving_snd.measure_preimage
      ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet).symm

/-- Canonical product-law evaluation for a single time `t ∈ [0, T]` on
`Λ.poissonLaw.prod (Measure.infinitePi fun _ ↦ Measure.uniformOfFinset Finset.univ)`. -/
theorem siteDrive_singleton_eq {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    (ht : t ∈ Icc 0 T) (v₀ w : S) :
    (((scheduleIntensityMeasure β T).poissonLaw).prod
        (Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S)))
        {q : Measure ℝ × (ℕ → S) | uniformizedSiteState q.1 q.2 v₀ t = w} =
      ENNReal.ofReal
        ((1 + (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)) • uniformTokGenerator S) v₀ w) := by
  let Λ := scheduleIntensityMeasure β T
  let μ := Λ.poissonLaw.prod (unifResetLaw S)
  have hN : TauCeti.Probability.IsPoissonRandomMeasure μ Prod.fst Λ :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).of_identDistrib measurable_fst
      ((HasLaw.id (μ := Λ.poissonLaw)).identDistrib MeasureTheory.measurePreserving_fst.hasLaw)
  have hξ_indep : iIndepFun (fun k (q : Measure ℝ × (ℕ → S)) ↦ q.2 k) μ :=
    iIndepFun_snd_eval Λ
  have hξ_law : ∀ k, HasLaw (fun q : Measure ℝ × (ℕ → S) ↦ q.2 k)
      (Measure.uniformOfFinset (Finset.univ : Finset S)) μ :=
    fun k ↦ ((measurePreserving_eval_infinitePi
      (μ := fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S)) k).comp
      MeasureTheory.measurePreserving_snd).hasLaw
  have hindep : IndepFun (Prod.fst : Measure ℝ × (ℕ → S) → Measure ℝ) (fun q k ↦ q.2 k) μ :=
    indepFun_fst_snd_prod Λ.poissonLaw (unifResetLaw S)
  have heq := uniformizedSiteState_measureReal_eq hT hnn hint hN hξ_indep hξ_law hindep v₀ w ht
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, heq.1, heq.2.1]

/-- Canonical product-law multi-time cylinder evaluation on
`Λ.poissonLaw.prod (Measure.infinitePi fun _ ↦ Measure.uniformOfFinset Finset.univ)`. -/
theorem siteDrive_fin_time_eq {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ s ∈ Icc 0 T, 0 ≤ β s) (hint : IntervalIntegrable β volume 0 T)
    {m : ℕ} {t : Fin (m + 1) → ℝ} (ht_mono : Monotone t) (ht_mem : ∀ j, t j ∈ Icc 0 T)
    (v₀ : S) (s : Fin (m + 1) → S) :
    (((scheduleIntensityMeasure β T).poissonLaw).prod
        (Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S)))
        {q : Measure ℝ × (ℕ → S) |
          ∀ j : Fin (m + 1), uniformizedSiteState q.1 q.2 v₀ (t j) = s j} =
      ENNReal.ofReal
        (NormedSpace.exp ((∫ r in (0 : ℝ)..t 0, β r) • uniformTokGenerator S) v₀ (s 0) *
          ∏ j : Fin m, NormedSpace.exp ((∫ r in t j.castSucc..t j.succ, β r) •
            uniformTokGenerator S) (s j.castSucc) (s j.succ)) := by
  let Λ := scheduleIntensityMeasure β T
  let μ := Λ.poissonLaw.prod (unifResetLaw S)
  have hN : TauCeti.Probability.IsPoissonRandomMeasure μ Prod.fst Λ :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).of_identDistrib measurable_fst
      ((HasLaw.id (μ := Λ.poissonLaw)).identDistrib MeasureTheory.measurePreserving_fst.hasLaw)
  have hξ_indep : iIndepFun (fun k (q : Measure ℝ × (ℕ → S)) ↦ q.2 k) μ :=
    iIndepFun_snd_eval Λ
  have hξ_law : ∀ k, HasLaw (fun q : Measure ℝ × (ℕ → S) ↦ q.2 k)
      (Measure.uniformOfFinset (Finset.univ : Finset S)) μ :=
    fun k ↦ ((measurePreserving_eval_infinitePi
      (μ := fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset S)) k).comp
      MeasureTheory.measurePreserving_snd).hasLaw
  have hindep : IndepFun (Prod.fst : Measure ℝ × (ℕ → S) → Measure ℝ) (fun q k ↦ q.2 k) μ :=
    indepFun_fst_snd_prod Λ.poissonLaw (unifResetLaw S)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
    uniformizedSiteState_fin_time_measureReal_eq hT hnn hint hN hξ_indep hξ_law hindep v₀
      ht_mono ht_mem s]

end PoissonUniformization

end Papers.arxiv_2605_17232
