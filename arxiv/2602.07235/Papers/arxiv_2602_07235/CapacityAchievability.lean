module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07235.Defs

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Achievability of Multi-Bit Watermarking Capacity (Theorem 4.1)

Proves `singleLetterCapacity P_Q Q ≤ watermarkOperationalCapacity P_Q Q` from Theorem 4.1
(`mydraft.tex:368-376`, Appendix C `mydraft.tex:675-698`) of `arXiv:2602.07235v2`.

## Main declarations

- `singleLetterMI_eq_shannonEntropy_sub_integral`, `singleLetterMI_le_logb_card`,
  `bddAbove_singleLetterMI`, `singleLetterCapacity_nonneg`: entropy formula and `log₂ |X|` bound.
- `isAchievableWatermarkRate_of_lt_singleLetterMI`, `isAchievableWatermarkRate_le_logb_card`,
  `bddAbove_isAchievableWatermarkRate`, `singleLetterCapacity_le_watermarkOperationalCapacity`:
  operational achievability bound `R_cap^{single-letter} ≤ R_cap^{op}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory ProbabilityTheory Set InformationTheory Filter
open scoped BigOperators ENNReal NNReal Topology

universe u v

section Helpers

private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hb)

private lemma measurable_prod_of_finite {W X γ : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace W] [MeasurableSpace γ]
    {g : W × X → γ} (hg : ∀ a : X, Measurable (fun w ↦ g (w, a))) : Measurable g :=
  fun s hs ↦ (by ext ⟨w, a⟩; simp : g ⁻¹' s = ⋃ a, {w | g (w, a) ∈ s} ×ˢ {a}) ▸
    MeasurableSet.iUnion fun a ↦ (hs.preimage (hg a)).prod (measurableSet_singleton a)

private lemma measure_inter_fiber_sum {α β : Type*} [Fintype β] [MeasurableSpace α]
    (μ : Measure α) (f : α → β) (hf : ∀ b, MeasurableSet {a | f a = b})
    {E : Set α} (hE : MeasurableSet E) : ∑ b : β, μ (E ∩ {a | f a = b}) = μ E := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset β) fun b ↦ E ∩ {a | f a = b} :=
    fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h (h₁.symm.trans h₂)
  rw [← measure_biUnion_finset hdisj fun b _ ↦ hE.inter (hf b),
    show (⋃ b ∈ (Finset.univ : Finset β), E ∩ {a | f a = b}) = E by ext; simp]

private lemma sum_condFiberProb_real {X Ω_Q : Type*} [Fintype X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (f : Ω_Q → X)
    (hf : ∀ a : X, MeasurableSet {ω : Ω_Q | f ω = a}) : ∑ a : X, P_Q.real {ω | f ω = a} = 1 := by
  have hr := congrArg ENNReal.toReal (measure_inter_fiber_sum P_Q f hf MeasurableSet.univ)
  simp only [Set.univ_inter, measure_univ, ENNReal.toReal_one] at hr
  rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P_Q _] at hr

private lemma channelFiber_prod_eq {X W Ω_Q : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace W] [MeasurableSpace Ω_Q]
    (P_W : Measure W) (P_Q : Measure Ω_Q) [SFinite P_W] [SFinite P_Q] (Q : Ω_Q → PMF X)
    (x_rule : W → PMF X → X) (hjoint : Measurable fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2))
    {E : Set W} (hE : MeasurableSet E) (a : X) :
    Measurable (fun ω ↦ P_W (E ∩ {w | x_rule w (Q ω) = a})) ∧
    ∫⁻ ω, P_W (E ∩ {w | x_rule w (Q ω) = a}) ∂P_Q = ∫⁻ w in E, P_Q {ω | x_rule w (Q ω) = a} ∂P_W ∧
    ((P_W.prod P_Q).map (fun p : W × Ω_Q ↦ (p.1, x_rule p.1 (Q p.2)))) (E ×ˢ {a}) =
      ∫⁻ w in E, P_Q {ω | x_rule w (Q ω) = a} ∂P_W := by
  let T : Set (W × Ω_Q) := {p | p.1 ∈ E ∧ x_rule p.1 (Q p.2) = a}
  have hT : MeasurableSet T :=
    (hE.preimage measurable_fst).inter ((measurableSet_singleton a).preimage hjoint)
  have h2 : (P_W.prod P_Q) T = ∫⁻ w in E, P_Q {ω | x_rule w (Q ω) = a} ∂P_W := by
    rw [Measure.prod_apply hT, ← lintegral_indicator hE]; refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]; exact congrArg P_Q (by ext; simp [T, hw])
    · rw [Set.indicator_of_notMem hw, show Prod.mk w ⁻¹' T = ∅ by ext; simp [T, hw],
        measure_empty]
  refine ⟨measurable_measure_prodMk_right hT, (Measure.prod_apply_symm hT).symm.trans h2, ?_⟩
  rwa [Measure.map_apply (measurable_fst.prodMk hjoint) (hE.prod (measurableSet_singleton a))]

private lemma integrable_sum_negMulLog {X W : Type*} [Fintype X] [MeasurableSpace W]
    (P_W : Measure W) [IsFiniteMeasure P_W] (k : W → X → ℝ)
    (hk : ∀ a, Measurable fun w ↦ k w a) (h0 : ∀ w a, 0 ≤ k w a) (h1 : ∀ w a, k w a ≤ 1) :
    Integrable (fun w ↦ ∑ a : X, Real.negMulLog (k w a)) P_W :=
  integrable_finsetSum _ fun a _ ↦ integrable_of_bounded P_W (C := 1)
    (Real.continuous_negMulLog.measurable.comp (hk a)) fun w ↦ by
      rw [Real.norm_of_nonneg (Real.negMulLog_nonneg (h0 w a) (h1 w a)), Real.negMulLog_def]
      dsimp only; linarith [Real.self_sub_one_le_mul_log (h0 w a), h0 w a]

private lemma uniformFintype_prod_apply {M : ℕ} [NeZero M] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {E : Set (Fin M × α)} (hE : MeasurableSet E) :
    ((PMF.uniformFintype (Fin M)).toMeasure.prod μ) E =
      ∑ m : Fin M, (M : ℝ≥0∞)⁻¹ * μ (Prod.mk m ⁻¹' E) := by
  rw [Measure.prod_apply hE, lintegral_fintype]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ m (measurableSet_singleton m),
    PMF.uniformFintype_apply, Fintype.card_fin, mul_comm]

end Helpers

section SingleLetterMIRepresentation

/-- Explicit Shannon-entropy minus conditional-entropy-integral representation of
`singleLetterMI P_W P_Q Q x_rule` for an arbitrary measurable space `W` satisfying
`IsValidChannelRule P_W Q x_rule`. -/
theorem singleLetterMI_eq_shannonEntropy_sub_integral
    {X W Ω_Q : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace W] [MeasurableSpace Ω_Q]
    {P_W : Measure W} {P_Q : Measure Ω_Q} [IsProbabilityMeasure P_Q]
    {Q : Ω_Q → PMF X} {x_rule : W → PMF X → X} (hvalid : IsValidChannelRule P_W Q x_rule) :
    singleLetterMI P_W P_Q Q x_rule =
      (shannonEntropyReal ((P_W.prod P_Q).map (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2))) -
        ∫ w, (∑ a : X, Real.negMulLog (P_Q.real {ω | x_rule w (Q ω) = a})) ∂P_W) /
        Real.log 2 := by
  classical
  rw [isValidChannelRule_def] at hvalid; obtain ⟨hPW, hjoint, _⟩ := hvalid
  have : IsProbabilityMeasure P_W := hPW
  let φ : W × Ω_Q → W × X := fun p ↦ (p.1, x_rule p.1 (Q p.2))
  have hφ : Measurable φ := measurable_fst.prodMk hjoint
  let ρ := (P_W.prod P_Q).map φ
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  have hρ_fst : ρ.fst = P_W := by
    rw [Measure.fst, Measure.map_map measurable_fst hφ]; exact Measure.fst_prod
  have hρ_snd : ρ.snd = (P_W.prod P_Q).map (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2)) := by
    rw [Measure.snd, Measure.map_map measurable_snd hφ]; rfl
  let k : W → X → ℝ := fun w a ↦ P_Q.real {ω | x_rule w (Q ω) = a}
  have hk_enn (a : X) : Measurable fun w ↦ P_Q {ω | x_rule w (Q ω) = a} :=
    measurable_measure_prodMk_left ((measurableSet_singleton a).preimage hjoint)
  have hk_m (a : X) : Measurable fun w ↦ k w a := ENNReal.measurable_toReal.comp (hk_enn a)
  have hρ_snd_a (a : X) : ρ.snd {a} = ∫⁻ w, P_Q {ω | x_rule w (Q ω) = a} ∂P_W := by
    have h := (channelFiber_prod_eq P_W P_Q Q x_rule hjoint MeasurableSet.univ a).2.2
    rw [Measure.restrict_univ] at h
    rw [← h, Measure.snd, Measure.map_apply measurable_snd (measurableSet_singleton a)]
    exact congrArg ρ (by ext; simp)
  let pX : X → ℝ := fun a ↦ (ρ.snd {a}).toReal
  have hpX0 {a : X} (ha0 : pX a = 0) : ρ.snd {a} = 0 :=
    ((ENNReal.toReal_eq_zero_iff (ρ.snd {a})).mp ha0).resolve_right (measure_ne_top ρ.snd _)
  let f : W × X → ℝ≥0∞ := fun p ↦ if pX p.2 = 0 then 0 else ENNReal.ofReal (k p.1 p.2 / pX p.2)
  have hf_meas : Measurable f := measurable_prod_of_finite fun a ↦ by
    by_cases ha : pX a = 0
    · simp only [f, ha, ↓reduceIte, measurable_const]
    · simp only [f, ha, ↓reduceIte]; exact ENNReal.measurable_ofReal.comp ((hk_m a).div_const _)
  have hρ_eq : ρ = (P_W.prod ρ.snd).withDensity f := by
    refine Measure.ext_prod fun {A} {B} hA _ ↦ ?_
    have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (· ∈ B) : Set X)
        fun a ↦ A ×ˢ ({a} : Set X) :=
      fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h (h₁.symm.trans h₂)
    rw [show A ×ˢ B = ⋃ a ∈ Finset.univ.filter (· ∈ B), A ×ˢ ({a} : Set X) by ext; simp,
      measure_biUnion_finset hdisj (fun _ _ ↦ hA.prod (measurableSet_singleton _)),
      measure_biUnion_finset hdisj (fun _ _ ↦ hA.prod (measurableSet_singleton _))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [withDensity_apply _ (hA.prod (measurableSet_singleton a)),
      setLIntegral_prod _ hf_meas.aemeasurable]
    simp_rw [show ∀ w, ∫⁻ x in ({a} : Set X), f (w, x) ∂ρ.snd = f (w, a) * ρ.snd {a} from
      fun w ↦ by rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
        smul_eq_mul, mul_comm]]
    by_cases ha0 : pX a = 0
    · simp_rw [show ∀ w, f (w, a) * ρ.snd {a} = 0 from fun w ↦ by simp [hpX0 ha0],
        lintegral_zero]
      exact le_antisymm ((measure_mono (Set.prod_mono_left (subset_univ A))).trans_eq <| by
        rw [show (Set.univ ×ˢ ({a} : Set X) : Set (W × X)) = Prod.snd ⁻¹' {a} by ext; simp,
          ← Measure.snd_apply (measurableSet_singleton a), hpX0 ha0]) zero_le
    · have hpos : 0 < pX a := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha0)
      simp_rw [show ∀ w, f (w, a) * ρ.snd {a} = P_Q {ω | x_rule w (Q ω) = a} from fun w ↦ by
        dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
        conv_lhs => arg 2; rw [← ENNReal.ofReal_toReal (measure_ne_top ρ.snd {a})]
        rw [← ENNReal.ofReal_mul (div_nonneg measureReal_nonneg hpos.le), div_mul_cancel₀ _ ha0]
        exact ENNReal.ofReal_toReal (measure_ne_top P_Q _)]
      exact (channelFiber_prod_eq P_W P_Q Q x_rule hjoint hA a).2.2
  have h_ac : ρ ≪ P_W.prod ρ.snd := by
    have h := withDensity_absolutelyContinuous (P_W.prod ρ.snd) f; rwa [← hρ_eq] at h
  have h_rn : ρ.rnDeriv (P_W.prod ρ.snd) =ᵐ[P_W.prod ρ.snd] f := by
    have h := Measure.rnDeriv_withDensity (P_W.prod ρ.snd) hf_meas; rwa [← hρ_eq] at h
  let C : ℝ := 1 + ∑ a : X, (pX a)⁻¹
  have hf_int : Integrable (fun p ↦ klFun (f p).toReal) (P_W.prod ρ.snd) := by
    refine integrable_of_bounded (P_W.prod ρ.snd) (C := 1 + C * Real.log C)
      (continuous_klFun.measurable.comp (ENNReal.measurable_toReal.comp hf_meas)) fun ⟨w, a⟩ ↦ ?_
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg), klFun_apply]
    have hft0 : 0 ≤ (f (w, a)).toReal := ENNReal.toReal_nonneg
    have hft_le : (f (w, a)).toReal ≤ C := by
      by_cases ha0 : pX a = 0
      · simp only [f, ha0, ↓reduceIte, ENNReal.toReal_zero]; positivity
      have hp : 0 < pX a := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha0)
      dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
        ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hp.le), div_eq_mul_inv]
      exact (le_add_of_le_of_nonneg ((mul_le_of_le_one_left (inv_nonneg.mpr hp.le)
        measureReal_le_one).trans (Finset.single_le_sum (f := fun x ↦ (pX x)⁻¹)
          (fun _ _ ↦ by positivity) (Finset.mem_univ a))) zero_le_one).trans_eq (add_comm _ _)
    have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
    rcases le_or_gt (f (w, a)).toReal 1 with h1 | h1
    · linarith [Real.mul_log_nonpos hft0 h1,
        mul_nonneg (by positivity : 0 ≤ C) (Real.log_nonneg hC1)]
    · linarith [mul_le_mul hft_le (Real.log_le_log (zero_lt_one.trans h1) hft_le)
        (Real.log_nonneg h1.le) (by positivity)]
  have hae_null : ∀ᵐ w ∂P_W, ∀ a : X, pX a = 0 → k w a = 0 := ae_all_iff.mpr fun a ↦ by
    by_cases ha0 : pX a = 0
    · filter_upwards [(lintegral_eq_zero_iff (hk_enn a)).mp (by rw [← hρ_snd_a a, hpX0 ha0])]
        with w hw _ using by simp [k, Measure.real, hw]
    · exact Eventually.of_forall fun _ h ↦ absurd h ha0
  have hsum_eq (w : W) (hw : ∀ a : X, pX a = 0 → k w a = 0) :
      ∑ a : X, pX a * klFun (f (w, a)).toReal =
        ∑ a : X, (k w a * (-Real.log (pX a)) - Real.negMulLog (k w a)) := by
    have hpt (a : X) : pX a * klFun (f (w, a)).toReal =
        (k w a * (-Real.log (pX a)) - Real.negMulLog (k w a)) + (pX a - k w a) := by
      by_cases ha0 : pX a = 0; · simp [ha0, hw a ha0]
      have hp : 0 < pX a := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha0)
      dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
        ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hp.le), klFun_apply]
      by_cases hk0 : k w a = 0
      · have hk0' : P_Q.real {ω | x_rule w (Q ω) = a} = 0 := hk0; simp [k, hk0']
      have hkpos : 0 < k w a := lt_of_le_of_ne measureReal_nonneg (Ne.symm hk0)
      rw [Real.log_div hkpos.ne' ha0, Real.negMulLog_def]; field_simp [ha0]; ring
    have hk_sum : ∑ a : X, k w a = 1 := sum_condFiberProb_real P_Q (fun ω ↦ x_rule w (Q ω)) fun a ↦
      (measurableSet_singleton a).preimage (hjoint.comp (measurable_const.prodMk measurable_id))
    have hp_sum : ∑ a : X, pX a = 1 := (Finset.sum_congr rfl fun a _ ↦ congrArg (ρ.snd.real ·)
      (by ext x; simp : ({a} : Set X) = {x | id x = a})).trans
      (sum_condFiberProb_real ρ.snd id fun a ↦ measurableSet_singleton a)
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp_sum, hk_sum,
      sub_self, add_zero]
  have hint_k (a : X) : Integrable (fun w ↦ k w a) P_W := integrable_of_bounded P_W (hk_m a)
    fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hmi_eq : (mutualInfo ρ).toReal =
      shannonEntropyReal ρ.snd - ∫ w, (∑ a : X, Real.negMulLog (k w a)) ∂P_W := by
    rw [mutualInfo_def, hρ_fst, toReal_klDiv_eq_integral_klFun h_ac,
      integral_congr_ae (h_rn.mono fun p hp ↦ by rw [hp]), integral_prod _ hf_int]
    have hprod_int : ∫ w, ∫ a, klFun (f (w, a)).toReal ∂ρ.snd ∂P_W =
        ∫ w, ((∑ a : X, k w a * (-Real.log (pX a))) - ∑ a : X, Real.negMulLog (k w a)) ∂P_W := by
      refine integral_congr_ae ?_; filter_upwards [hae_null] with w hw
      rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, Measure.real]
      change (∑ a : X, pX a * klFun (f (w, a)).toReal) = _
      rw [hsum_eq w hw, Finset.sum_sub_distrib]
    rw [hprod_int, integral_sub (integrable_finsetSum _ fun a _ ↦ (hint_k a).mul_const _)
        (integrable_sum_negMulLog P_W k hk_m (fun _ _ ↦ measureReal_nonneg)
          fun _ _ ↦ measureReal_le_one), integral_finsetSum _ fun a _ ↦ (hint_k a).mul_const _]
    have hk_int_eq (a : X) : ∫ w, k w a ∂P_W = pX a := by
      simp only [k, Measure.real]; rw [integral_toReal (hk_enn a).aemeasurable
        (Eventually.of_forall fun _ ↦ measure_lt_top P_Q _), ← hρ_snd_a a]
    congr 1; simp_rw [integral_mul_const, hk_int_eq, shannonEntropyReal_def, Real.negMulLog_def]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [pX, Measure.real]
  rw [singleLetterMI_def, mutualInfoRV_def]
  change (mutualInfo ρ).toReal / Real.log 2 = _; rw [hmi_eq, hρ_snd]

/-- Every valid single-letter channel rule satisfies `singleLetterMI P_W P_Q Q x_rule ≤ log₂ |X|`.
-/
theorem singleLetterMI_le_logb_card
    {X W Ω_Q : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace W] [MeasurableSpace Ω_Q]
    {P_W : Measure W} {P_Q : Measure Ω_Q} [IsProbabilityMeasure P_Q]
    {Q : Ω_Q → PMF X} {x_rule : W → PMF X → X} (hvalid : IsValidChannelRule P_W Q x_rule) :
    singleLetterMI P_W P_Q Q x_rule ≤ Real.logb 2 (Fintype.card X) := by
  have hvalid' := hvalid; rw [isValidChannelRule_def] at hvalid'
  obtain ⟨hPW, hjoint, _⟩ := hvalid'; have : IsProbabilityMeasure P_W := hPW
  let μX : Measure X := (P_W.prod P_Q).map (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2))
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hjoint.aemeasurable).mpr inferInstance
  rw [singleLetterMI_eq_shannonEntropy_sub_integral hvalid, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  have hcond_nn : 0 ≤ ∫ w, (∑ a : X, Real.negMulLog (P_Q.real {ω | x_rule w (Q ω) = a})) ∂P_W :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  linarith [shannonEntropyReal_le_log_card μX]

/-- The feasible set of single-letter mutual informations in `singleLetterCapacity` is bounded
above by `Real.logb 2 (Fintype.card X)`. -/
theorem bddAbove_singleLetterMI {X : Type u} {Ω_Q : Type v}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    BddAbove {r : ℝ | ∃ (W : Type u) (mW : MeasurableSpace W) (P_W : @Measure W mW)
      (x_rule : W → PMF X → X),
        @IsValidChannelRule X W Ω_Q _ mW _ P_W Q x_rule ∧
          r = @singleLetterMI X W Ω_Q _ mW _ P_W P_Q Q x_rule} := by
  let _ : Fintype X := Fintype.ofFinite X; refine ⟨Real.logb 2 (Fintype.card X), ?_⟩
  rintro r ⟨W, mW, P_W, x_rule, hvalid, rfl⟩
  exact @singleLetterMI_le_logb_card X W Ω_Q _ _ _ mW _ P_W P_Q _ Q x_rule hvalid

/-- `singleLetterCapacity P_Q Q` is nonnegative. -/
theorem singleLetterCapacity_nonneg {X : Type u} {Ω_Q : Type v}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω_Q]
    (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    0 ≤ singleLetterCapacity P_Q Q := by
  rw [singleLetterCapacity_def]
  by_cases hne : {r : ℝ | ∃ (W : Type u) (mW : MeasurableSpace W) (P_W : @Measure W mW)
      (x_rule : W → PMF X → X), @IsValidChannelRule X W Ω_Q _ mW _ P_W Q x_rule ∧
        r = @singleLetterMI X W Ω_Q _ mW _ P_W P_Q Q x_rule}.Nonempty
  · rcases hne with ⟨r, W, mW, P_W, x_rule, hvalid, rfl⟩
    exact (@singleLetterMI_nonneg X W Ω_Q _ mW _ P_W P_Q Q x_rule).trans
      (le_csSup (bddAbove_singleLetterMI P_Q Q) ⟨W, mW, P_W, x_rule, hvalid, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

end SingleLetterMIRepresentation

section GridDiscretization

private noncomputable def gridIdx (M : ℕ) (y : ℝ) : ℕ := min (M - 1) ⌊(M : ℝ) * y⌋₊

private lemma gridIdx_bounds {M : ℕ} (hM : 0 < M) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (gridIdx M y : ℝ) / M ≤ y ∧ y ≤ ((gridIdx M y : ℝ) + 1) / M := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMy0 : 0 ≤ (M : ℝ) * y := mul_nonneg hM0.le hy0
  rw [div_le_iff₀ hM0, le_div_iff₀ hM0]; rcases lt_or_ge ⌊(M : ℝ) * y⌋₊ (M - 1) with hlt | hge
  · rw [gridIdx, min_eq_right hlt.le]
    exact ⟨by linarith [Nat.floor_le hMy0], by linarith [(Nat.lt_floor_add_one ((M : ℝ) * y)).le]⟩
  · rw [gridIdx, min_eq_left hge]
    have hlo : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) * y := (Nat.le_floor_iff hMy0).mp hge
    have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = M := by exact_mod_cast Nat.sub_add_cancel hM
    exact ⟨by linarith, by rw [hm1]; nlinarith⟩

private lemma sum_subtype_pos_eq {α β : Type*} [Fintype α] [AddCommMonoid β] (p : α → Prop)
    [DecidablePred p] (g : α → β) (hzero : ∀ a, ¬ p a → g a = 0) :
    (∑ c : {a : α // p a}, g c.1) = ∑ a : α, g a := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) g]
  have hz : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ p a), g a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ hzero a (Finset.mem_filter.mp ha).2
  simpa [hz] using Finset.sum_filter_add_sum_filter_not Finset.univ p g

private lemma exists_gridChannel_of_lt_singleLetterMI
    {X W Ω_Q : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace W] [MeasurableSpace Ω_Q]
    {P_W : Measure W} {P_Q : Measure Ω_Q} [IsProbabilityMeasure P_Q]
    {Q : Ω_Q → PMF X} {x_rule : W → PMF X → X} (hvalid : IsValidChannelRule P_W Q x_rule)
    {R : ℝ} (hR : R < singleLetterMI P_W P_Q Q x_rule) :
    ∃ (K : ℕ) (_ : NeZero K) (pC : PMF (Fin K)) (qB : Fin K → PMF X → PMF X)
      (Ke : DiscreteChannel (Fin K) X),
      (∀ (q : PMF X) (a : X), ∑ j : Fin K, pC j * qB j q a = q a) ∧
      (∀ (j : Fin K) (a : X), Measurable fun ω ↦ (qB j (Q ω) a).toReal) ∧
      (∀ (j : Fin K) (a : X), ∫⁻ ω, qB j (Q ω) a ∂P_Q = Ke j a) ∧
      R < channelMutualInfo pC Ke := by
  classical
  rw [isValidChannelRule_def] at hvalid; obtain ⟨hPW, hjoint, hmarg⟩ := hvalid
  have : IsProbabilityMeasure P_W := hPW
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  let ε : ℝ := singleLetterMI P_W P_Q Q x_rule - R
  have huc := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous
    Real.continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε * Real.log 2 / (2 * Fintype.card X)) (by positivity)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h ↦ by
    have : 0 < (1 : ℝ) / δ := by positivity
    linarith [show (M : ℝ) = 0 by simp [h]]
  have hM_inv : (1 : ℝ) / M < δ :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr (by linarith [(div_lt_iff₀ hδ_pos).mp hM_gt])
  let k : W → X → ℝ := fun w a ↦ P_Q.real {ω | x_rule w (Q ω) = a}
  have hk_enn (a : X) : Measurable fun w ↦ P_Q {ω | x_rule w (Q ω) = a} :=
    measurable_measure_prodMk_left ((measurableSet_singleton a).preimage hjoint)
  have hk_m (a : X) : Measurable fun w ↦ k w a := ENNReal.measurable_toReal.comp (hk_enn a)
  let b : W → (X → Fin M) := fun w a ↦
    ⟨gridIdx M (k w a), Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)⟩
  have hb_m : Measurable b := measurable_pi_iff.mpr fun a ↦ (Measurable.of_discrete (f := fun
      m : ℕ ↦ (⟨min (M - 1) m, Nat.lt_of_le_of_lt (min_le_left _ _)
        (Nat.sub_lt hM_pos zero_lt_one)⟩ : Fin M))).comp
      (Measurable.nat_floor (measurable_const.mul (hk_m a)))
  let Er : (X → Fin M) → Set W := fun c ↦ b ⁻¹' {c}
  have hEr_m (c) : MeasurableSet (Er c) := (measurableSet_singleton c).preimage hb_m
  have hEr_disj : Set.PairwiseDisjoint (Finset.univ : Finset (X → Fin M)) Er :=
    fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h (h₁.symm.trans h₂)
  have hEr_univ : (⋃ c ∈ (Finset.univ : Finset (X → Fin M)), Er c) = Set.univ := by
    ext; simp [Er]
  have hsum_raw : ∑ c : X → Fin M, P_W (Er c) = 1 := by
    simpa [Er, Set.preimage] using measure_inter_fiber_sum P_W b hEr_m MeasurableSet.univ
  let Cell := {c : X → Fin M // 0 < P_W (Er c)}
  have : Nonempty Cell := by
    by_contra hemp
    simp [fun c ↦ le_zero_iff.mp (not_lt.mp fun hp ↦ hemp ⟨⟨c, hp⟩⟩)] at hsum_raw
  let K : ℕ := Fintype.card Cell; have : NeZero K := ⟨Fintype.card_pos.ne'⟩
  let eqv : Fin K ≃ Cell := (Fintype.equivFin Cell).symm
  let E : Fin K → Set W := fun j ↦ Er (eqv j).1
  have hE_m (j) : MeasurableSet (E j) := hEr_m _
  have hE_ne0 (j) : P_W (E j) ≠ 0 := (eqv j).2.ne'
  have hE_top (j) : P_W (E j) ≠ ∞ := measure_ne_top P_W _
  have hsum_cell {β : Type} [AddCommMonoid β] (F : Set W → β)
      (h0 : ∀ c, P_W (Er c) = 0 → F (Er c) = 0) : (∑ j : Fin K, F (E j)) = ∑ c, F (Er c) := by
    rw [eqv.sum_comp fun c : Cell ↦ F (Er c.1)]
    exact sum_subtype_pos_eq (fun c ↦ 0 < P_W (Er c)) _ fun c hc ↦
      h0 c (le_zero_iff.mp (not_lt.mp hc))
  have hsum_pos : ∑ j : Fin K, P_W (E j) = 1 := (hsum_cell P_W fun _ h ↦ h).trans hsum_raw
  let pC : PMF (Fin K) := PMF.ofFintype (fun j ↦ P_W (E j)) hsum_pos
  let qB : Fin K → PMF X → PMF X := fun j q ↦
    PMF.ofFintype (fun a ↦ P_W (E j ∩ {w | x_rule w q = a}) / P_W (E j)) (by
      simp_rw [ENNReal.div_eq_inv_mul, ← Finset.mul_sum,
        measure_inter_fiber_sum P_W (fun w ↦ x_rule w q) (fun a ↦ (hmarg q a).1) (hE_m j)]
      exact ENNReal.inv_mul_cancel (hE_ne0 j) (hE_top j))
  let Ke : DiscreteChannel (Fin K) X := fun j ↦
    PMF.ofFintype (fun a ↦ (∫⁻ w in E j, P_Q {ω | x_rule w (Q ω) = a} ∂P_W) / P_W (E j)) (by
      simp_rw [ENNReal.div_eq_inv_mul, ← Finset.mul_sum, ← lintegral_finsetSum _ fun a _ ↦ hk_enn a]
      have h1 (w : W) : (∑ a : X, P_Q {ω | x_rule w (Q ω) = a}) = 1 := by
        simpa using measure_inter_fiber_sum P_Q (fun ω ↦ x_rule w (Q ω)) (fun a ↦
          (measurableSet_singleton a).preimage
            (hjoint.comp (measurable_const.prodMk measurable_id))) MeasurableSet.univ
      simp_rw [h1, setLIntegral_one]; exact ENNReal.inv_mul_cancel (hE_ne0 j) (hE_top j))
  have hq_dist (q : PMF X) (a : X) : ∑ j : Fin K, pC j * qB j q a = q a := by
    simp_rw [show ∀ j, pC j * qB j q a = P_W (E j ∩ {w | x_rule w q = a}) from
      fun j ↦ ENNReal.mul_div_cancel (hE_ne0 j) (hE_top j)]
    rw [hsum_cell (fun s ↦ P_W (s ∩ {w | x_rule w q = a}))
      fun _ h ↦ measure_mono_null Set.inter_subset_left h]; simp_rw [Set.inter_comm (Er _)]
    change (∑ c : X → Fin M, P_W ({w | x_rule w q = a} ∩ {w | b w = c})) = q a
    rw [measure_inter_fiber_sum P_W b hEr_m (hmarg q a).1]; exact (hmarg q a).2
  have hq_m (j : Fin K) (a : X) : Measurable fun ω ↦ (qB j (Q ω) a).toReal := by
    change Measurable fun ω ↦ (P_W (E j ∩ {w | x_rule w (Q ω) = a}) / P_W (E j)).toReal
    simp_rw [ENNReal.toReal_div]
    exact (ENNReal.measurable_toReal.comp (channelFiber_prod_eq P_W P_Q Q x_rule hjoint
      (hE_m j) a).1).div_const _
  have hKe (j : Fin K) (a : X) : ∫⁻ ω, qB j (Q ω) a ∂P_Q = Ke j a := by
    have hfib := channelFiber_prod_eq P_W P_Q Q x_rule hjoint (hE_m j) a
    change ∫⁻ ω, P_W (E j ∩ {w | x_rule w (Q ω) = a}) / P_W (E j) ∂P_Q = _
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [lintegral_const_mul _ hfib.1, hfib.2.1, ← ENNReal.div_eq_inv_mul]; rfl
  have hout_eq (a : X) : channelOutputPMF pC Ke a =
      ((P_W.prod P_Q).map (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2))) {a} := by
    rw [channelOutputPMF_apply_fintype]
    simp_rw [show ∀ j, pC j * Ke j a = ∫⁻ w in E j, P_Q {ω | x_rule w (Q ω) = a} ∂P_W from
      fun j ↦ ENNReal.mul_div_cancel (hE_ne0 j) (hE_top j)]
    rw [hsum_cell (fun s ↦ ∫⁻ w in s, P_Q {ω | x_rule w (Q ω) = a} ∂P_W)
        fun _ hc ↦ by simp [Measure.restrict_eq_zero.mpr hc],
      ← lintegral_biUnion_finset hEr_disj (fun c _ ↦ hEr_m c) _, hEr_univ, Measure.restrict_univ]
    have hrect := (channelFiber_prod_eq P_W P_Q Q x_rule hjoint MeasurableSet.univ a).2.2
    rw [Measure.restrict_univ] at hrect
    rw [← hrect, Measure.map_apply hjoint (measurableSet_singleton a),
      Measure.map_apply (measurable_fst.prodMk hjoint)
        (MeasurableSet.univ.prod (measurableSet_singleton a))]; congr 1; ext; simp
  have hK_close (j : Fin K) (w : W) (hw : w ∈ E j) (a : X) : |k w a - (Ke j a).toReal| < δ := by
    have hPWj : 0 < P_W.real (E j) := ENNReal.toReal_pos (hE_ne0 j) (hE_top j)
    let m : ℕ := ((eqv j).1 a).1
    have hmem (w' : W) (hw' : w' ∈ E j) : (m : ℝ) / M ≤ k w' a ∧ k w' a ≤ ((m : ℝ) + 1) / M := by
      have hgb := gridIdx_bounds hM_pos (y := k w' a) measureReal_nonneg measureReal_le_one
      have hgm : gridIdx M (k w' a) = m := by
        have hw'b : b w' = (eqv j).1 := hw'
        exact congrArg Fin.val (congrFun hw'b a)
      rwa [hgm] at hgb
    have hint_on : IntegrableOn (fun w ↦ k w a) (E j) P_W := (integrable_of_bounded P_W (hk_m a)
      fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one).integrableOn
    have hconst (c : ℝ) : c * P_W.real (E j) = ∫ _ in E j, c ∂P_W := by simp [smul_eq_mul, mul_comm]
    have hlo := (le_div_iff₀ hPWj).mpr <| (hconst _).symm ▸ setIntegral_mono_on
      (integrableOn_const (hs := hE_top j)) hint_on (hE_m j) fun w' hw' ↦ (hmem w' hw').1
    have hhi := (div_le_iff₀ hPWj).mpr <| (hconst _).symm ▸ setIntegral_mono_on hint_on
      (integrableOn_const (hs := hE_top j)) (hE_m j) fun w' hw' ↦ (hmem w' hw').2
    have hK_real : (Ke j a).toReal = (∫ w in E j, k w a ∂P_W) / P_W.real (E j) := by
      change ((∫⁻ w in E j, P_Q {ω | x_rule w (Q ω) = a} ∂P_W) / P_W (E j)).toReal = _
      rw [ENNReal.toReal_div, Measure.real, ← integral_toReal (hk_enn a).aemeasurable.restrict
        (Eventually.of_forall fun _ ↦ measure_lt_top P_Q _)]; rfl
    rw [hK_real]
    have hspan : ((m : ℝ) + 1) / M - (m : ℝ) / M = 1 / M := by ring
    exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [(hmem w hw).1], by linarith [(hmem w hw).2]⟩)
      hM_inv
  have hcond_diff : (∑ j : Fin K, (pC j).toReal * pmfShannonEntropyReal (Ke j)) -
      ∫ w, (∑ a : X, Real.negMulLog (k w a)) ∂P_W ≤ ε * Real.log 2 / 2 := by
    let F : W → ℝ := fun w ↦ ∑ a : X, Real.negMulLog (k w a)
    have hF_int : Integrable F P_W := integrable_sum_negMulLog P_W k hk_m
      (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦ measureReal_le_one
    have hF_split : ∫ w, F w ∂P_W = ∑ j : Fin K, ∫ w in E j, F w ∂P_W := by
      rw [← setIntegral_univ, ← hEr_univ, integral_biUnion_finset Finset.univ
        (fun c _ ↦ hEr_m c) hEr_disj (fun _ _ ↦ hF_int.integrableOn),
        hsum_cell (fun s ↦ ∫ w in s, F w ∂P_W) fun _ hc ↦ by simp [Measure.restrict_eq_zero.mpr hc]]
    simp_rw [show ∀ j, (pC j).toReal * pmfShannonEntropyReal (Ke j) =
      ∫ _ in E j, pmfShannonEntropyReal (Ke j) ∂P_W from fun j ↦ by
        simp [pC, smul_eq_mul, Measure.real]]
    rw [hF_split, ← Finset.sum_sub_distrib]
    have hterm_le (j : Fin K) : (∫ _ in E j, pmfShannonEntropyReal (Ke j) ∂P_W) -
        (∫ w in E j, F w ∂P_W) ≤ P_W.real (E j) * (ε * Real.log 2 / 2) := by
      rw [← integral_sub (integrableOn_const (hs := hE_top j)) hF_int.integrableOn,
        show P_W.real (E j) * (ε * Real.log 2 / 2) = ∫ _ in E j, (ε * Real.log 2 / 2) ∂P_W by
          simp [smul_eq_mul, mul_comm]]
      refine setIntegral_mono_on ((integrableOn_const (hs := hE_top j)).sub hF_int.integrableOn)
        (integrableOn_const (hs := hE_top j)) (hE_m j) fun w hw ↦ ?_
      rw [pmfShannonEntropyReal_def, show ε * Real.log 2 / 2 =
          ∑ _a : X, (ε * Real.log 2 / (2 * Fintype.card X)) by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard_pos.ne']]
      dsimp only [F]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun a _ ↦ ?_
      have h1 : (Ke j a).toReal ∈ Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg,
        (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one (Ke j) a)).trans (by simp)⟩
      have hdist := hδ (Ke j a).toReal h1 (k w a) ⟨measureReal_nonneg, measureReal_le_one⟩
        (by rw [Real.dist_eq, abs_sub_comm]; exact hK_close j w hw a)
      rw [Real.dist_eq] at hdist; exact (le_abs_self _).trans hdist.le
    have hsum_real : ∑ j : Fin K, P_W.real (E j) = 1 := by
      have hr := congrArg ENNReal.toReal hsum_pos
      rwa [ENNReal.toReal_sum (fun j _ ↦ hE_top j), ENNReal.toReal_one] at hr
    exact (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq
      (by rw [← Finset.sum_mul, hsum_real, one_mul])
  refine ⟨K, inferInstance, pC, qB, Ke, hq_dist, hq_m, hKe, ?_⟩
  have hmi_eq := singleLetterMI_eq_shannonEntropy_sub_integral (P_W := P_W) (P_Q := P_Q) (Q := Q)
    (x_rule := x_rule) (by rw [isValidChannelRule_def]; exact ⟨hPW, hjoint, hmarg⟩)
  have hent_out : pmfShannonEntropyReal (channelOutputPMF pC Ke) =
      shannonEntropyReal ((P_W.prod P_Q).map (fun p : W × Ω_Q ↦ x_rule p.1 (Q p.2))) := by
    rw [pmfShannonEntropyReal_def, shannonEntropyReal_def]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hout_eq a, Measure.real]
  have hdiff_mi : singleLetterMI P_W P_Q Q x_rule - channelMutualInfo pC Ke ≤ ε / 2 := by
    rw [hmi_eq, channelMutualInfo_def, hent_out, ← sub_div, div_le_iff₀ hlog2]; linarith
  dsimp only [ε] at hdiff_mi; linarith

end GridDiscretization

section ShiftChannelConstruction

private noncomputable def unitBin (L : ℕ) [NeZero L] (v : Fin L) (r : unitInterval) :
    unitInterval :=
  ⟨((v.1 : ℝ) + (r : ℝ)) / L,
    div_nonneg (add_nonneg (Nat.cast_nonneg _) r.2.1) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (NeZero.pos L))).mpr (by
      have hv : (v.1 : ℝ) + 1 ≤ L := by exact_mod_cast v.2
      linarith [r.2.2])⟩

private lemma measurable_unitBin (L : ℕ) [NeZero L] :
    Measurable (fun p : Fin L × unitInterval ↦ unitBin L p.1 p.2) :=
  Measurable.subtype_mk (((Measurable.of_discrete (f := fun v : Fin L ↦ (v.1 : ℝ))).comp
    measurable_fst).add (measurable_subtype_coe.comp measurable_snd) |>.div_const _)

private lemma measurable_unitBin_comp {α : Type*} [MeasurableSpace α] (L : ℕ) [NeZero L]
    {f : α → Fin L} {g : α → unitInterval} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ unitBin L (f a) (g a)) :=
  (measurable_unitBin L).comp (hf.prodMk hg)

private lemma map_unitBin (L : ℕ) [NeZero L] :
    ((PMF.uniformFintype (Fin L)).toMeasure.prod (volume : Measure unitInterval)).map
      (fun p ↦ unitBin L p.1 p.2) = (volume : Measure unitInterval) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (measurable_unitBin L) measurableSet_Iic,
    uniformFintype_prod_apply volume ((measurable_unitBin L) measurableSet_Iic),
    unitInterval.volume_Iic]
  let g : ℕ → ℝ := fun k ↦ min (k : ℝ) ((L : ℝ) * x)
  have hterm (v : Fin L) : (volume : Measure unitInterval)
      (Prod.mk v ⁻¹' ((fun p : Fin L × unitInterval ↦ unitBin L p.1 p.2) ⁻¹' Iic x)) =
      ENNReal.ofReal (g (v.1 + 1) - g v.1) := by
    rcases le_or_gt ((L : ℝ) * x) v.1 with hle | hlt
    · have hnull : (volume : Measure unitInterval) (Prod.mk v ⁻¹'
          ((fun p : Fin L × unitInterval ↦ unitBin L p.1 p.2) ⁻¹' Iic x)) = 0 :=
        measure_mono_null (fun r hr ↦ Subtype.ext (show (r : ℝ) = (0 : ℝ) from le_antisymm (by
          change ((v.1 : ℝ) + r) / L ≤ x at hr
          rw [div_le_iff₀ hL] at hr
          linarith) r.2.1))
          (measure_singleton (0 : unitInterval))
      have hzero : g (v.1 + 1) - g v.1 = 0 := by
        dsimp only [g]; push_cast
        rw [min_eq_right hle, min_eq_right (hle.trans (by linarith)), sub_self]
      rw [hnull, hzero, ENNReal.ofReal_zero]
    · rcases le_or_gt ((v.1 : ℝ) + 1) ((L : ℝ) * x) with hhi | hlo
      · have huniv : Prod.mk v ⁻¹' ((fun p : Fin L × unitInterval ↦ unitBin L p.1 p.2) ⁻¹'
            Iic x) = Set.univ := Set.eq_univ_of_forall fun r ↦ by
          change ((v.1 : ℝ) + r) / L ≤ x; rw [div_le_iff₀ hL]; linarith [r.2.2]
        rw [huniv, measure_univ, show g (v.1 + 1) - g v.1 = 1 by
          dsimp [g]; push_cast; rw [min_eq_left hhi, min_eq_left (by linarith)]; ring,
          ENNReal.ofReal_one]
      · let u : unitInterval := ⟨(L : ℝ) * x - v.1, by linarith, by linarith⟩
        have hpre : Prod.mk v ⁻¹' ((fun p : Fin L × unitInterval ↦ unitBin L p.1 p.2) ⁻¹'
            Iic x) = Iic u := by
          ext r; change ((v.1 : ℝ) + r) / L ≤ x ↔ (r : ℝ) ≤ (L : ℝ) * x - v.1
          rw [div_le_iff₀ hL]; constructor <;> intro h <;> linarith
        have hu_eq : g (v.1 + 1) - g v.1 = (u : ℝ) := by
          dsimp only [g, u]; push_cast
          rw [min_eq_right hlo.le, min_eq_left hlt.le]
        rw [hpre, unitInterval.volume_Iic, hu_eq]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ENNReal.ofReal (g (k + 1) - g k)) L,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
      sub_nonneg.mpr (min_le_min (by exact_mod_cast Nat.le_succ k) le_rfl)),
    Finset.sum_range_sub g L]
  rw [show g L - g 0 = (L : ℝ) * x by
      dsimp [g]; rw [Nat.cast_zero, min_eq_left (mul_nonneg hL.le x.2.1), sub_zero,
        min_eq_right (mul_le_of_le_one_right hL.le x.2.2)],
    ENNReal.ofReal_mul hL.le, ENNReal.ofReal_natCast, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne L)) (ENNReal.natCast_ne_top L), one_mul]

private lemma mp_unitBin_add (L : ℕ) [NeZero L] (u : Fin L) :
    MeasurePreserving (fun p : Fin L × unitInterval ↦ unitBin L (u + p.1) p.2)
      ((PMF.uniformFintype (Fin L)).toMeasure.prod (volume : Measure unitInterval))
      (volume : Measure unitInterval) := by
  have hadd : MeasurePreserving (fun v : Fin L ↦ u + v)
      (PMF.uniformFintype (Fin L)).toMeasure (PMF.uniformFintype (Fin L)).toMeasure := by
    refine ⟨Measurable.of_discrete, Measure.ext_of_singleton fun w ↦ ?_⟩
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w),
      show (fun v : Fin L ↦ u + v) ⁻¹' {w} = {w - u} by
        ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact eq_sub_iff_add_eq'.symm,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  have hmeas : Measurable (fun p : Fin L × unitInterval ↦ unitBin L (u + p.1) p.2) :=
    measurable_unitBin_comp L
      ((Measurable.of_discrete (f := fun v : Fin L ↦ u + v)).comp measurable_fst) measurable_snd
  refine ⟨hmeas, ?_⟩
  rw [show (fun p : Fin L × unitInterval ↦ unitBin L (u + p.1) p.2) =
      (fun p : Fin L × unitInterval ↦ unitBin L p.1 p.2) ∘
        Prod.map (fun v : Fin L ↦ u + v) id from rfl,
    ← Measure.map_map (measurable_unitBin L)
      (hadd.prod (MeasurePreserving.id (volume : Measure unitInterval))).measurable,
    (hadd.prod (MeasurePreserving.id (volume : Measure unitInterval))).map_eq, map_unitBin L]

private noncomputable def qAvg {K : ℕ} [NeZero K] (pC : PMF (Fin K)) {X : Type*} [Fintype X]
    (Ke : DiscreteChannel (Fin K) X) (L : ℕ) [NeZero L] (w : Fin L) : PMF X :=
  PMF.ofFintype (fun x ↦ ∫⁻ r : unitInterval, Ke (samplePMF pC (unitBin L w r)) x ∂volume) (by
    have hmeas : ∀ x ∈ (Finset.univ : Finset X),
        Measurable fun r : unitInterval ↦ Ke (samplePMF pC (unitBin L w r)) x := fun x _ ↦
      (Measurable.of_discrete (f := fun k : Fin K ↦ Ke k x)).comp
        ((measurable_samplePMF pC).comp ((measurable_unitBin L).comp
          (measurable_const.prodMk measurable_id)))
    rw [← lintegral_finsetSum Finset.univ hmeas]
    simp_rw [show ∀ r, (∑ x : X, Ke (samplePMF pC (unitBin L w r)) x) = 1 from fun r ↦ by
      rw [← tsum_fintype (L := SummationFilter.unconditional X)]; exact (Ke _).tsum_coe,
      lintegral_one, measure_univ])

private noncomputable def shiftChan (K : ℕ) [NeZero K] (pC : PMF (Fin K))
    {X : Type*} [Fintype X] (Ke : DiscreteChannel (Fin K) X) (L : ℕ) [NeZero L] :
    DiscreteChannel (Fin L) (X × Fin L) := fun u ↦ PMF.ofFintype
  (fun z ↦ (L : ℝ≥0∞)⁻¹ * qAvg pC Ke L (u + z.2) z.1) (by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ v : Fin L, ∑ x : X, (L : ℝ≥0∞)⁻¹ * qAvg pC Ke L (u + v) x = (L : ℝ≥0∞)⁻¹ :=
      fun v ↦ by
        rw [← Finset.mul_sum, show ∑ x : X, qAvg pC Ke L (u + v) x = 1 by
          rw [← tsum_fintype (L := SummationFilter.unconditional X)]
          exact (qAvg pC Ke L _).tsum_coe, mul_one]
    rw [Finset.sum_congr rfl fun v _ ↦ h1 v, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne L)) (ENNReal.natCast_ne_top L))

private lemma sum_negMulLog_scaled_fin {L : ℕ} [NeZero L] {X : Type*} [Fintype X]
    (q : Fin L → PMF X) :
    ∑ w : Fin L, ∑ x : X, Real.negMulLog ((L : ℝ)⁻¹ * (q w x).toReal) =
      Real.log L + (L : ℝ)⁻¹ * ∑ w : Fin L, pmfShannonEntropyReal (q w) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  simp_rw [fun w x ↦ Real.negMulLog_mul (L : ℝ)⁻¹ (q w x).toReal, Finset.sum_add_distrib,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  congr 1; rw [Real.negMulLog_def]; dsimp only; rw [Real.log_inv]; field_simp [hL.ne']

private lemma card_filter_fin_Ico (L a b : ℕ) (hb : b ≤ L) :
    (Finset.univ.filter fun w : Fin L ↦ a ≤ w.1 ∧ w.1 + 1 ≤ b).card = b - a := by
  rw [← Nat.card_Ico a b]; refine Finset.card_bij (fun w _ ↦ w.1)
    (fun _ hw ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hw).2.1,
      by have := (Finset.mem_filter.mp hw).2.2; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ let h := Finset.mem_Ico.mp hm
    ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩, rfl⟩

private lemma exists_shiftChan_lt_infoCapacity {K : ℕ} [NeZero K] (pC : PMF (Fin K))
    {X : Type*} [Fintype X] [Nonempty X] (Ke : DiscreteChannel (Fin K) X)
    {R : ℝ} (hR : R < channelMutualInfo pC Ke) :
    ∃ (L : ℕ) (_ : NeZero L), R < infoCapacity (shiftChan K pC Ke L) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < channelMutualInfo pC Ke - R := sub_pos.mpr hR
  obtain ⟨L, hL_gt⟩ := exists_nat_gt
    ((2 * K : ℝ) * Real.logb 2 (Fintype.card X) / (channelMutualInfo pC Ke - R))
  have hL_pos : 0 < L := Nat.pos_of_ne_zero fun h ↦ by
    have hnn : 0 ≤ (2 * K : ℝ) * Real.logb 2 (Fintype.card X) / (channelMutualInfo pC Ke - R) :=
      div_nonneg (mul_nonneg (by positivity)
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := X)))) hgap.le
    linarith [show (L : ℝ) = 0 by simp [h]]
  have : NeZero L := ⟨hL_pos.ne'⟩; have hL_real : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hout_shift (z : X × Fin L) :
      channelOutputPMF (PMF.uniformFintype (Fin L)) (shiftChan K pC Ke L) z =
        (L : ℝ≥0∞)⁻¹ * channelOutputPMF pC Ke z.1 := by
    rcases z with ⟨x, v⟩; rw [channelOutputPMF_apply_fintype]
    simp_rw [PMF.uniformFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
    change (L : ℝ≥0∞)⁻¹ * ∑ u : Fin L, (L : ℝ≥0∞)⁻¹ * qAvg pC Ke L (u + v) x = _
    rw [Fintype.sum_equiv (Equiv.addRight v)
      (fun u ↦ (L : ℝ≥0∞)⁻¹ * qAvg pC Ke L (u + v) x)
      (fun w ↦ (L : ℝ≥0∞)⁻¹ * qAvg pC Ke L w x) (fun _ ↦ rfl)]
    have hprod : ∑ w : Fin L, (L : ℝ≥0∞)⁻¹ * qAvg pC Ke L w x =
        ∫⁻ p : Fin L × unitInterval, Ke (samplePMF pC (unitBin L p.1 p.2)) x
          ∂((PMF.uniformFintype (Fin L)).toMeasure.prod volume) := by
      have hm : Measurable fun p : Fin L × unitInterval ↦ Ke (samplePMF pC (unitBin L p.1 p.2)) x :=
        (Measurable.of_discrete (f := fun k : Fin K ↦ Ke k x)).comp
          ((measurable_samplePMF pC).comp (measurable_unitBin L))
      rw [lintegral_prod _ hm.aemeasurable, lintegral_fintype]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w), PMF.uniformFintype_apply,
        Fintype.card_fin, mul_comm]; rfl
    have hm_samp_bin : Measurable fun p : Fin L × unitInterval ↦ samplePMF pC (unitBin L p.1 p.2) :=
      (measurable_samplePMF pC).comp (measurable_unitBin L)
    rw [hprod, ← lintegral_map (Measurable.of_discrete (f := fun k : Fin K ↦ Ke k x)) hm_samp_bin,
      show (fun p : Fin L × unitInterval ↦ samplePMF pC (unitBin L p.1 p.2)) =
        samplePMF pC ∘ (fun p ↦ unitBin L p.1 p.2) from rfl,
      ← Measure.map_map (measurable_samplePMF pC) (measurable_unitBin L), map_unitBin L,
      map_samplePMF_volume pC, lintegral_fintype, channelOutputPMF_apply_fintype]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
      rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k), mul_comm])
  have hout_ent : pmfShannonEntropyReal (channelOutputPMF (PMF.uniformFintype (Fin L))
      (shiftChan K pC Ke L)) = Real.log L + pmfShannonEntropyReal (channelOutputPMF pC Ke) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [show ∀ v x, (channelOutputPMF (PMF.uniformFintype (Fin L))
        (shiftChan K pC Ke L) (x, v)).toReal = (L : ℝ)⁻¹ * (channelOutputPMF pC Ke x).toReal from
      fun v x ↦ by rw [hout_shift (x, v), ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast], sum_negMulLog_scaled_fin (fun _ : Fin L ↦ channelOutputPMF pC Ke)]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, hL_real.ne']
  have hcond_ent (u : Fin L) : pmfShannonEntropyReal (shiftChan K pC Ke L u) =
      Real.log L + (L : ℝ)⁻¹ * ∑ w : Fin L, pmfShannonEntropyReal (qAvg pC Ke L w) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [show ∀ v x, (shiftChan K pC Ke L u (x, v)).toReal =
      (L : ℝ)⁻¹ * (qAvg pC Ke L (u + v) x).toReal from fun v x ↦ by
        change ((L : ℝ≥0∞)⁻¹ * qAvg pC Ke L (u + v) x).toReal = _
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]]
    rw [Fintype.sum_equiv (Equiv.addLeft u)
        (fun v ↦ ∑ x : X, Real.negMulLog ((L : ℝ)⁻¹ * (qAvg pC Ke L (u + v) x).toReal))
        (fun w ↦ ∑ x : X, Real.negMulLog ((L : ℝ)⁻¹ * (qAvg pC Ke L w x).toReal))
        (fun _ ↦ rfl),
      sum_negMulLog_scaled_fin (qAvg pC Ke L)]
  let idx : Fin K → ℕ := fun k ↦ (Fintype.equivFin (Fin K) k).1
  let I_k : Fin K → Finset (Fin L) := fun k ↦ Finset.univ.filter fun w : Fin L ↦
    ⌈(L : ℝ) * pmfPrefixSum pC (idx k)⌉₊ ≤ w.1 ∧
      w.1 + 1 ≤ ⌊(L : ℝ) * pmfPrefixSum pC (idx k + 1)⌋₊
  have hI_mem (k : Fin K) (w : Fin L) (hw : w ∈ I_k k) :
      pmfPrefixSum pC (idx k) ≤ (w.1 : ℝ) / L ∧
        ((w.1 : ℝ) + 1) / L ≤ pmfPrefixSum pC (idx k + 1) := by
    have hfw := (Finset.mem_filter.mp hw).2
    have h1 : (w.1 : ℝ) + 1 ≤ ⌊(L : ℝ) * pmfPrefixSum pC (idx k + 1)⌋₊ := by exact_mod_cast hfw.2
    have h2 := Nat.floor_le (mul_nonneg hL_real.le (pmfPrefixSum_nonneg pC (idx k + 1)))
    exact ⟨(le_div_iff₀ hL_real).mpr (by linarith [Nat.ceil_le.mp hfw.1]),
      (div_le_iff₀ hL_real).mpr (by linarith)⟩
  have hI_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) I_k := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      have hw_lt : (w.1 : ℝ) / L < ((w.1 : ℝ) + 1) / L :=
        div_lt_div_of_pos_right (by linarith) hL_real
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ((Fintype.equivFin (Fin K)).injective.ne hne)) with
        h | h
      · linarith [(hI_mem k₁ w hw₁).2, (hI_mem k₂ w hw₂).1, pmfPrefixSum_mono pC h]
      · linarith [(hI_mem k₂ w hw₂).2, (hI_mem k₁ w hw₁).1, pmfPrefixSum_mono pC h]
  have hI_pure (k : Fin K) (w : Fin L) (hw : w ∈ I_k k) : qAvg pC Ke L w = Ke k := by
    ext x; have hbnd := hI_mem k w hw
    have hae : ∀ᵐ r ∂(volume : Measure unitInterval),
        Ke (samplePMF pC (unitBin L w r)) x = Ke k x := by
      have hae1 : ∀ᵐ r ∂(volume : Measure unitInterval), r ≠ (1 : unitInterval) := by
        rw [ae_iff, show {r : unitInterval | ¬r ≠ 1} = {1} by ext r; simp]
        exact measure_singleton (1 : unitInterval)
      filter_upwards [hae1] with r hr
      have hr1 : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 (fun h ↦ hr (Subtype.ext h))
      have hlo : pmfPrefixSum pC (idx k) ≤ (unitBin L w r : ℝ) := hbnd.1.trans
        (div_le_div_of_nonneg_right (by linarith [r.2.1]) hL_real.le)
      have hhi : (unitBin L w r : ℝ) < pmfPrefixSum pC (idx k + 1) :=
        (div_lt_div_of_pos_right (by linarith) hL_real).trans_le hbnd.2
      rw [samplePMF_eq_of_mem_Ico pC (unitBin L w r) k hlo hhi]
    change ∫⁻ r : unitInterval, Ke (samplePMF pC (unitBin L w r)) x ∂volume = Ke k x
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hI_card_bnds (k : Fin K) :
      ((I_k k).card : ℝ) / L ≤ (pC k).toReal ∧
        (L : ℝ) * (pC k).toReal - 2 ≤ ((I_k k).card : ℝ) := by
    have hcard := card_filter_fin_Ico L ⌈(L : ℝ) * pmfPrefixSum pC (idx k)⌉₊
      ⌊(L : ℝ) * pmfPrefixSum pC (idx k + 1)⌋₊ (Nat.floor_le_of_le
        (by exact_mod_cast mul_le_of_le_one_right hL_real.le (pmfPrefixSum_le_one pC _)))
    have hp_diff : pmfPrefixSum pC (idx k + 1) - pmfPrefixSum pC (idx k) = (pC k).toReal := by
      rw [pmfPrefixSum_succ pC (idx k) (Fintype.equivFin (Fin K) k).2, add_sub_cancel_left]
      simp [idx]
    have hf1 := Nat.floor_le (mul_nonneg hL_real.le (pmfPrefixSum_nonneg pC (idx k + 1)))
    have hf2 := Nat.lt_floor_add_one ((L : ℝ) * pmfPrefixSum pC (idx k + 1))
    have hc1 := Nat.le_ceil ((L : ℝ) * pmfPrefixSum pC (idx k))
    have hc2 := Nat.ceil_lt_add_one (mul_nonneg hL_real.le (pmfPrefixSum_nonneg pC (idx k)))
    change (I_k k).card = _ at hcard; rw [div_le_iff₀ hL_real, hcard]
    by_cases hle : ⌈(L : ℝ) * pmfPrefixSum pC (idx k)⌉₊ ≤ ⌊(L : ℝ) * pmfPrefixSum pC (idx k + 1)⌋₊
    · rw [Nat.cast_sub hle]; constructor <;> nlinarith
    · have hlt : (⌊(L : ℝ) * pmfPrefixSum pC (idx k + 1)⌋₊ : ℝ) <
          (⌈(L : ℝ) * pmfPrefixSum pC (idx k)⌉₊ : ℝ) := by exact_mod_cast not_le.mp hle
      rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, Nat.cast_zero]
      exact ⟨mul_nonneg ENNReal.toReal_nonneg hL_real.le, by nlinarith⟩
  let good : Finset (Fin L) := Finset.univ.biUnion I_k
  let bad : Finset (Fin L) := Finset.univ \ good
  have hbad_card : (bad.card : ℝ) ≤ 2 * K := by
    have hgood : (L : ℝ) - 2 * K ≤ (good.card : ℝ) := by
      rw [Finset.card_biUnion (fun a ha b hb hab ↦ hI_disj ha hb hab), Nat.cast_sum]
      calc (L : ℝ) - 2 * K = ∑ k : Fin K, ((L : ℝ) * (pC k).toReal - 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, pC.sum_toReal_eq_one, mul_one,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ k : Fin K, ((I_k k).card : ℝ) := Finset.sum_le_sum fun k _ ↦ (hI_card_bnds k).2
    have hsum : (bad.card : ℝ) + (good.card : ℝ) = L := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)).trans
        (by rw [Finset.card_univ, Fintype.card_fin])
    linarith
  have havg_bound : (L : ℝ)⁻¹ * ∑ w : Fin L, pmfShannonEntropyReal (qAvg pC Ke L w) ≤
      (∑ k : Fin K, (pC k).toReal * pmfShannonEntropyReal (Ke k)) +
        ((2 * K : ℝ) / L) * Real.log (Fintype.card X) := by
    have hsplit : ∑ w : Fin L, pmfShannonEntropyReal (qAvg pC Ke L w) =
        ∑ w ∈ good, pmfShannonEntropyReal (qAvg pC Ke L w) +
          ∑ w ∈ bad, pmfShannonEntropyReal (qAvg pC Ke L w) :=
      (Finset.sum_sdiff (s₁ := good) (Finset.subset_univ good)
        (f := fun w ↦ pmfShannonEntropyReal (qAvg pC Ke L w))).symm.trans (add_comm _ _)
    have hgood_le : (L : ℝ)⁻¹ * ∑ w ∈ good, pmfShannonEntropyReal (qAvg pC Ke L w) ≤
        ∑ k : Fin K, (pC k).toReal * pmfShannonEntropyReal (Ke k) := by
      rw [Finset.sum_biUnion (fun a ha b hb hab ↦ hI_disj ha hb hab), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.sum_congr rfl (fun w hw ↦ by rw [hI_pure k w hw]), Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc, ← div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (hI_card_bnds k).1 (pmfShannonEntropyReal_nonneg _)
    have hbad_le : (L : ℝ)⁻¹ * ∑ w ∈ bad, pmfShannonEntropyReal (qAvg pC Ke L w) ≤
        ((2 * K : ℝ) / L) * Real.log (Fintype.card X) := by
      have hle : ∑ w ∈ bad, pmfShannonEntropyReal (qAvg pC Ke L w) ≤
          (bad.card : ℝ) * Real.log (Fintype.card X) :=
        (Finset.sum_le_sum fun w _ ↦ pmfShannonEntropyReal_le_log_card (qAvg pC Ke L w)).trans_eq
          (by simp [nsmul_eq_mul])
      calc (L : ℝ)⁻¹ * ∑ w ∈ bad, pmfShannonEntropyReal (qAvg pC Ke L w)
          ≤ ((bad.card : ℝ) / L) * Real.log (Fintype.card X) := by
            rw [div_eq_inv_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hL_real.le)
        _ ≤ ((2 * K : ℝ) / L) * Real.log (Fintype.card X) := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hbad_card hL_real.le)
            (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := X)))
    rw [hsplit, mul_add]; exact add_le_add hgood_le hbad_le
  have hmi_lower : channelMutualInfo pC Ke - ((2 * K : ℝ) / L) * Real.logb 2 (Fintype.card X) ≤
      channelMutualInfo (PMF.uniformFintype (Fin L)) (shiftChan K pC Ke L) := by
    rw [channelMutualInfo_def (PMF.uniformFintype (Fin L)) _, hout_ent]
    have hsum_u : ∑ u : Fin L, (PMF.uniformFintype (Fin L) u).toReal *
        pmfShannonEntropyReal (shiftChan K pC Ke L u) =
        Real.log L + (L : ℝ)⁻¹ * ∑ w : Fin L, pmfShannonEntropyReal (qAvg pC Ke L w) := by
      simp_rw [hcond_ent, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hL_real.ne', one_mul]
    rw [hsum_u, channelMutualInfo_def pC Ke, Real.logb,
      show ((2 * K : ℝ) / L) * (Real.log (Fintype.card X) / Real.log 2) =
        (((2 * K : ℝ) / L) * Real.log (Fintype.card X)) / Real.log 2 by ring, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hlog2.le
  have hsmall : ((2 * K : ℝ) / L) * Real.logb 2 (Fintype.card X) < channelMutualInfo pC Ke - R := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL_real]; linarith [(div_lt_iff₀ hgap).mp hL_gt]
  exact ⟨L, inferInstance, (by linarith : R < _).trans_le (channelMutualInfo_le_infoCapacity _ _)⟩

end ShiftChannelConstruction

section AchievabilityProof

private lemma measurableSet_errEvent {X S Ω_Q : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Ω_Q] {n M : ℕ}
    (scheme : WatermarkScheme X S n M) {Q : Ω_Q → PMF X} (hm : IsMeasurableScheme scheme Q) :
    MeasurableSet {p : Fin M × (Fin n → S) × (Fin n → Ω_Q) × (Fin n → unitInterval) |
      scheme.decoder (seqTokenSampler scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2) p.2.1 ≠ p.1} :=
  (MeasurableSet.of_discrete (s := {z : Fin M × Fin M | z.1 ≠ z.2})).preimage
    ((hm.measurable_decoder.comp ((measurable_seqTokenSampler scheme Q hm).prodMk
      (measurable_fst.comp measurable_snd))).prodMk measurable_fst)

private lemma lintegral_fin_nat_prod_eq_prod {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : ∀ (n : ℕ) (f : Fin n → α → ℝ≥0∞),
    (∀ t, Measurable (f t)) → ∫⁻ x : Fin n → α, (∏ t, f t (x t)) ∂(Measure.pi fun _ ↦ μ) =
      ∏ t, ∫⁻ a, f t a ∂μ
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let g2 : (Fin n → α) → ℝ≥0∞ := fun y ↦ ∏ j, f j.succ (y j)
    have hg2 : Measurable g2 :=
      Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    have hcomp : (fun x : Fin (n + 1) → α ↦ ∏ t, f t (x t)) =
        fun x ↦ (fun y : α × (Fin n → α) ↦ f 0 y.1 * g2 y.2) (e x) := by
      ext x; simp only [g2, e, Fin.prod_univ_succ]; rfl
    have hmap := lintegral_map (((hf 0).comp measurable_fst).mul (hg2.comp measurable_snd))
      e.measurable (μ := Measure.pi fun _ ↦ μ)
    simp only [Pi.mul_apply, Function.comp_apply] at hmap
    rw [hcomp, ← hmap, (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).map_eq,
      lintegral_prod_mul (hf 0).aemeasurable hg2.aemeasurable,
      lintegral_fin_nat_prod_eq_prod μ n (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
      Fin.prod_univ_succ]

private noncomputable def shiftStepKey {K L : ℕ} [NeZero K] [NeZero L] (pC : PMF (Fin K))
    (u : Fin L) (s : ULift.{u} (Fin L × unitInterval)) : Fin K :=
  samplePMF pC (unitBin L (u + s.down.1) s.down.2)

private lemma measurable_shiftStepKey {K L : ℕ} [NeZero K] [NeZero L] (pC : PMF (Fin K))
    (u : Fin L) : Measurable (shiftStepKey.{u} pC u) := by
  unfold shiftStepKey
  exact (measurable_samplePMF pC).comp (measurable_unitBin_comp L
    ((Measurable.of_discrete (f := fun v : Fin L ↦ u + v)).comp
      (measurable_fst.comp MeasurableEquiv.ulift.measurable))
    (measurable_snd.comp MeasurableEquiv.ulift.measurable))

private noncomputable def shiftSecretMeasure (L : ℕ) [NeZero L] :
    Measure (ULift.{u} (Fin L × unitInterval)) :=
  ((PMF.uniformFintype (Fin L)).toMeasure.prod (volume : Measure unitInterval)).map ULift.up

private lemma isProbabilityMeasure_shiftSecretMeasure (L : ℕ) [NeZero L] :
    IsProbabilityMeasure (shiftSecretMeasure.{u} L) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.ulift.symm.measurable.aemeasurable).mpr
    inferInstance

private noncomputable def shiftWatermarkScheme {X : Type u} {K L : ℕ}
    [NeZero K] [NeZero L] (pC : PMF (Fin K)) (qB : Fin K → PMF X → PMF X) {n M : ℕ}
    (enc : Fin M → Fin n → Fin L) (dec : (Fin n → X × Fin L) → Fin M) :
    WatermarkScheme X (ULift.{u} (Fin L × unitInterval)) n M where
  stepDist t m _ s _ q := qB (shiftStepKey pC (enc m t) s) q
  decoder x_vec s_vec := dec (fun t ↦ (x_vec t, (s_vec t).down.1))

private lemma isDistortionFree_shiftWatermarkScheme {X : Type u} {K L : ℕ}
    [NeZero K] [NeZero L] (pC : PMF (Fin K)) (qB : Fin K → PMF X → PMF X)
    (hq_dist : ∀ (q : PMF X) (a : X), ∑ j : Fin K, pC j * qB j q a = q a)
    {n M : ℕ} (enc : Fin M → Fin n → Fin L) (dec : (Fin n → X × Fin L) → Fin M) :
    IsDistortionFree (shiftWatermarkScheme pC qB enc dec) (shiftSecretMeasure.{u} L) := by
  rw [isDistortionFree_def]; intro t m _ q x; let u := enc m t
  have hm_g : Measurable fun j : Fin K ↦ (qB j q x).toReal := Measurable.of_discrete
  refine ⟨hm_g.comp ((measurable_shiftStepKey.{u} pC u).comp measurable_snd), fun _ ↦ ?_⟩
  change ∫ s : ULift.{u} (Fin L × unitInterval), (qB (shiftStepKey pC u s) q x).toReal
    ∂(shiftSecretMeasure.{u} L) = (q x).toReal
  have hup : Measurable (ULift.up : Fin L × unitInterval → ULift.{u} (Fin L × unitInterval)) :=
    MeasurableEquiv.ulift.symm.measurable
  have hm_fun : Measurable fun s : ULift.{u} (Fin L × unitInterval) ↦
      (qB (shiftStepKey pC u s) q x).toReal := hm_g.comp (measurable_shiftStepKey.{u} pC u)
  rw [shiftSecretMeasure, integral_map hup.aemeasurable hm_fun.aestronglyMeasurable]
  have hcomp : (fun p : Fin L × unitInterval ↦ (qB (shiftStepKey pC u (ULift.up p)) q x).toReal) =
      fun p : Fin L × unitInterval ↦
        (qB (samplePMF pC (unitBin L (u + p.1) p.2)) q x).toReal := rfl
  have hm_samp : Measurable fun r : unitInterval ↦ (qB (samplePMF pC r) q x).toReal :=
    hm_g.comp (measurable_samplePMF pC)
  rw [hcomp, ← integral_map ((mp_unitBin_add L u).measurable.aemeasurable)
      hm_samp.aestronglyMeasurable,
    (mp_unitBin_add L u).map_eq,
    ← integral_map (measurable_samplePMF pC).aemeasurable hm_g.aestronglyMeasurable
      (μ := (volume : Measure unitInterval)),
    map_samplePMF_volume pC, integral_fintype Integrable.of_finite]
  simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul]
  have hsum := congrArg ENNReal.toReal (hq_dist q x)
  rw [ENNReal.toReal_sum fun j _ ↦
    ENNReal.mul_ne_top (pC.apply_ne_top j) ((qB j q).apply_ne_top x)] at hsum
  simpa [ENNReal.toReal_mul] using hsum

private lemma isMeasurableScheme_shiftWatermarkScheme {X : Type u} {Ω_Q : Type v} {K L : ℕ}
    [MeasurableSpace Ω_Q] [NeZero K] [NeZero L]
    (pC : PMF (Fin K)) (qB : Fin K → PMF X → PMF X) {Q : Ω_Q → PMF X}
    (hq_m : ∀ (j : Fin K) (a : X), Measurable fun ω ↦ (qB j (Q ω) a).toReal)
    {n M : ℕ} (enc : Fin M → Fin n → Fin L) (dec : (Fin n → X × Fin L) → Fin M) :
    IsMeasurableScheme (shiftWatermarkScheme pC qB enc dec) Q := by
  classical
  rw [isMeasurableScheme_def]; refine ⟨fun t m _ x ↦ ?_, fun x_vec ↦ ?_⟩
  · let u := enc m t
    have hm1 : Measurable fun p : (Fin t.1 → ULift.{u} (Fin L × unitInterval)) ×
        ULift.{u} (Fin L × unitInterval) × Ω_Q ↦ shiftStepKey.{u} pC u p.2.1 :=
      (measurable_shiftStepKey.{u} pC u).comp (measurable_fst.comp measurable_snd)
    dsimp only [shiftWatermarkScheme]
    rw [show (fun p : (Fin t.1 → ULift.{u} (Fin L × unitInterval)) ×
          ULift.{u} (Fin L × unitInterval) × Ω_Q ↦
          (qB (shiftStepKey pC u p.2.1) (Q p.2.2) x).toReal) = fun p ↦
          ∑ j : Fin K, if shiftStepKey pC u p.2.1 = j then (qB j (Q p.2.2) x).toReal else 0
        from funext fun p ↦ by simp]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite ((measurableSet_singleton j).preimage
      hm1) ((hq_m j x).comp (measurable_snd.comp measurable_snd)) measurable_const
  · exact (Measurable.of_discrete
        (f := fun z : Fin n → Fin L ↦ dec (fun t ↦ (x_vec t, z t)))).comp
      (measurable_pi_iff.mpr fun t ↦ (measurable_fst.comp MeasurableEquiv.ulift.measurable).comp
        (measurable_pi_apply t))

private lemma shiftEvent_measure_eq {X : Type u} {Ω_Q : Type v} {K L : ℕ}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Ω_Q] [NeZero K] [NeZero L]
    (pC : PMF (Fin K)) (qB : Fin K → PMF X → PMF X) (Ke : DiscreteChannel (Fin K) X)
    {P_Q : Measure Ω_Q} [IsProbabilityMeasure P_Q] {Q : Ω_Q → PMF X}
    (hq_m : ∀ (j : Fin K) (a : X), Measurable fun ω ↦ (qB j (Q ω) a).toReal)
    (hKe : ∀ (j : Fin K) (a : X), ∫⁻ ω, qB j (Q ω) a ∂P_Q = Ke j a)
    {n M : ℕ} (enc : Fin M → Fin n → Fin L) (dec : (Fin n → X × Fin L) → Fin M)
    (m : Fin M) (c_m : Fin n → Fin L) (henc : ∀ t, enc m t = c_m t)
    (y_vec : Fin n → X × Fin L) :
    let P_S := shiftSecretMeasure.{u} L
    let _ := isProbabilityMeasure_shiftSecretMeasure.{u} L
    let scheme := shiftWatermarkScheme pC qB enc dec
    let S_pi := Measure.pi (fun _ : Fin n ↦ P_S)
    let Q_pi := Measure.pi (fun _ : Fin n ↦ P_Q)
    let R_pi := Measure.pi (fun _ : Fin n ↦ (volume : Measure unitInterval))
    let A : Set ((Fin n → ULift.{u} (Fin L × unitInterval)) × (Fin n → Ω_Q) ×
        (Fin n → unitInterval)) :=
      {q | seqTokenSampler scheme m q.1 (Q ∘ q.2.1) q.2.2 = (fun t ↦ (y_vec t).1) ∧
        (fun t ↦ (q.1 t).down.1) = (fun t ↦ (y_vec t).2)}
    MeasurableSet A ∧
      (S_pi.prod (Q_pi.prod R_pi)) A = dmcExtend n (shiftChan K pC Ke L) c_m y_vec := by
  intro P_S hPS scheme S_pi Q_pi R_pi A
  have hm_scheme := isMeasurableScheme_shiftWatermarkScheme (Q := Q) pC qB hq_m enc dec
  have hdn_m : Measurable (ULift.down : ULift.{u} (Fin L × unitInterval) → Fin L × unitInterval) :=
    MeasurableEquiv.ulift.measurable
  have hup_m : Measurable (ULift.up : Fin L × unitInterval → ULift.{u} (Fin L × unitInterval)) :=
    MeasurableEquiv.ulift.symm.measurable
  have hA_m : MeasurableSet A :=
    ((measurableSet_singleton _).preimage ((measurable_seqTokenSampler scheme Q
        hm_scheme).comp (measurable_const.prodMk measurable_id))).inter
      ((measurableSet_singleton _).preimage (measurable_pi_iff.mpr fun t ↦
        (measurable_fst.comp hdn_m).comp ((measurable_pi_apply t).comp measurable_fst)))
  refine ⟨hA_m, ?_⟩
  rw [Measure.prod_apply hA_m]
  have hinner (s_vec : Fin n → ULift.{u} (Fin L × unitInterval)) :
      (Q_pi.prod R_pi) (Prod.mk s_vec ⁻¹' A) = ∏ t : Fin n,
        if (s_vec t).down.1 = (y_vec t).2 then
          Ke (shiftStepKey pC (c_m t) (s_vec t)) (y_vec t).1 else 0 := by
    by_cases hsv : ∀ t : Fin n, (s_vec t).down.1 = (y_vec t).2
    · rw [Measure.prod_apply (hA_m.preimage measurable_prodMk_left)]
      have hR_eval (q_vec : Fin n → Ω_Q) :
          R_pi (Prod.mk q_vec ⁻¹' (Prod.mk s_vec ⁻¹' A)) = ∏ t : Fin n,
            qB (shiftStepKey pC (c_m t) (s_vec t)) (Q (q_vec t)) (y_vec t).1 := by
        have hpre_r : Prod.mk q_vec ⁻¹' (Prod.mk s_vec ⁻¹' A) =
            seqTokenSampler scheme m s_vec (Q ∘ q_vec) ⁻¹' {(fun t ↦ (y_vec t).1)} := by
          ext r; simp [A, funext hsv]
        have hm_sam : Measurable (seqTokenSampler scheme m s_vec (Q ∘ q_vec)) :=
          (measurable_seqTokenSampler scheme Q hm_scheme).comp
            (measurable_const.prodMk
              (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        rw [hpre_r, ← Measure.map_apply hm_sam (measurableSet_singleton _),
          map_seqTokenSampler_pi,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          seqTokenPMF_apply, seqTokenWeight_def]
        exact Finset.prod_congr rfl fun t _ ↦ by
          dsimp only [scheme, shiftWatermarkScheme]; rw [henc t]; rfl
      have hqm (t : Fin n) : Measurable fun ω ↦
          qB (shiftStepKey pC (c_m t) (s_vec t)) (Q ω) (y_vec t).1 := by
        rw [show (fun ω ↦ qB (shiftStepKey pC (c_m t) (s_vec t)) (Q ω) (y_vec t).1) = fun ω ↦
            ENNReal.ofReal (qB (shiftStepKey pC (c_m t) (s_vec t)) (Q ω) (y_vec t).1).toReal from
            funext fun ω ↦ (ENNReal.ofReal_toReal ((qB _ (Q ω)).apply_ne_top _)).symm]
        exact ENNReal.measurable_ofReal.comp
          (hq_m (shiftStepKey pC (c_m t) (s_vec t)) (y_vec t).1)
      simp_rw [hR_eval]; rw [lintegral_fin_nat_prod_eq_prod P_Q n _ hqm]
      exact Finset.prod_congr rfl fun t _ ↦ by simp [hKe, hsv t]
    · have hnot : (fun t ↦ (s_vec t).down.1) ≠ fun t ↦ (y_vec t).2 := fun he ↦ hsv (congrFun he)
      rw [show Prod.mk s_vec ⁻¹' A = ∅ by ext qr; simp [A, hnot], measure_empty]
      obtain ⟨t₀, ht₀⟩ := not_forall.mp hsv
      exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])).symm
  simp_rw [hinner]
  have hsm (t : Fin n) : Measurable fun s : ULift.{u} (Fin L × unitInterval) ↦
      if s.down.1 = (y_vec t).2 then Ke (shiftStepKey pC (c_m t) s) (y_vec t).1 else 0 :=
    Measurable.ite ((measurableSet_singleton _).preimage (measurable_fst.comp hdn_m))
      ((Measurable.of_discrete (f := fun k : Fin K ↦ Ke k (y_vec t).1)).comp
        (measurable_shiftStepKey.{u} pC (c_m t))) measurable_const
  rw [lintegral_fin_nat_prod_eq_prod P_S n _ hsm, dmcExtend_apply, PMF.pi_apply]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [show P_S = ((PMF.uniformFintype (Fin L)).toMeasure.prod
      (volume : Measure unitInterval)).map ULift.up from rfl, lintegral_map (hsm t) hup_m]
  have hm_p : Measurable fun p : Fin L × unitInterval ↦ if p.1 = (y_vec t).2 then
      Ke (samplePMF pC (unitBin L (c_m t + p.1) p.2)) (y_vec t).1 else 0 :=
    Measurable.ite ((measurableSet_singleton _).preimage measurable_fst)
      ((Measurable.of_discrete (f := fun k : Fin K ↦ Ke k (y_vec t).1)).comp
        ((measurable_samplePMF pC).comp (measurable_unitBin_comp L
          ((Measurable.of_discrete (f := fun v : Fin L ↦ c_m t + v)).comp measurable_fst)
          measurable_snd)))
      measurable_const
  change ∫⁻ p : Fin L × unitInterval, (if p.1 = (y_vec t).2 then
      Ke (samplePMF pC (unitBin L (c_m t + p.1) p.2)) (y_vec t).1 else 0)
    ∂((PMF.uniformFintype (Fin L)).toMeasure.prod volume) = _
  rw [lintegral_prod _ hm_p.aemeasurable, lintegral_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_fin, mul_comm]
  rw [Finset.sum_eq_single (y_vec t).2 (fun v _ hv ↦ by simp [hv])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, shiftChan, qAvg, PMF.ofFintype_apply]

private lemma schemeErrProb_shiftWatermarkScheme_le {X : Type u} {Ω_Q : Type v} {K L : ℕ}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Ω_Q] [NeZero K] [NeZero L]
    (pC : PMF (Fin K)) (qB : Fin K → PMF X → PMF X) (Ke : DiscreteChannel (Fin K) X)
    {P_Q : Measure Ω_Q} [IsProbabilityMeasure P_Q] {Q : Ω_Q → PMF X}
    (hq_m : ∀ (j : Fin K) (a : X), Measurable fun ω ↦ (qB j (Q ω) a).toReal)
    (hKe : ∀ (j : Fin K) (a : X), ∫⁻ ω, qB j (Q ω) a ∂P_Q = Ke j a)
    {n M M' : ℕ} [NeZero M] (hn1 : 0 < M')
    (enc : Fin M → Fin n → Fin L) (dec : (Fin n → X × Fin L) → Fin M)
    (C' : ChannelBlockCode (Fin L) (X × Fin L) n M') (h_le : M ≤ M')
    (henc : ∀ m t, enc m t = C'.encoder (Fin.castLE h_le m) t)
    (hdec : ∀ z, dec z = let mhat := C'.decoder z; if hm : mhat.1 < M then ⟨mhat.1, hm⟩ else 0) :
    schemeErrProb (shiftWatermarkScheme pC qB enc dec) (shiftSecretMeasure.{u} L) P_Q Q ≤
      maxBlockError (shiftChan K pC Ke L) C' := by
  let P_S := shiftSecretMeasure.{u} L
  have _ := isProbabilityMeasure_shiftSecretMeasure.{u} L
  let scheme := shiftWatermarkScheme pC qB enc dec
  have hm_scheme := isMeasurableScheme_shiftWatermarkScheme (Q := Q) pC qB hq_m enc dec
  let S_pi := Measure.pi (fun _ : Fin n ↦ P_S); let Q_pi := Measure.pi (fun _ : Fin n ↦ P_Q)
  let R_pi := Measure.pi (fun _ : Fin n ↦ (volume : Measure unitInterval))
  let errSet : Set (Fin M × (Fin n → ULift.{u} (Fin L × unitInterval)) × (Fin n → Ω_Q) ×
      (Fin n → unitInterval)) :=
    {p | scheme.decoder (seqTokenSampler scheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2) p.2.1 ≠ p.1}
  have herr_m : MeasurableSet errSet := measurableSet_errEvent scheme hm_scheme
  have herr_split : baseProbMeasure n M P_S P_Q errSet =
      ∑ m : Fin M, (M : ℝ≥0∞)⁻¹ * (S_pi.prod (Q_pi.prod R_pi)) {q | (m, q) ∈ errSet} :=
    baseProbMeasure_def n M P_S P_Q ▸ uniformFintype_prod_apply _ herr_m
  have hrow_le (m : Fin M) : (S_pi.prod (Q_pi.prod R_pi)) {q | (m, q) ∈ errSet} ≤
      ∑ y_vec ∈ Finset.univ.filter (fun y : Fin n → X × Fin L ↦
        C'.decoder y ≠ Fin.castLE h_le m),
        dmcExtend n (shiftChan K pC Ke L) (C'.encoder (Fin.castLE h_le m)) y_vec := by
    let c_m := C'.encoder (Fin.castLE h_le m)
    let A_m : (Fin n → X × Fin L) →
        Set ((Fin n → ULift.{u} (Fin L × unitInterval)) × (Fin n → Ω_Q) ×
          (Fin n → unitInterval)) := fun y_vec ↦
      {q | seqTokenSampler scheme m q.1 (Q ∘ q.2.1) q.2.2 = (fun t ↦ (y_vec t).1) ∧
        (fun t ↦ (q.1 t).down.1) = (fun t ↦ (y_vec t).2)}
    have hA_info (y_vec) := shiftEvent_measure_eq pC qB Ke hq_m hKe enc dec m c_m (henc m) y_vec
    have hA_disj : Set.PairwiseDisjoint (Finset.univ.filter (fun y : Fin n → X × Fin L ↦
          C'.decoder y ≠ Fin.castLE h_le m) : Set (Fin n → X × Fin L)) A_m :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨hx₁, hv₁⟩ ⟨hx₂, hv₂⟩ ↦ hne (funext fun t ↦
        Prod.ext (congrFun (hx₁.symm.trans hx₂) t) (congrFun (hv₁.symm.trans hv₂) t))
    have hsub : {q | (m, q) ∈ errSet} ⊆ ⋃ y_vec ∈ Finset.univ.filter
        (fun y : Fin n → X × Fin L ↦ C'.decoder y ≠ Fin.castLE h_le m), A_m y_vec := by
      intro q hq
      let y_vec : Fin n → X × Fin L := fun t ↦
        (seqTokenSampler scheme m q.1 (Q ∘ q.2.1) q.2.2 t, (q.1 t).down.1)
      refine Set.mem_iUnion₂.mpr ⟨y_vec, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd ↦ ?_⟩,
        rfl, rfl⟩
      apply hq
      change dec y_vec = m
      rw [hdec y_vec]
      simp [hd, Fin.val_castLE]
    calc (S_pi.prod (Q_pi.prod R_pi)) {q | (m, q) ∈ errSet}
        ≤ (S_pi.prod (Q_pi.prod R_pi)) (⋃ y_vec ∈ Finset.univ.filter (fun y : Fin n → X × Fin L ↦
            C'.decoder y ≠ Fin.castLE h_le m), A_m y_vec) := measure_mono hsub
      _ = ∑ y_vec ∈ Finset.univ.filter (fun y : Fin n → X × Fin L ↦
            C'.decoder y ≠ Fin.castLE h_le m), (S_pi.prod (Q_pi.prod R_pi)) (A_m y_vec) :=
          measure_biUnion_finset hA_disj fun y_vec _ ↦ (hA_info y_vec).1
      _ = _ := Finset.sum_congr rfl fun y_vec _ ↦ (hA_info y_vec).2
  have herr_ennreal :
      baseProbMeasure n M P_S P_Q errSet ≤
        ENNReal.ofReal (maxBlockError (shiftChan K pC Ke L) C') := by
    have hcw_le (m : Fin M) : (∑ y_vec ∈ Finset.univ.filter (fun y : Fin n → X × Fin L ↦
          C'.decoder y ≠ Fin.castLE h_le m),
          dmcExtend n (shiftChan K pC Ke L) (C'.encoder (Fin.castLE h_le m)) y_vec) ≤
          ENNReal.ofReal (maxBlockError (shiftChan K pC Ke L) C') := by
      have hcw := codeWordError_le_maxBlockError (shiftChan K pC Ke L) C' (Fin.castLE h_le m)
      rw [codeWordError_def, ← Finset.sum_filter] at hcw
      rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun y _ ↦
          (dmcExtend n (shiftChan K pC Ke L) _).apply_ne_top y),
        ENNReal.toReal_sum fun y _ ↦ (dmcExtend n (shiftChan K pC Ke L) _).apply_ne_top y]
      exact ENNReal.ofReal_le_ofReal hcw
    calc baseProbMeasure n M P_S P_Q errSet
        ≤ ∑ m : Fin M, (M : ℝ≥0∞)⁻¹ * ENNReal.ofReal (maxBlockError (shiftChan K pC Ke L) C') := by
          rw [herr_split]; exact Finset.sum_le_sum fun m _ ↦
            mul_le_mul' le_rfl ((hrow_le m).trans (hcw_le m))
      _ = ENNReal.ofReal (maxBlockError (shiftChan K pC Ke L) C') := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne M))
              (ENNReal.natCast_ne_top M), one_mul]
  rw [schemeErrProb_def, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (maxBlockError_nonneg (shiftChan K pC Ke L) C' hn1)
    herr_ennreal

/-- Every rate `0 ≤ R < singleLetterMI P_W P_Q Q x_rule` for a valid channel rule is
operationally achievable. -/
theorem isAchievableWatermarkRate_of_lt_singleLetterMI {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] {W : Type*} [MeasurableSpace W]
    {P_W : Measure W} {P_Q : Measure Ω_Q} [IsProbabilityMeasure P_Q]
    {Q : Ω_Q → PMF X} {x_rule : W → PMF X → X}
    (hvalid : IsValidChannelRule P_W Q x_rule)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < singleLetterMI P_W P_Q Q x_rule) :
    IsAchievableWatermarkRate P_Q Q R := by
  classical
  have : DiscreteMeasurableSpace X := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  obtain ⟨K, _, pC, qB, Ke, hq_dist, hq_m, hKe, hR_cell⟩ :=
    exists_gridChannel_of_lt_singleLetterMI hvalid hR
  obtain ⟨L, _, hR_cap⟩ := exists_shiftChan_lt_infoCapacity pC Ke hR_cell
  let Chan := shiftChan K pC Ke L; let R' : ℝ := (R + infoCapacity Chan) / 2
  obtain ⟨_, M', C', hM'_rate, hC'_tend⟩ := isAchievableMaxRate_of_lt_infoCapacity
    (W := Chan) (R := R') (by dsimp [R']; linarith) (by dsimp [R']; linarith)
  let δ : ℝ := R' - R; have hδ : 0 < δ := by dsimp [δ, R']; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  have hN₀_pos : 1 ≤ N₀ := Nat.pos_of_ne_zero fun h ↦ by
    have : 0 < 1 / δ := by positivity
    linarith [show (N₀ : ℝ) = 0 by simp [h]]
  let k : ℕ → ℕ := fun n ↦ ⌈(n : ℝ) * R⌉₊
  have hk_rate (n : ℕ) (hn : 1 ≤ n) : R ≤ (k n : ℝ) / n :=
    (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by rw [mul_comm]; exact Nat.le_ceil _)
  have hk_le_M' (n : ℕ) (hn : N₀ ≤ n) : 2 ^ k n ≤ M' n := by
    have hn1 := hN₀_pos.trans hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hceil := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hR0)
    have hnδ : 1 ≤ (n : ℝ) * δ :=
      ((div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₀ (by exact_mod_cast hn))).le
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : ((2 ^ k n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R') := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [δ] at hnδ; linarith)
    have hR'_le := (hM'_rate n hn1).2
    rw [Real.logb, le_div_iff₀ hn_pos, le_div_iff₀ hlog2] at hR'_le
    have hexp : (2 : ℝ) ^ ((n : ℝ) * R') ≤ M' n := by
      rw [← Real.exp_log (Nat.cast_pos.mpr (hM'_rate n hn1).1), Real.rpow_def_of_pos (by norm_num)]
      exact Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast hpow.trans hexp
  let encSym : ∀ n, Fin (2 ^ k n) → Fin n → Fin L := fun n m t ↦
    if h : 2 ^ k n ≤ M' n then (C' n).encoder (Fin.castLE h m) t else 0
  let decSym : ∀ n, (Fin n → X × Fin L) → Fin (2 ^ k n) := fun n z ↦
    if _ : 2 ^ k n ≤ M' n then
      let mhat := (C' n).decoder z; if hm : mhat.1 < 2 ^ k n then ⟨mhat.1, hm⟩ else 0 else 0
  let scheme : ∀ n, WatermarkScheme X (ULift.{u} (Fin L × unitInterval)) n (2 ^ k n) := fun n ↦
    shiftWatermarkScheme pC qB (encSym n) (decSym n)
  have hPS_prob : IsProbabilityMeasure (shiftSecretMeasure.{u} L) :=
    isProbabilityMeasure_shiftSecretMeasure L
  have hdf (n : ℕ) : IsDistortionFree (scheme n) (shiftSecretMeasure.{u} L) :=
    isDistortionFree_shiftWatermarkScheme pC qB hq_dist (encSym n) (decSym n)
  have hmeas (n : ℕ) : IsMeasurableScheme (scheme n) Q :=
    isMeasurableScheme_shiftWatermarkScheme pC qB hq_m (encSym n) (decSym n)
  have herr_le (n : ℕ) (hn : N₀ ≤ n) :
      schemeErrProb (scheme n) (shiftSecretMeasure.{u} L) P_Q Q ≤ maxBlockError Chan (C' n) := by
    have h_le : 2 ^ k n ≤ M' n := hk_le_M' n hn
    exact schemeErrProb_shiftWatermarkScheme_le pC qB Ke hq_m hKe
      (hM'_rate n (hN₀_pos.trans hn)).1 (encSym n) (decSym n) (C' n) h_le
      (fun m t ↦ dite_eq_left_of_eq_true (eq_true h_le))
      (fun z ↦ dite_eq_left_of_eq_true (eq_true h_le))
  refine IsAchievableWatermarkRateFor.isAchievableWatermarkRate
    (S := ULift.{u} (Fin L × unitInterval)) (P_S := shiftSecretMeasure.{u} L) ?_
  rw [isAchievableWatermarkRateFor_def]
  exact ⟨hR0, hPS_prob, k, scheme, hk_rate, hdf, hmeas, squeeze_zero'
    (Eventually.of_forall fun n ↦ schemeErrProb_nonneg _ _ _ _)
    (eventually_atTop.mpr ⟨N₀, herr_le⟩) hC'_tend⟩

end AchievabilityProof

section ConverseBoundForBddAbove

/-- Every achievable watermarking rate is bounded above by `Real.logb 2 (Fintype.card X)`. -/
theorem isAchievableWatermarkRate_le_logb_card {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] {P_Q : Measure Ω_Q} [IsProbabilityMeasure P_Q]
    {Q : Ω_Q → PMF X} {R : ℝ} (hR : IsAchievableWatermarkRate P_Q Q R) :
    R ≤ Real.logb 2 (Fintype.card X) := by
  have : DiscreteMeasurableSpace X := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  rw [isAchievableWatermarkRate_def] at hR
  obtain ⟨hR0, S, mS, P_S, hPS, k, scheme, hk_rate, _, hmeas, herr_tend⟩ := hR
  rcases eq_or_lt_of_le hR0 with rfl | hR_pos
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := X))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : ∀ᶠ n : ℕ in Filter.atTop, (1 - schemeErrProb (scheme n) (P_S n) P_Q Q) * R ≤
      Real.logb 2 (Fintype.card X) + 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (max 1 ⌈1 / R⌉₊)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h1nR : 1 ≤ (n : ℝ) * R := (div_le_iff₀ hR_pos).mp <|
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right 1 _) hn)
    have hkn_ge1 : 1 ≤ k n := by
      exact_mod_cast h1nR.trans (mul_comm R (n : ℝ) ▸ (le_div_iff₀ hn_pos).mp (hk_rate n hn1))
    let M : ℕ := 2 ^ k n; have hM2 : 2 ≤ M := Nat.le_self_pow (by omega : k n ≠ 0) 2
    let _ := mS n; have _ := hPS n; let S_pi := Measure.pi fun _ : Fin n ↦ P_S n
    let QR_pi := (Measure.pi fun _ : Fin n ↦ P_Q).prod
      (Measure.pi fun _ : Fin n ↦ (volume : Measure unitInterval))
    let P_s := (PMF.uniformFintype (Fin M)).toMeasure.prod QR_pi
    let E : Set (Fin M × (Fin n → S n) × (Fin n → Ω_Q) × (Fin n → unitInterval)) :=
      {p | (scheme n).decoder (seqTokenSampler (scheme n) p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2)
        p.2.1 ≠ p.1}
    have hE_m : MeasurableSet E := measurableSet_errEvent (scheme n) (hmeas n)
    let g_err : (Fin n → S n) → ℝ := fun s ↦ P_s.real {p | (p.1, s, p.2) ∈ E}
    have hg_m (m : Fin M) : Measurable fun s ↦ QR_pi {qr | (m, s, qr) ∈ E} :=
      measurable_measure_prodMk_left (hE_m.preimage (measurable_const.prodMk measurable_id))
    have hg_eq : (fun s ↦ P_s {p | (p.1, s, p.2) ∈ E}) =
        fun s ↦ ∑ m : Fin M, (M : ℝ≥0∞)⁻¹ * QR_pi {qr | (m, s, qr) ∈ E} := funext fun s ↦
      uniformFintype_prod_apply QR_pi (hE_m.preimage
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    have hg_enn : Measurable fun s ↦ P_s {p | (p.1, s, p.2) ∈ E} :=
      hg_eq ▸ Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (hg_m m)
    have hg_int : Integrable g_err S_pi := integrable_of_bounded S_pi
      (ENNReal.measurable_toReal.comp hg_enn) fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have hint_err : ∫ s, g_err s ∂S_pi = schemeErrProb (scheme n) (P_S n) P_Q Q := by
      have hlin : ∫⁻ s, P_s {p | (p.1, s, p.2) ∈ E} ∂S_pi = baseProbMeasure n M (P_S n) P_Q E := by
        rw [hg_eq, lintegral_finsetSum Finset.univ (f := fun m s ↦ (M : ℝ≥0∞)⁻¹ *
            QR_pi {qr | (m, s, qr) ∈ E}) fun m _ ↦ measurable_const.mul (hg_m m),
          baseProbMeasure_def, uniformFintype_prod_apply _ hE_m]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [lintegral_const_mul _ (hg_m m)]; congr 1
        exact (Measure.prod_apply (hE_m.preimage (measurable_const.prodMk measurable_id))).symm
      rw [schemeErrProb_def, Measure.real, ← hlin]
      exact integral_toReal hg_enn.aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top _ _)
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, g_err s₀ ≤ schemeErrProb (scheme n) (P_S n) P_Q Q := by
      by_contra hno; push Not at hno
      have hpos : 0 < ∫ s, (g_err s - schemeErrProb (scheme n) (P_S n) P_Q Q) ∂S_pi := by
        rw [integral_pos_iff_support_of_nonneg (fun s ↦ sub_nonneg.mpr (hno s).le)
          (hg_int.sub (integrable_const _)), show Function.support _ = Set.univ by
            ext s; simp [sub_eq_zero, (hno s).ne'], measure_univ]; exact zero_lt_one
      rw [integral_sub hg_int (integrable_const _), hint_err, integral_const, probReal_univ,
        one_smul, sub_self] at hpos; exact lt_irrefl 0 hpos
    let U : Fin M × (Fin n → Ω_Q) × (Fin n → unitInterval) → Fin M := Prod.fst
    let V : Fin M × (Fin n → Ω_Q) × (Fin n → unitInterval) → (Fin n → X) :=
      fun p ↦ seqTokenSampler (scheme n) p.1 s₀ (Q ∘ p.2.1) p.2.2
    have hV : Measurable V := (measurable_seqTokenSampler (scheme n) Q (hmeas n)).comp
      (measurable_fst.prodMk (measurable_const.prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
    have hcent := condEntropyRVReal_sub_log_two_le_mul_error (P := P_s) (X := Fin M)
      (Y := Fin n → X) (by simpa using hM2) measurable_fst.aemeasurable hV.aemeasurable
      (gHat := fun x_vec ↦ (scheme n).decoder x_vec s₀) Measurable.of_discrete
    have hcond_eq : condEntropyRVReal U V P_s = Real.log M - (mutualInfoRV U V P_s).toReal := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_fst.aemeasurable hV.aemeasurable,
        shannonEntropyRVReal_def, show P_s.map U = (PMF.uniformFintype (Fin M)).toMeasure from
          Measure.fst_prod, (shannonEntropyReal_eq_log_card_iff _).2 fun x ↦ by
            rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
              PMF.uniformFintype_apply, Fintype.card_fin], Fintype.card_fin]; ring
    have hmi_le : (mutualInfoRV U V P_s).toReal ≤ (n : ℝ) * Real.log (Fintype.card X) := by
      rw [mutualInfoRV_comm measurable_fst.aemeasurable hV.aemeasurable,
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV.aemeasurable measurable_fst.aemeasurable,
        shannonEntropyRVReal_def]
      calc shannonEntropyReal (P_s.map V) - condEntropyRVReal V U P_s
          ≤ shannonEntropyReal (P_s.map V) := sub_le_self _ (condEntropyRVReal_nonneg _ _ _)
        _ ≤ Real.log (Fintype.card (Fin n → X)) := shannonEntropyReal_le_log_card _
        _ = (n : ℝ) * Real.log (Fintype.card X) := by
            rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hM_mul : (n : ℝ) * R * Real.log 2 ≤ Real.log M := by
      rw [show (M : ℝ) = (2 : ℝ) ^ k n by simp [M], Real.log_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_comm R (n : ℝ) ▸ (le_div_iff₀ hn_pos).mp (hk_rate n hn1)) hlog2.le
    have h_err_mul : P_s.real {p | (scheme n).decoder (V p) s₀ ≠ U p} *
        Real.log ((Fintype.card (Fin M) : ℝ) - 1) ≤
        schemeErrProb (scheme n) (P_S n) P_Q Q * Real.log M :=
      mul_le_mul hs₀ (by rw [Fintype.card_fin]; exact Real.log_le_log (by linarith) (by linarith))
        (Real.log_nonneg (by rw [Fintype.card_fin]; linarith)) (schemeErrProb_nonneg _ _ _ _)
    have hscaled : (1 - schemeErrProb (scheme n) (P_S n) P_Q Q) * ((n : ℝ) * R * Real.log 2) ≤
        (n : ℝ) * Real.log (Fintype.card X) + Real.log 2 :=
      (mul_le_mul_of_nonneg_left hM_mul (sub_nonneg.mpr (schemeErrProb_le_one _ _ _ _))).trans
        (by linarith)
    have hfrac : (1 - schemeErrProb (scheme n) (P_S n) P_Q Q) * R ≤
        ((n : ℝ) * Real.log (Fintype.card X) + Real.log 2) / ((n : ℝ) * Real.log 2) :=
      (le_div_iff₀ (mul_pos hn_pos hlog2)).mpr (by linarith [hscaled])
    rw [Real.logb]
    exact hfrac.trans_eq (by field_simp [hn_pos.ne', hlog2.ne'])
  exact le_of_tendsto_of_tendsto
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub herr_tend).mul_const R)
    (by simpa using (tendsto_const_nhds (x := Real.logb 2 (Fintype.card X))).add
          tendsto_one_div_atTop_nhds_zero_nat) hstep

/-- The set of operationally achievable watermarking rates is bounded above by `log₂ |X|`. -/
theorem bddAbove_isAchievableWatermarkRate {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    BddAbove {R : ℝ | IsAchievableWatermarkRate P_Q Q R} :=
  ⟨Real.logb 2 (Fintype.card X), fun _ hR ↦ isAchievableWatermarkRate_le_logb_card hR⟩

end ConverseBoundForBddAbove

section MainAchievability

/-- **Theorem 4.1 (Achievability direction)**: for every base token distribution law `(P_Q, Q)`,
`singleLetterCapacity P_Q Q ≤ watermarkOperationalCapacity P_Q Q`. -/
theorem singleLetterCapacity_le_watermarkOperationalCapacity {X : Type u} {Ω_Q : Type v}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_Q] (P_Q : Measure Ω_Q) [IsProbabilityMeasure P_Q] (Q : Ω_Q → PMF X) :
    singleLetterCapacity P_Q Q ≤ watermarkOperationalCapacity P_Q Q := by
  have hop_nonneg : 0 ≤ watermarkOperationalCapacity P_Q Q := by
    rw [watermarkOperationalCapacity_def]
    by_cases hne : {R : ℝ | IsAchievableWatermarkRate P_Q Q R}.Nonempty
    · obtain ⟨R₀, hR₀⟩ := hne
      have h0 : IsAchievableWatermarkRate P_Q Q R₀ := hR₀; rw [isAchievableWatermarkRate_def] at h0
      exact h0.1.trans (le_csSup (bddAbove_isAchievableWatermarkRate P_Q Q) hR₀)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  by_cases hsl : {r : ℝ | ∃ (W : Type u) (mW : MeasurableSpace W) (P_W : @Measure W mW)
      (x_rule : W → PMF X → X), @IsValidChannelRule X W Ω_Q _ mW _ P_W Q x_rule ∧
        r = @singleLetterMI X W Ω_Q _ mW _ P_W P_Q Q x_rule}.Nonempty
  · rw [singleLetterCapacity_def]; refine le_of_forall_lt_imp_le_of_dense fun R hR ↦ ?_
    rcases lt_or_ge R 0 with hR_neg | hR0
    · exact hR_neg.le.trans hop_nonneg
    · obtain ⟨r, ⟨W, mW, P_W, x_rule, hvalid, rfl⟩, hRr⟩ := exists_lt_of_lt_csSup hsl hR
      rw [watermarkOperationalCapacity_def]
      exact le_csSup (bddAbove_isAchievableWatermarkRate P_Q Q)
        (@isAchievableWatermarkRate_of_lt_singleLetterMI X Ω_Q _ _ _ _ _ W mW P_W P_Q _ Q x_rule
          hvalid R hR0 hRr)
  · rw [singleLetterCapacity_def, Set.not_nonempty_iff_eq_empty.mp hsl, Real.sSup_empty]
    exact hop_nonneg

end MainAchievability

end Papers.arxiv_2602_07235
