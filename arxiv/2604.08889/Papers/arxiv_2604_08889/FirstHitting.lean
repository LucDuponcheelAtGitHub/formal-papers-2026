module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.HuntHypothesis
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import PaperLib.Probability.LevyProcess.TwoSidedExit
public import Papers.arxiv_2604_08889.PathHitting

import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
import PaperLib.Probability.LevyProcess.ResolventDensity
import PaperLib.Probability.LevyProcess.ScaleFunction
import PaperLib.Probability.LevyProcess.ScaleFunctionExistence
import Papers.arxiv_2604_08889.PathResolvent

/-!
# First-Hitting Path Decomposition (`τ_{\{-x\}} = τ^-_{\{-x\}} + τ^+_Z`)

Supporting module for `Papers.arxiv_2604_08889.PathDecomposition` establishing atomlessness of
`L_t`, `inf_{[0, t]} L`, and `sup_{[0, t]} L` for Lebesgue-almost every `t > 0`, the intermediate
value property for paths without positive jumps, and the almost sure path-decomposition identity
equating `firstHittingTime L {-x}` (`inf {t > 0 | L_t = -x}`) with `τ^-_{-x} + τ^+_Z (post-τ)`
for all `x ≥ 0`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.firstHittingTime_eq_twoStage_ae`: almost sure equality between
  `firstHittingTime L {-x}` and `firstDownCrossing (L · ω) (-x) + firstUpCrossing (post-τ) Z`
  for all `x ≥ 0`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal NNRat ProbabilityTheory Topology

namespace Papers.arxiv_2604_08889

section FirstHittingDecomposition

private lemma continuousWithinAt_Ici_cadlag_fh {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ici t) t := by
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici (Real.toNNReal t)) (Real.toNNReal t) :=
    (Ioi_union_left (a := Real.toNNReal t)).symm ▸ continuousWithinAt_union.mpr
      ⟨hf.isRightContinuous _, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

private lemma isCadlag_shift_sub_fh {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : IsCadlag (fun s : ℝ≥0 ↦ f (t₀ + (s : ℝ)) - f t₀) := by
  refine IsCadlag.sub ⟨fun a ↦ ((hf.isRightContinuous (⟨t₀, ht₀⟩ + a)).comp
    (continuous_const.add continuous_id).continuousWithinAt
    fun _ hb ↦ add_lt_add_right hb _).congr (fun _ _ ↦ rfl) rfl, fun a ↦ ?_⟩ IsCadlag.const
  obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (⟨t₀, ht₀⟩ + a)
  exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hb ↦ add_lt_add_right hb _⟩)⟩

private lemma bddBelow_image_Icc_cadlag {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {v : ℝ} (hv : 0 ≤ v) : BddBelow (f '' Icc 0 v) := by
  have hbdd := isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨v, hv⟩))
  rw [show (fun s : ℝ≥0 ↦ f (s : ℝ)) '' Icc 0 ⟨v, hv⟩ = f '' Icc 0 v from by
    ext y; exact ⟨fun ⟨s, ⟨_, hst⟩, hy⟩ ↦ ⟨s, ⟨s.2, hst⟩, hy⟩,
      fun ⟨s, ⟨hs0, hst⟩, hy⟩ ↦ ⟨⟨s, hs0⟩, ⟨bot_le, hst⟩, hy⟩⟩] at hbdd
  exact hbdd.bddBelow

private lemma integrable_L_ind_fh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t)
    {A : Set ℝ} [DecidablePred (· ∈ A)] (hAm : MeasurableSet A) :
    Integrable (fun ω ↦ if L t ω ∈ A then (1 : ℝ) else 0) P := by
  have := hL.isProbabilityMeasure
  have hm := hL.measurable_eval ht
  refine Integrable.of_bound
    (measurable_const.ite (hm hAm) measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  split_ifs <;> simp

private lemma integrableOn_exp_neg_prob_L_fh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {q : ℝ} (hq : 0 < q)
    {A : Set ℝ} (hAm : MeasurableSet A) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * P.real {ω | L t ω ∈ A}) (Ioi 0) volume := by
  classical
  have := hL.isProbabilityMeasure
  have hdom : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q
  have hF_meas : Measurable (fun p : Ω × ℝ ↦
      if L (max p.2 0) p.1 ∈ A then (1 : ℝ) else 0) :=
    measurable_const.ite (hL.measurable_uncurry hAm) measurable_const
  have hint_meas : Measurable (fun t : ℝ ↦
      ∫ ω, (if L (max t 0) ω ∈ A then (1 : ℝ) else 0) ∂P) := by
    have hnn : ∀ p : Ω × ℝ, 0 ≤ (if L (max p.2 0) p.1 ∈ A then (1 : ℝ) else 0) := fun _ ↦ by
      split_ifs <;> positivity
    convert ((ENNReal.measurable_ofReal.comp hF_meas).lintegral_prod_left' (μ := P)).ennreal_toReal
      using 1
    ext t; dsimp only [Function.comp_apply]
    have hint_t := integrable_L_ind_fh hL (le_max_right t 0) hAm
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun ω ↦ hnn (ω, t)),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hnn (ω, t))]
  have haesm : AEStronglyMeasurable
      (fun t : ℝ ↦ q * Real.exp (-q * t) * P.real {ω | L t ω ∈ A}) (volume.restrict (Ioi 0)) := by
    have hm_pre : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t)) :=
      measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    refine (hm_pre.mul hint_meas).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Pi.mul_apply]
    rw [max_eq_left ht.out.le]
    have hm_set : MeasurableSet {ω | L t ω ∈ A} := (hL.measurable_eval ht.out.le) hAm
    have hind : (fun ω ↦ if L t ω ∈ A then (1 : ℝ) else 0) =
        {ω | L t ω ∈ A}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    rw [hind, integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one]
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hle : P.real {ω | L t ω ∈ A} ≤ 1 := by
    rw [measureReal_def]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
  exact mul_le_of_le_one_right (by positivity) hle

private lemma integrableOn_exp_neg_prob_sInf_fh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {q : ℝ} (hq : 0 < q)
    {A : Set ℝ} (hAm : MeasurableSet A) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ∈ A})
      (Ioi 0) volume := by
  classical
  have := hL.isProbabilityMeasure
  have hdom : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q
  have hF_meas : Measurable (fun p : Ω × ℝ ↦
      if sInf ((L · p.1) '' Icc 0 (max p.2 0)) ∈ A then (1 : ℝ) else 0) :=
    measurable_const.ite (hL.measurable_sInf_uncurry hAm) measurable_const
  have hint_meas : Measurable (fun t : ℝ ↦
      ∫ ω, (if sInf ((L · ω) '' Icc 0 (max t 0)) ∈ A then (1 : ℝ) else 0) ∂P) := by
    have hnn : ∀ p : Ω × ℝ,
        0 ≤ (if sInf ((L · p.1) '' Icc 0 (max p.2 0)) ∈ A then (1 : ℝ) else 0) := fun _ ↦ by
      split_ifs <;> positivity
    convert ((ENNReal.measurable_ofReal.comp hF_meas).lintegral_prod_left' (μ := P)).ennreal_toReal
      using 1
    ext t; dsimp only [Function.comp_apply]
    have hm_t := hL.measurable_sInf_Icc (le_max_right t 0)
    have hint_t : Integrable
        (fun ω ↦ if sInf ((L · ω) '' Icc 0 (max t 0)) ∈ A then (1 : ℝ) else 0) P :=
      Integrable.of_bound
        (measurable_const.ite (hm_t hAm) measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun ω ↦ hnn (ω, t)),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hnn (ω, t))]
  have haesm : AEStronglyMeasurable
      (fun t : ℝ ↦ q * Real.exp (-q * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ∈ A})
      (volume.restrict (Ioi 0)) := by
    have hm_pre : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t)) :=
      measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    refine (hm_pre.mul hint_meas).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Pi.mul_apply]
    rw [max_eq_left ht.out.le]
    have hm_set : MeasurableSet {ω | sInf ((L · ω) '' Icc 0 t) ∈ A} :=
      (hL.measurable_sInf_Icc ht.out.le) hAm
    have hind : (fun ω ↦ if sInf ((L · ω) '' Icc 0 t) ∈ A then (1 : ℝ) else 0) =
        {ω | sInf ((L · ω) '' Icc 0 t) ∈ A}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    rw [hind, integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one]
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hle : P.real {ω | sInf ((L · ω) '' Icc 0 t) ∈ A} ≤ 1 := by
    rw [measureReal_def]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
  exact mul_le_of_le_one_right (by positivity) hle

open scoped Pointwise in
private lemma integrableOn_exp_neg_prob_sSup_fh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {q : ℝ} (hq : 0 < q)
    {A : Set ℝ} (hAm : MeasurableSet A) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * P.real {ω | sSup ((L · ω) '' Icc 0 t) ∈ A})
      (Ioi 0) volume := by
  have hneg := integrableOn_exp_neg_prob_sInf_fh (isLevyProcess_neg hL) hq
    (A := (- ·) ⁻¹' A) (measurable_neg hAm)
  refine hneg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  have hset_eq : {ω | sInf ((fun s ↦ -L s ω) '' Icc 0 t) ∈ (- ·) ⁻¹' A} =
      {ω | sSup ((L · ω) '' Icc 0 t) ∈ A} := by
    ext ω
    have hset : (fun s ↦ -L s ω) '' Icc 0 t = -((L · ω) '' Icc 0 t) := by
      ext y; constructor <;> rintro ⟨x, hx, hxy⟩ <;> exact ⟨x, hx, by linarith⟩
    change -sInf ((fun s ↦ -L s ω) '' Icc 0 t) ∈ A ↔ sSup ((L · ω) '' Icc 0 t) ∈ A
    rw [hset, Real.sInf_neg, neg_neg]
  rw [hset_eq]

private lemma ae_prob_L_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) (c : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P {ω | L t ω = c} = 0 := by
  classical
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  let h_test : ℝ → ℝ := fun x ↦ if x = c then 1 else 0
  have hm : Measurable h_test := measurable_const.ite (measurableSet_singleton c) measurable_const
  have hbd : ∃ C : ℝ, ∀ x : ℝ, |h_test x| ≤ C := ⟨1, fun x ↦ by
    dsimp [h_test]; split_ifs <;> norm_num⟩
  have hconv := h.integral_exp_neg_prob_L_eq_convolution htop zero_lt_one hm hbd
  have hlhs : (∫ t in Ioi (0 : ℝ), 1 * Real.exp (-1 * t) * ∫ ω, h_test (L t ω) ∂P) =
      ∫ t in Ioi (0 : ℝ), 1 * Real.exp (-1 * t) * P.real {ω | L t ω = c} := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    congr 1
    have hind : (fun ω ↦ h_test (L t ω)) = {ω | L t ω = c}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [h_test, Set.indicator_apply]
    have hm_set : MeasurableSet {ω | L t ω = c} :=
      (hL.measurable_eval ht.out.le) (measurableSet_singleton c)
    rw [hind, integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one]
  have hrhs : (∫ x : ℝ, h_test x * (laplaceRightInverse ψ 1 *
      Real.exp (-laplaceRightInverse ψ 1 * x) *
      ∫ t in Ioi (0 : ℝ), 1 * Real.exp (-1 * t) *
        ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
          then Real.exp (laplaceRightInverse ψ 1 * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c :=
      ae_iff.mpr (by simp)
    filter_upwards [hae] with x hx
    simp [h_test, hx]
  have hint_zero :
      ∫ t in Ioi (0 : ℝ), 1 * Real.exp (-1 * t) * P.real {ω | L t ω = c} = 0 := by
    linarith [hlhs, hrhs, hconv]
  have hint_on : IntegrableOn (fun t : ℝ ↦ 1 * Real.exp (-1 * t) * P.real {ω | L t ω = c})
      (Ioi 0) volume :=
    integrableOn_exp_neg_prob_L_fh hL zero_lt_one (measurableSet_singleton c)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ 1 * Real.exp (-1 * t) * P.real {ω | L t ω = c} :=
    ae_of_all _ fun t ↦ mul_nonneg (mul_nonneg zero_le_one (Real.exp_pos _).le) measureReal_nonneg
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_on).mp hint_zero
  filter_upwards [hae0] with t ht
  have hmul : 1 * Real.exp (-1 * t) ≠ 0 := mul_ne_zero one_ne_zero (Real.exp_ne_zero _)
  have hreal0 : P.real {ω | L t ω = c} = 0 := (mul_eq_zero.mp ht).resolve_left hmul
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal0

private lemma ae_prob_sInf_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {u : ℝ} (hu : 0 < u) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P {ω | sInf ((L · ω) '' Icc 0 t) = -u} = 0 := by
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  set Φ1 := laplaceRightInverse ψ 1
  have hΦ1_pos : 0 < Φ1 :=
    laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop zero_lt_one
  let un (n : ℕ) : ℝ := u + 1 / ((n : ℝ) + 1)
  have hun_pos (n : ℕ) : 0 < un n := by positivity
  have hun_lim : Tendsto un atTop (𝓝 u) := by
    simpa [un] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hres_lim : Tendsto (fun n ↦ Φ1⁻¹ * resolventDensity P L 1 Φ1 (-un n)) atTop
      (𝓝 (Φ1⁻¹ * resolventDensity P L 1 Φ1 (-u))) := by
    have hW := isScaleFunction_canonicalScaleFunction h htop zero_lt_one
    have hrew (y : ℝ) (hy : 0 < y) :
        resolventDensity P L 1 Φ1 (-y) =
          (deriv ψ Φ1)⁻¹ * Real.exp (Φ1 * y) - canonicalScaleFunction P L ψ 1 y := by
      have hivan := ivanovs_identity_resolvent h htop zero_lt_one hW hy
      obtain ⟨hd_pos, _⟩ := h.hasDerivAt_laplaceRightInverse htop zero_lt_one
      dsimp only at hivan
      rw [hivan, mul_sub, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
      ring
    have hlim_dens : Tendsto (fun n ↦ resolventDensity P L 1 Φ1 (-un n)) atTop
        (𝓝 (resolventDensity P L 1 Φ1 (-u))) := by
      rw [hrew u hu]
      refine Tendsto.congr' (Eventually.of_forall fun n ↦ (hrew (un n) (hun_pos n)).symm) ?_
      have hcont : ContinuousWithinAt (canonicalScaleFunction P L ψ 1) (Ici 0) u :=
        hW.continuousOn.continuousWithinAt (mem_Ici.mpr hu.le)
      have hW_lim := hcont.tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hun_lim, Eventually.of_forall fun n ↦ (hun_pos n).le⟩)
      exact ((Real.continuous_exp.continuousAt.tendsto.comp
        (hun_lim.const_mul Φ1)).const_mul (deriv ψ Φ1)⁻¹).sub hW_lim
    exact hlim_dens.const_mul Φ1⁻¹
  have hL_lim :
      Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * P.real {ω | L t ω < -un n})
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * P.real {ω | L t ω < -u})) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ Real.exp (-1 * t))
      (fun n ↦ by
        simpa only [one_mul, mem_Iio] using
          (integrableOn_exp_neg_prob_L_fh hL zero_lt_one (A := Iio (-un n))
            measurableSet_Iio).aestronglyMeasurable)
      (integrableOn_exp_mul_Ioi (by norm_num) 0)
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hle : P.real {ω | L t ω < -un n} ≤ 1 := by
          rw [measureReal_def]
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le hle) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    refine tendsto_const_nhds.mul ?_
    have hmono : Monotone (fun n : ℕ ↦ {ω | L t ω < -un n}) := fun m n hmn ω hω ↦ by
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      dsimp [un] at hω ⊢; linarith
    have hunion : {ω | L t ω < -u} = ⋃ n : ℕ, {ω | L t ω < -un n} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hω
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
        exact ⟨n, by dsimp [un]; linarith⟩
      · rintro ⟨n, hn⟩
        have hdiv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        dsimp [un] at hn; linarith
    rw [hunion]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hmono)
  have hsInf_lim :
      Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ),
          Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ≤ -un n})
        atTop (𝓝 (∫ t in Ioi (0 : ℝ),
          Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) < -u})) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ Real.exp (-1 * t))
      (fun n ↦ by
        simpa only [one_mul, mem_Iic] using
          (integrableOn_exp_neg_prob_sInf_fh hL zero_lt_one (A := Iic (-un n))
            measurableSet_Iic).aestronglyMeasurable)
      (integrableOn_exp_mul_Ioi (by norm_num) 0)
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hle : P.real {ω | sInf ((L · ω) '' Icc 0 t) ≤ -un n} ≤ 1 := by
          rw [measureReal_def]
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le hle) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    refine tendsto_const_nhds.mul ?_
    have hmono : Monotone (fun n : ℕ ↦ {ω | sInf ((L · ω) '' Icc 0 t) ≤ -un n}) :=
      fun m n hmn ω hω ↦ by
        have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        dsimp [un] at hω ⊢; linarith
    have hunion : {ω | sInf ((L · ω) '' Icc 0 t) < -u} =
        ⋃ n : ℕ, {ω | sInf ((L · ω) '' Icc 0 t) ≤ -un n} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hω
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
        exact ⟨n, by dsimp [un]; linarith⟩
      · rintro ⟨n, hn⟩
        have hdiv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        dsimp [un] at hn; linarith
    rw [hunion]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hmono)
  have heq_n (n : ℕ) :
      (∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * P.real {ω | L t ω < -un n}) +
        Φ1⁻¹ * resolventDensity P L 1 Φ1 (-un n) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ≤ -un n} :=
    h.prob_L_exp_lt_neg_add_resolventDensity htop zero_lt_one (hun_pos n)
  have heq_u := h.prob_L_exp_lt_neg_add_resolventDensity htop zero_lt_one hu
  have hlim_eq :
      (∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ≤ -u}) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) < -u} := by
    rw [← heq_u]
    have h_comb := hL_lim.add hres_lim
    have hsInf_lim' :
        Tendsto (fun n ↦ (∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * P.real {ω | L t ω < -un n}) +
            Φ1⁻¹ * resolventDensity P L 1 Φ1 (-un n))
          atTop (𝓝 (∫ t in Ioi (0 : ℝ),
            Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) < -u})) :=
      hsInf_lim.congr fun n ↦ (heq_n n).symm
    exact tendsto_nhds_unique h_comb hsInf_lim'
  have hi_le : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ≤ -u})
      (Ioi 0) volume := by
    simpa only [one_mul, mem_Iic] using
      integrableOn_exp_neg_prob_sInf_fh hL zero_lt_one (A := Iic (-u)) measurableSet_Iic
  have hi_lt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) < -u})
      (Ioi 0) volume := by
    simpa only [one_mul, mem_Iio] using
      integrableOn_exp_neg_prob_sInf_fh hL zero_lt_one (A := Iio (-u)) measurableSet_Iio
  have hdiff_zero :
      ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) = -u} = 0 := by
    have hfun : EqOn (fun t : ℝ ↦ Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) = -u})
        (fun t : ℝ ↦ Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ≤ -u} -
          Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) < -u}) (Ioi 0) := by
      intro t ht
      dsimp only
      have hm2 : MeasurableSet {ω | sInf ((L · ω) '' Icc 0 t) = -u} :=
        (hL.measurable_sInf_Icc ht.out.le) (measurableSet_singleton (-u))
      have hunion : {ω | sInf ((L · ω) '' Icc 0 t) ≤ -u} =
          {ω | sInf ((L · ω) '' Icc 0 t) < -u} ∪ {ω | sInf ((L · ω) '' Icc 0 t) = -u} := by
        ext ω; simp [le_iff_lt_or_eq]
      have hdisj : Disjoint {ω | sInf ((L · ω) '' Icc 0 t) < -u}
          {ω | sInf ((L · ω) '' Icc 0 t) = -u} :=
        disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1 h2
      rw [hunion, measureReal_union hdisj hm2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_sub hi_le hi_lt]
    linarith [hlim_eq]
  have hi_eq : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) = -u})
      (Ioi 0) volume := by
    simpa only [one_mul, mem_singleton_iff] using
      integrableOn_exp_neg_prob_sInf_fh hL zero_lt_one (A := {-u}) (measurableSet_singleton (-u))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-1 * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) = -u} :=
    ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hi_eq).mp hdiff_zero
  filter_upwards [hae0] with t ht
  have hreal0 : P.real {ω | sInf ((L · ω) '' Icc 0 t) = -u} = 0 :=
    (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal0

private lemma ae_prob_sSup_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {u : ℝ} (hu : 0 < u) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P {ω | sSup ((L · ω) '' Icc 0 t) = u} = 0 := by
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  set Φ1 := laplaceRightInverse ψ 1
  have hΦ1_pos : 0 < Φ1 :=
    laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop zero_lt_one
  have hψΦ1 : ψ Φ1 = 1 :=
    psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop zero_le_one
  let an (n : ℕ) : ℝ := u - u / ((n : ℝ) + 2)
  have han_pos (n : ℕ) : 0 < an n := by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : u / ((n : ℝ) + 2) < u := div_lt_self hu h2
    dsimp [an]; linarith
  have han_lim : Tendsto an atTop (𝓝 u) := by
    have h0 : Tendsto (fun n : ℕ ↦ u / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [mul_zero] using (h1.const_mul u).congr' (Eventually.of_forall fun n ↦ by
        push_cast; ring)
    simpa [an] using tendsto_const_nhds.sub h0
  have h_gt_lim :
      Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ),
          1 * Real.exp (-1 * t) * P.real {ω | an n < sSup ((L · ω) '' Icc 0 t)})
        atTop (𝓝 (∫ t in Ioi (0 : ℝ),
          1 * Real.exp (-1 * t) * P.real {ω | u ≤ sSup ((L · ω) '' Icc 0 t)})) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ 1 * Real.exp (-1 * t))
      (fun n ↦ by
        simpa only [mem_Ioi] using
          (integrableOn_exp_neg_prob_sSup_fh hL zero_lt_one (A := Ioi (an n))
            measurableSet_Ioi).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 1)
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hle : P.real {ω | an n < sSup ((L · ω) '' Icc 0 t)} ≤ 1 := by
          rw [measureReal_def]
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
        exact mul_le_of_le_one_right (by positivity) hle) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine tendsto_const_nhds.mul ?_
    have hanti : Antitone (fun n : ℕ ↦ {ω | an n < sSup ((L · ω) '' Icc 0 t)}) :=
      fun m n hmn ω hω ↦ by
        have hdiv : u / ((n : ℝ) + 2) ≤ u / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left hu.le (by positivity) (by gcongr)
        dsimp [an] at hω ⊢; linarith
    have hinter : {ω | u ≤ sSup ((L · ω) '' Icc 0 t)} =
        ⋂ n : ℕ, {ω | an n < sSup ((L · ω) '' Icc 0 t)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro hω n
        have hdiv : 0 < u / ((n : ℝ) + 2) := by positivity
        dsimp [an]; linarith
      · intro hω
        refine le_of_tendsto_of_tendsto' han_lim tendsto_const_nhds fun n ↦ (hω n).le
    rw [hinter]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iInter_atTop
        (fun n ↦ ((hL.measurable_sSup_Icc ht.out.le) measurableSet_Ioi).nullMeasurableSet)
        hanti ⟨0, measure_ne_top P _⟩)
  have heq_n (n : ℕ) :
      ∫ t in Ioi (0 : ℝ), 1 * Real.exp (-1 * t) * P.real {ω | an n < sSup ((L · ω) '' Icc 0 t)} =
        Real.exp (-Φ1 * an n) :=
    h.integral_exp_neg_prob_sSup_gt_eq zero_lt_one hΦ1_pos hψΦ1 (han_pos n)
  have hlim_rhs : Tendsto (fun n ↦ Real.exp (-Φ1 * an n)) atTop (𝓝 (Real.exp (-Φ1 * u))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (han_lim.const_mul (-Φ1))
  have heq_u := h.integral_exp_neg_prob_sSup_gt_eq zero_lt_one hΦ1_pos hψΦ1 hu
  have hlim_eq :
      (∫ t in Ioi (0 : ℝ), 1 * Real.exp (-1 * t) * P.real {ω | u ≤ sSup ((L · ω) '' Icc 0 t)}) =
        ∫ t in Ioi (0 : ℝ),
          1 * Real.exp (-1 * t) * P.real {ω | u < sSup ((L · ω) '' Icc 0 t)} := by
    rw [heq_u]
    exact tendsto_nhds_unique h_gt_lim (hlim_rhs.congr fun n ↦ (heq_n n).symm)
  have hi_le : IntegrableOn
      (fun t : ℝ ↦ 1 * Real.exp (-1 * t) * P.real {ω | u ≤ sSup ((L · ω) '' Icc 0 t)})
      (Ioi 0) volume := by
    simpa only [mem_Ici] using
      integrableOn_exp_neg_prob_sSup_fh hL zero_lt_one (A := Ici u) measurableSet_Ici
  have hi_gt : IntegrableOn
      (fun t : ℝ ↦ 1 * Real.exp (-1 * t) * P.real {ω | u < sSup ((L · ω) '' Icc 0 t)})
      (Ioi 0) volume := by
    simpa only [mem_Ioi] using
      integrableOn_exp_neg_prob_sSup_fh hL zero_lt_one (A := Ioi u) measurableSet_Ioi
  have hdiff_zero :
      ∫ t in Ioi (0 : ℝ), 1 * Real.exp (-1 * t) * P.real {ω | sSup ((L · ω) '' Icc 0 t) = u} =
        0 := by
    have hfun : EqOn
        (fun t : ℝ ↦ 1 * Real.exp (-1 * t) * P.real {ω | sSup ((L · ω) '' Icc 0 t) = u})
        (fun t : ℝ ↦ 1 * Real.exp (-1 * t) * P.real {ω | u ≤ sSup ((L · ω) '' Icc 0 t)} -
          1 * Real.exp (-1 * t) * P.real {ω | u < sSup ((L · ω) '' Icc 0 t)}) (Ioi 0) := by
      intro t ht
      dsimp only
      have hm2 : MeasurableSet {ω | sSup ((L · ω) '' Icc 0 t) = u} :=
        (hL.measurable_sSup_Icc ht.out.le) (measurableSet_singleton u)
      have hunion : {ω | u ≤ sSup ((L · ω) '' Icc 0 t)} =
          {ω | u < sSup ((L · ω) '' Icc 0 t)} ∪ {ω | sSup ((L · ω) '' Icc 0 t) = u} := by
        ext ω; simp [le_iff_lt_or_eq, eq_comm]
      have hdisj : Disjoint {ω | u < sSup ((L · ω) '' Icc 0 t)}
          {ω | sSup ((L · ω) '' Icc 0 t) = u} :=
        disjoint_left.mpr fun _ h1 h2 ↦ ne_of_gt h1 h2
      rw [hunion, measureReal_union hdisj hm2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_sub hi_le hi_gt]
    linarith [hlim_eq]
  have hi_eq : IntegrableOn
      (fun t : ℝ ↦ 1 * Real.exp (-1 * t) * P.real {ω | sSup ((L · ω) '' Icc 0 t) = u})
      (Ioi 0) volume := by
    simpa only [mem_singleton_iff] using
      integrableOn_exp_neg_prob_sSup_fh hL zero_lt_one (A := {u}) (measurableSet_singleton u)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ 1 * Real.exp (-1 * t) * P.real {ω | sSup ((L · ω) '' Icc 0 t) = u} :=
    ae_of_all _ fun t ↦ mul_nonneg (mul_nonneg zero_le_one (Real.exp_pos _).le) measureReal_nonneg
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hi_eq).mp hdiff_zero
  filter_upwards [hae0] with t ht
  have hmul : 1 * Real.exp (-1 * t) ≠ 0 := mul_ne_zero one_ne_zero (Real.exp_ne_zero _)
  have hreal0 : P.real {ω | sSup ((L · ω) '' Icc 0 t) = u} = 0 :=
    (mul_eq_zero.mp ht).resolve_left hmul
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal0

private lemma noPositiveJumps_IVT {f : ℝ → ℝ} (hf : IsSpectrallyNegativePath f)
    {t₀ t₁ y : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (hlo : f t₀ < y) (hhi : y ≤ f t₁) :
    ∃ t ∈ Ioc t₀ t₁, f t = y := by
  let S : Set ℝ := {s ∈ Icc t₀ t₁ | y ≤ f s}
  have ht₁S : t₁ ∈ S := ⟨⟨ht, le_rfl⟩, hhi⟩
  have hne : S.Nonempty := ⟨t₁, ht₁S⟩
  have hbdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  set tstar := sInf S
  have htstar_ge : t₀ ≤ tstar := le_csInf hne fun _ hs ↦ hs.1.1
  have htstar_le : tstar ≤ t₁ := csInf_le hbdd ht₁S
  have hy_le : y ≤ f tstar := by
    have hseq : ∀ n : ℕ, ∃ s ∈ S, s < tstar + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact exists_lt_of_csInf_lt hne (by linarith)
    choose s hsS hslt using hseq
    have hs_ge (n : ℕ) : tstar ≤ s n := csInf_le hbdd (hsS n)
    have hlim_s : Tendsto s atTop (𝓝[Ici tstar] tstar) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hs_ge⟩
      have hlim_rhs : Tendsto (fun n : ℕ ↦ tstar + 1 / ((n : ℝ) + 1)) atTop (𝓝 tstar) := by
        simpa using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ tstar) atTop (𝓝 tstar)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
        hs_ge (fun n ↦ (hslt n).le)
    have hrc := (continuousWithinAt_Ici_cadlag_fh hf.1 (ht₀.trans htstar_ge)).tendsto.comp hlim_s
    exact ge_of_tendsto hrc (Eventually.of_forall fun n ↦ (hsS n).2)
  have htstar_gt : t₀ < tstar := lt_of_le_of_ne htstar_ge fun heq ↦ by
    rw [← heq] at hy_le; linarith
  have hlt_left : ∀ s ∈ Ico t₀ tstar, f s < y := fun s hs ↦ by
    by_contra hge
    exact not_le.mpr hs.2 (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans htstar_le⟩, not_lt.mp hge⟩)
  have hleft_lim : pathLeftLim f tstar ≤ y := by
    have hlim := tendsto_pathLeftLim hf.1 (ht₀.trans_lt htstar_gt)
    have hev : ∀ᶠ s in 𝓝[<] tstar, f s ≤ y := by
      filter_upwards [Ico_mem_nhdsLT htstar_gt] with s hs
      exact (hlt_left s hs).le
    exact le_of_tendsto hlim hev
  have hno_pos := hf.2 (ht₀.trans_lt htstar_gt)
  exact ⟨tstar, ⟨htstar_gt, htstar_le⟩, le_antisymm (hno_pos.trans hleft_lim) hy_le⟩

private def hitInfQSet : Set (ℝ × ℝ × (ℚ≥0 → ℝ)) :=
  {q | 0 < q.2.1 ∧
    (∀ r : ℚ≥0, (r : ℝ) < q.1 → -q.2.1 ≤ q.2.2 r) ∧
    (∀ n : ℕ, ∃ r : ℚ≥0, (r : ℝ) < q.1 ∧ q.2.2 r < -q.2.1 + ((n : ℝ) + 1)⁻¹)}

private lemma measurableSet_hitInfQSet : MeasurableSet hitInfQSet := by
  have h1 : MeasurableSet {q : ℝ × ℝ × (ℚ≥0 → ℝ) | 0 < q.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have h2 : MeasurableSet
      {q : ℝ × ℝ × (ℚ≥0 → ℝ) | ∀ r : ℚ≥0, (r : ℝ) < q.1 → -q.2.1 ≤ q.2.2 r} := by
    rw [show {q : ℝ × ℝ × (ℚ≥0 → ℝ) | ∀ r : ℚ≥0, (r : ℝ) < q.1 → -q.2.1 ≤ q.2.2 r} =
        ⋂ r : ℚ≥0, ({q | (r : ℝ) < q.1}ᶜ ∪ {q | -q.2.1 ≤ q.2.2 r}) by
      ext q; simp [imp_iff_not_or]]
    refine MeasurableSet.iInter fun r ↦ MeasurableSet.union
      (measurableSet_lt measurable_const measurable_fst).compl
      (measurableSet_le (measurable_fst.comp measurable_snd).neg
        ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)))
  have h3 : MeasurableSet {q : ℝ × ℝ × (ℚ≥0 → ℝ) |
      ∀ n : ℕ, ∃ r : ℚ≥0, (r : ℝ) < q.1 ∧ q.2.2 r < -q.2.1 + ((n : ℝ) + 1)⁻¹} := by
    rw [show {q : ℝ × ℝ × (ℚ≥0 → ℝ) |
        ∀ n : ℕ, ∃ r : ℚ≥0, (r : ℝ) < q.1 ∧ q.2.2 r < -q.2.1 + ((n : ℝ) + 1)⁻¹} =
        ⋂ n : ℕ, ⋃ r : ℚ≥0,
          ({q | (r : ℝ) < q.1} ∩ {q | q.2.2 r < -q.2.1 + ((n : ℝ) + 1)⁻¹}) by
      ext q; simp]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun r ↦ MeasurableSet.inter
      (measurableSet_lt measurable_const measurable_fst)
      (measurableSet_lt ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
        ((measurable_fst.comp measurable_snd).neg.add_const _))
  exact h1.inter (h2.inter h3)

private lemma mem_hitInfQSet_iff_sInf_eq {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hcont : ContinuousAt f v) :
    (v, u, fun r : ℚ≥0 ↦ f (r : ℝ)) ∈ hitInfQSet ↔ sInf (f '' Icc 0 v) = -u := by
  have hbdd : BddBelow (f '' Icc 0 v) := bddBelow_image_Icc_cadlag hf hv.le
  constructor
  · rintro ⟨_, hge, hlt⟩
    dsimp only at hge hlt
    have hlow : -u ≤ sInf (f '' Icc 0 v) := by
      refine le_csInf ⟨f 0, ⟨0, ⟨le_rfl, hv.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.2 with htv_eq | htv
      · rw [htv_eq]
        have hseq : ∀ n : ℕ, ∃ q : ℚ≥0,
            max 0 (v - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < v := fun n ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hv (sub_lt_self v hpos))
          exact ⟨⟨q, by exact_mod_cast (le_max_left (0 : ℝ) _).trans hq1.le⟩, hq1, hq2⟩
        choose q hq1 hq2 using hseq
        have hqlim : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 v) := by
          have hlim_l : Tendsto (fun n : ℕ ↦ max (0 : ℝ) (v - 1 / ((n : ℝ) + 1)))
              atTop (𝓝 v) := by
            simpa [max_eq_right hv.le] using
              (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)).max
                ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ v) atTop (𝓝 v)).sub
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_l
            tendsto_const_nhds (fun n ↦ (hq1 n).le) (fun n ↦ (hq2 n).le)
        exact ge_of_tendsto (hcont.tendsto.comp hqlim)
          (Eventually.of_forall fun n ↦ hge (q n) (hq2 n))
      · have hseq : ∀ n : ℕ, ∃ q : ℚ≥0,
            t ≤ (q : ℝ) ∧ (q : ℝ) < min v (t + 1 / ((n : ℝ) + 1)) := fun n ↦ by
          have hlt_min : t < min v (t + 1 / ((n : ℝ) + 1)) :=
            lt_min htv (lt_add_of_pos_right t (by positivity))
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_min
          exact ⟨⟨q, by exact_mod_cast ht.1.trans hq1.le⟩, hq1.le, hq2⟩
        choose q hq1 hq2 using hseq
        have hqlim : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝[Ici t] t) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hq1⟩
          have hlim_r : Tendsto (fun n : ℕ ↦ min v (t + 1 / ((n : ℝ) + 1))) atTop (𝓝 t) := by
            simpa [min_eq_right htv.le] using
              (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ v) atTop (𝓝 v)).min
                ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t)).add
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_r
            hq1 (fun n ↦ (hq2 n).le)
        have hrc := (continuousWithinAt_Ici_cadlag_fh hf ht.1).tendsto.comp hqlim
        exact ge_of_tendsto hrc
          (Eventually.of_forall fun n ↦ hge (q n) ((hq2 n).trans_le (min_le_left _ _)))
    have hhi : sInf (f '' Icc 0 v) ≤ -u := by
      have hlim_rhs : Tendsto (fun n : ℕ ↦ -u + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (-u)) := by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ -u) atTop (𝓝 (-u))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rhs (fun n ↦ ?_)
      obtain ⟨r, hrv, hrlt⟩ := hlt n
      exact (csInf_le hbdd ⟨(r : ℝ), ⟨NNRat.cast_nonneg r, hrv.le⟩, rfl⟩).trans hrlt.le
    exact le_antisymm hhi hlow
  · intro hsInf
    refine ⟨hu, fun r hr ↦ ?_, fun n ↦ ?_⟩
    · exact hsInf ▸ csInf_le hbdd ⟨(r : ℝ), ⟨NNRat.cast_nonneg r, hr.le⟩, rfl⟩
    · have hlt_inf : sInf (f '' Icc 0 v) < -u + ((n : ℝ) + 1)⁻¹ := by
        rw [hsInf]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
      obtain ⟨_, ⟨t, ht, rfl⟩, hft⟩ :=
        (csInf_lt_iff hbdd ⟨f 0, ⟨0, ⟨le_rfl, hv.le⟩, rfl⟩⟩).mp hlt_inf
      rcases eq_or_lt_of_le ht.2 with rfl | htv
      · obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hcont
          (-u + ((n : ℝ) + 1)⁻¹ - f t) (sub_pos.mpr hft)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hv (sub_lt_self t hδ))
        have hqnn : 0 ≤ q := by exact_mod_cast (le_max_left 0 (t - δ)).trans hq1.le
        let r : ℚ≥0 := ⟨q, hqnn⟩
        have hrq : (r : ℝ) = (q : ℝ) := rfl
        have hdist : dist (r : ℝ) t < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hrq, hq2])]
          linarith [hrq, le_max_right (0 : ℝ) (t - δ), hq1]
        have hd := hc hdist
        rw [Real.dist_eq] at hd
        exact ⟨r, hrq ▸ hq2, by linarith [(abs_lt.mp hd).2]⟩
      · obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
          (continuousWithinAt_Ici_cadlag_fh hf ht.1) (-u + ((n : ℝ) + 1)⁻¹ - f t) (sub_pos.mpr hft)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (lt_min htv (lt_add_of_pos_right t hδ))
        have hqnn : 0 ≤ q := by exact_mod_cast ht.1.trans hq1.le
        let r : ℚ≥0 := ⟨q, hqnn⟩
        have hrq : (r : ℝ) = (q : ℝ) := rfl
        have hdist : dist (r : ℝ) t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hrq, hq1])]
          linarith [hrq, lt_of_lt_of_le hq2 (min_le_right _ _)]
        have hd := hc (show t ≤ (r : ℝ) by linarith [hrq, hq1]) hdist
        rw [Real.dist_eq] at hd
        exact ⟨r, (hrq ▸ hq2).trans_le (min_le_left _ _), by linarith [(abs_lt.mp hd).2]⟩

private lemma prob_shifted_sInf_eq_neg_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L)
    (hnoatom : ∀ u : ℝ, 0 < u →
      ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), P {ω | sInf ((L · ω) '' Icc 0 v) = -u} = 0)
    {q₀ v₁ v₂ : ℝ} (hq₀ : 0 ≤ q₀) (hv₁ : 0 ≤ v₁) (hv : v₁ < v₂)
    {U : Ω → ℝ} (hU_fil : Measurable[levyFiltration L q₀] U) :
    P {ω | 0 < U ω ∧ ∀ v ∈ Ioo v₁ v₂,
      sInf ((fun s ↦ L (q₀ + s) ω - L q₀ ω) '' Icc 0 v) = -U ω} = 0 := by
  have := hL.isProbabilityMeasure
  have hU_meas : Measurable U := hU_fil.mono (hL.levyFiltration_le q₀) le_rfl
  let g_shift (ω : Ω) (r : ℚ≥0) : ℝ := L (q₀ + (r : ℝ)) ω - L q₀ ω
  let g_zero (ω : Ω) (r : ℚ≥0) : ℝ := L (r : ℝ) ω
  have hg_shift_meas : Measurable g_shift :=
    measurable_pi_iff.mpr fun r ↦
      (hL.measurable_eval (add_nonneg hq₀ (NNRat.cast_nonneg r))).sub (hL.measurable_eval hq₀)
  have hg_zero_meas : Measurable g_zero :=
    measurable_pi_iff.mpr fun r ↦ hL.measurable_eval (NNRat.cast_nonneg r)
  have hindep : IndepFun U g_shift P := by
    have hind := hL.indepFun_past_future hq₀
    have hle1 : MeasurableSpace.comap U inferInstance ≤
        MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) q₀) ↦ L s.1 ω) inferInstance :=
      hU_fil.comap_le
    have hcomp : g_shift = (fun h : ℝ≥0 → ℝ ↦ fun r : ℚ≥0 ↦ h (r : ℝ≥0)) ∘
        (fun ω (s : ℝ≥0) ↦ L (q₀ + s) ω - L q₀ ω) := by
      ext ω r; simp [g_shift]; rfl
    have hm_proj : Measurable (fun h : ℝ≥0 → ℝ ↦ fun r : ℚ≥0 ↦ h (r : ℝ≥0)) :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r : ℝ≥0)
    have hle2 : MeasurableSpace.comap g_shift inferInstance ≤
        MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ L (q₀ + s) ω - L q₀ ω) inferInstance := by
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm_proj.comap_le
    exact (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_right
        (indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).mp hind) hle1) hle2)
  have hmap_eq : P.map g_shift = P.map g_zero := by
    ext S hSm
    rw [Measure.map_apply hg_shift_meas hSm, Measure.map_apply hg_zero_meas hSm]
    let τ₀ : Ω → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal q₀
    have hτ₀_stop : IsRightStoppingTime L τ₀ := fun t _ ↦ by
      by_cases hlt : ENNReal.ofReal q₀ < ENNReal.ofReal t
      · rw [show {ω | τ₀ ω < ENNReal.ofReal t} = univ by ext; simp [τ₀, hlt]]
        exact MeasurableSet.univ
      · rw [show {ω | τ₀ ω < ENNReal.ofReal t} = ∅ by ext; simp [τ₀, hlt]]
        exact @MeasurableSet.empty _ (levyFiltration L t)
    have hF_ad : ∀ ⦃t : ℝ⦄, 0 ≤ t →
        Measurable[levyFiltration L t] (fun ω ↦ if τ₀ ω < ENNReal.ofReal t then (1 : ℝ) else 0) :=
      fun t ht ↦
        (measurable_const : Measurable[levyFiltration L t] (fun _ : Ω ↦ (1 : ℝ))).ite
          (hτ₀_stop ht)
          (measurable_const : Measurable[levyFiltration L t] (fun _ : Ω ↦ (0 : ℝ)))
    have hsm := hL.strongMarkov_integral_mul hτ₀_stop (F := fun _ ↦ (1 : ℝ)) (M := 1)
      measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) hF_ad
      (H := S.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hSm)
    have hτ₀_ne : {ω : Ω | τ₀ ω ≠ ⊤} = univ := by ext; simp [τ₀]
    have hpost : postShiftQ L τ₀ = g_shift := by
      ext ω r; simp [postShiftQ, τ₀, ENNReal.toReal_ofReal hq₀, g_shift]
    rw [hτ₀_ne, setIntegral_univ, setIntegral_univ, hpost] at hsm
    simp only [one_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul] at hsm
    have hind1 : (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (g_shift ω)) =
        (g_shift ⁻¹' S).indicator (fun _ ↦ 1) := rfl
    have hind2 : (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (fun q ↦ L (q : ℝ) ω)) =
        (g_zero ⁻¹' S).indicator (fun _ ↦ 1) := rfl
    rw [hind1, hind2, integral_indicator (hg_shift_meas hSm),
      integral_indicator (hg_zero_meas hSm), setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hsm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).mp hsm
  let E₀ : Set Ω := {ω | 0 < U ω ∧
    (∀ r : ℚ≥0, (r : ℝ) < v₂ → -U ω ≤ g_shift ω r) ∧
    ∀ k n : ℕ, ∃ r : ℚ≥0, (r : ℝ) < v₁ + (v₂ - v₁) / ((k : ℝ) + 2) ∧
      g_shift ω r < -U ω + ((n : ℝ) + 1)⁻¹}
  have hE₀_meas : MeasurableSet E₀ := by
    have ha : MeasurableSet {ω | 0 < U ω} := measurableSet_lt measurable_const hU_meas
    have hb : MeasurableSet {ω | ∀ r : ℚ≥0, (r : ℝ) < v₂ → -U ω ≤ g_shift ω r} := by
      rw [show {ω | ∀ r : ℚ≥0, (r : ℝ) < v₂ → -U ω ≤ g_shift ω r} =
          ⋂ r : {r : ℚ≥0 // (r : ℝ) < v₂}, {ω | -U ω ≤ g_shift ω r.1} by
        ext ω; simp]
      exact MeasurableSet.iInter fun r ↦
        measurableSet_le hU_meas.neg ((measurable_pi_apply r.1).comp hg_shift_meas)
    have hc : MeasurableSet {ω | ∀ k n : ℕ, ∃ r : ℚ≥0,
        (r : ℝ) < v₁ + (v₂ - v₁) / ((k : ℝ) + 2) ∧
          g_shift ω r < -U ω + ((n : ℝ) + 1)⁻¹} := by
      rw [show {ω | ∀ k n : ℕ, ∃ r : ℚ≥0,
          (r : ℝ) < v₁ + (v₂ - v₁) / ((k : ℝ) + 2) ∧
            g_shift ω r < -U ω + ((n : ℝ) + 1)⁻¹} =
          ⋂ k : ℕ, ⋂ n : ℕ, ⋃ r : {r : ℚ≥0 // (r : ℝ) < v₁ + (v₂ - v₁) / ((k : ℝ) + 2)},
            {ω | g_shift ω r.1 < -U ω + ((n : ℝ) + 1)⁻¹} by
        ext ω; simp]
      exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun n ↦
        MeasurableSet.iUnion fun r ↦
          measurableSet_lt ((measurable_pi_apply r.1).comp hg_shift_meas) (hU_meas.neg.add_const _)
    exact ha.inter (hb.inter hc)
  have hsub : {ω | 0 < U ω ∧ ∀ v ∈ Ioo v₁ v₂,
      sInf ((fun s ↦ L (q₀ + s) ω - L q₀ ω) '' Icc 0 v) = -U ω} ⊆ E₀ := by
    rintro ω ⟨hUpos, hω⟩
    refine ⟨hUpos, fun r hr ↦ ?_, fun k n ↦ ?_⟩
    · set v := max ((v₁ + v₂) / 2) (((r : ℝ) + v₂) / 2)
      have hv_mem : v ∈ Ioo v₁ v₂ := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
      have hrv : (r : ℝ) ≤ v := (le_of_lt (by linarith)).trans (le_max_right _ _)
      have hv_nn : 0 ≤ v := (hv₁.trans_lt hv_mem.1).le
      have hcad := isCadlag_shift_sub_fh (f := (L · ω)) (hL.isCadlag ω) hq₀
      have hbdd := bddBelow_image_Icc_cadlag (f := fun s ↦ L (q₀ + s) ω - L q₀ ω) hcad hv_nn
      rw [← hω v hv_mem]
      exact csInf_le hbdd ⟨(r : ℝ), ⟨NNRat.cast_nonneg r, hrv⟩, rfl⟩
    · set v' := v₁ + (v₂ - v₁) / ((k : ℝ) + 2)
      set v'' := (v₁ + v') / 2
      have hv'1 : v₁ < v' := lt_add_of_pos_right v₁ (div_pos (sub_pos.mpr hv) (by positivity))
      have hv'2 : v' < v₂ := by
        have hlt : (v₂ - v₁) / ((k : ℝ) + 2) < v₂ - v₁ :=
          div_lt_self (sub_pos.mpr hv) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        dsimp only [v']; linarith
      have hv''_mem : v'' ∈ Ioo v₁ v₂ :=
        ⟨by dsimp only [v'']; linarith, by dsimp only [v'']; linarith⟩
      have hv''_lt : v'' < v' := by dsimp only [v'']; linarith
      have hv''_nn : 0 ≤ v'' := (hv₁.trans_lt hv''_mem.1).le
      have hcad := isCadlag_shift_sub_fh (f := (L · ω)) (hL.isCadlag ω) hq₀
      have hbdd := bddBelow_image_Icc_cadlag (f := fun s ↦ L (q₀ + s) ω - L q₀ ω) hcad hv''_nn
      have hlt_inf : sInf ((fun s ↦ L (q₀ + s) ω - L q₀ ω) '' Icc 0 v'') <
          -U ω + ((n : ℝ) + 1)⁻¹ := by
        rw [hω v'' hv''_mem]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
      obtain ⟨_, ⟨t, ht, hft⟩, hlt_val⟩ := (csInf_lt_iff hbdd ⟨0, ⟨0, ⟨le_rfl, hv''_nn⟩, by
        simp⟩⟩).mp hlt_inf
      rw [← hft] at hlt_val
      obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
        (continuousWithinAt_Ici_cadlag_fh (f := fun s ↦ L (q₀ + s) ω - L q₀ ω) hcad ht.1)
        (-U ω + ((n : ℝ) + 1)⁻¹ - (L (q₀ + t) ω - L q₀ ω)) (sub_pos.mpr hlt_val)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (lt_min (ht.2.trans_lt hv''_lt) (lt_add_of_pos_right t hδ))
      let r : ℚ≥0 := ⟨q, by exact_mod_cast ht.1.trans hq1.le⟩
      have hrq : (r : ℝ) = (q : ℝ) := rfl
      have hdist : dist (r : ℝ) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hrq, hq1])]
        linarith [hrq, lt_of_lt_of_le hq2 (min_le_right _ _)]
      have hd := hc (show t ≤ (r : ℝ) by linarith [hrq, hq1]) hdist
      rw [Real.dist_eq] at hd
      exact ⟨r, (hrq ▸ hq2).trans_le (min_le_left _ _), by
        change L (q₀ + (r : ℝ)) ω - L q₀ ω < _; linarith [(abs_lt.mp hd).2]⟩
  let QSet : Set (Ω × ℝ) := {p | (p.2, U p.1, g_shift p.1) ∈ hitInfQSet}
  have hQ_meas : MeasurableSet QSet :=
    (measurable_snd.prodMk ((hU_meas.comp measurable_fst).prodMk
      (hg_shift_meas.comp measurable_fst))) measurableSet_hitInfQSet
  have hE₀_sub : E₀ ×ˢ Ioo v₁ v₂ ⊆ QSet := by
    rintro ⟨ω, v⟩ ⟨⟨hUpos, hge, hlt⟩, hv_mem⟩
    dsimp only at hUpos hge hlt hv_mem
    refine ⟨hUpos, fun r hrv ↦ hge r (hrv.trans hv_mem.2), fun n ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hv_mem.1) (sub_pos.mpr hv))
    have hk' : v₁ + (v₂ - v₁) / ((k : ℝ) + 2) < v := by
      have h1 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have h2 := mul_lt_mul_of_pos_left (h1.trans hk) (sub_pos.mpr hv)
      rw [mul_div_cancel₀ _ (sub_pos.mpr hv).ne', mul_one_div] at h2
      linarith
    obtain ⟨r, hrk, hrg⟩ := hlt k n
    exact ⟨r, hrk.trans hk', hrg⟩
  let ν : Measure ℝ := volume.restrict (Ioo v₁ v₂)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let T : Set ((ℝ × Ω) × Ω) := {q | (q.1.1, U q.1.2, g_zero q.2) ∈ hitInfQSet}
  have hT_meas : MeasurableSet T :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((hU_meas.comp (measurable_snd.comp measurable_fst)).prodMk
        (hg_zero_meas.comp measurable_snd))) measurableSet_hitInfQSet
  have hf_meas : Measurable (fun p : ℝ × Ω ↦ P {ω' | (p.1, U p.2, g_zero ω') ∈ hitInfQSet}) :=
    measurable_measure_prodMk_left hT_meas
  have hprod_eq : (P.prod ν) QSet = 0 := by
    rw [Measure.prod_apply_symm hQ_meas]
    have hslice : ∀ v ∈ Ioo v₁ v₂,
        P ((fun ω ↦ (ω, v)) ⁻¹' QSet) =
          ∫⁻ ω, P {ω' | (v, U ω, g_zero ω') ∈ hitInfQSet} ∂P := by
      intro v _
      let Sv : Set (ℝ × (ℚ≥0 → ℝ)) := {p | (v, p.1, p.2) ∈ hitInfQSet}
      have hSv_meas : MeasurableSet Sv :=
        (measurable_const.prodMk measurable_id) measurableSet_hitInfQSet
      have hpre : (fun ω ↦ (ω, v)) ⁻¹' QSet = (fun ω ↦ (U ω, g_shift ω)) ⁻¹' Sv := rfl
      have hmap_prod : P.map (fun ω ↦ (U ω, g_shift ω)) = (P.map U).prod (P.map g_zero) := by
        rw [← hmap_eq]
        exact (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable
          hg_shift_meas.aemeasurable).mp hindep
      rw [hpre, ← Measure.map_apply (hU_meas.prodMk hg_shift_meas) hSv_meas, hmap_prod,
        Measure.prod_apply hSv_meas]
      have hm_sl : Measurable (fun u : ℝ ↦ (P.map g_zero) (Prod.mk u ⁻¹' Sv)) :=
        measurable_measure_prodMk_left hSv_meas
      rw [lintegral_map hm_sl hU_meas]
      refine lintegral_congr fun ω ↦ ?_
      have hpre' : MeasurableSet (Prod.mk (U ω) ⁻¹' Sv) := hSv_meas.preimage measurable_prodMk_left
      rw [Measure.map_apply hg_zero_meas hpre']
      rfl
    have hcongr : (fun v ↦ P ((fun ω ↦ (ω, v)) ⁻¹' QSet)) =ᵐ[ν]
        fun v ↦ ∫⁻ ω, P {ω' | (v, U ω, g_zero ω') ∈ hitInfQSet} ∂P := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv_mem
      exact hslice v hv_mem
    rw [lintegral_congr_ae hcongr, lintegral_lintegral_swap hf_meas.aemeasurable]
    have hae_outer : (fun ω ↦ ∫⁻ v, P {ω' | (v, U ω, g_zero ω') ∈ hitInfQSet} ∂ν) =ᵐ[P] 0 := by
      refine ae_of_all _ fun ω ↦ ?_
      by_cases hUpos : 0 < U ω
      · have hsub_Ioi : Ioo v₁ v₂ ⊆ Ioi 0 := fun v hv_mem ↦ hv₁.trans_lt hv_mem.1
        have hν_le : ν ≤ volume.restrict (Ioi 0) := Measure.restrict_mono hsub_Ioi le_rfl
        have hae_v : ∀ᵐ v ∂ν, P {ω' | sInf ((L · ω') '' Icc 0 v) = -U ω} = 0 :=
          ae_mono hν_le (hnoatom (U ω) hUpos)
        have hae_inner : (fun v ↦ P {ω' | (v, U ω, g_zero ω') ∈ hitInfQSet}) =ᵐ[ν] 0 := by
          filter_upwards [hae_v, ae_restrict_mem measurableSet_Ioo] with v hv0 hv_mem
          have hv_pos : 0 < v := hv₁.trans_lt hv_mem.1
          have hae_cont := hL.ae_continuousAt hv_pos
          have hset_eq : {ω' | (v, U ω, g_zero ω') ∈ hitInfQSet} =ᵐ[P]
              {ω' | sInf ((L · ω') '' Icc 0 v) = -U ω} := by
            filter_upwards [hae_cont] with ω' hcont
            dsimp only [g_zero]
            exact mem_hitInfQSet_iff_sInf_eq (hL.isCadlag ω') hv_pos hUpos hcont
          simp only [Pi.zero_apply]
          rw [measure_congr hset_eq, hv0]
        dsimp only
        rw [lintegral_congr_ae hae_inner]
        simp
      · have hae_inner : (fun v ↦ P {ω' | (v, U ω, g_zero ω') ∈ hitInfQSet}) =ᵐ[ν] 0 := by
          refine ae_of_all _ fun v ↦ ?_
          have h_emp : {ω' | (v, U ω, g_zero ω') ∈ hitInfQSet} = ∅ := by
            ext ω'; simp only [hitInfQSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hmem; exact hUpos hmem.1
          simp only [Pi.zero_apply, h_emp, measure_empty]
        dsimp only
        rw [lintegral_congr_ae hae_inner]
        simp
    rw [lintegral_congr_ae hae_outer]
    simp
  have hmul_zero : P E₀ * ν (Ioo v₁ v₂) = 0 := by
    rw [← Measure.prod_prod]
    exact le_antisymm ((measure_mono hE₀_sub).trans hprod_eq.le) (by positivity)
  have hν_pos : ν (Ioo v₁ v₂) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hv)).ne'
  have hE₀_zero : P E₀ = 0 := (mul_eq_zero.mp hmul_zero).resolve_right hν_pos
  exact measure_mono_null hsub hE₀_zero

private lemma dense_seq_of_ae_null {Q : ℝ → Prop}
    (hQ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Q t) :
    ∃ D : ℕ → ℝ, (∀ n : ℕ, 0 < D n ∧ Q (D n)) ∧
      ∀ {a b : ℝ}, 0 ≤ a → a < b → ∃ n : ℕ, a < D n ∧ D n < b := by
  let T : Set ℝ := {t : ℝ | 0 < t ∧ Q t}
  have hq_null : volume {t ∈ Ioi (0 : ℝ) | ¬ Q t} = 0 := by
    have h1 := ae_iff.mp hQ
    rw [Measure.restrict_apply' measurableSet_Ioi] at h1
    rwa [show {t ∈ Ioi (0 : ℝ) | ¬ Q t} = {a | ¬ Q a} ∩ Ioi 0 by ext; simp [and_comm]]
  have hmeet : ∀ {a b : ℝ}, 0 ≤ a → a < b → (Ioo a b ∩ T).Nonempty := by
    intro a b ha hab
    have hnull : volume (Ioo a b \ T) = 0 := by
      have hsub : Ioo a b \ T ⊆ {t ∈ Ioi (0 : ℝ) | ¬ Q t} := by
        rintro t ⟨ht, hnT⟩
        have ht_pos : 0 < t := ha.trans_lt ht.1
        exact ⟨ht_pos, fun hqt ↦ hnT ⟨ht_pos, hqt⟩⟩
      exact measure_mono_null hsub hq_null
    have hIoo_pos : (0 : ℝ≥0∞) < volume (Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    by_contra h_disj
    rw [Set.not_nonempty_iff_eq_empty] at h_disj
    have heq : Ioo a b = Ioo a b \ T := by
      ext t; constructor <;> intro ht
      · exact ⟨ht, fun hT ↦ by have : t ∈ (∅ : Set ℝ) := h_disj ▸ ⟨ht, hT⟩; exact this⟩
      · exact ht.1
    rw [heq, hnull] at hIoo_pos
    exact lt_irrefl 0 hIoo_pos
  obtain ⟨t₀, _, ht₀T⟩ := hmeet le_rfl zero_lt_one
  have : Nonempty T := ⟨⟨t₀, ht₀T⟩⟩
  obtain ⟨C, hC_count, hC_dense⟩ := TopologicalSpace.exists_countable_dense T
  have hC_ne : C.Nonempty := hC_dense.nonempty
  let D_set : Set ℝ := Subtype.val '' C
  have hD_count : D_set.Countable := hC_count.image Subtype.val
  have hD_ne : D_set.Nonempty := hC_ne.image Subtype.val
  obtain ⟨D, hD_range⟩ := hD_count.exists_eq_range hD_ne
  refine ⟨D, fun n ↦ ?_, fun {a b} ha hab ↦ ?_⟩
  · have hmem : D n ∈ D_set := hD_range ▸ mem_range_self n
    obtain ⟨⟨t, ht⟩, _, rfl⟩ := hmem
    exact ht
  · obtain ⟨t, ht_ab, htT⟩ := hmeet ha hab
    have hopen : IsOpen (Subtype.val ⁻¹' Ioo a b : Set T) :=
      isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨⟨d, hdT⟩, hd_ab, hdC⟩ :=
      hC_dense.inter_open_nonempty (Subtype.val ⁻¹' Ioo a b) hopen ⟨⟨t, htT⟩, ht_ab⟩
    have hd_mem : d ∈ D_set := ⟨⟨d, hdT⟩, hdC, rfl⟩
    rw [hD_range] at hd_mem
    obtain ⟨n, rfl⟩ := hd_mem
    exact ⟨n, hd_ab.1, hd_ab.2⟩

private lemma exists_rat_btwn_ennreal {t : ℝ} (ht : 0 < t) {u : ℝ≥0∞}
    (hlt : ENNReal.ofReal t < u) :
    ∃ q₁ q₂ : ℚ≥0, t < (q₁ : ℝ) ∧ q₁ < q₂ ∧ ENNReal.ofReal (q₂ : ℝ) < u := by
  rcases eq_or_lt_of_le (le_top : u ≤ ⊤) with rfl | hu_fin
  · obtain ⟨q₁, hq1, _⟩ := exists_rat_btwn (lt_add_one t)
    let r₁ : ℚ≥0 := ⟨q₁, by exact_mod_cast ht.le.trans hq1.le⟩
    exact ⟨r₁, r₁ + 1, hq1, lt_add_one r₁, ENNReal.ofReal_lt_top⟩
  · have hu_pos : 0 < u.toReal :=
      ENNReal.toReal_pos_iff.mpr ⟨(ENNReal.ofReal_pos.mpr ht).trans hlt, hu_fin⟩
    have hlt_real : t < u.toReal := by
      rw [← ENNReal.ofReal_toReal hu_fin.ne] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).mp hlt
    obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn hlt_real
    obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn hq1b
    let r₁ : ℚ≥0 := ⟨q₁, by exact_mod_cast ht.le.trans hq1a.le⟩
    let r₂ : ℚ≥0 := ⟨q₂, by exact_mod_cast ht.le.trans hq1a.le |>.trans hq2a.le⟩
    refine ⟨r₁, r₂, hq1a, by exact_mod_cast hq2a, ?_⟩
    rw [← ENNReal.ofReal_toReal hu_fin.ne, ENNReal.ofReal_lt_ofReal_iff hu_pos]
    exact hq2b

open scoped Pointwise in
/-- **Two-stage path decomposition of the first hitting time** on `[0, ∞)`:
for every spectrally negative Lévy process `L` with Laplace exponent `ψ` diverging to `+∞` and
every `x ≥ 0`, the first hitting time `firstHittingTime L {-x} = inf {t > 0 | L_t = -x}` agrees
almost surely with `τ^-_{-x} + τ^+_Z (post-τ)` (first strict downcrossing of `-x` followed by
first strict upcrossing of the overshoot `Z`). -/
theorem firstHittingTime_eq_twoStage_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂P,
      firstHittingTime L {-x} ω =
        firstDownCrossing (L · ω) (-x) +
          firstUpCrossing (fun s ↦
              L ((firstDownCrossing (L · ω) (-x)).toReal + s) ω -
                L (firstDownCrossing (L · ω) (-x)).toReal ω)
            (downCrossingOvershoot L x ω) := by
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  let τ := fun ω ↦ firstDownCrossing (L · ω) (-x)
  let Z := downCrossingOvershoot L x
  let σ := fun ω ↦
    firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (Z ω)
  have h_le : ∀ ω, firstHittingTime L {-x} ω ≤ τ ω + σ ω := by
    intro ω
    by_cases hτ_top : τ ω = ⊤
    · rw [hτ_top, top_add]; exact le_top
    by_cases hσ_top : σ ω = ⊤
    · rw [hσ_top, add_top]; exact le_top
    set t₀ := (τ ω).toReal
    set s₁ := (σ ω).toReal
    have ht₀_nn : 0 ≤ t₀ := ENNReal.toReal_nonneg
    have hs₁_nn : 0 ≤ s₁ := ENNReal.toReal_nonneg
    have hLτ_le : L t₀ ω ≤ -x := eval_firstDownCrossing_le_of_isCadlag (hL.isCadlag ω) hτ_top
    rcases lt_or_eq_of_le hLτ_le with hlt | heq
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hσ_lt : σ ω < ENNReal.ofReal (s₁ + (ε : ℝ)) := by
        rw [← ENNReal.ofReal_toReal hσ_top, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        linarith
      obtain ⟨s, hs_mem, hs_gt⟩ := (firstUpCrossing_lt_ofReal_iff
        (fun s ↦ L (t₀ + s) ω - L t₀ ω) (Z ω) (by positivity)).mp hσ_lt
      have hs_pos : 0 < s := by
        rcases eq_or_lt_of_le hs_mem.1 with rfl | hpos
        · have hZ_nn : 0 ≤ Z ω := downCrossingOvershoot_nonneg (hL.isCadlag ω) hτ_top
          simp only [add_zero, sub_self] at hs_gt
          linarith
        · exact hpos
      have hLs_gt : -x < L (t₀ + s) ω := by
        simp only [Z, downCrossingOvershoot_apply, τ, t₀] at hs_gt
        linarith
      obtain ⟨t, ht_mem, hLt⟩ := noPositiveJumps_IVT (h.isSpectrallyNegativeLevyProcess.2 ω)
        ht₀_nn (le_add_of_nonneg_right hs_pos.le) hlt hLs_gt.le
      have ht_pos : 0 < t := ht₀_nn.trans_lt ht_mem.1
      refine (firstHittingTime_le_of_mem L ht_pos hLt).trans ?_
      rw [← ENNReal.ofReal_toReal hτ_top, ← ENNReal.ofReal_toReal hσ_top,
        ← ENNReal.ofReal_coe_nnreal (p := ε), ← ENNReal.ofReal_add ht₀_nn hs₁_nn,
        ← ENNReal.ofReal_add (add_nonneg ht₀_nn hs₁_nn) hε_pos.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [ht_mem.2, hs_mem.2])
    · rcases eq_or_lt_of_le ht₀_nn with ht₀_zero | ht₀_pos
      · have hx0 : x = 0 := by linarith [hL.zero_apply ω, ht₀_zero ▸ heq]
        subst hx0
        have hτ_zero : τ ω = 0 := by
          rw [← ENNReal.ofReal_toReal hτ_top]; change ENNReal.ofReal t₀ = 0
          rw [← ht₀_zero, ENNReal.ofReal_zero]
        have hZ_zero : Z ω = 0 := by
          simp only [Z, downCrossingOvershoot_apply, neg_zero, zero_sub]
          rw [show (firstDownCrossing (L · ω) 0).toReal = 0 by
            dsimp only [τ] at hτ_zero
            rw [← neg_zero, hτ_zero]
            simp, hL.zero_apply, neg_zero]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
        have hσ_lt : σ ω < ENNReal.ofReal (s₁ + (ε : ℝ)) := by
          rw [← ENNReal.ofReal_toReal hσ_top, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          linarith
        obtain ⟨s, hs_mem, hs_gt⟩ := (firstUpCrossing_lt_ofReal_iff
          (fun s ↦ L (t₀ + s) ω - L t₀ ω) (Z ω) (by positivity)).mp hσ_lt
        rw [← ht₀_zero, hZ_zero] at hs_gt
        simp only [zero_add, hL.zero_apply, sub_zero] at hs_gt
        have hs_pos : 0 < s := by
          rcases eq_or_lt_of_le hs_mem.1 with rfl | hpos
          · simp [hL.zero_apply] at hs_gt
          · exact hpos
        have hτ_lt_s : τ ω < ENNReal.ofReal s := by
          rw [hτ_zero]; exact ENNReal.ofReal_pos.mpr hs_pos
        obtain ⟨t_neg, ht_neg_mem, ht_neg_lt⟩ :=
          (firstDownCrossing_lt_ofReal_iff (L · ω) (-0) hs_pos.le).mp hτ_lt_s
        rw [neg_zero] at ht_neg_lt
        have ht_neg_pos : 0 < t_neg := by
          rcases eq_or_lt_of_le ht_neg_mem.1 with rfl | hpos
          · simp [hL.zero_apply] at ht_neg_lt
          · exact hpos
        obtain ⟨t, ht_mem, hLt⟩ := noPositiveJumps_IVT (h.isSpectrallyNegativeLevyProcess.2 ω)
          ht_neg_pos.le ht_neg_mem.2.le ht_neg_lt hs_gt.le
        have ht_pos : 0 < t := lt_trans ht_neg_pos ht_mem.1
        refine (firstHittingTime_le_of_mem L ht_pos (by simpa using hLt)).trans ?_
        rw [hτ_zero, zero_add, ← ENNReal.ofReal_toReal hσ_top,
          ← ENNReal.ofReal_coe_nnreal (p := ε), ← ENNReal.ofReal_add hs₁_nn hε_pos.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [ht_mem.2, hs_mem.2])
      · refine (firstHittingTime_le_of_mem L ht₀_pos heq).trans ?_
        rw [← ENNReal.ofReal_toReal hτ_top]
        exact le_self_add
  have hτ_le : ∀ᵐ ω ∂P, τ ω ≤ firstHittingTime L {-x} ω := by
    have hnoatom : ∀ u : ℝ, 0 < u →
        ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), P {ω | sInf ((L · ω) '' Icc 0 v) = -u} = 0 :=
      fun _ hu ↦ ae_prob_sInf_eq_zero h htop hu
    by_cases hx_pos : 0 < x
    · let Bad := ⋃ p : {p : ℚ≥0 × ℚ≥0 // p.1 < p.2},
        {ω | 0 < x ∧ ∀ v ∈ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ),
          sInf ((fun s ↦ L (0 + s) ω - L 0 ω) '' Icc 0 v) = -x}
      have hBad_null : P Bad = 0 := measure_iUnion_null fun p ↦
        prob_shifted_sInf_eq_neg_zero hL hnoatom le_rfl (NNRat.cast_nonneg p.1.1)
          (by exact_mod_cast p.2) (measurable_const : Measurable[levyFiltration L 0] _)
      have hnot_bad_ae : ∀ᵐ ω ∂P, ω ∉ Bad := ae_iff.mpr (by simpa using hBad_null)
      filter_upwards [hnot_bad_ae] with ω hnot_bad
      by_contra hlt
      push Not at hlt
      rw [firstHittingTime_def] at hlt
      obtain ⟨_, ⟨t, ⟨ht_pos, hLt⟩, rfl⟩, ht_lt⟩ := sInf_lt_iff.mp hlt
      obtain ⟨q₁, q₂, htq1, hq12, hq2τ⟩ := exists_rat_btwn_ennreal ht_pos ht_lt
      apply hnot_bad
      refine mem_iUnion.mpr ⟨⟨(q₁, q₂), hq12⟩, hx_pos, fun v hv_mem ↦ ?_⟩
      have hset : (fun s ↦ L (0 + s) ω - L 0 ω) '' Icc 0 v = (L · ω) '' Icc 0 v := by
        ext y; simp [hL.zero_apply]
      rw [hset]
      have hv_nn : 0 ≤ v := (NNRat.cast_nonneg q₁).trans hv_mem.1.le
      have hbdd := bddBelow_image_Icc_cadlag (f := (L · ω)) (hL.isCadlag ω) hv_nn
      refine le_antisymm (csInf_le hbdd ⟨t, ⟨ht_pos.le, (htq1.trans hv_mem.1).le⟩, hLt⟩) ?_
      refine le_csInf ⟨L 0 ω, ⟨0, ⟨le_rfl, hv_nn⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hs_lt : ENNReal.ofReal s < τ ω :=
        (ENNReal.ofReal_le_ofReal (hs.2.trans hv_mem.2.le)).trans_lt hq2τ
      by_contra hneg
      push Not at hneg
      have h_cross : τ ω ≤ ENNReal.ofReal s := by
        rw [ENNReal.ofReal_eq_coe_nnreal hs.1]
        dsimp only [τ]
        rw [firstDownCrossing_apply, firstUpCrossing_apply]
        refine sInf_le ⟨⟨s, hs.1⟩, ?_, rfl⟩
        change -(-x) < -L s ω
        linarith
      exact not_le.mpr hs_lt h_cross
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hx_pos) hx
      subst hx0
      obtain ⟨D, hD_prop, hD_dense⟩ := dense_seq_of_ae_null (ae_prob_L_eq_zero h htop 0)
      let Bad := (⋃ n : ℕ, {ω | L (D n) ω = 0}) ∪
        ⋃ n : ℕ, ⋃ p : {p : ℚ≥0 × ℚ≥0 // D n < (p.1 : ℝ) ∧ p.1 < p.2},
          {ω | 0 < L (D n) ω ∧ ∀ v ∈ Ioo ((p.1.1 : ℝ) - D n) ((p.1.2 : ℝ) - D n),
            sInf ((fun s ↦ L (D n + s) ω - L (D n) ω) '' Icc 0 v) = -L (D n) ω}
      have hBad_null : P Bad = 0 := by
        refine measure_union_null (measure_iUnion_null fun n ↦ (hD_prop n).2) ?_
        refine measure_iUnion_null fun n ↦ measure_iUnion_null fun p ↦ ?_
        have hU_fil : Measurable[levyFiltration L (D n)] (L (D n)) :=
          measurable_eval_levyFiltration L ⟨(hD_prop n).1.le, le_rfl⟩
        exact prob_shifted_sInf_eq_neg_zero hL hnoatom (hD_prop n).1.le
          (sub_nonneg.mpr p.2.1.le) (sub_lt_sub_right (by exact_mod_cast p.2.2) _) hU_fil
      have hnot_bad_ae : ∀ᵐ ω ∂P, ω ∉ Bad := ae_iff.mpr (by simpa using hBad_null)
      filter_upwards [hnot_bad_ae] with ω hnot_bad
      by_contra hlt
      push Not at hlt
      rw [firstHittingTime_def] at hlt
      obtain ⟨_, ⟨t, ⟨ht_pos, hLt⟩, rfl⟩, ht_lt⟩ := sInf_lt_iff.mp hlt
      obtain ⟨n, _, hn_lt⟩ := hD_dense le_rfl ht_pos
      have hDn_lt : ENNReal.ofReal (D n) < τ ω :=
        (ENNReal.ofReal_le_ofReal hn_lt.le).trans_lt ht_lt
      have hLDn_ge : -0 ≤ L (D n) ω := by
        by_contra hneg
        push Not at hneg
        have h_cross : τ ω ≤ ENNReal.ofReal (D n) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (hD_prop n).1.le]
          dsimp only [τ]
          rw [firstDownCrossing_apply, firstUpCrossing_apply]
          refine sInf_le ⟨⟨D n, (hD_prop n).1.le⟩, ?_, rfl⟩
          change -(-0 : ℝ) < -L (D n) ω
          linarith
        exact not_le.mpr hDn_lt h_cross
      have hLDn_ne : L (D n) ω ≠ 0 := fun heq ↦
        hnot_bad (Or.inl (mem_iUnion.mpr ⟨n, heq⟩))
      have hLDn_pos : 0 < L (D n) ω := lt_of_le_of_ne (by simpa using hLDn_ge) hLDn_ne.symm
      obtain ⟨q₁, q₂, htq1, hq12, hq2τ⟩ := exists_rat_btwn_ennreal ht_pos ht_lt
      apply hnot_bad
      refine Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨(q₁, q₂), hn_lt.trans htq1, hq12⟩,
        hLDn_pos, fun v hv_mem ↦ ?_⟩⟩)
      have hv_nn : 0 ≤ v := (sub_nonneg.mpr (hn_lt.trans htq1).le).trans hv_mem.1.le
      have hcad := isCadlag_shift_sub_fh (f := (L · ω)) (hL.isCadlag ω) (hD_prop n).1.le
      have hbdd := bddBelow_image_Icc_cadlag (f := fun s ↦ L (D n + s) ω - L (D n) ω) hcad hv_nn
      have ht_mem : t - D n ∈ Icc 0 v := ⟨sub_nonneg.mpr hn_lt.le, by linarith [hv_mem.1]⟩
      refine le_antisymm (csInf_le hbdd ⟨t - D n, ht_mem, by
        dsimp only
        have hadd : D n + (t - D n) = t := by ring
        rw [hadd]; simpa using hLt⟩) ?_
      refine le_csInf ⟨0, ⟨0, ⟨le_rfl, hv_nn⟩, by simp⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hs_lt : ENNReal.ofReal (D n + s) < τ ω :=
        (ENNReal.ofReal_le_ofReal (by linarith [hs.2, hv_mem.2])).trans_lt hq2τ
      have hge : 0 ≤ L (D n + s) ω := by
        by_contra hneg
        push Not at hneg
        have h_cross : τ ω ≤ ENNReal.ofReal (D n + s) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (add_nonneg (hD_prop n).1.le hs.1)]
          dsimp only [τ]
          rw [firstDownCrossing_apply, firstUpCrossing_apply]
          refine sInf_le ⟨⟨D n + s, add_nonneg (hD_prop n).1.le hs.1⟩, ?_, rfl⟩
          change -(-0 : ℝ) < -L (D n + s) ω
          linarith
        exact not_le.mpr hs_lt h_cross
      linarith
  have hts_le : ∀ᵐ ω ∂P, τ ω + σ ω ≤ firstHittingTime L {-x} ω := by
    obtain ⟨D, hD_prop, hD_dense⟩ := dense_seq_of_ae_null (ae_prob_L_eq_zero h htop (-x))
    have hnoatom_neg : ∀ u : ℝ, 0 < u →
        ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
          P {ω | sInf ((fun s ↦ -L s ω) '' Icc 0 v) = -u} = 0 := by
      intro u hu
      have hsup := ae_prob_sSup_eq_zero h htop hu
      filter_upwards [hsup] with v hv
      have heq : {ω | sInf ((fun s ↦ -L s ω) '' Icc 0 v) = -u} =
          {ω | sSup ((L · ω) '' Icc 0 v) = u} := by
        ext ω
        have hset : (fun s ↦ -L s ω) '' Icc 0 v = -((L · ω) '' Icc 0 v) := by
          ext y; constructor <;> rintro ⟨x, hx, hxy⟩ <;> exact ⟨x, hx, by linarith⟩
        simp only [mem_ofPred_eq]
        rw [hset, Real.sInf_neg, neg_inj]
      rw [heq]; exact hv
    let Bad := (⋃ n : ℕ, {ω | L (D n) ω = -x}) ∪
      ⋃ n : ℕ, ⋃ p : {p : ℚ≥0 × ℚ≥0 // D n < (p.1 : ℝ) ∧ p.1 < p.2},
        {ω | 0 < (-x - L (D n) ω) ∧
          ∀ v ∈ Ioo ((p.1.1 : ℝ) - D n) ((p.1.2 : ℝ) - D n),
            sInf ((fun s ↦ (-L (D n + s) ω) - (-L (D n) ω)) '' Icc 0 v) =
              -(-x - L (D n) ω)}
    have hBad_null : P Bad = 0 := by
      refine measure_union_null (measure_iUnion_null fun n ↦ (hD_prop n).2) ?_
      refine measure_iUnion_null fun n ↦ measure_iUnion_null fun p ↦ ?_
      let L' : ℝ → Ω → ℝ := fun t ω ↦ -L t ω
      have hL' : IsLevyProcess P L' := isLevyProcess_neg hL
      have hU_fil : Measurable[levyFiltration L' (D n)] (fun ω ↦ -x + L' (D n) ω) :=
        measurable_const.add (measurable_eval_levyFiltration L' ⟨(hD_prop n).1.le, le_rfl⟩)
      simpa [L', sub_eq_add_neg] using prob_shifted_sInf_eq_neg_zero hL' hnoatom_neg
        (hD_prop n).1.le (sub_nonneg.mpr p.2.1.le)
        (sub_lt_sub_right (by exact_mod_cast p.2.2) _) hU_fil
    have hnot_bad_ae : ∀ᵐ ω ∂P, ω ∉ Bad := ae_iff.mpr (by simpa using hBad_null)
    filter_upwards [hτ_le, ae_firstUpCrossing_overshoot_zero_eq_zero h htop x,
      hnot_bad_ae] with ω hτle hZ0 hnot_bad
    by_cases hhit_top : firstHittingTime L {-x} ω = ⊤
    · simp [hhit_top]
    have hτ_fin : τ ω ≠ ⊤ := (hτle.trans_lt (lt_top_iff_ne_top.mpr hhit_top)).ne
    have hZ_nn : 0 ≤ Z ω := downCrossingOvershoot_nonneg (hL.isCadlag ω) hτ_fin
    rcases eq_or_lt_of_le hZ_nn with hZ_zero | hZ_pos
    · dsimp only [σ]
      rw [hZ0 hτ_fin hZ_zero.symm, add_zero]
      exact hτle
    · by_contra hlt
      push Not at hlt
      rw [firstHittingTime_def] at hlt
      obtain ⟨_, ⟨t, ⟨ht_pos, hLt⟩, rfl⟩, ht_lt⟩ := sInf_lt_iff.mp hlt
      have hτ_lt_t : τ ω < ENNReal.ofReal t := by
        have hle_t : τ ω ≤ ENNReal.ofReal t :=
          hτle.trans (firstHittingTime_le_of_mem L ht_pos hLt)
        refine lt_of_le_of_ne hle_t fun heq ↦ ?_
        have heq_toReal : (τ ω).toReal = t := by
          rw [heq, ENNReal.toReal_ofReal ht_pos.le]
        have hZ_z : Z ω = 0 := by
          simp only [Z, downCrossingOvershoot_apply, τ, heq_toReal]
          rw [mem_singleton_iff] at hLt
          linarith
        linarith
      have hτ_toReal_lt : (τ ω).toReal < t := by
        rw [← ENNReal.ofReal_toReal hτ_fin, ENNReal.ofReal_lt_ofReal_iff ht_pos] at hτ_lt_t
        exact hτ_lt_t
      obtain ⟨n, hn1, hn2⟩ := hD_dense ENNReal.toReal_nonneg hτ_toReal_lt
      have hLDn_ne : L (D n) ω ≠ -x := fun heq ↦ hnot_bad (Or.inl (mem_iUnion.mpr ⟨n, heq⟩))
      obtain ⟨q₁, q₂, htq1, hq12, hq2sum⟩ := exists_rat_btwn_ennreal ht_pos ht_lt
      have hL_le_x : ∀ u : ℝ, D n ≤ u → u < (q₂ : ℝ) → L u ω ≤ -x := by
        intro u hDnu huq2
        have hq2_pos : (0 : ℝ) < (q₂ : ℝ) :=
          lt_trans (lt_of_lt_of_le (hD_prop n).1 hDnu) huq2
        have hu_lt_sum : ENNReal.ofReal u < τ ω + σ ω :=
          ((ENNReal.ofReal_lt_ofReal_iff hq2_pos).mpr huq2).trans hq2sum
        have hs_nn : 0 ≤ u - (τ ω).toReal := sub_nonneg.mpr (hn1.le.trans hDnu)
        have hs_lt_σ : ENNReal.ofReal (u - (τ ω).toReal) < σ ω := by
          have hadd : τ ω + ENNReal.ofReal (u - (τ ω).toReal) = ENNReal.ofReal u := by
            nth_rw 1 [← ENNReal.ofReal_toReal hτ_fin]
            rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hs_nn]
            congr 1; ring
          rw [← hadd] at hu_lt_sum
          exact lt_of_add_lt_add_left hu_lt_sum
        by_contra hgt
        push Not at hgt
        have h_up : σ ω ≤ ENNReal.ofReal (u - (τ ω).toReal) := by
          rw [ENNReal.ofReal_eq_coe_nnreal hs_nn]
          dsimp only [σ]
          rw [firstUpCrossing_apply]
          refine sInf_le ⟨(⟨u - (τ ω).toReal, hs_nn⟩ : ℝ≥0), ?_, rfl⟩
          dsimp only [Z]
          rw [downCrossingOvershoot_apply]
          change -x - L (τ ω).toReal ω < L ((τ ω).toReal + (u - (τ ω).toReal)) ω - L (τ ω).toReal ω
          have hadd' : (τ ω).toReal + (u - (τ ω).toReal) = u := by ring
          rw [hadd']; linarith
        exact not_le.mpr hs_lt_σ h_up
      have hLDn_lt : L (D n) ω < -x :=
        lt_of_le_of_ne (hL_le_x (D n) le_rfl (hn2.trans (htq1.trans (by exact_mod_cast hq12))))
          hLDn_ne
      apply hnot_bad
      refine Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨(q₁, q₂), hn2.trans htq1, hq12⟩,
        by linarith, fun v hv_mem ↦ ?_⟩⟩)
      have hv_nn : 0 ≤ v := (sub_nonneg.mpr (hn2.trans htq1).le).trans hv_mem.1.le
      have hcad := isCadlag_shift_sub_fh (f := fun s ↦ -L s ω) ((isLevyProcess_neg hL).isCadlag ω)
        (hD_prop n).1.le
      have hbdd := bddBelow_image_Icc_cadlag (f := fun s ↦ -L (D n + s) ω - -L (D n) ω) hcad hv_nn
      have ht_mem : t - D n ∈ Icc 0 v := ⟨sub_nonneg.mpr hn2.le, by linarith [hv_mem.1]⟩
      refine le_antisymm (csInf_le hbdd ⟨t - D n, ht_mem, by
        have hadd : D n + (t - D n) = t := by ring
        change -L (D n + (t - D n)) ω - -L (D n) ω = -(-x - L (D n) ω)
        rw [hadd, mem_singleton_iff.mp hLt]; ring⟩) ?_
      refine le_csInf ⟨0, ⟨0, ⟨le_rfl, hv_nn⟩, by simp⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hle := hL_le_x (D n + s) (le_add_of_nonneg_right hs.1) (by linarith [hs.2, hv_mem.2])
      change -(-x - L (D n) ω) ≤ -L (D n + s) ω - -L (D n) ω
      linarith
  filter_upwards [hts_le] with ω hts
  exact le_antisymm (h_le ω) hts

end FirstHittingDecomposition

end Papers.arxiv_2604_08889
