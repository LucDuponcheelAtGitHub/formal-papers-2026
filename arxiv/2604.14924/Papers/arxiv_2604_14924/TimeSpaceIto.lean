module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.TwoDimIto
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Space-Time Itô Calculus and Multi-Brownian Product Rule

Stochastic calculus infrastructure for the Black–Scholes dynamic Lagrange multiplier framework in
`main.tex`:

1. **Space-time `C^{1,2}` Itô formulas** for 1D continuous local Itô processes on raw filtrations,
   both globally (`ContDiff ℝ 2 F`) and on open space-time domains (`ContDiffOn ℝ 2 F V`), over
   `[0, T]` and `[t₀, T]`.
2. **Multi-Brownian Itô squaring and product rule** for continuous adapted multi-Brownian Itô
   processes driven by an arbitrary finite independent filtered Brownian family.

## Main declarations

* `Papers.arxiv_2604_14924.ito_formula_spacetime_contDiff`,
  `Papers.arxiv_2604_14924.ito_formula_spacetime_contDiff_predictable`,
  `Papers.arxiv_2604_14924.ito_formula_spacetime_contDiff_Icc`,
  `Papers.arxiv_2604_14924.ito_formula_spacetime_contDiffOn_Icc`,
  `Papers.arxiv_2604_14924.ito_formula_spacetime_contDiffOn`.
* `Papers.arxiv_2604_14924.multiLocalItoIntegral_add_indist`,
  `Papers.arxiv_2604_14924.multiLocalItoIntegral_sub_indist`,
  `Papers.arxiv_2604_14924.multi_ito_sq`,
  `Papers.arxiv_2604_14924.multi_ito_product_rule`.

## Source correspondence

Supporting stochastic calculus for `main.tex` (`arXiv:2604.14924v1`):
* Space-time `C^{1,2}` Itô formulas and multi-Brownian Itô product rule used downstream in the
  pricing kernel SDE, wealth dynamics, and budget inequality.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Section 1: Space-Time `C^{1,2}` Itô Formulas -/

section SpaceTimeIto

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma setIntegral_Ioc_eq_sub_Iic {f : ℝ≥0 → ℝ} {t₀ t : ℝ≥0} (h : t₀ ≤ t)
    (hf : IntegrableOn f (Iic t) nnvolume) :
    ∫ s in Ioc t₀ t, f s ∂nnvolume =
      (∫ s in Iic t, f s ∂nnvolume) - ∫ s in Iic t₀, f s ∂nnvolume := by
  have hU : Iic t₀ ∪ Ioc t₀ t = Iic t := Iic_union_Ioc_eq_Iic h
  have hD : Disjoint (Iic t₀) (Ioc t₀ t) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.not_ge hx₁
  have hadd := setIntegral_union hD measurableSet_Ioc
    (hf.mono_set (Iic_subset_Iic.mpr h)) (hf.mono_set Ioc_subset_Iic_self)
  rw [hU] at hadd; linarith

private lemma integral_Iic_nnvolume_eq_intervalIntegral {f : ℝ → ℝ} (t : ℝ≥0)
    (hf : ContinuousOn f (Icc 0 (t : ℝ))) :
    ∫ s in Iic t, f (s : ℝ) ∂nnvolume = ∫ u in (0 : ℝ)..(t : ℝ), f u := by
  rw [integral_Iic_eq_Ioc, intervalIntegral.integral_of_le t.coe_nonneg]
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ Ici 0 := fun _ hx ↦ hx.1.le
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  have hres : volume.restrict (Ioc (0 : ℝ) (t : ℝ)) =
      (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) := by
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  rw [hres, integral_map NNReal.continuous_coe.measurable.aemeasurable]
  rw [← hres]
  exact (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

private lemma isStronglyPredictable_coe_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) :=
  (show StronglyAdapted ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) from
    fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous
      (fun _ ↦ NNReal.continuous_coe)

private lemma contDiffOn_partial_fst_st {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.1 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv

private lemma contDiffOn_partial_snd_st {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.2 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

private lemma measurable_indicator_open_cont {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {V : Set E} (hV : IsOpen V) {g : E → ℝ} (hg : ContinuousOn g V) :
    Measurable (V.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : V.indicator g ⁻¹' U = (V ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Vᶜ else ∅) := by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma locallyBrownianIntegrable_spacetime_partial_snd_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ g ((s : ℝ), predictableLeftSample X s ω) * σ s ω) := by
  have hpredT := isStronglyPredictable_coe_time ℱ
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ g ((s : ℝ), predictableLeftSample X s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg.stronglyMeasurable.comp_measurable (hpredT.measurable.prodMk hpredX.measurable)
  exact hσ.mul_continuous_predictable hg_pred (hX_cont.mono fun _ hcX ↦
    (hg.comp (NNReal.continuous_coe.prodMk hcX)).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [predictableLeftSample_eq_of_continuous hcX s])

private lemma locallyBrownianIntegrable_spacetime_on_Ioc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g V) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ s, t₀ ≤ s → s ≤ T → ((s : ℝ), X s ω) ∈ V)
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Ioc t₀ T).indicator
      (fun _ ↦ V.indicator g ((s : ℝ), predictableLeftSample X s ω) * σ s ω) s) := by
  classical
  have hpredT := isStronglyPredictable_coe_time ℱ
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  let H (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Ioc t₀ T).indicator (fun _ ↦ V.indicator g ((s : ℝ), predictableLeftSample X s ω)) s
  have hH_pred : IsStronglyPredictable ℱ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        V.indicator g ((p.1 : ℝ), predictableLeftSample X p.1 p.2)) :=
      ((measurable_indicator_open_cont hV hg).comp
        (hpredT.measurable.prodMk hpredX.measurable)).stronglyMeasurable
    have hH_eq : Function.uncurry H = (Ioc t₀ T ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ V.indicator g ((p.1 : ℝ), predictableLeftSample X p.1 p.2)) := by
      ext ⟨s, ω⟩; by_cases hs : s ∈ Ioc t₀ T <;> simp [Function.uncurry, H, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry H)
    rw [hH_eq]; exact hsm.indicator (measurableSet_predictable_Ioc_prod t₀ T MeasurableSet.univ)
  have hprod_eq : (fun (s : ℝ≥0) (ω : Ω) ↦ (Ioc t₀ T).indicator
      (fun _ ↦ V.indicator g ((s : ℝ), predictableLeftSample X s ω) * σ s ω) s) =
      fun s ω ↦ H s ω * σ s ω := by
    ext s ω; by_cases hs : s ∈ Ioc t₀ T <;> simp [H, hs]
  rw [hprod_eq]; refine ⟨hH_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hX_mem, hσ.ae_memLp] with ω hcX hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    (hg.comp (NNReal.continuous_coe.prodMk hcX).continuousOn fun s hs ↦ hmemω s hs.1 hs.2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht₀T⟩)
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσlp S
  refine (hmem'.const_mul C).mono
    (((hH_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  dsimp only [H]; by_cases hs : s ∈ Ioc t₀ T
  · rw [indicator_of_mem hs, predictableLeftSample_eq_of_continuous hcX s,
      indicator_of_mem (hmemω s hs.1.le hs.2)]
    simpa [Real.norm_eq_abs] using hC s ⟨hs.1.le, hs.2⟩
  · rw [indicator_of_notMem hs, abs_zero]; exact hC0

private lemma integrableOn_spacetime_drift {gt gx gxx b σ : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hgt : ContinuousOn gt (Icc 0 t)) (hgx : ContinuousOn gx (Icc 0 t))
    (hgxx : ContinuousOn gxx (Icc 0 t))
    (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn gt (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ gx s * b s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * gxx s * (σ s) ^ 2) (Iic t) nnvolume := by
  have hIic : Iic t = Icc 0 t := Set.Icc_bot.symm
  have hgt_int : IntegrableOn gt (Iic t) nnvolume := by
    rw [hIic]; exact hgt.integrableOn_compact isCompact_Icc
  have hmul {g h : ℝ≥0 → ℝ} (hg : ContinuousOn g (Icc 0 t))
      (hh : IntegrableOn h (Iic t) nnvolume) :
      IntegrableOn (fun s ↦ g s * h s) (Iic t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine (hh.norm.const_mul C).mono'
      (((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
        hh.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  refine ⟨hgt_int, hmul hgx hb, ?_⟩
  simpa only [IntegrableOn, mul_assoc] using
    ((hmul hgxx ((integrableOn_Iic_iff_Ioc t).mpr hσ)) : Integrable _ _).const_mul (1 / 2 : ℝ)

private lemma ae_continuousOn_rhs_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma ae_forall_Icc_of_rat_and_endpoints {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ≥0 → Ω → ℝ} {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T)
    (hLc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ L t ω) (Icc t₀ T))
    (hRc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ R t ω) (Icc t₀ T))
    (ht₀ : L t₀ =ᵐ[P] R t₀) (hT : L T =ᵐ[P] R T)
    (hrat : ∀ (q : ℚ) (hq : (q : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ)),
      L ⟨q, (NNReal.coe_nonneg t₀).trans hq.1⟩ =ᵐ[P] R ⟨q, (NNReal.coe_nonneg t₀).trans hq.1⟩) :
    ∀ᵐ ω ∂P, ∀ t, t₀ ≤ t → t ≤ T → L t ω = R t ω := by
  have hmap : MapsTo (fun u : ℝ≥0 ↦ max u t₀) (Icc 0 T) (Icc t₀ T) :=
    fun _ hu ↦ ⟨le_max_right _ _, max_le hu.2 ht₀T⟩
  have hcont : Continuous (fun u : ℝ≥0 ↦ max u t₀) := continuous_id.max continuous_const
  have hall := ae_forall_Iic_of_rat_and_T
    (L := fun u ω ↦ L (max u t₀) ω) (R := fun u ω ↦ R (max u t₀) ω) (T := T)
    (hLc.mono fun _ h ↦ h.comp hcont.continuousOn hmap)
    (hRc.mono fun _ h ↦ h.comp hcont.continuousOn hmap)
    (by simpa only [max_eq_left ht₀T] using hT)
    (by simpa only [max_eq_right (zero_le : (0 : ℝ≥0) ≤ t₀)] using ht₀)
    (fun q hq ↦ by
      let qn : ℝ≥0 := ⟨q, hq.1⟩
      by_cases hqt : qn ≤ t₀
      · exact ht₀.mono fun ω hω ↦ by
          dsimp only; rw [show max qn t₀ = t₀ from max_eq_right hqt]; exact hω
      · have hle : t₀ ≤ qn := le_of_not_ge hqt
        have hq' : (q : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) := ⟨NNReal.coe_le_coe.mpr hle, hq.2⟩
        exact (hrat q hq').mono fun ω hω ↦ by
          dsimp only; rw [show max qn t₀ = qn from max_eq_left hle]; exact hω)
  filter_upwards [hall] with ω hω t ht1 ht2
  simpa only [max_eq_left ht1] using hω t ht2

private lemma ito_formula_spacetime_contDiff_fixed_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + hW.localItoIntegral σ s ω + ∫ u in Iic s, b u ω ∂nnvolume) :
    (fun ω ↦ F ((t : ℝ), X t ω) - F (0, X 0 ω)) =ᵐ[P] fun ω ↦
      hW.localItoIntegral (fun s ω' ↦
        deriv (fun x ↦ F ((s : ℝ), x)) (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (deriv (fun u ↦ F (u, X s ω)) (s : ℝ) +
        deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * b s ω +
        (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW' := hW.ambientNullAugmentation
  have hσ' := locallyBrownianIntegrable_mono (ℱ.le_ambientNullAugmentation P) hσ
  let Ft : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ F (u, p.2)) p.1
  let Fx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun x ↦ F (p.1, x)) p.2
  let Fxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun x ↦ Fx (p.1, x)) p.2
  have hFt_cont : Continuous Ft := (contDiff_partial1 (n := 1) hF).continuous
  have hFx1 : ContDiff ℝ ((0 : ℕ) + 1) Fx := contDiff_partial2 (n := 1) hF
  have hFx_cont : Continuous Fx := hFx1.continuous
  have hFxx_cont : Continuous Fxx := (contDiff_partial2 hFx1).continuous
  have hG_loc := locallyBrownianIntegrable_spacetime_partial_snd_mul hFx_cont hX_ad hX_cont hσ
  have hS := hW.tendstoInMeasure_dyadic_riemannIto_local hc
    (G := fun s ω ↦ Fx ((s : ℝ), X s ω))
    (fun s ↦ hFx_cont.measurable.comp (measurable_const.prodMk (hX_ad s)))
    (hX_cont.mono fun _ hcX ↦ hFx_cont.comp (NNReal.continuous_coe.prodMk hcX))
    hX_ad hσ hb hX
  have hG_pred_eq : hW.localItoIntegral
      (fun s ω' ↦ predictableLeftSample (fun u ω'' ↦ Fx ((u : ℝ), X u ω'')) s ω' * σ s ω') ≡ᵐ[P]
      hW.localItoIntegral (fun s ω' ↦ Fx ((s : ℝ), predictableLeftSample X s ω') * σ s ω') :=
    hW.localItoIntegral_congr_indist hc
      (hσ.mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ Fx ((u : ℝ), X u ω))
          fun u ↦ (hFx_cont.measurable.comp
            (measurable_const.prodMk (hX_ad u))).stronglyMeasurable)
        (hX_cont.mono fun ω hcX ↦ (hFx_cont.comp (NNReal.continuous_coe.prodMk hcX)).congr
          fun s ↦ by
            dsimp only [Function.comp_apply]
            exact (predictableLeftSample_eq_of_continuous
              (X := fun u ω' ↦ Fx ((u : ℝ), X u ω'))
              (hFx_cont.comp (NNReal.continuous_coe.prodMk hcX)) s).symm))
      hG_loc.isStronglyPredictable fun _ ↦ hX_cont.mono fun ω hcX ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ Fx ((u : ℝ), X u ω'))
          (hFx_cont.comp (NNReal.continuous_coe.prodMk hcX)) s,
          predictableLeftSample_eq_of_continuous hcX s]
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hσ'.exists_isLocalizingSequence_brownianIntegrable
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ R ω →
      F ((t : ℝ), X t ω) - F (0, X 0 ω) =
        hW.localItoIntegral (fun s ω' ↦ Fx ((s : ℝ), predictableLeftSample X s ω') * σ s ω') t ω +
        ∫ s in Iic t, (Ft ((s : ℝ), X s ω) + Fx ((s : ℝ), X s ω) * b s ω +
          (1 / 2) * Fxx ((s : ℝ), X s ω) * (σ s ω) ^ 2) ∂nnvolume := by
    let σR (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ R ω then σ s ω else 0
    have hclip (u : ℝ≥0) (hu : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun s ↦ hW'.itoIntegral σR s ω)
          (fun s ↦ hW'.itoIntegral σR s ω) (fun i ↦ min (uniformNNRealGrid t m i) u))
        atTop (fun ω ↦ ∫ s in Ioc 0 u, (σR s ω) ^ 2 ∂nnvolume) := by
      simpa only [itoQuadVar_def] using
        hW'.tendstoInMeasure_covariationSum_itoIntegral hc (hτ_bi R)
          (fun m ↦ isGridPartition_min hu (hπ m))
          (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
            (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u)) hmesh)
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := hW'.itoIntegral σR) (g := fun s ω ↦ (σR s ω) ^ 2)
      (hW'.ae_continuous_itoIntegral hc (hτ_bi R)) (fun _ _ ↦ sq_nonneg _)
      (hτ_bi R).locallyBrownianIntegrable.ae_integrableOn_sq hπ hmesh hclip
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hb, hX, hσ.ae_integrableOn_sq, hqv, hS_ae,
      hW.localItoIntegral_ambientNullAugmentation_indist hc hσ,
      hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσ'
        (hτ_loc.isStoppingTime R) (hτ_bi R), hG_pred_eq.ae_eq_eval t]
      with ω hcX hbω hXω hσsq ⟨hgω, hqvω⟩ hSω hloc_aug hstop hGeq htτ
    have hAbv := continuousOn_and_bv_real_integral (X 0 ω) ((integrableOn_Iic_iff_Ioc t).mp hbω)
    have hqv_X : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal ω)
        (densityStieltjes (fun _ ↦ sq_nonneg _) hgω) 0 (t : ℝ) atTop
        (fun k i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ)) := by
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hasPathwiseQuadVarAlong_comp_nat hqvω hψ).add_of_boundedVariationOn t.coe_nonneg
          hAbv.1 hAbv.2) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hst := hstop r.toNNReal
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htτ.le)] at hst
      dsimp only [Pi.add_apply]
      rw [hXω r.toNNReal hr_le, ← hloc_aug r.toNNReal, hst, min_eq_left hr_le,
        integral_Iic_eq_Ioc]; ring
    have hpath := hqv_X.tendsto_spacetime_ito t.coe_nonneg (F := fun u x ↦ F (u, x)) hF
    rw [Real.toNNReal_coe, Real.toNNReal_zero, setIntegral_densityStieltjes_eq _ hgω t
      (h := fun r ↦ Fxx (r, X r.toNNReal ω))
      (hFxx_cont.comp (continuous_id.prodMk (hcX.comp continuous_real_toNNReal))).continuousOn]
      at hpath
    have ht_int : ∫ s in (0 : ℝ)..(t : ℝ), deriv (fun u ↦ F (u, X s.toNNReal ω)) s =
        ∫ s in Iic t, Ft ((s : ℝ), X s ω) ∂nnvolume := by
      have h := integral_Iic_nnvolume_eq_intervalIntegral t
        (f := fun r ↦ Ft (r, X r.toNNReal ω))
        (hFt_cont.comp (continuous_id.prodMk (hcX.comp continuous_real_toNNReal))).continuousOn
      simpa only [Real.toNNReal_coe] using h.symm
    have hSω' : Tendsto (fun k ↦ ∑ i : Fin (2 ^ φ (ψ k)),
        deriv (fun x ↦ F ((uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ), x))
          (X (uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ).toNNReal ω) *
        (X (uniformNNRealGrid t (φ (ψ k)) i.succ : ℝ).toNNReal ω -
          X (uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ).toNNReal ω)) atTop
        (𝓝 (hW.localItoIntegral (fun s ω' ↦ Fx ((s : ℝ), predictableLeftSample X s ω') * σ s ω')
          t ω + ∫ s in Iic t, Fx ((s : ℝ), X s ω) * b s ω ∂nnvolume)) := by
      rw [← hGeq]; refine hSω.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fx, Real.toNNReal_coe, uniformNNRealGrid_apply, Fin.val_castSucc, Fin.val_succ]
    have heq := tendsto_nhds_unique hSω' hpath
    have hsq_eq : ∫ s in Ioc 0 t, Fxx ((s : ℝ), X s ω) * (σR s ω) ^ 2 ∂nnvolume =
        ∫ s in Iic t, Fxx ((s : ℝ), X s ω) * (σ s ω) ^ 2 ∂nnvolume := by
      rw [integral_Iic_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [σR]; rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htτ.le)]
    obtain ⟨hI0, hI1, hI2⟩ := integrableOn_spacetime_drift
      (gt := fun s ↦ Ft ((s : ℝ), X s ω)) (gx := fun s ↦ Fx ((s : ℝ), X s ω))
      (gxx := fun s ↦ Fxx ((s : ℝ), X s ω))
      (hFt_cont.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
      (hFx_cont.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
      (hFxx_cont.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn hbω (hσsq t)
    simp_rw [Real.toNNReal_coe] at heq
    rw [ht_int] at heq
    change _ = F ((t : ℝ), X t ω) - F (0, X 0 ω) - ∫ s in Iic t, Ft ((s : ℝ), X s ω) ∂nnvolume -
      (1 / 2) * ∫ s in Ioc 0 t, Fxx ((s : ℝ), X s ω) * (σR s ω) ^ 2 ∂nnvolume at heq
    rw [hsq_eq] at heq
    have hI01 : IntegrableOn (fun (s : ℝ≥0) ↦ Ft ((s : ℝ), X s ω) + Fx ((s : ℝ), X s ω) * b s ω)
        (Iic t) nnvolume := hI0.add hI1
    rw [integral_add hI01 hI2, integral_add hI0 hI1,
      show ∫ s in Iic t, (1 / 2) * Fxx ((s : ℝ), X s ω) * (σ s ω) ^ 2 ∂nnvolume =
        (1 / 2) * ∫ s in Iic t, Fxx ((s : ℝ), X s ω) * (σ s ω) ^ 2 ∂nnvolume by
        simp_rw [mul_assoc]; exact integral_const_mul _ _]
    linarith
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

/-- **Space-time `C²(ℝ × ℝ)` Itô formula** for a 1D continuous Brownian semimartingale on a raw
filtration `ℱ`, simultaneous for all `t ≤ T`. -/
theorem ito_formula_spacetime_contDiff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), X t ω) - F (0, X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦
        deriv (fun x ↦ F ((s : ℝ), x)) (predictableLeftSample X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (deriv (fun u ↦ F (u, X s ω)) (s : ℝ) +
        deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * b s ω +
        (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  have hFt_cont := (contDiff_partial1 (n := 1) hF).continuous
  have hFx1 : ContDiff ℝ ((0 : ℕ) + 1) (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2) :=
    contDiff_partial2 (n := 1) hF
  have hFxx_cont := (contDiff_partial2 hFx1).continuous
  have hG_loc :=
    locallyBrownianIntegrable_spacetime_partial_snd_mul hFx1.continuous hX_ad hX_cont hσ
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      deriv (fun u ↦ F (u, X s ω)) (s : ℝ) +
      deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * b s ω +
      (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2)
      (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb, hσ.ae_integrableOn_sq] with ω hcX hbω hσsq
    obtain ⟨h0, h1, h2⟩ := integrableOn_spacetime_drift
      (hFt_cont.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
      (hFx1.continuous.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
      (hFxx_cont.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn hbω (hσsq T)
    exact (h0.add h1).add h2
  have hfix (t : ℝ≥0) (ht : t ≤ T) :=
    ito_formula_spacetime_contDiff_fixed_time hW hc hF t hX_ad hX_cont hσ
      (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
      (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ hcX ↦
      ((hF.continuous.comp (NNReal.continuous_coe.prodMk hcX)).sub continuous_const).continuousOn)
    (ae_continuousOn_rhs_Iic (hW.ae_continuous_localItoIntegral hc hG_loc) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_spacetime_contDiff` where `X` appears
directly inside `hW.localItoIntegral`. -/
theorem ito_formula_spacetime_contDiff_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), X t ω) - F (0, X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦
        deriv (fun x ↦ F ((s : ℝ), x)) (X s ω') * σ s ω') t ω +
      ∫ s in Iic t, (deriv (fun u ↦ F (u, X s ω)) (s : ℝ) +
        deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * b s ω +
        (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  have hFx_cont := (contDiff_partial2 (n := 1) hF).continuous
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * σ s ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hFx_cont.stronglyMeasurable.comp_measurable
      ((isStronglyPredictable_coe_time ℱ).measurable.prodMk hX_pred.measurable)).mul
      hσ.isStronglyPredictable
  have hcongr := hW.localItoIntegral_congr_indist hc
    (locallyBrownianIntegrable_spacetime_partial_snd_mul hFx_cont hX_ad hX_cont hσ) hpred
    fun _ ↦ hX_cont.mono fun _ hcX ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcX s]
  filter_upwards [ito_formula_spacetime_contDiff hW hc hF hX_ad hX_cont hσ hb hX, hcongr]
    with ω hito heq t ht
  rw [← heq t]; exact hito t ht

/-- Interval `[t₀, T]` form of `ito_formula_spacetime_contDiff` obtained by subtracting the
time-`t₀` identity from time `t`. -/
theorem ito_formula_spacetime_contDiff_Icc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t, t₀ ≤ t → t ≤ T → F ((t : ℝ), X t ω) - F ((t₀ : ℝ), X t₀ ω) =
      (hW.localItoIntegral (fun s ω' ↦
        deriv (fun x ↦ F ((s : ℝ), x)) (predictableLeftSample X s ω') * σ s ω') t ω -
       hW.localItoIntegral (fun s ω' ↦
        deriv (fun x ↦ F ((s : ℝ), x)) (predictableLeftSample X s ω') * σ s ω') t₀ ω) +
      ∫ s in Ioc t₀ t, (deriv (fun u ↦ F (u, X s ω)) (s : ℝ) +
        deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * b s ω +
        (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  have hFt_cont := (contDiff_partial1 (n := 1) hF).continuous
  have hFx1 : ContDiff ℝ ((0 : ℕ) + 1) (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2) :=
    contDiff_partial2 (n := 1) hF
  have hFxx_cont := (contDiff_partial2 hFx1).continuous
  filter_upwards [ito_formula_spacetime_contDiff hW hc hF hX_ad hX_cont hσ hb hX,
    hX_cont, hb, hσ.ae_integrableOn_sq] with ω hito hcX hbω hσsq t ht₀t htT
  obtain ⟨h0, h1, h2⟩ := integrableOn_spacetime_drift
    (hFt_cont.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
    (hFx1.continuous.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn
    (hFxx_cont.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn hbω (hσsq T)
  have hint : IntegrableOn (fun s ↦ deriv (fun u ↦ F (u, X s ω)) (s : ℝ) +
      deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * b s ω +
      (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2)
      (Iic t) nnvolume := ((h0.add h1).add h2).mono_set (Iic_subset_Iic.mpr htT)
  rw [setIntegral_Ioc_eq_sub_Iic ht₀t hint]
  have h1 := hito t htT
  have h2 := hito t₀ ht₀T
  linarith

private lemma partial_derivs_st_eq_of_eqOn_open {W : Set (ℝ × ℝ)} {g F : ℝ × ℝ → ℝ}
    (hW : IsOpen W) (heq : ∀ p ∈ W, g p = F p) {u x : ℝ} (hux : (u, x) ∈ W) :
    deriv (fun t ↦ g (t, x)) u = deriv (fun t ↦ F (t, x)) u ∧
      deriv (fun y ↦ g (u, y)) x = deriv (fun y ↦ F (u, y)) x ∧
      deriv (fun y ↦ deriv (fun y' ↦ g (u, y')) y) x =
        deriv (fun y ↦ deriv (fun y' ↦ F (u, y')) y) x := by
  have h1_ev : (fun t ↦ g (t, x)) =ᶠ[𝓝 u] (fun t ↦ F (t, x)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hux)] with t ht
    exact heq (t, x) ht
  have h2_ev : (fun y ↦ g (u, y)) =ᶠ[𝓝 x] (fun y ↦ F (u, y)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hux)] with y hy
    exact heq (u, y) hy
  exact ⟨h1_ev.deriv_eq, h2_ev.deriv_eq, h2_ev.deriv.deriv_eq⟩

private lemma localItoIntegral_Ioc_indicator_sub_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) :
    ∀ᵐ ω ∂P, ∀ t, t₀ ≤ t → t ≤ T →
      hW.localItoIntegral (fun s ω' ↦ (Ioc t₀ T).indicator (fun _ ↦ H s ω') s) t ω =
        hW.localItoIntegral H t ω - hW.localItoIntegral H t₀ ω := by
  classical
  let HT (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then H s ω else 0
  let Ht₀ (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then H s ω else 0
  have hHT : LocallyBrownianIntegrable ℱ P HT := hH.ite_le (isStoppingTime_const ℱ T)
  have hHt₀ : LocallyBrownianIntegrable ℱ P Ht₀ := hH.ite_le (isStoppingTime_const ℱ t₀)
  have hdiff_eq : (fun s ω ↦ (Ioc t₀ T).indicator (fun _ ↦ H s ω) s) = HT - Ht₀ := by
    ext s ω
    simp only [HT, Ht₀, Pi.sub_apply, WithTop.coe_le_coe]
    by_cases h1 : s ≤ t₀
    · have h2 : s ≤ T := h1.trans ht₀T
      simp [h1, h2, show s ∉ Ioc t₀ T from fun hm ↦ hm.1.not_ge h1]
    · by_cases h2 : s ≤ T
      · simp [h1, h2, show s ∈ Ioc t₀ T from ⟨lt_of_not_ge h1, h2⟩]
      · simp [h1, h2, show s ∉ Ioc t₀ T from fun hm ↦ h2 hm.2]
  rw [hdiff_eq]
  filter_upwards [hW.localItoIntegral_sub_indist hc hHT hHt₀,
    hW.localItoIntegral_ite_le_indist hc hH (isStoppingTime_const ℱ T),
    hW.localItoIntegral_ite_le_indist hc hH (isStoppingTime_const ℱ t₀)]
    with ω hsub hT_st ht₀_st t ht₀t htT
  have hs := hsub t
  have hT' := hT_st t
  have ht₀' := ht₀_st t
  rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
    (WithTop.coe_le_coe.mpr htT)] at hT'
  rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (t₀ : WithTop ℝ≥0))
    (WithTop.coe_le_coe.mpr ht₀t)] at ht₀'
  simp only [Pi.sub_apply] at hs
  rw [hs, hT', ht₀']; rfl

/-- **Open-domain space-time `C²(V)` Itô formula on `[t₀, T]`**: requires `((s : ℝ), X s ω) ∈ V`
only for `s ∈ [t₀, T]`. -/
theorem ito_formula_spacetime_contDiffOn_Icc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ s, t₀ ≤ s → s ≤ T → ((s : ℝ), X s ω) ∈ V)
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t, t₀ ≤ t → t ≤ T → F ((t : ℝ), X t ω) - F ((t₀ : ℝ), X t₀ ω) =
      hW.localItoIntegral (fun s ω' ↦ (Ioc t₀ T).indicator (fun _ ↦
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2)
          ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) t ω +
      ∫ s in Ioc t₀ t, (deriv (fun u ↦ F (u, X s ω)) (s : ℝ) +
        deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * b s ω +
        (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  classical
  have hFx1 := contDiffOn_partial_snd_st (n := 1) hV hF
  have hFt0 := (contDiffOn_partial_fst_st (n := 1) hV hF).continuousOn
  have hFxx0 := (contDiffOn_partial_snd_st hV hFx1).continuousOn
  have hHF := locallyBrownianIntegrable_spacetime_on_Ioc hV hFx1.continuousOn ht₀T
    hX_ad hX_cont hX_mem hσ
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hV
    (isCompact_closure_openExhaustion V n) (closure_openExhaustion_subset hV n) hF
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  have hloc_eq (n : ℕ) (t : ℝ≥0) (ht₀t : t₀ ≤ t) (htT : t ≤ T) :
      ∀ᵐ ω ∂P, (∀ s, t₀ ≤ s → s ≤ T → ((s : ℝ), X s ω) ∈ W_n n) →
        hW.localItoIntegral (fun s ω' ↦ (Ioc t₀ T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2)
            ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) t ω =
        hW.localItoIntegral (fun s ω' ↦
          deriv (fun x ↦ g_n n ((s : ℝ), x)) (predictableLeftSample X s ω') * σ s ω') t ω -
        hW.localItoIntegral (fun s ω' ↦
          deriv (fun x ↦ g_n n ((s : ℝ), x)) (predictableLeftSample X s ω') * σ s ω') t₀ ω := by
    let Hg (s : ℝ≥0) (ω : Ω) : ℝ :=
      deriv (fun x ↦ g_n n ((s : ℝ), x)) (predictableLeftSample X s ω) * σ s ω
    have hHg : LocallyBrownianIntegrable ℱ P Hg :=
      locallyBrownianIntegrable_spacetime_partial_snd_mul
        (contDiff_partial2 (n := 1) (hgn_c2 n)).continuous hX_ad hX_cont hσ
    let Hg_cut (s : ℝ≥0) (ω : Ω) : ℝ := (Ioc t₀ T).indicator (fun _ ↦ Hg s ω) s
    have hHg_cut : LocallyBrownianIntegrable ℱ P Hg_cut := by
      have hcut_eq : Hg_cut =
          (fun (s : ℝ≥0) (ω : Ω) ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then Hg s ω else 0) -
          (fun (s : ℝ≥0) (ω : Ω) ↦ if (s : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then Hg s ω else 0) :=
      by
        ext s ω; simp only [Hg_cut, Pi.sub_apply, WithTop.coe_le_coe]
        by_cases h1 : s ≤ t₀
        · simp [h1, h1.trans ht₀T, show s ∉ Ioc t₀ T from fun hm ↦ hm.1.not_ge h1]
        · by_cases h2 : s ≤ T
          · simp [h1, h2, show s ∈ Ioc t₀ T from ⟨lt_of_not_ge h1, h2⟩]
          · simp [h1, h2, show s ∉ Ioc t₀ T from fun hm ↦ h2 hm.2]
      rw [hcut_eq]
      exact (hHg.ite_le (isStoppingTime_const ℱ T)).sub (hHg.ite_le (isStoppingTime_const ℱ t₀))
    filter_upwards [hX_cont, (hW.localItoIntegral_sub_indist hc hHF hHg_cut).ae_eq_eval t,
      hW.localItoIntegral_eq_zero_on_event_ae hc (hHF.sub hHg_cut) t,
      localItoIntegral_Ioc_indicator_sub_ae hW hc hHg ht₀T]
      with ω hcX hsub hzero hcut_sub hmemW
    have h0 : hW.localItoIntegral ((fun (s : ℝ≥0) (ω' : Ω) ↦ (Ioc t₀ T).indicator (fun _ ↦
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2)
          ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) - Hg_cut) t ω = 0 :=
      hzero fun s hs ↦ by
        simp only [Pi.sub_apply, Hg_cut, Hg]
        by_cases hst₀ : t₀ < s
        · have hsIoc : s ∈ Ioc t₀ T := ⟨hst₀, hs.2.trans htT⟩
          have hpW := hmemW s hst₀.le hsIoc.2
          have hd2 := (partial_derivs_st_eq_of_eqOn_open (hWn_open n) (hgn_eq n) hpW).2.1
          simp only [predictableLeftSample_eq_of_continuous hcX s,
            indicator_of_mem hsIoc, indicator_of_mem (hWn_sub n hpW), hd2, sub_self]
        · have hsNot : s ∉ Ioc t₀ T := fun hm ↦ hst₀ hm.1
          simp only [indicator_of_notMem hsNot, sub_self]
    have hcs := hcut_sub t ht₀t htT
    dsimp only [Pi.sub_apply] at hsub; dsimp only [Hg_cut, Hg] at hsub hcs ⊢; linarith
  have hcont_F : ∀ᵐ ω ∂P, ContinuousOn (fun (t : ℝ≥0) ↦ F ((t : ℝ), X t ω) - F ((t₀ : ℝ), X t₀ ω))
      (Icc t₀ T) := by
    filter_upwards [hX_cont, hX_mem] with _ hcX hmem
    exact (hF.continuousOn.comp (NNReal.continuous_coe.prodMk hcX).continuousOn
      fun s (hs : s ∈ Icc t₀ T) ↦ hmem s hs.1 hs.2).sub continuousOn_const
  let drift (s : ℝ≥0) (ω : Ω) : ℝ :=
    deriv (fun u ↦ F (u, X s ω)) (s : ℝ) +
    deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * b s ω +
    (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ drift s ω) (Ioc t₀ T) nnvolume := by
    filter_upwards [hX_cont, hX_mem, hb, hσ.ae_integrableOn_sq] with ω hcX hmem hbω hσsq
    have hmap : MapsTo (fun (s : ℝ≥0) ↦ ((s : ℝ), X s ω)) (Icc t₀ T) V :=
      fun s hs ↦ hmem s hs.1 hs.2
    have hcomp : ContinuousOn (fun (s : ℝ≥0) ↦ ((s : ℝ), X s ω)) (Icc t₀ T) :=
      (NNReal.continuous_coe.prodMk hcX).continuousOn
    have hI0 : IntegrableOn (fun s ↦ deriv (fun u ↦ F (u, X s ω)) (s : ℝ)) (Ioc t₀ T) nnvolume :=
      ((hFt0.comp hcomp hmap).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hmul {g h : ℝ≥0 → ℝ} (hg : ContinuousOn g (Icc t₀ T))
        (hh : IntegrableOn h (Ioc t₀ T) nnvolume) :
        IntegrableOn (fun s ↦ g s * h s) (Ioc t₀ T) nnvolume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
      refine (hh.norm.const_mul C).mono'
        ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul
          hh.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hC s (Ioc_subset_Icc_self hs)) (abs_nonneg _))
    have hI1 := hmul (hFx1.continuousOn.comp hcomp hmap) (hbω.mono_set Ioc_subset_Iic_self)
    have hI2 : IntegrableOn (fun (s : ℝ≥0) ↦
        (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2)
        (Ioc t₀ T) nnvolume := by
      simpa only [IntegrableOn, mul_assoc, Function.comp_apply] using
        ((hmul (hFxx0.comp hcomp hmap)
          ((hσsq T).mono_set (Ioc_subset_Ioc_left zero_le))) : Integrable _ _).const_mul (1 / 2 : ℝ)
    exact (hI0.add hI1).add hI2
  have hcont_rhs : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦
      hW.localItoIntegral (fun s ω' ↦ (Ioc t₀ T).indicator (fun _ ↦
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2)
          ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) t ω +
      ∫ s in Ioc t₀ t, drift s ω ∂nnvolume) (Icc t₀ T) := by
    filter_upwards [hW.ae_continuous_localItoIntegral hc hHF, hd_int] with ω hcM hdω
    let d_cut (s : ℝ≥0) : ℝ := (Ioc t₀ T).indicator (fun u ↦ drift u ω) s
    have hd_cut_int : IntegrableOn d_cut (Ioc 0 T) nnvolume :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr hdω).integrableOn
    have hbv := (continuousOn_and_boundedVariationOn_integral_Ioc hd_cut_int).1
    refine hcM.continuousOn.add ((hbv.mono (Icc_subset_Icc_left zero_le)).congr fun t ht ↦ ?_)
    dsimp only [d_cut]
    rw [min_eq_left ht.2, setIntegral_indicator measurableSet_Ioc]
    have hinter : Ioc 0 t ∩ Ioc t₀ T = Ioc t₀ t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc]
      exact ⟨fun ⟨⟨_, h2⟩, h1, _⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨zero_le.trans_lt h1, h2⟩, h1, h2.trans ht.2⟩⟩
    rw [hinter]
  have hpoint (t : ℝ≥0) (ht₀t : t₀ ≤ t) (htT : t ≤ T) :
      (fun ω ↦ F ((t : ℝ), X t ω) - F ((t₀ : ℝ), X t₀ ω)) =ᵐ[P] fun ω ↦
        hW.localItoIntegral (fun s ω' ↦ (Ioc t₀ T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2)
            ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) t ω +
        ∫ s in Ioc t₀ t, drift s ω ∂nnvolume := by
    filter_upwards [hX_cont, hX_mem, ae_all_iff.mpr fun n ↦
        ito_formula_spacetime_contDiff_Icc hW hc (hgn_c2 n) ht₀T hX_ad hX_cont hσ hb hX,
      ae_all_iff.mpr fun n ↦ hloc_eq n t ht₀t htT] with ω hcX hmem hgn_ito hlocω
    have hK_cpct : IsCompact ((fun (s : ℝ≥0) ↦ ((s : ℝ), X s ω)) '' Icc t₀ T) :=
      isCompact_Icc.image_of_continuousOn (NNReal.continuous_coe.prodMk hcX).continuousOn
    obtain ⟨S_fin, hS_fin⟩ := hK_cpct.elim_finite_subcover (openExhaustion V)
      (isOpen_openExhaustion V) fun p ⟨s, hs, hps⟩ ↦
        Set.mem_iUnion.mpr (hps ▸ mem_openExhaustion_eventually hV (hmem s hs.1 hs.2))
    let n := S_fin.sup id
    have hmemW (s : ℝ≥0) (hs1 : t₀ ≤ s) (hs2 : s ≤ T) : ((s : ℝ), X s ω) ∈ W_n n := by
      obtain ⟨k, hkS, hpk⟩ := Set.mem_iUnion₂.mp (hS_fin ⟨s, ⟨hs1, hs2⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion V (Finset.le_sup (f := id) hkS) hpk))
    have h1 := hgn_ito n t ht₀t htT
    rw [hgn_eq n _ (hmemW t ht₀t htT), hgn_eq n _ (hmemW t₀ le_rfl ht₀T),
      ← hlocω n hmemW] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_))
    obtain ⟨hdt, hdx, hdxx⟩ := partial_derivs_st_eq_of_eqOn_open (hWn_open n) (hgn_eq n)
      (hmemW s hs.1.le (hs.2.trans htT))
    dsimp only [drift]; rw [hdt, hdx, hdxx]
  exact ae_forall_Icc_of_rat_and_endpoints ht₀T hcont_F hcont_rhs
    (hpoint t₀ le_rfl ht₀T) (hpoint T ht₀T le_rfl) fun q hq ↦
      hpoint ⟨q, (NNReal.coe_nonneg t₀).trans hq.1⟩ (NNReal.coe_le_coe.mp hq.1)
        (NNReal.coe_le_coe.mp hq.2)

/-- **Open-domain space-time `C²(V)` Itô formula on `[0, T]`**: simultaneous `P`-a.s. identity
for all `t ≤ T` when `((t : ℝ), X t ω) ∈ V` for all `t ≤ T`. -/
theorem ito_formula_spacetime_contDiffOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, ((t : ℝ), X t ω) ∈ V)
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F ((t : ℝ), X t ω) - F (0, X 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2)
          ((s : ℝ), predictableLeftSample X s ω') * σ s ω') s) t ω +
      ∫ s in Iic t, (deriv (fun u ↦ F (u, X s ω)) (s : ℝ) +
        deriv (fun x ↦ F ((s : ℝ), x)) (X s ω) * b s ω +
        (1 / 2) * deriv (fun x ↦ deriv (fun x' ↦ F ((s : ℝ), x')) x) (X s ω) * (σ s ω) ^ 2)
        ∂nnvolume := by
  classical
  have hFx1 := contDiffOn_partial_snd_st (n := 1) hV hF
  have hX_mem' : ∀ᵐ ω ∂P, ∀ s, (0 : ℝ≥0) ≤ s → s ≤ T → ((s : ℝ), X s ω) ∈ V :=
    hX_mem.mono fun _ h s _ hs ↦ h s hs
  have hHF_ioc := locallyBrownianIntegrable_spacetime_on_Ioc hV hFx1.continuousOn (zero_le : 0 ≤ T)
    hX_ad hX_cont hX_mem' hσ
  have hpredT := isStronglyPredictable_coe_time ℱ
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hIic_pred : IsStronglyPredictable ℱ (fun s ω ↦ (Iic T).indicator (fun _ ↦
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2)
        ((s : ℝ), predictableLeftSample X s ω) * σ s ω) s) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        V.indicator (fun q : ℝ × ℝ ↦ deriv (fun x ↦ F (q.1, x)) q.2)
          ((p.1 : ℝ), predictableLeftSample X p.1 p.2) * σ p.1 p.2) :=
      ((measurable_indicator_open_cont hV hFx1.continuousOn).comp
        (hpredT.measurable.prodMk hpredX.measurable)).stronglyMeasurable.mul
        hσ.isStronglyPredictable
    have hIic_set : MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
      have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
          ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
        ext ⟨s, ω⟩; simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_Ioc]
        exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
          fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
      rw [heq]
      exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
        (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
    have heq : Function.uncurry (fun (s : ℝ≥0) (ω : Ω) ↦ (Iic T).indicator (fun _ ↦
        V.indicator (fun q : ℝ × ℝ ↦ deriv (fun x ↦ F (q.1, x)) q.2)
          ((s : ℝ), predictableLeftSample X s ω) * σ s ω) s) =
        ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦
          V.indicator (fun q : ℝ × ℝ ↦ deriv (fun x ↦ F (q.1, x)) q.2)
            ((p.1 : ℝ), predictableLeftSample X p.1 p.2) * σ p.1 p.2) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
    rw [heq]; exact hsm.indicator hIic_set
  have hcongr := hW.localItoIntegral_congr_indist hc hHF_ioc hIic_pred fun S ↦ .of_forall fun ω ↦
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      by_cases hsT : s ≤ T
      · simp [Set.mem_Ioc.mpr ⟨hs.1, hsT⟩, Set.mem_Iic.mpr hsT]
      · simp [show s ∉ Ioc 0 T from fun hm ↦ hsT hm.2, show s ∉ Iic T from hsT]
  filter_upwards [ito_formula_spacetime_contDiffOn_Icc hW hc hV hF (zero_le : 0 ≤ T)
    hX_ad hX_cont hX_mem' hσ hb hX, hcongr] with ω hito heq t ht
  simpa only [NNReal.coe_zero, ← integral_Iic_eq_Ioc, heq t] using hito t zero_le ht

end SpaceTimeIto

/-! ### Section 2: Multi-Brownian Itô Squaring and Product Rule -/

section MultiBrownianProductRule

private lemma sq_sub_sq_eq_integral_of_integral {b : ℝ≥0 → ℝ} {t : ℝ≥0} (c : ℝ)
    (hb : IntegrableOn b (Iic t) nnvolume) :
    (c + ∫ u in Iic t, b u ∂nnvolume) ^ 2 - c ^ 2 =
      ∫ s in Iic t, 2 * (c + ∫ u in Iic s, b u ∂nnvolume) * b s ∂nnvolume := by
  let μ : Measure ℝ≥0 := nnvolume.restrict (Iic t)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, TauCeti.nnvolume_Iic]⟩
  have hbμ : Integrable b μ := hb
  have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ b p.1 * b p.2) (μ.prod μ) := hbμ.mul_prod hbμ
  let S : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
  let S' : Set (ℝ≥0 × ℝ≥0) := {p | p.2 ≤ p.1}
  have hSm : MeasurableSet S := isClosed_le continuous_fst continuous_snd |>.measurableSet
  have hSm' : MeasurableSet S' := isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hD_null : (μ.prod μ) (S ∩ S') = 0 := by
    have hD : S ∩ S' = {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} := by
      ext ⟨x, y⟩; exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [hD, Measure.prod_apply (hD ▸ hSm.inter hSm')]
    have hzero (x : ℝ≥0) : μ (Prod.mk x ⁻¹' {p : ℝ≥0 × ℝ≥0 | p.1 = p.2}) = 0 := by
      have hslice : Prod.mk x ⁻¹' {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      rw [hslice]
      have hsing : nnvolume ({x} : Set ℝ≥0) = 0 := by
        rw [← Set.Icc_self, TauCeti.nnvolume_Icc, tsub_self]; rfl
      simp only [μ, Measure.restrict_apply (MeasurableSet.singleton x)]
      exact measure_mono_null Set.inter_subset_left hsing
    simp_rw [hzero]; simp
  have hunion : ∫ p in S ∪ S', b p.1 * b p.2 ∂(μ.prod μ) =
      (∫ p in S, b p.1 * b p.2 ∂(μ.prod μ)) + ∫ p in S', b p.1 * b p.2 ∂(μ.prod μ) :=
    setIntegral_union₀ hD_null hSm'.nullMeasurableSet hprod.integrableOn hprod.integrableOn
  have hSU : S ∪ S' = Set.univ := by
    ext ⟨x, y⟩; simp [S, S', le_total]
  have hswap : ∫ p in S', b p.1 * b p.2 ∂(μ.prod μ) = ∫ p in S, b p.1 * b p.2 ∂(μ.prod μ) := by
    conv_lhs => rw [← Measure.prod_swap (μ := μ) (ν := μ)]
    rw [setIntegral_map hSm'
      (by rw [Measure.prod_swap]; exact hprod.aestronglyMeasurable) measurable_swap.aemeasurable]
    have hpre : Prod.swap ⁻¹' S' = S := rfl
    rw [hpre]; exact setIntegral_congr_fun hSm fun p _ ↦ mul_comm _ _
  have htot : ∫ p, b p.1 * b p.2 ∂(μ.prod μ) = (∫ s, b s ∂μ) ^ 2 := by
    rw [sq, integral_prod_mul]
  have hS_eval : ∫ p in S, b p.1 * b p.2 ∂(μ.prod μ) =
      ∫ s in Iic t, (∫ u in Iic s, b u ∂nnvolume) * b s ∂nnvolume := by
    rw [← integral_indicator hSm, integral_prod_symm _ (hprod.indicator hSm)]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hslice : (fun u ↦ S.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ b p.1 * b p.2) (u, s)) =
        (Iic s).indicator (fun u ↦ b u * b s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S, hus]
    rw [hslice, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_eq_left.mpr (Iic_subset_Iic.mpr (Set.mem_Iic.mp hs)), integral_mul_const]
  have hkey : 2 * ∫ s in Iic t, (∫ u in Iic s, b u ∂nnvolume) * b s ∂nnvolume =
      (∫ s in Iic t, b s ∂nnvolume) ^ 2 := by
    rw [hSU, setIntegral_univ, hswap, htot, hS_eval] at hunion; linarith
  have hI_cont : ContinuousOn (fun s ↦ ∫ u in Iic s, b u ∂nnvolume) (Icc 0 t) := by
    have h := (continuousOn_and_boundedVariationOn_integral_Ioc
      ((integrableOn_Iic_iff_Ioc t).mp hb)).1
    exact h.congr fun s hs ↦ by dsimp only; rw [min_eq_left hs.2, integral_Iic_eq_Ioc]
  have hI_mul : IntegrableOn (fun s ↦ (∫ u in Iic s, b u ∂nnvolume) * b s) (Iic t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hI_cont
    refine (hb.norm.const_mul C).mono'
      (((hI_cont.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
        hb.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  have hrew : (fun s ↦ 2 * (c + ∫ u in Iic s, b u ∂nnvolume) * b s) =
      fun s ↦ (2 * c) * b s + 2 * ((∫ u in Iic s, b u ∂nnvolume) * b s) := by
    ext s; ring
  rw [hrew, integral_add (hb.const_mul (2 * c)) (hI_mul.const_mul 2),
    integral_const_mul, integral_const_mul, hkey]
  ring

private lemma localItoIntegral_finset_sum_indist
    {κ Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset κ) {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k ∈ s, LocallyBrownianIntegrable ℱ P (H k)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) ∧
      hW.localItoIntegral (fun t ω ↦ ∑ k ∈ s, H k t ω) ≡ᵐ[P]
        fun t ω ↦ ∑ k ∈ s, hW.localItoIntegral (H k) t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨(locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    simp only [Finset.sum_empty]
    have h0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 := by ext; rfl
    rw [h0]; exact hW.localItoIntegral_zero_indist hc
  | insert a s ha ih =>
    have haH := hH a (Finset.mem_insert_self a s)
    obtain ⟨hsH, hsI⟩ := ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)
    have hfun : (fun t ω ↦ ∑ k ∈ insert a s, H k t ω) =
        H a + fun t ω ↦ ∑ k ∈ s, H k t ω := by
      ext t ω; simp [Finset.sum_insert ha]
    rw [hfun]
    refine ⟨haH.add hsH, (hW.localItoIntegral_add_indist hc haH hsH).trans ?_⟩
    filter_upwards [hsI] with ω hω t
    simp only [Pi.add_apply, Finset.sum_insert ha, hω t]

/-- Additivity of `multiLocalItoIntegral` up to `P`-indistinguishability. -/
theorem multiLocalItoIntegral_add_indist
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H K : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hK : ∀ i, LocallyBrownianIntegrable ℱ P (K i)) :
    multiLocalItoIntegral hB (fun i s ω ↦ H i s ω + K i s ω) ≡ᵐ[P]
      fun t ω ↦ multiLocalItoIntegral hB H t ω + multiLocalItoIntegral hB K t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_add_indist (hc i) (hH i) (hK i)]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Subtraction linearity of `multiLocalItoIntegral` up to `P`-indistinguishability. -/
theorem multiLocalItoIntegral_sub_indist
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H K : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hK : ∀ i, LocallyBrownianIntegrable ℱ P (K i)) :
    multiLocalItoIntegral hB (fun i s ω ↦ H i s ω - K i s ω) ≡ᵐ[P]
      fun t ω ↦ multiLocalItoIntegral hB H t ω - multiLocalItoIntegral hB K t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_sub_indist (hc i) (hH i) (hK i)]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

private lemma deriv_sq_eq (x : ℝ) : deriv (fun u : ℝ ↦ u ^ 2) x = 2 * x := by
  simp

private lemma deriv_deriv_sq_eq (x : ℝ) :
    deriv (deriv (fun u : ℝ ↦ u ^ 2)) x = 2 := by
  have heq : deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u := funext deriv_sq_eq
  rw [heq]; simp

private lemma contDiff_sq : ContDiff ℝ 2 (fun u : ℝ ↦ u ^ 2) := contDiff_id.pow 2

/-- **Multi-Brownian Itô squaring identity**: for a continuous adapted multi-Brownian Itô process
`U` on `[0, T]`, `U_t² - U_0² = ∑_i ∫_0^t 2 U_s⁻ σ_i,s dB_i,s + ∫_0^t (2 U_s b_s + ∑_i σ_i,s²) ds`.
-/
theorem multi_ito_sq
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B σ : ι → ℝ≥0 → Ω → ℝ} {U b : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {T : ℝ≥0} (hU_ad : Adapted ℱ U) (hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hU : ∀ᵐ ω ∂P, ∀ t ≤ T,
      U t ω = U 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, U t ω ^ 2 - U 0 ω ^ 2 =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ 2 * predictableLeftSample U s ω' * σ i s ω') t ω +
      ∫ s in Iic t, (2 * U s ω * b s ω + ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  let M (i : ι) : ℝ≥0 → Ω → ℝ := (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i)
  let A (t : ℝ≥0) (ω : Ω) : ℝ := U t ω - multiLocalItoIntegral hB σ t ω
  have hM_pred (i : ι) : IsStronglyPredictable ℱ (M i) :=
    (hB.coord_isFilteredPreBrownianReal i).isStronglyPredictable_localItoIntegral (σ i)
  have hM_cont (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦ M i t ω) :=
    (hB.coord_isFilteredPreBrownianReal i).ae_continuous_localItoIntegral (hc i) (hσ i)
  have hM_zero (i : ι) : M i 0 =ᵐ[P] 0 :=
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_zero_time_ae_eq (hc i) (hσ i)
  have hA_ad : Adapted ℱ A := fun t ↦
    (hU_ad t).sub ((hB.isStronglyPredictable_multiLocalItoIntegral σ).stronglyAdapted t).measurable
  have hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) := by
    filter_upwards [hU_cont, hB.ae_continuous_multiLocalItoIntegral hc hσ] with _ hcU hcM
    exact hcU.sub hcM
  have hAM_ito (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      (A t ω + M i t ω) ^ 2 - (A 0 ω + M i 0 ω) ^ 2 =
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ 2 * predictableLeftSample (fun u ω'' ↦ A u ω'' + M i u ω'') s ω' *
            σ i s ω') t ω +
        ∫ s in Iic t, (2 * (A s ω + M i s ω) * b s ω + (σ i s ω) ^ 2) ∂nnvolume := by
    have hAM_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
        A t ω + M i t ω = (A 0 ω + M i 0 ω) + M i t ω + ∫ s in Iic t, b s ω ∂nnvolume := by
      filter_upwards [hU, hB.multiLocalItoIntegral_zero_time_ae_eq hc hσ, hM_zero i]
        with ω hUω hI0 hMi0 t ht
      have h0 : A 0 ω = U 0 ω := by
        dsimp only [A]; rw [show multiLocalItoIntegral hB σ 0 ω = 0 from hI0, sub_zero]
      have hAt : A t ω = U 0 ω + ∫ s in Iic t, b s ω ∂nnvolume := by
        dsimp only [A]; rw [hUω t ht]; ring
      rw [hAt, h0, show M i 0 ω = 0 from hMi0]; ring
    have h1 := (hB.coord_isFilteredPreBrownianReal i).ito_formula_contDiff (hc i) contDiff_sq
      (X := fun u ω ↦ A u ω + M i u ω)
      (fun t ↦ (hA_ad t).add ((hM_pred i).stronglyAdapted t).measurable)
      (by filter_upwards [hA_cont, hM_cont i] with _ h1 h2; exact h1.add h2)
      (hσ i) hb hAM_eq
    filter_upwards [h1] with ω hω t ht
    simpa only [deriv_sq_eq, deriv_deriv_sq_eq,
      one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using hω t ht
  have hprod_ij (i j : ι) (hij : i ≠ j) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      M i t ω * M j t ω =
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ M j s ω' * σ i s ω') t ω +
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ M i s ω' * σ j s ω') t ω := by
    have hF : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 * p.2) := contDiff_fst.mul contDiff_snd
    have hM_sde (k : ι) : ∀ᵐ ω ∂P, ∀ t ≤ T,
        M k t ω = M k 0 ω + (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (σ k) t ω +
          ∫ s in Iic t, (0 : ℝ) ∂nnvolume := by
      filter_upwards [hM_zero k] with ω h0 t _
      rw [show M k 0 ω = 0 from h0, zero_add, integral_zero, add_zero]
    have h2d := hB.ito_formula_contDiff_twoDim_predictable hij (hc i) (hc j) hF
      (hM_pred i) (hM_cont i) (hM_pred j) (hM_cont j) (hσ i) (hσ j)
      (.of_forall fun _ ↦ integrableOn_zero) (.of_forall fun _ ↦ integrableOn_zero)
      (hM_sde i) (hM_sde j)
    have hd1 (y x : ℝ) : deriv (fun u : ℝ ↦ u * y) x = y := by simp
    have hd2 (x y : ℝ) : deriv (fun v : ℝ ↦ x * v) y = x := by simp
    filter_upwards [h2d, hM_zero i, hM_zero j] with ω hω hi0 hj0 t ht
    have ht' := hω t ht
    simp only [hd1, hd2, deriv_const, mul_zero, zero_mul, add_zero, integral_zero,
      show M i 0 ω = 0 from hi0, show M j 0 ω = 0 from hj0, sub_zero] at ht'
    exact ht'
  have hsum_stoch (i : ι) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ 2 * predictableLeftSample (fun u ω'' ↦ A u ω'' + M i u ω'') s ω' *
          σ i s ω') +
      (fun t ω ↦ 2 * ∑ j ∈ Finset.univ.erase i,
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ M j s ω' * σ i s ω') t ω) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ 2 * predictableLeftSample U s ω' * σ i s ω') := by
    let hBi := hB.coord_isFilteredPreBrownianReal i
    have hAM_loc : LocallyBrownianIntegrable ℱ P
        (fun s ω' ↦ 2 * predictableLeftSample (fun u ω'' ↦ A u ω'' + M i u ω'') s ω' *
          σ i s ω') := by
      have h1 := locallyBrownianIntegrable_deriv_comp_mul contDiff_sq
        (X := fun u ω'' ↦ A u ω'' + M i u ω'')
        (fun t ↦ (hA_ad t).add ((hM_pred i).stronglyAdapted t).measurable)
        (by filter_upwards [hA_cont, hM_cont i] with _ h1 h2; exact h1.add h2) (hσ i)
      simpa only [deriv_sq_eq] using h1
    have hMj_loc (j : ι) : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ M j s ω' * σ i s ω') :=
      (hσ i).mul_continuous_predictable (hM_pred j) (hM_cont j)
    obtain ⟨hS_loc, hS_ind⟩ := localItoIntegral_finset_sum_indist hBi (hc i)
      (Finset.univ.erase i) (fun j _ ↦ hMj_loc j)
    have h2S_ind := hBi.localItoIntegral_const_mul_indist (hc i) 2 hS_loc
    have hadd_ind := hBi.localItoIntegral_add_indist (hc i) hAM_loc (hS_loc.const_mul 2)
    have hU_pred : IsStronglyPredictable ℱ
        (fun s ω' ↦ 2 * predictableLeftSample U s ω' * σ i s ω') := by
      have h1 := locallyBrownianIntegrable_deriv_comp_mul contDiff_sq hU_ad hU_cont (hσ i)
      simpa only [deriv_sq_eq] using h1.isStronglyPredictable
    have hcongr := hBi.localItoIntegral_congr_indist (hc i) (hAM_loc.add (hS_loc.const_mul 2))
      hU_pred fun _ ↦ by
        filter_upwards [hA_cont, hU_cont, ae_all_iff.mpr hM_cont] with ω hcA hcU hcM
        refine .of_forall fun s ↦ ?_
        have hAM_c : Continuous (fun u ↦ A u ω + M i u ω) := hcA.add (hcM i)
        simp only [predictableLeftSample_eq_of_continuous (X := fun u ω'' ↦ A u ω'' + M i u ω'')
          hAM_c s, predictableLeftSample_eq_of_continuous hcU s]
        have hsum_M : M i s ω + ∑ j ∈ Finset.univ.erase i, M j s ω =
            multiLocalItoIntegral hB σ s ω := by
          rw [multiLocalItoIntegral_apply]
          exact Finset.add_sum_erase Finset.univ (fun j ↦ M j s ω) (Finset.mem_univ i)
        have hAU : A s ω + M i s ω + ∑ j ∈ Finset.univ.erase i, M j s ω = U s ω := by
          rw [add_assoc, hsum_M]; dsimp only [A]; ring
        rw [← Finset.sum_mul, ← hAU]; ring
    have hadd_eq :
        ((fun s ω' ↦ 2 * predictableLeftSample (fun u ω'' ↦ A u ω'' + M i u ω'') s ω' *
            σ i s ω') +
          fun t ω ↦ 2 * ∑ k ∈ Finset.univ.erase i, M k t ω * σ i t ω) =
        fun t ω ↦ 2 * predictableLeftSample (fun u ω'' ↦ A u ω'' + M i u ω'') t ω *
          σ i t ω + 2 * ∑ k ∈ Finset.univ.erase i, M k t ω * σ i t ω := by
      ext t ω; rfl
    filter_upwards [hS_ind, h2S_ind, hadd_ind, hcongr] with ω h1 h2 h3 h4 t
    have h3' := h3 t
    simp only [Pi.add_apply, hadd_eq] at h3' ⊢
    rw [← h4 t, h3', h2 t, h1 t]
  have hint_prod (t : ℝ≥0) {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Icc 0 t))
      {g : ℝ≥0 → ℝ} (hg : IntegrableOn g (Iic t) nnvolume) :
      IntegrableOn (fun s ↦ f s * g s) (Iic t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine (hg.norm.const_mul C).mono'
      (((hf.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
        hg.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  filter_upwards [hU, hU_cont, hA_cont, hb, hB.multiLocalItoIntegral_zero_time_ae_eq hc hσ,
    ae_all_iff.mpr hM_cont, ae_all_iff.mpr hM_zero, ae_all_iff.mpr hAM_ito,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      (by
        by_cases h : i ≠ j
        · exact (hprod_ij i j h).mono fun _ hω _ ↦ hω
        · exact .of_forall fun _ hne ↦ absurd hne h :
        ∀ᵐ ω ∂P, i ≠ j → ∀ t ≤ T, M i t ω * M j t ω =
          (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ M j s ω' * σ i s ω') t ω +
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω' ↦ M i s ω' * σ j s ω') t ω),
    ae_all_iff.mpr hsum_stoch,
    ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq]
    with ω hUω hcU hcA hbω hI0 hcM hM0 hAMω hprodω hstochω hσsq t ht
  have hbt : IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume := hbω.mono_set (Iic_subset_Iic.mpr ht)
  have hA0 : A 0 ω = U 0 ω := by
    dsimp only [A]; rw [show multiLocalItoIntegral hB σ 0 ω = 0 from hI0, sub_zero]
  have hAt (s : ℝ≥0) (hs : s ≤ t) : A s ω = U 0 ω + ∫ u in Iic s, b u ω ∂nnvolume := by
    dsimp only [A]; rw [hUω s (hs.trans ht)]; ring
  have hAsq : A t ω ^ 2 - A 0 ω ^ 2 = ∫ s in Iic t, 2 * A s ω * b s ω ∂nnvolume := by
    rw [hA0, hAt t le_rfl, sq_sub_sq_eq_integral_of_integral (U 0 ω) hbt]
    exact setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by rw [hAt s hs]
  have hU_decomp : U t ω = A t ω + ∑ i : ι, M i t ω := by
    dsimp only [A, M]; rw [multiLocalItoIntegral_apply]; ring
  have halg : U t ω ^ 2 - U 0 ω ^ 2 =
      (A t ω ^ 2 - A 0 ω ^ 2) +
      ∑ i : ι, (((A t ω + M i t ω) ^ 2 - (A 0 ω + M i 0 ω) ^ 2) - (A t ω ^ 2 - A 0 ω ^ 2)) +
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i t ω * M j t ω := by
    have hM0_sum (i : ι) : M i 0 ω = 0 := hM0 i
    simp_rw [hM0_sum, add_zero, sub_sub_sub_cancel_right]
    rw [hU_decomp, hA0]
    have hsq_sum : (∑ i : ι, M i t ω) ^ 2 =
        (∑ i : ι, M i t ω ^ 2) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i t ω * M j t ω := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq, Finset.add_sum_erase Finset.univ (fun j ↦ M i t ω * M j t ω) (Finset.mem_univ i)]
    have hcross : ∑ i : ι, ((A t ω + M i t ω) ^ 2 - A t ω ^ 2) =
        2 * A t ω * (∑ i : ι, M i t ω) + ∑ i : ι, M i t ω ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcross]; linarith [hsq_sum]
  have hcross_eq : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i t ω * M j t ω =
      ∑ i : ι, 2 * ∑ j ∈ Finset.univ.erase i,
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ M j s ω' * σ i s ω') t ω := by
    have hterm : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i t ω * M j t ω =
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ M j s ω' * σ i s ω') t ω) +
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω' ↦ M i s ω' * σ j s ω') t ω) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact hprodω i j (Finset.mem_erase.mp hj).1.symm t ht
    have hsym : (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω' ↦ M i s ω' * σ j s ω') t ω) =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ M j s ω' * σ i s ω') t ω := by
      let f (i j : ι) : ℝ := (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ M j s ω' * σ i s ω') t ω
      change ∑ i : ι, ∑ j ∈ Finset.univ.erase i, f j i =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, f i j
      have hrew (g : ι → ι → ℝ) : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, g i j =
          ∑ i : ι, ∑ j : ι, if j ≠ i then g i j else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp [Finset.mem_erase]
      rw [hrew (fun i j ↦ f j i), hrew f, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : i = j <;> simp [hij, ne_comm]
    rw [hterm, hsym, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hAM_sub (i : ι) :
      ((A t ω + M i t ω) ^ 2 - (A 0 ω + M i 0 ω) ^ 2) - (A t ω ^ 2 - A 0 ω ^ 2) =
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ 2 * predictableLeftSample (fun u ω'' ↦ A u ω'' + M i u ω'') s ω' *
          σ i s ω') t ω +
      ∫ s in Iic t, (2 * M i s ω * b s ω + (σ i s ω) ^ 2) ∂nnvolume := by
    rw [hAMω i t ht, hAsq]
    have hI_AM : IntegrableOn (fun s ↦ 2 * (A s ω + M i s ω) * b s ω) (Iic t) nnvolume :=
      hint_prod t (continuous_const.mul (hcA.add (hcM i))).continuousOn hbt
    have hI_A : IntegrableOn (fun s ↦ 2 * A s ω * b s ω) (Iic t) nnvolume :=
      hint_prod t (continuous_const.mul hcA).continuousOn hbt
    have hI_sq : IntegrableOn (fun s ↦ (σ i s ω) ^ 2) (Iic t) nnvolume :=
      (integrableOn_Iic_iff_Ioc t).mpr (hσsq i t)
    have hI_AM_sq : IntegrableOn (fun s ↦ 2 * (A s ω + M i s ω) * b s ω + (σ i s ω) ^ 2)
        (Iic t) nnvolume := hI_AM.add hI_sq
    have hdiff : (∫ s in Iic t, (2 * (A s ω + M i s ω) * b s ω + (σ i s ω) ^ 2) ∂nnvolume) -
        (∫ s in Iic t, 2 * A s ω * b s ω ∂nnvolume) =
        ∫ s in Iic t, (2 * M i s ω * b s ω + (σ i s ω) ^ 2) ∂nnvolume := by
      rw [← integral_sub hI_AM_sq hI_A]
      exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring
    linarith
  rw [halg, hcross_eq]
  simp_rw [hAM_sub, Finset.sum_add_distrib]
  have hstoch_all :
      (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ 2 * predictableLeftSample (fun u ω'' ↦ A u ω'' + M i u ω'') s ω' *
          σ i s ω') t ω) +
      (∑ i : ι, 2 * ∑ j ∈ Finset.univ.erase i,
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ M j s ω' * σ i s ω') t ω) =
      multiLocalItoIntegral hB (fun i s ω' ↦ 2 * predictableLeftSample U s ω' * σ i s ω') t ω := by
    rw [← Finset.sum_add_distrib, multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hstochω i t
  have hdrift_all :
      (A t ω ^ 2 - A 0 ω ^ 2) +
      (∑ i : ι, ∫ s in Iic t, (2 * M i s ω * b s ω + (σ i s ω) ^ 2) ∂nnvolume) =
      ∫ s in Iic t, (2 * U s ω * b s ω + ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
    have hI_M (i : ι) : IntegrableOn (fun s ↦ 2 * M i s ω * b s ω + (σ i s ω) ^ 2)
        (Iic t) nnvolume :=
      (hint_prod t (continuous_const.mul (hcM i)).continuousOn hbt).add
        ((integrableOn_Iic_iff_Ioc t).mpr (hσsq i t))
    have hI_A : IntegrableOn (fun s ↦ 2 * A s ω * b s ω) (Iic t) nnvolume :=
      hint_prod t (continuous_const.mul hcA).continuousOn hbt
    rw [hAsq, ← integral_finsetSum Finset.univ fun i _ ↦ hI_M i,
      ← integral_add hI_A (integrable_finsetSum Finset.univ fun i _ ↦ hI_M i)]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    rw [Finset.sum_add_distrib]
    have hU_s : U s ω = A s ω + ∑ i : ι, M i s ω := by
      dsimp only [A, M]; rw [multiLocalItoIntegral_apply]; ring
    rw [hU_s, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]; ring
  linarith

/-- **Multi-Brownian Itô product rule** for two continuous adapted multi-Brownian Itô processes
`X, Y` on `[0, T]` driven by an independent filtered Brownian family `hB`. -/
theorem multi_ito_product_rule
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B σX σY : ι → ℝ≥0 → Ω → ℝ} {X Y bX bY : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {T : ℝ≥0} (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσX : ∀ i, LocallyBrownianIntegrable ℱ P (σX i))
    (hσY : ∀ i, LocallyBrownianIntegrable ℱ P (σY i))
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σX t ω + ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + multiLocalItoIntegral hB σY t ω + ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω * Y t ω - X 0 ω * Y 0 ω =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ predictableLeftSample X s ω' * σY i s ω' +
          predictableLeftSample Y s ω' * σX i s ω') t ω +
      ∫ s in Iic t, (X s ω * bY s ω + Y s ω * bX s ω +
        ∑ i : ι, σX i s ω * σY i s ω) ∂nnvolume := by
  let Up (t : ℝ≥0) (ω : Ω) : ℝ := X t ω + Y t ω
  let Um (t : ℝ≥0) (ω : Ω) : ℝ := X t ω - Y t ω
  let σp (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := σX i s ω + σY i s ω
  let σm (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := σX i s ω - σY i s ω
  let bp (s : ℝ≥0) (ω : Ω) : ℝ := bX s ω + bY s ω
  let bm (s : ℝ≥0) (ω : Ω) : ℝ := bX s ω - bY s ω
  have hσp (i : ι) : LocallyBrownianIntegrable ℱ P (σp i) := (hσX i).add (hσY i)
  have hσm (i : ι) : LocallyBrownianIntegrable ℱ P (σm i) := (hσX i).sub (hσY i)
  have hUp_ad : Adapted ℱ Up := fun t ↦ (hX_ad t).add (hY_ad t)
  have hUm_ad : Adapted ℱ Um := fun t ↦ (hX_ad t).sub (hY_ad t)
  have hUp_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Up t ω) := by
    filter_upwards [hX_cont, hY_cont] with _ h1 h2; exact h1.add h2
  have hUm_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Um t ω) := by
    filter_upwards [hX_cont, hY_cont] with _ h1 h2; exact h1.sub h2
  have hbp : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bp s ω) (Iic T) nnvolume := by
    filter_upwards [hbX, hbY] with _ h1 h2; exact h1.add h2
  have hbm : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bm s ω) (Iic T) nnvolume := by
    filter_upwards [hbX, hbY] with _ h1 h2; exact h1.sub h2
  have hUp_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Up t ω = Up 0 ω + multiLocalItoIntegral hB σp t ω + ∫ s in Iic t, bp s ω ∂nnvolume := by
    filter_upwards [hX, hY, hbX, hbY, multiLocalItoIntegral_add_indist hB hc hσX hσY]
      with ω hXω hYω hbXω hbYω hadd t ht
    dsimp only [Up, bp]
    rw [hadd t, integral_add (hbXω.mono_set (Iic_subset_Iic.mpr ht))
      (hbYω.mono_set (Iic_subset_Iic.mpr ht)), hXω t ht, hYω t ht]; ring
  have hUm_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Um t ω = Um 0 ω + multiLocalItoIntegral hB σm t ω + ∫ s in Iic t, bm s ω ∂nnvolume := by
    filter_upwards [hX, hY, hbX, hbY, multiLocalItoIntegral_sub_indist hB hc hσX hσY]
      with ω hXω hYω hbXω hbYω hsub t ht
    dsimp only [Um, bm]
    rw [hsub t, integral_sub (hbXω.mono_set (Iic_subset_Iic.mpr ht))
      (hbYω.mono_set (Iic_subset_Iic.mpr ht)), hXω t ht, hYω t ht]; ring
  have hsqp := multi_ito_sq hB hc hUp_ad hUp_cont hσp hbp hUp_sde
  have hsqm := multi_ito_sq hB hc hUm_ad hUm_cont hσm hbm hUm_sde
  have hHp_loc (i : ι) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ 2 * predictableLeftSample Up s ω' * σp i s ω') := by
    simpa only [deriv_sq_eq] using
      locallyBrownianIntegrable_deriv_comp_mul contDiff_sq hUp_ad hUp_cont (hσp i)
  have hHm_loc (i : ι) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ 2 * predictableLeftSample Um s ω' * σm i s ω') := by
    simpa only [deriv_sq_eq] using
      locallyBrownianIntegrable_deriv_comp_mul contDiff_sq hUm_ad hUm_cont (hσm i)
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hpredY := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
  have hH_target_pred (i : ι) : IsStronglyPredictable ℱ
      (fun s ω' ↦ predictableLeftSample X s ω' * σY i s ω' +
        predictableLeftSample Y s ω' * σX i s ω') :=
    (hpredX.mul (hσY i).isStronglyPredictable).add (hpredY.mul (hσX i).isStronglyPredictable)
  have hstoch_pol (i : ι) :
      (fun t ω ↦ (1 / 4 : ℝ) *
        ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ 2 * predictableLeftSample Up s ω' * σp i s ω') t ω -
         (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ 2 * predictableLeftSample Um s ω' * σm i s ω') t ω)) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ predictableLeftSample X s ω' * σY i s ω' +
          predictableLeftSample Y s ω' * σX i s ω') := by
    let hBi := hB.coord_isFilteredPreBrownianReal i
    have hsub := hBi.localItoIntegral_sub_indist (hc i) (hHp_loc i) (hHm_loc i)
    have hcm := hBi.localItoIntegral_const_mul_indist (hc i) (1 / 4 : ℝ)
      ((hHp_loc i).sub (hHm_loc i))
    have hcongr := hBi.localItoIntegral_congr_indist (hc i)
      (((hHp_loc i).sub (hHm_loc i)).const_mul (1 / 4 : ℝ)) (hH_target_pred i) fun _ ↦ by
        filter_upwards [hX_cont, hY_cont] with ω hcX hcY
        refine .of_forall fun s ↦ ?_
        simp only [Pi.sub_apply,
          predictableLeftSample_eq_of_continuous (X := Up) (hcX.add hcY) s,
          predictableLeftSample_eq_of_continuous (X := Um) (hcX.sub hcY) s,
          predictableLeftSample_eq_of_continuous hcX s,
          predictableLeftSample_eq_of_continuous hcY s]
        dsimp only [Up, Um, σp, σm]; ring
    filter_upwards [hsub, hcm, hcongr] with ω h1 h2 h3 t
    have h1t := h1 t; dsimp only [Pi.sub_apply] at h1t
    rw [← h3 t, h2 t, h1t]
  have hint_prod (t : ℝ≥0) {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Icc 0 t))
      {g : ℝ≥0 → ℝ} (hg : IntegrableOn g (Iic t) nnvolume) :
      IntegrableOn (fun s ↦ f s * g s) (Iic t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine (hg.norm.const_mul C).mono'
      (((hf.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
        hg.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  filter_upwards [hsqp, hsqm, hUp_cont, hUm_cont, hbp, hbm,
    ae_all_iff.mpr fun i ↦ (hσp i).ae_integrableOn_sq,
    ae_all_iff.mpr fun i ↦ (hσm i).ae_integrableOn_sq,
    ae_all_iff.mpr hstoch_pol] with ω hp hm hcUp hcUm hbpω hbmω hσpsq hσmsq hpol t ht
  have h1 := hp t ht
  have h2 := hm t ht
  have hIp : IntegrableOn (fun s ↦ 2 * Up s ω * bp s ω + ∑ i : ι, (σp i s ω) ^ 2)
      (Iic t) nnvolume :=
    (hint_prod t (continuous_const.mul hcUp).continuousOn
      (hbpω.mono_set (Iic_subset_Iic.mpr ht))).add
      (integrable_finsetSum Finset.univ fun i _ ↦ (integrableOn_Iic_iff_Ioc t).mpr (hσpsq i t))
  have hIm : IntegrableOn (fun s ↦ 2 * Um s ω * bm s ω + ∑ i : ι, (σm i s ω) ^ 2)
      (Iic t) nnvolume :=
    (hint_prod t (continuous_const.mul hcUm).continuousOn
      (hbmω.mono_set (Iic_subset_Iic.mpr ht))).add
      (integrable_finsetSum Finset.univ fun i _ ↦ (integrableOn_Iic_iff_Ioc t).mpr (hσmsq i t))
  have hstoch_eq : (1 / 4 : ℝ) *
      (multiLocalItoIntegral hB (fun i s ω' ↦ 2 * predictableLeftSample Up s ω' * σp i s ω') t ω -
       multiLocalItoIntegral hB (fun i s ω' ↦ 2 * predictableLeftSample Um s ω' * σm i s ω') t ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ predictableLeftSample X s ω' * σY i s ω' +
          predictableLeftSample Y s ω' * σX i s ω') t ω := by
    simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hpol i t
  have hdrift_eq : (1 / 4 : ℝ) *
      ((∫ s in Iic t, (2 * Up s ω * bp s ω + ∑ i : ι, (σp i s ω) ^ 2) ∂nnvolume) -
       (∫ s in Iic t, (2 * Um s ω * bm s ω + ∑ i : ι, (σm i s ω) ^ 2) ∂nnvolume)) =
      ∫ s in Iic t, (X s ω * bY s ω + Y s ω * bX s ω + ∑ i : ι, σX i s ω * σY i s ω)
        ∂nnvolume := by
    rw [← integral_sub hIp hIm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    dsimp only [Up, Um, bp, bm, σp, σm]
    have hsum : (∑ i : ι, (σX i s ω + σY i s ω) ^ 2) - (∑ i : ι, (σX i s ω - σY i s ω) ^ 2) =
        4 * ∑ i : ι, σX i s ω * σY i s ω := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hxy : X t ω * Y t ω - X 0 ω * Y 0 ω =
      (1 / 4 : ℝ) * ((Up t ω ^ 2 - Up 0 ω ^ 2) - (Um t ω ^ 2 - Um 0 ω ^ 2)) := by
    dsimp only [Up, Um]; ring
  rw [hxy, h1, h2]
  linarith

end MultiBrownianProductRule

end Papers.arxiv_2604_14924
