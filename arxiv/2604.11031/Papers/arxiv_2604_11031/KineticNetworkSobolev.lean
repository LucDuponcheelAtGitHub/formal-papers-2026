module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkDefs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kinetic Transport Networks: Sobolev Domains and Unbounded Differential Operators

This module formalizes the absolutely continuous / Sobolev domains and unbounded differential
operators for infinite kinetic transport networks under standard Lean axioms for
`Papers/arxiv_2604_11031`:

1. **Product-slice integration and uniqueness**:
   `restrict_eq_restrict_Ioo_of_subset_Icc`, `ae_slice_eq_of_ae_prod`,
   `ae_velocity_integrable_slice`, `aestronglyMeasurable_volterra`, and slice-integral
   uniqueness lemmas.
2. **Edge Sobolev domain $D(\tilde{A}_{\mathsf{e}})$**:
   `IsEdgeACRep`, `isEdgeACRep_unique`, `EdgeACDomain`, `edgeTraceZero`, `edgeDeriv`,
   `edgeTraceEnd`, `edgeMultiplierCLM`, and `edgeTransportOp` ($\tilde{A}_{\mathsf{e}}$).
3. **History Sobolev domain $D(\tilde{A}_\theta)$ and continuous representation**:
   `IsHistoryACRep`, `isHistoryACRep_unique`, `HistoryACDomain`, `historyTraceZero`,
   `historyDeriv`, `historyShiftOp` ($\tilde{A}_\theta$), and the canonical continuous $V$-valued
   path `historyContinuousRep` with norm bound and continuity on `ℝ`.

## Main declarations

* `Papers.arxiv_2604_11031.IsEdgeACRep`, `Papers.arxiv_2604_11031.isEdgeACRep_unique`,
  `Papers.arxiv_2604_11031.EdgeACDomain`, `Papers.arxiv_2604_11031.edgeTraceZero`,
  `Papers.arxiv_2604_11031.edgeDeriv`, `Papers.arxiv_2604_11031.edgeTraceEnd`,
  `Papers.arxiv_2604_11031.edgeTransportOp`
* `Papers.arxiv_2604_11031.IsHistoryACRep`, `Papers.arxiv_2604_11031.isHistoryACRep_unique`,
  `Papers.arxiv_2604_11031.HistoryACDomain`, `Papers.arxiv_2604_11031.historyTraceZero`,
  `Papers.arxiv_2604_11031.historyDeriv`, `Papers.arxiv_2604_11031.historyShiftOp`,
  `Papers.arxiv_2604_11031.historyContinuousRep`,
  `Papers.arxiv_2604_11031.continuous_historyContinuousRep`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (lines 940–1035):
  maximal transport and delay operators $\tilde{A}_{\mathsf{e}}$, $\tilde{A}_\theta$, traces
  $\delta_0^{X^{\mathsf{e}}}$, $\delta_0^{X^o}$, and endpoint traces on $W^{1,1}$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11031

/-! ### 1. Product-Slice Integrals and Volterra Measurability -/

/-- Restriction of Lebesgue measure to `S ⊆ [a, b]` coincides with restricting `Ioo a b`. -/
theorem restrict_eq_restrict_Ioo_of_subset_Icc {a b : ℝ} {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc a b) :
    volume.restrict S = (volume.restrict (Set.Ioo a b)).restrict S := by
  rw [Measure.restrict_restrict hS_meas]
  refine Measure.restrict_congr_set ?_
  have hnull : volume ({a} ∪ {b} : Set ℝ) = 0 :=
    measure_union_null (measure_singleton a) (measure_singleton b)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hx
  exact ⟨fun hs ↦ ⟨hs, lt_of_le_of_ne (hS_sub hs).1 (Ne.symm hx.1),
    lt_of_le_of_ne (hS_sub hs).2 hx.2⟩, fun hs ↦ hs.1⟩

private lemma eq_zero_and_ae_eq_zero_of_intervalIntegral_ae_eq_zero {b : ℝ} (c : ℝ) (hb : b ≠ 0)
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 b)
    (hae : ∀ᵐ x ∂(volume.restrict (uIoo 0 b)), c + ∫ y in (0 : ℝ)..x, h y = 0) :
    c = 0 ∧ ∀ᵐ x ∂(volume.restrict (uIoo 0 b)), h x = 0 := by
  let g : ℝ → ℝ := (uIoc 0 b).indicator h
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_uIoc).mpr (intervalIntegrable_iff.mp hh)
  let F : ℝ → ℝ := fun x ↦ c + ∫ y in (0 : ℝ)..x, g y
  have hF_cont : Continuous F := continuous_const.add (hg_int.continuous_primitive 0)
  have hF_eq : ∀ x ∈ uIoo 0 b, F x = c + ∫ y in (0 : ℝ)..x, h y := fun x hx ↦ by
    dsimp only [F]; congr 1
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦
      indicator_of_mem (uIoc_subset_uIoc_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc_left (uIoo_subset_uIcc_self hx)) hy) h)
  have hU_open : IsOpen (uIoo 0 b ∩ {x : ℝ | F x ≠ 0}) :=
    isOpen_Ioo.inter (isOpen_ne_fun hF_cont continuous_const)
  have hU_null : volume (uIoo 0 b ∩ {x : ℝ | F x ≠ 0}) = 0 := by
    have haeF : ∀ᵐ x ∂(volume.restrict (uIoo 0 b)), F x = 0 := by
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, hae] with x hx h0
      rw [hF_eq x hx, h0]
    rw [ae_iff, Measure.restrict_apply
      (isOpen_ne_fun hF_cont continuous_const).measurableSet, Set.inter_comm] at haeF
    exact haeF
  have hU_empty : uIoo 0 b ∩ {x : ℝ | F x ≠ 0} = ∅ :=
    (IsOpen.measure_eq_zero_iff (μ := volume) hU_open).mp hU_null
  have hF_zero_on : ∀ x ∈ uIoo 0 b, F x = 0 := fun x hx ↦ by
    by_contra hne; exact Set.eq_empty_iff_forall_notMem.mp hU_empty x ⟨hx, hne⟩
  have h0_cl : (0 : ℝ) ∈ closure (uIoo 0 b) := by
    rcases hb.lt_or_gt with hneg | hpos
    · rw [uIoo_of_gt hneg, closure_Ioo hneg.ne]; exact ⟨hneg.le, le_rfl⟩
    · rw [uIoo_of_lt hpos, closure_Ioo hpos.ne]; exact ⟨le_rfl, hpos.le⟩
  have hc0 : c = 0 := by
    have : (𝓝[uIoo 0 b] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_cl
    have hF0 : F 0 = 0 := tendsto_nhds_unique
      (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun x hx ↦ (hF_zero_on x hx).symm))
    simpa [F] using hF0
  refine ⟨hc0, (ae_restrict_iff' isOpen_Ioo.measurableSet).mpr ?_⟩
  have h_int_zero : ∀ x ∈ uIoo 0 b, (∫ y in (0 : ℝ)..x, h y) = 0 := fun x hx ↦ by
    have := hF_zero_on x hx; rw [hF_eq x hx, hc0, zero_add] at this; exact this
  filter_upwards [hh.ae_hasDerivAt_integral] with x hx hx_mem
  exact (hx (uIoo_subset_uIcc_self hx_mem) 0 left_mem_uIcc).unique
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_mem) h_int_zero))

/-- Fiberwise slice integral equality from product-measure a.e. equality. -/
theorem ae_slice_eq_of_ae_prod {a b vmin vmax : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (h : u₁ =ᵐ[(volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)] u₂) :
    ∀ᵐ v ∂(velocityMeasure vmin vmax), ∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Icc a b →
      ∫ y in S, u₁ (y, v) = ∫ y in S, u₂ (y, v) := by
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h)]
    with v hv S hS_meas hS_sub
  rw [restrict_eq_restrict_Ioo_of_subset_Icc hS_meas hS_sub]
  exact integral_congr_ae (ae_restrict_of_ae hv)

private lemma integrable_slice_prod {a b vmin vmax : ℝ}
    (u : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax))))
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc a b) :
    Integrable u ((volume.restrict S).prod (velocityMeasure vmin vmax)) := by
  rw [restrict_eq_restrict_Ioo_of_subset_Icc hS_meas hS_sub]
  exact (L1.integrable_coeFn u).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

private lemma memLp_sliceIntegral {a b vmin vmax : ℝ}
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc a b)
    (u : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))) :
    MemLp (fun v ↦ ∫ y in S, u (y, v)) 1 (velocityMeasure vmin vmax) :=
  memLp_one_iff_integrable.mpr (integrable_slice_prod u hS_meas hS_sub).integral_prod_right

/-- Linear map computing fiberwise slice integrals `v ↦ ∫ y in S, u (y, v)` into
`VelocitySpace`. -/
noncomputable def sliceIntegralVelocityLM {a b vmin vmax : ℝ}
    (S : Set ℝ) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc a b) :
    ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax))) →ₗ[ℝ]
      VelocitySpace vmin vmax where
  toFun u := (memLp_sliceIntegral hS_meas hS_sub u).toLp (fun v ↦ ∫ y in S, u (y, v))
  map_add' u₁ u₂ := Lp.ext_iff.mpr <| by
    filter_upwards [(memLp_sliceIntegral hS_meas hS_sub (u₁ + u₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_sliceIntegral hS_meas hS_sub u₁).toLp _)
        ((memLp_sliceIntegral hS_meas hS_sub u₂).toLp _),
      (memLp_sliceIntegral hS_meas hS_sub u₁).coeFn_toLp,
      (memLp_sliceIntegral hS_meas hS_sub u₂).coeFn_toLp,
      ae_slice_eq_of_ae_prod (Lp.coeFn_add u₁ u₂),
      (integrable_slice_prod u₁ hS_meas hS_sub).prod_left_ae,
      (integrable_slice_prod u₂ hS_meas hS_sub).prod_left_ae]
      with v h12 hadd h1 h2 hsl hi1 hi2
    rw [h12, hadd, Pi.add_apply, h1, h2, hsl S hS_meas hS_sub]
    exact integral_add hi1 hi2
  map_smul' c u := Lp.ext_iff.mpr <| by
    simp only [RingHom.id_apply]
    filter_upwards [(memLp_sliceIntegral hS_meas hS_sub (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_sliceIntegral hS_meas hS_sub u).toLp _),
      (memLp_sliceIntegral hS_meas hS_sub u).coeFn_toLp,
      ae_slice_eq_of_ae_prod (Lp.coeFn_smul c u)]
      with v hcu hsm hu hsl
    rw [hcu, hsm, Pi.smul_apply, hu, hsl S hS_meas hS_sub]
    simp [Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Almost-everywhere evaluation of `sliceIntegralVelocityLM`. -/
theorem sliceIntegralVelocityLM_coeFn {a b vmin vmax : ℝ}
    (S : Set ℝ) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc a b)
    (u : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))) :
    (sliceIntegralVelocityLM S hS_meas hS_sub u : ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ ∫ y in S, u (y, v) :=
  (memLp_sliceIntegral hS_meas hS_sub u).coeFn_toLp

/-- Set-wise `L¹` norm bound on `sliceIntegralVelocityLM`. -/
theorem norm_sliceIntegralVelocityLM_le {a b vmin vmax : ℝ}
    (S : Set ℝ) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc a b)
    (u : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))) :
    ‖sliceIntegralVelocityLM S hS_meas hS_sub u‖ ≤
      (∫⁻ p in S ×ˢ Set.univ, ‖u p‖ₑ ∂((volume.restrict (Set.Ioo a b)).prod
        (velocityMeasure vmin vmax))).toReal := by
  let μx := volume.restrict (Set.Ioo a b)
  let μv := velocityMeasure vmin vmax
  have h_eq_meas := restrict_eq_restrict_Ioo_of_subset_Icc hS_meas hS_sub
  have hu_int := integrable_slice_prod u hS_meas hS_sub
  let w := sliceIntegralVelocityLM S hS_meas hS_sub u
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w)]
  have hle : (∫⁻ v, ‖w v‖ₑ ∂μv) ≤ ∫⁻ p in S ×ˢ Set.univ, ‖u p‖ₑ ∂(μx.prod μv) := by
    have hae := sliceIntegralVelocityLM_coeFn S hS_meas hS_sub u
    calc ∫⁻ v, ‖w v‖ₑ ∂μv
        = ∫⁻ v, ‖∫ y in S, u (y, v)‖ₑ ∂μv :=
          lintegral_congr_ae (hae.mono fun _ hv ↦ congrArg (‖·‖ₑ) hv)
      _ ≤ ∫⁻ v, ∫⁻ y in S, ‖u (y, v)‖ₑ ∂volume ∂μv :=
          lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ p, ‖u p‖ₑ ∂((volume.restrict S).prod μv) :=
          (lintegral_prod_symm _ hu_int.aestronglyMeasurable.eNorm).symm
      _ = ∫⁻ p in S ×ˢ Set.univ, ‖u p‖ₑ ∂(μx.prod μv) := by
          rw [h_eq_meas, Measure.restrict_prod_eq_prod_univ]
  have hfin : (∫⁻ p in S ×ˢ Set.univ, ‖u p‖ₑ ∂(μx.prod μv)) < ⊤ :=
    (setLIntegral_le_lintegral _ _).trans_lt
      (by rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
          exact Lp.eLpNorm_lt_top u)
  exact ENNReal.toReal_mono hfin.ne hle

/-- Global `L¹` norm contraction of `sliceIntegralVelocityLM`. -/
theorem norm_sliceIntegralVelocityLM_le_norm {a b vmin vmax : ℝ}
    (S : Set ℝ) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc a b)
    (u : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))) :
    ‖sliceIntegralVelocityLM S hS_meas hS_sub u‖ ≤ ‖u‖ := by
  refine (norm_sliceIntegralVelocityLM_le S hS_meas hS_sub u).trans ?_
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
  exact ENNReal.toReal_mono
    (by rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
        exact Lp.eLpNorm_ne_top u)
    (setLIntegral_le_lintegral _ _)

/-- Pullback of a velocity-measure a.e. property to `edgeMeasure`. -/
theorem ae_edge_of_ae_velocity {lj vmin vmax : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ v ∂(velocityMeasure vmin vmax), P v) :
    ∀ᵐ p ∂(edgeMeasure lj vmin vmax), P p.2 :=
  MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hP

/-- Pullback of a velocity-measure a.e. property to `historyMeasure`. -/
theorem ae_history_of_ae_velocity {rj vmin vmax : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ v ∂(velocityMeasure vmin vmax), P v) :
    ∀ᵐ p ∂(historyMeasure rj vmin vmax), P p.2 :=
  MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hP

/-- For velocity-a.e. `v`, every `u ∈ L¹((a, b) × [vmin, vmax])` is integrable on `Ioc a b`. -/
theorem ae_velocity_integrable_slice {a b vmin vmax : ℝ}
    (u : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))) :
    ∀ᵐ v ∂(velocityMeasure vmin vmax), IntegrableOn (fun y ↦ u (y, v)) (Set.Ioc a b) volume := by
  filter_upwards [(L1.integrable_coeFn u).prod_left_ae] with v hv
  have heq : volume.restrict (Set.Ioc a b) = volume.restrict (Set.Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rwa [IntegrableOn, heq]

/-- Volterra integral measurability on `(volume.restrict (Ioo a b)).prod (velocityMeasure ...)`. -/
theorem aestronglyMeasurable_volterra {a b vmin vmax : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : AEStronglyMeasurable u
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hE_sub : ∀ x ∈ Set.Ioo a b, {y : ℝ | (x, y) ∈ E} ⊆ Set.Icc a b) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ y in {y : ℝ | (p.1, y) ∈ E}, u (y, p.2))
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)) := by
  let μx := volume.restrict (Set.Ioo a b)
  let μv := velocityMeasure vmin vmax
  let umk : ℝ × ℝ → ℝ := hu.mk u
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    ({q' : (ℝ × ℝ) × ℝ | (q'.1.1, q'.2) ∈ E}).indicator (fun q' ↦ umk (q'.2, q'.1.2)) q
  have hG_sm : StronglyMeasurable G :=
    (hu.stronglyMeasurable_mk.comp_measurable
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator
      (hE.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have h_int_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ y, G (p, y) ∂μx) :=
    hG_sm.integral_prod_right'
  refine h_int_sm.aestronglyMeasurable.congr ?_
  have hae_v : ∀ᵐ v ∂μv, (fun y ↦ u (y, v)) =ᵐ[μx] (fun y ↦ umk (y, v)) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hu.ae_eq_mk)
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_v,
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hpv hp1
  let S : Set ℝ := {y : ℝ | (p.1, y) ∈ E}
  have hS_meas : MeasurableSet S := hE.preimage (measurable_const.prodMk measurable_id)
  have hS_sub : S ⊆ Set.Icc a b := hE_sub p.1 hp1
  calc ∫ y, G (p, y) ∂μx
      = ∫ y in S, umk (y, p.2) ∂μx := by
        have h1 : (fun y ↦ G (p, y)) = S.indicator (fun y ↦ umk (y, p.2)) := by
          ext y; simp [G, S, Set.indicator]
        rw [h1, integral_indicator hS_meas]
    _ = ∫ y in S, u (y, p.2) ∂μx := integral_congr_ae (ae_restrict_of_ae hpv.symm)
    _ = ∫ y in S, u (y, p.2) ∂volume := by
        rw [restrict_eq_restrict_Ioo_of_subset_Icc hS_meas hS_sub]

private lemma lp_eq_of_ae_ae_eq {a b vmin vmax : ℝ}
    {u₁ u₂ : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))}
    (h : ∀ᵐ v ∂(velocityMeasure vmin vmax), ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)),
      u₁ (x, v) = u₂ (x, v)) : u₁ = u₂ := by
  let μx := volume.restrict (Set.Ioo a b)
  let μv := velocityMeasure vmin vmax
  let δ := u₁ - u₂
  rw [← sub_eq_zero]
  change δ = 0
  rw [← norm_eq_zero, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable δ)]
  have hm := ((Lp.aestronglyMeasurable u₁).sub (Lp.aestronglyMeasurable u₂)).eNorm
  have h0 : ∫⁻ p, ‖δ p‖ₑ ∂(μx.prod μv) = 0 :=
    (lintegral_congr_ae ((Lp.coeFn_sub u₁ u₂).mono fun _ hp ↦ congrArg (‖·‖ₑ) hp)).trans <|
      (lintegral_prod_symm _ hm).trans <|
        (lintegral_eq_zero_iff' hm.lintegral_prod_left').mpr
          (h.mono fun _ hv ↦ (lintegral_congr_ae (hv.mono fun _ hx ↦ by simp [hx])).trans
            lintegral_zero)
  change (∫⁻ p, ‖δ p‖ₑ ∂(μx.prod μv)).toReal = 0
  rw [h0, ENNReal.toReal_zero]

/-! ### 2. Edge Sobolev Domain $D(\tilde{A}_{\mathsf{e}})$, Traces, and `edgeTransportOp` -/

/-- Predicate that `(g₀, df)` is the zero-trace and spatial weak derivative of `f` on
`EdgeSpace`. -/
@[expose] def IsEdgeACRep {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (f : EdgeSpace J l vmin vmax) (g₀ : JunctionSpace J vmin vmax)
    (df : EdgeSpace J l vmin vmax) : Prop :=
  ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
    f j p = g₀ j p.2 + ∫ y in Set.Ioc 0 p.1, df j (y, p.2)

/-- Zero belongs to `IsEdgeACRep`. -/
theorem IsEdgeACRep.zero {J : Type*} {l : J → ℝ} {vmin vmax : ℝ} :
    IsEdgeACRep (0 : EdgeSpace J l vmin vmax) 0 0 := fun j ↦ by
  filter_upwards [Lp.coeFn_zero ℝ 1 (edgeMeasure (l j) vmin vmax),
    ae_edge_of_ae_velocity (lj := l j) (Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax)),
    ae_edge_of_ae_velocity (lj := l j)
      (ae_slice_eq_of_ae_prod (Lp.coeFn_zero ℝ 1 (edgeMeasure (l j) vmin vmax))),
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp0 hg0 hdf0 hp1
  have hpf : (0 : EdgeSpace J l vmin vmax) j p = 0 := by
    change ((0 : ↥(MeasureTheory.Lp ℝ 1 (edgeMeasure (l j) vmin vmax))) : ℝ × ℝ → ℝ) p = 0
    exact hp0
  have hpg : (0 : JunctionSpace J vmin vmax) j p.2 = 0 := by
    change ((0 : VelocitySpace vmin vmax) : ℝ → ℝ) p.2 = 0
    exact hg0
  have hpi : (∫ y in Set.Ioc 0 p.1, (0 : EdgeSpace J l vmin vmax) j (y, p.2)) = 0 := by
    have h1 := hdf0 (Set.Ioc 0 p.1) measurableSet_Ioc
      (fun _ hy ↦ ⟨hy.1.le, hy.2.trans hp1.2.le⟩)
    change (∫ y in Set.Ioc 0 p.1, (0 : EdgeSpace J l vmin vmax) j (y, p.2)) =
      ∫ y in Set.Ioc 0 p.1, (0 : ℝ) at h1
    simp only [integral_zero] at h1
    exact h1
  rw [hpf, hpg, hpi, add_zero]

/-- Addition closure of `IsEdgeACRep`. -/
theorem IsEdgeACRep.add {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    {f₁ f₂ : EdgeSpace J l vmin vmax} {g₁ g₂ : JunctionSpace J vmin vmax}
    {df₁ df₂ : EdgeSpace J l vmin vmax}
    (h1 : IsEdgeACRep f₁ g₁ df₁) (h2 : IsEdgeACRep f₂ g₂ df₂) :
    IsEdgeACRep (f₁ + f₂) (g₁ + g₂) (df₁ + df₂) := fun j ↦ by
  filter_upwards [Lp.coeFn_add (f₁ j) (f₂ j),
    ae_edge_of_ae_velocity (lj := l j) (Lp.coeFn_add (g₁ j) (g₂ j)),
    ae_edge_of_ae_velocity (lj := l j) (ae_slice_eq_of_ae_prod (Lp.coeFn_add (df₁ j) (df₂ j))),
    ae_edge_of_ae_velocity (lj := l j) (ae_velocity_integrable_slice (df₁ j)),
    ae_edge_of_ae_velocity (lj := l j) (ae_velocity_integrable_slice (df₂ j)),
    h1 j, h2 j, MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hpf hpg hpdf hi1 hi2 hp1 hp2 hpin
  change (f₁ j + f₂ j : ↥(MeasureTheory.Lp ℝ 1 (edgeMeasure (l j) vmin vmax))) p =
    (g₁ j + g₂ j) p.2 + ∫ y in Set.Ioc 0 p.1, (df₁ j + df₂ j) (y, p.2)
  rw [hpf, hpg,
    hpdf (Set.Ioc 0 p.1) measurableSet_Ioc (fun _ hy ↦ ⟨hy.1.le, hy.2.trans hpin.2.le⟩)]
  simp only [Pi.add_apply]
  rw [integral_add (hi1.mono_set (Ioc_subset_Ioc_right hpin.2.le))
    (hi2.mono_set (Ioc_subset_Ioc_right hpin.2.le)), hp1, hp2]
  ring

/-- Scalar-multiplication closure of `IsEdgeACRep`. -/
theorem IsEdgeACRep.smul {J : Type*} {l : J → ℝ} {vmin vmax : ℝ} (c : ℝ)
    {f : EdgeSpace J l vmin vmax} {g₀ : JunctionSpace J vmin vmax}
    {df : EdgeSpace J l vmin vmax} (hf : IsEdgeACRep f g₀ df) :
    IsEdgeACRep (c • f) (c • g₀) (c • df) := fun j ↦ by
  filter_upwards [Lp.coeFn_smul c (f j),
    ae_edge_of_ae_velocity (lj := l j) (Lp.coeFn_smul c (g₀ j)),
    ae_edge_of_ae_velocity (lj := l j) (ae_slice_eq_of_ae_prod (Lp.coeFn_smul c (df j))),
    hf j, MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hpf hpg hpdf hp1 hpin
  change (c • f j : ↥(MeasureTheory.Lp ℝ 1 (edgeMeasure (l j) vmin vmax))) p =
    (c • g₀ j) p.2 + ∫ y in Set.Ioc 0 p.1, (c • df j) (y, p.2)
  rw [hpf, hpg,
    hpdf (Set.Ioc 0 p.1) measurableSet_Ioc (fun _ hy ↦ ⟨hy.1.le, hy.2.trans hpin.2.le⟩)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hp1]
  ring

/-- **Uniqueness of edge zero-trace and spatial derivative** when `0 < l j` for all `j`. -/
theorem isEdgeACRep_unique {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) {f : EdgeSpace J l vmin vmax}
    {g₀ g₀' : JunctionSpace J vmin vmax} {df df' : EdgeSpace J l vmin vmax}
    (h1 : IsEdgeACRep f g₀ df) (h2 : IsEdgeACRep f g₀' df') :
    g₀ = g₀' ∧ df = df' := by
  have hj_eq : ∀ j : J, g₀ j = g₀' j ∧ df j = df' j := fun j ↦ by
    let μx := volume.restrict (Set.Ioo 0 (l j))
    let μv := velocityMeasure vmin vmax
    let W : ℝ × ℝ → ℝ := fun p ↦ (g₀ j p.2 - g₀' j p.2) +
      ∫ y in Set.Ioc 0 p.1, (df j (y, p.2) - df' j (y, p.2))
    have hW_meas : AEStronglyMeasurable W (μx.prod μv) :=
      (((Lp.aestronglyMeasurable (g₀ j)).sub (Lp.aestronglyMeasurable (g₀' j))).comp_snd).add <|
        aestronglyMeasurable_volterra
          ((Lp.aestronglyMeasurable (df j)).sub (Lp.aestronglyMeasurable (df' j)))
          ((measurableSet_Ioi.preimage measurable_snd).inter
            (isClosed_le continuous_snd continuous_fst).measurableSet)
          (fun _ hx _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2.le⟩)
    have hW_ae : W =ᵐ[μx.prod μv] 0 := by
      filter_upwards [h1 j, h2 j, ae_edge_of_ae_velocity (ae_velocity_integrable_slice (df j)),
        ae_edge_of_ae_velocity (ae_velocity_integrable_slice (df' j)),
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp1 hp2 hi1 hi2 hpin
      dsimp only [W, Pi.zero_apply]
      rw [integral_sub (hi1.mono_set (Ioc_subset_Ioc_right hpin.2.le))
        (hi2.mono_set (Ioc_subset_Ioc_right hpin.2.le))]
      linarith
    have hlint : ∫⁻ v, (∫⁻ x, ‖W (x, v)‖ₑ ∂μx) ∂μv = 0 := by
      rw [← lintegral_prod_symm _ hW_meas.eNorm]
      exact (lintegral_congr_ae (hW_ae.mono fun _ hp ↦ by simp [hp])).trans lintegral_zero
    have hv_zero : ∀ᵐ v ∂μv, ∀ᵐ x ∂μx, W (x, v) = 0 := by
      filter_upwards [(lintegral_eq_zero_iff' hW_meas.eNorm.lintegral_prod_left').mp hlint,
        hW_meas.prodMk_right] with v hv hw_θ
      exact ((lintegral_eq_zero_iff' hw_θ.eNorm).mp hv).mono fun _ hx ↦ eNorm_eq_zero.mp hx
    have hboth : ∀ᵐ v ∂μv, g₀ j v = g₀' j v ∧ ∀ᵐ x ∂μx, df j (x, v) = df' j (x, v) := by
      filter_upwards [hv_zero, ae_velocity_integrable_slice (df j),
        ae_velocity_integrable_slice (df' j)] with v hv hi1 hi2
      have huIoo : uIoo 0 (l j) = Set.Ioo 0 (l j) := uIoo_of_lt (hl j)
      obtain ⟨hc0, hdf0⟩ := eq_zero_and_ae_eq_zero_of_intervalIntegral_ae_eq_zero
        (g₀ j v - g₀' j v) (hl j).ne'
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hl j).le).mpr (hi1.sub hi2))
        (by rw [huIoo]
            filter_upwards [hv, ae_restrict_mem isOpen_Ioo.measurableSet] with x hx hxin
            rw [intervalIntegral.integral_of_le hxin.1.le]; exact hx)
      rw [huIoo] at hdf0
      exact ⟨sub_eq_zero.mp hc0, hdf0.mono fun _ hx ↦ sub_eq_zero.mp hx⟩
    exact ⟨Lp.ext_iff.mpr (hboth.mono fun _ hb ↦ hb.1),
      lp_eq_of_ae_ae_eq (hboth.mono fun _ hb ↦ hb.2)⟩
  exact ⟨lp.ext (funext fun j ↦ (hj_eq j).1), lp.ext (funext fun j ↦ (hj_eq j).2)⟩

/-- Sobolev / absolutely continuous edge domain $D(\tilde{A}_{\mathsf{e}})$. -/
def EdgeACDomain (J : Type*) (l : J → ℝ) (vmin vmax : ℝ) :
    Submodule ℝ (EdgeSpace J l vmin vmax) where
  carrier := {f | ∃ g₀ df, IsEdgeACRep f g₀ df}
  zero_mem' := ⟨0, 0, IsEdgeACRep.zero⟩
  add_mem' := fun ⟨g₁, df₁, h₁⟩ ⟨g₂, df₂, h₂⟩ ↦ ⟨g₁ + g₂, df₁ + df₂, h₁.add h₂⟩
  smul_mem' := fun c _ ⟨g₀, df, hf⟩ ↦ ⟨c • g₀, c • df, hf.smul c⟩

/-- Zero-trace linear operator $\delta_0^{X^{\mathsf{e}}} : D(\tilde{A}_{\mathsf{e}})
\toₗ[\mathbb{R}] \bm{\ell}(V)$. -/
noncomputable def edgeTraceZero {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) :
    EdgeACDomain J l vmin vmax →ₗ[ℝ] JunctionSpace J vmin vmax where
  toFun f := Classical.choose f.property
  map_add' f₁ f₂ := (isEdgeACRep_unique hl
    (Classical.choose_spec (Classical.choose_spec (f₁ + f₂).property))
    ((Classical.choose_spec (Classical.choose_spec f₁.property)).add
      (Classical.choose_spec (Classical.choose_spec f₂.property)))).1
  map_smul' c f := (isEdgeACRep_unique hl
    (Classical.choose_spec (Classical.choose_spec (c • f).property))
    ((Classical.choose_spec (Classical.choose_spec f.property)).smul c)).1

/-- Weak spatial derivative $\partial_x : D(\tilde{A}_{\mathsf{e}}) \toₗ[\mathbb{R}]
X^{\mathsf{e}}$. -/
noncomputable def edgeDeriv {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) :
    EdgeACDomain J l vmin vmax →ₗ[ℝ] EdgeSpace J l vmin vmax where
  toFun f := Classical.choose (Classical.choose_spec f.property)
  map_add' f₁ f₂ := (isEdgeACRep_unique hl
    (Classical.choose_spec (Classical.choose_spec (f₁ + f₂).property))
    ((Classical.choose_spec (Classical.choose_spec f₁.property)).add
      (Classical.choose_spec (Classical.choose_spec f₂.property)))).2
  map_smul' c f := (isEdgeACRep_unique hl
    (Classical.choose_spec (Classical.choose_spec (c • f).property))
    ((Classical.choose_spec (Classical.choose_spec f.property)).smul c)).2

/-- Canonical AC representation of `f ∈ EdgeACDomain`. -/
theorem isEdgeACRep_edgeTraceZero_edgeDeriv {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) (f : EdgeACDomain J l vmin vmax) :
    IsEdgeACRep (f : EdgeSpace J l vmin vmax) (edgeTraceZero hl f) (edgeDeriv hl f) :=
  Classical.choose_spec (Classical.choose_spec f.property)

/-- Identification of `edgeTraceZero` and `edgeDeriv` from `IsEdgeACRep`. -/
theorem edgeTraceZero_and_edgeDeriv_eq_of_isEdgeACRep {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) {f : EdgeSpace J l vmin vmax}
    {g₀ : JunctionSpace J vmin vmax} {df : EdgeSpace J l vmin vmax} (h : IsEdgeACRep f g₀ df) :
    ∃ hf : f ∈ EdgeACDomain J l vmin vmax,
      edgeTraceZero hl ⟨f, hf⟩ = g₀ ∧ edgeDeriv hl ⟨f, hf⟩ = df :=
  ⟨⟨g₀, df, h⟩, isEdgeACRep_unique hl
    (isEdgeACRep_edgeTraceZero_edgeDeriv hl ⟨f, ⟨g₀, df, h⟩⟩) h⟩

/-- Endpoint trace $(f_j(l_j, \cdot))_{j \in J} : D(\tilde{A}_{\mathsf{e}}) \toₗ[\mathbb{R}]
\bm{\ell}(V)$. -/
noncomputable def edgeTraceEnd {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) :
    EdgeACDomain J l vmin vmax →ₗ[ℝ] JunctionSpace J vmin vmax :=
  let T_int : ∀ j : J,
      ↥(MeasureTheory.Lp ℝ 1 (edgeMeasure (l j) vmin vmax)) →L[ℝ] VelocitySpace vmin vmax :=
    fun j ↦ LinearMap.mkContinuous
      (sliceIntegralVelocityLM (Set.Ioc 0 (l j)) measurableSet_Ioc Ioc_subset_Icc_self) 1
      (fun u ↦ by simpa using norm_sliceIntegralVelocityLM_le_norm _ _ _ u)
  edgeTraceZero hl +
    (diagLpOneCLM T_int 1 zero_le_one
      (fun _ ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _)).toLinearMap.comp (edgeDeriv hl)

/-- Almost-everywhere evaluation of `edgeTraceEnd`. -/
theorem edgeTraceEnd_coeFn {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) (f : EdgeACDomain J l vmin vmax) (j : J) :
    (edgeTraceEnd hl f j : ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ edgeTraceZero hl f j v + ∫ y in Set.Ioc 0 (l j), edgeDeriv hl f j (y, v) := by
  let T_int : ∀ j : J,
      ↥(MeasureTheory.Lp ℝ 1 (edgeMeasure (l j) vmin vmax)) →L[ℝ] VelocitySpace vmin vmax :=
    fun j ↦ LinearMap.mkContinuous
      (sliceIntegralVelocityLM (Set.Ioc 0 (l j)) measurableSet_Ioc Ioc_subset_Icc_self) 1
      (fun u ↦ by simpa using norm_sliceIntegralVelocityLM_le_norm _ _ _ u)
  have hj : edgeTraceEnd hl f j = edgeTraceZero hl f j +
      sliceIntegralVelocityLM (Set.Ioc 0 (l j)) measurableSet_Ioc Ioc_subset_Icc_self
        (edgeDeriv hl f j) := by
    have heq : edgeTraceEnd hl f = edgeTraceZero hl f +
        diagLpOneCLM T_int 1 zero_le_one
          (fun _ ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _) (edgeDeriv hl f) := rfl
    rw [heq]
    have hadd : (edgeTraceZero hl f + diagLpOneCLM T_int 1 zero_le_one
          (fun _ ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _) (edgeDeriv hl f)) j =
        edgeTraceZero hl f j + diagLpOneCLM T_int 1 zero_le_one
          (fun _ ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _) (edgeDeriv hl f) j := rfl
    rw [hadd, diagLpOneCLM_apply]
    rfl
  rw [hj]
  filter_upwards [Lp.coeFn_add (edgeTraceZero hl f j) _,
    sliceIntegralVelocityLM_coeFn (Set.Ioc 0 (l j)) measurableSet_Ioc Ioc_subset_Icc_self
      (edgeDeriv hl f j)] with v hadd hs
  rw [hadd, Pi.add_apply, hs]

/-- Bounded multiplier across `EdgeSpace`. -/
noncomputable def edgeMultiplierCLM {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (m : J → ℝ × ℝ → ℝ)
    (hm_meas : ∀ j : J, AEStronglyMeasurable (m j) (edgeMeasure (l j) vmin vmax))
    (C : ℝ) (hC : 0 ≤ C)
    (hm_bdd : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax), |m j p| ≤ C) :
    EdgeSpace J l vmin vmax →L[ℝ] EdgeSpace J l vmin vmax :=
  diagLpOneCLM (fun j ↦ mulL1CLM (m j) (hm_meas j) C hC (hm_bdd j)) C hC
    (fun _ ↦ norm_mulL1CLM_le _ _ C hC _)

/-- Almost-everywhere evaluation of `edgeMultiplierCLM`. -/
theorem edgeMultiplierCLM_coeFn {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (m : J → ℝ × ℝ → ℝ)
    (hm_meas : ∀ j : J, AEStronglyMeasurable (m j) (edgeMeasure (l j) vmin vmax))
    (C : ℝ) (hC : 0 ≤ C)
    (hm_bdd : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax), |m j p| ≤ C)
    (f : EdgeSpace J l vmin vmax) (j : J) :
    (edgeMultiplierCLM m hm_meas C hC hm_bdd f j : ℝ × ℝ → ℝ) =ᵐ[edgeMeasure (l j) vmin vmax]
      fun p ↦ m j p * f j p := by
  have hdef : edgeMultiplierCLM m hm_meas C hC hm_bdd f j =
      mulL1CLM (m j) (hm_meas j) C hC (hm_bdd j) (f j) := diagLpOneCLM_apply _ C hC _ f j
  rw [hdef]
  exact mulL1CLM_coeFn (m j) (hm_meas j) C hC (hm_bdd j) (f j)

private lemma ae_neg_vel_bdd {lj vmin vmax : ℝ} :
    ∀ᵐ p ∂(edgeMeasure lj vmin vmax), |-p.2| ≤ max |vmin| |vmax| :=
  ae_edge_of_ae_velocity (lj := lj) (P := fun v : ℝ ↦ |-v| ≤ max |vmin| |vmax|)
    ((ae_restrict_mem measurableSet_Icc).mono fun v (hv : v ∈ Set.Icc vmin vmax) ↦ by
      rw [abs_neg, abs_le]
      exact ⟨by linarith [hv.1, le_abs_self (-vmin), abs_neg vmin, le_max_left |vmin| |vmax|],
        by linarith [hv.2, le_abs_self vmax, le_max_right |vmin| |vmax|]⟩)

private lemma ae_neg_q_bdd {J : Type*} {l : J → ℝ} {vmin vmax : ℝ} {q β : J → ℝ × ℝ → ℝ}
    (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (j : J) :
    ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      |-q j p| ≤ max |Classical.choose hcoeff.q_bounded|
        |Classical.choose (Classical.choose_spec hcoeff.q_bounded)| :=
  (Classical.choose_spec (Classical.choose_spec hcoeff.q_bounded) j).mono fun p hp ↦ by
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    rw [abs_neg, abs_le]
    exact ⟨by linarith [hp.1, le_abs_self (-γ₁), abs_neg γ₁, le_max_left |γ₁| |γ₂|],
      by linarith [hp.2, le_abs_self γ₂, le_max_right |γ₁| |γ₂|]⟩

/-- Unbounded edge transport operator
$\tilde{A}_{\mathsf{e}} f := (-v \partial_x f_j - q_j f_j)_{j \in J}$ with domain `EdgeACDomain`. -/
noncomputable def edgeTransportOp {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) {q β : J → ℝ × ℝ → ℝ}
    (hcoeff : KineticCoeffAssumptions l vmin vmax q β) :
    EdgeSpace J l vmin vmax →ₗ.[ℝ] EdgeSpace J l vmin vmax where
  domain := EdgeACDomain J l vmin vmax
  toFun :=
    (edgeMultiplierCLM (l := l) (vmin := vmin) (vmax := vmax)
      (fun _ p ↦ -p.2) (fun _ ↦ continuous_snd.neg.aestronglyMeasurable)
      (max |vmin| |vmax|) (le_max_of_le_left (abs_nonneg vmin))
      (fun _ ↦ ae_neg_vel_bdd)).toLinearMap.comp (edgeDeriv hl) +
    (edgeMultiplierCLM (fun j p ↦ -q j p) (fun j ↦ (hcoeff.q_measurable j).neg)
      (max |Classical.choose hcoeff.q_bounded|
        |Classical.choose (Classical.choose_spec hcoeff.q_bounded)|)
      (le_max_of_le_left (abs_nonneg _)) (ae_neg_q_bdd hcoeff)).toLinearMap.comp
      (Submodule.subtype _)

/-- Domain of `edgeTransportOp` is `EdgeACDomain`. -/
@[simp]
theorem edgeTransportOp_domain {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) {q β : J → ℝ × ℝ → ℝ}
    (hcoeff : KineticCoeffAssumptions l vmin vmax q β) :
    (edgeTransportOp hl hcoeff).domain = EdgeACDomain J l vmin vmax := by rfl

/-- Almost-everywhere evaluation of `edgeTransportOp`. -/
theorem edgeTransportOp_coeFn {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) {q β : J → ℝ × ℝ → ℝ}
    (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (f : EdgeACDomain J l vmin vmax) (j : J) :
    ((edgeTransportOp hl hcoeff) ⟨(f : EdgeSpace J l vmin vmax),
      by rw [edgeTransportOp_domain]; exact f.property⟩ j : ℝ × ℝ → ℝ) =ᵐ[edgeMeasure (l j)
        vmin vmax]
      fun p ↦ -p.2 * edgeDeriv hl f j p - q j p * (f : EdgeSpace J l vmin vmax) j p := by
  let T₁ := edgeMultiplierCLM (l := l) (vmin := vmin) (vmax := vmax)
    (fun _ p ↦ -p.2) (fun _ ↦ continuous_snd.neg.aestronglyMeasurable)
    (max |vmin| |vmax|) (le_max_of_le_left (abs_nonneg vmin))
    (fun _ ↦ ae_neg_vel_bdd)
  let T₂ := edgeMultiplierCLM (fun j p ↦ -q j p) (fun j ↦ (hcoeff.q_measurable j).neg)
    (max |Classical.choose hcoeff.q_bounded|
      |Classical.choose (Classical.choose_spec hcoeff.q_bounded)|)
    (le_max_of_le_left (abs_nonneg _)) (ae_neg_q_bdd hcoeff)
  have hj : (edgeTransportOp hl hcoeff) ⟨(f : EdgeSpace J l vmin vmax),
      by rw [edgeTransportOp_domain]; exact f.property⟩ j =
      T₁ (edgeDeriv hl f) j + T₂ (f : EdgeSpace J l vmin vmax) j := rfl
  rw [hj]
  filter_upwards [Lp.coeFn_add (T₁ (edgeDeriv hl f) j) (T₂ (f : EdgeSpace J l vmin vmax) j),
    edgeMultiplierCLM_coeFn _ _ _ _ _ (edgeDeriv hl f) j,
    edgeMultiplierCLM_coeFn _ _ _ _ _ (f : EdgeSpace J l vmin vmax) j] with p hadd hv hq
  rw [hadd, Pi.add_apply, hv, hq]
  ring

/-! ### 3. History Sobolev Domain $D(\tilde{A}_\theta)$, Continuous Path, and `historyShiftOp` -/

/-- Predicate that `(h₀, dφ)` is the zero-trace and delay weak derivative of `φ` on
`HistorySpace`. -/
@[expose] def IsHistoryACRep {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (φ : HistorySpace J r vmin vmax) (h₀ : JunctionSpace J vmin vmax)
    (dφ : HistorySpace J r vmin vmax) : Prop :=
  ∀ j : J, ∀ᵐ p ∂(historyMeasure (r j) vmin vmax),
    φ j p = h₀ j p.2 - ∫ σ in Set.Ioc p.1 0, dφ j (σ, p.2)

/-- Zero belongs to `IsHistoryACRep`. -/
theorem IsHistoryACRep.zero {J : Type*} {r : J → ℝ} {vmin vmax : ℝ} :
    IsHistoryACRep (0 : HistorySpace J r vmin vmax) 0 0 := fun j ↦ by
  filter_upwards [Lp.coeFn_zero ℝ 1 (historyMeasure (r j) vmin vmax),
    ae_history_of_ae_velocity (rj := r j) (Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax)),
    ae_history_of_ae_velocity (rj := r j)
      (ae_slice_eq_of_ae_prod (Lp.coeFn_zero ℝ 1 (historyMeasure (r j) vmin vmax))),
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp0 hh0 hdφ0 hp1
  have hpφ : (0 : HistorySpace J r vmin vmax) j p = 0 := by
    change ((0 : ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax))) : ℝ × ℝ → ℝ) p = 0
    exact hp0
  have hph : (0 : JunctionSpace J vmin vmax) j p.2 = 0 := by
    change ((0 : VelocitySpace vmin vmax) : ℝ → ℝ) p.2 = 0
    exact hh0
  have hpi : (∫ σ in Set.Ioc p.1 0, (0 : HistorySpace J r vmin vmax) j (σ, p.2)) = 0 := by
    have h1 := hdφ0 (Set.Ioc p.1 0) measurableSet_Ioc
      (fun _ hσ ↦ ⟨hp1.1.le.trans hσ.1.le, hσ.2⟩)
    change (∫ σ in Set.Ioc p.1 0, (0 : HistorySpace J r vmin vmax) j (σ, p.2)) =
      ∫ _ in Set.Ioc p.1 0, (0 : ℝ) at h1
    simp only [integral_zero] at h1
    exact h1
  rw [hpφ, hph, hpi, sub_zero]

/-- Addition closure of `IsHistoryACRep`. -/
theorem IsHistoryACRep.add {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    {φ₁ φ₂ : HistorySpace J r vmin vmax} {h₁ h₂ : JunctionSpace J vmin vmax}
    {dφ₁ dφ₂ : HistorySpace J r vmin vmax}
    (hp₁ : IsHistoryACRep φ₁ h₁ dφ₁) (hp₂ : IsHistoryACRep φ₂ h₂ dφ₂) :
    IsHistoryACRep (φ₁ + φ₂) (h₁ + h₂) (dφ₁ + dφ₂) := fun j ↦ by
  filter_upwards [Lp.coeFn_add (φ₁ j) (φ₂ j),
    ae_history_of_ae_velocity (rj := r j) (Lp.coeFn_add (h₁ j) (h₂ j)),
    ae_history_of_ae_velocity (rj := r j) (ae_slice_eq_of_ae_prod (Lp.coeFn_add (dφ₁ j) (dφ₂ j))),
    ae_history_of_ae_velocity (rj := r j) (ae_velocity_integrable_slice (dφ₁ j)),
    ae_history_of_ae_velocity (rj := r j) (ae_velocity_integrable_slice (dφ₂ j)),
    hp₁ j, hp₂ j, MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hpφ hph hpdφ hi1 hi2 heq1 heq2 hpin
  change (φ₁ j + φ₂ j : ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax))) p =
    (h₁ j + h₂ j) p.2 - ∫ σ in Set.Ioc p.1 0, (dφ₁ j + dφ₂ j) (σ, p.2)
  rw [hpφ, hph,
    hpdφ (Set.Ioc p.1 0) measurableSet_Ioc (fun _ hσ ↦ ⟨hpin.1.le.trans hσ.1.le, hσ.2⟩)]
  simp only [Pi.add_apply]
  rw [integral_add (hi1.mono_set (Ioc_subset_Ioc_left hpin.1.le))
    (hi2.mono_set (Ioc_subset_Ioc_left hpin.1.le)), heq1, heq2]
  ring

/-- Scalar-multiplication closure of `IsHistoryACRep`. -/
theorem IsHistoryACRep.smul {J : Type*} {r : J → ℝ} {vmin vmax : ℝ} (c : ℝ)
    {φ : HistorySpace J r vmin vmax} {h₀ : JunctionSpace J vmin vmax}
    {dφ : HistorySpace J r vmin vmax} (hφ : IsHistoryACRep φ h₀ dφ) :
    IsHistoryACRep (c • φ) (c • h₀) (c • dφ) := fun j ↦ by
  filter_upwards [Lp.coeFn_smul c (φ j),
    ae_history_of_ae_velocity (rj := r j) (Lp.coeFn_smul c (h₀ j)),
    ae_history_of_ae_velocity (rj := r j) (ae_slice_eq_of_ae_prod (Lp.coeFn_smul c (dφ j))),
    hφ j, MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hpφ hph hpdφ heq1 hpin
  change (c • φ j : ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax))) p =
    (c • h₀ j) p.2 - ∫ σ in Set.Ioc p.1 0, (c • dφ j) (σ, p.2)
  rw [hpφ, hph,
    hpdφ (Set.Ioc p.1 0) measurableSet_Ioc (fun _ hσ ↦ ⟨hpin.1.le.trans hσ.1.le, hσ.2⟩)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, heq1]
  ring

/-- **Uniqueness of history zero-trace and delay derivative** when `0 < r j` for all `j`. -/
theorem isHistoryACRep_unique {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) {φ : HistorySpace J r vmin vmax}
    {h₀ h₀' : JunctionSpace J vmin vmax} {dφ dφ' : HistorySpace J r vmin vmax}
    (h1 : IsHistoryACRep φ h₀ dφ) (h2 : IsHistoryACRep φ h₀' dφ') :
    h₀ = h₀' ∧ dφ = dφ' := by
  have hj_eq : ∀ j : J, h₀ j = h₀' j ∧ dφ j = dφ' j := fun j ↦ by
    let μθ := volume.restrict (Set.Ioo (-(r j)) 0)
    let μv := velocityMeasure vmin vmax
    let W : ℝ × ℝ → ℝ := fun p ↦ (h₀ j p.2 - h₀' j p.2) -
      ∫ σ in Set.Ioc p.1 0, (dφ j (σ, p.2) - dφ' j (σ, p.2))
    have hW_meas : AEStronglyMeasurable W (μθ.prod μv) :=
      (((Lp.aestronglyMeasurable (h₀ j)).sub (Lp.aestronglyMeasurable (h₀' j))).comp_snd).sub <|
        aestronglyMeasurable_volterra
          ((Lp.aestronglyMeasurable (dφ j)).sub (Lp.aestronglyMeasurable (dφ' j)))
          ((isOpen_lt continuous_fst continuous_snd).measurableSet.inter
            (measurableSet_Iic.preimage measurable_snd))
          (fun _ hθ _ hσ ↦ ⟨hθ.1.le.trans hσ.1.le, hσ.2⟩)
    have hW_ae : W =ᵐ[μθ.prod μv] 0 := by
      filter_upwards [h1 j, h2 j, ae_history_of_ae_velocity (ae_velocity_integrable_slice (dφ j)),
        ae_history_of_ae_velocity (ae_velocity_integrable_slice (dφ' j)),
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp1 hp2 hi1 hi2 hpin
      dsimp only [W, Pi.zero_apply]
      rw [integral_sub (hi1.mono_set (Ioc_subset_Ioc_left hpin.1.le))
        (hi2.mono_set (Ioc_subset_Ioc_left hpin.1.le))]
      linarith
    have hlint : ∫⁻ v, (∫⁻ θ, ‖W (θ, v)‖ₑ ∂μθ) ∂μv = 0 := by
      rw [← lintegral_prod_symm _ hW_meas.eNorm]
      exact (lintegral_congr_ae (hW_ae.mono fun _ hp ↦ by simp [hp])).trans lintegral_zero
    have hv_zero : ∀ᵐ v ∂μv, ∀ᵐ θ ∂μθ, W (θ, v) = 0 := by
      filter_upwards [(lintegral_eq_zero_iff' hW_meas.eNorm.lintegral_prod_left').mp hlint,
        hW_meas.prodMk_right] with v hv hw_θ
      exact ((lintegral_eq_zero_iff' hw_θ.eNorm).mp hv).mono fun _ hθ ↦ eNorm_eq_zero.mp hθ
    have hboth : ∀ᵐ v ∂μv, h₀ j v = h₀' j v ∧ ∀ᵐ θ ∂μθ, dφ j (θ, v) = dφ' j (θ, v) := by
      filter_upwards [hv_zero, ae_velocity_integrable_slice (dφ j),
        ae_velocity_integrable_slice (dφ' j)] with v hv hi1 hi2
      have hneg : -(r j) < 0 := neg_lt_zero.mpr (hr j)
      have huIoo : uIoo 0 (-(r j)) = Set.Ioo (-(r j)) 0 := by rw [uIoo_comm, uIoo_of_lt hneg]
      obtain ⟨hc0, hdφ0⟩ := eq_zero_and_ae_eq_zero_of_intervalIntegral_ae_eq_zero
        (h₀ j v - h₀' j v) hneg.ne
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hneg.le).mpr (hi1.sub hi2)).symm)
        (by rw [huIoo]
            filter_upwards [hv, ae_restrict_mem isOpen_Ioo.measurableSet] with θ hθ hθin
            rw [intervalIntegral.integral_symm, neg_eq_neg_one_mul]
            change (h₀ j v - h₀' j v) + (-1 * ∫ y in (θ)..0, (dφ j (y, v) - dφ' j (y, v))) = 0
            rw [intervalIntegral.integral_of_le hθin.2.le, neg_one_mul, ← sub_eq_add_neg]
            exact hθ)
      rw [huIoo] at hdφ0
      exact ⟨sub_eq_zero.mp hc0, hdφ0.mono fun _ hθ ↦ sub_eq_zero.mp hθ⟩
    exact ⟨Lp.ext_iff.mpr (hboth.mono fun _ hb ↦ hb.1),
      lp_eq_of_ae_ae_eq (hboth.mono fun _ hb ↦ hb.2)⟩
  exact ⟨lp.ext (funext fun j ↦ (hj_eq j).1), lp.ext (funext fun j ↦ (hj_eq j).2)⟩

/-- Sobolev / absolutely continuous history domain $D(\tilde{A}_\theta)$. -/
@[expose] def HistoryACDomain (J : Type*) (r : J → ℝ) (vmin vmax : ℝ) :
    Submodule ℝ (HistorySpace J r vmin vmax) where
  carrier := {φ | ∃ h₀ dφ, IsHistoryACRep φ h₀ dφ}
  zero_mem' := ⟨0, 0, IsHistoryACRep.zero⟩
  add_mem' := fun ⟨h₁, dφ₁, hp₁⟩ ⟨h₂, dφ₂, hp₂⟩ ↦ ⟨h₁ + h₂, dφ₁ + dφ₂, hp₁.add hp₂⟩
  smul_mem' := fun c _ ⟨h₀, dφ, hφ⟩ ↦ ⟨c • h₀, c • dφ, hφ.smul c⟩

/-- Zero-trace linear operator $\delta_0^{X^o} : D(\tilde{A}_\theta) \toₗ[\mathbb{R}]
\bm{\ell}(V)$. -/
noncomputable def historyTraceZero {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) :
    HistoryACDomain J r vmin vmax →ₗ[ℝ] JunctionSpace J vmin vmax where
  toFun φ := Classical.choose φ.property
  map_add' φ₁ φ₂ := (isHistoryACRep_unique hr
    (Classical.choose_spec (Classical.choose_spec (φ₁ + φ₂).property))
    ((Classical.choose_spec (Classical.choose_spec φ₁.property)).add
      (Classical.choose_spec (Classical.choose_spec φ₂.property)))).1
  map_smul' c φ := (isHistoryACRep_unique hr
    (Classical.choose_spec (Classical.choose_spec (c • φ).property))
    ((Classical.choose_spec (Classical.choose_spec φ.property)).smul c)).1

/-- Weak delay derivative $\partial_\theta : D(\tilde{A}_\theta) \toₗ[\mathbb{R}] X^o$. -/
noncomputable def historyDeriv {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) :
    HistoryACDomain J r vmin vmax →ₗ[ℝ] HistorySpace J r vmin vmax where
  toFun φ := Classical.choose (Classical.choose_spec φ.property)
  map_add' φ₁ φ₂ := (isHistoryACRep_unique hr
    (Classical.choose_spec (Classical.choose_spec (φ₁ + φ₂).property))
    ((Classical.choose_spec (Classical.choose_spec φ₁.property)).add
      (Classical.choose_spec (Classical.choose_spec φ₂.property)))).2
  map_smul' c φ := (isHistoryACRep_unique hr
    (Classical.choose_spec (Classical.choose_spec (c • φ).property))
    ((Classical.choose_spec (Classical.choose_spec φ.property)).smul c)).2

/-- Canonical AC representation of `φ ∈ HistoryACDomain`. -/
theorem isHistoryACRep_historyTraceZero_historyDeriv {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (φ : HistoryACDomain J r vmin vmax) :
    IsHistoryACRep (φ : HistorySpace J r vmin vmax) (historyTraceZero hr φ)
      (historyDeriv hr φ) :=
  Classical.choose_spec (Classical.choose_spec φ.property)

/-- Identification of `historyTraceZero` and `historyDeriv` from `IsHistoryACRep`. -/
theorem historyTraceZero_and_historyDeriv_eq_of_isHistoryACRep {J : Type*} {r : J → ℝ}
    {vmin vmax : ℝ} (hr : ∀ j : J, 0 < r j) {φ : HistorySpace J r vmin vmax}
    {h₀ : JunctionSpace J vmin vmax} {dφ : HistorySpace J r vmin vmax}
    (h : IsHistoryACRep φ h₀ dφ) :
    ∃ hφ : φ ∈ HistoryACDomain J r vmin vmax,
      historyTraceZero hr ⟨φ, hφ⟩ = h₀ ∧ historyDeriv hr ⟨φ, hφ⟩ = dφ :=
  ⟨⟨h₀, dφ, h⟩, isHistoryACRep_unique hr
    (isHistoryACRep_historyTraceZero_historyDeriv hr ⟨φ, ⟨h₀, dφ, h⟩⟩) h⟩

/-- Unbounded delay shift operator $\tilde{A}_\theta \varphi := \partial_\theta \varphi$. -/
noncomputable def historyShiftOp {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) :
    HistorySpace J r vmin vmax →ₗ.[ℝ] HistorySpace J r vmin vmax where
  domain := HistoryACDomain J r vmin vmax
  toFun := historyDeriv hr

/-- Domain of `historyShiftOp` is `HistoryACDomain`. -/
@[simp]
theorem historyShiftOp_domain {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) :
    (historyShiftOp (vmin := vmin) (vmax := vmax) hr).domain =
      HistoryACDomain J r vmin vmax := by rfl

/-- Evaluation of `historyShiftOp` reduces to `historyDeriv`. -/
theorem historyShiftOp_apply {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (φ : HistoryACDomain J r vmin vmax) :
    historyShiftOp hr ⟨(φ : HistorySpace J r vmin vmax),
      by rw [historyShiftOp_domain]; exact φ.property⟩ = historyDeriv hr φ := by rfl

/-- Linear evaluation of the continuous history path at `(j, θ)`. -/
noncomputable def historyContinuousRepLM {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (j : J) (θ : ℝ) :
    HistoryACDomain J r vmin vmax →ₗ[ℝ] VelocitySpace vmin vmax where
  toFun f := historyTraceZero hr f j -
    sliceIntegralVelocityLM (Set.Ioc (max (-(r j)) (min 0 θ)) 0) measurableSet_Ioc
      (fun _ hσ ↦ ⟨le_trans (le_max_left _ _) hσ.1.le, hσ.2⟩) (historyDeriv hr f j)
  map_add' f₁ f₂ := by
    rw [map_add, map_add]
    change (historyTraceZero hr f₁ j + historyTraceZero hr f₂ j) -
        sliceIntegralVelocityLM _ _ _ (historyDeriv hr f₁ j + historyDeriv hr f₂ j) = _
    rw [map_add]; abel
  map_smul' c f := by
    rw [map_smul, map_smul]
    change (c • historyTraceZero hr f j) -
        sliceIntegralVelocityLM _ _ _ (c • historyDeriv hr f j) = _
    rw [map_smul, RingHom.id_apply, smul_sub]

/-- Canonical continuous $V$-valued path `θ ↦ historyContinuousRep hr φ j θ` on `ℝ`. -/
noncomputable def historyContinuousRep {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (φ : HistoryACDomain J r vmin vmax) (j : J) (θ : ℝ) :
    VelocitySpace vmin vmax :=
  historyContinuousRepLM hr j θ φ

/-- Additivity of `historyContinuousRep` in `φ`. -/
theorem historyContinuousRep_add {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (φ₁ φ₂ : HistoryACDomain J r vmin vmax) (j : J) (θ : ℝ) :
    historyContinuousRep hr (φ₁ + φ₂) j θ =
      historyContinuousRep hr φ₁ j θ + historyContinuousRep hr φ₂ j θ :=
  (historyContinuousRepLM hr j θ).map_add φ₁ φ₂

/-- Scalar homogeneity of `historyContinuousRep` in `φ`. -/
theorem historyContinuousRep_smul {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (c : ℝ) (φ : HistoryACDomain J r vmin vmax) (j : J) (θ : ℝ) :
    historyContinuousRep hr (c • φ) j θ = c • historyContinuousRep hr φ j θ :=
  (historyContinuousRepLM hr j θ).map_smul c φ

/-- Almost-everywhere velocity formula for `historyContinuousRep` on `[-r j, 0]`. -/
theorem historyContinuousRep_coeFn_of_mem_Icc {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (φ : HistoryACDomain J r vmin vmax) (j : J)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-(r j)) 0) :
    (historyContinuousRep hr φ j θ : ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ historyTraceZero hr φ j v - ∫ σ in Set.Ioc θ 0, historyDeriv hr φ j (σ, v) := by
  have hdef : historyContinuousRep hr φ j θ = historyTraceZero hr φ j -
      sliceIntegralVelocityLM (Set.Ioc (max (-(r j)) (min 0 θ)) 0) measurableSet_Ioc
        (fun _ hσ ↦ ⟨le_trans (le_max_left _ _) hσ.1.le, hσ.2⟩) (historyDeriv hr φ j) := rfl
  have hcl : max (-(r j)) (min 0 θ) = θ := by rw [min_eq_right hθ.2, max_eq_right hθ.1]
  rw [hdef]
  filter_upwards [Lp.coeFn_sub (historyTraceZero hr φ j) _,
    sliceIntegralVelocityLM_coeFn (Set.Ioc (max (-(r j)) (min 0 θ)) 0) measurableSet_Ioc
      (fun _ hσ ↦ ⟨le_trans (le_max_left _ _) hσ.1.le, hσ.2⟩) (historyDeriv hr φ j)]
    with v hsub hs
  rw [hsub, Pi.sub_apply, hs, hcl]

/-- Evaluation at `θ = 0` recovers `historyTraceZero`. -/
@[simp]
theorem historyContinuousRep_zero {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (φ : HistoryACDomain J r vmin vmax) (j : J) :
    historyContinuousRep hr φ j 0 = historyTraceZero hr φ j := by
  have hdef : historyContinuousRep hr φ j 0 = historyTraceZero hr φ j -
      sliceIntegralVelocityLM (Set.Ioc (max (-(r j)) (min 0 (0 : ℝ))) 0) measurableSet_Ioc
        (fun _ hσ ↦ ⟨le_trans (le_max_left _ _) hσ.1.le, hσ.2⟩) (historyDeriv hr φ j) := rfl
  have hcl : max (-(r j)) (min 0 (0 : ℝ)) = 0 := by
    rw [min_self, max_eq_right (neg_nonpos.mpr (hr j).le)]
  let w := sliceIntegralVelocityLM (Set.Ioc (max (-(r j)) (min 0 (0 : ℝ))) 0) measurableSet_Ioc
    (fun _ hσ ↦ ⟨le_trans (le_max_left _ _) hσ.1.le, hσ.2⟩) (historyDeriv hr φ j)
  have hw0 : w = 0 := Lp.ext_iff.mpr <| by
    filter_upwards [sliceIntegralVelocityLM_coeFn
        (Set.Ioc (max (-(r j)) (min 0 (0 : ℝ))) 0) measurableSet_Ioc
        (fun _ hσ ↦ ⟨le_trans (le_max_left _ _) hσ.1.le, hσ.2⟩) (historyDeriv hr φ j),
      Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax)] with v hs hz
    rw [hs, hz, Pi.zero_apply, hcl, Ioc_self, setIntegral_empty]
  rw [hdef, show sliceIntegralVelocityLM _ _ _ _ = w from rfl, hw0, sub_zero]

/-- Uniform norm bound on `historyContinuousRep`. -/
theorem norm_historyContinuousRep_le {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (φ : HistoryACDomain J r vmin vmax) (j : J) (θ : ℝ) :
    ‖historyContinuousRep hr φ j θ‖ ≤ ‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖ :=
  (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sliceIntegralVelocityLM_le_norm _ _ _ _))

private lemma historyContinuousRep_sub_eq_slice {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (φ : HistoryACDomain J r vmin vmax) (j : J) (θ θ₀ : ℝ) :
    ‖historyContinuousRep hr φ j θ - historyContinuousRep hr φ j θ₀‖ ≤
      (∫⁻ p in uIoc (max (-(r j)) (min 0 θ)) (max (-(r j)) (min 0 θ₀)) ×ˢ Set.univ,
        ‖historyDeriv hr φ j p‖ₑ ∂(historyMeasure (r j) vmin vmax)).toReal := by
  let u : ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax)) := historyDeriv hr φ j
  let cl : ℝ → ℝ := fun t ↦ max (-(r j)) (min 0 t)
  have hcl_lo : ∀ t, -(r j) ≤ cl t := fun _ ↦ le_max_left _ _
  have hcl_hi : ∀ t, cl t ≤ 0 := fun _ ↦ max_le (neg_nonpos.mpr (hr j).le) (min_le_left _ _)
  let S : ℝ → VelocitySpace vmin vmax := fun t ↦
    sliceIntegralVelocityLM (Set.Ioc (cl t) 0) measurableSet_Ioc
      (fun _ hσ ↦ ⟨le_trans (hcl_lo t) hσ.1.le, hσ.2⟩) u
  have hsub_S : historyContinuousRep hr φ j θ - historyContinuousRep hr φ j θ₀ =
      -(S θ - S θ₀) := by
    change (historyTraceZero hr φ j - S θ) - (historyTraceZero hr φ j - S θ₀) = -(S θ - S θ₀)
    abel
  rw [hsub_S, norm_neg]
  change ‖S θ - S θ₀‖ ≤
    (∫⁻ p in uIoc (cl θ) (cl θ₀) ×ˢ Set.univ, ‖u p‖ₑ ∂(historyMeasure (r j) vmin vmax)).toReal
  by_cases hle : cl θ ≤ cl θ₀
  · let W := sliceIntegralVelocityLM (Set.Ioc (cl θ) (cl θ₀)) measurableSet_Ioc
      (fun _ hσ ↦ ⟨(hcl_lo θ).trans hσ.1.le, hσ.2.trans (hcl_hi θ₀)⟩) u
    have heq : S θ - S θ₀ = W := Lp.ext_iff.mpr <| by
      filter_upwards [Lp.coeFn_sub (S θ) (S θ₀),
        sliceIntegralVelocityLM_coeFn (Set.Ioc (cl θ) 0) _ _ u,
        sliceIntegralVelocityLM_coeFn (Set.Ioc (cl θ₀) 0) _ _ u,
        sliceIntegralVelocityLM_coeFn (Set.Ioc (cl θ) (cl θ₀)) _ _ u,
        ae_velocity_integrable_slice u] with v hsub hs1 hs2 hs12 hint
      have hi_a : IntegrableOn (fun y ↦ u (y, v)) (Set.Ioc (cl θ) (cl θ₀)) volume :=
        hint.mono_set (fun _ hσ ↦ ⟨(hcl_lo θ).trans_lt hσ.1, hσ.2.trans (hcl_hi θ₀)⟩)
      have hi_b : IntegrableOn (fun y ↦ u (y, v)) (Set.Ioc (cl θ₀) 0) volume :=
        hint.mono_set (Ioc_subset_Ioc_left (hcl_lo θ₀))
      have hS1 : S θ v = ∫ y in Set.Ioc (cl θ) 0, u (y, v) := hs1
      have hS2 : S θ₀ v = ∫ y in Set.Ioc (cl θ₀) 0, u (y, v) := hs2
      have hW : W v = ∫ y in Set.Ioc (cl θ) (cl θ₀), u (y, v) := hs12
      rw [hsub, Pi.sub_apply, hS1, hS2, hW, ← Ioc_union_Ioc_eq_Ioc hle (hcl_hi θ₀),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi_a hi_b,
        add_sub_cancel_right]
    rw [heq, uIoc_of_le hle]
    exact norm_sliceIntegralVelocityLM_le _ _ _ u
  · push Not at hle
    let W := sliceIntegralVelocityLM (Set.Ioc (cl θ₀) (cl θ)) measurableSet_Ioc
      (fun _ hσ ↦ ⟨(hcl_lo θ₀).trans hσ.1.le, hσ.2.trans (hcl_hi θ)⟩) u
    have heq : S θ - S θ₀ = -W := Lp.ext_iff.mpr <| by
      filter_upwards [Lp.coeFn_sub (S θ) (S θ₀), Lp.coeFn_neg W,
        sliceIntegralVelocityLM_coeFn (Set.Ioc (cl θ) 0) _ _ u,
        sliceIntegralVelocityLM_coeFn (Set.Ioc (cl θ₀) 0) _ _ u,
        sliceIntegralVelocityLM_coeFn (Set.Ioc (cl θ₀) (cl θ)) _ _ u,
        ae_velocity_integrable_slice u] with v hsub hneg hs1 hs2 hs12 hint
      have hi_a : IntegrableOn (fun y ↦ u (y, v)) (Set.Ioc (cl θ₀) (cl θ)) volume :=
        hint.mono_set (fun _ hσ ↦ ⟨(hcl_lo θ₀).trans_lt hσ.1, hσ.2.trans (hcl_hi θ)⟩)
      have hi_b : IntegrableOn (fun y ↦ u (y, v)) (Set.Ioc (cl θ) 0) volume :=
        hint.mono_set (Ioc_subset_Ioc_left (hcl_lo θ))
      have hS1 : S θ v = ∫ y in Set.Ioc (cl θ) 0, u (y, v) := hs1
      have hS2 : S θ₀ v = ∫ y in Set.Ioc (cl θ₀) 0, u (y, v) := hs2
      have hW : W v = ∫ y in Set.Ioc (cl θ₀) (cl θ), u (y, v) := hs12
      rw [hsub, hneg, Pi.sub_apply, Pi.neg_apply, hS1, hS2, hW,
        ← Ioc_union_Ioc_eq_Ioc hle.le (hcl_hi θ),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi_a hi_b]
      ring
    rw [heq, norm_neg, uIoc_comm, uIoc_of_le hle.le]
    exact norm_sliceIntegralVelocityLM_le _ _ _ u

/-- Continuity of `θ ↦ historyContinuousRep hr φ j θ` on `ℝ`. -/
theorem continuous_historyContinuousRep {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (φ : HistoryACDomain J r vmin vmax) (j : J) :
    Continuous (historyContinuousRep hr φ j) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  let u : ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax)) := historyDeriv hr φ j
  let cl : ℝ → ℝ := fun θ ↦ max (-(r j)) (min 0 θ)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun θ ↦ historyContinuousRep_sub_eq_slice hr φ j θ θ₀) ?_
  have hv : Tendsto (fun θ : ℝ ↦ volume (uIoc (cl θ) (cl θ₀))) (𝓝 θ₀) (𝓝 0) := by
    simp_rw [Real.volume_uIoc]
    have hsub : Tendsto (fun θ : ℝ ↦ |cl θ₀ - cl θ|) (𝓝 θ₀) (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := cl θ₀)).sub (hcl_cont.tendsto θ₀) |>.abs
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsub
  have hmeas_zero : Tendsto (fun θ : ℝ ↦
      (historyMeasure (r j) vmin vmax) (uIoc (cl θ) (cl θ₀) ×ˢ Set.univ)) (𝓝 θ₀) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const hv (Or.inr (measure_ne_top (velocityMeasure vmin vmax) Set.univ)))
      (fun _ ↦ bot_le)
      (fun θ ↦ by
        rw [Measure.prod_prod]
        exact mul_le_mul_of_nonneg_right (Measure.restrict_le_self (uIoc (cl θ) (cl θ₀)))
          bot_le)
  have hlint_zero := tendsto_setLIntegral_zero
    (by rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
        exact Lp.eLpNorm_ne_top u) hmeas_zero
  change Tendsto (ENNReal.toReal ∘ fun θ ↦
      ∫⁻ p in uIoc (cl θ) (cl θ₀) ×ˢ Set.univ, ‖u p‖ₑ ∂(historyMeasure (r j) vmin vmax))
    (𝓝 θ₀) (𝓝 0)
  simpa only [ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlint_zero

end Papers.arxiv_2604_11031

end
