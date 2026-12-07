module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import Papers.arxiv_2609_27120.EffectiveBoundaryBorel

import Mathlib.MeasureTheory.Function.FactorsThrough
import PaperLib.InformationTheory.KullbackLeibler.ConditionalChainRules

/-!
# Informational and PID Reading of the Two-Boundary Reducibility Criterion

This module formalizes the information-theoretic and partial-information-decomposition (PID)
aspects of Section 8 (Remarks 25, 26, and 28) of `arXiv:2609.27120v1`:

1. **General measure-theoretic conditional mutual information**
   (`InformationTheory.condMutualInfoRV`) via regular conditional distributions
   (`ProbabilityTheory.condDistrib`) on arbitrary probability spaces `(Ω, law)`, including
   atomless continuous pushforwards of `P`:
   - `condMutualInfoRV_dbci_eq_effective`: $I(Y; D \mid P) = I(Y; \bar{B} \mid P)$.
   - `condMutualInfoRV_eq_zero_of_isForwardDetermined`,
     `condMutualInfoRV_dbci_eq_zero_of_isForwardDetermined`,
     `condMutualInfoRV_eq_zero_of_injective`: vanishing under forward determination on standard
     Borel spaces and injective `P` (Remark 28).
   - `ae_determined_of_condMutualInfoRV_self_eq_zero`,
     `ae_determined_of_forall_condMutualInfoRV_eq_zero`: general-space almost-sure converses
     without countability or standard-Borel hypotheses on `Ω`.
   - `isForwardDetermined_of_condMutualInfoRV_self_eq_zero`,
     `isForwardDetermined_of_forall_condMutualInfoRV_eq_zero`,
     `isForwardDetermined_iff_forall_condMutualInfoRV_eq_zero`: countable full-support equivalence.
   - `exists_atomless_pos_condMutualInfoRV`: continuous atomless positive-CMI witness on `ℝ × Bool`.
2. **Discrete-conditioning fiber-sum specialization** (`fiberCondMeasure`, `condMutualInfoENN`):
   exact when `law.map P` is discrete/atomic and identified with `condMutualInfoRV` via
   `condMutualInfoENN_eq_condMutualInfoRV_of_countable_codomain` and
   `condMutualInfoENN_eq_condMutualInfoRV`, with parallel Remark 25/28 results
   (`condMutualInfoENN_dbci_eq_effective`, `ae_determined_of_condMutualInfoENN_self_eq_zero`,
   `isForwardDetermined_iff_forall_condMutualInfoENN_eq_zero`).
3. **Separation, PID, and finite-alphabet real CMI results**:
   `exists_non_forwardDetermined_relevance_separation`,
   `exists_single_target_zero_cmi_not_forwardDetermined`,
   `exists_null_outlier_universal_zero_cmi_not_forwardDetermined`,
   `exists_xor_synergy_marginal_indep_pos_cmi` (with their `*_condMutualInfoRV` counterparts),
   `condMutualInfoRVReal_dbci_eq_effective`, and
   `condMutualInfoRVReal_eq_zero_of_isForwardDetermined`.

## Formalization Notes

- `TotalEffectiveBoundary X` is endowed with its standard Borel structure in
  `EffectiveBoundaryBorel.lean` via `totalEffectiveEmbed` (making `condMutualInfoRV` applicable).
- `condMutualInfoRV_eq_zero_of_isForwardDetermined` assumes `[StandardBorelSpace Ω]` (for
  Lusin analytic separation and Doob–Dynkin factorization), while the almost-sure converse
  `ae_determined_of_condMutualInfoRV_self_eq_zero` needs no countability or standard-Borel
  assumption on `Ω`.
- `condMutualInfoENN` matches `condMutualInfoRV` on discrete/countable spaces
  (`condMutualInfoENN_eq_condMutualInfoRV`) and vanishes on atomless continuous components of
  `law.map P` (`exists_atomless_pos_condMutualInfoRV`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27120

open scoped BigOperators ENNReal Topology
open MeasureTheory InformationTheory ProbabilityTheory

universe u v


section GeneralConditionalMutualInfo

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma lintegral_mutualInfo_condKernel_congr {α β γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {ρ₁ ρ₂ : Measure (γ × α × β)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ρ₁ = ρ₂) :
    (∫⁻ z, InformationTheory.mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst) =
      ∫⁻ z, InformationTheory.mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst := by
  subst h
  rfl

private lemma condMutualInfoRV_congr {α β γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → α} {Y₁ Y₂ : Ω → β} {Z₁ Z₂ : Ω → γ}
    (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂) (hZ : Z₁ =ᵐ[P] Z₂) :
    InformationTheory.condMutualInfoRV X₁ Y₁ Z₁ P =
      InformationTheory.condMutualInfoRV X₂ Y₂ Z₂ P := by
  rw [InformationTheory.condMutualInfoRV_def, InformationTheory.condMutualInfoRV_def]
  refine lintegral_mutualInfo_condKernel_congr (Measure.map_congr ?_)
  filter_upwards [hX, hY, hZ] with ω hx hy hz
  simp [hx, hy, hz]

/-- **Remark 25 (Informational reading — general probability spaces)**: on any measurable
probability space `(Ω, law)` with almost-everywhere measurable forward boundary `P`, backward
boundary `B`, and strictly positive overlap, the conditional mutual information
`InformationTheory.condMutualInfoRV` carried by `D = dbciOperator (P ω) (B ω)` beyond `P` equals
that carried by `effectiveBoundary P B` for every standard-Borel target `Y`. -/
theorem condMutualInfoRV_dbci_eq_effective {X δ : Type*} [Fintype X]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : AEMeasurable P law) (hB : AEMeasurable B law) (hY : AEMeasurable Y law)
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) :
    InformationTheory.condMutualInfoRV Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law =
      InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law := by
  let D : Ω → (X → ℝ) := fun ω ↦ dbciOperator (P ω) (B ω)
  have hBbar_ae : AEMeasurable (effectiveBoundary P B) law := aemeasurable_effectiveBoundary hP hB
  have hD_eq : D = totalDBCI ∘ effectiveBoundary P B :=
    funext fun ω ↦ (totalDBCI_effectiveBoundary P B ω).symm
  have hD_ae : AEMeasurable D law := by
    rw [hD_eq]
    exact measurable_totalDBCI.comp_aemeasurable hBbar_ae
  have hle1 : InformationTheory.condMutualInfoRV Y D P law ≤
      InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law := by
    rw [hD_eq]
    simpa only [Function.id_comp] using
      InformationTheory.condMutualInfoRV_comp_le hY hBbar_ae hP measurable_id measurable_totalDBCI
  have hle2 : InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law ≤
      InformationTheory.condMutualInfoRV Y D P law := by
    let f : (X → ℝ) × (X → ℝ) → TotalEffectiveBoundary X :=
      fun dp ↦ totalEffectiveMk dp.2 (effectiveOfOutput dp.2 dp.1)
    have hf : Measurable f :=
      measurable_pair_effectiveOfOutput.comp (measurable_snd.prodMk measurable_fst)
    have hcomp_eq : effectiveBoundary P B = f ∘ fun ω ↦ (D ω, P ω) := funext fun ω ↦ by
      change effectiveBoundary P B ω =
        totalEffectiveMk (P ω) (effectiveOfOutput (P ω) (dbciOperator (P ω) (B ω)))
      rw [effectiveOfOutput_dbciOperator (hZ ω)]
      rfl
    have hle_pair : InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law ≤
        InformationTheory.condMutualInfoRV Y (fun ω ↦ (D ω, P ω)) P law := by
      rw [hcomp_eq]
      simpa only [Function.id_comp] using
        InformationTheory.condMutualInfoRV_comp_le hY (hD_ae.prodMk hP) hP measurable_id hf
    have hpair_eq : InformationTheory.condMutualInfoRV Y (fun ω ↦ (D ω, P ω)) P law =
        InformationTheory.condMutualInfoRV Y D P law :=
      InformationTheory.condMutualInfoRV_prod_comp_right hY hD_ae hP measurable_snd
    exact hle_pair.trans_eq hpair_eq
  exact le_antisymm hle1 hle2

/-- When `effectiveBoundary P B` agrees `law`-almost everywhere with `h ∘ P` for a measurable
`h`, `InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0`. -/
theorem condMutualInfoRV_eq_zero_of_ae_comp {X δ : Type*} [Fintype X]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : AEMeasurable P law) (hY : AEMeasurable Y law)
    {h : (X → ℝ) → TotalEffectiveBoundary X} (hh : Measurable h)
    (hcomp : effectiveBoundary P B =ᵐ[law] h ∘ P) :
    InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0 := by
  rw [condMutualInfoRV_congr Filter.EventuallyEq.rfl hcomp Filter.EventuallyEq.rfl]
  exact InformationTheory.condMutualInfoRV_eq_zero_of_comp_right hY hP hh

private lemma measurable_comap_of_factorsThrough {Ω' E₁ E₂ : Type*}
    [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    [MeasurableSpace E₁] [StandardBorelSpace E₁]
    [MeasurableSpace E₂]
    {P : Ω' → E₁} {g : Ω' → E₂} (hP : Measurable P) (hg : Measurable g)
    (hfac : ∀ ω₁ ω₂, P ω₁ = P ω₂ → g ω₁ = g ω₂) :
    Measurable[MeasurableSpace.comap P inferInstance] g := by
  let _ := upgradeStandardBorel E₁
  intro s hs
  have h1 : AnalyticSet (P '' (g ⁻¹' s)) := (hg hs).analyticSet_image hP
  have h2 : AnalyticSet (P '' ((g ⁻¹' s)ᶜ)) := (hg hs).compl.analyticSet_image hP
  have hdisj : Disjoint (P '' (g ⁻¹' s)) (P '' ((g ⁻¹' s)ᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨ω₁, hω₁, rfl⟩ ⟨ω₂, hω₂, hPeq⟩
    have hg_eq : g ω₁ = g ω₂ := hfac ω₁ ω₂ hPeq.symm
    exact hω₂ (show g ω₂ ∈ s from hg_eq ▸ hω₁)
  obtain ⟨u, hsub1, hdisj_u, hu_meas⟩ := h1.measurablySeparable h2 hdisj
  refine ⟨u, hu_meas, ?_⟩
  ext ω
  constructor
  · intro hω
    by_contra hnot
    exact hdisj_u.notMem_of_mem_left ⟨ω, hnot, rfl⟩ hω
  · intro hω
    exact hsub1 ⟨ω, hω, rfl⟩

/-- Under `IsForwardDetermined P B` on any standard Borel probability space `(Ω, law)`,
`InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0` for every target `Y`. -/
theorem condMutualInfoRV_eq_zero_of_isForwardDetermined {X δ : Type*} [Fintype X]
    [StandardBorelSpace Ω] [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hB : Measurable B) (hY : AEMeasurable Y law)
    (hdet : IsForwardDetermined P B) :
    InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0 := by
  have hfac : ∀ ω₁ ω₂, P ω₁ = P ω₂ → effectiveBoundary P B ω₁ = effectiveBoundary P B ω₂ :=
    (isForwardDetermined_iff_effectiveBoundary_eq P B).mp hdet
  have hcomap : Measurable[MeasurableSpace.comap P inferInstance] (effectiveBoundary P B) :=
    measurable_comap_of_factorsThrough hP (measurable_effectiveBoundary hP hB) hfac
  obtain ⟨h, hh, hcomp⟩ := hcomap.exists_eq_measurable_comp
  exact condMutualInfoRV_eq_zero_of_ae_comp hP.aemeasurable hY hh
    (Filter.EventuallyEq.of_eq hcomp)

/-- Under `IsForwardDetermined P B` on any standard Borel probability space `(Ω, law)`,
`InformationTheory.condMutualInfoRV Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law = 0`. -/
theorem condMutualInfoRV_dbci_eq_zero_of_isForwardDetermined {X δ : Type*} [Fintype X]
    [StandardBorelSpace Ω] [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hB : Measurable B) (hY : AEMeasurable Y law)
    (hdet : IsForwardDetermined P B) :
    InformationTheory.condMutualInfoRV Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law = 0 := by
  have hD_eq : (fun ω ↦ dbciOperator (P ω) (B ω)) = totalDBCI ∘ effectiveBoundary P B :=
    funext fun ω ↦ (totalDBCI_effectiveBoundary P B ω).symm
  apply le_antisymm _ zero_le
  calc
    InformationTheory.condMutualInfoRV Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law
        = InformationTheory.condMutualInfoRV Y (totalDBCI ∘ effectiveBoundary P B) P law := by
          rw [hD_eq]
    _ ≤ InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law := by
          simpa only [Function.id_comp] using
            InformationTheory.condMutualInfoRV_comp_le hY
              (measurable_effectiveBoundary hP hB).aemeasurable hP.aemeasurable
              measurable_id measurable_totalDBCI
    _ = 0 := condMutualInfoRV_eq_zero_of_isForwardDetermined hP hB hY hdet

/-- **Remark 28 (Injective forward boundary)**: when `P` is injective on a standard Borel
probability space `(Ω, law)`, `InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law
= 0` for every standard-Borel target `Y`. -/
theorem condMutualInfoRV_eq_zero_of_injective {X δ : Type*} [Fintype X]
    [StandardBorelSpace Ω] [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hB : Measurable B) (hY : AEMeasurable Y law)
    (hinj : Function.Injective P) :
    InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0 :=
  condMutualInfoRV_eq_zero_of_isForwardDetermined hP hB hY
    (isForwardDetermined_of_injective B hinj)

private lemma exists_dirac_of_prod_diag_eq_one {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hdiag : (μ.prod μ) {xy : E × E | xy.1 = xy.2} = 1) :
    ∃ x₀ : E, μ = Measure.dirac x₀ := by
  have hmeas_diag : MeasurableSet {xy : E × E | xy.1 = xy.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hmeas_sing : Measurable (fun x : E ↦ μ {x}) := by
    have hfun : (fun x : E ↦ μ {x}) =
        fun x ↦ (Kernel.const E μ x) (Prod.mk x ⁻¹' {xy : E × E | xy.1 = xy.2}) := by
      ext x; simp [Kernel.const_apply]
    rw [hfun]
    exact Kernel.measurable_kernel_prodMk_left hmeas_diag
  have hlint : ∫⁻ x : E, μ {x} ∂μ = 1 := by
    rw [← hdiag, Measure.prod_apply hmeas_diag]
    congr 1; ext x
    have hpre : Prod.mk x ⁻¹' {xy : E × E | xy.1 = xy.2} = {x} := by ext y; simp [eq_comm]
    rw [hpre]
  have hle : ∀ x : E, μ {x} ≤ 1 := fun x ↦
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hdiff : ∫⁻ x : E, (1 - μ {x}) ∂μ = 0 := by
    have hsub : ∫⁻ x : E, (1 - μ {x}) ∂μ =
        (∫⁻ _ : E, (1 : ℝ≥0∞) ∂μ) - ∫⁻ x : E, μ {x} ∂μ :=
      lintegral_sub hmeas_sing (by rw [hlint]; simp) (ae_of_all _ hle)
    rw [hsub, lintegral_const, measure_univ, one_mul, hlint, tsub_self]
  have hae : ∀ᵐ x ∂μ, μ {x} = 1 := by
    refine ((lintegral_eq_zero_iff (measurable_const.sub hmeas_sing)).mp hdiff).mono fun x hx ↦ ?_
    exact le_antisymm (hle x) (tsub_eq_zero_iff_le.mp hx)
  have hex : ∃ x₀ : E, μ {x₀} = 1 := by
    by_contra hnone
    push Not at hnone
    have hnull : μ {x | μ {x} = 1} = 0 := by
      have : {x | μ {x} = 1} = ∅ := by ext x; simp [hnone x]
      rw [this, measure_empty]
    have h1 : μ {x | μ {x} = 1} = 1 := by
      have hpart := measure_add_measure_compl (s := {x : E | μ {x} = 1})
        (measurableSet_eq_fun hmeas_sing measurable_const) (μ := μ)
      rw [measure_univ] at hpart
      have hc' : μ {x | μ {x} = 1}ᶜ = 0 := ae_iff.mp hae
      simpa [hc'] using hpart
    exact zero_ne_one (hnull.symm.trans h1)
  obtain ⟨x₀, hx₀⟩ := hex
  refine ⟨x₀, ?_⟩
  ext s hs
  by_cases hx : x₀ ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hx]
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      (hx₀.symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hx)))
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]
    have hsum : μ s + μ {x₀} ≤ 1 := by
      rw [← measure_union (Set.disjoint_singleton_right.mpr hx) (measurableSet_singleton x₀)]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [hx₀] at hsum
    by_contra hne
    have hlt : 1 < μ s + 1 := (ENNReal.lt_add_right ENNReal.one_ne_top hne).trans_eq (add_comm _ _)
    exact hlt.not_ge hsum

/-- **Almost-sure converse on general probability spaces (Remark 25)**: on an arbitrary measurable
probability space `(Ω, law)` (without countability or standard-Borel assumptions on `Ω`), if
`InformationTheory.condMutualInfoRV (effectiveBoundary P B) (effectiveBoundary P B) P law = 0`,
then `effectiveBoundary P B` coincides `law`-almost everywhere with `F ∘ P` for a measurable
function `F : (X → ℝ) → TotalEffectiveBoundary X`. -/
theorem ae_determined_of_condMutualInfoRV_self_eq_zero {X : Type*} [Fintype X]
    {P B : Ω → X → ℝ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : AEMeasurable P law) (hB : AEMeasurable B law)
    (h0 : InformationTheory.condMutualInfoRV (effectiveBoundary P B)
      (effectiveBoundary P B) P law = 0) :
    ∃ F : (X → ℝ) → TotalEffectiveBoundary X,
      Measurable F ∧ effectiveBoundary P B =ᵐ[law] F ∘ P := by
  classical
  let E := TotalEffectiveBoundary X
  let Bbar : Ω → E := effectiveBoundary P B
  have hBbar : AEMeasurable Bbar law := aemeasurable_effectiveBoundary hP hB
  let κ : Kernel (X → ℝ) E := condDistrib Bbar P law
  have hkd : condDistrib (fun ω ↦ (Bbar ω, Bbar ω)) P law =ᵐ[law.map P] κ ×ₖ κ :=
    (InformationTheory.condMutualInfoRV_eq_zero_iff_condDistrib_ae_eq hBbar hBbar hP).mp h0
  let Δ : Set (E × E) := {xy : E × E | xy.1 = xy.2}
  have hΔ : MeasurableSet Δ := measurableSet_eq_fun measurable_fst measurable_snd
  let S : Set ((X → ℝ) × (E × E)) := Prod.snd ⁻¹' Δᶜ
  have hS : MeasurableSet S := hΔ.compl.preimage measurable_snd
  have hmap0 : (law.map (fun ω ↦ (P ω, (Bbar ω, Bbar ω)))) S = 0 := by
    rw [Measure.map_apply_of_aemeasurable (hP.prodMk (hBbar.prodMk hBbar)) hS]
    have hpre : (fun ω ↦ (P ω, (Bbar ω, Bbar ω))) ⁻¹' S = ∅ := by ext ω; simp [S, Δ]
    rw [hpre, measure_empty]
  have hcomp0 : ((law.map P) ⊗ₘ condDistrib (fun ω ↦ (Bbar ω, Bbar ω)) P law) S = 0 := by
    rwa [compProd_map_condDistrib hP (hBbar.prodMk hBbar)]
  rw [Measure.compProd_apply hS] at hcomp0
  have hae_compl : ∀ᵐ p ∂(law.map P),
      condDistrib (fun ω ↦ (Bbar ω, Bbar ω)) P law p Δᶜ = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_coe _ hΔ.compl)).mp hcomp0
  have hae_dirac : ∀ᵐ p ∂(law.map P), ∃ x₀ : E, κ p = Measure.dirac x₀ := by
    filter_upwards [hkd, hae_compl] with p hp_eq hp_c
    have hprod_c : (κ p).prod (κ p) Δᶜ = 0 := by
      have : (κ ×ₖ κ) p = (κ p).prod (κ p) := Kernel.prod_apply κ κ p
      rw [← this, ← hp_eq]; exact hp_c
    have hpart := measure_add_measure_compl hΔ (μ := (κ p).prod (κ p))
    rw [measure_univ, hprod_c, add_zero] at hpart
    exact exists_dirac_of_prod_diag_eq_one hpart
  let emb : E → ℝ := embeddingReal E
  have hemb : MeasurableEmbedding emb := measurableEmbedding_embeddingReal E
  let φ : E → ℝ := Real.arctan ∘ emb
  have hφ_meas : Measurable φ := Real.continuous_arctan.measurable.comp hemb.measurable
  let xdef : E := ⟨0, effectiveOfWeight 0 0⟩
  let ψ_real : ℝ → E := fun r ↦ if hr : ∃ x : E, emb x = r then hr.choose else xdef
  have hψ_real_emb : ∀ x : E, ψ_real (emb x) = x := fun x ↦ by
    have hx : ∃ x' : E, emb x' = emb x := ⟨x, rfl⟩
    dsimp only [ψ_real]
    rw [dite_eq_left hx]
    exact hemb.injective hx.choose_spec
  have hψ_real_meas : Measurable ψ_real := by
    intro s hs
    have hpre : ψ_real ⁻¹' s =
        (emb '' s) ∪ (if xdef ∈ s then (Set.range emb)ᶜ else ∅) := by
      ext r
      by_cases hr : ∃ x : E, emb x = r
      · obtain ⟨x, rfl⟩ := hr
        rw [Set.mem_preimage, hψ_real_emb x]
        constructor
        · intro hx; exact Or.inl ⟨x, hx, rfl⟩
        · rintro (⟨y, hy, hyx⟩ | h2)
          · exact hemb.injective hyx ▸ hy
          · split_ifs at h2
            · exact absurd ⟨x, rfl⟩ h2
            · simp at h2
      · have hnotr : r ∉ Set.range emb := hr
        simp only [Set.mem_preimage, ψ_real, dite_eq_right hr, Set.mem_union, Set.mem_image]
        constructor
        · intro hx; right; simp [hx, hnotr]
        · rintro (⟨x, _, hxr⟩ | h2)
          · exact absurd ⟨x, hxr⟩ hr
          · split_ifs at h2 with hmem
            · exact hmem
            · simp at h2
    rw [hpre]
    refine MeasurableSet.union (hemb.measurableSet_image.mpr hs) ?_
    split_ifs
    · exact hemb.measurableSet_range.compl
    · exact MeasurableSet.empty
  have htan_meas : Measurable Real.tan := by
    rw [show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  let ψ : ℝ → E := ψ_real ∘ Real.tan
  have hψ_meas : Measurable ψ := hψ_real_meas.comp htan_meas
  have hψφ : ∀ x : E, ψ (φ x) = x := fun x ↦ by
    simp only [ψ, φ, Function.comp_apply, Real.tan_arctan, hψ_real_emb]
  let g : (X → ℝ) → ℝ := fun p ↦ ∫ x : E, φ x ∂(κ p)
  have hg_meas : Measurable g :=
    ((hφ_meas.stronglyMeasurable.comp_measurable
        (measurable_fst : Measurable (Prod.fst : E × (X → ℝ) → E))).integral_kernel_prod_left
      (κ := κ) (f := fun (x : E) (_ : X → ℝ) ↦ φ x)).measurable
  let F : (X → ℝ) → E := ψ ∘ g
  have hF_meas : Measurable F := hψ_meas.comp hg_meas
  refine ⟨F, hF_meas, ?_⟩
  let T : Set ((X → ℝ) × E) := {px : (X → ℝ) × E | px.2 ≠ F px.1}
  have hT : MeasurableSet T :=
    (measurableSet_eq_fun measurable_snd (hF_meas.comp measurable_fst)).compl
  have hker_null : ∀ᵐ p ∂(law.map P), (κ p) (Prod.mk p ⁻¹' T) = 0 := by
    filter_upwards [hae_dirac] with p ⟨x₀, hx₀⟩
    have hFp : F p = x₀ := by
      simp only [F, Function.comp_apply, g, hx₀, integral_dirac, hψφ]
    change (κ p) {x : E | x ≠ F p} = 0
    rw [hx₀, hFp, show {x : E | x ≠ x₀} = ({x₀} : Set E)ᶜ from rfl,
      Measure.dirac_apply' _ (measurableSet_singleton x₀).compl]
    simp
  have hcomp_null : ((law.map P) ⊗ₘ κ) T = 0 := by
    rw [Measure.compProd_apply hT]
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hT)).mpr hker_null
  have hlaw_null : law {ω : Ω | Bbar ω ≠ F (P ω)} = 0 := by
    have heq : {ω : Ω | Bbar ω ≠ F (P ω)} = (fun ω ↦ (P ω, Bbar ω)) ⁻¹' T := by
      ext ω; simp [T]
    rw [heq, ← Measure.map_apply_of_aemeasurable (hP.prodMk hBbar) hT,
      ← compProd_map_condDistrib hP hBbar]
    exact hcomp_null
  exact ae_iff.mpr hlaw_null

/-- **Universal CMI almost-sure converse on general probability spaces**: if `P` and `B` are
measurable on `(Ω, law)` and `InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law
= 0` for every standard-Borel target `Y`, then `effectiveBoundary P B =ᵐ[law] F ∘ P` for a
measurable `F : (X → ℝ) → TotalEffectiveBoundary X`. -/
theorem ae_determined_of_forall_condMutualInfoRV_eq_zero {X : Type u} {Ω' : Type v}
    [Fintype X] [MeasurableSpace Ω'] {P B : Ω' → X → ℝ} {law : Measure Ω'}
    [IsProbabilityMeasure law] (hP : Measurable P) (hB : Measurable B)
    (hall : ∀ (δ : Type u) [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
      (Y : Ω' → δ), Measurable Y →
      InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0) :
    ∃ F : (X → ℝ) → TotalEffectiveBoundary X,
      Measurable F ∧ effectiveBoundary P B =ᵐ[law] F ∘ P :=
  ae_determined_of_condMutualInfoRV_self_eq_zero hP.aemeasurable hB.aemeasurable
    (hall (TotalEffectiveBoundary X) (effectiveBoundary P B) (measurable_effectiveBoundary hP hB))

/-- **Countable full-support converse**: when `law {ω} > 0` for every case `ω` on a countable case
space, `InformationTheory.condMutualInfoRV (effectiveBoundary P B) (effectiveBoundary P B) P law
= 0` implies pointwise `IsForwardDetermined P B`. -/
theorem isForwardDetermined_of_condMutualInfoRV_self_eq_zero {X : Type*} [Fintype X]
    [Countable Ω] [MeasurableSingletonClass Ω]
    {P B : Ω → X → ℝ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hpos : ∀ ω : Ω, 0 < law {ω})
    (h0 : InformationTheory.condMutualInfoRV (effectiveBoundary P B)
      (effectiveBoundary P B) P law = 0) :
    IsForwardDetermined P B := by
  obtain ⟨F, _, hae⟩ := ae_determined_of_condMutualInfoRV_self_eq_zero
    (measurable_of_countable P).aemeasurable (measurable_of_countable B).aemeasurable h0
  have hpt : ∀ ω : Ω, effectiveBoundary P B ω = F (P ω) := fun ω ↦ by
    by_contra hne
    have hle : law {ω} ≤ law {ω' : Ω | ¬effectiveBoundary P B ω' = (F ∘ P) ω'} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [ae_iff.mp hae, nonpos_iff_eq_zero] at hle
    exact (hpos ω).ne' hle
  rw [isForwardDetermined_iff_effectiveBoundary_eq]
  intro ω₁ ω₂ hP
  rw [hpt ω₁, hpt ω₂, hP]

/-- **Universal CMI converse on countable full-support spaces**: if `law {ω} > 0` for every case
`ω` and `InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0` for every
standard-Borel target `Y`, then `IsForwardDetermined P B`. -/
theorem isForwardDetermined_of_forall_condMutualInfoRV_eq_zero {X : Type u} {Ω' : Type v}
    [Fintype X] [MeasurableSpace Ω'] [Countable Ω'] [MeasurableSingletonClass Ω']
    {P B : Ω' → X → ℝ} {law : Measure Ω'} [IsProbabilityMeasure law]
    (hpos : ∀ ω : Ω', 0 < law {ω})
    (hall : ∀ (δ : Type u) [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
      (Y : Ω' → δ), Measurable Y →
      InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0) :
    IsForwardDetermined P B :=
  isForwardDetermined_of_condMutualInfoRV_self_eq_zero hpos
    (hall (TotalEffectiveBoundary X) (effectiveBoundary P B) (measurable_of_countable _))

/-- **Equivalence under countable full support (Remark 25)**: when every case in a countable space
has positive probability under `law`, `IsForwardDetermined P B` holds if and only if
`InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0` for every standard-Borel
target `Y`. -/
theorem isForwardDetermined_iff_forall_condMutualInfoRV_eq_zero {X : Type u} {Ω' : Type v}
    [Fintype X] [MeasurableSpace Ω'] [Countable Ω'] [MeasurableSingletonClass Ω']
    {P B : Ω' → X → ℝ} {law : Measure Ω'} [IsProbabilityMeasure law]
    (hpos : ∀ ω : Ω', 0 < law {ω}) :
    IsForwardDetermined P B ↔
      ∀ (δ : Type u) [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ] (Y : Ω' → δ),
        Measurable Y →
        InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0 :=
  ⟨fun hdet _ _ _ _ _ hY ↦ condMutualInfoRV_eq_zero_of_isForwardDetermined
      (measurable_of_countable P) (measurable_of_countable B) hY.aemeasurable hdet,
    isForwardDetermined_of_forall_condMutualInfoRV_eq_zero hpos⟩

/-- **Atomless continuous positive-CMI witness (Remark 25)**: on `Ω = ℝ × Bool` equipped with
the continuous uniform product law `(volume.restrict (Set.Icc 0 1)).prod uniformBoolMeasure`,
every fiber `P⁻¹({p})` has measure zero (so `law.map P` is atomless and any singleton-fiber sum
vanishes identically), yet `InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law > 0`
strictly. -/
theorem exists_atomless_pos_condMutualInfoRV :
    ∃ (P B : (ℝ × Bool) → Fin 2 → ℝ) (Y : (ℝ × Bool) → Bool)
      (law : Measure (ℝ × Bool)) (_ : IsProbabilityMeasure law),
      Measurable P ∧ Measurable B ∧ Measurable Y ∧
        (∀ ω, IsProbDist (P ω)) ∧ (∀ ω x, 0 < B ω x) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        (∀ p : Fin 2 → ℝ, law (P ⁻¹' {p}) = 0) ∧
        0 < InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law := by
  let t : ℝ → ℝ := fun r ↦ 1 / 4 + (1 / 2) * min 1 (max 0 r)
  let P : (ℝ × Bool) → Fin 2 → ℝ := fun ω ↦ ![t ω.1, 1 - t ω.1]
  let B : (ℝ × Bool) → Fin 2 → ℝ := fun ω ↦ if ω.2 then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
  let Y : (ℝ × Bool) → Bool := Prod.snd
  let μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμI_prob : IsProbabilityMeasure μI := ⟨by simp [μI]⟩
  let law : Measure (ℝ × Bool) := μI.prod InformationTheory.uniformBoolMeasure
  have ht_meas : Measurable t :=
    (continuous_const.add (continuous_const.mul
      (continuous_const.min (continuous_const.max continuous_id)))).measurable
  have hP_meas : Measurable P := by
    refine Measurable.of_eval fun i ↦ ?_
    fin_cases i <;> dsimp [P]
    · exact ht_meas.comp measurable_fst
    · exact measurable_const.sub (ht_meas.comp measurable_fst)
  have hB_meas : Measurable B :=
    Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const measurable_const
  have ht_bounds : ∀ r : ℝ, 1 / 4 ≤ t r ∧ t r ≤ 3 / 4 := fun r ↦ by
    have h0 : 0 ≤ min 1 (max 0 r) := le_min zero_le_one (le_max_left 0 r)
    have h1 : min 1 (max 0 r) ≤ 1 := min_le_left 1 _
    dsimp only [t]; constructor <;> linarith
  have hP_prob : ∀ ω : ℝ × Bool, IsProbDist (P ω) := fun ω ↦ by
    rw [isProbDist_iff, Fin.sum_univ_two]
    obtain ⟨hlo, hhi⟩ := ht_bounds ω.1
    exact ⟨fun i ↦ by fin_cases i <;> dsimp [P] <;> linarith, by norm_num [P]⟩
  have hB_pos : ∀ ω x, 0 < B ω x := fun ω x ↦ by
    cases h : ω.2 <;> fin_cases x <;> norm_num [B, h]
  have hZ : ∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]
    obtain ⟨hlo, hhi⟩ := ht_bounds ω.1
    cases h : ω.2 <;> norm_num [P, B, h] <;> nlinarith
  have hfiber_zero : ∀ p : Fin 2 → ℝ, law (P ⁻¹' {p}) = 0 := fun p ↦ by
    let r₀ : ℝ := 2 * (p 0 - 1 / 4)
    have hsub : P ⁻¹' {p} ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ⊆ ({r₀} : Set ℝ) ×ˢ Set.univ := by
      rintro ⟨r, b⟩ ⟨hrp, hrI, _⟩
      refine ⟨?_, trivial⟩
      have hp0 : t r = p 0 := congr_fun hrp 0
      dsimp only [t] at hp0
      rw [max_eq_right hrI.1, min_eq_right hrI.2] at hp0
      simp only [Set.mem_singleton_iff, r₀]; linarith
    have hcomp : law ((Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Bool))ᶜ) = 0 := by
      have hμI_univ : μI (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by simp [μI]
      rw [show (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Bool))ᶜ =
          (Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ by ext ⟨a, b⟩; simp,
        Measure.prod_prod, hμI_univ, zero_mul]
    have hsdiff : P ⁻¹' {p} \ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Bool)) ⊆
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Bool))ᶜ := fun _ h ↦ h.2
    rw [← measure_inter_add_sdiff (P ⁻¹' {p})
        (measurableSet_Icc.prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set Bool))),
      measure_mono_null hsdiff hcomp, add_zero]
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod]
    have hμI_r0 : μI {r₀} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
    simp [hμI_r0]
  let ψ : TotalEffectiveBoundary (Fin 2) → Bool := fun q ↦
    if q.1 1 * totalDBCI q 0 < q.1 0 * totalDBCI q 1 then true else false
  have hψ : Measurable ψ := by
    have h0 : Measurable fun q : TotalEffectiveBoundary (Fin 2) ↦ q.1 1 * totalDBCI q 0 :=
      ((measurable_pi_apply (1 : Fin 2)).comp measurable_totalEffectiveFst).mul
        ((measurable_pi_apply (0 : Fin 2)).comp measurable_totalDBCI)
    have h1 : Measurable fun q : TotalEffectiveBoundary (Fin 2) ↦ q.1 0 * totalDBCI q 1 :=
      ((measurable_pi_apply (0 : Fin 2)).comp measurable_totalEffectiveFst).mul
        ((measurable_pi_apply (1 : Fin 2)).comp measurable_totalDBCI)
    exact Measurable.ite (measurableSet_lt h0 h1) measurable_const measurable_const
  have hψ_eq : ψ ∘ effectiveBoundary P B = Y := by
    funext ⟨r, b⟩
    obtain ⟨hlo, hhi⟩ := ht_bounds r
    simp only [Function.comp_apply, ψ, effectiveBoundary_fst, totalDBCI_effectiveBoundary, Y]
    cases b <;> norm_num [P, B, dbciOperator_apply, Fin.sum_univ_two]
    · have hD : 0 < t r * 2 + (1 - t r) := by linarith
      field_simp; linarith
    · have hD : 0 < t r + (1 - t r) * 2 := by linarith
      field_simp; linarith
  have hind : Y ⟂ᵢ[law] P := by
    have h0 : (Prod.snd : ℝ × Bool → Bool) ⟂ᵢ[law] (Prod.fst : ℝ × Bool → ℝ) :=
      (ProbabilityTheory.indepFun_prod (μ := μI) (ν := InformationTheory.uniformBoolMeasure)
        measurable_id measurable_id).symm
    let pfun : ℝ → Fin 2 → ℝ := fun r ↦ ![t r, 1 - t r]
    have hpfun : Measurable pfun := by
      refine Measurable.of_eval fun i ↦ ?_
      fin_cases i <;> dsimp [pfun]
      · exact ht_meas
      · exact measurable_const.sub ht_meas
    exact h0.comp measurable_id hpfun
  have hmi_diag : InformationTheory.mutualInfoRV Y Y law = ENNReal.ofReal (Real.log 2) := by
    have hmapY : law.map Y = InformationTheory.uniformBoolMeasure := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hdiag : (law.map fun ω ↦ (Y ω, Y ω)) = InformationTheory.diagonalBoolMeasure := by
      rw [show (fun ω : ℝ × Bool ↦ (Y ω, Y ω)) = (fun b : Bool ↦ (b, b)) ∘ Y from rfl,
        ← Measure.map_map (by fun_prop) measurable_snd, hmapY,
        InformationTheory.diagonalBoolMeasure_def]
    rw [InformationTheory.mutualInfoRV_def, hdiag, InformationTheory.mutualInfo_diagonalBoolMeasure]
  have hpos_cmi : 0 < InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law := by
    refine (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).trans_le ?_
    calc
      ENNReal.ofReal (Real.log 2) = InformationTheory.mutualInfoRV Y Y law := hmi_diag.symm
      _ ≤ InformationTheory.condMutualInfoRV Y Y P law :=
        InformationTheory.mutualInfoRV_le_condMutualInfoRV_of_indepFun
          measurable_snd.aemeasurable measurable_snd.aemeasurable hP_meas.aemeasurable hind
      _ ≤ InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law := by
        nth_rw 2 [← hψ_eq]
        simpa only [Function.id_comp] using
          InformationTheory.condMutualInfoRV_comp_le measurable_snd.aemeasurable
            (measurable_effectiveBoundary hP_meas hB_meas).aemeasurable hP_meas.aemeasurable
            measurable_id hψ
  exact ⟨P, B, Y, law, inferInstance, hP_meas, hB_meas, measurable_snd, hP_prob, hB_pos, hZ,
    hfiber_zero, hpos_cmi⟩

end GeneralConditionalMutualInfo

section FiberConditionalMutualInfo

variable {Ω α β γ : Type*} [MeasurableSpace Ω]

/-- Fiber conditional probability law $\mathrm{law}(\cdot \mid W = w)$ obtained by normalizing the
restriction of `law` to the fiber $W^{-1}(\{w\})$ (discrete-conditioning specialization). -/
@[expose]
def fiberCondMeasure (law : Measure Ω) (W : Ω → γ) (w : γ) : Measure Ω :=
  (law (W ⁻¹' {w}))⁻¹ • law.restrict (W ⁻¹' {w})

/-- Definitional unfolding of `fiberCondMeasure`. -/
lemma fiberCondMeasure_def (law : Measure Ω) (W : Ω → γ) (w : γ) :
    fiberCondMeasure law W w = (law (W ⁻¹' {w}))⁻¹ • law.restrict (W ⁻¹' {w}) :=
  rfl

/-- `fiberCondMeasure` is absolutely continuous with respect to `law`. -/
lemma fiberCondMeasure_absolutelyContinuous (law : Measure Ω) (W : Ω → γ) (w : γ) :
    fiberCondMeasure law W w ≪ law :=
  Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous

/-- When `law` is a probability measure and `law (W ⁻¹' {w}) ≠ 0`, `fiberCondMeasure law W w` is a
probability measure. -/
lemma isProbabilityMeasure_fiberCondMeasure (law : Measure Ω) [IsProbabilityMeasure law]
    (W : Ω → γ) {w : γ} (hw : law (W ⁻¹' {w}) ≠ 0) :
    IsProbabilityMeasure (fiberCondMeasure law W w) where
  measure_univ := by
    rw [fiberCondMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hw (measure_ne_top law _)

/-- Under `fiberCondMeasure law W w`, `W ω = w` almost everywhere whenever the fiber $W^{-1}(\{w\})$
is measurable. -/
lemma ae_fiberCondMeasure_eq (law : Measure Ω) {W : Ω → γ} {w : γ}
    (hm : MeasurableSet (W ⁻¹' {w})) :
    (fun ω ↦ W ω) =ᵐ[fiberCondMeasure law W w] fun _ ↦ w := by
  rw [Filter.EventuallyEq, ae_iff, fiberCondMeasure_def, smul_apply, smul_eq_mul]
  have hsub : {a | ¬W a = w} = (W ⁻¹' {w})ᶜ := by ext a; simp
  rw [hsub, Measure.restrict_apply hm.compl, Set.compl_inter_self, measure_empty, mul_zero]

/-- Discrete-conditioning fiber-sum mutual information $I(U; V \mid W)$ on a measurable probability
space `(Ω, law)`: $\sum_w \mathrm{law}(W^{-1}(\{w\})) \cdot
I_{\mathrm{law}(\cdot \mid W = w)}(U; V)$. This formula coincides with
`InformationTheory.condMutualInfoRV` whenever `law.map W` is discrete/atomic (including all
countable `Ω` and countable `γ`), while vanishing on atomless continuous components of `law.map W`.
-/
@[expose]
def condMutualInfoENN [MeasurableSpace α] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (law : Measure Ω) : ℝ≥0∞ :=
  ∑' w : γ, law (W ⁻¹' {w}) * InformationTheory.mutualInfoRV U V (fiberCondMeasure law W w)

/-- Definitional unfolding of `condMutualInfoENN`. -/
lemma condMutualInfoENN_def [MeasurableSpace α] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (law : Measure Ω) :
    condMutualInfoENN U V W law =
      ∑' w : γ, law (W ⁻¹' {w}) * InformationTheory.mutualInfoRV U V (fiberCondMeasure law W w) :=
  rfl

/-- Symmetry of `condMutualInfoENN` in its first two arguments on probability spaces. -/
theorem condMutualInfoENN_comm [MeasurableSpace α] [MeasurableSpace β]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hU : AEMeasurable U law) (hV : AEMeasurable V law) :
    condMutualInfoENN U V W law = condMutualInfoENN V U W law := by
  rw [condMutualInfoENN_def, condMutualInfoENN_def]
  refine tsum_congr fun w ↦ ?_
  by_cases hw : law (W ⁻¹' {w}) = 0
  · simp [hw]
  · have : IsProbabilityMeasure (fiberCondMeasure law W w) :=
      isProbabilityMeasure_fiberCondMeasure law W hw
    have hac := fiberCondMeasure_absolutelyContinuous law W w
    rw [InformationTheory.mutualInfoRV_comm (hU.mono_ac hac) (hV.mono_ac hac)]

private lemma mutualInfoRV_congr_right [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {U : Ω → α} {V₁ V₂ : Ω → β} (hV : V₁ =ᵐ[μ] V₂) :
    InformationTheory.mutualInfoRV U V₁ μ = InformationTheory.mutualInfoRV U V₂ μ := by
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
  congr 1
  exact Measure.map_congr (Filter.Eventually.mono hV fun ω h ↦ by simp [h])

private lemma sampleCondMutualInfo_eq_fiber_of_ne_zero
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hU : AEMeasurable U law) (hV : AEMeasurable V law) (hW : AEMeasurable W law)
    {w : γ} (hw : law (W ⁻¹' {w}) ≠ 0) :
    InformationTheory.sampleCondMutualInfo U V W law w =
      InformationTheory.mutualInfoRV U V (fiberCondMeasure law W w) := by
  rw [InformationTheory.sampleCondMutualInfo_def, InformationTheory.mutualInfoRV_def]
  congr 1
  have : IsProbabilityMeasure (fiberCondMeasure law W w) :=
    isProbabilityMeasure_fiberCondMeasure law W hw
  have hUV : AEMeasurable (fun ω ↦ (U ω, V ω)) law := hU.prodMk hV
  have hUV_f : AEMeasurable (fun ω ↦ (U ω, V ω)) (fiberCondMeasure law W w) :=
    hUV.mono_ac (fiberCondMeasure_absolutelyContinuous law W w)
  have hmap_w : (law.map W) {w} = law (W ⁻¹' {w}) :=
    Measure.map_apply_of_aemeasurable hW (measurableSet_singleton w)
  ext s hs
  have hprod_eq := congrArg (fun μ : Measure (γ × α × β) ↦ μ ({w} ×ˢ s))
    (compProd_map_condDistrib hW hUV)
  rw [Measure.compProd_apply ((measurableSet_singleton w).prod hs),
    Measure.map_apply_of_aemeasurable (hW.prodMk hUV) ((measurableSet_singleton w).prod hs)]
    at hprod_eq
  have hL : (∫⁻ z, condDistrib (fun ω ↦ (U ω, V ω)) W law z (Prod.mk z ⁻¹' ({w} ×ˢ s))
        ∂(law.map W)) =
      law (W ⁻¹' {w}) * condDistrib (fun ω ↦ (U ω, V ω)) W law w s := by
    have hfun : (fun z : γ ↦
          condDistrib (fun ω ↦ (U ω, V ω)) W law z (Prod.mk z ⁻¹' ({w} ×ˢ s))) =
        Set.indicator {w} (fun z ↦ condDistrib (fun ω ↦ (U ω, V ω)) W law z s) := by
      ext z
      by_cases hz : z = w
      · subst hz; simp [Set.indicator_of_mem]
      · have hpre : Prod.mk z ⁻¹' ({w} ×ˢ s) = ∅ := by ext xy; simp [hz]
        rw [hpre, measure_empty, Set.indicator_of_notMem (show z ∉ ({w} : Set γ) from hz)]
    rw [hfun, lintegral_indicator (measurableSet_singleton w), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe _ hs),
      smul_eq_mul, hmap_w, mul_comm]
  have hR : law ((fun ω ↦ (W ω, (U ω, V ω))) ⁻¹' ({w} ×ˢ s)) =
      law.restrict (W ⁻¹' {w}) ((fun ω ↦ (U ω, V ω)) ⁻¹' s) := by
    have hpre : (fun ω ↦ (W ω, (U ω, V ω))) ⁻¹' ({w} ×ˢ s) =
        (fun ω ↦ (U ω, V ω)) ⁻¹' s ∩ W ⁻¹' {w} := by
      ext ω; simp [and_comm]
    rw [hpre, Measure.restrict_apply₀
      ((hUV.mono_ac Measure.restrict_le_self.absolutelyContinuous).nullMeasurableSet_preimage hs)]
  rw [hL, hR] at hprod_eq
  have hmul := congrArg ((law (W ⁻¹' {w}))⁻¹ * ·) hprod_eq
  rw [← mul_assoc, ENNReal.inv_mul_cancel hw (measure_ne_top law _), one_mul] at hmul
  rw [Measure.map_apply_of_aemeasurable hUV_f hs, fiberCondMeasure_def, smul_apply, smul_eq_mul]
  exact hmul

/-- **Exact coincidence on countable codomains**: whenever the conditioning space `γ` is countable
with measurable singletons, `condMutualInfoENN` agrees identically with
`InformationTheory.condMutualInfoRV`. -/
theorem condMutualInfoENN_eq_condMutualInfoRV_of_countable_codomain
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hU : AEMeasurable U law) (hV : AEMeasurable V law) (hW : AEMeasurable W law) :
    condMutualInfoENN U V W law = InformationTheory.condMutualInfoRV U V W law := by
  rw [InformationTheory.condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hU hV hW,
    lintegral_countable', condMutualInfoENN_def]
  refine tsum_congr fun w ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hW (measurableSet_singleton w), mul_comm]
  by_cases hw : law (W ⁻¹' {w}) = 0
  · simp [hw]
  · rw [sampleCondMutualInfo_eq_fiber_of_ne_zero hU hV hW hw]

/-- **Exact coincidence on countable probability spaces**: when `Ω` is countable with measurable
singletons (and singletons in `γ` are measurable), `condMutualInfoENN` agrees identically with
`InformationTheory.condMutualInfoRV` without requiring `γ` itself to be countable. -/
theorem condMutualInfoENN_eq_condMutualInfoRV
    [Countable Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (law : Measure Ω) [IsProbabilityMeasure law] :
    condMutualInfoENN U V W law = InformationTheory.condMutualInfoRV U V W law := by
  have hU : AEMeasurable U law := (measurable_of_countable U).aemeasurable
  have hV : AEMeasurable V law := (measurable_of_countable V).aemeasurable
  have hW : Measurable W := measurable_of_countable W
  rw [InformationTheory.condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hU hV hW.aemeasurable]
  let W₀ : Ω → Set.range W := Set.rangeFactorization W
  have hW₀ : Measurable W₀ := measurable_of_countable W₀
  have : Countable (Set.range W) := (Set.countable_range W).to_subtype
  have hmapW : law.map W = (law.map W₀).map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe hW₀]; rfl
  rw [hmapW, lintegral_map InformationTheory.measurable_sampleCondMutualInfo
      measurable_subtype_coe, lintegral_countable', condMutualInfoENN_def]
  have hsupp : Function.support
      (fun w : γ ↦ law (W ⁻¹' {w}) * InformationTheory.mutualInfoRV U V
        (fiberCondMeasure law W w)) ⊆ Set.range W := by
    intro w hw; by_contra hnot
    have hpre : W ⁻¹' {w} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; exact fun h ↦ hnot ⟨ω, h⟩
    exact hw (by simp [hpre])
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun ⟨w, hw_mem⟩ ↦ ?_
  have hpre_eq : W₀ ⁻¹' {(⟨w, hw_mem⟩ : Set.range W)} = W ⁻¹' {w} := by
    ext ω; simp [W₀, Subtype.ext_iff]
  rw [Measure.map_apply hW₀ (measurableSet_singleton _), hpre_eq, mul_comm]
  by_cases hw : law (W ⁻¹' {w}) = 0
  · simp [hw]
  · rw [sampleCondMutualInfo_eq_fiber_of_ne_zero hU hV hW.aemeasurable hw]

/-- **Remark (Informational reading)**: on any measurable probability space `(Ω, law)` with
measurable forward boundary `P`, backward boundary `B`, and strictly positive overlap, the
discrete-conditioning mutual information `condMutualInfoENN` carried by
`D = dbciOperator (P ω) (B ω)` beyond `P` equals that carried by `effectiveBoundary P B` for every
measurable random variable `Y`. -/
theorem condMutualInfoENN_dbci_eq_effective {X δ : Type*} [Fintype X] [MeasurableSpace δ]
    {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hB : Measurable B) (hY : Measurable Y)
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) :
    condMutualInfoENN Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law =
      condMutualInfoENN Y (effectiveBoundary P B) P law := by
  rw [condMutualInfoENN_def, condMutualInfoENN_def]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : law (P ⁻¹' {p}) = 0
  · simp [hp]
  · have hprob : IsProbabilityMeasure (fiberCondMeasure law P p) :=
      isProbabilityMeasure_fiberCondMeasure law P hp
    have hae : P =ᵐ[fiberCondMeasure law P p] fun _ ↦ p :=
      ae_fiberCondMeasure_eq law (hP (measurableSet_singleton p))
    let f_p : (X → ℝ) → TotalEffectiveBoundary X :=
      fun d ↦ totalEffectiveMk p (effectiveOfOutput p d)
    have hf_p : Measurable f_p :=
      (measurable_totalEffectiveMk p).comp (measurable_effectiveOfOutput p)
    have hD_meas : Measurable fun ω ↦ dbciOperator (P ω) (B ω) := by
      refine Measurable.of_eval fun x ↦ ?_
      have hnum : Measurable fun ω ↦ P ω x * B ω x :=
        ((measurable_pi_apply x).comp hP).mul ((measurable_pi_apply x).comp hB)
      have hden : Measurable fun ω ↦ ∑ y : X, P ω y * B ω y :=
        Finset.measurable_sum _ fun y _ ↦
          ((measurable_pi_apply y).comp hP).mul ((measurable_pi_apply y).comp hB)
      simp only [dbciOperator_apply]
      exact hnum.div hden
    have hBbar_aeEq : effectiveBoundary P B =ᵐ[fiberCondMeasure law P p]
        (totalEffectiveMk p ∘ effectiveOfWeight p ∘ B) :=
      Filter.Eventually.mono hae fun ω hω ↦ by rw [effectiveBoundary_def, hω]; rfl
    have hBbar_meas_fiber : Measurable (totalEffectiveMk p ∘ effectiveOfWeight p ∘ B) :=
      (measurable_totalEffectiveMk p).comp ((measurable_effectiveOfWeight p).comp hB)
    have hBbar_ae : AEMeasurable (effectiveBoundary P B) (fiberCondMeasure law P p) :=
      hBbar_meas_fiber.aemeasurable.congr hBbar_aeEq.symm
    have hD_eq : (fun ω ↦ dbciOperator (P ω) (B ω)) = totalDBCI ∘ effectiveBoundary P B :=
      funext fun ω ↦ (totalDBCI_effectiveBoundary P B ω).symm
    have hf_p_eq : (f_p ∘ fun ω ↦ dbciOperator (P ω) (B ω)) =ᵐ[fiberCondMeasure law P p]
        effectiveBoundary P B := by
      refine Filter.Eventually.mono hae fun ω hω ↦ ?_
      dsimp only at hω
      have hZp : 0 < ∑ y : X, p y * B ω y := by simpa only [hω] using hZ ω
      change totalEffectiveMk p (effectiveOfOutput p (dbciOperator (P ω) (B ω))) =
        effectiveBoundary P B ω
      rw [hω, effectiveOfOutput_dbciOperator hZp, ← hω]
      rfl
    have hle1 : InformationTheory.mutualInfoRV Y (fun ω ↦ dbciOperator (P ω) (B ω))
          (fiberCondMeasure law P p) ≤
        InformationTheory.mutualInfoRV Y (effectiveBoundary P B) (fiberCondMeasure law P p) := by
      rw [hD_eq]
      simpa only [Function.id_comp] using
        InformationTheory.mutualInfoRV_comp_le hY.aemeasurable hBbar_ae measurable_id
          measurable_totalDBCI
    have hle2 : InformationTheory.mutualInfoRV Y (effectiveBoundary P B)
          (fiberCondMeasure law P p) ≤
        InformationTheory.mutualInfoRV Y (fun ω ↦ dbciOperator (P ω) (B ω))
          (fiberCondMeasure law P p) := by
      rw [← mutualInfoRV_congr_right hf_p_eq]
      simpa only [Function.id_comp] using
        InformationTheory.mutualInfoRV_comp_le hY.aemeasurable hD_meas.aemeasurable measurable_id
          hf_p
    congr 1
    exact le_antisymm hle1 hle2

private lemma mutualInfoRV_const_right_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → α} {V : Ω → β}
    (hU : AEMeasurable U μ) (c : β) (hV : V =ᵐ[μ] fun _ ↦ c) :
    InformationTheory.mutualInfoRV U V μ = 0 := by
  rw [mutualInfoRV_congr_right hV,
    InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hU aemeasurable_const]
  exact ProbabilityTheory.indepFun_const_right U c

/-- Under `IsForwardDetermined P B`, `condMutualInfoENN Y (effectiveBoundary P B) P law = 0` for
every measurable random variable `Y`. -/
theorem condMutualInfoENN_eq_zero_of_isForwardDetermined {X δ : Type*} [Fintype X]
    [MeasurableSpace δ] {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hY : Measurable Y) (hdet : IsForwardDetermined P B) :
    condMutualInfoENN Y (effectiveBoundary P B) P law = 0 := by
  rw [condMutualInfoENN_def]
  refine tsum_eq_zero_iff.mpr fun p ↦ ?_
  by_cases hp : law (P ⁻¹' {p}) = 0
  · simp [hp]
  · have hprob : IsProbabilityMeasure (fiberCondMeasure law P p) :=
      isProbabilityMeasure_fiberCondMeasure law P hp
    obtain ⟨ω₀, hω₀⟩ : (P ⁻¹' {p}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hp (by simp [h])
    have hBbar_ae : effectiveBoundary P B =ᵐ[fiberCondMeasure law P p]
        fun _ ↦ effectiveBoundary P B ω₀ :=
      Filter.Eventually.mono (ae_fiberCondMeasure_eq law (hP (measurableSet_singleton p)))
        fun ω hω ↦ ((isForwardDetermined_iff_effectiveBoundary_eq P B).mp hdet)
          ω ω₀ (hω.trans hω₀.symm)
    simp [mutualInfoRV_const_right_ae
      (hY.aemeasurable.mono_ac (fiberCondMeasure_absolutelyContinuous law P p))
      (effectiveBoundary P B ω₀) hBbar_ae]

/-- Under `IsForwardDetermined P B`, `condMutualInfoENN Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law
= 0` for every measurable random variable `Y`. -/
theorem condMutualInfoENN_dbci_eq_zero_of_isForwardDetermined {X δ : Type*} [Fintype X]
    [MeasurableSpace δ] {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hY : Measurable Y) (hdet : IsForwardDetermined P B) :
    condMutualInfoENN Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law = 0 := by
  rw [condMutualInfoENN_def]
  refine tsum_eq_zero_iff.mpr fun p ↦ ?_
  by_cases hp : law (P ⁻¹' {p}) = 0
  · simp [hp]
  · have hprob : IsProbabilityMeasure (fiberCondMeasure law P p) :=
      isProbabilityMeasure_fiberCondMeasure law P hp
    obtain ⟨ω₀, hω₀⟩ : (P ⁻¹' {p}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hp (by simp [h])
    have hD_ae : (fun ω ↦ dbciOperator (P ω) (B ω)) =ᵐ[fiberCondMeasure law P p]
        fun _ ↦ dbciOperator (P ω₀) (B ω₀) :=
      Filter.Eventually.mono (ae_fiberCondMeasure_eq law (hP (measurableSet_singleton p)))
        fun ω hω ↦ by
          have hBbar := ((isForwardDetermined_iff_effectiveBoundary_eq P B).mp hdet)
            ω ω₀ (hω.trans hω₀.symm)
          dsimp only; rw [← totalDBCI_effectiveBoundary, ← totalDBCI_effectiveBoundary, hBbar]
    simp [mutualInfoRV_const_right_ae
      (hY.aemeasurable.mono_ac (fiberCondMeasure_absolutelyContinuous law P p))
      (dbciOperator (P ω₀) (B ω₀)) hD_ae]

/-- When `P` is injective on a measurable probability space `(Ω, law)`, `condMutualInfoENN Y
(effectiveBoundary P B) P law = 0` for every measurable target `Y`. -/
theorem condMutualInfoENN_eq_zero_of_injective {X δ : Type*} [Fintype X]
    [MeasurableSpace δ] {P B : Ω → X → ℝ} {Y : Ω → δ}
    {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hY : Measurable Y) (hinj : Function.Injective P) :
    condMutualInfoENN Y (effectiveBoundary P B) P law = 0 :=
  condMutualInfoENN_eq_zero_of_isForwardDetermined hP hY (isForwardDetermined_of_injective B hinj)

/-- **Almost-sure converse on countable spaces**: on a countable measurable case space `Ω` with
measurable singletons, if `condMutualInfoENN (effectiveBoundary P B) (effectiveBoundary P B) P law =
0`, then `effectiveBoundary P B` coincides `law`-almost everywhere with a function of `P`. -/
theorem ae_determined_of_condMutualInfoENN_self_eq_zero {X : Type*} [Fintype X]
    [Countable Ω] [MeasurableSingletonClass Ω]
    {P B : Ω → X → ℝ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y)
    (h0 : condMutualInfoENN (effectiveBoundary P B) (effectiveBoundary P B) P law = 0) :
    ∃ F : (X → ℝ) → TotalEffectiveBoundary X, effectiveBoundary P B =ᵐ[law] F ∘ P := by
  have _ := hZ
  rw [condMutualInfoENN_eq_condMutualInfoRV] at h0
  obtain ⟨F, _, hae⟩ := ae_determined_of_condMutualInfoRV_self_eq_zero
    (measurable_of_countable P).aemeasurable (measurable_of_countable B).aemeasurable h0
  exact ⟨F, hae⟩

/-- **Countable full-support converse**: when `law {ω} > 0` for every case `ω` on a countable case
space, `condMutualInfoENN (effectiveBoundary P B) (effectiveBoundary P B) P law = 0` implies
pointwise `IsForwardDetermined P B`. -/
theorem isForwardDetermined_of_condMutualInfoENN_self_eq_zero {X : Type*} [Fintype X]
    [Countable Ω] [MeasurableSingletonClass Ω]
    {P B : Ω → X → ℝ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) (hpos : ∀ ω : Ω, 0 < law {ω})
    (h0 : condMutualInfoENN (effectiveBoundary P B) (effectiveBoundary P B) P law = 0) :
    IsForwardDetermined P B := by
  have _ := hZ
  rw [condMutualInfoENN_eq_condMutualInfoRV] at h0
  exact isForwardDetermined_of_condMutualInfoRV_self_eq_zero hpos h0

/-- **Universal CMI converse on countable full-support spaces**: if `law {ω} > 0` for every case
`ω` and `condMutualInfoENN Y (effectiveBoundary P B) P law = 0` for every measurable target `Y`,
then `IsForwardDetermined P B`. -/
theorem isForwardDetermined_of_forall_condMutualInfoENN_eq_zero {X : Type u} {Ω' : Type v}
    [Fintype X] [MeasurableSpace Ω'] [Countable Ω'] [MeasurableSingletonClass Ω']
    {P B : Ω' → X → ℝ} {law : Measure Ω'} [IsProbabilityMeasure law]
    (hZ : ∀ ω : Ω', 0 < ∑ y : X, P ω y * B ω y) (hpos : ∀ ω : Ω', 0 < law {ω})
    (hall : ∀ (δ : Type u) [MeasurableSpace δ] (Y : Ω' → δ), Measurable Y →
      condMutualInfoENN Y (effectiveBoundary P B) P law = 0) :
    IsForwardDetermined P B :=
  isForwardDetermined_of_condMutualInfoENN_self_eq_zero hZ hpos
    (hall (TotalEffectiveBoundary X) (effectiveBoundary P B) (measurable_of_countable _))

/-- **Equivalence under countable full support**: when every case in a countable space has positive
probability under `law`, `IsForwardDetermined P B` holds if and only if
`condMutualInfoENN Y (effectiveBoundary P B) P law = 0` for every measurable target `Y`. -/
theorem isForwardDetermined_iff_forall_condMutualInfoENN_eq_zero {X : Type u} {Ω' : Type v}
    [Fintype X] [MeasurableSpace Ω'] [Countable Ω'] [MeasurableSingletonClass Ω']
    {P B : Ω' → X → ℝ} {law : Measure Ω'} [IsProbabilityMeasure law]
    (hZ : ∀ ω : Ω', 0 < ∑ y : X, P ω y * B ω y) (hpos : ∀ ω : Ω', 0 < law {ω}) :
    IsForwardDetermined P B ↔
      ∀ (δ : Type u) [MeasurableSpace δ] (Y : Ω' → δ), Measurable Y →
        condMutualInfoENN Y (effectiveBoundary P B) P law = 0 :=
  ⟨fun hdet _ _ _ hY ↦ condMutualInfoENN_eq_zero_of_isForwardDetermined
      (measurable_of_countable P) hY hdet,
    isForwardDetermined_of_forall_condMutualInfoENN_eq_zero hZ hpos⟩

private lemma uniformBoolProd_singleton (p : Bool × Bool) :
    (InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) {p} =
      (4 : ℝ≥0∞)⁻¹ := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    InformationTheory.uniformBoolMeasure_singleton,
    InformationTheory.uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma condMutualInfoENN_constP_eq {α : Type*} [MeasurableSpace α]
    {U : (Bool × Bool) → α} {V : (Bool × Bool) → TotalEffectiveBoundary (Fin 2)}
    (p₀ : Fin 2 → ℝ) :
    condMutualInfoENN U V (fun _ ↦ p₀)
        (InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) =
      InformationTheory.mutualInfoRV U V
        (InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) := by
  let law := InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
  have hP0 : (fun _ : Bool × Bool ↦ p₀) ⁻¹' {p₀} = Set.univ := by ext ω; simp
  have hfiber : fiberCondMeasure law (fun _ : Bool × Bool ↦ p₀) p₀ = law := by
    rw [fiberCondMeasure_def, hP0, measure_univ, inv_one, one_smul, Measure.restrict_univ]
  rw [condMutualInfoENN_def, tsum_eq_single p₀]
  · rw [hP0, measure_univ, one_mul, hfiber]
  · intro p hp
    have hpre : (fun _ : Bool × Bool ↦ p₀) ⁻¹' {p} = ∅ := by
      ext ω
      simp [hp.symm]
    simp [hpre]

private lemma measurable_totalDBCI_threshold :
    Measurable (fun q : TotalEffectiveBoundary (Fin 2) ↦
      if totalDBCI q 0 < 1 / 2 then true else false) :=
  Measurable.ite
    (measurableSet_Iio.preimage ((measurable_pi_apply (0 : Fin 2)).comp measurable_totalDBCI))
    measurable_const measurable_const

/-- **Non-forward-determined relevance separation**: a single non-forward-determined family on
`Bool × Bool` with strictly positive point masses and two non-constant measurable targets `Y₁, Y₂`,
such that `I(Y₁; \bar{B} \mid P) > 0` while `I(Y₂; \bar{B} \mid P) = 0`. -/
theorem exists_non_forwardDetermined_relevance_separation :
    ∃ (P B : (Bool × Bool) → Fin 2 → ℝ) (Y₁ Y₂ : (Bool × Bool) → Bool)
      (law : Measure (Bool × Bool)),
      IsProbabilityMeasure law ∧ (∀ ω, 0 < law {ω}) ∧
        (∀ ω, IsProbDist (P ω)) ∧ (∀ ω x, 0 < B ω x) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        ¬ IsForwardDetermined P B ∧
        Measurable Y₁ ∧ Measurable Y₂ ∧
        (∃ ω₁ ω₂, Y₁ ω₁ ≠ Y₁ ω₂) ∧ (∃ ω₁ ω₂, Y₂ ω₁ ≠ Y₂ ω₂) ∧
        0 < condMutualInfoENN Y₁ (effectiveBoundary P B) P law ∧
        condMutualInfoENN Y₂ (effectiveBoundary P B) P law = 0 := by
  let p₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : (Bool × Bool) → Fin 2 → ℝ := fun _ ↦ p₀
  let B : (Bool × Bool) → Fin 2 → ℝ := fun ω ↦ if ω.1 then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
  let law : Measure (Bool × Bool) :=
    InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
  have hp₀_prob : IsProbDist p₀ := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [p₀], by norm_num [p₀]⟩
  have hB_pos : ∀ ω x, 0 < B ω x := fun ω x ↦ by
    cases h1 : ω.1 <;> fin_cases x <;> norm_num [B, h1]
  have hZ : ∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]; cases h1 : ω.1 <;> norm_num [P, B, p₀, h1]
  have hnot : ¬ IsForwardDetermined P B := fun hdet ↦ by
    obtain ⟨c, hc, hprop⟩ := hdet (false, false) (true, false) rfl
    have h0 := hprop 0 (by norm_num [P, p₀]); have h1 := hprop 1 (by norm_num [P, p₀])
    simp only [B, ↓reduceIte, Bool.false_eq_true, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    linarith
  let ψ : TotalEffectiveBoundary (Fin 2) → Bool := fun q ↦
    if totalDBCI q 0 < 1 / 2 then true else false
  have hψ_eq : ψ ∘ effectiveBoundary P B = Prod.fst := by
    funext ω; simp only [Function.comp_apply, ψ, totalDBCI_effectiveBoundary]
    cases h1 : ω.1 <;> norm_num [P, B, p₀, h1, dbciOperator_apply, Fin.sum_univ_two]
  have hpos_cmi : 0 < condMutualInfoENN Prod.fst (effectiveBoundary P B) P law := by
    rw [condMutualInfoENN_constP_eq p₀]
    have hdiag : (law.map fun ω ↦ (ω.1, ω.1)) = InformationTheory.diagonalBoolMeasure := by
      have hmap_fst : law.map Prod.fst = InformationTheory.uniformBoolMeasure := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [show (fun ω : Bool × Bool ↦ (ω.1, ω.1)) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst from rfl,
        ← Measure.map_map (by fun_prop) measurable_fst, hmap_fst,
        InformationTheory.diagonalBoolMeasure_def]
    have hmi_diag : InformationTheory.mutualInfoRV Prod.fst (fun ω ↦ ω.1) law =
        ENNReal.ofReal (Real.log 2) := by
      rw [InformationTheory.mutualInfoRV_def, hdiag,
        InformationTheory.mutualInfo_diagonalBoolMeasure]
    refine (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).trans_le ?_
    rw [← hmi_diag, show (fun ω : Bool × Bool ↦ ω.1) = ψ ∘ effectiveBoundary P B from hψ_eq.symm]
    exact InformationTheory.mutualInfoRV_comp_le measurable_fst.aemeasurable
      (measurable_of_countable _).aemeasurable measurable_id measurable_totalDBCI_threshold
  have hzero_cmi : condMutualInfoENN Prod.snd (effectiveBoundary P B) P law = 0 := by
    rw [condMutualInfoENN_constP_eq p₀,
      InformationTheory.mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
        (measurable_of_countable _).aemeasurable]
    let k : Bool → TotalEffectiveBoundary (Fin 2) :=
      fun b ↦ ⟨p₀, effectiveOfWeight p₀ (if b then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3])⟩
    have hind : (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[law] (Prod.fst : Bool × Bool → Bool) :=
      (ProbabilityTheory.indepFun_prod (μ := InformationTheory.uniformBoolMeasure)
        (ν := InformationTheory.uniformBoolMeasure) measurable_id measurable_id).symm
    have hBbar_eq : effectiveBoundary P B = k ∘ Prod.fst := rfl
    rw [hBbar_eq]
    simpa only [Function.id_comp] using hind.comp measurable_id (measurable_of_countable k)
  refine ⟨P, B, Prod.fst, Prod.snd, law, inferInstance, fun p ↦ ?_, fun _ ↦ hp₀_prob, hB_pos,
    hZ, hnot, measurable_fst, measurable_snd, ⟨(false, false), (true, false), by decide⟩,
    ⟨(false, false), (false, true), by decide⟩, hpos_cmi, hzero_cmi⟩
  rw [uniformBoolProd_singleton]; norm_num

/-- **Single-target zero CMI separation**: vanishing of `condMutualInfoENN Y (effectiveBoundary P B)
P law` for a fixed target `Y` does not imply `IsForwardDetermined P B`, even when `law` assigns
strictly positive probability to every case and `Y` is non-constant. -/
theorem exists_single_target_zero_cmi_not_forwardDetermined :
    ∃ (P B : (Bool × Bool) → Fin 2 → ℝ) (Y : (Bool × Bool) → Bool)
      (law : Measure (Bool × Bool)),
      IsProbabilityMeasure law ∧ (∀ ω, 0 < law {ω}) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        Measurable Y ∧ (∃ ω₁ ω₂, Y ω₁ ≠ Y ω₂) ∧
        condMutualInfoENN Y (effectiveBoundary P B) P law = 0 ∧
        ¬ IsForwardDetermined P B := by
  obtain ⟨P, B, _, Y₂, law, hprob, hpos, _, _, hZ, hnot, _, hY₂, _, hY₂_nc, _, hzero⟩ :=
    exists_non_forwardDetermined_relevance_separation
  exact ⟨P, B, Y₂, law, hprob, hpos, hZ, hY₂, hY₂_nc, hzero, hnot⟩

/-- **Null-outlier separation**: when `law` assigns probability zero to an outlier case,
`condMutualInfoENN Y (effectiveBoundary P B) P law = 0` can hold for *every* measurable target `Y`
even though `¬ IsForwardDetermined P B`. -/
theorem exists_null_outlier_universal_zero_cmi_not_forwardDetermined :
    ∃ (P B : Bool → Fin 2 → ℝ) (law : Measure Bool),
      IsProbabilityMeasure law ∧ (∀ ω, IsProbDist (P ω)) ∧ (∀ ω x, 0 < B ω x) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        (∀ (δ : Type) [MeasurableSpace δ] (Y : Bool → δ), Measurable Y →
          condMutualInfoENN Y (effectiveBoundary P B) P law = 0) ∧
        ¬ IsForwardDetermined P B := by
  let p₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : Bool → Fin 2 → ℝ := fun _ ↦ p₀
  let B : Bool → Fin 2 → ℝ := fun ω ↦ if ω then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
  let law : Measure Bool := Measure.dirac false
  have hp₀ : IsProbDist p₀ := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [p₀], by norm_num [p₀]⟩
  have hB_pos : ∀ ω x, 0 < B ω x := fun ω x ↦ by cases ω <;> fin_cases x <;> norm_num [B]
  have hZ : ∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]; cases ω <;> norm_num [P, B, p₀]
  have hall : ∀ (δ : Type) [MeasurableSpace δ] (Y : Bool → δ), Measurable Y →
      condMutualInfoENN Y (effectiveBoundary P B) P law = 0 := fun δ _ Y hY ↦ by
    rw [condMutualInfoENN_def]
    refine tsum_eq_zero_iff.mpr fun p ↦ ?_
    by_cases hp : p = p₀
    · subst hp
      have hpre : P ⁻¹' {p₀} = Set.univ := by ext ω; simp [P]
      have hprob : IsProbabilityMeasure (fiberCondMeasure law P p₀) :=
        isProbabilityMeasure_fiberCondMeasure law P (by simp [law, hpre])
      have hae : effectiveBoundary P B =ᵐ[fiberCondMeasure law P p₀]
          fun _ ↦ effectiveBoundary P B false := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {ω : Bool | ¬effectiveBoundary P B ω = effectiveBoundary P B false} ⊆
            {true} := fun ω hne ↦ by cases ω with | false => exact absurd rfl hne | true => simp
        refine measure_mono_null hsub ?_; simp [fiberCondMeasure_def, law, hpre]
      have hmi : InformationTheory.mutualInfoRV Y (effectiveBoundary P B)
          (fiberCondMeasure law P p₀) = 0 :=
        mutualInfoRV_const_right_ae
          (hY.aemeasurable.mono_ac (fiberCondMeasure_absolutelyContinuous law P p₀))
          (effectiveBoundary P B false) hae
      simp [hmi]
    · have hpre : P ⁻¹' {p} = ∅ := by ext ω; simp [P, Ne.symm hp]
      simp [hpre]
  have hnot : ¬ IsForwardDetermined P B := fun hdet ↦ by
    obtain ⟨c, hc, hprop⟩ := hdet false true rfl
    have h0 := hprop 0 (by norm_num [P, p₀]); have h1 := hprop 1 (by norm_num [P, p₀])
    simp only [B, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    linarith
  exact ⟨P, B, law, inferInstance, fun _ ↦ hp₀, hB_pos, hZ, hall, hnot⟩

/-- **PID pure-synergy witness (Remark 26)**: under a full-support law on `Bool × Bool`, an XOR
target `Y` can be marginally independent of both `P` (`I(Y; P) = 0`) and the unconditioned
backward boundary `B` (`I(Y; B) = 0`) while carrying strictly positive conditional mutual
information `I(Y; \bar{B} \mid P) > 0` (`I(Y; D \mid P) > 0`). -/
theorem exists_xor_synergy_marginal_indep_pos_cmi :
    ∃ (P B : (Bool × Bool) → Fin 2 → ℝ) (Y : (Bool × Bool) → Bool)
      (law : Measure (Bool × Bool)),
      IsProbabilityMeasure law ∧ (∀ ω, 0 < law {ω}) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        InformationTheory.mutualInfoRV Y P law = 0 ∧
        InformationTheory.mutualInfoRV Y B law = 0 ∧
        0 < condMutualInfoENN Y (effectiveBoundary P B) P law ∧
        ¬ IsForwardDetermined P B := by
  let P : (Bool × Bool) → Fin 2 → ℝ := fun ω ↦ if ω.1 then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
  let B : (Bool × Bool) → Fin 2 → ℝ := fun ω ↦ if ω.2 then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
  let Y : (Bool × Bool) → Bool := fun ω ↦ xor ω.1 ω.2
  let law : Measure (Bool × Bool) :=
    InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
  have hZ : ∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]
    cases h1 : ω.1 <;> cases h2 : ω.2 <;> norm_num [P, B, h1, h2]
  let xorPerm : (Bool × Bool) ≃ᵐ (Bool × Bool) :=
    { toFun := fun ω ↦ (ω.1, xor ω.1 ω.2)
      invFun := fun ω ↦ (ω.1, xor ω.1 ω.2)
      left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hlaw_xor : law.map xorPerm = law := by
    refine Measure.ext_of_singleton fun p ↦ ?_
    rw [MeasurableEquiv.map_apply, show xorPerm ⁻¹' {p} = {xorPerm.symm p} by
      ext ω; simp [← xorPerm.eq_symm_apply], uniformBoolProd_singleton, uniformBoolProd_singleton]
  have hlaw_swap : law.map Prod.swap = law := by
    refine Measure.ext_of_singleton fun p ↦ ?_
    rw [Measure.map_apply measurable_swap (measurableSet_singleton p),
      show Prod.swap ⁻¹' {p} = {p.swap} by ext ω; simp [Prod.swap_eq_iff_eq_swap],
      uniformBoolProd_singleton, uniformBoolProd_singleton]
  have hmapY : law.map Y = InformationTheory.uniformBoolMeasure := by
    rw [show Y = Prod.snd ∘ xorPerm from rfl, ← Measure.map_map measurable_snd xorPerm.measurable,
      hlaw_xor, Measure.map_snd_prod, measure_univ, one_smul]
  have hind_fst : Y ⟂ᵢ[law] (Prod.fst : Bool × Bool → Bool) := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_of_countable _).aemeasurable measurable_fst.aemeasurable]
    have hmapFst : law.map (Prod.fst : Bool × Bool → Bool) =
        InformationTheory.uniformBoolMeasure := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hpair : law.map (fun ω ↦ (Y ω, ω.1)) = law := by
      rw [show (fun ω : Bool × Bool ↦ (Y ω, ω.1)) = Prod.swap ∘ xorPerm from rfl,
        ← Measure.map_map measurable_swap xorPerm.measurable, hlaw_xor, hlaw_swap]
    rw [hpair, hmapY, hmapFst]
  have hind_snd : Y ⟂ᵢ[law] (Prod.snd : Bool × Bool → Bool) := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_of_countable _).aemeasurable measurable_snd.aemeasurable]
    have hmapSnd : law.map (Prod.snd : Bool × Bool → Bool) =
        InformationTheory.uniformBoolMeasure := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    let xorSwap : (Bool × Bool) ≃ᵐ (Bool × Bool) :=
      { toFun := fun ω ↦ (xor ω.1 ω.2, ω.2)
        invFun := fun ω ↦ (xor ω.1 ω.2, ω.2)
        left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ }
    have hpair : law.map (fun ω ↦ (Y ω, ω.2)) = law := by
      rw [show (fun ω ↦ (Y ω, ω.2)) = (xorSwap : (Bool × Bool) → (Bool × Bool)) from rfl]
      refine Measure.ext_of_singleton fun p ↦ ?_
      rw [MeasurableEquiv.map_apply, show xorSwap ⁻¹' {p} = {xorSwap.symm p} by
        ext ω; simp [← xorSwap.eq_symm_apply], uniformBoolProd_singleton, uniformBoolProd_singleton]
    rw [hpair, hmapY, hmapSnd]
  have hmi_P : InformationTheory.mutualInfoRV Y P law = 0 := by
    rw [InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable]
    let fP : Bool → Fin 2 → ℝ := fun b ↦ if b then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
    change Y ⟂ᵢ[law] (fP ∘ Prod.fst)
    simpa only [Function.id_comp] using hind_fst.comp measurable_id (measurable_of_countable fP)
  have hmi_B : InformationTheory.mutualInfoRV Y B law = 0 := by
    rw [InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable]
    let fB : Bool → Fin 2 → ℝ := fun b ↦ if b then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
    change Y ⟂ᵢ[law] (fB ∘ Prod.snd)
    simpa only [Function.id_comp] using hind_snd.comp measurable_id (measurable_of_countable fB)
  have hpos_cmi : 0 < condMutualInfoENN Y (effectiveBoundary P B) P law := by
    let pT : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    have hpreT : P ⁻¹' {pT} = {ω : Bool × Bool | ω.1 = true} := by
      ext ⟨a, b⟩
      cases a
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, P, pT, Bool.false_eq_true, ↓reduceIte,
          Set.mem_ofPred_eq, iff_false]
        intro h; have h0 := congr_fun h 0; norm_num at h0
      · simp [P, pT]
    have hlawT : law (P ⁻¹' {pT}) = (2 : ℝ≥0∞)⁻¹ := by
      rw [hpreT, show {ω : Bool × Bool | ω.1 = true} = ({true} : Set Bool) ×ˢ Set.univ by
        ext ⟨a, b⟩; simp, Measure.prod_prod, InformationTheory.uniformBoolMeasure_singleton,
        measure_univ, mul_one]
    let μT := fiberCondMeasure law P pT
    have hprobT : IsProbabilityMeasure μT :=
      isProbabilityMeasure_fiberCondMeasure law P (by rw [hlawT]; simp)
    have hμT_map : μT.map (fun ω ↦ (Y ω, !ω.2)) = InformationTheory.diagonalBoolMeasure := by
      refine Measure.ext_of_singleton fun q ↦ ?_
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton q)]
      have hsub : (fun ω : Bool × Bool ↦ (Y ω, !ω.2)) ⁻¹' {q} ∩ (P ⁻¹' {pT}) =
          if q.1 = q.2 then {(true, !q.2)} else ∅ := by
        ext ⟨a, b⟩; rcases q with ⟨q1, q2⟩; rw [hpreT]
        cases a <;> cases b <;> cases q1 <;> cases q2 <;> simp [Y]
      have hmeas_pre : MeasurableSet ((fun ω : Bool × Bool ↦ (Y ω, !ω.2)) ⁻¹' {q}) :=
        measurable_of_countable _ (measurableSet_singleton q)
      rw [show μT ((fun ω ↦ (Y ω, !ω.2)) ⁻¹' {q}) =
          (law (P ⁻¹' {pT}))⁻¹ * law ((fun ω ↦ (Y ω, !ω.2)) ⁻¹' {q} ∩ (P ⁻¹' {pT})) by
        simp [μT, fiberCondMeasure_def, Measure.restrict_apply hmeas_pre],
        hlawT, hsub, InformationTheory.diagonalBoolMeasure_singleton]
      have hmul4 : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
          ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      rcases q with ⟨q1, q2⟩
      cases q1 <;> cases q2
      · simp [inv_inv, show law {(true, true)} = (4 : ℝ≥0∞)⁻¹ from uniformBoolProd_singleton _,
          hmul4]
      · simp
      · simp
      · simp [inv_inv, show law {(true, false)} = (4 : ℝ≥0∞)⁻¹ from uniformBoolProd_singleton _,
          hmul4]
    let ψ : TotalEffectiveBoundary (Fin 2) → Bool := fun q ↦
      if totalDBCI q 0 < 1 / 2 then false else true
    have hψ : Measurable ψ := Measurable.ite
      (measurableSet_Iio.preimage ((measurable_pi_apply (0 : Fin 2)).comp measurable_totalDBCI))
      measurable_const measurable_const
    have hψ_ae : (ψ ∘ effectiveBoundary P B) =ᵐ[μT] fun ω ↦ !ω.2 := by
      refine Filter.Eventually.mono
        (ae_fiberCondMeasure_eq law (measurable_of_countable _ (measurableSet_singleton pT)))
        fun ⟨a, b⟩ ha ↦ ?_
      have ha_true : a = true := by
        cases a
        · simp only [P, pT, Bool.false_eq_true, ↓reduceIte] at ha
          have h0 := congr_fun ha 0; norm_num at h0
        · rfl
      subst ha_true
      simp only [Function.comp_apply, ψ, totalDBCI_effectiveBoundary]
      cases b <;> norm_num [P, B, dbciOperator_apply, Fin.sum_univ_two]
    have hmi_diag : InformationTheory.mutualInfoRV Y (fun ω ↦ !ω.2) μT =
        ENNReal.ofReal (Real.log 2) := by
      rw [InformationTheory.mutualInfoRV_def, hμT_map,
        InformationTheory.mutualInfo_diagonalBoolMeasure]
    have hmiT_pos : 0 < law (P ⁻¹' {pT}) *
        InformationTheory.mutualInfoRV Y (effectiveBoundary P B) μT := by
      have hterm_pos : 0 < InformationTheory.mutualInfoRV Y (effectiveBoundary P B) μT := by
        refine (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).trans_le ?_
        rw [← hmi_diag, ← mutualInfoRV_congr_right hψ_ae]
        simpa only [Function.id_comp] using
          InformationTheory.mutualInfoRV_comp_le (measurable_of_countable _).aemeasurable
            (measurable_of_countable _).aemeasurable measurable_id hψ
      rw [hlawT]
      exact ENNReal.mul_pos (by simp) hterm_pos.ne'
    rw [condMutualInfoENN_def]
    exact lt_of_lt_of_le hmiT_pos (le_tsum
      (fun w ↦ law (P ⁻¹' {w}) * InformationTheory.mutualInfoRV Y (effectiveBoundary P B)
        (fiberCondMeasure law P w)) pT)
  have hnot : ¬ IsForwardDetermined P B := fun hdet ↦ by
    obtain ⟨c, hc, hprop⟩ := hdet (true, false) (true, true) rfl
    have h0 := hprop 0 (by norm_num [P])
    have h1 := hprop 1 (by norm_num [P])
    simp only [B, ↓reduceIte, Bool.false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  refine ⟨P, B, Y, law, inferInstance, fun p ↦ ?_, hZ, hmi_P, hmi_B, hpos_cmi, hnot⟩
  rw [uniformBoolProd_singleton]; norm_num

/-- **Non-forward-determined relevance separation (`InformationTheory.condMutualInfoRV`)**:
a single non-forward-determined family on `Bool × Bool` with strictly positive point masses and two
non-constant measurable targets `Y₁, Y₂`, such that `condMutualInfoRV Y₁ (effectiveBoundary P B)
P law > 0` while `condMutualInfoRV Y₂ (effectiveBoundary P B) P law = 0`. -/
theorem exists_non_forwardDetermined_relevance_separation_condMutualInfoRV :
    ∃ (P B : (Bool × Bool) → Fin 2 → ℝ) (Y₁ Y₂ : (Bool × Bool) → Bool)
      (law : Measure (Bool × Bool)) (_ : IsProbabilityMeasure law),
      (∀ ω, 0 < law {ω}) ∧ (∀ ω, IsProbDist (P ω)) ∧ (∀ ω x, 0 < B ω x) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧ ¬ IsForwardDetermined P B ∧
        Measurable Y₁ ∧ Measurable Y₂ ∧
        (∃ ω₁ ω₂, Y₁ ω₁ ≠ Y₁ ω₂) ∧ (∃ ω₁ ω₂, Y₂ ω₁ ≠ Y₂ ω₂) ∧
        0 < InformationTheory.condMutualInfoRV Y₁ (effectiveBoundary P B) P law ∧
        InformationTheory.condMutualInfoRV Y₂ (effectiveBoundary P B) P law = 0 := by
  obtain ⟨P, B, Y₁, Y₂, law, hprob, hpos, hP, hB, hZ, hnot, hY₁, hY₂, hY₁_nc, hY₂_nc, h1, h0⟩ :=
    exists_non_forwardDetermined_relevance_separation
  rw [condMutualInfoENN_eq_condMutualInfoRV] at h1 h0
  exact ⟨P, B, Y₁, Y₂, law, hprob, hpos, hP, hB, hZ, hnot, hY₁, hY₂, hY₁_nc, hY₂_nc, h1, h0⟩

/-- **Single-target zero CMI separation (`InformationTheory.condMutualInfoRV`)**: vanishing of
`InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law` for a fixed target `Y` does not
imply `IsForwardDetermined P B`, even under positive point masses and non-constant `Y`. -/
theorem exists_single_target_zero_cmi_not_forwardDetermined_condMutualInfoRV :
    ∃ (P B : (Bool × Bool) → Fin 2 → ℝ) (Y : (Bool × Bool) → Bool)
      (law : Measure (Bool × Bool)) (_ : IsProbabilityMeasure law),
      (∀ ω, 0 < law {ω}) ∧ (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        Measurable Y ∧ (∃ ω₁ ω₂, Y ω₁ ≠ Y ω₂) ∧
        InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0 ∧
        ¬ IsForwardDetermined P B := by
  obtain ⟨P, B, _, Y₂, law, hprob, hpos, _, _, hZ, hnot, _, hY₂, _, hY₂_nc, _, h0⟩ :=
    exists_non_forwardDetermined_relevance_separation_condMutualInfoRV
  exact ⟨P, B, Y₂, law, hprob, hpos, hZ, hY₂, hY₂_nc, h0, hnot⟩

/-- **Null-outlier separation (`InformationTheory.condMutualInfoRV`)**: when `law` assigns zero mass
to an outlier case, `InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0` holds
for *every* standard-Borel target `Y` even though `¬ IsForwardDetermined P B`. -/
theorem exists_null_outlier_universal_zero_cmi_not_forwardDetermined_condMutualInfoRV :
    ∃ (P B : Bool → Fin 2 → ℝ) (law : Measure Bool) (_ : IsProbabilityMeasure law),
      (∀ ω, IsProbDist (P ω)) ∧ (∀ ω x, 0 < B ω x) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        (∀ (δ : Type) [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ] (Y : Bool → δ),
          Measurable Y →
          InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law = 0) ∧
        ¬ IsForwardDetermined P B := by
  obtain ⟨P, B, law, hprob, hP, hB, hZ, hall, hnot⟩ :=
    exists_null_outlier_universal_zero_cmi_not_forwardDetermined
  refine ⟨P, B, law, hprob, hP, hB, hZ, ?_, hnot⟩
  intro δ _ _ _ Y hY
  rw [← condMutualInfoENN_eq_condMutualInfoRV]
  exact hall δ Y hY

/-- **PID pure-synergy witness (`InformationTheory.condMutualInfoRV`)**: under a full-support law
on `Bool × Bool`, an XOR target `Y` can be marginally independent of both `P` and `B` while carrying
strictly positive `InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law`. -/
theorem exists_xor_synergy_marginal_indep_pos_cmi_condMutualInfoRV :
    ∃ (P B : (Bool × Bool) → Fin 2 → ℝ) (Y : (Bool × Bool) → Bool)
      (law : Measure (Bool × Bool)) (_ : IsProbabilityMeasure law),
      (∀ ω, 0 < law {ω}) ∧ (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        InformationTheory.mutualInfoRV Y P law = 0 ∧
        InformationTheory.mutualInfoRV Y B law = 0 ∧
        0 < InformationTheory.condMutualInfoRV Y (effectiveBoundary P B) P law ∧
        ¬ IsForwardDetermined P B := by
  obtain ⟨P, B, Y, law, hprob, hpos, hZ, hP, hB, hpos_cmi, hnot⟩ :=
    exists_xor_synergy_marginal_indep_pos_cmi
  rw [condMutualInfoENN_eq_condMutualInfoRV] at hpos_cmi
  exact ⟨P, B, Y, law, hprob, hpos, hZ, hP, hB, hpos_cmi, hnot⟩

private lemma nonempty_of_isProbabilityMeasure (law : Measure Ω) [IsProbabilityMeasure law] :
    Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : law Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

/-- **Finite-alphabet bridge to `InformationTheory.condMutualInfoRVReal`**: on an arbitrary
measurable probability space `(Ω, law)` where `P`, `D = dbciOperator (P ω) (B ω)`, and
`effectiveBoundary P B` factor through finite measurable indexings `idxP`, `idxD`, `idxB` (with
injective decoding on `idxD` and `idxB`), `I_ℝ(Y; idxD | idxP) = I_ℝ(Y; idxB | idxP)`. -/
theorem condMutualInfoRVReal_dbci_eq_effective {X ιP ιD ιB ιY : Type*} [Fintype X]
    [Fintype ιP] [MeasurableSpace ιP] [MeasurableSingletonClass ιP]
    [Fintype ιD] [MeasurableSpace ιD] [MeasurableSingletonClass ιD]
    [Fintype ιB] [MeasurableSpace ιB] [MeasurableSingletonClass ιB]
    [Fintype ιY] [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {P B : Ω → X → ℝ} {Y : Ω → ιY} {law : Measure Ω} [IsProbabilityMeasure law]
    {idxP : Ω → ιP} {idxD : Ω → ιD} {idxB : Ω → ιB}
    {φP : ιP → (X → ℝ)} {φD : ιD → (X → ℝ)} {φB : ιB → TotalEffectiveBoundary X}
    (hidxP : Measurable idxP) (hidxD : Measurable idxD) (hidxB : Measurable idxB)
    (hY : Measurable Y)
    (hφD : Function.Injective φD) (hφB : Function.Injective φB)
    (hP_eq : ∀ ω : Ω, P ω = φP (idxP ω))
    (hD_eq : ∀ ω : Ω, dbciOperator (P ω) (B ω) = φD (idxD ω))
    (hB_eq : ∀ ω : Ω, effectiveBoundary P B ω = φB (idxB ω))
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) :
    InformationTheory.condMutualInfoRVReal Y idxD idxP law =
      InformationTheory.condMutualInfoRVReal Y idxB idxP law := by
  classical
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure law
  let toB : ιD × ιP → ιB := fun dp ↦
    if h : ∃ ω : Ω, (idxD ω, idxP ω) = dp then idxB h.choose else idxB ω₀
  let toD : ιB × ιP → ιD := fun bp ↦
    if h : ∃ ω : Ω, (idxB ω, idxP ω) = bp then idxD h.choose else idxD ω₀
  have htoB : ∀ ω : Ω, (toB (idxD ω, idxP ω), idxP ω) = (idxB ω, idxP ω) := fun ω ↦ by
    have hex : ∃ ω' : Ω, (idxD ω', idxP ω') = (idxD ω, idxP ω) := ⟨ω, rfl⟩
    dsimp only [toB]; rw [dite_eq_left hex]; congr 1
    have hd : idxD hex.choose = idxD ω := congrArg Prod.fst hex.choose_spec
    have hp : idxP hex.choose = idxP ω := congrArg Prod.snd hex.choose_spec
    have hP_c : P hex.choose = P ω := by rw [hP_eq, hp, ← hP_eq]
    have hD_c : dbciOperator (P hex.choose) (B hex.choose) = dbciOperator (P ω) (B ω) := by
      rw [hD_eq, hd, ← hD_eq]
    exact hφB (by
      rw [← hB_eq, effectiveBoundary_eq_of_dbciOperator_eq hP_c hD_c (hZ _) (hZ _), hB_eq])
  have htoD : ∀ ω : Ω, (toD (idxB ω, idxP ω), idxP ω) = (idxD ω, idxP ω) := fun ω ↦ by
    have hex : ∃ ω' : Ω, (idxB ω', idxP ω') = (idxB ω, idxP ω) := ⟨ω, rfl⟩
    dsimp only [toD]; rw [dite_eq_left hex]; congr 1
    have hb : idxB hex.choose = idxB ω := congrArg Prod.fst hex.choose_spec
    have hBbar_c : effectiveBoundary P B hex.choose = effectiveBoundary P B ω := by
      rw [hB_eq, hb, ← hB_eq]
    have hD_c : dbciOperator (P hex.choose) (B hex.choose) = dbciOperator (P ω) (B ω) := by
      rw [← totalDBCI_effectiveBoundary, ← totalDBCI_effectiveBoundary, hBbar_c]
    exact hφD (by rw [← hD_eq, hD_c, hD_eq])
  have hle1 : InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxD ω, idxP ω)) law ≤
      InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxB ω, idxP ω)) law := by
    rw [show (fun ω ↦ (idxB ω, idxP ω)) = (fun dp : ιD × ιP ↦ (toB dp, dp.2)) ∘
        fun ω ↦ (idxD ω, idxP ω) from (funext htoB).symm]
    exact InformationTheory.condEntropyRVReal_le_comp_right hY.aemeasurable
      (hidxD.aemeasurable.prodMk hidxP.aemeasurable) .of_discrete
  have hle2 : InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxB ω, idxP ω)) law ≤
      InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxD ω, idxP ω)) law := by
    rw [show (fun ω ↦ (idxD ω, idxP ω)) = (fun bp : ιB × ιP ↦ (toD bp, bp.2)) ∘
        fun ω ↦ (idxB ω, idxP ω) from (funext htoD).symm]
    exact InformationTheory.condEntropyRVReal_le_comp_right hY.aemeasurable
      (hidxB.aemeasurable.prodMk hidxP.aemeasurable) .of_discrete
  rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub
      hY.aemeasurable hidxD.aemeasurable hidxP.aemeasurable,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub
      hY.aemeasurable hidxB.aemeasurable hidxP.aemeasurable,
    le_antisymm hle1 hle2]

/-- Under `IsForwardDetermined P B`, finite-alphabet conditional mutual information
`InformationTheory.condMutualInfoRVReal Y idxB idxP law` vanishes. -/
theorem condMutualInfoRVReal_eq_zero_of_isForwardDetermined {X ιP ιB ιY : Type*}
    [Fintype ιP] [MeasurableSpace ιP] [MeasurableSingletonClass ιP]
    [Fintype ιB] [MeasurableSpace ιB] [MeasurableSingletonClass ιB]
    [Fintype ιY] [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {P B : Ω → X → ℝ} {Y : Ω → ιY} {law : Measure Ω} [IsProbabilityMeasure law]
    {idxP : Ω → ιP} {idxB : Ω → ιB}
    {φP : ιP → (X → ℝ)} {φB : ιB → TotalEffectiveBoundary X}
    (hidxP : Measurable idxP) (hidxB : Measurable idxB) (hY : Measurable Y)
    (hφB : Function.Injective φB)
    (hP_eq : ∀ ω : Ω, P ω = φP (idxP ω))
    (hB_eq : ∀ ω : Ω, effectiveBoundary P B ω = φB (idxB ω))
    (hdet : IsForwardDetermined P B) :
    InformationTheory.condMutualInfoRVReal Y idxB idxP law = 0 := by
  classical
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure law
  let toB : ιP → ιB := fun p ↦ if h : ∃ ω : Ω, idxP ω = p then idxB h.choose else idxB ω₀
  have htoB : ∀ ω : Ω, (idxB ω, idxP ω) = (toB (idxP ω), idxP ω) := fun ω ↦ by
    have hex : ∃ ω' : Ω, idxP ω' = idxP ω := ⟨ω, rfl⟩
    dsimp only [toB]; rw [dite_eq_left hex]; congr 1
    have hP_c : P ω = P hex.choose := by rw [hP_eq ω, hP_eq hex.choose, hex.choose_spec]
    have hBbar_c : effectiveBoundary P B ω = effectiveBoundary P B hex.choose :=
      (isForwardDetermined_iff_effectiveBoundary_eq P B).mp hdet ω hex.choose hP_c
    exact hφB (by rw [← hB_eq, hBbar_c, hB_eq])
  have hle1 : InformationTheory.condEntropyRVReal Y idxP law ≤
      InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxB ω, idxP ω)) law := by
    rw [show (fun ω ↦ (idxB ω, idxP ω)) = (fun p : ιP ↦ (toB p, p)) ∘ idxP from funext htoB]
    exact InformationTheory.condEntropyRVReal_le_comp_right hY.aemeasurable hidxP.aemeasurable
      .of_discrete
  have hle2 : InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxB ω, idxP ω)) law ≤
      InformationTheory.condEntropyRVReal Y idxP law :=
    InformationTheory.condEntropyRVReal_prod_right_le hY.aemeasurable hidxB.aemeasurable
      hidxP.aemeasurable
  rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub
      hY.aemeasurable hidxB.aemeasurable hidxP.aemeasurable,
    le_antisymm hle1 hle2, sub_self]

end FiberConditionalMutualInfo

end Papers.arxiv_2609_27120
