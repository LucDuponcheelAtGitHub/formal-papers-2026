module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharang M. Sriramu, Lampros Gavalakis,
   Ioannis Kontoyiannis, Aaron B. Wagner, "Polarization on Bounded Euclidean Spaces and More
   General Compact Groups", arXiv:2610.32760 (v1), https://arxiv.org/abs/2610.32760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32760.ChannelTree
public import Papers.arxiv_2610_32760.PolarMatrix

import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Synthetic Polar Subchannel Identification and Target Identity

This module identifies the conditional differential entropy `-h(U_i | U_1^{i-1}, X^N)` of each
synthetic polar subchannel under `polarTransform` with the binary channel tree node `-h(W_{b^n})`,
establishes the target identity (Equation (26)) equating `Pr(I_n ≥ ε)` to the fraction of
unpolarized subchannels, and proves chain-rule conservation of average subchannel entropy.

## Main declarations

- `Papers.arxiv_2610_32760.Channel.Rel`: input-space measurable equivalence of channels.
- `Papers.arxiv_2610_32760.polarPrefixJoint`, `Papers.arxiv_2610_32760.polarSubchannel`,
  `Papers.arxiv_2610_32760.polarSubchannel_rel_treeChannel`: recursive identification of the
  `i`-th synthetic polar subchannel `(U_i | U_1^{i-1}, Z^{2^n})` with `W_{b^n}`.
- `Papers.arxiv_2610_32760.jointPrefixMeasure`,
  `Papers.arxiv_2610_32760.jointSubchannel`,
  `Papers.arxiv_2610_32760.jointSubchannel_negEntropy_eq_treeChannel`: identification of the
  `i`-th subchannel `(U_i | U_1^{i-1}, X^N)` with `W_{b^n}`.
- `Papers.arxiv_2610_32760.target_prob_eq_card_div`: the target identity (Equation (26))
  equating `Pr(I_n ≥ ε)` to the fraction of subchannels with `-h(U_i | U_1^{i-1}, X^N) ≥ ε`.
- `Papers.arxiv_2610_32760.sum_jointSubchannel_negEntropy`: chain-rule conservation of average
  subchannel conditional differential entropy across all `2^n` indices.

## Source correspondence

Corresponds to `template_ITW_2027.tex`, Sections III–V:
- Equation (26): `Papers.arxiv_2610_32760.target_prob_eq_card_div`.
- Equation (71) & Section V chain-rule average entropy:
  `Papers.arxiv_2610_32760.sum_jointSubchannel_negEntropy`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set MeasurableSpace
open scoped ENNReal NNReal ProbabilityTheory BigOperators

namespace Papers.arxiv_2610_32760

open scoped Papers.arxiv_2610_32760 Papers.arxiv_2610_32760.Channel

universe u u₁ u₂ u₃ v

section ChannelRel

/-- Two channels `W₁, W₂` taking values in `Y` are measurably equivalent if their joint
input-output laws are related by a measurable equivalence of their input spaces. -/
@[expose, nolint defsWithUnderscore]
def Channel.Rel {Y : Type v} [MeasurableSpace Y]
    (W₁ : Channel.{u₁, v} Y) (W₂ : Channel.{u₂, v} Y) : Prop :=
  ∃ e : W₁.Input ≃ᵐ W₂.Input,
    W₂.jointMeasure = W₁.jointMeasure.map (e.prodCongr (MeasurableEquiv.refl Y))

theorem Channel.Rel.refl {Y : Type v} [MeasurableSpace Y] (W : Channel.{u, v} Y) :
    Channel.Rel W W :=
  ⟨MeasurableEquiv.refl W.Input, by
    have hid : (MeasurableEquiv.refl W.Input).prodCongr (MeasurableEquiv.refl Y) =
        MeasurableEquiv.refl (W.Input × Y) := by
      ext ⟨z, y⟩ <;> rfl
    rw [hid]
    exact Measure.map_id.symm⟩

theorem Channel.Rel.trans {Y : Type v} [MeasurableSpace Y]
    {W₁ : Channel.{u₁, v} Y} {W₂ : Channel.{u₂, v} Y} {W₃ : Channel.{u₃, v} Y}
    (h12 : Channel.Rel W₁ W₂) (h23 : Channel.Rel W₂ W₃) :
    Channel.Rel W₁ W₃ := by
  rcases h12 with ⟨e1, he1⟩
  rcases h23 with ⟨e2, he2⟩
  refine ⟨e1.trans e2, ?_⟩
  rw [he2, he1, Measure.map_map (e2.prodCongr (MeasurableEquiv.refl Y)).measurable
    (e1.prodCongr (MeasurableEquiv.refl Y)).measurable]
  rfl

theorem Channel.Rel.condKlDiv_eq {Y : Type v} [AddGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {W₁ : Channel.{u₁, v} Y} {W₂ : Channel.{u₂, v} Y} (h : Channel.Rel W₁ W₂) :
    W₁.condKlDiv = W₂.condKlDiv := by
  rcases h with ⟨e, he⟩
  have hfst : W₂.inputMeasure = W₁.inputMeasure.map e := by
    rw [← Channel.fst_jointMeasure W₂, he]
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply (e.prodCongr (MeasurableEquiv.refl Y)).measurable
      (hs.preimage measurable_fst), Measure.map_apply e.measurable hs,
      ← Channel.fst_jointMeasure W₁, Measure.fst_apply (hs.preimage e.measurable)]
    rfl
  have href : W₂.inputMeasure.prod (Measure.addHaarProbMeasure Y) =
      (W₁.inputMeasure.prod (Measure.addHaarProbMeasure Y)).map
        (e.prodCongr (MeasurableEquiv.refl Y)) := by
    rw [hfst]
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply (e.prodCongr (MeasurableEquiv.refl Y)).measurable (hs.prod ht),
      Measure.map_apply e.measurable hs]
    have hpre : (e.prodCongr (MeasurableEquiv.refl Y)) ⁻¹' (s ×ˢ t) = (e ⁻¹' s) ×ˢ t := rfl
    rw [hpre, Measure.prod_prod]
  rw [Channel.condKlDiv_def, Channel.condKlDiv_def, he, href,
    klDiv_map_measurableEquiv _ _ (e.prodCongr (MeasurableEquiv.refl Y))]

theorem Channel.Rel.entropy_eq {Y : Type v} [AddGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {W₁ : Channel.{u₁, v} Y} {W₂ : Channel.{u₂, v} Y} (h : Channel.Rel W₁ W₂) :
    W₁.entropy = W₂.entropy := by
  rw [Channel.entropy_eq_neg_condKlDiv, Channel.entropy_eq_neg_condKlDiv, h.condKlDiv_eq]

theorem Channel.Rel.negEntropy_eq {Y : Type v} [AddGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {W₁ : Channel.{u₁, v} Y} {W₂ : Channel.{u₂, v} Y} (h : Channel.Rel W₁ W₂) :
    W₁.negEntropy = W₂.negEntropy := by
  rw [Channel.negEntropy_def, Channel.negEntropy_def, h.condKlDiv_eq]

theorem Channel.Rel.symm {Y : Type v} [MeasurableSpace Y]
    {W₁ : Channel.{u₁, v} Y} {W₂ : Channel.{u₂, v} Y} (h : Channel.Rel W₁ W₂) :
    Channel.Rel W₂ W₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, ?_⟩
  rw [he, Measure.map_map (e.symm.prodCongr (MeasurableEquiv.refl Y)).measurable
    (e.prodCongr (MeasurableEquiv.refl Y)).measurable]
  have hid : (⇑(e.symm.prodCongr (MeasurableEquiv.refl Y)) ∘
      ⇑(e.prodCongr (MeasurableEquiv.refl Y))) = id :=
    funext fun p ↦ Prod.ext (e.symm_apply_apply p.1) rfl
  rw [hid, Measure.map_id]

end ChannelRel

section SubchannelSplitting

/-- Measurable equivalence swapping the middle two factors of `(α × β) × (γ × δ)`. -/
@[nolint defsWithUnderscore]
def prodSwapMidEquiv (α β γ δ : Type*)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

/-- Commuting product and composition-product for parallel Markov kernels:
`(μ × ν) ⊗ₘ (κ ∥ₖ η)` is the pushforward of `(μ ⊗ₘ κ) × (ν ⊗ₘ η)` along `prodSwapMidEquiv`. -/
theorem compProd_parallelComp_eq_prod_map {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel α β) (η : Kernel γ δ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (μ.prod ν) ⊗ₘ (κ ∥ₖ η) =
      ((μ ⊗ₘ κ).prod (ν ⊗ₘ η)).map (prodSwapMidEquiv α β γ δ) := by
  let C₁ : Set (Set (α × γ)) := {S | ∃ A₁ A₂, MeasurableSet A₁ ∧ MeasurableSet A₂ ∧ S = A₁ ×ˢ A₂}
  let C₂ : Set (Set (β × δ)) := {T | ∃ B₁ B₂, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ T = B₁ ×ˢ B₂}
  have hgen₁ : MeasurableSpace.generateFrom C₁ = Prod.instMeasurableSpace := by
    have h : C₁ = Set.image2 (· ×ˢ ·) {A₁ | MeasurableSet A₁} {A₂ | MeasurableSet A₂} := by
      ext S
      simp [C₁, Set.mem_image2, eq_comm]
    rw [h]
    exact generateFrom_prod
  have hgen₂ : MeasurableSpace.generateFrom C₂ = Prod.instMeasurableSpace := by
    have h : C₂ = Set.image2 (· ×ˢ ·) {B₁ | MeasurableSet B₁} {B₂ | MeasurableSet B₂} := by
      ext T
      simp [C₂, Set.mem_image2, eq_comm]
    rw [h]
    exact generateFrom_prod
  have hpi₁ : IsPiSystem C₁ := by
    rintro _ ⟨A₁, A₂, hA₁, hA₂, rfl⟩ _ ⟨A₁', A₂', hA₁', hA₂', rfl⟩ _
    exact ⟨A₁ ∩ A₁', A₂ ∩ A₂', hA₁.inter hA₁', hA₂.inter hA₂', Set.prod_inter_prod⟩
  have hpi₂ : IsPiSystem C₂ := by
    rintro _ ⟨B₁, B₂, hB₁, hB₂, rfl⟩ _ ⟨B₁', B₂', hB₁', hB₂', rfl⟩ _
    exact ⟨B₁ ∩ B₁', B₂ ∩ B₂', hB₁.inter hB₁', hB₂.inter hB₂', Set.prod_inter_prod⟩
  have hspan₁ : IsCountablySpanning C₁ :=
    ⟨fun _ ↦ Set.univ ×ˢ Set.univ, fun _ ↦ ⟨Set.univ, Set.univ, .univ, .univ, rfl⟩,
      by ext x; simp⟩
  have hspan₂ : IsCountablySpanning C₂ :=
    ⟨fun _ ↦ Set.univ ×ˢ Set.univ, fun _ ↦ ⟨Set.univ, Set.univ, .univ, .univ, rfl⟩,
      by ext x; simp⟩
  let span : ((μ.prod ν) ⊗ₘ (κ ∥ₖ η)).FiniteSpanningSetsIn (Set.image2 (· ×ˢ ·) C₁ C₂) :=
    { set := fun _ ↦ (Set.univ ×ˢ Set.univ) ×ˢ (Set.univ ×ˢ Set.univ)
      set_mem := fun _ ↦ ⟨Set.univ ×ˢ Set.univ, ⟨Set.univ, Set.univ, .univ, .univ, rfl⟩,
        Set.univ ×ˢ Set.univ, ⟨Set.univ, Set.univ, .univ, .univ, rfl⟩, rfl⟩
      finite := fun _ ↦ measure_lt_top _ _
      spanning := by ext ⟨⟨a, c⟩, ⟨b, d⟩⟩; simp }
  refine Measure.FiniteSpanningSetsIn.ext (generateFrom_eq_prod hgen₁ hgen₂ hspan₁ hspan₂).symm
    (hpi₁.prod hpi₂) span ?_
  rintro _ ⟨_, ⟨A₁, A₂, hA₁, hA₂, rfl⟩, _, ⟨B₁, B₂, hB₁, hB₂, rfl⟩, rfl⟩
  rw [Measure.compProd_apply ((hA₁.prod hA₂).prod (hB₁.prod hB₂)),
    Measure.map_apply (prodSwapMidEquiv α β γ δ).measurable
      ((hA₁.prod hA₂).prod (hB₁.prod hB₂))]
  have hpre : (prodSwapMidEquiv α β γ δ) ⁻¹' ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) =
      (A₁ ×ˢ B₁) ×ˢ (A₂ ×ˢ B₂) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp [prodSwapMidEquiv, and_left_comm, and_assoc]
  rw [hpre, Measure.prod_prod, Measure.compProd_apply (hA₁.prod hB₁),
    Measure.compProd_apply (hA₂.prod hB₂)]
  have hslice : ∀ p : α × γ,
      (κ ∥ₖ η) p (Prod.mk p ⁻¹' ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂))) =
        (A₁.indicator (fun a ↦ κ a B₁) p.1) * (A₂.indicator (fun c ↦ η c B₂) p.2) := by
    intro ⟨a, c⟩
    by_cases ha : a ∈ A₁ <;> by_cases hc : c ∈ A₂
    · have hmk : Prod.mk (a, c) ⁻¹' ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) = B₁ ×ˢ B₂ := by
        ext ⟨b, d⟩
        simp [ha, hc]
      rw [hmk, Kernel.parallelComp_apply, Measure.prod_prod,
        Set.indicator_of_mem ha, Set.indicator_of_mem hc]
    · have hmk : Prod.mk (a, c) ⁻¹' ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) = ∅ := by
        ext ⟨b, d⟩
        simp [hc]
      rw [hmk, measure_empty, Set.indicator_of_notMem hc, mul_zero]
    · have hmk : Prod.mk (a, c) ⁻¹' ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) = ∅ := by
        ext ⟨b, d⟩
        simp [ha]
      rw [hmk, measure_empty, Set.indicator_of_notMem ha, zero_mul]
    · have hmk : Prod.mk (a, c) ⁻¹' ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) = ∅ := by
        ext ⟨b, d⟩
        simp [ha]
      rw [hmk, measure_empty, Set.indicator_of_notMem ha, zero_mul]
  simp_rw [hslice]
  rw [lintegral_prod_mul (μ := μ) (ν := ν)
    ((Kernel.measurable_coe κ hB₁).indicator hA₁).aemeasurable
    ((Kernel.measurable_coe η hB₂).indicator hA₂).aemeasurable]
  congr 1
  · refine lintegral_congr fun a ↦ ?_
    by_cases ha : a ∈ A₁
    · have hmk : Prod.mk a ⁻¹' (A₁ ×ˢ B₁) = B₁ := by ext b; simp [ha]
      rw [hmk, Set.indicator_of_mem ha]
    · have hmk : Prod.mk a ⁻¹' (A₁ ×ˢ B₁) = ∅ := by ext b; simp [ha]
      rw [hmk, measure_empty, Set.indicator_of_notMem ha]
  · refine lintegral_congr fun c ↦ ?_
    by_cases hc : c ∈ A₂
    · have hmk : Prod.mk c ⁻¹' (A₂ ×ˢ B₂) = B₂ := by ext d; simp [hc]
      rw [hmk, Set.indicator_of_mem hc]
    · have hmk : Prod.mk c ⁻¹' (A₂ ×ˢ B₂) = ∅ := by ext d; simp [hc]
      rw [hmk, measure_empty, Set.indicator_of_notMem hc]

/-- Coordinatewise map sending two independent channel realizations `((z₁, y₁), (z₂, y₂))` to
the `W₀` realization `((z₁, z₂), y₁ + y₂)`. -/
@[expose, nolint defsWithUnderscore]
def zeroStepFun {Z Y : Type*} [Add Y] (p : (Z × Y) × (Z × Y)) : (Z × Z) × Y :=
  ((p.1.1, p.2.1), p.1.2 + p.2.2)

/-- Coordinatewise map sending two independent channel realizations `((z₁, y₁), (z₂, y₂))` to
the `W₁` realization `(((z₁, z₂), y₁ + y₂), y₂)`. -/
@[expose, nolint defsWithUnderscore]
def oneStepFun {Z Y : Type*} [Add Y] (p : (Z × Y) × (Z × Y)) : ((Z × Z) × Y) × Y :=
  (((p.1.1, p.2.1), p.1.2 + p.2.2), p.2.2)

theorem measurable_zeroStepFun {Z Y : Type*} [MeasurableSpace Z] [Add Y]
    [MeasurableSpace Y] [MeasurableAdd₂ Y] :
    Measurable (zeroStepFun (Z := Z) (Y := Y)) :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd))

theorem measurable_oneStepFun {Z Y : Type*} [MeasurableSpace Z] [Add Y]
    [MeasurableSpace Y] [MeasurableAdd₂ Y] :
    Measurable (oneStepFun (Z := Z) (Y := Y)) :=
  (measurable_zeroStepFun).prodMk (measurable_snd.comp measurable_snd)

variable {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] [CompactSpace Y] in
theorem zeroChannel_jointMeasure_eq (W : Channel.{u, v} Y) :
    (W.jointMeasure.prod W.jointMeasure).map zeroStepFun = W.zeroChannel.jointMeasure := by
  have h1 : W.zeroChannel.jointMeasure =
      ((W.inputMeasure.prod W.inputMeasure) ⊗ₘ W.pairKernel).map
        (Prod.map id (fun p : Y × Y ↦ p.1 + p.2)) := by
    rw [Channel.jointMeasure_def]
    exact Measure.compProd_map (μ := W.inputMeasure.prod W.inputMeasure)
      (κ := W.pairKernel) measurable_add
  have h2 := compProd_parallelComp_eq_prod_map W.inputMeasure W.inputMeasure W.kernel W.kernel
  change _ = W.zeroChannel.jointMeasure
  rw [h1]
  change (W.jointMeasure.prod W.jointMeasure).map zeroStepFun =
    ((W.inputMeasure.prod W.inputMeasure) ⊗ₘ (W.kernel ∥ₖ W.kernel)).map
      (Prod.map id (fun p : Y × Y ↦ p.1 + p.2))
  rw [h2, Measure.map_map (measurable_id.prodMap measurable_add)
    (prodSwapMidEquiv _ _ _ _).measurable]
  rfl

theorem oneChannel_jointMeasure_eq (W : Channel.{u, v} Y) [Nonempty Y] :
    (W.jointMeasure.prod W.jointMeasure).map oneStepFun = W.oneChannel.jointMeasure := by
  have : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  have hdis : W.oneChannel.jointMeasure = Channel.shearJointMeasure W :=
    (Channel.shearJointMeasure W).disintegrate (Channel.shearJointMeasure W).condKernel
  have h1 : Channel.shearJointMeasure W =
      ((W.inputMeasure.prod W.inputMeasure) ⊗ₘ W.pairKernel).map
        (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (addShearMeasurableEquiv Y)) := by
    rw [Channel.shearJointMeasure_def, Channel.shearKernel_def,
      Measure.compProd_map (μ := W.inputMeasure.prod W.inputMeasure)
        (κ := W.pairKernel) (addShearMeasurableEquiv Y).measurable,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        (measurable_id.prodMap (addShearMeasurableEquiv Y).measurable)]
  have h2 := compProd_parallelComp_eq_prod_map W.inputMeasure W.inputMeasure W.kernel W.kernel
  rw [hdis, h1]
  change (W.jointMeasure.prod W.jointMeasure).map oneStepFun =
    ((W.inputMeasure.prod W.inputMeasure) ⊗ₘ (W.kernel ∥ₖ W.kernel)).map
      (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (addShearMeasurableEquiv Y))
  rw [h2, Measure.map_map
    (MeasurableEquiv.prodAssoc.symm.measurable.comp
      (measurable_id.prodMap (addShearMeasurableEquiv Y).measurable))
    (prodSwapMidEquiv _ _ _ _).measurable]
  rfl

/-- Joint distribution of `(((Z^{2^n}, U_1^{i-1}), U_i)` obtained by applying `polarTransform n`
to `2^n` i.i.d. draws from `W.jointMeasure`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def polarPrefixJoint (W : Channel.{u, v} Y) (n : ℕ) (i : Fin (2 ^ n)) :
    Measure (((Fin (2 ^ n) → W.Input) × (Fin i.1 → Y)) × Y) :=
  (Measure.pi (fun _ : Fin (2 ^ n) ↦ W.jointMeasure)).map fun f ↦
    ((fun k ↦ (f k).1,
      fun r : Fin i.1 ↦ polarTransform n (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩),
      polarTransform n (fun k ↦ (f k).2) i)

omit [T2Space Y] [CompactSpace Y] in
theorem measurable_polarTransform {n : ℕ} :
    Measurable (polarTransform (Y := Y) n) := by
  have heq : (polarTransform (Y := Y) n) = polarTransformEquiv Y n :=
    funext fun y ↦ (polarTransformEquiv_apply n y).symm
  rw [heq]
  exact (polarTransformEquiv Y n).measurable

omit [T2Space Y] [CompactSpace Y] in
theorem measurable_polarPrefixMap {Z : Type*} [MeasurableSpace Z] (n : ℕ) (i : Fin (2 ^ n)) :
    Measurable (fun f : Fin (2 ^ n) → Z × Y ↦
      ((fun k ↦ (f k).1,
        fun r : Fin i.1 ↦ polarTransform n (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩),
        polarTransform n (fun k ↦ (f k).2) i)) := by
  have hz : Measurable (fun f : Fin (2 ^ n) → Z × Y ↦ fun k ↦ (f k).1) :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hy : Measurable (fun f : Fin (2 ^ n) → Z × Y ↦ fun k ↦ (f k).2) :=
    measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hu : Measurable (fun f : Fin (2 ^ n) → Z × Y ↦ polarTransform n (fun k ↦ (f k).2)) :=
    measurable_polarTransform.comp hy
  have hpre : Measurable (fun f : Fin (2 ^ n) → Z × Y ↦
      fun r : Fin i.1 ↦ polarTransform n (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩) :=
    measurable_pi_iff.mpr fun r ↦
      (measurable_pi_apply (⟨r.1, lt_trans r.2 i.2⟩ : Fin (2 ^ n))).comp hu
  exact (hz.prodMk hpre).prodMk ((measurable_pi_apply i).comp hu)

/-- Pushforward of a probability measure along a measurable map is a probability measure. -/
theorem isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, Set.preimage_univ, measure_univ]⟩

/-- Synthetic subchannel `(U_i | U_1^{i-1}, Z^{2^n})` constructed via standard Borel
disintegration of `polarPrefixJoint W n i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def polarSubchannel (W : Channel.{u, v} Y) [Nonempty Y]
    (n : ℕ) (i : Fin (2 ^ n)) : Channel.{u, v} Y :=
  have : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  have : IsProbabilityMeasure (polarPrefixJoint W n i) :=
    isProbabilityMeasure_map_of_measurable _ (measurable_polarPrefixMap n i)
  { Input := (Fin (2 ^ n) → W.Input) × (Fin i.1 → Y)
    inputMeasure := (polarPrefixJoint W n i).fst
    kernel := (polarPrefixJoint W n i).condKernel }

theorem polarSubchannel_jointMeasure (W : Channel.{u, v} Y) [Nonempty Y]
    (n : ℕ) (i : Fin (2 ^ n)) :
    (polarSubchannel W n i).jointMeasure = polarPrefixJoint W n i := by
  have : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  have : IsProbabilityMeasure (polarPrefixJoint W n i) :=
    isProbabilityMeasure_map_of_measurable _ (measurable_polarPrefixMap n i)
  exact (polarPrefixJoint W n i).disintegrate (polarPrefixJoint W n i).condKernel

/-- Measurable equivalence splitting `Fin (2 ^ n + k) → Y` into
`(Fin (2 ^ n) → Y) × (Fin k → Y)`. -/
@[nolint defsWithUnderscore]
def prefixSplitMeasurableEquiv (n k : ℕ) :
    (Fin (2 ^ n + k) → Y) ≃ᵐ (Fin (2 ^ n) → Y) × (Fin k → Y) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 ^ n + k) ↦ Y) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2 ^ n) ⊕ Fin k ↦ Y))

/-- **Recursive subchannel splitting theorem**: for every `n : ℕ`, channel `W`, and index
`i : Fin (2 ^ n)`, the `i`-th synthetic polar subchannel `(U_i | U_1^{i-1}, Z^{2^n})` is
measurably equivalent to the binary channel tree node `W_{b^n}` where `b^n = bitsOfFin n i`. -/
theorem polarSubchannel_rel_treeChannel :
    ∀ (n : ℕ) (W : Channel.{u, v} Y) [Nonempty Y] (i : Fin (2 ^ n)),
      Channel.Rel (polarSubchannel W n i) (W.treeChannel (bitsOfFin n i))
  | 0, W, _, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    let e : (Fin (2 ^ 0) → W.Input) × (Fin (0 : Fin (2 ^ 0)).1 → Y) ≃ᵐ W.Input :=
      { toFun := fun p ↦ p.1 0
        invFun := fun z ↦ (fun _ ↦ z, fun r ↦ Fin.elim0 r)
        left_inv := fun ⟨z, u⟩ ↦ by
          ext j
          · simp [Fin.eq_zero j]
          · exact Fin.elim0 j
        right_inv := fun _ ↦ rfl
        measurable_toFun := (measurable_pi_apply 0).comp measurable_fst
        measurable_invFun := (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk
          (measurable_pi_iff.mpr fun r ↦ Fin.elim0 r) }
    have hgoal : W.jointMeasure =
        (polarPrefixJoint W 0 0).map (e.prodCongr (MeasurableEquiv.refl Y)) := by
      rw [polarPrefixJoint,
        Measure.map_map (e.prodCongr (MeasurableEquiv.refl Y)).measurable
          (measurable_polarPrefixMap 0 0)]
      have hcomp : ((e.prodCongr (MeasurableEquiv.refl Y)) ∘
          fun f : Fin (2 ^ 0) → W.Input × Y ↦
            ((fun k ↦ (f k).1,
              fun r : Fin (0 : Fin (2 ^ 0)).1 ↦ polarTransform 0 (fun k ↦ (f k).2)
                ⟨r.1, lt_trans r.2 (0 : Fin (2 ^ 0)).2⟩),
              polarTransform 0 (fun k ↦ (f k).2) 0)) =
          fun f : Fin (2 ^ 0) → W.Input × Y ↦ f 0 := by
        refine funext fun f ↦ Prod.ext rfl ?_
        change polarTransform 0 (fun k ↦ (f k).2) 0 = (f 0).2
        rw [polarTransform_zero]
      have hpi : (Measure.pi (fun _ : Fin (2 ^ 0) ↦ W.jointMeasure)).map
          (fun f : Fin (2 ^ 0) → W.Input × Y ↦ f 0) = W.jointMeasure := by
        have hmp1 := measurePreserving_piCongrLeft
          (fun _ : Fin 1 ↦ W.jointMeasure) (finCongr (pow_zero 2))
        have hmp2 := measurePreserving_piUnique (fun _ : Fin 1 ↦ W.jointMeasure)
        exact (hmp2.comp hmp1).map_eq
      rw [hcomp, hpi]
    have htree : W.treeChannel (bitsOfFin 0 0) = W := Channel.treeChannel_zero W (bitsOfFin 0 0)
    rw [htree]
    refine ⟨e, ?_⟩
    rw [polarSubchannel_jointMeasure]
    exact hgoal
  | n + 1, W, _, i => by
    by_cases hlt : i.1 < 2 ^ n
    · let i' : Fin (2 ^ n) := ⟨i.1, hlt⟩
      have hrel_ih := polarSubchannel_rel_treeChannel n W.zeroChannel i'
      have htree_eq : W.treeChannel (bitsOfFin (n + 1) i) =
          W.zeroChannel.treeChannel (bitsOfFin n i') := by
        rw [bitsOfFin_succ_of_lt i hlt, Channel.treeChannel_cons, Channel.step_false]
      rw [htree_eq]
      refine Channel.Rel.trans ?_ hrel_ih
      let e₀ : (Fin (2 ^ (n + 1)) → W.Input) × (Fin i.1 → Y) ≃ᵐ
          (Fin (2 ^ n) → W.zeroChannel.Input) × (Fin i'.1 → Y) :=
        (pairPiMeasurableEquiv W.Input n).prodCongr (MeasurableEquiv.refl (Fin i.1 → Y))
      let step0 : (Fin (2 ^ (n + 1)) → W.Input × Y) → (Fin (2 ^ n) → W.zeroChannel.Input × Y) :=
        (fun g : Fin (2 ^ n) → (W.Input × Y) × (W.Input × Y) ↦
          fun j ↦ (zeroStepFun (g j) : W.zeroChannel.Input × Y)) ∘
        pairPiMeasurableEquiv (W.Input × Y) n
      have hpi0 : Measure.pi (fun _ : Fin (2 ^ n) ↦ W.zeroChannel.jointMeasure) =
          (Measure.pi (fun _ : Fin (2 ^ (n + 1)) ↦ W.jointMeasure)).map step0 := by
        have hm1 := measurePreserving_pairPiMeasurableEquiv W.jointMeasure n
        have hm2 := measurePreserving_pi
          (fun _ : Fin (2 ^ n) ↦ W.jointMeasure.prod W.jointMeasure)
          (fun _ : Fin (2 ^ n) ↦ (W.zeroChannel.jointMeasure : Measure (W.zeroChannel.Input × Y)))
          (f := fun _ ↦ (zeroStepFun : (W.Input × Y) × (W.Input × Y) → W.zeroChannel.Input × Y))
          (fun _ ↦ ⟨measurable_zeroStepFun, zeroChannel_jointMeasure_eq W⟩)
        rw [← (hm2.comp hm1).map_eq]
      have hmeas_step : Measurable step0 :=
        (measurable_pi_iff.mpr fun j ↦
          measurable_zeroStepFun.comp (measurable_pi_apply j)).comp
          (pairPiMeasurableEquiv (W.Input × Y) n).measurable
      have hgoal : (polarPrefixJoint W.zeroChannel n i') =
          (polarPrefixJoint W (n + 1) i).map (e₀.prodCongr (MeasurableEquiv.refl Y)) := by
        rw [polarPrefixJoint, hpi0,
          Measure.map_map (measurable_polarPrefixMap (Z := W.zeroChannel.Input) n i') hmeas_step,
          polarPrefixJoint,
          Measure.map_map (e₀.prodCongr (MeasurableEquiv.refl Y)).measurable
            (measurable_polarPrefixMap (n + 1) i)]
        congr 1
        ext f : 1
        have hi_eq : i = halfSumEquiv n (.inl i') := by
          ext
          simp [halfSumEquiv_inl, i']
        refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)) ?_
        · rfl
        · have hr_eq : (⟨r.1, lt_trans r.2 i.2⟩ : Fin (2 ^ (n + 1))) =
              halfSumEquiv n (.inl ⟨r.1, lt_trans r.2 hlt⟩) := by
            ext
            simp [halfSumEquiv_inl]
          change _ = polarTransform (n + 1) (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩
          rw [hr_eq, polarTransform_succ_left]
          rfl
        · change _ = polarTransform (n + 1) (fun k ↦ (f k).2) i
          rw [hi_eq, polarTransform_succ_left]
          rfl
      refine ⟨e₀, ?_⟩
      rw [polarSubchannel_jointMeasure, polarSubchannel_jointMeasure]
      exact hgoal
    · have hge : 2 ^ n ≤ i.1 := Nat.not_lt.mp hlt
      have hi'_lt : i.1 - 2 ^ n < 2 ^ n := by
        have hi : i.1 < 2 ^ (n + 1) := i.2
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      let i' : Fin (2 ^ n) := ⟨i.1 - 2 ^ n, hi'_lt⟩
      have hrel_ih := polarSubchannel_rel_treeChannel n W.oneChannel i'
      have htree_eq : W.treeChannel (bitsOfFin (n + 1) i) =
          W.oneChannel.treeChannel (bitsOfFin n i') := by
        rw [bitsOfFin_succ_of_ge i hlt, Channel.treeChannel_cons, Channel.step_true]
      rw [htree_eq]
      refine Channel.Rel.trans ?_ hrel_ih
      let e_split : (Fin i.1 → Y) ≃ᵐ (Fin (2 ^ n) → Y) × (Fin i'.1 → Y) :=
        { toFun := fun u ↦
            (fun j : Fin (2 ^ n) ↦ u ⟨j.1, lt_of_lt_of_le j.2 hge⟩,
             fun r : Fin i'.1 ↦ u ⟨2 ^ n + r.1, by dsimp [i']; omega⟩)
          invFun := fun p r ↦
            if h : r.1 < 2 ^ n then p.1 ⟨r.1, h⟩
            else p.2 ⟨r.1 - 2 ^ n, by dsimp [i']; omega⟩
          left_inv := fun u ↦ by
            ext r
            by_cases hr : r.1 < 2 ^ n
            · simp only [hr, ↓reduceDIte]
            · simp only [hr, ↓reduceDIte]
              congr 1
              ext
              dsimp only
              omega
          right_inv := fun ⟨u1, u2⟩ ↦ by
            ext j
            · simp only [j.2, ↓reduceDIte]
            · have hnot : ¬(2 ^ n + j.1 < 2 ^ n) := by omega
              simp only [hnot, ↓reduceDIte]
              congr 1
              ext
              dsimp only [i']
              omega
          measurable_toFun :=
            (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _).prodMk
              (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply _)
          measurable_invFun := measurable_pi_iff.mpr fun r ↦ by
            change Measurable fun p : (Fin (2 ^ n) → Y) × (Fin i'.1 → Y) ↦
              if h : r.1 < 2 ^ n then p.1 ⟨r.1, h⟩
              else p.2 ⟨r.1 - 2 ^ n, by dsimp [i']; omega⟩
            split_ifs with hr
            · exact (measurable_pi_apply _).comp measurable_fst
            · exact (measurable_pi_apply _).comp measurable_snd }
      let e₁ : (Fin (2 ^ (n + 1)) → W.Input) × (Fin i.1 → Y) ≃ᵐ
          (Fin (2 ^ n) → W.oneChannel.Input) × (Fin i'.1 → Y) :=
        { toFun := fun p ↦
            (((MeasurableEquiv.arrowProdEquivProdArrow (W.Input × W.Input) Y (Fin (2 ^ n))).symm
              (pairPiMeasurableEquiv W.Input n p.1,
                (polarTransformEquiv Y n).symm (e_split p.2).1)),
              (e_split p.2).2)
          invFun := fun q ↦
            let pairZY := MeasurableEquiv.arrowProdEquivProdArrow
              (W.Input × W.Input) Y (Fin (2 ^ n)) q.1
            ((pairPiMeasurableEquiv W.Input n).symm pairZY.1,
              e_split.symm (polarTransformEquiv Y n pairZY.2, q.2))
          left_inv := fun ⟨z, u⟩ ↦ by
            dsimp only
            rw [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.symm_apply_apply,
              MeasurableEquiv.apply_symm_apply, e_split.symm_apply_apply]
          right_inv := fun ⟨zy, u2⟩ ↦ by
            let zy' : Fin (2 ^ n) → (W.Input × W.Input) × Y := zy
            change ((MeasurableEquiv.arrowProdEquivProdArrow (W.Input × W.Input) Y
              (Fin (2 ^ n))).symm
              ((pairPiMeasurableEquiv W.Input n) ((pairPiMeasurableEquiv W.Input n).symm
                ((MeasurableEquiv.arrowProdEquivProdArrow (W.Input × W.Input) Y
                  (Fin (2 ^ n))) zy').1),
                (polarTransformEquiv Y n).symm
                  (e_split (e_split.symm (polarTransformEquiv Y n
                    ((MeasurableEquiv.arrowProdEquivProdArrow (W.Input × W.Input) Y
                      (Fin (2 ^ n))) zy').2, u2))).1),
              (e_split (e_split.symm (polarTransformEquiv Y n
                ((MeasurableEquiv.arrowProdEquivProdArrow (W.Input × W.Input) Y
                  (Fin (2 ^ n))) zy').2, u2))).2) = (zy', u2)
            rw [MeasurableEquiv.apply_symm_apply, e_split.apply_symm_apply,
              MeasurableEquiv.symm_apply_apply, MeasurableEquiv.symm_apply_apply]
          measurable_toFun :=
            ((MeasurableEquiv.arrowProdEquivProdArrow (W.Input × W.Input) Y
              (Fin (2 ^ n))).symm.measurable.comp
                (((pairPiMeasurableEquiv W.Input n).measurable.comp measurable_fst).prodMk
                  ((polarTransformEquiv Y n).symm.measurable.comp
                    (measurable_fst.comp (e_split.measurable.comp measurable_snd))))).prodMk
              (measurable_snd.comp (e_split.measurable.comp measurable_snd))
          measurable_invFun :=
            ((pairPiMeasurableEquiv W.Input n).symm.measurable.comp
              (measurable_fst.comp
                ((MeasurableEquiv.arrowProdEquivProdArrow (W.Input × W.Input) Y
                  (Fin (2 ^ n))).measurable.comp measurable_fst))).prodMk
              (e_split.symm.measurable.comp
                (((polarTransformEquiv Y n).measurable.comp
                  (measurable_snd.comp
                    ((MeasurableEquiv.arrowProdEquivProdArrow (W.Input × W.Input) Y
                      (Fin (2 ^ n))).measurable.comp measurable_fst))).prodMk
                  measurable_snd)) }
      let step1 : (Fin (2 ^ (n + 1)) → W.Input × Y) → (Fin (2 ^ n) → W.oneChannel.Input × Y) :=
        (fun g : Fin (2 ^ n) → (W.Input × Y) × (W.Input × Y) ↦
          fun j ↦ (oneStepFun (g j) : W.oneChannel.Input × Y)) ∘
        pairPiMeasurableEquiv (W.Input × Y) n
      have hpi1 : Measure.pi (fun _ : Fin (2 ^ n) ↦ W.oneChannel.jointMeasure) =
          (Measure.pi (fun _ : Fin (2 ^ (n + 1)) ↦ W.jointMeasure)).map step1 := by
        have hm1 := measurePreserving_pairPiMeasurableEquiv W.jointMeasure n
        have hm2 := measurePreserving_pi
          (fun _ : Fin (2 ^ n) ↦ W.jointMeasure.prod W.jointMeasure)
          (fun _ : Fin (2 ^ n) ↦ (W.oneChannel.jointMeasure : Measure (W.oneChannel.Input × Y)))
          (f := fun _ ↦ (oneStepFun : (W.Input × Y) × (W.Input × Y) → W.oneChannel.Input × Y))
          (fun _ ↦ ⟨measurable_oneStepFun, oneChannel_jointMeasure_eq W⟩)
        rw [← (hm2.comp hm1).map_eq]
      have hmeas_step : Measurable step1 :=
        (measurable_pi_iff.mpr fun j ↦
          measurable_oneStepFun.comp (measurable_pi_apply j)).comp
          (pairPiMeasurableEquiv (W.Input × Y) n).measurable
      have hgoal : (polarPrefixJoint W.oneChannel n i') =
          (polarPrefixJoint W (n + 1) i).map (e₁.prodCongr (MeasurableEquiv.refl Y)) := by
        rw [polarPrefixJoint, hpi1,
          Measure.map_map (measurable_polarPrefixMap (Z := W.oneChannel.Input) n i') hmeas_step,
          polarPrefixJoint,
          Measure.map_map (e₁.prodCongr (MeasurableEquiv.refl Y)).measurable
            (measurable_polarPrefixMap (n + 1) i)]
        congr 1
        ext f : 1
        have hfirst_eq : (e_split (fun r : Fin i.1 ↦
            polarTransform (n + 1) (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩)).1 =
            polarTransformEquiv Y n (fun j : Fin (2 ^ n) ↦
              (f (pairEquiv n (j, 0))).2 + (f (pairEquiv n (j, 1))).2) := by
          rw [polarTransformEquiv_apply]
          ext j
          have hj_eq : (⟨j.1, lt_trans (lt_of_lt_of_le j.2 hge) i.2⟩ : Fin (2 ^ (n + 1))) =
              halfSumEquiv n (.inl j) := by
            ext
            simp [halfSumEquiv_inl]
          change polarTransform (n + 1) (fun k ↦ (f k).2)
            ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hge) i.2⟩ = _
          rw [hj_eq, polarTransform_succ_left]
        have hsecond_eq : (e_split (fun r : Fin i.1 ↦
            polarTransform (n + 1) (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩)).2 =
            (fun r : Fin i'.1 ↦
              polarTransform n (fun j : Fin (2 ^ n) ↦ (f (pairEquiv n (j, 1))).2)
                ⟨r.1, lt_trans r.2 i'.2⟩) := by
          ext r
          have hr_eq : (⟨2 ^ n + r.1, lt_trans (by dsimp [i']; omega) i.2⟩ :
              Fin (2 ^ (n + 1))) = halfSumEquiv n (.inr ⟨r.1, lt_trans r.2 i'.2⟩) := by
            ext
            simp [halfSumEquiv_inr]
          change polarTransform (n + 1) (fun k ↦ (f k).2)
            ⟨2 ^ n + r.1, lt_trans (by dsimp [i']; omega) i.2⟩ = _
          rw [hr_eq, polarTransform_succ_right]
        have hi_eq : i = halfSumEquiv n (.inr i') := by
          ext
          simp only [halfSumEquiv_inr, i']
          omega
        refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)) ?_
        · change (oneStepFun (pairPiMeasurableEquiv (W.Input × Y) n f j)).1 =
            ((MeasurableEquiv.arrowProdEquivProdArrow (W.Input × W.Input) Y (Fin (2 ^ n))).symm
              (pairPiMeasurableEquiv W.Input n (fun k ↦ (f k).1),
                (polarTransformEquiv Y n).symm
                  (e_split (fun r : Fin i.1 ↦
                    polarTransform (n + 1) (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩)).1)) j
          rw [hfirst_eq, MeasurableEquiv.symm_apply_apply]
          rfl
        · change polarTransform n (fun k ↦ (oneStepFun
              (pairPiMeasurableEquiv (W.Input × Y) n f k)).2) ⟨r.1, lt_trans r.2 i'.2⟩ =
            (e_split (fun r : Fin i.1 ↦
              polarTransform (n + 1) (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩)).2 r
          rw [hsecond_eq]
          rfl
        · change _ = polarTransform (n + 1) (fun k ↦ (f k).2) i
          rw [hi_eq, polarTransform_succ_right]
          rfl
      refine ⟨e₁, ?_⟩
      rw [polarSubchannel_jointMeasure, polarSubchannel_jointMeasure]
      exact hgoal

/-- Joint distribution of `((X^N, U_1^{i-1}), U_i)` for `N = 2^n` i.i.d. pairs
`(X^N, Y^N) ~ P_{XY}^{\otimes N}` and `U^N = polarTransform n Y^N`. -/
@[nolint defsWithUnderscore]
noncomputable def jointPrefixMeasure {X : Type u} [MeasurableSpace X]
    (P : Measure (X × Y)) (n : ℕ) (i : Fin (2 ^ n)) :
    Measure (((Fin (2 ^ n) → X) × (Fin i.1 → Y)) × Y) :=
  (Measure.pi (fun _ : Fin (2 ^ n) ↦ P)).map fun f ↦
    ((fun k ↦ (f k).1,
      fun r : Fin i.1 ↦ polarTransform n (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩),
      polarTransform n (fun k ↦ (f k).2) i)

/-- The `i`-th synthetic polar subchannel `(U_i | U_1^{i-1}, X^N)` induced by `N = 2^n` i.i.d.
copies of `(X, Y) ~ P`. -/
@[nolint defsWithUnderscore]
noncomputable def jointSubchannel {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty Y] (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (n : ℕ) (i : Fin (2 ^ n)) : Channel.{max u v, v} Y :=
  have : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  have : IsProbabilityMeasure (jointPrefixMeasure P n i) :=
    isProbabilityMeasure_map_of_measurable _ (measurable_polarPrefixMap n i)
  Channel.ofJoint (jointPrefixMeasure P n i)

theorem jointSubchannel_rel_polarSubchannel {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty Y] (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (n : ℕ) (i : Fin (2 ^ n)) :
    Channel.Rel (jointSubchannel P n i) (polarSubchannel (Channel.ofJoint P) n i) := by
  have : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  have : IsProbabilityMeasure (jointPrefixMeasure P n i) :=
    isProbabilityMeasure_map_of_measurable _ (measurable_polarPrefixMap n i)
  let W := Channel.ofJoint P
  let e_ulift : (Fin (2 ^ n) → X) ≃ᵐ (Fin (2 ^ n) → W.Input) :=
    MeasurableEquiv.piCongrRight (fun _ ↦ (uliftMeasurableEquiv X).symm)
  let e_mid : (Fin (2 ^ n) → X) × (Fin i.1 → Y) ≃ᵐ
      (Fin (2 ^ n) → W.Input) × (Fin i.1 → Y) :=
    e_ulift.prodCongr (MeasurableEquiv.refl (Fin i.1 → Y))
  let e : ULift.{v} ((Fin (2 ^ n) → X) × (Fin i.1 → Y)) ≃ᵐ
      (Fin (2 ^ n) → W.Input) × (Fin i.1 → Y) :=
    (uliftMeasurableEquiv _).trans e_mid
  have hjoint_sub : (jointSubchannel P n i).jointMeasure =
      (jointPrefixMeasure P n i).map
        (uliftProdMeasurableEquiv ((Fin (2 ^ n) → X) × (Fin i.1 → Y)) Y).symm := by
    let P' := (jointPrefixMeasure P n i).map
      (uliftProdMeasurableEquiv ((Fin (2 ^ n) → X) × (Fin i.1 → Y)) Y).symm
    exact P'.disintegrate P'.condKernel
  let ePair : X × Y ≃ᵐ W.Input × Y := (uliftProdMeasurableEquiv X Y).symm
  have hW_joint : W.jointMeasure = P.map ePair := by
    let P' := P.map (uliftProdMeasurableEquiv X Y).symm
    exact P'.disintegrate P'.condKernel
  have hpi_W : Measure.pi (fun _ : Fin (2 ^ n) ↦ W.jointMeasure) =
      (Measure.pi (fun _ : Fin (2 ^ n) ↦ P)).map
        (MeasurableEquiv.piCongrRight (fun _ ↦ ePair)) := by
    have hmp := measurePreserving_pi (fun _ : Fin (2 ^ n) ↦ P)
      (fun _ : Fin (2 ^ n) ↦ W.jointMeasure)
      (f := fun _ ↦ ePair)
      (fun _ ↦ ⟨ePair.measurable, hW_joint.symm⟩)
    exact hmp.map_eq.symm
  have hgoal : polarPrefixJoint W n i =
      ((jointPrefixMeasure P n i).map
        (uliftProdMeasurableEquiv ((Fin (2 ^ n) → X) × (Fin i.1 → Y)) Y).symm).map
        (e.prodCongr (MeasurableEquiv.refl Y)) := by
    rw [polarPrefixJoint, hpi_W, jointPrefixMeasure,
      Measure.map_map (measurable_polarPrefixMap (Z := W.Input) n i)
        (MeasurableEquiv.piCongrRight (fun _ ↦ ePair)).measurable,
      Measure.map_map (e.prodCongr (MeasurableEquiv.refl Y)).measurable
        (uliftProdMeasurableEquiv ((Fin (2 ^ n) → X) × (Fin i.1 → Y)) Y).symm.measurable,
      Measure.map_map ((e.prodCongr (MeasurableEquiv.refl Y)).measurable.comp
        (uliftProdMeasurableEquiv ((Fin (2 ^ n) → X) × (Fin i.1 → Y)) Y).symm.measurable)
        (measurable_polarPrefixMap n i)]
    rfl
  refine ⟨e, ?_⟩
  rw [polarSubchannel_jointMeasure, hjoint_sub]
  exact hgoal

/-- Exact identification of `-h(U_i | U_1^{i-1}, X^N)` with `-h(W_{b^n})`
where `b^n = bitsOfFin n i`. -/
theorem jointSubchannel_negEntropy_eq_treeChannel {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty Y] (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (n : ℕ) (i : Fin (2 ^ n)) :
    (jointSubchannel P n i).negEntropy =
      ((Channel.ofJoint P).treeChannel (bitsOfFin n i)).negEntropy :=
  ((jointSubchannel_rel_polarSubchannel P n i).trans
    (polarSubchannel_rel_treeChannel n (Channel.ofJoint P) i)).negEntropy_eq

theorem jointSubchannel_entropy_eq_treeChannel {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty Y] (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (n : ℕ) (i : Fin (2 ^ n)) :
    (jointSubchannel P n i).entropy =
      ((Channel.ofJoint P).treeChannel (bitsOfFin n i)).entropy :=
  ((jointSubchannel_rel_polarSubchannel P n i).trans
    (polarSubchannel_rel_treeChannel n (Channel.ofJoint P) i)).entropy_eq

/-- **Equation (26)**: the probability that the Bernoulli negentropy walk satisfies
`I_n ≥ ε` equals the fraction of synthetic subchannels with `-h(U_i | U_1^{i-1}, X^N) ≥ ε`. -/
theorem target_prob_eq_card_div {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty Y] (P : Measure (X × Y)) [IsProbabilityMeasure P] (n : ℕ) (ε : ℝ) :
    bernoulliSeqMeasure.real {ω | ε ≤ negEntropyWalk (Channel.ofJoint P) n ω} =
      ((Finset.univ.filter fun i : Fin (2 ^ n) ↦
        ε ≤ (jointSubchannel P n i).negEntropy).card : ℝ) / (2 : ℝ) ^ n := by
  classical
  let W := Channel.ofJoint P
  have hpre : {ω | ε ≤ negEntropyWalk W n ω} =
      prefixProj n ⁻¹' {b : Fin n → Bool | ε ≤ (W.treeChannel b).negEntropy} := by
    ext ω
    simp [negEntropyWalk_apply]
  have hmeas_set : MeasurableSet {b : Fin n → Bool | ε ≤ (W.treeChannel b).negEntropy} :=
    MeasurableSet.of_discrete
  rw [hpre, Measure.real, ← Measure.map_apply (measurable_prefixProj n) hmeas_set,
    map_prefixProj_bernoulliSeqMeasure n, ← Measure.real, pi_bernHalf_real_apply]
  congr 2
  refine Finset.card_bij (fun b _ ↦ (bitsOfFin n).symm b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
    rw [jointSubchannel_negEntropy_eq_treeChannel P n ((bitsOfFin n).symm b),
      Equiv.apply_symm_apply]
    exact hb
  · intro b₁ _ b₂ _ h
    exact (bitsOfFin n).symm.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨bitsOfFin n i, ?_, Equiv.symm_apply_apply (bitsOfFin n) i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rwa [← jointSubchannel_negEntropy_eq_treeChannel P n i]

/-- Sum of channel negentropies across level `n` of the binary channel tree equals `2^n I(W)`. -/
theorem sum_treeChannel_negEntropy (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) :
    ∀ n : ℕ, ∑ b : Fin n → Bool, (W.treeChannel b).negEntropy = (2 : ℝ) ^ n * W.negEntropy
  | 0 => by
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext b
      simp [funext_iff]
    rw [huniv, Finset.sum_singleton, Channel.treeChannel_zero, pow_zero, one_mul]
  | n + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) (Fin.last n)
    have hsum : (∑ b : Fin (n + 1) → Bool, (W.treeChannel b).negEntropy) =
        ∑ p : Bool × (Fin n → Bool), (W.treeChannel (e.symm p)).negEntropy :=
      (Equiv.sum_comp e.symm.toEquiv _).symm
    have h_eq_snoc : ∀ p : Bool × (Fin n → Bool), e.symm p = Fin.snoc p.2 p.1 := by
      intro ⟨bit, b⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
      · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [h_eq_snoc]
    rw [Fintype.sum_bool, add_comm]
    change (∑ b : Fin n → Bool, (W.treeChannel (Fin.snoc b false)).negEntropy) +
      (∑ b : Fin n → Bool, (W.treeChannel (Fin.snoc b true)).negEntropy) = _
    rw [← Finset.sum_add_distrib]
    simp_rw [W.sum_treeChannel_negEntropy_snoc hfin]
    rw [← Finset.mul_sum, sum_treeChannel_negEntropy W hfin n]
    ring

/-- **Chain-rule conservation of average subchannel entropy**:
`∑_{i=0}^{2^n - 1} (-h(U_i | U_1^{i-1}, X^N)) = 2^n (-h(Y | X))`. -/
theorem sum_jointSubchannel_negEntropy {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty Y] (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (hfin : (Channel.ofJoint P).condKlDiv ≠ ⊤) (n : ℕ) :
    ∑ i : Fin (2 ^ n), (jointSubchannel P n i).negEntropy =
      (2 : ℝ) ^ n * (Channel.ofJoint P).negEntropy := by
  simp_rw [jointSubchannel_negEntropy_eq_treeChannel P n]
  rw [Equiv.sum_comp (bitsOfFin n) (fun b ↦ ((Channel.ofJoint P).treeChannel b).negEntropy)]
  exact sum_treeChannel_negEntropy (Channel.ofJoint P) hfin n

end SubchannelSplitting

end Papers.arxiv_2610_32760

