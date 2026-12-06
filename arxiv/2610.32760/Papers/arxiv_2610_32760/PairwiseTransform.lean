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

public import PaperLib.InformationTheory.Entropy.CompactGroup
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Pairwise Polarizing Transform on Compact Abelian Groups

This module formalizes Definition 2 and the one-step entropy conservation and data-processing
properties of the pairwise polarizing transform `(W₀, W₁) ← W` for channels taking values in a
compact metrizable abelian topological group `Y`.

## Main declarations

- `Papers.arxiv_2610_32760.Channel`: a Markov channel `W : 𝒵 → Y` paired with a probability
  distribution `P_Z` on a standard Borel input space `𝒵`.
- `Papers.arxiv_2610_32760.Channel.ofJoint`: construction of a `Channel Y` from a joint
  probability distribution `P_{XY}` on `X × Y` via standard Borel disintegration.
- `Papers.arxiv_2610_32760.Channel.entropy`, `Papers.arxiv_2610_32760.Channel.pointwiseEntropy`,
  `Papers.arxiv_2610_32760.Channel.condKlDiv`, `Papers.arxiv_2610_32760.Channel.negEntropy`:
  channel conditional differential entropy `h(W) = h(Ŷ | Ẑ)` relative to normalized Haar measure,
  pointwise output entropy `h(W | z)`, conditional relative entropy, and negentropy `-h(W)`.
- `Papers.arxiv_2610_32760.Channel.zeroChannel`, `Papers.arxiv_2610_32760.Channel.oneChannel`,
  `Papers.arxiv_2610_32760.Channel.pairwiseTransform`: the pairwise polarizing transform
  `(W₀, W₁) ← W` defined by `U₁ = Y₁ + Y₂` and `U₂ = Y₂`.
- `Papers.arxiv_2610_32760.Channel.condKlDiv_zeroChannel_add_oneChannel`,
  `Papers.arxiv_2610_32760.Channel.entropy_zeroChannel_add_oneChannel`,
  `Papers.arxiv_2610_32760.Channel.negEntropy_zeroChannel_add_oneChannel`,
  `Papers.arxiv_2610_32760.Channel.entropy_le_zeroChannel`: one-step chain-rule entropy
  conservation `h(W₀) + h(W₁) = 2 h(W)` and data processing `h(W) ≤ h(W₀)`.

## Source correspondence

Corresponds to `template_ITW_2027.tex`, Section III–IV:
- Section III (`P_{XY}`, `h(Y | X)`): `Papers.arxiv_2610_32760.Channel.ofJoint`,
  `Papers.arxiv_2610_32760.Channel.ofJoint_entropy`.
- Definition 2 (`(W₀, W₁) ← W`, `h(W)`, `h(W | z)`): `Papers.arxiv_2610_32760.Channel`,
  `Papers.arxiv_2610_32760.Channel.zeroChannel`, `Papers.arxiv_2610_32760.Channel.oneChannel`,
  `Papers.arxiv_2610_32760.Channel.pairwiseTransform`,
  `Papers.arxiv_2610_32760.Channel.entropy`, `Papers.arxiv_2610_32760.Channel.pointwiseEntropy`.
- Section IV (one-step entropy conservation & data processing):
  `Papers.arxiv_2610_32760.Channel.entropy_zeroChannel_add_oneChannel`,
  `Papers.arxiv_2610_32760.Channel.negEntropy_sub_zeroChannel_eq_oneChannel_sub`,
  `Papers.arxiv_2610_32760.Channel.entropy_le_zeroChannel`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_32760

open scoped Papers.arxiv_2610_32760

universe u v

/-- A compact Hausdorff second-countable Borel space is standard Borel. -/
theorem standardBorelSpace_of_compact_t2_secondCountable (Y : Type*)
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] : StandardBorelSpace Y := by
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty Y
  have hclosed : Topology.IsClosedEmbedding f :=
    ⟨hf, (isCompact_range hf.continuous).isClosed⟩
  have : TopologicalSpace.IsCompletelyMetrizableSpace Y :=
    hclosed.IsCompletelyMetrizableSpace
  exact inferInstance

/-- Universe lifting preserves `StandardBorelSpace`. -/
theorem standardBorelSpace_ulift {α : Type u} [MeasurableSpace α] [StandardBorelSpace α] :
    StandardBorelSpace (ULift.{v} α) := by
  let u := upgradeStandardBorel α
  let t : TopologicalSpace (ULift.{v} α) := TopologicalSpace.induced ULift.down u.toTopologicalSpace
  have hp : @PolishSpace (ULift.{v} α) t :=
    @Equiv.ulift.polishSpace_induced _ _ u.toTopologicalSpace u.toPolishSpace
  have hb : @BorelSpace (ULift.{v} α) t _ := by
    refine ⟨?_⟩
    change MeasurableSpace.map ULift.up ‹MeasurableSpace α› = @borel (ULift.{v} α) t
    rw [eq_borel_upgradeStandardBorel α, borel_comap]
    refine MeasurableSpace.ext fun s ↦ ⟨fun hs ↦ ⟨ULift.up ⁻¹' s, hs, rfl⟩, ?_⟩
    rintro ⟨t', ht', rfl⟩
    exact ht'
  exact ⟨t, hb, hp⟩

/-- Measurable equivalence between `ULift.{v} α` and `α`. -/
@[expose, nolint defsWithUnderscore]
def uliftMeasurableEquiv (α : Type u) [MeasurableSpace α] : ULift.{v} α ≃ᵐ α where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun _ hs := hs
  measurable_invFun _ hs := hs

/-- Measurable equivalence between `ULift.{v} X × Y` and `X × Y`. -/
@[expose, nolint defsWithUnderscore]
def uliftProdMeasurableEquiv (X : Type u) [MeasurableSpace X]
    (Y : Type v) [MeasurableSpace Y] : ULift.{v} X × Y ≃ᵐ X × Y :=
  (uliftMeasurableEquiv X).prodCongr (MeasurableEquiv.refl Y)

/-- A Markov channel `W : 𝒵 → Y` together with a probability distribution `P_Z` on a standard
Borel input alphabet `𝒵`. -/
structure Channel (Y : Type v) [MeasurableSpace Y] where
  /-- The standard Borel input space `𝒵`. -/
  Input : Type (max u v)
  /-- The measurable space structure on the input space `Input`. -/
  [instMeasurableSpace : MeasurableSpace Input]
  [instStandardBorelSpace : StandardBorelSpace Input]
  /-- The input probability distribution `P_Z`. -/
  inputMeasure : Measure Input
  [instIsProbabilityMeasure : IsProbabilityMeasure inputMeasure]
  /-- The Markov transition kernel `W : 𝒵 → Y`. -/
  kernel : Kernel Input Y
  [instIsMarkovKernel : IsMarkovKernel kernel]

attribute [nolint defsWithUnderscore] Channel.Input Channel.instMeasurableSpace
  Channel.inputMeasure Channel.kernel

attribute [scoped instance] Channel.instMeasurableSpace Channel.instStandardBorelSpace
  Channel.instIsProbabilityMeasure Channel.instIsMarkovKernel

namespace Channel

section Basic

variable {Y : Type v} [MeasurableSpace Y]

/-- The joint input-output distribution `P_Z ⊗ₘ W` on `𝒵 × Y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def jointMeasure (W : Channel.{u, v} Y) : Measure (W.Input × Y) :=
  W.inputMeasure ⊗ₘ W.kernel

theorem jointMeasure_def (W : Channel.{u, v} Y) :
    W.jointMeasure = W.inputMeasure ⊗ₘ W.kernel := rfl

scoped instance isProbabilityMeasure_jointMeasure (W : Channel.{u, v} Y) :
    IsProbabilityMeasure W.jointMeasure := by
  rw [jointMeasure_def]
  infer_instance

@[simp]
theorem fst_jointMeasure (W : Channel.{u, v} Y) : W.jointMeasure.fst = W.inputMeasure :=
  Measure.fst_compProd W.inputMeasure W.kernel

/-- Product kernel `W ∥ₖ W` on `𝒵 × 𝒵 → Y × Y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pairKernel (W : Channel.{u, v} Y) :
    Kernel (W.Input × W.Input) (Y × Y) :=
  W.kernel ∥ₖ W.kernel

scoped instance isMarkovKernel_pairKernel (W : Channel.{u, v} Y) :
    IsMarkovKernel (pairKernel W) := by
  unfold pairKernel
  infer_instance

theorem pairKernel_apply (W : Channel.{u, v} Y) (z : W.Input × W.Input) :
    pairKernel W z = (W.kernel z.1).prod (W.kernel z.2) :=
  Kernel.parallelComp_apply W.kernel W.kernel z

end Basic

section ChannelEntropy

variable {Y : Type v} [AddGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Conditional Kullback–Leibler divergence of a channel `W` against normalized Haar measure
`μ_Y` on `Y`. -/
@[nolint defsWithUnderscore]
noncomputable def condKlDiv (W : Channel.{u, v} Y) : ℝ≥0∞ :=
  klDiv W.jointMeasure (W.inputMeasure.prod (Measure.addHaarProbMeasure Y))

/-- Definitional unfolding of `Channel.condKlDiv`. -/
theorem condKlDiv_def (W : Channel.{u, v} Y) :
    W.condKlDiv =
      klDiv W.jointMeasure (W.inputMeasure.prod (Measure.addHaarProbMeasure Y)) := by rfl

/-- Conditional differential entropy `h(W) = h(Ŷ | Ẑ)` of a channel `W` relative to normalized
Haar measure on `Y`. -/
@[nolint defsWithUnderscore]
noncomputable def entropy (W : Channel.{u, v} Y) : EReal :=
  condHaarDiffEntropy W.inputMeasure W.kernel

/-- Definitional unfolding of `Channel.entropy`. -/
theorem entropy_def (W : Channel.{u, v} Y) :
    W.entropy = condHaarDiffEntropy W.inputMeasure W.kernel := by rfl

/-- Pointwise output differential entropy `h(W | z) = h(Ŷ | Ẑ = z)` at input `z`. -/
@[nolint defsWithUnderscore]
noncomputable def pointwiseEntropy (W : Channel.{u, v} Y) (z : W.Input) : EReal :=
  haarDiffEntropy Y (W.kernel z)

/-- Definitional unfolding of `Channel.pointwiseEntropy`. -/
theorem pointwiseEntropy_def (W : Channel.{u, v} Y) (z : W.Input) :
    W.pointwiseEntropy z = haarDiffEntropy Y (W.kernel z) := by rfl

/-- Nonnegative conditional negentropy `I(W) = -h(W) ∈ [0, ∞)` (with `0` when `h(W) = -∞`). -/
@[nolint defsWithUnderscore]
noncomputable def negEntropy (W : Channel.{u, v} Y) : ℝ :=
  W.condKlDiv.toReal

/-- Definitional unfolding of `Channel.negEntropy`. -/
theorem negEntropy_def (W : Channel.{u, v} Y) : W.negEntropy = W.condKlDiv.toReal := by rfl

theorem condKlDiv_eq_lintegral (W : Channel.{u, v} Y) [SecondCountableTopology Y] :
    W.condKlDiv = ∫⁻ z, klDiv (W.kernel z) (Measure.addHaarProbMeasure Y) ∂W.inputMeasure := by
  rw [W.condKlDiv_def, W.jointMeasure_def, ← Measure.compProd_const,
    klDiv_compProd_const_addHaarProbMeasure]

theorem entropy_eq_neg_condKlDiv (W : Channel.{u, v} Y) :
    W.entropy = -(W.condKlDiv : EReal) := by
  rw [W.entropy_def, condHaarDiffEntropy_def, W.condKlDiv_def, W.jointMeasure_def,
    ← Measure.compProd_const]

theorem entropy_le_zero (W : Channel.{u, v} Y) : W.entropy ≤ 0 :=
  condHaarDiffEntropy_le_zero W.inputMeasure W.kernel

theorem entropy_ne_top (W : Channel.{u, v} Y) : W.entropy ≠ ⊤ :=
  condHaarDiffEntropy_ne_top W.inputMeasure W.kernel

theorem entropy_ne_bot_iff (W : Channel.{u, v} Y) : W.entropy ≠ ⊥ ↔ W.condKlDiv ≠ ⊤ := by
  rw [W.entropy_eq_neg_condKlDiv, ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]

theorem negEntropy_nonneg (W : Channel.{u, v} Y) : 0 ≤ W.negEntropy := by
  rw [W.negEntropy_def]
  exact ENNReal.toReal_nonneg

theorem negEntropy_eq_neg_toReal_entropy (W : Channel.{u, v} Y) :
    W.negEntropy = -W.entropy.toReal := by
  rw [W.negEntropy_def, W.entropy_eq_neg_condKlDiv, EReal.toReal_neg_eq, EReal.toReal_coe_ennreal,
    neg_neg]

theorem toReal_entropy_eq_neg_negEntropy (W : Channel.{u, v} Y) :
    W.entropy.toReal = -W.negEntropy := by
  rw [W.negEntropy_eq_neg_toReal_entropy, neg_neg]

end ChannelEntropy

section Pairwise

variable {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Construct a `Channel Y` from a joint probability distribution `P` on `X × Y` where `X` is
standard Borel and `Y` is nonempty, compact, Hausdorff, and second countable. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ofJoint {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] : Channel.{u, v} Y :=
  have : StandardBorelSpace (ULift.{v} X) := standardBorelSpace_ulift
  have : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  let P' : Measure (ULift.{v} X × Y) := P.map (uliftProdMeasurableEquiv X Y).symm
  { Input := ULift.{v} X
    inputMeasure := P'.fst
    kernel := P'.condKernel }

theorem ofJoint_condKlDiv {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] :
    (ofJoint P).condKlDiv = klDiv P (P.fst.prod (Measure.addHaarProbMeasure Y)) := by
  have : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  let e : ULift.{v} X ≃ᵐ X := uliftMeasurableEquiv X
  let eProd : ULift.{v} X × Y ≃ᵐ X × Y := uliftProdMeasurableEquiv X Y
  let P' : Measure (ULift.{v} X × Y) := P.map eProd.symm
  have hjoint : (ofJoint P).jointMeasure = P' := P'.disintegrate P'.condKernel
  have hfst : P'.fst = P.fst.map e.symm := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply eProd.symm.measurable (hs.preimage measurable_fst),
      Measure.map_apply e.symm.measurable hs, Measure.fst_apply (hs.preimage e.symm.measurable)]
    rfl
  have href : P'.fst.prod (Measure.addHaarProbMeasure Y) =
      (P.fst.prod (Measure.addHaarProbMeasure Y)).map eProd.symm := by
    rw [hfst]
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply eProd.symm.measurable (hs.prod ht),
      Measure.map_apply e.symm.measurable hs]
    have hpre : eProd.symm ⁻¹' (s ×ˢ t) = (e.symm ⁻¹' s) ×ˢ t := rfl
    rw [hpre, Measure.prod_prod]
  rw [condKlDiv_def, hjoint]
  change klDiv P' (P'.fst.prod (Measure.addHaarProbMeasure Y)) = _
  rw [href]
  exact klDiv_map_measurableEquiv P (P.fst.prod (Measure.addHaarProbMeasure Y)) eProd.symm

theorem ofJoint_entropy {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] :
    (ofJoint P).entropy =
      -TauCeti.boltzmannEntropy (P.fst.prod (Measure.addHaarProbMeasure Y)) P := by
  rw [entropy_eq_neg_condKlDiv, ofJoint_condKlDiv,
    TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)]

theorem ofJoint_compProd_entropy {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty Y] (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    (ofJoint (μ ⊗ₘ κ)).entropy = condHaarDiffEntropy μ κ := by
  rw [entropy_eq_neg_condKlDiv, ofJoint_condKlDiv, Measure.fst_compProd,
    condHaarDiffEntropy_def, Measure.compProd_const]

/-- Sheared product kernel mapping `(z₁, z₂)` to the law of `(Y₁ + Y₂, Y₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def shearKernel (W : Channel.{u, v} Y) :
    Kernel (W.Input × W.Input) (Y × Y) :=
  (pairKernel W).map (addShearMeasurableEquiv Y)

omit [T2Space Y] [CompactSpace Y] in
theorem shearKernel_def (W : Channel.{u, v} Y) :
    shearKernel W = (pairKernel W).map (addShearMeasurableEquiv Y) := by rfl

scoped instance isMarkovKernel_shearKernel (W : Channel.{u, v} Y) :
    IsMarkovKernel (shearKernel W) :=
  Kernel.IsMarkovKernel.map (pairKernel W) (addShearMeasurableEquiv Y).measurable

/-- Joint distribution of `(((Z₁, Z₂), U₁), U₂)` on `((𝒵 × 𝒵) × Y) × Y`. -/
@[nolint defsWithUnderscore]
noncomputable def shearJointMeasure (W : Channel.{u, v} Y) :
    Measure (((W.Input × W.Input) × Y) × Y) :=
  ((W.inputMeasure.prod W.inputMeasure) ⊗ₘ shearKernel W).map MeasurableEquiv.prodAssoc.symm

omit [T2Space Y] [CompactSpace Y] in
theorem shearJointMeasure_def (W : Channel.{u, v} Y) :
    shearJointMeasure W =
      ((W.inputMeasure.prod W.inputMeasure) ⊗ₘ shearKernel W).map MeasurableEquiv.prodAssoc.symm :=
  by rfl

scoped instance isProbabilityMeasure_shearJointMeasure (W : Channel.{u, v} Y) :
    IsProbabilityMeasure (shearJointMeasure W) := by
  rw [shearJointMeasure_def]
  infer_instance

/-- The minus-channel `W₀ : 𝒵 × 𝒵 → Y` in the pairwise polarizing transform `(W₀, W₁) ← W`,
mapping `(z₁, z₂)` to the law of `U₁ = Y₁ + Y₂`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def zeroChannel (W : Channel.{u, v} Y) : Channel.{u, v} Y where
  Input := W.Input × W.Input
  inputMeasure := W.inputMeasure.prod W.inputMeasure
  kernel := (pairKernel W).map (fun p : Y × Y ↦ p.1 + p.2)
  instIsMarkovKernel := Kernel.IsMarkovKernel.map (pairKernel W) measurable_add

/-- The plus-channel `W₁ : (𝒵 × 𝒵) × Y → Y` in the pairwise polarizing transform `(W₀, W₁) ← W`,
mapping `(z₁, z₂, u₁)` to the conditional law of `U₂ = Y₂` given `(Z₁, Z₂, U₁) = (z₁, z₂, u₁)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oneChannel (W : Channel.{u, v} Y) [Nonempty Y] : Channel.{u, v} Y :=
  have : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  { Input := (W.Input × W.Input) × Y
    inputMeasure := (shearJointMeasure W).fst
    kernel := (shearJointMeasure W).condKernel }

/-- The pairwise polarizing transform `(W₀, W₁) ← W` of Definition 2. -/
@[nolint defsWithUnderscore]
noncomputable def pairwiseTransform (W : Channel.{u, v} Y) [Nonempty Y] :
    Channel.{u, v} Y × Channel.{u, v} Y :=
  (W.zeroChannel, W.oneChannel)

omit [T2Space Y] [CompactSpace Y] in
theorem zeroChannel_kernel_apply (W : Channel.{u, v} Y) (z₁ z₂ : W.Input) :
    W.zeroChannel.kernel (z₁, z₂) = (W.kernel z₁) ∗ (W.kernel z₂) := by
  change ((pairKernel W).map (fun p : Y × Y ↦ p.1 + p.2)) (z₁, z₂) = _
  rw [Kernel.map_apply _ measurable_add, pairKernel_apply, Measure.conv]

omit [T2Space Y] [CompactSpace Y] in
private lemma fst_shearJointMeasure (W : Channel.{u, v} Y) :
    (shearJointMeasure W).fst = W.zeroChannel.jointMeasure := by
  ext s hs
  rw [Measure.fst_apply hs, shearJointMeasure,
    Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable (hs.preimage measurable_fst)]
  change ((W.inputMeasure.prod W.inputMeasure) ⊗ₘ shearKernel W)
      (MeasurableEquiv.prodAssoc.symm ⁻¹' (Prod.fst ⁻¹' s)) =
    ((W.inputMeasure.prod W.inputMeasure) ⊗ₘ ((pairKernel W).map (fun p : Y × Y ↦ p.1 + p.2))) s
  rw [Measure.compProd_apply hs,
    Measure.compProd_apply ((hs.preimage measurable_fst).preimage
      MeasurableEquiv.prodAssoc.symm.measurable)]
  refine lintegral_congr fun z ↦ ?_
  change (shearKernel W z) (Prod.mk z ⁻¹'
      (MeasurableEquiv.prodAssoc.symm ⁻¹' (Prod.fst ⁻¹' s))) =
    ((pairKernel W).map (fun p : Y × Y ↦ p.1 + p.2) z) (Prod.mk z ⁻¹' s)
  rw [shearKernel, Kernel.map_apply _ (addShearMeasurableEquiv Y).measurable,
    Kernel.map_apply _ measurable_add, ← Set.preimage_comp, ← Set.preimage_comp,
    Measure.map_apply (addShearMeasurableEquiv Y).measurable
      (hs.preimage (measurable_fst.comp
        (MeasurableEquiv.prodAssoc.symm.measurable.comp measurable_prodMk_left))),
    Measure.map_apply measurable_add (hs.preimage measurable_prodMk_left)]
  rfl

/-- **Chain-rule conservation of conditional relative entropy** under `(W₀, W₁) ← W`:
`D(W₀) + D(W₁) = 2 D(W)`. -/
theorem condKlDiv_zeroChannel_add_oneChannel (W : Channel.{u, v} Y) [Nonempty Y] :
    W.zeroChannel.condKlDiv + W.oneChannel.condKlDiv = 2 * W.condKlDiv := by
  have : StandardBorelSpace Y := standardBorelSpace_of_compact_t2_secondCountable Y
  let μ₀ : Measure (W.Input × W.Input) := W.inputMeasure.prod W.inputMeasure
  let μY : Measure Y := Measure.addHaarProbMeasure Y
  have hchain : W.zeroChannel.condKlDiv + W.oneChannel.condKlDiv =
      klDiv (shearJointMeasure W) ((μ₀.prod μY).prod μY) := by
    have h1 : W.oneChannel.condKlDiv =
        ∫⁻ x, klDiv ((shearJointMeasure W).condKernel x) μY ∂(shearJointMeasure W).fst := by
      rw [condKlDiv_eq_lintegral]
      rfl
    have h0 : W.zeroChannel.condKlDiv = klDiv (shearJointMeasure W).fst (μ₀.prod μY) := by
      rw [condKlDiv_def, fst_shearJointMeasure]
      rfl
    have hdis : klDiv (shearJointMeasure W) ((μ₀.prod μY).prod μY) =
        klDiv (shearJointMeasure W).fst (μ₀.prod μY) +
          ∫⁻ x, klDiv ((shearJointMeasure W).condKernel x) μY ∂(shearJointMeasure W).fst := by
      conv_lhs => rw [← (shearJointMeasure W).disintegrate (shearJointMeasure W).condKernel,
        ← Measure.compProd_const]
      rw [TauCeti.klDiv_compProd_eq_add_lintegral]
      simp only [Kernel.const_apply]
    rw [h0, h1, hdis]
  have hshear_map :
      (shearJointMeasure W).map MeasurableEquiv.prodAssoc = μ₀ ⊗ₘ shearKernel W := by
    rw [shearJointMeasure, Measure.map_map MeasurableEquiv.prodAssoc.measurable
      MeasurableEquiv.prodAssoc.symm.measurable]
    simp [μ₀]
  have hstep2 :
      klDiv (shearJointMeasure W) ((μ₀.prod μY).prod μY) =
        ∫⁻ z, klDiv (shearKernel W z) (μY.prod μY) ∂μ₀ := by
    rw [← klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodAssoc, hshear_map,
      Measure.prodAssoc_prod (μ := μ₀) (ν := μY) (τ := μY), ← Measure.compProd_const,
      TauCeti.klDiv_compProd_right]
    simp only [Kernel.const_apply]
  have hpoint : ∀ z : W.Input × W.Input,
      klDiv (shearKernel W z) (μY.prod μY) =
        klDiv (W.kernel z.1) μY + klDiv (W.kernel z.2) μY := fun z ↦ by
    have hμY : μY.prod μY = (μY.prod μY).map (addShearMeasurableEquiv Y) :=
      (measurePreserving_addShear Y).map_eq.symm
    rw [shearKernel, Kernel.map_apply _ (addShearMeasurableEquiv Y).measurable,
      pairKernel_apply]
    conv_lhs => rw [hμY]
    rw [klDiv_map_measurableEquiv _ _ (addShearMeasurableEquiv Y), TauCeti.klDiv_prod_prod]
  let g : W.Input → ℝ≥0∞ := fun x ↦ klDiv (W.kernel x) μY
  have hg : Measurable g :=
    Kernel.measurable_klDiv W.kernel (Kernel.const W.Input μY)
  have hint1 : (∫⁻ z : W.Input × W.Input, g z.1 ∂(W.inputMeasure.prod W.inputMeasure)) =
      ∫⁻ x, g x ∂W.inputMeasure := by
    rw [lintegral_prod (fun z : W.Input × W.Input ↦ g z.1) (hg.comp measurable_fst).aemeasurable]
    simp [lintegral_const, measure_univ]
  have hint2 : (∫⁻ z : W.Input × W.Input, g z.2 ∂(W.inputMeasure.prod W.inputMeasure)) =
      ∫⁻ y, g y ∂W.inputMeasure := by
    rw [lintegral_prod (fun z : W.Input × W.Input ↦ g z.2) (hg.comp measurable_snd).aemeasurable]
    simp [lintegral_const, measure_univ]
  rw [hchain, hstep2]
  simp_rw [hpoint]
  change (∫⁻ z : W.Input × W.Input, (g z.1 + g z.2) ∂(W.inputMeasure.prod W.inputMeasure)) = _
  rw [lintegral_add_left (f := fun z : W.Input × W.Input ↦ g z.1) (hg.comp measurable_fst),
    hint1, hint2, ← two_mul, condKlDiv_eq_lintegral]

omit [T2Space Y] in
/-- **Data-processing inequality** for `W₀`: `D(W₀) ≤ D(W)`. -/
theorem condKlDiv_zeroChannel_le (W : Channel.{u, v} Y) :
    W.zeroChannel.condKlDiv ≤ W.condKlDiv := by
  rw [condKlDiv_eq_lintegral, condKlDiv_eq_lintegral]
  have hmeas0 : Measurable fun z : W.zeroChannel.Input ↦
      klDiv (W.zeroChannel.kernel z) (Measure.addHaarProbMeasure Y) :=
    Kernel.measurable_klDiv W.zeroChannel.kernel
      (Kernel.const W.zeroChannel.Input (Measure.addHaarProbMeasure Y))
  have hmeas : Measurable fun z : W.Input × W.Input ↦
      klDiv (W.zeroChannel.kernel z) (Measure.addHaarProbMeasure Y) := hmeas0
  change (∫⁻ z : W.Input × W.Input,
      klDiv (W.zeroChannel.kernel z) (Measure.addHaarProbMeasure Y)
        ∂(W.inputMeasure.prod W.inputMeasure)) ≤ _
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_mono fun z₁ ↦ ?_
  have hle : ∀ z₂ : W.Input,
      klDiv (W.zeroChannel.kernel (z₁, z₂)) (Measure.addHaarProbMeasure Y) ≤
        klDiv (W.kernel z₁) (Measure.addHaarProbMeasure Y) := fun z₂ ↦ by
    rw [zeroChannel_kernel_apply]
    exact klDiv_conv_le_left (W.kernel z₁) (W.kernel z₂)
  calc ∫⁻ z₂, klDiv (W.zeroChannel.kernel (z₁, z₂)) (Measure.addHaarProbMeasure Y)
        ∂W.inputMeasure
      ≤ ∫⁻ _, klDiv (W.kernel z₁) (Measure.addHaarProbMeasure Y) ∂W.inputMeasure :=
        lintegral_mono hle
    _ = klDiv (W.kernel z₁) (Measure.addHaarProbMeasure Y) := by
        rw [lintegral_const, measure_univ, mul_one]

omit [T2Space Y] in
/-- **Data-processing inequality** for conditional differential entropy: `h(W) ≤ h(W₀)`. -/
theorem entropy_le_zeroChannel (W : Channel.{u, v} Y) :
    W.entropy ≤ W.zeroChannel.entropy := by
  rw [entropy_eq_neg_condKlDiv, entropy_eq_neg_condKlDiv, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact condKlDiv_zeroChannel_le W

omit [T2Space Y] in
theorem condKlDiv_zeroChannel_ne_top (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤) :
    W.zeroChannel.condKlDiv ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (condKlDiv_zeroChannel_le W)

theorem condKlDiv_oneChannel_ne_top (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) : W.oneChannel.condKlDiv ≠ ⊤ := by
  have hsum : W.zeroChannel.condKlDiv + W.oneChannel.condKlDiv ≠ ⊤ := by
    rw [condKlDiv_zeroChannel_add_oneChannel]
    exact ENNReal.mul_ne_top (by norm_num) hfin
  exact (ENNReal.add_ne_top.mp hsum).2

/-- **Real-valued entropy conservation** under `(W₀, W₁) ← W`: when `h(W) > -∞`, both `h(W₀)` and
`h(W₁)` are finite and `h(W₀) + h(W₁) = 2 h(W)`. -/
theorem entropy_zeroChannel_add_oneChannel (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.entropy ≠ ⊥) :
    W.zeroChannel.entropy.toReal + W.oneChannel.entropy.toReal = 2 * W.entropy.toReal := by
  have hkl : W.condKlDiv ≠ ⊤ := (entropy_ne_bot_iff W).mp hfin
  have hkl0 : W.zeroChannel.condKlDiv ≠ ⊤ := condKlDiv_zeroChannel_ne_top W hkl
  have hkl1 : W.oneChannel.condKlDiv ≠ ⊤ := condKlDiv_oneChannel_ne_top W hkl
  have hsum := congrArg ENNReal.toReal (condKlDiv_zeroChannel_add_oneChannel W)
  rw [ENNReal.toReal_add hkl0 hkl1, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hsum
  rw [entropy_eq_neg_condKlDiv, entropy_eq_neg_condKlDiv, entropy_eq_neg_condKlDiv,
    EReal.toReal_neg_eq, EReal.toReal_neg_eq, EReal.toReal_neg_eq,
    EReal.toReal_coe_ennreal, EReal.toReal_coe_ennreal, EReal.toReal_coe_ennreal]
  linarith only [hsum]

/-- **Negentropy conservation** under `(W₀, W₁) ← W`: when `D(W) < ∞`,
`I(W₀) + I(W₁) = 2 I(W)`. -/
theorem negEntropy_zeroChannel_add_oneChannel (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) :
    W.zeroChannel.negEntropy + W.oneChannel.negEntropy = 2 * W.negEntropy := by
  have hkl0 : W.zeroChannel.condKlDiv ≠ ⊤ := condKlDiv_zeroChannel_ne_top W hfin
  have hkl1 : W.oneChannel.condKlDiv ≠ ⊤ := condKlDiv_oneChannel_ne_top W hfin
  have hsum := congrArg ENNReal.toReal (condKlDiv_zeroChannel_add_oneChannel W)
  rw [ENNReal.toReal_add hkl0 hkl1, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hsum
  exact hsum

omit [T2Space Y] in
/-- `I(W₀) ≤ I(W)` when `D(W) < ∞`. -/
theorem negEntropy_zeroChannel_le (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤) :
    W.zeroChannel.negEntropy ≤ W.negEntropy :=
  ENNReal.toReal_mono hfin (condKlDiv_zeroChannel_le W)

/-- `I(W) ≤ I(W₁)` when `D(W) < ∞`. -/
theorem negEntropy_le_oneChannel (W : Channel.{u, v} Y) [Nonempty Y] (hfin : W.condKlDiv ≠ ⊤) :
    W.negEntropy ≤ W.oneChannel.negEntropy := by
  have hsum := negEntropy_zeroChannel_add_oneChannel W hfin
  have hle := negEntropy_zeroChannel_le W hfin
  linarith only [hsum, hle]

/-- Equal-magnitude opposite-sign entropy jumps `h(W₀) - h(W) = h(W) - h(W₁) ≥ 0`. -/
theorem negEntropy_sub_zeroChannel_eq_oneChannel_sub (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) :
    W.negEntropy - W.zeroChannel.negEntropy = W.oneChannel.negEntropy - W.negEntropy := by
  have hsum := negEntropy_zeroChannel_add_oneChannel W hfin
  linarith only [hsum]

end Pairwise

end Channel

end Papers.arxiv_2610_32760
