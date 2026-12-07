module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Lillo, Giulia Livieri, Gianluca
   Palmari, "Online Learning of Scale Parameters in Score-Driven Filters", arXiv:2608.09218
   (v4), https://arxiv.org/abs/2608.09218. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2608_09218.ConditionalGain
public import Papers.arxiv_2608_09218.LinkSpecializations
public import Papers.arxiv_2608_09218.ScorePullback

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient

/-!
# Dominated Conditional Differentiation Conditions and Compact Convex Exhaustions

Formalization of Section 3.1 and Appendix A.2 of Fabrizio Lillo, Giulia Livieri, and Gianluca
Palmari, *"Online Learning of Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `LocalCondDiff`, `localCondDiff_of_integrable`, `UniformCondDiff`,
  `integrable_realizedLoss_on_compact_convex`, `localCondDiff_of_uniformCondDiff`.
- `localCondDiff_of_scoreEnvelope`, `uniformCondDiff_of_scoreEnvelope`.
- `gainExhaustion`, `gainExhaustion_subset_interior_succ`, `iUnion_interior_gainExhaustion`,
  `exists_subset_gainExhaustion_of_isCompact`.
- `isAdmissibleGainSet_boxIcc`, `interior_boxIcc_eq_boxOpen`.

## Source correspondence

- Section 3.1 (`ass::local_condition`, `ass::global_condition`, score-envelope sufficient
  conditions) and Appendix A.2 (`app::proof_proposition_1` compact convex exhaustion).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace

noncomputable section

/-! ### 3. Dominated differentiation assumptions and sufficient score envelopes -/

section AssumptionsAndEnvelopes

/-- Assumption `ass::local_condition` (local conditional differentiation) relative to `mσ`. -/
def LocalCondDiff {Ω 𝒴 : Type*} (mσ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (t : ℤ) (α : EuclideanSpace ℝ (Fin k)) : Prop :=
  α ∈ interior 𝒜 ∧
    ∃ U : Set (EuclideanSpace ℝ (Fin k)), IsOpen U ∧ α ∈ U ∧ U ⊆ interior 𝒜 ∧
      (∀ᵐ ω ∂P, DifferentiableOn ℝ (realizedLoss p (yNext ω) (b ω) (H ω)) U) ∧
      (∃ M : Ω → ℝ, (∀ ω, 0 ≤ M ω) ∧ Measurable[ℱ (t + 1)] M ∧
        (∀ᵐ ω ∂P, Integrable M (condExpKernel P mσ ω)) ∧
        (∀ᵐ ω ∂P, ∀ u ∈ U, ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω)) ∧
      (∀ᵐ ω ∂P, Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') α)
        (condExpKernel P mσ ω))

theorem localCondDiff_iff {Ω 𝒴 : Type*} {mσ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {ℱ : Filtration ℤ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)} :
    LocalCondDiff mσ ℱ P p yNext b H 𝒜 t α ↔ α ∈ interior 𝒜 ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin k)), IsOpen U ∧ α ∈ U ∧ U ⊆ interior 𝒜 ∧
        (∀ᵐ ω ∂P, DifferentiableOn ℝ (realizedLoss p (yNext ω) (b ω) (H ω)) U) ∧
        (∃ M : Ω → ℝ, (∀ ω, 0 ≤ M ω) ∧ Measurable[ℱ (t + 1)] M ∧
          (∀ᵐ ω ∂P, Integrable M (condExpKernel P mσ ω)) ∧
          (∀ᵐ ω ∂P, ∀ u ∈ U, ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω)) ∧
        (∀ᵐ ω ∂P, Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') α)
          (condExpKernel P mσ ω)) := Iff.rfl

/-- Bridge from global $P$-integrability of $M$ and $L_{t+1}(\alpha)$ to `LocalCondDiff`. -/
theorem localCondDiff_of_integrable {Ω 𝒴 : Type*} (mσ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hα : α ∈ interior 𝒜) {U : Set (EuclideanSpace ℝ (Fin k))} (hU_open : IsOpen U)
    (hαU : α ∈ U) (hU_sub : U ⊆ interior 𝒜)
    (hdiff : ∀ᵐ ω ∂P, DifferentiableOn ℝ (realizedLoss p (yNext ω) (b ω) (H ω)) U)
    {M : Ω → ℝ} (hM_nn : ∀ ω, 0 ≤ M ω) (hM_meas : Measurable[ℱ (t + 1)] M)
    (hM_int : Integrable M P)
    (hM_bd : ∀ᵐ ω ∂P, ∀ u ∈ U, ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω)
    (hL_int : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) α) P) :
    LocalCondDiff mσ ℱ P p yNext b H 𝒜 t α :=
  ⟨hα, U, hU_open, hαU, hU_sub, hdiff,
    ⟨M, hM_nn, hM_meas, hM_int.condExpKernel_ae (m := mσ), hM_bd⟩,
    hL_int.condExpKernel_ae (m := mσ)⟩

/-- Assumption `ass::global_condition` (uniform conditional differentiation) relative to `mσ`. -/
def UniformCondDiff {Ω 𝒴 : Type*} (mσ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (t : ℤ) : Prop :=
  (∀ 𝒦 : Set (EuclideanSpace ℝ (Fin k)), 𝒦.Nonempty → IsCompact 𝒦 → Convex ℝ 𝒦 →
    𝒦 ⊆ interior 𝒜 →
    (∃ V : Set (EuclideanSpace ℝ (Fin k)), IsOpen V ∧ 𝒦 ⊆ V ∧
      (∀ᵐ ω ∂P, DifferentiableOn ℝ (realizedLoss p (yNext ω) (b ω) (H ω)) V)) ∧
    (∃ M : Ω → ℝ, (∀ ω, 0 ≤ M ω) ∧ Measurable[ℱ (t + 1)] M ∧
      (∀ᵐ ω ∂P, Integrable M (condExpKernel P mσ ω)) ∧
      (∀ᵐ ω ∂P, ∀ u ∈ 𝒦, ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω)) ∧
    (∃ u₀ ∈ 𝒦, ∀ᵐ ω ∂P, Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') u₀)
      (condExpKernel P mσ ω))) ∧
  (∃ Gtilde : Ω → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k),
    Measurable (Function.uncurry Gtilde) ∧
    (∀ᵐ ω ∂P, ContinuousOn (Gtilde ω) (interior 𝒜)) ∧
    (∀ᵐ ω ∂P, ∀ u ∈ interior 𝒜,
      Gtilde ω u = gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u))

theorem uniformCondDiff_iff {Ω 𝒴 : Type*} {mσ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {ℱ : Filtration ℤ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} :
    UniformCondDiff mσ ℱ P p yNext b H 𝒜 t ↔
      (∀ 𝒦 : Set (EuclideanSpace ℝ (Fin k)), 𝒦.Nonempty → IsCompact 𝒦 → Convex ℝ 𝒦 →
        𝒦 ⊆ interior 𝒜 →
        (∃ V : Set (EuclideanSpace ℝ (Fin k)), IsOpen V ∧ 𝒦 ⊆ V ∧
          (∀ᵐ ω ∂P, DifferentiableOn ℝ (realizedLoss p (yNext ω) (b ω) (H ω)) V)) ∧
        (∃ M : Ω → ℝ, (∀ ω, 0 ≤ M ω) ∧ Measurable[ℱ (t + 1)] M ∧
          (∀ᵐ ω ∂P, Integrable M (condExpKernel P mσ ω)) ∧
          (∀ᵐ ω ∂P, ∀ u ∈ 𝒦, ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω)) ∧
        (∃ u₀ ∈ 𝒦, ∀ᵐ ω ∂P, Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') u₀)
          (condExpKernel P mσ ω))) ∧
      (∃ Gtilde : Ω → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k),
        Measurable (Function.uncurry Gtilde) ∧
        (∀ᵐ ω ∂P, ContinuousOn (Gtilde ω) (interior 𝒜)) ∧
        (∀ᵐ ω ∂P, ∀ u ∈ interior 𝒜,
          Gtilde ω u = gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u)) := Iff.rfl

private lemma norm_sub_le_of_convex_gradient_bound {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {𝒦 V : Set (EuclideanSpace ℝ (Fin k))}
    (h𝒦_conv : Convex ℝ 𝒦) (hV_open : IsOpen V) (h𝒦V : 𝒦 ⊆ V)
    (hf_diff : DifferentiableOn ℝ f V) {M : ℝ} (hbd : ∀ u ∈ 𝒦, ‖gradient f u‖ ≤ M)
    {u u₀ : EuclideanSpace ℝ (Fin k)} (hu : u ∈ 𝒦) (hu₀ : u₀ ∈ 𝒦) :
    ‖f u - f u₀‖ ≤ M * ‖u - u₀‖ := by
  refine h𝒦_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun v ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) (gradient f v))
    (fun v hv ↦ ?_) (fun v hv ↦ ?_) hu₀ hu
  · exact (hf_diff.differentiableAt
      (hV_open.mem_nhds (h𝒦V hv))).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  · rw [LinearIsometryEquiv.norm_map]; exact hbd v hv

theorem integrable_realizedLoss_of_convex_bound_measure {Ω 𝒴 : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒴] (μ : Measure Ω) {m k : ℕ}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    {𝒦 V : Set (EuclideanSpace ℝ (Fin k))} (h𝒦_conv : Convex ℝ 𝒦)
    (hV_open : IsOpen V) (h𝒦V : 𝒦 ⊆ V)
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableOn ℝ (realizedLoss p (yNext ω) (b ω) (H ω)) V)
    {M : Ω → ℝ} (hM_int : Integrable M μ)
    (hM_bd : ∀ᵐ ω ∂μ, ∀ u ∈ 𝒦, ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω)
    {u₀ : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ∈ 𝒦)
    (hL₀_int : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u₀) μ) :
    ∀ u ∈ 𝒦, Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u) μ := fun u hu ↦ by
  refine (hL₀_int.norm.add (hM_int.const_mul ‖u - u₀‖)).mono'
    (measurable_realizedLoss_fixed hp hyNext hb hH u).aestronglyMeasurable ?_
  filter_upwards [hdiff, hM_bd] with ω hdω hmω
  have hsub := norm_sub_le_of_convex_gradient_bound h𝒦_conv hV_open h𝒦V hdω hmω hu hu₀
  have htri : ‖realizedLoss p (yNext ω) (b ω) (H ω) u‖ ≤
      ‖realizedLoss p (yNext ω) (b ω) (H ω) u₀‖ +
        ‖realizedLoss p (yNext ω) (b ω) (H ω) u - realizedLoss p (yNext ω) (b ω) (H ω) u₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (realizedLoss p (yNext ω) (b ω) (H ω) u₀)
      (realizedLoss p (yNext ω) (b ω) (H ω) u - realizedLoss p (yNext ω) (b ω) (H ω) u₀)
  simp only [Pi.add_apply]; linarith [mul_comm (M ω) ‖u - u₀‖]

/-- **Mean-value extension lemma (`main.tex:2452–2455`)**: on a convex set $\mathcal{K}$ inside an
open differentiability domain, base-point conditional integrability at $u^\circ \in \mathcal{K}$
and a conditionally integrable gradient envelope imply conditional integrability for all $u \in
\mathcal{K}$ outside one null set. -/
theorem integrable_realizedLoss_on_compact_convex {Ω 𝒴 : Type*} {mσ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒴]
    (hmσ : mσ ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    {𝒦 V : Set (EuclideanSpace ℝ (Fin k))} (h𝒦_conv : Convex ℝ 𝒦)
    (hV_open : IsOpen V) (h𝒦V : 𝒦 ⊆ V)
    (hdiff : ∀ᵐ ω ∂P, DifferentiableOn ℝ (realizedLoss p (yNext ω) (b ω) (H ω)) V)
    {M : Ω → ℝ} (hM_int : ∀ᵐ ω ∂P, Integrable M (condExpKernel P mσ ω))
    (hM_bd : ∀ᵐ ω ∂P, ∀ u ∈ 𝒦, ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω)
    {u₀ : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ∈ 𝒦)
    (hL₀_int : ∀ᵐ ω ∂P, Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') u₀)
      (condExpKernel P mσ ω)) :
    ∀ᵐ ω ∂P, ∀ u ∈ 𝒦, Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') u)
      (condExpKernel P mσ ω) := by
  filter_upwards [ae_ae_condExpKernel_of_ae hmσ P hdiff, hM_int,
    ae_ae_condExpKernel_of_ae hmσ P hM_bd, hL₀_int] with ω hdω hMi hMb hL0
  exact integrable_realizedLoss_of_convex_bound_measure (condExpKernel P mσ ω) hp hyNext hb hH
    h𝒦_conv hV_open h𝒦V hdω hMi hMb hu₀ hL0

/-- Global $P$-integrability of $L_{t+1}(\alpha)$ at a random gain $\alpha \in \mathcal{K}$ a.s.
from compact-convex base-point integrability and a $P$-integrable gradient envelope $M$. -/
theorem integrable_realizedLoss_of_bound_global {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒴] (P : Measure Ω) {m k : ℕ}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    {𝒦 V : Set (EuclideanSpace ℝ (Fin k))} (h𝒦_comp : IsCompact 𝒦) (h𝒦_conv : Convex ℝ 𝒦)
    (hV_open : IsOpen V) (h𝒦V : 𝒦 ⊆ V)
    (hdiff : ∀ᵐ ω ∂P, DifferentiableOn ℝ (realizedLoss p (yNext ω) (b ω) (H ω)) V)
    {M : Ω → ℝ} (hM_int : Integrable M P)
    (hM_bd : ∀ᵐ ω ∂P, ∀ u ∈ 𝒦, ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω)
    {u₀ : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ∈ 𝒦)
    (hL₀_int : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u₀) P)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα_meas : Measurable α) (hα_mem : ∀ᵐ ω ∂P, α ω ∈ 𝒦) :
    Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) P := by
  obtain ⟨R, hR⟩ := h𝒦_comp.isBounded.exists_norm_le
  have hmeas : AEStronglyMeasurable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) P := by
    have hm : Measurable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) := by
      have hfun : (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) =
          fun ω ↦ -Real.log (Function.uncurry p (yNext ω, hatLambda (b ω) (H ω) (α ω))) :=
        funext fun ω ↦ realizedLoss_def p (yNext ω) (b ω) (H ω) (α ω)
      rw [hfun]
      refine Real.measurable_log.neg.comp (hp.comp (hyNext.prodMk (hb.add ?_)))
      have hlin : (fun ω ↦ (H ω).toEuclideanLin (α ω)) =
          fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin k, H ω i j * α ω j) :=
        funext fun ω ↦ by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hlin]
      exact (@WithLp.measurable_toLp 2 (Fin m → ℝ) _).comp (@Measurable.of_eval Ω (Fin m) _ mΩ _ _
        fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          ((@Matrix.measurable_apply (Fin m) (Fin k) ℝ _ i j).comp hH).mul
            ((measurable_pi_apply j).comp ((@WithLp.measurable_ofLp 2 (Fin k → ℝ) _).comp
              hα_meas)))
    exact hm.aestronglyMeasurable
  refine (hL₀_int.norm.add (hM_int.const_mul (R + ‖u₀‖))).mono' hmeas ?_
  filter_upwards [hdiff, hM_bd, hα_mem] with ω hdω hmω hαω
  have hdist : ‖α ω - u₀‖ ≤ R + ‖u₀‖ :=
    (norm_sub_le (α ω) u₀).trans (add_le_add (hR (α ω) hαω) le_rfl)
  have hsub := norm_sub_le_of_convex_gradient_bound h𝒦_conv hV_open h𝒦V hdω hmω hαω hu₀
  have hMnn : 0 ≤ M ω := (norm_nonneg _).trans (hmω u₀ hu₀)
  have hmul : M ω * ‖α ω - u₀‖ ≤ (R + ‖u₀‖) * M ω := by
    rw [mul_comm (R + ‖u₀‖)]; exact mul_le_mul_of_nonneg_left hdist hMnn
  have htri : ‖realizedLoss p (yNext ω) (b ω) (H ω) (α ω)‖ ≤
      ‖realizedLoss p (yNext ω) (b ω) (H ω) u₀‖ +
        ‖realizedLoss p (yNext ω) (b ω) (H ω) (α ω) -
          realizedLoss p (yNext ω) (b ω) (H ω) u₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (realizedLoss p (yNext ω) (b ω) (H ω) u₀)
      (realizedLoss p (yNext ω) (b ω) (H ω) (α ω) - realizedLoss p (yNext ω) (b ω) (H ω) u₀)
  simp only [Pi.add_apply]; linarith

/-- `UniformCondDiff` implies `LocalCondDiff` at every interior gain
$\alpha \in \inter(\mathcal{A})$. -/
theorem localCondDiff_of_uniformCondDiff {Ω 𝒴 : Type*} {mσ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒴]
    {ℱ : Filtration ℤ mΩ} (hmσ : mσ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {m k : ℕ}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    (hunif : UniformCondDiff mσ ℱ P p yNext b H 𝒜 t) (hα : α ∈ interior 𝒜) :
    LocalCondDiff mσ ℱ P p yNext b H 𝒜 t α := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hα)
  let 𝒦 := Metric.closedBall α (r / 2)
  have h𝒦_sub : 𝒦 ⊆ interior 𝒜 := fun x hx ↦ hr_sub
    (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hr_pos)))
  obtain ⟨⟨V, hV_open, h𝒦V, hdiff⟩, ⟨M, hM_nn, hM_meas, hM_int, hM_bd⟩, ⟨u₀, hu₀, hL₀⟩⟩ :=
    hunif.1 𝒦 ⟨α, Metric.mem_closedBall_self (half_pos hr_pos).le⟩
      (isCompact_closedBall α (r / 2)) (convex_closedBall α (r / 2)) h𝒦_sub
  have hLα := (integrable_realizedLoss_on_compact_convex hmσ P hp hyNext hb hH
    (convex_closedBall α (r / 2)) hV_open h𝒦V hdiff hM_int hM_bd hu₀ hL₀).mono fun _ hω ↦
      hω α (Metric.mem_closedBall_self (half_pos hr_pos).le)
  exact ⟨hα, V ∩ Metric.ball α (r / 2) ∩ interior 𝒜,
    (hV_open.inter Metric.isOpen_ball).inter isOpen_interior,
    ⟨⟨h𝒦V (Metric.mem_closedBall_self (half_pos hr_pos).le),
      Metric.mem_ball_self (half_pos hr_pos)⟩, hα⟩,
    fun _ hx ↦ hx.2, hdiff.mono fun _ hd ↦ hd.mono fun _ hx ↦ hx.1.1,
    ⟨M, hM_nn, hM_meas, hM_int, hM_bd.mono fun _ hm u hu ↦
      hm u (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hu.1.2).le)⟩, hLα⟩

private lemma continuous_opNorm_toEuclideanLin (m k : ℕ) :
    Continuous (fun H : Matrix (Fin m) (Fin k) ℝ ↦ ‖H.toEuclideanLin.toContinuousLinearMap‖) := by
  let L0 : Matrix (Fin m) (Fin k) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun H ↦ H.toEuclideanLin
      map_add' := fun A B ↦ by ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      map_smul' := fun c A ↦ by
        ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum] }
  let L := LinearMap.toContinuousLinearMap.toLinearMap.comp L0
  exact continuous_norm.comp L.continuous_of_finiteDimensional

/-- General score-envelope criterion for `LocalCondDiff` relative to `mσ` (`main.tex:700–719`). -/
theorem localCondDiff_of_scoreEnvelope_general {Ω 𝒴 : Type*} (mσ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hα : α ∈ interior 𝒜) {U : Set (EuclideanSpace ℝ (Fin k))} (hU_open : IsOpen U)
    (hαU : α ∈ U) (hU_sub : U ⊆ interior 𝒜) (hH_meas : Measurable[ℱ (t + 1)] H)
    (hlog_diff : ∀ᵐ ω ∂P, ∀ u ∈ U,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) u))
    {Φ : Ω → ℝ} (hΦ_nn : ∀ ω, 0 ≤ Φ ω) (hΦ_meas : Measurable[ℱ (t + 1)] Φ)
    (hM_int : ∀ᵐ ω ∂P, Integrable (fun ω' ↦
      ‖(H ω').toEuclideanLin.toContinuousLinearMap‖ * Φ ω') (condExpKernel P mσ ω))
    (hΦ_bd : ∀ᵐ ω ∂P, ∀ u ∈ U, ‖counterfactualNextScore p (yNext ω) (b ω) (H ω) u‖ ≤ Φ ω)
    (hL_int : ∀ᵐ ω ∂P, Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') α)
      (condExpKernel P mσ ω)) :
    LocalCondDiff mσ ℱ P p yNext b H 𝒜 t α := by
  let M : Ω → ℝ := fun ω ↦ ‖(H ω).toEuclideanLin.toContinuousLinearMap‖ * Φ ω
  refine ⟨hα, U, hU_open, hαU, hU_sub,
    hlog_diff.mono fun ω hω u hu ↦
      (hasGradientAt_realizedLoss (hω u hu)).differentiableAt.differentiableWithinAt,
    ⟨M, fun ω ↦ mul_nonneg (norm_nonneg _) (hΦ_nn ω),
      ((continuous_opNorm_toEuclideanLin m k).measurable.comp hH_meas).mul hΦ_meas,
      hM_int, ?_⟩, hL_int⟩
  filter_upwards [hlog_diff, hΦ_bd] with ω hdw hφw u hu
  rw [gradient_realizedLoss_eq (hdw u hu)]
  exact (norm_realizedGainGrad_le p (yNext ω) (b ω) (H ω) u).trans
    (mul_le_mul_of_nonneg_left (hφw u hu) (norm_nonneg _))

/-- $\mathcal{F}_t$-measurable score-envelope criterion for `LocalCondDiff` (`main.tex:700–719`). -/
theorem localCondDiff_of_scoreEnvelope {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hα : α ∈ interior 𝒜) {U : Set (EuclideanSpace ℝ (Fin k))} (hU_open : IsOpen U)
    (hαU : α ∈ U) (hU_sub : U ⊆ interior 𝒜) (hH_meas : Measurable[ℱ t] H)
    (hlog_diff : ∀ᵐ ω ∂P, ∀ u ∈ U,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) u))
    {Φ : Ω → ℝ} (hΦ_nn : ∀ ω, 0 ≤ Φ ω) (hΦ_meas : Measurable[ℱ (t + 1)] Φ)
    (hΦ_int : ∀ᵐ ω ∂P, Integrable Φ (condExpKernel P (ℱ t) ω))
    (hΦ_bd : ∀ᵐ ω ∂P, ∀ u ∈ U, ‖counterfactualNextScore p (yNext ω) (b ω) (H ω) u‖ ≤ Φ ω)
    (hL_int : ∀ᵐ ω ∂P, Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') α)
      (condExpKernel P (ℱ t) ω)) :
    LocalCondDiff (ℱ t) ℱ P p yNext b H 𝒜 t α := by
  have hM_int : ∀ᵐ ω ∂P, Integrable (fun ω' ↦
      ‖(H ω').toEuclideanLin.toContinuousLinearMap‖ * Φ ω') (condExpKernel P (ℱ t) ω) := by
    filter_upwards [ae_ae_eq_self_condExpKernel_matrix (ℱ.le t) P hH_meas, hΦ_int]
      with ω hHw hΦw
    refine (hΦw.const_mul ‖(H ω).toEuclideanLin.toContinuousLinearMap‖).congr ?_
    filter_upwards [hHw] with ω' hω'; rw [hω']
  exact localCondDiff_of_scoreEnvelope_general (ℱ t) ℱ P hα hU_open hαU hU_sub
    (hH_meas.mono (ℱ.mono (le_add_of_nonneg_right zero_le_one)) le_rfl)
    hlog_diff hΦ_nn hΦ_meas hM_int hΦ_bd hL_int

/-- Sufficient score-envelope criterion for `UniformCondDiff` (`main.tex:700–719`). -/
theorem uniformCondDiff_of_scoreEnvelope {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace 𝒴] (ℱ : Filtration ℤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ}
    (hyNext : Measurable yNext) (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    (hs_meas : Measurable (Function.uncurry (stateScore p)))
    (hs_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun l ↦ stateScore p (yNext ω) l) (reachableSet (b ω) (H ω) (interior 𝒜)))
    (hlog_int : ∀ᵐ ω ∂P, ∀ u ∈ interior 𝒜,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) u))
    (hcompact : ∀ 𝒦 : Set (EuclideanSpace ℝ (Fin k)), 𝒦.Nonempty → IsCompact 𝒦 → Convex ℝ 𝒦 →
      𝒦 ⊆ interior 𝒜 →
      (∃ V : Set (EuclideanSpace ℝ (Fin k)), IsOpen V ∧ 𝒦 ⊆ V ∧ ∀ᵐ ω ∂P, ∀ u ∈ V,
        DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) u)) ∧
      (∃ Φ : Ω → ℝ, (∀ ω, 0 ≤ Φ ω) ∧ Measurable[ℱ (t + 1)] Φ ∧
        (∀ᵐ ω ∂P, Integrable Φ (condExpKernel P (ℱ t) ω)) ∧
        (∀ᵐ ω ∂P, ∀ u ∈ 𝒦, ‖counterfactualNextScore p (yNext ω) (b ω) (H ω) u‖ ≤ Φ ω)) ∧
      (∃ u₀ ∈ 𝒦, ∀ᵐ ω ∂P, Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') u₀)
        (condExpKernel P (ℱ t) ω))) :
    UniformCondDiff (ℱ t) ℱ P p yNext b H 𝒜 t := by
  have hb_mΩ : Measurable b := hb.mono (ℱ.le t) le_rfl
  have hH_mΩ : Measurable H := hH.mono (ℱ.le t) le_rfl
  have hH_t1 : Measurable[ℱ (t + 1)] H :=
    hH.mono (ℱ.mono (le_add_of_nonneg_right zero_le_one)) le_rfl
  refine ⟨fun 𝒦 h𝒦_ne h𝒦_comp h𝒦_conv h𝒦_sub ↦ ?_, ?_⟩
  · obtain ⟨⟨V, hV_open, h𝒦V, hV_diff⟩, ⟨Φ, hΦ_nn, hΦ_meas, hΦ_int, hΦ_bd⟩,
      ⟨u₀, hu₀, hL₀⟩⟩ := hcompact 𝒦 h𝒦_ne h𝒦_comp h𝒦_conv h𝒦_sub
    let M : Ω → ℝ := fun ω ↦ ‖(H ω).toEuclideanLin.toContinuousLinearMap‖ * Φ ω
    have hM_int : ∀ᵐ ω ∂P, Integrable M (condExpKernel P (ℱ t) ω) := by
      filter_upwards [ae_ae_eq_self_condExpKernel_matrix (ℱ.le t) P hH, hΦ_int] with ω hHw hΦw
      refine (hΦw.const_mul ‖(H ω).toEuclideanLin.toContinuousLinearMap‖).congr ?_
      filter_upwards [hHw] with ω' hω'; simp [M, hω']
    have hM_bd : ∀ᵐ ω ∂P, ∀ u ∈ 𝒦,
        ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω := by
      filter_upwards [hlog_int, hΦ_bd] with ω hdw hφw u hu
      rw [gradient_realizedLoss_eq (hdw u (h𝒦_sub hu))]
      exact (norm_realizedGainGrad_le p (yNext ω) (b ω) (H ω) u).trans
        (mul_le_mul_of_nonneg_left (hφw u hu) (norm_nonneg _))
    refine ⟨⟨V, hV_open, h𝒦V, hV_diff.mono fun ω hw u hu ↦
        (hasGradientAt_realizedLoss (hw u hu)).differentiableAt.differentiableWithinAt⟩,
      ⟨M, fun ω ↦ mul_nonneg (norm_nonneg _) (hΦ_nn ω),
        ((continuous_opNorm_toEuclideanLin m k).measurable.comp hH_t1).mul hΦ_meas,
        hM_int, hM_bd⟩, ⟨u₀, hu₀, hL₀⟩⟩
  · let Gtilde : Ω → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
      fun ω u ↦ realizedGainGrad p (yNext ω) (b ω) (H ω) u
    have hhat_meas : Measurable (fun z : Ω × EuclideanSpace ℝ (Fin k) ↦
        hatLambda (b z.1) (H z.1) z.2) := by
      refine (hb_mΩ.comp measurable_fst).add ?_
      have hlin : (fun z : Ω × EuclideanSpace ℝ (Fin k) ↦ (H z.1).toEuclideanLin z.2) =
          fun z ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin k, H z.1 i j * z.2 j) :=
        funext fun z ↦ by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hlin]
      exact (@WithLp.measurable_toLp 2 (Fin m → ℝ) _).comp (@Measurable.of_eval _ (Fin m) _ _ _ _
        fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          (((@Matrix.measurable_apply (Fin m) (Fin k) ℝ _ i j).comp hH_mΩ).comp
            measurable_fst).mul ((measurable_pi_apply j).comp
              ((@WithLp.measurable_ofLp 2 (Fin k → ℝ) _).comp measurable_snd)))
    have hs_comp : Measurable (fun z : Ω × EuclideanSpace ℝ (Fin k) ↦
        counterfactualNextScore p (yNext z.1) (b z.1) (H z.1) z.2) :=
      hs_meas.comp ((hyNext.comp measurable_fst).prodMk hhat_meas)
    have hG_meas : Measurable (Function.uncurry Gtilde) := by
      have hfun : Function.uncurry Gtilde =
          fun z ↦ WithLp.toLp 2 (fun j : Fin k ↦ -∑ i : Fin m,
            H z.1 i j * counterfactualNextScore p (yNext z.1) (b z.1) (H z.1) z.2 i) := by
        funext ⟨ω, u⟩; ext j
        dsimp only [Gtilde, Function.uncurry_apply_pair]
        rw [realizedGainGrad_def, PiLp.neg_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hfun]
      exact (@WithLp.measurable_toLp 2 (Fin k → ℝ) _).comp (@Measurable.of_eval _ (Fin k) _ _ _ _
        fun j ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
          (((@Matrix.measurable_apply (Fin m) (Fin k) ℝ _ i j).comp hH_mΩ).comp
            measurable_fst).mul ((measurable_pi_apply i).comp
              ((@WithLp.measurable_ofLp 2 (Fin m → ℝ) _).comp hs_comp))).neg)
    have hG_cont : ∀ᵐ ω ∂P, ContinuousOn (Gtilde ω) (interior 𝒜) := by
      filter_upwards [hs_cont] with ω hω
      have hhat_cont : Continuous (hatLambda (b ω) (H ω)) :=
        continuous_const.add (H ω).toEuclideanLin.continuous_of_finiteDimensional
      have hmaps : MapsTo (hatLambda (b ω) (H ω)) (interior 𝒜)
          (reachableSet (b ω) (H ω) (interior 𝒜)) := fun u hu ↦ ⟨u, hu, rfl⟩
      have hlin_cont : Continuous (fun s : EuclideanSpace ℝ (Fin m) ↦
          -((H ω).transpose.toEuclideanLin s)) :=
        ((H ω).transpose.toEuclideanLin.continuous_of_finiteDimensional).neg
      exact hlin_cont.comp_continuousOn (hω.comp hhat_cont.continuousOn hmaps)
    exact ⟨Gtilde, hG_meas, hG_cont,
      hlog_int.mono fun ω hω u hu ↦ (gradient_realizedLoss_eq (hω u hu)).symm⟩

end AssumptionsAndEnvelopes

/-! ### 4. Compact convex exhaustions of `interior 𝒜` -/

section Exhaustion

private lemma homothety_mem_interior {k : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))}
    (h𝒜 : Convex ℝ 𝒜) {α₀ x : EuclideanSpace ℝ (Fin k)} (hα₀ : α₀ ∈ interior 𝒜) (hx : x ∈ 𝒜)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : (1 - r) • α₀ + r • x ∈ interior 𝒜 := by
  rw [show (1 - r) • α₀ + r • x = x + (1 - r) • (α₀ - x) by module]
  exact h𝒜.add_smul_sub_mem_interior hx hα₀ ⟨sub_pos.mpr hr1, sub_le_self _ hr0⟩

private def homothetyHomeo {k : ℕ} (α₀ : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : r ≠ 0) :
    EuclideanSpace ℝ (Fin k) ≃ₜ EuclideanSpace ℝ (Fin k) where
  toFun x := (1 - r) • α₀ + r • x
  invFun y := r⁻¹ • (y - (1 - r) • α₀)
  left_inv x := by dsimp only; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
  right_inv y := by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
  continuous_toFun := (continuous_const (y := (1 - r) • α₀)).add
    ((continuous_const (y := r)).smul (continuous_id (X := EuclideanSpace ℝ (Fin k))))
  continuous_invFun := (continuous_const (y := r⁻¹)).smul
    ((continuous_id (X := EuclideanSpace ℝ (Fin k))).sub continuous_const)

/-- Explicit nested compact convex exhaustion $(\mathcal{K}_n)_{n \ge 0}$ of
$\inter(\mathcal{A})$ (`main.tex:2450–2452`). -/
def gainExhaustion {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (h𝒜 : IsAdmissibleGainSet 𝒜) (n : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  let α₀ := h𝒜.2.2.2.some
  let r : ℝ := 1 - 1 / ((n : ℝ) + 2)
  (fun x ↦ (1 - r) • α₀ + r • x) '' 𝒜

theorem nonempty_gainExhaustion {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (h𝒜 : IsAdmissibleGainSet 𝒜) (n : ℕ) : (gainExhaustion 𝒜 h𝒜 n).Nonempty := h𝒜.1.image _

theorem isCompact_gainExhaustion {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (h𝒜 : IsAdmissibleGainSet 𝒜) (n : ℕ) : IsCompact (gainExhaustion 𝒜 h𝒜 n) :=
  h𝒜.2.1.image ((continuous_const (y := (1 - (1 - 1 / ((n : ℝ) + 2))) • h𝒜.2.2.2.some)).add
    ((continuous_const (y := 1 - 1 / ((n : ℝ) + 2))).smul
      (continuous_id (X := EuclideanSpace ℝ (Fin k)))))

theorem convex_gainExhaustion {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (h𝒜 : IsAdmissibleGainSet 𝒜) (n : ℕ) : Convex ℝ (gainExhaustion 𝒜 h𝒜 n) := by
  let α₀ := h𝒜.2.2.2.some; let r : ℝ := 1 - 1 / ((n : ℝ) + 2)
  let f : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun x ↦ (1 - r) • α₀ + r • x
      linear := r • LinearMap.id
      map_vadd' := fun p v ↦ by simp [vadd_eq_add]; module }
  have himg : gainExhaustion 𝒜 h𝒜 n = f '' 𝒜 := rfl
  rw [himg]; exact h𝒜.2.2.1.affine_image f

theorem gainExhaustion_subset_interior {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (h𝒜 : IsAdmissibleGainSet 𝒜) (n : ℕ) : gainExhaustion 𝒜 h𝒜 n ⊆ interior 𝒜 := by
  rintro _ ⟨x, hx, rfl⟩
  have hr0 : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  exact homothety_mem_interior h𝒜.2.2.1 h𝒜.2.2.2.some_mem hx hr0 (sub_lt_self _ (by positivity))

theorem gainExhaustion_subset_interior_succ {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (h𝒜 : IsAdmissibleGainSet 𝒜) (n : ℕ) :
    gainExhaustion 𝒜 h𝒜 n ⊆ interior (gainExhaustion 𝒜 h𝒜 (n + 1)) := by
  let α₀ := h𝒜.2.2.2.some
  let r₁ : ℝ := 1 - 1 / ((n : ℝ) + 2)
  let r₂ : ℝ := 1 - 1 / (((n + 1 : ℕ) : ℝ) + 2)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hr₁₂ : r₁ < r₂ := by
    dsimp [r₁, r₂]; refine sub_lt_sub_left (div_lt_div_of_pos_left one_pos (by positivity) ?_) 1
    push_cast; linarith
  let e := homothetyHomeo α₀ hr₂_pos.ne'
  have hge : gainExhaustion 𝒜 h𝒜 (n + 1) = e '' 𝒜 := rfl
  rw [hge, ← e.image_interior 𝒜]; rintro _ ⟨x, hx, rfl⟩
  let q : ℝ := r₁ / r₂
  refine ⟨(1 - q) • α₀ + q • x, homothety_mem_interior h𝒜.2.2.1 h𝒜.2.2.2.some_mem hx
    (div_pos hr₁_pos hr₂_pos).le ((div_lt_one hr₂_pos).mpr hr₁₂), ?_⟩
  change (1 - r₂) • α₀ + r₂ • ((1 - q) • α₀ + q • x) = (1 - r₁) • α₀ + r₁ • x
  have hr2q : r₂ * q = r₁ := mul_div_cancel₀ r₁ hr₂_pos.ne'
  calc (1 - r₂) • α₀ + r₂ • ((1 - q) • α₀ + q • x)
      = ((1 - r₂) + r₂ * (1 - q)) • α₀ + (r₂ * q) • x := by module
    _ = (1 - r₁) • α₀ + r₁ • x := by
        rw [show (1 - r₂) + r₂ * (1 - q) = 1 - r₁ by linarith [hr2q], hr2q]

theorem gainExhaustion_mono {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (h𝒜 : IsAdmissibleGainSet 𝒜) {m n : ℕ} (hmn : m ≤ n) :
    gainExhaustion 𝒜 h𝒜 m ⊆ gainExhaustion 𝒜 h𝒜 n := by
  induction n with
  | zero => simp [Nat.le_zero.mp hmn]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
        ((gainExhaustion_subset_interior_succ 𝒜 h𝒜 n).trans interior_subset)

theorem iUnion_interior_gainExhaustion {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (h𝒜 : IsAdmissibleGainSet 𝒜) :
    ⋃ n : ℕ, interior (gainExhaustion 𝒜 h𝒜 n) = interior 𝒜 := by
  refine Subset.antisymm (iUnion_subset fun n ↦
    (gainExhaustion_subset_interior 𝒜 h𝒜 n).trans' interior_subset) fun u hu ↦ ?_
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  let α₀ := h𝒜.2.2.2.some
  obtain ⟨n, hn⟩ := exists_nat_gt (‖u - α₀‖ / δ)
  let r : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : 0 < r := by dsimp [r]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  let z : EuclideanSpace ℝ (Fin k) := u + ((n : ℝ) + 1)⁻¹ • (u - α₀)
  have hz_dist : dist z u < δ := by
    rw [dist_eq_norm, show z - u = ((n : ℝ) + 1)⁻¹ • (u - α₀) by simp [z],
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_inv_mul]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      (by linarith [(div_lt_iff₀ hδ_pos).mp (lt_trans hn (lt_add_one _))])
  let e := homothetyHomeo α₀ hr_pos.ne'
  have hge : gainExhaustion 𝒜 h𝒜 n = e '' 𝒜 := rfl
  refine mem_iUnion.mpr ⟨n, ?_⟩
  rw [hge, ← e.image_interior 𝒜]; refine ⟨z, hball hz_dist, ?_⟩
  change (1 - r) • α₀ + r • (u + ((n : ℝ) + 1)⁻¹ • (u - α₀)) = u
  have h1r : (1 - r) = 1 / ((n : ℝ) + 2) := by dsimp [r]; ring
  have hr_inv : r * ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) + 2) := by dsimp [r]; field_simp; ring
  calc (1 - r) • α₀ + r • (u + ((n : ℝ) + 1)⁻¹ • (u - α₀))
      = (r + r * ((n : ℝ) + 1)⁻¹) • u + ((1 - r) - r * ((n : ℝ) + 1)⁻¹) • α₀ := by module
    _ = (1 : ℝ) • u + (0 : ℝ) • α₀ := by
        rw [show r + r * ((n : ℝ) + 1)⁻¹ = 1 by linarith [h1r, hr_inv],
          show (1 - r) - r * ((n : ℝ) + 1)⁻¹ = 0 by linarith [h1r, hr_inv]]
    _ = u := by simp

theorem exists_subset_gainExhaustion_of_isCompact {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (h𝒜 : IsAdmissibleGainSet 𝒜) {C : Set (EuclideanSpace ℝ (Fin k))}
    (hC_comp : IsCompact C) (hC_sub : C ⊆ interior 𝒜) :
    ∃ n : ℕ, C ⊆ gainExhaustion 𝒜 h𝒜 n := by
  have hcov : C ⊆ ⋃ n : ℕ, interior (gainExhaustion 𝒜 h𝒜 n) := by
    rw [iUnion_interior_gainExhaustion 𝒜 h𝒜]; exact hC_sub
  obtain ⟨s, hs⟩ := hC_comp.elim_finite_subcover (fun n ↦ interior (gainExhaustion 𝒜 h𝒜 n))
    (fun _ ↦ isOpen_interior) hcov
  refine ⟨s.sup id, fun u hu ↦ ?_⟩
  obtain ⟨n, hns, hnu⟩ := mem_iUnion₂.mp (hs hu)
  exact gainExhaustion_mono 𝒜 h𝒜 (Finset.le_sup (f := id) hns) (interior_subset hnu)

/-- Closed box $\mathcal{A} = \prod_{j=1}^k [\alpha_{L,j}, \alpha_{H,j}]$ has open box interior
`boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))`. -/
theorem interior_boxIcc_eq_boxOpen {k : ℕ} (α_L α_H : Fin k → ℝ) :
    interior {α : EuclideanSpace ℝ (Fin k) | ∀ j, α j ∈ Set.Icc (α_L j) (α_H j)} =
      boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)) := by
  let e : EuclideanSpace ℝ (Fin k) ≃ₜ (Fin k → ℝ) :=
    { toEquiv := WithLp.equiv 2 (Fin k → ℝ)
      continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)
      continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ) }
  have heq : {α : EuclideanSpace ℝ (Fin k) | ∀ j, α j ∈ Set.Icc (α_L j) (α_H j)} =
      e.symm '' Set.pi Set.univ (fun j : Fin k ↦ Set.Icc (α_L j) (α_H j)) := by
    ext α; exact ⟨fun hα ↦ ⟨⇑α, fun j _ ↦ hα j, rfl⟩, fun ⟨_, hx, h⟩ ↦ h ▸ fun j ↦ hx j trivial⟩
  rw [heq, ← e.symm.image_interior, interior_pi_set Set.finite_univ]
  ext α; simp only [mem_image, Set.mem_univ_pi, interior_Icc, mem_boxOpen]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hα ↦ ⟨⇑α, hα, rfl⟩⟩

/-- Every non-degenerate closed box $\prod_{j=1}^k [\alpha_{L,j}, \alpha_{H,j}]$ satisfies
`IsAdmissibleGainSet`. -/
theorem isAdmissibleGainSet_boxIcc {k : ℕ} {α_L α_H : Fin k → ℝ} (hLH : ∀ j, α_L j < α_H j) :
    IsAdmissibleGainSet {α : EuclideanSpace ℝ (Fin k) | ∀ j, α j ∈ Set.Icc (α_L j) (α_H j)} := by
  let 𝒜 : Set (EuclideanSpace ℝ (Fin k)) := {α | ∀ j, α j ∈ Set.Icc (α_L j) (α_H j)}
  let mid : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ (α_L j + α_H j) / 2)
  have hmid : mid ∈ 𝒜 := fun j ↦ by
    change (α_L j + α_H j) / 2 ∈ Set.Icc (α_L j) (α_H j)
    exact ⟨by linarith [hLH j], by linarith [hLH j]⟩
  have hcomp : IsCompact 𝒜 := by
    have heq : 𝒜 = (WithLp.toLp 2) '' Set.pi Set.univ
        (fun j : Fin k ↦ Set.Icc (α_L j) (α_H j)) := by
      ext α; exact ⟨fun hα ↦ ⟨⇑α, fun j _ ↦ hα j, rfl⟩,
        fun ⟨_, hx, h⟩ ↦ h ▸ fun j ↦ hx j trivial⟩
    rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ))
  have hconv : Convex ℝ 𝒜 :=
    fun _ hx _ hy _ _ ha hb hab j ↦ (convex_Icc _ _) (hx j) (hy j) ha hb hab
  have hint : (interior 𝒜).Nonempty := by
    rw [interior_boxIcc_eq_boxOpen]
    exact ⟨mid, fun j ↦ by
      change (α_L j + α_H j) / 2 ∈ Set.Ioo (α_L j) (α_H j)
      exact ⟨by linarith [hLH j], by linarith [hLH j]⟩⟩
  exact ⟨⟨mid, hmid⟩, hcomp, hconv, hint⟩

end Exhaustion


end

end Papers.arxiv_2608_09218
