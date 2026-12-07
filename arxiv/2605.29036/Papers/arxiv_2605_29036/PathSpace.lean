module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Pitcho, "On the existence of
   Markovian measures on continuous paths", arXiv:2605.29036v2 (v4),
   https://arxiv.org/abs/2605.29036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Papers.arxiv_2605_29036.RadonDisintegration

import PaperLib.Topology.CompactOpen.Ascoli
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Admissible Continuous Path Spaces, `μ`-Invariant Measures, and Piecewise Gluing

Topological, uniform, and Polish properties of admissible spaces `Γ ⊆ C(ℝ, Y)` of continuous paths,
vague metrizability and compactness of the space `MuInvariantMeasure Γ μ` of Radon measures with
constant one-time marginal `μ`, and piecewise path gluing along matching evaluation fibers.

## Main declarations

- **Time shifts & evaluations on `C(ℝ, Y)`**: `timeShift`, `continuous_uncurry_timeShift`,
  `timeShiftHomeomorph`, `evalPath`.
- **Admissible path spaces `Γ`**: `AdmissiblePathSpace`, `AdmissiblePathSpace.evalAt`,
  `AdmissiblePathSpace.compEvalAt`, `AdmissiblePathSpace.shift`,
  `AdmissiblePathSpace.shiftHomeomorph`, `AdmissiblePathSpace.continuous_uncurry_shift`,
  `AdmissiblePathSpace.isCompact_biUnion_preimage`, `AdmissiblePathSpace.isCompact_evalAt_preimage`,
  `AdmissiblePathSpace.instLocallyCompactSpace`, `AdmissiblePathSpace.isProperMap_evalAt`,
  `AdmissiblePathSpace.instCompleteSpace`.
- **`μ`-invariant Radon measures**: `MuInvariantMeasure`, `isClosed_muInvariantMeasure`,
  `metrizableSpace_muInvariantMeasure`, `instCompactSpaceMuInvariantMeasure`,
  `MuInvariantMeasure.support_subset_range_evalAt`,
  `MuInvariantMeasure.nonempty_fiber_of_mem_support`.
- **Piecewise gluing & concrete path spaces**: `gluePath`, `AdmissiblePathSpace.IsGluingClosed`,
  `AdmissiblePathSpace.glue`, `continuous_glue_diag`, `uniformContinuous_glue_diag`,
  `lipschitzPathSpace`, `isGluingClosed_lipschitzPathSpace`,
  `exists_nonempty_muInvariantMeasure_lipschitz`, `affinePathSpace`,
  `not_isGluingClosed_affinePathSpace`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`).

- Section `\label{subsec_measure_space_cont_paths}`: `timeShift`, `AdmissiblePathSpace`,
  `MuInvariantMeasure`,
  `instCompactSpaceMuInvariantMeasure`, `lipschitzPathSpace`.
- Section `\label{subsect_def_markov}`: piecewise path concatenation `gluePath`,
  `AdmissiblePathSpace.IsGluingClosed`, `AdmissiblePathSpace.glue`, `uniformContinuous_glue_diag`.

## Formalization Notes

- In `markov_measure_v4.tex` (`\label{subsec_space_G}` and `\label{subsect_def_markov}`), the
  standing hypotheses `(Comp-Γ)` and `(t-trans-Γ)` on `Γ ⊆ C(ℝ, Y)` do not by themselves imply
  that two paths `γ₁, γ₂ ∈ Γ` agreeing at a time `t` concatenate at `t` to a path in `Γ`:
  `affinePathSpace` satisfies `(Comp-Γ)` and `(t-trans-Γ)` while failing gluing closure
  (`not_isGluingClosed_affinePathSpace`), whereas `lipschitzPathSpace L` is gluing-closed
  (`isGluingClosed_lipschitzPathSpace`). Making `AdmissiblePathSpace.IsGluingClosed` explicit
  supplies the fiberwise concatenation hypothesis used in Markovianisation.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

/-! ### 1. Time Shifts, Evaluations, and Admissible Path Spaces `Γ` -/

section ContinuousPaths

/-- Time-translation operator `b_h(γ)(t) = γ(t - h)` on `C(ℝ, Y)`. -/
def timeShift {Y : Type*} [TopologicalSpace Y] (h : ℝ) (γ : C(ℝ, Y)) : C(ℝ, Y) :=
  ⟨fun t ↦ γ (t - h), γ.continuous.comp (continuous_id.sub continuous_const)⟩

theorem timeShift_def {Y : Type*} [TopologicalSpace Y] (h : ℝ) (γ : C(ℝ, Y)) :
    timeShift h γ = ⟨fun t ↦ γ (t - h), γ.continuous.comp (continuous_id.sub continuous_const)⟩ :=
  rfl
@[simp] theorem timeShift_apply {Y : Type*} [TopologicalSpace Y] (h t : ℝ) (γ : C(ℝ, Y)) :
    timeShift h γ t = γ (t - h) := rfl
@[simp] theorem timeShift_zero {Y : Type*} [TopologicalSpace Y] (γ : C(ℝ, Y)) :
    timeShift 0 γ = γ := by ext t; simp
theorem timeShift_add {Y : Type*} [TopologicalSpace Y] (h₁ h₂ : ℝ) (γ : C(ℝ, Y)) :
    timeShift (h₁ + h₂) γ = timeShift h₁ (timeShift h₂ γ) := by ext t; simp [sub_sub]
@[simp] theorem timeShift_neg_timeShift {Y : Type*} [TopologicalSpace Y] (h : ℝ) (γ : C(ℝ, Y)) :
    timeShift (-h) (timeShift h γ) = γ := by ext t; simp

/-- Continuity of `timeShift h : C(ℝ, Y) → C(ℝ, Y)` in the compact-open topology. -/
@[fun_prop] theorem continuous_timeShift {Y : Type*} [TopologicalSpace Y] (h : ℝ) :
    Continuous (timeShift (Y := Y) h) :=
  ContinuousMap.continuous_precomp ⟨fun t ↦ t - h, continuous_id.sub continuous_const⟩

/-- Joint continuity of `(h, γ) ↦ timeShift h γ` on `ℝ × C(ℝ, Y)`. -/
@[fun_prop] theorem continuous_uncurry_timeShift {Y : Type*} [TopologicalSpace Y] :
    Continuous (fun p : ℝ × C(ℝ, Y) ↦ timeShift p.1 p.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have heq : (Function.uncurry fun (p : ℝ × C(ℝ, Y)) (t : ℝ) ↦ timeShift p.1 p.2 t) =
      fun q : (ℝ × C(ℝ, Y)) × ℝ ↦ q.1.2 (q.2 - q.1.1) := rfl
  rw [heq]
  exact continuous_eval.comp
    ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.sub (continuous_fst.comp continuous_fst)))

/-- Uniform continuity of `timeShift h` for the uniformity of compact convergence. -/
theorem uniformContinuous_timeShift {Y : Type*} [UniformSpace Y] (h : ℝ) :
    UniformContinuous (timeShift (Y := Y) h) :=
  ContinuousMap.uniformContinuous_comp_left ⟨fun t ↦ t - h, continuous_id.sub continuous_const⟩

/-- Time-shift as a self-homeomorphism of `C(ℝ, Y)`. -/
def timeShiftHomeomorph {Y : Type*} [TopologicalSpace Y] (h : ℝ) : C(ℝ, Y) ≃ₜ C(ℝ, Y) where
  toFun := timeShift h
  invFun := timeShift (-h)
  left_inv := timeShift_neg_timeShift h
  right_inv γ := by simp [← timeShift_add]
  continuous_toFun := continuous_timeShift h
  continuous_invFun := continuous_timeShift (-h)

theorem timeShiftHomeomorph_def {Y : Type*} [TopologicalSpace Y] (h : ℝ) :
    (timeShiftHomeomorph h : C(ℝ, Y) → C(ℝ, Y)) = timeShift h := rfl
@[simp] theorem timeShiftHomeomorph_apply {Y : Type*} [TopologicalSpace Y] (h : ℝ)
    (γ : C(ℝ, Y)) : timeShiftHomeomorph h γ = timeShift h γ := rfl
@[simp] theorem timeShiftHomeomorph_symm_apply {Y : Type*} [TopologicalSpace Y] (h : ℝ)
    (γ : C(ℝ, Y)) : (timeShiftHomeomorph h).symm γ = timeShift (-h) γ := rfl

/-- Evaluation map `e_t(γ) = γ(t)` on `C(ℝ, Y)`. -/
def evalPath {Y : Type*} [TopologicalSpace Y] (t : ℝ) (γ : C(ℝ, Y)) : Y := γ t
theorem evalPath_def {Y : Type*} [TopologicalSpace Y] (t : ℝ) (γ : C(ℝ, Y)) :
    evalPath t γ = γ t := rfl
@[simp] theorem evalPath_apply {Y : Type*} [TopologicalSpace Y] (t : ℝ) (γ : C(ℝ, Y)) :
    evalPath t γ = γ t := rfl
/-- Point evaluation `evalPath t` is continuous on `C(ℝ, Y)`. -/
@[fun_prop] theorem continuous_evalPath {Y : Type*} [TopologicalSpace Y] (t : ℝ) :
    Continuous (evalPath (Y := Y) t) := continuous_eval_const t
/-- Point evaluation `evalPath t` is Borel measurable when `Y` is a Borel space. -/
@[fun_prop] theorem measurable_evalPath {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (t : ℝ) : Measurable (evalPath (Y := Y) t) := (continuous_evalPath t).measurable
/-- Point evaluation `evalPath t` is uniformly continuous for compact convergence. -/
theorem uniformContinuous_evalPath {Y : Type*} [UniformSpace Y] (t : ℝ) :
    UniformContinuous (evalPath (Y := Y) t) := PaperLib.ContinuousMap.uniformContinuous_eval_const t

/-- An admissible space of continuous paths `Γ ⊆ C(ℝ, Y)`, closed under time shifts and satisfying
compactness of `{γ ∈ Γ | ∃ t ∈ I, γ t ∈ K}` for compact `I ⊆ ℝ` and `K ⊆ Y`. -/
structure AdmissiblePathSpace (Y : Type*) [TopologicalSpace Y] where
  /-- The underlying set of continuous paths `ℝ → Y`. -/
  carrier : Set C(ℝ, Y)
  /-- Compactness of path bundles meeting a compact target set within a compact time set. -/
  isCompact_biUnion_preimage_eval :
    ∀ ⦃I : Set ℝ⦄, IsCompact I → ∀ ⦃K : Set Y⦄, IsCompact K →
      IsCompact {γ : C(ℝ, Y) | γ ∈ carrier ∧ ∃ t ∈ I, γ t ∈ K}
  /-- Invariance of the carrier under all time translations `timeShift h`. -/
  timeShift_image_eq : ∀ h : ℝ, timeShift h '' carrier = carrier

namespace AdmissiblePathSpace

section Basic

variable {Y : Type*} [TopologicalSpace Y] (Γ : AdmissiblePathSpace Y)

/-- Coercion of an `AdmissiblePathSpace Y` to a subset of `C(ℝ, Y)`. -/
instance instSetLike : SetLike (AdmissiblePathSpace Y) C(ℝ, Y) where
  coe Γ := Γ.carrier
  coe_injective := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by congr

@[simp] theorem mem_carrier {γ : C(ℝ, Y)} : γ ∈ Γ.carrier ↔ γ ∈ Γ := Iff.rfl

/-- Evaluation map `e_t : Γ → Y` at time `t`. -/
def evalAt (t : ℝ) (γ : Γ) : Y := γ.1 t
theorem evalAt_def (t : ℝ) (γ : Γ) : Γ.evalAt t γ = γ.1 t := rfl
@[simp] theorem evalAt_apply (t : ℝ) (γ : Γ) : Γ.evalAt t γ = γ.1 t := rfl
/-- Continuity of `Γ.evalAt t : Γ → Y`. -/
@[fun_prop] theorem continuous_evalAt (t : ℝ) : Continuous (Γ.evalAt t) :=
  (continuous_evalPath t).comp continuous_subtype_val
/-- Borel measurability of `Γ.evalAt t : Γ → Y`. -/
@[fun_prop] theorem measurable_evalAt [MeasurableSpace Y] [BorelSpace Y] (t : ℝ) :
    Measurable (Γ.evalAt t) := (Γ.continuous_evalAt t).measurable

/-- Membership of `timeShift h γ` in `Γ` for `γ ∈ Γ`. -/
theorem timeShift_mem (h : ℝ) {γ : C(ℝ, Y)} (hγ : γ ∈ Γ) : timeShift h γ ∈ Γ := by
  change timeShift h γ ∈ Γ.carrier; rw [← Γ.timeShift_image_eq h]; exact ⟨γ, hγ, rfl⟩

/-- Time-shift operator `b_h : Γ → Γ` restricted to `Γ`. -/
def shift (h : ℝ) (γ : Γ) : Γ := ⟨timeShift h γ.1, Γ.timeShift_mem h γ.2⟩
theorem shift_def (h : ℝ) (γ : Γ) :
    Γ.shift h γ = ⟨timeShift h γ.1, Γ.timeShift_mem h γ.2⟩ := rfl
@[simp] theorem shift_coe (h : ℝ) (γ : Γ) : (Γ.shift h γ : C(ℝ, Y)) = timeShift h γ.1 := rfl
@[simp] theorem shift_zero (γ : Γ) : Γ.shift 0 γ = γ := by ext1; simp
theorem shift_add (h₁ h₂ : ℝ) (γ : Γ) : Γ.shift (h₁ + h₂) γ = Γ.shift h₁ (Γ.shift h₂ γ) := by
  ext1; exact timeShift_add h₁ h₂ γ.1
@[simp] theorem shift_neg_shift (h : ℝ) (γ : Γ) : Γ.shift (-h) (Γ.shift h γ) = γ := by
  ext1; simp
@[simp] theorem evalAt_shift (h t : ℝ) (γ : Γ) :
    Γ.evalAt t (Γ.shift h γ) = Γ.evalAt (t - h) γ := rfl
/-- Continuity of `Γ.shift h : Γ → Γ`. -/
@[fun_prop] theorem continuous_shift (h : ℝ) : Continuous (Γ.shift h) :=
  Continuous.subtype_mk ((continuous_timeShift h).comp continuous_subtype_val) _
/-- Borel measurability of `Γ.shift h : Γ → Γ`. -/
@[fun_prop] theorem measurable_shift (h : ℝ) : Measurable (Γ.shift h) :=
  (Γ.continuous_shift h).measurable

/-- Joint continuity of `(h, γ) ↦ Γ.shift h γ : ℝ × Γ → Γ`. -/
@[fun_prop] theorem continuous_uncurry_shift : Continuous (fun p : ℝ × Γ ↦ Γ.shift p.1 p.2) :=
  Continuous.subtype_mk
    (continuous_uncurry_timeShift.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) _

/-- Time-shift `Γ.shift h` as a self-homeomorphism of `Γ`. -/
def shiftHomeomorph (h : ℝ) : Γ ≃ₜ Γ where
  toFun := Γ.shift h
  invFun := Γ.shift (-h)
  left_inv := Γ.shift_neg_shift h
  right_inv γ := by simp [← Γ.shift_add]
  continuous_toFun := Γ.continuous_shift h
  continuous_invFun := Γ.continuous_shift (-h)

theorem shiftHomeomorph_def (h : ℝ) : (Γ.shiftHomeomorph h : Γ → Γ) = Γ.shift h := rfl
@[simp] theorem shiftHomeomorph_apply (h : ℝ) (γ : Γ) :
    Γ.shiftHomeomorph h γ = Γ.shift h γ := rfl
@[simp] theorem shiftHomeomorph_symm_apply (h : ℝ) (γ : Γ) :
    (Γ.shiftHomeomorph h).symm γ = Γ.shift (-h) γ := rfl

/-- Second-countability of `Γ` when `Y` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology Y] : SecondCountableTopology Γ :=
  let _ : SecondCountableTopology C(ℝ, Y) := ContinuousMap.instSecondCountableTopology
  Subtype.secondCountableTopology _

/-- Compactness of `{γ : Γ | ∃ t ∈ I, Γ.evalAt t γ ∈ K}` in the subspace topology of `Γ`. -/
theorem isCompact_biUnion_preimage {I : Set ℝ} (hI : IsCompact I) {K : Set Y} (hK : IsCompact K) :
    IsCompact {γ : Γ | ∃ t ∈ I, Γ.evalAt t γ ∈ K} := by
  rw [Subtype.isCompact_iff]
  have himg : ((↑) : Γ → C(ℝ, Y)) '' {γ : Γ | ∃ t ∈ I, Γ.evalAt t γ ∈ K} =
      {γ : C(ℝ, Y) | γ ∈ Γ.carrier ∧ ∃ t ∈ I, γ t ∈ K} := by ext γ; simp [and_comm]
  exact himg ▸ Γ.isCompact_biUnion_preimage_eval hI hK

/-- Preimage of any compact set `K ⊆ Y` under `Γ.evalAt t` is compact in `Γ`. -/
theorem isCompact_evalAt_preimage (t : ℝ) {K : Set Y} (hK : IsCompact K) :
    IsCompact ((Γ.evalAt t) ⁻¹' K) := by
  have heq : (Γ.evalAt t) ⁻¹' K = {γ : Γ | ∃ s ∈ ({t} : Set ℝ), Γ.evalAt s γ ∈ K} := by
    ext γ; simp
  exact heq ▸ Γ.isCompact_biUnion_preimage isCompact_singleton hK

/-- Pullback of a compactly supported continuous function `φ : C_c(Y, ℝ)` along `Γ.evalAt t`,
yielding an element `φ ∘ e_t ∈ C_c(Γ, ℝ)`. -/
def compEvalAt (t : ℝ) (φ : C_c(Y, ℝ)) : C_c(Γ, ℝ) where
  toFun γ := φ (Γ.evalAt t γ)
  continuous_toFun := φ.continuous.comp (Γ.continuous_evalAt t)
  hasCompactSupport' := (Γ.isCompact_evalAt_preimage t φ.hasCompactSupport).of_isClosed_subset
    (isClosed_tsupport _) <| closure_minimal (fun γ hγ ↦ by
      by_contra hnot; exact hγ (image_eq_zero_of_notMem_tsupport hnot))
      ((isClosed_tsupport _).preimage (Γ.continuous_evalAt t))

theorem compEvalAt_def (t : ℝ) (φ : C_c(Y, ℝ)) :
    (Γ.compEvalAt t φ : Γ → ℝ) = fun γ ↦ φ (Γ.evalAt t γ) := rfl
@[simp] theorem compEvalAt_apply (t : ℝ) (φ : C_c(Y, ℝ)) (γ : Γ) :
    Γ.compEvalAt t φ γ = φ (Γ.evalAt t γ) := rfl

/-- Every admissible path space over a weakly locally compact Hausdorff space `Y` is locally
compact. -/
instance instLocallyCompactSpace [T2Space Y] [WeaklyLocallyCompactSpace Y] :
    LocallyCompactSpace Γ := by
  refine ⟨fun γ n hn ↦ ?_⟩
  obtain ⟨K, hKc, hK_nhds⟩ := exists_compact_mem_nhds (Γ.evalAt 0 γ)
  let M : Set Γ := (Γ.evalAt 0) ⁻¹' K
  have hM_comp : IsCompact M := Γ.isCompact_evalAt_preimage 0 hKc
  have hM_nhds : M ∈ 𝓝 γ := (Γ.continuous_evalAt 0).continuousAt hK_nhds
  obtain ⟨U, hUn, hUo, hγU⟩ := mem_nhds_iff.mp hn
  obtain ⟨V, W, hVo, hWo, hMU_V, hγW, hVW⟩ :=
    (hM_comp.diff hUo).separation_of_notMem (fun (h : γ ∈ M \ U) ↦ h.2 hγU)
  refine ⟨M ∩ Vᶜ, inter_mem hM_nhds (mem_of_superset (hWo.mem_nhds hγW) fun x hxW hxV ↦
    Set.disjoint_left.mp hVW hxV hxW), fun x hx ↦ hUn ?_, hM_comp.inter_right hVo.isClosed_compl⟩
  by_contra hxU; exact hx.2 (hMU_V ⟨hx.1, hxU⟩)

/-- Point evaluation `Γ.evalAt t : Γ → Y` is a proper map when `Y` is weakly locally compact and
Hausdorff. -/
theorem isProperMap_evalAt [T2Space Y] [WeaklyLocallyCompactSpace Y] (t : ℝ) :
    IsProperMap (Γ.evalAt t) :=
  isProperMap_iff_isCompact_preimage.mpr
    ⟨Γ.continuous_evalAt t, fun _ hK ↦ Γ.isCompact_evalAt_preimage t hK⟩

/-- `Set.range (Γ.evalAt t)` is closed in `Y`. -/
theorem isClosed_range_evalAt [T2Space Y] [WeaklyLocallyCompactSpace Y] (t : ℝ) :
    IsClosed (Set.range (Γ.evalAt t)) := (Γ.isProperMap_evalAt t).isClosed_range

/-- Time-shift invariance makes `Set.range (Γ.evalAt t)` independent of `t`. -/
theorem range_evalAt_eq_zero (t : ℝ) : Set.range (Γ.evalAt t) = Set.range (Γ.evalAt 0) := by
  ext y; simp only [mem_range]
  exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨Γ.shift (-t) γ, by simpa using hγ⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨Γ.shift t γ, by simpa using hγ⟩⟩

end Basic

section UniformComplete

variable {Y : Type*} [UniformSpace Y] (Γ : AdmissiblePathSpace Y)

/-- Uniform continuity of `Γ.evalAt t`. -/
theorem uniformContinuous_evalAt (t : ℝ) : UniformContinuous (Γ.evalAt t) :=
  (uniformContinuous_evalPath t).comp uniformContinuous_subtype_val

/-- Uniform continuity of `Γ.shift h`. -/
theorem uniformContinuous_shift (h : ℝ) : UniformContinuous (Γ.shift h) :=
  UniformContinuous.subtype_mk
    ((uniformContinuous_timeShift h).comp uniformContinuous_subtype_val) _

/-- Uniform completeness of `Γ` when `Y` is a complete weakly locally compact uniform space. -/
instance instCompleteSpace [WeaklyLocallyCompactSpace Y] [CompleteSpace Y] : CompleteSpace Γ := by
  refine ⟨fun {l} hl ↦ ?_⟩
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hl.map (Γ.uniformContinuous_evalAt 0))
  obtain ⟨K, hKc, hK_nhds⟩ := exists_compact_mem_nhds y
  obtain ⟨γ, _, hγ⟩ := (Γ.isCompact_evalAt_preimage 0 hKc).isComplete l hl
    (le_principal_iff.mpr (hy hK_nhds))
  exact ⟨γ, hγ⟩

end UniformComplete

end AdmissiblePathSpace

end ContinuousPaths

/-! ### 2. `μ`-Invariant Radon Measures on `Γ` -/

section MuInvariant

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- The uniform space `ℳ_μ(Γ)` of Radon measures on `Γ` whose pushforward under `Γ.evalAt t` equals
`μ` at every time `t : ℝ`. -/
abbrev MuInvariantMeasure (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :=
  {η : VagueRadon Γ // ∀ t : ℝ, η.toMeasure.map (Γ.evalAt t) = μ.toMeasure}

namespace MuInvariantMeasure

variable {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}

/-- Underlying measure of a `MuInvariantMeasure`. -/
def toMeasure (η : MuInvariantMeasure Γ μ) : Measure Γ := η.1.toMeasure
theorem toMeasure_def (η : MuInvariantMeasure Γ μ) : η.toMeasure = η.1.toMeasure := rfl
@[simp] theorem toMeasure_coe (η : MuInvariantMeasure Γ μ) : η.1.toMeasure = η.toMeasure := rfl
@[simp] theorem toMeasure_mk (ν : VagueRadon Γ)
    (h : ∀ t : ℝ, ν.toMeasure.map (Γ.evalAt t) = μ.toMeasure) :
    toMeasure ⟨ν, h⟩ = ν.toMeasure := rfl

/-- Underlying `VagueRadon Γ` element of a `MuInvariantMeasure`. -/
def toVagueRadon (η : MuInvariantMeasure Γ μ) : VagueRadon Γ := η.1
theorem toVagueRadon_def (η : MuInvariantMeasure Γ μ) : η.toVagueRadon = η.1 := rfl
@[simp] theorem toMeasure_toVagueRadon (η : MuInvariantMeasure Γ μ) :
    η.toVagueRadon.toMeasure = η.toMeasure := rfl
/-- Continuity of the inclusion `MuInvariantMeasure Γ μ → VagueRadon Γ`. -/
@[fun_prop] theorem continuous_toVagueRadon :
    Continuous (toVagueRadon (Γ := Γ) (μ := μ)) := continuous_subtype_val

/-- Every `MuInvariantMeasure` is finite on compact subsets of `Γ`. -/
instance instIsFiniteMeasureOnCompacts (η : MuInvariantMeasure Γ μ) :
    IsFiniteMeasureOnCompacts η.toMeasure := η.1.isFiniteMeasureOnCompacts
/-- Every `MuInvariantMeasure` is regular on `Γ`. -/
instance instRegular (η : MuInvariantMeasure Γ μ) : η.toMeasure.Regular := η.1.regular

@[simp] theorem map_evalAt (η : MuInvariantMeasure Γ μ) (t : ℝ) :
    η.toMeasure.map (Γ.evalAt t) = μ.toMeasure := η.2 t

@[ext] theorem ext {η₁ η₂ : MuInvariantMeasure Γ μ} (h : η₁.toMeasure = η₂.toMeasure) :
    η₁ = η₂ := Subtype.ext (VagueRadon.ext h)

/-- Vague convergence in `MuInvariantMeasure Γ μ` is pointwise convergence of integrals against all
`Φ : C_c(Γ, ℝ)`. -/
theorem tendsto_iff {ι : Type*} {u : ι → MuInvariantMeasure Γ μ} {l : Filter ι}
    {η : MuInvariantMeasure Γ μ} :
    Tendsto u l (𝓝 η) ↔
      ∀ Φ : C_c(Γ, ℝ),
        Tendsto (fun i ↦ ∫ γ, Φ γ ∂(u i).toMeasure) l (𝓝 (∫ γ, Φ γ ∂η.toMeasure)) := by
  rw [tendsto_subtype_rng]; exact VagueRadon.tendsto_iff

/-- Integration against a fixed `Φ : C_c(Γ, ℝ)` is continuous on `MuInvariantMeasure Γ μ`. -/
@[fun_prop] theorem continuous_integral (Φ : C_c(Γ, ℝ)) :
    Continuous (fun η : MuInvariantMeasure Γ μ ↦ ∫ γ, Φ γ ∂η.toMeasure) :=
  (VagueRadon.continuous_integral Φ).comp continuous_subtype_val

end MuInvariantMeasure

section MuInvariantProps

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)

private noncomputable def evalZeroCompactExhaustion : CompactExhaustion Γ :=
  let B : CompactExhaustion Y := CompactExhaustion.choice Y
  { toFun := fun k ↦ (Γ.evalAt 0) ⁻¹' (B k)
    isCompact' := fun k ↦ Γ.isCompact_evalAt_preimage 0 (B.isCompact k)
    subset_interior_succ' := fun k ↦ (preimage_mono (B.subset_interior_succ k)).trans
      (interior_maximal (preimage_mono interior_subset)
        (isOpen_interior.preimage (Γ.continuous_evalAt 0)))
    iUnion_eq' := by rw [← preimage_iUnion, B.iUnion_eq, preimage_univ] }

/-- The set of `μ`-invariant Radon measures on `Γ` is closed in `VagueRadon Γ`. -/
theorem isClosed_muInvariantMeasure :
    IsClosed {η : VagueRadon Γ | ∀ t : ℝ, η.toMeasure.map (Γ.evalAt t) = μ.toMeasure} := by
  have heq : {η : VagueRadon Γ | ∀ t : ℝ, η.toMeasure.map (Γ.evalAt t) = μ.toMeasure} =
      ⋂ (t : ℝ) (φ : C_c(Y, ℝ)),
        {η : VagueRadon Γ |
          ∫ γ, Γ.compEvalAt t φ γ ∂η.toMeasure = ∫ y, φ y ∂μ.toMeasure} := by
    ext η; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h t φ ↦ ?_, fun h t ↦ ?_⟩
    · have himg : ∫ γ, Γ.compEvalAt t φ γ ∂η.toMeasure =
          ∫ y, φ y ∂(η.toMeasure.map (Γ.evalAt t)) :=
        (integral_map (Γ.continuous_evalAt t).aemeasurable
          φ.continuous.aestronglyMeasurable).symm
      rw [himg, h t]
    · have _ : IsFiniteMeasureOnCompacts (η.toMeasure.map (Γ.evalAt t)) :=
        ⟨fun K hK ↦ by
          rw [Measure.map_apply (Γ.measurable_evalAt t) hK.isClosed.measurableSet]
          exact (Γ.isCompact_evalAt_preimage t hK).measure_lt_top⟩
      have _ : (η.toMeasure.map (Γ.evalAt t)).Regular :=
        Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
      refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
      have himg : ∫ y, φ y ∂(η.toMeasure.map (Γ.evalAt t)) =
          ∫ γ, Γ.compEvalAt t φ γ ∂η.toMeasure :=
        integral_map (Γ.continuous_evalAt t).aemeasurable φ.continuous.aestronglyMeasurable
      rw [himg]; exact h t φ
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_iInter fun φ ↦
    isClosed_singleton.preimage (VagueRadon.continuous_integral (Γ.compEvalAt t φ))

private lemma muInvariant_bddOnExhaustion :
    ∀ k : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ η ∈ {η : VagueRadon Γ | ∀ t : ℝ, η.toMeasure.map (Γ.evalAt t) = μ.toMeasure},
        η.toMeasure (evalZeroCompactExhaustion Γ k) ≤ C := fun k ↦ by
  let B : CompactExhaustion Y := CompactExhaustion.choice Y
  refine ⟨μ.toMeasure (B k), (B.isCompact k).measure_lt_top.ne, fun η hη ↦ ?_⟩
  change η.toMeasure ((Γ.evalAt 0) ⁻¹' (B k)) ≤ μ.toMeasure (B k)
  rw [← Measure.map_apply (Γ.measurable_evalAt 0) (B.isCompact k).isClosed.measurableSet, hη 0]

private lemma muInvariant_bddOnCompacts :
    ∀ K : Set Γ, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ η ∈ {η : VagueRadon Γ | ∀ t : ℝ, η.toMeasure.map (Γ.evalAt t) = μ.toMeasure},
        η.toMeasure K ≤ C := fun _ hK ↦
  let ⟨m, hm⟩ := (evalZeroCompactExhaustion Γ).exists_superset_of_isCompact hK
  let ⟨C, hC_top, hC_bdd⟩ := muInvariant_bddOnExhaustion Γ μ m
  ⟨C, hC_top, fun η hη ↦ (measure_mono hm).trans (hC_bdd η hη)⟩

/-- `MuInvariantMeasure Γ μ` has a countably generated vague uniformity. -/
instance instIsCountablyGeneratedUniformityMuInvariantMeasure :
    (𝓤 (MuInvariantMeasure Γ μ)).IsCountablyGenerated :=
  isCountablyGenerated_uniformity_of_bddOnCompacts (muInvariant_bddOnCompacts Γ μ)
/-- `MuInvariantMeasure Γ μ` is second-countable in the vague topology. -/
instance instSecondCountableTopologyMuInvariantMeasure :
    SecondCountableTopology (MuInvariantMeasure Γ μ) :=
  secondCountableTopology_of_bddOnCompacts (muInvariant_bddOnCompacts Γ μ)
/-- `MuInvariantMeasure Γ μ` is metrizable in the vague topology. -/
theorem metrizableSpace_muInvariantMeasure : MetrizableSpace (MuInvariantMeasure Γ μ) :=
  have := instIsCountablyGeneratedUniformityMuInvariantMeasure Γ μ
  UniformSpace.metrizableSpace
/-- `MuInvariantMeasure Γ μ` is compact in the vague topology. -/
instance instCompactSpaceMuInvariantMeasure : CompactSpace (MuInvariantMeasure Γ μ) :=
  isCompact_iff_compactSpace.mp <|
    isCompact_vagueRadon_of_isClosed_of_bdd (evalZeroCompactExhaustion Γ)
      (isClosed_muInvariantMeasure Γ μ) (muInvariant_bddOnExhaustion Γ μ)

omit [SecondCountableTopology Y] in
/-- Whenever `MuInvariantMeasure Γ μ` is inhabited, the topological support of `μ` is contained in
`Set.range (Γ.evalAt t)` at every time `t`. -/
theorem MuInvariantMeasure.support_subset_range_evalAt {Γ : AdmissiblePathSpace Y}
    {μ : VagueRadon Y} (η : MuInvariantMeasure Γ μ) (t : ℝ) :
    μ.toMeasure.support ⊆ Set.range (Γ.evalAt t) := by
  refine Measure.support_subset_of_isClosed (Γ.isClosed_range_evalAt t) ?_
  rw [mem_ae_iff, ← η.2 t, Measure.map_apply (Γ.measurable_evalAt t)
    (Γ.isClosed_range_evalAt t).isOpen_compl.measurableSet]
  have h_empty : (Γ.evalAt t) ⁻¹' (Set.range (Γ.evalAt t))ᶜ = ∅ := by ext γ; simp
  simp [h_empty]

omit [SecondCountableTopology Y] in
/-- Every point `x` in the support of `μ` has a nonempty compact fiber `(Γ.evalAt t) ⁻¹' {x}` when
`MuInvariantMeasure Γ μ` is inhabited. -/
theorem MuInvariantMeasure.nonempty_fiber_of_mem_support {Γ : AdmissiblePathSpace Y}
    {μ : VagueRadon Y} (η : MuInvariantMeasure Γ μ) (t : ℝ) {x : Y}
    (hx : x ∈ μ.toMeasure.support) :
    (Γ.evalAt t ⁻¹' {x}).Nonempty ∧ IsCompact (Γ.evalAt t ⁻¹' {x}) :=
  ⟨η.support_subset_range_evalAt t hx, Γ.isCompact_evalAt_preimage t isCompact_singleton⟩

end MuInvariantProps

end MuInvariant

/-! ### 3. Piecewise Gluing of Continuous Paths and Gluing Closure -/

section GluingClosure

/-- Piecewise concatenation of two continuous paths `γ₁, γ₂ : C(ℝ, Y)` agreeing at time `t`, equal
to `γ₁ s` for `s ≤ t` and `γ₂ s` for `t < s`. -/
def gluePath {Y : Type*} [TopologicalSpace Y] (t : ℝ) (γ₁ γ₂ : C(ℝ, Y)) (h : γ₁ t = γ₂ t) :
    C(ℝ, Y) :=
  ⟨fun s ↦ if s ≤ t then γ₁ s else γ₂ s,
    Continuous.if_le γ₁.continuous γ₂.continuous continuous_id continuous_const
      (fun s hs ↦ by rw [hs]; exact h)⟩

theorem gluePath_def {Y : Type*} [TopologicalSpace Y] (t : ℝ) (γ₁ γ₂ : C(ℝ, Y)) (h : γ₁ t = γ₂ t) :
    gluePath t γ₁ γ₂ h = ⟨fun s ↦ if s ≤ t then γ₁ s else γ₂ s,
      Continuous.if_le γ₁.continuous γ₂.continuous continuous_id continuous_const
        (fun s hs ↦ by rw [hs]; exact h)⟩ := rfl
theorem gluePath_apply {Y : Type*} [TopologicalSpace Y] (t s : ℝ) (γ₁ γ₂ : C(ℝ, Y))
    (h : γ₁ t = γ₂ t) : gluePath t γ₁ γ₂ h s = if s ≤ t then γ₁ s else γ₂ s := rfl
theorem gluePath_apply_of_le {Y : Type*} [TopologicalSpace Y] {t s : ℝ} (γ₁ γ₂ : C(ℝ, Y))
    (h : γ₁ t = γ₂ t) (hs : s ≤ t) : gluePath t γ₁ γ₂ h s = γ₁ s := by simp [gluePath_apply, hs]
theorem gluePath_apply_of_ge {Y : Type*} [TopologicalSpace Y] {t s : ℝ} (γ₁ γ₂ : C(ℝ, Y))
    (h : γ₁ t = γ₂ t) (hs : t ≤ s) : gluePath t γ₁ γ₂ h s = γ₂ s := by
  rw [gluePath_apply]; split_ifs with hle
  · rw [le_antisymm hle hs, h]
  · rfl
@[simp] theorem gluePath_apply_self {Y : Type*} [TopologicalSpace Y] (t : ℝ) (γ₁ γ₂ : C(ℝ, Y))
    (h : γ₁ t = γ₂ t) : gluePath t γ₁ γ₂ h t = γ₁ t := gluePath_apply_of_le γ₁ γ₂ h le_rfl

/-- Continuity of `gluePath t` on the matching-evaluation fiber product
`{p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t}` in the compact-open topology. -/
@[fun_prop] theorem continuous_gluePath_diag {Y : Type*} [TopologicalSpace Y] (t : ℝ) :
    Continuous (fun p : {p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t} ↦
      gluePath t p.1.1 p.1.2 p.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have heq : (Function.uncurry fun (p : {p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t}) (s : ℝ) ↦
      gluePath t p.1.1 p.1.2 p.2 s) =
      fun q : {p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t} × ℝ ↦
        if q.2 ≤ t then q.1.1.1 q.2 else q.1.1.2 q.2 := rfl
  rw [heq]
  refine Continuous.if_le ?_ ?_ continuous_snd continuous_const (fun q hq ↦ ?_)
  · exact continuous_eval.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  · exact continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  · rw [hq]; exact q.1.2

/-- Uniform continuity of `gluePath t` on `{p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t}` for the
uniformity of compact convergence. -/
theorem uniformContinuous_gluePath_diag {Y : Type*} [UniformSpace Y] (t : ℝ) :
    UniformContinuous (fun p : {p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t} ↦
      gluePath t p.1.1 p.1.2 p.2) := by
  refine ((𝓤 _).basis_sets.uniformContinuous_iff
    ContinuousMap.hasBasis_compactConvergenceUniformity).mpr ?_
  rintro ⟨K, V⟩ ⟨hK, hV⟩
  have hE : {fg : C(ℝ, Y) × C(ℝ, Y) | ∀ s ∈ K, (fg.1 s, fg.2 s) ∈ V} ∈ 𝓤 C(ℝ, Y) :=
    ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem ⟨hK, hV⟩
  have h1 := (uniformContinuous_fst.comp uniformContinuous_subtype_val :
    UniformContinuous fun p : {p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t} ↦ p.1.1) hE
  have h2 := (uniformContinuous_snd.comp uniformContinuous_subtype_val :
    UniformContinuous fun p : {p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t} ↦ p.1.2) hE
  refine ⟨_, Filter.inter_mem h1 h2, fun p q ⟨hpq1, hpq2⟩ s hsK ↦ ?_⟩
  simp only [gluePath_apply]; split_ifs
  · exact hpq1 s hsK
  · exact hpq2 s hsK

/-- An admissible path space `Γ` is gluing-closed if concatenating any two paths in `Γ` agreeing at
time `t` yields a path in `Γ`. -/
def AdmissiblePathSpace.IsGluingClosed {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) : Prop :=
  ∀ (γ₁ γ₂ : Γ) (t : ℝ) (h : γ₁.1 t = γ₂.1 t), gluePath t γ₁.1 γ₂.1 h ∈ Γ

theorem AdmissiblePathSpace.isGluingClosed_def {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) : Γ.IsGluingClosed =
      (∀ (γ₁ γ₂ : Γ) (t : ℝ) (h : γ₁.1 t = γ₂.1 t), gluePath t γ₁.1 γ₂.1 h ∈ Γ) := rfl
@[simp] theorem AdmissiblePathSpace.isGluingClosed_iff {Y : Type*} [TopologicalSpace Y]
    {Γ : AdmissiblePathSpace Y} : Γ.IsGluingClosed ↔
      ∀ (γ₁ γ₂ : Γ) (t : ℝ) (h : γ₁.1 t = γ₂.1 t), gluePath t γ₁.1 γ₂.1 h ∈ Γ := Iff.rfl

/-- Piecewise gluing inside a gluing-closed admissible path space `Γ`. -/
def AdmissiblePathSpace.glue {Y : Type*} [TopologicalSpace Y] {Γ : AdmissiblePathSpace Y}
    (hΓ : Γ.IsGluingClosed) (t : ℝ) (γ₁ γ₂ : Γ) (h : γ₁.1 t = γ₂.1 t) : Γ :=
  ⟨gluePath t γ₁.1 γ₂.1 h, hΓ γ₁ γ₂ t h⟩

theorem AdmissiblePathSpace.glue_def {Y : Type*} [TopologicalSpace Y] {Γ : AdmissiblePathSpace Y}
    (hΓ : Γ.IsGluingClosed) (t : ℝ) (γ₁ γ₂ : Γ) (h : γ₁.1 t = γ₂.1 t) :
    Γ.glue hΓ t γ₁ γ₂ h = ⟨gluePath t γ₁.1 γ₂.1 h, hΓ γ₁ γ₂ t h⟩ := rfl
@[simp] theorem AdmissiblePathSpace.glue_coe {Y : Type*} [TopologicalSpace Y]
    {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed) (t : ℝ) (γ₁ γ₂ : Γ) (h : γ₁.1 t = γ₂.1 t) :
    (Γ.glue hΓ t γ₁ γ₂ h : C(ℝ, Y)) = gluePath t γ₁.1 γ₂.1 h := rfl

/-- Continuity of `Γ.glue hΓ t` on the fiber product `{p : Γ × Γ // p.1.1 t = p.2.1 t}`. -/
@[fun_prop] theorem continuous_glue_diag {Y : Type*} [TopologicalSpace Y]
    {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed) (t : ℝ) :
    Continuous (fun p : {p : Γ × Γ // p.1.1 t = p.2.1 t} ↦ Γ.glue hΓ t p.1.1 p.1.2 p.2) := by
  let ι : {p : Γ × Γ // p.1.1 t = p.2.1 t} → {p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t} :=
    fun p ↦ ⟨(p.1.1.1, p.1.2.1), p.2⟩
  have hι : Continuous ι := Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _
  exact Continuous.subtype_mk ((continuous_gluePath_diag t).comp hι) _

/-- Uniform continuity of `Γ.glue hΓ t` on `{p : Γ × Γ // p.1.1 t = p.2.1 t}`. -/
theorem uniformContinuous_glue_diag {Y : Type*} [UniformSpace Y]
    {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed) (t : ℝ) :
    UniformContinuous (fun p : {p : Γ × Γ // p.1.1 t = p.2.1 t} ↦
      Γ.glue hΓ t p.1.1 p.1.2 p.2) := by
  let ι : {p : Γ × Γ // p.1.1 t = p.2.1 t} → {p : C(ℝ, Y) × C(ℝ, Y) // p.1 t = p.2 t} :=
    fun p ↦ ⟨(p.1.1.1, p.1.2.1), p.2⟩
  have hι : UniformContinuous ι := UniformContinuous.subtype_mk
    ((uniformContinuous_subtype_val.comp (uniformContinuous_fst.comp
      uniformContinuous_subtype_val)).prodMk (uniformContinuous_subtype_val.comp
      (uniformContinuous_snd.comp uniformContinuous_subtype_val))) _
  exact UniformContinuous.subtype_mk ((uniformContinuous_gluePath_diag t).comp hι) _

end GluingClosure

/-! ### 4. Concrete Path Spaces: `L`-Lipschitz Paths and the Affine Counterexample -/

section PathSpaceExamples

/-- The admissible path space of `L`-Lipschitz continuous paths `ℝ → ℝ`. -/
def lipschitzPathSpace (L : ℝ≥0) : AdmissiblePathSpace ℝ where
  carrier := {γ : C(ℝ, ℝ) | LipschitzWith L γ}
  isCompact_biUnion_preimage_eval := by
    intro I hI K hK
    let S : Set C(ℝ, ℝ) := {γ : C(ℝ, ℝ) | LipschitzWith L γ ∧ ∃ t ∈ I, γ t ∈ K}
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {γ : C(ℝ, ℝ) | LipschitzWith L γ} :=
        (isClosed_setOfPred_lipschitzWith L).preimage continuous_coeFun
      have h2 : IsClosed {γ : C(ℝ, ℝ) | ∃ t ∈ I, γ t ∈ K} := by
        let _ : CompactSpace I := isCompact_iff_compactSpace.mp hI
        let ev : C(ℝ, ℝ) × I → ℝ := fun p ↦ p.1 p.2.1
        have hev : Continuous ev :=
          continuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        have heq : {γ : C(ℝ, ℝ) | ∃ t ∈ I, γ t ∈ K} = Prod.fst '' (ev ⁻¹' K) := by ext γ; simp [ev]
        exact heq ▸ isClosedMap_fst_of_compactSpace _ (hK.isClosed.preimage hev)
      exact h1.inter h2
    have hS_equi : Equicontinuous (fun γ : S ↦ (γ.1 : ℝ → ℝ)) :=
      (LipschitzWith.uniformEquicontinuous (fun γ : S ↦ (γ.1 : ℝ → ℝ)) L
        fun γ ↦ γ.2.1).equicontinuous
    have hS_pt (s : ℝ) : IsCompact (closure ((fun γ : C(ℝ, ℝ) ↦ γ s) '' S)) := by
      obtain ⟨R_I, hRI⟩ := hI.isBounded.subset_closedBall 0
      obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall 0
      let R : ℝ := L * (|s| + R_I) + R_K
      have hsub : (fun γ : C(ℝ, ℝ) ↦ γ s) '' S ⊆ Metric.closedBall (0 : ℝ) R := by
        rintro _ ⟨γ, ⟨hγL, t, htI, hγtK⟩, rfl⟩
        have ht_ball : |t| ≤ R_I := by simpa [Metric.mem_closedBall, Real.dist_eq] using hRI htI
        have hγt_ball : |γ t| ≤ R_K := by simpa [Metric.mem_closedBall, Real.dist_eq] using hRK hγtK
        have hdist_st : dist s t ≤ |s| + R_I := by rw [Real.dist_eq]; linarith [abs_sub s t]
        have h_est : dist (γ s) 0 ≤ R := calc
          dist (γ s) 0 ≤ dist (γ s) (γ t) + dist (γ t) 0 := dist_triangle _ _ _
          _ ≤ (L : ℝ) * dist s t + |γ t| := by
              simpa [Real.dist_eq] using add_le_add_right (hγL.dist_le_mul s t) (dist (γ t) 0)
          _ ≤ R := add_le_add (mul_le_mul_of_nonneg_left hdist_st L.coe_nonneg) hγt_ball
        exact Metric.mem_closedBall.mpr h_est
      exact (isCompact_closedBall (0 : ℝ) R).of_isClosed_subset isClosed_closure
        (closure_minimal hsub Metric.isClosed_closedBall)
    exact PaperLib.ContinuousMap.isCompact_iff_equicontinuous.mpr ⟨hS_closed, hS_equi, hS_pt⟩
  timeShift_image_eq := by
    intro h; ext γ; simp only [mem_image, mem_ofPred_eq]
    refine ⟨?_, fun hγL ↦ ⟨timeShift (-h) γ, fun t₁ t₂ ↦ ?_,
        by rw [← timeShift_add, add_neg_cancel, timeShift_zero]⟩⟩
    · rintro ⟨η, hηL, rfl⟩ t₁ t₂
      simpa [edist_dist, Real.dist_eq, sub_sub_sub_cancel_right] using hηL (t₁ - h) (t₂ - h)
    · simpa [edist_dist, Real.dist_eq, sub_sub_sub_cancel_right] using hγL (t₁ - (-h)) (t₂ - (-h))

theorem lipschitzPathSpace_def (L : ℝ≥0) :
    (lipschitzPathSpace L).carrier = {γ : C(ℝ, ℝ) | LipschitzWith L γ} := rfl
@[simp] theorem mem_lipschitzPathSpace_iff {L : ℝ≥0} {γ : C(ℝ, ℝ)} :
    γ ∈ lipschitzPathSpace L ↔ LipschitzWith L γ := Iff.rfl

/-- The admissible path space `lipschitzPathSpace L` is gluing-closed for every `L : ℝ≥0`. -/
theorem isGluingClosed_lipschitzPathSpace (L : ℝ≥0) : (lipschitzPathSpace L).IsGluingClosed := by
  intro γ₁ γ₂ t h s₁ s₂
  have h1 : LipschitzWith L γ₁.1 := γ₁.2; have h2 : LipschitzWith L γ₂.1 := γ₂.2
  have hcross : ∀ a b : ℝ, a ≤ t → t ≤ b → edist (γ₁.1 a) (γ₂.1 b) ≤ L * edist a b :=
    fun a b ha hb ↦ by
      have htri : edist (γ₁.1 a) (γ₂.1 b) ≤ edist (γ₁.1 a) (γ₁.1 t) + edist (γ₂.1 t) (γ₂.1 b) := by
        rw [h]; exact edist_triangle _ _ _
      have hadd : edist a t + edist t b = edist a b := by
        simp only [edist_dist, Real.dist_eq]
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        congr 1; rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb),
          abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; ring
      calc edist (γ₁.1 a) (γ₂.1 b)
          ≤ edist (γ₁.1 a) (γ₁.1 t) + edist (γ₂.1 t) (γ₂.1 b) := htri
        _ ≤ L * edist a t + L * edist t b := add_le_add (h1 a t) (h2 t b)
        _ = L * (edist a t + edist t b) := (mul_add _ _ _).symm
        _ = L * edist a b := by rw [hadd]
  by_cases hs₁ : s₁ ≤ t <;> by_cases hs₂ : s₂ ≤ t
  · rw [gluePath_apply_of_le _ _ _ hs₁, gluePath_apply_of_le _ _ _ hs₂]; exact h1 s₁ s₂
  · rw [gluePath_apply_of_le _ _ _ hs₁, gluePath_apply_of_ge _ _ _ (le_of_not_ge hs₂)]
    exact hcross s₁ s₂ hs₁ (le_of_not_ge hs₂)
  · rw [gluePath_apply_of_ge _ _ _ (le_of_not_ge hs₁), gluePath_apply_of_le _ _ _ hs₂,
      edist_comm, edist_comm s₁ s₂]
    exact hcross s₂ s₁ hs₂ (le_of_not_ge hs₁)
  · rw [gluePath_apply_of_ge _ _ _ (le_of_not_ge hs₁),
      gluePath_apply_of_ge _ _ _ (le_of_not_ge hs₂)]
    exact h2 s₁ s₂

/-- Non-vacuity witness: Lebesgue measure pushed forward along unit-speed linear drifts defines an
element of `MuInvariantMeasure (lipschitzPathSpace 1) (VagueRadon.ofRegular volume)`. -/
theorem exists_nonempty_muInvariantMeasure_lipschitz :
    Nonempty (MuInvariantMeasure (lipschitzPathSpace 1)
      (VagueRadon.ofRegular (volume : Measure ℝ))) := by
  let Γ := lipschitzPathSpace 1
  let drift : ℝ → Γ := fun x ↦
    ⟨⟨fun t ↦ x + t, continuous_const.add continuous_id⟩,
      mem_lipschitzPathSpace_iff.mpr fun t₁ t₂ ↦ by simp [edist_dist, Real.dist_eq]⟩
  have hdrift_cont : Continuous drift :=
    Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x ↦ by
      rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
      intro K _; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.ball_mem_nhds x hε] with y hy t _
      simpa [Real.dist_eq, abs_sub_comm] using hy) _
  let η : Measure Γ := (volume : Measure ℝ).map drift
  have _ : IsFiniteMeasureOnCompacts η := ⟨fun K hK ↦ by
    rw [Measure.map_apply hdrift_cont.measurable hK.isClosed.measurableSet]
    exact ((hK.image (Γ.continuous_evalAt 0)).of_isClosed_subset
      (hK.isClosed.preimage hdrift_cont) fun x hx ↦ ⟨drift x, hx, by simp [drift]⟩).measure_lt_top⟩
  refine ⟨⟨VagueRadon.ofMeasure η, fun t ↦ ?_⟩⟩
  simp only [VagueRadon.toMeasure_ofMeasure, VagueRadon.toMeasure_ofRegular]
  rw [Measure.map_map (Γ.measurable_evalAt t) hdrift_cont.measurable,
    show (Γ.evalAt t ∘ drift) = fun x : ℝ ↦ x + t by ext x; simp [drift]]
  exact map_add_right_eq_self volume t

private lemma affine_lipschitzWith_one {γ : C(ℝ, ℝ)}
    (haff : ∀ t : ℝ, γ t = γ 0 + (γ 1 - γ 0) * t) (hslope : |γ 1 - γ 0| ≤ 1) :
    LipschitzWith 1 γ := by
  intro s₁ s₂; simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : γ s₁ - γ s₂ = (γ 1 - γ 0) * (s₁ - s₂) := by rw [haff s₁, haff s₂]; ring
  rw [hsub, abs_mul]
  exact (mul_le_mul_of_nonneg_right hslope (abs_nonneg _)).trans (by simp)

/-- The admissible path space of affine paths `γ(t) = a + v * t` on `ℝ` with `|v| ≤ 1`. -/
def affinePathSpace : AdmissiblePathSpace ℝ where
  carrier := {γ : C(ℝ, ℝ) | (∀ t : ℝ, γ t = γ 0 + (γ 1 - γ 0) * t) ∧ |γ 1 - γ 0| ≤ 1}
  isCompact_biUnion_preimage_eval := by
    intro I hI K hK
    let carr : Set C(ℝ, ℝ) :=
      {γ : C(ℝ, ℝ) | (∀ t : ℝ, γ t = γ 0 + (γ 1 - γ 0) * t) ∧ |γ 1 - γ 0| ≤ 1}
    have hcl_aff : IsClosed {γ : C(ℝ, ℝ) | ∀ t : ℝ, γ t = γ 0 + (γ 1 - γ 0) * t} := by
      have heq : {γ : C(ℝ, ℝ) | ∀ t : ℝ, γ t = γ 0 + (γ 1 - γ 0) * t} =
          ⋂ t : ℝ, {γ : C(ℝ, ℝ) | γ t = γ 0 + (γ 1 - γ 0) * t} := by ext γ; simp
      rw [heq]; refine isClosed_iInter fun t ↦ isClosed_eq (continuous_evalPath t) ?_
      exact (continuous_evalPath 0).add
        (((continuous_evalPath 1).sub (continuous_evalPath 0)).mul continuous_const)
    have hcl_carr : IsClosed carr := hcl_aff.inter
      (isClosed_le ((continuous_evalPath 1).sub (continuous_evalPath 0)).abs continuous_const)
    have heq_inter : {γ : C(ℝ, ℝ) | γ ∈ carr ∧ ∃ t ∈ I, γ t ∈ K} =
        {γ : C(ℝ, ℝ) | γ ∈ (lipschitzPathSpace 1).carrier ∧ ∃ t ∈ I, γ t ∈ K} ∩ carr := by
      ext γ
      exact ⟨fun h ↦ ⟨⟨affine_lipschitzWith_one h.1.1 h.1.2, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
    change IsCompact {γ : C(ℝ, ℝ) | γ ∈ carr ∧ ∃ t ∈ I, γ t ∈ K}
    rw [heq_inter]
    exact ((lipschitzPathSpace 1).isCompact_biUnion_preimage_eval hI hK).inter_right hcl_carr
  timeShift_image_eq := by
    intro h; ext γ; simp only [mem_image, mem_ofPred_eq]
    have hshift : ∀ (δ : C(ℝ, ℝ)) (k : ℝ),
        ((∀ t : ℝ, δ t = δ 0 + (δ 1 - δ 0) * t) ∧ |δ 1 - δ 0| ≤ 1) →
        (∀ t : ℝ, timeShift k δ t = timeShift k δ 0 + (timeShift k δ 1 - timeShift k δ 0) * t) ∧
          |timeShift k δ 1 - timeShift k δ 0| ≤ 1 := fun δ k ⟨haff, hslope⟩ ↦ by
      have hd : timeShift k δ 1 - timeShift k δ 0 = δ 1 - δ 0 := by
        simp only [timeShift_apply]; rw [haff (1 - k), haff (0 - k)]; ring
      refine ⟨fun t ↦ ?_, hd ▸ hslope⟩
      rw [hd]; simp only [timeShift_apply]; rw [haff (t - k), haff (0 - k)]; ring
    refine ⟨fun ⟨δ, hδ, heq⟩ ↦ heq ▸ hshift δ h hδ, fun hγ ↦ ⟨timeShift (-h) γ, hshift γ (-h) hγ,
      by rw [← timeShift_add, add_neg_cancel, timeShift_zero]⟩⟩

theorem affinePathSpace_def :
    affinePathSpace.carrier =
      {γ : C(ℝ, ℝ) | (∀ t : ℝ, γ t = γ 0 + (γ 1 - γ 0) * t) ∧ |γ 1 - γ 0| ≤ 1} := rfl
@[simp] theorem mem_affinePathSpace_iff {γ : C(ℝ, ℝ)} :
    γ ∈ affinePathSpace ↔ (∀ t : ℝ, γ t = γ 0 + (γ 1 - γ 0) * t) ∧ |γ 1 - γ 0| ≤ 1 := Iff.rfl

/-- `affinePathSpace` is an `AdmissiblePathSpace ℝ` that is not closed under piecewise gluing. -/
theorem not_isGluingClosed_affinePathSpace : ¬ affinePathSpace.IsGluingClosed := by
  intro hcl
  let γ₁ : affinePathSpace := ⟨⟨fun _ ↦ (0 : ℝ), continuous_const⟩, ⟨fun t ↦ by simp, by simp⟩⟩
  let γ₂ : affinePathSpace := ⟨⟨fun t ↦ t, continuous_id⟩, ⟨fun t ↦ by simp, by simp⟩⟩
  have h0 : γ₁.1 0 = γ₂.1 0 := rfl
  have hneg1 := (mem_affinePathSpace_iff.mp (hcl γ₁ γ₂ 0 h0)).1 (-1)
  have hm1 : gluePath 0 γ₁.1 γ₂.1 h0 (-1) = 0 :=
    gluePath_apply_of_le γ₁.1 γ₂.1 h0 (s := -1) (by norm_num)
  have hz : gluePath 0 γ₁.1 γ₂.1 h0 0 = 0 := gluePath_apply_self 0 γ₁.1 γ₂.1 h0
  have hp1 : gluePath 0 γ₁.1 γ₂.1 h0 1 = 1 :=
    gluePath_apply_of_ge γ₁.1 γ₂.1 h0 (s := 1) (by norm_num)
  rw [hm1, hz, hp1] at hneg1
  norm_num at hneg1

end PathSpaceExamples

end Papers.arxiv_2605_29036
