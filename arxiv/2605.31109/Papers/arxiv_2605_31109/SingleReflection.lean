module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-Reflection Scattering Kernel and Admissibility Properties

Admissibility properties for phase-space scattering kernels (`def:impermeability` through
`def:point_wise_scattering_kernel_set`), construction of the single-reflection global scattering
kernel `singleReflectionKernel` (`def:single_reflection_scattering_kernel`), and proofs of
non-negativity (`lemma:nonnegativity`), normalisation (`lemma:global_normalisation`), and
pointwise reciprocity (`lemma:global_reciprocity`), verified under standard Lean axioms.

## Main declarations

- Kernel admissibility (`def:impermeability`..`def:point_wise_scattering_kernel_set`):
  `PhaseKernel`, `IsImpermeable`, `IsVelocityReciprocal`, `IsGlobalReciprocal`,
  `IsPointwiseReciprocal`, `IsNormalised`, `IsNormalisedOn`, `IsNonneg`, `kernelSet`,
  `admissibleScatteringKernelSet`, `pointwiseScatteringKernelSet`.
- Single-reflection kernel (`def:single_reflection_scattering_kernel`):
  `singleReflectionIntegrand`, `singleReflectionKernel`, `singleReflectionKernelENN`.
- Core admissibility lemmas: `singleReflectionKernel_nonneg`,
  `singleReflectionKernel_normalisedOn`, `lintegral_singleReflectionKernelENN_eq_one`,
  `lintegral_singleReflectionKernel_eq_one`, `singleReflectionKernel_pointwiseReciprocal`,
  `singleReflectionKernel_pointwiseReciprocal_of_rotInv`.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`):
  `\label{def:impermeability}`, `\label{lemma:nonnegativity}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ### 1. Scattering kernel admissibility classes -/

/-- Phase-space scattering kernel `K(φ_i → φ_r)` on `PhaseState × PhaseState`. -/
abbrev PhaseKernel := PhaseState → PhaseState → ℝ

/-- Impermeability of a scattering kernel with respect to normal `nG` (`def:impermeability`). -/
def IsImpermeable (K : PhaseKernel) (nG : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ φi φr : PhaseState, Real.sign ⟪φi.2.1, nG⟫_ℝ ≠ Real.sign ⟪-φr.2.1, nG⟫_ℝ → K φi φr = 0

theorem IsImpermeable_def (K : PhaseKernel) (nG : EuclideanSpace ℝ (Fin 3)) :
    IsImpermeable K nG = (∀ φi φr : PhaseState,
      Real.sign ⟪φi.2.1, nG⟫_ℝ ≠ Real.sign ⟪-φr.2.1, nG⟫_ℝ → K φi φr = 0) := by rw [IsImpermeable]

theorem IsImpermeable_iff (K : PhaseKernel) (nG : EuclideanSpace ℝ (Fin 3)) :
    IsImpermeable K nG ↔ ∀ φi φr : PhaseState,
      Real.sign ⟪φi.2.1, nG⟫_ℝ ≠ Real.sign ⟪-φr.2.1, nG⟫_ℝ → K φi φr = 0 := by
  rw [IsImpermeable_def]

private theorem sign_ne_neg_one {x : ℝ} (hx : 0 ≤ x) : Real.sign x ≠ -1 := by
  rcases eq_or_lt_of_le hx with rfl | hp
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos hp]; norm_num

private theorem sign_ne_one {x : ℝ} (hx : x ≤ 0) : Real.sign x ≠ 1 := by
  rcases eq_or_lt_of_le hx with rfl | hn
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_neg hn]; norm_num

theorem isImpermeable_eq_zero_of_lt_of_nonneg {K : PhaseKernel}
    {nG : EuclideanSpace ℝ (Fin 3)} (hK : IsImpermeable K nG) {φi φr : PhaseState}
    (hi : ⟪φi.2.1, nG⟫_ℝ < 0) (hr : 0 ≤ ⟪-φr.2.1, nG⟫_ℝ) : K φi φr = 0 :=
  (IsImpermeable_iff K nG).mp hK φi φr
    (by rw [Real.sign_of_neg hi]; exact (sign_ne_neg_one hr).symm)

theorem isImpermeable_eq_zero_of_nonneg_of_lt {K : PhaseKernel}
    {nG : EuclideanSpace ℝ (Fin 3)} (hK : IsImpermeable K nG) {φi φr : PhaseState}
    (hi : 0 ≤ ⟪φi.2.1, nG⟫_ℝ) (hr : ⟪-φr.2.1, nG⟫_ℝ < 0) : K φi φr = 0 :=
  (IsImpermeable_iff K nG).mp hK φi φr (by rw [Real.sign_of_neg hr]; exact sign_ne_neg_one hi)

theorem isImpermeable_eq_zero_of_pos_of_nonpos {K : PhaseKernel}
    {nG : EuclideanSpace ℝ (Fin 3)} (hK : IsImpermeable K nG) {φi φr : PhaseState}
    (hi : 0 < ⟪φi.2.1, nG⟫_ℝ) (hr : ⟪-φr.2.1, nG⟫_ℝ ≤ 0) : K φi φr = 0 :=
  (IsImpermeable_iff K nG).mp hK φi φr (by rw [Real.sign_of_pos hi]; exact (sign_ne_one hr).symm)

theorem isImpermeable_eq_zero_of_nonpos_of_pos {K : PhaseKernel}
    {nG : EuclideanSpace ℝ (Fin 3)} (hK : IsImpermeable K nG) {φi φr : PhaseState}
    (hi : ⟪φi.2.1, nG⟫_ℝ ≤ 0) (hr : 0 < ⟪-φr.2.1, nG⟫_ℝ) : K φi φr = 0 :=
  (IsImpermeable_iff K nG).mp hK φi φr (by rw [Real.sign_of_pos hr]; exact sign_ne_one hi)

@[simp]
theorem transformPhaseState_apply_symm
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (φ : PhaseState) :
    transformPhaseState e (transformPhaseState e.symm φ) = φ := by simp [transformPhaseState_def]

@[simp]
theorem transformPhaseState_symm_apply
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (φ : PhaseState) :
    transformPhaseState e.symm (transformPhaseState e φ) = φ := by simp [transformPhaseState_def]

theorem isImpermeable_transform_stdE2 (KL : PhaseKernel) (nL : KineticTransport.UnitSphere 3) :
    IsImpermeable (fun φi φr ↦ KL (transformPhaseState (localFrameIsoOfNormal nL) φi)
      (transformPhaseState (localFrameIsoOfNormal nL) φr)) nL.1 ↔ IsImpermeable KL stdE2 := by
  rw [IsImpermeable_iff, IsImpermeable_iff]; constructor
  · intro hKL ψi ψr hsign
    let φi := transformPhaseState (localFrameIsoOfNormal nL).symm ψi
    let φr := transformPhaseState (localFrameIsoOfNormal nL).symm ψr
    have hi : ⟪φi.2.1, nL.1⟫_ℝ = ⟪ψi.2.1, stdE2⟫_ℝ := by
      rw [← localFrameIsoOfNormal_inner_stdE2 nL φi.2.1]; simp [φi, transformPhaseState_def]
    have hr : ⟪-φr.2.1, nL.1⟫_ℝ = ⟪-ψr.2.1, stdE2⟫_ℝ := by
      rw [← localFrameIsoOfNormal_inner_stdE2 nL (-φr.2.1)]
      simp [φr, transformPhaseState_def, map_neg]
    simpa [φi, φr] using hKL φi φr (by rw [hi, hr]; exact hsign)
  · intro hKL φi φr hsign
    refine hKL (transformPhaseState (localFrameIsoOfNormal nL) φi)
      (transformPhaseState (localFrameIsoOfNormal nL) φr) ?_
    rw [transformPhaseState_snd, transformPhaseState_snd, ← map_neg,
      localFrameIsoOfNormal_inner_stdE2, localFrameIsoOfNormal_inner_stdE2]; exact hsign

/-- Smooth-surface velocity reciprocity (`eq:reciprocity_velocity`). -/
def IsVelocityReciprocal (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (T μ gasR : ℝ) (nG : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ vi vr : EuclideanSpace ℝ (Fin 3),
    K vi vr * |⟪vi, nG⟫_ℝ| * maxwellBoltzmann T μ gasR vi =
      K (-vr) (-vi) * |⟪-vr, nG⟫_ℝ| * maxwellBoltzmann T μ gasR (-vr)

theorem IsVelocityReciprocal_def (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (T μ gasR : ℝ) (nG : EuclideanSpace ℝ (Fin 3)) :
    IsVelocityReciprocal K T μ gasR nG = (∀ vi vr : EuclideanSpace ℝ (Fin 3),
      K vi vr * |⟪vi, nG⟫_ℝ| * maxwellBoltzmann T μ gasR vi = K (-vr) (-vi) * |⟪-vr, nG⟫_ℝ| *
        maxwellBoltzmann T μ gasR (-vr)) := by rw [IsVelocityReciprocal]

theorem IsVelocityReciprocal_iff (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (T μ gasR : ℝ) (nG : EuclideanSpace ℝ (Fin 3)) :
    IsVelocityReciprocal K T μ gasR nG ↔ ∀ vi vr : EuclideanSpace ℝ (Fin 3),
      K vi vr * |⟪vi, nG⟫_ℝ| * maxwellBoltzmann T μ gasR vi = K (-vr) (-vi) * |⟪-vr, nG⟫_ℝ| *
        maxwellBoltzmann T μ gasR (-vr) := by rw [IsVelocityReciprocal_def]

/-- Global reciprocity condition (`def:reciprocity`, `eq:reciprocity_general`). -/
def IsGlobalReciprocal (K : PhaseKernel) (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fφ0 : PhaseState → ℝ) (M : PhaseState → ℝ) : Prop :=
  ∀ φi φr : PhaseState, K φi φr * Q φi.2.1 * fφ0 φi * M φi =
    K (timeReverseState φr) (timeReverseState φi) * Q (-φr.2.1) *
      fφ0 (timeReverseState φr) * M (timeReverseState φr)

theorem IsGlobalReciprocal_def (K : PhaseKernel) (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fφ0 : PhaseState → ℝ) (M : PhaseState → ℝ) : IsGlobalReciprocal K Q fφ0 M =
    (∀ φi φr : PhaseState, K φi φr * Q φi.2.1 * fφ0 φi * M φi =
      K (timeReverseState φr) (timeReverseState φi) * Q (-φr.2.1) *
        fφ0 (timeReverseState φr) * M (timeReverseState φr)) := by rw [IsGlobalReciprocal]

theorem IsGlobalReciprocal_iff (K : PhaseKernel) (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fφ0 : PhaseState → ℝ) (M : PhaseState → ℝ) : IsGlobalReciprocal K Q fφ0 M ↔
    ∀ φi φr : PhaseState, K φi φr * Q φi.2.1 * fφ0 φi * M φi =
      K (timeReverseState φr) (timeReverseState φi) * Q (-φr.2.1) *
        fφ0 (timeReverseState φr) * M (timeReverseState φr) := by rw [IsGlobalReciprocal_def]

/-- Pointwise reciprocity condition (`def:pointwise_reciprocity`, `eq:reciprocity_pointwise`). -/
def IsPointwiseReciprocal (K : PhaseKernel) (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fφ0 : PhaseState → ℝ) : Prop :=
  ∀ φi φr : PhaseState, K φi φr * Q φi.2.1 * fφ0 φi =
    K (timeReverseState φr) (timeReverseState φi) * Q (-φr.2.1) * fφ0 (timeReverseState φr)

theorem IsPointwiseReciprocal_def (K : PhaseKernel) (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fφ0 : PhaseState → ℝ) :
    IsPointwiseReciprocal K Q fφ0 = (∀ φi φr : PhaseState, K φi φr * Q φi.2.1 * fφ0 φi =
      K (timeReverseState φr) (timeReverseState φi) * Q (-φr.2.1) *
        fφ0 (timeReverseState φr)) := by rw [IsPointwiseReciprocal]

theorem IsPointwiseReciprocal_iff (K : PhaseKernel) (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fφ0 : PhaseState → ℝ) :
    IsPointwiseReciprocal K Q fφ0 ↔ ∀ φi φr : PhaseState, K φi φr * Q φi.2.1 * fφ0 φi =
      K (timeReverseState φr) (timeReverseState φi) * Q (-φr.2.1) *
        fφ0 (timeReverseState φr) := by rw [IsPointwiseReciprocal_def]

theorem isGlobalReciprocal_one_iff_isPointwiseReciprocal (K : PhaseKernel)
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (fφ0 : PhaseState → ℝ) :
    IsGlobalReciprocal K Q fφ0 (fun _ ↦ 1) ↔ IsPointwiseReciprocal K Q fφ0 := by
  simp [IsGlobalReciprocal_iff, IsPointwiseReciprocal_iff]

theorem IsPointwiseReciprocal.isGlobalReciprocal_of_const {K : PhaseKernel}
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ} {fφ0 M : PhaseState → ℝ} {c : ℝ}
    (hK : IsPointwiseReciprocal K Q fφ0) (hM : ∀ φ, M φ = c) :
    IsGlobalReciprocal K Q fφ0 M := by
  rw [IsGlobalReciprocal_iff]; intro φi φr
  rw [hM φi, hM (timeReverseState φr), (IsPointwiseReciprocal_iff K Q fφ0).mp hK φi φr]

/-- Normalisation of a scattering kernel on all incident states (`def:normalisation`). -/
def IsNormalised (K : PhaseKernel) : Prop :=
  ∀ φi : PhaseState, Integrable (K φi) ∧ ∫ φr : PhaseState, K φi φr = 1

theorem IsNormalised_def (K : PhaseKernel) :
    IsNormalised K = (∀ φi : PhaseState, Integrable (K φi) ∧ ∫ φr : PhaseState, K φi φr = 1) := by
  rw [IsNormalised]

theorem IsNormalised_iff (K : PhaseKernel) :
    IsNormalised K ↔ ∀ φi : PhaseState, Integrable (K φi) ∧ ∫ φr : PhaseState, K φi φr = 1 := by
  rw [IsNormalised_def]

theorem IsNormalised.integrable {K : PhaseKernel} (hK : IsNormalised K) (φi : PhaseState) :
    Integrable (K φi) := ((IsNormalised_iff K).mp hK φi).1

theorem IsNormalised.integral_eq_one {K : PhaseKernel} (hK : IsNormalised K) (φi : PhaseState) :
    ∫ φr : PhaseState, K φi φr = 1 := ((IsNormalised_iff K).mp hK φi).2

/-- Normalisation of a scattering kernel restricted to incident states satisfying `P`. -/
def IsNormalisedOn (K : PhaseKernel) (P : PhaseState → Prop) : Prop :=
  ∀ φi : PhaseState, P φi → Integrable (K φi) ∧ ∫ φr : PhaseState, K φi φr = 1

theorem IsNormalisedOn_def (K : PhaseKernel) (P : PhaseState → Prop) : IsNormalisedOn K P =
    (∀ φi : PhaseState, P φi → Integrable (K φi) ∧ ∫ φr : PhaseState, K φi φr = 1) := by
  rw [IsNormalisedOn]

theorem IsNormalisedOn_iff (K : PhaseKernel) (P : PhaseState → Prop) : IsNormalisedOn K P ↔
    ∀ φi : PhaseState, P φi → Integrable (K φi) ∧ ∫ φr : PhaseState, K φi φr = 1 := by
  rw [IsNormalisedOn_def]

theorem IsNormalised.isNormalisedOn {K : PhaseKernel} (hK : IsNormalised K)
    (P : PhaseState → Prop) : IsNormalisedOn K P := by
  rw [IsNormalisedOn_iff]; intro φi _; exact (IsNormalised_iff K).mp hK φi

theorem isNormalisedOn_univ_iff (K : PhaseKernel) :
    IsNormalisedOn K (fun _ ↦ True) ↔ IsNormalised K := by
  simp [IsNormalisedOn_iff, IsNormalised_iff]

/-- Non-negativity of a scattering kernel (`def:nonnegativity`). -/
def IsNonneg (K : PhaseKernel) : Prop := ∀ φi φr : PhaseState, 0 ≤ K φi φr

theorem IsNonneg_def (K : PhaseKernel) :
    IsNonneg K = (∀ φi φr : PhaseState, 0 ≤ K φi φr) := by rw [IsNonneg]

theorem IsNonneg_iff (K : PhaseKernel) :
    IsNonneg K ↔ ∀ φi φr : PhaseState, 0 ≤ K φi φr := by rw [IsNonneg_def]

theorem IsNonneg.apply {K : PhaseKernel} (hK : IsNonneg K) (φi φr : PhaseState) :
    0 ≤ K φi φr := (IsNonneg_iff K).mp hK φi φr

/-- Set `𝒯` of normalised non-negative kernels (`def:kernel_set`). -/
def kernelSet : Set PhaseKernel := {K | IsNormalised K ∧ IsNonneg K}

theorem kernelSet_def : kernelSet = {K | IsNormalised K ∧ IsNonneg K} := by rw [kernelSet]

@[simp]
theorem mem_kernelSet_iff (K : PhaseKernel) : K ∈ kernelSet ↔ IsNormalised K ∧ IsNonneg K := by
  rw [kernelSet_def]; rfl

/-- Set `𝒯^s` of admissible globally reciprocal scattering kernels
(`def:scattering_kernel_set`). -/
def admissibleScatteringKernelSet (nG : EuclideanSpace ℝ (Fin 3))
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (fφ0 M : PhaseState → ℝ) : Set PhaseKernel :=
  {K | IsImpermeable K nG ∧ IsGlobalReciprocal K Q fφ0 M ∧ IsNormalised K ∧ IsNonneg K}

theorem admissibleScatteringKernelSet_def (nG : EuclideanSpace ℝ (Fin 3))
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (fφ0 M : PhaseState → ℝ) :
    admissibleScatteringKernelSet nG Q fφ0 M =
      {K | IsImpermeable K nG ∧ IsGlobalReciprocal K Q fφ0 M ∧ IsNormalised K ∧ IsNonneg K} := by
  rw [admissibleScatteringKernelSet]

@[simp]
theorem mem_admissibleScatteringKernelSet_iff (K : PhaseKernel) (nG : EuclideanSpace ℝ (Fin 3))
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (fφ0 M : PhaseState → ℝ) :
    K ∈ admissibleScatteringKernelSet nG Q fφ0 M ↔
      IsImpermeable K nG ∧ IsGlobalReciprocal K Q fφ0 M ∧ IsNormalised K ∧ IsNonneg K := by
  rw [admissibleScatteringKernelSet_def]; rfl

theorem admissibleScatteringKernelSet_subset_kernelSet (nG : EuclideanSpace ℝ (Fin 3))
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (fφ0 M : PhaseState → ℝ) :
    admissibleScatteringKernelSet nG Q fφ0 M ⊆ kernelSet := by
  intro K hK; rw [mem_admissibleScatteringKernelSet_iff] at hK
  exact (mem_kernelSet_iff K).mpr ⟨hK.2.2.1, hK.2.2.2⟩

/-- Set `𝒯^p` of admissible pointwise reciprocal scattering kernels
(`def:point_wise_scattering_kernel_set`). -/
def pointwiseScatteringKernelSet (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fφ0 : PhaseState → ℝ) : Set PhaseKernel :=
  {K | IsPointwiseReciprocal K Q fφ0 ∧ IsNormalised K ∧ IsNonneg K}

theorem pointwiseScatteringKernelSet_def (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fφ0 : PhaseState → ℝ) : pointwiseScatteringKernelSet Q fφ0 =
      {K | IsPointwiseReciprocal K Q fφ0 ∧ IsNormalised K ∧ IsNonneg K} := by
  rw [pointwiseScatteringKernelSet]

@[simp]
theorem mem_pointwiseScatteringKernelSet_iff (K : PhaseKernel)
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (fφ0 : PhaseState → ℝ) :
    K ∈ pointwiseScatteringKernelSet Q fφ0 ↔
      IsPointwiseReciprocal K Q fφ0 ∧ IsNormalised K ∧ IsNonneg K := by
  rw [pointwiseScatteringKernelSet_def]; rfl

theorem pointwiseScatteringKernelSet_subset_kernelSet (Q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (fφ0 : PhaseState → ℝ) : pointwiseScatteringKernelSet Q fφ0 ⊆ kernelSet := by
  intro K hK; rw [mem_pointwiseScatteringKernelSet_iff] at hK
  exact (mem_kernelSet_iff K).mpr ⟨hK.2.1, hK.2.2⟩

/-! ### 2. Single-reflection kernel (`def:single_reflection_scattering_kernel`) -/

@[simp]
theorem visibleFluxSmooth_localFrame_stdE2 (nL : KineticTransport.UnitSphere 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    visibleFluxSmooth (localFrameIsoOfNormal nL v) stdE2 = visibleFluxSmooth v nL.1 := by
  rw [← localFrameIsoOfNormal_apply_self nL, visibleFluxSmooth_map_isometry]

@[simp]
theorem visibleFluxSmooth_zero_left (n : EuclideanSpace ℝ (Fin 3)) :
    visibleFluxSmooth 0 n = 0 := by rw [visibleFluxSmooth_eq_zero_of_nonneg]; simp

@[simp]
theorem visibleFlux_zero (pn : KineticTransport.UnitSphere 3 → ℝ) : visibleFlux pn 0 = 0 := by
  simp [visibleFlux_def]

/-- Integrand of `singleReflectionKernel` with respect to local normal `nL ∈ S²`. -/
abbrev singleReflectionIntegrand (KL : PhaseKernel)
    (pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (φi φr : PhaseState) (nL : KineticTransport.UnitSphere 3) : ℝ :=
  KL (transformPhaseState (localFrameIsoOfNormal nL) φi)
    (transformPhaseState (localFrameIsoOfNormal nL) φr) *
    (visibleFluxSmooth φi.2.1 nL.1 / visibleFlux (pn φi.2.1) φi.2.1) * pn φi.2.1 nL

theorem singleReflectionIntegrand_def (KL : PhaseKernel)
    (pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (φi φr : PhaseState) (nL : KineticTransport.UnitSphere 3) :
    singleReflectionIntegrand KL pn φi φr nL =
      KL (transformPhaseState (localFrameIsoOfNormal nL) φi)
        (transformPhaseState (localFrameIsoOfNormal nL) φr) *
        (visibleFluxSmooth φi.2.1 nL.1 / visibleFlux (pn φi.2.1) φi.2.1) *
        pn φi.2.1 nL := rfl

/-- Single-reflection global scattering kernel `𝒦_K` induced by local kernel `𝒦_L` and
velocity-dependent normal PDF `p_n` (`def:single_reflection_scattering_kernel`). -/
def singleReflectionKernel (KL : PhaseKernel)
    (pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (φi φr : PhaseState) : ℝ :=
  ∫ nL : KineticTransport.UnitSphere 3,
    singleReflectionIntegrand KL pn φi φr nL ∂(KineticTransport.sphereMeasure 3)

theorem singleReflectionKernel_def (KL : PhaseKernel)
    (pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ) (φi φr : PhaseState) :
    singleReflectionKernel KL pn φi φr =
      ∫ nL : KineticTransport.UnitSphere 3,
        KL (transformPhaseState (localFrameIsoOfNormal nL) φi)
          (transformPhaseState (localFrameIsoOfNormal nL) φr) *
          (visibleFluxSmooth φi.2.1 nL.1 / visibleFlux (pn φi.2.1) φi.2.1) *
          pn φi.2.1 nL ∂(KineticTransport.sphereMeasure 3) := by rw [singleReflectionKernel]

theorem singleReflectionKernel_eq_div (KL : PhaseKernel)
    (pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ) (φi φr : PhaseState) :
    singleReflectionKernel KL pn φi φr =
      (∫ nL : KineticTransport.UnitSphere 3,
        KL (transformPhaseState (localFrameIsoOfNormal nL) φi)
          (transformPhaseState (localFrameIsoOfNormal nL) φr) *
          visibleFluxSmooth φi.2.1 nL.1 * pn φi.2.1 nL ∂(KineticTransport.sphereMeasure 3)) /
        visibleFlux (pn φi.2.1) φi.2.1 := by
  rw [singleReflectionKernel_def, ← integral_div]; congr 1; ext nL; ring

theorem singleReflectionKernel_eq_zero_of_flux_eq_zero {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {φi φr : PhaseState}
    (hQ : visibleFlux (pn φi.2.1) φi.2.1 = 0) : singleReflectionKernel KL pn φi φr = 0 := by
  rw [singleReflectionKernel_eq_div, hQ, div_zero]

@[simp]
theorem singleReflectionKernel_vel_zero (KL : PhaseKernel)
    (pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (ri : EuclideanSpace ℝ (Fin 3)) (ti : ℝ) (φr : PhaseState) :
    singleReflectionKernel KL pn (ri, 0, ti) φr = 0 :=
  singleReflectionKernel_eq_zero_of_flux_eq_zero (visibleFlux_zero (pn 0))

/-- Extended nonnegative single-reflection kernel via Lebesgue integration on `S²`. -/
def singleReflectionKernelENN (KL : PhaseKernel)
    (pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (φi φr : PhaseState) : ℝ≥0∞ :=
  ∫⁻ nL : KineticTransport.UnitSphere 3,
    ENNReal.ofReal (singleReflectionIntegrand KL pn φi φr nL) ∂(KineticTransport.sphereMeasure 3)

theorem singleReflectionKernelENN_def (KL : PhaseKernel)
    (pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ) (φi φr : PhaseState) :
    singleReflectionKernelENN KL pn φi φr =
      ∫⁻ nL : KineticTransport.UnitSphere 3,
        ENNReal.ofReal (singleReflectionIntegrand KL pn φi φr nL)
        ∂(KineticTransport.sphereMeasure 3) := by rw [singleReflectionKernelENN]

theorem ofReal_singleReflectionKernel {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {φi φr : PhaseState}
    (hKL : IsNonneg KL) (hpn : ∀ v nL, 0 ≤ pn v nL)
    (hint : Integrable (singleReflectionIntegrand KL pn φi φr)
      (KineticTransport.sphereMeasure 3)) :
    ENNReal.ofReal (singleReflectionKernel KL pn φi φr) =
      singleReflectionKernelENN KL pn φi φr := by
  rw [singleReflectionKernel_def, singleReflectionKernelENN_def]
  refine ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun nL ↦ ?_)
  exact mul_nonneg (mul_nonneg (hKL.apply _ _)
    (div_nonneg (visibleFluxSmooth_nonneg _ _) (visibleFlux_nonneg (hpn _) _))) (hpn _ _)

/-! ### 3. Non-negativity, normalisation, and reciprocity -/

/-- Non-negativity of `singleReflectionKernel` (`lemma:nonnegativity`). -/
theorem singleReflectionKernel_nonneg {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    (hKL : IsNonneg KL) (hpn : ∀ v nL, 0 ≤ pn v nL) :
    IsNonneg (singleReflectionKernel KL pn) := by
  rw [IsNonneg_iff]; intro φi φr; rw [singleReflectionKernel_def]
  exact integral_nonneg fun nL ↦ mul_nonneg (mul_nonneg (hKL.apply _ _)
    (div_nonneg (visibleFluxSmooth_nonneg _ _) (visibleFlux_nonneg (hpn _) _))) (hpn _ _)

private def transformPhaseStateMeasurableEquiv
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) : PhaseState ≃ᵐ PhaseState :=
  (Homeomorph.prodCongr e.toHomeomorph
    (Homeomorph.prodCongr e.toHomeomorph (Homeomorph.refl ℝ))).toMeasurableEquiv

private theorem coe_transformPhaseStateMeasurableEquiv
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (transformPhaseStateMeasurableEquiv e : PhaseState → PhaseState) = transformPhaseState e := by
  ext φ <;> simp [transformPhaseStateMeasurableEquiv, transformPhaseState_def]

private theorem integral_comp_transformPhaseState
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (g : PhaseState → ℝ) :
    ∫ φ : PhaseState, g (transformPhaseState e φ) = ∫ ψ : PhaseState, g ψ := by
  have hmp : MeasurePreserving (transformPhaseStateMeasurableEquiv e) volume volume := by
    simpa only [← coe_transformPhaseStateMeasurableEquiv e] using
      measurePreserving_transformPhaseState e
  rw [← coe_transformPhaseStateMeasurableEquiv e]; exact hmp.integral_comp' g

private theorem lintegral_comp_transformPhaseState
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (g : PhaseState → ℝ≥0∞) :
    ∫⁻ φ : PhaseState, g (transformPhaseState e φ) ∂volume = ∫⁻ ψ : PhaseState, g ψ ∂volume := by
  have hmp : MeasurePreserving (transformPhaseStateMeasurableEquiv e) volume volume := by
    simpa only [← coe_transformPhaseStateMeasurableEquiv e] using
      measurePreserving_transformPhaseState e
  rw [← coe_transformPhaseStateMeasurableEquiv e]
  exact hmp.lintegral_comp_emb (transformPhaseStateMeasurableEquiv e).measurableEmbedding g

theorem integrable_visibleFluxSmooth_mul
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    (hpn : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun nL : KineticTransport.UnitSphere 3 ↦ visibleFluxSmooth v nL.1 * pn v nL)
      (KineticTransport.sphereMeasure 3) := by
  have hcont : Continuous (fun nL : KineticTransport.UnitSphere 3 ↦ visibleFluxSmooth v nL.1) := by
    rw [show (fun nL : KineticTransport.UnitSphere 3 ↦ visibleFluxSmooth v nL.1) =
        fun nL ↦ max (-⟪v, nL.1⟫_ℝ) 0 from funext fun nL ↦ visibleFluxSmooth_eq_max v nL.1]
    exact (Continuous.inner continuous_const continuous_subtype_val).neg.max continuous_const
  refine (hpn v).bdd_mul (c := ‖v‖) hcont.aestronglyMeasurable (ae_of_all _ fun nL ↦ ?_)
  rw [Real.norm_of_nonneg (visibleFluxSmooth_nonneg v nL.1)]
  have hle : visibleFluxSmooth v nL.1 ≤ |⟪v, nL.1⟫_ℝ| := by
    rw [visibleFluxSmooth_def]; split_ifs <;> [exact le_rfl; exact abs_nonneg _]
  calc visibleFluxSmooth v nL.1 ≤ |⟪v, nL.1⟫_ℝ| := hle
    _ ≤ ‖v‖ * ‖nL.1‖ := abs_real_inner_le_norm v nL.1
    _ = ‖v‖ := by rw [mem_sphere_zero_iff_norm.mp nL.2, mul_one]

theorem singleReflectionKernel_integrable {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {φi : PhaseState}
    (hint : Integrable (Function.uncurry (singleReflectionIntegrand KL pn φi))
      ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3))) :
    Integrable (singleReflectionKernel KL pn φi) := by
  rw [show singleReflectionKernel KL pn φi = fun φr ↦
      ∫ nL, singleReflectionIntegrand KL pn φi φr nL ∂(KineticTransport.sphereMeasure 3) from
    funext (singleReflectionKernel_def KL pn φi)]
  exact hint.integral_prod_left

/-- Global normalisation at an incident state with positive visible flux
(`lemma:global_normalisation`). -/
theorem singleReflectionKernel_integral_eq_one {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {φi : PhaseState}
    (hKL_norm : IsNormalised KL) (hQ : 0 < visibleFlux (pn φi.2.1) φi.2.1)
    (hint : Integrable (Function.uncurry (singleReflectionIntegrand KL pn φi))
      ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3))) :
    ∫ φr : PhaseState, singleReflectionKernel KL pn φi φr = 1 := by
  simp_rw [show ∀ φr, singleReflectionKernel KL pn φi φr =
    ∫ nL, singleReflectionIntegrand KL pn φi φr nL ∂(KineticTransport.sphereMeasure 3) from
      singleReflectionKernel_def KL pn φi]
  rw [MeasureTheory.integral_integral_swap hint]
  have hinner : (fun nL : KineticTransport.UnitSphere 3 ↦
      ∫ φr : PhaseState, singleReflectionIntegrand KL pn φi φr nL) =
      fun nL ↦ (visibleFluxSmooth φi.2.1 nL.1 * pn φi.2.1 nL) /
        visibleFlux (pn φi.2.1) φi.2.1 := by
    ext nL; simp_rw [singleReflectionIntegrand, mul_assoc]
    rw [integral_mul_const, integral_comp_transformPhaseState (localFrameIsoOfNormal nL)
      (KL (transformPhaseState (localFrameIsoOfNormal nL) φi)), hKL_norm.integral_eq_one, one_mul]
    ring
  rw [hinner, integral_div, ← visibleFlux_def]; exact div_self hQ.ne'

/-- Global normalisation of `singleReflectionKernel` on an incident locus `P`
(`lemma:global_normalisation`). -/
theorem singleReflectionKernel_normalisedOn {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {P : PhaseState → Prop}
    (hKL_norm : IsNormalised KL) (hP_flux : ∀ φi, P φi → 0 < visibleFlux (pn φi.2.1) φi.2.1)
    (hP_int : ∀ φi, P φi → Integrable (Function.uncurry (singleReflectionIntegrand KL pn φi))
      ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3))) :
    IsNormalisedOn (singleReflectionKernel KL pn) P := by
  rw [IsNormalisedOn_iff]; intro φi hPi
  exact ⟨singleReflectionKernel_integrable (hP_int φi hPi),
    singleReflectionKernel_integral_eq_one hKL_norm (hP_flux φi hPi) (hP_int φi hPi)⟩

/-- Tonelli `ℝ≥0∞` normalisation for `singleReflectionKernelENN` without joint Bochner
integrability. -/
theorem lintegral_singleReflectionKernelENN_eq_one {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {φi : PhaseState}
    (hKL_nn : IsNonneg KL) (hKL_norm : IsNormalised KL) (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hQ : 0 < visibleFlux (pn φi.2.1) φi.2.1)
    (haem : AEMeasurable (fun p : PhaseState × KineticTransport.UnitSphere 3 ↦
        ENNReal.ofReal (singleReflectionIntegrand KL pn φi p.1 p.2))
      ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3))) :
    ∫⁻ φr : PhaseState, singleReflectionKernelENN KL pn φi φr ∂volume = 1 := by
  simp_rw [singleReflectionKernelENN_def KL pn φi]
  rw [MeasureTheory.lintegral_lintegral_swap haem]
  have hinner : (fun nL : KineticTransport.UnitSphere 3 ↦
      ∫⁻ φr : PhaseState, ENNReal.ofReal (singleReflectionIntegrand KL pn φi φr nL) ∂volume) =
      fun nL ↦ ENNReal.ofReal ((visibleFluxSmooth φi.2.1 nL.1 * pn φi.2.1 nL) /
        visibleFlux (pn φi.2.1) φi.2.1) := by
    ext nL
    let c := (visibleFluxSmooth φi.2.1 nL.1 * pn φi.2.1 nL) / visibleFlux (pn φi.2.1) φi.2.1
    rw [show (fun φr : PhaseState ↦ ENNReal.ofReal (singleReflectionIntegrand KL pn φi φr nL)) =
        fun φr ↦ ENNReal.ofReal (KL (transformPhaseState (localFrameIsoOfNormal nL) φi)
          (transformPhaseState (localFrameIsoOfNormal nL) φr)) * ENNReal.ofReal c from
        funext fun φr ↦ by rw [← ENNReal.ofReal_mul (hKL_nn.apply _ _)]; congr 1
                           simp only [c, singleReflectionIntegrand]; ring,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_transformPhaseState (localFrameIsoOfNormal nL)
        (fun ψ ↦ ENNReal.ofReal (KL (transformPhaseState (localFrameIsoOfNormal nL) φi) ψ)),
      ← ofReal_integral_eq_lintegral_ofReal (hKL_norm.integrable _)
        (ae_of_all _ fun ψ ↦ hKL_nn.apply _ _),
      hKL_norm.integral_eq_one, ENNReal.ofReal_one, one_mul]
  rw [hinner, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_visibleFluxSmooth_mul hpn_int φi.2.1).div_const _) (ae_of_all _ fun nL ↦
      div_nonneg (mul_nonneg (visibleFluxSmooth_nonneg _ _) (hpn_nn _ _)) hQ.le),
    integral_div, ← visibleFlux_def, div_self hQ.ne', ENNReal.ofReal_one]

theorem integrable_singleReflectionKernel_prod_of_aesm {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {φi : PhaseState}
    (hKL_nn : IsNonneg KL) (hKL_norm : IsNormalised KL) (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (haesm : AEStronglyMeasurable (Function.uncurry (singleReflectionIntegrand KL pn φi))
      ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3))) :
    Integrable (Function.uncurry (singleReflectionIntegrand KL pn φi))
      ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3)) := by
  let f := Function.uncurry (singleReflectionIntegrand KL pn φi)
  rcases eq_or_lt_of_le (visibleFlux_nonneg (hpn_nn φi.2.1) φi.2.1) with hQ0 | hQpos
  · have hf0 : f = 0 := by ext ⟨φr, nL⟩; simp [f, singleReflectionIntegrand, ← hQ0]
    change Integrable f _; rw [hf0]; exact integrable_zero _ _ _
  · have hnn : 0 ≤ᵐ[(volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3)] f :=
      ae_of_all _ fun ⟨φr, nL⟩ ↦ mul_nonneg (mul_nonneg (hKL_nn.apply _ _)
        (div_nonneg (visibleFluxSmooth_nonneg _ _) hQpos.le)) (hpn_nn _ _)
    have haem_ofReal : AEMeasurable (fun p ↦ ENNReal.ofReal (f p))
        ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable haesm.aemeasurable
    have hlin : ∫⁻ p, ENNReal.ofReal (f p)
        ∂((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3)) = 1 := by
      rw [MeasureTheory.lintegral_prod _ haem_ofReal]
      exact lintegral_singleReflectionKernelENN_eq_one hKL_nn hKL_norm hpn_nn hpn_int hQpos
        haem_ofReal
    refine ⟨haesm, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    rw [hlin]; exact ENNReal.one_lt_top

theorem singleReflectionKernel_normalisedOn_of_aesm {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {P : PhaseState → Prop}
    (hKL_nn : IsNonneg KL) (hKL_norm : IsNormalised KL) (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hP_flux : ∀ φi, P φi → 0 < visibleFlux (pn φi.2.1) φi.2.1)
    (hP_aesm : ∀ φi, P φi → AEStronglyMeasurable
      (Function.uncurry (singleReflectionIntegrand KL pn φi))
      ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3))) :
    IsNormalisedOn (singleReflectionKernel KL pn) P :=
  singleReflectionKernel_normalisedOn hKL_norm hP_flux fun φi hPi ↦
    integrable_singleReflectionKernel_prod_of_aesm hKL_nn hKL_norm hpn_nn hpn_int (hP_aesm φi hPi)

theorem lintegral_singleReflectionKernel_eq_one {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {φi : PhaseState}
    (hKL_nn : IsNonneg KL) (hKL_norm : IsNormalised KL) (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hQ : 0 < visibleFlux (pn φi.2.1) φi.2.1)
    (haesm : AEStronglyMeasurable (Function.uncurry (singleReflectionIntegrand KL pn φi))
      ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3))) :
    ∫⁻ φr : PhaseState, ENNReal.ofReal (singleReflectionKernel KL pn φi φr) ∂volume = 1 := by
  have hint := integrable_singleReflectionKernel_prod_of_aesm hKL_nn hKL_norm hpn_nn hpn_int haesm
  rw [← ofReal_integral_eq_lintegral_ofReal (singleReflectionKernel_integrable hint)
      (ae_of_all _ fun φr ↦ (singleReflectionKernel_nonneg hKL_nn hpn_nn).apply φi φr),
    singleReflectionKernel_integral_eq_one hKL_norm hQ hint, ENNReal.ofReal_one]

private theorem singleReflectionKernel_eq_zero_of_rev_flux_eq_zero {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {φi φr : PhaseState}
    (hKL_imp : IsImpermeable KL stdE2) (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hpn_rev : ∀ nL, pn φi.2.1 nL = pn (-φr.2.1) nL)
    (hQr0 : visibleFlux (pn (-φr.2.1)) (-φr.2.1) = 0) :
    singleReflectionKernel KL pn φi φr = 0 := by
  have hae : (fun nL : KineticTransport.UnitSphere 3 ↦
      visibleFluxSmooth (-φr.2.1) nL.1 * pn (-φr.2.1) nL) =ᵐ[KineticTransport.sphereMeasure 3] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun nL ↦ mul_nonneg (visibleFluxSmooth_nonneg _ _)
      (hpn_nn _ _)) (integrable_visibleFluxSmooth_mul hpn_int (-φr.2.1))).mp
        (by rw [← visibleFlux_def]; exact hQr0)
  rw [singleReflectionKernel_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with nL hnL
  change visibleFluxSmooth (-φr.2.1) nL.1 * pn (-φr.2.1) nL = 0 at hnL
  rcases mul_eq_zero.mp hnL with hQ | hp
  · rcases lt_or_ge ⟪φi.2.1, nL.1⟫_ℝ 0 with hi_lt | hi_ge
    · have hr_ge : 0 ≤ ⟪-φr.2.1, nL.1⟫_ℝ := by
        by_contra! hr_lt
        exact (show 0 < visibleFluxSmooth (-φr.2.1) nL.1 by
          rw [visibleFluxSmooth_eq_neg_of_neg hr_lt]; linarith).ne' hQ
      simp [isImpermeable_eq_zero_of_lt_of_nonneg
        ((isImpermeable_transform_stdE2 KL nL).mpr hKL_imp) hi_lt hr_ge]
    · simp [visibleFluxSmooth_eq_zero_of_nonneg hi_ge]
  · simp [hpn_rev nL, hp]

private theorem singleReflectionKernel_rev_eq_zero_of_flux_eq_zero {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ} {φi φr : PhaseState}
    (hKL_imp : IsImpermeable KL stdE2) (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hpn_rev : ∀ nL, pn φi.2.1 nL = pn (-φr.2.1) nL)
    (hQi0 : visibleFlux (pn φi.2.1) φi.2.1 = 0) :
    singleReflectionKernel KL pn (timeReverseState φr) (timeReverseState φi) = 0 :=
  singleReflectionKernel_eq_zero_of_rev_flux_eq_zero hKL_imp hpn_nn hpn_int
    (fun nL ↦ by simp only [timeReverseState_snd, neg_neg]; exact (hpn_rev nL).symm)
    (by simpa [timeReverseState_snd, neg_neg] using hQi0)

/-- Global pointwise reciprocity on the physical incident/reflected cone `⟪v_i, n_L⟫ < 0` and
`⟪-v_r, n_L⟫ < 0`, verifying all four sign cases (`lemma:global_reciprocity`). -/
theorem singleReflectionKernel_pointwiseReciprocal_of_lt {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {fφ0 : PhaseState → ℝ} {φi φr : PhaseState} (hKL_imp : IsImpermeable KL stdE2)
    (hKL_rec : ∀ nL : KineticTransport.UnitSphere 3,
      ∀ ψi ψr : PhaseState, ⟪ψi.2.1, stdE2⟫_ℝ < 0 → ⟪-ψr.2.1, stdE2⟫_ℝ < 0 →
        KL ψi ψr * visibleFluxSmooth ψi.2.1 stdE2 *
            fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm ψi) =
          KL (timeReverseState ψr) (timeReverseState ψi) * visibleFluxSmooth (-ψr.2.1) stdE2 *
            fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm (timeReverseState ψr)))
    (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hpn_rev : ∀ nL, pn φi.2.1 nL = pn (-φr.2.1) nL) :
    singleReflectionKernel KL pn φi φr * visibleFlux (pn φi.2.1) φi.2.1 * fφ0 φi =
      singleReflectionKernel KL pn (timeReverseState φr) (timeReverseState φi) *
        visibleFlux (pn (-φr.2.1)) (-φr.2.1) * fφ0 (timeReverseState φr) := by
  rcases eq_or_ne (visibleFlux (pn φi.2.1) φi.2.1) 0 with hQi0 | hQi_ne
  · simp [hQi0, singleReflectionKernel_rev_eq_zero_of_flux_eq_zero
      hKL_imp hpn_nn hpn_int hpn_rev hQi0]
  rcases eq_or_ne (visibleFlux (pn (-φr.2.1)) (-φr.2.1)) 0 with hQr0 | hQr_ne
  · simp [hQr0, singleReflectionKernel_eq_zero_of_rev_flux_eq_zero
      hKL_imp hpn_nn hpn_int hpn_rev hQr0]
  rw [singleReflectionKernel_eq_div, singleReflectionKernel_eq_div]
  simp only [timeReverseState_snd]
  rw [div_mul_cancel₀ _ hQi_ne, div_mul_cancel₀ _ hQr_ne,
    ← integral_mul_const, ← integral_mul_const]
  congr 1; ext nL
  let e := localFrameIsoOfNormal nL; let ψi := transformPhaseState e φi
  let ψr := transformPhaseState e φr
  have hKL_nL : IsImpermeable
      (fun a b ↦ KL (transformPhaseState e a) (transformPhaseState e b)) nL.1 :=
    (isImpermeable_transform_stdE2 KL nL).mpr hKL_imp
  rcases lt_or_ge ⟪φi.2.1, nL.1⟫_ℝ 0 with hi_lt | hi_ge <;>
    rcases lt_or_ge ⟪-φr.2.1, nL.1⟫_ℝ 0 with hr_lt | hr_ge
  · have hrec := hKL_rec nL ψi ψr
      (by simpa [ψi, e, transformPhaseState_snd, localFrameIsoOfNormal_inner_stdE2] using hi_lt)
      (by simpa [ψr, e, transformPhaseState_snd, ← map_neg, localFrameIsoOfNormal_inner_stdE2]
        using hr_lt)
    have hf_i : fφ0 (transformPhaseState e.symm ψi) = fφ0 φi := by
      dsimp only [ψi]; rw [transformPhaseState_symm_apply]
    have hf_r : fφ0 (transformPhaseState e.symm (timeReverseState ψr)) =
        fφ0 (timeReverseState φr) := by
      dsimp only [ψr]; rw [← transformPhaseState_timeReverseState, transformPhaseState_symm_apply]
    rw [show visibleFluxSmooth ψi.2.1 stdE2 = visibleFluxSmooth φi.2.1 nL.1 by
        simp [ψi, e, transformPhaseState_snd],
      show visibleFluxSmooth (-ψr.2.1) stdE2 = visibleFluxSmooth (-φr.2.1) nL.1 by
        simp [ψr, e, transformPhaseState_snd, ← map_neg], hf_i, hf_r] at hrec
    rw [show KL (transformPhaseState e φi) (transformPhaseState e φr) *
        visibleFluxSmooth φi.2.1 nL.1 * pn φi.2.1 nL * fφ0 φi =
        (KL ψi ψr * visibleFluxSmooth φi.2.1 nL.1 * fφ0 φi) * pn φi.2.1 nL by
        dsimp only [ψi, ψr]; ring, hrec, hpn_rev nL]
    simp only [ψi, ψr, transformPhaseState_timeReverseState]; ring
  · have hKL0 : KL (transformPhaseState e φi) (transformPhaseState e φr) = 0 :=
      isImpermeable_eq_zero_of_lt_of_nonneg hKL_nL hi_lt hr_ge
    dsimp only [e] at hKL0; simp [hKL0, visibleFluxSmooth_eq_zero_of_nonneg hr_ge]
  · have hKL0 : KL (transformPhaseState e (timeReverseState φr))
        (transformPhaseState e (timeReverseState φi)) = 0 :=
      isImpermeable_eq_zero_of_lt_of_nonneg hKL_nL (by simpa [timeReverseState_snd] using hr_lt)
        (by simpa [timeReverseState_snd, neg_neg] using hi_ge)
    dsimp only [e] at hKL0; simp [hKL0, visibleFluxSmooth_eq_zero_of_nonneg hi_ge]
  · simp [visibleFluxSmooth_eq_zero_of_nonneg hi_ge, visibleFluxSmooth_eq_zero_of_nonneg hr_ge]

/-- Pointwise reciprocity of the single-reflection kernel (`lemma:global_reciprocity`). -/
theorem singleReflectionKernel_pointwiseReciprocal {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {fφ0 : PhaseState → ℝ} {φi φr : PhaseState} (hKL_imp : IsImpermeable KL stdE2)
    (hKL_rec : ∀ nL : KineticTransport.UnitSphere 3,
      IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2)
        (fun φ ↦ fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm φ)))
    (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hpn_rev : ∀ nL, pn φi.2.1 nL = pn (-φr.2.1) nL) :
    singleReflectionKernel KL pn φi φr * visibleFlux (pn φi.2.1) φi.2.1 * fφ0 φi =
      singleReflectionKernel KL pn (timeReverseState φr) (timeReverseState φi) *
        visibleFlux (pn (-φr.2.1)) (-φr.2.1) * fφ0 (timeReverseState φr) :=
  singleReflectionKernel_pointwiseReciprocal_of_lt hKL_imp
    (fun nL ψi ψr _ _ ↦ (IsPointwiseReciprocal_iff _ _ _).mp (hKL_rec nL) ψi ψr)
    hpn_nn hpn_int hpn_rev

/-- Pointwise reciprocity of `singleReflectionKernel` when `fφ0` is rotation-invariant in `(r, v)`
(`lemma:global_reciprocity`). -/
theorem singleReflectionKernel_pointwiseReciprocal_of_rotInv {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {fφ0 : PhaseState → ℝ} {φi φr : PhaseState} (hKL_imp : IsImpermeable KL stdE2)
    (hKL_rec : IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2) fφ0)
    (hfφ0_inv : ∀ (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (φ : PhaseState), fφ0 (transformPhaseState e φ) = fφ0 φ)
    (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hpn_rev : ∀ nL, pn φi.2.1 nL = pn (-φr.2.1) nL) :
    singleReflectionKernel KL pn φi φr * visibleFlux (pn φi.2.1) φi.2.1 * fφ0 φi =
      singleReflectionKernel KL pn (timeReverseState φr) (timeReverseState φi) *
        visibleFlux (pn (-φr.2.1)) (-φr.2.1) * fφ0 (timeReverseState φr) :=
  singleReflectionKernel_pointwiseReciprocal hKL_imp (fun nL ↦ by
    rw [show (fun φ ↦ fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm φ)) = fφ0 from
      funext fun φ ↦ hfφ0_inv _ φ]; exact hKL_rec) hpn_nn hpn_int hpn_rev

theorem isPointwiseReciprocal_singleReflectionKernel_of_normalDensity {KL : PhaseKernel}
    (p : NormalDensity) {fφ0 : PhaseState → ℝ} (hKL_imp : IsImpermeable KL stdE2)
    (hKL_rec : ∀ nL : KineticTransport.UnitSphere 3,
      IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2)
        (fun φ ↦ fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm φ))) :
    IsPointwiseReciprocal (singleReflectionKernel KL (fun _ ↦ p)) (visibleFlux p) fφ0 := by
  rw [IsPointwiseReciprocal_iff]; intro φi φr
  exact singleReflectionKernel_pointwiseReciprocal hKL_imp hKL_rec
    (fun _ nL ↦ p.apply_nonneg nL) (fun _ ↦ p.integrable) (fun _ ↦ rfl)

end

end Papers.arxiv_2605_31109

end
