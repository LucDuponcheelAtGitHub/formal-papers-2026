module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Teplinsky, "Linear-fractional
   rotational interval exchange transformations", arXiv:2609.40261,
   https://arxiv.org/abs/2609.40261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40261.Prerequisites.Dynamics.Interval.Rearrangement.Induction
public import Papers.arxiv_2609_40261.CommutingCollection

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Nonlinear Interval Rearrangement Ensembles and Piecewise Phase-Space Dynamics

This module formalizes nonlinear positive interval rearrangement ensembles (IREs), nonlinear and
rotational nonlinear interval exchange transformations (IETs), shift / affine / linear-fractional
special cases, branch inverses, and the piecewise dynamical bijection on $\bigsqcup_{c} J_c$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.IsNonlinearPositiveIRE`, `Papers.arxiv_2609_40261.IsNonlinearIET`,
  `Papers.arxiv_2609_40261.IsNonlinearRotationalIET`, `Papers.arxiv_2609_40261.shiftBranches`,
  `Papers.arxiv_2609_40261.IsAffinePositiveIRE`,
  `Papers.arxiv_2609_40261.IsLinearFractionalPositiveIRE`
* `Papers.arxiv_2609_40261.invBranchOn`, `Papers.arxiv_2609_40261.nonlinearIETMap`,
  `Papers.arxiv_2609_40261.nonlinearIETInvMap`, `Papers.arxiv_2609_40261.nonlinearIETEquiv`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Subsection 2.2
  (`\label{subsect:nonlinear}`, lines 170--188).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics Matrix
open scoped MatrixGroups OnePoint

/-! ### 1. Nonlinear positive IREs, nonlinear IETs, and special cases -/

section Definitions
variable {𝒜 : Type*}

/-- A *nonlinear positive interval rearrangement ensemble* `(σ, x, f)` consists of an IRE scheme
`σ`, strictly ordered endpoints `IREEndpointPositive σ x`, and continuous strictly increasing
branches `f α` mapping `[x (α, .b), x (σ (α, .b)))` bijectively onto
`[x (σ (α, .e)), x (α, .e))`. -/
@[expose] def IsNonlinearPositiveIRE (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) : Prop :=
  IREEndpointPositive σ x ∧ ∀ α : 𝒜,
    ContinuousOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b)))) ∧
      StrictMonoOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b)))) ∧
      Set.BijOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b)))) (Set.Ico (x (σ (α, .e))) (x (α, .e)))

theorem isNonlinearPositiveIRE_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsNonlinearPositiveIRE σ x f = (IREEndpointPositive σ x ∧ ∀ α : 𝒜,
      ContinuousOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b)))) ∧
        StrictMonoOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b)))) ∧
        Set.BijOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b))))
          (Set.Ico (x (σ (α, .e))) (x (α, .e)))) := rfl
theorem isNonlinearPositiveIRE_iff (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsNonlinearPositiveIRE σ x f ↔ IREEndpointPositive σ x ∧ ∀ α : 𝒜,
      ContinuousOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b)))) ∧
        StrictMonoOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b)))) ∧
        Set.BijOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b))))
          (Set.Ico (x (σ (α, .e))) (x (α, .e))) := Iff.rfl
theorem IsNonlinearPositiveIRE.endpointPositive {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) : IREEndpointPositive σ x := h.1
theorem IsNonlinearPositiveIRE.continuousOn {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ}
    (h : IsNonlinearPositiveIRE σ x f) (α : 𝒜) :
    ContinuousOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b)))) := (h.2 α).1
theorem IsNonlinearPositiveIRE.strictMonoOn {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ}
    (h : IsNonlinearPositiveIRE σ x f) (α : 𝒜) :
    StrictMonoOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b)))) := (h.2 α).2.1
theorem IsNonlinearPositiveIRE.bijOn {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ}
    (h : IsNonlinearPositiveIRE σ x f) (α : 𝒜) :
    Set.BijOn (f α) (Set.Ico (x (α, .b)) (x (σ (α, .b))))
      (Set.Ico (x (σ (α, .e))) (x (α, .e))) := (h.2 α).2.2

/-- Every branch `f α` of a nonlinear positive IRE sends `x (α, .b)` to `x (σ (α, .e))`. -/
theorem IsNonlinearPositiveIRE.apply_left_endpoint {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) (α : 𝒜) :
    f α (x (α, .b)) = x (σ (α, .e)) := by
  have hu : x (α, .b) ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))) := ⟨le_rfl, (h.endpointPositive α).1⟩
  obtain ⟨t, ht, hft⟩ := (h.bijOn α).surjOn ⟨le_rfl, (h.endpointPositive α).2⟩
  exact le_antisymm (hft ▸ (h.strictMonoOn α).monotoneOn hu ht ht.1) ((h.bijOn α).mapsTo hu).1

/-- A *nonlinear interval exchange transformation* is a nonlinear positive IRE on an IET scheme. -/
@[expose] def IsNonlinearIET (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) : Prop :=
  IsIETScheme σ ∧ IsNonlinearPositiveIRE σ x f
theorem isNonlinearIET_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsNonlinearIET σ x f = (IsIETScheme σ ∧ IsNonlinearPositiveIRE σ x f) := rfl
theorem isNonlinearIET_iff (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsNonlinearIET σ x f ↔ IsIETScheme σ ∧ IsNonlinearPositiveIRE σ x f := Iff.rfl
theorem IsNonlinearIET.isPositiveIRScheme {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ}
    (h : IsNonlinearIET σ x f) : IsPositiveIRScheme σ := h.1.1
theorem IsNonlinearIET.isTwoArcIRScheme {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ}
    (h : IsNonlinearIET σ x f) : IsTwoArcIRScheme σ := h.1.2
theorem IsNonlinearIET.isNonlinearPositiveIRE {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearIET σ x f) : IsNonlinearPositiveIRE σ x f := h.2

/-- A *nonlinear rotational IET* is a nonlinear positive IRE on a rotational scheme. -/
@[expose] def IsNonlinearRotationalIET (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (f : 𝒜 → ℝ → ℝ) : Prop := IsRotationalIRScheme σ ∧ IsNonlinearPositiveIRE σ x f
theorem isNonlinearRotationalIET_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsNonlinearRotationalIET σ x f = (IsRotationalIRScheme σ ∧ IsNonlinearPositiveIRE σ x f) := rfl
theorem isNonlinearRotationalIET_iff (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsNonlinearRotationalIET σ x f ↔ IsRotationalIRScheme σ ∧ IsNonlinearPositiveIRE σ x f :=
  Iff.rfl
theorem IsNonlinearRotationalIET.isNonlinearIET {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearRotationalIET σ x f) : IsNonlinearIET σ x f := ⟨h.1.1, h.2⟩

/-- Rigid shift branches $t \mapsto t + (x_{\sigma(\alpha\mathrm{e})} - x_{\alpha\mathrm{b}})$. -/
@[expose] def shiftBranches (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) (t : ℝ) : ℝ :=
  t + (x (σ (α, .e)) - x (α, .b))
theorem shiftBranches_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) (t : ℝ) :
    shiftBranches σ x α t = t + (x (σ (α, .e)) - x (α, .b)) := rfl
@[simp] theorem shiftBranches_apply (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) (t : ℝ) :
    shiftBranches σ x α t = t + (x (σ (α, .e)) - x (α, .b)) := rfl

/-- Every classical positive IRE `(σ, x)` yields a nonlinear positive IRE via `shiftBranches`. -/
theorem IsPositiveIRE.isNonlinearPositiveIRE_shiftBranches {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hpos : IsPositiveIRE σ x) : IsNonlinearPositiveIRE σ x (shiftBranches σ x) :=
  ⟨hpos.endpointPositive, fun α ↦ ⟨(continuous_id.add continuous_const).continuousOn,
    fun _ _ _ _ hab ↦ by dsimp [shiftBranches]; linarith,
    fun t ht ↦ ⟨by dsimp [shiftBranches]; linarith [ht.1],
      by dsimp [shiftBranches]; linarith [ht.2, hpos.1 α]⟩,
    fun _ _ _ _ h ↦ by dsimp [shiftBranches] at h; linarith,
    fun y hy ↦ ⟨y - (x (σ (α, .e)) - x (α, .b)), ⟨by linarith [hy.1],
      by linarith [hy.2, hpos.1 α]⟩, by dsimp [shiftBranches]; ring⟩⟩⟩

/-- Every positive IRE `(σ, x)` on a two-arc scheme yields a nonlinear IET via `shiftBranches`. -/
theorem IsPositiveIRE.isNonlinearIET_shiftBranches {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hpos : IsPositiveIRE σ x) (htwo : IsTwoArcIRScheme σ) :
    IsNonlinearIET σ x (shiftBranches σ x) :=
  ⟨⟨⟨x, hpos⟩, htwo⟩, IsPositiveIRE.isNonlinearPositiveIRE_shiftBranches hpos⟩

/-- A nonlinear positive IRE with rigid-shift branches is a classical positive IRE. -/
theorem IsNonlinearPositiveIRE.isPositiveIRE_of_shift {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (hnl : IsNonlinearPositiveIRE σ x f)
    (hshift : ∀ α : 𝒜, ∃ ℓ : ℝ, ∀ t ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))), f α t = t + ℓ) :
    IsPositiveIRE σ x := by
  refine ⟨fun α ↦ ?_, fun α ↦ sub_pos.mpr (hnl.endpointPositive α).1⟩
  obtain ⟨ℓ, hℓ⟩ := hshift α; have hα := hnl.endpointPositive α
  have hleft : x (α, .b) + ℓ = x (σ (α, .e)) := by
    rw [← hℓ _ ⟨le_rfl, hα.1⟩, hnl.apply_left_endpoint α]
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · have ht : max (x (α, .b)) (x (α, .e) - ℓ) ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))) :=
      ⟨le_max_left _ _, max_lt hα.1 (by linarith)⟩
    have hmem := (hnl.bijOn α).mapsTo ht; rw [hℓ _ ht] at hmem
    linarith [le_max_right (x (α, .b)) (x (α, .e) - ℓ), hmem.2]
  · obtain ⟨t, ht, hft⟩ := (hnl.bijOn α).surjOn (⟨le_max_left _ _, max_lt hα.2 (by linarith)⟩ :
      max (x (σ (α, .e))) (x (σ (α, .b)) + ℓ) ∈ Set.Ico (x (σ (α, .e))) (x (α, .e)))
    rw [hℓ t ht] at hft; linarith [le_max_right (x (σ (α, .e))) (x (σ (α, .b)) + ℓ), ht.2]

/-- An *affine positive IRE* has branches `t ↦ a * t + b` (`0 < a`) on each beginning interval. -/
@[expose] def IsAffinePositiveIRE (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) : Prop :=
  IsNonlinearPositiveIRE σ x f ∧
    ∀ α : 𝒜, ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))), f α t = a * t + b
theorem isAffinePositiveIRE_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsAffinePositiveIRE σ x f = (IsNonlinearPositiveIRE σ x f ∧
      ∀ α : 𝒜, ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))),
        f α t = a * t + b) := rfl
theorem isAffinePositiveIRE_iff (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsAffinePositiveIRE σ x f ↔ IsNonlinearPositiveIRE σ x f ∧
      ∀ α : 𝒜, ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))), f α t = a * t + b :=
  Iff.rfl

/-- Constructor for `IsAffinePositiveIRE` from positive slopes and endpoint evaluations. -/
theorem isAffinePositiveIRE_of_endpoints {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IREEndpointPositive σ x) {a b : 𝒜 → ℝ} (ha : ∀ α, 0 < a α)
    (hleft : ∀ α, a α * x (α, .b) + b α = x (σ (α, .e)))
    (hright : ∀ α, a α * x (σ (α, .b)) + b α = x (α, .e)) :
    IsAffinePositiveIRE σ x (fun α t ↦ a α * t + b α) := by
  refine ⟨⟨hx, fun α ↦ ⟨((continuous_const.mul continuous_id).add continuous_const).continuousOn,
    fun _ _ _ _ huv ↦ by dsimp; nlinarith [ha α],
    fun t ht ↦ ⟨by nlinarith [ht.1, ha α, hleft α], by nlinarith [ht.2, ha α, hright α]⟩,
    fun _ _ _ _ h ↦ by dsimp at h; nlinarith [ha α],
    fun y hy ↦ ⟨(y - b α) / a α, ⟨(le_div_iff₀ (ha α)).mpr (by linarith [hy.1, hleft α]),
      (div_lt_iff₀ (ha α)).mpr (by linarith [hy.2, hright α])⟩,
      by dsimp; rw [mul_div_cancel₀ _ (ha α).ne', sub_add_cancel]⟩⟩⟩,
    fun α ↦ ⟨a α, b α, ha α, fun _ _ ↦ rfl⟩⟩

/-- A *linear-fractional positive IRE* is realized on beginning intervals by `F : 𝒜 → PSL(2, ℝ)`
without poles on `[x (α, .b), x (σ (α, .b))]`. -/
@[expose] def IsLinearFractionalPositiveIRE (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (f : 𝒜 → ℝ → ℝ) : Prop :=
  IsNonlinearPositiveIRE σ x f ∧ ∃ F : 𝒜 → PSL(2, ℝ), ∀ α : 𝒜,
    ProjectiveSpecialLinearGroup.HasNoPoleOn (F α) (Set.Icc (x (α, .b)) (x (σ (α, .b)))) ∧
      ∀ t ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))),
        f α t = ProjectiveSpecialLinearGroup.evalReal (F α) t
theorem isLinearFractionalPositiveIRE_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsLinearFractionalPositiveIRE σ x f = (IsNonlinearPositiveIRE σ x f ∧ ∃ F : 𝒜 → PSL(2, ℝ),
      ∀ α : 𝒜, ProjectiveSpecialLinearGroup.HasNoPoleOn (F α)
        (Set.Icc (x (α, .b)) (x (σ (α, .b)))) ∧ ∀ t ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))),
          f α t = ProjectiveSpecialLinearGroup.evalReal (F α) t) := rfl
theorem isLinearFractionalPositiveIRE_iff (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) :
    IsLinearFractionalPositiveIRE σ x f ↔ IsNonlinearPositiveIRE σ x f ∧ ∃ F : 𝒜 → PSL(2, ℝ),
      ∀ α : 𝒜, ProjectiveSpecialLinearGroup.HasNoPoleOn (F α)
        (Set.Icc (x (α, .b)) (x (σ (α, .b)))) ∧ ∀ t ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))),
          f α t = ProjectiveSpecialLinearGroup.evalReal (F α) t := Iff.rfl

/-- Every stationary linear-fractional realization induces a nonlinear positive IRE. -/
theorem IsStationaryLFRealization.isNonlinearPositiveIRE {σ : IRScheme 𝒜} {stat : Set 𝒜}
    {F : 𝒜 → PSL(2, ℝ)} {x : IRLabel 𝒜 → ℝ} (hx : IsStationaryLFRealization σ stat F x) :
    IsNonlinearPositiveIRE σ x (fun α ↦ ProjectiveSpecialLinearGroup.evalReal (F α)) :=
  ⟨hx.1, fun α ↦ let ⟨hno, hl, hr⟩ := hx.2.2 α
    ⟨ProjectiveSpecialLinearGroup.continuousOn_evalReal_Ico hno,
      ProjectiveSpecialLinearGroup.strictMonoOn_evalReal_Ico hno,
      hl ▸ hr ▸ ProjectiveSpecialLinearGroup.bijOn_evalReal_Ico hno (hx.1 α).1⟩⟩

/-- Every stationary linear-fractional realization is a linear-fractional positive IRE. -/
theorem IsStationaryLFRealization.isLinearFractionalPositiveIRE {σ : IRScheme 𝒜} {stat : Set 𝒜}
    {F : 𝒜 → PSL(2, ℝ)} {x : IRLabel 𝒜 → ℝ} (hx : IsStationaryLFRealization σ stat F x) :
    IsLinearFractionalPositiveIRE σ x (fun α ↦ ProjectiveSpecialLinearGroup.evalReal (F α)) :=
  ⟨hx.isNonlinearPositiveIRE, F, fun α ↦ ⟨(hx.2.2 α).1, fun _ _ ↦ rfl⟩⟩

end Definitions

/-! ### 2. Branch inverses, interval cropping, and piecewise phase-space dynamics -/

section PhaseSpaceDynamics
variable {𝒜 : Type*}

/-- Restricted inverse branch `f_β⁻¹` on `Set.Ico (x (β, .b)) (x (σ (β, .b)))`. -/
@[expose] noncomputable def invBranchOn (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ)
    (β : 𝒜) : ℝ → ℝ := Function.invFunOn (f β) (Set.Ico (x (β, .b)) (x (σ (β, .b))))
theorem invBranchOn_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (f : 𝒜 → ℝ → ℝ) (β : 𝒜) :
    invBranchOn σ x f β = Function.invFunOn (f β) (Set.Ico (x (β, .b)) (x (σ (β, .b)))) := rfl

/-- `invBranchOn` is a two-sided inverse to `f β` between beginning and ending intervals. -/
theorem IsNonlinearPositiveIRE.invOn_invBranchOn {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) (β : 𝒜) :
    Set.InvOn (invBranchOn σ x f β) (f β)
      (Set.Ico (x (β, .b)) (x (σ (β, .b)))) (Set.Ico (x (σ (β, .e))) (x (β, .e))) :=
  (h.bijOn β).invOn_invFunOn

/-- `invBranchOn` maps the ending interval of `β` bijectively onto its beginning interval. -/
theorem IsNonlinearPositiveIRE.bijOn_invBranchOn {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) (β : 𝒜) :
    Set.BijOn (invBranchOn σ x f β)
      (Set.Ico (x (σ (β, .e))) (x (β, .e))) (Set.Ico (x (β, .b)) (x (σ (β, .b)))) :=
  (h.invOn_invBranchOn β).symm.bijOn ((h.bijOn β).surjOn.mapsTo_invFunOn) (h.bijOn β).mapsTo
theorem IsNonlinearPositiveIRE.invBranchOn_apply {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) {β : 𝒜} {t : ℝ}
    (ht : t ∈ Set.Ico (x (β, .b)) (x (σ (β, .b)))) : invBranchOn σ x f β (f β t) = t :=
  (h.invOn_invBranchOn β).1 ht
theorem IsNonlinearPositiveIRE.apply_invBranchOn {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) {β : 𝒜} {y : ℝ}
    (hy : y ∈ Set.Ico (x (σ (β, .e))) (x (β, .e))) : f β (invBranchOn σ x f β y) = y :=
  (h.invOn_invBranchOn β).2 hy

/-- `invBranchOn` is strictly increasing on `[x (σ (β, .e)), x (β, .e))`. -/
theorem IsNonlinearPositiveIRE.strictMonoOn_invBranchOn {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) (β : 𝒜) :
    StrictMonoOn (invBranchOn σ x f β) (Set.Ico (x (σ (β, .e))) (x (β, .e))) :=
  fun _ hy₁ _ hy₂ hy ↦ lt_of_not_ge fun hge ↦ not_lt_of_ge (by
    simpa [h.apply_invBranchOn hy₁, h.apply_invBranchOn hy₂] using
      (h.strictMonoOn β).monotoneOn ((h.bijOn_invBranchOn β).mapsTo hy₂)
        ((h.bijOn_invBranchOn β).mapsTo hy₁) hge) hy

/-- `invBranchOn` maps the left ending endpoint `x (σ (β, .e))` to `x (β, .b)`. -/
theorem IsNonlinearPositiveIRE.invBranchOn_left_endpoint {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) (β : 𝒜) :
    invBranchOn σ x f β (x (σ (β, .e))) = x (β, .b) := by
  rw [← h.apply_left_endpoint β]; exact h.invBranchOn_apply ⟨le_rfl, (h.endpointPositive β).1⟩

/-- `invBranchOn` maps `(x (σ (β, .e)), x (β, .e))` into `(x (β, .b), x (σ (β, .b)))`. -/
theorem IsNonlinearPositiveIRE.invBranchOn_mem_Ioo {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) {β : 𝒜} {y : ℝ}
    (hy : y ∈ Set.Ioo (x (σ (β, .e))) (x (β, .e))) :
    invBranchOn σ x f β y ∈ Set.Ioo (x (β, .b)) (x (σ (β, .b))) :=
  ⟨h.invBranchOn_left_endpoint β ▸ h.strictMonoOn_invBranchOn β ⟨le_rfl, (h.endpointPositive β).2⟩
      ⟨hy.1.le, hy.2⟩ hy.1, ((h.bijOn_invBranchOn β).mapsTo ⟨hy.1.le, hy.2⟩).2⟩

/-- `invBranchOn` is continuous on `[x (σ (β, .e)), x (β, .e))`. -/
theorem IsNonlinearPositiveIRE.continuousOn_invBranchOn {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (h : IsNonlinearPositiveIRE σ x f) (β : 𝒜) :
    ContinuousOn (invBranchOn σ x f β) (Set.Ico (x (σ (β, .e))) (x (β, .e))) := fun y hy ↦ by
  have hmono := h.strictMonoOn_invBranchOn β; have himg := (h.bijOn_invBranchOn β).image_eq
  rcases eq_or_lt_of_le hy.1 with hcy | hcy
  · rw [← hcy]
    refine (hmono.continuousWithinAt_right_of_image_mem_nhdsWithin
      (Ico_mem_nhdsGE (h.endpointPositive β).2) ?_).mono fun _ hz ↦ hz.1
    rw [himg, h.invBranchOn_left_endpoint β]; exact Ico_mem_nhdsGE (h.endpointPositive β).1
  · have hgy := h.invBranchOn_mem_Ioo ⟨hcy, hy.2⟩
    have hnhds := Filter.mem_of_superset (Ioo_mem_nhds hcy hy.2) Set.Ioo_subset_Ico_self
    refine (hmono.continuousAt_of_image_mem_nhds hnhds ?_).continuousWithinAt
    rw [himg]; exact Filter.mem_of_superset (Ioo_mem_nhds hgy.1 hgy.2) Set.Ioo_subset_Ico_self

/-- Piecewise dynamical map on `IRPhaseSpace σ x` induced by a two-arc nonlinear positive IRE. -/
noncomputable def nonlinearIETMap [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ) (hnl : IsNonlinearPositiveIRE σ x f)
    (p : IRPhaseSpace σ x) : IRPhaseSpace σ x :=
  let huniq := existsUnique_mem_ireBeginInterval hnl.endpointPositive htwo p
  let α := Classical.choose huniq.exists
  have hmem := (hnl.bijOn α).mapsTo
    (mem_ireBeginInterval_iff.mp (Classical.choose_spec huniq.exists)).2
  have hseg := cycleFirstB_le_apply_and_le_cycleRightE_of_mk_e hnl.endpointPositive
    (htwo (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e))) rfl
  ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e),
    ⟨f α p.2.1, le_trans hseg.1 hmem.1, lt_of_lt_of_le hmem.2 hseg.2⟩⟩

/-- Inverse piecewise dynamical map on `IRPhaseSpace σ x` induced by `(σ, x, f)`. -/
noncomputable def nonlinearIETInvMap [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ) (hnl : IsNonlinearPositiveIRE σ x f)
    (q : IRPhaseSpace σ x) : IRPhaseSpace σ x :=
  let huniq := existsUnique_mem_ireEndInterval hnl.endpointPositive htwo q
  let α := Classical.choose huniq.exists
  have hmem := (hnl.bijOn_invBranchOn α).mapsTo
    (mem_ireEndInterval_iff.mp (Classical.choose_spec huniq.exists)).2
  have hseg := cycleFirstB_le_and_apply_le_cycleRightE_of_mk_b hnl.endpointPositive
    (htwo (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b))) rfl
  ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b),
    ⟨invBranchOn σ x f α q.2.1, le_trans hseg.1 hmem.1, lt_of_lt_of_le hmem.2 hseg.2⟩⟩

/-- Evaluation of `nonlinearIETMap` on `ireBeginInterval σ x α`. -/
theorem nonlinearIETMap_apply_of_mem_ireBeginInterval [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) {p : IRPhaseSpace σ x} {α : 𝒜}
    (hp : p ∈ ireBeginInterval σ x α) :
    (nonlinearIETMap htwo hnl p).1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e) ∧
      (nonlinearIETMap htwo hnl p).2.1 = f α p.2.1 ∧
      nonlinearIETMap htwo hnl p ∈ ireEndInterval σ x α := by
  have huniq := existsUnique_mem_ireBeginInterval hnl.endpointPositive htwo p
  have hα := mem_ireBeginInterval_unique hnl.endpointPositive htwo
    (Classical.choose_spec huniq.exists) hp
  have hfst : (nonlinearIETMap htwo hnl p).1 =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e) := by dsimp [nonlinearIETMap]; rw [hα]
  have hsnd : (nonlinearIETMap htwo hnl p).2.1 = f α p.2.1 := by dsimp [nonlinearIETMap]; rw [hα]
  exact ⟨hfst, hsnd, mem_ireEndInterval_iff.mpr
    ⟨hfst, hsnd ▸ (hnl.bijOn α).mapsTo (mem_ireBeginInterval_iff.mp hp).2⟩⟩

/-- Evaluation of `nonlinearIETInvMap` on `ireEndInterval σ x α`. -/
theorem nonlinearIETInvMap_apply_of_mem_ireEndInterval [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) {q : IRPhaseSpace σ x} {α : 𝒜}
    (hq : q ∈ ireEndInterval σ x α) :
    (nonlinearIETInvMap htwo hnl q).1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) ∧
      (nonlinearIETInvMap htwo hnl q).2.1 = invBranchOn σ x f α q.2.1 ∧
      nonlinearIETInvMap htwo hnl q ∈ ireBeginInterval σ x α := by
  have huniq := existsUnique_mem_ireEndInterval hnl.endpointPositive htwo q
  have hα := mem_ireEndInterval_unique hnl.endpointPositive htwo
    (Classical.choose_spec huniq.exists) hq
  have hfst : (nonlinearIETInvMap htwo hnl q).1 =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) := by dsimp [nonlinearIETInvMap]; rw [hα]
  have hsnd : (nonlinearIETInvMap htwo hnl q).2.1 = invBranchOn σ x f α q.2.1 := by
    dsimp [nonlinearIETInvMap]; rw [hα]
  exact ⟨hfst, hsnd, mem_ireBeginInterval_iff.mpr
    ⟨hfst, hsnd ▸ (hnl.bijOn_invBranchOn α).mapsTo (mem_ireEndInterval_iff.mp hq).2⟩⟩

@[simp] theorem nonlinearIETInvMap_nonlinearIETMap [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (p : IRPhaseSpace σ x) :
    nonlinearIETInvMap htwo hnl (nonlinearIETMap htwo hnl p) = p := by
  obtain ⟨α, hp, -⟩ := existsUnique_mem_ireBeginInterval hnl.endpointPositive htwo p
  obtain ⟨-, hsnd, hmem⟩ := nonlinearIETMap_apply_of_mem_ireBeginInterval htwo hnl hp
  obtain ⟨hfst', hsnd', -⟩ := nonlinearIETInvMap_apply_of_mem_ireEndInterval htwo hnl hmem
  exact irPhaseSpace_ext (hfst'.trans (mem_ireBeginInterval_iff.mp hp).1.symm)
    (by rw [hsnd', hsnd, hnl.invBranchOn_apply (mem_ireBeginInterval_iff.mp hp).2])
@[simp] theorem nonlinearIETMap_nonlinearIETInvMap [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ)
    (hnl : IsNonlinearPositiveIRE σ x f) (q : IRPhaseSpace σ x) :
    nonlinearIETMap htwo hnl (nonlinearIETInvMap htwo hnl q) = q := by
  obtain ⟨α, hq, -⟩ := existsUnique_mem_ireEndInterval hnl.endpointPositive htwo q
  obtain ⟨-, hsnd, hmem⟩ := nonlinearIETInvMap_apply_of_mem_ireEndInterval htwo hnl hq
  obtain ⟨hfst', hsnd', -⟩ := nonlinearIETMap_apply_of_mem_ireBeginInterval htwo hnl hmem
  exact irPhaseSpace_ext (hfst'.trans (mem_ireEndInterval_iff.mp hq).1.symm)
    (by rw [hsnd', hsnd, hnl.apply_invBranchOn (mem_ireEndInterval_iff.mp hq).2])

/-- `nonlinearIETMap` is a bijection on `IRPhaseSpace σ x`. -/
theorem bijective_nonlinearIETMap [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ) (hnl : IsNonlinearPositiveIRE σ x f) :
    Function.Bijective (nonlinearIETMap htwo hnl) :=
  ⟨Function.LeftInverse.injective (nonlinearIETInvMap_nonlinearIETMap htwo hnl),
    Function.RightInverse.surjective (nonlinearIETMap_nonlinearIETInvMap htwo hnl)⟩

/-- Bundled phase-space bijection of a two-arc nonlinear positive IRE. -/
@[expose] noncomputable def nonlinearIETEquiv [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ) (hnl : IsNonlinearPositiveIRE σ x f) :
    IRPhaseSpace σ x ≃ IRPhaseSpace σ x :=
  ⟨nonlinearIETMap htwo hnl, nonlinearIETInvMap htwo hnl,
    nonlinearIETInvMap_nonlinearIETMap htwo hnl, nonlinearIETMap_nonlinearIETInvMap htwo hnl⟩
@[simp] theorem nonlinearIETEquiv_apply [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ) (hnl : IsNonlinearPositiveIRE σ x f)
    (p : IRPhaseSpace σ x) : nonlinearIETEquiv htwo hnl p = nonlinearIETMap htwo hnl p := rfl
@[simp] theorem nonlinearIETEquiv_symm_apply [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {f : 𝒜 → ℝ → ℝ} (htwo : IsTwoArcIRScheme σ) (hnl : IsNonlinearPositiveIRE σ x f)
    (q : IRPhaseSpace σ x) :
    (nonlinearIETEquiv htwo hnl).symm q = nonlinearIETInvMap htwo hnl q := rfl

/-- On shift branches of a positive two-arc IRE, `nonlinearIETMap` coincides with `ireShiftMap`. -/
theorem nonlinearIETMap_shiftBranches_eq_ireShiftMap [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} (hpos : IsPositiveIRE σ x) (htwo : IsTwoArcIRScheme σ) :
    nonlinearIETMap htwo (IsPositiveIRE.isNonlinearPositiveIRE_shiftBranches hpos) =
      ireShiftMap σ x := by
  funext p; obtain ⟨α, hp, -⟩ := existsUnique_mem_ireBeginInterval hpos.endpointPositive htwo p
  obtain ⟨hf₁, hs₁, -⟩ := nonlinearIETMap_apply_of_mem_ireBeginInterval htwo
    (IsPositiveIRE.isNonlinearPositiveIRE_shiftBranches hpos) hp
  obtain ⟨hf₂, hs₂, -⟩ := ireShiftMap_apply_of_mem_ireBeginInterval hpos htwo hp
  exact irPhaseSpace_ext (hf₁.trans hf₂.symm) (hs₁.trans hs₂.symm)

/-- On shift branches of a positive two-arc IRE, `nonlinearIETInvMap` equals `ireShiftInvMap`. -/
theorem nonlinearIETInvMap_shiftBranches_eq_ireShiftInvMap [Finite 𝒜] {σ : IRScheme 𝒜}
    {x : IRLabel 𝒜 → ℝ} (hpos : IsPositiveIRE σ x) (htwo : IsTwoArcIRScheme σ) :
    nonlinearIETInvMap htwo (IsPositiveIRE.isNonlinearPositiveIRE_shiftBranches hpos) =
      ireShiftInvMap σ x := by
  funext q; have hnl := IsPositiveIRE.isNonlinearPositiveIRE_shiftBranches hpos
  obtain ⟨α, hq, -⟩ := existsUnique_mem_ireEndInterval hpos.endpointPositive htwo q
  obtain ⟨hf₁, hs₁, -⟩ := nonlinearIETInvMap_apply_of_mem_ireEndInterval htwo hnl hq
  obtain ⟨hf₂, hs₂, hmem₂⟩ := ireShiftInvMap_apply_of_mem_ireEndInterval hpos htwo hq
  have ht := (mem_ireBeginInterval_iff.mp hmem₂).2; rw [hs₂] at ht
  have hinv := hnl.invBranchOn_apply ht
  rw [shiftBranches_apply, show q.2.1 + (x (α, .b) - x (σ (α, .e))) +
    (x (σ (α, .e)) - x (α, .b)) = q.2.1 by ring] at hinv
  exact irPhaseSpace_ext (hf₁.trans hf₂.symm) ((hs₁.trans hinv).trans hs₂.symm)

end PhaseSpaceDynamics

end Papers.arxiv_2609_40261

end
