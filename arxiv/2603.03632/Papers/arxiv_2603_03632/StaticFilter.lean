/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emiliano Dall'Anese,
   "Local Safety Filters for Networked Systems via Two-Time-Scale Design",
   arXiv:2603.03632 (v3), https://arxiv.org/abs/2603.03632. Original paper
   copyright (c) 2026 Emiliano Dall'Anese, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2603_03632.Defs

/-!
# Static Networked CBF Safety Filter and Quadratic Program Optimality

Formalizes the centralized CBF quadratic program, closed-form ReLU projection, well-posedness
assumptions, and filtered vector field of Section 2 of
*Local Safety Filters for Networked Systems via Two-Time-Scale Design* (`arXiv:2603.03632v3`,
lines 299–391):

1. **Centralized CBF quadratic program (`eq:qp`, `eq:qp-cost`, `eq:qp-constraints`)**:
   `Papers.arxiv_2603_03632.qpCost`, `Papers.arxiv_2603_03632.cbfResidual`,
   `Papers.arxiv_2603_03632.IsQPConstraintSatisfied`,
   `Papers.arxiv_2603_03632.IsQPFeasible`, and
   `Papers.arxiv_2603_03632.isQPFeasible_of_isNetworkCBFWithAlpha`.
2. **Closed-form ReLU projection and unique global optimality (`eq:qp_solutionReLU`)**:
   `Papers.arxiv_2603_03632.controlLieVec`, `Papers.arxiv_2603_03632.normalizedControlDir`,
   `Papers.arxiv_2603_03632.staticFilterSub`, `Papers.arxiv_2603_03632.staticFilter`,
   `Papers.arxiv_2603_03632.staticFilter_feasible`,
   `Papers.arxiv_2603_03632.qpCost_add_norm_sq_sub_le`, and
   `Papers.arxiv_2603_03632.staticFilter_unique_min`.
3. **Well-posedness and filtered closed-loop system (`as:static_wellposed`, `eq:filtered_system`)**:
   `Papers.arxiv_2603_03632.IsLiteralWellPosedFilter`,
   `Papers.arxiv_2603_03632.IsStrongWellPosedFilter`,
   `Papers.arxiv_2603_03632.isLiteralWellPosedFilter_of_isStrongWellPosedFilter`, and
   `Papers.arxiv_2603_03632.filteredVectorField`.

## Main declarations

* `Papers.arxiv_2603_03632.qpCost`, `Papers.arxiv_2603_03632.cbfResidual`,
  `Papers.arxiv_2603_03632.IsQPConstraintSatisfied`, `Papers.arxiv_2603_03632.IsQPFeasible`,
  `Papers.arxiv_2603_03632.isQPFeasible_of_isNetworkCBFWithAlpha`.
* `Papers.arxiv_2603_03632.controlLieVec`, `Papers.arxiv_2603_03632.normalizedControlDir`,
  `Papers.arxiv_2603_03632.inner_controlLieVec_normalizedControlDir`.
* `Papers.arxiv_2603_03632.staticFilterSub`, `Papers.arxiv_2603_03632.staticFilter`,
  `Papers.arxiv_2603_03632.staticFilter_feasible`,
  `Papers.arxiv_2603_03632.qpCost_add_norm_sq_sub_le`,
  `Papers.arxiv_2603_03632.staticFilter_unique_min`.
* `Papers.arxiv_2603_03632.IsLiteralWellPosedFilter`,
  `Papers.arxiv_2603_03632.IsStrongWellPosedFilter`,
  `Papers.arxiv_2603_03632.filteredVectorField`.

## Source correspondence

* `main_final_long.tex` (`arXiv:2603.03632v3`), Section 2
  (lines 299–391): `eq:qp`, `as:static_wellposed`, `eq:filtered_system`, and
  `eq:qp_solutionReLU`.

## Formalization Notes

* Literal Assumption 2 (`Papers.arxiv_2603_03632.IsLiteralWellPosedFilter`) only requires
  `Bᵢ* ∇hᵢ(xᵢ) ≠ 0` on the boundary `{xᵢ | hᵢ(xᵢ) = 0}`, which permits interior singularities
  `Bᵢ* ∇hᵢ(xᵢ) = 0` inside `Sᵢ`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

/-! ### 1. Decoupled Safety Filter QP and Closed-Form ReLU Solution -/

section SafetyFilterQP

/-- Quadratic objective `‖θ‖₂² = ∑ i, ‖θᵢ‖²` of the centralized safety filter QP
(`\eqref{eq:qp-cost}`). -/
def qpCost {N : ℕ} {U : Fin N → Type*} [∀ i, NormedAddCommGroup (U i)] (θ : ∀ i, U i) : ℝ :=
  ∑ i : Fin N, ‖θ i‖ ^ 2

/-- Definitional expansion of `qpCost`. -/
theorem qpCost_def {N : ℕ} {U : Fin N → Type*} [∀ i, NormedAddCommGroup (U i)] (θ : ∀ i, U i) :
    qpCost θ = ∑ i : Fin N, ‖θ i‖ ^ 2 := rfl

/-- Evaluation formula for `qpCost`. -/
@[simp, grind =]
theorem qpCost_apply {N : ℕ} {U : Fin N → Type*} [∀ i, NormedAddCommGroup (U i)] (θ : ∀ i, U i) :
    qpCost θ = ∑ i : Fin N, ‖θ i‖ ^ 2 := rfl

/-- Nonnegativity of `qpCost`. -/
theorem qpCost_nonneg {N : ℕ} {U : Fin N → Type*} [∀ i, NormedAddCommGroup (U i)] (θ : ∀ i, U i) :
    0 ≤ qpCost θ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nominal CBF drift residual `ηᵢ(x) := ⟪∇hᵢ(xᵢ), Fᵢ(x) + wᵢ⟫ + αᵢ(hᵢ(xᵢ))`
(`\eqref{eq:qp_solutionReLU}`). -/
noncomputable def cbfResidual {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) : ℝ :=
  ⟪rieGrad (h i) (x.val i),
    (nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val i + w i⟫_ℝ +
    α i (h i (x.val i))

/-- Definitional expansion of `cbfResidual`. -/
theorem cbfResidual_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) :
    cbfResidual νE f B κ w h α i x =
      ⟪rieGrad (h i) (x.val i),
        (nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val i + w i⟫_ℝ +
        α i (h i (x.val i)) := rfl

/-- Evaluation formula for `cbfResidual`. -/
@[simp, grind =]
theorem cbfResidual_apply {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) :
    cbfResidual νE f B κ w h α i x =
      ⟪rieGrad (h i) (x.val i),
        f i x.val + B i (κ i (x.val i)) + w i⟫_ℝ +
        α i (h i (x.val i)) := rfl

/-- Adjoint Lie-derivative vector `aᵢ(xᵢ) := Bᵢ* ∇hᵢ(xᵢ)` of `hᵢ` along the input channels. -/
noncomputable def controlLieVec {Eᵢ Uᵢ : Type*}
    [NormedAddCommGroup Eᵢ] [InnerProductSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
    [NormedAddCommGroup Uᵢ] [InnerProductSpace ℝ Uᵢ] [FiniteDimensional ℝ Uᵢ]
    (Bᵢ : Uᵢ →L[ℝ] Eᵢ) (hᵢ : Eᵢ → ℝ) (xi : Eᵢ) : Uᵢ :=
  Bᵢ.adjoint (rieGrad hᵢ xi)

/-- Definitional expansion of `controlLieVec`. -/
theorem controlLieVec_def {Eᵢ Uᵢ : Type*}
    [NormedAddCommGroup Eᵢ] [InnerProductSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
    [NormedAddCommGroup Uᵢ] [InnerProductSpace ℝ Uᵢ] [FiniteDimensional ℝ Uᵢ]
    (Bᵢ : Uᵢ →L[ℝ] Eᵢ) (hᵢ : Eᵢ → ℝ) (xi : Eᵢ) :
    controlLieVec Bᵢ hᵢ xi = Bᵢ.adjoint (rieGrad hᵢ xi) := rfl

/-- Evaluation formula for `controlLieVec`. -/
@[simp, grind =]
theorem controlLieVec_apply {Eᵢ Uᵢ : Type*}
    [NormedAddCommGroup Eᵢ] [InnerProductSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
    [NormedAddCommGroup Uᵢ] [InnerProductSpace ℝ Uᵢ] [FiniteDimensional ℝ Uᵢ]
    (Bᵢ : Uᵢ →L[ℝ] Eᵢ) (hᵢ : Eᵢ → ℝ) (xi : Eᵢ) :
    controlLieVec Bᵢ hᵢ xi = Bᵢ.adjoint (rieGrad hᵢ xi) := rfl

/-- Minimum-norm control direction `dᵢ(xᵢ) := (Bᵢ* ∇hᵢ(xᵢ)) / ‖Bᵢ* ∇hᵢ(xᵢ)‖²`
(`\eqref{eq:qp_solutionReLU}`). -/
noncomputable def normalizedControlDir {Eᵢ Uᵢ : Type*}
    [NormedAddCommGroup Eᵢ] [InnerProductSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
    [NormedAddCommGroup Uᵢ] [InnerProductSpace ℝ Uᵢ] [FiniteDimensional ℝ Uᵢ]
    (Bᵢ : Uᵢ →L[ℝ] Eᵢ) (hᵢ : Eᵢ → ℝ) (xi : Eᵢ) : Uᵢ :=
  (‖controlLieVec Bᵢ hᵢ xi‖ ^ 2)⁻¹ • controlLieVec Bᵢ hᵢ xi

/-- Definitional expansion of `normalizedControlDir`. -/
theorem normalizedControlDir_def {Eᵢ Uᵢ : Type*}
    [NormedAddCommGroup Eᵢ] [InnerProductSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
    [NormedAddCommGroup Uᵢ] [InnerProductSpace ℝ Uᵢ] [FiniteDimensional ℝ Uᵢ]
    (Bᵢ : Uᵢ →L[ℝ] Eᵢ) (hᵢ : Eᵢ → ℝ) (xi : Eᵢ) :
    normalizedControlDir Bᵢ hᵢ xi =
      (‖controlLieVec Bᵢ hᵢ xi‖ ^ 2)⁻¹ • controlLieVec Bᵢ hᵢ xi := rfl

/-- Evaluation formula for `normalizedControlDir`. -/
@[simp, grind =]
theorem normalizedControlDir_apply {Eᵢ Uᵢ : Type*}
    [NormedAddCommGroup Eᵢ] [InnerProductSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
    [NormedAddCommGroup Uᵢ] [InnerProductSpace ℝ Uᵢ] [FiniteDimensional ℝ Uᵢ]
    (Bᵢ : Uᵢ →L[ℝ] Eᵢ) (hᵢ : Eᵢ → ℝ) (xi : Eᵢ) :
    normalizedControlDir Bᵢ hᵢ xi =
      (‖controlLieVec Bᵢ hᵢ xi‖ ^ 2)⁻¹ • controlLieVec Bᵢ hᵢ xi := rfl

/-- Normalization identity `⟪aᵢ(xᵢ), dᵢ(xᵢ)⟫_ℝ = 1` whenever `aᵢ(xᵢ) ≠ 0`. -/
theorem inner_controlLieVec_normalizedControlDir {Eᵢ Uᵢ : Type*}
    [NormedAddCommGroup Eᵢ] [InnerProductSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
    [NormedAddCommGroup Uᵢ] [InnerProductSpace ℝ Uᵢ] [FiniteDimensional ℝ Uᵢ]
    {Bᵢ : Uᵢ →L[ℝ] Eᵢ} {hᵢ : Eᵢ → ℝ} {xi : Eᵢ}
    (ha : controlLieVec Bᵢ hᵢ xi ≠ 0) :
    ⟪controlLieVec Bᵢ hᵢ xi, normalizedControlDir Bᵢ hᵢ xi⟫_ℝ = 1 := by
  rw [normalizedControlDir_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))

/-- Feasibility constraint of the centralized safety filter QP `\eqref{eq:qp-constraints}` at state
`x` and input correction `θ`. -/
def IsQPConstraintSatisfied {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (θ : ∀ i, U i) : Prop :=
  ∀ i : Fin N,
    0 ≤ ⟪rieGrad (h i) (x.val i),
      (nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val i + B i (θ i) + w i⟫_ℝ +
      α i (h i (x.val i))

/-- Definitional expansion of `IsQPConstraintSatisfied`. -/
theorem isQPConstraintSatisfied_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (θ : ∀ i, U i) :
    IsQPConstraintSatisfied νE f B κ w h α x θ =
      (∀ i : Fin N,
        0 ≤ ⟪rieGrad (h i) (x.val i),
          (nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val i + B i (θ i) + w i⟫_ℝ +
          α i (h i (x.val i))) := rfl

/-- Adjoint rewriting of `IsQPConstraintSatisfied` in terms of `cbfResidual` and
`controlLieVec`. -/
theorem isQPConstraintSatisfied_iff {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)}
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {x : WithNorm (∀ i, E i) νE} {θ : ∀ i, U i} :
    IsQPConstraintSatisfied νE f B κ w h α x θ ↔
      ∀ i : Fin N, 0 ≤ cbfResidual νE f B κ w h α i x +
        ⟪controlLieVec (B i) (h i) (x.val i), θ i⟫_ℝ := by
  refine forall_congr' fun i ↦ ?_
  have hsplit : (nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val i + B i (θ i) + w i =
      ((nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val i + w i) + B i (θ i) := by
    abel
  rw [hsplit, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left]
  simp only [cbfResidual_def, controlLieVec_def]
  constructor <;> intro hi <;> linarith

/-- Feasibility of the safety filter QP `\eqref{eq:qp}` at state `x`. -/
def IsQPFeasible {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) : Prop :=
  ∃ θ : ∀ i, U i, IsQPConstraintSatisfied νE f B κ w h α x θ

/-- Definitional expansion of `IsQPFeasible`. -/
theorem isQPFeasible_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) :
    IsQPFeasible νE f B κ w h α x =
      (∃ θ : ∀ i, U i, IsQPConstraintSatisfied νE f B κ w h α x θ) := rfl

/-- Unfolding characterization of `IsQPFeasible`. -/
@[simp, grind =]
theorem isQPFeasible_iff {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)}
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {x : WithNorm (∀ i, E i) νE} :
    IsQPFeasible νE f B κ w h α x ↔
      ∃ θ : ∀ i, U i, IsQPConstraintSatisfied νE f B κ w h α x θ := Iff.rfl

/-- Every Network CBF (`Definition defi:cbfnetwork`) induces a feasible safety filter QP
`\eqref{eq:qp}` at every `x ∈ D` via `θᵢ = uᵢ - κᵢ(xᵢ)`. -/
theorem isQPFeasible_of_isNetworkCBFWithAlpha {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} {D : Set (WithNorm (∀ i, E i) νE)}
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    (hcbf : IsNetworkCBFWithAlpha νE D f B w h α) (κ : ∀ i, E i → U i)
    {x : WithNorm (∀ i, E i) νE} (hx : x ∈ D) :
    IsQPFeasible νE f B κ w h α x :=
  (isNetworkCBFWithAlpha_iff_nominal κ).mp hcbf |>.2 x hx

/-- Local closed-form safety filter component `sᵢ(x) := max(0, -ηᵢ(x)) dᵢ(xᵢ)`
(`\eqref{eq:qp_solutionReLU}`). -/
noncomputable def staticFilterSub {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) : U i :=
  max 0 (-cbfResidual νE f B κ w h α i x) • normalizedControlDir (B i) (h i) (x.val i)

/-- Definitional expansion of `staticFilterSub`. -/
theorem staticFilterSub_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) :
    staticFilterSub νE f B κ w h α i x =
      max 0 (-cbfResidual νE f B κ w h α i x) • normalizedControlDir (B i) (h i) (x.val i) := rfl

/-- Closed-form centralized safety filter `s(x) := (s₁(x), …, s_N(x))` in
`WithNorm (∀ i, U i) νU` (`\eqref{eq:qp_solutionReLU}`). -/
noncomputable def staticFilter {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) : WithNorm (∀ i, U i) νU :=
  ⟨fun i ↦ staticFilterSub νE f B κ w h α i x⟩

/-- Definitional expansion of `staticFilter`. -/
theorem staticFilter_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) :
    staticFilter νE νU f B κ w h α x = ⟨fun i ↦ staticFilterSub νE f B κ w h α i x⟩ := rfl

/-- Componentwise evaluation formula for `staticFilter`. -/
@[simp, grind =]
theorem staticFilter_apply {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (i : Fin N) :
    (staticFilter νE νU f B κ w h α x).val i = staticFilterSub νE f B κ w h α i x := rfl

/-- **Feasibility of the closed-form safety filter (`\eqref{eq:qp_solutionReLU}`)**: whenever the QP
`\eqref{eq:qp}` is feasible at `x`, `staticFilter` satisfies every half-space constraint. -/
theorem staticFilter_feasible {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} (νU : Seminorm ℝ (∀ i, U i))
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {x : WithNorm (∀ i, E i) νE} (hfeas : IsQPFeasible νE f B κ w h α x) :
    IsQPConstraintSatisfied νE f B κ w h α x (staticFilter νE νU f B κ w h α x).val := by
  obtain ⟨θ, hθ⟩ := hfeas
  rw [isQPConstraintSatisfied_iff] at hθ ⊢
  intro i
  rw [staticFilter_apply, staticFilterSub_def, real_inner_smul_right]
  by_cases ha : controlLieVec (B i) (h i) (x.val i) = 0
  · have hθi := hθ i
    rw [ha, inner_zero_left, add_zero] at hθi
    rw [normalizedControlDir_def, ha, smul_zero, inner_zero_right, mul_zero, add_zero]
    exact hθi
  · rw [inner_controlLieVec_normalizedControlDir ha, mul_one]
    linarith [le_max_right (0 : ℝ) (-cbfResidual νE f B κ w h α i x)]

private lemma norm_sq_ge_sub_sq_of_halfspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a θ : H) (η : ℝ)
    (hcons : 0 ≤ η + ⟪a, θ⟫_ℝ) :
    ‖max 0 (-η) • ((‖a‖ ^ 2)⁻¹ • a)‖ ^ 2 +
        ‖θ - max 0 (-η) • ((‖a‖ ^ 2)⁻¹ • a)‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
  set s : H := max 0 (-η) • ((‖a‖ ^ 2)⁻¹ • a)
  have hpyth : ‖θ‖ ^ 2 = ‖s‖ ^ 2 + ‖θ - s‖ ^ 2 + 2 * ⟪θ - s, s⟫_ℝ := by
    have hsplit : θ = (θ - s) + s := (sub_add_cancel θ s).symm
    calc ‖θ‖ ^ 2
      _ = ‖(θ - s) + s‖ ^ 2 := by rw [← hsplit]
      _ = ‖θ - s‖ ^ 2 + 2 * ⟪θ - s, s⟫_ℝ + ‖s‖ ^ 2 := norm_add_sq_real (θ - s) s
      _ = ‖s‖ ^ 2 + ‖θ - s‖ ^ 2 + 2 * ⟪θ - s, s⟫_ℝ := by ring
  have hinner_nonneg : 0 ≤ ⟪θ - s, s⟫_ℝ := by
    by_cases ha : a = 0
    · have hs0 : s = 0 := by simp [s, ha]
      simp [hs0]
    · rcases le_total 0 η with hη | hη
      · have hs0 : s = 0 := by
          have hmax : max 0 (-η) = 0 := max_eq_left (neg_nonpos.mpr hη)
          simp [s, hmax]
        simp [hs0]
      · have hmax : max 0 (-η) = -η := max_eq_right (neg_nonneg.mpr hη)
        have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
        have has : ⟪a, s⟫_ℝ = -η := by
          simp only [s, hmax, real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [ha_sq]
        have hs_eq : s = ((-η) * (‖a‖ ^ 2)⁻¹) • a := by
          simp [s, hmax, smul_smul]
        nth_rw 2 [hs_eq]
        rw [real_inner_smul_right, inner_sub_left, real_inner_comm a θ, real_inner_comm a s, has]
        have hpos1 : 0 ≤ -η := neg_nonneg.mpr hη
        have hpos2 : 0 ≤ (‖a‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
        have hpos3 : 0 ≤ ⟪a, θ⟫_ℝ - (-η) := by linarith
        exact mul_nonneg (mul_nonneg hpos1 hpos2) hpos3
  linarith

/-- **Quadratic excess identity for `staticFilter`**: for every QP-feasible control `θ`,
`qpCost (staticFilter x) + ∑ i, ‖θᵢ - sᵢ(x)‖² ≤ qpCost θ`. -/
theorem qpCost_add_norm_sq_sub_le {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} (νU : Seminorm ℝ (∀ i, U i))
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {x : WithNorm (∀ i, E i) νE} {θ : ∀ i, U i}
    (hθ : IsQPConstraintSatisfied νE f B κ w h α x θ) :
    qpCost (staticFilter νE νU f B κ w h α x).val +
        ∑ i : Fin N, ‖θ i - (staticFilter νE νU f B κ w h α x).val i‖ ^ 2 ≤
      qpCost θ := by
  rw [isQPConstraintSatisfied_iff] at hθ
  simp only [qpCost_apply, staticFilter_apply, staticFilterSub_def, normalizedControlDir_def]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    norm_sq_ge_sub_sq_of_halfspace (controlLieVec (B i) (h i) (x.val i)) (θ i)
      (cbfResidual νE f B κ w h α i x) (hθ i)

/-- **Unique global optimality of `staticFilter` for the QP `\eqref{eq:qp}`**: `staticFilter x`
is feasible and uniquely minimizes `qpCost` over all feasible controls `θ`. -/
theorem staticFilter_unique_min {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} (νU : Seminorm ℝ (∀ i, U i))
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {x : WithNorm (∀ i, E i) νE} (hfeas : IsQPFeasible νE f B κ w h α x) :
    IsQPConstraintSatisfied νE f B κ w h α x (staticFilter νE νU f B κ w h α x).val ∧
      ∀ θ : ∀ i, U i, IsQPConstraintSatisfied νE f B κ w h α x θ →
        qpCost (staticFilter νE νU f B κ w h α x).val ≤ qpCost θ ∧
        (qpCost θ = qpCost (staticFilter νE νU f B κ w h α x).val ↔
          θ = (staticFilter νE νU f B κ w h α x).val) := by
  refine ⟨staticFilter_feasible νU hfeas, fun θ hθ ↦ ?_⟩
  have hex := qpCost_add_norm_sq_sub_le νU hθ
  have hsum_nn : 0 ≤ ∑ i : Fin N, ‖θ i - (staticFilter νE νU f B κ w h α x).val i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by linarith, ⟨fun hcost ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have hsum_zero :
      ∑ i : Fin N, ‖θ i - (staticFilter νE νU f B κ w h α x).val i‖ ^ 2 = 0 := by
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_zero
  ext i
  have hi := sq_eq_zero_iff.mp (hsum_zero i (Finset.mem_univ i))
  exact sub_eq_zero.mp (norm_eq_zero.mp hi)

end SafetyFilterQP

/-! ### 2. Well-Posedness Assumptions and Filtered Closed-Loop Vector Field -/

section WellPosednessAndField

/-- Literal well-posedness condition of `Assumption as:static_wellposed`: the QP `\eqref{eq:qp}`
is feasible on `D`, and `Bᵢ* ∇hᵢ(xᵢ) ≠ 0` whenever `hᵢ(xᵢ) = 0`. -/
def IsLiteralWellPosedFilter {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (D : Set (WithNorm (∀ i, E i) νE)) : Prop :=
  (∀ x ∈ D, IsQPFeasible νE f B κ w h α x) ∧
    ∀ i : Fin N, ∀ x ∈ D, h i (x.val i) = 0 → controlLieVec (B i) (h i) (x.val i) ≠ 0

/-- Definitional expansion of `IsLiteralWellPosedFilter`. -/
theorem isLiteralWellPosedFilter_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (D : Set (WithNorm (∀ i, E i) νE)) :
    IsLiteralWellPosedFilter νE f B κ w h α D =
      ((∀ x ∈ D, IsQPFeasible νE f B κ w h α x) ∧
        ∀ i : Fin N, ∀ x ∈ D, h i (x.val i) = 0 → controlLieVec (B i) (h i) (x.val i) ≠ 0) :=
  rfl

/-- Strengthened domain-wide well-posedness condition: the QP `\eqref{eq:qp}` is feasible on `D`
and the actuation vector `Bᵢ* ∇hᵢ(xᵢ)` is nonvanishing throughout `D`. -/
def IsStrongWellPosedFilter {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (D : Set (WithNorm (∀ i, E i) νE)) : Prop :=
  (∀ x ∈ D, IsQPFeasible νE f B κ w h α x) ∧
    ∀ x ∈ D, ∀ i : Fin N, controlLieVec (B i) (h i) (x.val i) ≠ 0

/-- Definitional expansion of `IsStrongWellPosedFilter`. -/
theorem isStrongWellPosedFilter_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (D : Set (WithNorm (∀ i, E i) νE)) :
    IsStrongWellPosedFilter νE f B κ w h α D =
      ((∀ x ∈ D, IsQPFeasible νE f B κ w h α x) ∧
        ∀ x ∈ D, ∀ i : Fin N, controlLieVec (B i) (h i) (x.val i) ≠ 0) :=
  rfl

/-- `IsStrongWellPosedFilter` implies `IsLiteralWellPosedFilter`
(`Assumption as:static_wellposed`). -/
theorem isLiteralWellPosedFilter_of_isStrongWellPosedFilter {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)}
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)}
    (hstrong : IsStrongWellPosedFilter νE f B κ w h α D) :
    IsLiteralWellPosedFilter νE f B κ w h α D :=
  ⟨hstrong.1, fun i x hx _ ↦ hstrong.2 x hx i⟩

/-- Filtered closed-loop vector field `N(x) := F(x) + B s(x) + w`
(`\eqref{eq:filtered_system}`). -/
noncomputable def filteredVectorField {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) : WithNorm (∀ i, E i) νE :=
  nominalField νE f (fun i ↦ (B i).toLinearMap) κ x +
    blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α x) + ⟨w⟩

/-- Definitional expansion of `filteredVectorField`. -/
theorem filteredVectorField_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) :
    filteredVectorField νE νU f B κ w h α x =
      nominalField νE f (fun i ↦ (B i).toLinearMap) κ x +
        blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α x) + ⟨w⟩ := rfl

/-- Componentwise evaluation formula for `filteredVectorField`. -/
@[simp, grind =]
theorem filteredVectorField_apply {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (i : Fin N) :
    (filteredVectorField νE νU f B κ w h α x).val i =
      f i x.val + B i (κ i (x.val i)) + B i (staticFilterSub νE f B κ w h α i x) + w i := by
  simp [filteredVectorField_def, nominalField_apply, blockDiagCLM_apply]

end WellPosednessAndField

end Papers.arxiv_2603_03632
