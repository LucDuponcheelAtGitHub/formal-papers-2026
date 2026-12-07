module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2605_09968.Sensitivity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Recursive Language Model Operators

This module formalizes the RLM operator definitions, answer-manifold projection geometry, chunk
commutator identities, and commutator Gramian operator from Section 4.9
("Recursive Language Models") and Section 6.2 of Debashis Guha's preprint
*"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive Learning"*
(`arXiv:2605.09968v2`), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Answer-Manifold Consolidation**:
   - `rlmConsolidation`, `rlmConsolidationJacobian`, `rlmConsolidation_self`,
     `rlmConsolidation_eq_affine`, `rlmConsolidation_sub_eq`, `rlmConsolidation_eq_of_fixed`,
     `hasFDerivAt_rlmConsolidation`, `fderiv_rlmConsolidation`, `contDiff_rlmConsolidation`, and
     `fderiv_fderiv_rlmConsolidation`.
   - `rlmConsolidationJacobian_apply_of_mem`, `rlmConsolidationJacobian_apply_of_mem_orthogonal`,
     `norm_rlmConsolidationJacobian_of_mem_orthogonal`,
     `norm_rlmConsolidation_sub_of_sub_mem_orthogonal`,
     `starProjection_orthogonal_eq_iff_sub_mem`, `mkQ_eq_iff_starProjection_orthogonal_eq`,
     `starProjection_orthogonal_rlmConsolidation_sub`, `answer_invariant_along_tangent_iff`,
     `norm_rlmConsolidationJacobian_apply_le`, `norm_rlmConsolidation_sub_le`, and
     `norm_rlmConsolidation_sub_le_of_mem_Icc`.
2. **Chunk Expansion, Commutator, and Commutator Gramian**:
   - `rlmLinearExpansion`, `rlmLinearExpansion_self`, `fderiv_rlmLinearExpansion`,
     `contDiff_rlmLinearExpansion`, `norm_rlmLinearExpansion_sub_le`, `commutatorJacobian_rlm`,
     `orderGap_rlmLinearExpansion`, `commutatorJacobian_starProjection_apply_of_mem`,
     `commutatorJacobian_starProjection_apply_of_mem_orthogonal`, and
     `commutatorJacobian_starProjection_eq_zero_iff_mem_orthogonal`.
   - `rlmCommutatorGramian`, `inner_rlmCommutatorGramian_self_eq`,
     `inner_rlmCommutatorGramian_self_nonneg`, `isSelfAdjoint_rlmCommutatorGramian`,
     `integrable_adjoint_comp_comm_of_le`, and
     `exists_norm_integral_adjoint_comp_comm_le_of_le`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 (`sec:theory_domains`, *Recursive Language Models*, lines 1889--1947):
    `rlmConsolidation`, `rlmConsolidationJacobian`, `starProjection_orthogonal_eq_iff_sub_mem`,
    `mkQ_eq_iff_starProjection_orthogonal_eq`, `answer_invariant_along_tangent_iff`,
    `commutatorJacobian_rlm`, `rlmCommutatorGramian`, `inner_rlmCommutatorGramian_self_eq`,
    `isSelfAdjoint_rlmCommutatorGramian`.
  - Section 6.2 (`sec:recursive_intelligence`, *Operator Identification*, lines 2337--2363),
    Definitions `def:rlm_expansion` and `def:rlm_consolidation`:
    `rlmLinearExpansion`, `rlmConsolidation`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_09968

/-! ### Section 4.9: Answer-Manifold Consolidation -/

section AnswerManifoldConsolidation

/-- RLM consolidation operator `Q(S) = S + β • (SStar + P_ans (S - SStar) - S)`, modeling
affine relaxation toward `SStar + P_ans (S - SStar)` at fixed point `SStar`. -/
@[expose] def rlmConsolidation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) (S : X) : X :=
  S + β • (SStar + P_ans (S - SStar) - S)

/-- Definitional unfolding of `rlmConsolidation`. -/
theorem rlmConsolidation_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) (S : X) :
    rlmConsolidation SStar P_ans β S = S + β • (SStar + P_ans (S - SStar) - S) :=
  rfl

/-- Pointwise evaluation of `rlmConsolidation`. -/
@[simp, grind =]
theorem rlmConsolidation_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) (S : X) :
    rlmConsolidation SStar P_ans β S = S + β • (SStar + P_ans (S - SStar) - S) :=
  rfl

/-- Jacobian `A = (1 - β) • id + β • P_ans` of `rlmConsolidation`. -/
@[expose] def rlmConsolidationJacobian {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P_ans : X →L[ℝ] X) (β : ℝ) : X →L[ℝ] X :=
  (1 - β) • ContinuousLinearMap.id ℝ X + β • P_ans

/-- Definitional unfolding of `rlmConsolidationJacobian`. -/
theorem rlmConsolidationJacobian_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P_ans : X →L[ℝ] X) (β : ℝ) :
    rlmConsolidationJacobian P_ans β =
      (1 - β) • ContinuousLinearMap.id ℝ X + β • P_ans :=
  rfl

/-- Pointwise evaluation of `rlmConsolidationJacobian`. -/
@[simp, grind =]
theorem rlmConsolidationJacobian_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P_ans : X →L[ℝ] X) (β : ℝ) (v : X) :
    rlmConsolidationJacobian P_ans β v = (1 - β) • v + β • P_ans v :=
  rfl

/-- `SStar` is a fixed point of `rlmConsolidation SStar P_ans β`. -/
theorem rlmConsolidation_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) :
    rlmConsolidation SStar P_ans β SStar = SStar := by
  simp

/-- Affine centered form `rlmConsolidation SStar P_ans β S = SStar + A (S - SStar)`. -/
theorem rlmConsolidation_eq_affine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) (S : X) :
    rlmConsolidation SStar P_ans β S =
      SStar + rlmConsolidationJacobian P_ans β (S - SStar) := by
  rw [rlmConsolidation_def, rlmConsolidationJacobian_apply]
  have h1 : SStar + P_ans (S - SStar) - S = P_ans (S - SStar) - (S - SStar) := by abel
  rw [h1, smul_sub, sub_smul, one_smul]
  abel

/-- Difference formula `Q S₁ - Q S₂ = rlmConsolidationJacobian P_ans β (S₁ - S₂)`. -/
theorem rlmConsolidation_sub_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) (S₁ S₂ : X) :
    rlmConsolidation SStar P_ans β S₁ - rlmConsolidation SStar P_ans β S₂ =
      rlmConsolidationJacobian P_ans β (S₁ - S₂) := by
  rw [rlmConsolidation_eq_affine, rlmConsolidation_eq_affine, add_sub_add_left_eq_sub, ← map_sub,
    sub_sub_sub_cancel_right]

/-- When `P_ans SStar = SStar`, `rlmConsolidation` simplifies to `S + β • (P_ans S - S)`. -/
theorem rlmConsolidation_eq_of_fixed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {SStar : X} {P_ans : X →L[ℝ] X} (hSStar : P_ans SStar = SStar) (β : ℝ) (S : X) :
    rlmConsolidation SStar P_ans β S = S + β • (P_ans S - S) := by
  rw [rlmConsolidation_def, map_sub, hSStar]
  congr 2
  abel

/-- Fréchet differentiability of `rlmConsolidation` at every `x : X`. -/
theorem hasFDerivAt_rlmConsolidation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) (x : X) :
    HasFDerivAt (rlmConsolidation SStar P_ans β) (rlmConsolidationJacobian P_ans β) x := by
  have heq : rlmConsolidation SStar P_ans β =
      fun y ↦ SStar + rlmConsolidationJacobian P_ans β (y - SStar) :=
    funext (rlmConsolidation_eq_affine SStar P_ans β)
  rw [heq]
  have hcomp := (rlmConsolidationJacobian P_ans β).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const SStar)
  simpa using hcomp.const_add SStar

/-- Exact Fréchet derivative `fderiv ℝ (rlmConsolidation SStar P_ans β) S`. -/
@[simp]
theorem fderiv_rlmConsolidation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) (S : X) :
    fderiv ℝ (rlmConsolidation SStar P_ans β) S = rlmConsolidationJacobian P_ans β :=
  (hasFDerivAt_rlmConsolidation SStar P_ans β S).fderiv

/-- Smoothness (`ContDiff ℝ n`) of `rlmConsolidation` for every smoothness order `n`. -/
theorem contDiff_rlmConsolidation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rlmConsolidation SStar P_ans β) := by
  have heq : rlmConsolidation SStar P_ans β =
      fun y ↦ SStar + rlmConsolidationJacobian P_ans β (y - SStar) :=
    funext (rlmConsolidation_eq_affine SStar P_ans β)
  rw [heq]
  exact contDiff_const.add
    ((rlmConsolidationJacobian P_ans β).contDiff.comp (contDiff_id.sub contDiff_const))

/-- Second Fréchet derivative of the affine map `rlmConsolidation` vanishes identically. -/
@[simp]
theorem fderiv_fderiv_rlmConsolidation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (β : ℝ) (S : X) :
    fderiv ℝ (fderiv ℝ (rlmConsolidation SStar P_ans β)) S = 0 := by
  have heq : fderiv ℝ (rlmConsolidation SStar P_ans β) =
      fun _ ↦ rlmConsolidationJacobian P_ans β :=
    funext (fderiv_rlmConsolidation SStar P_ans β)
  rw [heq]
  simp

/-- Along neutral directions `v ∈ M`, `rlmConsolidationJacobian M.starProjection β` acts as `id`. -/
theorem rlmConsolidationJacobian_apply_of_mem {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (β : ℝ) {v : X} (hv : v ∈ M) :
    rlmConsolidationJacobian M.starProjection β v = v := by
  rw [rlmConsolidationJacobian_apply, M.starProjection_eq_self_iff.mpr hv, sub_smul, one_smul]
  abel

/-- Along answer-relevant directions `v ∈ Mᗮ`, `rlmConsolidationJacobian M.starProjection β`
scales by `1 - β`. -/
theorem rlmConsolidationJacobian_apply_of_mem_orthogonal {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (β : ℝ) {v : X} (hv : v ∈ Mᗮ) :
    rlmConsolidationJacobian M.starProjection β v = (1 - β) • v := by
  rw [rlmConsolidationJacobian_apply, M.starProjection_apply_eq_zero_iff.mpr hv, smul_zero,
    add_zero]

/-- On `Mᗮ`, `rlmConsolidationJacobian` scales norms by `|1 - β|` (`< 1` for `0 < β < 2`). -/
theorem norm_rlmConsolidationJacobian_of_mem_orthogonal {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (β : ℝ) {v : X} (hv : v ∈ Mᗮ) :
    ‖rlmConsolidationJacobian M.starProjection β v‖ = |1 - β| * ‖v‖ := by
  rw [rlmConsolidationJacobian_apply_of_mem_orthogonal M β hv, norm_smul, Real.norm_eq_abs]

/-- For states differing along `Mᗮ`, `rlmConsolidation` contracts distance by `|1 - β|`. -/
theorem norm_rlmConsolidation_sub_of_sub_mem_orthogonal {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (SStar : X) (M : Submodule ℝ X) [M.HasOrthogonalProjection] (β : ℝ)
    {S₁ S₂ : X} (h : S₁ - S₂ ∈ Mᗮ) :
    ‖rlmConsolidation SStar M.starProjection β S₁ -
        rlmConsolidation SStar M.starProjection β S₂‖ = |1 - β| * ‖S₁ - S₂‖ := by
  rw [rlmConsolidation_sub_eq]
  exact norm_rlmConsolidationJacobian_of_mem_orthogonal M β h

/-- Two states have the same projection onto `Mᗮ` iff they differ along a neutral direction in
`M`. -/
theorem starProjection_orthogonal_eq_iff_sub_mem {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (S₁ S₂ : X) :
    Mᗮ.starProjection S₁ = Mᗮ.starProjection S₂ ↔ S₁ - S₂ ∈ M := by
  rw [← sub_eq_zero, ← map_sub, Mᗮ.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

/-- Quotient identification `X ⧸ M` coincides with equality under `Mᗮ.starProjection`. -/
theorem mkQ_eq_iff_starProjection_orthogonal_eq {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (S₁ S₂ : X) :
    M.mkQ S₁ = M.mkQ S₂ ↔ Mᗮ.starProjection S₁ = Mᗮ.starProjection S₂ := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, M.ker_mkQ,
    starProjection_orthogonal_eq_iff_sub_mem]

/-- Projecting centered iterates onto `Mᗮ` yields exact scalar contraction by `1 - β`. -/
theorem starProjection_orthogonal_rlmConsolidation_sub {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (SStar : X) (M : Submodule ℝ X) [M.HasOrthogonalProjection] (β : ℝ) (S : X) :
    Mᗮ.starProjection (rlmConsolidation SStar M.starProjection β S - SStar) =
      (1 - β) • Mᗮ.starProjection (S - SStar) := by
  rw [rlmConsolidation_eq_affine, add_sub_cancel_left]
  set x := S - SStar
  have hx : x = M.starProjection x + Mᗮ.starProjection x :=
    (M.starProjection_add_starProjection_orthogonal x).symm
  have hzero : Mᗮ.starProjection (M.starProjection x) = 0 :=
    Mᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal M (M.starProjection_apply_mem x))
  conv_lhs => rw [hx]
  rw [map_add, rlmConsolidationJacobian_apply_of_mem M β (M.starProjection_apply_mem x),
    rlmConsolidationJacobian_apply_of_mem_orthogonal M β (Mᗮ.starProjection_apply_mem x),
    map_add, hzero, zero_add, map_smul,
    Mᗮ.starProjection_eq_self_iff.mpr (Mᗮ.starProjection_apply_mem x)]

/-- Answer extraction `answer : X → Z` is invariant under neutral shifts in `M` iff it factors
through the answer-relevant orthogonal projection `Mᗮ.starProjection`. -/
theorem answer_invariant_along_tangent_iff {X Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (answer : X → Z) :
    (∀ S : X, ∀ v ∈ M, answer (S + v) = answer S) ↔
      ∀ S : X, answer S = answer (Mᗮ.starProjection S) := by
  constructor
  · intro h S
    have hsplit : S = Mᗮ.starProjection S + M.starProjection S := by
      rw [add_comm]; exact (M.starProjection_add_starProjection_orthogonal S).symm
    conv_lhs => rw [hsplit]
    exact h (Mᗮ.starProjection S) (M.starProjection S) (M.starProjection_apply_mem S)
  · intro h S v hv
    rw [h (S + v), h S]
    have heq : Mᗮ.starProjection (S + v) = Mᗮ.starProjection S := by
      rw [starProjection_orthogonal_eq_iff_sub_mem]
      simpa using hv
    rw [heq]

/-- Sharp global norm bound `max 1 |1 - β| * ‖x‖` on `rlmConsolidationJacobian`. -/
theorem norm_rlmConsolidationJacobian_apply_le {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (β : ℝ) (x : X) :
    ‖rlmConsolidationJacobian M.starProjection β x‖ ≤ max 1 |1 - β| * ‖x‖ := by
  have hx : x = M.starProjection x + Mᗮ.starProjection x :=
    (M.starProjection_add_starProjection_orthogonal x).symm
  have hAx : rlmConsolidationJacobian M.starProjection β x =
      M.starProjection x + (1 - β) • Mᗮ.starProjection x := by
    conv_lhs => rw [hx]
    rw [map_add, rlmConsolidationJacobian_apply_of_mem M β (M.starProjection_apply_mem x),
      rlmConsolidationJacobian_apply_of_mem_orthogonal M β (Mᗮ.starProjection_apply_mem x)]
  have horth : ⟪M.starProjection x, (1 - β) • Mᗮ.starProjection x⟫_ℝ = 0 :=
    M.inner_right_of_mem_orthogonal (M.starProjection_apply_mem x)
      (Mᗮ.smul_mem _ (Mᗮ.starProjection_apply_mem x))
  have hsq : ‖rlmConsolidationJacobian M.starProjection β x‖ ^ 2 =
      ‖M.starProjection x‖ ^ 2 + |1 - β| ^ 2 * ‖Mᗮ.starProjection x‖ ^ 2 := by
    rw [hAx, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      ← sq, ← sq, norm_smul, Real.norm_eq_abs, mul_pow]
  have hm : 0 ≤ max 1 |1 - β| := by positivity
  have h1 : (1 : ℝ) ≤ (max 1 |1 - β|) ^ 2 := by nlinarith [le_max_left (1 : ℝ) |1 - β|]
  have h2 : |1 - β| ^ 2 ≤ (max 1 |1 - β|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have hsq_le : ‖rlmConsolidationJacobian M.starProjection β x‖ ^ 2 ≤
      (max 1 |1 - β| * ‖x‖) ^ 2 := by
    calc ‖rlmConsolidationJacobian M.starProjection β x‖ ^ 2
        = ‖M.starProjection x‖ ^ 2 + |1 - β| ^ 2 * ‖Mᗮ.starProjection x‖ ^ 2 := hsq
      _ ≤ (max 1 |1 - β|) ^ 2 * ‖M.starProjection x‖ ^ 2 +
            (max 1 |1 - β|) ^ 2 * ‖Mᗮ.starProjection x‖ ^ 2 := by
          gcongr; simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖M.starProjection x‖)
      _ = (max 1 |1 - β| * ‖x‖) ^ 2 := by
          rw [mul_pow, M.norm_sq_eq_add_norm_sq_starProjection x]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg x))).mp hsq_le

/-- Global Lipschitz bound `max 1 |1 - β|` for `rlmConsolidation SStar M.starProjection β`. -/
theorem norm_rlmConsolidation_sub_le {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (SStar : X) (M : Submodule ℝ X) [M.HasOrthogonalProjection] (β : ℝ) (S₁ S₂ : X) :
    ‖rlmConsolidation SStar M.starProjection β S₁ -
        rlmConsolidation SStar M.starProjection β S₂‖ ≤
      max 1 |1 - β| * ‖S₁ - S₂‖ := by
  rw [rlmConsolidation_sub_eq]
  exact norm_rlmConsolidationJacobian_apply_le M β (S₁ - S₂)

/-- Nonexpansiveness (`ρ = 1`) of `rlmConsolidation SStar M.starProjection β` for `0 ≤ β ≤ 2`. -/
theorem norm_rlmConsolidation_sub_le_of_mem_Icc {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (SStar : X) (M : Submodule ℝ X) [M.HasOrthogonalProjection] {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (S₁ S₂ : X) :
    ‖rlmConsolidation SStar M.starProjection β S₁ -
        rlmConsolidation SStar M.starProjection β S₂‖ ≤ 1 * ‖S₁ - S₂‖ := by
  have habs : |1 - β| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa [max_eq_left habs] using norm_rlmConsolidation_sub_le SStar M β S₁ S₂

end AnswerManifoldConsolidation

/-! ### Section 4.9: Chunk Expansion, Commutator, and Commutator Gramian -/

section ChunkExpansionCommutator

/-- Linear chunk-expansion operator `P_e(S) = SStar + (id + e_add) (S - SStar)`. -/
@[expose] def rlmLinearExpansion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (e_add : X →L[ℝ] X) (S : X) : X :=
  SStar + (ContinuousLinearMap.id ℝ X + e_add) (S - SStar)

/-- Definitional unfolding of `rlmLinearExpansion`. -/
theorem rlmLinearExpansion_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (e_add : X →L[ℝ] X) (S : X) :
    rlmLinearExpansion SStar e_add S =
      SStar + (ContinuousLinearMap.id ℝ X + e_add) (S - SStar) :=
  rfl

/-- Pointwise evaluation of `rlmLinearExpansion`. -/
@[simp, grind =]
theorem rlmLinearExpansion_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (e_add : X →L[ℝ] X) (S : X) :
    rlmLinearExpansion SStar e_add S =
      SStar + (ContinuousLinearMap.id ℝ X + e_add) (S - SStar) :=
  rfl

/-- Idempotence at `SStar`: `rlmLinearExpansion SStar e_add SStar = SStar`. -/
theorem rlmLinearExpansion_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (e_add : X →L[ℝ] X) :
    rlmLinearExpansion SStar e_add SStar = SStar := by
  simp

/-- Exact Fréchet derivative of `rlmLinearExpansion SStar e_add` is `id + e_add`. -/
@[simp]
theorem fderiv_rlmLinearExpansion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (e_add : X →L[ℝ] X) (S : X) :
    fderiv ℝ (rlmLinearExpansion SStar e_add) S = ContinuousLinearMap.id ℝ X + e_add := by
  have heq : rlmLinearExpansion SStar e_add =
      fun y ↦ SStar + (ContinuousLinearMap.id ℝ X + e_add) (y - SStar) :=
    funext (rlmLinearExpansion_def SStar e_add)
  rw [heq]
  have hcomp := (ContinuousLinearMap.id ℝ X + e_add).hasFDerivAt.comp S
    ((hasFDerivAt_id S).sub_const SStar)
  have hadd : HasFDerivAt (fun y ↦ SStar + (ContinuousLinearMap.id ℝ X + e_add) (y - SStar))
      (ContinuousLinearMap.id ℝ X + e_add) S := by
    simpa using hcomp.const_add SStar
  exact hadd.fderiv

/-- Smoothness (`ContDiff ℝ n`) of `rlmLinearExpansion`. -/
theorem contDiff_rlmLinearExpansion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (e_add : X →L[ℝ] X) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rlmLinearExpansion SStar e_add) := by
  have heq : rlmLinearExpansion SStar e_add =
      fun y ↦ SStar + (ContinuousLinearMap.id ℝ X + e_add) (y - SStar) :=
    funext (rlmLinearExpansion_def SStar e_add)
  rw [heq]
  exact contDiff_const.add
    ((ContinuousLinearMap.id ℝ X + e_add).contDiff.comp (contDiff_id.sub contDiff_const))

/-- Lipschitz bound `1 + ‖e_add‖` for `rlmLinearExpansion SStar e_add`. -/
theorem norm_rlmLinearExpansion_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (e_add : X →L[ℝ] X) (S₁ S₂ : X) :
    ‖rlmLinearExpansion SStar e_add S₁ - rlmLinearExpansion SStar e_add S₂‖ ≤
      (1 + ‖e_add‖) * ‖S₁ - S₂‖ := by
  rw [rlmLinearExpansion_def, rlmLinearExpansion_def, add_sub_add_left_eq_sub, ← map_sub,
    sub_sub_sub_cancel_right]
  have hid : ‖ContinuousLinearMap.id ℝ X‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnorm : ‖ContinuousLinearMap.id ℝ X + e_add‖ ≤ 1 + ‖e_add‖ :=
    (norm_add_le _ _).trans (by linarith)
  calc ‖(ContinuousLinearMap.id ℝ X + e_add) (S₁ - S₂)‖
      ≤ ‖ContinuousLinearMap.id ℝ X + e_add‖ * ‖S₁ - S₂‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 + ‖e_add‖) * ‖S₁ - S₂‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

/-- Exact RLM commutator identity:
`[(1 - β)I + β P_ans, I + e_add] = β • [P_ans, e_add]`. -/
@[simp]
theorem commutatorJacobian_rlm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P_ans e_add : X →L[ℝ] X) (β : ℝ) :
    commutatorJacobian (rlmConsolidationJacobian P_ans β)
        (ContinuousLinearMap.id ℝ X + e_add) =
      β • commutatorJacobian P_ans e_add := by
  ext x
  simp only [commutatorJacobian_apply, rlmConsolidationJacobian_apply,
    add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add, map_smul, smul_add, smul_sub]
  abel

/-- Exact order-gap formula in the linear RLM model:
`orderGap Q P (SStar + x) e = ‖β • commutatorJacobian P_ans e_add x‖`. -/
theorem orderGap_rlmLinearExpansion {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SStar : X) (P_ans : X →L[ℝ] X) (e_add : E → (X →L[ℝ] X)) (β : ℝ) (x : X) (e : E) :
    orderGap (rlmConsolidation SStar P_ans β) (fun e' ↦ rlmLinearExpansion SStar (e_add e'))
        (SStar + x) e =
      ‖β • commutatorJacobian P_ans (e_add e) x‖ := by
  rw [orderGap_eq_norm, ← smul_apply, ← commutatorJacobian_rlm P_ans (e_add e) β,
    commutatorJacobian_apply]
  congr 1
  rw [rlmConsolidation_eq_affine, rlmLinearExpansion_def, rlmLinearExpansion_def,
    rlmConsolidation_eq_affine, add_sub_cancel_left, add_sub_cancel_left,
    add_sub_cancel_left, add_sub_add_left_eq_sub]

/-- If both `v ∈ M` and `e_add v ∈ M`, then `[M.starProjection, e_add] v = 0`. -/
theorem commutatorJacobian_starProjection_apply_of_mem {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (e_add : X →L[ℝ] X) {v : X}
    (hv : v ∈ M) (hev : e_add v ∈ M) :
    commutatorJacobian M.starProjection e_add v = 0 := by
  rw [commutatorJacobian_apply, M.starProjection_eq_self_iff.mpr hv,
    M.starProjection_eq_self_iff.mpr hev, sub_self]

/-- On `v ∈ Mᗮ`, `[M.starProjection, e_add] v = M.starProjection (e_add v)`. -/
theorem commutatorJacobian_starProjection_apply_of_mem_orthogonal {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (e_add : X →L[ℝ] X) {v : X}
    (hv : v ∈ Mᗮ) :
    commutatorJacobian M.starProjection e_add v = M.starProjection (e_add v) := by
  rw [commutatorJacobian_apply, M.starProjection_apply_eq_zero_iff.mpr hv, map_zero, sub_zero]

/-- For `v ∈ Mᗮ`, `[M.starProjection, e_add] v = 0` iff `e_add v ∈ Mᗮ`. -/
theorem commutatorJacobian_starProjection_eq_zero_iff_mem_orthogonal {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [M.HasOrthogonalProjection] (e_add : X →L[ℝ] X) {v : X}
    (hv : v ∈ Mᗮ) :
    commutatorJacobian M.starProjection e_add v = 0 ↔ e_add v ∈ Mᗮ := by
  rw [commutatorJacobian_starProjection_apply_of_mem_orthogonal M e_add hv,
    M.starProjection_apply_eq_zero_iff]

/-- Commutator Gramian operator `G = ∫ e, (comm e)† ∘L (comm e) ∂μE` on the Hilbert space `X`. -/
@[expose] noncomputable def rlmCommutatorGramian {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (comm : E → (X →L[ℝ] X)) (μE : Measure E)
    (h_int : ∀ x, Integrable (fun e ↦ ((comm e).adjoint.comp (comm e)) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x, ‖∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE‖ ≤ C * ‖x‖) :
    X →L[ℝ] X :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun x ↦ ∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE
      map_add' := fun x y ↦ by simp_rw [map_add]; exact integral_add (h_int x) (h_int y)
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, RingHom.id_apply]; exact integral_smul c _ }
    h_bound

/-- Definitional unfolding of `rlmCommutatorGramian`. -/
theorem rlmCommutatorGramian_def {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (comm : E → (X →L[ℝ] X)) (μE : Measure E)
    (h_int : ∀ x, Integrable (fun e ↦ ((comm e).adjoint.comp (comm e)) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x, ‖∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE‖ ≤ C * ‖x‖) :
    rlmCommutatorGramian comm μE h_int h_bound =
      LinearMap.mkContinuousOfExistsBound
        { toFun := fun x ↦ ∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE
          map_add' := fun x y ↦ by simp_rw [map_add]; exact integral_add (h_int x) (h_int y)
          map_smul' := fun c x ↦ by
            simp_rw [map_smul, RingHom.id_apply]; exact integral_smul c _ }
        h_bound :=
  rfl

/-- Pointwise evaluation of `rlmCommutatorGramian`. -/
@[simp, grind =]
theorem rlmCommutatorGramian_apply {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (comm : E → (X →L[ℝ] X)) (μE : Measure E)
    (h_int : ∀ x, Integrable (fun e ↦ ((comm e).adjoint.comp (comm e)) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x, ‖∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE‖ ≤ C * ‖x‖)
    (x : X) :
    rlmCommutatorGramian comm μE h_int h_bound x =
      ∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE :=
  LinearMap.mkContinuousOfExistsBound_apply _ h_bound x

/-- Quadratic form identity `⟪x, G x⟫ = ∫ e, ‖comm e x‖ ^ 2 ∂μE`. -/
theorem inner_rlmCommutatorGramian_self_eq {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (comm : E → (X →L[ℝ] X)) (μE : Measure E)
    (h_int : ∀ x, Integrable (fun e ↦ ((comm e).adjoint.comp (comm e)) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x, ‖∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE‖ ≤ C * ‖x‖)
    (x : X) :
    ⟪x, rlmCommutatorGramian comm μE h_int h_bound x⟫_ℝ = ∫ e, ‖comm e x‖ ^ 2 ∂μE := by
  rw [rlmCommutatorGramian_apply]
  change (innerSL ℝ x) (∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE) = _
  rw [← (innerSL ℝ x).integral_comp_comm (h_int x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
  change ⟪x, ((comm e).adjoint.comp (comm e)) x⟫_ℝ = ‖comm e x‖ ^ 2
  simpa using (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right (comm e) x).symm

/-- Nonnegativity of the Gramian quadratic form `0 ≤ ⟪x, G x⟫`. -/
theorem inner_rlmCommutatorGramian_self_nonneg {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (comm : E → (X →L[ℝ] X)) (μE : Measure E)
    (h_int : ∀ x, Integrable (fun e ↦ ((comm e).adjoint.comp (comm e)) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x, ‖∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE‖ ≤ C * ‖x‖)
    (x : X) :
    0 ≤ ⟪x, rlmCommutatorGramian comm μE h_int h_bound x⟫_ℝ := by
  rw [inner_rlmCommutatorGramian_self_eq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Self-adjointness of `rlmCommutatorGramian`. -/
theorem isSelfAdjoint_rlmCommutatorGramian {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (comm : E → (X →L[ℝ] X)) (μE : Measure E)
    (h_int : ∀ x, Integrable (fun e ↦ ((comm e).adjoint.comp (comm e)) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x, ‖∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE‖ ≤ C * ‖x‖) :
    IsSelfAdjoint (rlmCommutatorGramian comm μE h_int h_bound) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, rlmCommutatorGramian_apply]
  rw [real_inner_comm]
  change (innerSL ℝ y) (∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE) =
    (innerSL ℝ x) (∫ e, ((comm e).adjoint.comp (comm e)) y ∂μE)
  rw [← (innerSL ℝ y).integral_comp_comm (h_int x),
    ← (innerSL ℝ x).integral_comp_comm (h_int y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
  change ⟪y, (comm e).adjoint (comm e x)⟫_ℝ = ⟪x, (comm e).adjoint (comm e y)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm]

private lemma aestronglyMeasurable_adjoint_comp_finiteDim {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace E] (μE : Measure E) (comm : E → (X →L[ℝ] X))
    (h_meas : ∀ x, AEStronglyMeasurable (fun e ↦ comm e x) μE) (x : X) :
    AEStronglyMeasurable (fun e ↦ ((comm e).adjoint.comp (comm e)) x) μE := by
  let b := stdOrthonormalBasis ℝ X
  have heq : (fun e ↦ ((comm e).adjoint.comp (comm e)) x) =
      fun e ↦ ∑ i, ⟪comm e (b i), comm e x⟫_ℝ • b i := by
    ext e
    apply ext_inner_left ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_sum]
    conv_lhs => rw [← b.sum_repr y, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b.repr_apply_apply, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm y (b i), mul_comm]
  rw [heq]
  let F : Fin (Module.finrank ℝ X) → E → X := fun i e ↦ ⟪comm e (b i), comm e x⟫_ℝ • b i
  have hterm : ∀ i, AEStronglyMeasurable (F i) μE := fun i ↦
    (continuous_inner.comp_aestronglyMeasurable ((h_meas (b i)).prodMk (h_meas x))).smul
      aestronglyMeasurable_const
  rw [show (fun e ↦ ∑ i, ⟪comm e (b i), comm e x⟫_ℝ • b i) = ∑ i, F i from
    funext fun e ↦ (Finset.sum_apply e Finset.univ F).symm]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hterm i

private lemma norm_adjoint_comp_apply_le {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X) (x : X) :
    ‖(T.adjoint.comp T) x‖ ≤ ‖T‖ ^ 2 * ‖x‖ := by
  calc ‖(T.adjoint.comp T) x‖
      ≤ ‖T.adjoint.comp T‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
    _ ≤ (‖T.adjoint‖ * ‖T‖) * ‖x‖ := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖T‖ ^ 2 * ‖x‖ := by rw [ContinuousLinearMap.adjoint.norm_map, sq]

/-- Integrability of `e ↦ ((comm e).adjoint.comp (comm e)) x` on a finite-dimensional inner
product space under `‖comm e‖ ^ 2 ≤ Msq e`. -/
theorem integrable_adjoint_comp_comm_of_le {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace E] (μE : Measure E) (comm : E → (X →L[ℝ] X))
    (h_meas : ∀ x, AEStronglyMeasurable (fun e ↦ comm e x) μE)
    {Msq : E → ℝ} (h_sq_int : Integrable Msq μE)
    (h_sq_le : ∀ e, ‖comm e‖ ^ 2 ≤ Msq e) (x : X) :
    Integrable (fun e ↦ ((comm e).adjoint.comp (comm e)) x) μE :=
  (h_sq_int.mul_const ‖x‖).mono' (aestronglyMeasurable_adjoint_comp_finiteDim μE comm h_meas x)
    (Filter.Eventually.of_forall fun e ↦ (norm_adjoint_comp_apply_le (comm e) x).trans
      (mul_le_mul_of_nonneg_right (h_sq_le e) (norm_nonneg x)))

/-- Uniform operator-norm bound on `∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE` on a
finite-dimensional inner product space under `‖comm e‖ ^ 2 ≤ Msq e`. -/
theorem exists_norm_integral_adjoint_comp_comm_le_of_le {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace E] (μE : Measure E) (comm : E → (X →L[ℝ] X))
    {Msq : E → ℝ} (h_sq_int : Integrable Msq μE)
    (h_sq_le : ∀ e, ‖comm e‖ ^ 2 ≤ Msq e) :
    ∃ C : ℝ, ∀ x, ‖∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE‖ ≤ C * ‖x‖ := by
  refine ⟨∫ e, Msq e ∂μE, fun x ↦ ?_⟩
  calc ‖∫ e, ((comm e).adjoint.comp (comm e)) x ∂μE‖
      ≤ ∫ e, ‖((comm e).adjoint.comp (comm e)) x‖ ∂μE := norm_integral_le_integral_norm _
    _ ≤ ∫ e, Msq e * ‖x‖ ∂μE :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (h_sq_int.mul_const ‖x‖) (Filter.Eventually.of_forall fun e ↦
            (norm_adjoint_comp_apply_le (comm e) x).trans
              (mul_le_mul_of_nonneg_right (h_sq_le e) (norm_nonneg x)))
    _ = (∫ e, Msq e ∂μE) * ‖x‖ := integral_mul_const _ _

end ChunkExpansionCommutator

end Papers.arxiv_2605_09968
