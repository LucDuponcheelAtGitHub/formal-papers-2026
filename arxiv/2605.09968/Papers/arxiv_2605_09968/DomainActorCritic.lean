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

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2605_09968.Sensitivity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Linear Actor-Critic Subspace Geometry

This module formalizes the Hilbert block-operator bridges, identifiable actor-critic subspace
geometry, block off-diagonal singular-value identities, and shifted product Fréchet calculus for
Section 4.9 ("Reinforcement Learning: Linear Actor-Critic") of Debashis Guha's preprint
*"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive Learning"*
(`arXiv:2605.09968v2`), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Block-matrix and outer-product operator bridges**:
   - `rlProdIsometry`: isometric equivalence between `EuclideanSpace ℝ (Fin d ⊕ Fin dπ)` and the
     orthogonal block state space `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))`.
   - `toEuclideanLin_fromBlocks_conj` and `toEuclideanLin_vecMulVec_eq_rankOne`: block-matrix
     conjugation to `ContinuousLinearMap.blockOp` and outer-product identification with
     `InnerProductSpace.rankOne`.
2. **Identifiable subspace geometry and block off-diagonal singular values**:
   - `identifiableCriticSubspace`, `identifiablePolicySubspace`, and `identifiableSubspace`
     ($\mathcal{V} = \mathrm{range}(L^\top) \times \mathrm{range}(U^\top)$), together with
     `norm_withLp_le_add`, `identifiableCriticSubspace_eq_ker_orthogonal`,
     `identifiablePolicySubspace_eq_ker_orthogonal`, `identifiableSubspace_eq_range_adjoint`,
     `identifiableSubspace_eq_ker_orthogonal`, and `finrank_identifiableSubspace`.
   - `smallestNonzeroSingularValue_comp_subtypeL_ker_orthogonal`,
     `blockOp_offDiag_coercive_on_identifiableSubspace`,
     `smallestNonzeroSingularValue_blockOp_offDiag`,
     `smallestNonzeroSingularValue_blockOp_offDiag_subtypeL`,
     `injective_blockOp_offDiag_subtypeL`, and `finrank_range_comp_eq_of_posDef`.
3. **Shifted product Fréchet calculus**:
   - `hasFDerivAt_H_shift`: exact Fréchet derivative of shifted product maps on `WithLp 2`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 (`sec:theory_domains`, *Reinforcement Learning: Linear Actor-Critic*,
    lines 1964--2108): joint parameter space (`rlProdIsometry`, `toEuclideanLin_fromBlocks_conj`,
    `toEuclideanLin_vecMulVec_eq_rankOne`), identifiable actor-critic subspace $\mathcal{V}$
    (`identifiableCriticSubspace`, `identifiablePolicySubspace`, `identifiableSubspace`,
    `finrank_identifiableSubspace`), positive-definite rank preservation
    (`finrank_range_comp_eq_of_posDef`), and block off-diagonal singular-value and coercivity
    identities underlying Theorem `prop:rl_nondeg`
    (`blockOp_offDiag_coercive_on_identifiableSubspace`,
    `smallestNonzeroSingularValue_blockOp_offDiag`,
    `smallestNonzeroSingularValue_blockOp_offDiag_subtypeL`,
    `injective_blockOp_offDiag_subtypeL`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_09968

/-! ### Block Matrix and Outer-Product Bridges -/

section MatrixBridges

/-- Isometric equivalence between `EuclideanSpace ℝ (Fin d ⊕ Fin dπ)` and the orthogonal block
state space `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))`. -/
@[expose] noncomputable def rlProdIsometry (d dπ : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin dπ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) :=
  PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d ⊕ Fin dπ ↦ ℝ)

/-- Definitional unfolding of `rlProdIsometry`. -/
theorem rlProdIsometry_def (d dπ : ℕ) :
    rlProdIsometry d dπ = PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d ⊕ Fin dπ ↦ ℝ) := by
  rw [rlProdIsometry]

/-- Coordinate action of `rlProdIsometry`. -/
@[simp, grind =]
theorem rlProdIsometry_apply (d dπ : ℕ) (x : EuclideanSpace ℝ (Fin d ⊕ Fin dπ)) :
    rlProdIsometry d dπ x =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ x (.inl i)), WithLp.toLp 2 (fun j ↦ x (.inr j))) := by
  rw [rlProdIsometry]; rfl

/-- Inverse coordinate action of `rlProdIsometry`. -/
@[simp, grind =]
theorem rlProdIsometry_symm_apply (d dπ : ℕ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    (rlProdIsometry d dπ).symm x = WithLp.toLp 2 (Sum.elim x.fst x.snd) := by
  rw [rlProdIsometry]
  ext s
  cases s <;> rfl

/-- Conjugation of `Matrix.fromBlocks A B C D` by `rlProdIsometry` recovers
`ContinuousLinearMap.blockOp` of the induced Euclidean operators. -/
theorem toEuclideanLin_fromBlocks_conj {d dπ : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin dπ) ℝ)
    (C : Matrix (Fin dπ) (Fin d) ℝ) (D : Matrix (Fin dπ) (Fin dπ) ℝ) :
    (rlProdIsometry d dπ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (Matrix.fromBlocks A B C D).toEuclideanLin.toContinuousLinearMap ∘L
        (rlProdIsometry d dπ).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.blockOp
        A.toEuclideanLin.toContinuousLinearMap B.toEuclideanLin.toContinuousLinearMap
        C.toEuclideanLin.toContinuousLinearMap D.toEuclideanLin.toContinuousLinearMap := by
  ext x
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
    · ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_eq_sum]

/-- Outer product `Matrix.vecMulVec u v` induces `InnerProductSpace.rankOne ℝ u v` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem toEuclideanLin_vecMulVec_eq_rankOne {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec u v).toEuclideanLin.toContinuousLinearMap =
      InnerProductSpace.rankOne ℝ u v := by
  have h := congrArg Matrix.toEuclideanLin (InnerProductSpace.symm_toEuclideanLin_rankOne u v)
  simp only [LinearEquiv.apply_symm_apply, star_trivial] at h
  ext x : 1
  exact (DFunLike.congr_fun h x).symm

end MatrixBridges

/-! ### Block Off-Diagonal Singular Values and Identifiable Subspace Geometry -/

section SubspaceGeometry

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Identifiable critic subspace `V_w := range(Lᵀ)` in `E₁`. -/
noncomputable def identifiableCriticSubspace (L : E₁ →L[ℝ] E₂) : Submodule ℝ E₁ :=
  LinearMap.range L.adjoint.toLinearMap

/-- Definitional unfolding of `identifiableCriticSubspace`. -/
theorem identifiableCriticSubspace_def (L : E₁ →L[ℝ] E₂) :
    identifiableCriticSubspace L = LinearMap.range L.adjoint.toLinearMap := by
  rw [identifiableCriticSubspace]

/-- Membership characterization of `identifiableCriticSubspace`. -/
@[simp, grind =]
theorem mem_identifiableCriticSubspace_iff (L : E₁ →L[ℝ] E₂) (x : E₁) :
    x ∈ identifiableCriticSubspace L ↔ ∃ y : E₂, L.adjoint y = x := by
  rw [identifiableCriticSubspace]; rfl

/-- Identifiable policy subspace `V_ψ := range(Uᵀ)` in `E₂`. -/
noncomputable def identifiablePolicySubspace (U : E₂ →L[ℝ] E₁) : Submodule ℝ E₂ :=
  LinearMap.range U.adjoint.toLinearMap

/-- Definitional unfolding of `identifiablePolicySubspace`. -/
theorem identifiablePolicySubspace_def (U : E₂ →L[ℝ] E₁) :
    identifiablePolicySubspace U = LinearMap.range U.adjoint.toLinearMap := by
  rw [identifiablePolicySubspace]

/-- Membership characterization of `identifiablePolicySubspace`. -/
@[simp, grind =]
theorem mem_identifiablePolicySubspace_iff (U : E₂ →L[ℝ] E₁) (x : E₂) :
    x ∈ identifiablePolicySubspace U ↔ ∃ y : E₁, U.adjoint y = x := by
  rw [identifiablePolicySubspace]; rfl

/-- Joint identifiable actor-critic subspace `V := V_w × V_ψ` in `WithLp 2 (E₁ × E₂)`. -/
noncomputable def identifiableSubspace (L : E₁ →L[ℝ] E₂) (U : E₂ →L[ℝ] E₁) :
    Submodule ℝ (WithLp 2 (E₁ × E₂)) :=
  Submodule.map (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toLinearMap
    ((identifiableCriticSubspace L).prod (identifiablePolicySubspace U))

/-- Definitional unfolding of `identifiableSubspace`. -/
theorem identifiableSubspace_def (L : E₁ →L[ℝ] E₂) (U : E₂ →L[ℝ] E₁) :
    identifiableSubspace L U =
      Submodule.map (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toLinearMap
        ((identifiableCriticSubspace L).prod (identifiablePolicySubspace U)) := by
  rw [identifiableSubspace]

/-- Coordinatewise membership characterization of `identifiableSubspace`. -/
@[simp, grind =]
theorem mem_identifiableSubspace_iff (L : E₁ →L[ℝ] E₂) (U : E₂ →L[ℝ] E₁)
    (x : WithLp 2 (E₁ × E₂)) :
    x ∈ identifiableSubspace L U ↔
      x.fst ∈ identifiableCriticSubspace L ∧ x.snd ∈ identifiablePolicySubspace U := by
  rw [identifiableSubspace_def, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp, fun hx ↦ ⟨(x.fst, x.snd), hx, rfl⟩⟩

private lemma toLinearMap_adjoint_eq {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (A : F₁ →L[ℝ] F₂) :
    A.adjoint.toLinearMap = LinearMap.adjoint A.toLinearMap := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  simpa [LinearMap.adjoint_inner_left] using (ContinuousLinearMap.adjoint_inner_left A y x)

/-- Triangle bound `‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖` on `WithLp 2 (F₁ × F₂)`. -/
theorem norm_withLp_le_add {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] (x : WithLp 2 (F₁ × F₂)) :
    ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [norm_nonneg x.fst, norm_nonneg x.snd]

/-- In finite dimension, `identifiableCriticSubspace L` equals `(LinearMap.ker L.toLinearMap)ᗮ`. -/
theorem identifiableCriticSubspace_eq_ker_orthogonal (L : E₁ →L[ℝ] E₂) :
    identifiableCriticSubspace L = (LinearMap.ker L.toLinearMap)ᗮ := by
  rw [identifiableCriticSubspace_def, toLinearMap_adjoint_eq, LinearMap.orthogonal_ker]

/-- In finite dimension, `identifiablePolicySubspace U` equals `(LinearMap.ker U.toLinearMap)ᗮ`. -/
theorem identifiablePolicySubspace_eq_ker_orthogonal (U : E₂ →L[ℝ] E₁) :
    identifiablePolicySubspace U = (LinearMap.ker U.toLinearMap)ᗮ := by
  rw [identifiablePolicySubspace_def, toLinearMap_adjoint_eq, LinearMap.orthogonal_ker]

/-- The identifiable subspace `V` equals `range((blockOp 0 U L 0).adjoint)`. -/
theorem identifiableSubspace_eq_range_adjoint (L : E₁ →L[ℝ] E₂) (U : E₂ →L[ℝ] E₁) :
    identifiableSubspace L U =
      LinearMap.range (ContinuousLinearMap.blockOp 0 U L 0).adjoint.toLinearMap := by
  have h1 := FiniteDimensional.completeSpace ℝ E₁
  have h2 := FiniteDimensional.completeSpace ℝ E₂
  ext x
  rw [mem_identifiableSubspace_iff, mem_identifiableCriticSubspace_iff,
    mem_identifiablePolicySubspace_iff, LinearMap.mem_range]
  simp only [ContinuousLinearMap.adjoint_blockOp, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.blockOp_apply, map_zero]
  constructor
  · rintro ⟨⟨y₂, hy₂⟩, ⟨y₁, hy₁⟩⟩
    refine ⟨WithLp.toLp 2 (y₁, y₂), WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_⟩ <;>
      simp [hy₁, hy₂]
  · rintro ⟨y, hy⟩
    refine ⟨⟨y.snd, ?_⟩, ⟨y.fst, ?_⟩⟩
    · simpa using congrArg WithLp.fst hy
    · simpa using congrArg WithLp.snd hy

/-- In finite dimension, `identifiableSubspace L U` equals
`(LinearMap.ker (ContinuousLinearMap.blockOp 0 U L 0).toLinearMap)ᗮ`. -/
theorem identifiableSubspace_eq_ker_orthogonal (L : E₁ →L[ℝ] E₂) (U : E₂ →L[ℝ] E₁) :
    identifiableSubspace L U =
      (LinearMap.ker (ContinuousLinearMap.blockOp 0 U L 0).toLinearMap)ᗮ := by
  rw [identifiableSubspace_eq_range_adjoint, toLinearMap_adjoint_eq, LinearMap.orthogonal_ker]

/-- Dimension formula `finrank ℝ (identifiableSubspace L U) =
  finrank (range L) + finrank (range U)`.
-/
theorem finrank_identifiableSubspace (L : E₁ →L[ℝ] E₂) (U : E₂ →L[ℝ] E₁) :
    Module.finrank ℝ (identifiableSubspace L U) =
      Module.finrank ℝ (LinearMap.range L.toLinearMap) +
        Module.finrank ℝ (LinearMap.range U.toLinearMap) := by
  have hequiv : ((identifiableCriticSubspace L).prod (identifiablePolicySubspace U)) ≃ₗ[ℝ]
      identifiableCriticSubspace L × identifiablePolicySubspace U :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
      invFun := fun x ↦ ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [identifiableSubspace_def,
    (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.finrank_map_eq, hequiv.finrank_eq, Module.finrank_prod,
    identifiableCriticSubspace_def, identifiablePolicySubspace_def,
    toLinearMap_adjoint_eq, toLinearMap_adjoint_eq,
    LinearMap.finrank_range_adjoint, LinearMap.finrank_range_adjoint]

/-- Restricting an operator `A : E₁ →L[ℝ] E₂` to `(LinearMap.ker A.toLinearMap)ᗮ` preserves its
smallest nonzero singular value. -/
theorem smallestNonzeroSingularValue_comp_subtypeL_ker_orthogonal (A : E₁ →L[ℝ] E₂) :
    (A.comp (LinearMap.ker A.toLinearMap)ᗮ.subtypeL).smallestNonzeroSingularValue =
      A.smallestNonzeroSingularValue := by
  set K := (LinearMap.ker A.toLinearMap)ᗮ
  set Ak : K →L[ℝ] E₂ := A.comp K.subtypeL
  by_cases hA : A = 0
  · subst hA; simp [Ak]
  · have hAk_ne : Ak ≠ 0 := by
      obtain ⟨v, hv_mem, _, hv_eq⟩ :=
        ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hA
      intro h0
      have hAv : A v = 0 := by simpa [Ak] using DFunLike.congr_fun h0 ⟨v, hv_mem⟩
      have hsv : (0 : ℝ) < A.smallestNonzeroSingularValue :=
        (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff A).mpr hA
      rw [← hv_eq, hAv, norm_zero] at hsv
      exact lt_irrefl 0 hsv
    have hker_Ak : LinearMap.ker Ak.toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      have hsub : (x : E₁) - (y : E₁) ∈ LinearMap.ker A.toLinearMap := by
        rw [LinearMap.mem_ker]
        change A ((x : E₁) - (y : E₁)) = 0
        rw [map_sub, sub_eq_zero]
        exact hxy
      have hzero : ⟪(x : E₁) - (y : E₁), (x : E₁) - (y : E₁)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (K.sub_mem x.2 y.2) _ hsub
      exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hzero))
    have htop_Ak : (LinearMap.ker Ak.toLinearMap)ᗮ = ⊤ := by
      rw [hker_Ak, Submodule.bot_orthogonal_eq_top]
    rw [ContinuousLinearMap.smallestNonzeroSingularValue_eq_sInf hAk_ne,
      ContinuousLinearMap.smallestNonzeroSingularValue_eq_sInf hA]
    congr 1; ext r
    simp only [Set.mem_ofPred_eq, htop_Ak, Submodule.mem_top, true_and]
    exact ⟨fun ⟨⟨x, hx⟩, hn, hr⟩ ↦ ⟨x, ⟨hx, hn⟩, hr⟩,
      fun ⟨x, ⟨hx, hn⟩, hr⟩ ↦ ⟨⟨x, hx⟩, hn, hr⟩⟩

/-- Coercivity of a block off-diagonal operator `blockOp 0 U L 0` on `identifiableSubspace L U`. -/
theorem blockOp_offDiag_coercive_on_identifiableSubspace (L : E₁ →L[ℝ] E₂) (U : E₂ →L[ℝ] E₁) :
    ∀ x ∈ identifiableSubspace L U,
      min L.smallestNonzeroSingularValue U.smallestNonzeroSingularValue * ‖x‖ ≤
        ‖ContinuousLinearMap.blockOp 0 U L 0 x‖ := by
  intro x hx
  rw [mem_identifiableSubspace_iff, identifiableCriticSubspace_eq_ker_orthogonal,
    identifiablePolicySubspace_eq_ker_orthogonal] at hx
  set μ := min L.smallestNonzeroSingularValue U.smallestNonzeroSingularValue
  have hμ0 : 0 ≤ μ :=
    le_min L.smallestNonzeroSingularValue_nonneg U.smallestNonzeroSingularValue_nonneg
  have hL := ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hx.1
  have hU := ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hx.2
  have hL_sq : μ ^ 2 * ‖x.fst‖ ^ 2 ≤ ‖L x.fst‖ ^ 2 := by
    rw [← mul_pow, sq_le_sq₀ (mul_nonneg hμ0 (norm_nonneg _)) (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hL
  have hU_sq : μ ^ 2 * ‖x.snd‖ ^ 2 ≤ ‖U x.snd‖ ^ 2 := by
    rw [← mul_pow, sq_le_sq₀ (mul_nonneg hμ0 (norm_nonneg _)) (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans hU
  rw [← sq_le_sq₀ (mul_nonneg hμ0 (norm_nonneg _)) (norm_nonneg _), mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [ContinuousLinearMap.blockOp_apply, zero_apply, zero_add, add_zero, WithLp.toLp_fst,
    WithLp.toLp_snd]
  linarith

/-- Smallest nonzero singular value of `blockOp 0 U L 0` when both `L` and `U` are nonzero. -/
theorem smallestNonzeroSingularValue_blockOp_offDiag {L : E₁ →L[ℝ] E₂} {U : E₂ →L[ℝ] E₁}
    (hL : L ≠ 0) (hU : U ≠ 0) :
    (ContinuousLinearMap.blockOp 0 U L 0).smallestNonzeroSingularValue =
      min L.smallestNonzeroSingularValue U.smallestNonzeroSingularValue := by
  set T := ContinuousLinearMap.blockOp 0 U L 0
  have hT_ne : T ≠ 0 := by
    intro h0; apply hL; ext x₁
    simpa [T] using congrArg WithLp.snd (DFunLike.congr_fun h0 (WithLp.toLp 2 (x₁, 0)))
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_eq_sInf hT_ne]
  have hker_eq : (LinearMap.ker T.toLinearMap)ᗮ = identifiableSubspace L U :=
    (identifiableSubspace_eq_ker_orthogonal L U).symm
  obtain ⟨v₁, hv₁_mem, hv₁_norm, hv₁_eq⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hL
  obtain ⟨v₂, hv₂_mem, hv₂_norm, hv₂_eq⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hU
  have hw₁_mem : WithLp.toLp 2 (v₁, 0) ∈ (LinearMap.ker T.toLinearMap)ᗮ := by
    rw [hker_eq, mem_identifiableSubspace_iff, identifiableCriticSubspace_eq_ker_orthogonal,
      identifiablePolicySubspace_eq_ker_orthogonal]
    exact ⟨hv₁_mem, Submodule.zero_mem _⟩
  have hw₁_norm : ‖WithLp.toLp 2 (v₁, (0 : E₂))‖ = 1 := by
    simpa [WithLp.prod_norm_sq_eq_of_L2] using hv₁_norm
  have hw₁_apply : ‖T (WithLp.toLp 2 (v₁, 0))‖ = L.smallestNonzeroSingularValue := by
    have hsq : ‖T (WithLp.toLp 2 (v₁, 0))‖ ^ 2 = ‖L v₁‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [T]
    have h_eq : ‖T (WithLp.toLp 2 (v₁, 0))‖ = ‖L v₁‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact h_eq.trans hv₁_eq
  have hw₂_mem : WithLp.toLp 2 (0, v₂) ∈ (LinearMap.ker T.toLinearMap)ᗮ := by
    rw [hker_eq, mem_identifiableSubspace_iff, identifiableCriticSubspace_eq_ker_orthogonal,
      identifiablePolicySubspace_eq_ker_orthogonal]
    exact ⟨Submodule.zero_mem _, hv₂_mem⟩
  have hw₂_norm : ‖WithLp.toLp 2 ((0 : E₁), v₂)‖ = 1 := by
    simpa [WithLp.prod_norm_sq_eq_of_L2] using hv₂_norm
  have hw₂_apply : ‖T (WithLp.toLp 2 (0, v₂))‖ = U.smallestNonzeroSingularValue := by
    have hsq : ‖T (WithLp.toLp 2 (0, v₂))‖ ^ 2 = ‖U v₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [T]
    have h_eq : ‖T (WithLp.toLp 2 (0, v₂))‖ = ‖U v₂‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact h_eq.trans hv₂_eq
  have hcoerc : ∀ x ∈ (LinearMap.ker T.toLinearMap)ᗮ, ‖x‖ = 1 →
      min L.smallestNonzeroSingularValue U.smallestNonzeroSingularValue ≤ ‖T x‖ := fun x hx hn ↦ by
    rw [hker_eq] at hx
    simpa [T, hn] using blockOp_offDiag_coercive_on_identifiableSubspace L U x hx
  refine le_antisymm
    (le_min (csInf_le ?_ ⟨_, ⟨hw₁_mem, hw₁_norm⟩, hw₁_apply⟩)
      (csInf_le ?_ ⟨_, ⟨hw₂_mem, hw₂_norm⟩, hw₂_apply⟩))
    (le_csInf ⟨_, ⟨_, ⟨hw₁_mem, hw₁_norm⟩, rfl⟩⟩
      (by rintro _ ⟨x, ⟨hx, hn⟩, rfl⟩; exact hcoerc x hx hn))
  all_goals
    exact ⟨min L.smallestNonzeroSingularValue U.smallestNonzeroSingularValue, by
      rintro _ ⟨x, ⟨hx, hn⟩, rfl⟩; exact hcoerc x hx hn⟩

/-- Smallest nonzero singular value of `blockOp 0 U L 0` restricted to `identifiableSubspace L U`
equals `min L.smallestNonzeroSingularValue U.smallestNonzeroSingularValue` when `L ≠ 0` and `U ≠ 0`.
-/
theorem smallestNonzeroSingularValue_blockOp_offDiag_subtypeL {L : E₁ →L[ℝ] E₂} {U : E₂ →L[ℝ] E₁}
    (hL : L ≠ 0) (hU : U ≠ 0) :
    ((ContinuousLinearMap.blockOp 0 U L 0).comp
      (identifiableSubspace L U).subtypeL).smallestNonzeroSingularValue =
      min L.smallestNonzeroSingularValue U.smallestNonzeroSingularValue := by
  rw [identifiableSubspace_eq_ker_orthogonal,
    smallestNonzeroSingularValue_comp_subtypeL_ker_orthogonal,
    smallestNonzeroSingularValue_blockOp_offDiag hL hU]

/-- `blockOp 0 U L 0` is always injective on `identifiableSubspace L U`. -/
theorem injective_blockOp_offDiag_subtypeL (L : E₁ →L[ℝ] E₂) (U : E₂ →L[ℝ] E₁) :
    Function.Injective ((ContinuousLinearMap.blockOp 0 U L 0).comp
      (identifiableSubspace L U).subtypeL) := by
  change Function.Injective ((ContinuousLinearMap.blockOp 0 U L 0).comp
    (identifiableSubspace L U).subtypeL).toLinearMap
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have hmem_ker : (x : WithLp 2 (E₁ × E₂)) ∈
      LinearMap.ker (ContinuousLinearMap.blockOp 0 U L 0).toLinearMap := hx
  have hmem_orth : (x : WithLp 2 (E₁ × E₂)) ∈
      (LinearMap.ker (ContinuousLinearMap.blockOp 0 U L 0).toLinearMap)ᗮ := by
    rw [← identifiableSubspace_eq_ker_orthogonal]; exact x.2
  have hzero : ⟪(x : WithLp 2 (E₁ × E₂)), (x : WithLp 2 (E₁ × E₂))⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hmem_orth _ hmem_ker
  exact (Submodule.mem_bot ℝ).2 (Subtype.ext (inner_self_eq_zero.mp hzero))

omit [FiniteDimensional ℝ E₂] in
/-- A positive-definite linear operator on a finite-dimensional real inner product space is
bijective and preserves the rank of any precomposed operator `J`. -/
theorem finrank_range_comp_eq_of_posDef {M : E₁ →L[ℝ] E₁}
    (hM_pd : ∀ x : E₁, x ≠ 0 → 0 < ⟪x, M x⟫_ℝ) (J : E₂ →L[ℝ] E₁) :
    Function.Bijective M ∧
      Module.finrank ℝ (LinearMap.range (M.comp J).toLinearMap) =
        Module.finrank ℝ (LinearMap.range J.toLinearMap) := by
  have hM_inj : Function.Injective M.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    by_contra hx0
    have hpos := hM_pd x hx0
    have hMx : M x = 0 := LinearMap.mem_ker.mp hx
    rw [hMx, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hM_bij : Function.Bijective M.toLinearMap :=
    ⟨hM_inj, LinearMap.injective_iff_surjective.mp hM_inj⟩
  refine ⟨hM_bij, ?_⟩
  let e : E₁ ≃ₗ[ℝ] E₁ := LinearEquiv.ofBijective M.toLinearMap hM_bij
  have hcomp : (M.comp J).toLinearMap = e.toLinearMap ∘ₗ J.toLinearMap := rfl
  rw [hcomp, LinearMap.range_comp]
  exact e.finrank_map_eq _

end SubspaceGeometry

section ProductCalculus

/-- Fréchet derivative of a shifted product map `(w, ψ) ↦ H (w + wStar, ψ + ψStar)`. -/
theorem hasFDerivAt_H_shift {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E₁ × E₂ → F} {w₀ wStar : E₁} {ψ₀ ψStar : E₂}
    (hH : DifferentiableAt ℝ H (w₀ + wStar, ψ₀ + ψStar)) :
    HasFDerivAt (fun θ : WithLp 2 (E₁ × E₂) ↦ H (θ.fst + wStar, θ.snd + ψStar))
      (((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)).comp
        (WithLp.fstL 2 ℝ E₁ E₂) +
      ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)).comp
        (WithLp.sndL 2 ℝ E₁ E₂))
      (WithLp.toLp 2 (w₀, ψ₀)) := by
  have hshift : HasFDerivAt
      (fun θ : WithLp 2 (E₁ × E₂) ↦
        WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ θ + (wStar, ψStar))
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap
      (WithLp.toLp 2 (w₀, ψ₀)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap.hasFDerivAt.add_const _
  have hcomp := hH.hasFDerivAt.comp (WithLp.toLp 2 (w₀, ψ₀)) hshift
  have hderiv : (fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap =
      ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)).comp
        (WithLp.fstL 2 ℝ E₁ E₂) +
      ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)).comp
        (WithLp.sndL 2 ℝ E₁ E₂) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_apply, add_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      ← map_add]
    congr 1; ext <;> simp
  rw [hderiv] at hcomp
  exact hcomp


end ProductCalculus

end Papers.arxiv_2605_09968
