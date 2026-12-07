module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2602_20103.SpectralBase

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Standard-Form SDP, ADMM Iterations, Optimal Sets, and Strict-Complementarity Alignment

This module formalizes the standard-form SDP, orthogonal constraint projections, KKT conditions,
strict complementarity, optimal set characterizations, three-step and one-step ADMM iterations and
their equivalence, KKT residuals, orthogonal congruence transformations, and reduction to the
aligned $4 \times 4$ strict-complementarity block partition.

## Main declarations

- `StandardSdp`, `StandardSdp.ofFamily`, `StandardSdp.projA`, `StandardSdp.projAPerp`,
  `StandardSdp.AAstarEquiv`.
- `StandardSdp.IsKktPoint`, `StandardSdp.primalOptSet`, `StandardSdp.dualOptSet`,
  `StandardSdp.diffOptSet`, `StandardSdp.IsStrictlyComplementary`,
  `StandardSdp.HasStrictComplementarity`.
- `StandardSdp.primalOptSet_eq_of_kkt`, `StandardSdp.dualOptSet_eq_of_kkt`,
  `StandardSdp.diffOptSet_recover_primal_dual`, `StandardSdp.admmResidual`,
  `StandardSdp.admmOneStep`, `StandardSdp.admmThreeStep`,
  `StandardSdp.admmThreeStep_eq_admmOneStep`.
- `StandardSdp.primalInfeas`, `StandardSdp.dualInfeas`, `StandardSdp.relGap`,
  `StandardSdp.maxKktResidual`, `StandardSdp.conjOrth`, `StandardSdp.IsAlignedDiag`,
  `StandardSdp.exists_orth_isAlignedDiag`.

## Source correspondence

Formalizes Section 1 and Section 4.1 of Kang & Yang (`arXiv:2602.20103v3`): `eq:intro:sdp`,
`eq:intro:admm-three-step`, `eq:intro:kkt`, `eq:intro:one-step-admm`, `eq:intro:kkt-residual`,
`ass:soa:sc`, `prop:soa:optimal-sets`, `eq:soa:optimal-sets`, `eq:soa:mat-four-partition`, and
`eq:soa:residual`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_20103

open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

/-! ### 1. Standard-form SDP and orthogonal constraint projections -/

/-- Standard-form SDP with linear map $\mathcal{A} : \mathbb{S}^n \to \mathbb{R}^m$, RHS
$b \in \mathbb{R}^m$, and symmetric cost $C \in \mathbb{S}^n$. -/
@[ext]
structure StandardSdp (n m : Type*) [Fintype n] [Fintype m] where
  /-- Linear constraint operator $\mathcal{A} : \mathbb{S}^n \to \mathbb{R}^m$. -/
  A : SymmFrobenius n →ₗ[ℝ] EuclideanSpace ℝ m
  /-- Right-hand side constraint vector $b \in \mathbb{R}^m$. -/
  b : EuclideanSpace ℝ m
  /-- Symmetric objective cost matrix $C \in \mathbb{S}^n$. -/
  C : SymmFrobenius n

section Projections
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Construct a `StandardSdp` from constraint matrices `As : m → SymmFrobenius n` via
`(A X)_i = ⟪As i, X⟫`. -/
noncomputable def StandardSdp.ofFamily (As : m → SymmFrobenius n) (b : EuclideanSpace ℝ m)
    (C : SymmFrobenius n) : StandardSdp n m where
  A := ⟨⟨fun X ↦ WithLp.toLp 2 fun i ↦ inner ℝ (As i) X,
    fun X Y ↦ by ext i; simp [inner_add_right]⟩, fun r X ↦ by ext i; simp [inner_smul_right]⟩
  b := b
  C := C
lemma StandardSdp.ofFamily_def (As : m → SymmFrobenius n) (b : EuclideanSpace ℝ m)
    (C : SymmFrobenius n) : StandardSdp.ofFamily As b C =
      ⟨⟨⟨fun X ↦ WithLp.toLp 2 fun i ↦ inner ℝ (As i) X,
        fun X Y ↦ by ext i; simp [inner_add_right]⟩,
        fun r X ↦ by ext i; simp [inner_smul_right]⟩, b, C⟩ := by rfl
@[simp] lemma StandardSdp.ofFamily_A_apply (As : m → SymmFrobenius n) (b : EuclideanSpace ℝ m)
    (C X : SymmFrobenius n) (i : m) :
    ((StandardSdp.ofFamily As b C).A X).ofLp i = inner ℝ (As i) X := by rfl
@[simp] lemma StandardSdp.ofFamily_b (As : m → SymmFrobenius n) (b : EuclideanSpace ℝ m)
    (C : SymmFrobenius n) : (StandardSdp.ofFamily As b C).b = b := by rfl
@[simp] lemma StandardSdp.ofFamily_C (As : m → SymmFrobenius n) (b : EuclideanSpace ℝ m)
    (C : SymmFrobenius n) : (StandardSdp.ofFamily As b C).C = C := by rfl
/-- Adjoint of `StandardSdp.ofFamily`: `y ↦ ∑ i, y_i • A_i`. -/
theorem StandardSdp.ofFamily_adjoint (As : m → SymmFrobenius n) (b : EuclideanSpace ℝ m)
    (C : SymmFrobenius n) (y : EuclideanSpace ℝ m) :
    (StandardSdp.ofFamily As b C).A.adjoint y = ∑ i : m, y.ofLp i • As i := by
  refine ext_inner_right ℝ fun X ↦ ?_
  rw [LinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ofFamily_A_apply, RCLike.inner_apply, conj_trivial, inner_smul_left, mul_comm]

/-- Orthogonal projection $\mathcal{P}_{\mathcal{A}}$ onto `LinearMap.range P.A.adjoint`. -/
noncomputable def StandardSdp.projA (P : StandardSdp n m) :
    SymmFrobenius n →L[ℝ] SymmFrobenius n :=
  Submodule.starProjection (LinearMap.range P.A.adjoint)
lemma StandardSdp.projA_def (P : StandardSdp n m) :
    P.projA = Submodule.starProjection (LinearMap.range P.A.adjoint) := by rfl
/-- Complementary orthogonal projection $\mathcal{P}_{\mathcal{A}^\perp} = I -
\mathcal{P}_{\mathcal{A}}$ onto `(LinearMap.range P.A.adjoint)ᗮ`. -/
noncomputable def StandardSdp.projAPerp (P : StandardSdp n m) :
    SymmFrobenius n →L[ℝ] SymmFrobenius n :=
  ContinuousLinearMap.id ℝ (SymmFrobenius n) - P.projA
lemma StandardSdp.projAPerp_def (P : StandardSdp n m) :
    P.projAPerp = ContinuousLinearMap.id ℝ (SymmFrobenius n) - P.projA := by rfl
lemma StandardSdp.projAPerp_apply (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.projAPerp X = X - P.projA X := by rfl
/-- `P.projAPerp` equals `Submodule.starProjection (LinearMap.range P.A.adjoint)ᗮ`. -/
theorem StandardSdp.projAPerp_eq_starProjection_orthogonal (P : StandardSdp n m) :
    P.projAPerp = Submodule.starProjection (LinearMap.range P.A.adjoint)ᗮ :=
  (Submodule.starProjection_orthogonal (LinearMap.range P.A.adjoint)).symm
private lemma mem_orthogonal_range_adjoint_iff (P : StandardSdp n m) {X : SymmFrobenius n} :
    X ∈ (LinearMap.range P.A.adjoint)ᗮ ↔ P.A X = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ ext_inner_left ℝ fun y ↦ ?_, fun hX _ ⟨y, hy⟩ ↦ ?_⟩
  · rw [inner_zero_right, ← LinearMap.adjoint_inner_left]
    exact h (P.A.adjoint y) (LinearMap.mem_range_self P.A.adjoint y)
  · rw [← hy, LinearMap.adjoint_inner_left, hX, inner_zero_right]
/-- `P.projA X` belongs to `LinearMap.range P.A.adjoint`. -/
theorem StandardSdp.projA_mem_range_adjoint (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.projA X ∈ LinearMap.range P.A.adjoint := Submodule.starProjection_apply_mem _ X
/-- Elements of `LinearMap.range P.A.adjoint` are fixed by `P.projA`. -/
theorem StandardSdp.projA_eq_self_of_mem_range_adjoint (P : StandardSdp n m) {X : SymmFrobenius n}
    (hX : X ∈ LinearMap.range P.A.adjoint) : P.projA X = X :=
  Submodule.starProjection_eq_self_iff.mpr hX
@[simp] theorem StandardSdp.projA_adjoint (P : StandardSdp n m) (y : EuclideanSpace ℝ m) :
    P.projA (P.A.adjoint y) = P.A.adjoint y :=
  P.projA_eq_self_of_mem_range_adjoint (LinearMap.mem_range_self P.A.adjoint y)
@[simp] theorem StandardSdp.projAPerp_adjoint (P : StandardSdp n m) (y : EuclideanSpace ℝ m) :
    P.projAPerp (P.A.adjoint y) = 0 := by rw [projAPerp_apply, projA_adjoint, sub_self]
@[simp] theorem StandardSdp.projA_add_projAPerp (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.projA X + P.projAPerp X = X := by rw [projAPerp_apply, add_sub_cancel]
@[simp] theorem StandardSdp.projA_idem (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.projA (P.projA X) = P.projA X :=
  P.projA_eq_self_of_mem_range_adjoint (P.projA_mem_range_adjoint X)
@[simp] theorem StandardSdp.projAPerp_idem (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.projAPerp (P.projAPerp X) = P.projAPerp X := by
  simp only [projAPerp_apply, map_sub, projA_idem, sub_self, sub_zero]
@[simp] theorem StandardSdp.projA_projAPerp (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.projA (P.projAPerp X) = 0 := by rw [projAPerp_apply, map_sub, projA_idem, sub_self]
@[simp] theorem StandardSdp.projAPerp_projA (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.projAPerp (P.projA X) = 0 := by rw [projAPerp_apply, projA_idem, sub_self]
/-- `P.projA X = 0` iff `P.A X = 0`. -/
theorem StandardSdp.projA_eq_zero_iff (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.projA X = 0 ↔ P.A X = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff (K := LinearMap.range P.A.adjoint)).trans
    (mem_orthogonal_range_adjoint_iff P)
/-- `P.projAPerp S = 0` iff `S` lies in `LinearMap.range P.A.adjoint`. -/
theorem StandardSdp.projAPerp_eq_zero_iff (P : StandardSdp n m) (S : SymmFrobenius n) :
    P.projAPerp S = 0 ↔ ∃ y, P.A.adjoint y = S := by
  rw [projAPerp_apply, sub_eq_zero, eq_comm, projA_def, Submodule.starProjection_eq_self_iff]; rfl
@[simp] theorem StandardSdp.A_projAPerp (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.A (P.projAPerp X) = 0 := (P.projA_eq_zero_iff (P.projAPerp X)).mp (P.projA_projAPerp X)
@[simp] theorem StandardSdp.A_projA (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.A (P.projA X) = P.A X := by
  have h := P.A_projAPerp X; rw [projAPerp_apply, map_sub, sub_eq_zero] at h; exact h.symm
/-- `P.projA` is self-adjoint. -/
theorem StandardSdp.isSelfAdjoint_projA (P : StandardSdp n m) : IsSelfAdjoint P.projA :=
  isSelfAdjoint_starProjection (LinearMap.range P.A.adjoint)
/-- `P.projAPerp` is self-adjoint. -/
theorem StandardSdp.isSelfAdjoint_projAPerp (P : StandardSdp n m) : IsSelfAdjoint P.projAPerp := by
  rw [projAPerp_eq_starProjection_orthogonal]; exact isSelfAdjoint_starProjection _
/-- Symmetry of `P.projA` in the Frobenius inner product. -/
theorem StandardSdp.inner_projA_left (P : StandardSdp n m) (X Y : SymmFrobenius n) :
    inner ℝ (P.projA X) Y = inner ℝ X (P.projA Y) :=
  Submodule.starProjection_isSymmetric (K := LinearMap.range P.A.adjoint) X Y
/-- Symmetry of `P.projAPerp` in the Frobenius inner product. -/
theorem StandardSdp.inner_projAPerp_left (P : StandardSdp n m) (X Y : SymmFrobenius n) :
    inner ℝ (P.projAPerp X) Y = inner ℝ X (P.projAPerp Y) := by
  rw [projAPerp_eq_starProjection_orthogonal]
  exact Submodule.starProjection_isSymmetric (K := (LinearMap.range P.A.adjoint)ᗮ) X Y
@[simp] theorem StandardSdp.inner_projA_projAPerp (P : StandardSdp n m) (X Y : SymmFrobenius n) :
    inner ℝ (P.projA X) (P.projAPerp Y) = 0 := by
  rw [P.inner_projA_left, P.projA_projAPerp, inner_zero_right]
@[simp] theorem StandardSdp.inner_projAPerp_projA (P : StandardSdp n m) (X Y : SymmFrobenius n) :
    inner ℝ (P.projAPerp X) (P.projA Y) = 0 := by rw [real_inner_comm, P.inner_projA_projAPerp]
/-- Orthogonal inner-product splitting along `P.projA` and `P.projAPerp`. -/
theorem StandardSdp.inner_eq_projA_add_projAPerp (P : StandardSdp n m) (X Y : SymmFrobenius n) :
    inner ℝ X Y = inner ℝ (P.projA X) (P.projA Y) + inner ℝ (P.projAPerp X) (P.projAPerp Y) := by
  conv_lhs => rw [← P.projA_add_projAPerp X, ← P.projA_add_projAPerp Y]
  rw [inner_add_left, inner_add_right, inner_add_right, P.inner_projA_projAPerp,
    P.inner_projAPerp_projA, add_zero, zero_add]
/-- Pythagorean decomposition `‖X‖² = ‖P.projA X‖² + ‖P.projAPerp X‖²`. -/
theorem StandardSdp.norm_sq_eq_projA_add_projAPerp (P : StandardSdp n m) (X : SymmFrobenius n) :
    ‖X‖ ^ 2 = ‖P.projA X‖ ^ 2 + ‖P.projAPerp X‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]; exact P.inner_eq_projA_add_projAPerp X X
/-- Surjectivity of `P.A` implies injectivity of `P.A.adjoint`. -/
theorem StandardSdp.adjoint_injective_of_surjective (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) : Function.Injective P.A.adjoint := by
  rw [injective_iff_map_eq_zero]; intro y hy
  refine ext_inner_right ℝ fun z ↦ ?_
  obtain ⟨X, rfl⟩ := hsurj z
  rw [inner_zero_left, ← LinearMap.adjoint_inner_left, hy, inner_zero_left]
/-- Surjectivity of `P.A` is equivalent to injectivity of `P.A.adjoint`. -/
theorem StandardSdp.surjective_A_iff_adjoint_injective (P : StandardSdp n m) :
    Function.Surjective P.A ↔ Function.Injective P.A.adjoint := by
  refine ⟨P.adjoint_injective_of_surjective, fun hinj z ↦ ?_⟩
  have hbi : Function.Bijective (P.A.comp P.A.adjoint) := by
    have hinj' : Function.Injective (P.A.comp P.A.adjoint) := by
      rw [injective_iff_map_eq_zero]; intro y hy
      have h0 : inner ℝ (P.A.adjoint y) (P.A.adjoint y) = 0 := by
        rw [LinearMap.adjoint_inner_left, show P.A (P.A.adjoint y) = 0 from hy, inner_zero_right]
      exact hinj (by rw [map_zero]; exact inner_self_eq_zero.mp h0)
    exact ⟨hinj', LinearMap.injective_iff_surjective.mp hinj'⟩
  obtain ⟨y, hy⟩ := hbi.2 z
  exact ⟨P.A.adjoint y, hy⟩
/-- Under surjectivity of `P.A`, $\mathcal{A}\mathcal{A}^*$ is a linear automorphism of
`EuclideanSpace ℝ m`. -/
noncomputable def StandardSdp.AAstarEquiv (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) : EuclideanSpace ℝ m ≃ₗ[ℝ] EuclideanSpace ℝ m :=
  LinearEquiv.ofBijective (P.A.comp P.A.adjoint) <| by
    have hinj : Function.Injective (P.A.comp P.A.adjoint) := by
      rw [injective_iff_map_eq_zero]; intro y hy
      have h0 : inner ℝ (P.A.adjoint y) (P.A.adjoint y) = 0 := by
        rw [LinearMap.adjoint_inner_left, show P.A (P.A.adjoint y) = 0 from hy, inner_zero_right]
      exact P.adjoint_injective_of_surjective hsurj (by
        rw [map_zero]; exact inner_self_eq_zero.mp h0)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
lemma StandardSdp.AAstarEquiv_def (P : StandardSdp n m) (hsurj : Function.Surjective P.A) :
    (P.AAstarEquiv hsurj).toLinearMap = P.A.comp P.A.adjoint := by rfl
@[simp] lemma StandardSdp.AAstarEquiv_apply (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) (y : EuclideanSpace ℝ m) :
    P.AAstarEquiv hsurj y = P.A (P.A.adjoint y) := by rfl
@[simp] theorem StandardSdp.A_adjoint_AAstarEquiv_symm (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) (z : EuclideanSpace ℝ m) :
    P.A (P.A.adjoint ((P.AAstarEquiv hsurj).symm z)) = z := (P.AAstarEquiv hsurj).apply_symm_apply z
/-- Explicit formula $\mathcal{P}_{\mathcal{A}} X = \mathcal{A}^*(\mathcal{A}\mathcal{A}^*)^{-1}
\mathcal{A} X$ when `P.A` is surjective. -/
theorem StandardSdp.projA_eq_adjoint_AAstarEquiv_symm (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) (X : SymmFrobenius n) :
    P.projA X = P.A.adjoint ((P.AAstarEquiv hsurj).symm (P.A X)) := by
  let u := P.A.adjoint ((P.AAstarEquiv hsurj).symm (P.A X))
  have hsub : P.projA (X - u) = 0 := (P.projA_eq_zero_iff (X - u)).mpr <| by
    rw [map_sub, P.A_adjoint_AAstarEquiv_symm hsurj, sub_self]
  rw [map_sub, sub_eq_zero] at hsub; exact hsub.trans (P.projA_adjoint _)

end Projections

/-! ### 2. KKT conditions, optimal solution sets, and strict complementarity -/

section KktAndStrictComplementarity
variable {n m : Type*} [Fintype n] [Fintype m]

/-- KKT optimality conditions for `(X, y, S)` in `P`. -/
def StandardSdp.IsKktPoint (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) (S : SymmFrobenius n) : Prop :=
  P.A X = P.b ∧ P.A.adjoint y + S = P.C ∧ inner ℝ X S = 0 ∧
    X ∈ ProperCone.psdCone n ∧ S ∈ ProperCone.psdCone n
lemma StandardSdp.isKktPoint_def (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) (S : SymmFrobenius n) :
    P.IsKktPoint X y S = (P.A X = P.b ∧ P.A.adjoint y + S = P.C ∧ inner ℝ X S = 0 ∧
      X ∈ ProperCone.psdCone n ∧ S ∈ ProperCone.psdCone n) := by rfl
lemma StandardSdp.isKktPoint_iff (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) (S : SymmFrobenius n) :
    P.IsKktPoint X y S ↔ P.A X = P.b ∧ P.A.adjoint y + S = P.C ∧ inner ℝ X S = 0 ∧
      X ∈ ProperCone.psdCone n ∧ S ∈ ProperCone.psdCone n := by rfl
/-- Primal optimal solution set $\mathcal{X}_\star$. -/
def StandardSdp.primalOptSet (P : StandardSdp n m) : Set (SymmFrobenius n) :=
  {X | ∃ y S, P.IsKktPoint X y S}
lemma StandardSdp.primalOptSet_def (P : StandardSdp n m) :
    P.primalOptSet = {X | ∃ y S, P.IsKktPoint X y S} := by rfl
lemma StandardSdp.mem_primalOptSet_iff (P : StandardSdp n m) (X : SymmFrobenius n) :
    X ∈ P.primalOptSet ↔ ∃ y S, P.IsKktPoint X y S := by rfl
/-- Dual optimal slack solution set $\mathcal{S}_\star$. -/
def StandardSdp.dualOptSet (P : StandardSdp n m) : Set (SymmFrobenius n) :=
  {S | ∃ X y, P.IsKktPoint X y S}
lemma StandardSdp.dualOptSet_def (P : StandardSdp n m) :
    P.dualOptSet = {S | ∃ X y, P.IsKktPoint X y S} := by rfl
lemma StandardSdp.mem_dualOptSet_iff (P : StandardSdp n m) (S : SymmFrobenius n) :
    S ∈ P.dualOptSet ↔ ∃ X y, P.IsKktPoint X y S := by rfl
/-- Difference optimal set $\mathcal{Z}_\star = \mathcal{X}_\star - \sigma \mathcal{S}_\star$. -/
def StandardSdp.diffOptSet (P : StandardSdp n m) (σ : ℝ) : Set (SymmFrobenius n) :=
  {Z | ∃ X ∈ P.primalOptSet, ∃ S ∈ P.dualOptSet, Z = X - σ • S}
lemma StandardSdp.diffOptSet_def (P : StandardSdp n m) (σ : ℝ) :
    P.diffOptSet σ = {Z | ∃ X ∈ P.primalOptSet, ∃ S ∈ P.dualOptSet, Z = X - σ • S} := by rfl
lemma StandardSdp.mem_diffOptSet_iff (P : StandardSdp n m) (σ : ℝ) (Z : SymmFrobenius n) :
    Z ∈ P.diffOptSet σ ↔ ∃ X ∈ P.primalOptSet, ∃ S ∈ P.dualOptSet, Z = X - σ • S := by rfl
/-- A KKT triple `(X, y, S)` satisfies strict complementarity when `X + S` is positive definite. -/
def StandardSdp.IsStrictlyComplementary (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) (S : SymmFrobenius n) : Prop :=
  P.IsKktPoint X y S ∧ (X.toMatrix + S.toMatrix).PosDef
lemma StandardSdp.isStrictlyComplementary_def (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) (S : SymmFrobenius n) :
    P.IsStrictlyComplementary X y S = (P.IsKktPoint X y S ∧ (X.toMatrix + S.toMatrix).PosDef) := by
  rfl
lemma StandardSdp.isStrictlyComplementary_iff (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) (S : SymmFrobenius n) :
    P.IsStrictlyComplementary X y S ↔ P.IsKktPoint X y S ∧ (X.toMatrix + S.toMatrix).PosDef := by
  rfl
/-- Standing strict-complementarity assumption: `P.A` is surjective and there exists a strictly
complementary KKT triple. -/
def StandardSdp.HasStrictComplementarity (P : StandardSdp n m) : Prop :=
  Function.Surjective P.A ∧ ∃ X y S, P.IsStrictlyComplementary X y S
lemma StandardSdp.hasStrictComplementarity_def (P : StandardSdp n m) :
    P.HasStrictComplementarity =
      (Function.Surjective P.A ∧ ∃ X y S, P.IsStrictlyComplementary X y S) := by rfl
lemma StandardSdp.hasStrictComplementarity_iff (P : StandardSdp n m) :
    P.HasStrictComplementarity ↔
      Function.Surjective P.A ∧ ∃ X y S, P.IsStrictlyComplementary X y S := by rfl

private lemma eq_zero_of_dotProduct_self_eq_zero {v : n → ℝ} (hv : v ⬝ᵥ v = 0) : v = 0 := by
  have hsum : ∑ i : n, v i ^ 2 = 0 := by simpa only [dotProduct, sq] using hv
  ext i; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i
    (Finset.mem_univ i))
private lemma dotProduct_mulVec_symm (X : SymmFrobenius n) (u v : n → ℝ) :
    (X.toMatrix *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (X.toMatrix *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, X.transpose_toMatrix,
    dotProduct_comm]
private lemma mulVec_add_eq_zero_iff_of_compl {X S : SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) (hS : S ∈ ProperCone.psdCone n) (v : n → ℝ) :
    (X.toMatrix + S.toMatrix) *ᵥ v = 0 ↔ X.toMatrix *ᵥ v = 0 ∧ S.toMatrix *ᵥ v = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [Matrix.add_mulVec, h1, h2, add_zero]⟩
  have h0 : v ⬝ᵥ (X.toMatrix *ᵥ v) + v ⬝ᵥ (S.toMatrix *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, h, dotProduct_zero]
  have h1 : 0 ≤ v ⬝ᵥ (X.toMatrix *ᵥ v) := by
    simpa only [star_trivial] using (ProperCone.mem_psdCone_iff.mp hX).dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ v ⬝ᵥ (S.toMatrix *ᵥ v) := by
    simpa only [star_trivial] using (ProperCone.mem_psdCone_iff.mp hS).dotProduct_mulVec_nonneg v
  exact ⟨(ProperCone.mem_psdCone_iff.mp hX).dotProduct_mulVec_zero_iff.mp
      (by simpa only [star_trivial] using le_antisymm (by linarith) h1),
    (ProperCone.mem_psdCone_iff.mp hS).dotProduct_mulVec_zero_iff.mp
      (by simpa only [star_trivial] using le_antisymm (by linarith) h2)⟩
private lemma mulVec_sub_smul_eq_zero_iff_of_compl {X S : SymmFrobenius n} {σ : ℝ} (hσ : 0 < σ)
    (hX : X ∈ ProperCone.psdCone n) (hS : S ∈ ProperCone.psdCone n) (hXS : inner ℝ X S = 0)
    (v : n → ℝ) :
    (X - σ • S).toMatrix *ᵥ v = 0 ↔ X.toMatrix *ᵥ v = 0 ∧ S.toMatrix *ᵥ v = 0 := by
  have hmul : X.toMatrix * S.toMatrix = 0 :=
    (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hS).mp hXS
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    rw [map_sub, map_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, h1, h2, smul_zero, sub_self]⟩
  rw [map_sub, map_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at h
  have hXv : X.toMatrix *ᵥ v = 0 := eq_zero_of_dotProduct_self_eq_zero <| by
    rw [dotProduct_mulVec_symm, h, Matrix.mulVec_smul, dotProduct_smul, Matrix.mulVec_mulVec,
      hmul, Matrix.zero_mulVec, dotProduct_zero, smul_zero]
  rw [hXv] at h; exact ⟨hXv, (smul_eq_zero.mp h.symm).resolve_left hσ.ne'⟩

/-- For any KKT triple `(X, y, S)`, `(X + S).PosDef ↔ X.rank + S.rank = Fintype.card n`. -/
theorem StandardSdp.posDef_add_iff_rank_add_rank_eq (P : StandardSdp n m)
    {X S : SymmFrobenius n} {y : EuclideanSpace ℝ m} (hKkt : P.IsKktPoint X y S) :
    (X.toMatrix + S.toMatrix).PosDef ↔ X.toMatrix.rank + S.toMatrix.rank = Fintype.card n := by
  classical
  obtain ⟨_, _, hXS, hX, hS⟩ := (P.isKktPoint_iff X y S).mp hKkt
  have hmul : X.toMatrix * S.toMatrix = 0 :=
    (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hS).mp hXS
  rw [((ProperCone.mem_psdCone_iff.mp hX).add
    (ProperCone.mem_psdCone_iff.mp hS)).posDef_iff_mulVec_injective]
  refine ⟨fun hinj ↦ le_antisymm (Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul) ?_,
    fun hrank ↦ ?_⟩
  · have hlin : Function.Injective (X.toMatrix + S.toMatrix).mulVecLin := hinj
    have hsurj : Function.Surjective (X.toMatrix + S.toMatrix).mulVecLin :=
      LinearMap.injective_iff_surjective.mp hlin
    have hcard : (X.toMatrix + S.toMatrix).rank = Fintype.card n := by
      rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi]
    have hle : LinearMap.range (X.toMatrix + S.toMatrix).mulVecLin ≤
        LinearMap.range X.toMatrix.mulVecLin ⊔ LinearMap.range S.toMatrix.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_add, LinearMap.add_apply]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self X.toMatrix.mulVecLin v)
        (LinearMap.mem_range_self S.toMatrix.mulVecLin v)
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range X.toMatrix.mulVecLin) (LinearMap.range S.toMatrix.mulVecLin)
    have hmono := Submodule.finrank_mono hle
    change (X.toMatrix + S.toMatrix).rank ≤ _ at hmono
    change _ = X.toMatrix.rank + S.toMatrix.rank at hfin
    linarith
  · have hdisj : LinearMap.range X.toMatrix.mulVecLin ⊓
        LinearMap.range S.toMatrix.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      exact eq_zero_of_dotProduct_self_eq_zero <| by
        have hb' : S.toMatrix *ᵥ b = X.toMatrix *ᵥ a := hb
        calc (X.toMatrix *ᵥ a) ⬝ᵥ (X.toMatrix *ᵥ a)
          _ = (X.toMatrix *ᵥ a) ⬝ᵥ (S.toMatrix *ᵥ b) := by rw [hb']
          _ = a ⬝ᵥ ((X.toMatrix * S.toMatrix) *ᵥ b) := by
              rw [dotProduct_mulVec_symm, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hmul, Matrix.zero_mulVec, dotProduct_zero]
    have hsup : LinearMap.range X.toMatrix.mulVecLin ⊔
        LinearMap.range S.toMatrix.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range X.toMatrix.mulVecLin) (LinearMap.range S.toMatrix.mulVecLin)
      rw [hdisj, finrank_bot, add_zero] at h
      simpa [Matrix.rank, Module.finrank_pi] using h.trans hrank
    change Function.Injective (X.toMatrix + S.toMatrix).mulVecLin
    rw [injective_iff_map_eq_zero]; intro v hv
    obtain ⟨hXv, hSv⟩ := (mulVec_add_eq_zero_iff_of_compl hX hS v).mp hv
    have hvmem : v ∈ LinearMap.range X.toMatrix.mulVecLin ⊔
        LinearMap.range S.toMatrix.mulVecLin := by rw [hsup]; trivial
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hvmem
    exact eq_zero_of_dotProduct_self_eq_zero <| by
      change (X.toMatrix *ᵥ a + S.toMatrix *ᵥ b) ⬝ᵥ (X.toMatrix *ᵥ a + S.toMatrix *ᵥ b) = 0
      rw [add_dotProduct, dotProduct_mulVec_symm X, dotProduct_mulVec_symm S]
      change a ⬝ᵥ (X.toMatrix *ᵥ (X.toMatrix.mulVecLin a + S.toMatrix.mulVecLin b)) +
        b ⬝ᵥ (S.toMatrix *ᵥ (X.toMatrix.mulVecLin a + S.toMatrix.mulVecLin b)) = 0
      rw [hXv, hSv, dotProduct_zero, dotProduct_zero, add_zero]

/-- For any KKT triple `(X, y, S)` and `0 < σ`, `(X + S).PosDef ↔ (X - σ • S).det ≠ 0`. -/
theorem StandardSdp.posDef_add_iff_det_sub_smul_ne_zero [DecidableEq n] (P : StandardSdp n m)
    {X S : SymmFrobenius n} {y : EuclideanSpace ℝ m} {σ : ℝ}
    (hKkt : P.IsKktPoint X y S) (hσ : 0 < σ) :
    (X.toMatrix + S.toMatrix).PosDef ↔ (X - σ • S).toMatrix.det ≠ 0 := by
  obtain ⟨_, _, hXS, hX, hS⟩ := (P.isKktPoint_iff X y S).mp hKkt
  rw [((ProperCone.mem_psdCone_iff.mp hX).add
    (ProperCone.mem_psdCone_iff.mp hS)).posDef_iff_mulVec_injective,
    ← not_iff_not, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  change (¬ Function.Injective (X.toMatrix + S.toMatrix).mulVecLin) ↔ _
  rw [injective_iff_map_eq_zero]; push Not
  exact ⟨fun ⟨v, hv, hne⟩ ↦ ⟨v, hne, (mulVec_sub_smul_eq_zero_iff_of_compl hσ hX hS hXS v).mpr
      ((mulVec_add_eq_zero_iff_of_compl hX hS v).mp hv)⟩,
    fun ⟨v, hne, hv⟩ ↦ ⟨v, (mulVec_add_eq_zero_iff_of_compl hX hS v).mpr
      ((mulVec_sub_smul_eq_zero_iff_of_compl hσ hX hS hXS v).mp hv), hne⟩⟩

end KktAndStrictComplementarity

/-! ### 3. Optimal set characterizations (Proposition 1) and geometric properties -/

section OptimalSets
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Every primal optimal matrix belongs to the PSD cone. -/
theorem StandardSdp.mem_psdCone_of_mem_primalOptSet (P : StandardSdp n m) {X : SymmFrobenius n}
    (hX : X ∈ P.primalOptSet) : X ∈ ProperCone.psdCone n := by
  obtain ⟨_, _, _, _, _, hXp, _⟩ := (P.mem_primalOptSet_iff X).mp hX; exact hXp

/-- Every dual optimal slack belongs to the PSD cone. -/
theorem StandardSdp.mem_psdCone_of_mem_dualOptSet (P : StandardSdp n m) {S : SymmFrobenius n}
    (hS : S ∈ P.dualOptSet) : S ∈ ProperCone.psdCone n := by
  obtain ⟨_, _, _, _, _, _, hSp⟩ := (P.mem_dualOptSet_iff S).mp hS; exact hSp

/-- Every primal optimal matrix is Frobenius-orthogonal to every dual optimal slack. -/
theorem StandardSdp.inner_eq_zero_of_mem_optSet (P : StandardSdp n m) {X S : SymmFrobenius n}
    (hX : X ∈ P.primalOptSet) (hS : S ∈ P.dualOptSet) : inner ℝ X S = 0 := by
  obtain ⟨y₁, S₁, hA₁, hD₁, hXS₁, hXp, hS₁p⟩ := (P.mem_primalOptSet_iff X).mp hX
  obtain ⟨X₂, y₂, hA₂, hD₂, hX₂S, hX₂p, hSp⟩ := (P.mem_dualOptSet_iff S).mp hS
  have hpA : P.projA (X - X₂) = 0 :=
    (P.projA_eq_zero_iff _).mpr (by rw [map_sub, hA₁, hA₂, sub_self])
  have hpP : P.projAPerp (S₁ - S) = 0 := (P.projAPerp_eq_zero_iff _).mpr
    ⟨y₂ - y₁, by rw [map_sub, eq_sub_of_add_eq' hD₁, eq_sub_of_add_eq' hD₂]; abel⟩
  have horth : inner ℝ (X - X₂) (S₁ - S) = 0 := by
    rw [P.inner_eq_projA_add_projAPerp, hpA, hpP, inner_zero_left, inner_zero_right, add_zero]
  have hexp : inner ℝ (X - X₂) (S₁ - S) = -(inner ℝ X S + inner ℝ X₂ S₁) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hXS₁, hX₂S]; ring
  linarith [ProperCone.inner_nonneg_of_mem_psdCone hXp hSp,
    ProperCone.inner_nonneg_of_mem_psdCone hX₂p hS₁p]

/-- Any pair `(X, S) ∈ P.primalOptSet × P.dualOptSet` extends to a KKT triple `(X, y, S)`. -/
theorem StandardSdp.isKktPoint_of_mem_optSet (P : StandardSdp n m) {X S : SymmFrobenius n}
    (hX : X ∈ P.primalOptSet) (hS : S ∈ P.dualOptSet) : ∃ y, P.IsKktPoint X y S := by
  have horth := P.inner_eq_zero_of_mem_optSet hX hS
  obtain ⟨_, _, hAX, _, _, hXp, _⟩ := (P.mem_primalOptSet_iff X).mp hX
  obtain ⟨_, y, _, hD, _, _, hSp⟩ := (P.mem_dualOptSet_iff S).mp hS
  exact ⟨y, hAX, hD, horth, hXp, hSp⟩

/-- Primal optimal set characterization via `Xtilde` (`P.A Xtilde = P.b`) and a fixed KKT triple. -/
theorem StandardSdp.primalOptSet_eq_of_kkt (P : StandardSdp n m)
    {Xtilde Xbar Sbar : SymmFrobenius n} {ybar : EuclideanSpace ℝ m}
    (hXtilde : P.A Xtilde = P.b) (hKkt : P.IsKktPoint Xbar ybar Sbar) :
    P.primalOptSet =
      {X | P.projA (X - Xtilde) = 0 ∧ X ∈ ProperCone.psdCone n ∧ inner ℝ X Sbar = 0} := by
  ext X; constructor
  · intro hX
    obtain ⟨_, _, hAX, _, _, hXp, _⟩ := (P.mem_primalOptSet_iff X).mp hX
    exact ⟨(P.projA_eq_zero_iff _).mpr (by rw [map_sub, hAX, hXtilde, sub_self]), hXp,
      P.inner_eq_zero_of_mem_optSet hX ⟨Xbar, ybar, hKkt⟩⟩
  · rintro ⟨hpA, hXp, hXS⟩
    have hAX : P.A X = P.b := by
      have h0 := (P.projA_eq_zero_iff _).mp hpA; rw [map_sub, sub_eq_zero] at h0
      exact h0.trans hXtilde
    exact ⟨ybar, Sbar, hAX, hKkt.2.1, hXS, hXp, hKkt.2.2.2.2⟩

/-- Dual optimal set characterization via a fixed KKT triple `(Xbar, ybar, Sbar)`. -/
theorem StandardSdp.dualOptSet_eq_of_kkt (P : StandardSdp n m) {Xbar Sbar : SymmFrobenius n}
    {ybar : EuclideanSpace ℝ m} (hKkt : P.IsKktPoint Xbar ybar Sbar) :
    P.dualOptSet =
      {S | P.projAPerp (S - P.C) = 0 ∧ S ∈ ProperCone.psdCone n ∧ inner ℝ S Xbar = 0} := by
  ext S; constructor
  · intro hS
    obtain ⟨_, y, _, hD, _, _, hSp⟩ := (P.mem_dualOptSet_iff S).mp hS
    exact ⟨(P.projAPerp_eq_zero_iff _).mpr ⟨-y, by rw [map_neg, eq_sub_of_add_eq' hD]; abel⟩,
      hSp, by rw [real_inner_comm]; exact P.inner_eq_zero_of_mem_optSet ⟨ybar, Sbar, hKkt⟩ hS⟩
  · rintro ⟨hpP, hSp, hSX⟩
    obtain ⟨y', hy'⟩ := (P.projAPerp_eq_zero_iff _).mp hpP
    exact ⟨Xbar, -y', hKkt.1, by rw [map_neg, hy']; abel, by rw [real_inner_comm]; exact hSX,
      hKkt.2.2.2.1, hSp⟩

/-- Primal optimal set characterization using any fixed `Sbar ∈ P.dualOptSet`. -/
theorem StandardSdp.primalOptSet_eq_of_mem_dualOptSet (P : StandardSdp n m)
    {Xtilde Sbar : SymmFrobenius n} (hXtilde : P.A Xtilde = P.b) (hSbar : Sbar ∈ P.dualOptSet) :
    P.primalOptSet =
      {X | P.projA (X - Xtilde) = 0 ∧ X ∈ ProperCone.psdCone n ∧ inner ℝ X Sbar = 0} := by
  obtain ⟨Xbar, ybar, hKkt⟩ := (P.mem_dualOptSet_iff Sbar).mp hSbar
  exact P.primalOptSet_eq_of_kkt hXtilde hKkt

/-- Dual optimal set characterization using any fixed `Xbar ∈ P.primalOptSet`. -/
theorem StandardSdp.dualOptSet_eq_of_mem_primalOptSet (P : StandardSdp n m)
    {Xbar : SymmFrobenius n} (hXbar : Xbar ∈ P.primalOptSet) :
    P.dualOptSet =
      {S | P.projAPerp (S - P.C) = 0 ∧ S ∈ ProperCone.psdCone n ∧ inner ℝ S Xbar = 0} := by
  obtain ⟨ybar, Sbar, hKkt⟩ := (P.mem_primalOptSet_iff Xbar).mp hXbar
  exact P.dualOptSet_eq_of_kkt hKkt

/-- Unique Moreau recovery of `(X, S)` from `Z = X - σ • S` (`0 < σ`). -/
theorem StandardSdp.diffOptSet_recover_primal_dual (P : StandardSdp n m) {σ : ℝ} (hσ : 0 < σ)
    {X S : SymmFrobenius n} (hX : X ∈ P.primalOptSet) (hS : S ∈ P.dualOptSet) :
    (X - σ • S).posPart = X ∧ (X - σ • S).negPart = -(σ • S) := by
  have horth := P.inner_eq_zero_of_mem_optSet hX hS
  obtain ⟨_, _, _, _, _, hXp, _⟩ := (P.mem_primalOptSet_iff X).mp hX
  obtain ⟨_, _, _, _, _, _, hSp⟩ := (P.mem_dualOptSet_iff S).mp hS
  have hpol : -(σ • S) ∈ (ProperCone.psdCone n).polar := ProperCone.mem_polar_psdCone_iff.mpr
    (by rw [neg_neg]; exact (ProperCone.psdCone n).smul_mem hSp hσ.le)
  have hmor := (ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.psdCone n)
    (z := X - σ • S) (x := X) (y := -(σ • S))).mpr
    ⟨hXp, hpol, by rw [inner_neg_right, inner_smul_right, horth, mul_zero, neg_zero],
      sub_eq_add_neg X (σ • S)⟩
  rw [ProperCone.psdCone_proj_eq_posPart, ProperCone.polar_psdCone_proj_eq_negPart] at hmor
  exact ⟨hmor.1.symm, hmor.2.symm⟩

/-- Characterization of `Z ∈ P.diffOptSet σ` (`0 < σ`) via `Z.posPart` and `Z.negPart`. -/
theorem StandardSdp.mem_diffOptSet_iff_posPart_negPart (P : StandardSdp n m) {σ : ℝ}
    (hσ : 0 < σ) (Z : SymmFrobenius n) :
    Z ∈ P.diffOptSet σ ↔ Z.posPart ∈ P.primalOptSet ∧ σ⁻¹ • (-Z.negPart) ∈ P.dualOptSet := by
  refine ⟨?_, fun ⟨hX, hS⟩ ↦ ⟨Z.posPart, hX, σ⁻¹ • (-Z.negPart), hS, ?_⟩⟩
  · rintro ⟨X, hX, S, hS, rfl⟩
    obtain ⟨hp, hn⟩ := P.diffOptSet_recover_primal_dual hσ hX hS
    rw [hp, hn, neg_neg, inv_smul_smul₀ hσ.ne']; exact ⟨hX, hS⟩
  · rw [smul_inv_smul₀ hσ.ne', sub_neg_eq_add, Z.posPart_add_negPart]

/-- `P.primalOptSet` is convex. -/
theorem StandardSdp.convex_primalOptSet (P : StandardSdp n m) : Convex ℝ P.primalOptSet := by
  by_cases hne : P.primalOptSet.Nonempty
  · obtain ⟨Xbar, ybar, Sbar, hKkt⟩ := hne; rw [P.primalOptSet_eq_of_kkt hKkt.1 hKkt]
    intro X₁ ⟨hA₁, hP₁, hI₁⟩ X₂ ⟨hA₂, hP₂, hI₂⟩ a b ha hb hab
    refine ⟨?_, (ProperCone.psdCone n).convex hP₁ hP₂ ha hb hab, ?_⟩
    · rw [show a • X₁ + b • X₂ - Xbar = a • (X₁ - Xbar) + b • (X₂ - Xbar) by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul],
        map_add, map_smul, map_smul, hA₁, hA₂, smul_zero, smul_zero, add_zero]
    · rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hI₁, hI₂, mul_zero, mul_zero, add_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact convex_empty

/-- `P.primalOptSet` is closed. -/
theorem StandardSdp.isClosed_primalOptSet (P : StandardSdp n m) : IsClosed P.primalOptSet := by
  by_cases hne : P.primalOptSet.Nonempty
  · obtain ⟨Xbar, ybar, Sbar, hKkt⟩ := hne; rw [P.primalOptSet_eq_of_kkt hKkt.1 hKkt]
    exact (isClosed_eq (P.projA.continuous.comp (continuous_id.sub continuous_const))
      continuous_const).inter <| (ProperCone.psdCone n).isClosed.inter <|
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isClosed_empty

/-- `P.dualOptSet` is convex. -/
theorem StandardSdp.convex_dualOptSet (P : StandardSdp n m) : Convex ℝ P.dualOptSet := by
  by_cases hne : P.dualOptSet.Nonempty
  · obtain ⟨Sbar, Xbar, ybar, hKkt⟩ := hne; rw [P.dualOptSet_eq_of_kkt hKkt]
    intro S₁ ⟨hP₁, hK₁, hI₁⟩ S₂ ⟨hP₂, hK₂, hI₂⟩ a b ha hb hab
    refine ⟨?_, (ProperCone.psdCone n).convex hK₁ hK₂ ha hb hab, ?_⟩
    · rw [show a • S₁ + b • S₂ - P.C = a • (S₁ - P.C) + b • (S₂ - P.C) by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul],
        map_add, map_smul, map_smul, hP₁, hP₂, smul_zero, smul_zero, add_zero]
    · rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hI₁, hI₂, mul_zero, mul_zero, add_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact convex_empty

/-- `P.dualOptSet` is closed. -/
theorem StandardSdp.isClosed_dualOptSet (P : StandardSdp n m) : IsClosed P.dualOptSet := by
  by_cases hne : P.dualOptSet.Nonempty
  · obtain ⟨Sbar, Xbar, ybar, hKkt⟩ := hne; rw [P.dualOptSet_eq_of_kkt hKkt]
    exact (isClosed_eq (P.projAPerp.continuous.comp (continuous_id.sub continuous_const))
      continuous_const).inter <| (ProperCone.psdCone n).isClosed.inter <|
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isClosed_empty

/-- `P.diffOptSet σ` is convex for every `σ : ℝ`. -/
theorem StandardSdp.convex_diffOptSet (P : StandardSdp n m) (σ : ℝ) :
    Convex ℝ (P.diffOptSet σ) := by
  rintro _ ⟨X₁, hX₁, S₁, hS₁, rfl⟩ _ ⟨X₂, hX₂, S₂, hS₂, rfl⟩ a b ha hb hab
  refine ⟨a • X₁ + b • X₂, P.convex_primalOptSet hX₁ hX₂ ha hb hab,
    a • S₁ + b • S₂, P.convex_dualOptSet hS₁ hS₂ ha hb hab, ?_⟩
  rw [smul_sub, smul_sub, smul_add, smul_comm σ a, smul_comm σ b]; abel

/-- `P.diffOptSet σ` is closed for `0 < σ`. -/
theorem StandardSdp.isClosed_diffOptSet (P : StandardSdp n m) {σ : ℝ} (hσ : 0 < σ) :
    IsClosed (P.diffOptSet σ) := by
  have heq : P.diffOptSet σ = (fun Z : SymmFrobenius n ↦ Z.posPart) ⁻¹' P.primalOptSet ∩
      (fun Z : SymmFrobenius n ↦ σ⁻¹ • (-Z.negPart)) ⁻¹' P.dualOptSet := by
    ext Z; exact P.mem_diffOptSet_iff_posPart_negPart hσ Z
  have hPos : Continuous (fun Z : SymmFrobenius n ↦ Z.posPart) := by
    simpa only [← ProperCone.psdCone_proj_eq_posPart] using (ProperCone.psdCone n).continuous_proj
  have hNeg : Continuous (fun Z : SymmFrobenius n ↦ Z.negPart) := by
    simpa only [← ProperCone.polar_psdCone_proj_eq_negPart] using
      (ProperCone.psdCone n).polar.continuous_proj
  rw [heq]; exact (P.isClosed_primalOptSet.preimage hPos).inter
    (P.isClosed_dualOptSet.preimage (hNeg.neg.const_smul σ⁻¹))

end OptimalSets

/-! ### 4. Spectral part utilities, ADMM iterations, residual map, and KKT residuals -/

section SpectralPartUtils
variable {n : Type*} [Fintype n]

/-- Positive spectral part of `-Z` equals `-Z.negPart`. -/
@[simp] theorem posPart_neg (Z : SymmFrobenius n) : (-Z).posPart = -Z.negPart := by
  have h := (ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.psdCone n) (z := -Z)
    (x := -Z.negPart) (y := -Z.posPart)).mpr
    ⟨Z.neg_negPart_mem_psdCone,
      ProperCone.mem_polar_psdCone_iff.mpr (by rw [neg_neg]; exact Z.posPart_mem_psdCone),
      by rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_comm, Z.inner_posPart_negPart],
      by rw [← neg_add, add_comm, Z.posPart_add_negPart]⟩
  rw [ProperCone.psdCone_proj_eq_posPart] at h; exact h.1.symm

/-- Negative spectral part of `-Z` equals `-Z.posPart`. -/
@[simp] theorem negPart_neg (Z : SymmFrobenius n) : (-Z).negPart = -Z.posPart := by
  have h := posPart_neg (-Z); rw [neg_neg] at h; exact neg_inj.mp (by rw [neg_neg]; exact h.symm)

/-- Positive spectral part of `diagSymm d` acts entrywise via `x ↦ max x 0`. -/
@[simp] theorem posPart_diagSymm [DecidableEq n] (d : n → ℝ) :
    (diagSymm d).posPart = diagSymm (fun i ↦ max (d i) 0) := by
  have h := (ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.psdCone n)
    (z := diagSymm d) (x := diagSymm (fun i ↦ max (d i) 0))
    (y := diagSymm (fun i ↦ min (d i) 0))).mpr
    ⟨ProperCone.mem_psdCone_iff.mpr (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ le_max_right _ _),
      ProperCone.mem_polar_psdCone_iff.mpr (ProperCone.mem_psdCone_iff.mpr <| by
        rw [map_neg, toMatrix_diagSymm,
          show -Matrix.diagonal (fun i ↦ min (d i) 0) = Matrix.diagonal (fun i ↦ -min (d i) 0) by
            ext i j; by_cases hij : i = j <;> simp [hij]]
        exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ neg_nonneg.mpr (min_le_right _ _)),
      by
        rw [SymmFrobenius.inner_eq_trace_mul, toMatrix_diagSymm, toMatrix_diagSymm,
          Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rcases le_total 0 (d i) with h | h
          · rw [min_eq_right h, mul_zero]
          · rw [max_eq_right h, zero_mul],
      SymmFrobenius.toMatrix_injective <| by
        ext i j; simp only [map_add, toMatrix_diagSymm, Matrix.add_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; linarith [max_add_min (d i) 0]
        · simp [hij]⟩
  rw [ProperCone.psdCone_proj_eq_posPart] at h; exact h.1.symm

/-- Negative spectral part of `diagSymm d` acts entrywise via `x ↦ min x 0`. -/
@[simp] theorem negPart_diagSymm [DecidableEq n] (d : n → ℝ) :
    (diagSymm d).negPart = diagSymm (fun i ↦ min (d i) 0) := by
  have h := congrArg SymmFrobenius.toMatrix (diagSymm d).posPart_add_negPart
  rw [posPart_diagSymm, map_add, toMatrix_diagSymm, toMatrix_diagSymm] at h
  refine SymmFrobenius.toMatrix_injective ?_; ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.diagonal_apply] at hij
  by_cases h1 : i = j
  · subst h1; simp only [↓reduceIte] at hij; simp only [toMatrix_diagSymm, Matrix.diagonal_apply_eq]
    linarith [max_add_min (d i) 0]
  · simp only [h1, ↓reduceIte, zero_add] at hij
    simpa only [toMatrix_diagSymm, Matrix.diagonal_apply_ne _ h1] using hij

end SpectralPartUtils

section AdmmAndResiduals
variable {n m : Type*} [Fintype n] [Fintype m]

/-- One-step ADMM residual $\delta(Z) = -\mathcal{P}_{\mathcal{A}}(\Pi_+(Z) - \tilde{X}) -
\mathcal{P}_{\mathcal{A}^\perp}(\Pi_-(Z) + \sigma C)$. -/
noncomputable def StandardSdp.admmResidual (P : StandardSdp n m) (σ : ℝ)
    (Xtilde Z : SymmFrobenius n) : SymmFrobenius n :=
  -P.projA (Z.posPart - Xtilde) - P.projAPerp (Z.negPart + σ • P.C)
lemma StandardSdp.admmResidual_def (P : StandardSdp n m) (σ : ℝ) (Xtilde Z : SymmFrobenius n) :
    P.admmResidual σ Xtilde Z =
      -P.projA (Z.posPart - Xtilde) - P.projAPerp (Z.negPart + σ • P.C) := by rfl
/-- Equivalent form of `StandardSdp.admmResidual` written with `(-Z).posPart`. -/
theorem StandardSdp.admmResidual_eq_posPart_neg (P : StandardSdp n m) (σ : ℝ)
    (Xtilde Z : SymmFrobenius n) :
    P.admmResidual σ Xtilde Z =
      -P.projA (Z.posPart - Xtilde) + P.projAPerp ((-Z).posPart - σ • P.C) := by
  rw [admmResidual_def, posPart_neg, show -Z.negPart - σ • P.C = -(Z.negPart + σ • P.C) by abel,
    map_neg, sub_eq_add_neg]
/-- `P.admmResidual σ Xtilde Z` depends on `Xtilde` only through `P.A Xtilde`. -/
theorem StandardSdp.admmResidual_eq_of_A_eq (P : StandardSdp n m) (σ : ℝ)
    {Xtilde₁ Xtilde₂ : SymmFrobenius n} (h : P.A Xtilde₁ = P.A Xtilde₂) (Z : SymmFrobenius n) :
    P.admmResidual σ Xtilde₁ Z = P.admmResidual σ Xtilde₂ Z := by
  have hp : P.projA Xtilde₁ = P.projA Xtilde₂ := sub_eq_zero.mp <| by
    rw [← map_sub, P.projA_eq_zero_iff, map_sub, h, sub_self]
  simp only [admmResidual_def, map_sub, hp]
/-- Vanishing of `P.admmResidual` decouples into its orthogonal `projA` and `projAPerp` parts. -/
theorem StandardSdp.admmResidual_eq_zero_iff (P : StandardSdp n m) (σ : ℝ)
    (Xtilde Z : SymmFrobenius n) :
    P.admmResidual σ Xtilde Z = 0 ↔
      P.projA (Z.posPart - Xtilde) = 0 ∧ P.projAPerp (Z.negPart + σ • P.C) = 0 := by
  rw [admmResidual_def]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, neg_zero, sub_zero]⟩
  · have h1 := congrArg P.projA h
    rw [map_sub, map_neg, P.projA_idem, P.projA_projAPerp, sub_zero, map_zero, neg_eq_zero] at h1
    exact h1
  · have h2 := congrArg P.projAPerp h
    rw [map_sub, map_neg, P.projAPerp_projA, neg_zero, zero_sub, P.projAPerp_idem, map_zero,
      neg_eq_zero] at h2; exact h2
/-- For `P.A Xtilde = P.b` and `0 < σ`, `P.admmResidual σ Xtilde Z = 0 ↔ Z ∈ P.diffOptSet σ`. -/
theorem StandardSdp.admmResidual_eq_zero_iff_mem_diffOptSet (P : StandardSdp n m) {σ : ℝ}
    {Xtilde : SymmFrobenius n} (hXtilde : P.A Xtilde = P.b) (hσ : 0 < σ) (Z : SymmFrobenius n) :
    P.admmResidual σ Xtilde Z = 0 ↔ Z ∈ P.diffOptSet σ := by
  rw [admmResidual_eq_zero_iff, P.mem_diffOptSet_iff_posPart_negPart hσ]
  refine ⟨fun ⟨hA, hP⟩ ↦ ?_, fun ⟨hX, hS⟩ ↦ ?_⟩
  · have hAX : P.A Z.posPart = P.b := by
      have h0 := (P.projA_eq_zero_iff _).mp hA; rw [map_sub, sub_eq_zero] at h0
      exact h0.trans hXtilde
    have hSp : P.projAPerp (σ⁻¹ • (-Z.negPart) - P.C) = 0 := by
      rw [show σ⁻¹ • (-Z.negPart) - P.C = -(σ⁻¹ • (Z.negPart + σ • P.C)) by
            rw [smul_add, smul_neg, inv_smul_smul₀ hσ.ne']; abel,
        map_neg, map_smul, hP, smul_zero, neg_zero]
    obtain ⟨y, hy⟩ := (P.projAPerp_eq_zero_iff _).mp hSp
    have hKkt : P.IsKktPoint Z.posPart (-y) (σ⁻¹ • (-Z.negPart)) :=
      ⟨hAX, by rw [map_neg, hy]; abel,
        by rw [inner_smul_right, inner_neg_right, Z.inner_posPart_negPart, neg_zero, mul_zero],
        Z.posPart_mem_psdCone,
        (ProperCone.psdCone n).smul_mem Z.neg_negPart_mem_psdCone (inv_nonneg.mpr hσ.le)⟩
    exact ⟨⟨-y, σ⁻¹ • (-Z.negPart), hKkt⟩, ⟨Z.posPart, -y, hKkt⟩⟩
  · obtain ⟨_, _, hAX, _, _, _, _⟩ := (P.mem_primalOptSet_iff _).mp hX
    obtain ⟨_, y, _, hD, _, _, _⟩ := (P.mem_dualOptSet_iff _).mp hS
    refine ⟨(P.projA_eq_zero_iff _).mpr (by rw [map_sub, hAX, hXtilde, sub_self]),
      (P.projAPerp_eq_zero_iff _).mpr ⟨σ • y, ?_⟩⟩
    rw [map_smul, eq_sub_of_add_eq hD, smul_sub, smul_inv_smul₀ hσ.ne', sub_neg_eq_add, add_comm]

/-- One-step ADMM (Douglas–Rachford) update `Z ↦ Z + P.admmResidual σ Xtilde Z`. -/
noncomputable def StandardSdp.admmOneStep (P : StandardSdp n m) (σ : ℝ)
    (Xtilde Z : SymmFrobenius n) : SymmFrobenius n :=
  Z + P.admmResidual σ Xtilde Z
lemma StandardSdp.admmOneStep_def (P : StandardSdp n m) (σ : ℝ) (Xtilde Z : SymmFrobenius n) :
    P.admmOneStep σ Xtilde Z = Z + P.admmResidual σ Xtilde Z := by rfl
@[simp] lemma StandardSdp.admmOneStep_sub_self (P : StandardSdp n m) (σ : ℝ)
    (Xtilde Z : SymmFrobenius n) : P.admmOneStep σ Xtilde Z - Z = P.admmResidual σ Xtilde Z := by
  rw [admmOneStep_def, add_sub_cancel_left]
/-- Fixed points of one-step ADMM coincide with `P.diffOptSet σ` (`P.A Xtilde = P.b`, `0 < σ`). -/
theorem StandardSdp.admmOneStep_eq_self_iff_mem_diffOptSet (P : StandardSdp n m) {σ : ℝ}
    {Xtilde : SymmFrobenius n} (hXtilde : P.A Xtilde = P.b) (hσ : 0 < σ) (Z : SymmFrobenius n) :
    P.admmOneStep σ Xtilde Z = Z ↔ Z ∈ P.diffOptSet σ := by
  rw [← sub_eq_zero, admmOneStep_sub_self, P.admmResidual_eq_zero_iff_mem_diffOptSet hXtilde hσ]

/-- Classical three-step ADMM iteration for the standard-form SDP; the update depends only on
`(X, S)` and outputs `(X', y', S')`. -/
noncomputable def StandardSdp.admmThreeStep (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) (σ : ℝ) (X S : SymmFrobenius n) :
    SymmFrobenius n × EuclideanSpace ℝ m × SymmFrobenius n :=
  let y' := (P.AAstarEquiv hsurj).symm (σ⁻¹ • P.b - P.A (σ⁻¹ • X + S - P.C))
  let S' := (P.C - P.A.adjoint y' - σ⁻¹ • X).posPart
  (X + σ • (S' + P.A.adjoint y' - P.C), y', S')
lemma StandardSdp.admmThreeStep_def (P : StandardSdp n m) (hsurj : Function.Surjective P.A)
    (σ : ℝ) (X S : SymmFrobenius n) :
    P.admmThreeStep hsurj σ X S =
      let y' := (P.AAstarEquiv hsurj).symm (σ⁻¹ • P.b - P.A (σ⁻¹ • X + S - P.C))
      let S' := (P.C - P.A.adjoint y' - σ⁻¹ • X).posPart
      (X + σ • (S' + P.A.adjoint y' - P.C), y', S') := by rfl
/-- After one three-step ADMM update (`0 < σ`), `X'` and `S'` are PSD and orthogonal. -/
theorem StandardSdp.admmThreeStep_mem_psdCone (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) {σ : ℝ} (hσ : 0 < σ) (X S : SymmFrobenius n) :
    let res := P.admmThreeStep hsurj σ X S
    res.1 ∈ ProperCone.psdCone n ∧ res.2.2 ∈ ProperCone.psdCone n ∧ inner ℝ res.1 res.2.2 = 0 := by
  dsimp only [admmThreeStep]
  set y' := (P.AAstarEquiv hsurj).symm (σ⁻¹ • P.b - P.A (σ⁻¹ • X + S - P.C))
  set W := P.C - P.A.adjoint y' - σ⁻¹ • X
  have hW : W.posPart + P.A.adjoint y' - P.C = -(W.negPart + σ⁻¹ • X) := by
    have h := W.posPart_add_negPart; dsimp only [W] at h ⊢; rw [eq_sub_of_add_eq h]; abel
  have hX' : X + σ • (W.posPart + P.A.adjoint y' - P.C) = σ • (-W.negPart) := by
    rw [hW, smul_neg, smul_add, smul_inv_smul₀ hσ.ne']; module
  rw [hX']
  exact ⟨(ProperCone.psdCone n).smul_mem W.neg_negPart_mem_psdCone hσ.le, W.posPart_mem_psdCone,
    by rw [inner_smul_left, inner_neg_left, RCLike.conj_to_real, real_inner_comm,
      W.inner_posPart_negPart, neg_zero, mul_zero]⟩
/-- Primal-feasibility identity of three-step ADMM:
$\mathcal{A} X' - b = \sigma\mathcal{A}(S'-S)$. -/
theorem StandardSdp.admmThreeStep_primal_res (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) {σ : ℝ} (hσ : σ ≠ 0) (X S : SymmFrobenius n) :
    let res := P.admmThreeStep hsurj σ X S
    P.A res.1 - P.b = σ • P.A (res.2.2 - S) := by
  dsimp only [admmThreeStep]
  set y' := (P.AAstarEquiv hsurj).symm (σ⁻¹ • P.b - P.A (σ⁻¹ • X + S - P.C))
  set S' := (P.C - P.A.adjoint y' - σ⁻¹ • X).posPart
  have hAy' : P.A (P.A.adjoint y') = σ⁻¹ • P.b - P.A (σ⁻¹ • X + S - P.C) :=
    P.A_adjoint_AAstarEquiv_symm hsurj _
  rw [map_add, map_smul, map_sub, map_add, hAy', map_sub, map_add, map_smul, map_sub]
  simp only [smul_sub, smul_add, smul_inv_smul₀ hσ]; abel
/-- Dual-feasibility identity of three-step ADMM:
$\mathcal{A}^* y' + S' - C = \sigma^{-1}(X' - X)$. -/
theorem StandardSdp.admmThreeStep_dual_res (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) {σ : ℝ} (hσ : σ ≠ 0) (X S : SymmFrobenius n) :
    let res := P.admmThreeStep hsurj σ X S
    P.A.adjoint res.2.1 + res.2.2 - P.C = σ⁻¹ • (res.1 - X) := by
  dsimp only [admmThreeStep]; rw [add_sub_cancel_left, inv_smul_smul₀ hσ, add_comm (P.A.adjoint _)]
/-- Exact equivalence between one step of three-step ADMM and one-step ADMM on
`X = Z.posPart`, `S = σ⁻¹ • (-Z.negPart)`. -/
theorem StandardSdp.admmThreeStep_eq_admmOneStep (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) {σ : ℝ} {Xtilde : SymmFrobenius n}
    (hXtilde : P.A Xtilde = P.b) (hσ : 0 < σ) (Z : SymmFrobenius n) :
    let res := P.admmThreeStep hsurj σ Z.posPart (σ⁻¹ • (-Z.negPart))
    let Z' := P.admmOneStep σ Xtilde Z
    res.1 - σ • res.2.2 = Z' ∧ res.1 = Z'.posPart ∧ res.2.2 = σ⁻¹ • (-Z'.negPart) := by
  intro res Z'
  have hZ' : res.1 - σ • res.2.2 = Z' := by
    dsimp only [res, Z', admmThreeStep, admmOneStep, admmResidual]
    set X := Z.posPart; set S := σ⁻¹ • (-Z.negPart)
    set y' := (P.AAstarEquiv hsurj).symm (σ⁻¹ • P.b - P.A (σ⁻¹ • X + S - P.C))
    set S' := (P.C - P.A.adjoint y' - σ⁻¹ • X).posPart
    have hArg : σ⁻¹ • P.b - P.A (σ⁻¹ • X + S - P.C) = P.A (σ⁻¹ • (Xtilde - X) - S + P.C) := by
      rw [← hXtilde]; simp only [map_add, map_sub, map_smul]; module
    have hAd : P.A.adjoint y' = P.projA (σ⁻¹ • (Xtilde - X) - S + P.C) := by
      dsimp only [y']; rw [hArg, ← P.projA_eq_adjoint_AAstarEquiv_symm hsurj]
    have hS_eq : -(σ • S) = Z.negPart := by dsimp only [S]; rw [smul_inv_smul₀ hσ.ne', neg_neg]
    have hZeq : X - σ • S = Z := by rw [sub_eq_add_neg, hS_eq]; exact Z.posPart_add_negPart
    have h1 : X + σ • (S' + P.A.adjoint y' - P.C) - σ • S' = X + σ • (P.A.adjoint y' - P.C) := by
      module
    rw [h1, hAd, ← hS_eq, ← hZeq]
    simp only [P.projAPerp_apply, map_add, map_sub, map_smul, map_neg, smul_add, smul_sub,
      smul_inv_smul₀ hσ.ne']; module
  obtain ⟨hXp, hSp, horth⟩ := P.admmThreeStep_mem_psdCone hsurj hσ Z.posPart (σ⁻¹ • (-Z.negPart))
  have hpol : -(σ • res.2.2) ∈ (ProperCone.psdCone n).polar := ProperCone.mem_polar_psdCone_iff.mpr
    (by rw [neg_neg]; exact (ProperCone.psdCone n).smul_mem hSp hσ.le)
  have hmor := (ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.psdCone n) (z := Z')
    (x := res.1) (y := -(σ • res.2.2))).mpr
    ⟨hXp, hpol, by rw [inner_neg_right, inner_smul_right, horth, mul_zero, neg_zero],
      by rw [← hZ', sub_eq_add_neg]⟩
  rw [ProperCone.psdCone_proj_eq_posPart, ProperCone.polar_psdCone_proj_eq_negPart] at hmor
  exact ⟨hZ', hmor.1, by rw [← hmor.2, neg_neg, inv_smul_smul₀ hσ.ne']⟩

/-- Primal infeasibility residual
$r_p = \lVert \mathcal{A} X - b \rVert_2 / (1 + \lVert b \rVert_2)$. -/
noncomputable def StandardSdp.primalInfeas (P : StandardSdp n m) (X : SymmFrobenius n) : ℝ :=
  ‖P.A X - P.b‖ / (1 + ‖P.b‖)
lemma StandardSdp.primalInfeas_def (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.primalInfeas X = ‖P.A X - P.b‖ / (1 + ‖P.b‖) := by rfl
/-- `P.primalInfeas X` is nonnegative. -/
theorem StandardSdp.primalInfeas_nonneg (P : StandardSdp n m) (X : SymmFrobenius n) :
    0 ≤ P.primalInfeas X := div_nonneg (norm_nonneg _) (by positivity)
/-- Dual infeasibility residual $r_d = \lVert \mathcal{A}^* y + S - C \rVert_F /
(1 + \lVert C \rVert_F)$. -/
noncomputable def StandardSdp.dualInfeas (P : StandardSdp n m) (y : EuclideanSpace ℝ m)
    (S : SymmFrobenius n) : ℝ := ‖P.A.adjoint y + S - P.C‖ / (1 + ‖P.C‖)
lemma StandardSdp.dualInfeas_def (P : StandardSdp n m) (y : EuclideanSpace ℝ m)
    (S : SymmFrobenius n) : P.dualInfeas y S = ‖P.A.adjoint y + S - P.C‖ / (1 + ‖P.C‖) := by rfl
/-- `P.dualInfeas y S` is nonnegative. -/
theorem StandardSdp.dualInfeas_nonneg (P : StandardSdp n m) (y : EuclideanSpace ℝ m)
    (S : SymmFrobenius n) : 0 ≤ P.dualInfeas y S := div_nonneg (norm_nonneg _) (by positivity)
/-- Relative duality gap residual
$r_g = |\langle C, X \rangle - \langle b, y \rangle| / (1 + |\langle C, X \rangle| +
|\langle b, y \rangle|)$. -/
noncomputable def StandardSdp.relGap (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) : ℝ :=
  |inner ℝ P.C X - inner ℝ P.b y| / (1 + |inner ℝ P.C X| + |inner ℝ P.b y|)
lemma StandardSdp.relGap_def (P : StandardSdp n m) (X : SymmFrobenius n) (y : EuclideanSpace ℝ m) :
    P.relGap X y = |inner ℝ P.C X - inner ℝ P.b y| / (1 + |inner ℝ P.C X| + |inner ℝ P.b y|) := by
  rfl
/-- `P.relGap X y` is nonnegative. -/
theorem StandardSdp.relGap_nonneg (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) : 0 ≤ P.relGap X y := div_nonneg (abs_nonneg _) (by positivity)
/-- Maximum KKT residual $r_{\max} = \max\{r_p, r_d, r_g\}$. -/
noncomputable def StandardSdp.maxKktResidual (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) (S : SymmFrobenius n) : ℝ :=
  max (P.primalInfeas X) (max (P.dualInfeas y S) (P.relGap X y))
lemma StandardSdp.maxKktResidual_def (P : StandardSdp n m) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ m) (S : SymmFrobenius n) :
    P.maxKktResidual X y S = max (P.primalInfeas X) (max (P.dualInfeas y S) (P.relGap X y)) := by
  rfl
/-- For PSD `X` and `S`, `P.maxKktResidual X y S = 0` iff `(X, y, S)` is a KKT point. -/
theorem StandardSdp.maxKktResidual_eq_zero_iff (P : StandardSdp n m) {X S : SymmFrobenius n}
    (y : EuclideanSpace ℝ m) (hX : X ∈ ProperCone.psdCone n) (hS : S ∈ ProperCone.psdCone n) :
    P.maxKktResidual X y S = 0 ↔ P.IsKktPoint X y S := by
  have hp0 : P.primalInfeas X = 0 ↔ P.A X = P.b := by
    rw [primalInfeas_def, div_eq_zero_iff]
    simp [norm_eq_zero, sub_eq_zero, (by positivity : (0 : ℝ) < 1 + ‖P.b‖).ne']
  have hd0 : P.dualInfeas y S = 0 ↔ P.A.adjoint y + S = P.C := by
    rw [dualInfeas_def, div_eq_zero_iff]
    simp [norm_eq_zero, sub_eq_zero, (by positivity : (0 : ℝ) < 1 + ‖P.C‖).ne']
  have hg0 : P.relGap X y = 0 ↔ inner ℝ P.C X = inner ℝ P.b y := by
    rw [relGap_def, div_eq_zero_iff]
    simp [abs_eq_zero, sub_eq_zero,
      (by positivity : (0 : ℝ) < 1 + |inner ℝ P.C X| + |inner ℝ P.b y|).ne']
  have hmax : P.maxKktResidual X y S = 0 ↔
      P.primalInfeas X = 0 ∧ P.dualInfeas y S = 0 ∧ P.relGap X y = 0 := by
    rw [maxKktResidual_def]
    refine ⟨fun h ↦ ⟨le_antisymm (h ▸ le_max_left _ _) (P.primalInfeas_nonneg X),
      le_antisymm (h ▸ (le_max_left _ _).trans (le_max_right _ _)) (P.dualInfeas_nonneg y S),
      le_antisymm (h ▸ (le_max_right _ _).trans (le_max_right _ _)) (P.relGap_nonneg X y)⟩,
      fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3, max_self, max_self]⟩
  rw [hmax, hp0, hd0, hg0, isKktPoint_iff]
  refine ⟨fun ⟨hA, hD, hG⟩ ↦ ⟨hA, hD, ?_, hX, hS⟩, fun ⟨hA, hD, hXS, _, _⟩ ↦ ⟨hA, hD, ?_⟩⟩
  · rw [eq_sub_of_add_eq' hD, inner_sub_right, real_inner_comm P.C X,
      real_inner_comm (P.A.adjoint y) X, LinearMap.adjoint_inner_left, hA, real_inner_comm P.b y,
      hG, sub_self]
  · rw [eq_sub_of_add_eq' hD, inner_sub_right, real_inner_comm P.C X,
      real_inner_comm (P.A.adjoint y) X, LinearMap.adjoint_inner_left, hA, real_inner_comm P.b y,
      sub_eq_zero] at hXS; exact hXS
/-- Primal infeasibility scaling identity along three-step ADMM (`0 < σ`). -/
theorem StandardSdp.primalInfeas_admmThreeStep (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) {σ : ℝ} (hσ : 0 < σ) (X S : SymmFrobenius n) :
    let res := P.admmThreeStep hsurj σ X S
    P.primalInfeas res.1 = σ * (‖P.A (res.2.2 - S)‖ / (1 + ‖P.b‖)) := by
  dsimp only; rw [primalInfeas_def, P.admmThreeStep_primal_res hsurj hσ.ne', norm_smul,
    Real.norm_of_nonneg hσ.le, mul_div_assoc]
/-- Dual infeasibility scaling identity along three-step ADMM (`0 < σ`). -/
theorem StandardSdp.dualInfeas_admmThreeStep (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) {σ : ℝ} (hσ : 0 < σ) (X S : SymmFrobenius n) :
    let res := P.admmThreeStep hsurj σ X S
    P.dualInfeas res.2.1 res.2.2 = σ⁻¹ * (‖res.1 - X‖ / (1 + ‖P.C‖)) := by
  dsimp only; rw [dualInfeas_def, P.admmThreeStep_dual_res hsurj hσ.ne', norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), mul_div_assoc]

end AdmmAndResiduals

/-! ### 5. Orthogonal congruence transformation and $4 \times 4$ strict-complementarity alignment -/

section CongruenceAndAlignment
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

private lemma dotProduct_conjOrth_mulVec (U : orthogonalGroup n ℝ) (Y : SymmFrobenius n)
    (x : n → ℝ) :
    x ⬝ᵥ ((conjOrth U Y).toMatrix *ᵥ x) = (U.1ᵀ *ᵥ x) ⬝ᵥ (Y.toMatrix *ᵥ (U.1ᵀ *ᵥ x)) := by
  rw [conjOrth_toMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
/-- Orthogonal conjugation preserves membership in `ProperCone.psdCone n`. -/
theorem conjOrth_mem_psdCone_iff (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    conjOrth Q X ∈ ProperCone.psdCone n ↔ X ∈ ProperCone.psdCone n := by
  have hfwd : ∀ (U : orthogonalGroup n ℝ) (Y : SymmFrobenius n),
      Y ∈ ProperCone.psdCone n → conjOrth U Y ∈ ProperCone.psdCone n := fun U Y hY ↦ by
    rw [ProperCone.mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(conjOrth U Y).isHermitian_toMatrix, fun x ↦ ?_⟩
    rw [star_trivial, dotProduct_conjOrth_mulVec]
    simpa only [star_trivial] using (ProperCone.mem_psdCone_iff.mp hY).dotProduct_mulVec_nonneg _
  exact ⟨fun h ↦ by simpa using hfwd Q⁻¹ (conjOrth Q X) h, hfwd Q X⟩
/-- Orthogonal conjugation preserves positive definiteness. -/
theorem posDef_conjOrth_iff (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    (conjOrth Q X).toMatrix.PosDef ↔ X.toMatrix.PosDef := by
  have hfwd : ∀ (U : orthogonalGroup n ℝ) (Y : SymmFrobenius n),
      Y.toMatrix.PosDef → (conjOrth U Y).toMatrix.PosDef := fun U Y hY ↦ by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(conjOrth U Y).isHermitian_toMatrix, fun x hx ↦ ?_⟩
    have hUx : U.1ᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have h1 := congrArg (U.1 *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, orth_mul_transpose, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    rw [star_trivial, dotProduct_conjOrth_mulVec]
    simpa only [star_trivial] using hY.dotProduct_mulVec_pos hUx
  exact ⟨fun h ↦ by simpa using hfwd Q⁻¹ (conjOrth Q X) h, hfwd Q X⟩
/-- Orthogonal conjugation commutes with `Matrix.SymmFrobenius.posPart`. -/
@[simp] theorem posPart_conjOrth (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    (conjOrth Q X).posPart = conjOrth Q X.posPart := by
  have hpol : conjOrth Q X.negPart ∈ (ProperCone.psdCone n).polar :=
    ProperCone.mem_polar_psdCone_iff.mpr <| by
      rw [show -conjOrth Q X.negPart = conjOrth Q (-X.negPart) by
        simpa using (conjOrth_smul Q (-1) X.negPart).symm]
      exact (conjOrth_mem_psdCone_iff Q _).mpr X.neg_negPart_mem_psdCone
  have h := (ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.psdCone n)
    (z := conjOrth Q X) (x := conjOrth Q X.posPart) (y := conjOrth Q X.negPart)).mpr
    ⟨(conjOrth_mem_psdCone_iff Q _).mpr X.posPart_mem_psdCone, hpol,
      by rw [inner_conjOrth, X.inner_posPart_negPart],
      by rw [← conjOrth_add, X.posPart_add_negPart]⟩
  rw [ProperCone.psdCone_proj_eq_posPart] at h; exact h.1.symm
/-- Orthogonal conjugation commutes with `Matrix.SymmFrobenius.negPart`. -/
@[simp] theorem negPart_conjOrth (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    (conjOrth Q X).negPart = conjOrth Q X.negPart := by
  have h := (conjOrth Q X).posPart_add_negPart; rw [posPart_conjOrth] at h
  exact add_left_cancel (h.trans (by rw [← conjOrth_add, X.posPart_add_negPart]))

/-- Orthogonal congruence of a standard-form SDP by `Q`: $A_i \leftarrow Q^\top A_i Q$,
$C \leftarrow Q^\top C Q$, so `(P.conjOrth Q).A X' = P.A (conjOrth Q X')`. -/
noncomputable def StandardSdp.conjOrth (P : StandardSdp n m) (Q : orthogonalGroup n ℝ) :
    StandardSdp n m where
  A := P.A.comp (conjOrthLinearIsometryEquiv Q).toLinearMap
  b := P.b
  C := arxiv_2602_20103.conjOrth Q⁻¹ P.C
lemma StandardSdp.conjOrth_def (P : StandardSdp n m) (Q : orthogonalGroup n ℝ) :
    P.conjOrth Q = ⟨P.A.comp (conjOrthLinearIsometryEquiv Q).toLinearMap, P.b,
      arxiv_2602_20103.conjOrth Q⁻¹ P.C⟩ := by rfl
@[simp] lemma StandardSdp.conjOrth_A (P : StandardSdp n m) (Q : orthogonalGroup n ℝ)
    (X : SymmFrobenius n) : (P.conjOrth Q).A X = P.A (arxiv_2602_20103.conjOrth Q X) := by rfl
@[simp] lemma StandardSdp.conjOrth_b (P : StandardSdp n m) (Q : orthogonalGroup n ℝ) :
    (P.conjOrth Q).b = P.b := by rfl
@[simp] lemma StandardSdp.conjOrth_C (P : StandardSdp n m) (Q : orthogonalGroup n ℝ) :
    (P.conjOrth Q).C = arxiv_2602_20103.conjOrth Q⁻¹ P.C := by rfl
@[simp] theorem StandardSdp.conjOrth_one (P : StandardSdp n m) :
    P.conjOrth (1 : orthogonalGroup n ℝ) = P := by ext X i : 3 <;> simp
/-- Composition law `(P.conjOrth Q₁).conjOrth Q₂ = P.conjOrth (Q₁ * Q₂)`. -/
theorem StandardSdp.conjOrth_mul (P : StandardSdp n m) (Q₁ Q₂ : orthogonalGroup n ℝ) :
    (P.conjOrth Q₁).conjOrth Q₂ = P.conjOrth (Q₁ * Q₂) := by
  ext X i : 3
  · simp [arxiv_2602_20103.conjOrth_mul]
  · simp
  · simp [mul_inv_rev, arxiv_2602_20103.conjOrth_mul]
/-- Congruence of a family-defined SDP conjugates each $A_i$ and $C$ by $Q^\top (\cdot) Q$. -/
theorem StandardSdp.conjOrth_ofFamily (As : m → SymmFrobenius n) (b : EuclideanSpace ℝ m)
    (C : SymmFrobenius n) (Q : orthogonalGroup n ℝ) :
    (StandardSdp.ofFamily As b C).conjOrth Q =
      StandardSdp.ofFamily (fun i ↦ arxiv_2602_20103.conjOrth Q⁻¹ (As i)) b
        (arxiv_2602_20103.conjOrth Q⁻¹ C) := by
  ext X i : 3
  · simp only [conjOrth_A, ofFamily_A_apply]; rw [← inner_conjOrth Q⁻¹, conjOrth_inv_conjOrth]
  · rfl
  · rfl
@[simp] theorem StandardSdp.conjOrth_adjoint (P : StandardSdp n m) (Q : orthogonalGroup n ℝ)
    (y : EuclideanSpace ℝ m) :
    (P.conjOrth Q).A.adjoint y = arxiv_2602_20103.conjOrth Q⁻¹ (P.A.adjoint y) := by
  refine ext_inner_right ℝ fun X ↦ ?_
  rw [LinearMap.adjoint_inner_left, conjOrth_A, ← LinearMap.adjoint_inner_left,
    ← inner_conjOrth Q⁻¹, conjOrth_inv_conjOrth]
/-- Equivariance of `StandardSdp.projA` under `StandardSdp.conjOrth`. -/
theorem StandardSdp.conjOrth_projA (P : StandardSdp n m) (Q : orthogonalGroup n ℝ)
    (X : SymmFrobenius n) :
    (P.conjOrth Q).projA X =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.projA (arxiv_2602_20103.conjOrth Q X)) := by
  let U := arxiv_2602_20103.conjOrth Q⁻¹ (P.projA (arxiv_2602_20103.conjOrth Q X))
  obtain ⟨y, hy⟩ := P.projA_mem_range_adjoint (arxiv_2602_20103.conjOrth Q X)
  have hsub : (P.conjOrth Q).projA (X - U) = 0 := ((P.conjOrth Q).projA_eq_zero_iff _).mpr <| by
    rw [conjOrth_A, conjOrth_sub, conjOrth_conjOrth_inv, map_sub, P.A_projA, sub_self]
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub.trans ((P.conjOrth Q).projA_eq_self_of_mem_range_adjoint
    ⟨y, by rw [conjOrth_adjoint, hy]⟩)
/-- Equivariance of `StandardSdp.projAPerp` under `StandardSdp.conjOrth`. -/
theorem StandardSdp.conjOrth_projAPerp (P : StandardSdp n m) (Q : orthogonalGroup n ℝ)
    (X : SymmFrobenius n) :
    (P.conjOrth Q).projAPerp X =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.projAPerp (arxiv_2602_20103.conjOrth Q X)) := by
  rw [projAPerp_apply, conjOrth_projA, projAPerp_apply, conjOrth_sub, conjOrth_inv_conjOrth]
@[simp] theorem StandardSdp.surjective_A_conjOrth_iff (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) :
    Function.Surjective (P.conjOrth Q).A ↔ Function.Surjective P.A :=
  ⟨fun h z ↦ let ⟨X, hX⟩ := h z; ⟨arxiv_2602_20103.conjOrth Q X, hX⟩,
    fun h z ↦ let ⟨X, hX⟩ := h z; ⟨arxiv_2602_20103.conjOrth Q⁻¹ X, by simp [hX]⟩⟩
@[simp] theorem StandardSdp.isKktPoint_conjOrth_iff (P : StandardSdp n m) (Q : orthogonalGroup n ℝ)
    (X : SymmFrobenius n) (y : EuclideanSpace ℝ m) (S : SymmFrobenius n) :
    (P.conjOrth Q).IsKktPoint X y S ↔
      P.IsKktPoint (arxiv_2602_20103.conjOrth Q X) y (arxiv_2602_20103.conjOrth Q S) := by
  simp only [isKktPoint_iff, conjOrth_A, conjOrth_b, conjOrth_C, conjOrth_adjoint,
    conjOrth_mem_psdCone_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr (by rw [inner_conjOrth]) Iff.rfl)
  exact ⟨fun h ↦ by simpa [conjOrth_add] using congrArg (arxiv_2602_20103.conjOrth Q) h,
    fun h ↦ by simpa [conjOrth_add] using congrArg (arxiv_2602_20103.conjOrth Q⁻¹) h⟩
@[simp] theorem StandardSdp.mem_primalOptSet_conjOrth_iff (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    X ∈ (P.conjOrth Q).primalOptSet ↔ arxiv_2602_20103.conjOrth Q X ∈ P.primalOptSet :=
  ⟨fun ⟨y, S, h⟩ ↦ ⟨y, arxiv_2602_20103.conjOrth Q S, (P.isKktPoint_conjOrth_iff Q X y S).mp h⟩,
    fun ⟨y, S, h⟩ ↦ ⟨y, arxiv_2602_20103.conjOrth Q⁻¹ S,
      (P.isKktPoint_conjOrth_iff Q X y _).mpr (by simpa using h)⟩⟩
@[simp] theorem StandardSdp.mem_dualOptSet_conjOrth_iff (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (S : SymmFrobenius n) :
    S ∈ (P.conjOrth Q).dualOptSet ↔ arxiv_2602_20103.conjOrth Q S ∈ P.dualOptSet :=
  ⟨fun ⟨X, y, h⟩ ↦ ⟨arxiv_2602_20103.conjOrth Q X, y, (P.isKktPoint_conjOrth_iff Q X y S).mp h⟩,
    fun ⟨X, y, h⟩ ↦ ⟨arxiv_2602_20103.conjOrth Q⁻¹ X, y,
      (P.isKktPoint_conjOrth_iff Q _ y S).mpr (by simpa using h)⟩⟩
@[simp] theorem StandardSdp.mem_diffOptSet_conjOrth_iff (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (σ : ℝ) (Z : SymmFrobenius n) :
    Z ∈ (P.conjOrth Q).diffOptSet σ ↔ arxiv_2602_20103.conjOrth Q Z ∈ P.diffOptSet σ := by
  refine ⟨fun ⟨X, hX, S, hS, hZ⟩ ↦ ⟨arxiv_2602_20103.conjOrth Q X,
      (P.mem_primalOptSet_conjOrth_iff Q X).mp hX, arxiv_2602_20103.conjOrth Q S,
      (P.mem_dualOptSet_conjOrth_iff Q S).mp hS, by rw [hZ, conjOrth_sub, conjOrth_smul]⟩,
    fun ⟨X, hX, S, hS, hZ⟩ ↦ ⟨arxiv_2602_20103.conjOrth Q⁻¹ X,
      (P.mem_primalOptSet_conjOrth_iff Q _).mpr (by simpa using hX),
      arxiv_2602_20103.conjOrth Q⁻¹ S,
      (P.mem_dualOptSet_conjOrth_iff Q _).mpr (by simpa using hS),
      by simpa [conjOrth_sub, conjOrth_smul] using congrArg (arxiv_2602_20103.conjOrth Q⁻¹) hZ⟩⟩
@[simp] theorem StandardSdp.isStrictlyComplementary_conjOrth_iff (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ m)
    (S : SymmFrobenius n) :
    (P.conjOrth Q).IsStrictlyComplementary X y S ↔
      P.IsStrictlyComplementary (arxiv_2602_20103.conjOrth Q X) y
        (arxiv_2602_20103.conjOrth Q S) := by
  simp only [isStrictlyComplementary_iff, isKktPoint_conjOrth_iff]
  refine and_congr_right fun _ ↦ ?_; rw [← map_add, ← posDef_conjOrth_iff Q, conjOrth_add, map_add]
@[simp] theorem StandardSdp.hasStrictComplementarity_conjOrth_iff (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) :
    (P.conjOrth Q).HasStrictComplementarity ↔ P.HasStrictComplementarity := by
  simp only [hasStrictComplementarity_iff, surjective_A_conjOrth_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨X, y, S, h⟩ ↦
      ⟨arxiv_2602_20103.conjOrth Q X, y, arxiv_2602_20103.conjOrth Q S,
        (P.isStrictlyComplementary_conjOrth_iff Q X y S).mp h⟩,
    fun ⟨X, y, S, h⟩ ↦ ⟨arxiv_2602_20103.conjOrth Q⁻¹ X, y, arxiv_2602_20103.conjOrth Q⁻¹ S,
        (P.isStrictlyComplementary_conjOrth_iff Q _ y _).mpr (by simpa using h)⟩⟩
/-- Equivariance of `StandardSdp.admmResidual` under `StandardSdp.conjOrth`. -/
theorem StandardSdp.admmResidual_conjOrth (P : StandardSdp n m) (Q : orthogonalGroup n ℝ)
    (σ : ℝ) (Xtilde Z : SymmFrobenius n) :
    (P.conjOrth Q).admmResidual σ (arxiv_2602_20103.conjOrth Q⁻¹ Xtilde)
      (arxiv_2602_20103.conjOrth Q⁻¹ Z) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.admmResidual σ Xtilde Z) := by
  rw [admmResidual_def, admmResidual_def, posPart_conjOrth, negPart_conjOrth, conjOrth_C,
    ← conjOrth_sub, ← conjOrth_smul, ← conjOrth_add, conjOrth_projA, conjOrth_projAPerp,
    conjOrth_conjOrth_inv, conjOrth_conjOrth_inv,
    ← conjOrthLinearIsometryEquiv_apply, ← conjOrthLinearIsometryEquiv_apply,
    ← conjOrthLinearIsometryEquiv_apply, ← map_neg, ← map_sub]
/-- Equivariance of `StandardSdp.admmOneStep` under `StandardSdp.conjOrth`. -/
theorem StandardSdp.admmOneStep_conjOrth (P : StandardSdp n m) (Q : orthogonalGroup n ℝ)
    (σ : ℝ) (Xtilde Z : SymmFrobenius n) :
    (P.conjOrth Q).admmOneStep σ (arxiv_2602_20103.conjOrth Q⁻¹ Xtilde)
      (arxiv_2602_20103.conjOrth Q⁻¹ Z) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.admmOneStep σ Xtilde Z) := by
  rw [admmOneStep_def, admmOneStep_def, admmResidual_conjOrth, conjOrth_add]

/-- Coordinate-aligned $4 \times 4$ strict-complementarity form at `Zbar = diagSymm d` with
partition `(isP, ¬ isP)` witnessed by `(Xsc, Ssc)`. -/
structure StandardSdp.IsAlignedDiag (P : StandardSdp n m) (σ : ℝ)
    (Zbar Xsc Ssc : SymmFrobenius n) (isP : n → Prop) (d : n → ℝ) : Prop where
  /-- Constraint operator `P.A` is surjective. -/
  surjective_A : Function.Surjective P.A
  /-- ADMM penalty parameter `σ` is positive. -/
  sigma_pos : 0 < σ
  /-- `Xsc` is primal optimal. -/
  Xsc_mem : Xsc ∈ P.primalOptSet
  /-- `Ssc` is dual optimal. -/
  Ssc_mem : Ssc ∈ P.dualOptSet
  /-- `Zbar` is diagonal with entries `d`. -/
  Zbar_eq : Zbar = diagSymm d
  /-- `Zbar` belongs to `P.diffOptSet σ`. -/
  Zbar_mem : Zbar ∈ P.diffOptSet σ
  /-- Spectrum of `Zbar` on `isP` is nonnegative. -/
  d_nonneg_of_isP : ∀ i, isP i → 0 ≤ d i
  /-- Spectrum of `Zbar` on `¬ isP` is nonpositive. -/
  d_nonpos_of_not_isP : ∀ i, ¬ isP i → d i ≤ 0
  /-- Principal `isP`-block of `Xsc` is positive definite. -/
  Xsc_posDef : (principalSubmatrix isP Xsc).toMatrix.PosDef
  /-- `Xsc` vanishes outside `isP × isP`. -/
  Xsc_zero : ∀ i j, (¬ isP i ∨ ¬ isP j) → Xsc.toMatrix i j = 0
  /-- Principal `(¬ isP)`-block of `Ssc` is positive definite. -/
  Ssc_posDef : (principalSubmatrix (fun i ↦ ¬ isP i) Ssc).toMatrix.PosDef
  /-- `Ssc` vanishes outside `(¬ isP) × (¬ isP)`. -/
  Ssc_zero : ∀ i j, (isP i ∨ isP j) → Ssc.toMatrix i j = 0

omit [DecidableEq n] in
private lemma zero_of_mul_posDef_block {p : n → Prop} {A B : SymmFrobenius n}
    (hA : A ∈ ProperCone.psdCone n) (hAB : A.toMatrix * B.toMatrix = 0)
    (hBpd : (principalSubmatrix p B).toMatrix.PosDef)
    (hB0 : ∀ i j, (¬ p i ∨ ¬ p j) → B.toMatrix i j = 0)
    {i j : n} (hij : p i ∨ p j) : A.toMatrix i j = 0 := by
  classical
  have hdiag : ∀ k : n, p k → A.toMatrix k k = 0 := fun k hk ↦ by
    have hmulSub : (principalSubmatrix p A).toMatrix * (principalSubmatrix p B).toMatrix = 0 := by
      ext a b; simp only [Matrix.mul_apply, Matrix.zero_apply, toMatrix_principalSubmatrix_apply]
      have hsum : ∑ c : n, A.toMatrix a.1 c * B.toMatrix c b.1 = 0 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hAB a.1) b.1
      rw [← hsum]
      exact ((Finset.sum_subset (Finset.filter_subset p Finset.univ) fun c _ hc ↦ by
        rw [hB0 c b.1 (Or.inl fun hpc ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩)),
          mul_zero]).symm.trans
        (Finset.sum_subtype _ (p := p) (by simp) fun c ↦ A.toMatrix a.1 c * B.toMatrix c b.1)).symm
    have hAsub : (principalSubmatrix p A).toMatrix = 0 :=
      (hBpd.posSemidef.posDef_iff_isUnit.mp hBpd).mul_left_eq_zero.mp hmulSub
    simpa [toMatrix_principalSubmatrix_apply] using congrFun (congrFun hAsub ⟨k, hk⟩) ⟨k, hk⟩
  have hrow : ∀ a b : n, p a → A.toMatrix a b = 0 := fun a b ha ↦ by
    have hv : A.toMatrix *ᵥ Pi.single a (1 : ℝ) = 0 :=
      (ProperCone.mem_psdCone_iff.mp hA).dotProduct_mulVec_zero_iff.mp <| by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply, hdiag a ha]
    have hba := congrFun hv b
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hba
    rw [A.toMatrix_apply_comm]; exact hba
  exact hij.elim (hrow i j) (fun hj ↦ by rw [A.toMatrix_apply_comm]; exact hrow j i hj)

omit [DecidableEq n] in
private lemma dotProduct_mulVec_of_zero_outside {p : n → Prop} [DecidablePred p]
    {M : SymmFrobenius n} (hM : ∀ i j, (¬ p i ∨ ¬ p j) → M.toMatrix i j = 0) (x : n → ℝ) :
    x ⬝ᵥ (M.toMatrix *ᵥ x) =
      (fun i : {k // p k} ↦ x i.1) ⬝ᵥ
        ((principalSubmatrix p M).toMatrix *ᵥ fun i : {k // p k} ↦ x i.1) := by
  simp only [dotProduct, Matrix.mulVec, toMatrix_principalSubmatrix_apply]
  have hrow : ∀ i : n, p i → ∑ j : n, M.toMatrix i j * x j =
      ∑ j : {k // p k}, M.toMatrix i j.1 * x j.1 := fun i _ ↦
    (Finset.sum_subset (Finset.filter_subset p Finset.univ) fun j _ hj ↦ by
      rw [hM i j (Or.inr fun hpj ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩)),
        zero_mul]).symm.trans (Finset.sum_subtype _ (p := p) (by simp) fun j ↦ M.toMatrix i j * x j)
  refine (Finset.sum_subset (Finset.filter_subset p Finset.univ) fun i _ hi ↦ ?_).symm.trans
    ((Finset.sum_subtype _ (p := p) (by simp)
      fun i ↦ x i * ∑ j : n, M.toMatrix i j * x j).trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg (x i.1 * ·) (hrow i.1 i.2)))
  rw [Finset.sum_eq_zero fun j _ ↦ by
    rw [hM i j (Or.inl fun hpi ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩)), zero_mul],
    mul_zero]

private lemma posDef_submatrix_of_equiv {α β : Type*} [Finite α] [Finite β]
    {M : Matrix β β ℝ} (e : α ≃ β) (hM : M.PosDef) : (M.submatrix e e).PosDef := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simpa [Matrix.submatrix_apply] using congrFun (congrFun hM.1 (e i)) (e j),
    fun x hx ↦ ?_⟩
  have hex : x ∘ e.symm ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by simpa using congrFun h0 (e i))
  have hsum : (x ∘ e.symm) ⬝ᵥ (M *ᵥ (x ∘ e.symm)) = x ⬝ᵥ ((M.submatrix e e) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [Equiv.symm_apply_apply]; congr 1
      rw [← e.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  simpa only [star_trivial, hsum] using hM.dotProduct_mulVec_pos hex

private lemma blockDiag_conjOrth_preserves_block {p : n → Prop} [DecidablePred p]
    {Q : orthogonalGroup n ℝ} (hQ : ∀ i j, decide (p i) ≠ decide (p j) → Q.1 i j = 0)
    {M : SymmFrobenius n} (hMpd : (principalSubmatrix p M).toMatrix.PosDef)
    (hM0 : ∀ i j, (¬ p i ∨ ¬ p j) → M.toMatrix i j = 0) :
    (principalSubmatrix p (conjOrth Q M)).toMatrix.PosDef ∧
      ∀ i j, (¬ p i ∨ ¬ p j) → (conjOrth Q M).toMatrix i j = 0 := by
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · have hsub := principalSubmatrix_conjOrth_of_blockDiag (fun i ↦ decide (p i)) true Q hQ M
    let e : {i // p i} ≃ {i // decide (p i) = true} :=
      Equiv.subtypeEquivRight fun _ ↦ decide_eq_true_iff.symm
    have hrew : ∀ A : SymmFrobenius n, (principalSubmatrix p A).toMatrix =
        (principalSubmatrix (fun i ↦ decide (p i) = true) A).toMatrix.submatrix e e :=
      fun _ ↦ by ext i j; rfl
    have h1 : (principalSubmatrix (fun i ↦ decide (p i) = true) M).toMatrix.PosDef := by
      have h2 := posDef_submatrix_of_equiv e.symm hMpd
      rwa [show (principalSubmatrix p M).toMatrix.submatrix e.symm e.symm =
        (principalSubmatrix (fun i ↦ decide (p i) = true) M).toMatrix by ext i j; rfl] at h2
    rw [hrew (conjOrth Q M), hsub]
    exact posDef_submatrix_of_equiv e ((posDef_conjOrth_iff _ _).mpr h1)
  · rw [conjOrth_toMatrix, Matrix.mul_apply]; refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hpa : p a
    · by_cases hpb : p b
      · rcases hij with hni | hnj
        · rw [hQ i a (by simp [hni, hpa]), zero_mul, zero_mul]
        · rw [Matrix.transpose_apply, hQ j b (by simp [hnj, hpb]), mul_zero]
      · rw [hM0 a b (Or.inr hpb), mul_zero, zero_mul]
    · rw [hM0 a b (Or.inl hpa), mul_zero, zero_mul]

/-- Any aligned strict-complementarity configuration satisfies `P.HasStrictComplementarity`. -/
theorem StandardSdp.IsAlignedDiag.hasStrictComplementarity {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (h : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) : P.HasStrictComplementarity := by
  classical
  obtain ⟨ysc, hysc⟩ := P.isKktPoint_of_mem_optSet h.Xsc_mem h.Ssc_mem
  refine ⟨h.surjective_A, Xsc, ysc, Ssc, hysc, ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(Xsc + Ssc).isHermitian_toMatrix, fun x hx ↦ ?_⟩
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add,
    dotProduct_mulVec_of_zero_outside h.Xsc_zero x,
    dotProduct_mulVec_of_zero_outside (p := fun k ↦ ¬ isP k)
      (fun a b hab ↦ h.Ssc_zero a b (hab.imp not_not.mp not_not.mp)) x]
  have hnnX : 0 ≤ (fun i : {k // isP k} ↦ x i.1) ⬝ᵥ
      ((principalSubmatrix isP Xsc).toMatrix *ᵥ fun i : {k // isP k} ↦ x i.1) := by
    simpa only [star_trivial] using h.Xsc_posDef.posSemidef.dotProduct_mulVec_nonneg _
  have hnnS : 0 ≤ (fun i : {k // ¬ isP k} ↦ x i.1) ⬝ᵥ
      ((principalSubmatrix (fun i ↦ ¬ isP i) Ssc).toMatrix *ᵥ fun i : {k // ¬ isP k} ↦ x i.1) := by
    simpa only [star_trivial] using h.Ssc_posDef.posSemidef.dotProduct_mulVec_nonneg _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, x i₀ ≠ 0 := by by_contra! hall; exact hx (funext hall)
  by_cases hpi₀ : isP i₀
  · have hpos : 0 < (fun i : {k // isP k} ↦ x i.1) ⬝ᵥ
        ((principalSubmatrix isP Xsc).toMatrix *ᵥ fun i : {k // isP k} ↦ x i.1) := by
      simpa only [star_trivial] using h.Xsc_posDef.dotProduct_mulVec_pos
        (fun h0 ↦ hi₀ (congrFun h0 ⟨i₀, hpi₀⟩))
    linarith
  · have hpos : 0 < (fun i : {k // ¬ isP k} ↦ x i.1) ⬝ᵥ
        ((principalSubmatrix (fun i ↦ ¬ isP i) Ssc).toMatrix *ᵥ
          fun i : {k // ¬ isP k} ↦ x i.1) := by
      simpa only [star_trivial] using h.Ssc_posDef.dotProduct_mulVec_pos
        (fun h0 ↦ hi₀ (congrFun h0 ⟨i₀, hpi₀⟩))
    linarith

omit [DecidableEq n] in
private lemma primal_zero_of_dual_posDef_block {P : StandardSdp n m} {isP : n → Prop}
    {X S : SymmFrobenius n} (hX : X ∈ P.primalOptSet) (hS : S ∈ P.dualOptSet)
    (hSpd : (principalSubmatrix (fun i ↦ ¬ isP i) S).toMatrix.PosDef)
    (hS0 : ∀ a b, (isP a ∨ isP b) → S.toMatrix a b = 0)
    {i j : n} (hij : ¬ isP i ∨ ¬ isP j) : X.toMatrix i j = 0 :=
  zero_of_mul_posDef_block (p := fun k ↦ ¬ isP k) (P.mem_psdCone_of_mem_primalOptSet hX)
    ((ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
      (P.mem_psdCone_of_mem_primalOptSet hX) (P.mem_psdCone_of_mem_dualOptSet hS)).mp
      (P.inner_eq_zero_of_mem_optSet hX hS))
    hSpd (fun a b hab ↦ hS0 a b (hab.imp not_not.mp not_not.mp)) hij

omit [DecidableEq n] in
private lemma dual_zero_of_primal_posDef_block {P : StandardSdp n m} {isP : n → Prop}
    {X S : SymmFrobenius n} (hX : X ∈ P.primalOptSet) (hS : S ∈ P.dualOptSet)
    (hXpd : (principalSubmatrix isP X).toMatrix.PosDef)
    (hX0 : ∀ a b, (¬ isP a ∨ ¬ isP b) → X.toMatrix a b = 0)
    {i j : n} (hij : isP i ∨ isP j) : S.toMatrix i j = 0 :=
  zero_of_mul_posDef_block (p := isP) (P.mem_psdCone_of_mem_dualOptSet hS)
    ((ProperCone.inner_eq_zero_iff_comm_mul_eq_zero_of_mem_psdCone
      (P.mem_psdCone_of_mem_primalOptSet hX) (P.mem_psdCone_of_mem_dualOptSet hS)).mp
      (P.inner_eq_zero_of_mem_optSet hX hS))
    hXpd hX0 hij

omit [Fintype n] in
private lemma posDef_principalSubmatrix_diagSymm {p : n → Prop} (f : n → ℝ)
    (hf : ∀ i, p i → 0 < f i) : (principalSubmatrix p (diagSymm f)).toMatrix.PosDef := by
  rw [show (principalSubmatrix p (diagSymm f)).toMatrix =
      Matrix.diagonal (fun i : {k // p k} ↦ f i.1) by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [toMatrix_principalSubmatrix_apply, toMatrix_diagSymm, Matrix.diagonal_apply,
      Subtype.mk.injEq], Matrix.posDef_diagonal_iff]
  exact fun i ↦ hf i.1 i.2

/-- Under alignment, every `X ∈ P.primalOptSet` vanishes outside `isP × isP`. -/
theorem StandardSdp.IsAlignedDiag.primal_zero_of_not_isP {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (h : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) {X : SymmFrobenius n} (hX : X ∈ P.primalOptSet)
    {i j : n} (hij : ¬ isP i ∨ ¬ isP j) : X.toMatrix i j = 0 :=
  primal_zero_of_dual_posDef_block hX h.Ssc_mem h.Ssc_posDef h.Ssc_zero hij

/-- Under alignment, every `S ∈ P.dualOptSet` vanishes outside `(¬ isP) × (¬ isP)`. -/
theorem StandardSdp.IsAlignedDiag.dual_zero_of_isP {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (h : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) {S : SymmFrobenius n} (hS : S ∈ P.dualOptSet)
    {i j : n} (hij : isP i ∨ isP j) : S.toMatrix i j = 0 :=
  dual_zero_of_primal_posDef_block h.Xsc_mem hS h.Xsc_posDef h.Xsc_zero hij

/-- Positive eigenvalue indices of `Zbar` lie in `isP`. -/
theorem StandardSdp.IsAlignedDiag.isP_of_pos {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (h : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) {i : n} (hi : 0 < d i) : isP i :=
  by_contra fun hni ↦ (h.d_nonpos_of_not_isP i hni).not_gt hi

/-- Negative eigenvalue indices of `Zbar` lie in `¬ isP`. -/
theorem StandardSdp.IsAlignedDiag.not_isP_of_neg {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (h : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) {i : n} (hi : d i < 0) : ¬ isP i :=
  fun hpi ↦ (h.d_nonneg_of_isP i hpi).not_gt hi

/-- Under alignment, `Zbar.posPart` belongs to `P.primalOptSet`. -/
theorem StandardSdp.IsAlignedDiag.Xbar_mem_primalOptSet {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (h : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) : Zbar.posPart ∈ P.primalOptSet :=
  ((P.mem_diffOptSet_iff_posPart_negPart h.sigma_pos Zbar).mp h.Zbar_mem).1

/-- Under alignment, `σ⁻¹ • (-Zbar.negPart)` belongs to `P.dualOptSet`. -/
theorem StandardSdp.IsAlignedDiag.Sbar_mem_dualOptSet {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (h : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) : σ⁻¹ • (-Zbar.negPart) ∈ P.dualOptSet :=
  ((P.mem_diffOptSet_iff_posPart_negPart h.sigma_pos Zbar).mp h.Zbar_mem).2

/-- Reduction to aligned strict-complementarity coordinates: for any SDP satisfying
`P.HasStrictComplementarity`, `0 < σ`, and `Zbar ∈ P.diffOptSet σ`, there exists an orthogonal
congruence `Q` aligning `(isP, ¬ isP)` and diagonalizing `Zbar` simultaneously. -/
theorem StandardSdp.exists_orth_isAlignedDiag (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ) {Zbar : SymmFrobenius n}
    (hZbar : Zbar ∈ P.diffOptSet σ) :
    ∃ (Q : orthogonalGroup n ℝ) (Xsc' Ssc' : SymmFrobenius n) (isP : n → Prop) (d : n → ℝ),
      (P.conjOrth Q).IsAlignedDiag σ (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) Xsc' Ssc' isP d := by
  classical
  obtain ⟨hsurj, Xsc, ysc, Ssc, hKkt, hpd⟩ := hSC
  obtain ⟨Q₁, dsc, hZsc_eq⟩ := exists_conjOrth_eq_diagSymm (Xsc - σ • Ssc)
  set P₁ := P.conjOrth Q₁
  set Xsc₁ := arxiv_2602_20103.conjOrth Q₁⁻¹ Xsc
  set Ssc₁ := arxiv_2602_20103.conjOrth Q₁⁻¹ Ssc
  set Zbar₁ := arxiv_2602_20103.conjOrth Q₁⁻¹ Zbar
  have hZsc₁ : Xsc₁ - σ • Ssc₁ = diagSymm dsc := by
    simpa [Xsc₁, Ssc₁, conjOrth_sub, conjOrth_smul] using
      congrArg (arxiv_2602_20103.conjOrth Q₁⁻¹) hZsc_eq
  have hXsc₁Mem : Xsc₁ ∈ P₁.primalOptSet := (P.mem_primalOptSet_conjOrth_iff Q₁ Xsc₁).mpr <| by
    simpa [Xsc₁] using (P.mem_primalOptSet_iff Xsc).mpr ⟨ysc, Ssc, hKkt⟩
  have hSsc₁Mem : Ssc₁ ∈ P₁.dualOptSet := (P.mem_dualOptSet_conjOrth_iff Q₁ Ssc₁).mpr <| by
    simpa [Ssc₁] using (P.mem_dualOptSet_iff Ssc).mpr ⟨Xsc, ysc, hKkt⟩
  have hZbar₁Mem : Zbar₁ ∈ P₁.diffOptSet σ :=
    (P.mem_diffOptSet_conjOrth_iff Q₁ σ Zbar₁).mpr (by simpa [Zbar₁] using hZbar)
  obtain ⟨hXsc₁_pos, hSsc₁_neg⟩ := P₁.diffOptSet_recover_primal_dual hσ hXsc₁Mem hSsc₁Mem
  have hXsc₁_diag : Xsc₁ = diagSymm (fun i ↦ max (dsc i) 0) := by
    rw [← hXsc₁_pos, hZsc₁, posPart_diagSymm]
  have hSsc₁_diag : Ssc₁ = diagSymm (fun i ↦ σ⁻¹ * max (-dsc i) 0) := by
    have h1 : Ssc₁ = σ⁻¹ • (-diagSymm (fun i ↦ min (dsc i) 0)) := by
      rw [← negPart_diagSymm, ← hZsc₁, hSsc₁_neg, neg_neg, inv_smul_smul₀ hσ.ne']
    rw [h1]; refine SymmFrobenius.toMatrix_injective ?_; ext i j
    simp only [map_smul, map_neg, toMatrix_diagSymm, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; congr 1
      rcases le_total (dsc i) 0 with h | h
      · rw [min_eq_left h, max_eq_left (neg_nonneg.mpr h)]
      · rw [min_eq_right h, max_eq_right (neg_nonpos.mpr h), neg_zero]
    · simp [hij]
  have hdsc_ne : ∀ i : n, dsc i ≠ 0 := by
    have hsum_eq : Xsc₁ + Ssc₁ = arxiv_2602_20103.conjOrth Q₁⁻¹ (Xsc + Ssc) := by
      rw [conjOrth_add]
    have hpd₁ : (Matrix.diagonal fun i ↦ max (dsc i) 0 + σ⁻¹ * max (-dsc i) 0).PosDef := by
      have heq : (Xsc₁ + Ssc₁).toMatrix =
          Matrix.diagonal fun i ↦ max (dsc i) 0 + σ⁻¹ * max (-dsc i) 0 := by
        rw [map_add, hXsc₁_diag, hSsc₁_diag, toMatrix_diagSymm, toMatrix_diagSymm]
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [← heq, hsum_eq, posDef_conjOrth_iff, map_add]; exact hpd
    rw [Matrix.posDef_diagonal_iff] at hpd₁; intro i hi; have hlt := hpd₁ i; simp [hi] at hlt
  let isP : n → Prop := fun i ↦ 0 < dsc i
  have hXsc₁_pd : (principalSubmatrix isP Xsc₁).toMatrix.PosDef := by
    rw [hXsc₁_diag]
    exact posDef_principalSubmatrix_diagSymm _ fun i hi ↦ lt_of_lt_of_le hi (le_max_left _ _)
  have hXsc₁_zero : ∀ i j, (¬ isP i ∨ ¬ isP j) → Xsc₁.toMatrix i j = 0 := fun i j hij ↦ by
    rw [hXsc₁_diag, toMatrix_diagSymm, Matrix.diagonal_apply]
    by_cases h1 : i = j
    · subst h1; simp [max_eq_right (not_lt.mp (hij.elim id id))]
    · simp [h1]
  have hSsc₁_pd : (principalSubmatrix (fun i ↦ ¬ isP i) Ssc₁).toMatrix.PosDef := by
    rw [hSsc₁_diag]
    refine posDef_principalSubmatrix_diagSymm _ fun i hi ↦
      mul_pos (inv_pos.mpr hσ) (lt_of_lt_of_le ?_ (le_max_left _ _))
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hi) (hdsc_ne i))
  have hSsc₁_zero : ∀ i j, (isP i ∨ isP j) → Ssc₁.toMatrix i j = 0 := fun i j hij ↦ by
    rw [hSsc₁_diag, toMatrix_diagSymm, Matrix.diagonal_apply]
    by_cases h1 : i = j
    · subst h1; simp [max_eq_right (neg_nonpos.mpr (hij.elim id id).le)]
    · simp [h1]
  have hZbar₁_blk : ∀ i j, decide (isP i) ≠ decide (isP j) → Zbar₁.toMatrix i j = 0 := by
    obtain ⟨Xbar₁, hXbar₁, Sbar₁, hSbar₁, hZeq⟩ := (P₁.mem_diffOptSet_iff σ Zbar₁).mp hZbar₁Mem
    intro i j hij; rw [hZeq, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply]
    have hcases : (¬ isP i ∨ ¬ isP j) ∧ (isP i ∨ isP j) := by
      by_cases hi : isP i <;> by_cases hj : isP j <;> simp [hi, hj] at hij ⊢
    rw [primal_zero_of_dual_posDef_block hXbar₁ hSsc₁Mem hSsc₁_pd hSsc₁_zero hcases.1,
      dual_zero_of_primal_posDef_block hXsc₁Mem hSbar₁ hXsc₁_pd hXsc₁_zero hcases.2,
      smul_zero, sub_self]
  obtain ⟨Q₂, d, hQ₂_blk, hZbar₁_diag⟩ :=
    exists_blockDiag_conjOrth_eq_diagSymm (fun i ↦ decide (isP i)) Zbar₁ hZbar₁_blk
  have hQ₂inv_blk : ∀ i j, decide (isP i) ≠ decide (isP j) → (Q₂⁻¹).1 i j = 0 := fun i j hij ↦ by
    rw [orth_inv_val, Matrix.transpose_apply]; exact hQ₂_blk j i hij.symm
  have hQ₂inv_not : ∀ i j, decide (¬ isP i) ≠ decide (¬ isP j) → (Q₂⁻¹).1 i j = 0 := fun i j h ↦
    hQ₂inv_blk i j (by by_cases hi : isP i <;> by_cases hj : isP j <;> simp [hi, hj] at h ⊢)
  let Q : orthogonalGroup n ℝ := Q₁ * Q₂
  let Xsc' := arxiv_2602_20103.conjOrth Q₂⁻¹ Xsc₁
  let Ssc' := arxiv_2602_20103.conjOrth Q₂⁻¹ Ssc₁
  have hP_eq : P.conjOrth Q = P₁.conjOrth Q₂ := (P.conjOrth_mul Q₁ Q₂).symm
  have hZ_eq : arxiv_2602_20103.conjOrth Q⁻¹ Zbar = diagSymm d := by
    rw [show Q⁻¹ = Q₂⁻¹ * Q₁⁻¹ from mul_inv_rev Q₁ Q₂, arxiv_2602_20103.conjOrth_mul]
    simpa [Zbar₁] using congrArg (arxiv_2602_20103.conjOrth Q₂⁻¹) hZbar₁_diag
  have hXsc'_mem : Xsc' ∈ (P.conjOrth Q).primalOptSet := by
    rw [hP_eq, P₁.mem_primalOptSet_conjOrth_iff]; simpa [Xsc'] using hXsc₁Mem
  have hSsc'_mem : Ssc' ∈ (P.conjOrth Q).dualOptSet := by
    rw [hP_eq, P₁.mem_dualOptSet_conjOrth_iff]; simpa [Ssc'] using hSsc₁Mem
  have hZ_mem : arxiv_2602_20103.conjOrth Q⁻¹ Zbar ∈ (P.conjOrth Q).diffOptSet σ :=
    (P.mem_diffOptSet_conjOrth_iff Q σ _).mpr (by simpa using hZbar)
  obtain ⟨hXsc'_pd, hXsc'_zero⟩ := blockDiag_conjOrth_preserves_block hQ₂inv_blk hXsc₁_pd hXsc₁_zero
  obtain ⟨hSsc'_pd, hSsc'_zero'⟩ := blockDiag_conjOrth_preserves_block hQ₂inv_not hSsc₁_pd
    (fun a b hab ↦ hSsc₁_zero a b (hab.imp not_not.mp not_not.mp))
  have hSsc'_zero : ∀ i j, (isP i ∨ isP j) → Ssc'.toMatrix i j = 0 := fun i j hij ↦
    hSsc'_zero' i j (hij.imp not_not.mpr not_not.mpr)
  have hZ_split := ((P.conjOrth Q).mem_diffOptSet_iff_posPart_negPart hσ _).mp hZ_mem
  rw [hZ_eq, posPart_diagSymm, negPart_diagSymm] at hZ_split
  have hd_nonneg : ∀ i, isP i → 0 ≤ d i := fun i hpi ↦ by
    have h0 := dual_zero_of_primal_posDef_block hXsc'_mem hZ_split.2 hXsc'_pd hXsc'_zero
      (i := i) (j := i) (Or.inl hpi)
    simp only [map_smul, map_neg, toMatrix_diagSymm, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul, mul_eq_zero, inv_eq_zero, hσ.ne', false_or,
      neg_eq_zero] at h0
    exact min_eq_right_iff.mp h0
  have hd_nonpos : ∀ i, ¬ isP i → d i ≤ 0 := fun i hni ↦ by
    have h0 := primal_zero_of_dual_posDef_block hZ_split.1 hSsc'_mem hSsc'_pd hSsc'_zero
      (i := i) (j := i) (Or.inl hni)
    simp only [toMatrix_diagSymm, Matrix.diagonal_apply_eq] at h0
    exact max_eq_right_iff.mp h0
  exact ⟨Q, Xsc', Ssc', isP, d,
    ⟨(P.surjective_A_conjOrth_iff Q).mpr hsurj, hσ, hXsc'_mem, hSsc'_mem, hZ_eq, hZ_mem,
      hd_nonneg, hd_nonpos, hXsc'_pd, hXsc'_zero, hSsc'_pd, hSsc'_zero⟩⟩

end CongruenceAndAlignment

end Papers.arxiv_2602_20103
