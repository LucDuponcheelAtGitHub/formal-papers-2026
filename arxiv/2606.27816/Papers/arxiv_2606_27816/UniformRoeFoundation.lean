module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Manuilov, "On ideals in the
   semilattice of coarse equivalence classes of metrics", arXiv:2606.27816v1,
   https://arxiv.org/abs/2606.27816v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Coarse.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Operator-Algebraic Foundation for Uniform Roe Algebras on Coarse Spaces

This module develops the operator-algebraic theory of uniform Roe $C^*$-algebras
$C^*_u(X, \mathcal{E})$ acting on the canonical complex Hilbert space $\ell^2(X)$
(`CoarseSpace.L2Space X`) for an arbitrary coarse space `(X, ℰ)` (`CoarseSpace X`), formalized in
standard Lean axioms.

Given any type `X`, we equip `L2Space X := lp (fun _ : X ↦ ℂ) 2` with the standard point-mass
orthonormal vectors `CoarseSpace.deltaBasis` and associate to each bounded linear operator
`T : L2Space X →L[ℂ] L2Space X` its matrix coefficients
`CoarseSpace.matrixEntry T x y = ⟨δ_x, T δ_y⟩` and relational support
`CoarseSpace.operatorSupport T = {(x, y) | T_{xy} ≠ 0}`. Using the relational calculus of
`operatorSupport` under addition, scalar multiplication, adjoints, and operator composition (via
unconditional `HasSum` matrix multiplication on $\ell^2(X)$), we construct:

1. The **algebraic uniform Roe $^*$-algebra** `CoarseSpace.algUniformRoe X c` of bounded operators
   with `c`-controlled support, as a unital `StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X)`.
2. The **uniform Roe $C^*$-algebra** `CoarseSpace.uniformRoe X c`, defined as the norm-topological
   closure of `algUniformRoe X c` inside `L2Space X →L[ℂ] L2Space X`, together with its canonical
   `CStarAlgebra` instance (`CoarseSpace.instCStarAlgebraUniformRoe`).
3. **Directed colimit / supremum formulas** (`CoarseSpace.isControlled_sSup_of_directedOn`,
   `CoarseSpace.algUniformRoe_sSup_of_directedOn`, `CoarseSpace.uniformRoe_sSup_of_directedOn`),
   identifying the uniform Roe algebra of a directed supremum of coarse structures with the norm
   closure of the union of the constituent uniform Roe algebras.
4. **Partial-bijection operators and order-faithfulness on pseudometrics**
   (`CoarseSpace.partialBijectionOp`, `CoarseSpace.partialBijectionOp_notMem_uniformRoe`,
   `CoarseSpace.uniformRoe_le_ofPseudoMetricSpace_iff`,
   `CoarseSpace.uniformRoe_ofPseudoMetricSpace_le_iff`), proving that for any two pseudometric
   structures `m₁, m₂` on `X`, the uniform Roe inclusion
   `uniformRoe X (ofPseudoMetricSpace m₁) ≤ uniformRoe X (ofPseudoMetricSpace m₂)` holds if and only
   if `ofPseudoMetricSpace m₁ ≤ ofPseudoMetricSpace m₂`.

## Main declarations

- Hilbert basis & matrix entries: `CoarseSpace.L2Space`, `CoarseSpace.deltaBasis`,
  `CoarseSpace.norm_deltaBasis`, `CoarseSpace.inner_deltaBasis`, `CoarseSpace.matrixEntry`,
  `CoarseSpace.matrixEntry_star`, `CoarseSpace.norm_matrixEntry_le`,
  `CoarseSpace.hasSum_matrixEntry_mul`, `CoarseSpace.ext_matrixEntry`.
- Operator support & uniform Roe $C^*$-algebras: `CoarseSpace.operatorSupport`,
  `CoarseSpace.operatorSupport_star`, `CoarseSpace.operatorSupport_mul_subset`,
  `CoarseSpace.algUniformRoe`, `CoarseSpace.uniformRoe`, `CoarseSpace.isClosed_uniformRoe`,
  `CoarseSpace.instCStarAlgebraUniformRoe`, `CoarseSpace.algUniformRoe_mono`,
  `CoarseSpace.uniformRoe_mono`.
- Directed suprema of coarse structures: `CoarseSpace.isControlled_sSup_of_directedOn`,
  `CoarseSpace.coe_algUniformRoe_sSup_of_directedOn`,
  `CoarseSpace.algUniformRoe_sSup_of_directedOn`,
  `CoarseSpace.coe_uniformRoe_sSup_of_directedOn`,
  `CoarseSpace.uniformRoe_sSup_of_directedOn`.
- Partial-bijection operators & metric Roe order-faithfulness:
  `CoarseSpace.partialBijectionOp`, `CoarseSpace.norm_partialBijectionOp_le`,
  `CoarseSpace.matrixEntry_partialBijectionOp`, `CoarseSpace.operatorSupport_partialBijectionOp`,
  `CoarseSpace.partialBijectionOp_notMem_uniformRoe`,
  `CoarseSpace.uniformRoe_le_ofPseudoMetricSpace_iff`,
  `CoarseSpace.uniformRoe_ofPseudoMetricSpace_le_iff`,
  `CoarseSpace.uniformRoe_ofPseudoMetricSpace_eq_iff`,
  `CoarseSpace.uniformRoe_ofPseudoMetricSpace_lt_iff`,
  `CoarseSpace.uniformRoe_bot_lt_ofPseudoMetricSpace_nat`.

## Source correspondence

Adapted from Section 5 ("Uniform Roe algebras for ideals") of Vladimir Manuilov,
*On ideals in the semilattice of coarse equivalence classes of metrics*, `arXiv:2606.27816v1`:

- Standard point-mass basis $\{\delta_x\}_{x \in X}$ of $\ell^2(X)$, matrix coefficients
  $T_{xy} = \langle \delta_x, T \delta_y \rangle$, support relation $\mathrm{supp}(T)$, algebraic
  uniform Roe algebra $\mathbb{C}_u[X, \mathcal{E}]$, and uniform Roe $C^*$-algebra
  $C^*_u(X, \mathcal{E})$ for a coarse structure $\mathcal{E}$:
  `CoarseSpace.L2Space`, `CoarseSpace.deltaBasis`, `CoarseSpace.matrixEntry`,
  `CoarseSpace.operatorSupport`, `CoarseSpace.algUniformRoe`, `CoarseSpace.uniformRoe`,
  `CoarseSpace.instCStarAlgebraUniformRoe`.
- Monotonicity of $C^*_u(X, -)$ and order-faithfulness on metric coarse structures (used in the
  proof of Proposition 5.1 in Section 5):
  `CoarseSpace.algUniformRoe_mono`, `CoarseSpace.uniformRoe_mono`,
  `CoarseSpace.partialBijectionOp`, `CoarseSpace.partialBijectionOp_notMem_uniformRoe`,
  `CoarseSpace.uniformRoe_le_ofPseudoMetricSpace_iff`,
  `CoarseSpace.uniformRoe_ofPseudoMetricSpace_le_iff`,
  `CoarseSpace.uniformRoe_ofPseudoMetricSpace_eq_iff`,
  `CoarseSpace.uniformRoe_ofPseudoMetricSpace_lt_iff`.
- Directed union of coarse structures and direct-limit / norm-closure identification of
  $\mathbb{C}_u[X, \sup \mathcal{S}]$ and $C^*_u(X, \sup \mathcal{S})$ (Section 5, Proposition 5.2):
  `CoarseSpace.isControlled_sSup_of_directedOn`,
  `CoarseSpace.coe_algUniformRoe_sSup_of_directedOn`,
  `CoarseSpace.algUniformRoe_sSup_of_directedOn`,
  `CoarseSpace.coe_uniformRoe_sSup_of_directedOn`,
  `CoarseSpace.uniformRoe_sSup_of_directedOn`.
-/

public section

open Set Filter CoarseSpace
open scoped SetRel NNReal ENNReal ComplexConjugate

namespace Papers.arxiv_2606_27816

namespace CoarseSpace

/-! ### 1. Standard basis vectors and operator matrix entries on `ℓ²(X)` -/

/-- The canonical complex Hilbert space `ℓ²(X) := lp (fun _ : X ↦ ℂ) 2` of square-summable
functions on `X`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev L2Space (X : Type*) := lp (fun _ : X ↦ ℂ) 2

section BasisAndMatrixEntries

variable {X : Type*}

/-- The point-mass basis vector `δ_x ∈ ℓ²(X)`, taking value `1` at `x` and `0` elsewhere. -/
@[nolint defsWithUnderscore]
noncomputable def deltaBasis (x : X) : L2Space X := by
  classical exact lp.single 2 x (1 : ℂ)

/-- Coordinate evaluation of `deltaBasis x` at `y : X`. -/
@[simp, grind =] theorem deltaBasis_apply (x y : X) :
    (deltaBasis x : X → ℂ) y = @ite ℂ (y = x) (Classical.propDecidable _) 1 0 := by
  classical
  change lp.single (E := fun _ : X ↦ ℂ) 2 x (1 : ℂ) y = _
  rw [lp.single_apply, Pi.single_apply]

/-- Every point-mass vector `deltaBasis x` has unit `ℓ²`-norm. -/
@[simp, grind =] theorem norm_deltaBasis (x : X) : ‖deltaBasis x‖ = 1 := by
  classical
  change ‖lp.single (E := fun _ : X ↦ ℂ) 2 x (1 : ℂ)‖ = 1
  rw [lp.norm_single zero_lt_two, norm_one]

/-- Every point-mass vector `deltaBasis x` is nonzero in `ℓ²(X)`. -/
@[simp] theorem deltaBasis_ne_zero (x : X) : deltaBasis x ≠ 0 := by
  intro h
  have hnorm : ‖deltaBasis x‖ = 0 := by rw [h, norm_zero]
  rw [norm_deltaBasis] at hnorm
  exact one_ne_zero hnorm

/-- Inner product of `deltaBasis x` on the left extracts the `x`-th coordinate of `f ∈ ℓ²(X)`. -/
@[simp, grind =] theorem inner_deltaBasis_left (x : X) (f : L2Space X) :
    inner ℂ (deltaBasis x) f = f x := by
  classical
  change inner ℂ (lp.single (E := fun _ : X ↦ ℂ) 2 x (1 : ℂ)) f = f x
  rw [lp.inner_single_left]
  simp

/-- Inner product of `deltaBasis x` on the right extracts the conjugate `x`-th coordinate of
`f ∈ ℓ²(X)`. -/
@[simp, grind =] theorem inner_deltaBasis_right (f : L2Space X) (x : X) :
    inner ℂ f (deltaBasis x) = starRingEnd ℂ (f x) := by
  rw [← inner_conj_symm, inner_deltaBasis_left]

/-- Orthonormality of the point-mass basis `{deltaBasis x}_{x ∈ X}` in `ℓ²(X)`. -/
theorem inner_deltaBasis (x y : X) :
    inner ℂ (deltaBasis x) (deltaBasis y) =
      @ite ℂ (x = y) (Classical.propDecidable _) 1 0 := by
  rw [inner_deltaBasis_left, deltaBasis_apply]

/-- The `(x, y)` matrix coefficient `⟨δ_x, T δ_y⟩` of a bounded operator
`T : L2Space X →L[ℂ] L2Space X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def matrixEntry (T : L2Space X →L[ℂ] L2Space X) (x y : X) : ℂ :=
  inner ℂ (deltaBasis x) (T (deltaBasis y))

theorem matrixEntry_def (T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    matrixEntry T x y = inner ℂ (deltaBasis x) (T (deltaBasis y)) := rfl

/-- Equivalent coordinate formula for `matrixEntry T x y` as `(T (deltaBasis y)) x`. -/
theorem matrixEntry_eq_apply (T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    matrixEntry T x y = (T (deltaBasis y) : X → ℂ) x :=
  inner_deltaBasis_left x (T (deltaBasis y))

@[simp, grind =] theorem matrixEntry_zero (x y : X) :
    matrixEntry (0 : L2Space X →L[ℂ] L2Space X) x y = 0 := by
  simp [matrixEntry_def]

/-- Matrix entries of the identity operator `1` on `ℓ²(X)` form the Kronecker delta. -/
theorem matrixEntry_one (x y : X) :
    matrixEntry (1 : L2Space X →L[ℂ] L2Space X) x y =
      @ite ℂ (x = y) (Classical.propDecidable _) 1 0 := by
  rw [matrixEntry_def, one_apply_eq_self, inner_deltaBasis]

@[simp, grind =] theorem matrixEntry_one_self (x : X) :
    matrixEntry (1 : L2Space X →L[ℂ] L2Space X) x x = 1 := by
  simp [matrixEntry_one]

theorem matrixEntry_one_of_ne {x y : X} (h : x ≠ y) :
    matrixEntry (1 : L2Space X →L[ℂ] L2Space X) x y = 0 := by
  simp [matrixEntry_one, h]

@[simp, grind =] theorem matrixEntry_add (S T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    matrixEntry (S + T) x y = matrixEntry S x y + matrixEntry T x y := by
  rw [matrixEntry_def, add_apply, inner_add_right]
  rfl

@[simp, grind =] theorem matrixEntry_neg (T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    matrixEntry (-T) x y = -matrixEntry T x y := by
  rw [matrixEntry_def, neg_apply, inner_neg_right]
  rfl

@[simp, grind =] theorem matrixEntry_sub (S T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    matrixEntry (S - T) x y = matrixEntry S x y - matrixEntry T x y := by
  rw [matrixEntry_def, sub_apply, inner_sub_right]
  rfl

@[simp, grind =] theorem matrixEntry_smul (c : ℂ) (T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    matrixEntry (c • T) x y = c * matrixEntry T x y := by
  rw [matrixEntry_def, smul_apply, inner_smul_right]
  rfl

/-- Matrix entries of the Hilbert-space adjoint `star T` equal conjugate-transposed entries of
`T`. -/
@[simp, grind =] theorem matrixEntry_star (T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    matrixEntry (star T) x y = starRingEnd ℂ (matrixEntry T y x) := by
  rw [matrixEntry_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl

/-- Every matrix entry of `T` is bounded in modulus by the operator norm `‖T‖`. -/
theorem norm_matrixEntry_le (T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    ‖matrixEntry T x y‖ ≤ ‖T‖ := by
  calc
    ‖matrixEntry T x y‖ = ‖inner ℂ (deltaBasis x) (T (deltaBasis y))‖ := rfl
    _ ≤ ‖deltaBasis x‖ * ‖T (deltaBasis y)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖T‖ * ‖deltaBasis y‖) := by
      rw [norm_deltaBasis]
      gcongr
      exact T.le_opNorm (deltaBasis y)
    _ = ‖T‖ := by rw [norm_deltaBasis, mul_one, one_mul]

/-- Unconditional `HasSum` matrix multiplication formula for the composition `S * T` of two bounded
operators on `ℓ²(X)`. -/
theorem hasSum_matrixEntry_mul (S T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    HasSum (fun z : X ↦ matrixEntry S x z * matrixEntry T z y) (matrixEntry (S * T) x y) := by
  have hsum := lp.hasSum_inner (𝕜 := ℂ) (S.adjoint (deltaBasis x)) (T (deltaBasis y))
  have hval : inner ℂ (S.adjoint (deltaBasis x)) (T (deltaBasis y)) = matrixEntry (S * T) x y := by
    rw [S.adjoint_inner_left]
    rfl
  rw [hval] at hsum
  refine hsum.congr_fun fun z ↦ ?_
  have hzS : (S.adjoint (deltaBasis x) : X → ℂ) z = starRingEnd ℂ (matrixEntry S x z) := by
    rw [← inner_deltaBasis_left, S.adjoint_inner_right, ← inner_conj_symm]
    rfl
  have hzT : (T (deltaBasis y) : X → ℂ) z = matrixEntry T z y :=
    (matrixEntry_eq_apply T z y).symm
  rw [hzS, hzT]
  simp [mul_comm]

/-- Series representation of the matrix entries of `S * T`. -/
theorem matrixEntry_mul (S T : L2Space X →L[ℂ] L2Space X) (x y : X) :
    matrixEntry (S * T) x y = ∑' z : X, matrixEntry S x z * matrixEntry T z y :=
  (hasSum_matrixEntry_mul S T x y).tsum_eq.symm

/-- Two bounded operators on `ℓ²(X)` are equal if all of their matrix entries coincide. -/
theorem ext_matrixEntry {S T : L2Space X →L[ℂ] L2Space X}
    (h : ∀ x y : X, matrixEntry S x y = matrixEntry T x y) : S = T := by
  classical
  refine lp.ext_continuousLinearMap (by simp : (2 : ℝ≥0∞) ≠ ⊤) fun y ↦ ?_
  have hsingle : lp.single (E := fun _ : X ↦ ℂ) 2 y (1 : ℂ) = deltaBasis y := by
    unfold deltaBasis
    congr
  ext x
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, hsingle,
    ← matrixEntry_eq_apply, h x y]

end BasisAndMatrixEntries

/-! ### 2. Operator support, algebraic uniform Roe algebra, and uniform Roe $C^*$-algebra -/

section UniformRoeAlgebra

variable {X : Type*}

/-- The matrix-entry support relation `{(x, y) ∈ X × X | matrixEntry T x y ≠ 0}` of a bounded
operator `T` on `ℓ²(X)`. -/
@[expose, nolint defsWithUnderscore]
def operatorSupport (T : L2Space X →L[ℂ] L2Space X) : SetRel X X :=
  {p : X × X | matrixEntry T p.1 p.2 ≠ 0}

theorem operatorSupport_def (T : L2Space X →L[ℂ] L2Space X) :
    operatorSupport T = {p : X × X | matrixEntry T p.1 p.2 ≠ 0} := rfl

@[simp, grind =] theorem mem_operatorSupport_iff {T : L2Space X →L[ℂ] L2Space X} {p : X × X} :
    p ∈ operatorSupport T ↔ matrixEntry T p.1 p.2 ≠ 0 := Iff.rfl

/-- The support of the zero operator is empty. -/
@[simp, grind =] theorem operatorSupport_zero :
    operatorSupport (0 : L2Space X →L[ℂ] L2Space X) = ∅ := by
  ext p
  simp

/-- The support of the identity operator `1` on `ℓ²(X)` equals the diagonal `SetRel.id`. -/
@[simp, grind =] theorem operatorSupport_one :
    operatorSupport (1 : L2Space X →L[ℂ] L2Space X) = SetRel.id := by
  ext ⟨x, y⟩
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [matrixEntry_one_of_ne hxy, SetRel.mem_id, hxy]

/-- The support of the identity operator `1` is contained in `SetRel.id`. -/
theorem operatorSupport_one_subset :
    operatorSupport (1 : L2Space X →L[ℂ] L2Space X) ⊆ SetRel.id :=
  operatorSupport_one.subset

/-- Subadditivity of `operatorSupport`: `supp(S + T) ⊆ supp(S) ∪ supp(T)`. -/
theorem operatorSupport_add_subset (S T : L2Space X →L[ℂ] L2Space X) :
    operatorSupport (S + T) ⊆ operatorSupport S ∪ operatorSupport T := by
  intro ⟨x, y⟩ hxy
  rw [mem_operatorSupport_iff, matrixEntry_add] at hxy
  by_contra hnot
  rw [mem_union, not_or, mem_operatorSupport_iff, mem_operatorSupport_iff, not_not, not_not] at hnot
  exact hxy (by rw [hnot.1, hnot.2, add_zero])

@[simp, grind =] theorem operatorSupport_neg (T : L2Space X →L[ℂ] L2Space X) :
    operatorSupport (-T) = operatorSupport T := by
  ext ⟨x, y⟩
  simp

theorem operatorSupport_sub_subset (S T : L2Space X →L[ℂ] L2Space X) :
    operatorSupport (S - T) ⊆ operatorSupport S ∪ operatorSupport T := by
  rw [sub_eq_add_neg, ← operatorSupport_neg T]
  exact operatorSupport_add_subset S (-T)

/-- Scalar multiplication shrinks or preserves `operatorSupport`. -/
theorem operatorSupport_smul_subset (c : ℂ) (T : L2Space X →L[ℂ] L2Space X) :
    operatorSupport (c • T) ⊆ operatorSupport T := by
  intro ⟨x, y⟩ hxy
  rw [mem_operatorSupport_iff, matrixEntry_smul] at hxy
  exact right_ne_zero_of_mul hxy

theorem operatorSupport_algebraMap_subset (c : ℂ) :
    operatorSupport (algebraMap ℂ (L2Space X →L[ℂ] L2Space X) c) ⊆ SetRel.id := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (operatorSupport_smul_subset c 1).trans operatorSupport_one_subset

/-- The support of the adjoint `star T` is the relational inverse `(operatorSupport T).inv`. -/
@[simp, grind =] theorem operatorSupport_star (T : L2Space X →L[ℂ] L2Space X) :
    operatorSupport (star T) = (operatorSupport T).inv := by
  ext ⟨x, y⟩
  change matrixEntry (star T) x y ≠ 0 ↔ matrixEntry T y x ≠ 0
  rw [matrixEntry_star, map_ne_zero]

/-- Relational submultiplicativity of `operatorSupport`:
`supp(S * T) ⊆ supp(S) ○ supp(T)`. -/
theorem operatorSupport_mul_subset (S T : L2Space X →L[ℂ] L2Space X) :
    operatorSupport (S * T) ⊆ operatorSupport S ○ operatorSupport T := by
  intro ⟨x, y⟩ hxy
  rw [mem_operatorSupport_iff] at hxy
  by_contra hnot
  have hzero : ∀ z : X, matrixEntry S x z * matrixEntry T z y = 0 := fun z ↦ by
    by_cases hS : matrixEntry S x z = 0
    · rw [hS, zero_mul]
    · have hT : matrixEntry T z y = 0 := by
        by_contra hT
        exact hnot ⟨z, hS, hT⟩
      rw [hT, mul_zero]
  have hsum : HasSum (fun z : X ↦ matrixEntry S x z * matrixEntry T z y) 0 := by
    simp_rw [hzero]
    exact hasSum_zero
  exact hxy ((hasSum_matrixEntry_mul S T x y).unique hsum)

/-- The **algebraic uniform Roe $^*$-algebra** $\mathbb{C}_u[X, \mathcal{E}]$ of a coarse space
`(X, c)`, consisting of all bounded operators `T : L2Space X →L[ℂ] L2Space X` whose matrix-entry
support `operatorSupport T` is controlled in `c`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def algUniformRoe (X : Type*) (c : CoarseSpace X) :
    StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X) where
  carrier := {T : L2Space X →L[ℂ] L2Space X | @IsControlled X c (operatorSupport T)}
  mul_mem' {S T} hS hT :=
    (@IsControlled.comp X c _ _ hS hT).mono (operatorSupport_mul_subset S T)
  one_mem' := (@isControlled_id X c).mono operatorSupport_one_subset
  add_mem' {S T} hS hT :=
    (@IsControlled.union X c _ _ hS hT).mono (operatorSupport_add_subset S T)
  zero_mem' := by
    change @IsControlled X c (operatorSupport 0)
    rw [operatorSupport_zero]
    exact @isControlled_empty X c
  algebraMap_mem' r := (@isControlled_id X c).mono (operatorSupport_algebraMap_subset r)
  star_mem' {T} hT := by
    change @IsControlled X c (operatorSupport (star T))
    rw [operatorSupport_star]
    exact @IsControlled.inv X c _ hT

@[simp, grind =] theorem mem_algUniformRoe_iff {c : CoarseSpace X}
    {T : L2Space X →L[ℂ] L2Space X} :
    T ∈ algUniformRoe X c ↔ @IsControlled X c (operatorSupport T) := Iff.rfl

theorem coe_algUniformRoe (X : Type*) (c : CoarseSpace X) :
    (algUniformRoe X c : Set (L2Space X →L[ℂ] L2Space X)) =
      {T | @IsControlled X c (operatorSupport T)} := rfl

/-- Monotonicity of `algUniformRoe` with respect to refinement of coarse structures. -/
@[mono, gcongr] theorem algUniformRoe_mono {c₁ c₂ : CoarseSpace X} (h : c₁ ≤ c₂) :
    algUniformRoe X c₁ ≤ algUniformRoe X c₂ :=
  fun _ hT ↦ h hT

@[simp] theorem algUniformRoe_top (X : Type*) : algUniformRoe X ⊤ = ⊤ :=
  eq_top_iff.mpr fun T _ ↦ isControlled_top (operatorSupport T)

/-- The **uniform Roe $C^*$-algebra** $C^*_u(X, \mathcal{E})$ of a coarse space `(X, c)`, defined
as the norm-topological closure of `algUniformRoe X c` inside `L2Space X →L[ℂ] L2Space X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformRoe (X : Type*) (c : CoarseSpace X) :
    StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X) :=
  (algUniformRoe X c).topologicalClosure

theorem uniformRoe_def (X : Type*) (c : CoarseSpace X) :
    uniformRoe X c = (algUniformRoe X c).topologicalClosure := rfl

theorem coe_uniformRoe (X : Type*) (c : CoarseSpace X) :
    (uniformRoe X c : Set (L2Space X →L[ℂ] L2Space X)) =
      closure (algUniformRoe X c : Set (L2Space X →L[ℂ] L2Space X)) :=
  (algUniformRoe X c).topologicalClosure_coe

theorem mem_uniformRoe_iff {c : CoarseSpace X} {T : L2Space X →L[ℂ] L2Space X} :
    T ∈ uniformRoe X c ↔ T ∈ closure (algUniformRoe X c : Set (L2Space X →L[ℂ] L2Space X)) := by
  rw [← SetLike.mem_coe, coe_uniformRoe]

/-- The algebraic uniform Roe algebra is contained in the uniform Roe $C^*$-algebra. -/
theorem algUniformRoe_le_uniformRoe (X : Type*) (c : CoarseSpace X) :
    algUniformRoe X c ≤ uniformRoe X c :=
  (algUniformRoe X c).le_topologicalClosure

/-- The carrier of `uniformRoe X c` is norm-closed in `L2Space X →L[ℂ] L2Space X`. -/
theorem isClosed_uniformRoe (X : Type*) (c : CoarseSpace X) :
    IsClosed (uniformRoe X c : Set (L2Space X →L[ℂ] L2Space X)) :=
  (algUniformRoe X c).isClosed_topologicalClosure

/-- Typeclass instance registering that `(uniformRoe X c : Set _)` is norm-closed. -/
instance instIsClosedUniformRoe (X : Type*) (c : CoarseSpace X) :
    IsClosed (uniformRoe X c : Set (L2Space X →L[ℂ] L2Space X)) :=
  isClosed_uniformRoe X c

/-- Canonical complex $C^*$-algebra structure on the uniform Roe algebra `uniformRoe X c`. -/
@[nolint defsWithUnderscore]
noncomputable instance instCStarAlgebraUniformRoe (X : Type*) (c : CoarseSpace X) :
    CStarAlgebra (uniformRoe X c) :=
  StarSubalgebra.cstarAlgebra (uniformRoe X c) (h_closed := isClosed_uniformRoe X c)

/-- Monotonicity of `uniformRoe` with respect to coarse structure inclusion. -/
@[mono, gcongr] theorem uniformRoe_mono {c₁ c₂ : CoarseSpace X} (h : c₁ ≤ c₂) :
    uniformRoe X c₁ ≤ uniformRoe X c₂ :=
  StarSubalgebra.topologicalClosure_mono (algUniformRoe_mono h)

@[simp] theorem uniformRoe_top (X : Type*) : uniformRoe X ⊤ = ⊤ :=
  top_unique <| algUniformRoe_top X ▸ algUniformRoe_le_uniformRoe X ⊤

end UniformRoeAlgebra

/-! ### 3. Directed suprema of coarse structures and uniform Roe algebras -/

section DirectedSuprema

variable {X : Type*}

/-- In the supremum `sSup S` of a nonempty directed family `S` of coarse structures on `X`, a
relation `E` is controlled if and only if it is controlled in some member `c ∈ S`. -/
theorem isControlled_sSup_of_directedOn {S : Set (CoarseSpace X)} (hS : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) {E : SetRel X X} :
    @IsControlled X (sSup S) E ↔ ∃ c ∈ S, @IsControlled X c E := by
  let P : Set (SetRel X X) := {F | ∃ c ∈ S, @IsControlled X c F}
  rcases hS with ⟨c₀, hc₀⟩
  let cSup : CoarseSpace X := CoarseSpace.ofIsControlled P
    ⟨c₀, hc₀, @isControlled_id X c₀⟩
    (fun _ _ ⟨c, hc, hF⟩ hGF ↦ ⟨c, hc, @IsControlled.mono X c _ _ hF hGF⟩)
    (fun _ _ ⟨c₁, hc₁, hF₁⟩ ⟨c₂, hc₂, hF₂⟩ ↦
      let ⟨c, hc, h₁, h₂⟩ := hdir c₁ hc₁ c₂ hc₂
      ⟨c, hc, @IsControlled.union X c _ _ (h₁ hF₁) (h₂ hF₂)⟩)
    (fun _ ⟨c, hc, hF⟩ ↦ ⟨c, hc, @IsControlled.inv X c _ hF⟩)
    (fun _ _ ⟨c₁, hc₁, hF₁⟩ ⟨c₂, hc₂, hF₂⟩ ↦
      let ⟨c, hc, h₁, h₂⟩ := hdir c₁ hc₁ c₂ hc₂
      ⟨c, hc, @IsControlled.comp X c _ _ (h₁ hF₁) (h₂ hF₂)⟩)
  have hEq : sSup S = cSup := le_antisymm
    (sSup_le fun c hc _ hF ↦ ⟨c, hc, hF⟩)
    (fun _ ⟨c, hc, hF⟩ ↦ le_sSup hc hF)
  rw [hEq]
  rfl

/-- Indexed version of `isControlled_sSup_of_directedOn` for a nonempty directed family
`f : ι → CoarseSpace X`. -/
theorem isControlled_iSup_of_directed {ι : Sort*} [Nonempty ι] {f : ι → CoarseSpace X}
    (hdir : Directed (· ≤ ·) f) {E : SetRel X X} :
    @IsControlled X (⨆ i, f i) E ↔ ∃ i, @IsControlled X (f i) E := by
  rw [iSup, isControlled_sSup_of_directedOn (range_nonempty f) (directedOn_range.mpr hdir)]
  simp

/-- Carrier-set union formula for the algebraic uniform Roe algebra of a nonempty directed supremum
of coarse structures. -/
theorem coe_algUniformRoe_sSup_of_directedOn {S : Set (CoarseSpace X)} (hS : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) :
    (algUniformRoe X (sSup S) : Set (L2Space X →L[ℂ] L2Space X)) =
      ⋃ c ∈ S, (algUniformRoe X c : Set (L2Space X →L[ℂ] L2Space X)) := by
  ext T
  simp only [SetLike.mem_coe, mem_algUniformRoe_iff, isControlled_sSup_of_directedOn hS hdir,
    mem_iUnion, exists_prop]

/-- Lattice supremum formula for the algebraic uniform Roe algebra of a nonempty directed supremum
of coarse structures. -/
theorem algUniformRoe_sSup_of_directedOn {S : Set (CoarseSpace X)} (hS : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) :
    algUniformRoe X (sSup S) = ⨆ c ∈ S, algUniformRoe X c := by
  refine le_antisymm ?_ (iSup₂_le fun c hc ↦ algUniformRoe_mono (le_sSup hc))
  intro T hT
  rcases (isControlled_sSup_of_directedOn hS hdir).mp hT with ⟨c, hc, hTc⟩
  exact le_biSup (fun c' ↦ algUniformRoe X c') hc hTc

/-- Carrier-set norm-closure formula for the uniform Roe $C^*$-algebra of a nonempty directed
supremum of coarse structures. -/
theorem coe_uniformRoe_sSup_of_directedOn {S : Set (CoarseSpace X)} (hS : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) :
    (uniformRoe X (sSup S) : Set (L2Space X →L[ℂ] L2Space X)) =
      closure (⋃ c ∈ S, (uniformRoe X c : Set (L2Space X →L[ℂ] L2Space X))) := by
  refine Subset.antisymm ?_ ?_
  · rw [coe_uniformRoe, coe_algUniformRoe_sSup_of_directedOn hS hdir]
    exact closure_mono (iUnion₂_mono fun c _ ↦ algUniformRoe_le_uniformRoe X c)
  · exact (isClosed_uniformRoe X (sSup S)).closure_subset_iff.mpr
      (iUnion₂_subset fun c hc ↦ uniformRoe_mono (le_sSup hc))

/-- Topological-closure supremum formula for the uniform Roe $C^*$-algebra of a nonempty directed
supremum of coarse structures. -/
theorem uniformRoe_sSup_of_directedOn {S : Set (CoarseSpace X)} (hS : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) :
    uniformRoe X (sSup S) = (⨆ c ∈ S, uniformRoe X c).topologicalClosure := by
  refine le_antisymm ?_ ?_
  · rw [uniformRoe_def, algUniformRoe_sSup_of_directedOn hS hdir]
    exact StarSubalgebra.topologicalClosure_mono
      (iSup₂_mono fun c _ ↦ algUniformRoe_le_uniformRoe X c)
  · exact StarSubalgebra.topologicalClosure_minimal
      (iSup₂_le fun c hc ↦ uniformRoe_mono (le_sSup hc))
      (isClosed_uniformRoe X (sSup S))

/-- Indexed version of `coe_uniformRoe_sSup_of_directedOn` for a nonempty directed family
`f : ι → CoarseSpace X`. -/
theorem coe_uniformRoe_iSup_of_directed {ι : Sort*} [Nonempty ι] {f : ι → CoarseSpace X}
    (hdir : Directed (· ≤ ·) f) :
    (uniformRoe X (⨆ i, f i) : Set (L2Space X →L[ℂ] L2Space X)) =
      closure (⋃ i, (uniformRoe X (f i) : Set (L2Space X →L[ℂ] L2Space X))) := by
  rw [iSup, coe_uniformRoe_sSup_of_directedOn (range_nonempty f) (directedOn_range.mpr hdir),
    biUnion_range]

/-- Indexed version of `uniformRoe_sSup_of_directedOn` for a nonempty directed family
`f : ι → CoarseSpace X`. -/
theorem uniformRoe_iSup_of_directed {ι : Sort*} [Nonempty ι] {f : ι → CoarseSpace X}
    (hdir : Directed (· ≤ ·) f) :
    uniformRoe X (⨆ i, f i) = (⨆ i, uniformRoe X (f i)).topologicalClosure := by
  rw [iSup, uniformRoe_sSup_of_directedOn (range_nonempty f) (directedOn_range.mpr hdir),
    iSup_range]

end DirectedSuprema

/-! ### 4. Partial-bijection operators and faithful metric Roe inclusion -/

section PartialBijectionAndFaithfulness

variable {X : Type*}

/-- Partial-isometry operator on `ℓ²(X)` associated to two injective sequences `u, v : ℕ → X`,
mapping `f ∈ ℓ²(X)` to the function `g` with `g (u n) = f (v n)` for all `n : ℕ` and `g x = 0` for
`x ∉ Set.range u`. -/
@[nolint defsWithUnderscore]
noncomputable def partialBijectionOp (u v : ℕ → X) (hu : Function.Injective u)
    (hv : Function.Injective v) : L2Space X →L[ℂ] L2Space X :=
  let raw (f : X → ℂ) (x : X) : ℂ :=
    @dite ℂ (x ∈ Set.range u) (Classical.propDecidable _)
      (fun hx ↦ f (v ((Equiv.ofInjective u hu).symm ⟨x, hx⟩))) (fun _ ↦ 0)
  have hsum : ∀ (f : L2Space X) (s : Finset X),
      ∑ x ∈ s, ‖raw f x‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := fun f s ↦ by
    classical
    have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
    let e := Equiv.ofInjective u hu
    let φ : X → X := fun x ↦
      @dite X (x ∈ Set.range u) (Classical.propDecidable _)
        (fun hx ↦ v (e.symm ⟨x, hx⟩)) (fun _ ↦ x)
    let s' : Finset X := s.filter (· ∈ Set.range u)
    have hinj : Set.InjOn φ s' := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hx₁r : x₁ ∈ Set.range u := (Finset.mem_filter.mp hx₁).2
      have hx₂r : x₂ ∈ Set.range u := (Finset.mem_filter.mp hx₂).2
      simp only [φ, hx₁r, hx₂r, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (e.symm.injective (hv hEq))
    calc
      ∑ x ∈ s, ‖raw f x‖ ^ (2 : ℝ≥0∞).toReal
        = ∑ x ∈ s', ‖raw f x‖ ^ (2 : ℝ≥0∞).toReal :=
          (Finset.sum_subset (Finset.filter_subset _ s) fun x hx hxs' ↦ by
            have hnot : x ∉ Set.range u := fun hxr ↦ hxs' (Finset.mem_filter.mpr ⟨hx, hxr⟩)
            have hraw : raw f x = 0 := by simp only [raw, hnot, ↓reduceDIte]
            rw [hraw, norm_zero, Real.zero_rpow hp.ne']).symm
      _ = ∑ x ∈ s', ‖(f : X → ℂ) (φ x)‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hxr : x ∈ Set.range u := (Finset.mem_filter.mp hx).2
            simp only [raw, φ, e, hxr, ↓reduceDIte]
      _ = ∑ y ∈ s'.image φ, ‖(f : X → ℂ) y‖ ^ (2 : ℝ≥0∞).toReal :=
          (Finset.sum_image (f := fun y ↦ ‖(f : X → ℂ) y‖ ^ (2 : ℝ≥0∞).toReal) hinj).symm
      _ ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow hp f (s'.image φ)
  LinearMap.mkContinuous
    { toFun f := ⟨raw f, memℓp_gen' (hsum f)⟩
      map_add' f₁ f₂ := by
        ext x
        change raw (f₁ + f₂) x = raw f₁ x + raw f₂ x
        by_cases hx : x ∈ Set.range u
        · simp [raw, hx]
        · simp [raw, hx]
      map_smul' c f := by
        ext x
        change raw (c • f) x = c • raw f x
        by_cases hx : x ∈ Set.range u
        · simp [raw, hx]
        · simp [raw, hx] }
    1
    (fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le (by simp : 0 < (2 : ℝ≥0∞).toReal) (norm_nonneg f)
        (hsum f))

/-- At `u n`, `partialBijectionOp u v hu hv f` evaluates to `f (v n)`. -/
@[simp] theorem partialBijectionOp_apply_range (u v : ℕ → X)
    (hu : Function.Injective u) (hv : Function.Injective v) (f : L2Space X) (n : ℕ) :
    (partialBijectionOp u v hu hv f : X → ℂ) (u n) = f (v n) := by
  have hx : u n ∈ Set.range u := ⟨n, rfl⟩
  rw [partialBijectionOp, LinearMap.mkContinuous_apply]
  change @dite ℂ (u n ∈ Set.range u) (Classical.propDecidable _)
    (fun h ↦ (f : X → ℂ) (v ((Equiv.ofInjective u hu).symm ⟨u n, h⟩))) (fun _ ↦ 0) = f (v n)
  simp only [hx, ↓reduceDIte]
  have heq : (⟨u n, hx⟩ : Set.range u) = Equiv.ofInjective u hu n := rfl
  rw [heq, (Equiv.ofInjective u hu).symm_apply_apply]

/-- Outside `Set.range u`, `partialBijectionOp u v hu hv f` vanishes. -/
theorem partialBijectionOp_apply_of_notMem_range (u v : ℕ → X)
    (hu : Function.Injective u) (hv : Function.Injective v) (f : L2Space X) {x : X}
    (hx : x ∉ Set.range u) :
    (partialBijectionOp u v hu hv f : X → ℂ) x = 0 := by
  rw [partialBijectionOp, LinearMap.mkContinuous_apply]
  change @dite ℂ (x ∈ Set.range u) (Classical.propDecidable _)
    (fun h ↦ (f : X → ℂ) (v ((Equiv.ofInjective u hu).symm ⟨x, h⟩))) (fun _ ↦ 0) = 0
  simp only [hx, ↓reduceDIte]

/-- `partialBijectionOp u v hu hv` is a contraction: `‖partialBijectionOp u v hu hv‖ ≤ 1`. -/
theorem norm_partialBijectionOp_le (u v : ℕ → X) (hu : Function.Injective u)
    (hv : Function.Injective v) :
    ‖partialBijectionOp u v hu hv‖ ≤ 1 := by
  rw [partialBijectionOp]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Matrix entries of `partialBijectionOp u v hu hv`: equal to `1` on pairs `(u n, v n)` and `0`
elsewhere. -/
theorem matrixEntry_partialBijectionOp (u v : ℕ → X) (hu : Function.Injective u)
    (hv : Function.Injective v) (x y : X) :
    matrixEntry (partialBijectionOp u v hu hv) x y =
      @ite ℂ (∃ n, x = u n ∧ y = v n) (Classical.propDecidable _) 1 0 := by
  rw [matrixEntry_eq_apply]
  by_cases hx : x ∈ Set.range u
  · rcases hx with ⟨n, rfl⟩
    rw [partialBijectionOp_apply_range, deltaBasis_apply]
    have hiff : (∃ m, u n = u m ∧ y = v m) ↔ v n = y := by
      refine ⟨fun ⟨m, hum, hym⟩ ↦ ?_, fun hvy ↦ ⟨n, rfl, hvy.symm⟩⟩
      rw [hu hum, hym]
    by_cases hvy : v n = y
    · simp [hiff, hvy]
    · simp [hiff, hvy]
  · rw [partialBijectionOp_apply_of_notMem_range u v hu hv _ hx]
    have hnot : ¬ ∃ n, x = u n ∧ y = v n := fun ⟨n, hxu, _⟩ ↦ hx ⟨n, hxu.symm⟩
    simp [hnot]

@[simp] theorem matrixEntry_partialBijectionOp_self (u v : ℕ → X)
    (hu : Function.Injective u) (hv : Function.Injective v) (n : ℕ) :
    matrixEntry (partialBijectionOp u v hu hv) (u n) (v n) = 1 := by
  have hex : ∃ m, u n = u m ∧ v n = v m := ⟨n, rfl, rfl⟩
  simp [matrixEntry_partialBijectionOp, hex]

/-- The matrix-entry support of `partialBijectionOp u v hu hv` is
`Set.range (fun n ↦ (u n, v n))`. -/
@[simp, grind =] theorem operatorSupport_partialBijectionOp (u v : ℕ → X)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    operatorSupport (partialBijectionOp u v hu hv) = Set.range (fun n ↦ (u n, v n)) := by
  ext ⟨x, y⟩
  rw [mem_operatorSupport_iff, matrixEntry_partialBijectionOp]
  by_cases h : ∃ n, x = u n ∧ y = v n
  · simp only [h, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    rcases h with ⟨n, rfl, rfl⟩
    exact ⟨n, rfl⟩
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
    rintro ⟨n, hn⟩
    cases hn
    exact h ⟨n, rfl, rfl⟩

/-- Norm-separation criterion: if every operator `A ∈ algUniformRoe X c` misses at least one pair
`(u n, v n)` from its support, then `partialBijectionOp u v hu hv ∉ uniformRoe X c`. -/
theorem partialBijectionOp_notMem_uniformRoe {u v : ℕ → X} (hu : Function.Injective u)
    (hv : Function.Injective v) {c : CoarseSpace X}
    (hsep : ∀ A ∈ algUniformRoe X c, ∃ n, (u n, v n) ∉ operatorSupport A) :
    partialBijectionOp u v hu hv ∉ uniformRoe X c := by
  intro hmem
  rw [mem_uniformRoe_iff, Metric.mem_closure_iff] at hmem
  obtain ⟨A, hA, hdist⟩ := hmem (1 / 2) (by positivity)
  rw [dist_eq_norm] at hdist
  obtain ⟨n, hn⟩ := hsep A hA
  rw [mem_operatorSupport_iff, not_not] at hn
  have h1 : (1 : ℝ) ≤ ‖partialBijectionOp u v hu hv - A‖ := by
    calc
      (1 : ℝ) = ‖(1 : ℂ) - 0‖ := by simp
      _ = ‖matrixEntry (partialBijectionOp u v hu hv - A) (u n) (v n)‖ := by
        rw [matrixEntry_sub, matrixEntry_partialBijectionOp_self, hn]
      _ ≤ ‖partialBijectionOp u v hu hv - A‖ := norm_matrixEntry_le _ _ _
  linarith

/-- Ramsey-type step extracting a fresh pair `(x, y)` outside any finite forbidden set `F` lying in
`E ○ E` for a symmetric reflexive relation `E` that is unbounded with respect to a pseudometric
`m`. -/
private lemma exists_pair_notMem_finset_of_not_isControlled (m : PseudoMetricSpace X)
    {E : SetRel X X} (hrefl : SetRel.IsRefl E) (hsymm : SetRel.IsSymm E)
    (hunb : ∀ S ≥ 0, ∃ p ∈ E, S < @dist X m.toDist p.1 p.2)
    (F : Finset X) (B : ℝ) :
    ∃ p : X × X, p.1 ∉ F ∧ p.2 ∉ F ∧ p ∈ E ○ E ∧ B < @dist X m.toDist p.1 p.2 := by
  classical
  let d : X → X → ℝ := @dist X m.toDist
  by_cases hex : ∃ a ∈ F, ∀ S : ℝ, ∃ w : X, (a, w) ∈ E ∧ S < d a w
  · rcases hex with ⟨a, haF, ha_unb⟩
    let M₁ : ℝ := Finset.sup' F ⟨a, haF⟩ (fun z ↦ d a z)
    obtain ⟨w₁, hw₁E, hw₁M⟩ := ha_unb M₁
    have hw₁F : w₁ ∉ F := fun hw₁ ↦
      (Finset.le_sup' (fun z ↦ d a z) hw₁).not_gt hw₁M
    let M₂ : ℝ := max M₁ (d a w₁ + max B 0)
    obtain ⟨w₂, hw₂E, hw₂M⟩ := ha_unb M₂
    have hw₂F : w₂ ∉ F := fun hw₂ ↦
      ((Finset.le_sup' (fun z ↦ d a z) hw₂).trans (le_max_left _ _)).not_gt hw₂M
    have hw₁a : (w₁, a) ∈ E := hsymm.symm a w₁ hw₁E
    have htri : d a w₂ ≤ d a w₁ + d w₁ w₂ := @dist_triangle X m a w₁ w₂
    have hB : B < d w₁ w₂ := by
      have hlt : d a w₁ + max B 0 < d a w₂ := (le_max_right _ _).trans_lt hw₂M
      linarith [le_max_left B 0]
    exact ⟨(w₁, w₂), hw₁F, hw₂F, ⟨a, hw₁a, hw₂E⟩, hB⟩
  · push Not at hex
    choose S hS using hex
    have hfin_bdd : ∃ M₀ : ℝ, ∀ a : X, (ha : a ∈ F) → S a ha ≤ M₀ := by
      rcases F.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
      · refine ⟨F.sup' hne (fun z ↦ if hz : z ∈ F then S z hz else 0), fun a ha ↦ ?_⟩
        simpa only [ha, ↓reduceDIte] using
          Finset.le_sup' (fun z ↦ if hz : z ∈ F then S z hz else 0) ha
    rcases hfin_bdd with ⟨M₀, hM₀⟩
    let M : ℝ := max (max B 0) M₀
    have hM0 : 0 ≤ M := (le_max_right B 0).trans (le_max_left _ _)
    obtain ⟨⟨x, y⟩, hxyE, hxyM⟩ := hunb M hM0
    have hxF : x ∉ F := fun hx ↦
      ((hS x hx y hxyE).trans ((hM₀ x hx).trans (le_max_right _ _))).not_gt hxyM
    have hyF : y ∉ F := fun hy ↦ by
      have hyxE : (y, x) ∈ E := hsymm.symm x y hxyE
      have hle1 : d y x ≤ M := (hS y hy x hyxE).trans ((hM₀ y hy).trans (le_max_right _ _))
      have hd : @dist X m.toDist (x, y).1 (x, y).2 = d y x := @dist_comm X m x y
      linarith
    have hxx : (x, x) ∈ E := hrefl.refl x
    have hBM : B ≤ M := (le_max_left B 0).trans (le_max_left _ _)
    exact ⟨(x, y), hxF, hyF, ⟨x, hxx, hxyE⟩, hBM.trans_lt hxyM⟩

/-- For any coarse structure `c` and any pseudometric `m` on `X`, the uniform Roe algebra
`uniformRoe X c` is contained in `uniformRoe X (ofPseudoMetricSpace m)` if and only if
`c ≤ ofPseudoMetricSpace m`. -/
theorem uniformRoe_le_ofPseudoMetricSpace_iff {c : CoarseSpace X} (m : PseudoMetricSpace X) :
    uniformRoe X c ≤ uniformRoe X (@CoarseSpace.ofPseudoMetricSpace X m) ↔
      c ≤ @CoarseSpace.ofPseudoMetricSpace X m := by
  refine ⟨fun hle ↦ ?_, uniformRoe_mono⟩
  by_contra hnot
  rw [CoarseSpace.le_def] at hnot
  push Not at hnot
  rcases hnot with ⟨E₀, hE₀c, hE₀m⟩
  let E : SetRel X X := SetRel.id ∪ E₀ ∪ E₀.inv
  have hEc : @IsControlled X c E := @IsControlled.symm_refl_superset X c E₀ hE₀c
  have hrefl : E.IsRefl := isRefl_id_union_inv E₀
  have hsymm : E.IsSymm := isSymm_id_union_inv E₀
  have hunb : ∀ S ≥ 0, ∃ p ∈ E, S < @dist X m.toDist p.1 p.2 := by
    rw [@isControlled_ofPseudoMetricSpace_iff X m] at hE₀m
    push Not at hE₀m
    intro S hS
    obtain ⟨p, hpE₀, hpS⟩ := hE₀m S hS
    exact ⟨p, Or.inl (Or.inr hpE₀), hpS⟩
  classical
  let step : ∀ n : ℕ, (∀ k < n, X × X) → X × X := fun n prev ↦
    let F : Finset X :=
      (Finset.univ : Finset (Fin n)).image (fun i ↦ (prev i.1 i.2).1) ∪
        (Finset.univ : Finset (Fin n)).image (fun i ↦ (prev i.1 i.2).2)
    (exists_pair_notMem_finset_of_not_isControlled m hrefl hsymm hunb F n).choose
  let seq : ℕ → X × X := fun n ↦ Nat.strongRecOn n step
  have hseq_eq : ∀ n : ℕ, seq n = step n (fun k _ ↦ seq k) := fun n ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf step n
  have hseq_spec : ∀ n : ℕ,
      let F : Finset X :=
        (Finset.univ : Finset (Fin n)).image (fun i ↦ (seq i.1).1) ∪
          (Finset.univ : Finset (Fin n)).image (fun i ↦ (seq i.1).2)
      (seq n).1 ∉ F ∧ (seq n).2 ∉ F ∧ seq n ∈ E ○ E ∧
        (n : ℝ) < @dist X m.toDist (seq n).1 (seq n).2 := fun n ↦ by
    rw [hseq_eq n]
    exact (exists_pair_notMem_finset_of_not_isControlled m hrefl hsymm hunb _ n).choose_spec
  let u : ℕ → X := fun n ↦ (seq n).1
  let v : ℕ → X := fun n ↦ (seq n).2
  have hu : Function.Injective u := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have hmem : (seq j).1 ∈ (Finset.univ : Finset (Fin j)).image (fun k ↦ (seq k.1).1) :=
        Finset.mem_image.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, hij⟩
      exact (hseq_spec j).1 (Finset.mem_union_left _ hmem)
    · rfl
    · exfalso
      have hmem : (seq i).1 ∈ (Finset.univ : Finset (Fin i)).image (fun k ↦ (seq k.1).1) :=
        Finset.mem_image.mpr ⟨⟨j, hgt⟩, Finset.mem_univ _, hij.symm⟩
      exact (hseq_spec i).1 (Finset.mem_union_left _ hmem)
  have hv : Function.Injective v := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have hmem : (seq j).2 ∈ (Finset.univ : Finset (Fin j)).image (fun k ↦ (seq k.1).2) :=
        Finset.mem_image.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, hij⟩
      exact (hseq_spec j).2.1 (Finset.mem_union_right _ hmem)
    · rfl
    · exfalso
      have hmem : (seq i).2 ∈ (Finset.univ : Finset (Fin i)).image (fun k ↦ (seq k.1).2) :=
        Finset.mem_image.mpr ⟨⟨j, hgt⟩, Finset.mem_univ _, hij.symm⟩
      exact (hseq_spec i).2.1 (Finset.mem_union_right _ hmem)
  have hP_mem_c : partialBijectionOp u v hu hv ∈ uniformRoe X c := by
    refine algUniformRoe_le_uniformRoe X c ?_
    rw [mem_algUniformRoe_iff, operatorSupport_partialBijectionOp]
    refine (@IsControlled.comp X c _ _ hEc hEc).mono ?_
    rintro _ ⟨n, rfl⟩
    exact (hseq_spec n).2.2.1
  have hP_not_m :
      partialBijectionOp u v hu hv ∉ uniformRoe X (@CoarseSpace.ofPseudoMetricSpace X m) := by
    refine partialBijectionOp_notMem_uniformRoe hu hv fun A hA ↦ ?_
    rw [mem_algUniformRoe_iff, @CoarseSpace.isControlled_ofPseudoMetricSpace_iff X m] at hA
    rcases hA with ⟨S, _, hS⟩
    obtain ⟨n, hn⟩ := exists_nat_ge S
    refine ⟨n, fun hmem ↦ ?_⟩
    exact (hn.trans_lt (hseq_spec n).2.2.2).not_ge (hS (u n, v n) hmem)
  exact hP_not_m (hle hP_mem_c)

/-- **Order-faithfulness of uniform Roe algebras on pseudometric coarse structures**: for any two
pseudometric structures `m₁, m₂` on `X`, the uniform Roe algebra inclusion
`uniformRoe X (ofPseudoMetricSpace m₁) ≤ uniformRoe X (ofPseudoMetricSpace m₂)` holds if and only
if `ofPseudoMetricSpace m₁ ≤ ofPseudoMetricSpace m₂`. -/
theorem uniformRoe_ofPseudoMetricSpace_le_iff (m₁ m₂ : PseudoMetricSpace X) :
    uniformRoe X (@CoarseSpace.ofPseudoMetricSpace X m₁) ≤
        uniformRoe X (@CoarseSpace.ofPseudoMetricSpace X m₂) ↔
      @CoarseSpace.ofPseudoMetricSpace X m₁ ≤ @CoarseSpace.ofPseudoMetricSpace X m₂ :=
  uniformRoe_le_ofPseudoMetricSpace_iff m₂

/-- Injectivity of `uniformRoe X` on metric coarse structures: two pseudometric structures on `X`
yield the same uniform Roe $C^*$-algebra if and only if they induce the same coarse structure. -/
theorem uniformRoe_ofPseudoMetricSpace_eq_iff (m₁ m₂ : PseudoMetricSpace X) :
    uniformRoe X (@CoarseSpace.ofPseudoMetricSpace X m₁) =
        uniformRoe X (@CoarseSpace.ofPseudoMetricSpace X m₂) ↔
      @CoarseSpace.ofPseudoMetricSpace X m₁ = @CoarseSpace.ofPseudoMetricSpace X m₂ := by
  rw [le_antisymm_iff, le_antisymm_iff, uniformRoe_ofPseudoMetricSpace_le_iff,
    uniformRoe_ofPseudoMetricSpace_le_iff]

/-- Strict-inclusion faithfulness of `uniformRoe X` on pseudometric coarse structures. -/
theorem uniformRoe_ofPseudoMetricSpace_lt_iff (m₁ m₂ : PseudoMetricSpace X) :
    uniformRoe X (@CoarseSpace.ofPseudoMetricSpace X m₁) <
        uniformRoe X (@CoarseSpace.ofPseudoMetricSpace X m₂) ↔
      @CoarseSpace.ofPseudoMetricSpace X m₁ < @CoarseSpace.ofPseudoMetricSpace X m₂ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, uniformRoe_ofPseudoMetricSpace_le_iff,
    uniformRoe_ofPseudoMetricSpace_le_iff]

/-- Non-vacuity witness on `ℕ`: the uniform Roe algebra of the discrete coarse structure `⊥` is
strictly smaller than the uniform Roe algebra of the standard metric coarse structure on `ℕ`. -/
theorem uniformRoe_bot_lt_ofPseudoMetricSpace_nat :
    uniformRoe ℕ ⊥ < uniformRoe ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) := by
  rw [lt_iff_le_not_ge, uniformRoe_le_ofPseudoMetricSpace_iff]
  refine ⟨bot_le, fun h ↦ ?_⟩
  let P := partialBijectionOp (fun n : ℕ ↦ n) (fun n : ℕ ↦ n + 1)
    Function.injective_id (add_left_injective 1)
  have hP_mem : P ∈ uniformRoe ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) := by
    refine algUniformRoe_le_uniformRoe ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) ?_
    rw [mem_algUniformRoe_iff, operatorSupport_partialBijectionOp,
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff]
    refine ⟨1, zero_le_one, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [Nat.dist_eq]
  have hP_not : P ∉ uniformRoe ℕ ⊥ := by
    refine partialBijectionOp_notMem_uniformRoe Function.injective_id (add_left_injective 1)
      fun A hA ↦ ⟨0, fun h01 ↦ ?_⟩
    have hid : ((0 : ℕ), 1) ∈ (SetRel.id : SetRel ℕ ℕ) := isControlled_bot_iff.mp hA h01
    exact Nat.zero_ne_one (SetRel.mem_id.mp hid)
  exact hP_not (h hP_mem)

end PartialBijectionAndFaithfulness

end CoarseSpace

end Papers.arxiv_2606_27816
