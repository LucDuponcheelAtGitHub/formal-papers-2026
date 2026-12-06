module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
public import PaperLib.Analysis.Matrix.RealExponential
public import PaperLib.Geometry.Lie.FrechetManifold
public import PaperLib.Geometry.Lie.ImmersedSubgroup
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Tangent.LieEquiv

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Finite-Dimensional Lie Groups and the Matrix Exponential (Chapter 6, §§6.1–6.2)

This module formalizes Chapter 6, Sections 6.1–6.2 (and accompanying chapter problems) of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.10926».euclidean_lieAddGroup`,
  `Papers.«arxiv-2602.10926».finFun_lieAddGroup`,
  `Papers.«arxiv-2602.10926».complexUnits_lieGroup`,
  `Papers.«arxiv-2602.10926».prod_lieGroup`,
  `Papers.«arxiv-2602.10926».generalLinearGroup_lieGroup`: finite-dimensional Lie group examples.
- `Papers.«arxiv-2602.10926».AbelianLie`, `Papers.«arxiv-2602.10926».glBracket`,
  `Papers.«arxiv-2602.10926».glLieAlgebra`, `Papers.«arxiv-2602.10926».Affine2DLie`,
  `Papers.«arxiv-2602.10926».crossProductLieAlgebra`: Lie algebra examples and chapter problem.
- `Papers.«arxiv-2602.10926».groupLieAlgebra_finiteDimensional`,
  `Papers.«arxiv-2602.10926».finrank_groupLieAlgebra`,
  `Papers.«arxiv-2602.10926».lieSubgroupCorrespondence`: tangent Lie algebra dimension and
  order-preserving correspondence with connected immersed Lie subgroups.
- `Papers.«arxiv-2602.10926».matrixExp_eq_tsum`, `Papers.«arxiv-2602.10926».matrixExp_summable`,
  `Papers.«arxiv-2602.10926».norm_matrixExp_le`, `Papers.«arxiv-2602.10926».matrixExp_zero`,
  `Papers.«arxiv-2602.10926».matrixExp_transpose`,
  `Papers.«arxiv-2602.10926».matrixExp_add_of_commutator_eq_zero`,
  `Papers.«arxiv-2602.10926».matrixExp_add_smul`, `Papers.«arxiv-2602.10926».isUnit_matrixExp`,
  `Papers.«arxiv-2602.10926».matrixExp_inv`, `Papers.«arxiv-2602.10926».matrixExp_conj`,
  `Papers.«arxiv-2602.10926».det_matrixExp`,
  `Papers.«arxiv-2602.10926».matrixExp_fromBlocks_diagonal`,
  `Papers.«arxiv-2602.10926».tendsto_one_add_inv_smul_pow`,
  `Papers.«arxiv-2602.10926».eventually_isUnit_one_sub_inv_smul`,
  `Papers.«arxiv-2602.10926».tendsto_one_sub_inv_smul_inv_pow`: convergence, norm bound, and all
  nine algebraic/analytic properties of the matrix exponential.
- `Papers.«arxiv-2602.10926».matrixExpGL`, `Papers.«arxiv-2602.10926».contDiff_matrixExp_smul`,
  `Papers.«arxiv-2602.10926».contMDiff_matrixExpGL_smul`,
  `Papers.«arxiv-2602.10926».hasDerivAt_matrixExp_smul`,
  `Papers.«arxiv-2602.10926».hasDerivAt_matrixExp_smul_zero`,
  `Papers.«arxiv-2602.10926».finrank_gl`,
  `Papers.«arxiv-2602.10926».finrank_groupLieAlgebra_gl`,
  `Papers.«arxiv-2602.10926».glLieEquivGroupLieAlgebra`: smooth one-parameter subgroups and
  $\mathfrak{gl}(n, \mathbb{R}) \simeq T_1 \mathrm{GL}(n, \mathbb{R})$.
- `Papers.«arxiv-2602.10926».forall_det_matrixExp_smul_eq_one_iff`,
  `Papers.«arxiv-2602.10926».finrank_sl`,
  `Papers.«arxiv-2602.10926».not_isConnected_orthogonalGroup`,
  `Papers.«arxiv-2602.10926».forall_matrixExp_smul_mem_orthogonalGroup_iff`,
  `Papers.«arxiv-2602.10926».forall_matrixExp_smul_mem_specialOrthogonalGroup_iff`: special linear
  and orthogonal Lie groups and Lie algebras.
- `Papers.«arxiv-2602.10926».frobeniusNorm`, `Papers.«arxiv-2602.10926».matrixLog`,
  `Papers.«arxiv-2602.10926».summable_matrixLog_of_frobeniusNorm_lt_one`,
  `Papers.«arxiv-2602.10926».matrixExp_matrixLog_of_frobeniusNorm_lt_one`,
  `Papers.«arxiv-2602.10926».matrixLog_one_add_nilpotent`,
  `Papers.«arxiv-2602.10926».matrixExp_matrixLog_one_add_nilpotent`,
  `Papers.«arxiv-2602.10926».frobeniusNorm_one_sub_exp_lt_one`,
  `Papers.«arxiv-2602.10926».matrixLog_matrixExp_of_frobeniusNorm_lt_log_two`: Hilbert–Schmidt norm
  and matrix logarithm properties.
- `Papers.«arxiv-2602.10926».reflectDiag_isUnit_and_notMem_range_matrixExp`,
  `Papers.«arxiv-2602.10926».negOneJordan2_notMem_range_matrixExp`,
  `Papers.«arxiv-2602.10926».matrixExp_skew2`,
  `Papers.«arxiv-2602.10926».not_injective_matrixExp_two`,
  `Papers.«arxiv-2602.10926».not_bijective_matrixExpGL`,
  `Papers.«arxiv-2602.10926».complex_generalLinearGroup_mem_range_exp`,
  `Papers.«arxiv-2602.10926».real_generalLinearGroup_mem_range_exp_iff`,
  `Papers.«arxiv-2602.10926».real_generalLinearGroup_exists_eq_exp_mul_exp`: rotational exponential
  and surjectivity counterexamples and repairs.

## Source correspondence

- Chapter 6, §§6.1–6.2 and Chapter 6 Problems of `arXiv:2602.10926v1`:
  Examples 73, Examples 76, Eq. (L3000), Ch. 6, Problem 1,
  Proposition 77 (Warner Prop. 3.7), Theorem 81 (Warner Thm. 3.19),
  Definition 82, L3072–3096, Proposition 85 (i)–(ix), L3150–3193,
  Example 87, Eq. (L3218), Theorem 88 (i)–(iii), Corollary 89,
  and Problems L3405–3454 (with `O(n, ℝ)` / `SO(n, ℝ)` embedded Lie subgroup status and Lie
  algebra identification completed in `Papers.«arxiv-2602.10926».ChapterExercises`).

## Formalization notes

- Corollary 89 (L3253–3260 of `arXiv:2602.10926v1`) states over $\mathbb{R}$
  the one-way implication $X \in \mathrm{GL}(n, \mathbb{R}) \implies \exists A \in
  \mathfrak{gl}(n, \mathbb{R}), X = \exp A$.
  Over $\mathbb{R}$, $\det(\exp A) = e^{\mathrm{tr}\,A} > 0$, so reflections (`reflectDiag 0`,
  `reflectDiag_isUnit_and_notMem_range_matrixExp`) and even `negOneJordan2 ∈ SL(2, ℝ)`
  (`negOneJordan2_notMem_range_matrixExp`) are not single real matrix exponentials. We prove both
  counterexamples alongside the sharp repairs over $\mathbb{C}$
  (`complex_generalLinearGroup_mem_range_exp`), Culver's square criterion over $\mathbb{R}$
  (`real_generalLinearGroup_mem_range_exp_iff`), and two-exponential factorization on
  $\mathrm{GL}^+(n, \mathbb{R})$ (`real_generalLinearGroup_exists_eq_exp_mul_exp`).
-/

public section

noncomputable section

open Filter Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2602_10926

/-! ## Section 6.1: Finite-Dimensional Lie Groups and Lie Algebras -/

section FiniteDimLieGroups

/-- Euclidean space `ℝ^n` (`EuclideanSpace ℝ (Fin n)`) with vector addition is a smooth additive
Lie group. -/
theorem euclidean_lieAddGroup (n : ℕ) :
    LieAddGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (EuclideanSpace ℝ (Fin n)) :=
  inferInstance

/-- Coordinate space `Fin n → ℝ` with vector addition is a smooth additive Lie group. -/
theorem finFun_lieAddGroup (n : ℕ) :
    LieAddGroup 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) :=
  inferInstance

/-- The punctured complex plane `ℂˣ` with multiplication is a real Lie group. -/
theorem complexUnits_lieGroup : LieGroup 𝓘(ℝ, ℂ) ∞ ℂˣ :=
  inferInstance

/-- The direct product `G₁ × G₂` of two Lie groups is a Lie group with the product manifold and
direct product group structures. -/
theorem prod_lieGroup {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace H₁ G₁] [Group G₁] [LieGroup I₁ ∞ G₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [Group G₂] [LieGroup I₂ ∞ G₂] :
    LieGroup (I₁.prod I₂) ∞ (G₁ × G₂) :=
  inferInstance

section GLManifold

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The general linear group `GL (Fin n) ℝ` of invertible real `n × n` matrices is a real Lie
group under matrix multiplication. -/
theorem generalLinearGroup_lieGroup (n : ℕ) :
    LieGroup 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ (GL (Fin n) ℝ) :=
  inferInstance

end GLManifold

end FiniteDimLieGroups

/-! ### Section 6.1: Lie Algebra Examples -/

section LieAlgebraExamples

/-- Wrapper equipping any real vector space `V` with the identically zero abelian Lie bracket,
reusing `FrechetLie.AbelianFrechetLie` from `PaperLib`. -/
@[nolint defsWithUnderscore]
public abbrev AbelianLie := FrechetLie.AbelianFrechetLie

namespace AbelianLie

variable {V : Type*}

theorem zero_toVec [Zero V] : (0 : AbelianLie V).toVec = 0 := by rfl
theorem add_toVec [Add V] (x y : AbelianLie V) : (x + y).toVec = x.toVec + y.toVec := by rfl
theorem neg_toVec [Neg V] (x : AbelianLie V) : (-x).toVec = -x.toVec := by rfl
theorem sub_toVec [Sub V] (x y : AbelianLie V) : (x - y).toVec = x.toVec - y.toVec := by rfl
theorem smul_toVec [AddCommGroup V] [Module ℝ V] (c : ℝ) (x : AbelianLie V) :
    (c • x).toVec = c • x.toVec := by rfl
theorem bracket_eq_zero [AddCommGroup V] (x y : AbelianLie V) : ⁅x, y⁆ = 0 := by rfl

end AbelianLie

/-- The matrix commutator bracket `[A, B] = A * B - B * A` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[nolint defsWithUnderscore]
def glBracket {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * B - B * A

@[simp]
theorem glBracket_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    glBracket A B = A * B - B * A := by rfl

/-- Skew-symmetry of the matrix commutator bracket `[A, B] = -[B, A]`. -/
theorem glBracket_anticomm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    glBracket A B = -glBracket B A := by
  simp only [glBracket_def, neg_sub]

/-- Jacobi identity for the matrix commutator bracket on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem glBracket_jacobi {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    glBracket (glBracket A B) C + glBracket (glBracket B C) A +
      glBracket (glBracket C A) B = 0 := by
  simp only [glBracket_def, mul_sub, sub_mul, Matrix.mul_assoc]
  abel

/-- `Matrix (Fin n) (Fin n) ℝ` equipped with the commutator bracket is a real Lie algebra. -/
@[instance_reducible, nolint defsWithUnderscore]
def glLieAlgebra (n : ℕ) :
    @LieAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) _ LieRing.ofAssociativeRing :=
  LieAlgebra.ofAssociativeAlgebra

/-- The 2-dimensional non-abelian real Lie algebra with basis `e₀`, `e₁` satisfying
`[e₀, e₁] = e₁` and `[e₁, e₀] = -e₁`. -/
@[ext]
structure Affine2DLie where
  /-- Coordinate along the first basis vector `e₀`. -/
  fst : ℝ
  /-- Coordinate along the second basis vector `e₁`. -/
  snd : ℝ

attribute [nolint defsWithUnderscore] Affine2DLie.fst Affine2DLie.snd

namespace Affine2DLie

/-- First basis vector `e₀ = (1, 0)` of `Affine2DLie`. -/
@[nolint defsWithUnderscore]
def e₀ : Affine2DLie := ⟨1, 0⟩

/-- Second basis vector `e₁ = (0, 1)` of `Affine2DLie`. -/
@[nolint defsWithUnderscore]
def e₁ : Affine2DLie := ⟨0, 1⟩

@[nolint defsWithUnderscore]
instance : Zero Affine2DLie := ⟨⟨0, 0⟩⟩
@[nolint defsWithUnderscore]
instance : Add Affine2DLie := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
@[nolint defsWithUnderscore]
instance : Neg Affine2DLie := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩
@[nolint defsWithUnderscore]
instance : Sub Affine2DLie := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
@[nolint defsWithUnderscore]
instance : SMul ℝ Affine2DLie := ⟨fun c u ↦ ⟨c * u.fst, c * u.snd⟩⟩

@[simp] theorem zero_fst : (0 : Affine2DLie).fst = 0 := by rfl
@[simp] theorem zero_snd : (0 : Affine2DLie).snd = 0 := by rfl
@[simp] theorem add_fst (u v : Affine2DLie) : (u + v).fst = u.fst + v.fst := by rfl
@[simp] theorem add_snd (u v : Affine2DLie) : (u + v).snd = u.snd + v.snd := by rfl
@[simp] theorem neg_fst (u : Affine2DLie) : (-u).fst = -u.fst := by rfl
@[simp] theorem neg_snd (u : Affine2DLie) : (-u).snd = -u.snd := by rfl
@[simp] theorem sub_fst (u v : Affine2DLie) : (u - v).fst = u.fst - v.fst := by rfl
@[simp] theorem sub_snd (u v : Affine2DLie) : (u - v).snd = u.snd - v.snd := by rfl
@[simp] theorem smul_fst (c : ℝ) (u : Affine2DLie) : (c • u).fst = c * u.fst := by rfl
@[simp] theorem smul_snd (c : ℝ) (u : Affine2DLie) : (c • u).snd = c * u.snd := by rfl

@[nolint defsWithUnderscore]
instance : AddCommGroup Affine2DLie where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext <;> simp
  add_comm u v := by ext <;> simp [add_comm]
  sub_eq_add_neg u v := by ext <;> simp [sub_eq_add_neg]

@[nolint defsWithUnderscore]
instance : Module ℝ Affine2DLie where
  one_smul u := by ext <;> simp
  mul_smul a b u := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a u v := by ext <;> simp [mul_add]
  add_smul a b u := by ext <;> simp [add_mul]
  zero_smul u := by ext <;> simp

@[nolint defsWithUnderscore]
instance : Bracket Affine2DLie Affine2DLie :=
  ⟨fun u v ↦ ⟨0, u.fst * v.snd - u.snd * v.fst⟩⟩

@[simp] theorem bracket_fst (u v : Affine2DLie) : ⁅u, v⁆.fst = 0 := by rfl

@[simp] theorem bracket_snd (u v : Affine2DLie) :
    ⁅u, v⁆.snd = u.fst * v.snd - u.snd * v.fst := by rfl

@[nolint defsWithUnderscore]
instance : LieRing Affine2DLie where
  add_lie u v w := by ext <;> simp; ring
  lie_add u v w := by ext <;> simp; ring
  lie_self u := by ext <;> simp; ring
  leibniz_lie u v w := by ext <;> simp; ring

@[nolint defsWithUnderscore]
instance : LieAlgebra ℝ Affine2DLie where
  lie_smul c u v := by ext <;> simp; ring

@[simp] theorem lie_e₀_e₁ : ⁅e₀, e₁⁆ = e₁ := by ext <;> simp [e₀, e₁]
@[simp] theorem lie_e₁_e₀ : ⁅e₁, e₀⁆ = -e₁ := by ext <;> simp [e₀, e₁]

/-- `Affine2DLie` is non-abelian since `[e₀, e₁] = e₁ ≠ 0`. -/
theorem not_isLieAbelian : ¬ IsLieAbelian Affine2DLie := by
  intro h
  have h0 : ⁅e₀, e₁⁆ = 0 := h.trivial e₀ e₁
  have h1 : (1 : ℝ) = 0 := by simpa [e₁] using congrArg Affine2DLie.snd (lie_e₀_e₁.symm.trans h0)
  exact one_ne_zero h1

/-- `Affine2DLie` is linearly equivalent to `ℝ × ℝ`, hence has real dimension `2`. -/
@[nolint defsWithUnderscore]
def linearEquivProd : Affine2DLie ≃ₗ[ℝ] ℝ × ℝ where
  toFun u := (u.fst, u.snd)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The real dimension of `Affine2DLie` is `2`. -/
theorem finrank_eq_two : Module.finrank ℝ Affine2DLie = 2 := by
  rw [linearEquivProd.finrank_eq, Module.finrank_prod, Module.finrank_self]

end Affine2DLie

/-- Coordinate space `Fin 3 → ℝ` equipped with the vector cross product `crossProduct` is a real
Lie algebra. -/
@[instance_reducible, nolint defsWithUnderscore]
def crossProductLieAlgebra : @LieAlgebra ℝ (Fin 3 → ℝ) _ Cross.lieRing :=
  @LieAlgebra.mk ℝ (Fin 3 → ℝ) _ Cross.lieRing inferInstance fun c u v ↦
    map_smul (crossProduct u) c v

/-- Skew-symmetry of the cross product on `Fin 3 → ℝ`. -/
theorem crossProduct_anticomm (u v : Fin 3 → ℝ) : crossProduct u v = -crossProduct v u :=
  (cross_anticomm v u).symm

/-- Left-nested Jacobi identity for the cross product on `Fin 3 → ℝ`. -/
theorem crossProduct_jacobi (u v w : Fin 3 → ℝ) :
    crossProduct (crossProduct u v) w + crossProduct (crossProduct v w) u +
      crossProduct (crossProduct w u) v = 0 := by
  have h := jacobi_cross u v w
  have h1 : crossProduct (crossProduct u v) w = -crossProduct w (crossProduct u v) :=
    crossProduct_anticomm _ _
  have h2 : crossProduct (crossProduct v w) u = -crossProduct u (crossProduct v w) :=
    crossProduct_anticomm _ _
  have h3 : crossProduct (crossProduct w u) v = -crossProduct v (crossProduct w u) :=
    crossProduct_anticomm _ _
  rw [h1, h2, h3]
  have hneg : -(crossProduct u (crossProduct v w) + crossProduct v (crossProduct w u) +
      crossProduct w (crossProduct u v)) = 0 := by rw [h, neg_zero]
  rw [← hneg]; abel

end LieAlgebraExamples

/-! ### Section 6.1: Tangent Lie Algebra and Subgroup Correspondence -/

section LieCorrespondence

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The tangent Lie algebra `GroupLieAlgebra I G` at the identity of a finite-dimensional real Lie
group `G` is finite-dimensional over `ℝ`. -/
theorem groupLieAlgebra_finiteDimensional [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

/-- The real dimension of `GroupLieAlgebra I G` equals the dimension of the model space `E`. -/
theorem finrank_groupLieAlgebra :
    Module.finrank ℝ (GroupLieAlgebra I G) = Module.finrank ℝ E := by rfl

/-- Order-preserving bijection between Lie subalgebras of `GroupLieAlgebra I G` and connected
immersed Lie subgroups of `G`. -/
@[nolint defsWithUnderscore]
def lieSubgroupCorrespondence [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G]
    [T2Space G] :
    LieSubalgebra ℝ (GroupLieAlgebra I G) ≃o
      {K : Subgroup G // TauCeti.Lie.IsImmersedLieSubgroup (I := I) K} :=
  let e := (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).symm
  let eSub : LieSubalgebra ℝ (GroupLieAlgebra I G) ≃o
      LieSubalgebra ℝ (LeftInvariantDerivation I G) :=
    { toFun := fun 𝔥 ↦ 𝔥.map (e : GroupLieAlgebra I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I G)
      invFun := fun 𝔨 ↦ 𝔨.map (e.symm : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      left_inv := fun 𝔥 ↦ by
        ext x
        simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      right_inv := fun 𝔨 ↦ by
        ext y
        simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
      map_rel_iff' := by
        intro 𝔥₁ 𝔥₂
        constructor
        · intro hle x hx
          have hmem : e x ∈ 𝔥₂.map (e : GroupLieAlgebra I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I G) :=
            hle ⟨x, hx, rfl⟩
          obtain ⟨y, hy, hyx⟩ := hmem
          exact e.injective hyx ▸ hy
        · intro hle y hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact ⟨x, hle hx, rfl⟩ }
  eSub.trans (LieSubalgebra.immersedLieSubgroupEquiv (I := I) (G := G))

end LieCorrespondence

/-! ## Section 6.2: Matrix Lie Groups and the Matrix Exponential Function -/

section MatrixExpCore

/-- Topology underlying the Frobenius norm on real `n × n` matrices (`rfl`-equal to `Pi` topology).
-/
private noncomputable abbrev frobeniusTopologicalSpace (n : ℕ) :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  (Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

/-- Local completeness of `Matrix (Fin n) (Fin n) ℝ` for the Frobenius uniformity. -/
private theorem frobeniusCompleteSpace {n : ℕ} :
    @CompleteSpace (Matrix (Fin n) (Fin n) ℝ)
      (Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin n → Fin n → ℝ))

/-- `NormedSpace.exp A` equals the matrix exponential power series `∑' k, (k! : ℝ)⁻¹ • A ^ k`. -/
theorem matrixExp_eq_tsum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]

section SummableAux

open scoped Matrix.Norms.Frobenius
attribute [local instance] frobeniusTopologicalSpace frobeniusCompleteSpace

private theorem matrixExp_summable_aux {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k :=
  (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).summable

end SummableAux

/-- The matrix exponential power series converges unconditionally for every real `n × n` matrix `A`.
-/
theorem matrixExp_summable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k :=
  matrixExp_summable_aux A

section OperatorNormBound

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal

/-- Submultiplicative operator-norm dominance bound `‖exp A‖ ≤ Real.exp ‖A‖` for every
`A : Matrix (Fin n) (Fin n) ℝ`. -/
theorem norm_matrixExp_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA : A = 0 := Subsingleton.elim _ _
    have h1 : (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
    rw [hA, NormedSpace.exp_zero, h1, norm_zero]
    exact (Real.exp_pos _).le
  · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hnorm1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := norm_one
    have hpow : ∀ k : ℕ, ‖A ^ k‖ ≤ ‖A‖ ^ k := by
      intro k
      induction k with
      | zero => simp [hnorm1]
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))
    have hterm : ∀ k : ℕ, ‖((k.factorial : ℝ)⁻¹) • A ^ k‖ ≤ ‖A‖ ^ k / (k.factorial : ℝ) := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hpow k) (by positivity)
    have hsum_real : HasSum (fun k : ℕ ↦ ‖A‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖A‖) := by
      simpa only [div_eq_inv_mul, smul_eq_mul, Real.exp_eq_exp_ℝ] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖
    have hsum_A : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k) (NormedSpace.exp A) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
    have hsum_norm : Summable fun k : ℕ ↦ ‖((k.factorial : ℝ)⁻¹) • A ^ k‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_real.summable
    have htsum : NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k :=
      hsum_A.tsum_eq.symm
    calc
      ‖NormedSpace.exp A‖ = ‖∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k‖ := by rw [htsum]
      _ ≤ ∑' k : ℕ, ‖((k.factorial : ℝ)⁻¹) • A ^ k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, ‖A‖ ^ k / (k.factorial : ℝ) :=
        hsum_norm.tsum_le_tsum hterm hsum_real.summable
      _ = Real.exp ‖A‖ := hsum_real.tsum_eq

end OperatorNormBound

/-- The exponential of the zero matrix is the identity matrix: `exp 0 = 1`. -/
theorem matrixExp_zero {n : ℕ} : NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  NormedSpace.exp_zero

/-- Matrix exponentiation commutes with transposition: `(exp X)ᵀ = exp (Xᵀ)`. -/
theorem matrixExp_transpose {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (NormedSpace.exp X)ᵀ = NormedSpace.exp Xᵀ :=
  (Matrix.exp_transpose X).symm

/-- If `[X, Y] = 0`, then `exp (X + Y) = exp X * exp Y`. -/
theorem matrixExp_add_of_commutator_eq_zero {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (h : glBracket X Y = 0) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := by
  have hcomm : Commute X Y := sub_eq_zero.mp h
  open scoped Matrix.Norms.Frobenius in
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := frobeniusCompleteSpace
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := TauCeti.normedAlgebraRatOfReal
  exact NormedSpace.exp_add_of_commute hcomm

/-- One-parameter subgroup law `exp ((a + b) • X) = exp (a • X) * exp (b • X)`. -/
theorem matrixExp_add_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    NormedSpace.exp ((a + b) • X) = NormedSpace.exp (a • X) * NormedSpace.exp (b • X) := by
  rw [add_smul]
  apply matrixExp_add_of_commutator_eq_zero
  simp [glBracket_def, smul_smul, mul_comm]

/-- `exp X` is invertible for every real square matrix `X`. -/
theorem isUnit_matrixExp {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (NormedSpace.exp X) :=
  Matrix.isUnit_exp X

/-- Inverse formula `(exp X)⁻¹ = exp (-X)` for the real matrix exponential. -/
theorem matrixExp_inv {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (NormedSpace.exp X)⁻¹ = NormedSpace.exp (-X) :=
  (Matrix.exp_neg X).symm

/-- Conjugation equivariance `exp (C * X * C⁻¹) = C * exp X * C⁻¹` for `C ∈ GL (Fin n) ℝ`. -/
theorem matrixExp_conj {n : ℕ} (C : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp ((C : Matrix (Fin n) (Fin n) ℝ) * X *
        ((C⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) =
      (C : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp X *
        ((C⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.exp_units_conj C X

/-- Jacobi's determinant-trace formula `det (exp X) = Real.exp (trace X)`. -/
theorem det_matrixExp {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (NormedSpace.exp X).det = Real.exp X.trace := by
  simpa [Real.exp_eq_exp_ℝ] using Matrix.det_exp X

/-- Block-diagonal direct sum compatibility `exp (X ⊕ Y) = exp X ⊕ exp Y`. -/
theorem matrixExp_fromBlocks_diagonal {n m : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin m) ℝ) :
    NormedSpace.exp (Matrix.fromBlocks X 0 0 Y) =
      Matrix.fromBlocks (NormedSpace.exp X) 0 0 (NormedSpace.exp Y) :=
  Matrix.exp_fromBlocks_diagonal X Y

/-- Helper: entrywise continuity of `Matrix.adjugate` on real square matrices. -/
private theorem continuous_matrix_adjugate (n : ℕ) :
    Continuous (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hfun : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.adjugate i j) =
      fun A ↦ (A.updateRow j (Pi.single i 1)).det := by
    funext A; exact Matrix.adjugate_apply A i j
  rw [hfun]
  refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    have hconst : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.updateRow r (Pi.single i 1) r c) =
        fun _ ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ) c := by
      funext A; simp [Matrix.updateRow_self]
    rw [hconst]; exact continuous_const
  · have hproj : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.updateRow j (Pi.single i 1) r c) =
        fun A ↦ A r c := by funext A; simp [Matrix.updateRow_ne hr]
    rw [hproj]; exact (continuous_apply c).comp (continuous_apply r)

/-- Helper: matrix inverse `A ↦ A⁻¹` is continuous at every invertible real matrix. -/
private theorem continuousAt_matrix_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) A := by
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hfun : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) =
      fun M ↦ (M.det)⁻¹ • M.adjugate := by
    funext M; simp [Matrix.inv_def]
  rw [hfun]
  exact ((continuous_id.matrix_det.continuousAt.inv₀ hdet_ne)).smul
    (continuous_matrix_adjugate n).continuousAt

/-- Helper: for an invertible real matrix `A`, `(A⁻¹) ^ k = (A ^ k)⁻¹`. -/
private theorem matrix_inv_pow_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (k : ℕ) : (A⁻¹) ^ k = (A ^ k)⁻¹ := by
  obtain ⟨u, rfl⟩ := hA
  have h1 : ((u : Matrix (Fin n) (Fin n) ℝ))⁻¹ = ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : _) :=
    Matrix.inv_eq_right_inv u.mul_inv
  have h2 : (((u ^ k : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (((u ^ k)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : _) :=
    Matrix.inv_eq_right_inv (u ^ k).mul_inv
  rw [h1, ← Units.val_pow_eq_pow_val, inv_pow, ← h2, Units.val_pow_eq_pow_val]

section EulerLimitAux

open scoped Matrix.Norms.Frobenius
attribute [local instance] frobeniusTopologicalSpace frobeniusCompleteSpace
  TauCeti.normedAlgebraRatOfReal

private theorem tendsto_one_add_inv_smul_pow_aux {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun k : ℕ ↦ (1 + ((k : ℝ)⁻¹) • X) ^ k) atTop (𝓝 (NormedSpace.exp X)) := by
  have hbigO := NormedSpace.isBigO_log_one_add_sub_quadratic ℝ (Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨C, hC⟩ := hbigO.bound
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hC
  let u : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ ((k : ℝ)⁻¹) • X
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    simpa [u] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const X
  have hu_norm_lt : ∀ᶠ k : ℕ in atTop, ‖u k‖ < min (min δ 1) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hu_tendsto.eventually
        (Metric.ball_mem_nhds 0 (lt_min (lt_min hδ_pos zero_lt_one) zero_lt_one))
  have hk_pos : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (0 : ℝ)
  have hlog_tendsto : Tendsto (fun k : ℕ ↦ (k : ℕ) • NormedSpace.log (1 + u k)) atTop (𝓝 X) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let M : ℝ := (2⁻¹ + max C 0) * ‖X‖ ^ 2
    have hM_tendsto : Tendsto (fun k : ℕ ↦ M / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM_tendsto
    filter_upwards [hu_norm_lt, hk_pos] with k huk hkp
    have huk_δ : dist (u k) 0 < δ := by
      simpa only [dist_zero_right] using
        huk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have huk_one : ‖u k‖ ≤ 1 :=
      (huk.trans_le (min_le_right _ _)).le
    have hquad : ‖NormedSpace.log (1 + u k) - (u k - (2⁻¹ : ℝ) • (u k) ^ 2)‖ ≤
        C * ‖u k‖ ^ 3 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)] using hδ huk_δ
    have hdiff : ‖NormedSpace.log (1 + u k) - u k‖ ≤ (2⁻¹ + max C 0) * ‖u k‖ ^ 2 := by
      have hsplit : NormedSpace.log (1 + u k) - u k =
          (NormedSpace.log (1 + u k) - (u k - (2⁻¹ : ℝ) • (u k) ^ 2)) -
            (2⁻¹ : ℝ) • (u k) ^ 2 := by abel
      rw [hsplit]
      have hsq : ‖(2⁻¹ : ℝ) • (u k) ^ 2‖ ≤ 2⁻¹ * ‖u k‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (by decide)) (by norm_num)
      have hcube : C * ‖u k‖ ^ 3 ≤ max C 0 * ‖u k‖ ^ 2 := by
        have h1 : ‖u k‖ ^ 3 ≤ ‖u k‖ ^ 2 := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (sq_nonneg _) huk_one
        calc C * ‖u k‖ ^ 3 ≤ max C 0 * ‖u k‖ ^ 3 :=
              mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg _) 3)
          _ ≤ max C 0 * ‖u k‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (le_max_right C 0)
      calc ‖(NormedSpace.log (1 + u k) - (u k - (2⁻¹ : ℝ) • (u k) ^ 2)) -
              (2⁻¹ : ℝ) • (u k) ^ 2‖
          ≤ ‖NormedSpace.log (1 + u k) - (u k - (2⁻¹ : ℝ) • (u k) ^ 2)‖ +
              ‖(2⁻¹ : ℝ) • (u k) ^ 2‖ := norm_sub_le _ _
        _ ≤ C * ‖u k‖ ^ 3 + 2⁻¹ * ‖u k‖ ^ 2 := add_le_add hquad hsq
        _ ≤ max C 0 * ‖u k‖ ^ 2 + 2⁻¹ * ‖u k‖ ^ 2 := add_le_add_left hcube _
        _ = (2⁻¹ + max C 0) * ‖u k‖ ^ 2 := by ring
    have hsmul_sub : (k : ℕ) • NormedSpace.log (1 + u k) - X =
        (k : ℝ) • (NormedSpace.log (1 + u k) - u k) := by
      rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hkp.ne', one_smul]
    rw [hsmul_sub, norm_smul, Real.norm_of_nonneg hkp.le]
    have huk_norm : ‖u k‖ = (k : ℝ)⁻¹ * ‖X‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hkp.le)]
    calc (k : ℝ) * ‖NormedSpace.log (1 + u k) - u k‖
        ≤ (k : ℝ) * ((2⁻¹ + max C 0) * ‖u k‖ ^ 2) := mul_le_mul_of_nonneg_left hdiff hkp.le
      _ = (k : ℝ) * ((2⁻¹ + max C 0) * ((k : ℝ)⁻¹ * ‖X‖) ^ 2) := by rw [huk_norm]
      _ = M / (k : ℝ) := by dsimp only [M]; field_simp [hkp.ne']
  have hexp_tendsto :
      Tendsto (fun k : ℕ ↦ NormedSpace.exp ((k : ℕ) • NormedSpace.log (1 + u k)))
        atTop (𝓝 (NormedSpace.exp X)) :=
    (NormedSpace.exp_continuous.tendsto X).comp hlog_tendsto
  refine hexp_tendsto.congr' ?_
  filter_upwards [hu_norm_lt] with k huk
  have hmem : 1 + u k ∈ Metric.ball (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact huk.trans_le (min_le_right _ _)
  rw [NormedSpace.exp_nsmul, NormedSpace.exp_log_of_mem_ball hmem]

end EulerLimitAux

/-- First Euler product limit `((1 + k⁻¹ • X) ^ k) → exp X` as `k → ∞`. -/
theorem tendsto_one_add_inv_smul_pow {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun k : ℕ ↦ (1 + ((k : ℝ)⁻¹) • X) ^ k) atTop (𝓝 (NormedSpace.exp X)) :=
  tendsto_one_add_inv_smul_pow_aux X

/-- For all sufficiently large `k : ℕ`, `1 - k⁻¹ • X` is invertible. -/
theorem eventually_isUnit_one_sub_inv_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ∀ᶠ k : ℕ in atTop, IsUnit (1 - ((k : ℝ)⁻¹) • X) := by
  open scoped Matrix.Norms.Frobenius in
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := frobeniusCompleteSpace
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := TauCeti.normedAlgebraRatOfReal
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹) • (-X)) atTop (𝓝 0) := by
    simpa using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const (-X)
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
  have hmem : 1 - ((k : ℝ)⁻¹) • X ∈ Metric.ball (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    simpa [Metric.mem_ball, dist_zero_right, smul_neg, norm_neg] using hk
  rw [← NormedSpace.exp_log_of_mem_ball hmem]
  exact Matrix.isUnit_exp _

/-- Second Euler product limit `((1 - k⁻¹ • X)⁻¹) ^ k → exp X` as `k → ∞`. -/
theorem tendsto_one_sub_inv_smul_inv_pow {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun k : ℕ ↦ ((1 - ((k : ℝ)⁻¹) • X)⁻¹) ^ k) atTop (𝓝 (NormedSpace.exp X)) := by
  have hneg : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ)⁻¹) • X) ^ k) atTop
      (𝓝 (NormedSpace.exp (-X))) := by
    simpa only [smul_neg, ← sub_eq_add_neg] using tendsto_one_add_inv_smul_pow (-X)
  have hinv : Tendsto (fun k : ℕ ↦ ((1 - ((k : ℝ)⁻¹) • X) ^ k)⁻¹) atTop
      (𝓝 (NormedSpace.exp (-X))⁻¹) :=
    (continuousAt_matrix_inv (Matrix.isUnit_exp (-X))).tendsto.comp hneg
  rw [matrixExp_inv, neg_neg] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_isUnit_one_sub_inv_smul X] with k hk
  exact (matrix_inv_pow_of_isUnit hk k).symm

end MatrixExpCore

/-! ### Section 6.2: Smooth One-Parameter Subgroups and `gl(n, ℝ) = T_1 GL(n, ℝ)` -/

section MatrixExpSmooth

/-- The matrix exponential lifted into the general linear group `GL (Fin n) ℝ`. -/
@[nolint defsWithUnderscore]
def matrixExpGL {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : GL (Fin n) ℝ where
  val := NormedSpace.exp X
  inv := NormedSpace.exp (-X)
  val_inv := Matrix.exp_mul_exp_neg X
  inv_val := Matrix.exp_neg_mul_exp X

@[simp]
theorem coe_matrixExpGL {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (matrixExpGL X : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp X := by rfl

section GLTopology

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal

/-- Smoothness in `Matrix (Fin n) (Fin n) ℝ`: `t ↦ exp (t • X)` is `C^∞` on `ℝ`. -/
theorem contDiff_matrixExp_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ NormedSpace.exp (t • X)) := by
  have h : ContDiff ℝ ∞ (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → _) :=
    NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ∞)
  exact h.comp (contDiff_id.smul contDiff_const)

/-- Smoothness as a curve in `GL (Fin n) ℝ`: `t ↦ matrixExpGL (t • X)` is `C^∞`. -/
theorem contMDiff_matrixExpGL_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ (fun t : ℝ ↦ matrixExpGL (t • X)) := by
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  exact (contDiff_matrixExp_smul X).contMDiff

/-- Derivative formula `d/dt exp (t • X) = X * exp (t • X)` along a one-parameter subgroup. -/
theorem hasDerivAt_matrixExp_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • X)) (X * NormedSpace.exp (t • X)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X t
  have hcomm : NormedSpace.exp (t • X) * X = X * NormedSpace.exp (t • X) := by
    have hc : Commute (t • X) X := by simp [Commute, SemiconjBy]
    exact hc.exp_left
  rwa [hcomm] at h

/-- Derivative at zero `(d/dt)|_{t=0} exp (t • X) = X`. -/
theorem hasDerivAt_matrixExp_smul_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • X)) X 0 := by
  simpa using hasDerivAt_matrixExp_smul X 0

/-- Dimension formula `dim gl(n, ℝ) = n ^ 2`. -/
theorem finrank_gl (n : ℕ) : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n ^ 2 := by
  simp [Module.finrank_matrix, sq]

/-- Tangent space dimension `dim (T_1 GL(n, ℝ)) = n ^ 2`. -/
theorem finrank_groupLieAlgebra_gl (n : ℕ) :
    Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)) = n ^ 2 :=
  finrank_gl n

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Canonical Lie algebra isomorphism `gl(n, ℝ) ≃ₗ⁅ℝ⁆ T_1 GL(n, ℝ)`. -/
@[nolint defsWithUnderscore]
def glLieEquivGroupLieAlgebra (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) := by
  have _ : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℝ) := inferInstance
  exact (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm.trans
    (leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (G := GL (Fin n) ℝ)
      BoundarylessManifold.isInteriorPoint)

end GLTopology

end MatrixExpSmooth

/-! ### Section 6.2: Special Linear and Orthogonal Examples -/

section ClassicalMatrixExamples

/-- A real matrix `X` generates a one-parameter subgroup of determinant-one matrices if and only
if `trace X = 0`. -/
theorem forall_det_matrixExp_smul_eq_one_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (∀ t : ℝ, (NormedSpace.exp (t • X)).det = 1) ↔ X.trace = 0 := by
  let _ : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
  simpa only [LieAlgebra.SpecialLinear.mem_sl_iff] using
    Matrix.forall_det_exp_smul_eq_one_iff_mem_sl X

/-- For `0 < n`, the special linear Lie algebra `sl(n, ℝ)` has real dimension `n ^ 2 - 1`. -/
theorem finrank_sl {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) = n ^ 2 - 1 := by
  let tr := Matrix.traceLinearMap (Fin n) ℝ ℝ
  have hsurj : LinearMap.range tr = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ r, ?_⟩
    simp [tr]
  have hker : Module.finrank ℝ (LinearMap.ker tr) + Module.finrank ℝ (LinearMap.range tr) =
      Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) := by
    rw [add_comm]
    exact LinearMap.finrank_range_add_finrank_ker tr
  rw [hsurj, finrank_top, Module.finrank_self, finrank_gl] at hker
  change Module.finrank ℝ (LinearMap.ker tr) = n ^ 2 - 1
  omega

/-- For `n ≥ 1`, the orthogonal group `O(n, ℝ)` is not connected, witnessed by `1` (`det = 1`) and
`Matrix.reflectDiag 0` (`det = -1`). -/
theorem not_isConnected_orthogonalGroup {n : ℕ} [NeZero n] :
    ¬ IsConnected (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  intro hconn
  have hpre : IsPreconnected (Matrix.det ''
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) :=
    hconn.isPreconnected.image Matrix.det continuous_id.matrix_det.continuousOn
  have h1 : (1 : ℝ) ∈ Matrix.det ''
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨1, (Matrix.orthogonalGroup (Fin n) ℝ).one_mem, Matrix.det_one⟩
  have hneg1 : (-1 : ℝ) ∈ Matrix.det ''
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    refine ⟨Matrix.reflectDiag (0 : Fin n), ?_, Matrix.det_reflectDiag 0⟩
    change Matrix.reflectDiag (0 : Fin n) ∈ Matrix.orthogonalGroup (Fin n) ℝ
    rw [Matrix.mem_orthogonalGroup_iff]
    have hsymm : (Matrix.reflectDiag (0 : Fin n))ᵀ = Matrix.reflectDiag (0 : Fin n) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.reflectDiag_apply, hij, eq_comm]
    rw [hsymm, Matrix.reflectDiag_mul_self]
  have h0 : (0 : ℝ) ∈ Matrix.det ''
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    hpre.Icc_subset hneg1 h1 ⟨by norm_num, by norm_num⟩
  obtain ⟨A, hA, hdet0⟩ := h0
  have hunit : IsUnit A.det := Matrix.det_of_mem_unitary hA |> fun hu ↦
    isUnit_iff_exists_inv.mpr
      ⟨star A.det, by simpa [mul_comm] using Unitary.star_mul_self_of_mem hu⟩
  exact hunit.ne_zero hdet0

/-- Infinitesimal generator characterization of `o(n, ℝ)`: `exp (t • X) ∈ O(n, ℝ)` for all `t : ℝ`
iff `X` is skew-symmetric (`X ∈ so(n, ℝ)`). -/
theorem forall_matrixExp_smul_mem_orthogonalGroup_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (∀ t : ℝ, NormedSpace.exp (t • X) ∈ Matrix.orthogonalGroup (Fin n) ℝ) ↔
      X ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ :=
  Matrix.forall_exp_smul_mem_orthogonalGroup_iff_mem_so X

/-- Infinitesimal generator characterization of `so(n, ℝ)`: `exp (t • X) ∈ SO(n, ℝ)` for all
`t : ℝ` iff `X ∈ so(n, ℝ)`. -/
theorem forall_matrixExp_smul_mem_specialOrthogonalGroup_iff {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (∀ t : ℝ, NormedSpace.exp (t • X) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ↔
      X ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ :=
  Matrix.forall_exp_smul_mem_specialOrthogonalGroup_iff_mem_so X

end ClassicalMatrixExamples

/-! ### Section 6.2: Hilbert–Schmidt Norm and Matrix Logarithm -/

section MatrixLog

/-- The Hilbert–Schmidt (Frobenius) norm `√(∑_{i,j} x_{i,j}²)` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[nolint defsWithUnderscore]
def frobeniusNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2)

/-- Definitional formula for `frobeniusNorm`. -/
theorem frobeniusNorm_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm X = Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2) := by rfl

/-- `frobeniusNorm` agrees identically with Mathlib's `Matrix.frobeniusNormedAddCommGroup` norm. -/
theorem frobeniusNorm_eq_frobenius_norm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    @Norm.norm (Matrix (Fin n) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toNorm X = frobeniusNorm X := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  rw [Matrix.frobenius_norm_def, frobeniusNorm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ‖X i j‖ ^ (2 : ℝ) = (X i j) ^ 2 := by
    rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  exact h1

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobeniusNorm X :=
  Real.sqrt_nonneg _

/-- Definiteness of `frobeniusNorm`: `frobeniusNorm X = 0 ↔ X = 0`. -/
theorem frobeniusNorm_eq_zero_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm X = 0 ↔ X = 0 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  rw [← frobeniusNorm_eq_frobenius_norm, norm_eq_zero]

/-- Triangle inequality for `frobeniusNorm`. -/
theorem frobeniusNorm_add_le {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (X + Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  simpa only [← frobeniusNorm_eq_frobenius_norm] using norm_add_le X Y

/-- Submultiplicativity of `frobeniusNorm`. -/
theorem frobeniusNorm_mul_le {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (X * Y) ≤ frobeniusNorm X * frobeniusNorm Y := by
  let _ := Matrix.frobeniusNormedRing (m := Fin n) (α := ℝ)
  simpa only [← frobeniusNorm_eq_frobenius_norm] using norm_mul_le X Y

/-- Positive homogeneity of `frobeniusNorm`. -/
theorem frobeniusNorm_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (c • X) = |c| * frobeniusNorm X := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := Fin n) (n := Fin n) (α := ℝ)
  simpa only [← frobeniusNorm_eq_frobenius_norm, Real.norm_eq_abs] using norm_smul c X

/-- The matrix logarithm power series `∑_{k=0}^∞ ((-1)^k / (k + 1)) • (X - 1)^(k + 1)`. -/
@[nolint defsWithUnderscore]
def matrixLog {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • (X - 1) ^ (k + 1)

/-- Definitional expansion of `matrixLog`. -/
theorem matrixLog_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    matrixLog X = ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • (X - 1) ^ (k + 1) := by rfl

/-- `matrixLog` coincides with Mathlib's `NormedSpace.log` on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem matrixLog_eq_normedSpaceLog {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    matrixLog X = NormedSpace.log X := by
  rw [matrixLog_def, NormedSpace.log_eq_tsum ℝ]
  let g : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ ((-1 : ℝ) ^ (k + 1) / (k : ℝ)) • (X - 1) ^ k
  have hsucc (k : ℕ) : g (k + 1) = ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • (X - 1) ^ (k + 1) := by
    simp only [g, pow_succ]
    congr 1
    ring
  have hiff : Summable g ↔
      Summable (fun k : ℕ ↦ ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • (X - 1) ^ (k + 1)) := by
    rw [← summable_nat_add_iff (f := g) 1]
    simp_rw [hsucc]
  by_cases hg : Summable g
  · change ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • (X - 1) ^ (k + 1) = ∑' k : ℕ, g k
    rw [hg.tsum_eq_zero_add]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, zero_add]
    simp_rw [hsucc]
  · change ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • (X - 1) ^ (k + 1) = ∑' k : ℕ, g k
    rw [tsum_eq_zero_of_not_summable hg, tsum_eq_zero_of_not_summable (mt hiff.mpr hg)]

section FrobeniusLogAux

open scoped Matrix.Norms.Frobenius
attribute [local instance] frobeniusTopologicalSpace frobeniusCompleteSpace
  TauCeti.normedAlgebraRatOfReal

private theorem summable_matrixLog_of_frobeniusNorm_lt_one_aux {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : frobeniusNorm (X - 1) < 1) :
    Summable fun k : ℕ ↦ ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • (X - 1) ^ (k + 1) := by
  have hnorm : ‖X - 1‖ < 1 := by rwa [frobeniusNorm_eq_frobenius_norm]
  have hsum := NormedSpace.logSeries_summable_of_norm_lt_one ℝ (Matrix (Fin n) (Fin n) ℝ) hnorm
  have hshift := (summable_nat_add_iff 1).mpr hsum
  refine hshift.congr fun k ↦ ?_
  simp only [pow_succ]
  congr 1
  ring

private theorem matrixExp_matrixLog_of_frobeniusNorm_lt_one_aux {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : frobeniusNorm (X - 1) < 1) :
    NormedSpace.exp (matrixLog X) = X := by
  rw [matrixLog_eq_normedSpaceLog]
  have hball : X ∈ Metric.ball (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
    rw [Metric.mem_ball, dist_eq_norm, frobeniusNorm_eq_frobenius_norm]
    exact hX
  exact NormedSpace.exp_log_of_mem_ball hball

end FrobeniusLogAux

/-- The `matrixLog` power series is summable whenever `frobeniusNorm (X - 1) < 1`. -/
theorem summable_matrixLog_of_frobeniusNorm_lt_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : frobeniusNorm (X - 1) < 1) :
    Summable fun k : ℕ ↦ ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • (X - 1) ^ (k + 1) :=
  summable_matrixLog_of_frobeniusNorm_lt_one_aux hX

/-- If `frobeniusNorm (X - 1) < 1`, then `exp (matrixLog X) = X`. -/
theorem matrixExp_matrixLog_of_frobeniusNorm_lt_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : frobeniusNorm (X - 1) < 1) :
    NormedSpace.exp (matrixLog X) = X :=
  matrixExp_matrixLog_of_frobeniusNorm_lt_one_aux hX

/-- If `N ^ n = 0`, then `matrixLog (1 + N)` truncates to the finite polynomial sum
`∑ k ∈ Finset.Ico 1 n, ((-1)^(k + 1) / k) • N ^ k`. -/
theorem matrixLog_one_add_nilpotent {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N ^ n = 0) :
    matrixLog (1 + N) =
      ∑ k ∈ Finset.Ico 1 n, ((-1 : ℝ) ^ (k + 1) / (k : ℝ)) • N ^ k := by
  rw [matrixLog_def]
  simp only [add_sub_cancel_left]
  have hvanish : ∀ k : ℕ, k ∉ Finset.range (n - 1) →
      ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • N ^ (k + 1) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hge : n ≤ k + 1 := by omega
    have hpow : N ^ (k + 1) = 0 := by
      rw [← Nat.add_sub_of_le hge, pow_add, hN, Matrix.zero_mul]
    rw [hpow, smul_zero]
  rw [tsum_eq_sum hvanish]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    omega
  · intro k₁ _ k₂ _ h; omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    congr 1
    simp [pow_succ, mul_comm]

section FrobeniusAnalyticAux

open scoped Matrix.Norms.Frobenius
attribute [local instance] frobeniusTopologicalSpace frobeniusCompleteSpace
  TauCeti.normedAlgebraRatOfReal

private theorem matrixExp_matrixLog_one_add_nilpotent_aux {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N ^ n = 0) :
    NormedSpace.exp (matrixLog (1 + N)) = 1 + N := by
  let p : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ ∑ k ∈ Finset.Ico 1 n, (((-1 : ℝ) ^ (k + 1) / (k : ℝ)) * t ^ k) • N ^ k
  have hp_eq (t : ℝ) : p t = matrixLog (1 + t • N) := by
    have htN : (t • N) ^ n = 0 := by rw [smul_pow, hN, smul_zero]
    rw [matrixLog_one_add_nilpotent htN]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_pow, smul_smul]
  have hp_analytic : AnalyticOnNhd ℝ p Set.univ := by
    intro t _
    refine Finset.analyticAt_fun_sum (Finset.Ico 1 n) fun k _ ↦ ?_
    exact ((analyticAt_const (𝕜 := ℝ)).fun_mul ((analyticAt_id (𝕜 := ℝ)).fun_pow k)).fun_smul
      (analyticAt_const (𝕜 := ℝ))
  have hf_analytic : AnalyticOnNhd ℝ (fun t : ℝ ↦ NormedSpace.exp (p t)) Set.univ :=
    fun t ht ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) (p t)).comp (hp_analytic t ht)
  have hg_analytic : AnalyticOnNhd ℝ (fun t : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + t • N)
      Set.univ :=
    fun _ _ ↦ (analyticAt_const (𝕜 := ℝ)).fun_add
      ((analyticAt_id (𝕜 := ℝ)).fun_smul (analyticAt_const (𝕜 := ℝ)))
  have hev : (fun t : ℝ ↦ NormedSpace.exp (p t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + t • N := by
    have hcont : Tendsto (fun t : ℝ ↦ ‖t • N‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ ↦ t • N := continuous_id.smul continuous_const
      simpa using hc.norm.tendsto 0
    filter_upwards [hcont.eventually (Iio_mem_nhds zero_lt_one)] with t ht
    rw [hp_eq t]
    refine matrixExp_matrixLog_of_frobeniusNorm_lt_one_aux ?_
    rw [add_sub_cancel_left, ← frobeniusNorm_eq_frobenius_norm]
    exact ht
  have heq := hf_analytic.eqOn_of_preconnected_of_eventuallyEq hg_analytic isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) hev (Set.mem_univ (1 : ℝ))
  simpa [hp_eq 1] using heq

private theorem frobeniusNorm_one_sub_exp_lt_one_aux {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : frobeniusNorm X < Real.log 2) :
    frobeniusNorm (1 - NormedSpace.exp X) < 1 := by
  have hX_norm : ‖X‖ < Real.log 2 := by rwa [frobeniusNorm_eq_frobenius_norm]
  rw [← frobeniusNorm_eq_frobenius_norm, norm_sub_rev]
  have hsum_A : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • X ^ k) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hsum_tail : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1))
      (NormedSpace.exp X - 1) := by
    have h0 := (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • X ^ k)).mpr hsum_A
    simpa [Finset.sum_range_one] using h0
  have hterm : ∀ k : ℕ, ‖(((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ ≤
      ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos k)) (by positivity)
  have hsum_real_all : HasSum (fun k : ℕ ↦ ‖X‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖X‖) := by
    simpa only [div_eq_inv_mul, smul_eq_mul, Real.exp_eq_exp_ℝ] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
  have hsum_real : HasSum (fun k : ℕ ↦ ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ))
      (Real.exp ‖X‖ - 1) := by
    have h0 := (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ ‖X‖ ^ k / (k.factorial : ℝ))).mpr
      hsum_real_all
    simpa [Finset.sum_range_one] using h0
  have hsum_norm : Summable fun k : ℕ ↦ ‖(((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_real.summable
  have htsum : NormedSpace.exp X - 1 = ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1) :=
    hsum_tail.tsum_eq.symm
  have hle : ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
    calc ‖NormedSpace.exp X - 1‖
        = ‖∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ := by rw [htsum]
      _ ≤ ∑' k : ℕ, ‖(((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
          hsum_norm.tsum_le_tsum hterm hsum_real.summable
      _ = Real.exp ‖X‖ - 1 := hsum_real.tsum_eq
  have hexp_lt : Real.exp ‖X‖ < 2 := by
    calc Real.exp ‖X‖ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hX_norm
      _ = 2 := Real.exp_log (by norm_num)
  linarith

private theorem frobenius_normedSpaceLog_matrixExp {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : frobeniusNorm X < Real.log 2) :
    NormedSpace.log (NormedSpace.exp X) = X := by
  rcases eq_or_ne X 0 with rfl | hXne
  · simp
  have hXpos : 0 < frobeniusNorm X :=
    lt_of_le_of_ne (frobeniusNorm_nonneg X) (Ne.symm ((frobeniusNorm_eq_zero_iff X).not.mpr hXne))
  let δ : ℝ := (Real.log 2 - frobeniusNorm X) / (2 * frobeniusNorm X)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hX) (by positivity)
  let U : Set ℝ := Set.Ioo (-δ) (1 + δ)
  have hmem_ball : ∀ t ∈ U, NormedSpace.exp (t • X) ∈
      Metric.ball (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
    intro t ht
    have habs : |t| < 1 + δ := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    have htX : frobeniusNorm (t • X) < Real.log 2 := by
      rw [frobeniusNorm_smul]
      calc |t| * frobeniusNorm X < (1 + δ) * frobeniusNorm X :=
            mul_lt_mul_of_pos_right habs hXpos
        _ = (Real.log 2 + frobeniusNorm X) / 2 := by
            dsimp only [δ]; field_simp [hXpos.ne']; ring
        _ < Real.log 2 := by linarith
    have hsub := frobeniusNorm_one_sub_exp_lt_one_aux htX
    rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub, frobeniusNorm_eq_frobenius_norm]
    exact hsub
  have hlog_an : AnalyticOnNhd ℝ (NormedSpace.log : Matrix (Fin n) (Fin n) ℝ → _)
      (Metric.ball (1 : Matrix (Fin n) (Fin n) ℝ) 1) := by
    intro y hy
    have hps := NormedSpace.log_hasFPowerSeriesOnBall ℝ (Matrix (Fin n) (Fin n) ℝ)
    have hed : edist y 1 < 1 := by
      rw [edist_dist, ENNReal.ofReal_lt_one]
      exact Metric.mem_ball.mp hy
    exact hps.analyticAt_of_mem hed
  have hf_an : AnalyticOnNhd ℝ (fun t : ℝ ↦ NormedSpace.log (NormedSpace.exp (t • X))) U := by
    intro t ht
    have hlin : AnalyticAt ℝ (fun s : ℝ ↦ s • X) t :=
      (analyticAt_id (𝕜 := ℝ)).fun_smul (analyticAt_const (𝕜 := ℝ))
    have hexp_an : AnalyticAt ℝ (fun s : ℝ ↦ NormedSpace.exp (s • X)) t :=
      AnalyticAt.comp (f := fun s : ℝ ↦ s • X)
        (NormedSpace.exp_analytic (𝕂 := ℝ) (t • X)) hlin
    exact AnalyticAt.comp (f := fun s : ℝ ↦ NormedSpace.exp (s • X))
      (hlog_an _ (hmem_ball t ht)) hexp_an
  have hg_an : AnalyticOnNhd ℝ (fun t : ℝ ↦ t • X) U :=
    fun _ _ ↦ (analyticAt_id (𝕜 := ℝ)).fun_smul (analyticAt_const (𝕜 := ℝ))
  have hev : (fun t : ℝ ↦ NormedSpace.log (NormedSpace.exp (t • X))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t • X := by
    have hc : Continuous fun t : ℝ ↦ t • X := continuous_id.smul continuous_const
    have hcont : Tendsto (fun t : ℝ ↦ t • X) (𝓝 (0 : ℝ)) (𝓝 (0 : Matrix (Fin n) (Fin n) ℝ)) := by
      simpa using hc.tendsto 0
    exact hcont.eventually (NormedSpace.eventually_log_exp (Matrix (Fin n) (Fin n) ℝ))
  have h0U : (0 : ℝ) ∈ U := ⟨by linarith, by linarith⟩
  have h1U : (1 : ℝ) ∈ U := ⟨by linarith, by linarith⟩
  have heq := hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_Ioo h0U hev h1U
  simpa using heq

private theorem matrixLog_matrixExp_of_frobeniusNorm_lt_log_two_aux {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : frobeniusNorm X < Real.log 2) :
    matrixLog (NormedSpace.exp X) = X := by
  rw [matrixLog_eq_normedSpaceLog]
  exact frobenius_normedSpaceLog_matrixExp hX

end FrobeniusAnalyticAux

/-- Exponential inverse for unipotent matrices: if `N ^ n = 0`, then
`exp (matrixLog (1 + N)) = 1 + N`. -/
theorem matrixExp_matrixLog_one_add_nilpotent {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N ^ n = 0) :
    NormedSpace.exp (matrixLog (1 + N)) = 1 + N :=
  matrixExp_matrixLog_one_add_nilpotent_aux hN

/-- If `frobeniusNorm X < Real.log 2`, then `frobeniusNorm (1 - exp X) < 1`. -/
theorem frobeniusNorm_one_sub_exp_lt_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : frobeniusNorm X < Real.log 2) :
    frobeniusNorm (1 - NormedSpace.exp X) < 1 :=
  frobeniusNorm_one_sub_exp_lt_one_aux hX

/-- If `frobeniusNorm X < Real.log 2` (which implies `frobeniusNorm (1 - exp X) < 1` via
`frobeniusNorm_one_sub_exp_lt_one`), then `matrixLog (exp X) = X`. -/
theorem matrixLog_matrixExp_of_frobeniusNorm_lt_log_two {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : frobeniusNorm X < Real.log 2) :
    matrixLog (NormedSpace.exp X) = X :=
  matrixLog_matrixExp_of_frobeniusNorm_lt_log_two_aux hX

end MatrixLog

/-! ### Section 6.2: Surjectivity Counterexamples and Repaired Theorems -/

section SurjectivityErratum

/-- For every `n ≥ 1`, the diagonal reflection `Matrix.reflectDiag 0` is invertible (`det = -1`)
yet does not lie in the image of the real matrix exponential. -/
theorem reflectDiag_isUnit_and_notMem_range_matrixExp {n : ℕ} [NeZero n] :
    IsUnit (Matrix.reflectDiag (0 : Fin n)) ∧
      (Matrix.reflectDiag (0 : Fin n)).det = -1 ∧
      Matrix.reflectDiag (0 : Fin n) ∉
        Set.range (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  have hdet : (Matrix.reflectDiag (0 : Fin n)).det = -1 := Matrix.det_reflectDiag 0
  refine ⟨?_, hdet, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_one.neg
  · rintro ⟨A, hA⟩
    have hpos : 0 < (NormedSpace.exp A).det := Matrix.det_exp_pos A
    rw [hA, hdet] at hpos
    linarith

/-- Explicit `2 × 2` Jordan block `![![-1, 1], ![0, -1]]` in `SL(2, ℝ)` that has no real square
root and hence no real matrix logarithm. -/
@[nolint defsWithUnderscore]
def negOneJordan2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 1], ![0, -1]]

/-- Definitional formula for `negOneJordan2`. -/
theorem negOneJordan2_def :
    negOneJordan2 = Matrix.of ![![(-1 : ℝ), 1], ![0, -1]] := by rfl

/-- `negOneJordan2` has determinant `1`. -/
theorem det_negOneJordan2 : negOneJordan2.det = 1 := by
  simp [negOneJordan2, Matrix.det_fin_two]

/-- `negOneJordan2` is invertible (`negOneJordan2 ∈ SL(2, ℝ) ⊂ GL(2, ℝ)`). -/
theorem isUnit_negOneJordan2 : IsUnit negOneJordan2 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_negOneJordan2]
  exact isUnit_one

/-- Even within `SL(2, ℝ)` (`det = 1`), `negOneJordan2` does not lie in the image of the real
matrix exponential. -/
theorem negOneJordan2_notMem_range_matrixExp :
    negOneJordan2 ∉
      Set.range (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) := by
  intro hmem
  obtain ⟨B, hB⟩ := Matrix.exists_sq_of_mem_range_exp hmem
  have h00 : B 0 0 * B 0 0 + B 0 1 * B 1 0 = -1 := by
    have h := congrFun (congrFun hB 0) 0
    simpa [negOneJordan2, sq, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have h01 : (B 0 0 + B 1 1) * B 0 1 = 1 := by
    have h := congrFun (congrFun hB 0) 1
    have h' : B 0 0 * B 0 1 + B 0 1 * B 1 1 = 1 := by
      simpa [negOneJordan2, sq, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
    linarith
  have h10 : (B 0 0 + B 1 1) * B 1 0 = 0 := by
    have h := congrFun (congrFun hB 1) 0
    have h' : B 1 0 * B 0 0 + B 1 1 * B 1 0 = 0 := by
      simpa [negOneJordan2, sq, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
    linarith
  have htr : B 0 0 + B 1 1 ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at h01; exact zero_ne_one h01
  have hc : B 1 0 = 0 := (mul_eq_zero.mp h10).resolve_left htr
  rw [hc, mul_zero, add_zero] at h00
  nlinarith [sq_nonneg (B 0 0)]

section Skew2Aux

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal

private theorem skew2_exp_neg_mul_rot (a : ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
    NormedSpace.exp ((-a) • J) *
      (Real.cos a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin a • J) = 1 := by
  intro J
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    Real.sin t • J
  have hJsq : J * J = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_deriv (t : ℝ) : HasDerivAt R (J * R t) t := by
    have h1 : HasDerivAt R ((-Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos t • J) t :=
      (Real.hasDerivAt_cos t).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ) |>.add
        ((Real.hasDerivAt_sin t).smul_const J)
    have heq : (-Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos t • J = J * R t := by
      simp only [R, mul_add, mul_smul_comm, Matrix.mul_one, hJsq, smul_neg, neg_smul, add_comm]
    rwa [heq] at h1
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp ((-t) • J) * R t
  have hg_deriv (t : ℝ) : HasDerivAt g 0 t := by
    have hexp_d : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • J))
        (NormedSpace.exp ((-t) • J) * (-J)) t := by
      have hneg := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-J) t
      have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (-J))) =
          fun s : ℝ ↦ NormedSpace.exp ((-s) • J) := by
        funext s; simp [smul_neg, neg_smul]
      have hval : NormedSpace.exp (t • (-J)) * (-J) = NormedSpace.exp ((-t) • J) * (-J) := by
        rw [smul_neg, neg_smul]
      rwa [hfun, hval] at hneg
    have hprod := hexp_d.mul (hR_deriv t)
    have hzero : NormedSpace.exp ((-t) • J) * (-J) * R t +
        NormedSpace.exp ((-t) • J) * (J * R t) = 0 := by
      simp [Matrix.mul_assoc]
    rwa [hzero] at hprod
  have hga : g a = g 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hg_deriv t).differentiableAt) (fun t ↦ (hg_deriv t).deriv) a 0
  have hg0 : g 0 = 1 := by simp [g, R, NormedSpace.exp_zero]
  exact hga.trans hg0

end Skew2Aux

/-- Closed-form exponential of the `2 × 2` skew-symmetric matrix `![![0, -a], ![a, 0]]`. -/
theorem matrixExp_skew2 (a : ℝ) :
    NormedSpace.exp (Matrix.of ![![(0 : ℝ), -a], ![a, 0]]) =
      Matrix.of ![![Real.cos a, -Real.sin a], ![Real.sin a, Real.cos a]] := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Real.cos a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin a • J
  have hga : NormedSpace.exp ((-a) • J) * R = 1 := skew2_exp_neg_mul_rot a
  have hRa : R = Matrix.of ![![Real.cos a, -Real.sin a], ![Real.sin a, Real.cos a]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, J]
  have haJ : a • J = Matrix.of ![![(0 : ℝ), -a], ![a, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  rw [← haJ, ← hRa]
  calc NormedSpace.exp (a • J)
      = NormedSpace.exp (a • J) * (NormedSpace.exp ((-a) • J) * R) := by
        rw [hga, Matrix.mul_one]
    _ = (NormedSpace.exp (a • J) * NormedSpace.exp (-(a • J))) * R := by
        rw [← Matrix.mul_assoc, neg_smul]
    _ = R := by rw [Matrix.exp_mul_exp_neg, Matrix.one_mul]

/-- The real matrix exponential is not injective on `2 × 2` matrices, witnessed by `a = 0` and
`a = 2π`. -/
theorem not_injective_matrixExp_two :
    ¬ Function.Injective
      (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) := by
  intro hinj
  have heq : NormedSpace.exp (Matrix.of ![![(0 : ℝ), -(2 * Real.pi)], ![2 * Real.pi, 0]]) =
      NormedSpace.exp (Matrix.of ![![(0 : ℝ), -0], ![0, 0]]) := by
    rw [matrixExp_skew2 (2 * Real.pi), matrixExp_skew2 0]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  have hmat := hinj heq
  have h2pi : 2 * Real.pi = 0 := by
    simpa using congrFun (congrFun hmat 1) 0
  linarith [Real.pi_pos]

/-- For every `n ≥ 1`, the lifted real matrix exponential `matrixExpGL : gl(n, ℝ) → GL(n, ℝ)` is
not bijective (since it is not surjective). -/
theorem not_bijective_matrixExpGL {n : ℕ} [NeZero n] :
    ¬ Function.Bijective (matrixExpGL (n := n)) := by
  intro hbij
  obtain ⟨hunit, _, hnotmem⟩ := reflectDiag_isUnit_and_notMem_range_matrixExp (n := n)
  obtain ⟨A, hA⟩ := hbij.2 hunit.unit
  exact hnotmem
    ⟨A, (coe_matrixExpGL A).symm.trans ((congrArg Units.val hA).trans hunit.unit_spec)⟩

/-- Every invertible complex matrix lies in the image of the complex matrix exponential. -/
theorem complex_generalLinearGroup_mem_range_exp {n : ℕ} (X : GL (Fin n) ℂ) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp A = (X : Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.mem_range_exp_of_isUnit X.isUnit

/-- Culver's criterion over `ℝ`: an invertible real matrix `X ∈ GL (Fin n) ℝ` has a real matrix
logarithm if and only if `X` is a square in `GL (Fin n) ℝ`. -/
theorem real_generalLinearGroup_mem_range_exp_iff {n : ℕ} (X : GL (Fin n) ℝ) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ, NormedSpace.exp A = (X : Matrix (Fin n) (Fin n) ℝ)) ↔
      ∃ Y : GL (Fin n) ℝ, X = Y ^ 2 := by
  rw [show (∃ A : Matrix (Fin n) (Fin n) ℝ, NormedSpace.exp A = (X : Matrix (Fin n) (Fin n) ℝ)) ↔
      (X : Matrix (Fin n) (Fin n) ℝ) ∈
        Set.range (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) from
      Iff.rfl, Matrix.mem_range_exp_iff_exists_sq_of_isUnit X.isUnit]
  constructor
  · rintro ⟨N, hN⟩
    have hNunit : IsUnit N := by
      have hsq : IsUnit (N ^ 2) := hN ▸ X.isUnit
      rw [sq, IsUnit.mul_iff] at hsq
      exact hsq.1
    refine ⟨hNunit.unit, ?_⟩
    ext i j
    have := congrFun (congrFun hN i) j
    simpa [sq] using this
  · rintro ⟨Y, rfl⟩
    exact ⟨(Y : Matrix (Fin n) (Fin n) ℝ), by simp [sq]⟩

/-- Every real matrix with strictly positive determinant factors as a product of two real matrix
exponentials. -/
theorem real_generalLinearGroup_exists_eq_exp_mul_exp {n : ℕ} (X : GL (Fin n) ℝ)
    (hX : 0 < (X.det : ℝ)) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp A * NormedSpace.exp B :=
  Matrix.exists_eq_exp_mul_exp_of_det_pos_fin hX

end SurjectivityErratum

end Papers.arxiv_2602_10926

end
