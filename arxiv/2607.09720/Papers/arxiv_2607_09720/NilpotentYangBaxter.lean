module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan D. Djordjevic, Nebojsa C. Dincic,
   Mihailo Djuric, "Commutator-based Solutions to $AXA = XAX$ when $A^n = tA^2$",
   arXiv:2607.09720, https://arxiv.org/abs/2607.09720. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_09720.Preliminaries
public import Papers.arxiv_2607_09720.NilpotentSylvester
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection

/-!
# The Nilpotent Yang–Baxter-like Matrix Equation

This module formalizes Subsection 3.1 of Djordjević, Dinčić, and Djurić (`arXiv:2607.09720`)
under standard Lean axioms: the 3-block similarity canonical form of `A₁ : Matrix m m ℂ` with
`A₁ ^ 2 = 0`, solvability and inner-inverse parameterizations for
`A₁ * X₁ * A₁ - X₁ * A₁ * X₁ = B₁` and `A₁ * X₁ * A₁ = X₁ * A₁ * X₁`, nonexistence of a matrix
square root of `J₂(0)`, and the `3 × 3` commutator-filtered example.

## Main declarations

* `Papers.arxiv_2607_09720.blockRow3`, `Papers.arxiv_2607_09720.nilpStdA`,
  `Papers.arxiv_2607_09720.sq_eq_zero_iff_range_le_ker`,
  `Papers.arxiv_2607_09720.exists_nilpStdA_decomp`: `1 × 3` block rows and similarity canonical
  form `[[0, I_r, 0], [0, 0, 0], [0, 0, 0]]` when `A₁ ^ 2 = 0`.
* `Papers.arxiv_2607_09720.inhomR₁`, `Papers.arxiv_2607_09720.inhomR₂`,
  `Papers.arxiv_2607_09720.inhomR₃`, `Papers.arxiv_2607_09720.nilpM`,
  `Papers.arxiv_2607_09720.mem_inhomYbmeSolSet_nilpStdA_iff`,
  `Papers.arxiv_2607_09720.inhomYBMEsol_consistent_iff`,
  `Papers.arxiv_2607_09720.inhomYBMEsol_consistent_conj_iff`,
  `Papers.arxiv_2607_09720.inhomYBMEsol_params_iff`,
  `Papers.arxiv_2607_09720.inhomYBMEsol_params_exists_iff`,
  `Papers.arxiv_2607_09720.inhomYBMEsol_conj_params_iff`: nine-block system, consistency, and
  inner-inverse parameterization for `A₁ * X₁ * A₁ - X₁ * A₁ * X₁ = B₁`.
* `Papers.arxiv_2607_09720.not_exists_sq_eq_superdiagonalShift_two`: `J₂(0)` has no complex
  matrix square root.
* `Papers.arxiv_2607_09720.ybme_nil_2_consistent`, `Papers.arxiv_2607_09720.ybme_nil_2_iff`,
  `Papers.arxiv_2607_09720.ybme_nil_2_zero_branch`,
  `Papers.arxiv_2607_09720.ybme_nil_2_union_iff`,
  `Papers.arxiv_2607_09720.ybme_nil_2_conj_union_iff`: solvability and branch union for
  `A₁ * X₁ * A₁ = X₁ * A₁ * X₁`.
* `Papers.arxiv_2607_09720.ex1_ybme_eq_iff`,
  `Papers.arxiv_2607_09720.ex1_commutatorSolSet_iff`,
  `Papers.arxiv_2607_09720.ex1_commutatorSolSet_eq_families_iff`: commutator-filtered
  homogeneous solutions for `ex1A₁ = J₂(0) ⊕ 0` on `Fin 3`.

## Source correspondence

* `Djordjevic_Dincic_Djuric-Manuscript.tex`:
  - Section 3.1 canonical 3-block form (L675–691): `nilpStdA`, `sq_eq_zero_iff_range_le_ker`,
    `exists_nilpStdA_decomp`.
  - Theorem 3.3 (Eqs. (37)–(39), L697–867):
    `inhomR₁`, `inhomR₂`, `inhomR₃`, `nilpM`, `mem_inhomYbmeSolSet_nilpStdA_iff`,
    `inhomYBMEsol_isInnerInverse_iff`, `inhomYBMEsol_consistent_iff`,
    `inhomYBMEsol_consistent_conj_iff`, `inhomYBMEsol_params_iff`,
    `inhomYBMEsol_params_exists_iff`, `inhomYBMEsol_conj_params_iff`.
  - Remark on matrix square roots (L869–874): `not_exists_sq_eq_superdiagonalShift_two`.
  - Theorem 3.4 and Corollary (L878–930): `ybme_nil_2_consistent`,
    `mem_ybmeSolSet_nilpStdA_iff`, `ybme_nil_2_isInnerInverse_iff`, `ybme_nil_2_iff`,
    `ybme_nil_2_conj_iff`, `ybme_nil_2_zero_branch`, `ybme_nil_2_conj_zero_branch`,
    `ybme_nil_2_union_iff`, `ybme_nil_2_conj_union_iff`.
  - Example 3.2 (L932–1010): `ex1_ybme_prod_eq`, `ex1_ybme_eq_iff`, `ex1X₁_1`, `ex1X₁_2`,
    `ex1X₁Family3`, `ex1X₁Family4`, `ex1Y₁_1`, `ex1Y₁_2`, `ex1Y₁Family3`, `ex1Y₁Family4`,
    `ex1_commutatorSolSet_iff`, `ex1_commutatorSolSet_eq_families_iff`.

## Formalization notes

* Theorem 3.3 (L728) omits minus signs on `B₁₁` and `B₁₃` in `R₁(X₂₁)`;
  `inhomR₁` repairs this to `blockRow3 (-B₁₁) (X₂₁ - B₁₂) (-B₁₃)`.
* Theorem 3.4 (L905–920) omits `[0, X₂₁, 0] = [0, X₂₁, 0] * M' * M` when
  `X₂₁ ≠ 0`, and Corollary (L922–930) displays only `X₂₁ = 0`; `ybme_nil_2_iff`,
  `ybme_nil_2_zero_branch`, and `ybme_nil_2_union_iff` capture the complete repaired theory.
-/

public section

namespace Papers.arxiv_2607_09720

open Matrix
open scoped ComplexOrder

/-- Horizontal concatenation of three matrices `[C₁, C₂, C₃]` over `(n₁ ⊕ m₁) ⊕ l₁`. -/
@[expose] def blockRow3 {a n₁ m₁ l₁ R : Type*} (C₁ : Matrix a n₁ R) (C₂ : Matrix a m₁ R)
    (C₃ : Matrix a l₁ R) : Matrix a ((n₁ ⊕ m₁) ⊕ l₁) R := fromCols (fromCols C₁ C₂) C₃

/-- Definitional characterization of `blockRow3`. -/
theorem blockRow3_def {a n₁ m₁ l₁ R : Type*} (C₁ : Matrix a n₁ R) (C₂ : Matrix a m₁ R)
    (C₃ : Matrix a l₁ R) : blockRow3 C₁ C₂ C₃ = fromCols (fromCols C₁ C₂) C₃ := rfl

/-- Evaluation of `blockRow3` on the first column block. -/
@[simp, grind =] theorem blockRow3_apply₁ {a n₁ m₁ l₁ R : Type*} (C₁ : Matrix a n₁ R)
    (C₂ : Matrix a m₁ R) (C₃ : Matrix a l₁ R) (i : a) (j : n₁) :
    blockRow3 C₁ C₂ C₃ i (Sum.inl (Sum.inl j)) = C₁ i j := rfl

/-- Evaluation of `blockRow3` on the second column block. -/
@[simp, grind =] theorem blockRow3_apply₂ {a n₁ m₁ l₁ R : Type*} (C₁ : Matrix a n₁ R)
    (C₂ : Matrix a m₁ R) (C₃ : Matrix a l₁ R) (i : a) (j : m₁) :
    blockRow3 C₁ C₂ C₃ i (Sum.inl (Sum.inr j)) = C₂ i j := rfl

/-- Evaluation of `blockRow3` on the third column block. -/
@[simp, grind =] theorem blockRow3_apply₃ {a n₁ m₁ l₁ R : Type*} (C₁ : Matrix a n₁ R)
    (C₂ : Matrix a m₁ R) (C₃ : Matrix a l₁ R) (i : a) (j : l₁) :
    blockRow3 C₁ C₂ C₃ i (Sum.inr j) = C₃ i j := rfl

/-- Extensionality for `1 × 3` block-row matrices. -/
@[simp] theorem blockRow3_ext_iff {a n₁ m₁ l₁ R : Type*} {C₁ D₁ : Matrix a n₁ R}
    {C₂ D₂ : Matrix a m₁ R} {C₃ D₃ : Matrix a l₁ R} :
    blockRow3 C₁ C₂ C₃ = blockRow3 D₁ D₂ D₃ ↔ C₁ = D₁ ∧ C₂ = D₂ ∧ C₃ = D₃ := by
  rw [blockRow3_def, blockRow3_def, fromCols_ext_iff, fromCols_ext_iff, and_assoc]

/-- Zero `1 × 3` block-row matrix. -/
@[simp] theorem blockRow3_zero {a n₁ m₁ l₁ R : Type*} [Zero R] :
    blockRow3 (0 : Matrix a n₁ R) (0 : Matrix a m₁ R) (0 : Matrix a l₁ R) = 0 := by
  ext i ((j | j) | j) <;> rfl

/-- Negation distributes over `blockRow3`. -/
theorem blockRow3_neg {a n₁ m₁ l₁ R : Type*} [Neg R] (C₁ : Matrix a n₁ R) (C₂ : Matrix a m₁ R)
    (C₃ : Matrix a l₁ R) : -blockRow3 C₁ C₂ C₃ = blockRow3 (-C₁) (-C₂) (-C₃) := by
  ext i ((j | j) | j) <;> rfl

/-- Left matrix multiplication distributes across the three blocks of `blockRow3`. -/
theorem mul_blockRow3 {a b n₁ m₁ l₁ R : Type*} [Fintype b] [NonUnitalNonAssocSemiring R]
    (L : Matrix a b R) (C₁ : Matrix b n₁ R) (C₂ : Matrix b m₁ R) (C₃ : Matrix b l₁ R) :
    L * blockRow3 C₁ C₂ C₃ = blockRow3 (L * C₁) (L * C₂) (L * C₃) := by
  ext i ((j | j) | j) <;>
    simp only [Matrix.mul_apply, blockRow3_apply₁, blockRow3_apply₂, blockRow3_apply₃]

/-- Product of a `1 × 3` block-row matrix with a `3 × 3` block matrix. -/
theorem blockRow3_mul_fromBlocks3 {a n₁ m₁ l₁ n₂ m₂ l₂ R : Type*}
    [Fintype n₁] [Fintype m₁] [Fintype l₁] [NonUnitalNonAssocSemiring R]
    (C₁ : Matrix a n₁ R) (C₂ : Matrix a m₁ R) (C₃ : Matrix a l₁ R)
    (B₁₁ : Matrix n₁ n₂ R) (B₁₂ : Matrix n₁ m₂ R) (B₁₃ : Matrix n₁ l₂ R)
    (B₂₁ : Matrix m₁ n₂ R) (B₂₂ : Matrix m₁ m₂ R) (B₂₃ : Matrix m₁ l₂ R)
    (B₃₁ : Matrix l₁ n₂ R) (B₃₂ : Matrix l₁ m₂ R) (B₃₃ : Matrix l₁ l₂ R) :
    blockRow3 C₁ C₂ C₃ * fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      blockRow3 (C₁ * B₁₁ + C₂ * B₂₁ + C₃ * B₃₁) (C₁ * B₁₂ + C₂ * B₂₂ + C₃ * B₃₂)
        (C₁ * B₁₃ + C₂ * B₂₃ + C₃ * B₃₃) := by
  ext i ((j | j) | j) <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply,
    blockRow3_apply₁, blockRow3_apply₂, blockRow3_apply₃, fromBlocks3_apply₁₁, fromBlocks3_apply₁₂,
    fromBlocks3_apply₁₃, fromBlocks3_apply₂₁, fromBlocks3_apply₂₂, fromBlocks3_apply₂₃,
    fromBlocks3_apply₃₁, fromBlocks3_apply₃₂, fromBlocks3_apply₃₃]

/-- Standard `3 × 3` block canonical matrix `[[0, I_r, 0], [0, 0, 0], [0, 0, 0]]`. -/
@[expose] def nilpStdA (r : Type*) {w R : Type*} [DecidableEq r] [Zero R] [One R] :
    Matrix ((r ⊕ r) ⊕ w) ((r ⊕ r) ⊕ w) R := fromBlocks3 0 1 0 0 0 0 0 0 0

/-- Definitional characterization of `nilpStdA`. -/
theorem nilpStdA_def (r : Type*) {w R : Type*} [DecidableEq r] [Zero R] [One R] :
    nilpStdA r (w := w) (R := R) = fromBlocks3 0 1 0 0 0 0 0 0 0 := rfl

/-- `nilpStdA r` has square zero. -/
@[simp, grind =] theorem nilpStdA_sq (r : Type*) {w R : Type*}
    [Fintype r] [DecidableEq r] [Fintype w] [DecidableEq w] [Semiring R] :
    (nilpStdA r (w := w) (R := R)) ^ 2 = 0 := by
  rw [sq, nilpStdA_def, fromBlocks3_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks3_zero]

/-- `A₁ ^ 2 = 0` holds if and only if `range A₁.mulVecLin ≤ ker A₁.mulVecLin`. -/
theorem sq_eq_zero_iff_range_le_ker {m R : Type*} [CommSemiring R] [Fintype m] [DecidableEq m]
    (A₁ : Matrix m m R) :
    A₁ ^ 2 = 0 ↔ LinearMap.range A₁.mulVecLin ≤ LinearMap.ker A₁.mulVecLin := by
  rw [sq]; refine ⟨fun h y ⟨v, hv⟩ ↦ ?_, fun h ↦ ext_of_mulVec_single fun j ↦ ?_⟩
  · rw [← hv, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h, zero_mulVec]
  · rw [zero_mulVec, ← mulVec_mulVec]; exact h ⟨Pi.single j 1, rfl⟩

/-- Every square-zero complex matrix `A₁ : Matrix m m ℂ` (`A₁ ^ 2 = 0`) is similar via an
invertible matrix `S` and a block reindexing `e : ((Fin r ⊕ Fin r) ⊕ Fin w) ≃ m` to
`nilpStdA (Fin r)` with `r = A₁.rank` and `2 * r + w = Fintype.card m`. -/
theorem exists_nilpStdA_decomp {m : Type*} [Fintype m] [DecidableEq m]
    {A₁ : Matrix m m ℂ} (hA₁ : A₁ ^ 2 = 0) :
    ∃ (r w : ℕ) (e : ((Fin r ⊕ Fin r) ⊕ Fin w) ≃ m) (S : Matrix m m ℂ),
      IsUnit S ∧ r = A₁.rank ∧ 2 * r + w = Fintype.card m ∧
      (S * A₁ * S⁻¹).submatrix e e = nilpStdA (Fin r) (w := Fin w) := by
  let f := A₁.mulVecLin; let R_sub := LinearMap.range f; let N_sub := LinearMap.ker f
  have hRN : R_sub ≤ N_sub := (sq_eq_zero_iff_range_le_ker A₁).mp hA₁
  let R_in_N : Submodule ℂ N_sub := R_sub.comap N_sub.subtype
  let eR : R_sub ≃ₗ[ℂ] R_in_N :=
    { toFun := fun x ↦ ⟨⟨x.1, hRN x.2⟩, x.2⟩, invFun := fun y ↦ ⟨y.1.1, y.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  obtain ⟨W₁', hW₁⟩ := Submodule.exists_isCompl R_in_N
  obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl N_sub
  let φ_lin : W₂ →ₗ[ℂ] R_sub :=
    { toFun := fun x ↦ ⟨f x.1, ⟨x.1, rfl⟩⟩, map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul f c x.1) }
  have hφ_bij : Function.Bijective φ_lin := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨y, v, hv⟩ ↦ ?_⟩
    · have hfx : f (x.1 - y.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
      have hsub : x.1 - y.1 ∈ N_sub ⊓ W₂ := ⟨hfx, W₂.sub_mem x.2 y.2⟩
      rw [hW₂.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub; exact Subtype.ext hsub
    · obtain ⟨n, u, hnu, -⟩ := Submodule.existsUnique_add_of_isCompl hW₂ v
      refine ⟨u, Subtype.ext ?_⟩
      have hfn : f n.1 = 0 := n.2
      calc f u.1 = f n.1 + f u.1 := by rw [hfn, zero_add]
        _ = f (n.1 + u.1) := (map_add f n.1 u.1).symm
        _ = y := by rw [hnu, hv]
  let φ : W₂ ≃ₗ[ℂ] R_sub := LinearEquiv.ofBijective φ_lin hφ_bij
  let r := A₁.rank; let w := Module.finrank ℂ W₁'
  let bW₂ : Module.Basis (Fin r) ℂ W₂ := Module.finBasisOfFinrankEq ℂ W₂ φ.finrank_eq
  let bN : Module.Basis (Fin r ⊕ Fin w) ℂ N_sub :=
    (((bW₂.map φ).map eR).prod (Module.finBasis ℂ W₁')).map (R_in_N.prodEquivOfIsCompl W₁' hW₁)
  let bV₀ : Module.Basis ((Fin r ⊕ Fin w) ⊕ Fin r) ℂ (m → ℂ) :=
    (bN.prod bW₂).map (N_sub.prodEquivOfIsCompl W₂ hW₂)
  let σ : ((Fin r ⊕ Fin w) ⊕ Fin r) ≃ ((Fin r ⊕ Fin r) ⊕ Fin w) :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl (Fin r))
      (Equiv.sumComm (Fin w) (Fin r))).trans (Equiv.sumAssoc _ _ _).symm)
  let B : Module.Basis ((Fin r ⊕ Fin r) ⊕ Fin w) ℂ (m → ℂ) := bV₀.reindex σ
  have hB₁ (i : Fin r) : B (Sum.inl (Sum.inl i)) = f (bW₂ i).1 := by
    simp [B, σ, bV₀, bN, eR, φ, φ_lin]
  have hB₂ (i : Fin r) : B (Sum.inl (Sum.inr i)) = (bW₂ i).1 := by simp [B, σ, bV₀]
  have hB₃ (k : Fin w) : B (Sum.inr k) = ((Module.finBasis ℂ W₁' k).1 : m → ℂ) := by
    simp [B, σ, bV₀, bN]
  have hcard : Fintype.card ((Fin r ⊕ Fin r) ⊕ Fin w) = Fintype.card m :=
    (Module.finrank_eq_card_basis B).symm.trans (Module.finrank_eq_card_basis (Pi.basisFun ℂ m))
  have hdim : 2 * r + w = Fintype.card m := by
    simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using hcard
  let e : ((Fin r ⊕ Fin r) ⊕ Fin w) ≃ m := Fintype.equivOfCardEq hcard
  let B' := B.reindex e; let std := Pi.basisFun ℂ m; let S := B'.toMatrix std
  have hSS' : S * std.toMatrix B' = 1 := B'.toMatrix_mul_toMatrix_flip std
  have hS_unit : IsUnit S :=
    isUnit_iff_exists.mpr ⟨std.toMatrix B', hSS', std.toMatrix_mul_toMatrix_flip B'⟩
  have htoMat_std : LinearMap.toMatrix std std f = A₁ := by ext i j; simp [f, std, mulVec_single]
  have hconj : S * A₁ * S⁻¹ = LinearMap.toMatrix B' B' f := by
    rw [← htoMat_std, Matrix.inv_eq_right_inv hSS']
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix B' std B' std f
  refine ⟨r, w, e, S, hS_unit, rfl, hdim, ?_⟩
  rw [hconj]; ext p q
  rw [show (LinearMap.toMatrix B' B' f).submatrix e e p q = B.repr (f (B q)) p by
    simp [B', LinearMap.toMatrix_apply]]
  rcases q with (q | q) | q
  · rw [show f (B (Sum.inl (Sum.inl q))) = 0 from hB₁ q ▸ hRN ⟨(bW₂ q).1, rfl⟩, map_zero]
    rcases p with (p | p) | p <;> simp [nilpStdA]
  · rw [show f (B (Sum.inl (Sum.inr q))) = B (Sum.inl (Sum.inl q)) by rw [hB₂ q, hB₁ q],
      B.repr_self]
    rcases p with (p | p) | p <;> simp [nilpStdA, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  · rw [show f (B (Sum.inr q)) = 0 from hB₃ q ▸ (Module.finBasis ℂ W₁' q).1.2, map_zero]
    rcases p with (p | p) | p <;> simp [nilpStdA]

/-- Repaired first right-hand block row `R₁(X₂₁) = [-B₁₁, X₂₁ - B₁₂, -B₁₃]`. -/
@[expose] def inhomR₁ {r w R : Type*} [Neg R] [Sub R] (B₁₁ X₂₁ B₁₂ : Matrix r r R)
    (B₁₃ : Matrix r w R) : Matrix r ((r ⊕ r) ⊕ w) R := blockRow3 (-B₁₁) (X₂₁ - B₁₂) (-B₁₃)

/-- Definitional characterization of `inhomR₁`. -/
theorem inhomR₁_def {r w R : Type*} [Neg R] [Sub R] (B₁₁ X₂₁ B₁₂ : Matrix r r R)
    (B₁₃ : Matrix r w R) : inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ = blockRow3 (-B₁₁) (X₂₁ - B₁₂) (-B₁₃) := rfl

/-- Second right-hand block row `R₂ = [B₂₁, B₂₂, B₂₃]`. -/
@[expose] def inhomR₂ {r w R : Type*} (B₂₁ B₂₂ : Matrix r r R) (B₂₃ : Matrix r w R) :
    Matrix r ((r ⊕ r) ⊕ w) R := blockRow3 B₂₁ B₂₂ B₂₃

/-- Definitional characterization of `inhomR₂`. -/
theorem inhomR₂_def {r w R : Type*} (B₂₁ B₂₂ : Matrix r r R) (B₂₃ : Matrix r w R) :
    inhomR₂ B₂₁ B₂₂ B₂₃ = blockRow3 B₂₁ B₂₂ B₂₃ := rfl

/-- Third right-hand block row `R₃ = [B₃₁, B₃₂, B₃₃]`. -/
@[expose] def inhomR₃ {r w R : Type*} (B₃₁ B₃₂ : Matrix w r R) (B₃₃ : Matrix w w R) :
    Matrix w ((r ⊕ r) ⊕ w) R := blockRow3 B₃₁ B₃₂ B₃₃

/-- Definitional characterization of `inhomR₃`. -/
theorem inhomR₃_def {r w R : Type*} (B₃₁ B₃₂ : Matrix w r R) (B₃₃ : Matrix w w R) :
    inhomR₃ B₃₁ B₃₂ B₃₃ = blockRow3 B₃₁ B₃₂ B₃₃ := rfl

/-- Middle solution block row `M = [X₂₁, X₂₂, X₂₃]`. -/
@[expose] def nilpM {r w R : Type*} (X₂₁ X₂₂ : Matrix r r R) (X₂₃ : Matrix r w R) :
    Matrix r ((r ⊕ r) ⊕ w) R := blockRow3 X₂₁ X₂₂ X₂₃

/-- Definitional characterization of `nilpM`. -/
theorem nilpM_def {r w R : Type*} (X₂₁ X₂₂ : Matrix r r R) (X₂₃ : Matrix r w R) :
    nilpM X₂₁ X₂₂ X₂₃ = blockRow3 X₂₁ X₂₂ X₂₃ := rfl

private theorem exists_eq_fromBlocks3 {n₁ m₁ l₁ n₂ m₂ l₂ R : Type*}
    (M : Matrix ((n₁ ⊕ m₁) ⊕ l₁) ((n₂ ⊕ m₂) ⊕ l₂) R) :
    ∃ M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃,
      M = fromBlocks3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ := by
  refine ⟨M.toBlocks₁₁.toBlocks₁₁, M.toBlocks₁₁.toBlocks₁₂,
    Matrix.of (fun i j ↦ M (Sum.inl (Sum.inl i)) (Sum.inr j)), M.toBlocks₁₁.toBlocks₂₁,
    M.toBlocks₁₁.toBlocks₂₂, Matrix.of (fun i j ↦ M (Sum.inl (Sum.inr i)) (Sum.inr j)),
    Matrix.of (fun i j ↦ M (Sum.inr i) (Sum.inl (Sum.inl j))),
    Matrix.of (fun i j ↦ M (Sum.inr i) (Sum.inl (Sum.inr j))), M.toBlocks₂₂, ?_⟩
  ext ((i | i) | i) ((j | j) | j) <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

private theorem mul_inv_conj_cancel {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {S : Matrix m m R} (hS : IsUnit S) (M : Matrix m m R) : S * (S⁻¹ * M * S) * S⁻¹ = M := by
  have hSS : S * S⁻¹ = 1 := S.mul_nonsing_inv ((isUnit_iff_isUnit_det S).mp hS)
  calc S * (S⁻¹ * M * S) * S⁻¹ = (S * S⁻¹) * M * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hSS, Matrix.one_mul, Matrix.mul_one]

private theorem inv_mul_conj_cancel {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {S : Matrix m m R} (hS : IsUnit S) (M : Matrix m m R) : S⁻¹ * (S * M * S⁻¹) * S = M := by
  have hS1 : S⁻¹ * S = 1 := S.nonsing_inv_mul ((isUnit_iff_isUnit_det S).mp hS)
  calc S⁻¹ * (S * M * S⁻¹) * S = (S⁻¹ * S) * M * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hS1, Matrix.one_mul, Matrix.mul_one]

/-- Similarity invariance of `inhomYbmeSolSet` under `S⁻¹ * · * S` for invertible `S`. -/
theorem inv_mul_mul_mem_inhomYbmeSolSet_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {S A B X : Matrix m m R} (hS : IsUnit S) :
    (S⁻¹ * X * S) ∈ inhomYbmeSolSet (S⁻¹ * A * S) (S⁻¹ * B * S) ↔ X ∈ inhomYbmeSolSet A B := by
  rw [← conj_mem_inhomYbmeSolSet_iff hS, mul_inv_conj_cancel hS, mul_inv_conj_cancel hS,
    mul_inv_conj_cancel hS]

/-- Similarity invariance of `ybmeSolSet` under `S⁻¹ * · * S` for invertible `S`. -/
theorem inv_mul_mul_mem_ybmeSolSet_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {S A X : Matrix m m R} (hS : IsUnit S) :
    (S⁻¹ * X * S) ∈ ybmeSolSet (S⁻¹ * A * S) ↔ X ∈ ybmeSolSet A := by
  simpa only [Matrix.mul_zero, Matrix.zero_mul, mem_inhomYbmeSolSet_iff, sub_eq_zero,
    mem_ybmeSolSet_iff] using
    inv_mul_mul_mem_inhomYbmeSolSet_iff (A := A) (B := (0 : Matrix m m R)) (X := X) hS

section GeneralRingInhom

variable {r w R : Type*} [Fintype r] [DecidableEq r] [Fintype w] [Ring R]
  {X₁₁ X₁₂ X₂₁ X₂₂ B₁₁ B₁₂ B₂₁ B₂₂ : Matrix r r R} {X₁₃ X₂₃ B₁₃ B₂₃ : Matrix r w R}
  {X₃₁ X₃₂ B₃₁ B₃₂ : Matrix w r R} {X₃₃ B₃₃ : Matrix w w R}

/-- Nine-block characterization of `nilpStdA r * X * nilpStdA r - X * nilpStdA r * X = B`. -/
theorem mem_inhomYbmeSolSet_nilpStdA_iff :
    fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ ∈
        inhomYbmeSolSet (nilpStdA r) (fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) ↔
      -X₁₁ * X₂₁ = B₁₁ ∧ X₂₁ - X₁₁ * X₂₂ = B₁₂ ∧ -X₁₁ * X₂₃ = B₁₃ ∧
      -X₂₁ ^ 2 = B₂₁ ∧ -X₂₁ * X₂₂ = B₂₂ ∧ -X₂₁ * X₂₃ = B₂₃ ∧
      -X₃₁ * X₂₁ = B₃₁ ∧ -X₃₁ * X₂₂ = B₃₂ ∧ -X₃₁ * X₂₃ = B₃₃ := by
  rw [mem_inhomYbmeSolSet_iff, nilpStdA_def, fromBlocks3_mul, fromBlocks3_mul,
    fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_sub, fromBlocks3_ext_iff]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add, zero_sub, Matrix.neg_mul, sq]

private theorem mem_inhomYbmeSolSet_nilpStdA_iff_blockRows :
    fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ ∈
        inhomYbmeSolSet (nilpStdA r) (fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) ↔
      X₁₁ * nilpM X₂₁ X₂₂ X₂₃ = inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ ∧
      X₂₁ * nilpM X₂₁ X₂₂ X₂₃ = -inhomR₂ B₂₁ B₂₂ B₂₃ ∧
      X₃₁ * nilpM X₂₁ X₂₂ X₂₃ = -inhomR₃ B₃₁ B₃₂ B₃₃ := by
  have h12 : (X₂₁ - X₁₁ * X₂₂ = B₁₂) ↔ (X₁₁ * X₂₂ = X₂₁ - B₁₂) :=
    ⟨fun h ↦ by rw [← h, sub_sub_cancel], fun h ↦ by rw [h, sub_sub_cancel]⟩
  rw [mem_inhomYbmeSolSet_nilpStdA_iff, nilpM_def, inhomR₁_def, inhomR₂_def, inhomR₃_def,
    mul_blockRow3, mul_blockRow3, mul_blockRow3, blockRow3_neg, blockRow3_neg,
    blockRow3_ext_iff, blockRow3_ext_iff, blockRow3_ext_iff, sq]
  simp only [Matrix.neg_mul, neg_eq_iff_eq_neg, h12, and_assoc]

/-- Parametric solution characterization for the inhomogeneous nilpotent Yang–Baxter-like matrix
equation with respect to fixed inner inverses `X₂₁'` of `X₂₁` and `M'` of `nilpM X₂₁ X₂₂ X₂₃`. -/
theorem inhomYBMEsol_isInnerInverse_iff {X₂₁' : Matrix r r R} {M' : Matrix ((r ⊕ r) ⊕ w) r R}
    (hX₂₁ : IsInnerInverse X₂₁ X₂₁') (hM : IsInnerInverse (nilpM X₂₁ X₂₂ X₂₃) M') :
    let M := nilpM X₂₁ X₂₂ X₂₃; let R₃ := inhomR₃ B₃₁ B₃₂ B₃₃; let inhR₁ := inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃
    fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ ∈
        inhomYbmeSolSet (nilpStdA r) (fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) ↔
      X₂₁ ^ 2 = -B₂₁ ∧ X₂₁ * X₂₁' * B₂₂ = B₂₂ ∧ X₂₁ * X₂₁' * B₂₃ = B₂₃ ∧
      (∃ (Z₂₂ : Matrix r r R) (Z₂₃ : Matrix r w R),
        X₂₂ = -X₂₁' * B₂₂ + (1 - X₂₁' * X₂₁) * Z₂₂ ∧
        X₂₃ = -X₂₁' * B₂₃ + (1 - X₂₁' * X₂₁) * Z₂₃) ∧
      R₃ = R₃ * M' * M ∧ inhR₁ = inhR₁ * M' * M ∧
      (∃ (Z₃₁ : Matrix w r R) (Z₁₁ : Matrix r r R),
        X₃₁ = -R₃ * M' + Z₃₁ * (1 - M * M') ∧ X₁₁ = inhR₁ * M' + Z₁₁ * (1 - M * M')) := by
  intro M R₃ inhR₁; rw [mem_inhomYbmeSolSet_nilpStdA_iff_blockRows]
  have hmid : X₂₁ * M = -inhomR₂ B₂₁ B₂₂ B₂₃ ↔
      X₂₁ ^ 2 = -B₂₁ ∧ X₂₁ * X₂₂ = -B₂₂ ∧ X₂₁ * X₂₃ = -B₂₃ := by
    rw [show M = nilpM X₂₁ X₂₂ X₂₃ from rfl, nilpM_def, inhomR₂_def, mul_blockRow3,
      blockRow3_neg, blockRow3_ext_iff, sq]
  rw [hmid]; constructor
  · rintro ⟨h1, ⟨h21, h22, h23⟩, h3⟩
    have hc22 := (isInnerInverse_exists_mul_left_eq_iff hX₂₁ (-B₂₂)).mp ⟨X₂₂, h22⟩
    have hc22' : X₂₁ * X₂₁' * B₂₂ = B₂₂ := by rwa [Matrix.mul_neg, neg_inj] at hc22
    have hc23 := (isInnerInverse_exists_mul_left_eq_iff hX₂₁ (-B₂₃)).mp ⟨X₂₃, h23⟩
    have hc23' : X₂₁ * X₂₁' * B₂₃ = B₂₃ := by rwa [Matrix.mul_neg, neg_inj] at hc23
    obtain ⟨Z₂₂, hZ₂₂⟩ := (isInnerInverse_mul_left_eq_iff_exists hX₂₁ hc22 X₂₂).mp h22
    obtain ⟨Z₂₃, hZ₂₃⟩ := (isInnerInverse_mul_left_eq_iff_exists hX₂₁ hc23 X₂₃).mp h23
    rw [Matrix.mul_neg, ← Matrix.neg_mul] at hZ₂₂ hZ₂₃
    have hc3 := (isInnerInverse_exists_mul_right_eq_iff hM (-R₃)).mp ⟨X₃₁, h3⟩
    have hc3' : R₃ = R₃ * M' * M :=
      (by rwa [Matrix.neg_mul, Matrix.neg_mul, neg_inj] at hc3 : R₃ * M' * M = R₃).symm
    have hc1 := (isInnerInverse_exists_mul_right_eq_iff hM inhR₁).mp ⟨X₁₁, h1⟩
    obtain ⟨Z₃₁, hZ₃₁⟩ := (isInnerInverse_mul_right_eq_iff_exists hM hc3 X₃₁).mp h3
    obtain ⟨Z₁₁, hZ₁₁⟩ := (isInnerInverse_mul_right_eq_iff_exists hM hc1 X₁₁).mp h1
    exact ⟨h21, hc22', hc23', ⟨Z₂₂, Z₂₃, hZ₂₂, hZ₂₃⟩, hc3', hc1.symm, ⟨Z₃₁, Z₁₁, hZ₃₁, hZ₁₁⟩⟩
  · rintro ⟨h21, hc22', hc23', ⟨Z₂₂, Z₂₃, hZ₂₂, hZ₂₃⟩, hc3', hc1', ⟨Z₃₁, Z₁₁, hZ₃₁, hZ₁₁⟩⟩
    have hc22 : X₂₁ * X₂₁' * (-B₂₂) = -B₂₂ := by rw [Matrix.mul_neg, hc22']
    have hc23 : X₂₁ * X₂₁' * (-B₂₃) = -B₂₃ := by rw [Matrix.mul_neg, hc23']
    have h22 : X₂₁ * X₂₂ = -B₂₂ := (isInnerInverse_mul_left_eq_iff_exists hX₂₁ hc22 X₂₂).mpr
      ⟨Z₂₂, by rwa [Matrix.mul_neg, ← Matrix.neg_mul]⟩
    have h23 : X₂₁ * X₂₃ = -B₂₃ := (isInnerInverse_mul_left_eq_iff_exists hX₂₁ hc23 X₂₃).mpr
      ⟨Z₂₃, by rwa [Matrix.mul_neg, ← Matrix.neg_mul]⟩
    have hc3 : (-R₃) * M' * M = -R₃ := by rw [Matrix.neg_mul, Matrix.neg_mul, ← hc3']
    exact ⟨(isInnerInverse_mul_right_eq_iff_exists hM hc1'.symm X₁₁).mpr ⟨Z₁₁, hZ₁₁⟩,
      ⟨h21, h22, h23⟩, (isInnerInverse_mul_right_eq_iff_exists hM hc3 X₃₁).mpr ⟨Z₃₁, hZ₃₁⟩⟩

end GeneralRingInhom

section ComplexInhom

variable {r w : Type*} [Fintype r] [DecidableEq r] [Fintype w]
  {X₁₁ X₁₂ X₂₁ X₂₂ B₁₁ B₁₂ B₂₁ B₂₂ : Matrix r r ℂ} {X₁₃ X₂₃ B₁₃ B₂₃ : Matrix r w ℂ}
  {X₃₁ X₃₂ B₃₁ B₃₂ : Matrix w r ℂ} {X₃₃ B₃₃ : Matrix w w ℂ}

/-- Consistency of the inhomogeneous nilpotent Yang–Baxter-like matrix equation on `nilpStdA r`:
equivalent characterizations via `.pinv` and via an arbitrary inner inverse `M'`. -/
theorem inhomYBMEsol_consistent_iff
    (B₁₁ B₁₂ : Matrix r r ℂ) (B₁₃ : Matrix r w ℂ) (B₂₁ B₂₂ : Matrix r r ℂ) (B₂₃ : Matrix r w ℂ)
    (B₃₁ B₃₂ : Matrix w r ℂ) (B₃₃ : Matrix w w ℂ) :
    let B := fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃; let R₃ := inhomR₃ B₃₁ B₃₂ B₃₃
    ((∃ X₁, X₁ ∈ inhomYbmeSolSet (nilpStdA r) B) ↔
      ∃ X₂₁, X₂₁ ^ 2 = -B₂₁ ∧ ∃ (X₂₂ : Matrix r r ℂ) (X₂₃ : Matrix r w ℂ),
        X₂₁ * X₂₂ = -B₂₂ ∧ X₂₁ * X₂₃ = -B₂₃ ∧
        R₃ = R₃ * (nilpM X₂₁ X₂₂ X₂₃).pinv * nilpM X₂₁ X₂₂ X₂₃ ∧
        inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ =
          inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ * (nilpM X₂₁ X₂₂ X₂₃).pinv * nilpM X₂₁ X₂₂ X₂₃) ∧
    ((∃ X₁, X₁ ∈ inhomYbmeSolSet (nilpStdA r) B) ↔
      ∃ X₂₁, X₂₁ ^ 2 = -B₂₁ ∧
        ∃ (X₂₂ : Matrix r r ℂ) (X₂₃ : Matrix r w ℂ) (M' : Matrix ((r ⊕ r) ⊕ w) r ℂ),
          IsInnerInverse (nilpM X₂₁ X₂₂ X₂₃) M' ∧ X₂₁ * X₂₂ = -B₂₂ ∧ X₂₁ * X₂₃ = -B₂₃ ∧
          R₃ = R₃ * M' * nilpM X₂₁ X₂₂ X₂₃ ∧
          inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ = inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ * M' * nilpM X₂₁ X₂₂ X₂₃) := by
  intro B R₃
  have hpinv : (∃ X₁, X₁ ∈ inhomYbmeSolSet (nilpStdA r) B) ↔
      ∃ X₂₁, X₂₁ ^ 2 = -B₂₁ ∧ ∃ (X₂₂ : Matrix r r ℂ) (X₂₃ : Matrix r w ℂ),
        X₂₁ * X₂₂ = -B₂₂ ∧ X₂₁ * X₂₃ = -B₂₃ ∧
        R₃ = R₃ * (nilpM X₂₁ X₂₂ X₂₃).pinv * nilpM X₂₁ X₂₂ X₂₃ ∧
        inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ =
          inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ * (nilpM X₂₁ X₂₂ X₂₃).pinv * nilpM X₂₁ X₂₂ X₂₃ := by
    refine ⟨fun ⟨X₁, hX₁⟩ ↦ ?_, fun ⟨X₂₁, h21, X₂₂, X₂₃, h22, h23, hR₃, hR₁⟩ ↦ ?_⟩
    · obtain ⟨X₁₁, X₁₂, X₁₃, X₂₁, X₂₂, X₂₃, X₃₁, X₃₂, X₃₃, rfl⟩ := exists_eq_fromBlocks3 X₁
      have h := (inhomYBMEsol_isInnerInverse_iff (isReflexiveInverse_pinv X₂₁).isInnerInverse
        (isReflexiveInverse_pinv (nilpM X₂₁ X₂₂ X₂₃)).isInnerInverse).mp hX₁
      rw [mem_inhomYbmeSolSet_nilpStdA_iff_blockRows] at hX₁
      have hmid : X₂₁ ^ 2 = -B₂₁ ∧ X₂₁ * X₂₂ = -B₂₂ ∧ X₂₁ * X₂₃ = -B₂₃ := by
        simpa only [nilpM_def, inhomR₂_def, mul_blockRow3, blockRow3_neg, blockRow3_ext_iff,
          sq] using hX₁.2.1
      exact ⟨X₂₁, hmid.1, X₂₂, X₂₃, hmid.2.1, hmid.2.2, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    · set M := nilpM X₂₁ X₂₂ X₂₃
      refine ⟨fromBlocks3 (inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ * M.pinv) 0 0 X₂₁ X₂₂ X₂₃ (-R₃ * M.pinv) 0 0,
        (mem_inhomYbmeSolSet_nilpStdA_iff_blockRows).mpr
          ⟨hR₁.symm, ?_, by rw [Matrix.neg_mul, Matrix.neg_mul, ← hR₃]⟩⟩
      simpa only [nilpM_def, inhomR₂_def, mul_blockRow3, blockRow3_neg, blockRow3_ext_iff,
        sq] using And.intro h21 (And.intro h22 h23)
  refine ⟨hpinv, hpinv.trans ⟨fun ⟨X₂₁, h21, X₂₂, X₂₃, h22, h23, hR₃, hR₁⟩ ↦
      ⟨X₂₁, h21, X₂₂, X₂₃, (nilpM X₂₁ X₂₂ X₂₃).pinv, (isReflexiveInverse_pinv _).isInnerInverse,
        h22, h23, hR₃, hR₁⟩, fun ⟨X₂₁, h21, X₂₂, X₂₃, M', hM, h22, h23, hR₃, hR₁⟩ ↦ ?_⟩⟩
  have hMp := (isReflexiveInverse_pinv (nilpM X₂₁ X₂₂ X₂₃)).isInnerInverse
  exact ⟨X₂₁, h21, X₂₂, X₂₃, h22, h23,
    ((isInnerInverse_mul_right_compat_iff hM hMp R₃).mp hR₃.symm).symm,
    ((isInnerInverse_mul_right_compat_iff hM hMp (inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃)).mp hR₁.symm).symm⟩

/-- Similarity-transformed consistency criterion for `A₁ = S⁻¹ * nilpStdA r * S`. -/
theorem inhomYBMEsol_consistent_conj_iff [DecidableEq w]
    {S : Matrix ((r ⊕ r) ⊕ w) ((r ⊕ r) ⊕ w) ℂ} (hS : IsUnit S)
    (B₁₁ B₁₂ : Matrix r r ℂ) (B₁₃ : Matrix r w ℂ) (B₂₁ B₂₂ : Matrix r r ℂ) (B₂₃ : Matrix r w ℂ)
    (B₃₁ B₃₂ : Matrix w r ℂ) (B₃₃ : Matrix w w ℂ) :
    let A₁ := S⁻¹ * nilpStdA r * S
    let B₁ := S⁻¹ * fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ * S
    let R₃ := inhomR₃ B₃₁ B₃₂ B₃₃
    (∃ X₁, X₁ ∈ inhomYbmeSolSet A₁ B₁) ↔
      ∃ X₂₁, X₂₁ ^ 2 = -B₂₁ ∧ ∃ (X₂₂ : Matrix r r ℂ) (X₂₃ : Matrix r w ℂ),
        X₂₁ * X₂₂ = -B₂₂ ∧ X₂₁ * X₂₃ = -B₂₃ ∧
        R₃ = R₃ * (nilpM X₂₁ X₂₂ X₂₃).pinv * nilpM X₂₁ X₂₂ X₂₃ ∧
        inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ =
          inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ * (nilpM X₂₁ X₂₂ X₂₃).pinv * nilpM X₂₁ X₂₂ X₂₃ := by
  intro A₁ B₁ R₃
  have hex : (∃ X₁, X₁ ∈ inhomYbmeSolSet A₁ B₁) ↔
      ∃ X, X ∈ inhomYbmeSolSet (nilpStdA r)
        (fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) :=
    ⟨fun ⟨X₁, hX₁⟩ ↦ ⟨S * X₁ * S⁻¹, by
        rw [← inv_mul_mul_mem_inhomYbmeSolSet_iff hS, inv_mul_conj_cancel hS]; exact hX₁⟩,
     fun ⟨X, hX⟩ ↦ ⟨S⁻¹ * X * S, (inv_mul_mul_mem_inhomYbmeSolSet_iff hS).mpr hX⟩⟩
  exact hex.trans (inhomYBMEsol_consistent_iff B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃).1

/-- Universal inner-inverse parameterization of all solutions to the inhomogeneous nilpotent
Yang–Baxter-like matrix equation on `nilpStdA r`. -/
theorem inhomYBMEsol_params_iff :
    let M := nilpM X₂₁ X₂₂ X₂₃; let R₃ := inhomR₃ B₃₁ B₃₂ B₃₃; let inhR₁ := inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃
    fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ ∈
        inhomYbmeSolSet (nilpStdA r) (fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) ↔
      X₂₁ ^ 2 = -B₂₁ ∧
      (∀ X₂₁', IsInnerInverse X₂₁ X₂₁' → X₂₁ * X₂₁' * B₂₂ = B₂₂ ∧ X₂₁ * X₂₁' * B₂₃ = B₂₃ ∧
        ∃ (Z₂₂ : Matrix r r ℂ) (Z₂₃ : Matrix r w ℂ),
          X₂₂ = -X₂₁' * B₂₂ + (1 - X₂₁' * X₂₁) * Z₂₂ ∧
          X₂₃ = -X₂₁' * B₂₃ + (1 - X₂₁' * X₂₁) * Z₂₃) ∧
      (∀ M', IsInnerInverse M M' → R₃ = R₃ * M' * M ∧ inhR₁ = inhR₁ * M' * M ∧
        ∃ (Z₃₁ : Matrix w r ℂ) (Z₁₁ : Matrix r r ℂ),
          X₃₁ = -R₃ * M' + Z₃₁ * (1 - M * M') ∧ X₁₁ = inhR₁ * M' + Z₁₁ * (1 - M * M')) := by
  intro M R₃ inhR₁
  have hXp : IsInnerInverse X₂₁ X₂₁.pinv := (isReflexiveInverse_pinv X₂₁).isInnerInverse
  have hMp : IsInnerInverse M M.pinv := (isReflexiveInverse_pinv M).isInnerInverse
  refine ⟨fun h ↦ ⟨((inhomYBMEsol_isInnerInverse_iff hXp hMp).mp h).1, fun X₂₁' hX₂₁ ↦ ?_,
      fun M' hM ↦ ?_⟩, fun ⟨h21, hXall, hMall⟩ ↦ ?_⟩
  · have h' := (inhomYBMEsol_isInnerInverse_iff hX₂₁ hMp).mp h
    exact ⟨h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
  · have h' := (inhomYBMEsol_isInnerInverse_iff hXp hM).mp h
    exact ⟨h'.2.2.2.2.1, h'.2.2.2.2.2.1, h'.2.2.2.2.2.2⟩
  · obtain ⟨hc22, hc23, hZ₂⟩ := hXall X₂₁.pinv hXp
    obtain ⟨hc3, hc1, hZ₁₃⟩ := hMall M.pinv hMp
    exact (inhomYBMEsol_isInnerInverse_iff hXp hMp).mpr ⟨h21, hc22, hc23, hZ₂, hc3, hc1, hZ₁₃⟩

/-- Existential inner-inverse parameterization of all solutions to the inhomogeneous nilpotent
Yang–Baxter-like matrix equation. -/
theorem inhomYBMEsol_params_exists_iff :
    let M := nilpM X₂₁ X₂₂ X₂₃; let R₃ := inhomR₃ B₃₁ B₃₂ B₃₃; let inhR₁ := inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃
    fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ ∈
        inhomYbmeSolSet (nilpStdA r) (fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) ↔
      X₂₁ ^ 2 = -B₂₁ ∧
      (∃ X₂₁', IsInnerInverse X₂₁ X₂₁' ∧ X₂₁ * X₂₁' * B₂₂ = B₂₂ ∧ X₂₁ * X₂₁' * B₂₃ = B₂₃ ∧
        ∃ (Z₂₂ : Matrix r r ℂ) (Z₂₃ : Matrix r w ℂ),
          X₂₂ = -X₂₁' * B₂₂ + (1 - X₂₁' * X₂₁) * Z₂₂ ∧
          X₂₃ = -X₂₁' * B₂₃ + (1 - X₂₁' * X₂₁) * Z₂₃) ∧
      (∃ M', IsInnerInverse M M' ∧ R₃ = R₃ * M' * M ∧ inhR₁ = inhR₁ * M' * M ∧
        ∃ (Z₃₁ : Matrix w r ℂ) (Z₁₁ : Matrix r r ℂ),
          X₃₁ = -R₃ * M' + Z₃₁ * (1 - M * M') ∧ X₁₁ = inhR₁ * M' + Z₁₁ * (1 - M * M')) := by
  intro M R₃ inhR₁
  refine ⟨fun h ↦ ?_, fun ⟨h21, ⟨X₂₁', hX₂₁, hc22, hc23, hZ₂⟩, ⟨M', hM, hc3, hc1, hZ₁₃⟩⟩ ↦
    (inhomYBMEsol_isInnerInverse_iff hX₂₁ hM).mpr ⟨h21, hc22, hc23, hZ₂, hc3, hc1, hZ₁₃⟩⟩
  have h' := inhomYBMEsol_params_iff.mp h
  have hXp : IsInnerInverse X₂₁ X₂₁.pinv := (isReflexiveInverse_pinv X₂₁).isInnerInverse
  have hMp : IsInnerInverse M M.pinv := (isReflexiveInverse_pinv M).isInnerInverse
  exact ⟨h'.1, ⟨X₂₁.pinv, hXp, h'.2.1 X₂₁.pinv hXp⟩, ⟨M.pinv, hMp, h'.2.2 M.pinv hMp⟩⟩

/-- Similarity-transformed parametric solution characterization for `A₁ = S⁻¹ * nilpStdA r * S`. -/
theorem inhomYBMEsol_conj_params_iff [DecidableEq w]
    {S : Matrix ((r ⊕ r) ⊕ w) ((r ⊕ r) ⊕ w) ℂ} (hS : IsUnit S) :
    (S⁻¹ * fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ * S) ∈
        inhomYbmeSolSet (S⁻¹ * nilpStdA r * S)
          (S⁻¹ * fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ * S) ↔
      X₂₁ ^ 2 = -B₂₁ ∧
      (∀ (X₂₁' : Matrix r r ℂ), IsInnerInverse X₂₁ X₂₁' →
        X₂₁ * X₂₁' * B₂₂ = B₂₂ ∧ X₂₁ * X₂₁' * B₂₃ = B₂₃ ∧
        ∃ (Z₂₂ : Matrix r r ℂ) (Z₂₃ : Matrix r w ℂ),
          X₂₂ = -X₂₁' * B₂₂ + (1 - X₂₁' * X₂₁) * Z₂₂ ∧
          X₂₃ = -X₂₁' * B₂₃ + (1 - X₂₁' * X₂₁) * Z₂₃) ∧
      (∀ (M' : Matrix ((r ⊕ r) ⊕ w) r ℂ), IsInnerInverse (nilpM X₂₁ X₂₂ X₂₃) M' →
        inhomR₃ B₃₁ B₃₂ B₃₃ = inhomR₃ B₃₁ B₃₂ B₃₃ * M' * nilpM X₂₁ X₂₂ X₂₃ ∧
        inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ = inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ * M' * nilpM X₂₁ X₂₂ X₂₃ ∧
        ∃ (Z₃₁ : Matrix w r ℂ) (Z₁₁ : Matrix r r ℂ),
          X₃₁ = -inhomR₃ B₃₁ B₃₂ B₃₃ * M' + Z₃₁ * (1 - nilpM X₂₁ X₂₂ X₂₃ * M') ∧
          X₁₁ = inhomR₁ B₁₁ X₂₁ B₁₂ B₁₃ * M' + Z₁₁ * (1 - nilpM X₂₁ X₂₂ X₂₃ * M')) :=
  (inv_mul_mul_mem_inhomYbmeSolSet_iff hS).trans inhomYBMEsol_params_iff

end ComplexInhom

/-- The `2 × 2` Jordan block `J₂(0) = TauCeti.superdiagonalShift 2` has no complex matrix square
root. -/
theorem not_exists_sq_eq_superdiagonalShift_two :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X ^ 2 = TauCeti.superdiagonalShift 2 := by
  rintro ⟨X, hX⟩; rw [sq] at hX
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hX
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hX
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hX
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hX
  simp only [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.superdiagonalShift_apply,
    Fin.isValue] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  have hc : X 1 0 = 0 := by linear_combination X 0 1 * h10 - X 1 0 * h01
  rw [hc, mul_zero, add_zero] at h00; rw [hc, zero_mul, zero_add] at h11
  rw [mul_self_eq_zero.mp h00, mul_self_eq_zero.mp h11] at h01; norm_num at h01

/-- Consistency of `A₁ * X₁ * A₁ = X₁ * A₁ * X₁` for every matrix `A₁`. -/
theorem ybme_nil_2_consistent {m R : Type*} [Fintype m] [NonUnitalNonAssocSemiring R]
    (A₁ : Matrix m m R) : ∃ X₁ : Matrix m m R, X₁ ∈ ybmeSolSet A₁ :=
  ⟨0, by simp [mem_ybmeSolSet_iff]⟩

/-- Nine-block characterization of `nilpStdA r * X * nilpStdA r = X * nilpStdA r * X`. -/
theorem mem_ybmeSolSet_nilpStdA_iff {r w R : Type*} [Fintype r] [DecidableEq r] [Fintype w] [Ring R]
    {X₁₁ X₁₂ X₂₁ X₂₂ : Matrix r r R} {X₁₃ X₂₃ : Matrix r w R}
    {X₃₁ X₃₂ : Matrix w r R} {X₃₃ : Matrix w w R} :
    fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ ∈ ybmeSolSet (nilpStdA r) ↔
      X₁₁ * X₂₁ = 0 ∧ X₁₁ * X₂₂ = X₂₁ ∧ X₁₁ * X₂₃ = 0 ∧
      X₂₁ ^ 2 = 0 ∧ X₂₁ * X₂₂ = 0 ∧ X₂₁ * X₂₃ = 0 ∧
      X₃₁ * X₂₁ = 0 ∧ X₃₁ * X₂₂ = 0 ∧ X₃₁ * X₂₃ = 0 := by
  have h := mem_inhomYbmeSolSet_nilpStdA_iff (r := r) (w := w) (R := R)
    (X₁₁ := X₁₁) (X₁₂ := X₁₂) (X₁₃ := X₁₃) (X₂₁ := X₂₁) (X₂₂ := X₂₂) (X₂₃ := X₂₃)
    (X₃₁ := X₃₁) (X₃₂ := X₃₂) (X₃₃ := X₃₃) (B₁₁ := 0) (B₁₂ := 0) (B₁₃ := 0)
    (B₂₁ := 0) (B₂₂ := 0) (B₂₃ := 0) (B₃₁ := 0) (B₃₂ := 0) (B₃₃ := 0)
  rw [fromBlocks3_zero, mem_inhomYbmeSolSet_iff, sub_eq_zero, ← mem_ybmeSolSet_iff] at h
  rw [h]; simp only [Matrix.neg_mul, neg_eq_zero, sub_eq_zero, eq_comm (a := X₂₁)]

/-- Fixed inner-inverse parameterization of `nilpStdA r * X * nilpStdA r = X * nilpStdA r * X`,
restoring the range condition `blockRow3 0 X₂₁ 0 = blockRow3 0 X₂₁ 0 * M' * M`. -/
theorem ybme_nil_2_isInnerInverse_iff {r w R : Type*} [Fintype r] [DecidableEq r] [Fintype w]
    [Ring R] {X₁₁ X₁₂ X₂₁ X₂₂ : Matrix r r R} {X₁₃ X₂₃ : Matrix r w R}
    {X₃₁ X₃₂ : Matrix w r R} {X₃₃ : Matrix w w R}
    {X₂₁' : Matrix r r R} {M' : Matrix ((r ⊕ r) ⊕ w) r R}
    (hX₂₁ : IsInnerInverse X₂₁ X₂₁') (hM : IsInnerInverse (nilpM X₂₁ X₂₂ X₂₃) M') :
    let M := nilpM X₂₁ X₂₂ X₂₃
    fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ ∈ ybmeSolSet (nilpStdA r) ↔
      X₂₁ ^ 2 = 0 ∧
      (∃ (Z₂₂ : Matrix r r R) (Z₂₃ : Matrix r w R),
        X₂₂ = (1 - X₂₁' * X₂₁) * Z₂₂ ∧ X₂₃ = (1 - X₂₁' * X₂₁) * Z₂₃) ∧
      blockRow3 0 X₂₁ 0 = blockRow3 0 X₂₁ 0 * M' * M ∧
      (∃ (Z₃₁ : Matrix w r R) (Z₁₁ : Matrix r r R),
        X₃₁ = Z₃₁ * (1 - M * M') ∧ X₁₁ = blockRow3 0 X₂₁ 0 * M' + Z₁₁ * (1 - M * M')) := by
  intro M
  have h := inhomYBMEsol_isInnerInverse_iff (r := r) (w := w) (R := R)
    (X₁₁ := X₁₁) (X₁₂ := X₁₂) (X₁₃ := X₁₃) (X₂₁ := X₂₁) (X₂₂ := X₂₂) (X₂₃ := X₂₃)
    (X₃₁ := X₃₁) (X₃₂ := X₃₂) (X₃₃ := X₃₃) (B₁₁ := 0) (B₁₂ := 0) (B₁₃ := 0)
    (B₂₁ := 0) (B₂₂ := 0) (B₂₃ := 0) (B₃₁ := 0) (B₃₂ := 0) (B₃₃ := 0) hX₂₁ hM
  have hR₁ : inhomR₁ (0 : Matrix r r R) X₂₁ 0 (0 : Matrix r w R) = blockRow3 0 X₂₁ 0 := by
    rw [inhomR₁_def, neg_zero, sub_zero, neg_zero]
  have hR₃ : inhomR₃ (0 : Matrix w r R) 0 (0 : Matrix w w R) = 0 := by
    rw [inhomR₃_def, blockRow3_zero]
  rw [fromBlocks3_zero, mem_inhomYbmeSolSet_iff, sub_eq_zero, ← mem_ybmeSolSet_iff] at h
  dsimp only at h; rw [hR₁, hR₃] at h
  simpa only [neg_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, true_and] using h

section ComplexHom

variable {r w : Type*} [Fintype r] [DecidableEq r] [Fintype w]
  {X₁₁ X₁₂ X₂₁ X₂₂ : Matrix r r ℂ} {X₁₃ X₂₃ : Matrix r w ℂ}
  {X₃₁ X₃₂ : Matrix w r ℂ} {X₃₃ : Matrix w w ℂ}

/-- Complete characterization of `X₁ ∈ ybmeSolSet (nilpStdA r)` over `ℂ` for arbitrary square-zero
`X₂₁`, repaired with `blockRow3 0 X₂₁ 0 = blockRow3 0 X₂₁ 0 * M' * M`. -/
theorem ybme_nil_2_iff :
    let M := nilpM X₂₁ X₂₂ X₂₃
    fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ ∈ ybmeSolSet (nilpStdA r) ↔
      X₂₁ ^ 2 = 0 ∧
      (∀ X₂₁', IsInnerInverse X₂₁ X₂₁' → ∃ (Z₂₂ : Matrix r r ℂ) (Z₂₃ : Matrix r w ℂ),
        X₂₂ = (1 - X₂₁' * X₂₁) * Z₂₂ ∧ X₂₃ = (1 - X₂₁' * X₂₁) * Z₂₃) ∧
      (∀ M', IsInnerInverse M M' → blockRow3 0 X₂₁ 0 = blockRow3 0 X₂₁ 0 * M' * M ∧
        ∃ (Z₃₁ : Matrix w r ℂ) (Z₁₁ : Matrix r r ℂ),
          X₃₁ = Z₃₁ * (1 - M * M') ∧ X₁₁ = blockRow3 0 X₂₁ 0 * M' + Z₁₁ * (1 - M * M')) := by
  intro M
  have hXp : IsInnerInverse X₂₁ X₂₁.pinv := (isReflexiveInverse_pinv X₂₁).isInnerInverse
  have hMp : IsInnerInverse M M.pinv := (isReflexiveInverse_pinv M).isInnerInverse
  refine ⟨fun h ↦ ⟨((ybme_nil_2_isInnerInverse_iff hXp hMp).mp h).1,
      fun X₂₁' hX₂₁ ↦ ((ybme_nil_2_isInnerInverse_iff hX₂₁ hMp).mp h).2.1,
      fun M' hM ↦ ((ybme_nil_2_isInnerInverse_iff hXp hM).mp h).2.2⟩,
    fun ⟨h21, hXall, hMall⟩ ↦
      (ybme_nil_2_isInnerInverse_iff hXp hMp).mpr ⟨h21, hXall X₂₁.pinv hXp, hMall M.pinv hMp⟩⟩

/-- Similarity-transformed version of `ybme_nil_2_iff` for `A₁ = S⁻¹ * nilpStdA r * S`. -/
theorem ybme_nil_2_conj_iff [DecidableEq w]
    {S : Matrix ((r ⊕ r) ⊕ w) ((r ⊕ r) ⊕ w) ℂ} (hS : IsUnit S) :
    (S⁻¹ * fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ * S) ∈
        ybmeSolSet (S⁻¹ * nilpStdA r * S) ↔
      X₂₁ ^ 2 = 0 ∧
      (∀ (X₂₁' : Matrix r r ℂ), IsInnerInverse X₂₁ X₂₁' →
        ∃ (Z₂₂ : Matrix r r ℂ) (Z₂₃ : Matrix r w ℂ),
          X₂₂ = (1 - X₂₁' * X₂₁) * Z₂₂ ∧ X₂₃ = (1 - X₂₁' * X₂₁) * Z₂₃) ∧
      (∀ (M' : Matrix ((r ⊕ r) ⊕ w) r ℂ), IsInnerInverse (nilpM X₂₁ X₂₂ X₂₃) M' →
        blockRow3 0 X₂₁ 0 = blockRow3 0 X₂₁ 0 * M' * nilpM X₂₁ X₂₂ X₂₃ ∧
        ∃ (Z₃₁ : Matrix w r ℂ) (Z₁₁ : Matrix r r ℂ),
          X₃₁ = Z₃₁ * (1 - nilpM X₂₁ X₂₂ X₂₃ * M') ∧
          X₁₁ = blockRow3 0 X₂₁ 0 * M' + Z₁₁ * (1 - nilpM X₂₁ X₂₂ X₂₃ * M')) :=
  (inv_mul_mul_mem_ybmeSolSet_iff hS).trans ybme_nil_2_iff

private theorem toBlocks₂₁_toBlocks₁₁_fromBlocks3 {n₁ m₁ l₁ n₂ m₂ l₂ α : Type*}
    (A₁₁ : Matrix n₁ n₂ α) (A₁₂ : Matrix n₁ m₂ α) (A₁₃ : Matrix n₁ l₂ α)
    (A₂₁ : Matrix m₁ n₂ α) (A₂₂ : Matrix m₁ m₂ α) (A₂₃ : Matrix m₁ l₂ α)
    (A₃₁ : Matrix l₁ n₂ α) (A₃₂ : Matrix l₁ m₂ α) (A₃₃ : Matrix l₁ l₂ α) :
    (fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃).toBlocks₁₁.toBlocks₂₁ = A₂₁ := by
  rw [fromBlocks3_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁]

/-- Characterization of the `X₂₁ = 0` branch of `ybmeSolSet (nilpStdA r)`. -/
theorem ybme_nil_2_zero_branch (X₁ : Matrix ((r ⊕ r) ⊕ w) ((r ⊕ r) ⊕ w) ℂ) :
    (X₁ ∈ ybmeSolSet (nilpStdA r) ∧ X₁.toBlocks₁₁.toBlocks₂₁ = 0) ↔
      ∃ (Z₂₂ : Matrix r r ℂ) (Z₂₃ : Matrix r w ℂ) (Z₃₁ : Matrix w r ℂ) (Z₁₁ Z₁₂ : Matrix r r ℂ)
        (Z₁₃ : Matrix r w ℂ) (Z₃₂ : Matrix w r ℂ) (Z₃₃ : Matrix w w ℂ)
        (M' : Matrix ((r ⊕ r) ⊕ w) r ℂ),
        IsInnerInverse (blockRow3 (0 : Matrix r r ℂ) Z₂₂ Z₂₃) M' ∧
        X₁ = fromBlocks3 (Z₁₁ * (1 - blockRow3 (0 : Matrix r r ℂ) Z₂₂ Z₂₃ * M')) Z₁₂ Z₁₃
          0 Z₂₂ Z₂₃ (Z₃₁ * (1 - blockRow3 (0 : Matrix r r ℂ) Z₂₂ Z₂₃ * M')) Z₃₂ Z₃₃ := by
  constructor
  · rintro ⟨hX₁, hX₂₁⟩
    obtain ⟨X₁₁, X₁₂, X₁₃, X₂₁, X₂₂, X₂₃, X₃₁, X₃₂, X₃₃, rfl⟩ := exists_eq_fromBlocks3 X₁
    rw [toBlocks₂₁_toBlocks₁₁_fromBlocks3] at hX₂₁; subst hX₂₁
    set M := nilpM (0 : Matrix r r ℂ) X₂₂ X₂₃
    have h0inv : IsInnerInverse (0 : Matrix r r ℂ) (0 : Matrix r r ℂ) := isInnerInverse_zero 0
    have hMp : IsInnerInverse M M.pinv := (isReflexiveInverse_pinv M).isInnerInverse
    obtain ⟨-, -, -, Z₃₁, Z₁₁, hZ₃₁, hZ₁₁⟩ :=
      (ybme_nil_2_isInnerInverse_iff h0inv hMp).mp hX₁
    rw [blockRow3_zero, Matrix.zero_mul, zero_add] at hZ₁₁
    refine ⟨X₂₂, X₂₃, Z₃₁, Z₁₁, X₁₂, X₁₃, X₃₂, X₃₃, M.pinv, hMp, ?_⟩; rw [hZ₁₁, hZ₃₁]; rfl
  · rintro ⟨Z₂₂, Z₂₃, Z₃₁, Z₁₁, Z₁₂, Z₁₃, Z₃₂, Z₃₃, M', hM, rfl⟩
    refine ⟨?_, toBlocks₂₁_toBlocks₁₁_fromBlocks3 _ _ _ _ _ _ _ _ _⟩
    have h0inv : IsInnerInverse (0 : Matrix r r ℂ) (0 : Matrix r r ℂ) := isInnerInverse_zero 0
    refine (ybme_nil_2_isInnerInverse_iff h0inv hM).mpr ⟨zero_pow two_ne_zero,
      ⟨Z₂₂, Z₂₃, ?_, ?_⟩, ?_, ⟨Z₃₁, Z₁₁, rfl, ?_⟩⟩
    · simp only [Matrix.zero_mul, sub_zero, Matrix.one_mul]
    · simp only [Matrix.zero_mul, sub_zero, Matrix.one_mul]
    · simp only [blockRow3_zero, Matrix.zero_mul]
    · simp only [blockRow3_zero, Matrix.zero_mul, zero_add, nilpM_def]

/-- Similarity-transformed `X₂₁ = 0` branch of `ybmeSolSet (S⁻¹ * nilpStdA r * S)`. -/
theorem ybme_nil_2_conj_zero_branch [DecidableEq w]
    {S : Matrix ((r ⊕ r) ⊕ w) ((r ⊕ r) ⊕ w) ℂ} (hS : IsUnit S)
    (X₁ : Matrix ((r ⊕ r) ⊕ w) ((r ⊕ r) ⊕ w) ℂ) :
    (X₁ ∈ ybmeSolSet (S⁻¹ * nilpStdA r * S) ∧ (S * X₁ * S⁻¹).toBlocks₁₁.toBlocks₂₁ = 0) ↔
      ∃ (Z₂₂ : Matrix r r ℂ) (Z₂₃ : Matrix r w ℂ) (Z₃₁ : Matrix w r ℂ) (Z₁₁ Z₁₂ : Matrix r r ℂ)
        (Z₁₃ : Matrix r w ℂ) (Z₃₂ : Matrix w r ℂ) (Z₃₃ : Matrix w w ℂ)
        (M' : Matrix ((r ⊕ r) ⊕ w) r ℂ),
        IsInnerInverse (blockRow3 (0 : Matrix r r ℂ) Z₂₂ Z₂₃) M' ∧
        X₁ = S⁻¹ * fromBlocks3 (Z₁₁ * (1 - blockRow3 (0 : Matrix r r ℂ) Z₂₂ Z₂₃ * M')) Z₁₂ Z₁₃
          0 Z₂₂ Z₂₃ (Z₃₁ * (1 - blockRow3 (0 : Matrix r r ℂ) Z₂₂ Z₂₃ * M')) Z₃₂ Z₃₃ * S := by
  have hmem : X₁ ∈ ybmeSolSet (S⁻¹ * nilpStdA r * S) ↔
      (S * X₁ * S⁻¹) ∈ ybmeSolSet (nilpStdA r) := by
    have h0 := inv_mul_mul_mem_ybmeSolSet_iff (A := nilpStdA r) (X := S * X₁ * S⁻¹) hS
    rwa [inv_mul_conj_cancel hS] at h0
  rw [hmem, ybme_nil_2_zero_branch (S * X₁ * S⁻¹)]
  refine exists_congr fun Z₂₂ ↦ exists_congr fun Z₂₃ ↦ exists_congr fun Z₃₁ ↦
    exists_congr fun Z₁₁ ↦ exists_congr fun Z₁₂ ↦ exists_congr fun Z₁₃ ↦
    exists_congr fun Z₃₂ ↦ exists_congr fun Z₃₃ ↦ exists_congr fun M' ↦
    and_congr Iff.rfl ⟨fun h ↦ by rw [← h, inv_mul_conj_cancel hS],
      fun h ↦ by rw [h, mul_inv_conj_cancel hS]⟩

/-- Full union characterization of `ybmeSolSet (nilpStdA r)` into the `X₂₁ = 0` branch and the
nonzero square-zero `X₂₁ ≠ 0, X₂₁ ^ 2 = 0` branch. -/
theorem ybme_nil_2_union_iff :
    let X₁ := fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃; let M := nilpM X₂₁ X₂₂ X₂₃
    X₁ ∈ ybmeSolSet (nilpStdA r) ↔
      (X₂₁ = 0 ∧ ∃ (Z₃₁ : Matrix w r ℂ) (Z₁₁ : Matrix r r ℂ) (M' : Matrix ((r ⊕ r) ⊕ w) r ℂ),
        IsInnerInverse (blockRow3 (0 : Matrix r r ℂ) X₂₂ X₂₃) M' ∧
        X₃₁ = Z₃₁ * (1 - blockRow3 (0 : Matrix r r ℂ) X₂₂ X₂₃ * M') ∧
        X₁₁ = Z₁₁ * (1 - blockRow3 (0 : Matrix r r ℂ) X₂₂ X₂₃ * M')) ∨
      ((X₂₁ ≠ 0 ∧ X₂₁ ^ 2 = 0) ∧
        (∀ X₂₁', IsInnerInverse X₂₁ X₂₁' → ∃ (Z₂₂ : Matrix r r ℂ) (Z₂₃ : Matrix r w ℂ),
          X₂₂ = (1 - X₂₁' * X₂₁) * Z₂₂ ∧ X₂₃ = (1 - X₂₁' * X₂₁) * Z₂₃) ∧
        (∀ M', IsInnerInverse M M' → blockRow3 0 X₂₁ 0 = blockRow3 0 X₂₁ 0 * M' * M ∧
          ∃ (Z₃₁ : Matrix w r ℂ) (Z₁₁ : Matrix r r ℂ),
            X₃₁ = Z₃₁ * (1 - M * M') ∧ X₁₁ = blockRow3 0 X₂₁ 0 * M' + Z₁₁ * (1 - M * M'))) := by
  intro X₁ M; by_cases h0 : X₂₁ = 0
  · subst h0
    have hz := ybme_nil_2_zero_branch X₁
    have hb21 : X₁.toBlocks₁₁.toBlocks₂₁ = 0 :=
      toBlocks₂₁_toBlocks₁₁_fromBlocks3 _ _ _ _ _ _ _ _ _
    simp only [hb21, and_true, true_and, ne_eq, not_true_eq_false, false_and, or_false] at hz ⊢
    rw [hz]; refine ⟨fun ⟨Z₂₂, Z₂₃, Z₃₁, Z₁₁, Z₁₂, Z₁₃, Z₃₂, Z₃₃, M', hM, hEq⟩ ↦ ?_,
      fun ⟨Z₃₁, Z₁₁, M', hM, h31, h11⟩ ↦
        ⟨X₂₂, X₂₃, Z₃₁, Z₁₁, X₁₂, X₁₃, X₃₂, X₃₃, M', hM, by rw [← h11, ← h31]⟩⟩
    rw [fromBlocks3_ext_iff] at hEq
    obtain ⟨h11, -, -, -, rfl, rfl, h31, -, -⟩ := hEq; exact ⟨Z₃₁, Z₁₁, M', hM, h31, h11⟩
  · simp only [h0, false_and, false_or, ne_eq, not_false_eq_true, true_and]; exact ybme_nil_2_iff

/-- Similarity-transformed full union characterization of `ybmeSolSet (S⁻¹ * nilpStdA r * S)`. -/
theorem ybme_nil_2_conj_union_iff [DecidableEq w]
    {S : Matrix ((r ⊕ r) ⊕ w) ((r ⊕ r) ⊕ w) ℂ} (hS : IsUnit S) :
    (S⁻¹ * fromBlocks3 X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ X₃₁ X₃₂ X₃₃ * S) ∈
        ybmeSolSet (S⁻¹ * nilpStdA r * S) ↔
      (X₂₁ = 0 ∧ ∃ (Z₃₁ : Matrix w r ℂ) (Z₁₁ : Matrix r r ℂ) (M' : Matrix ((r ⊕ r) ⊕ w) r ℂ),
        IsInnerInverse (blockRow3 (0 : Matrix r r ℂ) X₂₂ X₂₃) M' ∧
        X₃₁ = Z₃₁ * (1 - blockRow3 (0 : Matrix r r ℂ) X₂₂ X₂₃ * M') ∧
        X₁₁ = Z₁₁ * (1 - blockRow3 (0 : Matrix r r ℂ) X₂₂ X₂₃ * M')) ∨
      ((X₂₁ ≠ 0 ∧ X₂₁ ^ 2 = 0) ∧
        (∀ (X₂₁' : Matrix r r ℂ), IsInnerInverse X₂₁ X₂₁' →
          ∃ (Z₂₂ : Matrix r r ℂ) (Z₂₃ : Matrix r w ℂ),
            X₂₂ = (1 - X₂₁' * X₂₁) * Z₂₂ ∧ X₂₃ = (1 - X₂₁' * X₂₁) * Z₂₃) ∧
        (∀ (M' : Matrix ((r ⊕ r) ⊕ w) r ℂ), IsInnerInverse (nilpM X₂₁ X₂₂ X₂₃) M' →
          blockRow3 0 X₂₁ 0 = blockRow3 0 X₂₁ 0 * M' * nilpM X₂₁ X₂₂ X₂₃ ∧
          ∃ (Z₃₁ : Matrix w r ℂ) (Z₁₁ : Matrix r r ℂ),
            X₃₁ = Z₃₁ * (1 - nilpM X₂₁ X₂₂ X₂₃ * M') ∧
            X₁₁ = blockRow3 0 X₂₁ 0 * M' + Z₁₁ * (1 - nilpM X₂₁ X₂₂ X₂₃ * M'))) :=
  (inv_mul_mul_mem_ybmeSolSet_iff hS).trans ybme_nil_2_union_iff

end ComplexHom

/-- Explicit evaluation of `ex1A₁ * X₁ * ex1A₁` and `X₁ * ex1A₁ * X₁` whenever
`ex1A₁ * X₁ - X₁ * ex1A₁ = Y₁`. -/
theorem ex1_ybme_prod_eq {X₁ Y₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hSyl : ex1A₁ * X₁ - X₁ * ex1A₁ = Y₁) :
    ex1A₁ * X₁ * ex1A₁ = !![0, Y₁ 0 0, 0; 0, 0, 0; 0, 0, 0] ∧
    X₁ * ex1A₁ * X₁ =
      !![Y₁ 0 0 * X₁ 0 0, X₁ 0 0 * (Y₁ 0 1 + X₁ 0 0), Y₁ 0 2 * X₁ 0 0;
         Y₁ 0 0 ^ 2, Y₁ 0 0 * (Y₁ 0 1 + X₁ 0 0), Y₁ 0 0 * Y₁ 0 2;
         -Y₁ 0 0 * Y₁ 2 1, -Y₁ 2 1 * (Y₁ 0 1 + X₁ 0 0), -Y₁ 0 2 * Y₁ 2 1] := by
  obtain ⟨-, hx10, hx11, hx12, hx20⟩ := (ex1_sylvester_iff X₁ Y₁).mp hSyl
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ex1A₁_apply, Matrix.of_apply,
      Fin.isValue, sq] <;> norm_num [hx10, hx11, hx12, hx20] <;> ring

/-- Under `ex1A₁ * X₁ - X₁ * ex1A₁ = Y₁`, `X₁ ∈ ybmeSolSet ex1A₁` holds if and only if `Y₁ 0 0 = 0`
and the four bilinear constraints vanish. -/
theorem ex1_ybme_eq_iff {X₁ Y₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hSyl : ex1A₁ * X₁ - X₁ * ex1A₁ = Y₁) :
    X₁ ∈ ybmeSolSet ex1A₁ ↔
      Y₁ 0 0 = 0 ∧ X₁ 0 0 * (Y₁ 0 1 + X₁ 0 0) = 0 ∧ X₁ 0 0 * Y₁ 0 2 = 0 ∧
      Y₁ 2 1 * (Y₁ 0 1 + X₁ 0 0) = 0 ∧ Y₁ 2 1 * Y₁ 0 2 = 0 := by
  obtain ⟨hAXA, hXAX⟩ := ex1_ybme_prod_eq hSyl
  rw [mem_ybmeSolSet_iff, hAXA, hXAX]; constructor
  · intro h
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 0) h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) h
    have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 1) h
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) h
    simp only [Matrix.of_apply, Fin.isValue, sq] at h10 h01 h02 h21 h22
    norm_num at h10 h01 h02 h21 h22; rw [h10] at h01
    exact ⟨h10, h01.symm, mul_eq_zero.mpr h02.symm, mul_eq_zero.mpr h21, mul_eq_zero.mpr h22.symm⟩
  · rintro ⟨hy00, h1, h2, h3, h4⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hy00, h1, (mul_eq_zero.mp h2).symm, mul_eq_zero.mp h3, (mul_eq_zero.mp h4).symm]

/-- First solution family `X₁(1)` for `ex1A₁`. -/
@[expose] def ex1X₁_1 (y₁₂ y₃₂ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-y₁₂, x₁₂, x₁₃; 0, 0, 0; -y₃₂, x₃₂, x₃₃]

/-- Commutator family `Y₁(1)` paired with `ex1X₁_1`. -/
@[expose] def ex1Y₁_1 (y₁₂ y₃₂ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, y₁₂, 0; 0, 0, 0; 0, y₃₂, 0]

/-- Second solution family `X₁(2)` for `ex1A₁`. -/
@[expose] def ex1X₁_2 (y₁₂ y₁₃ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, x₁₂, x₁₃; 0, y₁₂, y₁₃; 0, x₃₂, x₃₃]

/-- Commutator family `Y₁(2)` paired with `ex1X₁_2`. -/
@[expose] def ex1Y₁_2 (y₁₂ y₁₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, y₁₂, y₁₃; 0, 0, 0; 0, 0, 0]

/-- Third solution family `X₁(3)` for `ex1A₁`. -/
@[expose] def ex1X₁Family3 (y₁₂ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, x₁₂, x₁₃; 0, y₁₂, 0; 0, x₃₂, x₃₃]

/-- Commutator family `Y₁(3)` paired with `ex1X₁Family3`. -/
@[expose] def ex1Y₁Family3 (y₁₂ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, y₁₂, 0; 0, 0, 0; 0, 0, 0]

/-- Fourth solution family `X₁(4)` for `ex1A₁`. -/
@[expose] def ex1X₁Family4 (y₁₂ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-y₁₂, x₁₂, x₁₃; 0, 0, 0; 0, x₃₂, x₃₃]

/-- Commutator family `Y₁(4)` paired with `ex1X₁Family4`. -/
@[expose] def ex1Y₁Family4 (y₁₂ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, y₁₂, 0; 0, 0, 0; 0, 0, 0]

/-- Every matrix in `ex1X₁_1` belongs to `commutatorSolSet ex1A₁ (ex1Y₁_1 ...)`. -/
theorem ex1X₁_1_mem_commutatorSolSet (y₁₂ y₃₂ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ) :
    ex1X₁_1 y₁₂ y₃₂ x₁₂ x₁₃ x₃₂ x₃₃ ∈ commutatorSolSet ex1A₁ (ex1Y₁_1 y₁₂ y₃₂) := by
  have hSyl : ex1A₁ * ex1X₁_1 y₁₂ y₃₂ x₁₂ x₁₃ x₃₂ x₃₃ -
      ex1X₁_1 y₁₂ y₃₂ x₁₂ x₁₃ x₃₂ x₃₃ * ex1A₁ = ex1Y₁_1 y₁₂ y₃₂ := by
    rw [ex1_sylvester_iff]; simp [ex1X₁_1, ex1Y₁_1]
  exact ⟨(ex1_ybme_eq_iff hSyl).mpr (by simp [ex1X₁_1, ex1Y₁_1]), hSyl⟩

/-- Every matrix in `ex1X₁_2` belongs to `commutatorSolSet ex1A₁ (ex1Y₁_2 ...)`. -/
theorem ex1X₁_2_mem_commutatorSolSet (y₁₂ y₁₃ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ) :
    ex1X₁_2 y₁₂ y₁₃ x₁₂ x₁₃ x₃₂ x₃₃ ∈ commutatorSolSet ex1A₁ (ex1Y₁_2 y₁₂ y₁₃) := by
  have hSyl : ex1A₁ * ex1X₁_2 y₁₂ y₁₃ x₁₂ x₁₃ x₃₂ x₃₃ -
      ex1X₁_2 y₁₂ y₁₃ x₁₂ x₁₃ x₃₂ x₃₃ * ex1A₁ = ex1Y₁_2 y₁₂ y₁₃ := by
    rw [ex1_sylvester_iff]; simp [ex1X₁_2, ex1Y₁_2]
  exact ⟨(ex1_ybme_eq_iff hSyl).mpr (by simp [ex1X₁_2, ex1Y₁_2]), hSyl⟩

/-- Every matrix in `ex1X₁Family3` belongs to `commutatorSolSet ex1A₁ (ex1Y₁Family3 ...)`. -/
theorem ex1X₁_3_mem_commutatorSolSet (y₁₂ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ) :
    ex1X₁Family3 y₁₂ x₁₂ x₁₃ x₃₂ x₃₃ ∈ commutatorSolSet ex1A₁ (ex1Y₁Family3 y₁₂) :=
  ex1X₁_2_mem_commutatorSolSet y₁₂ 0 x₁₂ x₁₃ x₃₂ x₃₃

/-- Every matrix in `ex1X₁Family4` belongs to `commutatorSolSet ex1A₁ (ex1Y₁Family4 ...)`. -/
theorem ex1X₁_4_mem_commutatorSolSet (y₁₂ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ) :
    ex1X₁Family4 y₁₂ x₁₂ x₁₃ x₃₂ x₃₃ ∈ commutatorSolSet ex1A₁ (ex1Y₁Family4 y₁₂) := by
  have hSyl : ex1A₁ * ex1X₁Family4 y₁₂ x₁₂ x₁₃ x₃₂ x₃₃ -
      ex1X₁Family4 y₁₂ x₁₂ x₁₃ x₃₂ x₃₃ * ex1A₁ = ex1Y₁Family4 y₁₂ := by
    rw [ex1_sylvester_iff]; simp [ex1X₁Family4, ex1Y₁Family4]
  exact ⟨(ex1_ybme_eq_iff hSyl).mpr (by simp [ex1X₁Family4, ex1Y₁Family4]), hSyl⟩

/-- Entrywise exhaustive characterization of `X₁ ∈ commutatorSolSet ex1A₁ Y₁` into the two branches
`(Y₁ 0 0 = 0, Y₁ 0 2 = 0, X₁ 0 0 = -Y₁ 0 1)` and `(Y₁ 0 0 = 0, Y₁ 2 1 = 0, X₁ 0 0 = 0)`. -/
theorem ex1_commutatorSolSet_iff (X₁ Y₁ : Matrix (Fin 3) (Fin 3) ℂ) :
    X₁ ∈ commutatorSolSet ex1A₁ Y₁ ↔
      (Y₁ 1 0 = 0 ∧ Y₁ 1 1 = 0 ∧ Y₁ 1 2 = 0 ∧ Y₁ 2 0 = 0 ∧ Y₁ 2 2 = 0) ∧
      (X₁ 1 0 = 0 ∧ X₁ 1 1 = Y₁ 0 1 + X₁ 0 0 ∧ X₁ 1 2 = Y₁ 0 2 ∧ X₁ 2 0 = -Y₁ 2 1) ∧
      ((Y₁ 0 0 = 0 ∧ Y₁ 0 2 = 0 ∧ X₁ 0 0 = -Y₁ 0 1) ∨
        (Y₁ 0 0 = 0 ∧ Y₁ 2 1 = 0 ∧ X₁ 0 0 = 0)) := by
  constructor
  · rintro ⟨hYB, hSyl⟩
    obtain ⟨hy00, h1, h2, h3, h4⟩ := (ex1_ybme_eq_iff hSyl).mp hYB
    obtain ⟨⟨hy10, hy11, hy12, hy20, hy22⟩, ⟨hx10, hx11, hx12, hx20⟩⟩ :=
      (ex1_sylvester_iff X₁ Y₁).mp hSyl
    rw [hy00, neg_zero] at hy11; rw [hy00] at hx10
    refine ⟨⟨hy10, hy11, hy12, hy20, hy22⟩, ⟨hx10, hx11, hx12, hx20⟩, ?_⟩
    by_cases hx00 : X₁ 0 0 = 0
    · by_cases hy21 : Y₁ 2 1 = 0
      · exact Or.inr ⟨hy00, hy21, hx00⟩
      · have hy01 : Y₁ 0 1 + X₁ 0 0 = 0 := (mul_eq_zero.mp h3).resolve_left hy21
        have hy02 : Y₁ 0 2 = 0 := (mul_eq_zero.mp h4).resolve_left hy21
        exact Or.inl ⟨hy00, hy02, by linear_combination hy01⟩
    · have hy01 : Y₁ 0 1 + X₁ 0 0 = 0 := (mul_eq_zero.mp h1).resolve_left hx00
      have hy02 : Y₁ 0 2 = 0 := (mul_eq_zero.mp h2).resolve_left hx00
      exact Or.inl ⟨hy00, hy02, by linear_combination hy01⟩
  · rintro ⟨⟨hy10, hy11, hy12, hy20, hy22⟩, ⟨hx10, hx11, hx12, hx20⟩, hbranch⟩
    have hy00 : Y₁ 0 0 = 0 := hbranch.elim And.left And.left
    have hSyl : ex1A₁ * X₁ - X₁ * ex1A₁ = Y₁ := by
      rw [ex1_sylvester_iff]
      exact ⟨⟨hy10, by rw [hy11, hy00, neg_zero], hy12, hy20, hy22⟩,
        ⟨by rw [hx10, hy00], hx11, hx12, hx20⟩⟩
    refine ⟨(ex1_ybme_eq_iff hSyl).mpr ?_, hSyl⟩
    rcases hbranch with ⟨-, hy02, hx00⟩ | ⟨-, hy21, hx00⟩
    · have hsum : Y₁ 0 1 + X₁ 0 0 = 0 := by linear_combination hx00
      simp [hy00, hy02, hsum]
    · simp [hy00, hy21, hx00]

/-- Exhaustive family characterization of `commutatorSolSet ex1A₁ Y₁`: every solution pair
`(X₁, Y₁)` belongs either to `(ex1X₁_1, ex1Y₁_1)` or to `(ex1X₁_2, ex1Y₁_2)`. -/
theorem ex1_commutatorSolSet_eq_families_iff (X₁ Y₁ : Matrix (Fin 3) (Fin 3) ℂ) :
    X₁ ∈ commutatorSolSet ex1A₁ Y₁ ↔
      (∃ y₁₂ y₃₂ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ,
        X₁ = ex1X₁_1 y₁₂ y₃₂ x₁₂ x₁₃ x₃₂ x₃₃ ∧ Y₁ = ex1Y₁_1 y₁₂ y₃₂) ∨
      (∃ y₁₂ y₁₃ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ,
        X₁ = ex1X₁_2 y₁₂ y₁₃ x₁₂ x₁₃ x₃₂ x₃₃ ∧ Y₁ = ex1Y₁_2 y₁₂ y₁₃) := by
  constructor
  · intro h
    obtain ⟨⟨hy10, hy11, hy12, hy20, hy22⟩, ⟨hx10, hx11, hx12, hx20⟩, hbranch⟩ :=
      (ex1_commutatorSolSet_iff X₁ Y₁).mp h
    rcases hbranch with ⟨hy00, hy02, hx00⟩ | ⟨hy00, hy21, hx00⟩
    · left; refine ⟨Y₁ 0 1, Y₁ 2 1, X₁ 0 1, X₁ 0 2, X₁ 2 1, X₁ 2 2, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [ex1X₁_1, hx00, hx10, hx11, hx12, hx20, hy02]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [ex1Y₁_1, hy00, hy02, hy10, hy11, hy12, hy20, hy22]
    · right; refine ⟨Y₁ 0 1, Y₁ 0 2, X₁ 0 1, X₁ 0 2, X₁ 2 1, X₁ 2 2, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [ex1X₁_2, hx00, hx10, hx11, hx12, hx20, hy21]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [ex1Y₁_2, hy00, hy21, hy10, hy11, hy12, hy20, hy22]
  · rintro (⟨y₁₂, y₃₂, x₁₂, x₁₃, x₃₂, x₃₃, rfl, rfl⟩ | ⟨y₁₂, y₁₃, x₁₂, x₁₃, x₃₂, x₃₃, rfl, rfl⟩)
    · exact ex1X₁_1_mem_commutatorSolSet y₁₂ y₃₂ x₁₂ x₁₃ x₃₂ x₃₃
    · exact ex1X₁_2_mem_commutatorSolSet y₁₂ y₁₃ x₁₂ x₁₃ x₃₂ x₃₃

end Papers.arxiv_2607_09720
