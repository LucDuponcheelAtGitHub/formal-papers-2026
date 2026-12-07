module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Pratap Chauhan, Projesh Nath
   Choudhury, "SNT-Rank: Kronecker Products and Euclidean Distance Matrices", arXiv:2607.27037v1,
   https://arxiv.org/abs/2607.27037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Basic Definitions and Structural Properties of Nonnegative Rank and SNT-Rank

This module formalizes the foundational definitions and basic structural properties from Sections 1
and 2 of Bharat Pratap Chauhan and Projesh Nath Choudhury, *SNT-Rank: Kronecker Products and
Euclidean Distance Matrices* (`arXiv:2607.27037`).

## Main declarations

* `Papers.arxiv_2607_27037.IsSymmNonneg`: symmetric entrywise nonnegative square matrices over `ℝ`.
* `Papers.arxiv_2607_27037.IsNMFactorization`, `Papers.arxiv_2607_27037.HasNMFactorization`,
  `Papers.arxiv_2607_27037.nonnegRank`: exact nonnegative matrix factorization and nonnegative
  rank `rk_+(A)`.
* `Papers.arxiv_2607_27037.IsSNTrifactorization`,
  `Papers.arxiv_2607_27037.HasSNTrifactorization`, `Papers.arxiv_2607_27037.sntRank`:
  symmetric nonnegative matrix trifactorization and SNT-rank `st_+(A)`.
* `Papers.arxiv_2607_27037.IsCPFactorization`, `Papers.arxiv_2607_27037.HasCPFactorization`,
  `Papers.arxiv_2607_27037.IsCompletelyPositive`, `Papers.arxiv_2607_27037.cpRank`:
  completely positive factorization and CP-rank `cp(A) ∈ ℕ∞`.
* `Papers.arxiv_2607_27037.rank_le_sntRank`, `Papers.arxiv_2607_27037.sntRank_le_card`,
  `Papers.arxiv_2607_27037.nonnegRank_le_sntRank`, `Papers.arxiv_2607_27037.sntRank_le_cpRank`:
  Proposition 2.1.
* `Papers.arxiv_2607_27037.sntRank_add_le`, `Papers.arxiv_2607_27037.sntRank_submatrix_le`,
  `Papers.arxiv_2607_27037.sntRank_fromBlocks_eq`:
  Proposition 2.2.
* `Papers.arxiv_2607_27037.sntRank_reindex`, `Papers.arxiv_2607_27037.sntRank_conj_perm`,
  `Papers.arxiv_2607_27037.sntRank_conj_diagonal_pos`:
  Proposition 2.14.

## Source correspondence

Corresponds to `SNT-rank-v4.tex` (`arXiv:2607.27037`), Sections 1–2:
* Section 1 (lines 99–126): `Matrix.IsEntrywiseNonneg`, `IsSymmNonneg`, `IsNMFactorization`,
  `HasNMFactorization`, `nonnegRank`, `IsSNTrifactorization`, `HasSNTrifactorization`, `sntRank`,
  `IsCPFactorization`, `HasCPFactorization`, `IsCompletelyPositive`, `cpRank`.
* Proposition 2.1: `rank_le_sntRank`, `sntRank_le_card`, `nonnegRank_le_sntRank`,
  `sntRank_le_cpRank`.
* Proposition 2.2: `sntRank_add_le`, `sntRank_submatrix_le`, `sntRank_fromBlocks_eq`.
* Proposition 2.14: `sntRank_reindex`, `sntRank_conj_perm`, `sntRank_conj_diagonal_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2607_27037

open Matrix

/-! ### 1. Symmetric nonnegative matrices and NM, SNT, and CP factorizations -/

/-- A square real matrix `A` is symmetric and entrywise nonnegative if `A = Aᵀ` and every entry of
`A` is nonnegative. -/
def IsSymmNonneg {n : Type*} (A : Matrix n n ℝ) : Prop :=
  A.IsSymm ∧ A.IsEntrywiseNonneg

/-- Definitional expansion of `IsSymmNonneg`. -/
theorem isSymmNonneg_def {n : Type*} (A : Matrix n n ℝ) :
    IsSymmNonneg A ↔ A.IsSymm ∧ A.IsEntrywiseNonneg :=
  Iff.rfl

@[simp]
theorem isSymmNonneg_zero {n : Type*} : IsSymmNonneg (0 : Matrix n n ℝ) :=
  ⟨isSymm_zero, isEntrywiseNonneg_zero⟩

@[simp]
theorem isSymmNonneg_one {n : Type*} [DecidableEq n] : IsSymmNonneg (1 : Matrix n n ℝ) :=
  ⟨isSymm_one, isEntrywiseNonneg_one⟩

/-- Submatrix extraction preserves entrywise nonnegativity. -/
theorem isEntrywiseNonneg_submatrix {m n m' n' : Type*} {A : Matrix m n ℝ}
    (hA : A.IsEntrywiseNonneg) (r : m' → m) (c : n' → n) : (A.submatrix r c).IsEntrywiseNonneg :=
  fun i j ↦ hA (r i) (c j)

/-- Reindexing rows and columns preserves entrywise nonnegativity. -/
theorem isEntrywiseNonneg_reindex {m n m' n' : Type*} {A : Matrix m n ℝ}
    (hA : A.IsEntrywiseNonneg) (em : m ≃ m') (en : n ≃ n') :
    (Matrix.reindex em en A).IsEntrywiseNonneg :=
  isEntrywiseNonneg_submatrix hA em.symm en.symm

/-- A block matrix `Matrix.fromBlocks A B C D` is entrywise nonnegative if all four blocks are. -/
theorem isEntrywiseNonneg_fromBlocks {m₁ m₂ n₁ n₂ : Type*}
    {A : Matrix m₁ n₁ ℝ} {B : Matrix m₁ n₂ ℝ} {C : Matrix m₂ n₁ ℝ} {D : Matrix m₂ n₂ ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg)
    (hC : C.IsEntrywiseNonneg) (hD : D.IsEntrywiseNonneg) :
    (Matrix.fromBlocks A B C D).IsEntrywiseNonneg := by
  rintro (i | i) (j | j)
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

/-- Sum of two symmetric entrywise nonnegative matrices is symmetric and entrywise nonnegative. -/
theorem IsSymmNonneg.add {n : Type*} {A B : Matrix n n ℝ}
    (hA : IsSymmNonneg A) (hB : IsSymmNonneg B) : IsSymmNonneg (A + B) :=
  ⟨hA.1.add hB.1, hA.2.add hB.2⟩

/-- Nonnegative scalar multiple of a symmetric entrywise nonnegative matrix is symmetric and
entrywise nonnegative. -/
theorem IsSymmNonneg.smul {n : Type*} {c : ℝ} (hc : 0 ≤ c) {A : Matrix n n ℝ}
    (hA : IsSymmNonneg A) : IsSymmNonneg (c • A) :=
  ⟨hA.1.smul c, hA.2.smul hc⟩

/-- Principal submatrix extraction preserves symmetry and entrywise nonnegativity. -/
theorem IsSymmNonneg.submatrix {n n' : Type*} {A : Matrix n n ℝ}
    (hA : IsSymmNonneg A) (e : n' → n) : IsSymmNonneg (A.submatrix e e) :=
  ⟨hA.1.submatrix e, isEntrywiseNonneg_submatrix hA.2 e e⟩

/-- Simultaneous row-and-column reindexing preserves symmetry and entrywise nonnegativity. -/
theorem IsSymmNonneg.reindex {n n' : Type*} {A : Matrix n n ℝ}
    (hA : IsSymmNonneg A) (e : n ≃ n') : IsSymmNonneg (Matrix.reindex e e A) :=
  hA.submatrix e.symm

/-- Block-diagonal direct sum preserves symmetry and entrywise nonnegativity. -/
theorem IsSymmNonneg.fromBlocks_diag {m p : Type*} {A : Matrix m m ℝ} {B : Matrix p p ℝ}
    (hA : IsSymmNonneg A) (hB : IsSymmNonneg B) :
    IsSymmNonneg (Matrix.fromBlocks A 0 0 B) := by
  refine ⟨?_, isEntrywiseNonneg_fromBlocks hA.2 isEntrywiseNonneg_zero isEntrywiseNonneg_zero hB.2⟩
  rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero, hA.1.eq, hB.1.eq]

/-- `(U, V)` is a nonnegative matrix factorization of `A` of inner dimension `k` if `U` and `V` are
entrywise nonnegative and `A = U * Vᵀ`. -/
def IsNMFactorization {m n : Type*} (A : Matrix m n ℝ) (k : ℕ)
    (U : Matrix m (Fin k) ℝ) (V : Matrix n (Fin k) ℝ) : Prop :=
  U.IsEntrywiseNonneg ∧ V.IsEntrywiseNonneg ∧ A = U * Vᵀ

/-- `A` admits a nonnegative matrix factorization of inner dimension `k`. -/
def HasNMFactorization {m n : Type*} (A : Matrix m n ℝ) (k : ℕ) : Prop :=
  ∃ U V, IsNMFactorization A k U V

/-- The nonnegative rank is the smallest inner dimension `k` for which `A` admits a nonnegative
matrix factorization `A = U * Vᵀ`. -/
noncomputable def nonnegRank {m n : Type*} (A : Matrix m n ℝ) : ℕ :=
  sInf {k : ℕ | HasNMFactorization A k}

/-- `(B, C)` is a symmetric nonnegative matrix trifactorization (SN-Trifactorization) of `A` of
inner dimension `k` if `B` is entrywise nonnegative, `C` is symmetric entrywise nonnegative, and
`A = B * C * Bᵀ`. -/
def IsSNTrifactorization {n : Type*} (A : Matrix n n ℝ) (k : ℕ)
    (B : Matrix n (Fin k) ℝ) (C : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  B.IsEntrywiseNonneg ∧ IsSymmNonneg C ∧ A = B * C * Bᵀ

/-- `A` admits a symmetric nonnegative matrix trifactorization of inner dimension `k`. -/
def HasSNTrifactorization {n : Type*} (A : Matrix n n ℝ) (k : ℕ) : Prop :=
  ∃ B C, IsSNTrifactorization A k B C

/-- The SNT-rank is the smallest integer `k` for which `A` admits a symmetric nonnegative
trifactorization `A = B * C * Bᵀ` of inner dimension `k` (with zero value on `0`). -/
noncomputable def sntRank {n : Type*} (A : Matrix n n ℝ) : ℕ :=
  sInf {k : ℕ | HasSNTrifactorization A k}

/-- `U` is a completely positive factorization of `A` of inner dimension `k` if `U` is entrywise
nonnegative and `A = U * Uᵀ`. -/
def IsCPFactorization {n : Type*} (A : Matrix n n ℝ) (k : ℕ)
    (U : Matrix n (Fin k) ℝ) : Prop :=
  U.IsEntrywiseNonneg ∧ A = U * Uᵀ

/-- `A` admits a completely positive factorization of inner dimension `k`. -/
def HasCPFactorization {n : Type*} (A : Matrix n n ℝ) (k : ℕ) : Prop :=
  ∃ U, IsCPFactorization A k U

/-- A matrix `A` is completely positive if `A = U * Uᵀ` for some entrywise nonnegative matrix `U`
of finite width. -/
def IsCompletelyPositive {n : Type*} (A : Matrix n n ℝ) : Prop :=
  ∃ k, HasCPFactorization A k

/-- The CP-rank in `ℕ∞` is the smallest integer `k` for which `A` admits a completely positive
factorization `A = U * Uᵀ`, or `⊤` if no such factorization exists. -/
noncomputable def cpRank {n : Type*} (A : Matrix n n ℝ) : ℕ∞ :=
  sInf {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ HasCPFactorization A k}

/-- Definitional expansion of `nonnegRank`. -/
theorem nonnegRank_def {m n : Type*} (A : Matrix m n ℝ) :
    nonnegRank A = sInf {k : ℕ | HasNMFactorization A k} :=
  rfl

/-- Definitional expansion of `sntRank`. -/
theorem sntRank_def {n : Type*} (A : Matrix n n ℝ) :
    sntRank A = sInf {k : ℕ | HasSNTrifactorization A k} :=
  rfl

/-- Definitional expansion of `cpRank`. -/
theorem cpRank_def {n : Type*} (A : Matrix n n ℝ) :
    cpRank A = sInf {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ HasCPFactorization A k} :=
  rfl

/-! ### 2. Basic existence, monotonicity, and invariant lemmas -/

private lemma mul_submatrix_symm_right {l m n k : Type*} [Fintype m] [Fintype k]
    (e : m ≃ k) (A : Matrix l m ℝ) (B : Matrix n m ℝ) :
    A.submatrix id e.symm * (B.submatrix id e.symm)ᵀ = A * Bᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact e.symm.sum_comp fun x ↦ A i x * B j x

private lemma tri_submatrix_symm {l m k : Type*} [Fintype m] [Fintype k]
    (e : m ≃ k) (B : Matrix l m ℝ) (C : Matrix m m ℝ) :
    B.submatrix id e.symm * C.submatrix e.symm e.symm * (B.submatrix id e.symm)ᵀ =
      B * C * Bᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [e.symm.sum_comp fun x ↦ (∑ y, B i (e.symm y) * C (e.symm y) x) * B j x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [e.symm.sum_comp fun y ↦ B i y * C y x]

/-- Upper bound on `nonnegRank A` from an explicit nonnegative factorization of width `k`. -/
theorem nonnegRank_le_of_hasNMFactorization {m n : Type*}
    {A : Matrix m n ℝ} {k : ℕ} (h : HasNMFactorization A k) :
    nonnegRank A ≤ k :=
  Nat.sInf_le h

/-- Upper bound on `sntRank A` from an explicit SN-trifactorization of width `k`. -/
theorem sntRank_le_of_hasSNTrifactorization {n : Type*}
    {A : Matrix n n ℝ} {k : ℕ} (h : HasSNTrifactorization A k) :
    sntRank A ≤ k :=
  Nat.sInf_le h

/-- Upper bound on `cpRank A` from an explicit completely positive factorization of width `k`. -/
theorem cpRank_le_of_hasCPFactorization {n : Type*}
    {A : Matrix n n ℝ} {k : ℕ} (h : HasCPFactorization A k) :
    cpRank A ≤ k :=
  sInf_le ⟨k, rfl, h⟩

/-- Matrices that are not completely positive have `cpRank A = ⊤`. -/
theorem cpRank_eq_top_of_not_isCompletelyPositive {n : Type*}
    {A : Matrix n n ℝ} (h : ¬ IsCompletelyPositive A) :
    cpRank A = ⊤ := by
  have hempty : {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ HasCPFactorization A k} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro k _ hk
    exact h ⟨k, hk⟩
  simp [cpRank, hempty]

/-- Every matrix admitting a nonnegative factorization is entrywise nonnegative. -/
theorem HasNMFactorization.isEntrywiseNonneg {m n : Type*}
    {A : Matrix m n ℝ} {k : ℕ} (h : HasNMFactorization A k) :
    A.IsEntrywiseNonneg := by
  rcases h with ⟨U, V, hU, hV, rfl⟩
  exact hU.mul hV.transpose

/-- Every matrix admitting an SN-trifactorization is symmetric and entrywise nonnegative. -/
theorem HasSNTrifactorization.isSymmNonneg {n : Type*}
    {A : Matrix n n ℝ} {k : ℕ} (h : HasSNTrifactorization A k) :
    IsSymmNonneg A := by
  rcases h with ⟨B, C, hB, hC, rfl⟩
  refine ⟨?_, (hB.mul hC.2).mul hB.transpose⟩
  rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hC.1.eq,
    Matrix.mul_assoc]

/-- Every completely positive matrix is positive semidefinite. -/
theorem HasCPFactorization.posSemidef {n : Type*} [Finite n]
    {A : Matrix n n ℝ} {k : ℕ} (h : HasCPFactorization A k) :
    A.PosSemidef := by
  cases nonempty_fintype n
  rcases h with ⟨U, _, rfl⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose U

/-- Any entrywise nonnegative `m × n` matrix admits a nonnegative factorization of width `|n|`. -/
theorem exists_hasNMFactorization_card_right {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) :
    HasNMFactorization A (Fintype.card n) := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  refine ⟨A.submatrix id e.symm, (1 : Matrix n n ℝ).submatrix id e.symm,
    isEntrywiseNonneg_submatrix hA id e.symm,
    isEntrywiseNonneg_submatrix isEntrywiseNonneg_one id e.symm, ?_⟩
  rw [mul_submatrix_symm_right, Matrix.transpose_one, Matrix.mul_one]

/-- Any entrywise nonnegative `m × n` matrix admits a nonnegative factorization of width `|m|`. -/
theorem exists_hasNMFactorization_card_left {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) :
    HasNMFactorization A (Fintype.card m) := by
  classical
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  refine ⟨(1 : Matrix m m ℝ).submatrix id e.symm, Aᵀ.submatrix id e.symm,
    isEntrywiseNonneg_submatrix isEntrywiseNonneg_one id e.symm,
    isEntrywiseNonneg_submatrix hA.transpose id e.symm, ?_⟩
  rw [mul_submatrix_symm_right, transpose_transpose, Matrix.one_mul]

/-- Every entrywise nonnegative matrix with finitely many columns attains its nonnegative rank. -/
theorem exists_isNMFactorization_nonnegRank {m n : Type*} [Finite n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) :
    ∃ U V, IsNMFactorization A (nonnegRank A) U V := by
  cases nonempty_fintype n
  exact Nat.sInf_mem (s := {k : ℕ | HasNMFactorization A k})
    ⟨Fintype.card n, exists_hasNMFactorization_card_right hA⟩

/-- Every symmetric entrywise nonnegative `n × n` matrix admits an SN-trifactorization of width
`|n|`. -/
theorem exists_hasSNTrifactorization_card {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) :
    HasSNTrifactorization A (Fintype.card n) := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  refine ⟨(1 : Matrix n n ℝ).submatrix id e.symm, A.submatrix e.symm e.symm,
    isEntrywiseNonneg_submatrix isEntrywiseNonneg_one id e.symm, hA.submatrix e.symm, ?_⟩
  rw [tri_submatrix_symm, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

/-- Every finite symmetric entrywise nonnegative matrix attains its SNT-rank. -/
theorem exists_isSNTrifactorization_sntRank {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) :
    ∃ B C, IsSNTrifactorization A (sntRank A) B C := by
  cases nonempty_fintype n
  exact Nat.sInf_mem (s := {k : ℕ | HasSNTrifactorization A k})
    ⟨Fintype.card n, exists_hasSNTrifactorization_card hA⟩

@[simp]
theorem nonnegRank_zero {m n : Type*} : nonnegRank (0 : Matrix m n ℝ) = 0 :=
  Nat.eq_zero_of_le_zero <| nonnegRank_le_of_hasNMFactorization
    ⟨0, 0, isEntrywiseNonneg_zero, isEntrywiseNonneg_zero, by simp⟩

@[simp]
theorem sntRank_zero {n : Type*} : sntRank (0 : Matrix n n ℝ) = 0 :=
  Nat.eq_zero_of_le_zero <| sntRank_le_of_hasSNTrifactorization
    ⟨0, 0, isEntrywiseNonneg_zero, isSymmNonneg_zero, by simp⟩

/-- An entrywise nonnegative matrix has nonnegative rank `0` if and only if it is `0`. -/
theorem nonnegRank_eq_zero_iff {m n : Type*} [Finite n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) :
    nonnegRank A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨U, V, _, _, hUV⟩ := exists_isNMFactorization_nonnegRank hA
  generalize hk : nonnegRank A = k at U V hUV
  have hk0 : k = 0 := hk.symm.trans h
  subst hk0
  ext i j
  simp [hUV]

/-- A symmetric entrywise nonnegative matrix has SNT-rank `0` if and only if it is `0`. -/
theorem sntRank_eq_zero_iff {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) :
    sntRank A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨B, C, _, _, hBCB⟩ := exists_isSNTrifactorization_sntRank hA
  generalize hk : sntRank A = k at B C hBCB
  have hk0 : k = 0 := hk.symm.trans h
  subst hk0
  ext i j
  simp [hBCB]

/-- Transposition preserves nonnegative rank. -/
theorem nonnegRank_transpose {m n : Type*}
    (A : Matrix m n ℝ) : nonnegRank Aᵀ = nonnegRank A := by
  have hiff : ∀ k, HasNMFactorization Aᵀ k ↔ HasNMFactorization A k := fun k ↦
    ⟨fun ⟨U, V, hU, hV, hUV⟩ ↦ ⟨V, U, hV, hU, by rw [← transpose_transpose A, hUV,
      Matrix.transpose_mul, transpose_transpose]⟩,
     fun ⟨U, V, hU, hV, hUV⟩ ↦ ⟨V, U, hV, hU, by rw [hUV, Matrix.transpose_mul,
      transpose_transpose]⟩⟩
  simp only [nonnegRank, hiff]

/-- Scaling by a strictly positive scalar preserves nonnegative rank. -/
theorem nonnegRank_smul_of_pos {m n : Type*}
    {c : ℝ} (hc : 0 < c) (A : Matrix m n ℝ) :
    nonnegRank (c • A) = nonnegRank A := by
  have hiff : ∀ k, HasNMFactorization (c • A) k ↔ HasNMFactorization A k := fun k ↦ by
    refine ⟨fun ⟨U, V, hU, hV, hUV⟩ ↦ ?_, fun ⟨U, V, hU, hV, hUV⟩ ↦ ?_⟩
    · refine ⟨c⁻¹ • U, V, hU.smul (inv_nonneg.mpr hc.le), hV, ?_⟩
      rw [Matrix.smul_mul, ← hUV, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · refine ⟨c • U, V, hU.smul hc.le, hV, ?_⟩
      rw [Matrix.smul_mul, ← hUV]
  simp only [nonnegRank, hiff]

/-- Scaling by a strictly positive scalar preserves SNT-rank. -/
theorem sntRank_smul_of_pos {n : Type*}
    {c : ℝ} (hc : 0 < c) (A : Matrix n n ℝ) :
    sntRank (c • A) = sntRank A := by
  have hiff : ∀ k, HasSNTrifactorization (c • A) k ↔ HasSNTrifactorization A k := fun k ↦ by
    refine ⟨fun ⟨B, C, hB, hC, hBCB⟩ ↦ ?_, fun ⟨B, C, hB, hC, hBCB⟩ ↦ ?_⟩
    · refine ⟨B, c⁻¹ • C, hB, hC.smul (inv_nonneg.mpr hc.le), ?_⟩
      rw [Matrix.mul_smul, Matrix.smul_mul, ← hBCB, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · refine ⟨B, c • C, hB, hC.smul hc.le, ?_⟩
      rw [Matrix.mul_smul, Matrix.smul_mul, ← hBCB]
  simp only [sntRank, hiff]

/-- Every outer product of nonnegative vectors has nonnegative rank at most `1`. -/
theorem nonnegRank_vecMulVec_le {m n : Type*}
    {u : m → ℝ} {v : n → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    nonnegRank (Matrix.vecMulVec u v) ≤ 1 := by
  refine nonnegRank_le_of_hasNMFactorization
    ⟨Matrix.of fun i (_ : Fin 1) ↦ u i, Matrix.of fun j (_ : Fin 1) ↦ v j,
      fun i _ ↦ hu i, fun j _ ↦ hv j, ?_⟩
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- Every symmetric outer square of a nonnegative vector has SNT-rank at most `1`. -/
theorem sntRank_vecMulVec_self_le {n : Type*}
    {u : n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    sntRank (Matrix.vecMulVec u u) ≤ 1 := by
  refine sntRank_le_of_hasSNTrifactorization
    ⟨Matrix.of fun i (_ : Fin 1) ↦ u i, 1, fun i _ ↦ hu i, isSymmNonneg_one, ?_⟩
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- Submatrix extraction does not increase nonnegative rank. -/
theorem nonnegRank_submatrix_le {m n m' n' : Type*} [Finite n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) (r : m' → m) (c : n' → n) :
    nonnegRank (A.submatrix r c) ≤ nonnegRank A := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_isNMFactorization_nonnegRank hA
  refine nonnegRank_le_of_hasNMFactorization
    ⟨U.submatrix r id, V.submatrix c id,
      isEntrywiseNonneg_submatrix hU r id, isEntrywiseNonneg_submatrix hV c id, ?_⟩
  ext i j
  simp [hUV, Matrix.mul_apply]

/-! ### 3. Matrix rank and rank-comparison bounds -/

/-- For every symmetric entrywise nonnegative matrix `A`, the ordinary rank is bounded above by the
SNT-rank. -/
theorem rank_le_sntRank {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) :
    A.rank ≤ sntRank A := by
  obtain ⟨B, C, _, _, hBCB⟩ := exists_isSNTrifactorization_sntRank hA
  calc
    A.rank = (B * C * Bᵀ).rank := by conv_lhs => rw [hBCB]
    _ ≤ (B * C).rank := Matrix.rank_mul_le_left _ _
    _ ≤ B.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin (sntRank A)) := Matrix.rank_le_card_width _
    _ = sntRank A := Fintype.card_fin _

/-- For every symmetric entrywise nonnegative `n × n` matrix `A`, the SNT-rank is bounded above by
`|n|`. -/
theorem sntRank_le_card {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) :
    sntRank A ≤ Fintype.card n :=
  sntRank_le_of_hasSNTrifactorization (exists_hasSNTrifactorization_card hA)

/-- For every finite symmetric entrywise nonnegative matrix `A`, the nonnegative rank is bounded
above by the SNT-rank. -/
theorem nonnegRank_le_sntRank {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) :
    nonnegRank A ≤ sntRank A := by
  obtain ⟨B, C, hB, hC, hBCB⟩ := exists_isSNTrifactorization_sntRank hA
  exact nonnegRank_le_of_hasNMFactorization ⟨B * C, B, hB.mul hC.2, hB, hBCB⟩

/-- For every square real matrix `A`, the SNT-rank is bounded above in `ℕ∞` by its CP-rank. -/
theorem sntRank_le_cpRank {n : Type*}
    (A : Matrix n n ℝ) :
    (sntRank A : ℕ∞) ≤ cpRank A := by
  refine le_sInf ?_
  rintro x ⟨k, rfl, U, hU, hUU⟩
  have hsnt : sntRank A ≤ k :=
    sntRank_le_of_hasSNTrifactorization ⟨U, 1, hU, isSymmNonneg_one, by simpa using hUU⟩
  exact Nat.cast_le.mpr hsnt

/-! ### 4. Subadditivity, submatrices, and block direct sums -/

/-- The SNT-rank is subadditive on symmetric entrywise nonnegative matrices. -/
theorem sntRank_add_le {n : Type*} [Finite n]
    {A A' : Matrix n n ℝ} (hA : IsSymmNonneg A) (hA' : IsSymmNonneg A') :
    sntRank (A + A') ≤ sntRank A + sntRank A' := by
  obtain ⟨B₁, C₁, hB₁, hC₁, h1⟩ := exists_isSNTrifactorization_sntRank hA
  obtain ⟨B₂, C₂, hB₂, hC₂, h2⟩ := exists_isSNTrifactorization_sntRank hA'
  let e : Fin (sntRank A) ⊕ Fin (sntRank A') ≃ Fin (sntRank A + sntRank A') := finSumFinEquiv
  let B₀ : Matrix n (Fin (sntRank A) ⊕ Fin (sntRank A')) ℝ :=
    Matrix.of fun i ↦ Sum.elim (B₁ i) (B₂ i)
  let C₀ : Matrix (Fin (sntRank A) ⊕ Fin (sntRank A'))
      (Fin (sntRank A) ⊕ Fin (sntRank A')) ℝ := Matrix.fromBlocks C₁ 0 0 C₂
  have hB₀ : B₀.IsEntrywiseNonneg := by
    rintro i (r | r)
    · exact hB₁ i r
    · exact hB₂ i r
  have hC₀ : IsSymmNonneg C₀ := IsSymmNonneg.fromBlocks_diag hC₁ hC₂
  refine sntRank_le_of_hasSNTrifactorization
    ⟨B₀.submatrix id e.symm, C₀.submatrix e.symm e.symm,
      isEntrywiseNonneg_submatrix hB₀ id e.symm, hC₀.submatrix e.symm, ?_⟩
  rw [tri_submatrix_symm]
  ext i j
  simp [B₀, C₀, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap, h1, h2]

/-- Principal submatrix extraction (or any symmetric index pullback) does not increase SNT-rank. -/
theorem sntRank_submatrix_le {n m : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) (e : m → n) :
    sntRank (A.submatrix e e) ≤ sntRank A := by
  obtain ⟨B, C, hB, hC, hBCB⟩ := exists_isSNTrifactorization_sntRank hA
  refine sntRank_le_of_hasSNTrifactorization
    ⟨B.submatrix e id, C, isEntrywiseNonneg_submatrix hB e id, hC, ?_⟩
  ext i j
  simp [hBCB, Matrix.mul_apply]

/-- The SNT-rank is additive under block-diagonal direct sums of symmetric entrywise nonnegative
matrices. -/
theorem sntRank_fromBlocks_eq {m p : Type*} [Finite m] [Finite p]
    {A' : Matrix m m ℝ} {A'' : Matrix p p ℝ}
    (hA' : IsSymmNonneg A') (hA'' : IsSymmNonneg A'') :
    sntRank (Matrix.fromBlocks A' 0 0 A'') = sntRank A' + sntRank A'' := by
  apply le_antisymm
  · obtain ⟨B₁, C₁, hB₁, hC₁, h1⟩ := exists_isSNTrifactorization_sntRank hA'
    obtain ⟨B₂, C₂, hB₂, hC₂, h2⟩ := exists_isSNTrifactorization_sntRank hA''
    let e : Fin (sntRank A') ⊕ Fin (sntRank A'') ≃ Fin (sntRank A' + sntRank A'') :=
      finSumFinEquiv
    refine sntRank_le_of_hasSNTrifactorization
      ⟨(Matrix.fromBlocks B₁ 0 0 B₂).submatrix id e.symm,
        (Matrix.fromBlocks C₁ 0 0 C₂).submatrix e.symm e.symm,
        isEntrywiseNonneg_submatrix
          (isEntrywiseNonneg_fromBlocks hB₁ isEntrywiseNonneg_zero isEntrywiseNonneg_zero hB₂)
          id e.symm,
        (IsSymmNonneg.fromBlocks_diag hC₁ hC₂).submatrix e.symm, ?_⟩
    rw [tri_submatrix_symm, fromBlocks_transpose, transpose_zero, transpose_zero,
      fromBlocks_multiply, fromBlocks_multiply]
    simp [h1, h2]
  · classical
    let M : Matrix (m ⊕ p) (m ⊕ p) ℝ := Matrix.fromBlocks A' 0 0 A''
    have hM : IsSymmNonneg M := IsSymmNonneg.fromBlocks_diag hA' hA''
    obtain ⟨B, C, hB, hC, hBCB⟩ := exists_isSNTrifactorization_sntRank hM
    let k := sntRank M
    let B₁ : Matrix m (Fin k) ℝ := Matrix.of fun i r ↦ B (Sum.inl i) r
    let B₂ : Matrix p (Fin k) ℝ := Matrix.of fun j r ↦ B (Sum.inr j) r
    let S₁ : Finset (Fin k) := Finset.univ.filter fun r ↦ ∃ i : m, 0 < B₁ i r
    let S₂ : Finset (Fin k) := Finset.univ.filter fun r ↦ ∃ j : p, 0 < B₂ j r
    have hoff : ∀ (i : m) (j : p) (r s : Fin k), B₁ i r * C r s * B₂ j s = 0 := by
      intro i j r s
      by_cases hBs : B₂ j s = 0
      · simp [hBs]
      · have hzero : (B * C * Bᵀ) (Sum.inl i) (Sum.inr j) = 0 := by
          rw [← hBCB]; simp [M]
        rw [Matrix.mul_apply] at hzero
        have h1 := Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦
          mul_nonneg ((hB.mul hC.2) _ _) (hB _ _)) |>.mp hzero s (Finset.mem_univ s)
        simp only [Matrix.mul_apply] at h1
        have h2 := (mul_eq_zero.mp h1).resolve_right hBs
        have h3 := Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦
          mul_nonneg (hB _ _) (hC.2 _ _)) |>.mp h2 r (Finset.mem_univ r)
        simp [B₁, h3]
    let T₁ := S₁ \ S₂
    let T₂ := S₂ \ S₁
    let e₁ : T₁ ≃ Fin (Fintype.card T₁) := Fintype.equivFin T₁
    let e₂ : T₂ ≃ Fin (Fintype.card T₂) := Fintype.equivFin T₂
    have hB₁_zero : ∀ y ∉ S₁, ∀ i, B (Sum.inl i) y = 0 := fun y hyS₁ i ↦ by
      have hle : ¬ 0 < B (Sum.inl i) y := fun hlt ↦
        hyS₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨i, hlt⟩⟩)
      exact le_antisymm (not_lt.mp hle) (hB _ _)
    have hB₂_zero : ∀ y ∉ S₂, ∀ j, B (Sum.inr j) y = 0 := fun y hyS₂ j ↦ by
      have hle : ¬ 0 < B (Sum.inr j) y := fun hlt ↦
        hyS₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨j, hlt⟩⟩)
      exact le_antisymm (not_lt.mp hle) (hB _ _)
    have hA'_le : sntRank A' ≤ Fintype.card T₁ := by
      refine sntRank_le_of_hasSNTrifactorization
        ⟨B₁.submatrix id (fun t : Fin (Fintype.card T₁) ↦ (e₁.symm t).1),
          C.submatrix (fun t : Fin (Fintype.card T₁) ↦ (e₁.symm t).1)
            (fun t : Fin (Fintype.card T₁) ↦ (e₁.symm t).1),
          fun i t ↦ hB _ _,
          ⟨Matrix.ext fun t₁ t₂ ↦ hC.1.apply _ _, fun t₁ t₂ ↦ hC.2 _ _⟩, ?_⟩
      ext i i'
      have hMii : A' i i' = (B * C * Bᵀ) (Sum.inl i) (Sum.inl i') := by
        rw [← hBCB]; simp [M]
      rw [hMii]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      rw [e₁.symm.sum_comp fun x : T₁ ↦
        (∑ y, B₁ i (e₁.symm y).1 * C (e₁.symm y).1 x.1) * B₁ i' x.1]
      rw [Finset.sum_coe_sort T₁ fun x ↦
        (∑ y, B₁ i (e₁.symm y).1 * C (e₁.symm y).1 x) * B₁ i' x]
      simp only [B₁, Matrix.of_apply, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.subset_univ T₁)]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [e₁.symm.sum_comp fun y : T₁ ↦ B (Sum.inl i) y.1 * C y.1 x * B (Sum.inl i') x]
        rw [Finset.sum_coe_sort T₁ fun y ↦ B (Sum.inl i) y * C y x * B (Sum.inl i') x,
          ← Finset.sum_subset (Finset.subset_univ T₁)]
        intro y _ hyT₁
        by_cases hyS₁ : y ∈ S₁
        · have hyS₂ : y ∈ S₂ := by
            by_contra hnot
            exact hyT₁ (Finset.mem_sdiff.mpr ⟨hyS₁, hnot⟩)
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hyS₂).2
          obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
          have h0 := hoff i₀ j x y
          have hCxy : C y x = 0 := by
            rw [hC.1.apply]
            rcases mul_eq_zero.mp h0 with h0' | h0'
            · rcases mul_eq_zero.mp h0' with h0'' | h0''
              · exact absurd h0'' hi₀.ne'
              · exact h0''
            · exact absurd h0' hj.ne'
          simp [hCxy]
        · simp [hB₁_zero y hyS₁ i]
      · intro x _ hxT₁
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hxS₁ : x ∈ S₁
        · have hxS₂ : x ∈ S₂ := by
            by_contra hnot
            exact hxT₁ (Finset.mem_sdiff.mpr ⟨hxS₁, hnot⟩)
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hxS₂).2
          by_cases hyS₁ : y ∈ S₁
          · obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hyS₁).2
            have h0 := hoff i₀ j y x
            have hCyx : C y x = 0 := by
              rcases mul_eq_zero.mp h0 with h0' | h0'
              · rcases mul_eq_zero.mp h0' with h0'' | h0''
                · exact absurd h0'' hi₀.ne'
                · exact h0''
              · exact absurd h0' hj.ne'
            simp [hCyx]
          · simp [hB₁_zero y hyS₁ i]
        · simp [hB₁_zero x hxS₁ i']
    have hA''_le : sntRank A'' ≤ Fintype.card T₂ := by
      refine sntRank_le_of_hasSNTrifactorization
        ⟨B₂.submatrix id (fun t : Fin (Fintype.card T₂) ↦ (e₂.symm t).1),
          C.submatrix (fun t : Fin (Fintype.card T₂) ↦ (e₂.symm t).1)
            (fun t : Fin (Fintype.card T₂) ↦ (e₂.symm t).1),
          fun j t ↦ hB _ _,
          ⟨Matrix.ext fun t₁ t₂ ↦ hC.1.apply _ _, fun t₁ t₂ ↦ hC.2 _ _⟩, ?_⟩
      ext j j'
      have hMjj : A'' j j' = (B * C * Bᵀ) (Sum.inr j) (Sum.inr j') := by
        rw [← hBCB]; simp [M]
      rw [hMjj]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      rw [e₂.symm.sum_comp fun x : T₂ ↦
        (∑ y, B₂ j (e₂.symm y).1 * C (e₂.symm y).1 x.1) * B₂ j' x.1]
      rw [Finset.sum_coe_sort T₂ fun x ↦
        (∑ y, B₂ j (e₂.symm y).1 * C (e₂.symm y).1 x) * B₂ j' x]
      simp only [B₂, Matrix.of_apply, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.subset_univ T₂)]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [e₂.symm.sum_comp fun y : T₂ ↦ B (Sum.inr j) y.1 * C y.1 x * B (Sum.inr j') x]
        rw [Finset.sum_coe_sort T₂ fun y ↦ B (Sum.inr j) y * C y x * B (Sum.inr j') x,
          ← Finset.sum_subset (Finset.subset_univ T₂)]
        intro y _ hyT₂
        by_cases hyS₂ : y ∈ S₂
        · have hyS₁ : y ∈ S₁ := by
            by_contra hnot
            exact hyT₂ (Finset.mem_sdiff.mpr ⟨hyS₂, hnot⟩)
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hyS₁).2
          obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
          have h0 := hoff i j₀ y x
          have hCyx : C y x = 0 := by
            rcases mul_eq_zero.mp h0 with h0' | h0'
            · rcases mul_eq_zero.mp h0' with h0'' | h0''
              · exact absurd h0'' hi.ne'
              · exact h0''
            · exact absurd h0' hj₀.ne'
          simp [hCyx]
        · simp [hB₂_zero y hyS₂ j]
      · intro x _ hxT₂
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hxS₂ : x ∈ S₂
        · have hxS₁ : x ∈ S₁ := by
            by_contra hnot
            exact hxT₂ (Finset.mem_sdiff.mpr ⟨hxS₂, hnot⟩)
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hxS₁).2
          by_cases hyS₂ : y ∈ S₂
          · obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hyS₂).2
            have h0 := hoff i j₀ x y
            have hCyx : C y x = 0 := by
              rw [hC.1.apply]
              rcases mul_eq_zero.mp h0 with h0' | h0'
              · rcases mul_eq_zero.mp h0' with h0'' | h0''
                · exact absurd h0'' hi.ne'
                · exact h0''
              · exact absurd h0' hj₀.ne'
            simp [hCyx]
          · simp [hB₂_zero y hyS₂ j]
        · simp [hB₂_zero x hxS₂ j']
    have hdisj : Disjoint T₁ T₂ := disjoint_sdiff_sdiff
    have hcard : Fintype.card T₁ + Fintype.card T₂ ≤ sntRank M := by
      simp only [Fintype.card_coe]
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    change sntRank A' + sntRank A'' ≤ sntRank M
    omega

/-! ### 5. Permutation and positive diagonal congruence invariance -/

/-- Reindexing rows and columns simultaneously by an equivalence preserves `sntRank`. -/
theorem sntRank_reindex {n n' : Type*} (e : n ≃ n') (A : Matrix n n ℝ) :
    sntRank (Matrix.reindex e e A) = sntRank A := by
  have hiff : ∀ k, HasSNTrifactorization (Matrix.reindex e e A) k ↔ HasSNTrifactorization A k := by
    intro k
    refine ⟨fun ⟨B, C, hB, hC, hBCB⟩ ↦ ?_, fun ⟨B, C, hB, hC, hBCB⟩ ↦ ?_⟩
    · refine ⟨Matrix.reindex e.symm (Equiv.refl _) B, C, isEntrywiseNonneg_reindex hB _ _, hC, ?_⟩
      ext i j
      have h := congr_fun (congr_fun hBCB (e i)) (e j)
      simpa [Matrix.mul_apply] using h
    · refine ⟨Matrix.reindex e (Equiv.refl _) B, C, isEntrywiseNonneg_reindex hB _ _, hC, ?_⟩
      ext i j
      simp [hBCB, Matrix.mul_apply]
  simp only [sntRank, hiff]

/-- SNT-rank is invariant under permutation congruence `P * A * Pᵀ`. -/
theorem sntRank_conj_perm {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (A : Matrix n n ℝ) :
    sntRank (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ) = sntRank A := by
  have hre : σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ = Matrix.reindex σ⁻¹ σ⁻¹ A := by
    ext i j
    simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Matrix.transpose_apply, Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Matrix.reindex_apply]
    rfl
  rw [hre, sntRank_reindex]

/-- SNT-rank is invariant under congruence `D * A * Dᵀ` by a diagonal matrix `D` with strictly
positive diagonal entries. -/
theorem sntRank_conj_diagonal_pos {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 < d i) (A : Matrix n n ℝ) :
    sntRank (Matrix.diagonal d * A * (Matrix.diagonal d)ᵀ) = sntRank A := by
  have hiff : ∀ k, HasSNTrifactorization (Matrix.diagonal d * A * (Matrix.diagonal d)ᵀ) k ↔
      HasSNTrifactorization A k := by
    intro k
    refine ⟨fun ⟨B, C, hB, hC, hBCB⟩ ↦ ?_, fun ⟨B, C, hB, hC, hBCB⟩ ↦ ?_⟩
    · refine ⟨Matrix.diagonal (fun i ↦ (d i)⁻¹) * B, C, ?_, hC, ?_⟩
      · exact (IsEntrywiseNonneg.diagonal fun i ↦ inv_nonneg.mpr (hd i).le).mul hB
      · have hdiag : Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d = 1 := by
          ext i j
          by_cases h : i = j
          · subst h; simp [(hd i).ne']
          · simp [h]
        calc
          A = 1 * A * 1ᵀ := by simp
          _ = (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * A *
                (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d)ᵀ := by rw [hdiag]
          _ = Matrix.diagonal (fun i ↦ (d i)⁻¹) *
                (Matrix.diagonal d * A * (Matrix.diagonal d)ᵀ) *
                (Matrix.diagonal (fun i ↦ (d i)⁻¹))ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i ↦ (d i)⁻¹) * (B * C * Bᵀ) *
                (Matrix.diagonal (fun i ↦ (d i)⁻¹))ᵀ := by rw [hBCB]
          _ = (Matrix.diagonal (fun i ↦ (d i)⁻¹) * B) * C *
                (Matrix.diagonal (fun i ↦ (d i)⁻¹) * B)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    · refine ⟨Matrix.diagonal d * B, C, (IsEntrywiseNonneg.diagonal fun i ↦ (hd i).le).mul hB,
        hC, ?_⟩
      rw [hBCB]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [sntRank, hiff]

end Papers.arxiv_2607_27037
