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

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2607_27037.SmallRank

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# SNT-Rank and Nonnegative Rank under Kronecker and Hadamard Products

This module formalizes the Kronecker and Hadamard product theorems from Sections 1 and 3 of Bharat
Pratap Chauhan and Projesh Nath Choudhury, *SNT-Rank: Kronecker Products and Euclidean Distance
Matrices* (`arXiv:2607.27037`).

## Main declarations

* `Papers.arxiv_2607_27037.sntRank_kronecker_le`,
  `Papers.arxiv_2607_27037.rank_mul_rank_le_sntRank_kronecker`,
  `Papers.arxiv_2607_27037.sntRank_kronecker_bounds`,
  `Papers.arxiv_2607_27037.sntRank_kronecker_eq_of_card_le_three`:
  Theorem 1.2.
* `Papers.arxiv_2607_27037.sntRank_kronecker_eq_of_sntRank_eq_rank`:
  Remark 3.2.
* `Papers.arxiv_2607_27037.sntRank_kronecker_eq_of_rank_eq_one`,
  `Papers.arxiv_2607_27037.sntRank_kronecker_eq_max_of_rank_eq_one`,
  `Papers.arxiv_2607_27037.remark_3_5_counterexample`:
  Theorem 3.4 and Remark 3.5.
* `Papers.arxiv_2607_27037.sntRank_hadamard_le`:
  Proposition 3.6.
* `Papers.arxiv_2607_27037.nonnegRank_kronecker_le`,
  `Papers.arxiv_2607_27037.nonnegRank_kronecker_eq_of_rank_eq_one`:
  Theorem 1.3.
* `Papers.arxiv_2607_27037.nonnegRank_eq_rank_of_card_le_three`:
  Lemma 3.8.
* `Papers.arxiv_2607_27037.nonnegRank_kronecker_eq_of_card_le_three`,
  `Papers.arxiv_2607_27037.nonnegRank_rank_le_nonnegRank_self_kronecker_of_card_le_three`:
  Theorem 1.4 and the partial resolution of the Vandaele–Gillis–Glineur–Tuyttens conjecture.

## Source correspondence

Corresponds to `SNT-rank-v4.tex` (`arXiv:2607.27037`), Sections 1 and 3:
* Theorem 1.2: `rank_mul_rank_le_sntRank_kronecker`, `sntRank_kronecker_le`,
  `sntRank_kronecker_bounds`, `sntRank_kronecker_eq_of_card_le_three`.
* Remark 3.2: `sntRank_kronecker_eq_of_sntRank_eq_rank`.
* Theorem 3.4: `sntRank_kronecker_eq_of_rank_eq_one`.
* Remark 3.5 (lines 905–912): `sntRank_kronecker_eq_max_of_rank_eq_one`,
  `remark_3_5_counterexample` (see `README.md#formalization-notes`).
* Proposition 3.6: `sntRank_hadamard_le`.
* Theorem 1.3: `nonnegRank_kronecker_eq_of_rank_eq_one`.
* Lemma 3.8: `nonnegRank_eq_rank_of_card_le_three`.
* Theorem 1.4: `nonnegRank_kronecker_eq_of_card_le_three`,
  `nonnegRank_rank_le_nonnegRank_self_kronecker_of_card_le_three`.
-/

@[expose] public section

namespace Papers.arxiv_2607_27037

open Matrix
open scoped Kronecker

/-! ### 1. Kronecker and Hadamard closure and symmetry lemmas -/

/-- Kronecker product preserves entrywise nonnegativity. -/
theorem isEntrywiseNonneg_kronecker {l m n p : Type*}
    {A : Matrix l m ℝ} {B : Matrix n p ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    (A ⊗ₖ B).IsEntrywiseNonneg :=
  fun i j ↦ mul_nonneg (hA i.1 j.1) (hB i.2 j.2)

/-- Kronecker product preserves symmetry and entrywise nonnegativity. -/
theorem IsSymmNonneg.kronecker {m n : Type*}
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : IsSymmNonneg A) (hB : IsSymmNonneg B) :
    IsSymmNonneg (A ⊗ₖ B) := by
  refine ⟨?_, isEntrywiseNonneg_kronecker hA.2 hB.2⟩
  rw [IsSymm, Matrix.transpose_kronecker, hA.1.eq, hB.1.eq]

/-- Hadamard product preserves entrywise nonnegativity. -/
theorem isEntrywiseNonneg_hadamard {m n : Type*}
    {A B : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    (Matrix.hadamard A B).IsEntrywiseNonneg :=
  fun i j ↦ mul_nonneg (hA i j) (hB i j)

/-- Hadamard product preserves symmetry and entrywise nonnegativity. -/
theorem IsSymmNonneg.hadamard {n : Type*}
    {A B : Matrix n n ℝ} (hA : IsSymmNonneg A) (hB : IsSymmNonneg B) :
    IsSymmNonneg (Matrix.hadamard A B) := by
  refine ⟨?_, isEntrywiseNonneg_hadamard hA.2 hB.2⟩
  rw [IsSymm, Matrix.transpose_hadamard, hA.1.eq, hB.1.eq]

/-- Reindexing rows and columns by equivalences preserves nonnegative rank. -/
theorem nonnegRank_reindex {m n m' n' : Type*}
    (em : m ≃ m') (en : n ≃ n') (A : Matrix m n ℝ) :
    nonnegRank (Matrix.reindex em en A) = nonnegRank A := by
  have hiff : ∀ k, HasNMFactorization (Matrix.reindex em en A) k ↔ HasNMFactorization A k := by
    intro k
    refine ⟨fun ⟨U, V, hU, hV, hUV⟩ ↦ ?_, fun ⟨U, V, hU, hV, hUV⟩ ↦ ?_⟩
    · refine ⟨Matrix.reindex em.symm (Equiv.refl _) U,
        Matrix.reindex en.symm (Equiv.refl _) V,
        isEntrywiseNonneg_reindex hU _ _, isEntrywiseNonneg_reindex hV _ _, ?_⟩
      ext i j
      have h := congr_fun (congr_fun hUV (em i)) (en j)
      simpa [Matrix.mul_apply] using h
    · refine ⟨Matrix.reindex em (Equiv.refl _) U,
        Matrix.reindex en (Equiv.refl _) V,
        isEntrywiseNonneg_reindex hU _ _, isEntrywiseNonneg_reindex hV _ _, ?_⟩
      ext i j
      simp [hUV, Matrix.mul_apply]
  simp only [nonnegRank_def, hiff]

/-- Kronecker product commutes up to simultaneous index reindexing, preserving `sntRank`. -/
theorem sntRank_kronecker_comm {n₁ n₂ : Type*}
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) :
    sntRank (A₁ ⊗ₖ A₂) = sntRank (A₂ ⊗ₖ A₁) := by
  have hre : Matrix.reindex (Equiv.prodComm n₁ n₂) (Equiv.prodComm n₁ n₂) (A₁ ⊗ₖ A₂) =
      A₂ ⊗ₖ A₁ := by
    ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩
    simp [Matrix.kroneckerMap_apply, mul_comm]
  rw [← hre, sntRank_reindex]

/-- Kronecker product commutes up to index reindexing, preserving `nonnegRank`. -/
theorem nonnegRank_kronecker_comm {m₁ n₁ m₂ n₂ : Type*}
    (A₁ : Matrix m₁ n₁ ℝ) (A₂ : Matrix m₂ n₂ ℝ) :
    nonnegRank (A₁ ⊗ₖ A₂) = nonnegRank (A₂ ⊗ₖ A₁) := by
  have hre :
      Matrix.reindex (Equiv.prodComm m₁ m₂) (Equiv.prodComm n₁ n₂) (A₁ ⊗ₖ A₂) =
        A₂ ⊗ₖ A₁ := by
    ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩
    simp [Matrix.kroneckerMap_apply, mul_comm]
  rw [← hre, nonnegRank_reindex]

/-! ### 2. Submultiplicativity and Kronecker SNT-rank bounds -/

/-- For `A₁ ∈ 𝒮_{n₁}^+` and `A₂ ∈ 𝒮_{n₂}^+`, `st_+(A₁ ⊗ A₂) ≤ st_+(A₁) st_+(A₂)`. -/
theorem sntRank_kronecker_le {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : IsSymmNonneg A₁) (hA₂ : IsSymmNonneg A₂) :
    sntRank (A₁ ⊗ₖ A₂) ≤ sntRank A₁ * sntRank A₂ := by
  obtain ⟨B₁, C₁, hB₁, hC₁, h1⟩ := exists_isSNTrifactorization_sntRank hA₁
  obtain ⟨B₂, C₂, hB₂, hC₂, h2⟩ := exists_isSNTrifactorization_sntRank hA₂
  let e : Fin (sntRank A₁) × Fin (sntRank A₂) ≃ Fin (sntRank A₁ * sntRank A₂) := finProdFinEquiv
  refine sntRank_le_of_hasSNTrifactorization
    ⟨(B₁ ⊗ₖ B₂).submatrix id e.symm, (C₁ ⊗ₖ C₂).submatrix e.symm e.symm,
      isEntrywiseNonneg_submatrix (isEntrywiseNonneg_kronecker hB₁ hB₂) id e.symm,
      (hC₁.kronecker hC₂).submatrix e.symm, ?_⟩
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hprod : A₁ ⊗ₖ A₂ = (B₁ ⊗ₖ B₂) * (C₁ ⊗ₖ C₂) * (B₁ ⊗ₖ B₂)ᵀ := by
    calc
      A₁ ⊗ₖ A₂ = (B₁ * C₁ * B₁ᵀ) ⊗ₖ (B₂ * C₂ * B₂ᵀ) := by rw [← h1, ← h2]
      _ = ((B₁ * C₁) ⊗ₖ (B₂ * C₂)) * (B₁ᵀ ⊗ₖ B₂ᵀ) :=
        Matrix.mul_kronecker_mul (B₁ * C₁) B₁ᵀ (B₂ * C₂) B₂ᵀ
      _ = (B₁ ⊗ₖ B₂) * (C₁ ⊗ₖ C₂) * (B₁ ⊗ₖ B₂)ᵀ := by
        rw [← Matrix.mul_kronecker_mul B₁ C₁ B₂ C₂, Matrix.transpose_kronecker]
  rw [hprod]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [e.symm.sum_comp fun x ↦
    (∑ y, (B₁ ⊗ₖ B₂) (i₁, i₂) (e.symm y) * (C₁ ⊗ₖ C₂) (e.symm y) x) * (B₁ ⊗ₖ B₂) (j₁, j₂) x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  exact (e.symm.sum_comp fun y ↦ (B₁ ⊗ₖ B₂) (i₁, i₂) y * (C₁ ⊗ₖ C₂) y x).symm

/-- For `A₁ ∈ 𝒮_{n₁}^+` and `A₂ ∈ 𝒮_{n₂}^+`, `rk(A₁) rk(A₂) ≤ st_+(A₁ ⊗ A₂)`. -/
theorem rank_mul_rank_le_sntRank_kronecker {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : IsSymmNonneg A₁) (hA₂ : IsSymmNonneg A₂) :
    A₁.rank * A₂.rank ≤ sntRank (A₁ ⊗ₖ A₂) := by
  calc
    A₁.rank * A₂.rank = (A₁ ⊗ₖ A₂).rank := (Matrix.rank_kronecker A₁ A₂).symm
    _ ≤ sntRank (A₁ ⊗ₖ A₂) := rank_le_sntRank (hA₁.kronecker hA₂)

/-- For `A₁ ∈ 𝒮_{n₁}^+` and `A₂ ∈ 𝒮_{n₂}^+`,
`rk(A₁) rk(A₂) ≤ st_+(A₁ ⊗ A₂) ≤ st_+(A₁) st_+(A₂)`. -/
theorem sntRank_kronecker_bounds {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : IsSymmNonneg A₁) (hA₂ : IsSymmNonneg A₂) :
    A₁.rank * A₂.rank ≤ sntRank (A₁ ⊗ₖ A₂) ∧
      sntRank (A₁ ⊗ₖ A₂) ≤ sntRank A₁ * sntRank A₂ :=
  ⟨rank_mul_rank_le_sntRank_kronecker hA₁ hA₂, sntRank_kronecker_le hA₁ hA₂⟩

/-- If `A₁ ∈ 𝒮_{n₁}^+` and `A₂ ∈ 𝒮_{n₂}^+` with `n₁, n₂ ≤ 3`, then
`st_+(A₁ ⊗ A₂) = st_+(A₁) st_+(A₂)`. -/
theorem sntRank_kronecker_eq_of_card_le_three {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : IsSymmNonneg A₁) (hA₂ : IsSymmNonneg A₂)
    (hn₁ : Fintype.card n₁ ≤ 3) (hn₂ : Fintype.card n₂ ≤ 3) :
    sntRank (A₁ ⊗ₖ A₂) = sntRank A₁ * sntRank A₂ := by
  apply le_antisymm (sntRank_kronecker_le hA₁ hA₂)
  rw [← rank_eq_sntRank_of_card_le_three hA₁ hn₁, ← rank_eq_sntRank_of_card_le_three hA₂ hn₂]
  exact rank_mul_rank_le_sntRank_kronecker hA₁ hA₂

/-! ### 3. Rank-1 multiplicativity, Hadamard submultiplicativity, and zero-matrix repair -/

/-- If `st_+(A₁) = rk(A₁)` and `st_+(A₂) = rk(A₂)`, then `st_+(A₁ ⊗ A₂) = st_+(A₁) st_+(A₂)`. -/
theorem sntRank_kronecker_eq_of_sntRank_eq_rank {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : IsSymmNonneg A₁) (hA₂ : IsSymmNonneg A₂)
    (h1 : sntRank A₁ = A₁.rank) (h2 : sntRank A₂ = A₂.rank) :
    sntRank (A₁ ⊗ₖ A₂) = sntRank A₁ * sntRank A₂ := by
  apply le_antisymm (sntRank_kronecker_le hA₁ hA₂)
  rw [h1, h2]
  exact rank_mul_rank_le_sntRank_kronecker hA₁ hA₂

private lemma sntRank_kronecker_eq_of_rank_eq_one_left {n₁ n₂ : Type*} [Fintype n₁] [Finite n₂]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : IsSymmNonneg A₁) (hA₂ : IsSymmNonneg A₂) (hrk₁ : A₁.rank = 1) :
    sntRank (A₁ ⊗ₖ A₂) = sntRank A₁ * sntRank A₂ := by
  obtain ⟨u, hu, rfl⟩ := exists_vecMulVec_self_of_rank_eq_one hA₁ hrk₁
  have hsnt₁ : sntRank (Matrix.vecMulVec u u) = 1 := sntRank_eq_one_of_rank_eq_one hA₁ hrk₁
  apply le_antisymm (sntRank_kronecker_le hA₁ hA₂)
  rw [hsnt₁, one_mul]
  have hu_ne : ∃ j₀ : n₁, 0 < u j₀ := by
    by_contra hall
    push Not at hall
    have hu0 : u = 0 := funext fun j ↦ le_antisymm (hall j) (hu j)
    simp [hu0] at hrk₁
  obtain ⟨j₀, hj₀⟩ := hu_ne
  have hsub : ((Matrix.vecMulVec u u) ⊗ₖ A₂).submatrix
      (fun i : n₂ ↦ (j₀, i)) (fun i : n₂ ↦ (j₀, i)) = (u j₀ * u j₀) • A₂ := by
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
  calc
    sntRank A₂ = sntRank ((u j₀ * u j₀) • A₂) :=
      (sntRank_smul_of_pos (mul_pos hj₀ hj₀) A₂).symm
    _ = sntRank (((Matrix.vecMulVec u u) ⊗ₖ A₂).submatrix
          (fun i : n₂ ↦ (j₀, i)) (fun i : n₂ ↦ (j₀, i))) := by rw [hsub]
    _ ≤ sntRank ((Matrix.vecMulVec u u) ⊗ₖ A₂) :=
      sntRank_submatrix_le (hA₁.kronecker hA₂) (fun i : n₂ ↦ (j₀, i))

/-- Let `A₁ ∈ 𝒮_{n₁}^+` and `A₂ ∈ 𝒮_{n₂}^+`, where at least one of them has rank `1`. Then
`st_+(A₁ ⊗ A₂) = st_+(A₁) st_+(A₂)`. -/
theorem sntRank_kronecker_eq_of_rank_eq_one {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : IsSymmNonneg A₁) (hA₂ : IsSymmNonneg A₂)
    (hrk : A₁.rank = 1 ∨ A₂.rank = 1) :
    sntRank (A₁ ⊗ₖ A₂) = sntRank A₁ * sntRank A₂ := by
  rcases hrk with hrk₁ | hrk₂
  · exact sntRank_kronecker_eq_of_rank_eq_one_left hA₁ hA₂ hrk₁
  · rw [sntRank_kronecker_comm, sntRank_kronecker_eq_of_rank_eq_one_left hA₂ hA₁ hrk₂, mul_comm]

/-- For nonzero `A₁ ∈ 𝒮_{n₁}^+` and `A₂ ∈ 𝒮_{n₂}^+` with at least one of rank `1`,
`st_+(A₁ ⊗ A₂) = max (st_+(A₁)) (st_+(A₂))`. -/
theorem sntRank_kronecker_eq_max_of_rank_eq_one {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : IsSymmNonneg A₁) (hA₂ : IsSymmNonneg A₂)
    (hA₁_ne : A₁ ≠ 0) (hA₂_ne : A₂ ≠ 0)
    (hrk : A₁.rank = 1 ∨ A₂.rank = 1) :
    sntRank (A₁ ⊗ₖ A₂) = max (sntRank A₁) (sntRank A₂) := by
  have hsnt₁_ne : sntRank A₁ ≠ 0 := fun h0 ↦ hA₁_ne ((sntRank_eq_zero_iff hA₁).mp h0)
  have hsnt₂_ne : sntRank A₂ ≠ 0 := fun h0 ↦ hA₂_ne ((sntRank_eq_zero_iff hA₂).mp h0)
  rw [sntRank_kronecker_eq_of_rank_eq_one hA₁ hA₂ hrk]
  rcases hrk with hrk₁ | hrk₂
  · have hsnt₁ : sntRank A₁ = 1 := sntRank_eq_one_of_rank_eq_one hA₁ hrk₁
    rw [hsnt₁, one_mul]
    omega
  · have hsnt₂ : sntRank A₂ = 1 := sntRank_eq_one_of_rank_eq_one hA₂ hrk₂
    rw [hsnt₂, mul_one]
    omega

/-- Counterexample showing the need for nonzero hypotheses when equating `st_+(A₁ ⊗ A₂)` with
`max (st_+(A₁)) (st_+(A₂))`: for `A₁ = !![1]` and `A₂ = !![0]`, `rk(A₁) = 1`, yet
`st_+(A₁ ⊗ A₂) = 0 ≠ 1 = max (st_+(A₁)) (st_+(A₂))`. -/
theorem remark_3_5_counterexample :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := !![0]
    IsSymmNonneg A₁ ∧ IsSymmNonneg A₂ ∧ (A₁.rank = 1 ∨ A₂.rank = 1) ∧
      sntRank (A₁ ⊗ₖ A₂) ≠ max (sntRank A₁) (sntRank A₂) := by
  intro A₁ A₂
  have hA₁ : IsSymmNonneg A₁ :=
    ⟨by ext i j; fin_cases i; fin_cases j; rfl,
     by intro i j; fin_cases i; fin_cases j; exact zero_le_one⟩
  have hA₂ : IsSymmNonneg A₂ :=
    ⟨by ext i j; fin_cases i; fin_cases j; rfl,
     by intro i j; fin_cases i; fin_cases j; exact le_rfl⟩
  have hrk₁ : A₁.rank = 1 := by
    have hdet : A₁.det ≠ 0 := by simp [A₁]
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hsnt₁ : sntRank A₁ = 1 := sntRank_eq_one_of_rank_eq_one hA₁ hrk₁
  have hA₂0 : A₂ = 0 := by ext i j; fin_cases i; fin_cases j; rfl
  have hprod0 : A₁ ⊗ₖ A₂ = 0 := by rw [hA₂0, Matrix.kronecker_zero]
  refine ⟨hA₁, hA₂, Or.inl hrk₁, ?_⟩
  rw [hprod0, hA₂0, sntRank_zero, hsnt₁]
  simp

/-- SNT-rank is submultiplicative with respect to the Hadamard (Schur) product:
`st_+(A₁ ∘ A₂) ≤ st_+(A₁) st_+(A₂)`. -/
theorem sntRank_hadamard_le {n : Type*} [Finite n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : IsSymmNonneg A₁) (hA₂ : IsSymmNonneg A₂) :
    sntRank (Matrix.hadamard A₁ A₂) ≤ sntRank A₁ * sntRank A₂ := by
  have hsub : Matrix.hadamard A₁ A₂ =
      (A₁ ⊗ₖ A₂).submatrix (fun i : n ↦ (i, i)) (fun i : n ↦ (i, i)) := by
    ext i j
    rfl
  rw [hsub]
  exact (sntRank_submatrix_le (hA₁.kronecker hA₂) _).trans (sntRank_kronecker_le hA₁ hA₂)

/-! ### 4. Nonnegative rank under Kronecker products -/

/-- Nonnegative rank is submultiplicative under Kronecker products:
`rk_+(X₁ ⊗ X₂) ≤ rk_+(X₁) rk_+(X₂)`. -/
theorem nonnegRank_kronecker_le {m₁ n₁ m₂ n₂ : Type*} [Finite n₁] [Finite n₂]
    {X₁ : Matrix m₁ n₁ ℝ} {X₂ : Matrix m₂ n₂ ℝ}
    (hX₁ : X₁.IsEntrywiseNonneg) (hX₂ : X₂.IsEntrywiseNonneg) :
    nonnegRank (X₁ ⊗ₖ X₂) ≤ nonnegRank X₁ * nonnegRank X₂ := by
  obtain ⟨U₁, V₁, hU₁, hV₁, h1⟩ := exists_isNMFactorization_nonnegRank hX₁
  obtain ⟨U₂, V₂, hU₂, hV₂, h2⟩ := exists_isNMFactorization_nonnegRank hX₂
  let e : Fin (nonnegRank X₁) × Fin (nonnegRank X₂) ≃
      Fin (nonnegRank X₁ * nonnegRank X₂) := finProdFinEquiv
  refine nonnegRank_le_of_hasNMFactorization
    ⟨(U₁ ⊗ₖ U₂).submatrix id e.symm, (V₁ ⊗ₖ V₂).submatrix id e.symm,
      isEntrywiseNonneg_submatrix (isEntrywiseNonneg_kronecker hU₁ hU₂) id e.symm,
      isEntrywiseNonneg_submatrix (isEntrywiseNonneg_kronecker hV₁ hV₂) id e.symm, ?_⟩
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hprod : X₁ ⊗ₖ X₂ = (U₁ ⊗ₖ U₂) * (V₁ ⊗ₖ V₂)ᵀ := by
    calc
      X₁ ⊗ₖ X₂ = (U₁ * V₁ᵀ) ⊗ₖ (U₂ * V₂ᵀ) := by rw [← h1, ← h2]
      _ = (U₁ ⊗ₖ U₂) * (V₁ᵀ ⊗ₖ V₂ᵀ) := Matrix.mul_kronecker_mul U₁ V₁ᵀ U₂ V₂ᵀ
      _ = (U₁ ⊗ₖ U₂) * (V₁ ⊗ₖ V₂)ᵀ := by rw [Matrix.transpose_kronecker]
  rw [hprod]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact (e.symm.sum_comp fun x ↦ (U₁ ⊗ₖ U₂) (i₁, i₂) x * (V₁ ⊗ₖ V₂) (j₁, j₂) x).symm

private lemma nonnegRank_kronecker_eq_of_rank_eq_one_left {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [Finite n₂]
    {A₁ : Matrix m₁ n₁ ℝ} {A₂ : Matrix m₂ n₂ ℝ}
    (hA₁ : A₁.IsEntrywiseNonneg) (hA₂ : A₂.IsEntrywiseNonneg) (hrk₁ : A₁.rank = 1) :
    nonnegRank (A₁ ⊗ₖ A₂) = nonnegRank A₁ * nonnegRank A₂ := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_vecMulVec_of_rank_eq_one hA₁ hrk₁
  have hrkplus₁ : nonnegRank (Matrix.vecMulVec u v) = 1 :=
    nonnegRank_eq_one_of_rank_eq_one hA₁ hrk₁
  apply le_antisymm (nonnegRank_kronecker_le hA₁ hA₂)
  rw [hrkplus₁, one_mul]
  have huv_ne : ∃ i₀ j₀, 0 < u i₀ * v j₀ := by
    by_contra hall
    push Not at hall
    have h0 : Matrix.vecMulVec u v = 0 := by
      ext i j
      exact le_antisymm (hall i j) (mul_nonneg (hu i) (hv j))
    simp [h0] at hrk₁
  obtain ⟨i₀, j₀, hij₀⟩ := huv_ne
  have hsub : ((Matrix.vecMulVec u v) ⊗ₖ A₂).submatrix
      (fun i : m₂ ↦ (i₀, i)) (fun j : n₂ ↦ (j₀, j)) = (u i₀ * v j₀) • A₂ := by
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
  calc
    nonnegRank A₂ = nonnegRank ((u i₀ * v j₀) • A₂) :=
      (nonnegRank_smul_of_pos hij₀ A₂).symm
    _ = nonnegRank (((Matrix.vecMulVec u v) ⊗ₖ A₂).submatrix
          (fun i : m₂ ↦ (i₀, i)) (fun j : n₂ ↦ (j₀, j))) := by rw [hsub]
    _ ≤ nonnegRank ((Matrix.vecMulVec u v) ⊗ₖ A₂) :=
      nonnegRank_submatrix_le (isEntrywiseNonneg_kronecker hA₁ hA₂) _ _

/-- Let `A₁ ∈ ℝ_+^{m₁ × n₁}` and `A₂ ∈ ℝ_+^{m₂ × n₂}` such that at least one of them has rank `1`.
Then `rk_+(A₁ ⊗ A₂) = rk_+(A₁) rk_+(A₂)`. -/
theorem nonnegRank_kronecker_eq_of_rank_eq_one {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [Fintype n₂]
    {A₁ : Matrix m₁ n₁ ℝ} {A₂ : Matrix m₂ n₂ ℝ}
    (hA₁ : A₁.IsEntrywiseNonneg) (hA₂ : A₂.IsEntrywiseNonneg)
    (hrk : A₁.rank = 1 ∨ A₂.rank = 1) :
    nonnegRank (A₁ ⊗ₖ A₂) = nonnegRank A₁ * nonnegRank A₂ := by
  rcases hrk with hrk₁ | hrk₂
  · exact nonnegRank_kronecker_eq_of_rank_eq_one_left hA₁ hA₂ hrk₁
  · rw [nonnegRank_kronecker_comm,
      nonnegRank_kronecker_eq_of_rank_eq_one_left hA₂ hA₁ hrk₂, mul_comm]

/-- Lower bound `rk(A) ≤ rk_+(A)` for every entrywise nonnegative matrix `A`. -/
theorem rank_le_nonnegRank {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) :
    A.rank ≤ nonnegRank A := by
  obtain ⟨U, V, _, _, hUV⟩ := exists_isNMFactorization_nonnegRank hA
  calc
    A.rank = (U * Vᵀ).rank := by conv_lhs => rw [hUV]
    _ ≤ U.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin (nonnegRank A)) := Matrix.rank_le_card_width _
    _ = nonnegRank A := Fintype.card_fin _

private lemma nonnegRank_eq_rank_of_card_right_le_three {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) (hn : Fintype.card n ≤ 3) :
    nonnegRank A = A.rank := by
  have h1 : A.rank ≤ nonnegRank A := rank_le_nonnegRank hA
  have h2 : nonnegRank A ≤ 3 :=
    (nonnegRank_le_of_hasNMFactorization (exists_hasNMFactorization_card_right hA)).trans hn
  have hrk3 : A.rank ≤ 3 := h1.trans h2
  interval_cases hrk : A.rank
  · exact (nonnegRank_eq_zero_iff hA).mpr (eq_zero_of_rank_eq_zero hrk)
  · exact nonnegRank_eq_one_of_rank_eq_one hA hrk
  · obtain ⟨B, i₁, i₂, hB, hAB⟩ := exists_nonneg_factorization_fin_two_of_rank_eq_two hA hrk
    have hY : (A.submatrix ![i₁, i₂] id).IsEntrywiseNonneg :=
      isEntrywiseNonneg_submatrix hA _ _
    have hle2 : nonnegRank A ≤ 2 :=
      nonnegRank_le_of_hasNMFactorization ⟨B, (A.submatrix ![i₁, i₂] id)ᵀ, hB, hY.transpose,
        by rw [transpose_transpose]; exact hAB⟩
    omega
  · omega

/-- For any `A ∈ ℝ_+^{m × n}` with `m ≤ 3` or `n ≤ 3`, `rk_+(A) = rk(A)`. -/
theorem nonnegRank_eq_rank_of_card_le_three {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg)
    (hcard : Fintype.card m ≤ 3 ∨ Fintype.card n ≤ 3) :
    nonnegRank A = A.rank := by
  rcases hcard with hm | hn
  · rw [← nonnegRank_transpose, ← Matrix.rank_transpose]
    exact nonnegRank_eq_rank_of_card_right_le_three hA.transpose hm
  · exact nonnegRank_eq_rank_of_card_right_le_three hA hn

/-- Let `A₁ ∈ ℝ_+^{m₁ × n₁}` and `A₂ ∈ ℝ_+^{m₂ × n₂}` with `mᵢ ≤ 3` or `nᵢ ≤ 3` for `i = 1, 2`.
Then `rk_+(A₁ ⊗ A₂) = rk_+(A₁) rk_+(A₂)`. -/
theorem nonnegRank_kronecker_eq_of_card_le_three {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    {A₁ : Matrix m₁ n₁ ℝ} {A₂ : Matrix m₂ n₂ ℝ}
    (hA₁ : A₁.IsEntrywiseNonneg) (hA₂ : A₂.IsEntrywiseNonneg)
    (h1 : Fintype.card m₁ ≤ 3 ∨ Fintype.card n₁ ≤ 3)
    (h2 : Fintype.card m₂ ≤ 3 ∨ Fintype.card n₂ ≤ 3) :
    nonnegRank (A₁ ⊗ₖ A₂) = nonnegRank A₁ * nonnegRank A₂ := by
  apply le_antisymm (nonnegRank_kronecker_le hA₁ hA₂)
  rw [nonnegRank_eq_rank_of_card_le_three hA₁ h1, nonnegRank_eq_rank_of_card_le_three hA₂ h2,
    ← Matrix.rank_kronecker]
  exact rank_le_nonnegRank (isEntrywiseNonneg_kronecker hA₁ hA₂)

/-- For every `A ∈ ℝ_+^{m × n}` with `m ≤ 3` or `n ≤ 3`, `rk_+(A ⊗ A) ≥ rk_+(A) rk(A)`. -/
theorem nonnegRank_rank_le_nonnegRank_self_kronecker_of_card_le_three {m n : Type*}
    [Fintype m] [Fintype n] {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg)
    (hcard : Fintype.card m ≤ 3 ∨ Fintype.card n ≤ 3) :
    nonnegRank A * A.rank ≤ nonnegRank (A ⊗ₖ A) := by
  rw [nonnegRank_kronecker_eq_of_card_le_three hA hA hcard hcard,
    nonnegRank_eq_rank_of_card_le_three hA hcard]

end Papers.arxiv_2607_27037
