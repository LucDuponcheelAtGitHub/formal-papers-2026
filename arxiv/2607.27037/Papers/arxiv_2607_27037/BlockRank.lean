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

public import Papers.arxiv_2607_27037.EuclideanDistanceBounds

import Mathlib.Combinatorics.SetFamily.LYM
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block Direct-Sum Nonnegative Rank and Structural Rank Lower Bounds

This module provides reusable rank and nonnegative-rank structural lemmas used to analyze the
explicit matrix constructions in Sections 2–4 of Bharat Pratap Chauhan and Projesh Nath Choudhury,
*SNT-Rank: Kronecker Products and Euclidean Distance Matrices* (`arXiv:2607.27037`).

## Main declarations

* `Papers.arxiv_2607_27037.rank_le_of_eq_mul_fin`:
  rank upper bound `A.rank ≤ r` from an explicit `m × r` by `r × n` factorization.
* `Papers.arxiv_2607_27037.le_rank_of_det_submatrix_fin_two`,
  `Papers.arxiv_2607_27037.le_rank_of_det_submatrix_fin_three`:
  rank lower bounds `2 ≤ A.rank` and `3 ≤ A.rank` from nonvanishing `2 × 2` and `3 × 3` minors.
* `Papers.arxiv_2607_27037.rank_fromBlocks_diag`:
  additivity of ordinary rank under block-diagonal direct sums.
* `Papers.arxiv_2607_27037.nonnegRank_fromBlocks_diag`:
  additivity of nonnegative rank under block-diagonal direct sums of entrywise nonnegative
  matrices.
* `Papers.arxiv_2607_27037.snt_fin3_row12_support`:
  structural support extraction for `4 × 4` rank-`3` SN-trifactorizations of width `3`.
* `Papers.arxiv_2607_27037.six_le_nonnegRank_edm_of_injective`:
  lower bound `5 ≤ rk_+(A(x_1, ..., x_n))` for every injective parameter vector of length `n ≥ 6`.

## Source correspondence

Supports the explicit matrix constructions in `SNT-rank-v4.tex`
(`arXiv:2607.27037`), Sections 2–4 (Examples 2.6, 2.9, 2.12, 2.16, 2.18, 3.1, 3.3, 3.7, and 4.8).
-/

@[expose] public section

namespace Papers.arxiv_2607_27037

open Matrix

/-! ### 1. Matrix rank helpers for explicit factorizations, minors, and block sums -/

/-- Upper bound `A.rank ≤ r` from an explicit factorization `A = L * R` of inner width `r`. -/
theorem rank_le_of_eq_mul_fin {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {r : ℕ} (L : Matrix m (Fin r) ℝ) (R : Matrix (Fin r) n ℝ)
    (hLR : A = L * R) : A.rank ≤ r := by
  calc
    A.rank = (L * R).rank := by rw [hLR]
    _ ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width L
    _ = r := Fintype.card_fin r

/-- Lower bound `2 ≤ A.rank` from a nonvanishing `2 × 2` submatrix determinant. -/
theorem le_rank_of_det_submatrix_fin_two {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (r : Fin 2 → m) (c : Fin 2 → n)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hdet : (A.submatrix r c).det ≠ 0) : 2 ≤ A.rank :=
  Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨⟨r, hr⟩, ⟨c, hc⟩, hdet⟩

/-- Lower bound `3 ≤ A.rank` from a nonvanishing `3 × 3` submatrix determinant. -/
theorem le_rank_of_det_submatrix_fin_three {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (r : Fin 3 → m) (c : Fin 3 → n)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hdet : (A.submatrix r c).det ≠ 0) : 3 ≤ A.rank :=
  Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨⟨r, hr⟩, ⟨c, hc⟩, hdet⟩

/-- Ordinary matrix rank is additive under block-diagonal direct sums `A ⊕ B`. -/
theorem rank_fromBlocks_diag {m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m m ℝ) (B : Matrix p p ℝ) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  apply le_antisymm
  · obtain ⟨L₁, R₁, h1⟩ := A.exists_eq_mul_fin_rank
    obtain ⟨L₂, R₂, h2⟩ := B.exists_eq_mul_fin_rank
    have hprod : Matrix.fromBlocks A 0 0 B =
        Matrix.fromBlocks L₁ 0 0 L₂ * Matrix.fromBlocks R₁ 0 0 R₂ := by
      rw [fromBlocks_multiply]; simp [h1, h2]
    calc
      (Matrix.fromBlocks A 0 0 B).rank
        = (Matrix.fromBlocks L₁ 0 0 L₂ * Matrix.fromBlocks R₁ 0 0 R₂).rank := by rw [hprod]
      _ ≤ (Matrix.fromBlocks L₁ 0 0 L₂).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin A.rank ⊕ Fin B.rank) := Matrix.rank_le_card_width _
      _ = A.rank + B.rank := by simp
  · obtain ⟨r₁, c₁, hdet₁⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_rfl : A.rank ≤ A.rank)
    obtain ⟨r₂, c₂, hdet₂⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_rfl : B.rank ≤ B.rank)
    let e : Fin (A.rank + B.rank) ≃ Fin A.rank ⊕ Fin B.rank := finSumFinEquiv.symm
    let r : Fin (A.rank + B.rank) → m ⊕ p := Sum.map r₁ r₂ ∘ e
    let c : Fin (A.rank + B.rank) → m ⊕ p := Sum.map c₁ c₂ ∘ e
    have hr : Function.Injective r := (r₁.injective.sumMap r₂.injective).comp e.injective
    have hc : Function.Injective c := (c₁.injective.sumMap c₂.injective).comp e.injective
    refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨⟨r, hr⟩, ⟨c, hc⟩, ?_⟩
    have hsub : (Matrix.fromBlocks A 0 0 B).submatrix r c =
        Matrix.reindex e.symm e.symm
          (Matrix.fromBlocks (A.submatrix r₁ c₁) 0 0 (B.submatrix r₂ c₂)) := by
      ext i j
      rcases hi : e i with a | a <;> rcases hj : e j with b | b <;>
        simp [r, c, hi, hj, Matrix.reindex_apply]
    change ((Matrix.fromBlocks A 0 0 B).submatrix r c).det ≠ 0
    rw [hsub, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hdet₁ hdet₂

/-! ### 2. Structural support extraction for `4 × 4` rank-3 SN-trifactorizations -/

/-- Structural support extraction for `4 × 4` rank-3 matrices `A` with `A 1 1 = 0`, `A 2 2 = 0`,
and `A 1 2 > 0`: in any `4 × 3` SN-trifactorization `A = B * C * Bᵀ`, rows `1` and `2` of `B`
each have a single positive entry in distinct columns `r₁ ≠ r₂`, while `C r₁ r₁ = C r₂ r₂ = 0`
and `C r₁ r₂ > 0`. -/
theorem snt_fin3_row12_support {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hrk : A.rank = 3) (h11 : A 1 1 = 0) (h22 : A 2 2 = 0) (h12 : 0 < A 1 2)
    {B : Matrix (Fin 4) (Fin 3) ℝ} {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.IsEntrywiseNonneg) (hC : IsSymmNonneg C) (hBCB : A = B * C * Bᵀ) :
    ∃ (r₁ r₂ r₃ : Fin 3),
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ (∀ r : Fin 3, r = r₁ ∨ r = r₂ ∨ r = r₃) ∧
      0 < B 1 r₁ ∧ B 1 r₂ = 0 ∧ B 1 r₃ = 0 ∧
      B 2 r₁ = 0 ∧ 0 < B 2 r₂ ∧ B 2 r₃ = 0 ∧
      C r₁ r₁ = 0 ∧ C r₂ r₂ = 0 ∧ 0 < C r₁ r₂ := by
  have hentry : ∀ i j : Fin 4, A i j = ∑ r : Fin 3, ∑ s : Fin 3, B i r * C r s * B j s := by
    intro i j; rw [hBCB]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hCrank : C.rank = 3 := by
    apply le_antisymm ((Matrix.rank_le_card_width C).trans_eq (Fintype.card_fin 3))
    calc
      3 = A.rank := hrk.symm
      _ = (B * C * Bᵀ).rank := by rw [hBCB]
      _ ≤ (B * C).rank := Matrix.rank_mul_le_left (B * C) Bᵀ
      _ ≤ C.rank := Matrix.rank_mul_le_right B C
  have hzero_term : ∀ i j : Fin 4, A i j = 0 → ∀ r s : Fin 3, B i r * C r s * B j s = 0 := by
    intro i j hij r s
    have hsum : ∑ r' : Fin 3, ∑ s' : Fin 3, B i r' * C r' s' * B j s' = 0 := by
      rw [← hentry i j]; exact hij
    have hr := Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦
      Finset.sum_nonneg fun s' _ ↦ mul_nonneg (mul_nonneg (hB _ _) (hC.2 _ _)) (hB _ _))
      |>.mp hsum r (Finset.mem_univ r)
    exact Finset.sum_eq_zero_iff_of_nonneg (fun s' _ ↦
      mul_nonneg (mul_nonneg (hB _ _) (hC.2 _ _)) (hB _ _)) |>.mp hr s (Finset.mem_univ s)
  have hrow1 := hzero_term 1 1 h11
  have hrow2 := hzero_term 2 2 h22
  obtain ⟨r₁, r₂, hr12_pos⟩ : ∃ r₁ r₂ : Fin 3, 0 < B 1 r₁ * C r₁ r₂ * B 2 r₂ := by
    have hsum : 0 < ∑ r : Fin 3, ∑ s : Fin 3, B 1 r * C r s * B 2 s := by
      rw [← hentry 1 2]; exact h12
    obtain ⟨r₁, _, hr₁⟩ := (Finset.sum_pos_iff_of_nonneg fun r _ ↦
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (mul_nonneg (hB _ _) (hC.2 _ _)) (hB _ _)).mp hsum
    obtain ⟨r₂, _, hr₂⟩ := (Finset.sum_pos_iff_of_nonneg fun s _ ↦
      mul_nonneg (mul_nonneg (hB _ _) (hC.2 _ _)) (hB _ _)).mp hr₁
    exact ⟨r₁, r₂, hr₂⟩
  have hB1r1 : 0 < B 1 r₁ :=
    lt_of_le_of_ne (hB 1 r₁) (left_ne_zero_of_mul (left_ne_zero_of_mul hr12_pos.ne')).symm
  have hCr1r2 : 0 < C r₁ r₂ :=
    lt_of_le_of_ne (hC.2 r₁ r₂) (right_ne_zero_of_mul (left_ne_zero_of_mul hr12_pos.ne')).symm
  have hB2r2 : 0 < B 2 r₂ :=
    lt_of_le_of_ne (hB 2 r₂) (right_ne_zero_of_mul hr12_pos.ne').symm
  have hCr1r1 : C r₁ r₁ = 0 :=
    ((mul_eq_zero.mp (mul_eq_zero.mp (hrow1 r₁ r₁) |>.resolve_right hB1r1.ne')).resolve_left
      hB1r1.ne')
  have hCr2r2 : C r₂ r₂ = 0 :=
    ((mul_eq_zero.mp (mul_eq_zero.mp (hrow2 r₂ r₂) |>.resolve_right hB2r2.ne')).resolve_left
      hB2r2.ne')
  have hr12 : r₁ ≠ r₂ := fun h ↦ by subst h; exact hCr1r2.ne' hCr1r1
  have hB1r2 : B 1 r₂ = 0 :=
    (mul_eq_zero.mp (hrow1 r₁ r₂)).resolve_left (mul_ne_zero hB1r1.ne' hCr1r2.ne')
  have hB2r1 : B 2 r₁ = 0 :=
    ((mul_eq_zero.mp (mul_eq_zero.mp (hrow2 r₁ r₂) |>.resolve_right hB2r2.ne')).resolve_right
      hCr1r2.ne')
  obtain ⟨r₃, hr13, hr23, huniv⟩ :
      ∃ r₃ : Fin 3, r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ ∀ r : Fin 3, r = r₁ ∨ r = r₂ ∨ r = r₃ := by
    fin_cases r₁ <;> fin_cases r₂ <;> first
      | exact absurd rfl hr12
      | exact ⟨2, by decide, by decide, fun r ↦ by fin_cases r <;> decide⟩
      | exact ⟨1, by decide, by decide, fun r ↦ by fin_cases r <;> decide⟩
      | exact ⟨0, by decide, by decide, fun r ↦ by fin_cases r <;> decide⟩
  have hrank_le2_of_cross : ∀ p : Fin 3, (∀ r c : Fin 3, r ≠ p → c ≠ p → C r c = 0) →
      C.rank ≤ 2 := by
    intro p hzero
    let L : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun r k ↦ if k = 0 then C r p else if r = p then 1 else 0
    let R : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun k c ↦ if k = 0 then (if c = p then 1 else 0) else if c = p then 0 else C p c
    refine rank_le_of_eq_mul_fin L R ?_
    ext r c
    simp only [L, R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    by_cases hcp : c = p
    · subst hcp; simp
    · by_cases hrp : r = p
      · subst hrp; simp [hcp]
      · simp [hcp, hrp, hzero r c hrp hcp]
  have hB_row_single : ∀ (i : Fin 4) (r₀ r₁ r₂ : Fin 3),
      r₀ ≠ r₁ → r₀ ≠ r₂ → r₁ ≠ r₂ → (∀ r, r = r₀ ∨ r = r₁ ∨ r = r₂) →
      (∀ r s, B i r * C r s * B i s = 0) → 0 < B i r₀ → B i r₁ = 0 → C r₀ r₀ = 0 → B i r₂ = 0 := by
    intro i r₀ r₁ r₂ hr01 hr02 hr12_ huniv_ hrow hi0 hBir1 hCr0r0
    by_contra hne
    have hpos : 0 < B i r₂ := lt_of_le_of_ne (hB i r₂) (Ne.symm hne)
    have hCr0r2 : C r₀ r₂ = 0 :=
      ((mul_eq_zero.mp (mul_eq_zero.mp (hrow r₀ r₂) |>.resolve_right hpos.ne')).resolve_left
        hi0.ne')
    have hCr2r2_ : C r₂ r₂ = 0 :=
      ((mul_eq_zero.mp (mul_eq_zero.mp (hrow r₂ r₂) |>.resolve_right hpos.ne')).resolve_left
        hpos.ne')
    have hCr2r0 : C r₂ r₀ = 0 := by rw [hC.1.apply, hCr0r2]
    have hle2 := hrank_le2_of_cross r₁ fun r c hrp hcp ↦ by
      rcases huniv_ r with rfl | rfl | rfl <;> rcases huniv_ c with rfl | rfl | rfl <;>
        first | exact absurd rfl hrp | exact absurd rfl hcp | assumption
    omega
  have hB1r3 : B 1 r₃ = 0 :=
    hB_row_single 1 r₁ r₂ r₃ hr12 hr13 hr23 huniv hrow1 hB1r1 hB1r2 hCr1r1
  have hB2r3 : B 2 r₃ = 0 :=
    hB_row_single 2 r₂ r₁ r₃ hr12.symm hr23 hr13
      (fun r ↦ by rcases huniv r with h | h | h <;> simp [h]) hrow2 hB2r2 hB2r1 hCr2r2
  exact ⟨r₁, r₂, r₃, hr12, hr13, hr23, huniv, hB1r1, hB1r2, hB1r3, hB2r1, hB2r2, hB2r3,
    hCr1r1, hCr2r2, hCr1r2⟩

/-! ### 3. Block direct-sum additivity of nonnegative rank -/

private lemma nonnegRank_block_le {q r : Type*} {k : ℕ}
    {U : Matrix r (Fin k) ℝ} {V : Matrix r (Fin k) ℝ}
    (hU : U.IsEntrywiseNonneg) (hV : V.IsEntrywiseNonneg)
    (emb : q → r) (X : Matrix q q ℝ) (I : Finset (Fin k))
    (hXeq : ∀ x y, X x y = (U * Vᵀ) (emb x) (emb y))
    (hzeroI : ∀ idx ∉ I, (∀ x, U (emb x) idx = 0) ∨ (∀ x, V (emb x) idx = 0)) :
    nonnegRank X ≤ Fintype.card I := by
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine nonnegRank_le_of_hasNMFactorization
    ⟨U.submatrix emb (fun t : Fin (Fintype.card I) ↦ (eI.symm t).1),
      V.submatrix emb (fun t : Fin (Fintype.card I) ↦ (eI.symm t).1),
      fun x t ↦ hU _ _, fun x t ↦ hV _ _, ?_⟩
  ext x y
  rw [hXeq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [eI.symm.sum_comp fun idx : I ↦ U (emb x) idx.1 * V (emb y) idx.1,
    Finset.sum_coe_sort I fun idx ↦ U (emb x) idx * V (emb y) idx,
    ← Finset.sum_subset (Finset.subset_univ I)]
  intro idx _ hrI
  rcases hzeroI idx hrI with hU0 | hV0
  · simp [hU0 x]
  · simp [hV0 y]

/-- Nonnegative rank is additive under block diagonal direct sums `A ⊕ B`. -/
theorem nonnegRank_fromBlocks_diag {m p : Type*} [Finite m] [Finite p]
    {A : Matrix m m ℝ} {B : Matrix p p ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    nonnegRank (Matrix.fromBlocks A 0 0 B) = nonnegRank A + nonnegRank B := by
  cases nonempty_fintype m
  cases nonempty_fintype p
  apply le_antisymm
  · obtain ⟨U₁, V₁, hU₁, hV₁, h1⟩ := exists_isNMFactorization_nonnegRank hA
    obtain ⟨U₂, V₂, hU₂, hV₂, h2⟩ := exists_isNMFactorization_nonnegRank hB
    let e : Fin (nonnegRank A) ⊕ Fin (nonnegRank B) ≃ Fin (nonnegRank A + nonnegRank B) :=
      finSumFinEquiv
    refine nonnegRank_le_of_hasNMFactorization
      ⟨(Matrix.fromBlocks U₁ 0 0 U₂).submatrix id e.symm,
        (Matrix.fromBlocks V₁ 0 0 V₂).submatrix id e.symm,
        isEntrywiseNonneg_submatrix
          (isEntrywiseNonneg_fromBlocks hU₁ isEntrywiseNonneg_zero isEntrywiseNonneg_zero hU₂)
          id e.symm,
        isEntrywiseNonneg_submatrix
          (isEntrywiseNonneg_fromBlocks hV₁ isEntrywiseNonneg_zero isEntrywiseNonneg_zero hV₂)
          id e.symm, ?_⟩
    have hprod : Matrix.fromBlocks A 0 0 B =
        Matrix.fromBlocks U₁ 0 0 U₂ * (Matrix.fromBlocks V₁ 0 0 V₂)ᵀ := by
      rw [fromBlocks_transpose, transpose_zero, transpose_zero, fromBlocks_multiply]; simp [h1, h2]
    rw [hprod]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact (e.symm.sum_comp fun r ↦
      (Matrix.fromBlocks U₁ 0 0 U₂) i r * (Matrix.fromBlocks V₁ 0 0 V₂) j r).symm
  · classical
    let M : Matrix (m ⊕ p) (m ⊕ p) ℝ := Matrix.fromBlocks A 0 0 B
    have hM : M.IsEntrywiseNonneg :=
      isEntrywiseNonneg_fromBlocks hA isEntrywiseNonneg_zero isEntrywiseNonneg_zero hB
    obtain ⟨U, V, hU, hV, hUV⟩ := exists_isNMFactorization_nonnegRank hM
    let k := nonnegRank M
    let I₁ : Finset (Fin k) := Finset.univ.filter fun r ↦
      (∃ i : m, 0 < U (Sum.inl i) r) ∧ (∃ i : m, 0 < V (Sum.inl i) r)
    let I₂ : Finset (Fin k) := Finset.univ.filter fun r ↦
      (∃ j : p, 0 < U (Sum.inr j) r) ∧ (∃ j : p, 0 < V (Sum.inr j) r)
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨⟨i, hi⟩, _⟩ := (Finset.mem_filter.mp hr1).2
      obtain ⟨_, ⟨j, hj⟩⟩ := (Finset.mem_filter.mp hr2).2
      have hzero : (U * Vᵀ) (Sum.inl i) (Sum.inr j) = 0 := by rw [← hUV]; rfl
      rw [Matrix.mul_apply] at hzero
      have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦
        mul_nonneg (hU _ _) (hV _ _)) |>.mp hzero r (Finset.mem_univ r)
      exact (mul_pos hi hj).ne' hterm
    have hA_le : nonnegRank A ≤ Fintype.card I₁ :=
      nonnegRank_block_le hU hV Sum.inl A I₁ (fun i i' ↦ by rw [← hUV]; rfl) fun r hrI₁ ↦ by
        simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_exists,
          not_lt] at hrI₁
        rcases hrI₁ with h | h
        · exact Or.inl fun i ↦ le_antisymm (h i) (hU (Sum.inl i) r)
        · exact Or.inr fun i ↦ le_antisymm (h i) (hV (Sum.inl i) r)
    have hB_le : nonnegRank B ≤ Fintype.card I₂ :=
      nonnegRank_block_le hU hV Sum.inr B I₂ (fun j j' ↦ by rw [← hUV]; rfl) fun r hrI₂ ↦ by
        simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_exists,
          not_lt] at hrI₂
        rcases hrI₂ with h | h
        · exact Or.inl fun j ↦ le_antisymm (h j) (hU (Sum.inr j) r)
        · exact Or.inr fun j ↦ le_antisymm (h j) (hV (Sum.inr j) r)
    have hcard : Fintype.card I₁ + Fintype.card I₂ ≤ nonnegRank M := by
      simp only [Fintype.card_coe]
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    change nonnegRank A + nonnegRank B ≤ nonnegRank M
    omega

/-! ### 4. Lower bound `5 ≤ rk_+(A(x_1, ..., x_n))` for `n ≥ 6` distinct nodes -/

private lemma mobius_four_ineq_false {pb pd : ℝ}
    (h1 : 1 < pb ^ 2) (h2 : (pb - 1) ^ 2 < pb ^ 2)
    (h3 : pd ^ 2 < 1) (h6 : (pd - pb) ^ 2 < (1 - pb) ^ 2) : False := by
  have hpb_gt : 1 < pb := by nlinarith only [h1, h2]
  have hpd_lt : pd < 1 := by nlinarith only [h3]
  have h6' : (pd - 1) * (pd + 1 - 2 * pb) < 0 := by nlinarith only [h6]
  have hfac1 : pd - 1 < 0 := by linarith only [hpd_lt]
  have hfac2 : 0 < pd + 1 - 2 * pb := by nlinarith only [h6', hfac1]
  nlinarith only [h3, hpb_gt, hfac2]

private lemma edm_four_cross_ineq_false {xe xa xb xc xd : ℝ}
    (hxa : xa ≠ xe) (hxc : xc ≠ xe) (hcx : xc ≠ xa)
    (hE1 : (xa - xb) ^ 2 * (xc - xe) ^ 2 < (xa - xe) ^ 2 * (xc - xb) ^ 2)
    (hE2 : (xe - xb) ^ 2 * (xc - xa) ^ 2 < (xe - xa) ^ 2 * (xc - xb) ^ 2)
    (hE3 : (xa - xe) ^ 2 * (xc - xd) ^ 2 < (xa - xd) ^ 2 * (xc - xe) ^ 2)
    (hE6 : (xe - xa) ^ 2 * (xd - xb) ^ 2 < (xe - xb) ^ 2 * (xd - xa) ^ 2) : False := by
  have hxb : xb ≠ xa := fun h ↦ by
    subst h; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at hE1
    linarith [mul_nonneg (sq_nonneg (xb - xe)) (sq_nonneg (xc - xb))]
  have hxd : xd ≠ xa := fun h ↦ by
    subst h; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at hE3
    linarith [mul_nonneg (sq_nonneg (xd - xe)) (sq_nonneg (xc - xd))]
  have hcxb_ne : xc - xb ≠ 0 := by
    intro h
    have h1 : (xa - xb) ^ 2 * (xc - xe) ^ 2 < 0 := by simpa [h] using hE1
    exact h1.not_ge (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have haxe_ne : xa - xe ≠ 0 := sub_ne_zero.mpr hxa
  have hcxe_ne : xc - xe ≠ 0 := sub_ne_zero.mpr hxc
  let pb : ℝ := ((xb - xc) * (xa - xe)) / ((xb - xa) * (xc - xe))
  let pd : ℝ := ((xd - xc) * (xa - xe)) / ((xd - xa) * (xc - xe))
  have hpb1 : pb - 1 = ((xe - xb) * (xc - xa)) / ((xb - xa) * (xc - xe)) := by
    dsimp [pb]; field_simp [sub_ne_zero.mpr hxb, hcxe_ne]; ring
  have hpbd : pd - pb = ((xd - xb) * (xa - xe) * (xc - xa)) /
      ((xd - xa) * (xb - xa) * (xc - xe)) := by
    dsimp [pb, pd]; field_simp [sub_ne_zero.mpr hxd, sub_ne_zero.mpr hxb, hcxe_ne]; ring
  have h1pb : 1 - pb = ((xb - xe) * (xc - xa)) / ((xb - xa) * (xc - xe)) := by
    dsimp [pb]; field_simp [sub_ne_zero.mpr hxb, hcxe_ne]; ring
  have h1 : 1 < pb ^ 2 := by
    dsimp [pb]
    rw [div_pow, one_lt_div (by positivity)]
    have : (xa - xb) ^ 2 * (xc - xe) ^ 2 = ((xb - xa) * (xc - xe)) ^ 2 := by ring
    have : (xa - xe) ^ 2 * (xc - xb) ^ 2 = ((xb - xc) * (xa - xe)) ^ 2 := by ring
    linarith
  have h2 : (pb - 1) ^ 2 < pb ^ 2 := by
    rw [hpb1, div_pow, div_pow, div_lt_div_iff_of_pos_right (by positivity)]
    have : (xe - xb) ^ 2 * (xc - xa) ^ 2 = ((xe - xb) * (xc - xa)) ^ 2 := by ring
    have : (xe - xa) ^ 2 * (xc - xb) ^ 2 = ((xb - xc) * (xa - xe)) ^ 2 := by ring
    linarith
  have h3 : pd ^ 2 < 1 := by
    dsimp [pd]
    rw [div_pow, div_lt_one (by positivity)]
    have : (xa - xe) ^ 2 * (xc - xd) ^ 2 = ((xd - xc) * (xa - xe)) ^ 2 := by ring
    have : (xa - xd) ^ 2 * (xc - xe) ^ 2 = ((xd - xa) * (xc - xe)) ^ 2 := by ring
    linarith
  have h6 : (pd - pb) ^ 2 < (1 - pb) ^ 2 := by
    rw [hpbd, h1pb, div_pow, div_pow]
    have hmul : 0 < (xe - xa) ^ 2 * (xd - xb) ^ 2 := by
      by_contra hle
      have h0 : (xe - xa) ^ 2 * (xd - xb) ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      rcases mul_eq_zero.mp h0 with h | h
      · exact haxe_ne (by linarith [sq_eq_zero_iff.mp h])
      · have : xb = xd := by linarith [sq_eq_zero_iff.mp h]
        subst this
        have ha : (xa - xe) ^ 2 * (xc - xb) ^ 2 < (xa - xb) ^ 2 * (xc - xe) ^ 2 := hE3
        linarith
    have hden1 : 0 < ((xd - xa) * (xb - xa) * (xc - xe)) ^ 2 := by positivity
    have hden2 : 0 < ((xb - xa) * (xc - xe)) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have hL : ((xd - xb) * (xa - xe) * (xc - xa)) ^ 2 * ((xb - xa) * (xc - xe)) ^ 2 =
        ((xe - xa) ^ 2 * (xd - xb) ^ 2) *
          ((xc - xa) ^ 2 * (xb - xa) ^ 2 * (xc - xe) ^ 2) := by ring
    have hR : ((xb - xe) * (xc - xa)) ^ 2 * ((xd - xa) * (xb - xa) * (xc - xe)) ^ 2 =
        ((xe - xb) ^ 2 * (xd - xa) ^ 2) *
          ((xc - xa) ^ 2 * (xb - xa) ^ 2 * (xc - xe) ^ 2) := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_right hE6 (by
      have : xc - xa ≠ 0 := sub_ne_zero.mpr hcx
      have : xb - xa ≠ 0 := sub_ne_zero.mpr hxb
      positivity)
  exact mobius_four_ineq_false h1 h2 h3 h6

private lemma edm_two_disjoint_sets_aux {n k : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hn : 6 ≤ n) (hk : k ≤ 4) {U V : Matrix (Fin n) (Fin k) ℝ}
    (hU : U.IsEntrywiseNonneg) (hV : V.IsEntrywiseNonneg) (hUV : edmMatrix x = U * Vᵀ) :
    False := by
  classical
  let S : Fin n → Finset (Fin k) := fun i ↦ Finset.univ.filter fun r ↦ 0 < U i r
  let T : Fin n → Finset (Fin k) := fun i ↦ Finset.univ.filter fun r ↦ 0 < V i r
  have hdisj : ∀ i, Disjoint (S i) (T i) := fun i ↦ Finset.disjoint_left.mpr fun r hrS hrT ↦ by
    have h0 : (U * Vᵀ) i i = 0 := by rw [← hUV]; simp
    rw [Matrix.mul_apply] at h0
    have ht := Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦
      mul_nonneg (hU _ _) (hV _ _)) |>.mp h0 r (Finset.mem_univ r)
    exact (mul_pos (Finset.mem_filter.mp hrS).2 (Finset.mem_filter.mp hrT).2).ne' ht
  have hinter : ∀ {i j : Fin n}, i ≠ j → (S i ∩ T j).Nonempty := by
    intro i j hij
    have hpos : 0 < (U * Vᵀ) i j := by
      rw [← hUV, edmMatrix_apply]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq ↦ hij (hx heq))
    rw [Matrix.mul_apply] at hpos
    obtain ⟨r, _, hr⟩ := (Finset.sum_pos_iff_of_nonneg fun r _ ↦
      mul_nonneg (hU _ _) (hV _ _)).mp hpos
    exact ⟨r, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          lt_of_le_of_ne (hU _ _) (left_ne_zero_of_mul hr.ne').symm⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          lt_of_le_of_ne (hV _ _) (right_ne_zero_of_mul hr.ne').symm⟩⟩⟩
  have hne_succ : ∀ i : Fin n, i ≠ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp at hv
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : i.1 + 1 = n := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hS_ne : ∀ i, (S i).Nonempty := fun i ↦
    (hinter (hne_succ i)).mono Finset.inter_subset_left
  have hT_ne : ∀ i, (T i).Nonempty := fun i ↦
    (hinter (hne_succ i).symm).mono Finset.inter_subset_right
  have hnot_sub_S : ∀ {i j : Fin n}, i ≠ j → ¬ S i ⊆ S j := fun {i j} hij hsub ↦ by
    obtain ⟨r, hr⟩ := hinter hij
    exact Finset.disjoint_left.mp (hdisj j) (hsub (Finset.mem_inter.mp hr).1)
      (Finset.mem_inter.mp hr).2
  have hnot_sub_T : ∀ {i j : Fin n}, i ≠ j → ¬ T i ⊆ T j := fun {i j} hij hsub ↦ by
    obtain ⟨r, hr⟩ := hinter hij.symm
    exact Finset.disjoint_left.mp (hdisj j) (Finset.mem_inter.mp hr).1
      (hsub (Finset.mem_inter.mp hr).2)
  have hS_inj : Function.Injective S := fun i j hST ↦ by
    by_contra hij; exact hnot_sub_S hij (hST ▸ Finset.Subset.refl _)
  have hT_inj : Function.Injective T := fun i j hST ↦ by
    by_contra hij; exact hnot_sub_T hij (hST ▸ Finset.Subset.refl _)
  have hcard : ∀ i, (S i).card + (T i).card ≤ k := fun i ↦ by
    rw [← Finset.card_union_of_disjoint (hdisj i)]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  have hno_card_one : ∀ (F G : Fin n → Finset (Fin k)),
      Function.Injective F → (∀ i, (F i).Nonempty) →
      (∀ i, Disjoint (F i) (G i)) →
      (∀ {i j : Fin n}, i ≠ j → (F i ∩ G j).Nonempty) →
      (∀ {i j : Fin n}, i ≠ j → ¬ F i ⊆ F j) →
      ∀ i₀ : Fin n, (F i₀).card ≠ 1 := by
    intro F G hFinj hFne hFGdisj hFGinter hFanti i₀ hc1
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hc1
    let W : Finset (Fin k) := Finset.univ.erase r₀
    have hW_card : W.card ≤ 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
      omega
    have hsubW : ∀ j : Fin n, j ≠ i₀ → F j ⊆ W := fun j hji r hr ↦ by
      refine Finset.mem_erase.mpr ⟨fun hrr0 ↦ ?_, Finset.mem_univ r⟩
      obtain ⟨x, hx⟩ := hFGinter hji.symm
      rw [hr₀] at hx
      have hxr : x = r₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
      exact Finset.disjoint_left.mp (hFGdisj j) hr
        ((hrr0.trans hxr.symm) ▸ (Finset.mem_inter.mp hx).2)
    let embW : Finset (Fin k) → Finset W := fun s ↦ s.subtype (· ∈ W)
    have hembW_inj : ∀ j₁ j₂, j₁ ≠ i₀ → j₂ ≠ i₀ → embW (F j₁) = embW (F j₂) → j₁ = j₂ := by
      intro j₁ j₂ h1 h2 heq
      apply hFinj
      ext r
      constructor <;> intro hr
      · have hrm : ⟨r, hsubW j₁ h1 hr⟩ ∈ embW (F j₁) := Finset.mem_subtype.mpr hr
        rw [heq] at hrm
        exact Finset.mem_subtype.mp hrm
      · have hrm : ⟨r, hsubW j₂ h2 hr⟩ ∈ embW (F j₂) := Finset.mem_subtype.mpr hr
        rw [← heq] at hrm
        exact Finset.mem_subtype.mp hrm
    let J : Finset (Fin n) := Finset.univ.erase i₀
    let 𝒜 : Finset (Finset W) := J.image (fun j ↦ embW (F j))
    have h𝒜_anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset W)) := by
      intro s hs t ht hne hsub
      rcases Finset.mem_image.mp hs with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨j₂, hj₂, rfl⟩
      have hj10 : j₁ ≠ i₀ := (Finset.mem_erase.mp hj₁).1
      have hj20 : j₂ ≠ i₀ := (Finset.mem_erase.mp hj₂).1
      have hj12 : j₁ ≠ j₂ := fun h ↦ hne (congrArg (fun j ↦ embW (F j)) h)
      refine hFanti hj12 fun r hr ↦ ?_
      have hmem : (⟨r, hsubW j₁ hj10 hr⟩ : W) ∈ embW (F j₂) :=
        hsub (Finset.mem_subtype.mpr hr)
      exact Finset.mem_subtype.mp hmem
    have hsperner : 𝒜.card ≤ (Fintype.card W).choose (Fintype.card W / 2) :=
      _root_.IsAntichain.sperner h𝒜_anti
    have h𝒜_card : 𝒜.card = n - 1 := by
      rw [Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦
          hembW_inj j₁ j₂ (Finset.mem_erase.mp hj₁).1 (Finset.mem_erase.mp hj₂).1 heq,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [h𝒜_card, Fintype.card_coe] at hsperner
    have hchoose3 : W.card.choose (W.card / 2) ≤ 3 := by
      interval_cases W.card <;> decide
    omega
  have hno_S_one := hno_card_one S T hS_inj hS_ne hdisj hinter hnot_sub_S
  have hno_T_one := hno_card_one T S hT_inj hT_ne (fun i ↦ (hdisj i).symm)
    (fun hij ↦ by
      obtain ⟨r, hr⟩ := hinter hij.symm
      exact ⟨r, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).2, (Finset.mem_inter.mp hr).1⟩⟩)
    hnot_sub_T
  have hS_two : ∀ i, (S i).card = 2 := fun i ↦ by
    have h1 := Finset.card_pos.mpr (hS_ne i); have h2 := Finset.card_pos.mpr (hT_ne i)
    have h3 := hno_S_one i; have h4 := hno_T_one i; have h5 := hcard i; omega
  have hT_two : ∀ i, (T i).card = 2 := fun i ↦ by
    have h1 := hS_two i; have h2 := Finset.card_pos.mpr (hT_ne i)
    have h3 := hno_T_one i; have h4 := hcard i; omega
  have hk_eq4 : k = 4 := by
    have h1 := hS_two ⟨0, by omega⟩; have h2 := hT_two ⟨0, by omega⟩
    have h3 := hcard ⟨0, by omega⟩; omega
  have hT_compl : ∀ i, T i = Finset.univ \ S i := fun i ↦ by
    have huniv_eq : T i ∪ S i = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_union_of_disjoint (hdisj i).symm, hT_two i, hS_two i, Fintype.card_fin,
        hk_eq4]
    ext r
    have hmem := Finset.mem_univ r
    rw [← huniv_eq, Finset.mem_union] at hmem
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun hrT ↦ Finset.disjoint_left.mp (hdisj i).symm hrT, fun hrS ↦ hmem.resolve_right hrS⟩
  let e4 : Fin k ≃ Fin 4 := finCongr hk_eq4
  let u₁ : Fin k := e4.symm 0
  let u₂ : Fin k := e4.symm 1
  let v₁ : Fin k := e4.symm 2
  let v₂ : Fin k := e4.symm 3
  have hu12 : u₁ ≠ u₂ := fun h ↦ by have := e4.symm.injective h; simp at this
  have hv12 : v₁ ≠ v₂ := fun h ↦ by have := e4.symm.injective h; simp at this
  have hu1v1 : u₁ ≠ v₁ := fun h ↦ by have := e4.symm.injective h; simp at this
  have hu1v2 : u₁ ≠ v₂ := fun h ↦ by have := e4.symm.injective h; simp at this
  have hu2v1 : u₂ ≠ v₁ := fun h ↦ by have := e4.symm.injective h; simp at this
  have hu2v2 : u₂ ≠ v₂ := fun h ↦ by have := e4.symm.injective h; simp at this
  have huniv4 : ∀ r : Fin k, r = u₁ ∨ r = u₂ ∨ r = v₁ ∨ r = v₂ := fun r ↦ by
    match h : e4 r with
    | 0 => exact Or.inl (e4.injective (h.trans (e4.apply_symm_apply 0).symm))
    | 1 => exact Or.inr (Or.inl (e4.injective (h.trans (e4.apply_symm_apply 1).symm)))
    | 2 => exact Or.inr (Or.inr (Or.inl (e4.injective (h.trans (e4.apply_symm_apply 2).symm))))
    | 3 => exact Or.inr (Or.inr (Or.inr (e4.injective (h.trans (e4.apply_symm_apply 3).symm))))
  let P : Finset (Finset (Fin k)) :=
    {{u₁, u₂}, {v₁, v₂}, {u₁, v₁}, {u₁, v₂}, {u₂, v₁}, {u₂, v₂}}
  have himg_sub_P : Finset.univ.image S ⊆ P := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y₁, y₂, hy12, hSi⟩ := Finset.card_eq_two.mp (hS_two i)
    rw [hSi]
    rcases huniv4 y₁ with rfl | rfl | rfl | rfl <;> rcases huniv4 y₂ with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hy12 | simp [P, Finset.pair_comm]
  have hP_card : P.card ≤ 6 := by
    dsimp [P]; repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have himg_eq_P : Finset.univ.image S = P := by
    refine Finset.eq_of_subset_of_card_le himg_sub_P ?_
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]
    exact hP_card.trans hn
  have hex_S : ∀ s ∈ P, ∃ i : Fin n, S i = s := fun s hs ↦ by
    rw [← himg_eq_P] at hs; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs; exact ⟨i, hi⟩
  obtain ⟨e₀, he0S⟩ := hex_S {u₁, u₂} (by simp [P])
  obtain ⟨a, haS⟩ := hex_S {u₁, v₁} (by simp [P])
  obtain ⟨b, hbS⟩ := hex_S {u₁, v₂} (by simp [P])
  obtain ⟨c, hcS⟩ := hex_S {u₂, v₁} (by simp [P])
  obtain ⟨d, hdS⟩ := hex_S {u₂, v₂} (by simp [P])
  have hsingle : ∀ {i j : Fin n} {u w : Fin k}, S i = {u, w} → w ≠ u → w ∈ S j →
      edmMatrix x i j = U i u * V j u := by
    intro i j u w hSi hwu hwSj
    rw [hUV, Matrix.mul_apply]
    refine Finset.sum_eq_single u (fun r _ hru ↦ ?_) (fun h ↦ absurd (Finset.mem_univ u) h)
    by_cases hrw : r = w
    · subst hrw
      have hrT : r ∉ T j := Finset.disjoint_left.mp (hdisj j) hwSj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrT
      simp [le_antisymm hrT (hV j r)]
    · have hrS : r ∉ S i := by rw [hSi]; simp [hru, hrw]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrS
      simp [le_antisymm hrS (hU i r)]
  have hdouble_gt : ∀ {i j : Fin n} {u v : Fin k}, S i = {u, v} → v ≠ u → v ∉ S j →
      U i u * V j u < edmMatrix x i j := by
    intro i j u v hSi hvu hvSj
    have hvSi : v ∈ S i := hSi ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hUv : 0 < U i v := (Finset.mem_filter.mp hvSi).2
    have hvTj : v ∈ T j := hT_compl j ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvSj⟩
    have hVv : 0 < V j v := (Finset.mem_filter.mp hvTj).2
    rw [hUV, Matrix.mul_apply]; simp only [Matrix.transpose_apply]
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({u, v} : Finset (Fin k))) (fun r _ _ ↦ mul_nonneg (hU i r) (hV j r))
    rw [Finset.sum_pair hvu.symm] at hsum_le
    linarith [mul_pos hUv hVv]
  have hpos_of_S_ne : ∀ {i j : Fin n}, S i ≠ S j → 0 < edmMatrix x i j := fun hij ↦ by
    rw [edmMatrix_apply]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hij (congrArg S (hx h)))
  have hae0_pos : 0 < edmMatrix x a e₀ := hpos_of_S_ne fun h ↦ by
    have : v₁ ∈ S e₀ := h ▸ haS ▸ by simp
    rw [he0S] at this; simp [hu1v1.symm, hu2v1.symm] at this
  have he0a_pos : 0 < edmMatrix x e₀ a := hpos_of_S_ne fun h ↦ by
    have : v₁ ∈ S e₀ := h.symm ▸ haS ▸ by simp
    rw [he0S] at this; simp [hu1v1.symm, hu2v1.symm] at this
  have hce0_pos : 0 < edmMatrix x c e₀ := hpos_of_S_ne fun h ↦ by
    have : v₁ ∈ S e₀ := h ▸ hcS ▸ by simp
    rw [he0S] at this; simp [hu1v1.symm, hu2v1.symm] at this
  have he0b_pos : 0 < edmMatrix x e₀ b := hpos_of_S_ne fun h ↦ by
    have : v₂ ∈ S e₀ := h.symm ▸ hbS ▸ by simp
    rw [he0S] at this; simp [hu1v2.symm, hu2v2.symm] at this
  have hE1 : (x a - x b) ^ 2 * (x c - x e₀) ^ 2 < (x a - x e₀) ^ 2 * (x c - x b) ^ 2 := by
    have hab := hsingle (haS.trans (Finset.pair_comm u₁ v₁)) hu1v1 (by rw [hbS]; simp)
    have hae := hsingle (haS.trans (Finset.pair_comm u₁ v₁)) hu1v1 (by rw [he0S]; simp)
    have hce := hsingle (hcS.trans (Finset.pair_comm u₂ v₁)) hu2v1 (by rw [he0S]; simp)
    have hcb := hdouble_gt (hcS.trans (Finset.pair_comm u₂ v₁)) hu2v1
      (by rw [hbS]; simp [hu12.symm, hu2v2])
    have hmul : edmMatrix x a b * edmMatrix x c e₀ < edmMatrix x a e₀ * edmMatrix x c b := by
      rw [hab, hce, hae]
      have heq : U a v₁ * V b v₁ * (U c v₁ * V e₀ v₁) = U a v₁ * V e₀ v₁ * (U c v₁ * V b v₁) := by
        ring
      rw [heq]; exact mul_lt_mul_of_pos_left hcb (hae ▸ hae0_pos)
    simpa only [edmMatrix_apply] using hmul
  have hE2 : (x e₀ - x b) ^ 2 * (x c - x a) ^ 2 < (x e₀ - x a) ^ 2 * (x c - x b) ^ 2 := by
    have heb := hsingle (he0S.trans (Finset.pair_comm u₁ u₂)) hu12 (by rw [hbS]; simp)
    have hea := hsingle (he0S.trans (Finset.pair_comm u₁ u₂)) hu12 (by rw [haS]; simp)
    have hca_eq := hsingle hcS hu2v1.symm (by rw [haS]; simp)
    have hcb := hdouble_gt hcS hu2v1.symm (by rw [hbS]; simp [hu1v1.symm, hv12])
    have hmul : edmMatrix x e₀ b * edmMatrix x c a < edmMatrix x e₀ a * edmMatrix x c b := by
      rw [heb, hca_eq, hea]
      have heq : U e₀ u₂ * V b u₂ * (U c u₂ * V a u₂) = U e₀ u₂ * V a u₂ * (U c u₂ * V b u₂) := by
        ring
      rw [heq]; exact mul_lt_mul_of_pos_left hcb (hea ▸ he0a_pos)
    simpa only [edmMatrix_apply] using hmul
  have hE3 : (x a - x e₀) ^ 2 * (x c - x d) ^ 2 < (x a - x d) ^ 2 * (x c - x e₀) ^ 2 := by
    have hae := hsingle (haS.trans (Finset.pair_comm u₁ v₁)) hu1v1 (by rw [he0S]; simp)
    have hcd := hsingle (hcS.trans (Finset.pair_comm u₂ v₁)) hu2v1 (by rw [hdS]; simp)
    have hce := hsingle (hcS.trans (Finset.pair_comm u₂ v₁)) hu2v1 (by rw [he0S]; simp)
    have had := hdouble_gt (haS.trans (Finset.pair_comm u₁ v₁)) hu1v1
      (by rw [hdS]; simp [hu12, hu1v2])
    have hmul : edmMatrix x a e₀ * edmMatrix x c d < edmMatrix x a d * edmMatrix x c e₀ := by
      rw [hae, hcd, hce]
      have heq : U a v₁ * V e₀ v₁ * (U c v₁ * V d v₁) = U a v₁ * V d v₁ * (U c v₁ * V e₀ v₁) := by
        ring
      rw [heq]; exact mul_lt_mul_of_pos_right had (hce ▸ hce0_pos)
    simpa only [edmMatrix_apply] using hmul
  have hE6 : (x e₀ - x a) ^ 2 * (x d - x b) ^ 2 < (x e₀ - x b) ^ 2 * (x d - x a) ^ 2 := by
    have hea := hsingle (he0S.trans (Finset.pair_comm u₁ u₂)) hu12 (by rw [haS]; simp)
    have hdb := hsingle hdS hu2v2.symm (by rw [hbS]; simp)
    have heb := hsingle (he0S.trans (Finset.pair_comm u₁ u₂)) hu12 (by rw [hbS]; simp)
    have hda := hdouble_gt hdS hu2v2.symm (by rw [haS]; simp [hu1v2.symm, hv12.symm])
    have hmul : edmMatrix x e₀ a * edmMatrix x d b < edmMatrix x e₀ b * edmMatrix x d a := by
      rw [hea, hdb, heb]
      have heq : U e₀ u₂ * V a u₂ * (U d u₂ * V b u₂) = U e₀ u₂ * V b u₂ * (U d u₂ * V a u₂) := by
        ring
      rw [heq]; exact mul_lt_mul_of_pos_left hda (heb ▸ he0b_pos)
    simpa only [edmMatrix_apply] using hmul
  have hae0 : x a ≠ x e₀ := fun h ↦ by
    have : v₁ ∈ S e₀ := hx h ▸ haS ▸ by simp
    rw [he0S] at this; simp [hu1v1.symm, hu2v1.symm] at this
  have hce0 : x c ≠ x e₀ := fun h ↦ by
    have : v₁ ∈ S e₀ := hx h ▸ hcS ▸ by simp
    rw [he0S] at this; simp [hu1v1.symm, hu2v1.symm] at this
  have hca : x c ≠ x a := fun h ↦ by
    have : u₂ ∈ S a := hx h ▸ hcS ▸ by simp
    rw [haS] at this; simp [hu12.symm, hu2v1] at this
  exact edm_four_cross_ineq_false hae0 hce0 hca hE1 hE2 hE3 hE6

/-- For any injective family `x : Fin n → ℝ` with `6 ≤ n`, `5 ≤ rk_+(A(x))`. -/
theorem six_le_nonnegRank_edm_of_injective {n : ℕ} (hn : 6 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    5 ≤ nonnegRank (edmMatrix x) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_isNMFactorization_nonnegRank (isSymmNonneg_edmMatrix x).2
  exact edm_two_disjoint_sets_aux hx hn (by omega) hU hV hUV

end Papers.arxiv_2607_27037
