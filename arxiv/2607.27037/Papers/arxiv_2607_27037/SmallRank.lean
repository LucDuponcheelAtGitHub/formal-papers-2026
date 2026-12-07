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

public import Papers.arxiv_2607_27037.Basic

import Mathlib.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Small-Rank Characterizations and Congruence Bounds for SNT-Rank

This module formalizes the small-rank and congruence results from Section 2 of Bharat Pratap
Chauhan and Projesh Nath Choudhury, *SNT-Rank: Kronecker Products and Euclidean Distance Matrices*
(`arXiv:2607.27037`).

## Main declarations

* `Papers.arxiv_2607_27037.nonnegRank_eq_one_of_rank_eq_one`,
  `Papers.arxiv_2607_27037.sntRank_eq_one_of_rank_eq_one`:
  rank-1 nonnegative and symmetric nonnegative factorizations.
* `Papers.arxiv_2607_27037.exists_nonneg_factorization_fin_two_of_rank_eq_two`,
  `Papers.arxiv_2607_27037.sntRank_eq_two_of_rank_eq_two`:
  Proposition 2.3.
* `Papers.arxiv_2607_27037.AreIndependentEntries`,
  `Papers.arxiv_2607_27037.PairwiseIndependentEntries`,
  `Papers.arxiv_2607_27037.le_nonnegRank_of_pairwiseIndependentEntries`:
  Definition 2.4 and Proposition 2.5.
* `Papers.arxiv_2607_27037.rank_eq_iff_sntRank_eq_of_le_two`,
  `Papers.arxiv_2607_27037.rank_eq_three_of_sntRank_eq_three`:
  Proposition 2.7.
* `Papers.arxiv_2607_27037.rank_eq_sntRank_of_card_le_three`:
  Corollary 2.8.
* `Papers.arxiv_2607_27037.exists_isSymmNonneg_sntRank_eq`:
  Proposition 2.10.
* `Papers.arxiv_2607_27037.rank_le_sntRank_mul_transpose`,
  `Papers.arxiv_2607_27037.sntRank_mul_transpose_le_nonnegRank`:
  Proposition 2.11.
* `Papers.arxiv_2607_27037.sntRank_mul_mul_transpose_le`:
  Lemma 2.15.
* `Papers.arxiv_2607_27037.sntRank_mul_mul_transpose_eq_of_rank_eq_one`,
  `Papers.arxiv_2607_27037.sntRank_mul_mul_transpose_eq_iff_of_rank_eq_two`:
  Proposition 2.17.

## Source correspondence

Corresponds to `SNT-rank-v4.tex` (`arXiv:2607.27037`), Section 2:
* Proposition 2.3: `sntRank_eq_two_of_rank_eq_two`.
* Definition 2.4: `AreIndependentEntries`, `PairwiseIndependentEntries`.
* Proposition 2.5: `le_nonnegRank_of_pairwiseIndependentEntries`.
* Proposition 2.7: `rank_eq_iff_sntRank_eq_of_le_two`, `rank_eq_three_of_sntRank_eq_three`.
* Corollary 2.8: `rank_eq_sntRank_of_card_le_three`.
* Proposition 2.10: `exists_isSymmNonneg_sntRank_eq`.
* Proposition 2.11: `rank_le_sntRank_mul_transpose`, `sntRank_mul_transpose_le_nonnegRank`.
* Lemma 2.15: `sntRank_mul_mul_transpose_le`.
* Proposition 2.17: `sntRank_mul_mul_transpose_eq_of_rank_eq_one`,
  `sntRank_mul_mul_transpose_eq_iff_of_rank_eq_two`.
-/

@[expose] public section

namespace Papers.arxiv_2607_27037

open Matrix

/-- A finite matrix of rank `0` is identically zero. -/
theorem eq_zero_of_rank_eq_zero {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hrk : A.rank = 0) : A = 0 := by
  ext i j
  by_contra hij
  have h1 : 1 ≤ A.rank := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩,
      ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩,
      by rw [Matrix.det_fin_one]; exact hij⟩
  omega

/-! ### 1. Rank-1 nonnegative and symmetric nonnegative factorizations -/

/-- A rank-1 entrywise nonnegative matrix factors as `vecMulVec u v` with `u, v ≥ 0`. -/
theorem exists_vecMulVec_of_rank_eq_one {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) (hrk : A.rank = 1) :
    ∃ (u : m → ℝ) (v : n → ℝ), (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ A = Matrix.vecMulVec u v := by
  have hne : A ≠ 0 := fun h ↦ by simp [h] at hrk
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, A i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Matrix.ext hall)
  have hpos : 0 < A i₀ j₀ := lt_of_le_of_ne (hA i₀ j₀) hij₀.symm
  obtain ⟨L, R, hLR⟩ := A.exists_eq_mul_fin_rank
  generalize hk : A.rank = k at L R hLR
  have hk1 : k = 1 := hk.symm.trans hrk
  subst hk1
  have hentry : ∀ i j, A i j = L i 0 * R 0 j := fun i j ↦ by
    have h := congr_fun (congr_fun hLR i) j
    simpa [Matrix.mul_apply] using h
  refine ⟨fun i ↦ A i j₀, fun j ↦ A i₀ j / A i₀ j₀,
    fun i ↦ hA i j₀, fun j ↦ div_nonneg (hA i₀ j) hpos.le, ?_⟩
  ext i j
  simp only [Matrix.vecMulVec_apply]
  rw [hentry i j, hentry i j₀, hentry i₀ j, hentry i₀ j₀]
  have hL0 : L i₀ 0 ≠ 0 := left_ne_zero_of_mul (hentry i₀ j₀ ▸ hij₀)
  have hR0 : R 0 j₀ ≠ 0 := right_ne_zero_of_mul (hentry i₀ j₀ ▸ hij₀)
  field_simp [hL0, hR0]

/-- Every rank-1 entrywise nonnegative matrix has nonnegative rank `1`. -/
theorem nonnegRank_eq_one_of_rank_eq_one {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) (hrk : A.rank = 1) :
    nonnegRank A = 1 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_vecMulVec_of_rank_eq_one hA hrk
  have hle : nonnegRank (Matrix.vecMulVec u v) ≤ 1 := nonnegRank_vecMulVec_le hu hv
  have hnonneg_uv : (Matrix.vecMulVec u v).IsEntrywiseNonneg :=
    fun i j ↦ mul_nonneg (hu i) (hv j)
  have hne : nonnegRank (Matrix.vecMulVec u v) ≠ 0 := by
    intro h0
    rw [nonnegRank_eq_zero_iff hnonneg_uv] at h0
    simp [h0] at hrk
  omega

/-- A rank-1 symmetric nonnegative matrix factors as `vecMulVec u u` with `u ≥ 0`. -/
theorem exists_vecMulVec_self_of_rank_eq_one {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) (hrk : A.rank = 1) :
    ∃ u : n → ℝ, (∀ i, 0 ≤ u i) ∧ A = Matrix.vecMulVec u u := by
  have hne : A ≠ 0 := fun h ↦ by simp [h] at hrk
  obtain ⟨L, R, hLR⟩ := A.exists_eq_mul_fin_rank
  generalize hk : A.rank = k at L R hLR
  have hk1 : k = 1 := hk.symm.trans hrk
  subst hk1
  have hentry : ∀ i j, A i j = L i 0 * R 0 j := fun i j ↦ by
    have h := congr_fun (congr_fun hLR i) j
    simpa [Matrix.mul_apply] using h
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < A i₀ i₀ := by
    by_contra hall
    push Not at hall
    have hdiag0 : ∀ i, A i i = 0 := fun i ↦ le_antisymm (hall i) (hA.2 i i)
    obtain ⟨p, q, hpq⟩ : ∃ p q, A p q ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne (Matrix.ext h0)
    have h1 : L p 0 * R 0 p = 0 := by rw [← hentry p p, hdiag0 p]
    have h2 : L q 0 * R 0 q = 0 := by rw [← hentry q q, hdiag0 q]
    have h3 : (L p 0 * R 0 q) * (L q 0 * R 0 p) = 0 := by
      calc
        (L p 0 * R 0 q) * (L q 0 * R 0 p) = (L p 0 * R 0 p) * (L q 0 * R 0 q) := by ring
        _ = 0 := by rw [h1, zero_mul]
    rw [← hentry p q, ← hentry q p, hA.1.apply p q] at h3
    exact hpq (mul_self_eq_zero.mp h3)
  refine ⟨fun i ↦ A i i₀ / Real.sqrt (A i₀ i₀),
    fun i ↦ div_nonneg (hA.2 i i₀) (Real.sqrt_nonneg _), ?_⟩
  ext i j
  simp only [Matrix.vecMulVec_apply]
  have hsqrt : Real.sqrt (A i₀ i₀) ≠ 0 := (Real.sqrt_pos.mpr hi₀).ne'
  have hsq : Real.sqrt (A i₀ i₀) * Real.sqrt (A i₀ i₀) = A i₀ i₀ := Real.mul_self_sqrt hi₀.le
  have hsym : L i₀ 0 * R 0 j = L j 0 * R 0 i₀ := by
    rw [← hentry i₀ j, ← hentry j i₀, hA.1.apply]
  have hL0 : L i₀ 0 ≠ 0 := left_ne_zero_of_mul (hentry i₀ i₀ ▸ hi₀.ne')
  have hR0 : R 0 i₀ ≠ 0 := right_ne_zero_of_mul (hentry i₀ i₀ ▸ hi₀.ne')
  calc
    A i j = L i 0 * R 0 j := hentry i j
    _ = (L i 0 * R 0 i₀) * (L i₀ 0 * R 0 j) / (L i₀ 0 * R 0 i₀) := by field_simp [hL0, hR0]
    _ = (L i 0 * R 0 i₀) * (L j 0 * R 0 i₀) / (L i₀ 0 * R 0 i₀) := by rw [hsym]
    _ = A i i₀ * A j i₀ / (Real.sqrt (A i₀ i₀) * Real.sqrt (A i₀ i₀)) := by
      rw [hsq, ← hentry i i₀, ← hentry j i₀, ← hentry i₀ i₀]
    _ = (A i i₀ / Real.sqrt (A i₀ i₀)) * (A j i₀ / Real.sqrt (A i₀ i₀)) := by field_simp [hsqrt]

/-- Every rank-1 symmetric nonnegative matrix has SNT-rank `1`. -/
theorem sntRank_eq_one_of_rank_eq_one {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) (hrk : A.rank = 1) :
    sntRank A = 1 := by
  obtain ⟨u, hu, rfl⟩ := exists_vecMulVec_self_of_rank_eq_one hA hrk
  have hle : sntRank (Matrix.vecMulVec u u) ≤ 1 := sntRank_vecMulVec_self_le hu
  have hsymm_uu : IsSymmNonneg (Matrix.vecMulVec u u) :=
    ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun i j ↦ mul_nonneg (hu i) (hu j)⟩
  have hne : sntRank (Matrix.vecMulVec u u) ≠ 0 := by
    intro h0
    rw [sntRank_eq_zero_iff hsymm_uu] at h0
    simp [h0] at hrk
  omega

/-! ### 2. Rank-2 cone factorization -/

/-- Any rank-2 entrywise nonnegative matrix `A` admits a nonnegative factorization `A = B * Y`
whose right factor `Y` consists of two rows `![i₁, i₂]` of `A`. -/
theorem exists_nonneg_factorization_fin_two_of_rank_eq_two {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) (hrk : A.rank = 2) :
    ∃ (B : Matrix m (Fin 2) ℝ) (i₁ i₂ : m),
      B.IsEntrywiseNonneg ∧ A = B * A.submatrix ![i₁, i₂] id := by
  classical
  cases nonempty_fintype m
  obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrk.ge
  let M : Matrix m (Fin 2) ℝ := A.submatrix id c
  have hM_nonneg : M.IsEntrywiseNonneg := isEntrywiseNonneg_submatrix hA id c
  have hM_sub_det : (M.submatrix r id).det ≠ 0 := hdet
  have hM_rank : M.rank = 2 := by
    apply le_antisymm (Matrix.rank_le_card_width M |>.trans_eq (Fintype.card_fin 2))
    simpa [Matrix.rank_of_det_ne_zero hM_sub_det] using Matrix.rank_submatrix_le M r id
  have hspan_eq : Submodule.span ℝ (Set.range M.col) = Submodule.span ℝ (Set.range A.col) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨c b, rfl⟩
    · rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_cols, hM_rank, hrk]
  have hcol_mem : ∀ j : n, A.col j ∈ LinearMap.range M.mulVecLin := by
    intro j
    rw [Matrix.range_mulVecLin]
    exact hspan_eq ▸ Submodule.subset_span ⟨j, rfl⟩
  choose x hx using hcol_mem
  let X : Matrix (Fin 2) n ℝ := Matrix.of fun b j ↦ x j b
  have hMX : M * X = A := by
    ext i j
    have hxj := congr_fun (hx j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, X] using hxj
  let S : Finset m := Finset.univ.filter fun i : m ↦ 0 < M i 0 + M i 1
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hM0 : M = 0 := by
      ext i b
      have hi : i ∉ S := by simp [hempty]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have h0 := hM_nonneg i 0
      have h1 := hM_nonneg i 1
      fin_cases b <;> · simp only [Matrix.zero_apply, Fin.zero_eta, Fin.mk_one]; linarith
    simp [hM0] at hM_rank
  let slope : m → ℝ := fun i ↦ M i 0 / (M i 0 + M i 1)
  obtain ⟨i₁, hi₁S, hi₁_max⟩ := Finset.exists_max_image S slope hS_ne
  obtain ⟨i₂, hi₂S, hi₂_min⟩ := Finset.exists_min_image S slope hS_ne
  have hs1 : 0 < M i₁ 0 + M i₁ 1 := (Finset.mem_filter.mp hi₁S).2
  have hs2 : 0 < M i₂ 0 + M i₂ 1 := (Finset.mem_filter.mp hi₂S).2
  let Δ : ℝ := M i₁ 0 * M i₂ 1 - M i₂ 0 * M i₁ 1
  have hΔ_nonneg : 0 ≤ Δ := by
    have hle := hi₁_max i₂ hi₂S
    dsimp [slope] at hle
    rw [div_le_div_iff₀ hs2 hs1] at hle
    dsimp [Δ]
    linarith
  have hΔ_pos : 0 < Δ := by
    refine lt_of_le_of_ne hΔ_nonneg (Ne.symm ?_)
    intro hΔ0
    have hsame : ∀ i : m, M i 0 * M i₁ 1 = M i 1 * M i₁ 0 := by
      intro i
      by_cases hiS : i ∈ S
      · have hsi : 0 < M i 0 + M i 1 := (Finset.mem_filter.mp hiS).2
        have hle1 := hi₁_max i hiS
        have hle2 := hi₂_min i hiS
        dsimp [slope] at hle1 hle2
        rw [div_le_div_iff₀ hsi hs1] at hle1
        rw [div_le_div_iff₀ hs2 hsi] at hle2
        have h12 : M i₁ 0 * M i₂ 1 = M i₂ 0 * M i₁ 1 := sub_eq_zero.mp hΔ0
        have h_eq : M i 0 * (M i₁ 0 + M i₁ 1) = M i₁ 0 * (M i 0 + M i 1) := by
          apply le_antisymm hle1
          have hmul : (M i₂ 0 * (M i 0 + M i 1)) * (M i₁ 0 + M i₁ 1) ≤
              (M i 0 * (M i₂ 0 + M i₂ 1)) * (M i₁ 0 + M i₁ 1) :=
            mul_le_mul_of_nonneg_right hle2 hs1.le
          nlinarith
        linarith
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
        have h0 : M i 0 = 0 := le_antisymm (by linarith [hM_nonneg i 1]) (hM_nonneg i 0)
        have h1 : M i 1 = 0 := le_antisymm (by linarith [hM_nonneg i 0]) (hM_nonneg i 1)
        simp [h0, h1]
    have hdet0 : (M.submatrix r id).det = 0 := by
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq]
      have h0 := hsame (r 0)
      have h1 := hsame (r 1)
      by_cases hM10 : M i₁ 0 = 0
      · have hM11 : M i₁ 1 ≠ 0 := by linarith
        have hr0 : M (r 0) 0 = 0 :=
          (mul_eq_zero.mp (by simpa [hM10] using h0)).resolve_right hM11
        have hr1 : M (r 1) 0 = 0 :=
          (mul_eq_zero.mp (by simpa [hM10] using h1)).resolve_right hM11
        simp [hr0, hr1]
      · have hmul : M i₁ 0 * (M (r 0) 0 * M (r 1) 1 - M (r 0) 1 * M (r 1) 0) = 0 := by
          calc
            M i₁ 0 * (M (r 0) 0 * M (r 1) 1 - M (r 0) 1 * M (r 1) 0)
              = M (r 0) 0 * (M (r 1) 1 * M i₁ 0) - (M (r 0) 1 * M i₁ 0) * M (r 1) 0 := by ring
            _ = M (r 0) 0 * (M (r 1) 0 * M i₁ 1) - (M (r 0) 0 * M i₁ 1) * M (r 1) 0 := by
              rw [← h1, ← h0]
            _ = 0 := by ring
        exact (mul_eq_zero.mp hmul).resolve_left hM10
    exact hM_sub_det hdet0
  let B : Matrix m (Fin 2) ℝ := Matrix.of fun i (b : Fin 2) ↦
    if b = 0 then (M i 0 * M i₂ 1 - M i 1 * M i₂ 0) / Δ
    else (M i₁ 0 * M i 1 - M i₁ 1 * M i 0) / Δ
  have hB_nonneg : B.IsEntrywiseNonneg := by
    intro i b
    by_cases hiS : i ∈ S
    · have hsi : 0 < M i 0 + M i 1 := (Finset.mem_filter.mp hiS).2
      fin_cases b
      · simp only [B, Matrix.of_apply]
        refine div_nonneg ?_ hΔ_pos.le
        have hle := hi₂_min i hiS
        dsimp [slope] at hle
        rw [div_le_div_iff₀ hs2 hsi] at hle
        linarith
      · simp only [B, Matrix.of_apply]
        refine div_nonneg ?_ hΔ_pos.le
        have hle := hi₁_max i hiS
        dsimp [slope] at hle
        rw [div_le_div_iff₀ hsi hs1] at hle
        linarith
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
      have h0 : M i 0 = 0 := le_antisymm (by linarith [hM_nonneg i 1]) (hM_nonneg i 0)
      have h1 : M i 1 = 0 := le_antisymm (by linarith [hM_nonneg i 0]) (hM_nonneg i 1)
      fin_cases b <;> simp [B, h0, h1]
  have hM_eq : M = B * M.submatrix ![i₁, i₂] id := by
    ext i b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, B, Matrix.of_apply, ↓reduceIte,
      Fin.reduceEq, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq]
    fin_cases b <;> · simp only [Fin.zero_eta, Fin.mk_one]; field_simp [hΔ_pos.ne']; ring
  have hY_eq : M.submatrix ![i₁, i₂] id * X = A.submatrix ![i₁, i₂] id := by
    ext a j
    exact congr_fun (congr_fun hMX (![i₁, i₂] a)) j
  refine ⟨B, i₁, i₂, hB_nonneg, ?_⟩
  calc
    A = M * X := hMX.symm
    _ = (B * M.submatrix ![i₁, i₂] id) * X := by conv_lhs => rw [hM_eq]
    _ = B * (M.submatrix ![i₁, i₂] id * X) := Matrix.mul_assoc _ _ _
    _ = B * A.submatrix ![i₁, i₂] id := by rw [hY_eq]

/-- If `A ∈ 𝒮_n^+` has rank `2`, then `st_+(A) = 2`. -/
theorem sntRank_eq_two_of_rank_eq_two {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) (hrk : A.rank = 2) :
    sntRank A = 2 := by
  apply le_antisymm _ (hrk ▸ rank_le_sntRank hA)
  obtain ⟨B, i₁, i₂, hB, hAB⟩ := exists_nonneg_factorization_fin_two_of_rank_eq_two hA.2 hrk
  let C : Matrix (Fin 2) (Fin 2) ℝ := A.submatrix ![i₁, i₂] ![i₁, i₂]
  have hC : IsSymmNonneg C := hA.submatrix ![i₁, i₂]
  have hY_eq : A.submatrix ![i₁, i₂] id = C * Bᵀ := by
    have h1 : A.submatrix ![i₁, i₂] id = (A.submatrix id ![i₁, i₂])ᵀ := by
      ext a j
      simp [hA.1.apply]
    have h2 : A.submatrix id ![i₁, i₂] = B * C := by
      ext i b
      exact congr_fun (congr_fun hAB i) (![i₁, i₂] b)
    rw [h1, h2, Matrix.transpose_mul, hC.1.eq]
  refine sntRank_le_of_hasSNTrifactorization ⟨B, C, hB, hC, ?_⟩
  rw [hAB, hY_eq, Matrix.mul_assoc]

/-! ### 3. Independent entries and nonnegative-rank lower bound -/

/-- Two entries `A i j` and `A k p` of a matrix `A` are independent if `A i j * A k p > 0` and
`A i p * A k j = 0`. -/
def AreIndependentEntries {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) (k : m) (p : n) : Prop :=
  0 < A i j * A k p ∧ A i p * A k j = 0

/-- A family of `q` positions `(r i, c i)` in `A` is pairwise independent if each entry is positive
and any two distinct positions are independent. -/
def PairwiseIndependentEntries {m n : Type*} (A : Matrix m n ℝ) (q : ℕ)
    (r : Fin q → m) (c : Fin q → n) : Prop :=
  (∀ t, 0 < A (r t) (c t)) ∧ ∀ ⦃s t⦄, s ≠ t → AreIndependentEntries A (r s) (c s) (r t) (c t)

/-- If an entrywise nonnegative matrix `A` contains `q` pairwise independent entries, then
`rk_+(A) ≥ q`. -/
theorem le_nonnegRank_of_pairwiseIndependentEntries {m n : Type*} [Finite n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) {q : ℕ} {r : Fin q → m} {c : Fin q → n}
    (hind : PairwiseIndependentEntries A q r c) :
    q ≤ nonnegRank A := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_isNMFactorization_nonnegRank hA
  let k := nonnegRank A
  have hex_idx : ∀ s : Fin q, ∃ l : Fin k, 0 < U (r s) l ∧ 0 < V (c s) l := by
    intro s
    have hpos : 0 < (U * Vᵀ) (r s) (c s) := by
      rw [← hUV]
      exact hind.1 s
    rw [Matrix.mul_apply] at hpos
    obtain ⟨l, hl⟩ : ∃ l : Fin k, 0 < U (r s) l * V (c s) l := by
      by_contra hall
      push Not at hall
      have h0 : ∑ l : Fin k, U (r s) l * Vᵀ l (c s) ≤ 0 :=
        Finset.sum_nonpos fun l _ ↦ by simpa [Matrix.transpose_apply] using hall l
      linarith
    have hUl : 0 < U (r s) l := lt_of_le_of_ne (hU _ _) (left_ne_zero_of_mul hl.ne').symm
    have hVl : 0 < V (c s) l := lt_of_le_of_ne (hV _ _) (right_ne_zero_of_mul hl.ne').symm
    exact ⟨l, hUl, hVl⟩
  choose f hfU hfV using hex_idx
  have hf_inj : Function.Injective f := by
    intro s t hst
    by_contra hne
    have hcross : A (r s) (c t) * A (r t) (c s) = 0 := (hind.2 hne).2
    have h1 : 0 < A (r s) (c t) := by
      rw [hUV, Matrix.mul_apply]
      refine Finset.sum_pos' (fun l _ ↦ mul_nonneg (hU _ _) (hV _ _)) ⟨f s, Finset.mem_univ _, ?_⟩
      simp only [Matrix.transpose_apply, hst]
      exact mul_pos (hst ▸ hfU s) (hfV t)
    have h2 : 0 < A (r t) (c s) := by
      rw [hUV, Matrix.mul_apply]
      refine Finset.sum_pos' (fun l _ ↦ mul_nonneg (hU _ _) (hV _ _)) ⟨f s, Finset.mem_univ _, ?_⟩
      simp only [Matrix.transpose_apply]
      exact mul_pos (hst ▸ hfU t) (hfV s)
    exact (mul_pos h1 h2).ne' hcross
  simpa [k] using Fintype.card_le_of_injective f hf_inj

/-! ### 4. Small-rank equivalences and congruence bounds -/

/-- For `A ∈ 𝒮_n^+` and `k ∈ {1, 2}`, `rk(A) = k ↔ st_+(A) = k`. -/
theorem rank_eq_iff_sntRank_eq_of_le_two {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    A.rank = k ↔ sntRank A = k := by
  interval_cases k
  · refine ⟨sntRank_eq_one_of_rank_eq_one hA, fun hsnt ↦ ?_⟩
    have hle : A.rank ≤ 1 := hsnt ▸ rank_le_sntRank hA
    have hne : A.rank ≠ 0 := fun hrk0 ↦ by
      have hA0 := eq_zero_of_rank_eq_zero hrk0
      simp [hA0] at hsnt
    omega
  · refine ⟨sntRank_eq_two_of_rank_eq_two hA, fun hsnt ↦ ?_⟩
    have hle : A.rank ≤ 2 := hsnt ▸ rank_le_sntRank hA
    have hne0 : A.rank ≠ 0 := fun hrk0 ↦ by
      have hA0 := eq_zero_of_rank_eq_zero hrk0
      simp [hA0] at hsnt
    have hne1 : A.rank ≠ 1 := fun hrk1 ↦ by
      have := sntRank_eq_one_of_rank_eq_one hA hrk1
      omega
    omega

/-- For `A ∈ 𝒮_n^+`, if `st_+(A) = 3`, then `rk(A) = 3`. -/
theorem rank_eq_three_of_sntRank_eq_three {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) (hsnt : sntRank A = 3) :
    A.rank = 3 := by
  have hle : A.rank ≤ 3 := hsnt ▸ rank_le_sntRank hA
  have hne0 : A.rank ≠ 0 := fun hrk0 ↦ by
    have hA0 := eq_zero_of_rank_eq_zero hrk0
    simp [hA0] at hsnt
  have hne1 : A.rank ≠ 1 := fun hrk1 ↦ by
    have := sntRank_eq_one_of_rank_eq_one hA hrk1
    omega
  have hne2 : A.rank ≠ 2 := fun hrk2 ↦ by
    have := sntRank_eq_two_of_rank_eq_two hA hrk2
    omega
  omega

/-- For every `A ∈ 𝒮_n^+` of order `n ≤ 3`, `rk(A) = st_+(A)`. -/
theorem rank_eq_sntRank_of_card_le_three {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) (hn : Fintype.card n ≤ 3) :
    A.rank = sntRank A := by
  have h1 : A.rank ≤ sntRank A := rank_le_sntRank hA
  have h2 : sntRank A ≤ 3 := (sntRank_le_card hA).trans hn
  interval_cases hs : sntRank A
  · exact Nat.eq_zero_of_le_zero (hs ▸ h1)
  · exact (rank_eq_iff_sntRank_eq_of_le_two hA le_rfl (by omega)).mpr hs
  · exact (rank_eq_iff_sntRank_eq_of_le_two hA (by omega) le_rfl).mpr hs
  · exact rank_eq_three_of_sntRank_eq_three hA hs

/-- For every `n ≥ 1` and every `1 ≤ k ≤ n`, there exists `A ∈ 𝒮_n^+` with `st_+(A) = k`. -/
theorem exists_isSymmNonneg_sntRank_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsSymmNonneg A ∧ sntRank A = k := by
  let m := n - k + 1
  have hmn : m + (k - 1) = n := by omega
  let e : Fin m ⊕ Fin (k - 1) ≃ Fin n := finSumFinEquiv.trans (finCongr hmn)
  let A₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
  let A₂ : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ := 1
  have hA₁ : IsSymmNonneg A₁ := ⟨by ext i j; simp [A₁], fun _ _ ↦ zero_le_one⟩
  have hA₂ : IsSymmNonneg A₂ := isSymmNonneg_one
  have hsnt1 : sntRank A₁ = 1 := by
    have hA1_eq : A₁ = Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ 1) := by
      ext i j; simp [A₁, Matrix.vecMulVec_apply]
    have h1 : sntRank A₁ ≤ 1 := hA1_eq ▸ sntRank_vecMulVec_self_le fun _ ↦ zero_le_one
    have h0 : sntRank A₁ ≠ 0 := by
      intro h0
      rw [sntRank_eq_zero_iff hA₁] at h0
      have hm0 : 0 < m := by omega
      have := congr_fun (congr_fun h0 ⟨0, hm0⟩) ⟨0, hm0⟩
      simp [A₁] at this
    omega
  have hsnt2 : sntRank A₂ = k - 1 := by
    apply le_antisymm (sntRank_le_card hA₂ |>.trans_eq (Fintype.card_fin _))
    simpa [A₂, Matrix.rank_one] using rank_le_sntRank hA₂
  let M := Matrix.fromBlocks A₁ 0 0 A₂
  refine ⟨Matrix.reindex e e M, (IsSymmNonneg.fromBlocks_diag hA₁ hA₂).reindex e, ?_⟩
  rw [sntRank_reindex, sntRank_fromBlocks_eq hA₁ hA₂, hsnt1, hsnt2]
  omega

/-- For every entrywise nonnegative matrix `A`, `rk(A) ≤ st_+(A * Aᵀ)`. -/
theorem rank_le_sntRank_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) :
    A.rank ≤ sntRank (A * Aᵀ) := by
  cases nonempty_fintype m
  have hsymm : IsSymmNonneg (A * Aᵀ) := by
    refine ⟨?_, hA.mul hA.transpose⟩
    rw [IsSymm, Matrix.transpose_mul, transpose_transpose]
  calc
    A.rank = (A * Aᵀ).rank := (Matrix.rank_self_mul_transpose A).symm
    _ ≤ sntRank (A * Aᵀ) := rank_le_sntRank hsymm

/-- For every entrywise nonnegative matrix `A` with finitely many columns,
`st_+(A * Aᵀ) ≤ rk_+(A)`. -/
theorem sntRank_mul_transpose_le_nonnegRank {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : A.IsEntrywiseNonneg) :
    sntRank (A * Aᵀ) ≤ nonnegRank A := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_isNMFactorization_nonnegRank hA
  refine sntRank_le_of_hasSNTrifactorization ⟨U, Vᵀ * V, hU, ?_, ?_⟩
  · refine ⟨?_, hV.transpose.mul hV⟩
    rw [IsSymm, Matrix.transpose_mul, transpose_transpose]
  · conv_lhs => rw [hUV]
    rw [Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ V Uᵀ]

/-- For `A ∈ 𝒮_n^+` and `X ∈ ℝ_+^{m × n}`, `st_+(X * A * Xᵀ) ≤ st_+(A)`. -/
theorem sntRank_mul_mul_transpose_le {m n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) {X : Matrix m n ℝ} (hX : X.IsEntrywiseNonneg) :
    sntRank (X * A * Xᵀ) ≤ sntRank A := by
  obtain ⟨B, C, hB, hC, hBCB⟩ := exists_isSNTrifactorization_sntRank hA
  refine sntRank_le_of_hasSNTrifactorization ⟨X * B, C, hX.mul hB, hC, ?_⟩
  conv_lhs => rw [hBCB]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- If `A ∈ 𝒮_n^+` has `rk(A) = 1` and `X ∈ ℝ_+^{n × n}` satisfies `X * A * Xᵀ ≠ 0`, then
`st_+(X * A * Xᵀ) = st_+(A)`. -/
theorem sntRank_mul_mul_transpose_eq_of_rank_eq_one {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) {X : Matrix n n ℝ} (hX : X.IsEntrywiseNonneg)
    (hne : X * A * Xᵀ ≠ 0) (hrk : A.rank = 1) :
    sntRank (X * A * Xᵀ) = sntRank A := by
  have hsntA : sntRank A = 1 := sntRank_eq_one_of_rank_eq_one hA hrk
  have hle : sntRank (X * A * Xᵀ) ≤ 1 := hsntA ▸ sntRank_mul_mul_transpose_le hA hX
  have hsymm : IsSymmNonneg (X * A * Xᵀ) := by
    refine ⟨?_, (hX.mul hA.2).mul hX.transpose⟩
    rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hA.1.eq,
      Matrix.mul_assoc]
  have hsnt_ne : sntRank (X * A * Xᵀ) ≠ 0 := by
    intro h0
    exact hne ((sntRank_eq_zero_iff hsymm).mp h0)
  omega

/-- If `A ∈ 𝒮_n^+` has `rk(A) = 2` and `X ∈ ℝ_+^{n × n}`, then
`st_+(X * A * Xᵀ) = st_+(A) ↔ rk(X * A * Xᵀ) = 2`. -/
theorem sntRank_mul_mul_transpose_eq_iff_of_rank_eq_two {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsSymmNonneg A) {X : Matrix n n ℝ} (hX : X.IsEntrywiseNonneg)
    (hrk : A.rank = 2) :
    sntRank (X * A * Xᵀ) = sntRank A ↔ (X * A * Xᵀ).rank = 2 := by
  have hsntA : sntRank A = 2 := sntRank_eq_two_of_rank_eq_two hA hrk
  have hsymm : IsSymmNonneg (X * A * Xᵀ) := by
    refine ⟨?_, (hX.mul hA.2).mul hX.transpose⟩
    rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hA.1.eq,
      Matrix.mul_assoc]
  rw [hsntA, ← rank_eq_iff_sntRank_eq_of_le_two hsymm (by omega) le_rfl]

end Papers.arxiv_2607_27037
