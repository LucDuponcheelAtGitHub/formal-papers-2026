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

public import Papers.arxiv_2607_27037.EuclideanDistance

import Mathlib.Combinatorics.SetFamily.LYM
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Geometric Scaling, Sperner Lower Bounds, and Auxiliary EDM Bounds

This module formalizes Lemma 4.5, Theorem 4.6, Proposition 4.7, and the base `4 × 4` family of
Example 4.8 from Section 4 of Bharat Pratap Chauhan and Projesh Nath Choudhury, *SNT-Rank:
Kronecker Products and Euclidean Distance Matrices* (`arXiv:2607.27037`), together with the rank
identity for Euclidean distance matrices and the linear upper bound Eq. (1.2) used in Table 1.

## Main declarations

* `Papers.arxiv_2607_27037.sntRank_offDiag_abs_sub_le_four`:
  Lemma 4.5.
* `Papers.arxiv_2607_27037.sntRank_edm_append_smul_le`:
  Theorem 4.6.
* `Papers.arxiv_2607_27037.beasleyLaffey_le_nonnegRank`,
  `Papers.arxiv_2607_27037.le_sntRank_of_diag_eq_zero_of_offDiag_pos`,
  `Papers.arxiv_2607_27037.nonnegRank_eq_four_of_fin_four_zero_diag`,
  `Papers.arxiv_2607_27037.sntRank_eq_four_of_fin_four_zero_diag`,
  `Papers.arxiv_2607_27037.sntRank_eq_four_of_hollow_pos`:
  Proposition 4.7 and the Sperner-type lower bound of Beasley and Laffey.
* `Papers.arxiv_2607_27037.rank_edm_of_injective_eq_three`:
  ordinary rank `3` of Euclidean distance matrices with at least three pairwise distinct nodes.
* `Papers.arxiv_2607_27037.sntRank_edm_nat_half_le`:
  Bukovšek–Šmigoc linear upper bound `st_+(A(1, ..., n)) ≤ (n + 1) / 2 + 2` (Eq. (1.2)).
* `Papers.arxiv_2607_27037.example_4_8_rank_and_sntRank`:
  base `4 × 4` family `B` of Example 4.8.

## Source correspondence

Corresponds to `SNT-rank-v4.tex` (`arXiv:2607.27037`), Section 1
(lines 135–137) and Section 4 (lines 1279–1438):
* Eq. (1.2): `sntRank_edm_nat_half_le`.
* Lemma 4.5: `sntRank_offDiag_abs_sub_le_four`.
* Theorem 4.6: `sntRank_edm_append_smul_le`.
* Proposition 4.7: `beasleyLaffey_le_nonnegRank`,
  `le_sntRank_of_diag_eq_zero_of_offDiag_pos`, `nonnegRank_eq_four_of_fin_four_zero_diag`,
  `sntRank_eq_four_of_fin_four_zero_diag`, `sntRank_eq_four_of_hollow_pos`.
* Example 4.8: `example_4_8_rank_and_sntRank`.
-/

@[expose] public section

namespace Papers.arxiv_2607_27037

open Matrix
open scoped Kronecker

private def finTwoProdSumEquiv' (α : Type*) : Fin 2 × α ≃ α ⊕ α where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun
    | Sum.inl a => (0, a)
    | Sum.inr a => (1, a)
  left_inv p := by
    rcases p with ⟨b, a⟩
    fin_cases b <;> rfl
  right_inv s := by
    rcases s with a | a <;> rfl

private def foldHalfEquiv' (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr i => ⟨2 * n - 1 - i.1, by omega⟩
  invFun k :=
    if hk : k.1 < n then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨2 * n - 1 - k.1, by omega⟩
  left_inv s := by
    rcases s with i | i
    · simp [i.2]
    · have hnot : ¬ 2 * n - 1 - i.1 < n := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv k := by
    by_cases hk : k.1 < n
    · simp [hk]
    · simp only [hk, ↓reduceDIte, Fin.ext_iff]
      omega

/-! ### 1. Anti-diagonal block bound and geometric scaling recurrence -/

/-- If `min_p |x_p| ≥ max_q y_q` and `X := (|x_i| - y_j)_{i, j}`, then
`A := [[0, X], [X^T, 0]] ∈ 𝒮_{2n}^+` and `st_+(A) ≤ 4`. -/
theorem sntRank_offDiag_abs_sub_le_four {n : ℕ} (x y : Fin n → ℝ)
    (hxy : ∀ p q, y q ≤ |x p|) :
    let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ |x i| - y j
    IsSymmNonneg (Matrix.fromBlocks 0 X Xᵀ 0) ∧
      sntRank (Matrix.fromBlocks 0 X Xᵀ 0) ≤ 4 := by
  intro X
  have hX_nonneg : X.IsEntrywiseNonneg := fun i j ↦ sub_nonneg.mpr (hxy i j)
  have hA_symm : IsSymmNonneg (Matrix.fromBlocks 0 X Xᵀ 0) := by
    refine ⟨?_, isEntrywiseNonneg_fromBlocks isEntrywiseNonneg_zero hX_nonneg
      hX_nonneg.transpose isEntrywiseNonneg_zero⟩
    rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_transpose]
  refine ⟨hA_symm, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have hA0 : Matrix.fromBlocks 0 X Xᵀ 0 = 0 := by
      ext s t
      rcases s with i | i <;> exact Fin.elim0 i
    rw [hA0, sntRank_zero]
    exact Nat.zero_le 4
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let b : ℝ := Finset.univ.sup' Finset.univ_nonempty y
    let u : Fin n → ℝ := fun i ↦ |x i| - b
    let v : Fin n → ℝ := fun j ↦ b - y j
    have hu : ∀ i, 0 ≤ u i := fun i ↦
      sub_nonneg.mpr (Finset.sup'_le _ _ fun q _ ↦ hxy i q)
    have hv : ∀ j, 0 ≤ v j := fun j ↦
      sub_nonneg.mpr (Finset.le_sup' y (Finset.mem_univ j))
    let B : Matrix (Fin n ⊕ Fin n) (Fin 4) ℝ := Matrix.of fun s (r : Fin 4) ↦
      match s, r with
      | Sum.inl i, 0 => u i
      | Sum.inl _, 1 => 1
      | Sum.inl _, 2 => 0
      | Sum.inl _, 3 => 0
      | Sum.inr _, 0 => 0
      | Sum.inr _, 1 => 0
      | Sum.inr j, 2 => v j
      | Sum.inr _, 3 => 1
    let C : Matrix (Fin 4) (Fin 4) ℝ :=
      !![(0 : ℝ), 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
    have hB : B.IsEntrywiseNonneg := by
      rintro (i | j) r
      · fin_cases r
        · exact hu i
        · exact zero_le_one
        · exact le_rfl
        · exact le_rfl
      · fin_cases r
        · exact le_rfl
        · exact le_rfl
        · exact hv j
        · exact zero_le_one
    have hC : IsSymmNonneg C :=
      ⟨by ext a c; fin_cases a <;> fin_cases c <;> rfl,
       by intro a c; fin_cases a <;> fin_cases c <;> norm_num [C]⟩
    refine sntRank_le_of_hasSNTrifactorization ⟨B, C, hB, hC, ?_⟩
    ext s t
    rcases s with i | i <;> rcases t with j | j
    · simp [Matrix.mul_apply, Fin.sum_univ_four, B, C]
    · simp [fromBlocks_apply₁₂, X, Matrix.mul_apply, Fin.sum_univ_four, B, C, u, v]
    · simp [fromBlocks_apply₂₁, X, Matrix.mul_apply, Fin.sum_univ_four, B, C, u, v]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, B, C]

/-- If `x_1, ..., x_n ∈ ℝ` and `r > 0` satisfy `min_p r x_p^2 ≥ max_q x_q^2`, then
`st_+(A(x_1, ..., x_n, r x_1, ..., r x_n)) ≤ st_+(A(x_1, ..., x_n)) + 4`. -/
theorem sntRank_edm_append_smul_le {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hxr : ∀ p q, x q ^ 2 ≤ r * x p ^ 2) :
    sntRank (edmMatrix (Sum.elim x (fun i ↦ r * x i))) ≤ sntRank (edmMatrix x) + 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hM0 : edmMatrix (Sum.elim x (fun i ↦ r * x i)) = 0 := by
      ext s t
      rcases s with i | i <;> exact Fin.elim0 i
    rw [hM0, sntRank_zero]
    exact Nat.zero_le _
  by_cases hx0 : ∃ i₀ : Fin n, x i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hx0
    have hall0 : ∀ q : Fin n, x q = 0 := fun q ↦ by
      have hle : x q ^ 2 ≤ 0 := by simpa [hi₀] using hxr i₀ q
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hM0 : edmMatrix (Sum.elim x (fun i ↦ r * x i)) = 0 := by
      ext s t
      rcases s with i | i <;> rcases t with j | j <;> simp [hall0]
    rw [hM0, sntRank_zero]
    exact Nat.zero_le _
  · push Not at hx0
    have hr1 : 1 ≤ r := by
      let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hpos : 0 < x i₀ ^ 2 := sq_pos_of_ne_zero (hx0 i₀)
      have hle : 1 * x i₀ ^ 2 ≤ r * x i₀ ^ 2 := by simpa using hxr i₀ i₀
      exact le_of_mul_le_mul_right hle hpos
    let Aα : Matrix (Fin n) (Fin n) ℝ := edmMatrix x
    let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ r * x j ^ 2 - x i ^ 2
    let a : Fin n → ℝ := fun i ↦ r * x i ^ 2
    let b : Fin n → ℝ := fun j ↦ x j ^ 2
    have hab : ∀ p q, b q ≤ |a p| := fun p q ↦ by
      have ha_nonneg : 0 ≤ a p := mul_nonneg hr.le (sq_nonneg _)
      rw [abs_of_nonneg ha_nonneg]
      exact hxr p q
    have hlem := sntRank_offDiag_abs_sub_le_four a b hab
    dsimp only at hlem
    have hY_eq : (Matrix.of fun i j ↦ |a i| - b j) = Xᵀ := by
      ext i j
      have ha_nonneg : 0 ≤ a i := mul_nonneg hr.le (sq_nonneg _)
      simp only [Matrix.of_apply, Matrix.transpose_apply]
      rw [abs_of_nonneg ha_nonneg]
      simp [a, b, X]
    rw [hY_eq, transpose_transpose] at hlem
    have hswap : Matrix.reindex (Equiv.sumComm (Fin n) (Fin n)) (Equiv.sumComm (Fin n) (Fin n))
        (Matrix.fromBlocks 0 Xᵀ X 0) = Matrix.fromBlocks 0 X Xᵀ 0 := by
      ext s t
      rcases s with i | i <;> rcases t with j | j <;> simp
    have hB_symm : IsSymmNonneg (Matrix.fromBlocks 0 X Xᵀ 0) := by
      rw [← hswap]
      exact hlem.1.reindex _
    have hB_snt : sntRank (Matrix.fromBlocks 0 X Xᵀ 0) ≤ 4 := by
      rw [← hswap, sntRank_reindex]
      exact hlem.2
    let R₂ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), r; r, r ^ 2]
    have hR₂_symm : IsSymmNonneg R₂ :=
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
       by intro i j; fin_cases i <;> fin_cases j <;> norm_num [R₂] <;> positivity⟩
    have hR₂_eq : R₂ = Matrix.vecMulVec ![1, r] ![1, r] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [R₂, Matrix.vecMulVec_apply, sq]
    have hR₂_snt : sntRank R₂ ≤ 1 := by
      rw [hR₂_eq]
      refine sntRank_vecMulVec_self_le fun i ↦ ?_
      fin_cases i
      · exact zero_le_one
      · exact hr.le
    have hdecomp : edmMatrix (Sum.elim x (fun i ↦ r * x i)) =
        Matrix.reindex (finTwoProdSumEquiv' (Fin n)) (finTwoProdSumEquiv' (Fin n)) (R₂ ⊗ₖ Aα) +
          (r - 1) • Matrix.fromBlocks 0 X Xᵀ 0 := by
      ext s t
      rcases s with i | i <;> rcases t with j | j
      · simp [finTwoProdSumEquiv', R₂, Aα, Matrix.kroneckerMap_apply]
      · simp [finTwoProdSumEquiv', R₂, Aα, X]
        ring
      · simp [finTwoProdSumEquiv', R₂, Aα, X]
        ring
      · simp [finTwoProdSumEquiv', R₂, Aα]
        ring
    have hAα_symm : IsSymmNonneg Aα := isSymmNonneg_edmMatrix x
    have hK_symm : IsSymmNonneg
        (Matrix.reindex (finTwoProdSumEquiv' (Fin n)) (finTwoProdSumEquiv' (Fin n)) (R₂ ⊗ₖ Aα)) :=
      (hR₂_symm.kronecker hAα_symm).reindex _
    have hscaled_snt : sntRank ((r - 1) • Matrix.fromBlocks 0 X Xᵀ 0) ≤ 4 := by
      rcases eq_or_lt_of_le hr1 with rfl | hgt
      · simp
      · rw [sntRank_smul_of_pos (sub_pos.mpr hgt)]
        exact hB_snt
    rw [hdecomp]
    calc
      sntRank (Matrix.reindex (finTwoProdSumEquiv' (Fin n)) (finTwoProdSumEquiv' (Fin n))
            (R₂ ⊗ₖ Aα) + (r - 1) • Matrix.fromBlocks 0 X Xᵀ 0)
        ≤ sntRank (Matrix.reindex (finTwoProdSumEquiv' (Fin n)) (finTwoProdSumEquiv' (Fin n))
              (R₂ ⊗ₖ Aα)) + sntRank ((r - 1) • Matrix.fromBlocks 0 X Xᵀ 0) :=
          sntRank_add_le hK_symm (hB_symm.smul (sub_nonneg.mpr hr1))
      _ = sntRank (R₂ ⊗ₖ Aα) + sntRank ((r - 1) • Matrix.fromBlocks 0 X Xᵀ 0) := by
          rw [sntRank_reindex]
      _ ≤ sntRank R₂ * sntRank Aα + 4 :=
          Nat.add_le_add (sntRank_kronecker_le hR₂_symm hAα_symm) hscaled_snt
      _ ≤ 1 * sntRank Aα + 4 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hR₂_snt) 4
      _ = sntRank (edmMatrix x) + 4 := by ring

/-! ### 2. Sperner lower bound, general EDM rank, and linear upper bound -/

/-- If `A ∈ ℝ_+^{n × n}` has zero diagonal and positive off-diagonal entries, then
`min {k : n ≤ choose k (k / 2)} ≤ rk_+(A)`. -/
theorem beasleyLaffey_le_nonnegRank {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (hdiag : ∀ i, A i i = 0)
    (hoff : ∀ i j, i ≠ j → 0 < A i j) :
    sInf {k : ℕ | n ≤ Nat.choose k (k / 2)} ≤ nonnegRank A := by
  classical
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_isNMFactorization_nonnegRank hA
  let k := nonnegRank A
  let S : Fin n → Finset (Fin k) := fun i ↦ Finset.univ.filter fun r : Fin k ↦ 0 < U i r
  have hnot_sub : ∀ ⦃i j : Fin n⦄, i ≠ j → ¬ S i ⊆ S j := by
    intro i j hij hsub
    have hpos : 0 < (U * Vᵀ) i j := by
      rw [← hUV]
      exact hoff i j hij
    rw [Matrix.mul_apply] at hpos
    obtain ⟨r, hr⟩ : ∃ r : Fin k, 0 < U i r * V j r := by
      by_contra hall
      push Not at hall
      have hsum : ∑ r : Fin k, U i r * Vᵀ r j ≤ 0 :=
        Finset.sum_nonpos fun r _ ↦ by simpa [Matrix.transpose_apply] using hall r
      linarith
    have hUr : 0 < U i r := lt_of_le_of_ne (hU i r) (left_ne_zero_of_mul hr.ne').symm
    have hVr : 0 < V j r := lt_of_le_of_ne (hV j r) (right_ne_zero_of_mul hr.ne').symm
    have hrSi : r ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hUr⟩
    have hUjr : 0 < U j r := (Finset.mem_filter.mp (hsub hrSi)).2
    have hdiag_pos : 0 < A j j := by
      rw [hUV, Matrix.mul_apply]
      refine Finset.sum_pos' (fun r' _ ↦ mul_nonneg (hU j r') (hV j r')) ⟨r, Finset.mem_univ r, ?_⟩
      simp only [Matrix.transpose_apply]
      exact mul_pos hUjr hVr
    linarith [hdiag j]
  have hS_inj : Function.Injective S := by
    intro i j hEq
    by_contra hij
    exact hnot_sub hij (hEq ▸ Finset.Subset.refl _)
  let 𝒜 : Finset (Finset (Fin k)) := Finset.univ.image S
  have h𝒜_anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin k))) := by
    intro s hs t ht hne hsub
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg S h)
    exact hnot_sub hij hsub
  have hsperner : 𝒜.card ≤ (Fintype.card (Fin k)).choose (Fintype.card (Fin k) / 2) :=
    h𝒜_anti.sperner
  have hcard : 𝒜.card = n := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
  rw [hcard, Fintype.card_fin] at hsperner
  exact Nat.sInf_le hsperner

/-- If `A ∈ 𝒮_n^+` has zero diagonal and positive off-diagonal entries, then
`min {k : n ≤ choose k (k / 2)} ≤ st_+(A)`. -/
theorem le_sntRank_of_diag_eq_zero_of_offDiag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSymmNonneg A) (hdiag : ∀ i, A i i = 0)
    (hoff : ∀ i j, i ≠ j → 0 < A i j) :
    sInf {k : ℕ | n ≤ Nat.choose k (k / 2)} ≤ sntRank A :=
  (beasleyLaffey_le_nonnegRank hA.2 hdiag hoff).trans (nonnegRank_le_sntRank hA)

private theorem sInf_four_le_choose_mid :
    sInf {k : ℕ | 4 ≤ Nat.choose k (k / 2)} = 4 := by
  apply le_antisymm (Nat.sInf_le (by decide))
  refine le_csInf ⟨4, by decide⟩ fun k hk ↦ ?_
  by_contra hlt
  push Not at hlt
  interval_cases k <;> simp_all

/-- Every `A ∈ 𝒮_4^+` with zero diagonal and positive off-diagonal entries satisfies
`rk_+(A) = 4`. -/
theorem nonnegRank_eq_four_of_fin_four_zero_diag {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSymmNonneg A) (hdiag : ∀ i, A i i = 0)
    (hoff : ∀ i j, i ≠ j → 0 < A i j) :
    nonnegRank A = 4 := by
  have hlow : 4 ≤ nonnegRank A := by
    simpa [sInf_four_le_choose_mid] using beasleyLaffey_le_nonnegRank hA.2 hdiag hoff
  have hhigh : nonnegRank A ≤ 4 :=
    (nonnegRank_le_sntRank hA).trans ((sntRank_le_card hA).trans_eq (Fintype.card_fin 4))
  omega

/-- Every `A ∈ 𝒮_4^+` with zero diagonal and positive off-diagonal entries satisfies
`st_+(A) = 4`. -/
theorem sntRank_eq_four_of_fin_four_zero_diag {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSymmNonneg A) (hdiag : ∀ i, A i i = 0)
    (hoff : ∀ i j, i ≠ j → 0 < A i j) :
    sntRank A = 4 := by
  have hlow : 4 ≤ sntRank A := by
    simpa [sInf_four_le_choose_mid] using
      le_sntRank_of_diag_eq_zero_of_offDiag_pos hA hdiag hoff
  have hhigh : sntRank A ≤ 4 := (sntRank_le_card hA).trans_eq (Fintype.card_fin 4)
  omega

/-- Every `4 × 4` symmetric nonnegative matrix with zero diagonal and positive off-diagonal
entries has `rk_+(A) = st_+(A) = 4`. -/
theorem sntRank_eq_four_of_hollow_pos {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSymmNonneg A) (hdiag : ∀ i, A i i = 0) (hoff : ∀ i j, i ≠ j → 0 < A i j) :
    nonnegRank A = 4 ∧ sntRank A = 4 :=
  ⟨nonnegRank_eq_four_of_fin_four_zero_diag hA hdiag hoff,
   sntRank_eq_four_of_fin_four_zero_diag hA hdiag hoff⟩

/-- Any Euclidean distance matrix `A(x_1, ..., x_n)` with `n ≥ 3` and pairwise distinct parameters
has ordinary rank `3`. -/
theorem rank_edm_of_injective_eq_three {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    (edmMatrix x).rank = 3 := by
  apply le_antisymm
  · let L : Matrix (Fin n) (Fin 3) ℝ :=
      Matrix.of fun i k ↦ if k = 0 then (x i) ^ 2 else if k = 1 then x i else 1
    let R : Matrix (Fin 3) (Fin n) ℝ :=
      Matrix.of fun k j ↦ if k = 0 then 1 else if k = 1 then -2 * x j else (x j) ^ 2
    have hLR : edmMatrix x = L * R := by
      ext i j
      simp only [edmMatrix_apply, L, R, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.isValue, ↓reduceIte, Fin.reduceEq]
      ring
    calc
      (edmMatrix x).rank = (L * R).rank := by rw [hLR]
      _ ≤ L.rank := Matrix.rank_mul_le_left L R
      _ ≤ Fintype.card (Fin 3) := Matrix.rank_le_card_width L
      _ = 3 := Fintype.card_fin 3
  · let idx : Fin 3 → Fin n := fun k ↦ ⟨k.1, by omega⟩
    have hidx_inj : Function.Injective idx := fun a b hab ↦
      Fin.ext (by simpa [idx] using congrArg Fin.val hab)
    have hdet : ((edmMatrix x).submatrix idx idx).det ≠ 0 := by
      have h01 : x (idx 0) - x (idx 1) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ by have := hidx_inj (hx h); simp at this
      have h02 : x (idx 0) - x (idx 2) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ by have := hidx_inj (hx h); simp at this
      have h12 : x (idx 1) - x (idx 2) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ by have := hidx_inj (hx h); simp at this
      have hdet_eq : ((edmMatrix x).submatrix idx idx).det =
          2 * (x (idx 0) - x (idx 1)) ^ 2 * (x (idx 0) - x (idx 2)) ^ 2 *
            (x (idx 1) - x (idx 2)) ^ 2 := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.submatrix_apply, edmMatrix_apply, Fin.isValue, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        ring
      rw [hdet_eq]
      positivity
    have hsub_rk : ((edmMatrix x).submatrix idx idx).rank ≤ (edmMatrix x).rank :=
      Matrix.rank_submatrix_le (edmMatrix x) idx idx
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hsub_rk
    exact hsub_rk

/-- Bukovšek–Šmigoc linear upper bound: for every `n : ℕ`,
`st_+(A(1, ..., n)) ≤ (n + 1) / 2 + 2`. -/
theorem sntRank_edm_nat_half_le (n : ℕ) :
    sntRank (edmMatrix fun i : Fin n ↦ (i.1 + 1 : ℝ)) ≤ (n + 1) / 2 + 2 := by
  let m : ℕ := (n + 1) / 2
  have hle_2m : n ≤ 2 * m := by omega
  let f : Fin n → Fin (2 * m) := fun i ↦ ⟨i.1, by omega⟩
  have hsub : sntRank (edmMatrix fun i : Fin n ↦ (i.1 + 1 : ℝ)) ≤
      sntRank (edmMatrix fun i : Fin (2 * m) ↦ (i.1 + 1 : ℝ)) := by
    have hcomp : (fun i : Fin n ↦ (i.1 + 1 : ℝ)) =
        (fun i : Fin (2 * m) ↦ (i.1 + 1 : ℝ)) ∘ f := by
      ext i; rfl
    rw [hcomp]
    exact sntRank_edmMatrix_submatrix_le _ f
  suffices h2m : sntRank (edmMatrix fun i : Fin (2 * m) ↦ (i.1 + 1 : ℝ)) ≤ m + 2 from
    hsub.trans h2m
  rcases eq_or_ne m 0 with hm | hm
  · have hM0 : (edmMatrix fun i : Fin (2 * m) ↦ (i.1 + 1 : ℝ)) = 0 := by
      ext i j; exact absurd i.2 (by omega)
    rw [hM0, sntRank_zero]
    exact Nat.zero_le _
  · let u : Fin m → ℝ := fun k ↦ (2 * (m : ℝ) - 1 - 2 * (k.1 : ℝ)) / 2
    let y : Fin m ⊕ Fin m → ℝ := Sum.elim (fun k ↦ -u k) u
    have hshift : edmMatrix (fun i : Fin (2 * m) ↦ (i.1 + 1 : ℝ)) =
        edmMatrix (fun i : Fin (2 * m) ↦ (i.1 + 1 : ℝ) - ((m : ℝ) + 1 / 2)) := by
      have := edmMatrix_add_const (fun i : Fin (2 * m) ↦ (i.1 + 1 : ℝ)) (-((m : ℝ) + 1 / 2))
      simp [sub_eq_add_neg] at this ⊢
    have hre : sntRank (edmMatrix fun i : Fin (2 * m) ↦ (i.1 + 1 : ℝ)) =
        sntRank (edmMatrix y) := by
      rw [hshift, ← sntRank_edmMatrix_reindex (foldHalfEquiv' m).symm]
      congr 2
      ext s
      rcases s with k | k
      · simp only [Function.comp_apply, Equiv.symm_symm, foldHalfEquiv', Equiv.coe_fn_mk,
          Sum.elim_inl, y, u]
        ring
      · simp only [Function.comp_apply, Equiv.symm_symm, foldHalfEquiv', Equiv.coe_fn_mk,
          Sum.elim_inr, y, u]
        have hcast : ((2 * m - 1 - k.1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 - (k.1 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [hcast]
        ring
    let B : Matrix (Fin m ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ := Matrix.of fun s r ↦
      match s, r with
      | Sum.inl _, Sum.inl 0 => 0
      | Sum.inl k, Sum.inl 1 => u k
      | Sum.inl k, Sum.inr j => if k = j then 1 else 0
      | Sum.inr k, Sum.inl 0 => u k
      | Sum.inr _, Sum.inl 1 => 0
      | Sum.inr k, Sum.inr j => if k = j then 1 else 0
    let C : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ :=
      Matrix.fromBlocks !![(0 : ℝ), 4; 4, 0] 0 0 (edmMatrix u)
    have hu_nonneg : ∀ k : Fin m, 0 ≤ u k := fun k ↦ by
      have : 2 * k.1 + 1 ≤ 2 * m := by omega
      have hcast : (2 * (k.1 : ℝ) + 1) ≤ 2 * (m : ℝ) := by exact_mod_cast this
      dsimp [u]
      linarith
    have hB : B.IsEntrywiseNonneg := by
      rintro (k | k) (b | j)
      · fin_cases b <;> simp [B, hu_nonneg]
      · simp only [B, Matrix.of_apply]; split_ifs <;> norm_num
      · fin_cases b <;> simp [B, hu_nonneg]
      · simp only [B, Matrix.of_apply]; split_ifs <;> norm_num
    have hC0 : IsSymmNonneg (!![(0 : ℝ), 4; 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨by ext a c; fin_cases a <;> fin_cases c <;> rfl,
       by intro a c; fin_cases a <;> fin_cases c <;> norm_num⟩
    have hC : IsSymmNonneg C :=
      IsSymmNonneg.fromBlocks_diag hC0 (isSymmNonneg_edmMatrix u)
    let e : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
      (Equiv.sumComm (Fin 2) (Fin m)).trans finSumFinEquiv
    refine hre ▸ sntRank_le_of_hasSNTrifactorization
      ⟨B.submatrix id e.symm, C.submatrix e.symm e.symm,
        isEntrywiseNonneg_submatrix hB id e.symm, hC.submatrix e.symm, ?_⟩
    have htri : B.submatrix id e.symm * C.submatrix e.symm e.symm * (B.submatrix id e.symm)ᵀ =
        B * C * Bᵀ := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      rw [e.symm.sum_comp fun x ↦ (∑ z, B a (e.symm z) * C (e.symm z) x) * B b x]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [e.symm.sum_comp fun z ↦ B a z * C z x]
    rw [htri]
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, B, C, Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, add_zero,
        zero_add, mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        edmMatrix_apply, y, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, B, C, Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, add_zero,
        zero_add, mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        edmMatrix_apply, y, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, B, C, Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, add_zero,
        zero_add, mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        edmMatrix_apply, y, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, B, C, Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, add_zero,
        zero_add, mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        edmMatrix_apply, y, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- For every `b > 0`, the `4 × 4` symmetric nonnegative matrix
`B = [[0, 1, 1, b], [1, 0, 4/b, 1], [1, 4/b, 0, 1], [b, 1, 1, 0]]`
satisfies `rk(B) = 3` and `st_+(B) = 4`. -/
theorem example_4_8_rank_and_sntRank {b : ℝ} (hb : 0 < b) :
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 1, b; 1, 0, 4 / b, 1; 1, 4 / b, 0, 1; b, 1, 1, 0]
    IsSymmNonneg B ∧ B.rank = 3 ∧ sntRank B = 4 := by
  intro B
  have hB_symm : IsSymmNonneg B := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact zero_le_one | exact hb.le | exact div_nonneg (by norm_num) hb.le
  have hdiag : ∀ i, B i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hoff : ∀ i j, i ≠ j → 0 < B i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact zero_lt_one | exact hb | exact div_pos (by norm_num) hb
  have hsnt : sntRank B = 4 := sntRank_eq_four_of_fin_four_zero_diag hB_symm hdiag hoff
  have hrk_ge : 3 ≤ B.rank := by
    let r : Fin 3 → Fin 4 := ![0, 1, 2]
    have hdet : (B.submatrix r r).det ≠ 0 := by
      have hdet_eq : (B.submatrix r r).det = 8 / b := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply, r, B]
        ring
      rw [hdet_eq]
      exact div_ne_zero (by norm_num) hb.ne'
    simpa [Matrix.rank_of_det_ne_zero hdet] using Matrix.rank_submatrix_le B r r
  have hrk_le : B.rank ≤ 3 := by
    rw [(Matrix.rank_transpose B).symm, Matrix.rank_eq_finrank_span_cols]
    let S : Set (Fin 4 → ℝ) := {B.row 0, B.row 1, B.row 2}
    have hspan : Submodule.span ℝ (Set.range Bᵀ.col) ≤ Submodule.span ℝ S := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have hcol : Bᵀ.col i = B.row i := rfl
      rw [hcol]
      fin_cases i
      · exact Submodule.subset_span (by simp [S])
      · exact Submodule.subset_span (by simp [S])
      · exact Submodule.subset_span (by simp [S])
      · have hrel : B.row ⟨3, by decide⟩ = (b / 2) • B.row 1 + (b / 2) • B.row 2 - B.row 0 := by
          ext j
          fin_cases j <;> simp [B, hb.ne'] <;> field_simp [hb.ne'] <;> ring
        rw [hrel]
        exact Submodule.sub_mem _
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))))
          (Submodule.subset_span (by simp [S]))
    have hfin : Module.finrank ℝ (Submodule.span ℝ S) ≤ 3 := by
      have hcard : ({B.row 0, B.row 1, B.row 2} : Finset (Fin 4 → ℝ)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      have hcoe : (({B.row 0, B.row 1, B.row 2} : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) = S := by
        simp [S]
      rw [← hcoe]
      exact (finrank_span_finset_le_card _).trans hcard
    exact (Submodule.finrank_mono hspan).trans hfin
  refine ⟨hB_symm, ?_, hsnt⟩
  omega

end Papers.arxiv_2607_27037
