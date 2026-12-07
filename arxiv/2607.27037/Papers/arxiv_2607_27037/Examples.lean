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

public import Papers.arxiv_2607_27037.BlockRank

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Explicit Matrix Examples and Remarks for SNT-Rank

This module formalizes all explicit matrix examples and remarks from Sections 2, 3, and 4 of
Bharat Pratap Chauhan and Projesh Nath Choudhury, *SNT-Rank: Kronecker Products and Euclidean
Distance Matrices* (`arXiv:2607.27037`).

## Main declarations

* `Papers.arxiv_2607_27037.example26A1`, `Papers.arxiv_2607_27037.example26A2`,
  `Papers.arxiv_2607_27037.example_2_6`:
  Example 2.6, achieving `rk(A) < rk_+(A) < st_+(A) < cp(A)`.
* `Papers.arxiv_2607_27037.example29A`, `Papers.arxiv_2607_27037.example_2_9`:
  Example 2.9, showing `rk(A) = 3` and `rk_+(A) = st_+(A) = 5` for the `6 × 6` linear Euclidean
  distance matrix `A(1, 2, 3, 4, 5, 6)`.
* `Papers.arxiv_2607_27037.example211M`, `Papers.arxiv_2607_27037.example211A`,
  `Papers.arxiv_2607_27037.example_2_11`, `Papers.arxiv_2607_27037.remark_after_example_2_11`:
  Example 2.12 (`st_+(M) = 3` for `M = A * Aᵀ`) and Remark 2.13 (`st_+(A₂^2) = 3`).
* `Papers.arxiv_2607_27037.example_2_14`, `Papers.arxiv_2607_27037.example216A`,
  `Papers.arxiv_2607_27037.example216X`, `Papers.arxiv_2607_27037.example_2_16`:
  Examples 2.16 and 2.18, showing `st_+(X * A * Xᵀ) < st_+(A)` even when `rk(X * A * Xᵀ) = rk(A)
  = 3`.
* `Papers.arxiv_2607_27037.example31A1`, `Papers.arxiv_2607_27037.example31A2`,
  `Papers.arxiv_2607_27037.example_3_1`, `Papers.arxiv_2607_27037.example_3_3`,
  `Papers.arxiv_2607_27037.example35A1`, `Papers.arxiv_2607_27037.example35A2`,
  `Papers.arxiv_2607_27037.example_3_5`:
  Examples 3.1, 3.3, and 3.7 on Kronecker and Hadamard products.
* `Papers.arxiv_2607_27037.example48B`, `Papers.arxiv_2607_27037.example_4_8`:
  Example 4.8, constructing `n × n` matrices with `rk(A) = n - 1` and `st_+(A) = n` for all
  `n ≥ 4`.

## Source correspondence

Corresponds to `SNT-rank-v4.tex` (`arXiv:2607.27037`), Sections 2–4:
* Example 2.6 (lines 299–335): `example26A1`, `example26A2`, `example_2_6`.
* Example 2.9 (lines 378–413): `example29A`, `example_2_9`.
* Example 2.12 (lines 512–557) & Remark 2.13 (lines 560–573): `example211M`, `example211A`,
  `example_2_11`, `remark_after_example_2_11`.
* Example 2.16 (lines 635–663) & Example 2.18 (lines 712–754): `example_2_14`, `example216A`,
  `example216X`, `example_2_16`.
* Examples 3.1 (lines 806–834), 3.3 (lines 841–867), and 3.7 (lines 939–955): `example31A1`,
  `example31A2`, `example_3_1`, `example_3_3`, `example35A1`, `example35A2`, `example_3_5`.
* Example 4.8 (lines 1429–1438): `example48B`, `example_4_8`.
-/

public section

namespace Papers.arxiv_2607_27037

open Matrix
open scoped Kronecker

/-! ### 1. Example 2.6 -/

/-- First block `A₁` of Example 2.6. -/
def example26A1 (a b c d e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, b, 0, 0;
     b, 0, c, 0;
     0, c, 0, d;
     0, 0, d, e]

/-- Second block `A₂` of Example 2.6. -/
def example26A2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 2, 2;
     1, 0, 1, 2;
     2, 1, 0, 1;
     2, 2, 1, 1]

/-- For strictly positive parameters, `example26A1 a b c d e` is symmetric and entrywise
nonnegative. -/
theorem example26A1_isSymmNonneg {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    IsSymmNonneg (example26A1 a b c d e) :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
   fun i j ↦ by
     fin_cases i <;> fin_cases j <;> simp [example26A1, ha.le, hb.le, hc.le, hd.le, he.le]⟩

/-- The constant block `example26A2` is symmetric and entrywise nonnegative. -/
theorem example26A2_isSymmNonneg : IsSymmNonneg example26A2 :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
   fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [example26A2]⟩

/-- When `b^2 d^2 = a c^2 e` with `a, c > 0`, `example26A1 a b c d e` has rank `3`. -/
theorem example26A1_rank {a b c d e : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hrel : b ^ 2 * d ^ 2 = a * c ^ 2 * e) :
    (example26A1 a b c d e).rank = 3 := by
  apply le_antisymm
  · let L : Matrix (Fin 4) (Fin 3) ℝ :=
      !![a, b, 0;
         b, 0, c;
         0, c, 0;
         0, 0, d]
    let R : Matrix (Fin 3) (Fin 4) ℝ :=
      !![1, 0, 0, -(b * d) / (a * c);
         0, 1, 0, d / c;
         0, 0, 1, (b ^ 2 * d) / (a * c ^ 2)]
    refine rank_le_of_eq_mul_fin L R ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example26A1, L, R, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [ha.ne', hc.ne'] <;>
      linarith
  · refine le_rank_of_det_submatrix_fin_three ![0, 1, 2] ![0, 1, 2] (by decide) (by decide) ?_
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix_apply, example26A1, ha.ne', hc.ne']

/-- For positive `a, b, c, d, e`, `example26A1 a b c d e` has nonnegative rank `4` and SNT-rank
`4`. -/
theorem example26A1_nonnegRank_and_sntRank {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    nonnegRank (example26A1 a b c d e) = 4 ∧ sntRank (example26A1 a b c d e) = 4 := by
  have hsymm := example26A1_isSymmNonneg ha hb hc hd he
  have hind : PairwiseIndependentEntries (example26A1 a b c d e) 4 ![0, 1, 2, 3] ![0, 2, 1, 3] := by
    refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · fin_cases t <;> simp [example26A1, ha, hc, he]
    · fin_cases s <;> fin_cases t <;> first
        | exact absurd (by decide) hst
        | refine ⟨?_, by simp [example26A1]⟩
      all_goals
        first
        | simpa [example26A1] using mul_pos ha hc
        | simpa [example26A1] using mul_pos ha he
        | simpa [example26A1] using mul_pos hc ha
        | simpa [example26A1] using mul_pos hc hc
        | simpa [example26A1] using mul_pos hc he
        | simpa [example26A1] using mul_pos he ha
        | simpa [example26A1] using mul_pos he hc
  have h4 : 4 ≤ nonnegRank (example26A1 a b c d e) :=
    le_nonnegRank_of_pairwiseIndependentEntries hsymm.2 hind
  have hle1 : nonnegRank (example26A1 a b c d e) ≤ sntRank (example26A1 a b c d e) :=
    nonnegRank_le_sntRank hsymm
  have hle2 : sntRank (example26A1 a b c d e) ≤ 4 :=
    (sntRank_le_card hsymm).trans_eq (Fintype.card_fin 4)
  refine ⟨?_, ?_⟩ <;> omega

/-- The `4 × 4` block `example26A2` satisfies `rk(A₂) = rk_+(A₂) = 3`. -/
theorem example26A2_rank_and_nonnegRank :
    example26A2.rank = 3 ∧ nonnegRank example26A2 = 3 := by
  let U : Matrix (Fin 4) (Fin 3) ℝ :=
    !![1, 2, 0;
       0, 1, 1;
       1, 0, 1;
       2, 1, 0]
  let V : Matrix (Fin 4) (Fin 3) ℝ :=
    !![1, 0, 1;
       1, 0, 0;
       0, 1, 0;
       0, 1, 1]
  have hUV : example26A2 = U * Vᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example26A2, U, V, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hU : U.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [U]
  have hV : V.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [V]
  have hrk_le : example26A2.rank ≤ 3 := rank_le_of_eq_mul_fin U Vᵀ hUV
  have hrkplus_le : nonnegRank example26A2 ≤ 3 :=
    nonnegRank_le_of_hasNMFactorization ⟨U, V, hU, hV, hUV⟩
  have hrk_ge : 3 ≤ example26A2.rank := by
    refine le_rank_of_det_submatrix_fin_three ![0, 1, 2] ![0, 1, 2] (by decide) (by decide) ?_
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, example26A2, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hle : example26A2.rank ≤ nonnegRank example26A2 :=
    rank_le_nonnegRank example26A2_isSymmNonneg.2
  refine ⟨?_, ?_⟩ <;> omega

/-- The `4 × 4` block `example26A2` is not positive semidefinite and hence has `cp(A₂) = ⊤`. -/
theorem example26A2_not_posSemidef_and_cpRank :
    ¬ example26A2.PosSemidef ∧ cpRank example26A2 = ⊤ := by
  have hnot : ¬ example26A2.PosSemidef := by
    intro hpsd
    have h0 := hpsd.2 (Finsupp.equivFunOnFinite.symm ![-1, 2, 0, 0])
    simp [Finsupp.sum_fintype, Fin.sum_univ_four, example26A2] at h0
    norm_num at h0
  refine ⟨hnot, cpRank_eq_top_of_not_isCompletelyPositive fun ⟨k, hk⟩ ↦ hnot hk.posSemidef⟩

/-- Pure real-algebra inconsistency for the normalized coordinates of a hypothetical `4 × 3`
SN-trifactorization of `example26A2`. -/
private lemma example26A2_real_system_false
    {x₁ x₂ x₃ y₃ w₁ w₂ z₃ t₃ c₃₃ u₃ v₃ : ℝ}
    (hx1_nonneg : 0 ≤ x₁) (hx2_nonneg : 0 ≤ x₂)
    (hy3_nonneg : 0 ≤ y₃)
    (hw1_nonneg : 0 ≤ w₁) (hw2_nonneg : 0 ≤ w₂)
    (hz3_nonneg : 0 ≤ z₃) (ht3_nonneg : 0 ≤ t₃)
    (hc33_nonneg : 0 ≤ c₃₃)
    (h10_norm : x₂ + x₃ = 1) (h20_norm : x₁ + y₃ = 2)
    (h13_norm : w₂ + z₃ = 2) (h23_norm : w₁ + t₃ = 1)
    (hprop : x₃ * t₃ = y₃ * z₃)
    (h00_norm : 2 * x₁ + 2 * x₂ * y₃ + c₃₃ * u₃ ^ 2 = 1)
    (h33_norm : 4 * w₁ + 2 * w₂ * t₃ + c₃₃ * v₃ ^ 2 = 1) :
    False := by
  have hsq_u : 0 ≤ c₃₃ * u₃ ^ 2 := by positivity
  have hsq_v : 0 ≤ c₃₃ * v₃ ^ 2 := by positivity
  have hx3_le : x₃ ≤ 1 := by linarith only [h10_norm, hx2_nonneg]
  have hy3_le : y₃ ≤ 2 := by linarith only [h20_norm, hx1_nonneg]
  have hz3_le : z₃ ≤ 2 := by linarith only [h13_norm, hw2_nonneg]
  have ht3_le : t₃ ≤ 1 := by linarith only [h23_norm, hw1_nonneg]
  have h2x1 : 2 * x₁ + 2 * x₂ * y₃ = 4 - 2 * x₃ * y₃ := by
    linear_combination 2 * h20_norm + (2 * y₃) * h10_norm
  have h4w1 : 4 * w₁ + 2 * w₂ * t₃ = 4 - 2 * z₃ * t₃ := by
    linear_combination 4 * h23_norm + (2 * t₃) * h13_norm
  have hy3_ge : 3 / 2 ≤ y₃ := by
    have hxy_ge : 3 / 2 ≤ x₃ * y₃ := by linarith only [h2x1, h00_norm, hsq_u]
    nlinarith only [hxy_ge, hx3_le, hy3_nonneg]
  have hz3_ge : 3 / 2 ≤ z₃ := by
    have hzt_ge : 3 / 2 ≤ z₃ * t₃ := by linarith only [h4w1, h33_norm, hsq_v]
    nlinarith only [hzt_ge, ht3_le, hz3_nonneg]
  have hxt_le : x₃ * t₃ ≤ 1 := by nlinarith only [hx3_le, ht3_le, ht3_le, ht3_nonneg]
  have hyz_ge : 9 / 4 ≤ y₃ * z₃ := by nlinarith only [hy3_ge, hz3_ge]
  linarith only [hxt_le, hyz_ge, hprop]

/-- The `4 × 4` block `example26A2` satisfies `st_+(A₂) = 4`. -/
theorem example26A2_sntRank : sntRank example26A2 = 4 := by
  have hsymm := example26A2_isSymmNonneg
  have hsnt_le : sntRank example26A2 ≤ 4 := (sntRank_le_card hsymm).trans_eq (Fintype.card_fin 4)
  have hsnt_ge : 3 ≤ sntRank example26A2 :=
    example26A2_rank_and_nonnegRank.1 ▸ rank_le_sntRank hsymm
  suffices hne3 : sntRank example26A2 ≠ 3 by omega
  intro hsnt3
  obtain ⟨B, C, hB, hC, hBCB⟩ := exists_isSNTrifactorization_sntRank hsymm
  generalize hk : sntRank example26A2 = k at B C hBCB
  have hk3 : k = 3 := hk.symm.trans hsnt3
  subst hk3
  obtain ⟨r₁, r₂, r₃, hr12, hr13, hr23, _, hB1r1, hB1r2, hB1r3, hB2r1, hB2r2, hB2r3,
    hCr1r1, hCr2r2, hCr1r2⟩ :=
    snt_fin3_row12_support example26A2_rank_and_nonnegRank.1 rfl rfl
      (by norm_num [example26A2]) hB hC hBCB
  have hentry : ∀ i j : Fin 4,
      example26A2 i j = ∑ r : Fin 3, ∑ s : Fin 3, B i r * C r s * B j s := by
    intro i j; rw [hBCB]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hsum3 : ∀ f : Fin 3 → ℝ, ∑ r : Fin 3, f r = f r₁ + f r₂ + f r₃ := fun f ↦ by
    fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> first
      | exact absurd rfl hr12
      | exact absurd rfl hr13
      | exact absurd rfl hr23
      | simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals ring
  set p₁ := B 1 r₁
  set p₂ := B 2 r₂
  set c₁₂ := C r₁ r₂
  set c₁₃ := C r₁ r₃
  set c₂₃ := C r₂ r₃
  set c₃₃ := C r₃ r₃
  set u₁ := B 0 r₁
  set u₂ := B 0 r₂
  set u₃ := B 0 r₃
  set v₁ := B 3 r₁
  set v₂ := B 3 r₂
  set v₃ := B 3 r₃
  have hC21 : C r₂ r₁ = c₁₂ := (hC.1.apply r₂ r₁).symm
  have hC31 : C r₃ r₁ = c₁₃ := (hC.1.apply r₃ r₁).symm
  have hC32 : C r₃ r₂ = c₂₃ := (hC.1.apply r₃ r₂).symm
  have heq12 : p₁ * c₁₂ * p₂ = 1 := by
    have h := hentry 1 2; simp only [hsum3] at h
    rw [hB1r2, hB1r3, hB2r1, hB2r3, hCr1r1] at h; change (1 : ℝ) = _ at h; linarith
  have heq10 : p₁ * (c₁₂ * u₂ + c₁₃ * u₃) = 1 := by
    have h := hentry 1 0; simp only [hsum3] at h
    rw [hB1r2, hB1r3, hCr1r1] at h; change (1 : ℝ) = _ at h; linarith
  have heq13 : p₁ * (c₁₂ * v₂ + c₁₃ * v₃) = 2 := by
    have h := hentry 1 3; simp only [hsum3] at h
    rw [hB1r2, hB1r3, hCr1r1] at h; change (2 : ℝ) = _ at h; linarith
  have heq20 : p₂ * (c₁₂ * u₁ + c₂₃ * u₃) = 2 := by
    have h := hentry 2 0; simp only [hsum3] at h
    rw [hB2r1, hB2r3, hCr2r2, hC21] at h; change (2 : ℝ) = _ at h; linarith
  have heq23 : p₂ * (c₁₂ * v₁ + c₂₃ * v₃) = 1 := by
    have h := hentry 2 3; simp only [hsum3] at h
    rw [hB2r1, hB2r3, hCr2r2, hC21] at h; change (1 : ℝ) = _ at h; linarith
  have heq00 : 2 * c₁₂ * u₁ * u₂ + 2 * c₁₃ * u₁ * u₃ + 2 * c₂₃ * u₂ * u₃ + c₃₃ * u₃ ^ 2 = 1 := by
    have h := hentry 0 0; simp only [hsum3] at h
    rw [hCr1r1, hCr2r2, hC21, hC31, hC32] at h; change (1 : ℝ) = _ at h; linarith
  have heq33 : 2 * c₁₂ * v₁ * v₂ + 2 * c₁₃ * v₁ * v₃ + 2 * c₂₃ * v₂ * v₃ + c₃₃ * v₃ ^ 2 = 1 := by
    have h := hentry 3 3; simp only [hsum3] at h
    rw [hCr1r1, hCr2r2, hC21, hC31, hC32] at h; change (1 : ℝ) = _ at h; linarith
  set x₁ := p₂ * c₁₂ * u₁
  set x₂ := p₁ * c₁₂ * u₂
  set x₃ := p₁ * c₁₃ * u₃
  set y₃ := p₂ * c₂₃ * u₃
  set w₁ := p₂ * c₁₂ * v₁
  set w₂ := p₁ * c₁₂ * v₂
  set z₃ := p₁ * c₁₃ * v₃
  set t₃ := p₂ * c₂₃ * v₃
  have h10_norm : x₂ + x₃ = 1 := by linear_combination heq10
  have h20_norm : x₁ + y₃ = 2 := by linear_combination heq20
  have h13_norm : w₂ + z₃ = 2 := by linear_combination heq13
  have h23_norm : w₁ + t₃ = 1 := by linear_combination heq23
  have hprop : x₃ * t₃ = y₃ * z₃ := by dsimp only [x₃, y₃, z₃, t₃]; ring
  have h_u1_coeff : p₂ * c₁₂ - c₁₂ * u₂ - c₁₃ * u₃ = 0 :=
    mul_left_cancel₀ hB1r1.ne' (by linear_combination heq12 - heq10)
  have h00_norm : 2 * x₁ + 2 * x₂ * y₃ + c₃₃ * u₃ ^ 2 = 1 := by
    dsimp only [x₁, x₂, y₃]
    linear_combination heq00 + (2 * u₁) * h_u1_coeff + (2 * c₂₃ * u₂ * u₃) * heq12
  have h_v1_coeff : 2 * p₂ * c₁₂ - c₁₂ * v₂ - c₁₃ * v₃ = 0 :=
    mul_left_cancel₀ hB1r1.ne' (by linear_combination 2 * heq12 - heq13)
  have h33_norm : 4 * w₁ + 2 * w₂ * t₃ + c₃₃ * v₃ ^ 2 = 1 := by
    dsimp only [w₁, w₂, t₃]
    linear_combination heq33 + (2 * v₁) * h_v1_coeff + (2 * c₂₃ * v₂ * v₃) * heq12
  exact example26A2_real_system_false
    (mul_nonneg (mul_nonneg hB2r2.le hCr1r2.le) (hB 0 r₁))
    (mul_nonneg (mul_nonneg hB1r1.le hCr1r2.le) (hB 0 r₂))
    (mul_nonneg (mul_nonneg hB2r2.le (hC.2 r₂ r₃)) (hB 0 r₃))
    (mul_nonneg (mul_nonneg hB2r2.le hCr1r2.le) (hB 3 r₁))
    (mul_nonneg (mul_nonneg hB1r1.le hCr1r2.le) (hB 3 r₂))
    (mul_nonneg (mul_nonneg hB1r1.le (hC.2 r₁ r₃)) (hB 3 r₃))
    (mul_nonneg (mul_nonneg hB2r2.le (hC.2 r₂ r₃)) (hB 3 r₃))
    (hC.2 r₃ r₃)
    h10_norm h20_norm h13_norm h23_norm hprop h00_norm h33_norm

/-- For `A = A₁ ⊕ A₂` with `a, b, c, d, e > 0` and `b^2 d^2 = a c^2 e`, all rank inequalities
are strict: `rk(A) < rk_+(A) < st_+(A) < cp(A)`. -/
theorem example_2_6 {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hrel : b ^ 2 * d ^ 2 = a * c ^ 2 * e) :
    let A := Matrix.fromBlocks (example26A1 a b c d e) 0 0 example26A2
    IsSymmNonneg A ∧ A.rank = 6 ∧ nonnegRank A = 7 ∧ sntRank A = 8 ∧ cpRank A = ⊤ ∧
      A.rank < nonnegRank A ∧ nonnegRank A < sntRank A ∧ (sntRank A : ℕ∞) < cpRank A := by
  intro A
  have hA1 := example26A1_isSymmNonneg ha hb hc hd he
  have hA2 := example26A2_isSymmNonneg
  have hA : IsSymmNonneg A := IsSymmNonneg.fromBlocks_diag hA1 hA2
  have hrk : A.rank = 6 := by
    dsimp [A]
    rw [rank_fromBlocks_diag, example26A1_rank ha hc hrel, example26A2_rank_and_nonnegRank.1]
  have hrkplus : nonnegRank A = 7 := by
    dsimp [A]
    rw [nonnegRank_fromBlocks_diag hA1.2 hA2.2,
      (example26A1_nonnegRank_and_sntRank ha hb hc hd he).1,
      example26A2_rank_and_nonnegRank.2]
  have hsnt : sntRank A = 8 := by
    dsimp [A]; rw [sntRank_fromBlocks_eq hA1 hA2,
      (example26A1_nonnegRank_and_sntRank ha hb hc hd he).2, example26A2_sntRank]
  have hcp : cpRank A = ⊤ := by
    refine cpRank_eq_top_of_not_isCompletelyPositive fun ⟨k, U, _, hUU⟩ ↦ ?_
    apply example26A2_not_posSemidef_and_cpRank.1
    have hA2_eq : example26A2 = U.submatrix Sum.inr id * (U.submatrix Sum.inr id)ᵀ := by
      ext i j; simpa [A, Matrix.mul_apply] using congr_fun (congr_fun hUU (Sum.inr i)) (Sum.inr j)
    rw [hA2_eq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (U.submatrix Sum.inr id)
  refine ⟨hA, hrk, hrkplus, hsnt, hcp, by omega, by omega, ?_⟩
  rw [hsnt, hcp]; exact ENat.natCast_lt_top 8

/-! ### 2. Example 2.9 -/

/-- The `6 × 6` linear Euclidean distance matrix `A(1, 2, 3, 4, 5, 6)` of Example 2.9. -/
def example29A : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2

/-- `example29A` is symmetric and entrywise nonnegative. -/
theorem example29A_isSymmNonneg : IsSymmNonneg example29A :=
  ⟨by ext i j; simp only [Matrix.transpose_apply, example29A, Matrix.of_apply]; ring,
   fun i j ↦ sq_nonneg _⟩

/-- `example29A` has rank `3`. -/
theorem example29A_rank : example29A.rank = 3 := by
  apply le_antisymm
  · let L : Matrix (Fin 6) (Fin 3) ℝ :=
      Matrix.of fun i k ↦ if k = 0 then (i.1 : ℝ) ^ 2 else if k = 1 then (i.1 : ℝ) else 1
    let R : Matrix (Fin 3) (Fin 6) ℝ :=
      Matrix.of fun k j ↦ if k = 0 then 1 else if k = 1 then -2 * (j.1 : ℝ) else (j.1 : ℝ) ^ 2
    refine rank_le_of_eq_mul_fin L R ?_
    ext i j; simp only [example29A, L, R, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring
  · refine le_rank_of_det_submatrix_fin_three ![0, 1, 2] ![0, 1, 2] (by decide) (by decide) ?_
    rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, example29A]; norm_num

/-- `example29A` admits an explicit width-`5` SN-trifactorization. -/
theorem example29A_sntRank_le_five : sntRank example29A ≤ 5 := by
  let B : Matrix (Fin 6) (Fin 5) ℝ :=
    !![5, 0, 1, 0, 0;
       3, 0, 0, 1, 0;
       1, 0, 0, 0, 1;
       0, 1, 0, 0, 1;
       0, 3, 0, 1, 0;
       0, 5, 1, 0, 0]
  let C : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 0, 0;
       1, 0, 0, 0, 0;
       0, 0, 0, 1, 4;
       0, 0, 1, 0, 1;
       0, 0, 4, 1, 0]
  have hB : B.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B]
  have hC : IsSymmNonneg C := ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C]⟩
  refine sntRank_le_of_hasSNTrifactorization ⟨B, C, hB, hC, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [example29A, B, C, Matrix.mul_apply, Fin.sum_univ_five, Fin.isValue,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one]; norm_num)

/-- `example29A` has nonnegative rank at least `5`. -/
theorem example29A_five_le_nonnegRank : 5 ≤ nonnegRank example29A := by
  have heq : example29A = edmMatrix (fun i : Fin 6 ↦ (i.1 : ℝ)) := by
    ext i j; rfl
  rw [heq]
  exact six_le_nonnegRank_edm_of_injective (by decide) fun a b hab ↦
    Fin.ext (Nat.cast_injective hab)

/-- The `6 × 6` linear Euclidean distance matrix `A(1, 2, 3, 4, 5, 6)` satisfies
`rk(A) = 3` and `rk_+(A) = st_+(A) = 5`, showing that `rk(A) = st_+(A)` fails for `n ≥ 4`. -/
theorem example_2_9 :
    IsSymmNonneg example29A ∧ example29A.rank = 3 ∧
      nonnegRank example29A = 5 ∧ sntRank example29A = 5 ∧
      example29A.rank < sntRank example29A := by
  have hsymm := example29A_isSymmNonneg; have hrk := example29A_rank
  have h5_le := example29A_five_le_nonnegRank; have hle := nonnegRank_le_sntRank hsymm
  have hsnt_le := example29A_sntRank_le_five
  refine ⟨hsymm, hrk, ?_, ?_, ?_⟩ <;> omega

/-! ### 4. Example 2.11 (`\label{example:rectangle_snt_rk}`) and Remark after Example 2.11 -/

/-- Symmetric `5 × 5` matrix `M = A * Aᵀ` in Example 2.11 (`\label{example:rectangle_snt_rk}`). -/
def example211M (a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![153, 8, 32 + 11 * a, 205, 34;
     8, 8, 8, 10, 6;
     32 + 11 * a, 8, 32 + a ^ 2, 40 + 15 * a, 12 + 2 * a;
     205, 10, 40 + 15 * a, 275, 45;
     34, 6, 12 + 2 * a, 45, 10]

/-- Rectangular `5 × 4` nonnegative matrix `A` in Example 2.11. -/
def example211A (a : ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  !![4, 0, 4, 11; 0, 2, 2, 0; 4, 0, 4, a; 5, 0, 5, 15; 1, 1, 2, 2]

/-- **Example 2.11 (`\label{example:rectangle_snt_rk}`).**
For every `a > 0`, `M = A * Aᵀ`, `rk(A) = rk_+(A) = 3`, and `st_+(M) = 3`. -/
theorem example_2_11 {a : ℝ} (ha : 0 < a) :
    example211M a = example211A a * (example211A a)ᵀ ∧
      (example211A a).rank = 3 ∧ nonnegRank (example211A a) = 3 ∧ sntRank (example211M a) = 3 := by
  have hM_eq : example211M a = example211A a * (example211A a)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example211M, example211A, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  let U : Matrix (Fin 5) (Fin 3) ℝ := !![4, 0, 11; 0, 2, 0; 4, 0, a; 5, 0, 15; 1, 1, 2]
  let V : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 1, 1, 0; 0, 0, 1]
  have hUV : example211A a = U * Vᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example211A, U, V, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hU : U.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [U, ha.le]
  have hV : V.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [V]
  have hA_nonneg : (example211A a).IsEntrywiseNonneg := hUV ▸ hU.mul hV.transpose
  have hrk_le : (example211A a).rank ≤ 3 := rank_le_of_eq_mul_fin U Vᵀ hUV
  have hrkplus_le : nonnegRank (example211A a) ≤ 3 :=
    nonnegRank_le_of_hasNMFactorization ⟨U, V, hU, hV, hUV⟩
  have hrk_ge : 3 ≤ (example211A a).rank := by
    refine le_rank_of_det_submatrix_fin_three ![0, 1, 4] ![0, 1, 3] (by decide) (by decide) ?_
    rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, example211A]; norm_num
  have hrk : (example211A a).rank = 3 := by omega
  have hrkplus : nonnegRank (example211A a) = 3 := by
    have := rank_le_nonnegRank hA_nonneg; omega
  have hsnt : sntRank (example211M a) = 3 := by
    rw [hM_eq]
    have h1 := rank_le_sntRank_mul_transpose hA_nonneg
    have h2 := sntRank_mul_transpose_le_nonnegRank hA_nonneg
    omega
  exact ⟨hM_eq, hrk, hrkplus, hsnt⟩

/-- **Remark after Example 2.11 (lines 560–573).**
For the matrix `A₂` of Example 2.6, `rk(A₂) = rk_+(A₂) = 3`, so Proposition 2.11 directly yields
`st_+(A₂^2) = 3`. -/
theorem remark_after_example_2_11 :
    example26A2.rank = 3 ∧ nonnegRank example26A2 = 3 ∧
      sntRank (example26A2 * example26A2) = 3 := by
  obtain ⟨hrk, hrkplus⟩ := example26A2_rank_and_nonnegRank
  have hsymm := example26A2_isSymmNonneg
  have hsq : example26A2 * example26A2 = example26A2 * example26A2ᵀ := by
    conv_rhs => rw [hsymm.1.eq]
  have h1 := rank_le_sntRank_mul_transpose hsymm.2
  have h2 := sntRank_mul_transpose_le_nonnegRank hsymm.2
  refine ⟨hrk, hrkplus, ?_⟩
  rw [hsq]; omega

/-! ### 5. Examples 2.14 and 2.16 (`\label{ex:rank3_counterexample}`) -/

/-- **Example 2.14 (lines 635–663).**
For `A = I₂` and `X = !![1, 1; 1, 1]`, `st_+(A) = 2` while `st_+(X * A * Xᵀ) = 1 < st_+(A)`,
showing strict inequality in Lemma 2.13. -/
theorem example_2_14 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    IsSymmNonneg A ∧ X.IsEntrywiseNonneg ∧
      sntRank A = 2 ∧ sntRank (X * A * Xᵀ) = 1 ∧ sntRank (X * A * Xᵀ) < sntRank A := by
  intro A X
  have hA : IsSymmNonneg A := isSymmNonneg_one
  have hX : X.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [X]
  have hsntA : sntRank A = 2 := by
    have hrk : A.rank = 2 := by simp [A, Matrix.rank_one]
    exact sntRank_eq_two_of_rank_eq_two hA hrk
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let C : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  have hfac : X * A * Xᵀ = B * C * Bᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [A, X, B, C, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have hB : B.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B]
  have hC : IsSymmNonneg C := ⟨by ext i j; fin_cases i; fin_cases j; rfl,
    fun i j ↦ by fin_cases i; fin_cases j; simp [C]⟩
  have hsnt_le : sntRank (X * A * Xᵀ) ≤ 1 :=
    sntRank_le_of_hasSNTrifactorization ⟨B, C, hB, hC, hfac⟩
  have hsymm_prod : IsSymmNonneg (X * A * Xᵀ) := by
    rw [hfac]; exact HasSNTrifactorization.isSymmNonneg ⟨B, C, hB, hC, rfl⟩
  have hsnt_ne : sntRank (X * A * Xᵀ) ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun ((sntRank_eq_zero_iff hsymm_prod).mp h0) 0) 0
    rw [hfac] at h00; simp [B, C, Matrix.mul_apply] at h00
  refine ⟨hA, hX, hsntA, by omega, by omega⟩

/-- Matrix `A` in Example 2.16 (`\label{ex:rank3_counterexample}`). -/
def example216A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 1]

/-- Matrix `X` in Example 2.16 (`\label{ex:rank3_counterexample}`). -/
def example216X : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 1; 0, 0, 0, 1]

theorem example216A_isSymmNonneg : IsSymmNonneg example216A :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
   fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [example216A]⟩

theorem example216X_entrywiseNonneg : example216X.IsEntrywiseNonneg := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp [example216X]

theorem example216A_rank : example216A.rank = 3 := by
  apply le_antisymm
  · let L : Matrix (Fin 4) (Fin 3) ℝ := !![1, 1, 0; 1, 0, 1; 0, 1, 0; 0, 0, 1]
    let R : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, -1; 0, 1, 0, 1; 0, 0, 1, 1]
    refine rank_le_of_eq_mul_fin L R ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example216A, L, R, Matrix.mul_apply, Fin.sum_univ_three]
  · refine le_rank_of_det_submatrix_fin_three ![0, 1, 2] ![0, 1, 2] (by decide) (by decide) ?_
    rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, example216A]

theorem example216A_sntRank : sntRank example216A = 4 := by
  have hsymm := example216A_isSymmNonneg
  have hsnt_le : sntRank example216A ≤ 4 := (sntRank_le_card hsymm).trans_eq (Fintype.card_fin 4)
  have hsnt_ge : 3 ≤ sntRank example216A := example216A_rank ▸ rank_le_sntRank hsymm
  suffices hne3 : sntRank example216A ≠ 3 by omega
  intro hsnt3
  obtain ⟨B, C, hB, hC, hBCB⟩ := exists_isSNTrifactorization_sntRank hsymm
  generalize hk : sntRank example216A = k at B C hBCB
  have hk3 : k = 3 := hk.symm.trans hsnt3
  subst hk3
  obtain ⟨r₁, r₂, r₃, hr12, hr13, hr23, _, hB1r1, hB1r2, hB1r3, hB2r1, hB2r2, hB2r3,
    hCr1r1, hCr2r2, hCr1r2⟩ :=
    snt_fin3_row12_support example216A_rank rfl rfl (by norm_num [example216A]) hB hC hBCB
  have hentry : ∀ i j : Fin 4,
      example216A i j = ∑ r : Fin 3, ∑ s : Fin 3, B i r * C r s * B j s := by
    intro i j; rw [hBCB]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hsum3 : ∀ f : Fin 3 → ℝ, ∑ r : Fin 3, f r = f r₁ + f r₂ + f r₃ := fun f ↦ by
    fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> first
      | exact absurd rfl hr12
      | exact absurd rfl hr13
      | exact absurd rfl hr23
      | simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals ring
  have hzero_term : ∀ i j : Fin 4, example216A i j = 0 →
      ∀ r s : Fin 3, B i r * C r s * B j s = 0 := by
    intro i j hij r s
    have hsum : ∑ r' : Fin 3, ∑ s' : Fin 3, B i r' * C r' s' * B j s' = 0 := by
      rw [← hentry i j]; exact hij
    have hr := Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦
      Finset.sum_nonneg fun s' _ ↦ mul_nonneg (mul_nonneg (hB _ _) (hC.2 _ _)) (hB _ _))
      |>.mp hsum r (Finset.mem_univ r)
    exact Finset.sum_eq_zero_iff_of_nonneg (fun s' _ ↦
      mul_nonneg (mul_nonneg (hB _ _) (hC.2 _ _)) (hB _ _)) |>.mp hr s (Finset.mem_univ s)
  have hB0r1 : B 0 r₁ = 0 :=
    ((mul_eq_zero.mp (mul_eq_zero.mp (hzero_term 0 2 rfl r₁ r₂) |>.resolve_right
      hB2r2.ne')).resolve_right hCr1r2.ne')
  have hB3r2 : B 3 r₂ = 0 :=
    (mul_eq_zero.mp (hzero_term 1 3 rfl r₁ r₂)).resolve_left (mul_ne_zero hB1r1.ne' hCr1r2.ne')
  have hrow03 := hzero_term 0 3 rfl
  have h00 : 2 * B 0 r₂ * C r₂ r₃ * B 0 r₃ + B 0 r₃ * C r₃ r₃ * B 0 r₃ = 1 := by
    have h := hentry 0 0; simp only [hsum3] at h
    rw [hB0r1, hCr2r2, (hC.1.apply r₃ r₂).symm] at h; change (1 : ℝ) = _ at h
    linarith [show B 0 r₃ * C r₂ r₃ * B 0 r₂ = B 0 r₂ * C r₂ r₃ * B 0 r₃ by ring]
  have h33 : 2 * B 3 r₁ * C r₁ r₃ * B 3 r₃ + B 3 r₃ * C r₃ r₃ * B 3 r₃ = 1 := by
    have h := hentry 3 3; simp only [hsum3] at h
    rw [hB3r2, hCr1r1, (hC.1.apply r₃ r₁).symm] at h; change (1 : ℝ) = _ at h
    linarith [show B 3 r₃ * C r₁ r₃ * B 3 r₁ = B 3 r₁ * C r₁ r₃ * B 3 r₃ by ring]
  have hB0r3_pos : 0 < B 0 r₃ := by
    by_contra hle0
    have h0 : B 0 r₃ = 0 := le_antisymm (not_lt.mp hle0) (hB 0 r₃)
    rw [h0] at h00; linarith
  have hB3r3_pos : 0 < B 3 r₃ := by
    by_contra hle0
    have h0 : B 3 r₃ = 0 := le_antisymm (not_lt.mp hle0) (hB 3 r₃)
    rw [h0] at h33; linarith
  have hCr3r3 : C r₃ r₃ = 0 :=
    ((mul_eq_zero.mp (mul_eq_zero.mp (hrow03 r₃ r₃) |>.resolve_right hB3r3_pos.ne')).resolve_left
      hB0r3_pos.ne')
  rw [hCr3r3] at h00
  have hprod_pos : 0 < B 0 r₂ * C r₂ r₃ * B 0 r₃ := by linarith
  have hB0r2_pos : 0 < B 0 r₂ :=
    lt_of_le_of_ne (hB 0 r₂) (left_ne_zero_of_mul (left_ne_zero_of_mul hprod_pos.ne')).symm
  have hCr2r3_pos : 0 < C r₂ r₃ :=
    lt_of_le_of_ne (hC.2 r₂ r₃) (right_ne_zero_of_mul (left_ne_zero_of_mul hprod_pos.ne')).symm
  exact (mul_pos (mul_pos hB0r2_pos hCr2r3_pos) hB3r3_pos).ne' (hrow03 r₂ r₃)

/-- **Example 2.16 (`\label{ex:rank3_counterexample}`).**
For `A` and `X` above, `rk(A) = rk(X * A * Xᵀ) = 3`, yet `st_+(X * A * Xᵀ) = 3 < 4 = st_+(A)`,
showing that rank preservation under congruence does not preserve SNT-rank when `rk(A) ≥ 3`. -/
theorem example_2_16 :
    IsSymmNonneg example216A ∧ example216X.IsEntrywiseNonneg ∧
      example216A.rank = 3 ∧ (example216X * example216A * example216Xᵀ).rank = 3 ∧
      sntRank example216A = 4 ∧ sntRank (example216X * example216A * example216Xᵀ) = 3 ∧
      sntRank (example216X * example216A * example216Xᵀ) < sntRank example216A := by
  let B₃ : Matrix (Fin 4) (Fin 3) ℝ :=
    !![1, 0, 0; (1 : ℝ) / 2, 1 / 2, 1; 0, 1, 2; 0, 1, 0]
  let C₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(3 : ℝ), 0, 1 / 2; 0, 1, 1 / 2; 1 / 2, 1 / 2, 0]
  have hB₃ : B₃.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₃]
  have hC₃ : IsSymmNonneg C₃ := ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C₃]⟩
  have hfac : example216X * example216A * example216Xᵀ = B₃ * C₃ * B₃ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example216X, example216A, B₃, C₃, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_four]
    all_goals norm_num
  have hsnt_le : sntRank (example216X * example216A * example216Xᵀ) ≤ 3 :=
    sntRank_le_of_hasSNTrifactorization ⟨B₃, C₃, hB₃, hC₃, hfac⟩
  have hrk_le : (example216X * example216A * example216Xᵀ).rank ≤ 3 :=
    rank_le_of_eq_mul_fin (B₃ * C₃) B₃ᵀ hfac
  have hprod_mat : example216X * example216A * example216Xᵀ =
      !![(3 : ℝ), 2, 1, 0; 2, 2, 2, 1; 1, 2, 3, 2; 0, 1, 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example216X, example216A, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals norm_num
  have hrk_ge : 3 ≤ (example216X * example216A * example216Xᵀ).rank := by
    rw [hprod_mat]
    refine le_rank_of_det_submatrix_fin_three ![0, 1, 3] ![0, 1, 3] (by decide) (by decide) ?_
    rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply]; norm_num
  have hsymm_prod : IsSymmNonneg (example216X * example216A * example216Xᵀ) := by
    rw [hfac]; exact HasSNTrifactorization.isSymmNonneg ⟨B₃, C₃, hB₃, hC₃, rfl⟩
  have hrk_prod : (example216X * example216A * example216Xᵀ).rank = 3 := by omega
  have hsnt_prod : sntRank (example216X * example216A * example216Xᵀ) = 3 := by
    have := rank_le_sntRank hsymm_prod; omega
  refine ⟨example216A_isSymmNonneg, example216X_entrywiseNonneg, example216A_rank,
    hrk_prod, example216A_sntRank, hsnt_prod, ?_⟩
  rw [hsnt_prod, example216A_sntRank]; omega

/-! ### 6. Examples 3.1, 3.3, 3.5, and 4.8 (`\label{ex:rk=3<st=4}`) -/

/-- First `3 × 3` matrix `A₁` of Example 3.1. -/
def example31A1 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 0; 0, 0, 1]

/-- Second `3 × 3` matrix `A₂` of Example 3.1 (and `A₁` of Example 3.3). -/
def example31A2 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1; 1, 1, 2]

theorem example31A1_isSymmNonneg : IsSymmNonneg example31A1 :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
   fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [example31A1]⟩

theorem example31A2_isSymmNonneg : IsSymmNonneg example31A2 :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
   fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [example31A2]⟩

theorem example31A1_rank_and_sntRank :
    example31A1.rank = 2 ∧ sntRank example31A1 = 2 := by
  have hrk : example31A1.rank = 2 := by
    apply le_antisymm
    · refine rank_le_of_eq_mul_fin !![(1 : ℝ), 0; 1, 0; 0, 1] !![(1 : ℝ), 1, 0; 0, 0, 1] ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [example31A1, Matrix.mul_apply, Fin.sum_univ_two]
    · refine le_rank_of_det_submatrix_fin_two ![0, 2] ![0, 2] (by decide) (by decide) ?_
      rw [Matrix.det_fin_two]; simp [Matrix.submatrix_apply, example31A1]
  exact ⟨hrk, (rank_eq_sntRank_of_card_le_three example31A1_isSymmNonneg (by simp)).symm.trans hrk⟩

theorem example31A2_rank_and_sntRank :
    example31A2.rank = 2 ∧ sntRank example31A2 = 2 := by
  have hrk : example31A2.rank = 2 := by
    apply le_antisymm
    · refine rank_le_of_eq_mul_fin !![(1 : ℝ), 0; 0, 1; 1, 1] !![(1 : ℝ), 0, 1; 0, 1, 1] ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [example31A2, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · refine le_rank_of_det_submatrix_fin_two ![0, 1] ![0, 1] (by decide) (by decide) ?_
      rw [Matrix.det_fin_two]; simp [Matrix.submatrix_apply, example31A2]
  exact ⟨hrk, (rank_eq_sntRank_of_card_le_three example31A2_isSymmNonneg (by simp)).symm.trans hrk⟩

/-- **Example 3.1 (lines 806–834).**
For `A₁, A₂ ∈ 𝒮₃^+` of rank `2`, `st_+(A₁) = st_+(A₂) = 2` and `st_+(A₁ ⊗ A₂) = 4`. -/
theorem example_3_1 :
    IsSymmNonneg example31A1 ∧ IsSymmNonneg example31A2 ∧
      example31A1.rank = 2 ∧ example31A2.rank = 2 ∧
      sntRank example31A1 = 2 ∧ sntRank example31A2 = 2 ∧
      sntRank (example31A1 ⊗ₖ example31A2) = 4 := by
  have h1 := example31A1_isSymmNonneg; have h2 := example31A2_isSymmNonneg
  obtain ⟨hrk1, hsnt1⟩ := example31A1_rank_and_sntRank
  obtain ⟨hrk2, hsnt2⟩ := example31A2_rank_and_sntRank
  refine ⟨h1, h2, hrk1, hrk2, hsnt1, hsnt2, ?_⟩
  rw [sntRank_kronecker_eq_of_card_le_three h1 h2 (by simp) (by simp), hsnt1, hsnt2]

/-- **Example 3.3 (lines 841–867).**
For `A₁` of rank `2` (`3 × 3`) and `M` of Example 2.11 (`a > 0`), `st_+(A₁) = 2`, `st_+(M) = 3`,
and Remark 3.2 yields `st_+(A₁ ⊗ M) = 6`. -/
theorem example_3_3 {a : ℝ} (ha : 0 < a) :
    sntRank example31A2 = 2 ∧ sntRank (example211M a) = 3 ∧
      sntRank (example31A2 ⊗ₖ example211M a) = 6 := by
  obtain ⟨hM_eq, _, _, hsntM⟩ := example_2_11 ha
  have h211A_nonneg : (example211A a).IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [example211A, ha.le]
  have hM_symm : IsSymmNonneg (example211M a) := by
    rw [hM_eq]; exact ⟨by rw [IsSymm, Matrix.transpose_mul, transpose_transpose],
      h211A_nonneg.mul h211A_nonneg.transpose⟩
  have hrkM : (example211M a).rank = 3 := by
    apply le_antisymm
    · rw [hM_eq]; exact (Matrix.rank_mul_le_left _ _).trans_eq (example_2_11 ha).2.1
    · refine le_rank_of_det_submatrix_fin_three ![0, 1, 4] ![0, 1, 4] (by decide) (by decide) ?_
      rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, example211M]; norm_num
  refine ⟨example31A2_rank_and_sntRank.2, hsntM, ?_⟩
  rw [sntRank_kronecker_eq_of_sntRank_eq_rank example31A2_isSymmNonneg hM_symm
    (example31A2_rank_and_sntRank.2.trans example31A2_rank_and_sntRank.1.symm)
    (hsntM.trans hrkM.symm), example31A2_rank_and_sntRank.2, hsntM]

/-- First `n × n` matrix `A₁` of Example 3.5 with leading `2 × 2` block `!![0, 1; 1, 0]`. -/
def example35A1 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 1 else 0

/-- Second `n × n` matrix `A₂` of Example 3.5 with leading `2 × 2` block `!![1, 0; 0, 1]`. -/
def example35A2 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0

/-- **Example 3.5 (lines 939–955).**
For every `n ≥ 2`, `st_+(A₁) = 2` and `st_+(A₂) = 2`, while `st_+(A₁ ∘ A₂) = 0`, showing that
submultiplicativity of SNT-rank under the Hadamard product (Proposition 3.5) can be strict. -/
theorem example_3_5 {n : ℕ} (hn : 2 ≤ n) :
    IsSymmNonneg (example35A1 n) ∧ IsSymmNonneg (example35A2 n) ∧
      sntRank (example35A1 n) = 2 ∧ sntRank (example35A2 n) = 2 ∧
      sntRank (Matrix.hadamard (example35A1 n) (example35A2 n)) = 0 ∧
      sntRank (Matrix.hadamard (example35A1 n) (example35A2 n)) <
        sntRank (example35A1 n) * sntRank (example35A2 n) := by
  have h1 : IsSymmNonneg (example35A1 n) := ⟨by
    ext i j; simp only [Matrix.transpose_apply, example35A1, Matrix.of_apply]
    split_ifs with h1 h2 h3 <;> first | rfl | omega,
    fun i j ↦ by simp only [example35A1, Matrix.of_apply]; split_ifs <;> norm_num⟩
  have h2 : IsSymmNonneg (example35A2 n) := ⟨by
    ext i j; simp only [Matrix.transpose_apply, example35A2, Matrix.of_apply]
    split_ifs with h1 h2 h3 <;> first | rfl | omega,
    fun i j ↦ by simp only [example35A2, Matrix.of_apply]; split_ifs <;> norm_num⟩
  let B : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0
  have hB : B.IsEntrywiseNonneg := fun i k ↦ by
    simp only [B, Matrix.of_apply]; split_ifs <;> norm_num
  let C₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hC₁ : IsSymmNonneg C₁ := ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C₁]⟩
  have hfac1 : example35A1 n = B * C₁ * Bᵀ := by
    ext i j; simp only [example35A1, B, C₁, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; split_ifs <;> simp_all
  have hfac2 : example35A2 n = B * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Bᵀ := by
    ext i j; simp only [example35A2, B, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, one_ne_zero]; split_ifs <;> simp_all
  let idx : Fin 2 → Fin n := fun k ↦ ⟨k.1, by omega⟩
  have hidx_inj : Function.Injective idx := fun a b hab ↦
    Fin.ext (by simpa [idx] using congrArg Fin.val hab)
  have hsnt1 : sntRank (example35A1 n) = 2 := by
    have hle := sntRank_le_of_hasSNTrifactorization ⟨B, C₁, hB, hC₁, hfac1⟩
    have hrk : 2 ≤ (example35A1 n).rank := by
      refine le_rank_of_det_submatrix_fin_two idx idx hidx_inj hidx_inj ?_
      rw [Matrix.det_fin_two]; simp [Matrix.submatrix_apply, idx, example35A1]
    have := rank_le_sntRank h1; omega
  have hsnt2 : sntRank (example35A2 n) = 2 := by
    have hle := sntRank_le_of_hasSNTrifactorization ⟨B, 1, hB, isSymmNonneg_one, hfac2⟩
    have hrk : 2 ≤ (example35A2 n).rank := by
      refine le_rank_of_det_submatrix_fin_two idx idx hidx_inj hidx_inj ?_
      rw [Matrix.det_fin_two]; simp [Matrix.submatrix_apply, idx, example35A2]
    have := rank_le_sntRank h2; omega
  have hhad0 : Matrix.hadamard (example35A1 n) (example35A2 n) = 0 := by
    ext i j; simp only [Matrix.hadamard_apply, example35A1, example35A2, Matrix.of_apply,
      Matrix.zero_apply]; split_ifs with h1 h2 <;> first | omega | simp
  have hsnt_had : sntRank (Matrix.hadamard (example35A1 n) (example35A2 n)) = 0 := by
    rw [hhad0, sntRank_zero]
  refine ⟨h1, h2, hsnt1, hsnt2, hsnt_had, ?_⟩
  rw [hsnt_had, hsnt1, hsnt2]; norm_num

/-- Base `4 × 4` matrix `B` in Example 4.8 (`\label{ex:rk=3<st=4}`). -/
noncomputable def example48B (b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 1, b; 1, 0, 4 / b, 1; 1, 4 / b, 0, 1; b, 1, 1, 0]

/-- **Example 4.8 (`\label{ex:rk=3<st=4}`).**
For every `b > 0`, `rk(B) = 3` and `st_+(B) = 4`. Consequently, for every `n ≥ 4`, the direct sum
`A = B ⊕ I_{n-4}` satisfies `rk(A) = n - 1 < n = st_+(A)`, providing another family showing that
Corollary 2.8 fails for `n ≥ 4`. -/
theorem example_4_8 {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 4 ≤ n) :
    let e : Fin 4 ⊕ Fin (n - 4) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    let A : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.reindex e e (Matrix.fromBlocks (example48B b) 0 0 1)
    IsSymmNonneg (example48B b) ∧ (example48B b).rank = 3 ∧ sntRank (example48B b) = 4 ∧
      IsSymmNonneg A ∧ A.rank = n - 1 ∧ sntRank A = n ∧ A.rank < sntRank A := by
  intro e A
  have hB : IsSymmNonneg (example48B b) := ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [example48B, hb.le, div_nonneg]⟩
  have hrkB : (example48B b).rank = 3 := by
    apply le_antisymm
    · let L : Matrix (Fin 4) (Fin 3) ℝ :=
        !![0, 1, 1; 1, 0, 4 / b; 1, 4 / b, 0; b, 1, 1]
      let R : Matrix (Fin 3) (Fin 4) ℝ :=
        !![1, 0, 0, -1; 0, 1, 0, b / 2; 0, 0, 1, b / 2]
      refine rank_le_of_eq_mul_fin L R ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [example48B, L, R, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [hb.ne'] <;> ring
    · refine le_rank_of_det_submatrix_fin_three ![0, 1, 2] ![0, 1, 2] (by decide) (by decide) ?_
      rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, example48B, hb.ne']
  have hsntB : sntRank (example48B b) = 4 := by
    refine (sntRank_eq_four_of_hollow_pos hB ?_ ?_).2
    · intro i; fin_cases i <;> rfl
    · intro i j hij; fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp [example48B, hb]
  have hA : IsSymmNonneg A := (IsSymmNonneg.fromBlocks_diag hB isSymmNonneg_one).reindex e
  have hrkA : A.rank = n - 1 := by
    change (Matrix.reindex e e (Matrix.fromBlocks (example48B b) 0 0 1)).rank = n - 1
    rw [Matrix.rank_reindex, rank_fromBlocks_diag, hrkB, Matrix.rank_one, Fintype.card_fin]; omega
  have hsntA : sntRank A = n := by
    change sntRank (Matrix.reindex e e (Matrix.fromBlocks (example48B b) 0 0 1)) = n
    rw [sntRank_reindex, sntRank_fromBlocks_eq hB isSymmNonneg_one, hsntB]
    have hsntI : sntRank (1 : Matrix (Fin (n - 4)) (Fin (n - 4)) ℝ) = n - 4 := by
      apply le_antisymm ((sntRank_le_card isSymmNonneg_one).trans_eq (Fintype.card_fin _))
      simpa [Matrix.rank_one] using rank_le_sntRank (isSymmNonneg_one (n := Fin (n - 4)))
    rw [hsntI]; omega
  exact ⟨hB, hrkB, hsntB, hA, hrkA, hsntA, by omega⟩

end Papers.arxiv_2607_27037
