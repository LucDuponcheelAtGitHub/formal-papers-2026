module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Vu Thanh, Nicolas Gillis,
   "Maximum-Volume Nonnegative Matrix Factorization", arXiv:2602.04795 (v3),
   https://arxiv.org/abs/2602.04795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2602_04795.Identifiability

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Non-Separable Rank-3 Sufficiently Scattered MaxVol NMF Witness

Formalization under standard Lean axioms of an explicit non-degenerate $3 \times 6$
non-separable matrix `nonSepSSCMatrix` whose columns are all $6$ permutations of
$(3/4, 1/4, 0)$, proved to belong to `Matrix.colStochasticSet (Fin 3) (Fin 6)`, to be strictly
non-separable (all entries $\le 3/4$), to have full row rank $3$, to satisfy the Sufficiently
Scattered Condition (`SatisfiesSSC`), and to witness unique-up-to-permutation exact MaxVol NMF
(`exists_nonSeparable_uniqueMaxVol_witness`), complementing Sections 2.2--2.3 of Olivier Vu Thanh
and Nicolas Gillis, *Maximum-Volume Nonnegative Matrix Factorization* (`arXiv:2602.04795v3`).

## Main declarations

- `nonSepSSCMatrix`, `nonSepSSCMatrix_def`, `nonSepSSCMatrix_apply`: explicit $3 \times 6$
  non-separable SSC matrix.
- `nonSepSSCMatrix_mem_colStochasticSet`, `not_separable_nonSepSSCMatrix`, `rank_nonSepSSCMatrix`:
  column-stochasticity, absence of unit pure-pixel entries, and full row rank $3$.
- `satisfiesSSC1_nonSepSSCMatrix`, `satisfiesSSC2_nonSepSSCMatrix`,
  `satisfiesSSC_nonSepSSCMatrix`: full verification of the sufficiently scattered condition.
- `exists_nonSeparable_uniqueMaxVol_witness`: joint non-vacuity and uniqueness witness for exact
  MaxVol NMF without separability.

## Formalization Notes

None.
-/

@[expose] public section

open WithLp
open scoped Matrix

namespace Papers.arxiv_2602_04795

section NonSeparableWitness

/-- Concrete $3 \times 6$ simplex matrix whose $6$ columns are all $6$ permutations of
$(3/4, 1/4, 0)$. Every entry is strictly less than $1$ (no pure-pixel columns), yet the matrix
satisfies SSC and yields an identifiable MaxVol NMF. -/
noncomputable def nonSepSSCMatrix : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of
    ![ ![3 / 4, 3 / 4, 1 / 4, 0, 1 / 4, 0],
       ![1 / 4, 0, 3 / 4, 3 / 4, 0, 1 / 4],
       ![0, 1 / 4, 0, 1 / 4, 3 / 4, 3 / 4] ]

/-- Definitional expansion of `nonSepSSCMatrix`. -/
theorem nonSepSSCMatrix_def :
    nonSepSSCMatrix =
      Matrix.of
        ![ ![3 / 4, 3 / 4, 1 / 4, 0, 1 / 4, 0],
           ![1 / 4, 0, 3 / 4, 3 / 4, 0, 1 / 4],
           ![0, 1 / 4, 0, 1 / 4, 3 / 4, 3 / 4] ] := rfl

/-- Entrywise evaluation of `nonSepSSCMatrix`. -/
@[simp, grind =]
theorem nonSepSSCMatrix_apply (i : Fin 3) (j : Fin 6) :
    nonSepSSCMatrix i j =
      ![ ![3 / 4, 3 / 4, 1 / 4, 0, 1 / 4, 0],
         ![1 / 4, 0, 3 / 4, 3 / 4, 0, 1 / 4],
         ![0, 1 / 4, 0, 1 / 4, 3 / 4, 3 / 4] ] i j := rfl

/-- `nonSepSSCMatrix` belongs to `Matrix.colStochasticSet (Fin 3) (Fin 6)`. -/
theorem nonSepSSCMatrix_mem_colStochasticSet :
    nonSepSSCMatrix ∈ Matrix.colStochasticSet (Fin 3) (Fin 6) := by
  rw [Matrix.mem_colStochasticSet_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [nonSepSSCMatrix_apply] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_three, nonSepSSCMatrix_apply] <;> norm_num

/-- `nonSepSSCMatrix` is non-separable: no entry equals `1` (every entry is at most `3/4`). -/
theorem not_separable_nonSepSSCMatrix : ∀ i j, nonSepSSCMatrix i j ≠ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [nonSepSSCMatrix_apply] <;> norm_num

/-- `nonSepSSCMatrix` has full row rank `3`. -/
theorem rank_nonSepSSCMatrix : nonSepSSCMatrix.rank = 3 := by
  have hrank_le : nonSepSSCMatrix.rank ≤ 3 := by simpa using nonSepSSCMatrix.rank_le_card_height
  have hrank_ge : 3 ≤ nonSepSSCMatrix.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let c : Fin 3 ↪ Fin 6 :=
      ⟨![0, 1, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hc : c 0 = 0 ∧ c 1 = 1 ∧ c 2 = 2 := ⟨rfl, rfl, rfl⟩
    have hdet :
        (nonSepSSCMatrix.submatrix (Function.Embedding.refl (Fin 3)) c).det = -1 / 8 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Function.Embedding.refl_apply, hc.1, hc.2.1, hc.2.2,
        nonSepSSCMatrix_apply]
      norm_num
    exact ⟨Function.Embedding.refl (Fin 3), c, by rw [hdet]; norm_num⟩
  exact le_antisymm hrank_le hrank_ge

private lemma exists_nonneg_nonSepSSC_of_sorted {a b c : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ 2 * (b + c)) :
    ∃ y : Fin 6 → ℝ, (∀ j, 0 ≤ y j) ∧ nonSepSSCMatrix *ᵥ y = ![a, b, c] := by
  by_cases h : 9 * b + c ≤ 3 * a
  · refine ⟨![4 * b, (3 * a - 9 * b - c) / 2, 0, 0, (3 * b + 3 * c - a) / 2, 0],
      fun j ↦ by fin_cases j <;> dsimp <;> linarith, by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, nonSepSSCMatrix_apply] <;> ring⟩
  · refine ⟨![(3 * a - b - c) / 2, 0, (9 * b + c - 3 * a) / 6, 0, 4 * c / 3, 0],
      fun j ↦ by fin_cases j <;> dsimp <;> linarith, by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, nonSepSSCMatrix_apply] <;> ring⟩

private lemma mem_conicalHull_nonSepSSC_reindex {x z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ conicalHull nonSepSSCMatrix) (p : Fin 6 → Fin 6)
    (hp : ∀ y : Fin 6 → ℝ, nonSepSSCMatrix *ᵥ y = z.ofLp →
      nonSepSSCMatrix *ᵥ (fun j ↦ y (p j)) = x.ofLp) :
    x ∈ conicalHull nonSepSSCMatrix := by
  obtain ⟨y, hy, hyz⟩ := hz
  exact ⟨fun j ↦ y (p j), fun j ↦ hy (p j), (hp y hyz.symm).symm⟩

private lemma mem_conicalHull_nonSepSSC_swap01 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : toLp 2 ![x 1, x 0, x 2] ∈ conicalHull nonSepSSCMatrix) :
    x ∈ conicalHull nonSepSSCMatrix :=
  mem_conicalHull_nonSepSSC_reindex hx ![2, 3, 0, 1, 5, 4] fun y hxy ↦ by
    ext i; have h0 := congrFun hxy 0; have h1 := congrFun hxy 1; have h2 := congrFun hxy 2
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, nonSepSSCMatrix_apply] at h0 h1 h2 ⊢ <;>
      linarith

private lemma mem_conicalHull_nonSepSSC_swap12 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : toLp 2 ![x 0, x 2, x 1] ∈ conicalHull nonSepSSCMatrix) :
    x ∈ conicalHull nonSepSSCMatrix :=
  mem_conicalHull_nonSepSSC_reindex hx ![1, 0, 4, 5, 2, 3] fun y hxy ↦ by
    ext i; have h0 := congrFun hxy 0; have h1 := congrFun hxy 1; have h2 := congrFun hxy 2
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, nonSepSSCMatrix_apply] at h0 h1 h2 ⊢ <;>
      linarith

private lemma norm_fin3_eq_sqrt (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]

private lemma mem_conicalHull_nonSepSSC_of_sorted {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ secondOrderCone 3) (h21 : x 2 ≤ x 1) (h10 : x 1 ≤ x 0) :
    x ∈ conicalHull nonSepSSCMatrix := by
  have hx_nn := hx.1; have hx_cone := hx.2
  rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, norm_fin3_eq_sqrt x, Fin.sum_univ_three] at hx_cone
  have hmul := mul_self_le_mul_self (by positivity) hx_cone
  rw [mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two,
    Real.mul_self_sqrt (by positivity), ← sq] at hmul
  have ha_le : x 0 ≤ 2 * (x 1 + x 2) := by
    by_cases hx0 : x 0 = 0
    · linarith [hx_nn 1, hx_nn 2]
    · have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx_nn 0) (Ne.symm hx0)
      nlinarith [sq_nonneg (x 1 - x 2)]
  obtain ⟨y, hy, hxy⟩ := exists_nonneg_nonSepSSC_of_sorted (hx_nn 2) h21 h10 ha_le
  exact ⟨y, hy, by rw [hxy]; ext i; fin_cases i <;> rfl⟩

private lemma secondOrderCone_perm {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ secondOrderCone 3)
    (hy_nn : ∀ i, 0 ≤ y i) (hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
    (hsum : ∑ i : Fin 3, y i = ∑ i : Fin 3, x i) :
    y ∈ secondOrderCone 3 := by
  refine ⟨hy_nn, ?_⟩
  have hx2 := hx.2
  rw [norm_fin3_eq_sqrt x] at hx2
  rw [norm_fin3_eq_sqrt y, hsq, hsum]
  exact hx2

/-- `nonSepSSCMatrix` satisfies `SSC1`: `secondOrderCone 3 ⊆ conicalHull nonSepSSCMatrix`. -/
theorem satisfiesSSC1_nonSepSSCMatrix : SatisfiesSSC1 nonSepSSCMatrix := by
  intro x hx
  have hswap01 : ∀ z : EuclideanSpace ℝ (Fin 3), z ∈ secondOrderCone 3 →
      toLp 2 ![z 1, z 0, z 2] ∈ secondOrderCone 3 :=
    fun z hz ↦ secondOrderCone_perm hz (fun i ↦ by fin_cases i <;> exact hz.1 _)
      (by simp; ring) (by simp [Fin.sum_univ_three]; ring)
  have hswap12 : ∀ z : EuclideanSpace ℝ (Fin 3), z ∈ secondOrderCone 3 →
      toLp 2 ![z 0, z 2, z 1] ∈ secondOrderCone 3 :=
    fun z hz ↦ secondOrderCone_perm hz (fun i ↦ by fin_cases i <;> exact hz.1 _)
      (by simp; ring) (by simp [Fin.sum_univ_three]; ring)
  rcases le_total (x 1) (x 0) with h10 | h01
  · rcases le_total (x 2) (x 1) with h21 | h12
    · exact mem_conicalHull_nonSepSSC_of_sorted hx h21 h10
    · apply mem_conicalHull_nonSepSSC_swap12
      rcases le_total (x 2) (x 0) with h20 | h02
      · exact mem_conicalHull_nonSepSSC_of_sorted (hswap12 x hx) h12 h20
      · exact mem_conicalHull_nonSepSSC_swap01
          (mem_conicalHull_nonSepSSC_of_sorted (hswap01 _ (hswap12 x hx)) h10 h02)
  · apply mem_conicalHull_nonSepSSC_swap01
    rcases le_total (x 2) (x 0) with h20 | h02
    · exact mem_conicalHull_nonSepSSC_of_sorted (hswap01 x hx) h20 h01
    · apply mem_conicalHull_nonSepSSC_swap12
      rcases le_total (x 2) (x 1) with h21 | h12
      · exact mem_conicalHull_nonSepSSC_of_sorted (hswap12 _ (hswap01 x hx)) h02 h21
      · exact mem_conicalHull_nonSepSSC_swap01
          (mem_conicalHull_nonSepSSC_of_sorted (hswap01 _ (hswap12 _ (hswap01 x hx))) h01 h12)

private lemma ortho_row_col_dot {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    (∀ a b : Fin r, ∑ k : Fin r, U a k * U b k = if a = b then 1 else 0) ∧
    (∀ a b : Fin r, ∑ i : Fin r, U i a * U i b = if a = b then 1 else 0) := by
  have hUUT : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  have hUTU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hU
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hUUT a) b
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hUTU a) b

private lemma sq_le_sum_sq_of_three_mul_add_nonneg (v : Fin 3 → ℝ)
    (hv : ∀ j k : Fin 3, j ≠ k → 0 ≤ 3 * v j + v k) :
    (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ (v 0 + v 1 + v 2) ^ 2) ∧
    ((∃ j, v j < 0) → v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < (v 0 + v 1 + v 2) ^ 2) := by
  have hstrict : ∀ a b c : ℝ, a < 0 → 0 ≤ 3 * a + b → 0 ≤ 3 * a + c →
      a ^ 2 + b ^ 2 + c ^ 2 < (a + b + c) ^ 2 := by
    intro a b c ha hab hac
    have hna : 0 < -a := neg_pos.mpr ha
    have hid : (a + b + c) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) =
        6 * (-a) ^ 2 + 4 * (-a) * (3 * a + b) +
          4 * (-a) * (3 * a + c) + 2 * (3 * a + b) * (3 * a + c) := by ring
    have hpos : 0 < 6 * (-a) ^ 2 + 4 * (-a) * (3 * a + b) +
        4 * (-a) * (3 * a + c) + 2 * (3 * a + b) * (3 * a + c) := by positivity
    linarith
  have hneg_strict : (∃ j, v j < 0) → v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < (v 0 + v 1 + v 2) ^ 2 := by
    rintro ⟨j, hj⟩
    fin_cases j
    · exact hstrict _ _ _ hj (hv 0 1 (by decide)) (hv 0 2 (by decide))
    · dsimp at hj
      have h := hstrict _ _ _ hj (hv 1 0 (by decide)) (hv 1 2 (by decide))
      linarith [show v 1 ^ 2 + v 0 ^ 2 + v 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 by ring,
        show (v 1 + v 0 + v 2) ^ 2 = (v 0 + v 1 + v 2) ^ 2 by ring]
    · dsimp at hj
      have h := hstrict _ _ _ hj (hv 2 0 (by decide)) (hv 2 1 (by decide))
      linarith [show v 2 ^ 2 + v 0 ^ 2 + v 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 by ring,
        show (v 2 + v 0 + v 1) ^ 2 = (v 0 + v 1 + v 2) ^ 2 by ring]
  refine ⟨?_, hneg_strict⟩
  by_cases hneg : ∃ j, v j < 0
  · exact (hneg_strict hneg).le
  · push Not at hneg
    have h0 := hneg 0; have h1 := hneg 1; have h2 := hneg 2
    have hid : (v 0 + v 1 + v 2) ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
        2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 0) := by ring
    have hnn : 0 ≤ 2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 0) := by positivity
    linarith

private lemma isEntrywiseNonneg_of_orthogonal_of_three_mul_add_nonneg
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hineq : ∀ i j k : Fin 3, j ≠ k → 0 ≤ 3 * U i j + U i k) :
    U.IsEntrywiseNonneg := by
  obtain ⟨hUUT, hUTU⟩ := ortho_row_col_dot hU
  have hrow_sq : ∀ i : Fin 3, U i 0 ^ 2 + U i 1 ^ 2 + U i 2 ^ 2 = 1 := fun i ↦ by
    simpa [Fin.sum_univ_three, ← sq] using hUUT i i
  have hrow_ge : ∀ i : Fin 3, 1 ≤ (U i 0 + U i 1 + U i 2) ^ 2 := fun i ↦
    (hrow_sq i) ▸ (sq_le_sum_sq_of_three_mul_add_nonneg (U i) (hineq i)).1
  have hcol_diag : ∀ j : Fin 3, U 0 j * U 0 j + U 1 j * U 1 j + U 2 j * U 2 j = 1 := fun j ↦ by
    simpa [Fin.sum_univ_three] using hUTU j j
  have hcol_off : ∀ j k : Fin 3, j ≠ k → U 0 j * U 0 k + U 1 j * U 1 k + U 2 j * U 2 k = 0 :=
    fun j k hjk ↦ by simpa [Fin.sum_univ_three, hjk] using hUTU j k
  have hsum3 : (U 0 0 + U 0 1 + U 0 2) ^ 2 + (U 1 0 + U 1 1 + U 1 2) ^ 2 +
      (U 2 0 + U 2 1 + U 2 2) ^ 2 = 3 := by
    have hid : (U 0 0 + U 0 1 + U 0 2) ^ 2 + (U 1 0 + U 1 1 + U 1 2) ^ 2 +
        (U 2 0 + U 2 1 + U 2 2) ^ 2 =
        (U 0 0 * U 0 0 + U 1 0 * U 1 0 + U 2 0 * U 2 0) +
        (U 0 1 * U 0 1 + U 1 1 * U 1 1 + U 2 1 * U 2 1) +
        (U 0 2 * U 0 2 + U 1 2 * U 1 2 + U 2 2 * U 2 2) +
        2 * (U 0 0 * U 0 1 + U 1 0 * U 1 1 + U 2 0 * U 2 1) +
        2 * (U 0 1 * U 0 2 + U 1 1 * U 1 2 + U 2 1 * U 2 2) +
        2 * (U 0 2 * U 0 0 + U 1 2 * U 1 0 + U 2 2 * U 2 0) := by ring
    linarith [hcol_diag 0, hcol_diag 1, hcol_diag 2,
      hcol_off 0 1 (by decide), hcol_off 1 2 (by decide), hcol_off 2 0 (by decide)]
  rw [Matrix.isEntrywiseNonneg_iff]
  intro i j; by_contra hij; rw [not_le] at hij
  have hstrict := (hrow_sq i) ▸ (sq_le_sum_sq_of_three_mul_add_nonneg (U i) (hineq i)).2 ⟨j, hij⟩
  fin_cases i <;> dsimp at hstrict <;> linarith [hrow_ge 0, hrow_ge 1, hrow_ge 2]

private lemma isPermutationMatrix_of_orthogonal_of_isEntrywiseNonneg
    {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hnn : U.IsEntrywiseNonneg) :
    U.IsPermutationMatrix := by
  obtain ⟨hUUT, hUTU⟩ := ortho_row_col_dot hU
  have hoff_col : ∀ i j₁ j₂ : Fin r, j₁ ≠ j₂ → U i j₁ * U i j₂ = 0 := fun i j₁ j₂ hne ↦ by
    have hsum := hUTU j₁ j₂; simp only [hne, ↓reduceIte] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (hnn k j₁) (hnn k j₂))).mp hsum i (Finset.mem_univ i)
  have hrow_unique : ∀ i : Fin r, ∃ j₀ : Fin r, U i j₀ = 1 ∧ ∀ j, j ≠ j₀ → U i j = 0 := fun i ↦ by
    have hdiag := hUUT i i; simp only [↓reduceIte] at hdiag
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hdiag]; exact one_ne_zero)
    have hzero : ∀ j, j ≠ j₀ → U i j = 0 := fun j hjj₀ ↦
      (mul_eq_zero.mp (hoff_col i j₀ j hjj₀.symm)).resolve_left fun h ↦ hj₀ (by simp [h])
    have hsq1 : U i j₀ * U i j₀ = 1 :=
      (Finset.sum_eq_single j₀ (f := fun j ↦ U i j * U i j)
        (fun j _ hjj₀ ↦ by rw [hzero j hjj₀, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)).symm.trans hdiag
    exact ⟨j₀, by nlinarith [hnn i j₀], hzero⟩
  choose f hf1 hf0 using hrow_unique
  have hfinj : Function.Injective f := fun i₁ i₂ hfeq ↦ by
    by_contra hne
    have hsum := hUUT i₁ i₂; simp only [hne, ↓reduceIte] at hsum
    have hzero : U i₁ (f i₁) * U i₂ (f i₁) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (hnn i₁ k) (hnn i₂ k))).mp hsum (f i₁) (Finset.mem_univ _)
    rw [hf1 i₁, hfeq, hf1 i₂, mul_one] at hzero; exact one_ne_zero hzero
  rw [Matrix.isPermutationMatrix_def]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩), ?_⟩
  ext i j; simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply]
  by_cases hij : f i = j
  · subst hij; simp [hf1 i]
  · simp [hij, hf0 i j (Ne.symm hij)]

private lemma three_mul_add_nonneg_of_dot_nonSepSSC {v : Fin 3 → ℝ}
    (hv : ∀ m : Fin 6, 0 ≤ v ⬝ᵥ nonSepSSCMatrix.col m) :
    ∀ j k : Fin 3, j ≠ k → 0 ≤ 3 * v j + v k := by
  have h0 : 0 ≤ v 0 * (3 / 4) + v 1 * (1 / 4) := by
    simpa [dotProduct, Fin.sum_univ_three] using hv 0
  have h1 : 0 ≤ v 0 * (3 / 4) + v 2 * (1 / 4) := by
    simpa [dotProduct, Fin.sum_univ_three] using hv 1
  have h2 : 0 ≤ v 0 * (1 / 4) + v 1 * (3 / 4) := by
    simpa [dotProduct, Fin.sum_univ_three] using hv 2
  have h3 : 0 ≤ v 1 * (3 / 4) + v 2 * (1 / 4) := by
    simpa [dotProduct, Fin.sum_univ_three] using hv 3
  have h4 : 0 ≤ v 0 * (1 / 4) + v 2 * (3 / 4) := by
    simpa [dotProduct, Fin.sum_univ_three] using hv 4
  have h5 : 0 ≤ v 1 * (1 / 4) + v 2 * (3 / 4) := by
    simpa [dotProduct, Fin.sum_univ_three] using hv 5
  intro j k hjk; fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> linarith

/-- `nonSepSSCMatrix` satisfies `SSC2`: any orthogonal $3 \times 3$ matrix `Q` whose conical hull
contains `conicalHull nonSepSSCMatrix` is a permutation matrix. -/
theorem satisfiesSSC2_nonSepSSCMatrix : SatisfiesSSC2 nonSepSSCMatrix := by
  intro Q hQ hsub
  have hQTQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ
  have hineq : ∀ i j k : Fin 3, j ≠ k → 0 ≤ 3 * Qᵀ i j + Qᵀ i k := fun i ↦
    three_mul_add_nonneg_of_dot_nonSepSSC fun m ↦ by
      obtain ⟨z, hz, hQz⟩ := hsub (col_mem_conicalHull nonSepSSCMatrix m)
      have hmul : Qᵀ *ᵥ nonSepSSCMatrix.col m = z := by
        simpa [Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec] using congrArg (Qᵀ *ᵥ ·) hQz
      exact (show Qᵀ i ⬝ᵥ nonSepSSCMatrix.col m = z i from congrFun hmul i) ▸ hz i
  have hQT_orth : Qᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hQ
  have hQT_nn := isEntrywiseNonneg_of_orthogonal_of_three_mul_add_nonneg hQT_orth hineq
  simpa using isPermutationMatrix_transpose
    (isPermutationMatrix_of_orthogonal_of_isEntrywiseNonneg hQT_orth hQT_nn)

/-- `nonSepSSCMatrix` satisfies the full sufficiently scattered condition `SatisfiesSSC`. -/
theorem satisfiesSSC_nonSepSSCMatrix : SatisfiesSSC nonSepSSCMatrix :=
  ⟨isEntrywiseNonneg_of_mem_colStochasticSet nonSepSSCMatrix_mem_colStochasticSet,
    satisfiesSSC1_nonSepSSCMatrix, satisfiesSSC2_nonSepSSCMatrix⟩

/-- Concrete non-separable MaxVol NMF identifiability witness: `X = nonSepSSCMatrix` has rank
`3`, admits `(1, nonSepSSCMatrix)` as an exact MaxVol NMF solution where `nonSepSSCMatrix`
satisfies SSC and has no pure-pixel columns (`H i j ≠ 1`), and every other exact MaxVol NMF
solution differs only by a $3 \times 3$ permutation matrix. -/
theorem exists_nonSeparable_uniqueMaxVol_witness :
    ∃ (X : Matrix (Fin 3) (Fin 6) ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ)
      (H : Matrix (Fin 3) (Fin 6) ℝ), X.rank = 3 ∧ IsExactMaxVolSol X W H ∧
      SatisfiesSSC H ∧ (∀ i j, H i j ≠ 1) ∧ (∀ Wtilde Htilde, IsExactMaxVolSol X Wtilde Htilde →
        ∃ P : Matrix (Fin 3) (Fin 3) ℝ,
          P.IsPermutationMatrix ∧ Wtilde = W * Pᵀ ∧ Htilde = P * H) :=
  have hmax : IsExactMaxVolSol nonSepSSCMatrix 1 nonSepSSCMatrix :=
    isExactMaxVolSol_of_satisfiesSSC1 rank_nonSepSSCMatrix ⟨(Matrix.one_mul nonSepSSCMatrix).symm,
      Matrix.isEntrywiseNonneg_one, nonSepSSCMatrix_mem_colStochasticSet⟩
      satisfiesSSC1_nonSepSSCMatrix
  ⟨nonSepSSCMatrix, 1, nonSepSSCMatrix, rank_nonSepSSCMatrix, hmax, satisfiesSSC_nonSepSSCMatrix,
    not_separable_nonSepSSCMatrix, fun _ _ hmax' ↦
      uniqueMaxVol rank_nonSepSSCMatrix hmax satisfiesSSC_nonSepSSCMatrix hmax'⟩

end NonSeparableWitness

end Papers.arxiv_2602_04795
