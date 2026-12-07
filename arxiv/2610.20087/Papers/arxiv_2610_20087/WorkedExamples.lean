module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hassan Ou-azzou, Imad Kissami, and El Houcine Bergou, "Binary Cyclic Gradient Coding: Exact
Recovery and Robustness to Compression", arXiv:2610.20087 (v2),
https://arxiv.org/abs/2610.20087v2. Original paper copyright (c) 2026 Hassan Ou-azzou, Imad
Kissami, and El Houcine Bergou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2610_20087.ExactRecovery

import Mathlib.Tactic

/-!
# Worked Examples of Binary Cyclic Gradient Coding

This module formalizes Examples 3.7 and 3.8 from
Section 3.1 (`\label{Sec_divisible}`, lines 425–459) of Hassan Ou-azzou, Imad Kissami, and
El Houcine Bergou, *Binary Cyclic Gradient Coding: Exact Recovery and Robustness to Compression*
(`arXiv:2610.20087v2`, `main.tex`).

## Main declarations

- **Example 3.7 (`\label{example1}`, divisible case $n = 6, s = 2$)**:
  `Papers.arxiv_2610_20087.example_3_7_div_mod`,
  `Papers.arxiv_2610_20087.example_3_7_bcgcClass_0`,
  `Papers.arxiv_2610_20087.example_3_7_bcgcClass_1`,
  `Papers.arxiv_2610_20087.example_3_7_bcgcClass_2`,
  `Papers.arxiv_2610_20087.example_3_7_bcgcSupport`,
  `Papers.arxiv_2610_20087.example_3_7_bcgcMatrix_eq_rowCirculant`,
  `Papers.arxiv_2610_20087.ex37Matrix`,
  `Papers.arxiv_2610_20087.example_3_7_bcgcMatrix_eq_explicit`,
  `Papers.arxiv_2610_20087.example_3_7_row_sum_0`,
  `Papers.arxiv_2610_20087.example_3_7_row_sum_1`,
  `Papers.arxiv_2610_20087.example_3_7_row_sum_2`,
  `Papers.arxiv_2610_20087.example_3_7_partitions`,
  `Papers.arxiv_2610_20087.example_3_7_partitions_pairwise_ne`,
  `Papers.arxiv_2610_20087.example_3_7_recovery_stragglers_0_1`,
  `Papers.arxiv_2610_20087.example_3_7_recovery_stragglers_1_2`.
- **Example 3.8 (`\label{ex:nd}`, non-divisible case $n = 11, s = 2$)**:
  `Papers.arxiv_2610_20087.example_3_8_div_mod`,
  `Papers.arxiv_2610_20087.example_3_8_bcgcClass_0`,
  `Papers.arxiv_2610_20087.example_3_8_bcgcClass_1`,
  `Papers.arxiv_2610_20087.example_3_8_bcgcClass_2`,
  `Papers.arxiv_2610_20087.example_3_8_bcgcSupport_class_2`,
  `Papers.arxiv_2610_20087.ex38Matrix`,
  `Papers.arxiv_2610_20087.example_3_8_bcgcMatrix_eq`,
  `Papers.arxiv_2610_20087.example_3_8_first_eight_rows`,
  `Papers.arxiv_2610_20087.example_3_8_last_three_rowWeights`,
  `Papers.arxiv_2610_20087.example_3_8_colWeight`,
  `Papers.arxiv_2610_20087.example_3_8_row_sum_class_2`,
  `Papers.arxiv_2610_20087.example_3_8_recovery_stragglers_0_1`,
  `Papers.arxiv_2610_20087.example_3_8_workersHoldingChunk_2`,
  `Papers.arxiv_2610_20087.example_3_8_threshold`.

## Source correspondence

- Section 3.1: Example 3.7 and Example 3.8.

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2610_20087

/-! ### Example 3.7: Divisible Case $n = 6, s = 2$ -/

section Example37Divisible

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Example 3.7: For $n = 6, s = 2$, we have $\ell = 6 / 3 = 2$,
$r = 6 \bmod 3 = 0$, and every class $K_j$ has size $2$. -/
theorem example_3_7_div_mod :
    6 / (2 + 1) = 2 ∧ 6 % (2 + 1) = 0 ∧ ∀ j : Fin 3, #(bcgcClass 6 2 j) = 2 := by
  refine ⟨rfl, rfl, fun j ↦ ?_⟩
  rw [card_bcgcClass_of_dvd (by decide)]

/-- Example 3.7: $K_0 = \{0, 3\}$ for $n = 6, s = 2$. -/
theorem example_3_7_bcgcClass_0 : bcgcClass 6 2 0 = ({0, 3} : Finset (Fin 6)) := by
  ext i; rw [mem_bcgcClass_iff]; revert i; decide

/-- Example 3.7: $K_1 = \{1, 4\}$ for $n = 6, s = 2$. -/
theorem example_3_7_bcgcClass_1 : bcgcClass 6 2 1 = ({1, 4} : Finset (Fin 6)) := by
  ext i; rw [mem_bcgcClass_iff]; revert i; decide

/-- Example 3.7: $K_2 = \{2, 5\}$ for $n = 6, s = 2$. -/
theorem example_3_7_bcgcClass_2 : bcgcClass 6 2 2 = ({2, 5} : Finset (Fin 6)) := by
  ext i; rw [mem_bcgcClass_iff]; revert i; decide

private lemma mem_bcgcSupport_6_2 {i l : Fin 6} :
    l ∈ bcgcSupport 6 2 i ↔ (l.1 + 6 - i.1) % 6 < 3 := by
  rw [mem_bcgcSupport_iff_sub_mod_lt, bcgcSupportLen_of_dvd (by decide) (by decide)]

/-- Explicit $6 \times 6$ binary encoding matrix displayed in Example 3.7. -/
def ex37Matrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![1, 1, 1, 0, 0, 0],
    ![0, 1, 1, 1, 0, 0],
    ![0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1],
    ![1, 0, 0, 0, 1, 1],
    ![1, 1, 0, 0, 0, 1]
  ]

theorem ex37Matrix_def :
    ex37Matrix = Matrix.of ![
      ![1, 1, 1, 0, 0, 0],
      ![0, 1, 1, 1, 0, 0],
      ![0, 0, 1, 1, 1, 0],
      ![0, 0, 0, 1, 1, 1],
      ![1, 0, 0, 0, 1, 1],
      ![1, 1, 0, 0, 0, 1]
    ] := by rfl

private def ex37Support : Fin 6 → Finset (Fin 6) :=
  ![{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 5}, {4, 5, 0}, {5, 0, 1}]

private lemma example_3_7_bcgcSupport_table :
    ∀ i : Fin 6, bcgcSupport 6 2 i = ex37Support i := by
  have h : ∀ i l : Fin 6, (l.1 + 6 - i.1) % 6 < 3 ↔ l ∈ ex37Support i := by decide
  intro i; ext l; rw [mem_bcgcSupport_6_2, h i l]

/-- Example 3.7: Cyclic supports $S_i = \{i, i+1, i+2\} \pmod 6$ for
$n = 6, s = 2$. -/
theorem example_3_7_bcgcSupport :
    bcgcSupport 6 2 0 = ({0, 1, 2} : Finset (Fin 6)) ∧
    bcgcSupport 6 2 1 = ({1, 2, 3} : Finset (Fin 6)) ∧
    bcgcSupport 6 2 2 = ({2, 3, 4} : Finset (Fin 6)) ∧
    bcgcSupport 6 2 3 = ({3, 4, 5} : Finset (Fin 6)) ∧
    bcgcSupport 6 2 4 = ({4, 5, 0} : Finset (Fin 6)) ∧
    bcgcSupport 6 2 5 = ({5, 0, 1} : Finset (Fin 6)) := by
  simp only [example_3_7_bcgcSupport_table]
  decide

/-- Example 3.7: For $n = 6, s = 2$,
$\mathbf{B} = \mathrm{Circ}(1, 1, 1, 0, 0, 0)$. -/
theorem example_3_7_bcgcMatrix_eq_rowCirculant :
    bcgcMatrix 6 2 = Matrix.rowCirculant (![1, 1, 1, 0, 0, 0] : Fin 6 → ℝ) := by
  rw [bcgcMatrix_eq_rowCirculant_of_dvd (by decide) (by decide)]
  congr 1
  ext l
  rw [bcgcMatrix_apply, show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, example_3_7_bcgcSupport.1]
  fin_cases l <;> simp

/-- Example 3.7 (`\label{example1}`, explicit $6 \times 6$ matrix): `bcgcMatrix 6 2` agrees entry
by entry with the $6 \times 6$ circulant matrix `ex37Matrix`. -/
theorem example_3_7_bcgcMatrix_eq_explicit : bcgcMatrix 6 2 = ex37Matrix := by
  ext i l
  rw [bcgcMatrix_apply, example_3_7_bcgcSupport_table i]
  fin_cases i <;> fin_cases l <;> simp [ex37Support, ex37Matrix]

/-- Example 3.7: $\mathbf{b}_0 + \mathbf{b}_3 = \mathbf{1}_{1 \times 6}$ for
$n = 6, s = 2$. -/
theorem example_3_7_row_sum_0 : bcgcMatrix 6 2 0 + bcgcMatrix 6 2 3 = onesVec 6 := by
  have h := sum_bcgcClass_bcgcMatrix_eq_onesVec (n := 6) (s := 2) (by decide) 0
  rw [example_3_7_bcgcClass_0] at h
  exact (Finset.sum_pair (f := fun i : Fin 6 ↦ (bcgcMatrix 6 2 i : Fin 6 → ℝ))
    (show (0 : Fin 6) ≠ 3 by decide)).symm.trans h

/-- Example 3.7: $\mathbf{b}_1 + \mathbf{b}_4 = \mathbf{1}_{1 \times 6}$ for
$n = 6, s = 2$. -/
theorem example_3_7_row_sum_1 : bcgcMatrix 6 2 1 + bcgcMatrix 6 2 4 = onesVec 6 := by
  have h := sum_bcgcClass_bcgcMatrix_eq_onesVec (n := 6) (s := 2) (by decide) 1
  rw [example_3_7_bcgcClass_1] at h
  exact (Finset.sum_pair (f := fun i : Fin 6 ↦ (bcgcMatrix 6 2 i : Fin 6 → ℝ))
    (show (1 : Fin 6) ≠ 4 by decide)).symm.trans h

/-- Example 3.7: $\mathbf{b}_2 + \mathbf{b}_5 = \mathbf{1}_{1 \times 6}$ for
$n = 6, s = 2$. -/
theorem example_3_7_row_sum_2 : bcgcMatrix 6 2 2 + bcgcMatrix 6 2 5 = onesVec 6 := by
  have h := sum_bcgcClass_bcgcMatrix_eq_onesVec (n := 6) (s := 2) (by decide) 2
  rw [example_3_7_bcgcClass_2] at h
  exact (Finset.sum_pair (f := fun i : Fin 6 ↦ (bcgcMatrix 6 2 i : Fin 6 → ℝ))
    (show (2 : Fin 6) ≠ 5 by decide)).symm.trans h

/-- Example 3.7: The three congruence classes $K_0, K_1, K_2$ induce the three
data partitions $\{\{0,1,2\},\{3,4,5\}\}$, $\{\{1,2,3\},\{4,5,0\}\}$, and
$\{\{2,3,4\},\{5,0,1\}\}$. -/
theorem example_3_7_partitions :
    (bcgcClass 6 2 0).image (bcgcSupport 6 2) =
      ({({0, 1, 2} : Finset (Fin 6)), {3, 4, 5}} : Finset (Finset (Fin 6))) ∧
    (bcgcClass 6 2 1).image (bcgcSupport 6 2) =
      ({({1, 2, 3} : Finset (Fin 6)), {4, 5, 0}} : Finset (Finset (Fin 6))) ∧
    (bcgcClass 6 2 2).image (bcgcSupport 6 2) =
      ({({2, 3, 4} : Finset (Fin 6)), {5, 0, 1}} : Finset (Finset (Fin 6))) := by
  rw [example_3_7_bcgcClass_0, example_3_7_bcgcClass_1, example_3_7_bcgcClass_2]
  simp only [Finset.image_insert, Finset.image_singleton, example_3_7_bcgcSupport_table]
  decide

/-- Example 3.7: The three data partitions induced by $K_0, K_1, K_2$ for
$n = 6, s = 2$ are pairwise distinct. -/
theorem example_3_7_partitions_pairwise_ne :
    (bcgcClass 6 2 0).image (bcgcSupport 6 2) ≠ (bcgcClass 6 2 1).image (bcgcSupport 6 2) ∧
    (bcgcClass 6 2 0).image (bcgcSupport 6 2) ≠ (bcgcClass 6 2 2).image (bcgcSupport 6 2) ∧
    (bcgcClass 6 2 1).image (bcgcSupport 6 2) ≠ (bcgcClass 6 2 2).image (bcgcSupport 6 2) := by
  rw [example_3_7_partitions.1, example_3_7_partitions.2.1, example_3_7_partitions.2.2]
  decide

/-- Example 3.7 (`\label{example1}`, stragglers $0$ and $1$): When workers $0$ and $1$ straggle,
class $K_2 = \{2, 5\}$ is complete and recovers
$(\mathbf{g}_2 + \mathbf{g}_3 + \mathbf{g}_4) + (\mathbf{g}_5 + \mathbf{g}_0 + \mathbf{g}_1) =
\mathbf{g}$. -/
theorem example_3_7_recovery_stragglers_0_1 (g : Fin 6 → V) :
    bcgcClass 6 2 2 ⊆ (Finset.univ \ ({0, 1} : Finset (Fin 6))) ∧
    IsDecodingVector (bcgcMatrix 6 2) (Finset.univ \ ({0, 1} : Finset (Fin 6)))
      (indicatorVec (bcgcClass 6 2 2)) ∧
    ∑ i ∈ bcgcClass 6 2 2, encodedGrad (bcgcMatrix 6 2) g i = fullGrad g ∧
    (g 2 + g 3 + g 4) + (g 5 + g 0 + g 1) = fullGrad g := by
  have hsub : bcgcClass 6 2 2 ⊆ (Finset.univ \ ({0, 1} : Finset (Fin 6))) := by
    rw [example_3_7_bcgcClass_2]; decide
  refine ⟨hsub, ?_, sum_bcgcClass_encodedGrad_eq_fullGrad (by decide) 2 g, ?_⟩
  · rw [isDecodingVector_iff, suppVec_indicatorVec, indicatorVec_vecMul]
    exact ⟨hsub, sum_bcgcClass_bcgcMatrix_eq_onesVec (by decide) 2⟩
  · rw [fullGrad_def, Fin.sum_univ_six]; abel

/-- Example 3.7 (`\label{example1}`, stragglers $1$ and $2$): When workers $1$ and $2$ straggle,
class $K_0 = \{0, 3\}$ is complete and recovers
$(\mathbf{g}_0 + \mathbf{g}_1 + \mathbf{g}_2) + (\mathbf{g}_3 + \mathbf{g}_4 + \mathbf{g}_5) =
\mathbf{g}$. -/
theorem example_3_7_recovery_stragglers_1_2 (g : Fin 6 → V) :
    bcgcClass 6 2 0 ⊆ (Finset.univ \ ({1, 2} : Finset (Fin 6))) ∧
    IsDecodingVector (bcgcMatrix 6 2) (Finset.univ \ ({1, 2} : Finset (Fin 6)))
      (indicatorVec (bcgcClass 6 2 0)) ∧
    ∑ i ∈ bcgcClass 6 2 0, encodedGrad (bcgcMatrix 6 2) g i = fullGrad g ∧
    (g 0 + g 1 + g 2) + (g 3 + g 4 + g 5) = fullGrad g := by
  have hsub : bcgcClass 6 2 0 ⊆ (Finset.univ \ ({1, 2} : Finset (Fin 6))) := by
    rw [example_3_7_bcgcClass_0]; decide
  refine ⟨hsub, ?_, sum_bcgcClass_encodedGrad_eq_fullGrad (by decide) 0 g, ?_⟩
  · rw [isDecodingVector_iff, suppVec_indicatorVec, indicatorVec_vecMul]
    exact ⟨hsub, sum_bcgcClass_bcgcMatrix_eq_onesVec (by decide) 0⟩
  · rw [fullGrad_def, Fin.sum_univ_six]; abel

end Example37Divisible

/-! ### Example 3.8: Non-Divisible Case $n = 11, s = 2$ -/

section Example38NonDivisible

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Example 3.8: For $n = 11, s = 2$, we have $\ell = 11 / 3 = 3$,
$r = 11 \bmod 3 = 2$, $|K_0| = |K_1| = 4$, and $|K_2| = 3$. -/
theorem example_3_8_div_mod :
    11 / (2 + 1) = 3 ∧ 11 % (2 + 1) = 2 ∧
      #(bcgcClass 11 2 0) = 4 ∧ #(bcgcClass 11 2 1) = 4 ∧ #(bcgcClass 11 2 2) = 3 := by
  simp only [card_bcgcClass_eq_ite]
  decide

/-- Example 3.8: $K_0 = \{0, 3, 6, 9\}$ for $n = 11, s = 2$. -/
theorem example_3_8_bcgcClass_0 : bcgcClass 11 2 0 = ({0, 3, 6, 9} : Finset (Fin 11)) := by
  ext i; rw [mem_bcgcClass_iff]; revert i; decide

/-- Example 3.8: $K_1 = \{1, 4, 7, 10\}$ for $n = 11, s = 2$. -/
theorem example_3_8_bcgcClass_1 : bcgcClass 11 2 1 = ({1, 4, 7, 10} : Finset (Fin 11)) := by
  ext i; rw [mem_bcgcClass_iff]; revert i; decide

/-- Example 3.8: $K_2 = \{2, 5, 8\}$ for $n = 11, s = 2$. -/
theorem example_3_8_bcgcClass_2 : bcgcClass 11 2 2 = ({2, 5, 8} : Finset (Fin 11)) := by
  ext i; rw [mem_bcgcClass_iff]; revert i; decide

private lemma mem_bcgcSupport_11_2 {i l : Fin 11} :
    l ∈ bcgcSupport 11 2 i ↔
      (l.1 + 11 - i.1) % 11 < if i.1 < 8 then 3 else if i.1 < 9 then 5 else 2 := by
  rw [mem_bcgcSupport_iff_sub_mod_lt, bcgcSupportLen_eq_piecewise (by decide)]

/-- Explicit $11 \times 11$ binary encoding matrix displayed in Example 3.8. -/
def ex38Matrix : Matrix (Fin 11) (Fin 11) ℝ :=
  Matrix.of ![
    ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  ]

theorem ex38Matrix_def :
    ex38Matrix = Matrix.of ![
      ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
      ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    ] := by rfl

private def ex38Support : Fin 11 → Finset (Fin 11) :=
  ![{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 5}, {4, 5, 6}, {5, 6, 7},
    {6, 7, 8}, {7, 8, 9}, {8, 9, 10, 0, 1}, {9, 10}, {10, 0}]

private lemma example_3_8_bcgcSupport_table :
    ∀ i : Fin 11, bcgcSupport 11 2 i = ex38Support i := by
  have h : ∀ i l : Fin 11,
      ((l.1 + 11 - i.1) % 11 < if i.1 < 8 then 3 else if i.1 < 9 then 5 else 2) ↔
        l ∈ ex38Support i := by decide
  intro i; ext l; rw [mem_bcgcSupport_11_2, h i l]

/-- Example 3.8: For class $K_2 = \{2, 5, 8\}$, the supports are
$S_2 = \{2, 3, 4\}$, $S_5 = \{5, 6, 7\}$, and $S_8 = \{8, 9, 10, 0, 1\}$. -/
theorem example_3_8_bcgcSupport_class_2 :
    bcgcSupport 11 2 2 = ({2, 3, 4} : Finset (Fin 11)) ∧
    bcgcSupport 11 2 5 = ({5, 6, 7} : Finset (Fin 11)) ∧
    bcgcSupport 11 2 8 = ({8, 9, 10, 0, 1} : Finset (Fin 11)) := by
  simp only [example_3_8_bcgcSupport_table]
  decide

/-- Example 3.8 (`\label{ex:nd}`, explicit $11 \times 11$ matrix): `bcgcMatrix 11 2` agrees entry
by entry with the exact $11 \times 11$ binary matrix `ex38Matrix`. -/
theorem example_3_8_bcgcMatrix_eq : bcgcMatrix 11 2 = ex38Matrix := by
  ext i l
  rw [bcgcMatrix_apply, example_3_8_bcgcSupport_table i]
  fin_cases i <;> fin_cases l <;> simp [ex38Support, ex38Matrix]

/-- Example 3.8: The first $n - s - 1 = 8$ rows ($0 \le i < 8$) of
$\mathbf{B}$ have weight $3$ and are consecutive cyclic shifts of
$\mathbf{b}_0 = \mathbf{1}_{\{0, 1, 2\}}$. -/
theorem example_3_8_first_eight_rows {i : Fin 11} (hi : i.1 < 8) :
    hammingNorm (bcgcMatrix 11 2 i) = 3 ∧
      bcgcMatrix 11 2 i = Matrix.rowCirculant (bcgcMatrix 11 2 0) i := by
  have hi' : i.1 < 11 - 2 - 1 := hi
  refine ⟨?_, bcgcMatrix_row_eq_rowCirculant_of_lt hi'⟩
  rw [hammingNorm_bcgcMatrix_row, bcgcSupportLen_of_lt hi']

/-- Example 3.8: The last three rows (workers $8, 9, 10$ forming block
$\mathbf{B}_2$) have weights $5$, $2$, and $2$. -/
theorem example_3_8_last_three_rowWeights :
    hammingNorm (bcgcMatrix 11 2 8) = 5 ∧
    hammingNorm (bcgcMatrix 11 2 9) = 2 ∧
    hammingNorm (bcgcMatrix 11 2 10) = 2 := by
  simp only [hammingNorm_bcgcMatrix_row, bcgcSupportLen_eq_piecewise (by decide : 2 < 11)]
  decide

/-- Example 3.8: Every column $l \in [11]$ of $\mathbf{B}$ has weight $3$. -/
theorem example_3_8_colWeight (l : Fin 11) :
    hammingNorm ((bcgcMatrix 11 2)ᵀ l) = 3 :=
  hammingNorm_bcgcMatrix_col (by decide) l

/-- Example 3.8: $\mathbf{b}_2 + \mathbf{b}_5 + \mathbf{b}_8 =
\mathbf{1}_{1 \times 11}$. -/
theorem example_3_8_row_sum_class_2 :
    bcgcMatrix 11 2 2 + bcgcMatrix 11 2 5 + bcgcMatrix 11 2 8 = onesVec 11 := by
  have h := sum_bcgcClass_bcgcMatrix_eq_onesVec (n := 11) (s := 2) (by decide) 2
  simp_rw [bcgcMatrix_row_eq_indicatorVec] at h ⊢
  rw [example_3_8_bcgcClass_2,
    Finset.sum_insert (show (2 : Fin 11) ∉ ({5, 8} : Finset (Fin 11)) by decide),
    Finset.sum_pair (show (5 : Fin 11) ≠ 8 by decide), ← add_assoc] at h
  exact h

/-- Example 3.8 (`\label{ex:nd}`, stragglers $0$ and $1$): When workers $0$ and $1$ straggle,
class $K_2 = \{2, 5, 8\}$ is complete and recovers
$\mathbf{g} = (\mathbf{g}_2 + \mathbf{g}_3 + \mathbf{g}_4) +
(\mathbf{g}_5 + \mathbf{g}_6 + \mathbf{g}_7) +
(\mathbf{g}_8 + \mathbf{g}_9 + \mathbf{g}_{10} + \mathbf{g}_0 + \mathbf{g}_1)$. -/
theorem example_3_8_recovery_stragglers_0_1 (g : Fin 11 → V) :
    bcgcClass 11 2 2 ⊆ (Finset.univ \ ({0, 1} : Finset (Fin 11))) ∧
    IsDecodingVector (bcgcMatrix 11 2) (Finset.univ \ ({0, 1} : Finset (Fin 11)))
      (indicatorVec (bcgcClass 11 2 2)) ∧
    ∑ i ∈ bcgcClass 11 2 2, encodedGrad (bcgcMatrix 11 2) g i = fullGrad g ∧
    (g 2 + g 3 + g 4) + (g 5 + g 6 + g 7) + (g 8 + g 9 + g 10 + g 0 + g 1) = fullGrad g := by
  have hsub : bcgcClass 11 2 2 ⊆ (Finset.univ \ ({0, 1} : Finset (Fin 11))) := by
    rw [example_3_8_bcgcClass_2]; decide
  refine ⟨hsub, ?_, sum_bcgcClass_encodedGrad_eq_fullGrad (by decide) 2 g, ?_⟩
  · rw [isDecodingVector_iff, suppVec_indicatorVec, indicatorVec_vecMul]
    exact ⟨hsub, sum_bcgcClass_bcgcMatrix_eq_onesVec (by decide) 2⟩
  · have huniv : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [fullGrad_def, huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; abel

/-- Example 3.8 (`\label{ex:nd}`, threshold $n - s = 9$): Data chunk $2$ is held only by workers
$\{0, 1, 2\}$, so if workers $0, 1, 2$ straggle, no remaining worker holds chunk $2$. -/
theorem example_3_8_workersHoldingChunk_2 :
    workersHoldingChunk 11 2 2 = ({0, 1, 2} : Finset (Fin 11)) := by
  ext i
  rw [mem_workersHoldingChunk_iff, mem_bcgcSupport_11_2]
  revert i; decide

/-- Example 3.8 (`\label{ex:nd}`, threshold optimality): For $n = 11, s = 2$ and any nontrivial
real vector space $W$, the exact recovery threshold of `bcgcMatrix 11 2` is $9$, and when
workers $0, 1, 2$ straggle ($I = [11] \setminus \{0, 1, 2\}$, $|I| = 8$), no decoder recovers
`fullGrad`. -/
theorem example_3_8_threshold {W : Type*} [AddCommGroup W] [Module ℝ W] [Nontrivial W] :
    let I : Finset (Fin 11) := Finset.univ \ {0, 1, 2}
    IsExactRecoveryThreshold W (bcgcMatrix 11 2) 9 ∧
      ¬ ∃ dec : (I → W) → W,
        ∀ g : Fin 11 → W, dec (fun i : I ↦ encodedGrad (bcgcMatrix 11 2) g i.1) = fullGrad g := by
  intro I
  refine ⟨isExactRecoveryThreshold_bcgcMatrix (n := 11) (s := 2) (by decide), ?_⟩
  have h :=
    (not_exists_decoder_bcgcMatrix_of_card_lt (V := W) (n := 11) (s := 2) (by decide) 2).2
  dsimp only [I]
  rwa [← example_3_8_workersHoldingChunk_2]

end Example38NonDivisible

end Papers.arxiv_2610_20087
