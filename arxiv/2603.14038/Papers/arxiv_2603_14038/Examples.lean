module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srihari Nanniyur, Siddhartha Jayanti,
   "Machine-Verifying Toom-Cook Multiplication with Integer Evaluation Points",
   arXiv:2603.14038, https://arxiv.org/abs/2603.14038. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14038.Correctness
public import Papers.arxiv_2603_14038.Defs
public import Papers.arxiv_2603_14038.Termination

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Concrete Examples and Intended-Domain Non-Vacuity Witnesses

This module verifies the motivating Toom-3 large-evaluation-points example from Section 3.1.1 of
Srihari Nanniyur and Siddhartha Jayanti,
*Machine-Verifying Toom-Cook Multiplication with Integer Evaluation Points* (`arXiv:2603.14038`),
and provides non-degenerate intended-domain joint-hypothesis witnesses for all headline theorems.

## Main definitions

- `toom3LargePoints`: the 5 evaluation points `⟨10^10, 10^10 + 1, ..., 10^10 + 4⟩` from §3.1.1.
- `toom25MixedPoints`: asymmetric Toom-2.5 evaluation points `⟨-2, -1, 0, 2⟩` with mixed signs.

## Main results

- `toom3_example_problemSize`, `toom3_example_evals`, `toom3_example_nextProblemSize`,
  `toom3_example_threshold`: full verification of the §3.1.1 example (`P = 3`, all 10 21-digit
  subproblem evaluations, `P' = 21 > 3`, and `θ = 33`).
- `toom25_recursive_witness`: joint intended-domain non-vacuity witness with `k_x = 2 ≠ k_y = 3`,
  signed operands `x = -123456`, `y = 78901`, and `P = 6 > 4 = θ`, strictly entering the recursive
  branch and simultaneously exercising Theorem 1, Lemma 5, and Theorem 2.
-/

public section

namespace Papers.arxiv_2603_14038

/-! ### Helper for exact base-`b` digit counts -/

/-- Exact digit-count characterization: if `b ^ k ≤ |x| < b ^ (k + 1)` with `1 < b`, then
`digitCount b x = k + 1`. -/
private theorem digitCount_eq_succ_of_bounds {base k : ℕ} (hBase : 1 < base) {x : ℤ}
    (hLo : base ^ k ≤ x.natAbs) (hHi : x.natAbs < base ^ (k + 1)) :
    digitCount base x = k + 1 := by
  have hLe : digitCount base x ≤ k + 1 := (digitCount_le_iff hBase x).mpr hHi
  have hGt : k < digitCount base x := (Nat.lt_digits_length_iff hBase x.natAbs).mpr hLo
  omega

/-! ### Section 3.1.1: Toom-3 example with large evaluation points -/

/-- Evaluation point vector `⟨10^10, 10^10 + 1, 10^10 + 2, 10^10 + 3, 10^10 + 4⟩` from §3.1.1. -/
@[expose, nolint defsWithUnderscore]
def toom3LargePoints : Vector ℤ (3 + 3 - 1) :=
  Vector.ofFn fun i : Fin (3 + 3 - 1) ↦ (10 ^ 10 : ℤ) + (i.val : ℤ)

/-- Entry formula for `toom3LargePoints`. -/
private theorem toom3LargePoints_get (i : Fin 5) :
    toom3LargePoints.get i = (10 ^ 10 : ℤ) + (i.val : ℤ) := by
  simp only [toom3LargePoints, Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  rfl

/-- The evaluation points in `toom3LargePoints` are pairwise distinct. -/
theorem toom3LargePoints_injective : Function.Injective toom3LargePoints.get := by
  intro i j hij
  rw [toom3LargePoints_get i, toom3LargePoints_get j] at hij
  exact Fin.ext (by omega)

/-- In the §3.1.1 Toom-3 example (`b = 10, x = 123, y = 456`), the initial problem size is `3`. -/
theorem toom3_example_problemSize : problemSize 10 123 456 = 3 := by
  rw [problemSize_eq_max]
  have hx : digitCount 10 123 = 3 := digitCount_eq_succ_of_bounds (k := 2) (by decide)
    (by norm_num) (by norm_num)
  have hy : digitCount 10 456 = 3 := digitCount_eq_succ_of_bounds (k := 2) (by decide)
    (by norm_num) (by norm_num)
  rw [hx, hy, max_self]

/-- In the §3.1.1 Toom-3 example, `splitBase 3 3 10 (123 : ℕ) (456 : ℕ) = 10`. -/
private theorem toom3_example_splitBase :
    splitBase 3 3 10 ((123 : ℕ) : ℤ) ((456 : ℕ) : ℤ) = 10 := by
  have hx : digitCount 10 ((123 : ℕ) : ℤ) = 3 := digitCount_eq_succ_of_bounds (k := 2) (by decide)
    (by norm_num) (by norm_num)
  have hy : digitCount 10 ((456 : ℕ) : ℤ) = 3 := digitCount_eq_succ_of_bounds (k := 2) (by decide)
    (by norm_num) (by norm_num)
  rw [splitBase_eq_of_digitCounts hx hy]
  norm_num

/-- Exact verification of all five pairs of 21-digit sub-multiplication operands listed in §3.1.1
for `p(u) = u^2 + 2u + 3` and `q(u) = 4u^2 + 5u + 6` at `10^10 + d` (`d = 0, ..., 4`). -/
theorem toom3_example_evals :
    let pCoeffs := splitCoeffs 3 3 3 10 123 456 123
    let qCoeffs := splitCoeffs 3 3 3 10 123 456 456
    (evalVecPoly pCoeffs (toom3LargePoints.get 0) = 100000000020000000003 ∧
      evalVecPoly qCoeffs (toom3LargePoints.get 0) = 400000000050000000006) ∧
    (evalVecPoly pCoeffs (toom3LargePoints.get 1) = 100000000040000000006 ∧
      evalVecPoly qCoeffs (toom3LargePoints.get 1) = 400000000130000000015) ∧
    (evalVecPoly pCoeffs (toom3LargePoints.get 2) = 100000000060000000011 ∧
      evalVecPoly qCoeffs (toom3LargePoints.get 2) = 400000000210000000032) ∧
    (evalVecPoly pCoeffs (toom3LargePoints.get 3) = 100000000080000000018 ∧
      evalVecPoly qCoeffs (toom3LargePoints.get 3) = 400000000290000000057) ∧
    (evalVecPoly pCoeffs (toom3LargePoints.get 4) = 100000000100000000027 ∧
      evalVecPoly qCoeffs (toom3LargePoints.get 4) = 400000000370000000090) := by
  intro pCoeffs qCoeffs
  have hB : splitBase 3 3 10 ((123 : ℕ) : ℤ) ((456 : ℕ) : ℤ) = 10 := toom3_example_splitBase
  have hp : ∀ u : ℤ, evalVecPoly pCoeffs u = 3 + 2 * u + 1 * u ^ 2 := by
    intro u
    rw [evalVecPoly_three]
    simp only [pCoeffs, splitCoeffs_get, hB]
    norm_num
  have hq : ∀ u : ℤ, evalVecPoly qCoeffs u = 6 + 5 * u + 4 * u ^ 2 := by
    intro u
    rw [evalVecPoly_three]
    simp only [qCoeffs, splitCoeffs_get, hB]
    norm_num
  simp only [hp, hq, toom3LargePoints_get]
  norm_num

/-- Helper proving `problemSize 10 a b = 21` whenever both `a` and `b` lie in `[10^20, 10^21)`. -/
private theorem problemSize_eq_21_of_bounds {a b : ℤ}
    (haLo : 10 ^ 20 ≤ a.natAbs) (haHi : a.natAbs < 10 ^ 21)
    (hbLo : 10 ^ 20 ≤ b.natAbs) (hbHi : b.natAbs < 10 ^ 21) :
    problemSize 10 a b = 21 := by
  rw [problemSize_eq_max,
    digitCount_eq_succ_of_bounds (k := 20) (by decide) haLo haHi,
    digitCount_eq_succ_of_bounds (k := 20) (by decide) hbLo hbHi, max_self]

/-- In the §3.1.1 Toom-3 example, every subproblem at depth `1` has 21 digits, so
`nextProblemSize = 21 > 3 = problemSize`, showing that problem size increases below `θ`. -/
theorem toom3_example_nextProblemSize :
    nextProblemSize 10 3 3 123 456 toom3LargePoints = 21 ∧
      problemSize 10 123 456 < nextProblemSize 10 3 3 123 456 toom3LargePoints := by
  have hEvals := toom3_example_evals
  dsimp only at hEvals
  rcases hEvals with ⟨⟨hp0, hq0⟩, ⟨hp1, hq1⟩, ⟨hp2, hq2⟩, ⟨hp3, hq3⟩, ⟨hp4, hq4⟩⟩
  have hSize (i : Fin 5) :
      problemSize 10
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 123) (toom3LargePoints.get i))
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 456) (toom3LargePoints.get i)) = 21 := by
    fin_cases i
    · change problemSize 10
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 123) (toom3LargePoints.get 0))
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 456) (toom3LargePoints.get 0)) = 21
      rw [hp0, hq0]
      exact problemSize_eq_21_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change problemSize 10
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 123) (toom3LargePoints.get 1))
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 456) (toom3LargePoints.get 1)) = 21
      rw [hp1, hq1]
      exact problemSize_eq_21_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change problemSize 10
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 123) (toom3LargePoints.get 2))
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 456) (toom3LargePoints.get 2)) = 21
      rw [hp2, hq2]
      exact problemSize_eq_21_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change problemSize 10
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 123) (toom3LargePoints.get 3))
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 456) (toom3LargePoints.get 3)) = 21
      rw [hp3, hq3]
      exact problemSize_eq_21_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change problemSize 10
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 123) (toom3LargePoints.get 4))
        (evalVecPoly (splitCoeffs 3 3 3 10 123 456 456) (toom3LargePoints.get 4)) = 21
      rw [hp4, hq4]
      exact problemSize_eq_21_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNext : nextProblemSize 10 3 3 123 456 toom3LargePoints = 21 := by
    apply le_antisymm
    · rw [nextProblemSize_le_iff]
      intro i
      exact (hSize i).le
    · have h0 := problemSize_eval_le_nextProblemSize 10 3 3 123 456 toom3LargePoints 0
      exact le_trans (hSize 0).ge h0
  refine ⟨hNext, ?_⟩
  rw [toom3_example_problemSize, hNext]
  decide

/-- For `toom3LargePoints` in base `10`, `maxEvalAbs = 10^10 + 4`, `evalOverhead = 22`, and
`baseCaseThreshold = 33`. -/
theorem toom3_example_threshold :
    baseCaseThreshold 10 3 3 toom3LargePoints = 33 := by
  have hVmax : maxEvalAbs 3 3 toom3LargePoints = 10 ^ 10 + 4 := by
    apply le_antisymm
    · rw [maxEvalAbs_le_iff]
      intro i
      rw [toom3LargePoints_get i]
      have hLt : i.val < 5 := i.isLt
      omega
    · have h4 := natAbs_le_maxEvalAbs 3 3 toom3LargePoints 4
      rw [toom3LargePoints_get 4] at h4
      exact le_trans (by norm_num) h4
  have hSum : ∑ j ∈ Finset.range 3, (10 ^ 10 + 4 : ℕ) ^ j = 100000000090000000021 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hCxy : digitCount 10 ((100000000090000000021 : ℕ) : ℤ) = 21 :=
    digitCount_eq_succ_of_bounds (k := 20) (by decide) (by norm_num) (by norm_num)
  have hCx : evalOverheadX 10 3 3 toom3LargePoints = 21 := by
    rw [evalOverheadX_eq_of_maxEvalAbs hVmax, hSum]
    exact hCxy
  have hCy : evalOverheadY 10 3 3 toom3LargePoints = 21 := by
    rw [evalOverheadY_eq_of_maxEvalAbs hVmax, hSum]
    exact hCxy
  have hC : evalOverhead 10 3 3 toom3LargePoints = 22 := by
    rw [evalOverhead_eq_of_parts hCx hCy]
    decide
  rw [baseCaseThreshold_eq_of_overhead hC]
  norm_num

/-! ### Asymmetric signed Toom-2.5 intended-domain non-vacuity witness -/

/-- Asymmetric Toom-2.5 (`k_x = 2, k_y = 3`) evaluation point vector `⟨-2, -1, 0, 2⟩` containing
negative, zero, and positive integers. -/
@[expose, nolint defsWithUnderscore]
def toom25MixedPoints : Vector ℤ (2 + 3 - 1) :=
  Vector.ofFn ![(-2 : ℤ), -1, 0, 2]

/-- Entry formula for `toom25MixedPoints`. -/
private theorem toom25MixedPoints_get (k : Fin 4) :
    toom25MixedPoints.get k = (![(-2 : ℤ), -1, 0, 2] : Fin 4 → ℤ) k := by
  simp only [toom25MixedPoints, Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  rfl

/-- The evaluation points in `toom25MixedPoints` are pairwise distinct. -/
theorem toom25MixedPoints_injective : Function.Injective toom25MixedPoints.get := by
  intro i j hij
  rw [toom25MixedPoints_get i, toom25MixedPoints_get j] at hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Joint intended-domain non-vacuity witness for asymmetric Toom-2.5 (`k_x = 2, k_y = 3`,
`base = 10`, mixed-sign distinct points `⟨-2, -1, 0, 2⟩`, signed operands `x = -123456`,
`y = 78901`):
1. `baseCaseThreshold = 4` and `problemSize = 6 > 4`, so `toomCook` strictly enters the recursive
   branch;
2. Theorem 1 (`nextProblemSize_lt_of_gt_threshold`) yields strict decrease `P' < 6`;
3. Theorem 2 (`toomCook_correctness`) yields `-9740801856`;
4. `depthMaxProblemSize` has `limsup ≤ 4`. -/
theorem toom25_recursive_witness :
    baseCaseThreshold 10 2 3 toom25MixedPoints = 4 ∧
      problemSize 10 (-123456) 78901 = 6 ∧
      (problemSize 10 (-123456) 78901 : ℚ) > baseCaseThreshold 10 2 3 toom25MixedPoints ∧
      nextProblemSize 10 2 3 (-123456) 78901 toom25MixedPoints < 6 ∧
      toomCook 10 2 3 (by decide) ⟨by decide, by decide⟩ (-123456) 78901
        toom25MixedPoints toom25MixedPoints_injective = (-9740801856 : ℚ) ∧
      Filter.limsup
        (fun n : ℕ ↦ (depthMaxProblemSize 10 2 3 toom25MixedPoints (-123456) 78901 n : ℝ))
        Filter.atTop ≤ (4 : ℝ) := by
  have hVmax : maxEvalAbs 2 3 toom25MixedPoints = 2 := by
    apply le_antisymm
    · rw [maxEvalAbs_le_iff]
      intro i
      rw [toom25MixedPoints_get i]
      fin_cases i <;> decide
    · have h0 := natAbs_le_maxEvalAbs 2 3 toom25MixedPoints 0
      rw [toom25MixedPoints_get 0] at h0
      exact h0
  have hCx : evalOverheadX 10 2 3 toom25MixedPoints = 1 := by
    rw [evalOverheadX_eq_of_maxEvalAbs hVmax]
    have hS : ∑ j ∈ Finset.range 2, (2 : ℕ) ^ j = 3 := by decide
    rw [hS]
    exact digitCount_eq_succ_of_bounds (k := 0) (by decide) (by norm_num) (by norm_num)
  have hCy : evalOverheadY 10 2 3 toom25MixedPoints = 1 := by
    rw [evalOverheadY_eq_of_maxEvalAbs hVmax]
    have hS : ∑ j ∈ Finset.range 3, (2 : ℕ) ^ j = 7 := by decide
    rw [hS]
    exact digitCount_eq_succ_of_bounds (k := 0) (by decide) (by norm_num) (by norm_num)
  have hC : evalOverhead 10 2 3 toom25MixedPoints = 2 := by
    rw [evalOverhead_eq_of_parts hCx hCy]
    decide
  have hTheta : baseCaseThreshold 10 2 3 toom25MixedPoints = 4 := by
    rw [baseCaseThreshold_eq_of_overhead hC]
    norm_num
  have hP : problemSize 10 (-123456) 78901 = 6 := by
    rw [problemSize_eq_max]
    have hx : digitCount 10 (-123456) = 6 := digitCount_eq_succ_of_bounds (k := 5) (by decide)
      (by norm_num) (by norm_num)
    have hy : digitCount 10 78901 = 5 := digitCount_eq_succ_of_bounds (k := 4) (by decide)
      (by norm_num) (by norm_num)
    rw [hx, hy]
    decide
  have hGt : (problemSize 10 (-123456) 78901 : ℚ) > baseCaseThreshold 10 2 3 toom25MixedPoints := by
    rw [hP, hTheta]
    norm_num
  have hNextLt : nextProblemSize 10 2 3 (-123456) 78901 toom25MixedPoints < 6 := by
    have hDec := nextProblemSize_lt_of_gt_threshold 2 3 10 (by decide) ⟨by decide, by decide⟩
      (-123456) 78901 toom25MixedPoints hGt
    rwa [hP] at hDec
  have hCorr :
      toomCook 10 2 3 (by decide) ⟨by decide, by decide⟩ (-123456) 78901
        toom25MixedPoints toom25MixedPoints_injective = (-9740801856 : ℚ) := by
    rw [toomCook_correctness]
    norm_num
  have hLim :
      Filter.limsup
        (fun n : ℕ ↦ (depthMaxProblemSize 10 2 3 toom25MixedPoints (-123456) 78901 n : ℝ))
        Filter.atTop ≤ (4 : ℝ) := by
    have hL := depthMaxProblemSize_limsup_le_threshold 2 3 10 (by decide) ⟨by decide, by decide⟩
      toom25MixedPoints (-123456) 78901
    simpa only [hTheta, Rat.cast_ofNat] using hL
  exact ⟨hTheta, hP, hGt, hNextLt, hCorr, hLim⟩

end Papers.arxiv_2603_14038

end
