module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueying Lou, Youle Xu, Qichun Wang, "The
   Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116", arXiv:2610.17897 (v2),
   https://arxiv.org/abs/2610.17897v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17897.BentDistance
public import Papers.arxiv_2610_17897.DobbertinLowerBound
public import Papers.arxiv_2610_17897.RadicalSplit

/-!
# Proof that $|v_L| = 1$, Theorem 1 ($NLB_8 = 116$), and Section 4 Open Problems

This module formalizes Subsections 3.4–3.5 and Section 4 of arXiv:2610.17897v2 under standard
Lean axioms, completing the proof of Theorem 1 and recording the paper's open problems:

1. **Subsection 3.4 ($|v_L| = 1$: Equation (16), Lemma 5, and Proposition 4)**:
   `card_supp_splitVecUL`, `sum_splitVecUL_sq`, `fourierHadamard_splitVecU_snoc`,
   `walshTransform_snoc_zero_add_snoc_one_zero`, `four_dvd_fourierHadamard_splitVecUL`
   (Equation (16)), `six_le_card_quadRestriction_zero_abs_fourierHadamard_four` (Lemma 5),
   `even_countZeroVL`, `countZeroVL_ne_two`, `countZeroVL_eq_zero` (Proposition 4), and
   `abs_splitVecVL_eq_one`.
2. **Subsection 3.5 (Completion of the proof and Theorem 1)**:
   `exists_isNormalized118Pair_of_maxBalancedNonlinearity_eight_eq_118`,
   `countNegEpsVL_mem`, `not_isRadicalNormalized118Pair`, `not_isNormalized118Pair`,
   `reedMullerNonlinearity_ne_118_of_isZModBalanced_eight`,
   `maxBalancedNonlinearity_eight_ne_118`,
   `reedMullerNonlinearity_le_116_of_isZModBalanced_eight`,
   `max_reedMullerNonlinearity_isZModBalanced_eight_eq_116`,
   `maxBalancedNonlinearity_eight_eq_116`, `dobbertin_recursion_four`,
   `twenty_four_le_maxAbsWalsh_of_isZModBalanced_eight`,
   `min_maxAbsWalsh_isZModBalanced_eight_eq_24`, and
   `coveringRadiusRM_one_eight_isResilient_zero_eq_116`.
3. **Dobbertin's Conjecture, $\mathrm{RM}(1, 9)$ bound, and Section 4 Open Problems**:
   `DobbertinConjectureAt`, `dobbertinConjectureAt_one`, `dobbertinConjectureAt_two`,
   `dobbertinConjectureAt_three`, `dobbertinConjectureAt_four`, `DobbertinConjecture`,
   `dobbertinConjecture_iff_forall_ge_four`,
   `maxBalancedNonlinearity_eight_eq_116_of_dobbertinConjectureAt_four`,
   `min_maxAbsWalsh_eight_eq_24_of_dobbertinConjectureAt_four`,
   `reedMullerCoveringRadius_one_nine_le_244`, `OpenProblemOne`, `OpenProblemTwoValue`,
   `OpenProblemThree`, `OpenProblemFour`, and `openProblemFour_at_four`.

## Main declarations

* `Papers.arxiv_2610_17897.card_supp_splitVecUL`,
  `Papers.arxiv_2610_17897.sum_splitVecUL_sq`,
  `Papers.arxiv_2610_17897.fourierHadamard_splitVecU_snoc`,
  `Papers.arxiv_2610_17897.walshTransform_snoc_zero_add_snoc_one_zero`,
  `Papers.arxiv_2610_17897.four_dvd_fourierHadamard_splitVecUL`,
  `Papers.arxiv_2610_17897.six_le_card_quadRestriction_zero_abs_fourierHadamard_four`,
  `Papers.arxiv_2610_17897.even_countZeroVL`,
  `Papers.arxiv_2610_17897.countZeroVL_ne_two`,
  `Papers.arxiv_2610_17897.countZeroVL_eq_zero`,
  `Papers.arxiv_2610_17897.abs_splitVecVL_eq_one`.
* `Papers.arxiv_2610_17897.exists_isNormalized118Pair_of_maxBalancedNonlinearity_eight_eq_118`,
  `Papers.arxiv_2610_17897.countNegEpsVL_mem`,
  `Papers.arxiv_2610_17897.not_isRadicalNormalized118Pair`,
  `Papers.arxiv_2610_17897.not_isNormalized118Pair`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_ne_118_of_isZModBalanced_eight`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_eight_ne_118`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_116_of_isZModBalanced_eight`,
  `Papers.arxiv_2610_17897.max_reedMullerNonlinearity_isZModBalanced_eight_eq_116`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_eight_eq_116`,
  `Papers.arxiv_2610_17897.dobbertin_recursion_four`,
  `Papers.arxiv_2610_17897.twenty_four_le_maxAbsWalsh_of_isZModBalanced_eight`,
  `Papers.arxiv_2610_17897.min_maxAbsWalsh_isZModBalanced_eight_eq_24`,
  `Papers.arxiv_2610_17897.coveringRadiusRM_one_eight_isResilient_zero_eq_116`.
* `Papers.arxiv_2610_17897.DobbertinConjectureAt`,
  `Papers.arxiv_2610_17897.dobbertinConjectureAt_def`,
  `Papers.arxiv_2610_17897.dobbertinConjectureAt_iff`,
  `Papers.arxiv_2610_17897.dobbertinConjectureAt_one`,
  `Papers.arxiv_2610_17897.dobbertinConjectureAt_two`,
  `Papers.arxiv_2610_17897.dobbertinConjectureAt_three`,
  `Papers.arxiv_2610_17897.dobbertinConjectureAt_four`,
  `Papers.arxiv_2610_17897.DobbertinConjecture`,
  `Papers.arxiv_2610_17897.dobbertinConjecture_def`,
  `Papers.arxiv_2610_17897.dobbertinConjecture_iff_forall_ge_four`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_eight_eq_116_of_dobbertinConjectureAt_four`,
  `Papers.arxiv_2610_17897.min_maxAbsWalsh_eight_eq_24_of_dobbertinConjectureAt_four`,
  `Papers.arxiv_2610_17897.reedMullerCoveringRadius_one_nine_le_244`,
  `Papers.arxiv_2610_17897.OpenProblemOne`,
  `Papers.arxiv_2610_17897.openProblemOne_def`,
  `Papers.arxiv_2610_17897.OpenProblemTwoValue`,
  `Papers.arxiv_2610_17897.openProblemTwoValue_def`,
  `Papers.arxiv_2610_17897.OpenProblemThree`,
  `Papers.arxiv_2610_17897.openProblemThree_def`,
  `Papers.arxiv_2610_17897.OpenProblemFour`,
  `Papers.arxiv_2610_17897.openProblemFour_def`,
  `Papers.arxiv_2610_17897.openProblemFour_at_four`.

## Source correspondence

* Section 1 (lines 43–47, 53–55), Section 2 (line 117), Section 3.4 (lines 392–464, Equation
  (16), Lemma 5, Proposition 4), Section 3.5 (lines 508–522, Theorem 1), and Section 4 (lines
  523–536, Open Problems 1–4) of `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

None in this module (see `Papers.arxiv_2610_17897.SpectralTransforms`,
`Papers.arxiv_2610_17897.BentDistance`, and `README.md#formalization-notes`).
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Subsection 3.4: Equation (16), Lemma 5, and Proposition 4 ($z = 0$, $|v_L| = 1$) -/

private lemma abs_splitVecUL_le_one (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    |splitVecUL g Q y| ≤ 1 := by
  rw [splitVecUL_def]
  exact abs_splitVecU_le_one g (Fin.snoc y (quadRadVal Q))

private lemma abs_splitVecVL_le_one (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    |splitVecVL g Q y| ≤ 1 := by
  rw [splitVecVL_def]
  exact abs_splitVecV_le_one g (Fin.snoc y (quadRadVal Q))

private lemma splitVecUL_cases (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    splitVecUL g Q y = -1 ∨ splitVecUL g Q y = 0 ∨ splitVecUL g Q y = 1 := by
  have hle := abs_splitVecUL_le_one g Q y
  rw [abs_le] at hle
  omega

private lemma splitVecVL_cases (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    splitVecVL g Q y = -1 ∨ splitVecVL g Q y = 0 ∨ splitVecVL g Q y = 1 := by
  have hle := abs_splitVecVL_le_one g Q y
  rw [abs_le] at hle
  omega

private lemma splitVecUL_sq_eq_abs (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    splitVecUL g Q y ^ 2 = |splitVecUL g Q y| := by
  rcases splitVecUL_cases g Q y with h | h | h <;> simp [h]

private lemma splitVecUL_ne_zero_iff_splitVecVL_eq_zero (g : BoolFun 8) (Q : BoolFun 7)
    (y : Fin 6 → ZMod 2) :
    splitVecUL g Q y ≠ 0 ↔ splitVecVL g Q y = 0 := by
  rw [splitVecUL_def, splitVecVL_def, splitVecU_def, splitVecV_def]
  generalize g (Fin.snoc (Fin.snoc y (quadRadVal Q)) 0) = a
  generalize g (Fin.snoc (Fin.snoc y (quadRadVal Q)) 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

private lemma splitVecUL_sq_eq_ite_splitVecVL_zero (g : BoolFun 8) (Q : BoolFun 7)
    (y : Fin 6 → ZMod 2) :
    splitVecUL g Q y ^ 2 = if splitVecVL g Q y = 0 then 1 else 0 := by
  rw [splitVecUL_def, splitVecVL_def, splitVecU_def, splitVecV_def]
  generalize g (Fin.snoc (Fin.snoc y (quadRadVal Q)) 0) = a
  generalize g (Fin.snoc (Fin.snoc y (quadRadVal Q)) 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- The support of $u_L$ has cardinality $z = \mathrm{countZeroVL}(g, Q)$
(Section 3.4, line 393). -/
theorem card_supp_splitVecUL (g : BoolFun 8) (Q : BoolFun 7) :
    (Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecUL g Q y ≠ 0)).card =
      countZeroVL g Q := by
  rw [countZeroVL_def]
  have hset :
      Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecUL g Q y ≠ 0) =
        Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecVL g Q y = 0) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      splitVecUL_ne_zero_iff_splitVecVL_eq_zero]
  rw [hset]

/-- The sum of squares $\sum_{y \in \mathbb{F}_2^6} u_L(y)^2$ equals
$z = \mathrm{countZeroVL}(g, Q)$. -/
theorem sum_splitVecUL_sq (g : BoolFun 8) (Q : BoolFun 7) :
    (∑ y : Fin 6 → ZMod 2, splitVecUL g Q y ^ 2) = (countZeroVL g Q : ℤ) := by
  simp_rw [splitVecUL_sq_eq_ite_splitVecVL_zero]
  rw [countZeroVL_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl

/-- For any $g \in B_8$, $Q \in B_7$, $a \in \mathbb{F}_2^6$, and $j \in \mathbb{F}_2$,
$(H_7 u)(a, j) = (-1)^{j \lambda} ((H_6 u_L)(a) + (-1)^j (H_6 u_R)(a))$
(Section 3.4, lines 394–395). -/
theorem fourierHadamard_splitVecU_snoc (g : BoolFun 8) (Q : BoolFun 7)
    (a : Fin 6 → ZMod 2) (j : ZMod 2) :
    fourierHadamard 7 (splitVecU g) (Fin.snoc a j) =
      zmod2SignInt (j * quadRadVal Q) *
        (fourierHadamard 6 (splitVecUL g Q) a +
          zmod2SignInt j * fourierHadamard 6 (splitVecUR g Q) a) := by
  rw [fourierHadamard_def, sum_fin7_snoc_quadRadVal Q, fourierHadamard_def, fourierHadamard_def,
    mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [dotProduct_snoc, zmod2SignInt_add, splitVecUL_def]
    ring
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [dotProduct_snoc, mul_add, mul_one, zmod2SignInt_add, zmod2SignInt_add, splitVecUR_def]
    ring

/-- Under `IsRadicalNormalized118Pair g Q`,
$W_g((a, 0), 0) + W_g((a, 1), 0) = 4\,(H_6 u_L)(a)$ for all $a \in \mathbb{F}_2^6$
(Section 3.4, lines 395–397). -/
theorem walshTransform_snoc_zero_add_snoc_one_zero {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (a : Fin 6 → ZMod 2) :
    walshTransform g (Fin.snoc (Fin.snoc a 0) 0) +
      walshTransform g (Fin.snoc (Fin.snoc a 1) 0) =
      4 * fourierHadamard 6 (splitVecUL g Q) a := by
  rw [walshTransform_snoc_zero_eq_two_mul_fourierHadamard,
    walshTransform_snoc_zero_eq_two_mul_fourierHadamard,
    fourierHadamard_splitVecU_snoc g Q a 0,
    fourierHadamard_splitVecU_snoc g Q a 1,
    quadRadVal_eq_zero h, mul_zero, mul_zero, zmod2SignInt_zero, zmod2SignInt_one]
  ring

/-- Under `IsRadicalNormalized118Pair g Q`, $(H_6 u_L)(a) \equiv 0 \pmod 4$, i.e.,
$4 \mid (H_6 u_L)(a)$, for every $a \in \mathbb{F}_2^6$
(Equation (16), Section 3.4, line 403). -/
theorem four_dvd_fourierHadamard_splitVecUL {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (a : Fin 6 → ZMod 2) :
    (4 : ℤ) ∣ fourierHadamard 6 (splitVecUL g Q) a := by
  have hnorm := (isRadicalNormalized118Pair_iff g Q).mp h |>.1
  have hcong := ((isNormalized118Pair_iff g Q).mp hnorm).2.2.2.2.2
  have h0 := hcong (Fin.snoc a 0) 0
  have h1 := hcong (Fin.snoc a 1) 0
  rw [quad_snoc_eq_quadRestriction h a 0, ZMod.val_zero] at h0
  rw [quad_snoc_eq_quadRestriction h a 1, ZMod.val_zero] at h1
  have hsum := h0.add h1
  rw [walshTransform_snoc_zero_add_snoc_one_zero h a] at hsum
  rw [Int.ModEq] at hsum
  omega

private lemma abs_fourierHadamard_splitVecUL_le_countZeroVL (g : BoolFun 8) (Q : BoolFun 7)
    (a : Fin 6 → ZMod 2) :
    |fourierHadamard 6 (splitVecUL g Q) a| ≤ (countZeroVL g Q : ℤ) := by
  rw [fourierHadamard_def, ← sum_splitVecUL_sq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [abs_mul, abs_zmod2SignInt, mul_one, splitVecUL_sq_eq_abs]

private lemma sum_zmod2SignInt_quadRestriction_mul_fourierHadamard_sq
    (g : BoolFun 8) (Q : BoolFun 7) :
    (∑ a : Fin 6 → ZMod 2,
      zmod2SignInt (quadRestriction Q a) * fourierHadamard 6 (splitVecUL g Q) a ^ 2) =
    ∑ x : Fin 6 → ZMod 2, ∑ y : Fin 6 → ZMod 2,
      splitVecUL g Q x * splitVecUL g Q y *
        walshTransform (quadRestriction Q) (x + y) := by
  have hsq : ∀ a : Fin 6 → ZMod 2,
      zmod2SignInt (quadRestriction Q a) * fourierHadamard 6 (splitVecUL g Q) a ^ 2 =
      ∑ x : Fin 6 → ZMod 2, ∑ y : Fin 6 → ZMod 2,
        splitVecUL g Q x * splitVecUL g Q y *
          zmod2SignInt (quadRestriction Q a + dotProduct a (x + y)) := fun a ↦ by
    rw [sq, fourierHadamard_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [dotProduct_add, zmod2SignInt_add, zmod2SignInt_add]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [walshTransform_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dotProduct_comm (x + y) a]

private lemma walshTransform_quadRestriction_zero {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    walshTransform (quadRestriction Q) 0 = 8 := by
  have h0 := walshTransform_zero_eq (quadRestriction Q)
  rw [hammingNorm_quadRestriction_eq_28 h] at h0
  norm_num at h0
  exact h0

private lemma splitVecUL_quad_kernel_pointwise {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (x y : Fin 6 → ZMod 2) :
    (if x = y then 16 * splitVecUL g Q x ^ 2 else 0) -
      8 * (splitVecUL g Q x ^ 2 * splitVecUL g Q y ^ 2) ≤
      splitVecUL g Q x * splitVecUL g Q y *
        walshTransform (quadRestriction Q) (x + y) := by
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, vec_add_self, walshTransform_quadRestriction_zero h]
    rcases splitVecUL_cases g Q x with hx | hx | hx <;> rw [hx] <;> decide
  · rw [ite_eq_right hxy]
    have hb := (isZModBent_two_mul_iff_abs_walshTransform_eq (k := 3) (quadRestriction Q)).mp
      (isZModBent_quadRestriction h) (x + y)
    norm_num at hb
    have hw_cases : walshTransform (quadRestriction Q) (x + y) = -8 ∨
        walshTransform (quadRestriction Q) (x + y) = 8 := by
      rcases eq_or_eq_neg_of_abs_eq hb with h8 | h8 <;> omega
    rcases splitVecUL_cases g Q x with hx | hx | hx <;>
      rcases splitVecUL_cases g Q y with hy | hy | hy <;>
      rcases hw_cases with hw | hw <;>
      rw [hx, hy, hw] <;> decide

/-- Under `IsRadicalNormalized118Pair g Q`, if $z \in \{4, 6\}$, then
$|\{a \in \mathbb{F}_2^6 : p(a) = 0 \land |(H_6 u_L)(a)| = 4\}| \ge 6$
(Lemma 5, Section 3.4, lines 405–431). -/
theorem six_le_card_quadRestriction_zero_abs_fourierHadamard_four {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q)
    (hz : countZeroVL g Q ∈ ({4, 6} : Finset ℕ)) :
    6 ≤ (Finset.univ.filter (fun a : Fin 6 → ZMod 2 ↦
      quadRestriction Q a = 0 ∧ |fourierHadamard 6 (splitVecUL g Q) a| = 4)).card := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  have hsum_sign :
      16 * (countZeroVL g Q : ℤ) - 8 * (countZeroVL g Q : ℤ) ^ 2 ≤
        ∑ a : Fin 6 → ZMod 2,
          zmod2SignInt (quadRestriction Q a) * fourierHadamard 6 (splitVecUL g Q) a ^ 2 := by
    rw [sum_zmod2SignInt_quadRestriction_mul_fourierHadamard_sq]
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6 → ZMod 2)))
      fun x _ ↦ Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6 → ZMod 2)))
        fun y _ ↦ splitVecUL_quad_kernel_pointwise h x y
    have hlhs :
        (∑ x : Fin 6 → ZMod 2, ∑ y : Fin 6 → ZMod 2,
          ((if x = y then 16 * splitVecUL g Q x ^ 2 else 0) -
            8 * (splitVecUL g Q x ^ 2 * splitVecUL g Q y ^ 2))) =
        16 * (countZeroVL g Q : ℤ) - 8 * (countZeroVL g Q : ℤ) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib]
      have hdiag :
          (∑ x : Fin 6 → ZMod 2, ∑ y : Fin 6 → ZMod 2,
            if x = y then 16 * splitVecUL g Q x ^ 2 else 0) =
          16 * (countZeroVL g Q : ℤ) := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
          sum_splitVecUL_sq]
      have hprod :
          (∑ x : Fin 6 → ZMod 2, ∑ y : Fin 6 → ZMod 2,
            8 * (splitVecUL g Q x ^ 2 * splitVecUL g Q y ^ 2)) =
          8 * (countZeroVL g Q : ℤ) ^ 2 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_splitVecUL_sq]
        ring
      rw [hdiag, hprod]
    rw [hlhs] at hle
    exact hle
  have hparseval :
      (∑ a : Fin 6 → ZMod 2, fourierHadamard 6 (splitVecUL g Q) a ^ 2) =
        64 * (countZeroVL g Q : ℤ) := by
    rw [sum_fourierHadamard_sq, sum_splitVecUL_sq]
    rfl
  have hpt_eq : ∀ a : Fin 6 → ZMod 2,
      (1 + zmod2SignInt (quadRestriction Q a)) * fourierHadamard 6 (splitVecUL g Q) a ^ 2 =
        32 * (if quadRestriction Q a = 0 ∧
          |fourierHadamard 6 (splitVecUL g Q) a| = 4 then (1 : ℤ) else 0) := fun a ↦ by
    have hdvd := four_dvd_fourierHadamard_splitVecUL h a
    have habs_le := abs_fourierHadamard_splitVecUL_le_countZeroVL g Q a
    have hle6 : |fourierHadamard 6 (splitVecUL g Q) a| ≤ 6 := by
      rcases hz with hz4 | hz6 <;> omega
    rcases zmod2_eq_zero_or_one (quadRestriction Q a) with hp0 | hp1
    · rw [hp0, zmod2SignInt_zero]
      rcases hdvd with ⟨k, hk⟩
      have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
        rw [hk, abs_le] at hle6; omega
      rcases hk_cases with rfl | rfl | rfl <;> simp [hk]
    · simp [hp1]
  have hcomb :
      (∑ a : Fin 6 → ZMod 2,
        (1 + zmod2SignInt (quadRestriction Q a)) * fourierHadamard 6 (splitVecUL g Q) a ^ 2) =
      32 * ((Finset.univ.filter (fun a : Fin 6 → ZMod 2 ↦
        quadRestriction Q a = 0 ∧ |fourierHadamard 6 (splitVecUL g Q) a| = 4)).card : ℤ) := by
    simp_rw [hpt_eq, ← Finset.mul_sum]
    rw [Finset.card_filter, Nat.cast_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl
  have hcomb_expand :
      (∑ a : Fin 6 → ZMod 2,
        (1 + zmod2SignInt (quadRestriction Q a)) * fourierHadamard 6 (splitVecUL g Q) a ^ 2) =
      (∑ a : Fin 6 → ZMod 2, fourierHadamard 6 (splitVecUL g Q) a ^ 2) +
        (∑ a : Fin 6 → ZMod 2,
          zmod2SignInt (quadRestriction Q a) * fourierHadamard 6 (splitVecUL g Q) a ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hcomb_expand, hparseval] at hcomb
  rcases hz with hz4 | hz6
  · rw [hz4] at hsum_sign hcomb; norm_num at hsum_sign hcomb; omega
  · rw [hz6] at hsum_sign hcomb; norm_num at hsum_sign hcomb; omega

/-- Under `IsRadicalNormalized118Pair g Q`, the count $z = \mathrm{countZeroVL}(g, Q)$ is even
(Section 3.4, lines 435–437). -/
theorem even_countZeroVL {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    Even (countZeroVL g Q) := by
  have hdvd4 := four_dvd_fourierHadamard_splitVecUL h 0
  have hpt : ∀ y : Fin 6 → ZMod 2,
      (2 : ℤ) ∣ (splitVecUL g Q y * zmod2SignInt (dotProduct 0 y) - splitVecUL g Q y ^ 2) :=
    fun y ↦ by
      rw [zero_dotProduct, zmod2SignInt_zero, mul_one]
      rcases splitVecUL_cases g Q y with hy | hy | hy <;> rw [hy] <;> decide
  have hsum_dvd :
      (2 : ℤ) ∣ ∑ y : Fin 6 → ZMod 2,
        (splitVecUL g Q y * zmod2SignInt (dotProduct 0 y) - splitVecUL g Q y ^ 2) :=
    Finset.dvd_sum fun y _ ↦ hpt y
  rw [Finset.sum_sub_distrib, ← fourierHadamard_def, sum_splitVecUL_sq] at hsum_dvd
  rw [even_iff_two_dvd]
  rcases hdvd4 with ⟨k, hk⟩
  rcases hsum_dvd with ⟨m, hm⟩
  omega

/-- Under `IsRadicalNormalized118Pair g Q`, $z \neq 2$ (Section 3.4, lines 438–439). -/
theorem countZeroVL_ne_two {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    countZeroVL g Q ≠ 2 := by
  intro hz2
  have hcard2 :
      (Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecUL g Q y ≠ 0)).card = 2 := by
    rw [card_supp_splitVecUL, hz2]
  obtain ⟨x₁, x₂, hx_ne, hsupp_eq⟩ := Finset.card_eq_two.mp hcard2
  have hx₁_mem : x₁ ∈ Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecUL g Q y ≠ 0) := by
    rw [hsupp_eq]; simp
  have hx₂_mem : x₂ ∈ Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecUL g Q y ≠ 0) := by
    rw [hsupp_eq]; simp
  have hu₁_ne : splitVecUL g Q x₁ ≠ 0 := (Finset.mem_filter.mp hx₁_mem).2
  have hu₂_ne : splitVecUL g Q x₂ ≠ 0 := (Finset.mem_filter.mp hx₂_mem).2
  have hu₁ : splitVecUL g Q x₁ = -1 ∨ splitVecUL g Q x₁ = 1 := by
    rcases splitVecUL_cases g Q x₁ with h1 | h0 | h1
    · exact Or.inl h1
    · exact False.elim (hu₁_ne h0)
    · exact Or.inr h1
  have hu₂ : splitVecUL g Q x₂ = -1 ∨ splitVecUL g Q x₂ = 1 := by
    rcases splitVecUL_cases g Q x₂ with h1 | h0 | h1
    · exact Or.inl h1
    · exact False.elim (hu₂_ne h0)
    · exact Or.inr h1
  have hsum_two : ∀ a : Fin 6 → ZMod 2,
      fourierHadamard 6 (splitVecUL g Q) a =
        splitVecUL g Q x₁ * zmod2SignInt (dotProduct a x₁) +
          splitVecUL g Q x₂ * zmod2SignInt (dotProduct a x₂) := fun a ↦ by
    rw [fourierHadamard_def]
    have hsub : ({x₁, x₂} : Finset (Fin 6 → ZMod 2)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub, Finset.sum_pair hx_ne]
    intro y _ hy
    rw [← hsupp_eq, Finset.mem_filter] at hy
    have hy0 : splitVecUL g Q y = 0 := by
      by_contra hne
      exact hy ⟨Finset.mem_univ y, hne⟩
    rw [hy0, zero_mul]
  have hnot_eq : ¬ ∀ k : Fin 6, x₁ k = x₂ k := fun hall ↦ hx_ne (funext hall)
  push Not at hnot_eq
  obtain ⟨k, hk⟩ := hnot_eq
  have hdiff_k : x₁ k + x₂ k = 1 := by
    rcases zmod2_eq_zero_or_one (x₁ k) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (x₂ k) with h2 | h2
    · exact False.elim (hk (h1.trans h2.symm))
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
    · exact False.elim (hk (h1.trans h2.symm))
  let a₁ : Fin 6 → ZMod 2 := Pi.single k 1
  have hdot₀_1 : dotProduct (0 : Fin 6 → ZMod 2) x₁ = 0 := zero_dotProduct x₁
  have hdot₀_2 : dotProduct (0 : Fin 6 → ZMod 2) x₂ = 0 := zero_dotProduct x₂
  have hdot₁_add : dotProduct a₁ x₁ + dotProduct a₁ x₂ = 1 := by
    rw [← dotProduct_add]
    simp [a₁, hdiff_k]
  have hsign₁ : zmod2SignInt (dotProduct a₁ x₂) = -zmod2SignInt (dotProduct a₁ x₁) := by
    rcases zmod2_eq_zero_or_one (dotProduct a₁ x₁) with hd1 | hd1 <;>
      rcases zmod2_eq_zero_or_one (dotProduct a₁ x₂) with hd2 | hd2 <;>
      rw [hd1, hd2] at hdot₁_add ⊢ <;>
      first | exact False.elim (by revert hdot₁_add; decide) | simp
  have hdvd₀ := four_dvd_fourierHadamard_splitVecUL h 0
  have hdvd₁ := four_dvd_fourierHadamard_splitVecUL h a₁
  rw [hsum_two 0, hdot₀_1, hdot₀_2, zmod2SignInt_zero, mul_one, mul_one] at hdvd₀
  rw [hsum_two a₁, hsign₁] at hdvd₁
  have hs₁ : zmod2SignInt (dotProduct a₁ x₁) = -1 ∨ zmod2SignInt (dotProduct a₁ x₁) = 1 := by
    rcases zmod2_eq_zero_or_one (dotProduct a₁ x₁) with hd | hd <;> rw [hd] <;> simp
  rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2 <;> rcases hs₁ with hs | hs <;>
    rw [h1, h2] at hdvd₀ hdvd₁ <;> rw [hs] at hdvd₁ <;> omega

/-- Under `IsRadicalNormalized118Pair g Q`, $z = \mathrm{countZeroVL}(g, Q) = 0$
(Proposition 4, Section 3.4, lines 432–462). -/
theorem countZeroVL_eq_zero {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    countZeroVL g Q = 0 := by
  have heven := even_countZeroVL h
  have hne2 := countZeroVL_ne_two h
  have hfifteen := eq_fifteen_relations h
  have hlem4 := two_mul_suppCardVR_le h
  have hle6 : countZeroVL g Q ≤ 6 := by
    obtain ⟨m, hm⟩ := heven
    omega
  by_contra hne0
  have hmem46 : countZeroVL g Q ∈ ({4, 6} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨m, hm⟩ := heven
    omega
  have hlem5 := six_le_card_quadRestriction_zero_abs_fourierHadamard_four h hmem46
  let S : Finset (Fin 6 → ZMod 2) :=
    Finset.univ.filter (fun a : Fin 6 → ZMod 2 ↦
      quadRestriction Q a = 0 ∧ |fourierHadamard 6 (splitVecUL g Q) a| = 4)
  have hex_zero : ∀ a ∈ S,
      walshTransform g (Fin.snoc (Fin.snoc a 0) 0) = 0 ∨
        walshTransform g (Fin.snoc (Fin.snoc a 1) 0) = 0 := by
    intro a ha
    rcases (Finset.mem_filter.mp ha).2 with ⟨hp0, habs4⟩
    have hnorm := ((isRadicalNormalized118Pair_iff g Q).mp h).1
    have hQ0 : Q (Fin.snoc a 0) = 0 := by rw [quad_snoc_eq_quadRestriction h a 0, hp0]
    have hQ1 : Q (Fin.snoc a 1) = 0 := by rw [quad_snoc_eq_quadRestriction h a 1, hp0]
    have hm0 := walshTransform_snoc_zero_mem_of_quad_eq_zero hnorm hQ0
    have hm1 := walshTransform_snoc_zero_mem_of_quad_eq_zero hnorm hQ1
    have hsum := walshTransform_snoc_zero_add_snoc_one_zero h a
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    have h4 : fourierHadamard 6 (splitVecUL g Q) a = -4 ∨
        fourierHadamard 6 (splitVecUL g Q) a = 4 := by
      rcases eq_or_eq_neg_of_abs_eq habs4 with h' | h' <;> omega
    rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;>
      rcases h4 with hu | hu <;> omega
  let jFun : (Fin 6 → ZMod 2) → ZMod 2 := fun a ↦
    if walshTransform g (Fin.snoc (Fin.snoc a 0) 0) = 0 then 0 else 1
  let embS : (Fin 6 → ZMod 2) ↪ (Fin 7 → ZMod 2) :=
    { toFun := fun a ↦ Fin.snoc a (jFun a)
      inj' := fun a₁ a₂ heq ↦ by
        ext k
        have hk := congr_fun heq (Fin.castSucc k)
        simpa using hk }
  have hsub_zero :
      S.map embS ⊆
        Finset.univ.filter (fun b : Fin 7 → ZMod 2 ↦
          walshTransform g (Fin.snoc b 0) = 0) := by
    intro b hb
    rw [Finset.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change walshTransform g (Fin.snoc (Fin.snoc a (jFun a)) 0) = 0
    dsimp only [jFun]
    split_ifs with h0
    · exact h0
    · rcases hex_zero a ha with h0' | h1'
      · exact False.elim (h0 h0')
      · exact h1'
  have hh0_ge6 : 6 ≤ walshCount g 0 := by
    have hnorm := ((isRadicalNormalized118Pair_iff g Q).mp h).1
    rw [walshCount_zero_eq_card_snoc_zero hnorm]
    calc
      6 ≤ S.card := hlem5
      _ = (S.map embS).card := (Finset.card_map embS).symm
      _ ≤ _ := Finset.card_le_card hsub_zero
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem46
  rcases hmem46 with hz4 | hz6 <;> omega

/-- Under `IsRadicalNormalized118Pair g Q`, $|v_L(y)| = 1$ for every $y \in \mathbb{F}_2^6$
(Section 3.4, line 463). -/
theorem abs_splitVecVL_eq_one {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (y : Fin 6 → ZMod 2) :
    |splitVecVL g Q y| = 1 := by
  have hz0 := countZeroVL_eq_zero h
  rw [countZeroVL_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz0
  have hne0 : splitVecVL g Q y ≠ 0 := hz0 (Finset.mem_univ y)
  rcases splitVecVL_cases g Q y with h1 | h0 | h1
  · rw [h1]; rfl
  · exact False.elim (hne0 h0)
  · rw [h1]; rfl

/-! ### 2. Subsection 3.5: Completion of the proof and Theorem 1 ($NLB_8 = 116$) -/

/-- Under `IsRadicalNormalized118Pair g Q`, $w = \mathrm{countNegEpsVL}(g, Q) \in \{4, 5, 6\}$
(Section 3.5, lines 511–518). -/
theorem countNegEpsVL_mem {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    countNegEpsVL g Q ∈ ({4, 5, 6} : Finset ℕ) := by
  have hz0 := countZeroVL_eq_zero h
  have hfifteen := eq_fifteen_relations h
  have hh0 := two_le_walshCount_zero_of_isNormalized118Pair
    ((isRadicalNormalized118Pair_iff g Q).mp h).1
  have hlem4 := two_mul_suppCardVR_le h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- No pair $(g, Q) \in B_8 \times B_7$ can satisfy `IsRadicalNormalized118Pair g Q`
(Section 3.5, lines 508–521). -/
theorem not_isRadicalNormalized118Pair (g : BoolFun 8) (Q : BoolFun 7) :
    ¬ IsRadicalNormalized118Pair g Q := by
  intro h
  let f₁ : BoolFun 6 := fun y ↦ if bentSignEps Q y = 1 then 0 else 1
  let f₂ : BoolFun 6 := fun y ↦ if splitVecVL g Q y = 1 then 0 else 1
  have hf₁_sign : ∀ y : Fin 6 → ZMod 2, zmod2SignInt (f₁ y) = bentSignEps Q y := fun y ↦ by
    have he := abs_bentSignEps h y
    have he_cases : bentSignEps Q y = -1 ∨ bentSignEps Q y = 1 := by
      rcases eq_or_eq_neg_of_abs_eq he with h1 | h1 <;> omega
    dsimp only [f₁]
    rcases he_cases with h1 | h1 <;> simp [h1]
  have hf₂_sign : ∀ y : Fin 6 → ZMod 2, zmod2SignInt (f₂ y) = splitVecVL g Q y := fun y ↦ by
    have hv := abs_splitVecVL_eq_one h y
    have hv_cases : splitVecVL g Q y = -1 ∨ splitVecVL g Q y = 1 := by
      rcases eq_or_eq_neg_of_abs_eq hv with h1 | h1 <;> omega
    dsimp only [f₂]
    rcases hv_cases with h1 | h1 <;> simp [h1]
  have hf₁_bent : BooleanFunction.IsZModBent f₁ := by
    refine (isZModBent_two_mul_iff_abs_walshTransform_eq (k := 3) f₁).mpr fun a ↦ ?_
    rw [walshTransform_eq_fourierHadamard, show (fun x ↦ zmod2SignInt (f₁ x)) = bentSignEps Q from
      funext hf₁_sign, fourierHadamard_bentSignEps h a, abs_mul]
    rcases zmod2_eq_zero_or_one (quadRestriction Q a) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hdist : hammingDist f₁ f₂ = countNegEpsVL g Q := by
    rw [hammingDist_eq_hammingNorm_add, ← card_boolSupp_eq_hammingNorm, boolSupp_def,
      countNegEpsVL_def]
    have hset :
        Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ (f₁ + f₂) y = 1) =
          Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦
            splitVecVL g Q y = -bentSignEps Q y) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
      have he := abs_bentSignEps h y
      have hv := abs_splitVecVL_eq_one h y
      have he_cases : bentSignEps Q y = -1 ∨ bentSignEps Q y = 1 := by
        rcases eq_or_eq_neg_of_abs_eq he with h1 | h1 <;> omega
      have hv_cases : splitVecVL g Q y = -1 ∨ splitVecVL g Q y = 1 := by
        rcases eq_or_eq_neg_of_abs_eq hv with h1 | h1 <;> omega
      dsimp only [f₁, f₂]
      rcases he_cases with h1 | h1 <;> rcases hv_cases with h2 | h2 <;>
        rw [h1, h2] <;> decide
    rw [hset]
  have hdist_mem : hammingDist f₁ f₂ ∈ ({4, 5, 6} : Finset ℕ) := by
    rw [hdist]
    exact countNegEpsVL_mem h
  have hnl_le26 := reedMullerNonlinearity_le_26_of_isZModBent_of_hammingDist_mem hf₁_bent hdist_mem
  have hmax_le10 : maxAbsWalsh f₂ ≤ 10 := by
    rw [maxAbsWalsh_def]
    refine Finset.sup'_le _ _ fun a _ ↦ ?_
    have hle10 := abs_fourierHadamard_splitVecVL_add_VR_le_ten h a
    have hR_nonneg : 0 ≤ |fourierHadamard 6 (splitVecVR g Q) a| := abs_nonneg _
    have hwf₂ : walshTransform f₂ a = fourierHadamard 6 (splitVecVL g Q) a := by
      rw [walshTransform_eq_fourierHadamard,
        show (fun x ↦ zmod2SignInt (f₂ x)) = splitVecVL g Q from funext hf₂_sign]
    have habs : |walshTransform f₂ a| ≤ 10 := by
      rw [hwf₂]; omega
    rw [← Int.natCast_natAbs] at habs
    exact_mod_cast habs
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f₂
  omega

/-- No pair $(g, Q) \in B_8 \times B_7$ can satisfy `IsNormalized118Pair g Q`. -/
theorem not_isNormalized118Pair (g : BoolFun 8) (Q : BoolFun 7) :
    ¬ IsNormalized118Pair g Q := by
  intro h
  obtain ⟨g', Q', h', _, _⟩ := exists_isRadicalNormalized118Pair_of_isNormalized118Pair h
  exact not_isRadicalNormalized118Pair g' Q' h'

/-- **Proposition 1** (Section 3.1, line 157): if $NLB_8 = 118$, then there exist $g \in B_8$
and $Q \in B_7$ satisfying `IsNormalized118Pair g Q`. -/
theorem exists_isNormalized118Pair_of_maxBalancedNonlinearity_eight_eq_118
    (h : maxBalancedNonlinearity 8 = 118) :
    ∃ (g : BoolFun 8) (Q : BoolFun 7), IsNormalized118Pair g Q := by
  obtain ⟨_, f, hf, hnl⟩ := (maxBalancedNonlinearity_eq_iff (by decide)).mp h
  exact exists_isNormalized118Pair_of_nonlinearity_118 hf hnl

/-- No balanced $8$-variable Boolean function $f \in B_8$ has nonlinearity $118$. -/
theorem reedMullerNonlinearity_ne_118_of_isZModBalanced_eight {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≠ 118 := by
  intro hnl
  obtain ⟨g, Q, h⟩ := exists_isNormalized118Pair_of_nonlinearity_118 hf hnl
  exact not_isNormalized118Pair g Q h

/-- The maximum balanced nonlinearity $NLB_8$ is not $118$. -/
theorem maxBalancedNonlinearity_eight_ne_118 : maxBalancedNonlinearity 8 ≠ 118 := by
  intro h
  obtain ⟨g, Q, hpair⟩ := exists_isNormalized118Pair_of_maxBalancedNonlinearity_eight_eq_118 h
  exact not_isNormalized118Pair g Q hpair

/-- **Theorem 1 (Upper Bound)**: Every balanced $8$-variable Boolean function $f \in B_8$ has
nonlinearity at most $116$ (Section 3.5, Theorem 1, line 509). -/
theorem reedMullerNonlinearity_le_116_of_isZModBalanced_eight {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 116 := by
  rcases reedMullerNonlinearity_le_116_or_eq_118_of_isZModBalanced_eight hf with hle | heq
  · exact hle
  · exact False.elim (reedMullerNonlinearity_ne_118_of_isZModBalanced_eight hf heq)

/-- **Theorem 1**: The maximum nonlinearity of $8$-variable balanced Boolean functions is $116$:
every balanced $f \in B_8$ satisfies $\mathrm{nl}(f) \le 116$, and there exists an explicit
balanced $f \in B_8$ achieving $\mathrm{nl}(f) = 116$ (Section 3.5, Theorem 1, line 509). -/
theorem max_reedMullerNonlinearity_isZModBalanced_eight_eq_116 :
    (∀ f : BoolFun 8, BooleanFunction.IsZModBalanced f →
        ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 116) ∧
      ∃ f : BoolFun 8, BooleanFunction.IsZModBalanced f ∧
        ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 116 :=
  ⟨fun _ hf ↦ reedMullerNonlinearity_le_116_of_isZModBalanced_eight hf,
    ⟨balancedEightWitness, isZModBalanced_balancedEightWitness,
      reedMullerNonlinearity_balancedEightWitness⟩⟩

/-- **Theorem 1 ($NLB_8 = 116$)**: The maximum nonlinearity of balanced $8$-variable Boolean
functions equals $116$. -/
theorem maxBalancedNonlinearity_eight_eq_116 : maxBalancedNonlinearity 8 = 116 :=
  (maxBalancedNonlinearity_eq_iff (by decide)).mpr
    max_reedMullerNonlinearity_isZModBalanced_eight_eq_116

/-- Dobbertin's conjectured recursion holds with equality at $n = 4$:
$NLB_8 = 2^{2 \cdot 4 - 1} - 2^4 + NLB_4$ (Section 1, lines 45–47 and 55). -/
theorem dobbertin_recursion_four :
    maxBalancedNonlinearity 8 = 2 ^ (2 * 4 - 1) - 2 ^ 4 + maxBalancedNonlinearity 4 := by
  rw [maxBalancedNonlinearity_eight_eq_116, maxBalancedNonlinearity_four_eq_four]
  decide

/-- **Corollary (Minimum Walsh Peak)**: Every balanced $8$-variable Boolean function $f \in B_8$
has maximum absolute Walsh coefficient $\max_{\omega \in \mathbb{F}_2^8} |W_f(\omega)| \ge 24$,
achieved by `balancedEightWitness` (Abstract, line 24, and Section 1, line 47). -/
theorem twenty_four_le_maxAbsWalsh_of_isZModBalanced_eight {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) :
    24 ≤ maxAbsWalsh f := by
  have hle := reedMullerNonlinearity_le_116_of_isZModBalanced_eight hf
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  omega

/-- **Corollary (Exact Minimum Walsh Peak)**: The minimum Walsh peak among balanced $8$-variable
Boolean functions is $24$, bounded below for all balanced $f \in B_8$ and attained by
`balancedEightWitness`. -/
theorem min_maxAbsWalsh_isZModBalanced_eight_eq_24 :
    (∀ f : BoolFun 8, BooleanFunction.IsZModBalanced f → 24 ≤ maxAbsWalsh f) ∧
      ∃ f : BoolFun 8, BooleanFunction.IsZModBalanced f ∧ maxAbsWalsh f = 24 :=
  ⟨fun _ hf ↦ twenty_four_le_maxAbsWalsh_of_isZModBalanced_eight hf,
    ⟨balancedEightWitness, isZModBalanced_balancedEightWitness,
      maxAbsWalsh_balancedEightWitness⟩⟩

/-- **Corollary (Covering Radius of $\mathrm{RM}(1, 8)$ in $0$-Resilient Functions)**: The relative
covering radius of the first-order Reed–Muller code $\mathrm{RM}(1, 8)$ inside the set of
$0$-resilient $8$-variable Boolean functions equals $116$ (Abstract, lines 25–26; Section 1,
lines 53–55; Section 2, line 117). -/
theorem coveringRadiusRM_one_eight_isResilient_zero_eq_116 :
    InformationTheory.relativeCoveringRadius
      (TauCeti.reedMullerCode (ZMod 2) 1 8 : Set (BoolFun 8))
      {f : BoolFun 8 | BooleanFunction.IsResilient 0 f} = 116 :=
  (coveringRadiusRM_one_isResilient_zero_eq_nlb (m := 8) (by decide)).trans
    maxBalancedNonlinearity_eight_eq_116

/-! ### 3. Dobbertin's Conjecture and Section 4 Open Problems -/

/-- Dobbertin's conjectured recursion at parameter $n \ge 1$:
$NLB_{2n} = 2^{2n - 1} - 2^n + NLB_n$ (Section 1, lines 43–47). -/
def DobbertinConjectureAt (n : ℕ) : Prop :=
  1 ≤ n ∧ maxBalancedNonlinearity (2 * n) = 2 ^ (2 * n - 1) - 2 ^ n + maxBalancedNonlinearity n

/-- Definitional formula for `DobbertinConjectureAt`. -/
theorem dobbertinConjectureAt_def (n : ℕ) :
    DobbertinConjectureAt n =
      (1 ≤ n ∧
        maxBalancedNonlinearity (2 * n) =
          2 ^ (2 * n - 1) - 2 ^ n + maxBalancedNonlinearity n) := by rfl

/-- Unfolding equivalence for `DobbertinConjectureAt`. -/
@[simp, grind =] theorem dobbertinConjectureAt_iff (n : ℕ) :
    DobbertinConjectureAt n ↔
      1 ≤ n ∧
        maxBalancedNonlinearity (2 * n) =
          2 ^ (2 * n - 1) - 2 ^ n + maxBalancedNonlinearity n := by rfl

/-- Dobbertin's conjectured recursion holds at $n = 1$. -/
theorem dobbertinConjectureAt_one : DobbertinConjectureAt 1 :=
  (dobbertinConjectureAt_iff 1).mpr ⟨by decide, dobbertin_recursion_one⟩

/-- Dobbertin's conjectured recursion holds at $n = 2$. -/
theorem dobbertinConjectureAt_two : DobbertinConjectureAt 2 :=
  (dobbertinConjectureAt_iff 2).mpr ⟨by decide, dobbertin_recursion_two⟩

/-- Dobbertin's conjectured recursion holds at $n = 3$. -/
theorem dobbertinConjectureAt_three : DobbertinConjectureAt 3 :=
  (dobbertinConjectureAt_iff 3).mpr ⟨by decide, dobbertin_recursion_three⟩

/-- Dobbertin's conjectured recursion holds at $n = 4$ (established by Theorem 1). -/
theorem dobbertinConjectureAt_four : DobbertinConjectureAt 4 :=
  (dobbertinConjectureAt_iff 4).mpr ⟨by decide, dobbertin_recursion_four⟩

/-- Dobbertin's full conjecture over all $n \ge 1$ (Section 1, lines 43–47). -/
def DobbertinConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → DobbertinConjectureAt n

/-- Definitional formula for `DobbertinConjecture`. -/
theorem dobbertinConjecture_def :
    DobbertinConjecture = (∀ n : ℕ, 1 ≤ n → DobbertinConjectureAt n) := by rfl

/-- Since `DobbertinConjectureAt` holds unconditionally for $n = 1, 2, 3$, Dobbertin's full
conjecture reduces to $\forall n \ge 4$, `DobbertinConjectureAt n` (Section 1, line 46). -/
theorem dobbertinConjecture_iff_forall_ge_four :
    DobbertinConjecture ↔ ∀ n : ℕ, 4 ≤ n → DobbertinConjectureAt n := by
  refine ⟨fun h n hn ↦ h n (by omega), fun h n hn ↦ ?_⟩
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | rfl | hn4
  · exact dobbertinConjectureAt_one
  · exact dobbertinConjectureAt_two
  · exact dobbertinConjectureAt_three
  · exact h n hn4

/-- Conditional derivation noted in Section 1 (line 47): `DobbertinConjectureAt 4` directly forces
$NLB_8 = 116$ from $NLB_4 = 4$. -/
theorem maxBalancedNonlinearity_eight_eq_116_of_dobbertinConjectureAt_four
    (h : DobbertinConjectureAt 4) : maxBalancedNonlinearity 8 = 116 := by
  rw [((dobbertinConjectureAt_iff 4).mp h).2, maxBalancedNonlinearity_four_eq_four]
  decide

/-- Conditional derivation noted in Section 1 (line 47): `DobbertinConjectureAt 4` directly forces
the minimum Walsh peak of $8$-variable balanced Boolean functions to be $24$. -/
theorem min_maxAbsWalsh_eight_eq_24_of_dobbertinConjectureAt_four
    (h : DobbertinConjectureAt 4) :
    (∀ f : BoolFun 8, BooleanFunction.IsZModBalanced f → 24 ≤ maxAbsWalsh f) ∧
      ∃ f : BoolFun 8, BooleanFunction.IsZModBalanced f ∧ maxAbsWalsh f = 24 := by
  have hnl8 := maxBalancedNonlinearity_eight_eq_116_of_dobbertinConjectureAt_four h
  refine ⟨fun f hf ↦ ?_,
    ⟨balancedEightWitness, isZModBalanced_balancedEightWitness,
      maxAbsWalsh_balancedEightWitness⟩⟩
  have hle : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 116 :=
    hnl8 ▸ reedMullerNonlinearity_le_maxBalancedNonlinearity hf
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  omega

/-- Parseval-parity upper bound on the covering radius of $\mathrm{RM}(1, 9)$:
$\rho(\mathrm{RM}(1, 9)) \le 244$ (contextualizing Section 1, line 51 and Open Problem 2). -/
theorem reedMullerCoveringRadius_one_nine_le_244 :
    ReedMuller.reedMullerCoveringRadius (ZMod 2) 1 9 ≤ 244 := by
  rw [reedMullerCoveringRadius_one_eq_max_reedMullerNonlinearity]
  refine Finset.sup'_le _ _ fun f _ ↦ ?_
  have hsq := two_pow_le_maxAbsWalsh_sq f
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  have heven : Even (maxAbsWalsh f) := by
    rw [even_iff_two_dvd]
    have : 2 * ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f + maxAbsWalsh f = 512 := by
      simpa using hrel
    omega
  rcases heven with ⟨k, hk⟩
  have hk_ge12 : 12 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ 11 := by omega
    have hpow9 : (maxAbsWalsh f) ^ 2 ≤ 484 := by nlinarith
    norm_num at hsq
    omega
  omega

/-- **Open Problem 1** (Section 4, line 526): Does there exist a $9$-variable balanced Boolean
function with nonlinearity $242$? -/
def OpenProblemOne : Prop :=
  ∃ f : BoolFun 9, BooleanFunction.IsZModBalanced f ∧
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 242

/-- Definitional formula for `OpenProblemOne`. -/
theorem openProblemOne_def :
    OpenProblemOne =
      (∃ f : BoolFun 9, BooleanFunction.IsZModBalanced f ∧
        ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 242) := by rfl

/-- **Open Problem 2** (Section 4, line 529): The value $m \in \mathbb{N}$ equals the covering
radius of $\mathrm{RM}(1, 9)$ (`ReedMuller.reedMullerCoveringRadius (ZMod 2) 1 9`). -/
def OpenProblemTwoValue (m : ℕ) : Prop :=
  ReedMuller.reedMullerCoveringRadius (ZMod 2) 1 9 = m

/-- Definitional formula for `OpenProblemTwoValue`. -/
theorem openProblemTwoValue_def (m : ℕ) :
    OpenProblemTwoValue m = (ReedMuller.reedMullerCoveringRadius (ZMod 2) 1 9 = m) := by rfl

/-- **Open Problem 3** (Section 4, line 532): Does there exist a $10$-variable balanced Boolean
function with nonlinearity $494$? -/
def OpenProblemThree : Prop :=
  ∃ f : BoolFun 10, BooleanFunction.IsZModBalanced f ∧
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 494

/-- Definitional formula for `OpenProblemThree`. -/
theorem openProblemThree_def :
    OpenProblemThree =
      (∃ f : BoolFun 10, BooleanFunction.IsZModBalanced f ∧
        ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 494) := by rfl

/-- **Open Problem 4** (Section 4, line 535): For every $n \ge 4$ and balanced $f \in B_{2n}$, does
$\mathrm{nl}(f) \le 2^{2n - 1} - 2^{n - 1} - 4$ hold? -/
def OpenProblemFour : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ f : BoolFun (2 * n), BooleanFunction.IsZModBalanced f →
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 2 ^ (2 * n - 1) - 2 ^ (n - 1) - 4

/-- Definitional formula for `OpenProblemFour`. -/
theorem openProblemFour_def :
    OpenProblemFour =
      (∀ n : ℕ, 4 ≤ n → ∀ f : BoolFun (2 * n), BooleanFunction.IsZModBalanced f →
        ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 2 ^ (2 * n - 1) - 2 ^ (n - 1) - 4) := by
  rfl

/-- Theorem 1 establishes the $n = 4$ base case of Open Problem 4. -/
theorem openProblemFour_at_four {f : BoolFun (2 * 4)} (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 2 ^ (2 * 4 - 1) - 2 ^ (4 - 1) - 4 :=
  (reedMullerNonlinearity_le_116_of_isZModBalanced_eight hf).trans (by decide)

end Papers.arxiv_2610_17897
