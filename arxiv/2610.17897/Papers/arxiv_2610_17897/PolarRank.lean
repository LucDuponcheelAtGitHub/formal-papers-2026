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

public import Papers.arxiv_2610_17897.PolarForm

/-!
# The $u/v$ Splitting of $g \in B_8$, Lemma 3, and Polar Rank 6 of $Q$

This module formalizes the $u/v$ splitting, Lemma 3, Equations (3)–(8), and Proposition 2 from
Subsection 3.2 of arXiv:2610.17897v2 under standard Lean axioms:

1. **The $u/v$ splitting of $g \in B_8$**: `splitVecU`, `splitVecV`, pointwise bounds and
   orthogonality (`splitVecU_sq_add_splitVecV_sq`, `splitVecU_mul_splitVecV`,
   `abs_splitVecU_le_one`, `abs_splitVecV_le_one`, `splitVecU_sq_eq_ite`,
   `splitVecV_sq_eq_ite`), and Equation (3)
   (`walshTransform_snoc_zero_eq_two_mul_fourierHadamard`,
   `walshTransform_snoc_one_eq_two_mul_fourierHadamard`).
2. **Lemma 3 and Proposition 2**: `sum_walshTransform_snoc_zero_sq`,
   `sum_walshTransform_snoc_one_sq`, `innerProdInt_walshTransform_snoc_one_zmod2SignInt_quad`,
   `polarRank_eq_six_of_isNormalized118Pair`, `hammingNorm_quad_mem_of_isNormalized118Pair`,
   `four_mul_walshCount_zero_add_one_le`, `eight_mul_card_supp_splitVecU_eq`,
   `even_walshCount_zero_of_isNormalized118Pair`, and
   `two_le_walshCount_zero_of_isNormalized118Pair`.

## Main declarations

* `Papers.arxiv_2610_17897.splitVecU`, `Papers.arxiv_2610_17897.splitVecU_def`,
  `Papers.arxiv_2610_17897.splitVecV`, `Papers.arxiv_2610_17897.splitVecV_def`,
  `Papers.arxiv_2610_17897.splitVecU_sq_add_splitVecV_sq`,
  `Papers.arxiv_2610_17897.splitVecU_mul_splitVecV`,
  `Papers.arxiv_2610_17897.abs_splitVecU_le_one`,
  `Papers.arxiv_2610_17897.abs_splitVecV_le_one`,
  `Papers.arxiv_2610_17897.splitVecU_sq_eq_ite`,
  `Papers.arxiv_2610_17897.splitVecV_sq_eq_ite`.
* `Papers.arxiv_2610_17897.walshTransform_snoc_zero_eq_two_mul_fourierHadamard`,
  `Papers.arxiv_2610_17897.walshTransform_snoc_one_eq_two_mul_fourierHadamard`,
  `Papers.arxiv_2610_17897.sum_walshTransform_snoc_zero_sq`,
  `Papers.arxiv_2610_17897.sum_walshTransform_snoc_one_sq`,
  `Papers.arxiv_2610_17897.innerProdInt_walshTransform_snoc_one_zmod2SignInt_quad`,
  `Papers.arxiv_2610_17897.polarRank_eq_six_of_isNormalized118Pair`,
  `Papers.arxiv_2610_17897.hammingNorm_quad_mem_of_isNormalized118Pair`,
  `Papers.arxiv_2610_17897.four_mul_walshCount_zero_add_one_le`,
  `Papers.arxiv_2610_17897.eight_mul_card_supp_splitVecU_eq`,
  `Papers.arxiv_2610_17897.even_walshCount_zero_of_isNormalized118Pair`,
  `Papers.arxiv_2610_17897.two_le_walshCount_zero_of_isNormalized118Pair`.

## Source correspondence

* Section 3.2 (lines 233–297, Equations (3)–(8), Lemma 3, Proposition 2) of
  `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. The $u/v$ splitting of $g \in B_8$ and Equation (3) -/

/-- The vector $u(y) = \frac{(-1)^{g(y, 0)} + (-1)^{g(y, 1)}}{2} \in \{-1, 0, 1\}$ associated with
$g \in B_8$ for $y \in \mathbb{F}_2^7$. -/
def splitVecU (g : BoolFun 8) (y : Fin 7 → ZMod 2) : ℤ :=
  (zmod2SignInt (g (Fin.snoc y 0)) + zmod2SignInt (g (Fin.snoc y 1))) / 2

/-- Definitional formula for `splitVecU`. -/
theorem splitVecU_def (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    splitVecU g y =
      (zmod2SignInt (g (Fin.snoc y 0)) + zmod2SignInt (g (Fin.snoc y 1))) / 2 := by rfl

/-- The vector $v(y) = \frac{(-1)^{g(y, 0)} - (-1)^{g(y, 1)}}{2} \in \{-1, 0, 1\}$ associated with
$g \in B_8$ for $y \in \mathbb{F}_2^7$. -/
def splitVecV (g : BoolFun 8) (y : Fin 7 → ZMod 2) : ℤ :=
  (zmod2SignInt (g (Fin.snoc y 0)) - zmod2SignInt (g (Fin.snoc y 1))) / 2

/-- Definitional formula for `splitVecV`. -/
theorem splitVecV_def (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    splitVecV g y =
      (zmod2SignInt (g (Fin.snoc y 0)) - zmod2SignInt (g (Fin.snoc y 1))) / 2 := by rfl

/-- Pointwise identity $u(y)^2 + v(y)^2 = 1$. -/
@[simp] theorem splitVecU_sq_add_splitVecV_sq (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    splitVecU g y ^ 2 + splitVecV g y ^ 2 = 1 := by
  rw [splitVecU_def, splitVecV_def]
  generalize g (Fin.snoc y 0) = a; generalize g (Fin.snoc y 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- Pointwise orthogonality $u(y) v(y) = 0$. -/
@[simp] theorem splitVecU_mul_splitVecV (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    splitVecU g y * splitVecV g y = 0 := by
  rw [splitVecU_def, splitVecV_def]
  generalize g (Fin.snoc y 0) = a; generalize g (Fin.snoc y 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- For all $y \in \mathbb{F}_2^7$, $|u(y)| \le 1$. -/
theorem abs_splitVecU_le_one (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    |splitVecU g y| ≤ 1 := by
  rw [splitVecU_def]
  generalize g (Fin.snoc y 0) = a; generalize g (Fin.snoc y 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- For all $y \in \mathbb{F}_2^7$, $|v(y)| \le 1$. -/
theorem abs_splitVecV_le_one (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    |splitVecV g y| ≤ 1 := by
  rw [splitVecV_def]
  generalize g (Fin.snoc y 0) = a; generalize g (Fin.snoc y 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- Pointwise indicator identity $u(y)^2 = \mathbf{1}_{u(y) \neq 0}$. -/
theorem splitVecU_sq_eq_ite (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    splitVecU g y ^ 2 = if splitVecU g y ≠ 0 then 1 else 0 := by
  rw [splitVecU_def]
  generalize g (Fin.snoc y 0) = a; generalize g (Fin.snoc y 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- Pointwise indicator identity $v(y)^2 = \mathbf{1}_{v(y) \neq 0}$. -/
theorem splitVecV_sq_eq_ite (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    splitVecV g y ^ 2 = if splitVecV g y ≠ 0 then 1 else 0 := by
  rw [splitVecV_def]
  generalize g (Fin.snoc y 0) = a; generalize g (Fin.snoc y 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

private lemma two_mul_splitVecU (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    2 * splitVecU g y = zmod2SignInt (g (Fin.snoc y 0)) + zmod2SignInt (g (Fin.snoc y 1)) := by
  rw [splitVecU_def]
  generalize g (Fin.snoc y 0) = a; generalize g (Fin.snoc y 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

private lemma two_mul_splitVecV (g : BoolFun 8) (y : Fin 7 → ZMod 2) :
    2 * splitVecV g y = zmod2SignInt (g (Fin.snoc y 0)) - zmod2SignInt (g (Fin.snoc y 1)) := by
  rw [splitVecV_def]
  generalize g (Fin.snoc y 0) = a; generalize g (Fin.snoc y 1) = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- For any $g \in B_8$ and $a \in \mathbb{F}_2^7$,
$W_g(a, 0) = 2 (H_7 u)(a)$. -/
theorem walshTransform_snoc_zero_eq_two_mul_fourierHadamard (g : BoolFun 8)
    (a : Fin 7 → ZMod 2) :
    walshTransform g (Fin.snoc a 0) = 2 * fourierHadamard 7 (splitVecU g) a := by
  rw [walshTransform_def, sum_fin_succ_snoc, fourierHadamard_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [dotProduct_snoc, dotProduct_snoc, zero_mul, zero_mul, add_zero, zmod2SignInt_add,
    zmod2SignInt_add, ← mul_assoc, two_mul_splitVecU]
  ring

/-- For any $g \in B_8$ and $a \in \mathbb{F}_2^7$,
$W_g(a, 1) = 2 (H_7 v)(a)$. -/
theorem walshTransform_snoc_one_eq_two_mul_fourierHadamard (g : BoolFun 8)
    (a : Fin 7 → ZMod 2) :
    walshTransform g (Fin.snoc a 1) = 2 * fourierHadamard 7 (splitVecV g) a := by
  rw [walshTransform_def, sum_fin_succ_snoc, fourierHadamard_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [dotProduct_snoc, dotProduct_snoc, mul_zero, add_zero, mul_one, zmod2SignInt_add,
    zmod2SignInt_add, zmod2SignInt_add (dotProduct a y) 1, zmod2SignInt_one,
    ← mul_assoc 2, two_mul_splitVecV]
  ring

/-! ### 2. Lemma 3, Proposition 2 (polar rank 6 of $Q$), and $h_0 \ge 2$ -/

private lemma walshTransform_snoc_zero_sq_pointwise {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) (a : Fin 7 → ZMod 2) :
    walshTransform g (Fin.snoc a 0) ^ 2 =
      256 - 256 * (if walshTransform g (Fin.snoc a 0) = 0 then (1 : ℤ) else 0) -
        192 * (if Q a = 1 then (1 : ℤ) else 0) := by
  rcases zmod2_eq_zero_or_one (Q a) with h0 | h1
  · have hm := walshTransform_snoc_zero_mem_of_quad_eq_zero h h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hnot1 : Q a ≠ 1 := by rw [h0]; decide
    rw [ite_eq_right_iff.mpr (fun hq ↦ absurd hq hnot1)]
    rcases hm with h' | h' | h' <;> simp [h']
  · have hm := walshTransform_snoc_zero_mem_of_quad_eq_one h h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
    rcases hm with h' | h' <;> simp [h']

/-- Under `IsNormalized118Pair g Q`,
$\sum_{a \in \mathbb{F}_2^7} W_g(a, 0)^2 = 32768 - 256 h_0 - 192\,\mathrm{wt}(Q)$. -/
theorem sum_walshTransform_snoc_zero_sq {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    (∑ a : Fin 7 → ZMod 2, walshTransform g (Fin.snoc a 0) ^ 2) =
      32768 - 256 * (walshCount g 0 : ℤ) - 192 * (hammingNorm Q : ℤ) := by
  simp_rw [walshTransform_snoc_zero_sq_pointwise h]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    ← Finset.mul_sum, walshCount_zero_eq_card_snoc_zero h, ← card_boolSupp_eq_hammingNorm,
    boolSupp_def, Finset.card_filter, Finset.card_filter]
  simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sum]
  have h1 : (∑ a : Fin 7 → ZMod 2, (if walshTransform g (Fin.snoc a 0) = 0 then (1 : ℤ) else 0)) =
      ∑ a : Fin 7 → ZMod 2,
        ((if walshTransform g (Fin.snoc a 0) = 0 then (1 : ℕ) else 0 : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl
  have h2 : (∑ a : Fin 7 → ZMod 2, (if Q a = 1 then (1 : ℤ) else 0)) =
      ∑ a : Fin 7 → ZMod 2, ((if Q a = 1 then (1 : ℕ) else 0 : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl
  rw [h1, h2]; ring

/-- Under `IsNormalized118Pair g Q`,
$\sum_{a \in \mathbb{F}_2^7} W_g(a, 1)^2 = 32768 + 256 h_0 + 192\,\mathrm{wt}(Q)$. -/
theorem sum_walshTransform_snoc_one_sq {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    (∑ a : Fin 7 → ZMod 2, walshTransform g (Fin.snoc a 1) ^ 2) =
      32768 + 256 * (walshCount g 0 : ℤ) + 192 * (hammingNorm Q : ℤ) := by
  have hparseval := sum_walshTransform_sq g
  rw [sum_fin_succ_snoc (fun ω ↦ walshTransform g ω ^ 2),
    sum_walshTransform_snoc_zero_sq h] at hparseval
  norm_num at hparseval
  linarith

private lemma walshTransform_snoc_one_sub_four_zmod2SignInt_sq_pointwise {g : BoolFun 8}
    {Q : BoolFun 7} (h : IsNormalized118Pair g Q) (a : Fin 7 → ZMod 2) :
    (walshTransform g (Fin.snoc a 1) - 4 * zmod2SignInt (Q a)) ^ 2 =
      256 - 256 * (if |walshTransform g (Fin.snoc a 1)| = 4 then (1 : ℤ) else 0) := by
  rcases zmod2_eq_zero_or_one (Q a) with h0 | h1
  · have hm := walshTransform_snoc_one_mem_of_quad_eq_zero h h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [h0, zmod2SignInt_zero, mul_one]
    rcases hm with h' | h' | h' <;> simp [h']
  · have hm := walshTransform_snoc_one_mem_of_quad_eq_one h h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [h1, zmod2SignInt_one, mul_neg_one]
    rcases hm with h' | h' | h' <;> simp [h']

/-- Under `IsNormalized118Pair g Q`, the inner product of $a \mapsto W_g(a, 1)$ and
$a \mapsto (-1)^{Q(a)}$ satisfies
$(W_g(a, 1), (-1)^{Q(a)}) = 256 + 32(h_0 + h_1) + 24\,\mathrm{wt}(Q)$. -/
theorem innerProdInt_walshTransform_snoc_one_zmod2SignInt_quad {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    innerProdInt (fun a ↦ walshTransform g (Fin.snoc a 1)) (fun a ↦ zmod2SignInt (Q a)) =
      256 + 32 * ((walshCount g 0 : ℤ) + (walshCount g 1 : ℤ)) + 24 * (hammingNorm Q : ℤ) := by
  have hsum_diff :
      (∑ a : Fin 7 → ZMod 2, (walshTransform g (Fin.snoc a 1) - 4 * zmod2SignInt (Q a)) ^ 2) =
        256 * (128 - (walshCount g 1 : ℤ)) := by
    simp_rw [walshTransform_snoc_one_sub_four_zmod2SignInt_sq_pointwise h]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
      walshCount_one_eq_card_snoc_one h, Finset.card_filter]
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sum]
    have h1 :
        (∑ a : Fin 7 → ZMod 2,
          (if |walshTransform g (Fin.snoc a 1)| = 4 then (1 : ℤ) else 0)) =
        ∑ a : Fin 7 → ZMod 2,
          ((if |walshTransform g (Fin.snoc a 1)| = 4 then (1 : ℕ) else 0 : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl
    rw [h1]; ring
  have hexpand :
      (∑ a : Fin 7 → ZMod 2, (walshTransform g (Fin.snoc a 1) - 4 * zmod2SignInt (Q a)) ^ 2) =
        (∑ a : Fin 7 → ZMod 2, walshTransform g (Fin.snoc a 1) ^ 2) -
          8 * innerProdInt (fun a ↦ walshTransform g (Fin.snoc a 1))
            (fun a ↦ zmod2SignInt (Q a)) + 2048 := by
    have hterm : ∀ a : Fin 7 → ZMod 2,
        (walshTransform g (Fin.snoc a 1) - 4 * zmod2SignInt (Q a)) ^ 2 =
          walshTransform g (Fin.snoc a 1) ^ 2 -
            8 * (walshTransform g (Fin.snoc a 1) * zmod2SignInt (Q a)) + 16 := by
      intro a
      calc
        (walshTransform g (Fin.snoc a 1) - 4 * zmod2SignInt (Q a)) ^ 2
          = walshTransform g (Fin.snoc a 1) ^ 2 -
              8 * (walshTransform g (Fin.snoc a 1) * zmod2SignInt (Q a)) +
              16 * zmod2SignInt (Q a) ^ 2 := by ring
        _ = walshTransform g (Fin.snoc a 1) ^ 2 -
              8 * (walshTransform g (Fin.snoc a 1) * zmod2SignInt (Q a)) + 16 := by
          rw [zmod2SignInt_sq, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← innerProdInt_def,
      Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexpand, sum_walshTransform_snoc_one_sq h] at hsum_diff
  linarith

private lemma innerProdInt_walshTransform_snoc_one_le_two_pow {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) {r : ℕ} (hr : polarRank Q = 2 * r) :
    innerProdInt (fun a ↦ walshTransform g (Fin.snoc a 1)) (fun a ↦ zmod2SignInt (Q a)) ≤
      (2 : ℤ) ^ (8 + r) := by
  have heq :
      innerProdInt (fun a ↦ walshTransform g (Fin.snoc a 1)) (fun a ↦ zmod2SignInt (Q a)) =
        2 * ∑ y : Fin 7 → ZMod 2, splitVecV g y * walshTransform Q y := by
    simp_rw [walshTransform_snoc_one_eq_two_mul_fourierHadamard,
      walshTransform_eq_fourierHadamard Q]
    have hmul : innerProdInt (fun a ↦ 2 * fourierHadamard 7 (splitVecV g) a)
        (fun a ↦ zmod2SignInt (Q a)) =
        2 * innerProdInt (fourierHadamard 7 (splitVecV g)) (fun a ↦ zmod2SignInt (Q a)) := by
      simp only [innerProdInt_def, Finset.mul_sum, mul_assoc]
    rw [hmul, innerProdInt_fourierHadamard_left, innerProdInt_def]
  rw [heq]
  have hle_sum :
      (∑ y : Fin 7 → ZMod 2, splitVecV g y * walshTransform Q y) ≤
        ∑ y : Fin 7 → ZMod 2, |walshTransform Q y| := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc
      |splitVecV g y| * |walshTransform Q y| ≤ 1 * |walshTransform Q y| :=
        mul_le_mul_of_nonneg_right (abs_splitVecV_le_one g y) (abs_nonneg _)
      _ = |walshTransform Q y| := one_mul _
  have h' := (isNormalized118Pair_iff g Q).mp h
  rw [sum_abs_walshTransform_of_isQuadraticBoolFun h'.2.2.2.1 h'.2.2.2.2.1 hr] at hle_sum
  calc
    2 * ∑ y : Fin 7 → ZMod 2, splitVecV g y * walshTransform Q y
      ≤ 2 * (2 : ℤ) ^ (7 + r) := by linarith
    _ = (2 : ℤ) ^ (8 + r) := by
      rw [show 8 + r = (7 + r) + 1 by omega, pow_succ']

/-- Under `IsNormalized118Pair g Q`, the polar rank of $Q \in B_7$ is $6$. -/
theorem polarRank_eq_six_of_isNormalized118Pair {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    polarRank Q = 6 := by
  have h' := (isNormalized118Pair_iff g Q).mp h
  have heven := even_polarRank h'.2.2.2.1 h'.2.2.2.2.1
  obtain ⟨r, hr⟩ := even_iff_exists_two_mul.mp heven
  have hle7 : 2 * r ≤ 7 := hr ▸ polarRank_le Q
  have hineq := innerProdInt_walshTransform_snoc_one_le_two_pow h hr
  rw [innerProdInt_walshTransform_snoc_one_zmod2SignInt_quad h] at hineq
  have hh0 : 1 ≤ walshCount g 0 := one_le_walshCount_zero h'.1
  have hwt_mem := hammingNorm_mem_of_isQuadraticBoolFun (by omega) h'.2.2.2.1 h'.2.2.2.2.1 hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwt_mem
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · norm_num at hineq; omega
  · norm_num at hwt_mem hineq
    rcases hwt_mem with hwt | hwt | hwt <;> omega
  · norm_num at hwt_mem hineq
    rcases hwt_mem with hwt | hwt | hwt <;> omega
  · omega

/-- Under `IsNormalized118Pair g Q`, the Hamming weight of $Q$ belongs to $\{56, 64, 72\}$. -/
theorem hammingNorm_quad_mem_of_isNormalized118Pair {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    hammingNorm Q ∈ ({56, 64, 72} : Finset ℕ) := by
  have h' := (isNormalized118Pair_iff g Q).mp h
  have hr : polarRank Q = 2 * 3 := polarRank_eq_six_of_isNormalized118Pair h
  have hmem := hammingNorm_mem_of_isQuadraticBoolFun (by omega) h'.2.2.2.1 h'.2.2.2.2.1 hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  norm_num at hmem
  rcases hmem with h1 | h2 | h3 <;> [exact Or.inr (Or.inl h1); exact Or.inl h2;
    exact Or.inr (Or.inr h3)]

/-- Under `IsNormalized118Pair g Q`,
$4(h_0 + h_1) + 3\,\mathrm{wt}(Q) \le 224$. -/
theorem four_mul_walshCount_zero_add_one_le {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    4 * (walshCount g 0 + walshCount g 1) + 3 * hammingNorm Q ≤ 224 := by
  have hr : polarRank Q = 2 * 3 := polarRank_eq_six_of_isNormalized118Pair h
  have hineq := innerProdInt_walshTransform_snoc_one_le_two_pow h hr
  rw [innerProdInt_walshTransform_snoc_one_zmod2SignInt_quad h] at hineq
  norm_num at hineq
  omega

/-- Under `IsNormalized118Pair g Q`,
$8\,|\mathrm{supp}(u)| + 4 h_0 + 3\,\mathrm{wt}(Q) = 512$. -/
theorem eight_mul_card_supp_splitVecU_eq {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    8 * (Finset.univ.filter (fun y : Fin 7 → ZMod 2 ↦ splitVecU g y ≠ 0)).card +
      4 * walshCount g 0 + 3 * hammingNorm Q = 512 := by
  have hsum := sum_walshTransform_snoc_zero_sq h
  simp_rw [walshTransform_snoc_zero_eq_two_mul_fourierHadamard, mul_pow,
    ← Finset.mul_sum, sum_fourierHadamard_sq, splitVecU_sq_eq_ite] at hsum
  rw [Finset.card_filter]
  have h1 : (∑ y : Fin 7 → ZMod 2, (if splitVecU g y ≠ 0 then (1 : ℤ) else 0)) =
      (((∑ y : Fin 7 → ZMod 2, if splitVecU g y ≠ 0 then (1 : ℕ) else 0) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl
  rw [h1] at hsum
  omega

/-- Under `IsNormalized118Pair g Q`, the count $h_0$ of zero Walsh coefficients of $g$ is even. -/
theorem even_walshCount_zero_of_isNormalized118Pair {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    Even (walshCount g 0) := by
  have heq := eight_mul_card_supp_splitVecU_eq h
  have hwt := hammingNorm_quad_mem_of_isNormalized118Pair h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
  rw [even_iff_two_dvd]
  rcases hwt with h1 | h2 | h3 <;> omega

/-- Under `IsNormalized118Pair g Q`, $h_0 \ge 2$. -/
theorem two_le_walshCount_zero_of_isNormalized118Pair {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    2 ≤ walshCount g 0 := by
  have h' := (isNormalized118Pair_iff g Q).mp h
  have h1 := one_le_walshCount_zero h'.1
  obtain ⟨k, hk⟩ := even_walshCount_zero_of_isNormalized118Pair h
  omega

end Papers.arxiv_2610_17897
