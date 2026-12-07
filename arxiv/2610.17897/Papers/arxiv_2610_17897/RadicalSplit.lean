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

public import Papers.arxiv_2610_17897.RadicalNormalization

/-!
# Radical Complement Splitting and Proof that $\mathrm{wt}(Q) = 56$

This module formalizes the remainder of Subsection 3.3 of arXiv:2610.17897v2 (lines 319–391,
Equations (9)–(15), Lemma 4, and Proposition 3) under standard Lean axioms:

* Restrictions $v_L, v_R, u_L, u_R$ (`splitVecVL`, `splitVecVR`, `splitVecUL`, `splitVecUR`) and
  spectrum counts $z, w, |\mathrm{supp}(v_R)|$ (`countZeroVL`, `countNegEpsVL`, `suppCardVR`),
* Inner product $(v_L, \epsilon) = 64 - z - 2w$ (`innerProdInt_splitVecVL_bentSignEps`), Equations
  (9) and (10) (`eq_nine_relation`, `eq_ten_relation`),
* Half-space Fourier–Hadamard split (`fourierHadamard_splitVecV_snoc`), Equation (12)
  (`abs_fourierHadamard_splitVecVL_add_VR_le_ten`), and Lemma 4 (`two_mul_suppCardVR_le`),
* Proposition 3 (`hammingNorm_quad_eq_56_of_isRadicalNormalized118Pair` and
  `hammingNorm_quad_eq_56_of_isNormalized118Pair`), vanishing of $\lambda = Q(0, 1)$
  (`quadRadVal_eq_zero`, `quad_snoc_eq_quadRestriction`), $\mathrm{wt}(p) = 28$
  (`hammingNorm_quadRestriction_eq_28`), and Equation (15) (`eq_fifteen_relations`).

## Main declarations

* `Papers.arxiv_2610_17897.splitVecVL`, `Papers.arxiv_2610_17897.splitVecVL_def`,
  `Papers.arxiv_2610_17897.splitVecVR`, `Papers.arxiv_2610_17897.splitVecVR_def`,
  `Papers.arxiv_2610_17897.splitVecUL`, `Papers.arxiv_2610_17897.splitVecUL_def`,
  `Papers.arxiv_2610_17897.splitVecUR`, `Papers.arxiv_2610_17897.splitVecUR_def`.
* `Papers.arxiv_2610_17897.countZeroVL`, `Papers.arxiv_2610_17897.countZeroVL_def`,
  `Papers.arxiv_2610_17897.countNegEpsVL`, `Papers.arxiv_2610_17897.countNegEpsVL_def`,
  `Papers.arxiv_2610_17897.suppCardVR`, `Papers.arxiv_2610_17897.suppCardVR_def`.
* `Papers.arxiv_2610_17897.innerProdInt_splitVecVL_bentSignEps`,
  `Papers.arxiv_2610_17897.eq_nine_relation`,
  `Papers.arxiv_2610_17897.eq_ten_relation`,
  `Papers.arxiv_2610_17897.fourierHadamard_splitVecV_snoc`,
  `Papers.arxiv_2610_17897.abs_fourierHadamard_splitVecVL_add_VR_le_ten`,
  `Papers.arxiv_2610_17897.two_mul_suppCardVR_le`,
  `Papers.arxiv_2610_17897.hammingNorm_quad_eq_56_of_isRadicalNormalized118Pair`,
  `Papers.arxiv_2610_17897.hammingNorm_quad_eq_56_of_isNormalized118Pair`,
  `Papers.arxiv_2610_17897.quadRadVal_eq_zero`,
  `Papers.arxiv_2610_17897.quad_snoc_eq_quadRestriction`,
  `Papers.arxiv_2610_17897.hammingNorm_quadRestriction_eq_28`,
  `Papers.arxiv_2610_17897.eq_fifteen_relations`.

## Source correspondence

* Section 3.3 (lines 319–391, Equations (9)–(15), Lemma 4, Proposition 3) of
  `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Restrictions $v_L, v_R, u_L, u_R$ and counts $z, w, |\mathrm{supp}(v_R)|$ -/

/-- The restriction $v_L(y) = v(y, \lambda)$ of $v = \mathrm{splitVecV}(g)$ to
$L = \{(y, \lambda) : y \in \mathbb{F}_2^6\}$ (Section 3.3, line 319). -/
def splitVecVL (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) : ℤ :=
  splitVecV g (Fin.snoc y (quadRadVal Q))

/-- Definitional formula for `splitVecVL`. -/
theorem splitVecVL_def (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    splitVecVL g Q y = splitVecV g (Fin.snoc y (quadRadVal Q)) := by rfl

/-- The restriction $v_R(y) = v(y, 1 + \lambda)$ of $v = \mathrm{splitVecV}(g)$ to
$R = \{(y, 1 + \lambda) : y \in \mathbb{F}_2^6\}$ (Section 3.3, line 319). -/
def splitVecVR (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) : ℤ :=
  splitVecV g (Fin.snoc y (1 + quadRadVal Q))

/-- Definitional formula for `splitVecVR`. -/
theorem splitVecVR_def (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    splitVecVR g Q y = splitVecV g (Fin.snoc y (1 + quadRadVal Q)) := by rfl

/-- The restriction $u_L(y) = u(y, \lambda)$ of $u = \mathrm{splitVecU}(g)$ to
$L = \{(y, \lambda) : y \in \mathbb{F}_2^6\}$ (Section 3.3, line 319). -/
def splitVecUL (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) : ℤ :=
  splitVecU g (Fin.snoc y (quadRadVal Q))

/-- Definitional formula for `splitVecUL`. -/
theorem splitVecUL_def (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    splitVecUL g Q y = splitVecU g (Fin.snoc y (quadRadVal Q)) := by rfl

/-- The restriction $u_R(y) = u(y, 1 + \lambda)$ of $u = \mathrm{splitVecU}(g)$ to
$R = \{(y, 1 + \lambda) : y \in \mathbb{F}_2^6\}$ (Section 3.3, line 319). -/
def splitVecUR (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) : ℤ :=
  splitVecU g (Fin.snoc y (1 + quadRadVal Q))

/-- Definitional formula for `splitVecUR`. -/
theorem splitVecUR_def (g : BoolFun 8) (Q : BoolFun 7) (y : Fin 6 → ZMod 2) :
    splitVecUR g Q y = splitVecU g (Fin.snoc y (1 + quadRadVal Q)) := by rfl

/-- The count $z = |\{y \in \mathbb{F}_2^6 : v_L(y) = 0\}|$ (Section 3.3, line 324). -/
def countZeroVL (g : BoolFun 8) (Q : BoolFun 7) : ℕ :=
  (Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecVL g Q y = 0)).card

/-- Definitional formula for `countZeroVL`. -/
theorem countZeroVL_def (g : BoolFun 8) (Q : BoolFun 7) :
    countZeroVL g Q =
      (Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecVL g Q y = 0)).card := by rfl

/-- The count $w = |\{y \in \mathbb{F}_2^6 : v_L(y) = -\epsilon(y)\}|$ (Section 3.3, line 324). -/
def countNegEpsVL (g : BoolFun 8) (Q : BoolFun 7) : ℕ :=
  (Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecVL g Q y = -bentSignEps Q y)).card

/-- Definitional formula for `countNegEpsVL`. -/
theorem countNegEpsVL_def (g : BoolFun 8) (Q : BoolFun 7) :
    countNegEpsVL g Q =
      (Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦
        splitVecVL g Q y = -bentSignEps Q y)).card := by rfl

/-- The support size $|\mathrm{supp}(v_R)| = |\{y \in \mathbb{F}_2^6 : v_R(y) \neq 0\}|$
(Section 3.3, line 338). -/
def suppCardVR (g : BoolFun 8) (Q : BoolFun 7) : ℕ :=
  (Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecVR g Q y ≠ 0)).card

/-- Definitional formula for `suppCardVR`. -/
theorem suppCardVR_def (g : BoolFun 8) (Q : BoolFun 7) :
    suppCardVR g Q =
      (Finset.univ.filter (fun y : Fin 6 → ZMod 2 ↦ splitVecVR g Q y ≠ 0)).card := by rfl

/-! ### 2. Equations (9)–(10), Lemma 4, Proposition 3 ($\mathrm{wt}(Q) = 56$), and Equation (15) -/

private lemma splitVecVL_mul_bentSignEps_pointwise {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (y : Fin 6 → ZMod 2) :
    splitVecVL g Q y * bentSignEps Q y =
      1 - (if splitVecVL g Q y = 0 then (1 : ℤ) else 0) -
        2 * (if splitVecVL g Q y = -bentSignEps Q y then (1 : ℤ) else 0) := by
  have hv := abs_splitVecV_le_one g (Fin.snoc y (quadRadVal Q))
  rw [← splitVecVL_def] at hv
  have he := abs_bentSignEps h y
  generalize splitVecVL g Q y = v at hv ⊢
  generalize bentSignEps Q y = e at he ⊢
  have hv_cases : v = -1 ∨ v = 0 ∨ v = 1 := by rw [abs_le] at hv; omega
  have he_cases : e = -1 ∨ e = 1 := by
    rcases eq_or_eq_neg_of_abs_eq he with h1 | h1 <;> omega
  rcases hv_cases with rfl | rfl | rfl <;> rcases he_cases with rfl | rfl <;> decide

/-- Under `IsRadicalNormalized118Pair g Q`, $(v_L, \epsilon) = 64 - z - 2w$
(Section 3.3, line 326). -/
theorem innerProdInt_splitVecVL_bentSignEps {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    innerProdInt (splitVecVL g Q) (bentSignEps Q) =
      64 - (countZeroVL g Q : ℤ) - 2 * (countNegEpsVL g Q : ℤ) := by
  rw [innerProdInt_def]
  simp_rw [splitVecVL_mul_bentSignEps_pointwise h]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    countZeroVL_def, countNegEpsVL_def, Finset.card_filter, Finset.card_filter]
  simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sum]
  have h1 : (∑ y : Fin 6 → ZMod 2, (if splitVecVL g Q y = 0 then (1 : ℤ) else 0)) =
      ∑ y : Fin 6 → ZMod 2, ((if splitVecVL g Q y = 0 then (1 : ℕ) else 0 : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl
  have h2 : (∑ y : Fin 6 → ZMod 2, (if splitVecVL g Q y = -bentSignEps Q y then (1 : ℤ) else 0)) =
      ∑ y : Fin 6 → ZMod 2,
        ((if splitVecVL g Q y = -bentSignEps Q y then (1 : ℕ) else 0 : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl
  rw [h1, h2]; ring

/-- Under `IsRadicalNormalized118Pair g Q`,
$4(z + 2w + h_0 + h_1) + 3\,\mathrm{wt}(Q) = 224$ (Equation (9), Section 3.3, line 334). -/
theorem eq_nine_relation {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    4 * (countZeroVL g Q + 2 * countNegEpsVL g Q + walshCount g 0 + walshCount g 1) +
      3 * hammingNorm Q = 224 := by
  have ⟨hnorm, _⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  have hlem3 := innerProdInt_walshTransform_snoc_one_zmod2SignInt_quad hnorm
  have hinner :
      innerProdInt (fun a ↦ walshTransform g (Fin.snoc a 1)) (fun a ↦ zmod2SignInt (Q a)) =
        32 * innerProdInt (splitVecVL g Q) (bentSignEps Q) := by
    simp_rw [walshTransform_snoc_one_eq_two_mul_fourierHadamard]
    have hmul :
        innerProdInt (fun a ↦ 2 * fourierHadamard 7 (splitVecV g) a)
          (fun a ↦ zmod2SignInt (Q a)) =
          2 * innerProdInt (fourierHadamard 7 (splitVecV g)) (fun a ↦ zmod2SignInt (Q a)) := by
      simp only [innerProdInt_def, Finset.mul_sum, mul_assoc]
    rw [hmul, innerProdInt_fourierHadamard_left, innerProdInt_def,
      sum_fin7_snoc_quadRadVal Q]
    simp_rw [← walshTransform_eq_fourierHadamard Q,
      (walshTransform_quad_snoc_quadRadVal h _).1,
      (walshTransform_quad_snoc_quadRadVal h _).2, mul_zero, Finset.sum_const_zero, add_zero,
      ← splitVecVL_def]
    rw [innerProdInt_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hinner, innerProdInt_splitVecVL_bentSignEps h] at hlem3
  omega

private lemma sum_splitVecVL_sq (g : BoolFun 8) (Q : BoolFun 7) :
    (∑ y : Fin 6 → ZMod 2, splitVecVL g Q y ^ 2) = 64 - (countZeroVL g Q : ℤ) := by
  have hpt : ∀ y : Fin 6 → ZMod 2,
      splitVecVL g Q y ^ 2 = 1 - (if splitVecVL g Q y = 0 then (1 : ℤ) else 0) := fun y ↦ by
    rw [splitVecVL_def, splitVecV_sq_eq_ite]
    split_ifs <;> omega
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_const, countZeroVL_def, Finset.card_filter]
  simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sum]
  have h1 : (∑ y : Fin 6 → ZMod 2, (if splitVecVL g Q y = 0 then (1 : ℤ) else 0)) =
      ∑ y : Fin 6 → ZMod 2, ((if splitVecVL g Q y = 0 then (1 : ℕ) else 0 : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl
  rw [h1]; ring

private lemma sum_splitVecVR_sq (g : BoolFun 8) (Q : BoolFun 7) :
    (∑ y : Fin 6 → ZMod 2, splitVecVR g Q y ^ 2) = (suppCardVR g Q : ℤ) := by
  have hpt : ∀ y : Fin 6 → ZMod 2,
      splitVecVR g Q y ^ 2 = if splitVecVR g Q y ≠ 0 then (1 : ℤ) else 0 := fun y ↦ by
    rw [splitVecVR_def, splitVecV_sq_eq_ite]
  simp_rw [hpt]
  rw [suppCardVR_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl

/-- Under `IsRadicalNormalized118Pair g Q`,
$8\,|\mathrm{supp}(v_R)| = 4 h_0 + 3\,\mathrm{wt}(Q) + 8z$
(Equation (10), Section 3.3, line 342). -/
theorem eq_ten_relation {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    8 * suppCardVR g Q = 4 * walshCount g 0 + 3 * hammingNorm Q + 8 * countZeroVL g Q := by
  have ⟨hnorm, _⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  have heq8 := eight_mul_card_supp_splitVecU_eq hnorm
  have hsum_uv :
      (∑ x : Fin 7 → ZMod 2, splitVecU g x ^ 2) +
        (∑ x : Fin 7 → ZMod 2, splitVecV g x ^ 2) = 128 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [splitVecU_sq_add_splitVecV_sq]
    simp [Finset.card_univ, ZMod.card, Fintype.card_fin]
  have hsum_u :
      (∑ x : Fin 7 → ZMod 2, splitVecU g x ^ 2) =
        ((Finset.univ.filter (fun x : Fin 7 → ZMod 2 ↦ splitVecU g x ≠ 0)).card : ℤ) := by
    simp_rw [splitVecU_sq_eq_ite]
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
  have hsum_v :
      (∑ x : Fin 7 → ZMod 2, splitVecV g x ^ 2) =
        (64 - (countZeroVL g Q : ℤ)) + (suppCardVR g Q : ℤ) := by
    rw [sum_fin7_snoc_quadRadVal Q, ← sum_splitVecVL_sq, ← sum_splitVecVR_sq]
    rfl
  rw [hsum_u, hsum_v] at hsum_uv
  omega

/-- For any $g \in B_8$, $Q \in B_7$, $a \in \mathbb{F}_2^6$, and $j \in \mathbb{F}_2$,
$(H_7 v)(a, j) = (-1)^{j \lambda} ((H_6 v_L)(a) + (-1)^j (H_6 v_R)(a))$
(Section 3.3, line 352). -/
theorem fourierHadamard_splitVecV_snoc (g : BoolFun 8) (Q : BoolFun 7)
    (a : Fin 6 → ZMod 2) (j : ZMod 2) :
    fourierHadamard 7 (splitVecV g) (Fin.snoc a j) =
      zmod2SignInt (j * quadRadVal Q) *
        (fourierHadamard 6 (splitVecVL g Q) a +
          zmod2SignInt j * fourierHadamard 6 (splitVecVR g Q) a) := by
  rw [fourierHadamard_def, sum_fin7_snoc_quadRadVal Q, fourierHadamard_def, fourierHadamard_def,
    mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ ↦ ?_) (Finset.sum_congr rfl fun y _ ↦ ?_)
  · rw [dotProduct_snoc, zmod2SignInt_add, splitVecVL_def]
    ring
  · rw [dotProduct_snoc, mul_add, mul_one, zmod2SignInt_add, zmod2SignInt_add, splitVecVR_def]
    ring

/-- Under `IsRadicalNormalized118Pair g Q`,
$|(H_6 v_L)(a)| + |(H_6 v_R)(a)| \le 10$ for all $a \in \mathbb{F}_2^6$
(Equation (12), Section 3.3, line 356). -/
theorem abs_fourierHadamard_splitVecVL_add_VR_le_ten {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (a : Fin 6 → ZMod 2) :
    |fourierHadamard 6 (splitVecVL g Q) a| + |fourierHadamard 6 (splitVecVR g Q) a| ≤ 10 := by
  have ⟨hnorm, _⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  have h0 := abs_walshTransform_le_twenty_of_isNormalized118Pair hnorm (Fin.snoc (Fin.snoc a 0) 1)
  have h1 := abs_walshTransform_le_twenty_of_isNormalized118Pair hnorm (Fin.snoc (Fin.snoc a 1) 1)
  rw [walshTransform_snoc_one_eq_two_mul_fourierHadamard,
    fourierHadamard_splitVecV_snoc g Q a 0, zero_mul, zmod2SignInt_zero, one_mul, one_mul] at h0
  rw [walshTransform_snoc_one_eq_two_mul_fourierHadamard,
    fourierHadamard_splitVecV_snoc g Q a 1, one_mul, zmod2SignInt_one, neg_one_mul] at h1
  have hsign : |zmod2SignInt (quadRadVal Q)| = 1 := by
    rcases zmod2_eq_zero_or_one (quadRadVal Q) with hz | hz <;> simp [hz]
  rw [abs_mul, show |(2 : ℤ)| = 2 from rfl] at h0
  rw [abs_mul, show |(2 : ℤ)| = 2 from rfl, abs_mul, hsign, one_mul] at h1
  generalize fourierHadamard 6 (splitVecVL g Q) a = A at h0 h1 ⊢
  generalize fourierHadamard 6 (splitVecVR g Q) a = B at h0 h1 ⊢
  have h0' : |A + B| ≤ 10 := by omega
  have h1' : |A + -B| ≤ 10 := by omega
  rw [abs_le] at h0' h1'
  rcases le_total 0 A with hA | hA <;> rcases le_total 0 B with hB | hB
  · rw [abs_of_nonneg hA, abs_of_nonneg hB]; omega
  · rw [abs_of_nonneg hA, abs_of_nonpos hB]; omega
  · rw [abs_of_nonpos hA, abs_of_nonneg hB]; omega
  · rw [abs_of_nonpos hA, abs_of_nonpos hB]; omega

/-- Under `IsRadicalNormalized118Pair g Q`,
$2\,|\mathrm{supp}(v_R)| \le 8 + 3z + 10w$ (Lemma 4, Equation (11), Section 3.3, line 347). -/
theorem two_mul_suppCardVR_le {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    2 * suppCardVR g Q ≤ 8 + 3 * countZeroVL g Q + 10 * countNegEpsVL g Q := by
  have hparseval_L :
      (∑ a : Fin 6 → ZMod 2, fourierHadamard 6 (splitVecVL g Q) a ^ 2) =
        64 * (64 - (countZeroVL g Q : ℤ)) := by
    rw [sum_fourierHadamard_sq, sum_splitVecVL_sq]
    rfl
  have hparseval_R :
      (∑ a : Fin 6 → ZMod 2, fourierHadamard 6 (splitVecVR g Q) a ^ 2) =
        64 * (suppCardVR g Q : ℤ) := by
    rw [sum_fourierHadamard_sq, sum_splitVecVR_sq]
    rfl
  have hsum_abs_L :
      8 * (64 - (countZeroVL g Q : ℤ) - 2 * (countNegEpsVL g Q : ℤ)) ≤
        ∑ a : Fin 6 → ZMod 2, |fourierHadamard 6 (splitVecVL g Q) a| := by
    have heq_inner :
        (∑ a : Fin 6 → ZMod 2,
          zmod2SignInt (quadRestriction Q a) * fourierHadamard 6 (splitVecVL g Q) a) =
        8 * (64 - (countZeroVL g Q : ℤ) - 2 * (countNegEpsVL g Q : ℤ)) := by
      have hsymm :
          innerProdInt (fourierHadamard 6 (splitVecVL g Q))
            (fun a ↦ zmod2SignInt (quadRestriction Q a)) =
          innerProdInt (splitVecVL g Q)
            (fourierHadamard 6 (fun a ↦ zmod2SignInt (quadRestriction Q a))) :=
        innerProdInt_fourierHadamard_left (splitVecVL g Q) _
      have hlhs :
          innerProdInt (fourierHadamard 6 (splitVecVL g Q))
            (fun a ↦ zmod2SignInt (quadRestriction Q a)) =
          ∑ a : Fin 6 → ZMod 2,
            zmod2SignInt (quadRestriction Q a) * fourierHadamard 6 (splitVecVL g Q) a := by
        rw [innerProdInt_def]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      have hrhs :
          innerProdInt (splitVecVL g Q)
            (fourierHadamard 6 (fun a ↦ zmod2SignInt (quadRestriction Q a))) =
          8 * innerProdInt (splitVecVL g Q) (bentSignEps Q) := by
        rw [innerProdInt_def, innerProdInt_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← walshTransform_eq_fourierHadamard,
          walshTransform_quadRestriction_eq_eight_mul_bentSignEps h y]
        ring
      rw [← hlhs, hsymm, hrhs, innerProdInt_splitVecVL_bentSignEps h]
    rw [← heq_inner]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hs : |zmod2SignInt (quadRestriction Q a)| = 1 := by
      rcases zmod2_eq_zero_or_one (quadRestriction Q a) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hs, one_mul]
  have hpt_sq : ∀ a ∈ (Finset.univ : Finset (Fin 6 → ZMod 2)),
      fourierHadamard 6 (splitVecVR g Q) a ^ 2 ≤
        100 - 20 * |fourierHadamard 6 (splitVecVL g Q) a| +
          fourierHadamard 6 (splitVecVL g Q) a ^ 2 := by
    intro a _
    have h10 := abs_fourierHadamard_splitVecVL_add_VR_le_ten h a
    have hR_nonneg : 0 ≤ |fourierHadamard 6 (splitVecVR g Q) a| := abs_nonneg _
    have hL_sq : |fourierHadamard 6 (splitVecVL g Q) a| ^ 2 =
        fourierHadamard 6 (splitVecVL g Q) a ^ 2 := sq_abs _
    have hR_sq : |fourierHadamard 6 (splitVecVR g Q) a| ^ 2 =
        fourierHadamard 6 (splitVecVR g Q) a ^ 2 := sq_abs _
    nlinarith
  have hsum_sq := Finset.sum_le_sum hpt_sq
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    hparseval_R, hparseval_L] at hsum_sq
  simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul] at hsum_sq
  omega

/-- Under `IsRadicalNormalized118Pair g Q`, the Hamming weight of $Q$ is $56$
(Proposition 3, Section 3.3, line 375). -/
theorem hammingNorm_quad_eq_56_of_isRadicalNormalized118Pair {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    hammingNorm Q = 56 := by
  have ⟨hnorm, _⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  have hmem := hammingNorm_quad_mem_of_isNormalized118Pair hnorm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hh0 := two_le_walshCount_zero_of_isNormalized118Pair hnorm
  have heq9 := eq_nine_relation h
  have heq10 := eq_ten_relation h
  have hlem4 := two_mul_suppCardVR_le h
  rcases hmem with h56 | h64 | h72 <;> omega

/-- Under `IsNormalized118Pair g Q`, the Hamming weight of $Q$ is $56$
(Proposition 3, Section 3.3, line 375). -/
theorem hammingNorm_quad_eq_56_of_isNormalized118Pair {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsNormalized118Pair g Q) :
    hammingNorm Q = 56 := by
  obtain ⟨g', Q', h', hwt, _⟩ := exists_isRadicalNormalized118Pair_of_isNormalized118Pair h
  rw [← hwt]
  exact hammingNorm_quad_eq_56_of_isRadicalNormalized118Pair h'

/-- Under `IsRadicalNormalized118Pair g Q`, $\lambda = Q(0, 1) = 0$
(Section 3.3, line 387). -/
theorem quadRadVal_eq_zero {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    quadRadVal Q = 0 := by
  have ⟨_, hrad⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  have hwt56 := hammingNorm_quad_eq_56_of_isRadicalNormalized118Pair h
  have h0 := walshTransform_zero_eq Q
  have hsnoc0 : (0 : Fin 7 → ZMod 2) = Fin.snoc (α := fun _ ↦ ZMod 2) 0 0 := by
    ext i
    refine Fin.lastCases rfl (fun k ↦ by simp) i
  rw [hsnoc0, walshTransform_quad_snoc_eq hrad, add_zero, hwt56] at h0
  rcases zmod2_eq_zero_or_one (quadRadVal Q) with hrad0 | hrad1
  · exact hrad0
  · rw [hrad1, zmod2SignInt_one] at h0
    norm_num at h0

/-- Under `IsRadicalNormalized118Pair g Q`, $Q(a, j) = p(a)$ for all $a \in \mathbb{F}_2^6$ and
$j \in \mathbb{F}_2$. -/
theorem quad_snoc_eq_quadRestriction {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) (a : Fin 6 → ZMod 2) (j : ZMod 2) :
    Q (Fin.snoc a j) = quadRestriction Q a := by
  have ⟨_, hrad⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  rw [quad_snoc_eq_quadRestriction_add hrad, quadRadVal_eq_zero h, zero_mul, add_zero]

/-- Under `IsRadicalNormalized118Pair g Q`, $\mathrm{wt}(p) = 28$ (Section 3.3, line 387). -/
theorem hammingNorm_quadRestriction_eq_28 {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    hammingNorm (quadRestriction Q) = 28 := by
  have ⟨_, hrad⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  have hwt56 := hammingNorm_quad_eq_56_of_isRadicalNormalized118Pair h
  have h0Q := walshTransform_zero_eq Q
  have h0p := walshTransform_zero_eq (quadRestriction Q)
  have hsnoc0 : (0 : Fin 7 → ZMod 2) = Fin.snoc (α := fun _ ↦ ZMod 2) 0 0 := by
    ext i
    refine Fin.lastCases rfl (fun k ↦ by simp) i
  rw [hsnoc0, walshTransform_quad_snoc_eq hrad, quadRadVal_eq_zero h, add_zero,
    zmod2SignInt_zero, h0p, hwt56] at h0Q
  norm_num at h0Q
  omega

/-- Under `IsRadicalNormalized118Pair g Q`,
$z + 2w + h_0 + h_1 = 14$ (so $z + 2w \le 12$) and
$2\,|\mathrm{supp}(v_R)| = 42 + h_0 + 2z$ (so $|\mathrm{supp}(v_R)| \ge 22 + z$)
(Equation (15), Section 3.3, line 389). -/
theorem eq_fifteen_relations {g : BoolFun 8} {Q : BoolFun 7}
    (h : IsRadicalNormalized118Pair g Q) :
    countZeroVL g Q + 2 * countNegEpsVL g Q + walshCount g 0 + walshCount g 1 = 14 ∧
      countZeroVL g Q + 2 * countNegEpsVL g Q ≤ 12 ∧
      2 * suppCardVR g Q = 42 + walshCount g 0 + 2 * countZeroVL g Q ∧
      22 + countZeroVL g Q ≤ suppCardVR g Q := by
  have ⟨hnorm, _⟩ := (isRadicalNormalized118Pair_iff g Q).mp h
  have hwt56 := hammingNorm_quad_eq_56_of_isRadicalNormalized118Pair h
  have hh0 := two_le_walshCount_zero_of_isNormalized118Pair hnorm
  have heq9 := eq_nine_relation h
  have heq10 := eq_ten_relation h
  omega

end Papers.arxiv_2610_17897
