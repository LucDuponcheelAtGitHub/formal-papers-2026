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

public import Papers.arxiv_2610_17897.BoolFunBasics
public import Papers.arxiv_2610_17897.SpectralTransforms

/-!
# Six-Variable Bent Duality, Rothaus's Degree Bound, and Distance-4/5/6 Bound

This module formalizes bent-function duality, Rothaus's algebraic degree bound $\deg(f_1) \le k$
for $2k$-variable bent functions with $k \ge 2$ (and specifically $\deg(f_1) \le 3$ for $n = 6$),
Erratum 1 at $n = 2$, and Lemma 6 ($\mathrm{nl}(f_2) \le 26$ whenever $d(f_1, f_2) \in \{4, 5, 6\}$
with $f_1 \in B_6$ bent) under standard Lean axioms:

1. **Bent duality, weight parity, and Rothaus's degree bound ($\deg(f_1) \le k$ for $k \ge 2$)**:
   `walshTransform_eq_eight_or_neg_eight_of_isZModBent_six`, `dualBentSix`,
   `walshTransform_eq_eight_mul_zmod2SignInt_dualBentSix`, `walshTransform_dualBentSix_eq`,
   `isZModBent_dualBentSix`, `even_hammingNorm_of_isZModBent_six`,
   `algebraicDegree_le_of_isZModBent_two_mul`, and `algebraicDegree_le_three_of_isZModBent_six`.
2. **Erratum 1 (Section 2, line 104)**:
   `errata_andTwoZMod_bent_algDeg_two` refuting $\deg(f) \le n / 2$ for $n = 2$ via
   `BooleanFunction.andTwoZMod`.
3. **Nonlinearity bound $\mathrm{nl}(f_2) \le 26$ at Hamming distance $4, 5, 6$ from a $6$-variable
   bent function (Lemma 6) and explicit non-vacuity witnesses**:
   `even_reedMullerNonlinearity_of_even_hammingNorm`,
   `reedMullerNonlinearity_le_26_of_isZModBent_of_hammingDist_mem`, `bentSixWitness`,
   `bentDistFourWitness`, `bentDistFiveWitness`, and `bentDistSixWitness`.

## Main declarations

* `Papers.arxiv_2610_17897.walshTransform_eq_eight_or_neg_eight_of_isZModBent_six`,
  `Papers.arxiv_2610_17897.dualBentSix`,
  `Papers.arxiv_2610_17897.walshTransform_eq_eight_mul_zmod2SignInt_dualBentSix`,
  `Papers.arxiv_2610_17897.walshTransform_dualBentSix_eq`,
  `Papers.arxiv_2610_17897.isZModBent_dualBentSix`,
  `Papers.arxiv_2610_17897.even_hammingNorm_of_isZModBent_six`,
  `Papers.arxiv_2610_17897.algebraicDegree_le_of_isZModBent_two_mul`,
  `Papers.arxiv_2610_17897.algebraicDegree_le_three_of_isZModBent_six`.
* `Papers.arxiv_2610_17897.errata_andTwoZMod_bent_algDeg_two`.
* `Papers.arxiv_2610_17897.even_reedMullerNonlinearity_of_even_hammingNorm`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_26_of_isZModBent_of_hammingDist_mem`,
  `Papers.arxiv_2610_17897.bentSixWitness`,
  `Papers.arxiv_2610_17897.isZModBent_bentSixWitness`,
  `Papers.arxiv_2610_17897.bentDistFourWitness`,
  `Papers.arxiv_2610_17897.hammingDist_bentSixWitness_bentDistFourWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_bentDistFourWitness_le_26`,
  `Papers.arxiv_2610_17897.bentDistFiveWitness`,
  `Papers.arxiv_2610_17897.hammingDist_bentSixWitness_bentDistFiveWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_bentDistFiveWitness_le_26`,
  `Papers.arxiv_2610_17897.bentDistSixWitness`,
  `Papers.arxiv_2610_17897.hammingDist_bentSixWitness_bentDistSixWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_bentDistSixWitness_le_26`.

## Source correspondence

* Section 2 (line 104) and Section 3.5 (Lemma 6, lines 467–506) of
  `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

* Section 2, line 104 of
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`
  states without requiring $n \ge 4$ that every $n$-variable bent function has algebraic degree at
  most $n / 2$. At $n = 2$, the canonical bent function `BooleanFunction.andTwoZMod`
  ($x_0 x_1$) has algebraic degree $2 > 2 / 2 = 1$ (`errata_andTwoZMod_bent_algDeg_two`); see
  `README.md#formalization-notes`. Rothaus's bound $\deg(f) \le n / 2$ holds for all even
  $n = 2k \ge 4$
  (`algebraicDegree_le_of_isZModBent_two_mul`, and in particular `n = 6` in
  `algebraicDegree_le_three_of_isZModBent_six`).
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Six-variable bent duality, weight parity, and Rothaus's degree bound -/

/-- Every Walsh coefficient of a $6$-variable bent function $f_1 \in B_6$ equals $8$ or $-8$. -/
theorem walshTransform_eq_eight_or_neg_eight_of_isZModBent_six {f₁ : BoolFun 6}
    (hf₁ : BooleanFunction.IsZModBent f₁) (ω : Fin 6 → ZMod 2) :
    walshTransform f₁ ω = 8 ∨ walshTransform f₁ ω = -8 := by
  have hsq : walshTransform f₁ ω ^ 2 = 8 ^ 2 := by
    have h := (isZModBent_iff_walshTransform_sq f₁).mp hf₁ ω
    norm_num at h ⊢
    exact h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- The dual bent function $f_0 \in B_6$ of a $6$-variable bent function $f_1 \in B_6$, defined by
$W_{f_1}(\omega) = 8(-1)^{f_0(\omega)}$ (so $f_0(\omega) = 1$ if $W_{f_1}(\omega) = -8$ and $0$
otherwise). -/
def dualBentSix (f₁ : BoolFun 6) (ω : Fin 6 → ZMod 2) : ZMod 2 :=
  if walshTransform f₁ ω = -8 then 1 else 0

/-- Definitional formula for `dualBentSix`. -/
theorem dualBentSix_def (f₁ : BoolFun 6) :
    dualBentSix f₁ = fun ω ↦ if walshTransform f₁ ω = -8 then 1 else 0 := by rfl

/-- Pointwise evaluation of `dualBentSix`. -/
@[simp, grind =] theorem dualBentSix_apply (f₁ : BoolFun 6) (ω : Fin 6 → ZMod 2) :
    dualBentSix f₁ ω = if walshTransform f₁ ω = -8 then 1 else 0 := by rfl

/-- For any $6$-variable bent function $f_1 \in B_6$ and $\omega \in \mathbb{F}_2^6$,
$W_{f_1}(\omega) = 8 (-1)^{f_0(\omega)}$ where $f_0 = \mathrm{dualBentSix}(f_1)$. -/
theorem walshTransform_eq_eight_mul_zmod2SignInt_dualBentSix {f₁ : BoolFun 6}
    (hf₁ : BooleanFunction.IsZModBent f₁) (ω : Fin 6 → ZMod 2) :
    walshTransform f₁ ω = 8 * zmod2SignInt (dualBentSix f₁ ω) := by
  rcases walshTransform_eq_eight_or_neg_eight_of_isZModBent_six hf₁ ω with h8 | h8 <;>
    simp [dualBentSix_apply, h8]

/-- **Bent duality for $6$-variable Boolean functions**: the Walsh transform of the dual bent
function $f_0 = \mathrm{dualBentSix}(f_1)$ satisfies $W_{f_0}(x) = 8(-1)^{f_1(x)}$ for every
$x \in \mathbb{F}_2^6$. -/
theorem walshTransform_dualBentSix_eq {f₁ : BoolFun 6}
    (hf₁ : BooleanFunction.IsZModBent f₁) (x : Fin 6 → ZMod 2) :
    walshTransform (dualBentSix f₁) x = 8 * zmod2SignInt (f₁ x) := by
  have hmul : 8 * walshTransform (dualBentSix f₁) x =
      fourierHadamard 6 (fourierHadamard 6 (fun y ↦ zmod2SignInt (f₁ y))) x := by
    rw [walshTransform_eq_fourierHadamard, fourierHadamard_def, Finset.mul_sum]
    conv_rhs => rw [fourierHadamard_def]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← mul_assoc, ← walshTransform_eq_eight_mul_zmod2SignInt_dualBentSix hf₁ ω,
      walshTransform_eq_fourierHadamard]
  rw [fourierHadamard_fourierHadamard] at hmul
  omega

/-- The dual `dualBentSix f₁` of a $6$-variable bent function $f_1 \in B_6$ is itself a bent
function. -/
theorem isZModBent_dualBentSix {f₁ : BoolFun 6} (hf₁ : BooleanFunction.IsZModBent f₁) :
    BooleanFunction.IsZModBent (dualBentSix f₁) := by
  rw [isZModBent_iff_walshTransform_sq]
  intro x
  rw [walshTransform_dualBentSix_eq hf₁ x, mul_pow, zmod2SignInt_sq]
  norm_num

/-- Every $6$-variable bent function $f_1 \in B_6$ has even Hamming weight (specifically
$\mathrm{wt}(f_1) \in \{28, 36\}$). -/
theorem even_hammingNorm_of_isZModBent_six {f₁ : BoolFun 6}
    (hf₁ : BooleanFunction.IsZModBent f₁) : Even (hammingNorm f₁) := by
  have h0 := walshTransform_zero_eq f₁
  rcases walshTransform_eq_eight_or_neg_eight_of_isZModBent_six hf₁ 0 with h8 | h8
  · have hwt : hammingNorm f₁ = 28 := by omega
    rw [hwt]; decide
  · have hwt : hammingNorm f₁ = 36 := by omega
    rw [hwt]; decide

private def charVec {n : ℕ} (T : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i ↦ if i ∈ T then 1 else 0

private lemma dotProduct_charVec {n : ℕ} (ω : Fin n → ZMod 2) (T : Finset (Fin n)) :
    dotProduct ω (charVec T) = ∑ i ∈ T, ω i := by
  simp [dotProduct, charVec]

private lemma sum_powerset_prod {α : Type*} (S : Finset α) (g : α → ℤ) :
    (∑ T ∈ S.powerset, ∏ i ∈ T, g i) = ∏ i ∈ S, (1 + g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.prod_insert ha, ← ih, add_mul, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
    rw [Finset.prod_insert haT]

private lemma sum_powerset_zmod2SignInt_dotProduct_charVec {n : ℕ} (S : Finset (Fin n))
    (ω : Fin n → ZMod 2) :
    (∑ T ∈ S.powerset, zmod2SignInt (dotProduct ω (charVec T))) =
      (2 : ℤ) ^ S.card * ∏ i ∈ S, (1 - ((ω i).val : ℤ)) := by
  simp_rw [dotProduct_charVec, zmod2SignInt_sum]
  rw [sum_powerset_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [zmod2SignInt_eq_one_sub_two_mul_val]; ring

private lemma sum_zmod2_int (f : ZMod 2 → ℤ) : (∑ z : ZMod 2, f z) = f 0 + f 1 := by
  change (univ.sum f) = f 0 + f 1
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma sum_prod_one_sub_val {n : ℕ} (S : Finset (Fin n)) :
    (∑ ω : Fin n → ZMod 2, ∏ i ∈ S, (1 - ((ω i).val : ℤ))) = (2 : ℤ) ^ (n - S.card) := by
  let h : Fin n → ZMod 2 → ℤ := fun i z ↦ if i ∈ S then 1 - (z.val : ℤ) else 1
  have hprod : ∀ ω : Fin n → ZMod 2,
      (∏ i ∈ S, (1 - ((ω i).val : ℤ))) = ∏ i : Fin n, h i (ω i) := by
    intro ω
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [h, hi]
    · intro i _ hiS; simp [h, hiS]
  simp_rw [hprod, ← Fintype.prod_sum]
  have hinner : ∀ i : Fin n, (∑ z : ZMod 2, h i z) = if i ∈ S then 1 else 2 := by
    intro i; rw [sum_zmod2_int]
    by_cases hi : i ∈ S <;> simp only [h, hi, ↓reduceIte] <;> decide
  simp_rw [hinner]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hcompl : (Finset.univ.filter (fun x : Fin n ↦ x ∉ S)) = Sᶜ := by ext x; simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin]

private lemma anfCoeff_eq_natCast_sum_val {n : ℕ} (f : BoolFun n) (S : Finset (Fin n)) :
    BooleanFunction.anfCoeff f S =
      ((∑ T ∈ S.powerset, (f (charVec T)).val : ℕ) : ZMod 2) := by
  rw [BooleanFunction.anfCoeff_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  exact (ZMod.natCast_zmod_val (f (charVec T))).symm

private def dualBentEven {k : ℕ} (f₁ : BoolFun (2 * k)) (ω : Fin (2 * k) → ZMod 2) : ZMod 2 :=
  if walshTransform f₁ ω = -(2 : ℤ) ^ k then 1 else 0

private lemma walshTransform_dualBentEven_eq {k : ℕ} {f₁ : BoolFun (2 * k)}
    (hf₁ : BooleanFunction.IsZModBent f₁) (x : Fin (2 * k) → ZMod 2) :
    walshTransform (dualBentEven f₁) x = (2 : ℤ) ^ k * zmod2SignInt (f₁ x) := by
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hsign : ∀ ω : Fin (2 * k) → ZMod 2,
      walshTransform f₁ ω = (2 : ℤ) ^ k * zmod2SignInt (dualBentEven f₁ ω) := fun ω ↦ by
    have habs := (isZModBent_two_mul_iff_abs_walshTransform_eq f₁).mp hf₁ ω
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · have hne : (2 : ℤ) ^ k ≠ -(2 : ℤ) ^ k := by linarith
      simp [dualBentEven, hpos, hne]
    · simp [dualBentEven, hneg]
  have hmul : (2 : ℤ) ^ k * walshTransform (dualBentEven f₁) x =
      fourierHadamard (2 * k) (fourierHadamard (2 * k) (fun y ↦ zmod2SignInt (f₁ y))) x := by
    rw [walshTransform_eq_fourierHadamard, fourierHadamard_def, Finset.mul_sum]
    conv_rhs => rw [fourierHadamard_def]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← mul_assoc, ← hsign ω, walshTransform_eq_fourierHadamard]
  rw [fourierHadamard_fourierHadamard] at hmul
  rw [show (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k by rw [two_mul, pow_add],
    mul_assoc] at hmul
  exact mul_left_cancel₀ hpow_pos.ne' hmul

private lemma anfCoeff_eq_zero_of_isZModBent_two_mul {k : ℕ} (hk : 2 ≤ k)
    {f₁ : BoolFun (2 * k)} (hf₁ : BooleanFunction.IsZModBent f₁)
    {S : Finset (Fin (2 * k))} (hge : k + 1 ≤ S.card) :
    BooleanFunction.anfCoeff f₁ S = 0 := by
  have hle : S.card ≤ 2 * k := (Finset.card_le_univ S).trans (by simp)
  rw [anfCoeff_eq_natCast_sum_val, ZMod.natCast_eq_zero_iff_even]
  let K : ℕ := ∑ T ∈ S.powerset, (f₁ (charVec T)).val
  let c : (Fin (2 * k) → ZMod 2) → ℤ := fun ω ↦ ∏ i ∈ S, (1 - ((ω i).val : ℤ))
  let M : ℤ := ∑ ω : Fin (2 * k) → ZMod 2, ((dualBentEven f₁ ω).val : ℤ) * c ω
  have hLHS : (∑ T ∈ S.powerset, (2 : ℤ) ^ k * zmod2SignInt (f₁ (charVec T))) =
      (2 : ℤ) ^ k * (2 : ℤ) ^ S.card - 2 * (2 : ℤ) ^ k * (K : ℤ) := by
    simp_rw [zmod2SignInt_eq_one_sub_two_mul_val, mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powerset]
    have hK : (∑ x ∈ S.powerset, (2 : ℤ) ^ k * (2 * ((f₁ (charVec x)).val : ℤ))) =
        2 * (2 : ℤ) ^ k * (K : ℤ) := by
      dsimp [K]; rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ ↦ by ring
    rw [hK]; simp [mul_comm]
  have hRHS : (∑ T ∈ S.powerset, walshTransform (dualBentEven f₁) (charVec T)) =
      (2 : ℤ) ^ (2 * k) - 2 * (2 : ℤ) ^ S.card * M := by
    simp_rw [walshTransform_eq_fourierHadamard, fourierHadamard_def]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin (2 * k) → ZMod 2,
        (∑ T ∈ S.powerset,
          zmod2SignInt (dualBentEven f₁ x) * zmod2SignInt (dotProduct (charVec T) x)) =
        zmod2SignInt (dualBentEven f₁ x) * ((2 : ℤ) ^ S.card * c x) := by
      intro x
      rw [← Finset.mul_sum]
      congr 1
      have hcomm : (∑ T ∈ S.powerset, zmod2SignInt (dotProduct (charVec T) x)) =
          ∑ T ∈ S.powerset, zmod2SignInt (dotProduct x (charVec T)) :=
        Finset.sum_congr rfl fun T _ ↦ by rw [dotProduct_comm]
      rw [hcomm, sum_powerset_zmod2SignInt_dotProduct_charVec]
    simp_rw [hinner]
    have hrew : (∑ x : Fin (2 * k) → ZMod 2,
        zmod2SignInt (dualBentEven f₁ x) * ((2 : ℤ) ^ S.card * c x)) =
        (2 : ℤ) ^ S.card * (∑ x : Fin (2 * k) → ZMod 2, c x) -
          2 * (2 : ℤ) ^ S.card * M := by
      dsimp only [M]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [zmod2SignInt_eq_one_sub_two_mul_val]; ring
    rw [hrew, sum_prod_one_sub_val]
    have hpow2k : (2 : ℤ) ^ S.card * (2 : ℤ) ^ (2 * k - S.card) = (2 : ℤ) ^ (2 * k) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow2k]
  have heq_sums : (∑ T ∈ S.powerset, (2 : ℤ) ^ k * zmod2SignInt (f₁ (charVec T))) =
      ∑ T ∈ S.powerset, walshTransform (dualBentEven f₁) (charVec T) :=
    Finset.sum_congr rfl fun T _ ↦ (walshTransform_dualBentEven_eq hf₁ (charVec T)).symm
  rw [hLHS, hRHS] at heq_sums
  have hfac1 : (2 : ℤ) ^ k * (2 : ℤ) ^ S.card =
      (2 : ℤ) ^ (k + 1) * (2 * (2 : ℤ) ^ (S.card - 2)) := by
    have hs : S.card = 2 + (S.card - 2) := by omega
    conv_lhs => rw [hs, pow_add]
    rw [pow_succ]; ring
  have hfac2 : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ (k + 1) * (2 * (2 : ℤ) ^ (k - 2)) := by
    have hpow2 : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow1 : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow2, hpow1]
  have hfac3 : 2 * (2 : ℤ) ^ S.card * M =
      (2 : ℤ) ^ (k + 1) * (2 * ((2 : ℤ) ^ (S.card - (k + 1)) * M)) := by
    have hpowS : (2 : ℤ) ^ S.card = (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (S.card - (k + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpowS]; ring
  have hfacK : 2 * (2 : ℤ) ^ k * (K : ℤ) = (2 : ℤ) ^ (k + 1) * (K : ℤ) := by
    rw [pow_succ]; ring
  rw [hfac1, hfac2, hfac3, hfacK] at heq_sums
  have hmul_eq : (2 : ℤ) ^ (k + 1) * (K : ℤ) =
      (2 : ℤ) ^ (k + 1) *
        (2 * ((2 : ℤ) ^ (S.card - 2) - (2 : ℤ) ^ (k - 2) + (2 : ℤ) ^ (S.card - (k + 1)) * M)) := by
    linarith
  have heven_int : (K : ℤ) =
      2 * ((2 : ℤ) ^ (S.card - 2) - (2 : ℤ) ^ (k - 2) + (2 : ℤ) ^ (S.card - (k + 1)) * M) :=
    mul_left_cancel₀ (by positivity) hmul_eq
  rw [even_iff_two_dvd]
  exact Int.natCast_dvd_natCast.mp ⟨_, heven_int⟩

private lemma totalDegree_prod_X_le {n : ℕ} (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    omega

/-- **Rothaus's algebraic degree bound**: for every $k \ge 2$, every $2k$-variable bent function
$f_1 \in B_{2k}$ has algebraic degree $\deg(f_1) \le k$ (repairing Section 2, line 104). -/
theorem algebraicDegree_le_of_isZModBent_two_mul {k : ℕ} (hk : 2 ≤ k) {f₁ : BoolFun (2 * k)}
    (hf₁ : BooleanFunction.IsZModBent f₁) :
    BooleanFunction.algebraicDegree f₁ ≤ k := by
  let P : MvPolynomial (Fin (2 * k)) (ZMod 2) :=
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * k)) ↦ S.card ≤ k),
      MvPolynomial.C (BooleanFunction.anfCoeff f₁ S) * ∏ i ∈ S, MvPolynomial.X i
  have hP_eq : BooleanFunction.anfPoly f₁ = P := by
    rw [BooleanFunction.anfPoly_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin (2 * k)) ↦ S.card ≤ k)]
    have hzero : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * k)) ↦ ¬ S.card ≤ k),
        MvPolynomial.C (BooleanFunction.anfCoeff f₁ S) * ∏ i ∈ S, MvPolynomial.X i) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hge : k + 1 ≤ S.card := by have := (Finset.mem_filter.mp hS).2; omega
      rw [anfCoeff_eq_zero_of_isZModBent_two_mul hk hf₁ hge, map_zero, zero_mul]
    rw [hzero, add_zero]
  rw [BooleanFunction.algebraicDegree_def, hP_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun S hS ↦ ?_
  have hlek : S.card ≤ k := (Finset.mem_filter.mp hS).2
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (totalDegree_prod_X_le S).trans hlek

/-- **Rothaus's algebraic degree bound for $6$-variable bent functions**: every $6$-variable bent
function $f_1 \in B_6$ has algebraic degree $\deg(f_1) \le 3$. -/
theorem algebraicDegree_le_three_of_isZModBent_six {f₁ : BoolFun 6}
    (hf₁ : BooleanFunction.IsZModBent f₁) :
    BooleanFunction.algebraicDegree f₁ ≤ 3 :=
  algebraicDegree_le_of_isZModBent_two_mul (k := 3) (by decide) hf₁

/-! ### 2. Erratum 1: bent algebraic degree at $n = 2$ (Section 2, line 104) -/

/-- **Erratum 1 (Section 2, line 104)**: the paper states without requiring $n \ge 4$ that every
$n$-variable bent function has algebraic degree at most $n / 2$. At $n = 2$,
`BooleanFunction.andTwoZMod` ($x_0 x_1$) is bent and has algebraic degree $2 > 2 / 2$. -/
theorem errata_andTwoZMod_bent_algDeg_two :
    BooleanFunction.IsZModBent BooleanFunction.andTwoZMod ∧
      BooleanFunction.algebraicDegree BooleanFunction.andTwoZMod = 2 ∧
      ¬ (∀ f : BoolFun 2, BooleanFunction.IsZModBent f →
        BooleanFunction.algebraicDegree f ≤ 2 / 2) := by
  refine ⟨BooleanFunction.isZModBent_andTwoZMod, BooleanFunction.algebraicDegree_andTwoZMod,
    fun hall ↦ ?_⟩
  have hle := hall BooleanFunction.andTwoZMod BooleanFunction.isZModBent_andTwoZMod
  rw [BooleanFunction.algebraicDegree_andTwoZMod] at hle
  omega

/-! ### 3. Weight parity and Lemma 6 (distance 4, 5, 6 from a 6-variable bent function) -/

private lemma hammingNorm_eq_sum_val {n : ℕ} (f : BoolFun n) :
    (hammingNorm f : ℤ) = ∑ x : Fin n → ZMod 2, ((f x).val : ℤ) := by
  rw [← card_boolSupp_eq_hammingNorm, boolSupp_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases zmod2_eq_zero_or_one (f x) with h | h <;>
    simp [h, show ((1 : ZMod 2).val : ℤ) = 1 from rfl]

private lemma zmod2_add_val_int (a b : ZMod 2) :
    (((a + b).val : ℕ) : ℤ) =
      (a.val : ℤ) + (b.val : ℤ) - 2 * (if b = 1 ∧ a = 1 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma hammingNorm_add_eq {n : ℕ} (a b : BoolFun n) :
    (hammingNorm (a + b) : ℤ) =
      (hammingNorm a : ℤ) + (hammingNorm b : ℤ) -
        2 * (((boolSupp b).filter (fun x ↦ a x = 1)).card : ℤ) := by
  simp_rw [hammingNorm_eq_sum_val, Pi.add_apply, zmod2_add_val_int]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  rw [boolSupp_def, Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hb : b x = 1 <;> by_cases ha : a x = 1 <;> simp [hb, ha]

private lemma even_hammingNorm_add_iff {n : ℕ} (a b : BoolFun n) :
    Even (hammingNorm (a + b)) ↔ (Even (hammingNorm a) ↔ Even (hammingNorm b)) := by
  have h := hammingNorm_add_eq a b
  simp only [even_iff_two_dvd, ← Int.natCast_dvd_natCast, Nat.cast_ofNat, Int.dvd_iff_emod_eq_zero]
  omega

private lemma even_hammingNorm_affineBoolFun {n : ℕ} (hn : 2 ≤ n) (ω : Fin n → ZMod 2)
    (c : ZMod 2) : Even (hammingNorm (affineBoolFun ω c)) := by
  have h1 : (∑ x : Fin n → ZMod 2, zmod2SignInt (affineBoolFun ω c x)) =
      (2 : ℤ) ^ n - 2 * (hammingNorm (affineBoolFun ω c) : ℤ) := by
    have h0 := walshTransform_zero_eq (affineBoolFun ω c)
    rw [walshTransform_def] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun x _ ↦ by simp
  have h2 : (∑ x : Fin n → ZMod 2, zmod2SignInt (affineBoolFun ω c x)) =
      zmod2SignInt c * (if ω = 0 then (2 : ℤ) ^ n else 0) := by
    rw [← sum_zmod2SignInt_dotProduct ω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [affineBoolFun_apply, add_comm, zmod2SignInt_add]
  rw [h2] at h1
  have hpow : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
    conv_lhs => rw [← Nat.add_sub_of_le hn, pow_add]
    norm_num
  rw [hpow] at h1
  rw [even_iff_two_dvd, ← Int.natCast_dvd_natCast, Nat.cast_ofNat]
  by_cases hω : ω = 0
  · subst hω; rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      simp only [↓reduceIte, zmod2SignInt_zero, zmod2SignInt_one, one_mul, neg_mul] at h1
    · exact ⟨0, by linarith⟩
    · exact ⟨2 * (2 : ℤ) ^ (n - 2), by linarith⟩
  · rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      simp only [hω, ↓reduceIte, mul_zero] at h1 <;> exact ⟨(2 : ℤ) ^ (n - 2), by linarith⟩

/-- For $n \ge 2$, every $n$-variable Boolean function $f \in B_n$ of even Hamming weight has even
nonlinearity $\mathrm{nl}(f)$. -/
theorem even_reedMullerNonlinearity_of_even_hammingNorm {n : ℕ} (hn : 2 ≤ n) {f : BoolFun n}
    (hf : Even (hammingNorm f)) :
    Even (ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : (Fin n → ZMod 2) × ZMod 2 ↦ hammingDist f (affineBoolFun p.1 p.2))
  rw [reedMullerNonlinearity_one_eq_inf_affineBoolFun, hp, hammingDist_eq_hammingNorm_add,
    even_hammingNorm_add_iff]
  exact ⟨fun _ ↦ even_hammingNorm_affineBoolFun hn p.1 p.2, fun _ ↦ hf⟩

private def fin5CountOne (z : Fin 5 → ZMod 2) : ℕ :=
  (if z 0 = 1 then 1 else 0) + (if z 1 = 1 then 1 else 0) + (if z 2 = 1 then 1 else 0) +
    (if z 3 = 1 then 1 else 0) + (if z 4 = 1 then 1 else 0)

private lemma fin5CountOne_eq_card_filter (z : Fin 5 → ZMod 2) :
    fin5CountOne z = (Finset.univ.filter (fun i : Fin 5 ↦ z i = 1)).card := by
  revert z; decide

private def fin5Pairs : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2)

private def fin5Triples : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter (fun t : Fin 5 × Fin 5 × Fin 5 ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)

private def fin5E1 (z : Fin 5 → ZMod 2) : ℤ :=
  ∑ i : Fin 5, zmod2SignInt (z i)

private def fin5E2 (z : Fin 5 → ZMod 2) : ℤ :=
  ∑ p ∈ fin5Pairs, zmod2SignInt (z p.1) * zmod2SignInt (z p.2)

private def fin5E3 (z : Fin 5 → ZMod 2) : ℤ :=
  ∑ t ∈ fin5Triples, zmod2SignInt (z t.1) * zmod2SignInt (z t.2.1) * zmod2SignInt (z t.2.2)

private def fin5E5 (z : Fin 5 → ZMod 2) : ℤ :=
  ∏ i : Fin 5, zmod2SignInt (z i)

private lemma fin5_moment1_identity (z : Fin 5 → ZMod 2) :
    2 * (fin5CountOne z : ℤ) = 5 - fin5E1 z := by
  simp only [fin5E1, zmod2SignInt_def]; revert z; decide

private lemma fin5_moment2_identity (z : Fin 5 → ZMod 2) :
    2 * (fin5CountOne z : ℤ) * ((fin5CountOne z : ℤ) - 1) =
      10 - 4 * fin5E1 z + fin5E2 z := by
  simp only [fin5E1, fin5E2, zmod2SignInt_def]; revert z; decide

private lemma fin5_moment3_identity (z : Fin 5 → ZMod 2) :
    4 * (fin5CountOne z : ℤ) * ((fin5CountOne z : ℤ) - 1) * ((fin5CountOne z : ℤ) - 2) =
      30 - 18 * fin5E1 z + 9 * fin5E2 z - 3 * fin5E3 z := by
  simp only [fin5E1, fin5E2, fin5E3, zmod2SignInt_def]; revert z; decide

private lemma fin5_e5_eq_of_le_three (z : Fin 5 → ZMod 2) (h : fin5CountOne z ≤ 3) :
    3 * fin5E5 z =
      3 - 6 * (fin5CountOne z : ℤ) +
        6 * ((fin5CountOne z : ℤ) * ((fin5CountOne z : ℤ) - 1)) -
        4 * ((fin5CountOne z : ℤ) * ((fin5CountOne z : ℤ) - 1) * ((fin5CountOne z : ℤ) - 2)) := by
  simp only [fin5E5, zmod2SignInt_def]; revert h; revert z; decide

private lemma hammingDist_dualBentSix_affineBoolFun {f₁ : BoolFun 6}
    (hf₁ : BooleanFunction.IsZModBent f₁) (ω : Fin 6 → ZMod 2) :
    hammingDist f₁ (affineBoolFun ω (dualBentSix f₁ ω)) = 28 := by
  have h0 := walshTransform_eq_two_pow_sub_two_mul_hammingDist f₁ ω
  have h1 := neg_walshTransform_eq_two_pow_sub_two_mul_hammingDist f₁ ω
  rcases walshTransform_eq_eight_or_neg_eight_of_isZModBent_six hf₁ ω with h8 | h8 <;>
    simp [dualBentSix_apply, h8] at * <;> omega

/-- **Lemma 6**: if $f_1, f_2 \in B_6$ are $6$-variable Boolean functions where $f_1$ is bent and
$d(f_1, f_2) \in \{4, 5, 6\}$, then $\mathrm{nl}(f_2) \le 26$. -/
theorem reedMullerNonlinearity_le_26_of_isZModBent_of_hammingDist_mem
    {f₁ f₂ : BoolFun 6} (hf₁ : BooleanFunction.IsZModBent f₁)
    (hd : hammingDist f₁ f₂ ∈ ({4, 5, 6} : Finset ℕ)) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f₂ ≤ 26 := by
  let h : BoolFun 6 := f₁ + f₂
  have hwt_mem : hammingNorm h = 4 ∨ hammingNorm h = 5 ∨ hammingNorm h = 6 := by
    simpa [h, hammingDist_eq_hammingNorm_add] using hd
  have hne0 : h ≠ 0 := by
    intro h0
    have : hammingNorm h = 0 := by rw [h0]; simp
    omega
  have hdeg_h : 4 ≤ BooleanFunction.algebraicDegree h := by
    by_contra hlt
    have hle3 : BooleanFunction.algebraicDegree h ≤ 3 := by omega
    have hge8 : 2 ^ (6 - 3) ≤ hammingNorm h :=
      BooleanFunction.two_pow_sub_le_hammingNorm_of_algebraicDegree_le (by decide) hle3 hne0
    norm_num at hge8; omega
  have hf₂_eq : f₂ = f₁ + h := by
    ext x; dsimp [h]; rw [← add_assoc, zmod2_add_self, zero_add]
  have hdeg_f₁ : BooleanFunction.algebraicDegree f₁ ≤ 3 :=
    algebraicDegree_le_three_of_isZModBent_six hf₁
  have hdeg_f₂ : 4 ≤ BooleanFunction.algebraicDegree f₂ := by
    have hle_max : BooleanFunction.algebraicDegree h ≤
        max (BooleanFunction.algebraicDegree f₁) (BooleanFunction.algebraicDegree f₂) :=
      BooleanFunction.algebraicDegree_add_le f₁ f₂
    omega
  have hnot_bent_f₂ : ¬ BooleanFunction.IsZModBent f₂ := by
    intro hb₂
    have := algebraicDegree_le_three_of_isZModBent_six hb₂
    omega
  have hnl_le_28 : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f₂ ≤ 28 := by
    simpa using reedMullerNonlinearity_le_of_even (k := 3) (by decide) f₂
  have hnl_ne_28 : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f₂ ≠ 28 := by
    intro h28
    exact hnot_bent_f₂
      ((isZModBent_two_mul_iff_reedMullerNonlinearity_eq (k := 3) (by decide) f₂).mpr
        (by simpa using h28))
  have hnl_le_27 : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f₂ ≤ 27 := by omega
  have hnl_even_case : Even (hammingNorm h) →
      ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f₂ ≤ 26 := by
    intro heven_h
    have heven_f₂ : Even (hammingNorm f₂) := by
      rw [hf₂_eq, even_hammingNorm_add_iff]
      exact ⟨fun _ ↦ heven_h, fun _ ↦ even_hammingNorm_of_isZModBent_six hf₁⟩
    rcases even_reedMullerNonlinearity_of_even_hammingNorm (by decide) heven_f₂ with ⟨k, hk⟩
    omega
  rcases hwt_mem with hwt4 | hwt5 | hwt6
  · exact hnl_even_case (by rw [hwt4]; decide)
  · let f₀ : BoolFun 6 := dualBentSix f₁
    let S : Finset (Fin 6 → ZMod 2) := boolSupp h
    have hScard : S.card = 5 := (card_boolSupp_eq_hammingNorm h).trans hwt5
    let e : Fin 5 ≃ S := (S.equivFinOfCardEq hScard).symm
    let xPt : Fin 5 → (Fin 6 → ZMod 2) := fun i ↦ (e i).1
    have hxPt_inj : Function.Injective xPt := fun i j hij ↦ e.injective (Subtype.ext hij)
    let φ : Fin 5 → (Fin 6 → ZMod 2) → ZMod 2 :=
      fun i ω ↦ f₀ ω + f₁ (xPt i) + dotProduct ω (xPt i)
    let zVec : (Fin 6 → ZMod 2) → (Fin 5 → ZMod 2) := fun ω i ↦ φ i ω
    let N : (Fin 6 → ZMod 2) → ℕ := fun ω ↦ fin5CountOne (zVec ω)
    have hsum_single : ∀ i : Fin 5,
        (∑ ω : Fin 6 → ZMod 2, zmod2SignInt (φ i ω)) = 8 := by
      intro i
      have hrew : ∀ ω : Fin 6 → ZMod 2,
          zmod2SignInt (φ i ω) =
            zmod2SignInt (f₁ (xPt i)) * zmod2SignInt (f₀ ω + dotProduct (xPt i) ω) := by
        intro ω; dsimp [φ]
        rw [dotProduct_comm ω (xPt i), add_right_comm (f₀ ω), zmod2SignInt_add, mul_comm]
      simp_rw [hrew, ← Finset.mul_sum]
      rw [← walshTransform_def]
      rw [walshTransform_dualBentSix_eq hf₁ (xPt i), ← mul_assoc, mul_comm (zmod2SignInt _),
        mul_assoc, zmod2SignInt_mul_self, mul_one]
    have hsum_pair : ∀ i j : Fin 5, i ≠ j →
        (∑ ω : Fin 6 → ZMod 2, zmod2SignInt (φ i ω) * zmod2SignInt (φ j ω)) = 0 := by
      intro i j hij
      have hrew : ∀ ω : Fin 6 → ZMod 2,
          zmod2SignInt (φ i ω) * zmod2SignInt (φ j ω) =
            zmod2SignInt (f₁ (xPt i) + f₁ (xPt j)) *
              zmod2SignInt (dotProduct (xPt i + xPt j) ω) := by
        intro ω
        rw [← zmod2SignInt_add, ← zmod2SignInt_add]
        congr 1; dsimp [φ]
        rw [add_dotProduct, dotProduct_comm (xPt i) ω, dotProduct_comm (xPt j) ω]
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc
          (f₀ ω + f₁ (xPt i) + dotProduct ω (xPt i)) +
              (f₀ ω + f₁ (xPt j) + dotProduct ω (xPt j))
            = (f₁ (xPt i) + f₁ (xPt j)) + (dotProduct ω (xPt i) + dotProduct ω (xPt j)) +
                (2 : ZMod 2) * f₀ ω := by ring
          _ = (f₁ (xPt i) + f₁ (xPt j)) + (dotProduct ω (xPt i) + dotProduct ω (xPt j)) := by
            rw [h2, zero_mul, add_zero]
      simp_rw [hrew, ← Finset.mul_sum, sum_zmod2SignInt_dotProduct]
      have hne_vec : xPt i + xPt j ≠ 0 := by
        intro heq
        apply hij (hxPt_inj ?_)
        have h2 := congrArg (fun v ↦ xPt i + v) heq
        simpa [vec_add_cancel_left] using h2.symm
      simp [hne_vec]
    have hsum_triple : ∀ i j k : Fin 5,
        (∑ ω : Fin 6 → ZMod 2,
          zmod2SignInt (φ i ω) * zmod2SignInt (φ j ω) * zmod2SignInt (φ k ω)) ≤ 8 := by
      intro i j k
      let c : ZMod 2 := f₁ (xPt i) + f₁ (xPt j) + f₁ (xPt k)
      let v : Fin 6 → ZMod 2 := xPt i + xPt j + xPt k
      have hrew : ∀ ω : Fin 6 → ZMod 2,
          zmod2SignInt (φ i ω) * zmod2SignInt (φ j ω) * zmod2SignInt (φ k ω) =
            zmod2SignInt c * zmod2SignInt (f₀ ω + dotProduct v ω) := by
        intro ω
        rw [← zmod2SignInt_add, ← zmod2SignInt_add, ← zmod2SignInt_add]
        congr 1; dsimp [φ, c, v]
        rw [add_dotProduct, add_dotProduct, dotProduct_comm (xPt i) ω,
          dotProduct_comm (xPt j) ω, dotProduct_comm (xPt k) ω]
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc
          (f₀ ω + f₁ (xPt i) + dotProduct ω (xPt i)) +
              (f₀ ω + f₁ (xPt j) + dotProduct ω (xPt j)) +
              (f₀ ω + f₁ (xPt k) + dotProduct ω (xPt k))
            = (f₁ (xPt i) + f₁ (xPt j) + f₁ (xPt k)) +
                (f₀ ω + (dotProduct ω (xPt i) + dotProduct ω (xPt j) + dotProduct ω (xPt k))) +
                (2 : ZMod 2) * f₀ ω := by ring
          _ = (f₁ (xPt i) + f₁ (xPt j) + f₁ (xPt k)) +
                (f₀ ω + (dotProduct ω (xPt i) + dotProduct ω (xPt j) +
                  dotProduct ω (xPt k))) := by
            rw [h2, zero_mul, add_zero]
      simp_rw [hrew, ← Finset.mul_sum]
      rw [← walshTransform_def, walshTransform_dualBentSix_eq hf₁ v]
      rcases zmod2_eq_zero_or_one c with hc | hc <;>
        rcases zmod2_eq_zero_or_one (f₁ v) with hv | hv <;> simp [hc, hv]
    have hsum_five : -8 ≤ ∑ ω : Fin 6 → ZMod 2, fin5E5 (zVec ω) := by
      let c : ZMod 2 := ∑ i : Fin 5, f₁ (xPt i)
      let v : Fin 6 → ZMod 2 := ∑ i : Fin 5, xPt i
      have hrew : ∀ ω : Fin 6 → ZMod 2,
          fin5E5 (zVec ω) = zmod2SignInt c * zmod2SignInt (f₀ ω + dotProduct v ω) := by
        intro ω; dsimp [fin5E5, zVec]
        rw [← zmod2SignInt_sum, ← zmod2SignInt_add]
        congr 1; dsimp [φ, c, v]
        simp_rw [Fin.sum_univ_five, add_dotProduct, dotProduct_comm _ ω]
        have h2 : (2 : ZMod 2) = 0 := rfl
        have hsum5 :
            ((f₀ ω + f₁ (xPt 0) + dotProduct ω (xPt 0)) +
              (f₀ ω + f₁ (xPt 1) + dotProduct ω (xPt 1)) +
              (f₀ ω + f₁ (xPt 2) + dotProduct ω (xPt 2)) +
              (f₀ ω + f₁ (xPt 3) + dotProduct ω (xPt 3)) +
              (f₀ ω + f₁ (xPt 4) + dotProduct ω (xPt 4))) =
            (f₁ (xPt 0) + f₁ (xPt 1) + f₁ (xPt 2) + f₁ (xPt 3) + f₁ (xPt 4)) +
              (f₀ ω + (dotProduct ω (xPt 0) + dotProduct ω (xPt 1) +
                dotProduct ω (xPt 2) + dotProduct ω (xPt 3) +
                dotProduct ω (xPt 4))) + (2 : ZMod 2) * (f₀ ω + f₀ ω) := by ring
        rw [hsum5, h2, zero_mul, add_zero]
      simp_rw [hrew, ← Finset.mul_sum]
      rw [← walshTransform_def, walshTransform_dualBentSix_eq hf₁ v]
      rcases zmod2_eq_zero_or_one c with hc | hc <;>
        rcases zmod2_eq_zero_or_one (f₁ v) with hv | hv <;> simp [hc, hv]
    have hsum_E1 : (∑ ω : Fin 6 → ZMod 2, fin5E1 (zVec ω)) = 40 := by
      dsimp [fin5E1, zVec]; rw [Finset.sum_comm]; simp_rw [hsum_single]; simp
    have hsum_E2 : (∑ ω : Fin 6 → ZMod 2, fin5E2 (zVec ω)) = 0 := by
      dsimp [fin5E2, zVec]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      exact hsum_pair p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
    have hsum_E3 : (∑ ω : Fin 6 → ZMod 2, fin5E3 (zVec ω)) ≤ 80 := by
      dsimp [fin5E3, zVec]; rw [Finset.sum_comm]
      have hcard_triples : fin5Triples.card = 10 := by decide
      calc
        (∑ t ∈ fin5Triples, ∑ ω : Fin 6 → ZMod 2,
          zmod2SignInt (φ t.1 ω) * zmod2SignInt (φ t.2.1 ω) * zmod2SignInt (φ t.2.2 ω))
          ≤ ∑ _t ∈ fin5Triples, (8 : ℤ) :=
          Finset.sum_le_sum fun t _ ↦ hsum_triple t.1 t.2.1 t.2.2
        _ = 80 := by rw [Finset.sum_const, hcard_triples]; rfl
    have hmoment1 : (∑ ω : Fin 6 → ZMod 2, (N ω : ℤ)) = 140 := by
      have h2 : (∑ ω : Fin 6 → ZMod 2, 2 * (N ω : ℤ)) = 280 := by
        simp_rw [N, fin5_moment1_identity]; rw [Finset.sum_sub_distrib, hsum_E1]; simp
      rw [← Finset.mul_sum] at h2; omega
    have hmoment2 : (∑ ω : Fin 6 → ZMod 2, (N ω : ℤ) * ((N ω : ℤ) - 1)) = 240 := by
      have h2 : (∑ ω : Fin 6 → ZMod 2, 2 * (N ω : ℤ) * ((N ω : ℤ) - 1)) = 480 := by
        simp_rw [N, fin5_moment2_identity]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_E1, hsum_E2]
        simp
      have h2' : 2 * (∑ ω : Fin 6 → ZMod 2, (N ω : ℤ) * ((N ω : ℤ) - 1)) = 480 := by
        rw [Finset.mul_sum, ← h2]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
      omega
    have hmoment3 : 240 ≤ ∑ ω : Fin 6 → ZMod 2,
        (N ω : ℤ) * ((N ω : ℤ) - 1) * ((N ω : ℤ) - 2) := by
      have h4 : 4 * (∑ ω : Fin 6 → ZMod 2,
          (N ω : ℤ) * ((N ω : ℤ) - 1) * ((N ω : ℤ) - 2)) =
          (∑ _ω : Fin 6 → ZMod 2, (30 : ℤ)) -
            18 * (∑ ω : Fin 6 → ZMod 2, fin5E1 (zVec ω)) +
            9 * (∑ ω : Fin 6 → ZMod 2, fin5E2 (zVec ω)) -
            3 * (∑ ω : Fin 6 → ZMod 2, fin5E3 (zVec ω)) := by
        rw [Finset.mul_sum]
        simp_rw [← mul_assoc, N, fin5_moment3_identity]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hconst : (∑ _ω : Fin 6 → ZMod 2, (30 : ℤ)) = 1920 := by simp
      rw [hconst, hsum_E1, hsum_E2] at h4
      omega
    have hex_ge4 : ∃ ω₀ : Fin 6 → ZMod 2, 4 ≤ N ω₀ := by
      by_contra hall
      push Not at hall
      have hle3 : ∀ ω : Fin 6 → ZMod 2, N ω ≤ 3 := fun ω ↦ by have := hall ω; omega
      have hsum_e5_ub : 3 * (∑ ω : Fin 6 → ZMod 2, fin5E5 (zVec ω)) ≤ 3 * (-56) := by
        rw [Finset.mul_sum]
        have hpoint : ∀ ω ∈ (Finset.univ : Finset (Fin 6 → ZMod 2)),
            3 * fin5E5 (zVec ω) =
              3 - 6 * (N ω : ℤ) + 6 * ((N ω : ℤ) * ((N ω : ℤ) - 1)) -
                4 * ((N ω : ℤ) * ((N ω : ℤ) - 1) * ((N ω : ℤ) - 2)) :=
          fun ω _ ↦ fin5_e5_eq_of_le_three (zVec ω) (hle3 ω)
        rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          hmoment1, hmoment2]
        have hconst3 : (∑ _ω : Fin 6 → ZMod 2, (3 : ℤ)) = 192 := by simp
        rw [hconst3]
        omega
      omega
    obtain ⟨ω₀, hω₀⟩ := hex_ge4
    let l : BoolFun 6 := affineBoolFun ω₀ (f₀ ω₀)
    have hdist_f₁ : hammingDist f₁ l = 28 := hammingDist_dualBentSix_affineBoolFun hf₁ ω₀
    have hcard_S_filter :
        ((boolSupp h).filter (fun x ↦ (f₁ + l) x = 1)).card = N ω₀ := by
      dsimp [N]
      rw [fin5CountOne_eq_card_filter]
      refine Finset.card_bij (fun x hx ↦ e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩)
        (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hx_eq : xPt (e.symm ⟨x, hx.1⟩) = x := by simp [xPt]
        dsimp [zVec, φ]; rw [hx_eq]
        have hlin : f₁ x + l x = f₀ ω₀ + f₁ x + dotProduct ω₀ x := by
          dsimp [l]; rw [affineBoolFun_apply]; ring
        rw [← hlin]; exact hx.2
      · have hsub := congrArg e heq
        simpa using congrArg Subtype.val hsub
      · refine ⟨xPt i, ?_, by simp [xPt]⟩
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨(e i).2, ?_⟩
        have hlin : f₁ (xPt i) + l (xPt i) = φ i ω₀ := by
          dsimp [l, φ]; rw [affineBoolFun_apply]; ring
        change f₁ (xPt i) + l (xPt i) = 1
        rw [hlin]; exact hi.2
    have hf₂_l : f₂ + l = (f₁ + l) + h := by ext x; rw [hf₂_eq]; dsimp; ring
    have hdist_f₂ : (hammingDist f₂ l : ℤ) = 33 - 2 * (N ω₀ : ℤ) := by
      rw [hammingDist_eq_hammingNorm_add, hf₂_l, hammingNorm_add_eq,
        ← hammingDist_eq_hammingNorm_add, hdist_f₁, hwt5, hcard_S_filter]
      ring
    have hnl_le_l : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f₂ ≤ hammingDist f₂ l :=
      reedMullerNonlinearity_one_le_hammingDist_affineBoolFun f₂ ω₀ (f₀ ω₀)
    omega
  · exact hnl_even_case (by rw [hwt6]; decide)

/-! ### 4. Explicit non-vacuity witnesses for Lemma 6 ($d(f_1, f_2) \in \{4, 5, 6\}$) -/

private def fin6ToProd3 :
    (Fin 6 → ZMod 2) ≃ (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) where
  toFun x :=
    (fun i ↦ x ⟨i.1, by omega⟩, fun i ↦ x ⟨2 + i.1, by omega⟩, fun i ↦ x ⟨4 + i.1, by omega⟩)
  invFun p k :=
    if h2 : k.1 < 2 then p.1 ⟨k.1, h2⟩
    else if h4 : k.1 < 4 then p.2.1 ⟨k.1 - 2, by omega⟩
    else p.2.2 ⟨k.1 - 4, by omega⟩
  left_inv x := by
    ext k
    fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    ext i <;> fin_cases i <;> rfl

/-- Explicit $6$-variable bent function $f_1(x) = x_0 x_1 + x_2 x_3 + x_4 x_5 \in B_6$
serving as a concrete non-vacuity witness for Lemma 6. -/
def bentSixWitness : BoolFun 6 :=
  fun x ↦ x 0 * x 1 + x 2 * x 3 + x 4 * x 5

/-- Definitional formula for `bentSixWitness`. -/
theorem bentSixWitness_def :
    bentSixWitness = (fun x : Fin 6 → ZMod 2 ↦ x 0 * x 1 + x 2 * x 3 + x 4 * x 5) := by rfl

/-- `bentSixWitness` is a $6$-variable bent function (`BooleanFunction.IsZModBent`). -/
theorem isZModBent_bentSixWitness : BooleanFunction.IsZModBent bentSixWitness := by
  rw [isZModBent_iff_walshTransform_sq]
  intro ω
  let w₁ : Fin 2 → ZMod 2 := (fin6ToProd3 ω).1
  let w₂ : Fin 2 → ZMod 2 := (fin6ToProd3 ω).2.1
  let w₃ : Fin 2 → ZMod 2 := (fin6ToProd3 ω).2.2
  have hfact : walshTransform bentSixWitness ω =
      walshTransform BooleanFunction.andTwoZMod w₁ *
        walshTransform BooleanFunction.andTwoZMod w₂ *
        walshTransform BooleanFunction.andTwoZMod w₃ := by
    have h12 :
        walshTransform BooleanFunction.andTwoZMod w₁ *
          walshTransform BooleanFunction.andTwoZMod w₂ =
        ∑ x₁ : Fin 2 → ZMod 2, ∑ x₂ : Fin 2 → ZMod 2,
          zmod2SignInt (BooleanFunction.andTwoZMod x₁ + dotProduct w₁ x₁) *
            zmod2SignInt (BooleanFunction.andTwoZMod x₂ + dotProduct w₂ x₂) := by
      rw [walshTransform_def, walshTransform_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [h12, walshTransform_def, Finset.sum_mul]
    rw [walshTransform_def, ← Equiv.sum_comp fin6ToProd3.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
    rw [← zmod2SignInt_add, ← zmod2SignInt_add]
    congr 1
    have hval : bentSixWitness (fin6ToProd3.symm (x₁, x₂, x₃)) =
        BooleanFunction.andTwoZMod x₁ + BooleanFunction.andTwoZMod x₂ +
          BooleanFunction.andTwoZMod x₃ := by
      simp [bentSixWitness, fin6ToProd3, BooleanFunction.andTwoZMod_def]
    have hdot : dotProduct ω (fin6ToProd3.symm (x₁, x₂, x₃)) =
        dotProduct w₁ x₁ + dotProduct w₂ x₂ + dotProduct w₃ x₃ := by
      simp [dotProduct, Fin.sum_univ_six, Fin.sum_univ_two, w₁, w₂, w₃, fin6ToProd3]
      ring
    rw [hval, hdot]
    ring
  have hb := (isZModBent_iff_walshTransform_sq BooleanFunction.andTwoZMod).mp
    BooleanFunction.isZModBent_andTwoZMod
  rw [hfact, mul_pow, mul_pow, hb w₁, hb w₂, hb w₃]
  norm_num

private def distWitnessSet (d : ℕ) : Finset (Fin 6 → ZMod 2) :=
  (Finset.univ.filter (fun k : Fin 6 ↦ k.1 < d)).image (fun k ↦ Pi.single k (1 : ZMod 2))

private lemma card_distWitnessSet {d : ℕ} (hd : d ≤ 6) : (distWitnessSet d).card = d := by
  rw [distWitnessSet, Finset.card_image_of_injective]
  · have : (Finset.univ.filter (fun k : Fin 6 ↦ k.1 < d)).card = d := by
      interval_cases d <;> decide
    exact this
  · intro i j hij
    by_contra hne
    have h := congrFun hij i
    dsimp only at h
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h
    exact one_ne_zero h

private lemma hammingDist_flip_distWitnessSet {d : ℕ} (hd : d ≤ 6) :
    hammingDist bentSixWitness
      (fun x ↦ bentSixWitness x + if x ∈ distWitnessSet d then 1 else 0) = d := by
  rw [hammingDist_eq_hammingNorm_add, ← card_boolSupp_eq_hammingNorm, boolSupp_def]
  have hfilt :
      Finset.univ.filter (fun x : Fin 6 → ZMod 2 ↦
        (bentSixWitness + fun y ↦ bentSixWitness y +
          if y ∈ distWitnessSet d then 1 else 0) x = 1) =
        distWitnessSet d := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    have hadd : bentSixWitness x + (bentSixWitness x +
        if x ∈ distWitnessSet d then (1 : ZMod 2) else 0) =
        if x ∈ distWitnessSet d then 1 else 0 := by
      rw [← add_assoc, zmod2_add_self, zero_add]
    rw [hadd]
    by_cases hx : x ∈ distWitnessSet d <;> simp [hx]
  rw [hfilt, card_distWitnessSet hd]

/-- A $6$-variable Boolean function at exact Hamming distance $4$ from `bentSixWitness`. -/
def bentDistFourWitness : BoolFun 6 :=
  fun x ↦ bentSixWitness x + if x ∈ distWitnessSet 4 then 1 else 0

/-- `hammingDist bentSixWitness bentDistFourWitness = 4`. -/
theorem hammingDist_bentSixWitness_bentDistFourWitness :
    hammingDist bentSixWitness bentDistFourWitness = 4 :=
  hammingDist_flip_distWitnessSet (by decide)

/-- Non-vacuity witness for Lemma 6 at distance $4$: $\mathrm{nl}(\mathrm{bentDistFourWitness})
\le 26$. -/
theorem reedMullerNonlinearity_bentDistFourWitness_le_26 :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 bentDistFourWitness ≤ 26 :=
  reedMullerNonlinearity_le_26_of_isZModBent_of_hammingDist_mem isZModBent_bentSixWitness
    (by rw [hammingDist_bentSixWitness_bentDistFourWitness]; decide)

/-- A $6$-variable Boolean function at exact Hamming distance $5$ from `bentSixWitness`. -/
def bentDistFiveWitness : BoolFun 6 :=
  fun x ↦ bentSixWitness x + if x ∈ distWitnessSet 5 then 1 else 0

/-- `hammingDist bentSixWitness bentDistFiveWitness = 5`. -/
theorem hammingDist_bentSixWitness_bentDistFiveWitness :
    hammingDist bentSixWitness bentDistFiveWitness = 5 :=
  hammingDist_flip_distWitnessSet (by decide)

/-- Non-vacuity witness for Lemma 6 at distance $5$: $\mathrm{nl}(\mathrm{bentDistFiveWitness})
\le 26$. -/
theorem reedMullerNonlinearity_bentDistFiveWitness_le_26 :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 bentDistFiveWitness ≤ 26 :=
  reedMullerNonlinearity_le_26_of_isZModBent_of_hammingDist_mem isZModBent_bentSixWitness
    (by rw [hammingDist_bentSixWitness_bentDistFiveWitness]; decide)

/-- A $6$-variable Boolean function at exact Hamming distance $6$ from `bentSixWitness`. -/
def bentDistSixWitness : BoolFun 6 :=
  fun x ↦ bentSixWitness x + if x ∈ distWitnessSet 6 then 1 else 0

/-- `hammingDist bentSixWitness bentDistSixWitness = 6`. -/
theorem hammingDist_bentSixWitness_bentDistSixWitness :
    hammingDist bentSixWitness bentDistSixWitness = 6 :=
  hammingDist_flip_distWitnessSet (by decide)

/-- Non-vacuity witness for Lemma 6 at distance $6$: $\mathrm{nl}(\mathrm{bentDistSixWitness})
\le 26$. -/
theorem reedMullerNonlinearity_bentDistSixWitness_le_26 :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 bentDistSixWitness ≤ 26 :=
  reedMullerNonlinearity_le_26_of_isZModBent_of_hammingDist_mem isZModBent_bentSixWitness
    (by rw [hammingDist_bentSixWitness_bentDistSixWitness]; decide)

end Papers.arxiv_2610_17897
