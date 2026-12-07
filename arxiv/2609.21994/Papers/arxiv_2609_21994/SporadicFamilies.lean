module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Run Zheng, "Minimum distances of primitive narrow-sense BCH codes via good zero-sets",
arXiv:2609.21994 (v2), https://arxiv.org/abs/2609.21994v2. Original paper copyright (c) 2026 Run
Zheng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2609_21994.Constructions

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Sporadic BCH Families with Designed Distances $q^{2r} + 1$ and $q^{3r} + 1$

This module formalizes Section V.4 (Theorem 9) of Run Zheng, *"Minimum distances of primitive
narrow-sense BCH codes via good zero-sets"* (`arXiv:2609.21994v2`):

1. **Designed distance $q^{2r} + 1$ for $5r \mid m$
   (`hammingMinDist_bchCode_eq_pow_two_mul_add_one`)**: using the special polynomial
   $U(x) = -1 + x \bigl(x^{q^{2r}/p} + x^{(q^{2r} - q^r)/p}\bigr)^p$ and the $5$-periodic
   recurrence $1 + x_{i+1} = x_i x_{i+2}$ on $x_i = \alpha^{-q^{ri}}$, all roots of $U$ lie in
   $\mathbb{F}_{q^{5r}} \subseteq \mathbb{F}_{q^m}$, giving $d(\mathcal{C}_{(q, m, q^{2r} + 1)}) =
   q^{2r} + 1$.
2. **Designed distance $q^{3r} + 1$ for $8r \mid m$
   (`hammingMinDist_bchCode_eq_pow_three_mul_add_one`)**: using
   $\widetilde{U}(x) = -1 + x \bigl(x^{q^{3r}/p} + x^{(q^{3r} - q^r)/p} +
   x^{(q^{3r} - q^{2r})/p}\bigr)^p$ and the $8$-periodic recurrence $1 + y_{i+1} + y_{i+2} =
   y_i y_{i+3}$ on $y_i = \alpha^{-q^{ri}}$, all roots of $\widetilde{U}$ lie in
   $\mathbb{F}_{q^{8r}} \subseteq \mathbb{F}_{q^m}$, giving $d(\mathcal{C}_{(q, m, q^{3r} + 1)}) =
   q^{3r} + 1$.

## Main declarations

* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_pow_two_mul_add_one`: minimum distance
  `q ^ (2 * r) + 1` whenever `0 < r` and `5 * r ∣ m`.
* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_pow_three_mul_add_one`: minimum distance
  `q ^ (3 * r) + 1` whenever `0 < r` and `8 * r ∣ m`.
* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_pow_two_and_three_mul_add_one`: combined
  sporadic minimum-distance theorem for `5 * r ∣ m` and `8 * r ∣ m`.
* `Papers.arxiv_2609_21994.exists_binary_bch_thirtyOne_five`,
  `Papers.arxiv_2609_21994.exists_binary_bch_twoFiftyFive_nine`: concrete binary length-`31`
  distance-`5` and length-`255` distance-`9` BCH witnesses.

## Source correspondence

* `submission_version.tex` (`arXiv:2609.21994v2`):
  * Theorem 9, part (1): `hammingMinDist_bchCode_eq_pow_two_mul_add_one`.
  * Theorem 9, part (2): `hammingMinDist_bchCode_eq_pow_three_mul_add_one`.
  * Theorem 9: `hammingMinDist_bchCode_eq_pow_two_and_three_mul_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_21994

open Finset Polynomial InformationTheory

section SporadicFamilies

private lemma five_period_recurrence {L : Type*} [Field L] {y : ℕ → L}
    (hy : ∀ i, y i ≠ 0) (h0 : 1 + y 1 = y 0 * y 2) (h1 : 1 + y 2 = y 1 * y 3)
    (h2 : 1 + y 3 = y 2 * y 4) (h3 : 1 + y 4 = y 3 * y 5) :
    y 5 = y 0 := by
  have hy0 : y 0 ≠ 0 := hy 0
  have hy1 : y 1 ≠ 0 := hy 1
  have hy1_add : 1 + y 1 ≠ 0 := by
    rw [h0]
    exact mul_ne_zero hy0 (hy 2)
  have hy2_add : 1 + y 2 ≠ 0 := by
    rw [h1]
    exact mul_ne_zero hy1 (hy 3)
  have hy01_add : 1 + y 0 + y 1 ≠ 0 := by
    have hfac : 1 + y 0 + y 1 = y 0 * (1 + y 2) := by linear_combination h0
    rw [hfac]
    exact mul_ne_zero hy0 hy2_add
  have hy2_eq : y 2 = (1 + y 1) / y 0 := by
    field_simp
    linear_combination -h0
  have hy3_eq : y 3 = (1 + y 0 + y 1) / (y 0 * y 1) := by
    have h1' := h1
    rw [hy2_eq] at h1'
    field_simp at h1' ⊢
    linear_combination -h1'
  have hy4_eq : y 4 = (y 0 + 1) / y 1 := by
    have h2' := h2
    rw [hy2_eq, hy3_eq] at h2'
    field_simp at h2'
    have h2'' : (1 + y 1) * (y 1 * y 4) = (1 + y 1) * (y 0 + 1) := by linear_combination -h2'
    have h2''' := mul_left_cancel₀ hy1_add h2''
    field_simp
    linear_combination h2'''
  have h3' := h3
  rw [hy3_eq, hy4_eq] at h3'
  field_simp at h3'
  have h3'' : (1 + y 0 + y 1) * y 5 = (1 + y 0 + y 1) * y 0 := by linear_combination -h3'
  exact mul_left_cancel₀ hy01_add h3''

private lemma eight_period_recurrence {L : Type*} [Field L] {y : ℕ → L}
    (hy : ∀ i, y i ≠ 0)
    (h0 : 1 + y 1 + y 2 = y 0 * y 3) (h1 : 1 + y 2 + y 3 = y 1 * y 4)
    (h2 : 1 + y 3 + y 4 = y 2 * y 5) (h3 : 1 + y 4 + y 5 = y 3 * y 6)
    (h4 : 1 + y 5 + y 6 = y 4 * y 7) (h5 : 1 + y 6 + y 7 = y 5 * y 8) :
    y 8 = y 0 := by
  have hy0 : y 0 ≠ 0 := hy 0
  have hy1 : y 1 ≠ 0 := hy 1
  have hy2 : y 2 ≠ 0 := hy 2
  have hy12_add : 1 + y 1 + y 2 ≠ 0 := by
    rw [h0]
    exact mul_ne_zero hy0 (hy 3)
  have hy3_eq : y 3 = (1 + y 1 + y 2) / y 0 := by
    field_simp
    linear_combination -h0
  have hy4_eq : y 4 = ((1 + y 0) * (1 + y 2) + y 1) / (y 0 * y 1) := by
    have h1' := h1
    rw [hy3_eq] at h1'
    field_simp at h1' ⊢
    linear_combination -h1'
  have hy02_add : (1 + y 0) * (1 + y 2) + y 1 ≠ 0 := by
    have h := congrArg (y 0 * y 1 * ·) hy4_eq
    rw [mul_div_cancel₀ _ (mul_ne_zero hy0 hy1)] at h
    rw [← h]
    exact mul_ne_zero (mul_ne_zero hy0 hy1) (hy 4)
  have hy5_eq : y 5 = (1 + y 0 + y 1) * (1 + y 1 + y 2) / (y 0 * y 1 * y 2) := by
    have h2' := h2
    rw [hy3_eq, hy4_eq] at h2'
    field_simp at h2' ⊢
    linear_combination -h2'
  have hy01_add : 1 + y 0 + y 1 ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul, zero_div] at hy5_eq
    exact hy 5 hy5_eq
  have hy6_eq : y 6 = ((1 + y 0) * (1 + y 2) + y 1) / (y 1 * y 2) := by
    have h3' := h3
    rw [hy3_eq, hy4_eq, hy5_eq] at h3'
    field_simp at h3'
    have h3'' : (1 + y 1 + y 2) * (y 1 * y 2 * y 6) =
        (1 + y 1 + y 2) * ((1 + y 0) * (1 + y 2) + y 1) := by linear_combination -h3'
    have h3''' := mul_left_cancel₀ hy12_add h3''
    field_simp
    linear_combination h3'''
  have hy7_eq : y 7 = (1 + y 0 + y 1) / y 2 := by
    have h4' := h4
    rw [hy4_eq, hy5_eq, hy6_eq] at h4'
    field_simp at h4'
    have h4'' : ((1 + y 0) * (1 + y 2) + y 1) * (y 2 * y 7) =
        ((1 + y 0) * (1 + y 2) + y 1) * (1 + y 0 + y 1) := by linear_combination -h4'
    have h4''' := mul_left_cancel₀ hy02_add h4''
    field_simp
    linear_combination h4'''
  have h5' := h5
  rw [hy5_eq, hy6_eq, hy7_eq] at h5'
  field_simp at h5'
  have h5'' : (1 + y 0 + y 1) * ((1 + y 1 + y 2) * y 8) =
      (1 + y 0 + y 1) * ((1 + y 1 + y 2) * y 0) := by linear_combination -h5'
  exact mul_left_cancel₀ hy12_add (mul_left_cancel₀ hy01_add h5'')

/-- **Minimum distance `q ^ (2 * r) + 1` for `5 * r ∣ m`**: for any finite field `F` with
`q = Fintype.card F`, any finite extension `K / F` of degree `m`, and any positive integer `r`
with `5 * r ∣ m`, the primitive narrow-sense BCH code `bchCode F α (q ^ (2 * r) + 1)` has minimum
Hamming distance `q ^ (2 * r) + 1`. -/
theorem hammingMinDist_bchCode_eq_pow_two_mul_add_one
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {m r : ℕ} (hm : Module.finrank F K = m) (hr_pos : 0 < r) (h5r : 5 * r ∣ m)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α (Fintype.card F ^ (2 * r) + 1) :
      Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = Fintype.card F ^ (2 * r) + 1 := by
  classical
  obtain ⟨p, _, _, _, he_pos, hF_card⟩ := exists_char_finrank_eq F K
  have instCharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  set e := Module.finrank (ZMod p) F
  set q := Fintype.card F
  have her_pos : 0 < e * r := Nat.mul_pos he_pos hr_pos
  have h2er_eq : 2 * e * r = 2 * (e * r) := mul_assoc 2 e r
  have her_lt : e * r < 2 * e * r := by
    rw [h2er_eq]
    exact lt_mul_of_one_lt_left her_pos (by decide)
  set d₁ := p ^ (2 * e * r - 1)
  set d₂ := p ^ (2 * e * r - 1) - p ^ (e * r - 1)
  have hd₂_lt : d₂ < d₁ := by
    have hp_er : 1 ≤ p ^ (e * r - 1) := Nat.one_le_pow _ p hp_pos
    have hp_2er : p ^ (e * r - 1) < p ^ (2 * e * r - 1) :=
      Nat.pow_lt_pow_right hp1 (by omega)
    omega
  have hpd₁ : p * d₁ = q ^ (2 * r) := by
    dsimp only [d₁]
    rw [← pow_succ', Nat.sub_add_cancel (by omega), hF_card, ← pow_mul]
    ring_nf
  have hpd₂ : p * d₂ = q ^ (2 * r) - q ^ r := by
    have hle : p ^ (e * r - 1) ≤ p ^ (2 * e * r - 1) :=
      Nat.pow_le_pow_right hp_pos (by omega)
    dsimp only [d₂]
    rw [Nat.mul_sub_left_distrib, ← pow_succ', Nat.sub_add_cancel (by omega), ← pow_succ',
      Nat.sub_add_cancel (by omega), hF_card, ← pow_mul, ← pow_mul]
    ring_nf
  let H : K[X] := X ^ d₁ + X ^ d₂
  have hH_monic : H.Monic :=
    (monic_X_pow d₁).add_of_left
      (by rw [degree_X_pow, degree_X_pow]; exact WithBot.coe_lt_coe.mpr hd₂_lt)
  have hH_deg : H.natDegree = d₁ :=
    (natDegree_add_eq_left_of_natDegree_lt (p := (X ^ d₁ : K[X])) (q := (X ^ d₂ : K[X]))
      (by rw [natDegree_X_pow, natDegree_X_pow]; exact hd₂_lt)).trans (natDegree_X_pow d₁)
  let U : K[X] := C (-1 : K) + X ^ 1 * H ^ p
  have hU_deg : U.natDegree = q ^ (2 * r) + 1 := by
    have hXH_deg : (X ^ 1 * H ^ p : K[X]).natDegree = q ^ (2 * r) + 1 := by
      rw [natDegree_mul (pow_ne_zero 1 X_ne_zero) (hH_monic.pow p).ne_zero, natDegree_X_pow,
        hH_monic.natDegree_pow, hH_deg, hpd₁, add_comm]
    have hC_lt : (C (-1 : K) : K[X]).natDegree < (X ^ 1 * H ^ p : K[X]).natDegree := by
      rw [natDegree_C, hXH_deg]
      omega
    rw [show U = X ^ 1 * H ^ p + C (-1 : K) from add_comm _ _,
      natDegree_add_eq_left_of_natDegree_lt hC_lt, hXH_deg]
  let L := U.SplittingField
  have instCharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hU_splits : U.Splits := by
    refine Polynomial.splits_of_splits_map (algebraMap K L) (Polynomial.SplittingField.splits U)
      fun β hβ ↦ ?_
    have hHp : H ^ p = X ^ (q ^ (2 * r)) + X ^ (q ^ (2 * r) - q ^ r) := by
      have instCharPoly : CharP K[X] p := Polynomial.charP
      dsimp only [H]
      rw [add_pow_char (R := K[X]) (p := p), ← pow_mul, ← pow_mul, mul_comm d₁ p, hpd₁,
        mul_comm d₂ p, hpd₂]
    have hU_eq : U = X ^ (q ^ (2 * r) + 1) + X ^ (q ^ (2 * r) - q ^ r + 1) - 1 := by
      simp only [U, pow_one, hHp, map_neg, map_one]
      ring
    have hβ' : eval β (Polynomial.map (algebraMap K L)
        (X ^ (q ^ (2 * r) + 1) + X ^ (q ^ (2 * r) - q ^ r + 1) - 1)) = 0 := hU_eq ▸ hβ
    rw [eval_map, eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X_pow, eval₂_one,
      sub_eq_zero] at hβ'
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega), zero_pow (by omega), add_zero] at hβ'
      exact zero_ne_one hβ'
    set Q := q ^ r
    have hQ2 : 2 ≤ Q := by
      dsimp only [Q]
      exact le_trans hp1 (Nat.le_self_pow her_pos.ne' p |>.trans_eq (by rw [hF_card, ← pow_mul]))
    have hQ_sq : q ^ (2 * r) = Q ^ 2 := by dsimp only [Q]; rw [← pow_mul, mul_comm 2 r]
    rw [hQ_sq] at hβ'
    let y : ℕ → L := fun i ↦ (β⁻¹) ^ (Q ^ i)
    have hy_ne : ∀ i, y i ≠ 0 := fun i ↦ pow_ne_zero _ (inv_ne_zero hβ0)
    have hy_step : ∀ i, y (i + 1) = (y i) ^ Q := fun i ↦ by
      dsimp only [y]
      rw [pow_succ, pow_mul]
    have hrec0 : 1 + y 1 = y 0 * y 2 := by
      dsimp only [y]
      rw [pow_zero, pow_one, pow_one]
      have hpow_sub : β ^ (Q ^ 2 + 1) * (β⁻¹) ^ Q = β ^ (Q ^ 2 - Q + 1) := by
        have hle : Q ≤ Q ^ 2 := Nat.le_self_pow (by omega) Q
        have hexp : Q ^ 2 + 1 = (Q ^ 2 - Q + 1) + Q := by omega
        rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ0, one_pow, mul_one]
      have hpow_ne : β ^ (Q ^ 2 + 1) ≠ 0 := pow_ne_zero _ hβ0
      apply mul_left_cancel₀ hpow_ne
      calc
        β ^ (Q ^ 2 + 1) * (1 + β⁻¹ ^ Q)
            = β ^ (Q ^ 2 + 1) + β ^ (Q ^ 2 + 1) * (β⁻¹) ^ Q := by ring
        _ = β ^ (Q ^ 2 + 1) + β ^ (Q ^ 2 - Q + 1) := by rw [hpow_sub]
        _ = 1 := hβ'
        _ = (β * β⁻¹) * (β * β⁻¹) ^ (Q ^ 2) := by
          rw [mul_inv_cancel₀ hβ0, one_pow, mul_one]
        _ = β ^ (Q ^ 2 + 1) * (β⁻¹ * (β⁻¹) ^ (Q ^ 2)) := by ring
    have hrec : ∀ i, 1 + y (i + 1) = y i * y (i + 2) := fun i ↦ by
      induction i with
      | zero => exact hrec0
      | succ i ih =>
        have hQ_pow : Q = p ^ (e * r) := by dsimp only [Q]; rw [hF_card, ← pow_mul]
        calc
          1 + y (i + 2) = (1 : L) ^ Q + (y (i + 1)) ^ Q := by rw [one_pow, hy_step (i + 1)]
          _ = (1 + y (i + 1)) ^ Q := by
            rw [hQ_pow, add_pow_char_pow (R := L) (p := p)]
          _ = (y i * y (i + 2)) ^ Q := by rw [ih]
          _ = (y i) ^ Q * (y (i + 2)) ^ Q := mul_pow _ _ _
          _ = y (i + 1) * y (i + 3) := by rw [← hy_step i, ← hy_step (i + 2)]
    have hy5 : y 5 = y 0 :=
      five_period_recurrence hy_ne (hrec 0) (hrec 1) (hrec 2) (hrec 3)
    have hβ_Q5 : β ^ (Q ^ 5) = β := by
      have hinv : (β ^ (Q ^ 5))⁻¹ = β⁻¹ := by
        simpa only [y, pow_zero, pow_one, inv_pow] using hy5
      exact inv_injective hinv
    have hK_card : Fintype.card K = q ^ m := by
      rw [Module.card_eq_pow_finrank (K := F) (V := K), hm]
    obtain ⟨c, rfl⟩ := h5r
    have hc_pos : 0 < c := Nat.pos_of_mul_pos_left (hm ▸ Module.finrank_pos (R := F) (M := K))
    have hK_pow : (Q ^ 5) ^ c = Fintype.card K := by
      rw [hK_card]
      dsimp only [Q]
      rw [← pow_mul, ← pow_mul]
      ring_nf
    exact mem_range_algebraMap_of_pow_card_eq
      (hK_pow ▸ pow_pow_eq_self hc_pos hβ_Q5)
  have hspec := isGoodZeroSet_specialPoly (F := F) (K := K) (p := p) (β := (-1 : K))
    (neg_ne_zero.mpr one_ne_zero) one_pos (Fact.out : Nat.Prime p).not_dvd_one hH_monic hU_splits
  set A := insert 0 (C (-1 : K) + X ^ 1 * H ^ p : K[X]).roots.toFinset
  have hA_card : A.card = (q ^ (2 * r) + 1) + 1 := hspec.2.trans (congrArg (· + 1) hU_deg)
  have hδ2 : 2 ≤ q ^ (2 * r) + 1 := by
    have hpos : 1 ≤ q ^ (2 * r) := Nat.one_le_pow _ q Fintype.card_pos
    omega
  have hδn : q ^ (2 * r) + 1 ≤ Fintype.card K - 1 := by
    have hle : A.card ≤ Fintype.card K := A.card_le_univ
    rw [hA_card] at hle
    omega
  exact (hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet hα hδ2 hδn).mpr
    ⟨A, hspec.1, hA_card⟩

/-- **Minimum distance `q ^ (3 * r) + 1` for `8 * r ∣ m`**: for any finite field `F`
with `q = Fintype.card F`, any finite extension `K / F` of degree `m`, and any positive integer
`r` with `8 * r ∣ m`, the primitive narrow-sense BCH code `bchCode F α (q ^ (3 * r) + 1)` has
minimum Hamming distance `q ^ (3 * r) + 1`. -/
theorem hammingMinDist_bchCode_eq_pow_three_mul_add_one
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {m r : ℕ} (hm : Module.finrank F K = m) (hr_pos : 0 < r) (h8r : 8 * r ∣ m)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (bchCode F α (Fintype.card F ^ (3 * r) + 1) :
      Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = Fintype.card F ^ (3 * r) + 1 := by
  classical
  obtain ⟨p, _, _, _, he_pos, hF_card⟩ := exists_char_finrank_eq F K
  have instCharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  set e := Module.finrank (ZMod p) F
  set q := Fintype.card F
  have her_pos : 0 < e * r := Nat.mul_pos he_pos hr_pos
  have h2er_eq : 2 * e * r = 2 * (e * r) := mul_assoc 2 e r
  have h3er_eq : 3 * e * r = 3 * (e * r) := mul_assoc 3 e r
  have her_lt_2 : e * r < 2 * e * r := by
    rw [h2er_eq]
    exact lt_mul_of_one_lt_left her_pos (by decide)
  have h2er_lt_3 : 2 * e * r < 3 * e * r := by
    rw [h2er_eq, h3er_eq]
    exact Nat.mul_lt_mul_of_pos_right (by decide) her_pos
  set d₁ := p ^ (3 * e * r - 1)
  set d₂ := p ^ (3 * e * r - 1) - p ^ (e * r - 1)
  set d₃ := p ^ (3 * e * r - 1) - p ^ (2 * e * r - 1)
  have hd₃_lt : d₃ < d₁ := by
    have hp_2er : 1 ≤ p ^ (2 * e * r - 1) := Nat.one_le_pow _ p hp_pos
    have hp_3er : p ^ (2 * e * r - 1) < p ^ (3 * e * r - 1) :=
      Nat.pow_lt_pow_right hp1 (by omega)
    omega
  have hd₂_lt : d₂ < d₁ := by
    have hp_er : 1 ≤ p ^ (e * r - 1) := Nat.one_le_pow _ p hp_pos
    have hp_3er : p ^ (e * r - 1) < p ^ (3 * e * r - 1) :=
      Nat.pow_lt_pow_right hp1 (by omega)
    omega
  have hpd₁ : p * d₁ = q ^ (3 * r) := by
    dsimp only [d₁]
    rw [← pow_succ', Nat.sub_add_cancel (by omega), hF_card, ← pow_mul]
    ring_nf
  have hpd₂ : p * d₂ = q ^ (3 * r) - q ^ r := by
    have hle : p ^ (e * r - 1) ≤ p ^ (3 * e * r - 1) :=
      Nat.pow_le_pow_right hp_pos (by omega)
    dsimp only [d₂]
    rw [Nat.mul_sub_left_distrib, ← pow_succ', Nat.sub_add_cancel (by omega), ← pow_succ',
      Nat.sub_add_cancel (by omega), hF_card, ← pow_mul, ← pow_mul]
    ring_nf
  have hpd₃ : p * d₃ = q ^ (3 * r) - q ^ (2 * r) := by
    have hle : p ^ (2 * e * r - 1) ≤ p ^ (3 * e * r - 1) :=
      Nat.pow_le_pow_right hp_pos (by omega)
    dsimp only [d₃]
    rw [Nat.mul_sub_left_distrib, ← pow_succ', Nat.sub_add_cancel (by omega), ← pow_succ',
      Nat.sub_add_cancel (by omega), hF_card, ← pow_mul, ← pow_mul]
    ring_nf
  let H : K[X] := (X ^ d₁ + X ^ d₂) + X ^ d₃
  have hH12_monic : (X ^ d₁ + X ^ d₂ : K[X]).Monic :=
    (monic_X_pow d₁).add_of_left
      (by rw [degree_X_pow, degree_X_pow]; exact WithBot.coe_lt_coe.mpr hd₂_lt)
  have hH12_deg : (X ^ d₁ + X ^ d₂ : K[X]).natDegree = d₁ :=
    (natDegree_add_eq_left_of_natDegree_lt (p := (X ^ d₁ : K[X])) (q := (X ^ d₂ : K[X]))
      (by rw [natDegree_X_pow, natDegree_X_pow]; exact hd₂_lt)).trans (natDegree_X_pow d₁)
  have hH_monic : H.Monic :=
    hH12_monic.add_of_left
      (by rw [degree_eq_natDegree hH12_monic.ne_zero, hH12_deg, degree_X_pow]
          exact WithBot.coe_lt_coe.mpr hd₃_lt)
  have hH_deg : H.natDegree = d₁ := by
    rw [show H = (X ^ d₁ + X ^ d₂) + X ^ d₃ from rfl,
      natDegree_add_eq_left_of_natDegree_lt (by rw [hH12_deg, natDegree_X_pow]; exact hd₃_lt),
      hH12_deg]
  let U : K[X] := C (-1 : K) + X ^ 1 * H ^ p
  have hU_deg : U.natDegree = q ^ (3 * r) + 1 := by
    have hXH_deg : (X ^ 1 * H ^ p : K[X]).natDegree = q ^ (3 * r) + 1 := by
      rw [natDegree_mul (pow_ne_zero 1 X_ne_zero) (hH_monic.pow p).ne_zero, natDegree_X_pow,
        hH_monic.natDegree_pow, hH_deg, hpd₁, add_comm]
    have hC_lt : (C (-1 : K) : K[X]).natDegree < (X ^ 1 * H ^ p : K[X]).natDegree := by
      rw [natDegree_C, hXH_deg]
      omega
    rw [show U = X ^ 1 * H ^ p + C (-1 : K) from add_comm _ _,
      natDegree_add_eq_left_of_natDegree_lt hC_lt, hXH_deg]
  let L := U.SplittingField
  have instCharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hU_splits : U.Splits := by
    refine Polynomial.splits_of_splits_map (algebraMap K L) (Polynomial.SplittingField.splits U)
      fun β hβ ↦ ?_
    have hHp : H ^ p =
        X ^ (q ^ (3 * r)) + X ^ (q ^ (3 * r) - q ^ r) + X ^ (q ^ (3 * r) - q ^ (2 * r)) := by
      have instCharPoly : CharP K[X] p := Polynomial.charP
      dsimp only [H]
      rw [add_pow_char (R := K[X]) (p := p), add_pow_char (R := K[X]) (p := p),
        ← pow_mul, ← pow_mul, ← pow_mul, mul_comm d₁ p, hpd₁, mul_comm d₂ p, hpd₂,
        mul_comm d₃ p, hpd₃]
    have hU_eq : U = X ^ (q ^ (3 * r) + 1) + X ^ (q ^ (3 * r) - q ^ r + 1) +
        X ^ (q ^ (3 * r) - q ^ (2 * r) + 1) - 1 := by
      simp only [U, pow_one, hHp, map_neg, map_one]
      ring
    have hβ' : eval β (Polynomial.map (algebraMap K L)
        (X ^ (q ^ (3 * r) + 1) + X ^ (q ^ (3 * r) - q ^ r + 1) +
          X ^ (q ^ (3 * r) - q ^ (2 * r) + 1) - 1)) = 0 := hU_eq ▸ hβ
    rw [eval_map, eval₂_sub, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X_pow, eval₂_X_pow,
      eval₂_one, sub_eq_zero] at hβ'
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega), zero_pow (by omega), zero_pow (by omega), add_zero, add_zero] at hβ'
      exact zero_ne_one hβ'
    set Q := q ^ r
    have hQ2 : 2 ≤ Q := by
      dsimp only [Q]
      exact le_trans hp1 (Nat.le_self_pow her_pos.ne' p |>.trans_eq (by rw [hF_card, ← pow_mul]))
    have hQ2_eq : q ^ (2 * r) = Q ^ 2 := by dsimp only [Q]; rw [← pow_mul, mul_comm 2 r]
    have hQ3_eq : q ^ (3 * r) = Q ^ 3 := by dsimp only [Q]; rw [← pow_mul, mul_comm 3 r]
    rw [hQ3_eq, hQ2_eq] at hβ'
    let y : ℕ → L := fun i ↦ (β⁻¹) ^ (Q ^ i)
    have hy_ne : ∀ i, y i ≠ 0 := fun i ↦ pow_ne_zero _ (inv_ne_zero hβ0)
    have hy_step : ∀ i, y (i + 1) = (y i) ^ Q := fun i ↦ by
      dsimp only [y]
      rw [pow_succ, pow_mul]
    have hrec0 : 1 + y 1 + y 2 = y 0 * y 3 := by
      dsimp only [y]
      rw [pow_zero, pow_one, pow_one]
      have hpow_sub1 : β ^ (Q ^ 3 + 1) * (β⁻¹) ^ Q = β ^ (Q ^ 3 - Q + 1) := by
        have hle : Q ≤ Q ^ 3 := Nat.le_self_pow (by omega) Q
        have hexp : Q ^ 3 + 1 = (Q ^ 3 - Q + 1) + Q := by omega
        rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ0, one_pow, mul_one]
      have hpow_sub2 : β ^ (Q ^ 3 + 1) * (β⁻¹) ^ (Q ^ 2) = β ^ (Q ^ 3 - Q ^ 2 + 1) := by
        have hle : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have hexp : Q ^ 3 + 1 = (Q ^ 3 - Q ^ 2 + 1) + Q ^ 2 := by omega
        rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ0, one_pow, mul_one]
      have hpow_ne : β ^ (Q ^ 3 + 1) ≠ 0 := pow_ne_zero _ hβ0
      apply mul_left_cancel₀ hpow_ne
      calc
        β ^ (Q ^ 3 + 1) * (1 + β⁻¹ ^ Q + β⁻¹ ^ Q ^ 2)
            = β ^ (Q ^ 3 + 1) + β ^ (Q ^ 3 + 1) * (β⁻¹) ^ Q +
                β ^ (Q ^ 3 + 1) * (β⁻¹) ^ (Q ^ 2) := by ring
        _ = β ^ (Q ^ 3 + 1) + β ^ (Q ^ 3 - Q + 1) + β ^ (Q ^ 3 - Q ^ 2 + 1) := by
              rw [hpow_sub1, hpow_sub2]
        _ = 1 := hβ'
        _ = (β * β⁻¹) * (β * β⁻¹) ^ (Q ^ 3) := by
          rw [mul_inv_cancel₀ hβ0, one_pow, mul_one]
        _ = β ^ (Q ^ 3 + 1) * (β⁻¹ * (β⁻¹) ^ (Q ^ 3)) := by ring
    have hrec : ∀ i, 1 + y (i + 1) + y (i + 2) = y i * y (i + 3) := fun i ↦ by
      induction i with
      | zero => exact hrec0
      | succ i ih =>
        have hQ_pow : Q = p ^ (e * r) := by dsimp only [Q]; rw [hF_card, ← pow_mul]
        calc
          1 + y (i + 2) + y (i + 3)
              = ((1 : L) ^ Q + (y (i + 1)) ^ Q) + (y (i + 2)) ^ Q := by
                rw [one_pow, hy_step (i + 1), ← hy_step (i + 1), hy_step (i + 2)]
          _ = (1 + y (i + 1)) ^ Q + (y (i + 2)) ^ Q := by
            rw [hQ_pow, add_pow_char_pow (R := L) (p := p)]
          _ = (1 + y (i + 1) + y (i + 2)) ^ Q := by
            rw [hQ_pow, ← add_pow_char_pow (R := L) (p := p)]
          _ = (y i * y (i + 3)) ^ Q := by rw [ih]
          _ = (y i) ^ Q * (y (i + 3)) ^ Q := mul_pow _ _ _
          _ = y (i + 1) * y (i + 4) := by rw [← hy_step i, ← hy_step (i + 3)]
    have hy8 : y 8 = y 0 :=
      eight_period_recurrence hy_ne (hrec 0) (hrec 1) (hrec 2) (hrec 3) (hrec 4) (hrec 5)
    have hβ_Q8 : β ^ (Q ^ 8) = β := by
      have hinv : (β ^ (Q ^ 8))⁻¹ = β⁻¹ := by
        simpa only [y, pow_zero, pow_one, inv_pow] using hy8
      exact inv_injective hinv
    have hK_card : Fintype.card K = q ^ m := by
      rw [Module.card_eq_pow_finrank (K := F) (V := K), hm]
    obtain ⟨c, rfl⟩ := h8r
    have hc_pos : 0 < c := Nat.pos_of_mul_pos_left (hm ▸ Module.finrank_pos (R := F) (M := K))
    have hK_pow : (Q ^ 8) ^ c = Fintype.card K := by
      rw [hK_card]
      dsimp only [Q]
      rw [← pow_mul, ← pow_mul]
      ring_nf
    exact mem_range_algebraMap_of_pow_card_eq
      (hK_pow ▸ pow_pow_eq_self hc_pos hβ_Q8)
  have hspec := isGoodZeroSet_specialPoly (F := F) (K := K) (p := p) (β := (-1 : K))
    (neg_ne_zero.mpr one_ne_zero) one_pos (Fact.out : Nat.Prime p).not_dvd_one hH_monic hU_splits
  set A := insert 0 (C (-1 : K) + X ^ 1 * H ^ p : K[X]).roots.toFinset
  have hA_card : A.card = (q ^ (3 * r) + 1) + 1 := hspec.2.trans (congrArg (· + 1) hU_deg)
  have hδ2 : 2 ≤ q ^ (3 * r) + 1 := by
    have hpos : 1 ≤ q ^ (3 * r) := Nat.one_le_pow _ q Fintype.card_pos
    omega
  have hδn : q ^ (3 * r) + 1 ≤ Fintype.card K - 1 := by
    have hle : A.card ≤ Fintype.card K := A.card_le_univ
    rw [hA_card] at hle
    omega
  exact (hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet hα hδ2 hδn).mpr
    ⟨A, hspec.1, hA_card⟩

/-- **Sporadic BCH minimum distances `q ^ (2 * r) + 1` and `q ^ (3 * r) + 1`**: for any finite
field `F` of cardinality `q`, finite extension `K / F` of degree `m`, and positive integer `r`:
1. if `5 * r ∣ m`, then `d(C_{(q, m, q^{2r} + 1)}) = q^{2r} + 1`;
2. if `8 * r ∣ m`, then `d(C_{(q, m, q^{3r} + 1)}) = q^{3r} + 1`. -/
theorem hammingMinDist_bchCode_eq_pow_two_and_three_mul_add_one
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {m r : ℕ} (hm : Module.finrank F K = m) (hr_pos : 0 < r)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    (5 * r ∣ m →
      (bchCode F α (Fintype.card F ^ (2 * r) + 1) :
        Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = Fintype.card F ^ (2 * r) + 1) ∧
    (8 * r ∣ m →
      (bchCode F α (Fintype.card F ^ (3 * r) + 1) :
        Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = Fintype.card F ^ (3 * r) + 1) :=
  ⟨fun h5r ↦ hammingMinDist_bchCode_eq_pow_two_mul_add_one hm hr_pos h5r hα,
   fun h8r ↦ hammingMinDist_bchCode_eq_pow_three_mul_add_one hm hr_pos h8r hα⟩

end SporadicFamilies

section Witnesses

/-- Concrete binary primitive narrow-sense BCH code of length `31` (`GaloisField 2 5`, `m = 5`,
`r = 1`) attaining designed minimum distance `2 ^ 2 + 1 = 5`, together with a `ZMod 2`-good
zero-set of cardinality `6`. -/
theorem exists_binary_bch_thirtyOne_five :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (α : K) (A : Finset K), Fintype.card K = 32 ∧ IsPrimitiveRoot α 31 ∧
      IsGoodZeroSet (ZMod 2) A ∧ A.card = 6 ∧
      (bchCode (ZMod 2) α 5 : Set (Fin (Fintype.card K - 1) → ZMod 2)).hammingMinDist = 5 := by
  let instFin := Fintype.ofFinite (GaloisField 2 5)
  set K := GaloisField 2 5
  have h5 : (5 : ℕ) ≠ 0 := by decide
  have hK_card : Fintype.card K = 32 :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 2 5 h5)
  have hm : Module.finrank (ZMod 2) K = 5 := by dsimp only [K]; exact GaloisField.finrank 2 h5
  obtain ⟨α, hα⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K)
    (by rw [Nat.card_eq_fintype_card])
  have hα31 : IsPrimitiveRoot α 31 := by rwa [hK_card] at hα
  have hdist := (hammingMinDist_bchCode_eq_pow_two_and_three_mul_add_one
    (F := ZMod 2) (K := K) hm (r := 1) (by decide) hα).1 (by decide)
  rw [ZMod.card] at hdist
  change (bchCode (ZMod 2) α 5 : Set (Fin (Fintype.card K - 1) → ZMod 2)).hammingMinDist = 5
    at hdist
  obtain ⟨A, hA_good, hA_card⟩ :=
    (hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet hα (by decide) (by omega)).mp hdist
  exact ⟨K, inferInstance, inferInstance, inferInstance, α, A, hK_card, hα31, hA_good, hA_card,
    hdist⟩

/-- Concrete binary primitive narrow-sense BCH code of length `255` (`GaloisField 2 8`, `m = 8`,
`r = 1`) attaining designed minimum distance `2 ^ 3 + 1 = 9`. -/
theorem exists_binary_bch_twoFiftyFive_nine :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (α : K), Fintype.card K = 256 ∧ IsPrimitiveRoot α 255 ∧
      (bchCode (ZMod 2) α 9 : Set (Fin (Fintype.card K - 1) → ZMod 2)).hammingMinDist = 9 := by
  let instFin := Fintype.ofFinite (GaloisField 2 8)
  set K := GaloisField 2 8
  have h8 : (8 : ℕ) ≠ 0 := by decide
  have hK_card : Fintype.card K = 256 :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 2 8 h8)
  have hm : Module.finrank (ZMod 2) K = 8 := by dsimp only [K]; exact GaloisField.finrank 2 h8
  obtain ⟨α, hα⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K)
    (by rw [Nat.card_eq_fintype_card])
  have hα255 : IsPrimitiveRoot α 255 := by rwa [hK_card] at hα
  have hdist := (hammingMinDist_bchCode_eq_pow_two_and_three_mul_add_one
    (F := ZMod 2) (K := K) hm (r := 1) (by decide) hα).2 (by decide)
  rw [ZMod.card] at hdist
  exact ⟨K, inferInstance, inferInstance, inferInstance, α, hK_card, hα255, hdist⟩

end Witnesses

end Papers.arxiv_2609_21994
