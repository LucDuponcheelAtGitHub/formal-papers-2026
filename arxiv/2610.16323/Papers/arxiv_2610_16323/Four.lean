module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.Prerequisites.NumberTheory.UnitEquation.NConjecture.Conjectures

/-!
# Disproof of Ramaekers's Conjecture for Arity Four

This module formalizes Section 6 (`\label{llmcomp}`, lines 634–682) of Jeremy Tan, *A Lean
formalisation of the disproof of Ramaekers's conjecture* (`arXiv:2610.16323v1`), establishing that
`DiophantineQuality.ramaekersTuples 4` has set quality at least `9 / 8` and hence refuting
`DiophantineQuality.RamaekersConjecture 4`:

1. **Polynomial 4-tuple and congruence modulus**: the irreducible quartic
   `Papers.arxiv_2610_16323.Four.Q` and parametric zero-sum 4-tuple
   `Papers.arxiv_2610_16323.Four.tup`, together with the composite modulus
   `Papers.arxiv_2610_16323.Four.M` certifying pairwise coprimality whenever
   `u ≡ 19 [ZMOD (M : ℤ)]` (`Papers.arxiv_2610_16323.Four.pairwiseCoprime_tup`).
2. **Coordinate ordering and subsum admissibility**: for every `19 ≤ u`, the strict inequalities
   `1 < a_3 < -a_2 < a_0` and `a_3 < -a_1 < a_0` hold, implying `DiophantineQuality.SSC (tup u)`
   (`Papers.arxiv_2610_16323.Four.ssc_tup`), `tup u ∈ ramaekersTuples 4` under
   `u ≡ 19 [ZMOD (M : ℤ)]` (`Papers.arxiv_2610_16323.Four.tup_mem_ramaekersTuples`), and
   `maxAbs (tup u) = u.natAbs ^ 9` (`Papers.arxiv_2610_16323.Four.maxAbs_tup`).
3. **Exponential evaluation sequence and quality bound**: along `evalSeq k = (35 (2 M + 1)^k + 3)/2`
   (`Papers.arxiv_2610_16323.Four.evalSeq`), `2 * evalSeq k - 3 = 35 * (2 M + 1)^k` collapses
   the radical of the third coordinate to `O(1)`, giving a degree-8 radical bound on
   `∏ i, tup (evalSeq k) i` and yielding `(9 / 8 : ENNReal) ≤ quality (ramaekersTuples 4)`
   (`Papers.arxiv_2610_16323.quality_ramaekersTuples_four_ge`) and `¬RamaekersConjecture 4`
   (`Papers.arxiv_2610_16323.not_ramaekersConjecture_four`).

## Main declarations

* `Papers.arxiv_2610_16323.Four.Q`, `Papers.arxiv_2610_16323.Four.tup`,
  `Papers.arxiv_2610_16323.Four.sum_tup`, `Papers.arxiv_2610_16323.Four.M`: the quartic
  polynomial, zero-sum 4-tuple family, and congruence modulus.
* `Papers.arxiv_2610_16323.Four.pairwiseCoprime_tup`, `Papers.arxiv_2610_16323.Four.ssc_tup`,
  `Papers.arxiv_2610_16323.Four.tup_mem_ramaekersTuples`,
  `Papers.arxiv_2610_16323.Four.maxAbs_tup`: pairwise coprimality for `u ≡ 19 [ZMOD (M : ℤ)]`,
  subsum admissibility and coordinate magnitude for `19 ≤ u`, and membership in
  `DiophantineQuality.ramaekersTuples 4`.
* `Papers.arxiv_2610_16323.Four.evalSeq`,
  `Papers.arxiv_2610_16323.Four.two_mul_evalSeq_sub_three`,
  `Papers.arxiv_2610_16323.Four.evalSeq_modEq`,
  `Papers.arxiv_2610_16323.Four.nineteen_le_evalSeq`,
  `Papers.arxiv_2610_16323.Four.tup_evalSeq_mem_ramaekersTuples`,
  `Papers.arxiv_2610_16323.Four.radical_prod_tup_evalSeq_le`: the evaluation sequence `u_k` and
  its congruence, growth, and degree-8 product-radical bounds.
* `Papers.arxiv_2610_16323.quality_ramaekersTuples_four_ge`,
  `Papers.arxiv_2610_16323.not_ramaekersConjecture_four`: the lower bound
  `9 / 8 ≤ quality (ramaekersTuples 4)` and disproof of `RamaekersConjecture 4`.

## Source correspondence

* Section 6 (`\label{llmcomp}`, lines 638–681 of `main.tex`,
  `arXiv:2610.16323v1`):
  * Definitions of `Q`, `tup`, and zero-sum identity (lines 645–663):
    `Papers.arxiv_2610_16323.Four.Q`, `Papers.arxiv_2610_16323.Four.tup`,
    `Papers.arxiv_2610_16323.Four.sum_tup`.
  * Modulus `M` and Bezout resultant coprimality for `u ≡ 19 [ZMOD M]` (lines 665–670):
    `Papers.arxiv_2610_16323.Four.M`, `Papers.arxiv_2610_16323.Four.pairwiseCoprime_tup`.
  * Coordinate inequalities for `u ≥ 19`, subsum condition, and membership in `ramaekersTuples 4`
    (lines 672–674, 680): `Papers.arxiv_2610_16323.Four.one_lt_tup_three`,
    `Papers.arxiv_2610_16323.Four.tup_three_lt_neg_tup_two`,
    `Papers.arxiv_2610_16323.Four.neg_tup_two_lt_tup_zero`,
    `Papers.arxiv_2610_16323.Four.tup_three_lt_neg_tup_one`,
    `Papers.arxiv_2610_16323.Four.neg_tup_one_lt_tup_zero`,
    `Papers.arxiv_2610_16323.Four.ssc_tup`,
    `Papers.arxiv_2610_16323.Four.tup_mem_ramaekersTuples`,
    `Papers.arxiv_2610_16323.Four.maxAbs_tup`.
  * Evaluation sequence `u_k = (35 (2 M + 1)^k + 3) / 2`, degree-8 radical bound, and Theorem
    `quality_ramaekersTuples_four_ge` (lines 639–641, 674–681):
    `Papers.arxiv_2610_16323.Four.evalSeq`,
    `Papers.arxiv_2610_16323.Four.two_mul_evalSeq_sub_three`,
    `Papers.arxiv_2610_16323.Four.evalSeq_modEq`,
    `Papers.arxiv_2610_16323.Four.nineteen_le_evalSeq`,
    `Papers.arxiv_2610_16323.Four.radical_prod_tup_evalSeq_le`,
    `Papers.arxiv_2610_16323.quality_ramaekersTuples_four_ge`,
    `Papers.arxiv_2610_16323.not_ramaekersConjecture_four`.

## Formalization Notes

* In the displayed radical calculation on lines 676–678, the second factor is written `(8 - u_k)`
  without absolute values; since `u_k ≥ 19`, `8 - u_k < 0` and the magnitude bound from
  `radical (8 - u_k) ≤ |8 - u_k|` contributes the positive factor `u_k - 8` (formalized as
  `evalSeq k - 8` in `Papers.arxiv_2610_16323.Four.radical_prod_tup_evalSeq_le_poly`).
-/

public section

open DiophantineQuality UniqueFactorizationMonoid

namespace Papers.arxiv_2610_16323

namespace Four

/-! ### 1. Parametric Zero-Sum 4-Tuple and Congruence Modulus -/

/-- The quartic polynomial forming the fourth coordinate of
`Papers.arxiv_2610_16323.Four.tup`. -/
abbrev Q (u : ℤ) : ℤ :=
  130032 * u ^ 4 + 10728480 * u ^ 3 - 202978980 * u ^ 2 + 1238324220 * u - 2568934655

/-- Parametric family of integer 4-tuples containing an infinite subsequence in
`DiophantineQuality.ramaekersTuples 4` whose tuple qualities converge to `9 / 8`. -/
def tup (u : ℤ) : Fin 4 → ℤ
  | 0 => u ^ 9
  | 1 => (8 - u) ^ 5 * (u ^ 2 + 20 * u + 280) ^ 2
  | 2 => -105 * (2 * u - 3) ^ 6
  | 3 => Q u

/-- Definitional expansion of `Papers.arxiv_2610_16323.Four.tup`. -/
theorem tup_def (u : ℤ) :
    tup u = fun
      | 0 => u ^ 9
      | 1 => (8 - u) ^ 5 * (u ^ 2 + 20 * u + 280) ^ 2
      | 2 => -105 * (2 * u - 3) ^ 6
      | 3 => Q u := by
  rfl

@[simp, grind =]
theorem tup_zero (u : ℤ) : tup u 0 = u ^ 9 := by
  rfl

@[simp, grind =]
theorem tup_one (u : ℤ) : tup u 1 = (8 - u) ^ 5 * (u ^ 2 + 20 * u + 280) ^ 2 := by
  rfl

@[simp, grind =]
theorem tup_two (u : ℤ) : tup u 2 = -105 * (2 * u - 3) ^ 6 := by
  rfl

@[simp, grind =]
theorem tup_three (u : ℤ) : tup u 3 = Q u := by
  rfl

/-- Algebraic zero-sum identity `∑ i, tup u i = 0` for all `u : ℤ`. -/
@[simp]
theorem sum_tup (u : ℤ) : ∑ i, tup u i = 0 := by
  rw [Fin.sum_univ_four]
  simp only [tup_zero, tup_one, tup_two, tup_three]
  ring

/-- The composite modulus governing pairwise coprimality of `Papers.arxiv_2610_16323.Four.tup u`
along the residue class `u ≡ 19 [ZMOD (M : ℤ)]`. -/
def M : ℕ :=
  2 * 3 * 5 * 7 * 13 * 23 * 41 * 103 * 113 * 127 * 149 * 197 * 439 * 1249 * 395119 * 649541 *
    399635598557777987

/-- Definitional expansion of `Papers.arxiv_2610_16323.Four.M`. -/
theorem M_def :
    M = 2 * 3 * 5 * 7 * 13 * 23 * 41 * 103 * 113 * 127 * 149 * 197 * 439 * 1249 * 395119 *
      649541 * 399635598557777987 := by
  rfl

private lemma M_pos : 0 < M := by
  rw [M_def]
  norm_num

private lemma two_dvd_M : 2 ∣ M := by
  rw [M_def]
  norm_num

/-! ### 2. Bezout Resultant Criterion and Pairwise Coprimality -/

private lemma isCoprime_of_bezout_modEq {f g : ℤ → ℤ} {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)])
    (hf : u - 19 ∣ f u - f 19) (hg : u - 19 ∣ g u - g 19)
    {A B : ℤ} {c : ℤ} (hbez : A * f u + B * g u = c) (hc : c ∣ 4 * (M : ℤ))
    (h19 : (f 19).natAbs.gcd (g 19).natAbs = 1) :
    IsCoprime (f u) (g u) := by
  rw [Int.isCoprime_iff_nat_coprime, Nat.Coprime]
  by_contra hg1
  let p : ℕ := ((f u).natAbs.gcd (g u).natAbs).minFac
  have hp : p.Prime := Nat.minFac_prime hg1
  have hpf : (p : ℤ) ∣ f u :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
  have hpg : (p : ℤ) ∣ g u :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
  have hpc : (p : ℤ) ∣ c := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hpf A) (dvd_mul_of_dvd_right hpg B)
  have hp4M_int : (p : ℤ) ∣ ((4 * M : ℕ) : ℤ) := by
    simpa [Nat.cast_mul] using dvd_trans hpc hc
  have hp4M : p ∣ 2 ^ 2 * M := by
    simpa using Int.natCast_dvd_natCast.mp hp4M_int
  have hpM : p ∣ M := by
    rcases hp.dvd_mul.mp hp4M with hp4 | hpM
    · exact dvd_trans (hp.dvd_of_dvd_pow hp4) two_dvd_M
    · exact hpM
  have hp_sub : (p : ℤ) ∣ u - 19 :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpM) hu.symm.dvd
  have hpf19 : (p : ℤ) ∣ f 19 := by
    have hsub := dvd_sub hpf (dvd_trans hp_sub hf)
    rwa [sub_sub_cancel] at hsub
  have hpg19 : (p : ℤ) ∣ g 19 := by
    have hsub := dvd_sub hpg (dvd_trans hp_sub hg)
    rwa [sub_sub_cancel] at hsub
  have hp_gcd : p ∣ (f 19).natAbs.gcd (g 19).natAbs :=
    Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpf19) (Int.ofNat_dvd_left.mp hpg19)
  rw [h19] at hp_gcd
  exact hp.not_dvd_one hp_gcd

private lemma sub_nineteen_dvd_eight_sub (u : ℤ) : u - 19 ∣ (8 - u) - (8 - 19) :=
  ⟨-1, by ring⟩

private lemma sub_nineteen_dvd_quad (u : ℤ) :
    u - 19 ∣ (u ^ 2 + 20 * u + 280) - (19 ^ 2 + 20 * 19 + 280) :=
  ⟨u + 39, by ring⟩

private lemma sub_nineteen_dvd_two_mul_sub_three (u : ℤ) :
    u - 19 ∣ (2 * u - 3) - (2 * 19 - 3) :=
  ⟨2, by ring⟩

private lemma sub_nineteen_dvd_Q (u : ℤ) : u - 19 ∣ Q u - Q 19 :=
  ⟨130032 * u ^ 3 + 13199088 * u ^ 2 + 47803692 * u + 2146594368, by ring⟩

private lemma isCoprime_neg_105_of_modEq {g : ℤ → ℤ} {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)])
    (hg : u - 19 ∣ g u - g 19) (h19 : (105 : ℕ).gcd (g 19).natAbs = 1) :
    IsCoprime (-105 : ℤ) (g u) :=
  isCoprime_of_bezout_modEq (f := fun _ ↦ -105) hu ⟨0, by ring⟩ hg
    (A := -1) (B := 0) (c := 105) (by ring) (by rw [M_def]; norm_num) h19

private lemma isCoprime_u_eight_sub {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    IsCoprime u (8 - u) :=
  isCoprime_of_bezout_modEq (f := fun x ↦ x) (g := fun x ↦ 8 - x) hu dvd_rfl
    (sub_nineteen_dvd_eight_sub u) (A := 1) (B := 1) (c := 8) (by ring)
    (by rw [M_def]; norm_num) (by norm_num)

private lemma isCoprime_u_quad {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    IsCoprime u (u ^ 2 + 20 * u + 280) :=
  isCoprime_of_bezout_modEq (f := fun x ↦ x) (g := fun x ↦ x ^ 2 + 20 * x + 280) hu dvd_rfl
    (sub_nineteen_dvd_quad u) (A := -20 - u) (B := 1) (c := 280) (by ring)
    (by rw [M_def]; norm_num) (by norm_num)

private lemma isCoprime_u_two_mul_sub_three {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    IsCoprime u (2 * u - 3) :=
  isCoprime_of_bezout_modEq (f := fun x ↦ x) (g := fun x ↦ 2 * x - 3) hu dvd_rfl
    (sub_nineteen_dvd_two_mul_sub_three u) (A := 2) (B := -1) (c := 3) (by ring)
    (by rw [M_def]; norm_num) (by norm_num)

private lemma isCoprime_u_Q {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    IsCoprime u (Q u) :=
  isCoprime_of_bezout_modEq (f := fun x ↦ x) (g := Q) hu dvd_rfl (sub_nineteen_dvd_Q u)
    (A := 1238324220 - 202978980 * u + 10728480 * u ^ 2 + 130032 * u ^ 3) (B := -1)
    (c := 2568934655) (by ring) (by rw [M_def]; norm_num) (by norm_num)

private lemma isCoprime_eight_sub_two_mul_sub_three {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    IsCoprime (8 - u) (2 * u - 3) :=
  isCoprime_of_bezout_modEq (f := fun x ↦ 8 - x) (g := fun x ↦ 2 * x - 3) hu
    (sub_nineteen_dvd_eight_sub u) (sub_nineteen_dvd_two_mul_sub_three u)
    (A := 2) (B := 1) (c := 13) (by ring) (by rw [M_def]; norm_num) (by norm_num)

private lemma isCoprime_quad_two_mul_sub_three {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    IsCoprime (u ^ 2 + 20 * u + 280) (2 * u - 3) :=
  isCoprime_of_bezout_modEq (f := fun x ↦ x ^ 2 + 20 * x + 280) (g := fun x ↦ 2 * x - 3) hu
    (sub_nineteen_dvd_quad u) (sub_nineteen_dvd_two_mul_sub_three u)
    (A := 4) (B := -43 - 2 * u) (c := 1249) (by ring) (by rw [M_def]; norm_num) (by norm_num)

private lemma isCoprime_eight_sub_Q {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    IsCoprime (8 - u) (Q u) :=
  isCoprime_of_bezout_modEq (f := fun x ↦ 8 - x) (g := Q) hu
    (sub_nineteen_dvd_eight_sub u) (sub_nineteen_dvd_Q u)
    (A := 367691484 - 108829092 * u + 11768736 * u ^ 2 + 130032 * u ^ 3) (B := 1)
    (c := 372597217) (by ring) (by rw [M_def]; norm_num) (by norm_num)

private lemma isCoprime_quad_Q {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    IsCoprime (u ^ 2 + 20 * u + 280) (Q u) :=
  isCoprime_of_bezout_modEq (f := fun x ↦ x ^ 2 + 20 * x + 280) (g := Q) hu
    (sub_nineteen_dvd_quad u) (sub_nineteen_dvd_Q u)
    (A := 7388067383983043940 - 513984089089536720 * u +
      12162857834916432 * u ^ 2 + 182081828432448 * u ^ 3)
    (B := -6010576771 - 1400284764 * u) (c := 2084099646478812202205)
    (by ring) (by rw [M_def]; norm_num) (by norm_num)

private lemma isCoprime_two_mul_sub_three_Q {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    IsCoprime (2 * u - 3) (Q u) :=
  isCoprime_of_bezout_modEq (f := fun x ↦ 2 * x - 3) (g := Q) hu
    (sub_nineteen_dvd_two_mul_sub_three u) (sub_nineteen_dvd_Q u)
    (A := 479216844 - 93296844 * u + 5461764 * u ^ 2 + 65016 * u ^ 3) (B := -1)
    (c := 1131284123) (by ring) (by rw [M_def]; norm_num) (by norm_num)

/-- Whenever `u ≡ 19 [ZMOD (M : ℤ)]`, the coordinates of `tup u` are pairwise coprime. -/
theorem pairwiseCoprime_tup {u : ℤ} (hu : u ≡ 19 [ZMOD (M : ℤ)]) :
    PairwiseCoprime (tup u) := by
  have hu105 : IsCoprime u (-105 : ℤ) :=
    (isCoprime_neg_105_of_modEq (g := fun x ↦ x) hu dvd_rfl (by norm_num)).symm
  have h8105 : IsCoprime (8 - u) (-105 : ℤ) :=
    (isCoprime_neg_105_of_modEq (g := fun x ↦ 8 - x) hu
      (sub_nineteen_dvd_eight_sub u) (by norm_num)).symm
  have hq105 : IsCoprime (u ^ 2 + 20 * u + 280) (-105 : ℤ) :=
    (isCoprime_neg_105_of_modEq (g := fun x ↦ x ^ 2 + 20 * x + 280) hu
      (sub_nineteen_dvd_quad u) (by norm_num)).symm
  have h105Q : IsCoprime (-105 : ℤ) (Q u) :=
    isCoprime_neg_105_of_modEq (g := Q) hu (sub_nineteen_dvd_Q u) (by norm_num)
  have h01 : IsCoprime (tup u 0) (tup u 1) :=
    ((isCoprime_u_eight_sub hu).pow.mul_right (isCoprime_u_quad hu).pow)
  have h02 : IsCoprime (tup u 0) (tup u 2) :=
    (hu105.pow_left.mul_right (isCoprime_u_two_mul_sub_three hu).pow)
  have h03 : IsCoprime (tup u 0) (tup u 3) :=
    (isCoprime_u_Q hu).pow_left
  have h12 : IsCoprime (tup u 1) (tup u 2) :=
    ((h8105.pow_left.mul_right (isCoprime_eight_sub_two_mul_sub_three hu).pow).mul_left
      (hq105.pow_left.mul_right (isCoprime_quad_two_mul_sub_three hu).pow))
  have h13 : IsCoprime (tup u 1) (tup u 3) :=
    (isCoprime_eight_sub_Q hu).pow_left.mul_left (isCoprime_quad_Q hu).pow_left
  have h23 : IsCoprime (tup u 2) (tup u 3) :=
    h105Q.mul_left (isCoprime_two_mul_sub_three_Q hu).pow_left
  have hlt : ∀ i j : Fin 4, i < j → IsCoprime (tup u i) (tup u j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> omega
  rw [pairwiseCoprime_def]
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt i j h
  · exact (hij rfl).elim
  · exact (hlt j i h).symm

/-! ### 3. Coordinate Ordering, Subsum Condition, and Maximum Magnitude -/

/-- For `19 ≤ u`, the fourth coordinate `tup u 3 = Q u` strictly exceeds `1`. -/
theorem one_lt_tup_three {u : ℤ} (hu : 19 ≤ u) : 1 < tup u 3 := by
  set d : ℤ := u - 19
  have hd : 0 ≤ d := by omega
  have hu_eq : u = 19 + d := by omega
  have hid : tup u 3 - 1 = 38216358336 + 8711624772 * d + 690193692 * d ^ 2 +
      20610912 * d ^ 3 + 130032 * d ^ 4 := by
    rw [tup_three, hu_eq]
    ring
  have hpos : 0 < tup u 3 - 1 := by
    rw [hid]
    positivity
  omega

/-- For `19 ≤ u`, `tup u 3 < -tup u 2`. -/
theorem tup_three_lt_neg_tup_two {u : ℤ} (hu : 19 ≤ u) : tup u 3 < -tup u 2 := by
  set d : ℤ := u - 19
  have hd : 0 ≤ d := by omega
  have hu_eq : u = 19 + d := by omega
  have hid : -tup u 2 - tup u 3 = 154801532288 + 57465937728 * d + 8763743808 * d ^ 2 +
      699689088 * d ^ 3 + 30739968 * d ^ 4 + 705600 * d ^ 5 + 6720 * d ^ 6 := by
    rw [tup_two, tup_three, hu_eq]
    ring
  have hpos : 0 < -tup u 2 - tup u 3 := by
    rw [hid]
    positivity
  omega

/-- For `19 ≤ u`, `-tup u 2 < tup u 0`. -/
theorem neg_tup_two_lt_tup_zero {u : ℤ} (hu : 19 ≤ u) : -tup u 2 < tup u 0 := by
  set d : ℤ := u - 19
  have hd : 0 ≤ d := by omega
  have hu_eq : u = 19 + d := by omega
  have hid : tup u 0 + tup u 2 = 129669807154 + 86674504869 * d + 22725445104 * d ^ 2 +
      3231554004 * d ^ 3 + 281118474 * d ^ 4 + 15714846 * d ^ 5 + 569436 * d ^ 6 +
      12996 * d ^ 7 + 171 * d ^ 8 + d ^ 9 := by
    rw [tup_zero, tup_two, hu_eq]
    ring
  have hpos : 0 < tup u 0 + tup u 2 := by
    rw [hid]
    positivity
  omega

/-- For `19 ≤ u`, `tup u 3 < -tup u 1`. -/
theorem tup_three_lt_neg_tup_one {u : ℤ} (hu : 19 ≤ u) : tup u 3 < -tup u 1 := by
  have hsum := sum_tup u
  rw [Fin.sum_univ_four] at hsum
  have h := neg_tup_two_lt_tup_zero hu
  omega

/-- For `19 ≤ u`, `-tup u 1 < tup u 0`. -/
theorem neg_tup_one_lt_tup_zero {u : ℤ} (hu : 19 ≤ u) : -tup u 1 < tup u 0 := by
  have hsum := sum_tup u
  rw [Fin.sum_univ_four] at hsum
  have h := tup_three_lt_neg_tup_two hu
  omega

/-- For `19 ≤ u`, `tup u` satisfies the subsum condition `DiophantineQuality.SSC`. -/
theorem ssc_tup {u : ℤ} (hu : 19 ≤ u) : SSC (tup u) := by
  have hsum := sum_tup u
  rw [Fin.sum_univ_four] at hsum
  have h1 := one_lt_tup_three hu
  have h2 := tup_three_lt_neg_tup_two hu
  have h3 := neg_tup_two_lt_tup_zero hu
  have h4 := tup_three_lt_neg_tup_one hu
  have h5 := neg_tup_one_lt_tup_zero hu
  rw [ssc_def]
  intro b ⟨i, hi⟩ ⟨j, hj⟩
  have hj' : j ∉ b := Finset.mem_compl.mp hj
  have hmem : (0 : Fin 4) ∈ b ∨ 1 ∈ b ∨ 2 ∈ b ∨ 3 ∈ b := by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  have hnmem : (0 : Fin 4) ∉ b ∨ 1 ∉ b ∨ 2 ∉ b ∨ 3 ∉ b := by
    fin_cases j
    · exact Or.inl hj'
    · exact Or.inr (Or.inl hj')
    · exact Or.inr (Or.inr (Or.inl hj'))
    · exact Or.inr (Or.inr (Or.inr hj'))
  have hite : ∑ k ∈ b, tup u k =
      (if (0 : Fin 4) ∈ b then tup u 0 else 0) +
      (if 1 ∈ b then tup u 1 else 0) +
      (if 2 ∈ b then tup u 2 else 0) +
      (if 3 ∈ b then tup u 3 else 0) := by
    rw [← Fin.sum_univ_four fun k ↦ if k ∈ b then tup u k else 0, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [hite]
  by_cases hb0 : (0 : Fin 4) ∈ b <;>
    by_cases hb1 : (1 : Fin 4) ∈ b <;>
    by_cases hb2 : (2 : Fin 4) ∈ b <;>
    by_cases hb3 : (3 : Fin 4) ∈ b <;>
    simp only [hb0, hb1, hb2, hb3, ↓reduceIte, not_true_eq_false, or_false] at hmem hnmem ⊢ <;>
    omega

/-- Whenever `19 ≤ u` and `u ≡ 19 [ZMOD (M : ℤ)]`, `tup u` belongs to
`DiophantineQuality.ramaekersTuples 4`. -/
theorem tup_mem_ramaekersTuples {u : ℤ} (hu19 : 19 ≤ u) (hmod : u ≡ 19 [ZMOD (M : ℤ)]) :
    tup u ∈ ramaekersTuples 4 :=
  mem_ramaekersTuples_iff.mpr ⟨sum_tup u, ssc_tup hu19, pairwiseCoprime_tup hmod⟩

/-- For `19 ≤ u`, the maximum coordinate absolute value of `tup u` equals `u.natAbs ^ 9`. -/
theorem maxAbs_tup {u : ℤ} (hu : 19 ≤ u) : maxAbs (tup u) = u.natAbs ^ 9 := by
  have h1 := one_lt_tup_three hu
  have h2 := tup_three_lt_neg_tup_two hu
  have h3 := neg_tup_two_lt_tup_zero hu
  have h4 := tup_three_lt_neg_tup_one hu
  have h5 := neg_tup_one_lt_tup_zero hu
  have h0_eq : (tup u 0).natAbs = u.natAbs ^ 9 := by
    rw [tup_zero, Int.natAbs_pow]
  rw [← h0_eq]
  refine le_antisymm (maxAbs_le_iff.mpr fun i ↦ ?_) (natAbs_le_maxAbs (tup u) 0)
  fin_cases i
  · exact le_rfl
  · change (tup u 1).natAbs ≤ (tup u 0).natAbs
    omega
  · change (tup u 2).natAbs ≤ (tup u 0).natAbs
    omega
  · change (tup u 3).natAbs ≤ (tup u 0).natAbs
    omega

/-- For `19 ≤ u`, the coordinate product of `tup u` satisfies `1 < (∏ i, tup u i).natAbs`. -/
theorem one_lt_prod_natAbs_tup {u : ℤ} (hu : 19 ≤ u) : 1 < (∏ i, tup u i).natAbs := by
  have h1 := one_lt_tup_three hu
  have h2 := tup_three_lt_neg_tup_two hu
  have h3 := neg_tup_two_lt_tup_zero hu
  have h4 := tup_three_lt_neg_tup_one hu
  have h0_ge : 2 ≤ (tup u 0).natAbs := by omega
  have h1_ge : 2 ≤ (tup u 1).natAbs := by omega
  have h2_ge : 2 ≤ (tup u 2).natAbs := by omega
  have h3_ge : 2 ≤ (tup u 3).natAbs := by omega
  rw [Fin.prod_univ_four, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
  have h01 : 4 ≤ (tup u 0).natAbs * (tup u 1).natAbs := by nlinarith
  have h012 : 8 ≤ (tup u 0).natAbs * (tup u 1).natAbs * (tup u 2).natAbs := by nlinarith
  nlinarith

/-! ### 4. Exponential Evaluation Sequence and Radical Bounds -/

/-- The infinite evaluation sequence `u_k = (35 * (2 * M + 1)^k + 3) / 2`. -/
def evalSeq (k : ℕ) : ℤ :=
  (35 * (2 * (M : ℤ) + 1) ^ k + 3) / 2

/-- Definitional expansion of `Papers.arxiv_2610_16323.Four.evalSeq`. -/
theorem evalSeq_def (k : ℕ) :
    evalSeq k = (35 * (2 * (M : ℤ) + 1) ^ k + 3) / 2 := by
  rfl

private lemma exists_pow_two_mul_M_add_one (k : ℕ) :
    ∃ q : ℤ, (2 * (M : ℤ) + 1) ^ k = 1 + 2 * (M : ℤ) * q ∧ (k : ℤ) ≤ q := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq, hkq⟩ := ih
    refine ⟨q * (2 * (M : ℤ) + 1) + 1, ?_, ?_⟩
    · rw [pow_succ, hq]
      ring
    · have hM0 : (0 : ℤ) ≤ M := Nat.cast_nonneg M
      have hq0 : 0 ≤ q := (Nat.cast_nonneg k).trans hkq
      push_cast
      nlinarith

private lemma exists_evalSeq_eq (k : ℕ) :
    ∃ q : ℤ, (2 * (M : ℤ) + 1) ^ k = 1 + 2 * (M : ℤ) * q ∧ (k : ℤ) ≤ q ∧
      evalSeq k = 19 + 35 * (M : ℤ) * q := by
  obtain ⟨q, hq, hkq⟩ := exists_pow_two_mul_M_add_one k
  refine ⟨q, hq, hkq, ?_⟩
  rw [evalSeq_def, hq,
    show 35 * (1 + 2 * (M : ℤ) * q) + 3 = (19 + 35 * (M : ℤ) * q) * 2 by ring]
  exact Int.mul_ediv_cancel _ (by decide)

/-- Exact parity cancellation `2 * evalSeq k - 3 = 35 * (2 * M + 1)^k` for every `k : ℕ`. -/
theorem two_mul_evalSeq_sub_three (k : ℕ) :
    2 * evalSeq k - 3 = 35 * (2 * (M : ℤ) + 1) ^ k := by
  obtain ⟨q, hq, -, heval⟩ := exists_evalSeq_eq k
  rw [heval, hq]
  ring

/-- Every evaluation point `evalSeq k` satisfies `evalSeq k ≡ 19 [ZMOD (M : ℤ)]`. -/
theorem evalSeq_modEq (k : ℕ) : evalSeq k ≡ 19 [ZMOD (M : ℤ)] := by
  obtain ⟨q, -, -, heval⟩ := exists_evalSeq_eq k
  exact Int.modEq_iff_dvd.mpr ⟨-35 * q, by rw [heval]; ring⟩

/-- Every evaluation point `evalSeq k` satisfies `19 ≤ evalSeq k`. -/
theorem nineteen_le_evalSeq (k : ℕ) : 19 ≤ evalSeq k := by
  obtain ⟨q, -, hkq, heval⟩ := exists_evalSeq_eq k
  have hM0 : (0 : ℤ) ≤ M := Nat.cast_nonneg M
  have hq0 : 0 ≤ q := (Nat.cast_nonneg k).trans hkq
  rw [heval]
  nlinarith

/-- Every evaluated 4-tuple `tup (evalSeq k)` belongs to
`DiophantineQuality.ramaekersTuples 4`. -/
theorem tup_evalSeq_mem_ramaekersTuples (k : ℕ) :
    tup (evalSeq k) ∈ ramaekersTuples 4 :=
  tup_mem_ramaekersTuples (nineteen_le_evalSeq k) (evalSeq_modEq k)

/-- The sequence `(evalSeq k : ℝ)` tends to `+∞` as `k → ∞`. -/
theorem tendsto_evalSeq :
    Filter.Tendsto (fun k : ℕ ↦ (evalSeq k : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  obtain ⟨q, -, hkq, heval⟩ := exists_evalSeq_eq k
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast M_pos
  have hq0 : 0 ≤ q := (Nat.cast_nonneg k).trans hkq
  have hle : (k : ℤ) ≤ evalSeq k := by
    rw [heval]
    nlinarith
  exact_mod_cast hle

private lemma radical_tup_evalSeq_two_le (k : ℕ) :
    radical (tup (evalSeq k) 2) ≤ 105 * 35 * radical (2 * (M : ℤ) + 1) := by
  rw [tup_two]
  have h1 : radical (-105 * (2 * evalSeq k - 3) ^ 6) ≤
      radical (-105 : ℤ) * radical ((2 * evalSeq k - 3) ^ 6) :=
    Int.radical_mul_le _ _
  have h105 : radical (-105 : ℤ) ≤ 105 := Int.radical_le_natAbs (by decide)
  have hpow6 : radical ((2 * evalSeq k - 3) ^ 6) = radical (35 * (2 * (M : ℤ) + 1) ^ k) := by
    rw [Int.radical_pow_eq _ (by decide), two_mul_evalSeq_sub_three]
  have h35 : radical (35 * (2 * (M : ℤ) + 1) ^ k) ≤ 35 * radical (2 * (M : ℤ) + 1) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [pow_zero, mul_one]
      have hr35 : radical (35 : ℤ) ≤ 35 := Int.radical_le_natAbs (by decide)
      have hrM : 1 ≤ radical (2 * (M : ℤ) + 1) := Int.radical_pos _
      nlinarith
    · calc radical (35 * (2 * (M : ℤ) + 1) ^ k)
          ≤ radical (35 : ℤ) * radical ((2 * (M : ℤ) + 1) ^ k) := Int.radical_mul_le _ _
        _ = radical (35 : ℤ) * radical (2 * (M : ℤ) + 1) := by rw [Int.radical_pow_eq _ hk]
        _ ≤ 35 * radical (2 * (M : ℤ) + 1) := by
            have hr35 : radical (35 : ℤ) ≤ 35 := Int.radical_le_natAbs (by decide)
            have hrM : 0 ≤ radical (2 * (M : ℤ) + 1) := (Int.radical_pos _).le
            nlinarith
  calc radical (-105 * (2 * evalSeq k - 3) ^ 6)
      ≤ radical (-105 : ℤ) * radical ((2 * evalSeq k - 3) ^ 6) := h1
    _ = radical (-105 : ℤ) * radical (35 * (2 * (M : ℤ) + 1) ^ k) := by rw [hpow6]
    _ ≤ 105 * (35 * radical (2 * (M : ℤ) + 1)) :=
        mul_le_mul h105 h35 (Int.radical_pos _).le (by decide)
    _ = 105 * 35 * radical (2 * (M : ℤ) + 1) := by ring

/-- Factored polynomial upper bound on the coordinate-product radical at `evalSeq k`. -/
theorem radical_prod_tup_evalSeq_le_poly (k : ℕ) :
    radical (∏ i, tup (evalSeq k) i) ≤
      105 * 35 * radical (2 * (M : ℤ) + 1) * evalSeq k * (evalSeq k - 8) *
        (evalSeq k ^ 2 + 20 * evalSeq k + 280) * Q (evalSeq k) := by
  set u : ℤ := evalSeq k
  have hu : 19 ≤ u := nineteen_le_evalSeq k
  have hQ1 : 1 < Q u := by
    simpa only [tup_three] using one_lt_tup_three hu
  have hquad_pos : 0 < u ^ 2 + 20 * u + 280 := by nlinarith
  have hr0 : radical (tup u 0) ≤ u := by
    rw [tup_zero, Int.radical_pow_eq u (by decide)]
    have hle := Int.radical_le_natAbs (show u ≠ 0 by omega)
    omega
  have hr1 : radical (tup u 1) ≤ (u - 8) * (u ^ 2 + 20 * u + 280) := by
    rw [tup_one]
    have hm := Int.radical_mul_le ((8 - u) ^ 5) ((u ^ 2 + 20 * u + 280) ^ 2)
    rw [Int.radical_pow_eq _ (by decide), Int.radical_pow_eq _ (by decide)] at hm
    have h8 : radical (8 - u) ≤ u - 8 := by
      have hle := Int.radical_le_natAbs (show 8 - u ≠ 0 by omega)
      omega
    have hq : radical (u ^ 2 + 20 * u + 280) ≤ u ^ 2 + 20 * u + 280 := by
      have hle := Int.radical_le_natAbs hquad_pos.ne'
      omega
    exact hm.trans (mul_le_mul h8 hq (Int.radical_pos _).le (by omega))
  have hr2 : radical (tup u 2) ≤ 105 * 35 * radical (2 * (M : ℤ) + 1) :=
    radical_tup_evalSeq_two_le k
  have hr3 : radical (tup u 3) ≤ Q u := by
    rw [tup_three]
    have hle := Int.radical_le_natAbs (show Q u ≠ 0 by omega)
    omega
  have hpos0 : 0 ≤ radical (tup u 0) := (Int.radical_pos _).le
  have hpos1 : 0 ≤ radical (tup u 1) := (Int.radical_pos _).le
  have hpos2 : 0 ≤ radical (tup u 2) := (Int.radical_pos _).le
  have hpos3 : 0 ≤ radical (tup u 3) := (Int.radical_pos _).le
  have h01 : radical (tup u 0) * radical (tup u 1) ≤
      u * ((u - 8) * (u ^ 2 + 20 * u + 280)) :=
    mul_le_mul hr0 hr1 hpos1 (by omega)
  have h012 : radical (tup u 0) * radical (tup u 1) * radical (tup u 2) ≤
      u * ((u - 8) * (u ^ 2 + 20 * u + 280)) * (105 * 35 * radical (2 * (M : ℤ) + 1)) :=
    mul_le_mul h01 hr2 hpos2 (mul_nonneg (by omega) (mul_nonneg (by omega) hquad_pos.le))
  have h0123 : radical (tup u 0) * radical (tup u 1) * radical (tup u 2) * radical (tup u 3) ≤
      (u * ((u - 8) * (u ^ 2 + 20 * u + 280)) * (105 * 35 * radical (2 * (M : ℤ) + 1))) * Q u :=
    mul_le_mul h012 hr3 hpos3
      (mul_nonneg (mul_nonneg (by omega) (mul_nonneg (by omega) hquad_pos.le))
        (mul_nonneg (by decide) (Int.radical_pos _).le))
  calc radical (∏ i, tup u i)
      ≤ ∏ i, radical (tup u i) := Int.radical_prod_le Finset.univ (tup u)
    _ = radical (tup u 0) * radical (tup u 1) * radical (tup u 2) * radical (tup u 3) :=
        Fin.prod_univ_four _
    _ ≤ (u * ((u - 8) * (u ^ 2 + 20 * u + 280)) *
          (105 * 35 * radical (2 * (M : ℤ) + 1))) * Q u := h0123
    _ = 105 * 35 * radical (2 * (M : ℤ) + 1) * u * (u - 8) *
          (u ^ 2 + 20 * u + 280) * Q u := by ring

/-- Homogeneous degree-8 upper bound on the coordinate-product radical at `evalSeq k`. -/
theorem radical_prod_tup_evalSeq_le (k : ℕ) :
    radical (∏ i, tup (evalSeq k) i) ≤
      (105 * 35 * 301 * 1249182732 * radical (2 * (M : ℤ) + 1)) * evalSeq k ^ 8 := by
  set u : ℤ := evalSeq k
  have hu : 19 ≤ u := nineteen_le_evalSeq k
  have hu1 : 1 ≤ u := by omega
  have hQ_pos : 0 ≤ Q u := by
    have h : 1 < Q u := by simpa only [tup_three] using one_lt_tup_three hu
    omega
  have hu_sq : u ≤ u ^ 2 := by nlinarith
  have h1_sq : 1 ≤ u ^ 2 := by nlinarith
  have hquad_le : u ^ 2 + 20 * u + 280 ≤ 301 * u ^ 2 := by nlinarith
  have hu3_le_u4 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by decide)
  have hu_le_u4 : u ≤ u ^ 4 := by simpa using pow_le_pow_right₀ hu1 (by decide : 1 ≤ 4)
  have hQ_le : Q u ≤ 1249182732 * u ^ 4 := by
    have hsq0 : 0 ≤ u ^ 2 := sq_nonneg u
    dsimp only [Q]
    nlinarith
  have hquad_pos : 0 ≤ u ^ 2 + 20 * u + 280 := by nlinarith
  have hsub_le : u * (u - 8) ≤ u * u := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdeg4_le : u * (u - 8) * (u ^ 2 + 20 * u + 280) ≤ 301 * u ^ 4 := by
    calc u * (u - 8) * (u ^ 2 + 20 * u + 280)
        ≤ (u * u) * (301 * u ^ 2) :=
          mul_le_mul hsub_le hquad_le hquad_pos (mul_nonneg (by omega) (by omega))
      _ = 301 * u ^ 4 := by ring
  have hdeg8_le : u * (u - 8) * (u ^ 2 + 20 * u + 280) * Q u ≤
      301 * 1249182732 * u ^ 8 := by
    calc u * (u - 8) * (u ^ 2 + 20 * u + 280) * Q u
        ≤ (301 * u ^ 4) * (1249182732 * u ^ 4) :=
          mul_le_mul hdeg4_le hQ_le hQ_pos (by positivity)
      _ = 301 * 1249182732 * u ^ 8 := by ring
  set K : ℤ := 105 * 35 * radical (2 * (M : ℤ) + 1)
  have hK_nonneg : 0 ≤ K := mul_nonneg (by decide) (Int.radical_pos _).le
  calc radical (∏ i, tup u i)
      ≤ K * (u * (u - 8) * (u ^ 2 + 20 * u + 280) * Q u) := by
          simpa only [K, mul_assoc] using radical_prod_tup_evalSeq_le_poly k
    _ ≤ K * (301 * 1249182732 * u ^ 8) := mul_le_mul_of_nonneg_left hdeg8_le hK_nonneg
    _ = (105 * 35 * 301 * 1249182732 * radical (2 * (M : ℤ) + 1)) * u ^ 8 := by
          simp only [K]
          ring

end Four

/-! ### 5. Set Quality Lower Bound and Disproof of Ramaekers's Conjecture for Arity Four -/

/-- The set `DiophantineQuality.ramaekersTuples 4` of pairwise-coprime subsum-admissible zero-sum
4-tuples has set quality at least `9 / 8`. -/
theorem quality_ramaekersTuples_four_ge :
    (9 / 8 : ENNReal) ≤ quality (ramaekersTuples 4) := by
  set C_int : ℤ := 105 * 35 * 301 * 1249182732 * radical (2 * (Four.M : ℤ) + 1)
  have hC_pos : 0 < (C_int : ℝ) := by
    have hr : 0 < radical (2 * (Four.M : ℤ) + 1) := Int.radical_pos _
    exact Int.cast_pos.mpr (mul_pos (by decide) hr)
  have hmem : ∀ᶠ k in Filter.atTop, Four.tup (Four.evalSeq k) ∈ ramaekersTuples 4 :=
    Filter.Eventually.of_forall Four.tup_evalSeq_mem_ramaekersTuples
  have hprod : ∀ᶠ k in Filter.atTop, 1 < (∏ i, Four.tup (Four.evalSeq k) i).natAbs :=
    Filter.Eventually.of_forall fun k ↦
      Four.one_lt_prod_natAbs_tup (Four.nineteen_le_evalSeq k)
  have hmax : ∀ᶠ k in Filter.atTop,
      (Four.evalSeq k : ℝ) ^ (9 : ℝ) ≤ (maxAbs (Four.tup (Four.evalSeq k)) : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hu : 19 ≤ Four.evalSeq k := Four.nineteen_le_evalSeq k
    have hnatZ : ((Four.evalSeq k).natAbs : ℤ) = Four.evalSeq k :=
      Int.natAbs_of_nonneg (by omega)
    have hnat : ((Four.evalSeq k).natAbs : ℝ) = (Four.evalSeq k : ℝ) := by
      rw [← hnatZ]
      exact (Int.cast_natCast _).symm
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Four.maxAbs_tup hu, Nat.cast_pow, hnat]
  have hrad : ∀ᶠ k in Filter.atTop,
      ((radical (∏ i, Four.tup (Four.evalSeq k) i) : ℤ) : ℝ) ≤
        (C_int : ℝ) * (Four.evalSeq k : ℝ) ^ (8 : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : ((radical (∏ i, Four.tup (Four.evalSeq k) i) : ℤ) : ℝ) ≤
        ((C_int * Four.evalSeq k ^ 8 : ℤ) : ℝ) :=
      Int.cast_le.mpr (Four.radical_prod_tup_evalSeq_le k)
    simpa [Int.cast_mul, Int.cast_pow] using hle
  have hseq := div_le_quality_of_seq_bound (fun k ↦ Four.tup (Four.evalSeq k))
    (fun k ↦ (Four.evalSeq k : ℝ)) Four.tendsto_evalSeq (c := 9) (d := 8) (C := (C_int : ℝ))
    (by norm_num) (by norm_num) hC_pos hmem hprod hmax hrad
  have h98 : ENNReal.ofReal ((9 : ℝ) / 8) = (9 / 8 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rwa [h98] at hseq

/-- Ramaekers's conjecture (`DiophantineQuality.RamaekersConjecture 4`) is false for arity `n = 4`.
-/
theorem not_ramaekersConjecture_four : ¬RamaekersConjecture 4 := by
  rw [ramaekersConjecture_def]
  intro hq
  have hge : (9 / 8 : ENNReal) ≤ 1 := hq ▸ quality_ramaekersTuples_four_ge
  have hlt : (1 : ENNReal) < 9 / 8 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  exact hlt.not_ge hge

end Papers.arxiv_2610_16323
