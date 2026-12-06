module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anjelin Mariya Johnson and S. N. Fathima,
"On Congruences modulo powers of 3 for Simultaneously l-Regular and t-Distinct Partitions in
k-Colors", arXiv:2607.11499v3, https://arxiv.org/abs/2607.11499.
Original paper copyright (c) 2026 Anjelin Mariya Johnson and S. N. Fathima, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.LaurentSeries

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Hirschhorn's Bilateral Pentagonal Series, the Huffing Operator, and the Modular Equation

This module formalizes the $q$-series and Laurent-series preliminaries from Section 2 of Johnson
and Fathima (`arXiv:2607.11499v3`), following Hirschhorn's $3$-dissection and Huffing-operator
method. All declarations live in `namespace Papers.arxiv_2607_11499`.

1. **Hirschhorn's bilateral pentagonal series and the $3$-dissection of $E_1^3$**:
   $$P(q) = \sum_{n = -\infty}^{\infty} (-1)^n (6n + 1) q^{n(3n + 1)/2},$$
   the $3$-dissection identity $E_1^3 = P(q^3) - 3 q E_9^3$ (Eq. (2.1)), and the cubic identity
   $P(q)^3 E_3^3 = E_1^{12} + 27 q E_3^{12}$ (proved algebraically over arbitrary commutative
   rings via Eisenstein-integer norms of finite $q$-products, together with unit-inverse and
   Laurent-series quotient forms over fields).
2. **The $3$-adic Huffing operator $H_3$ and $3$-series pull-out algebra**:
   the indeterminate `qVar`, the $R$-linear projection `huffingThree`, the $3$-divisible support
   predicate `SuppThreeDvd` (closed under ring operations, inversion, division, and integer
   powers), the pull-out laws $H_3(g f) = g H_3(f)$, and shifted $3$-dissection bridges connecting
   `huffingThree` with `PowerSeries.dissect 3`.
3. **Modular series $\zeta$ and $T$, the cubic modular equation, and initial $H_3$ values**:
   $\zeta = E_1^3 / (q E_9^3)$ and $T = E_3^{12} / (q^3 E_9^{12})$ (Eq. (2.2)), the modular
   equation $\zeta^3 + 9 \zeta^2 + 27 \zeta - T = 0$ (Eq. (2.6)), the three-term recurrence for
   $\zeta^{-i}$ and $H_3(\zeta^{-i})$ (Eq. (2.7)), and the initial evaluations $H_3(\zeta) = -3$,
   $H_3(\zeta^2) = 9$, and $H_3(\zeta^{-i})$ for $i \in \{1, 2, 3\}$ (Eq. (2.8)).

## Main declarations

* `hirschhornP`, `coeff_hirschhornP_pentagonal_neg`, `coeff_hirschhornP_eq_zero`,
  `constantCoeff_hirschhornP`, `map_hirschhornP`, `hasSum_hirschhornP`, `hirschhornP_eq_tsum`.
* `pentagonalSeries_cube_eq_hirschhornP_sub`, `expand_three_hirschhornP_cube_mul_expand_nine`,
  `hirschhornP_cube_mul_expand_three`, `hirschhornP_cube_eq_mul_inv_add`.
* `qVar`, `huffingThree`, `SuppThreeDvd`, `huffingThree_mul_of_left_three_dvd`,
  `huffingThree_mul_of_right_three_dvd`, `huffingThree_qVar_mul_coe`,
  `huffingThree_qVar_sq_mul_coe`, `huffingThree_qVar_pow_seven_mul_coe`,
  `huffingThree_qVar_inv_mul_coe`, `ofPowerSeries_expand_injective`.
* `zetaMod`, `modularT`, `zetaMod_eq_hirschhornP_div_sub_three`, `zetaMod_cubic_eq`,
  `inv_zetaMod_zpow_rec`, `huffingThree_zetaMod`, `huffingThree_zetaMod_sq`,
  `huffingThree_inv_zetaMod_zpow_rec`, `huffingThree_inv_zetaMod`,
  `huffingThree_inv_zetaMod_sq`, `huffingThree_inv_zetaMod_cube`.

## Source correspondence

Corresponds to Section 2 (lines 316–411) of `arXiv:2607.11499v3`:

* Eq. (2.1) and bilateral series $P(q)$ (lines 325–336): `hirschhornP`, `hirschhornP_eq_tsum`,
  `pentagonalSeries_cube_eq_hirschhornP_sub`.
* Cubic identity for $P(q)^3$ (lines 338–350): `expand_three_hirschhornP_cube_mul_expand_nine`,
  `hirschhornP_cube_mul_expand_three`, `hirschhornP_cube_eq_mul_inv_add`,
  `hirschhornP_cube_eq_div_add`.
* Modular functions Eqs. (2.2)–(2.5), modular equation Eq. (2.6), and recurrence Eq. (2.7)
  (lines 352–384): `zetaMod`, `modularT`, `zetaMod_eq_hirschhornP_div_sub_three`, `zetaMod_sq_eq`,
  `zetaMod_cube_eq`, `zetaMod_cubic_eq`, `inv_zetaMod_zpow_rec`.
* Huffing operator $H_3$ and initial evaluations Eq. (2.8) (lines 386–411): `huffingThree`,
  `huffingThree_one`, `huffingThree_zetaMod`, `huffingThree_zetaMod_sq`,
  `huffingThree_inv_zetaMod_zpow_rec`, `huffingThree_inv_zetaMod`,
  `huffingThree_inv_zetaMod_sq`, `huffingThree_inv_zetaMod_cube`.
-/

public section

namespace Papers.arxiv_2607_11499

section PowerSeriesPart

open PowerSeries

open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Hirschhorn's Bilateral Pentagonal Series and the $3$-Dissection of $E_1^3$ -/

section HirschhornP

/-- Hirschhorn's bilateral pentagonal power series
$\sum_{n \in \mathbb{Z}} (-1)^n (6n + 1) X^{n(3n+1)/2}$ in `R⟦X⟧`. -/
noncomputable def hirschhornP (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk <| Function.extend (fun n : ℤ ↦ pentagonal (-n))
    (fun n : ℤ ↦ (n.negOnePow : R) * (6 * (n : R) + 1)) 0

/-- Defining formula for `hirschhornP`. -/
lemma hirschhornP_def (R : Type*) [CommRing R] :
    hirschhornP R = mk (Function.extend (fun n : ℤ ↦ pentagonal (-n))
      (fun n : ℤ ↦ (n.negOnePow : R) * (6 * (n : R) + 1)) 0) := by rfl

private lemma pentagonal_neg_injective : Function.Injective (fun n : ℤ ↦ pentagonal (-n)) :=
  pentagonal_injective.comp neg_injective

@[simp, grind =]
lemma coeff_hirschhornP_pentagonal_neg (R : Type*) [CommRing R] (n : ℤ) :
    coeff (pentagonal (-n)) (hirschhornP R) = (n.negOnePow : R) * (6 * (n : R) + 1) := by
  rw [hirschhornP_def, coeff_mk]
  exact pentagonal_neg_injective.extend_apply
    (fun k : ℤ ↦ (k.negOnePow : R) * (6 * (k : R) + 1)) 0 n

/-- Coefficient of `hirschhornP` at `pentagonal n`. -/
lemma coeff_hirschhornP_pentagonal (R : Type*) [CommRing R] (n : ℤ) :
    coeff (pentagonal n) (hirschhornP R) = (n.negOnePow : R) * (1 - 6 * (n : R)) := by
  have h := coeff_hirschhornP_pentagonal_neg R (-n)
  rw [neg_neg, Int.negOnePow_neg, Int.cast_neg] at h
  rw [h]; ring

/-- Vanishing of non-pentagonal coefficients of `hirschhornP`. -/
lemma coeff_hirschhornP_eq_zero (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ∉ Set.range pentagonal) : coeff m (hirschhornP R) = 0 := by
  rw [hirschhornP_def, coeff_mk]
  exact Function.extend_apply' _ _ _ fun ⟨n, hn⟩ ↦ hm ⟨-n, hn⟩

@[simp, grind =]
lemma constantCoeff_hirschhornP (R : Type*) [CommRing R] :
    constantCoeff (hirschhornP R) = 1 := by
  have h := coeff_hirschhornP_pentagonal_neg R 0
  have h0 : pentagonal 0 = 0 := by rw [pentagonal_def]; rfl
  simpa [h0] using h

/-- `hirschhornP R` is a unit in `R⟦X⟧`. -/
theorem isUnit_hirschhornP (R : Type*) [CommRing R] : IsUnit (hirschhornP R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_hirschhornP]; exact isUnit_one

/-- Ring homomorphisms preserve `hirschhornP`. -/
lemma map_hirschhornP {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (hirschhornP R) = hirschhornP S := by
  ext m; rw [coeff_map]
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hm
    rw [coeff_hirschhornP_pentagonal, coeff_hirschhornP_pentagonal]; simp [map_ofNat]
  · rw [coeff_hirschhornP_eq_zero R hm, coeff_hirschhornP_eq_zero S hm, map_zero]

/-- Bilateral `HasSum` expansion of `hirschhornP` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_hirschhornP (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦
      ((n.negOnePow : R) * (6 * (n : R) + 1)) • (X : R⟦X⟧) ^ pentagonal (-n))
      (hirschhornP R) := by
  suffices HasSum ((fun m : ℕ ↦ C (coeff m (hirschhornP R)) * (X : R⟦X⟧) ^ m) ∘
      fun n : ℤ ↦ pentagonal (-n)) (hirschhornP R) by
    exact this.congr_fun fun n ↦ by simp [Function.comp_apply, smul_eq_C_mul]
  rw [pentagonal_neg_injective.hasSum_iff fun m hm ↦ by
    have hm' : m ∉ Set.range pentagonal := fun ⟨k, hk⟩ ↦ hm ⟨-k, by simpa using hk⟩
    simp [coeff_hirschhornP_eq_zero R hm']]
  simpa [monomial_eq_C_mul_X_pow] using (hirschhornP R).hasSum_of_monomials_self

/-- Bilateral `tsum` formula $P(X) = \sum_{n \in \mathbb{Z}} (-1)^n (6n + 1) X^{n(3n+1)/2}$ in
`PowerSeries.WithPiTopology` over any Hausdorff commutative ring `R`. -/
theorem hirschhornP_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    hirschhornP R =
      ∑' n : ℤ, ((n.negOnePow : R) * (6 * (n : R) + 1)) • (X : R⟦X⟧) ^ pentagonal (-n) :=
  (hasSum_hirschhornP R).tsum_eq.symm

end HirschhornP

section ThreeDissection

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma map_pentagonalSeries_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma tri_three_mul_eq_pentagonal_neg (j : ℕ) :
    (3 * j) * (3 * j + 1) / 2 = 3 * pentagonal (-(j : ℤ)) := by
  have h1 : (2 : ℤ) * (((3 * j) * (3 * j + 1) / 2 : ℕ) : ℤ) = (3 * j : ℤ) * (3 * j + 1) := by
    exact_mod_cast two_mul_tri_nat (3 * j)
  have h2 := two_mul_natCast_pentagonal_neg (j : ℤ)
  exact_mod_cast (show (((3 * j) * (3 * j + 1) / 2 : ℕ) : ℤ) =
    3 * (pentagonal (-(j : ℤ)) : ℤ) by linarith)

private lemma tri_three_mul_add_two_eq_pentagonal_succ (j : ℕ) :
    (3 * j + 2) * (3 * j + 2 + 1) / 2 = 3 * pentagonal ((j : ℤ) + 1) := by
  have h1 : (2 : ℤ) * (((3 * j + 2) * (3 * j + 2 + 1) / 2 : ℕ) : ℤ) =
      (3 * (j : ℤ) + 2) * (3 * (j : ℤ) + 3) := by
    exact_mod_cast two_mul_tri_nat (3 * j + 2)
  have h2 := two_mul_natCast_pentagonal ((j : ℤ) + 1)
  exact_mod_cast (show (((3 * j + 2) * (3 * j + 2 + 1) / 2 : ℕ) : ℤ) =
    3 * (pentagonal ((j : ℤ) + 1) : ℤ) by linarith)

private lemma tri_three_mul_add_one_eq_nine_mul_add_one (j : ℕ) :
    (3 * j + 1) * (3 * j + 1 + 1) / 2 = 9 * (j * (j + 1) / 2) + 1 := by
  have h1 := two_mul_tri_nat (3 * j + 1)
  have h2 := two_mul_tri_nat j
  nlinarith

private lemma tri_mod_three_eq_one_of_eq {k m : ℕ} (hk : k * (k + 1) / 2 = 3 * m + 1) :
    k = 3 * (k / 3) + 1 ∧ 3 * ((k / 3) * (k / 3 + 1) / 2) = m := by
  have h2 := two_mul_tri_nat k
  set q := k / 3
  have hdiv : k = 3 * q + k % 3 := (Nat.div_add_mod k 3).symm
  have hr : k % 3 = 1 := by
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h0 | h1 | h2'
    · rw [h0, add_zero] at hdiv
      have hmul : k * (k + 1) = 3 * (q * (3 * q + 1)) := by rw [hdiv]; ring
      omega
    · exact h1
    · rw [h2'] at hdiv
      have hmul : k * (k + 1) = 3 * ((3 * q + 2) * (q + 1)) := by rw [hdiv]; ring
      omega
  rw [hr] at hdiv
  have ht := tri_three_mul_add_one_eq_nine_mul_add_one q
  rw [← hdiv] at ht
  exact ⟨hdiv, by omega⟩

private lemma dissect_three_zero_jacobiCubeSeries_int :
    dissect 3 0 (jacobiCubeSeries ℤ) = hirschhornP ℤ := by
  ext m; rw [coeff_dissect, add_zero]
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hm
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, -n = k := ⟨-k, neg_neg k⟩
    rw [coeff_hirschhornP_pentagonal_neg]
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [← tri_three_mul_eq_pentagonal_neg j, coeff_jacobiCubeSeries_tri,
        Int.coe_negOnePow_natCast,
        show (-1 : ℤ) ^ (3 * j) = (-1 : ℤ) ^ j by
          rw [pow_mul, show (-1 : ℤ) ^ 3 = -1 by decide]]
      push_cast; ring
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -((j : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      rw [neg_neg, ← tri_three_mul_add_two_eq_pentagonal_succ j, coeff_jacobiCubeSeries_tri]
      have hsign : ((-((j : ℤ) + 1)).negOnePow : ℤ) = -((-1 : ℤ) ^ j) := by
        rw [Int.negOnePow_neg, ← Nat.cast_one, ← Nat.cast_add, Int.coe_negOnePow_natCast, pow_succ]
        ring
      have hpow : (-1 : ℤ) ^ (3 * j + 2) = (-1 : ℤ) ^ j := by
        rw [pow_add, pow_mul, show (-1 : ℤ) ^ 3 = -1 by decide, show (-1 : ℤ) ^ 2 = 1 by decide,
          mul_one]
      rw [hpow, hsign]; push_cast; ring
  · rw [coeff_hirschhornP_eq_zero ℤ hm]
    refine coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ ?_
    have h2 := two_mul_tri_nat k
    set q := k / 3
    have hdiv : k = 3 * q + k % 3 := (Nat.div_add_mod k 3).symm
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with hr | hr | hr
    · rw [hr, add_zero] at hdiv; rw [hdiv, tri_three_mul_eq_pentagonal_neg] at hk
      exact hm ⟨-(q : ℤ), Nat.mul_left_cancel (by decide : 0 < 3) hk⟩
    · rw [hr] at hdiv
      have hmul : k * (k + 1) = 3 * (3 * q * q + 3 * q) + 2 := by rw [hdiv]; ring
      omega
    · rw [hr] at hdiv; rw [hdiv, tri_three_mul_add_two_eq_pentagonal_succ] at hk
      exact hm ⟨(q : ℤ) + 1, Nat.mul_left_cancel (by decide : 0 < 3) hk⟩

private lemma dissect_three_one_jacobiCubeSeries_int :
    dissect 3 1 (jacobiCubeSeries ℤ) = -(3 • expand 3 (by decide) (jacobiCubeSeries ℤ)) := by
  ext m; rw [coeff_dissect, map_neg, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hdvd : 3 ∣ m
  · obtain ⟨r, rfl⟩ := hdvd; rw [coeff_expand_mul]
    by_cases htri : ∃ j : ℕ, j * (j + 1) / 2 = r
    · obtain ⟨j, rfl⟩ := htri
      rw [show 3 * (3 * (j * (j + 1) / 2)) + 1 = 9 * (j * (j + 1) / 2) + 1 by ring,
        ← tri_three_mul_add_one_eq_nine_mul_add_one j, coeff_jacobiCubeSeries_tri,
        coeff_jacobiCubeSeries_tri,
        show (-1 : ℤ) ^ (3 * j + 1) = -((-1 : ℤ) ^ j) by
          rw [pow_succ, pow_mul, show (-1 : ℤ) ^ 3 = -1 by decide, mul_neg_one]]
      push_cast; ring
    · push Not at htri
      rw [coeff_jacobiCubeSeries_eq_zero ℤ htri, mul_zero, neg_zero]
      exact coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦
        htri (k / 3) (Nat.mul_left_cancel (by decide : 0 < 3) (tri_mod_three_eq_one_of_eq hk).2)
  · rw [coeff_expand_of_not_dvd 3 (by decide) _ hdvd, mul_zero, neg_zero]
    exact coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦
      hdvd ⟨_, (tri_mod_three_eq_one_of_eq hk).2.symm⟩

private lemma dissect_three_two_jacobiCubeSeries_int :
    dissect 3 2 (jacobiCubeSeries ℤ) = 0 := by
  ext m; rw [coeff_dissect, map_zero]
  refine coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ ?_
  have h2 := two_mul_tri_nat k
  set q := k / 3
  have hdiv : k = 3 * q + k % 3 := (Nat.div_add_mod k 3).symm
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h0 | h1 | h2'
  · rw [h0, add_zero] at hdiv
    have hmul : k * (k + 1) = 3 * (q * (3 * q + 1)) := by rw [hdiv]; ring
    omega
  · rw [h1] at hdiv
    have hmul : k * (k + 1) = 3 * (3 * q * q + 3 * q) + 2 := by rw [hdiv]; ring
    omega
  · rw [h2'] at hdiv
    have hmul : k * (k + 1) = 3 * ((3 * q + 2) * (q + 1)) := by rw [hdiv]; ring
    omega

/-- **Hirschhorn's $3$-dissection of $E_1^3$**: over any commutative ring `R`,
$E_1^3 = P(X^3) - 3 X E_9^3$. -/
theorem pentagonalSeries_cube_eq_hirschhornP_sub (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 =
      expand 3 (by decide) (hirschhornP R) -
        3 • (X * expand 9 (by decide) (pentagonalSeries R) ^ 3) := by
  have hZ : pentagonalSeries ℤ ^ 3 =
      expand 3 (by decide) (hirschhornP ℤ) -
        3 • (X * expand 9 (by decide) (pentagonalSeries ℤ) ^ 3) := by
    rw [pentagonalSeries_cube_eq_jacobiCubeSeries ℤ,
      show expand 9 (by decide) (pentagonalSeries ℤ) ^ 3 =
        expand 3 (by decide) (expand 3 (by decide) (jacobiCubeSeries ℤ)) by
        rw [← map_pow, pentagonalSeries_cube_eq_jacobiCubeSeries ℤ,
          ← expand_mul 3 (by decide) 3 (by decide)]]
    conv_lhs => rw [eq_sum_expand_dissect (m := 3) (by decide) (jacobiCubeSeries ℤ)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      one_mul, pow_one, dissect_three_zero_jacobiCubeSeries_int,
      dissect_three_one_jacobiCubeSeries_int, dissect_three_two_jacobiCubeSeries_int, map_zero,
      mul_zero, add_zero]
    rw [map_neg, map_nsmul, mul_neg, mul_smul_comm, sub_eq_add_neg]
  simpa only [map_pow, map_sub, map_nsmul, map_mul, map_X, map_expand, map_hirschhornP,
    map_pentagonalSeries_ringHom] using congrArg (map (Int.castRingHom R)) hZ

@[simp, grind =]
lemma dissect_three_zero_pentagonalSeries_cube (R : Type*) [CommRing R] :
    dissect 3 0 (pentagonalSeries R ^ 3) = hirschhornP R := by
  have hX : dissect 3 0 (X : R⟦X⟧) = 0 := by
    ext n; rw [coeff_dissect, add_zero, map_zero, coeff_X]; split_ifs <;> first | rfl | omega
  have h9 : expand 9 (by decide) (pentagonalSeries R) ^ 3 =
      expand 3 (by decide) (expand 3 (by decide) (pentagonalSeries R) ^ 3) := by
    rw [← map_pow, ← map_pow, ← expand_mul 3 (by decide) 3 (by decide)]
  have hnsmul : ∀ f : R⟦X⟧, dissect 3 0 (3 • f) = 3 • dissect 3 0 f := fun f ↦ by
    ext n; simp [coeff_dissect]
  rw [pentagonalSeries_cube_eq_hirschhornP_sub R, h9, dissect_sub, dissect_expand_zero,
    hnsmul, dissect_mul_expand (by decide) (by decide), hX, zero_mul, smul_zero, sub_zero]

end ThreeDissection

/-! ### Cubic Identity for `hirschhornP` via Eisenstein Integers -/

section CubicIdentity

private structure Eisenstein where
  re : ℤ
  im : ℤ

private lemma eisenstein_ext {a b : Eisenstein} (h1 : a.re = b.re) (h2 : a.im = b.im) :
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private instance : Zero Eisenstein := ⟨⟨0, 0⟩⟩
private instance : One Eisenstein := ⟨⟨1, 0⟩⟩
private instance : Add Eisenstein := ⟨fun a b ↦ ⟨a.re + b.re, a.im + b.im⟩⟩
private instance : Neg Eisenstein := ⟨fun a ↦ ⟨-a.re, -a.im⟩⟩
private instance : Sub Eisenstein := ⟨fun a b ↦ ⟨a.re - b.re, a.im - b.im⟩⟩
private instance : Mul Eisenstein :=
  ⟨fun a b ↦ ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩⟩
private instance : SMul ℕ Eisenstein := ⟨fun n a ↦ ⟨n * a.re, n * a.im⟩⟩
private instance : SMul ℤ Eisenstein := ⟨fun z a ↦ ⟨z * a.re, z * a.im⟩⟩
private instance : NatCast Eisenstein := ⟨fun n ↦ ⟨n, 0⟩⟩
private instance : IntCast Eisenstein := ⟨fun z ↦ ⟨z, 0⟩⟩

@[simp] private lemma eisenstein_zero_re : (0 : Eisenstein).re = 0 := rfl
@[simp] private lemma eisenstein_zero_im : (0 : Eisenstein).im = 0 := rfl
@[simp] private lemma eisenstein_one_re : (1 : Eisenstein).re = 1 := rfl
@[simp] private lemma eisenstein_one_im : (1 : Eisenstein).im = 0 := rfl
@[simp] private lemma eisenstein_add_re (a b : Eisenstein) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma eisenstein_add_im (a b : Eisenstein) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma eisenstein_neg_re (a : Eisenstein) : (-a).re = -a.re := rfl
@[simp] private lemma eisenstein_neg_im (a : Eisenstein) : (-a).im = -a.im := rfl
@[simp] private lemma eisenstein_sub_re (a b : Eisenstein) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma eisenstein_sub_im (a b : Eisenstein) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma eisenstein_mul_re (a b : Eisenstein) :
    (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] private lemma eisenstein_mul_im (a b : Eisenstein) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl
@[simp] private lemma eisenstein_nsmul_re (n : ℕ) (a : Eisenstein) : (n • a).re = n * a.re := rfl
@[simp] private lemma eisenstein_nsmul_im (n : ℕ) (a : Eisenstein) : (n • a).im = n * a.im := rfl
@[simp] private lemma eisenstein_zsmul_re (z : ℤ) (a : Eisenstein) : (z • a).re = z * a.re := rfl
@[simp] private lemma eisenstein_zsmul_im (z : ℤ) (a : Eisenstein) : (z • a).im = z * a.im := rfl
@[simp] private lemma eisenstein_natCast_re (n : ℕ) : (n : Eisenstein).re = n := rfl
@[simp] private lemma eisenstein_natCast_im (n : ℕ) : (n : Eisenstein).im = 0 := rfl
@[simp] private lemma eisenstein_intCast_re (z : ℤ) : (z : Eisenstein).re = z := rfl
@[simp] private lemma eisenstein_intCast_im (z : ℤ) : (z : Eisenstein).im = 0 := rfl

private instance : CommRing Eisenstein where
  add_assoc _ _ _ := eisenstein_ext (by simp; ring) (by simp; ring)
  zero_add _ := eisenstein_ext (by simp) (by simp)
  add_zero _ := eisenstein_ext (by simp) (by simp)
  add_comm _ _ := eisenstein_ext (by simp; ring) (by simp; ring)
  neg_add_cancel _ := eisenstein_ext (by simp) (by simp)
  sub_eq_add_neg _ _ := eisenstein_ext (by simp; ring) (by simp; ring)
  nsmul n a := n • a
  nsmul_zero _ := eisenstein_ext (by simp) (by simp)
  nsmul_succ _ _ := eisenstein_ext (by simp; ring) (by simp; ring)
  zsmul z a := z • a
  zsmul_zero' _ := eisenstein_ext (by simp) (by simp)
  zsmul_succ' _ _ := eisenstein_ext (by simp; ring) (by simp; ring)
  zsmul_neg' _ _ := eisenstein_ext
    (by simp [Int.negSucc_eq]; ring) (by simp [Int.negSucc_eq]; ring)
  mul_assoc _ _ _ := eisenstein_ext (by simp; ring) (by simp; ring)
  one_mul _ := eisenstein_ext (by simp) (by simp)
  mul_one _ := eisenstein_ext (by simp) (by simp)
  left_distrib _ _ _ := eisenstein_ext (by simp; ring) (by simp; ring)
  right_distrib _ _ _ := eisenstein_ext (by simp; ring) (by simp; ring)
  zero_mul _ := eisenstein_ext (by simp) (by simp)
  mul_zero _ := eisenstein_ext (by simp) (by simp)
  mul_comm _ _ := eisenstein_ext (by simp; ring) (by simp; ring)
  natCast n := n
  natCast_zero := eisenstein_ext rfl rfl
  natCast_succ _ := eisenstein_ext (by simp) rfl
  intCast z := z
  intCast_ofNat _ := eisenstein_ext rfl rfl
  intCast_negSucc _ := eisenstein_ext (by simp [Int.negSucc_eq]) rfl

private def eisensteinOmega : Eisenstein := ⟨0, 1⟩

private lemma eisensteinOmega_cube : eisensteinOmega ^ 3 = 1 :=
  eisenstein_ext (by simp [pow_succ, pow_zero, eisensteinOmega])
    (by simp [pow_succ, pow_zero, eisensteinOmega])

private lemma eisensteinOmega_sum :
    (1 : Eisenstein) + eisensteinOmega + eisensteinOmega ^ 2 = 0 :=
  eisenstein_ext (by simp [pow_succ, pow_zero, eisensteinOmega])
    (by simp [pow_succ, pow_zero, eisensteinOmega])

private lemma eisenstein_intCast_injective :
    Function.Injective (Int.castRingHom Eisenstein) := fun _ _ h ↦ congrArg Eisenstein.re h

private lemma rescale_expand_of_pow_three_eq_one {α : Eisenstein} (hα : α ^ 3 = 1)
    {m : ℕ} (hm : m ≠ 0) (h3 : 3 ∣ m) (f : Eisenstein⟦X⟧) :
    rescale α (expand m hm f) = expand m hm f := by
  ext n; rw [coeff_rescale]
  by_cases hdvd : m ∣ n
  · obtain ⟨k, rfl⟩ := h3.trans hdvd; rw [pow_mul, hα, one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd m hm f hdvd, mul_zero]

private lemma prod_eisenstein_sub (A B : Eisenstein⟦X⟧) :
    (A - B) * (A - C eisensteinOmega * B) * (A - C (eisensteinOmega ^ 2) * B) =
      A ^ 3 - B ^ 3 := by
  have h1 : C ((1 : Eisenstein) + eisensteinOmega + eisensteinOmega ^ 2) =
      (0 : Eisenstein⟦X⟧) := by rw [eisensteinOmega_sum, map_zero]
  have h2 : C (eisensteinOmega + eisensteinOmega ^ 2 + eisensteinOmega ^ 3) =
      (0 : Eisenstein⟦X⟧) := by
    rw [eisensteinOmega_cube, show eisensteinOmega + eisensteinOmega ^ 2 + 1 =
      (1 : Eisenstein) + eisensteinOmega + eisensteinOmega ^ 2 by ring, eisensteinOmega_sum,
      map_zero]
  have h3 : C (eisensteinOmega ^ 3) = (1 : Eisenstein⟦X⟧) := by
    rw [eisensteinOmega_cube, map_one]
  calc (A - B) * (A - C eisensteinOmega * B) * (A - C (eisensteinOmega ^ 2) * B)
      = A ^ 3 - C ((1 : Eisenstein) + eisensteinOmega + eisensteinOmega ^ 2) * A ^ 2 * B +
          C (eisensteinOmega + eisensteinOmega ^ 2 + eisensteinOmega ^ 3) * A * B ^ 2 -
          C (eisensteinOmega ^ 3) * B ^ 3 := by
          simp only [map_add, map_one, map_pow]; ring
    _ = A ^ 3 - B ^ 3 := by rw [h1, h2, h3]; ring

private lemma eisenstein_factor_not_dvd_three {n : ℕ} (hn : ¬ 3 ∣ n) :
    (1 - (X : Eisenstein⟦X⟧) ^ n) * (1 - C (eisensteinOmega ^ n) * X ^ n) *
        (1 - C ((eisensteinOmega ^ 2) ^ n) * X ^ n) = 1 - X ^ (3 * n) := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hpow3 : ∀ q : ℕ, eisensteinOmega ^ (3 * q) = 1 := fun q ↦ by
    rw [pow_mul, eisensteinOmega_cube, one_pow]
  rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with hr | hr
  · have hw1 : eisensteinOmega ^ n = eisensteinOmega := by
      rw [hdiv, hr, pow_add, hpow3, one_mul, pow_one]
    have hw2 : (eisensteinOmega ^ 2) ^ n = eisensteinOmega ^ 2 := by
      rw [← pow_mul, show 2 * n = 3 * (2 * (n / 3)) + 2 by omega, pow_add, hpow3, one_mul]
    rw [hw1, hw2, show (X : Eisenstein⟦X⟧) ^ (3 * n) = (X ^ n) ^ 3 by rw [mul_comm, pow_mul]]
    simpa using prod_eisenstein_sub (1 : Eisenstein⟦X⟧) (X ^ n)
  · have hw1 : eisensteinOmega ^ n = eisensteinOmega ^ 2 := by
      rw [hdiv, hr, pow_add, hpow3, one_mul]
    have hw2 : (eisensteinOmega ^ 2) ^ n = eisensteinOmega := by
      rw [← pow_mul, show 2 * n = 3 * (2 * (n / 3) + 1) + 1 by omega, pow_add, hpow3, one_mul,
        pow_one]
    rw [hw1, hw2, mul_right_comm (1 - (X : Eisenstein⟦X⟧) ^ n),
      show (X : Eisenstein⟦X⟧) ^ (3 * n) = (X ^ n) ^ 3 by rw [mul_comm, pow_mul]]
    simpa using prod_eisenstein_sub (1 : Eisenstein⟦X⟧) (X ^ n)

private lemma eisenstein_factor_dvd_three {n : ℕ} (hn : 3 ∣ n) :
    (1 - (X : Eisenstein⟦X⟧) ^ n) * (1 - C (eisensteinOmega ^ n) * X ^ n) *
        (1 - C ((eisensteinOmega ^ 2) ^ n) * X ^ n) = (1 - X ^ n) ^ 3 := by
  obtain ⟨k, rfl⟩ := hn
  have hw1 : eisensteinOmega ^ (3 * k) = 1 := by rw [pow_mul, eisensteinOmega_cube, one_pow]
  have hw2 : (eisensteinOmega ^ 2) ^ (3 * k) = 1 := by
    rw [← pow_mul, show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul, eisensteinOmega_cube, one_pow]
  rw [hw1, hw2, map_one, one_mul]; ring

private lemma finite_eisenstein_norm_prod (M : ℕ) :
    (∏ n ∈ Finset.Icc 1 (3 * M),
        (1 - (X : Eisenstein⟦X⟧) ^ n) * (1 - C (eisensteinOmega ^ n) * X ^ n) *
          (1 - C ((eisensteinOmega ^ 2) ^ n) * X ^ n)) *
      (∏ k ∈ Finset.Icc 1 M, (1 - (X : Eisenstein⟦X⟧) ^ (9 * k))) =
    (∏ k ∈ Finset.Icc 1 M, (1 - (X : Eisenstein⟦X⟧) ^ (3 * k))) ^ 3 *
      (∏ n ∈ Finset.Icc 1 (3 * M), (1 - (X : Eisenstein⟦X⟧) ^ (3 * n))) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (3 * M)) (fun n ↦ 3 ∣ n)]
  have hdiv :
      (∏ x ∈ Finset.filter (fun n ↦ 3 ∣ n) (Finset.Icc 1 (3 * M)),
        (1 - (X : Eisenstein⟦X⟧) ^ x) * (1 - C (eisensteinOmega ^ x) * X ^ x) *
          (1 - C ((eisensteinOmega ^ 2) ^ x) * X ^ x)) =
      (∏ k ∈ Finset.Icc 1 M, (1 - (X : Eisenstein⟦X⟧) ^ (3 * k))) ^ 3 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_nbij' (· / 3) (3 * ·) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      obtain ⟨_, _, rfl⟩ := hx; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, dvd_mul_right 3 k⟩
    · intro x hx; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2
    · intro _ _; omega
    · intro x hx
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2]
      exact eisenstein_factor_dvd_three (Finset.mem_filter.mp hx).2
  have hndiv :
      (∏ x ∈ Finset.filter (fun n ↦ ¬3 ∣ n) (Finset.Icc 1 (3 * M)),
        (1 - (X : Eisenstein⟦X⟧) ^ x) * (1 - C (eisensteinOmega ^ x) * X ^ x) *
          (1 - C ((eisensteinOmega ^ 2) ^ x) * X ^ x)) =
      ∏ x ∈ Finset.filter (fun n ↦ ¬3 ∣ n) (Finset.Icc 1 (3 * M)),
        (1 - (X : Eisenstein⟦X⟧) ^ (3 * x)) :=
    Finset.prod_congr rfl fun _ hx ↦ eisenstein_factor_not_dvd_three (Finset.mem_filter.mp hx).2
  have h9 :
      (∏ k ∈ Finset.Icc 1 M, (1 - (X : Eisenstein⟦X⟧) ^ (9 * k))) =
      ∏ x ∈ Finset.filter (fun n ↦ 3 ∣ n) (Finset.Icc 1 (3 * M)),
        (1 - (X : Eisenstein⟦X⟧) ^ (3 * x)) := by
    refine Finset.prod_nbij' (3 * ·) (· / 3) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, dvd_mul_right 3 k⟩
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      obtain ⟨_, _, rfl⟩ := hx; omega
    · intro _ _; omega
    · intro x hx; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2
    · intro k _; rw [show 9 * k = 3 * (3 * k) by ring]
  rw [hdiv, hndiv, h9, mul_assoc]
  congr 1; rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]

private lemma X_pow_succ_dvd_pentagonalSeries_sub_prod {R : Type*} [CommRing R] {d N : ℕ}
    (hdN : d ≤ N) :
    (X : R⟦X⟧) ^ (d + 1) ∣ pentagonalSeries R - ∏ i ∈ Finset.Icc 1 N, (1 - (X : R⟦X⟧) ^ i) := by
  suffices hZ : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      pentagonalSeries ℤ - ∏ i ∈ Finset.Icc 1 N, (1 - (X : ℤ⟦X⟧) ^ i) by
    obtain ⟨q, hq⟩ := hZ
    exact ⟨map (Int.castRingHom R) q, by
      simpa only [map_sub, map_pentagonalSeries_ringHom, map_prod, map_one, map_pow, map_X,
        map_mul] using congrArg (map (Int.castRingHom R)) hq⟩
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  rw [X_pow_dvd_iff]; intro k hk
  rw [map_sub, sub_eq_zero, ← WithPiTopology.tprod_one_sub_X_pow ℤ,
    (hasProd_one_sub_pow_succ (R := ℤ) (constantCoeff_X (R := ℤ))).tprod_eq, coeff_mk]
  have hrew : (∏ i ∈ Finset.Icc 1 N, (1 - (X : ℤ⟦X⟧) ^ i)) =
      ∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
    refine Finset.prod_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro _ _; omega
    · intro i hi; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
  rw [hrew]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : k ≤ N)) fun i hi ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))

private lemma X_pow_dvd_rescale_pentagonal {R : Type*} [CommRing R] (α : R) {d N : ℕ}
    (hdN : d ≤ N) :
    (X : R⟦X⟧) ^ (d + 1) ∣ rescale α (pentagonalSeries R) -
      ∏ n ∈ Finset.Icc 1 N, (1 - C (α ^ n) * (X : R⟦X⟧) ^ n) := by
  obtain ⟨q, hq⟩ := X_pow_succ_dvd_pentagonalSeries_sub_prod (R := R) hdN
  have hm := congrArg (rescale α) hq
  rw [map_sub, map_prod, map_mul, map_pow, rescale_X, mul_pow] at hm
  have hprod : (∏ x ∈ Finset.Icc 1 N, rescale α (1 - (X : R⟦X⟧) ^ x)) =
      ∏ n ∈ Finset.Icc 1 N, (1 - C (α ^ n) * (X : R⟦X⟧) ^ n) :=
    Finset.prod_congr rfl fun n _ ↦ by rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow]
  rw [hprod] at hm
  exact ⟨C α ^ (d + 1) * rescale α q, by rw [hm]; ring⟩

private lemma X_pow_dvd_expand_pentagonal {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {d N : ℕ}
    (hdN : d ≤ N) :
    (X : R⟦X⟧) ^ (d + 1) ∣ expand m hm (pentagonalSeries R) -
      ∏ k ∈ Finset.Icc 1 N, (1 - (X : R⟦X⟧) ^ (m * k)) := by
  obtain ⟨q, hq⟩ := X_pow_succ_dvd_pentagonalSeries_sub_prod (R := R) hdN
  have he := congrArg (expand m hm) hq
  rw [map_sub, map_prod, map_mul, map_pow, expand_X, ← pow_mul] at he
  have hprod : (∏ k ∈ Finset.Icc 1 N, expand m hm (1 - (X : R⟦X⟧) ^ k)) =
      ∏ k ∈ Finset.Icc 1 N, (1 - (X : R⟦X⟧) ^ (m * k)) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]
  rw [hprod] at he; rw [he]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧)
    (Nat.le_mul_of_pos_left (d + 1) (Nat.pos_of_ne_zero hm))) _

private lemma X_pow_dvd_mul_sub_mul {R : Type*} [CommRing R] {k : ℕ} {a₁ a₂ b₁ b₂ : R⟦X⟧}
    (ha : X ^ k ∣ a₁ - a₂) (hb : X ^ k ∣ b₁ - b₂) : X ^ k ∣ a₁ * b₁ - a₂ * b₂ := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private lemma X_pow_dvd_pow_sub_pow {R : Type*} [CommRing R] {k : ℕ} {a b : R⟦X⟧}
    (h : X ^ k ∣ a - b) : ∀ m : ℕ, X ^ k ∣ a ^ m - b ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_succ]
    exact X_pow_dvd_mul_sub_mul (X_pow_dvd_pow_sub_pow h m) h

private lemma eisenstein_pentagonal_norm_eq :
    pentagonalSeries Eisenstein * rescale eisensteinOmega (pentagonalSeries Eisenstein) *
        rescale (eisensteinOmega ^ 2) (pentagonalSeries Eisenstein) *
        expand 9 (by decide) (pentagonalSeries Eisenstein) =
      expand 3 (by decide) (pentagonalSeries Eisenstein) ^ 4 := by
  set E1 := pentagonalSeries Eisenstein
  ext d; set M := d + 1
  have h1 := X_pow_succ_dvd_pentagonalSeries_sub_prod (R := Eisenstein) (by omega : d ≤ 3 * M)
  have hω := X_pow_dvd_rescale_pentagonal eisensteinOmega (by omega : d ≤ 3 * M)
  have hω2 := X_pow_dvd_rescale_pentagonal (eisensteinOmega ^ 2) (by omega : d ≤ 3 * M)
  have h9 := X_pow_dvd_expand_pentagonal (R := Eisenstein) (m := 9) (by decide) (by omega : d ≤ M)
  have h3a := X_pow_dvd_expand_pentagonal (R := Eisenstein) (m := 3) (by decide) (by omega : d ≤ M)
  have h3b := X_pow_dvd_expand_pentagonal (R := Eisenstein) (m := 3) (by decide)
    (by omega : d ≤ 3 * M)
  have hLHS : X ^ M ∣
      E1 * rescale eisensteinOmega E1 * rescale (eisensteinOmega ^ 2) E1 *
          expand 9 (by decide) E1 -
        (∏ n ∈ Finset.Icc 1 (3 * M),
          (1 - (X : Eisenstein⟦X⟧) ^ n) * (1 - C (eisensteinOmega ^ n) * X ^ n) *
            (1 - C ((eisensteinOmega ^ 2) ^ n) * X ^ n)) *
          (∏ k ∈ Finset.Icc 1 M, (1 - (X : Eisenstein⟦X⟧) ^ (9 * k))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    exact X_pow_dvd_mul_sub_mul (X_pow_dvd_mul_sub_mul (X_pow_dvd_mul_sub_mul h1 hω) hω2) h9
  have hRHS : X ^ M ∣ expand 3 (by decide) E1 ^ 4 -
      (∏ k ∈ Finset.Icc 1 M, (1 - (X : Eisenstein⟦X⟧) ^ (3 * k))) ^ 3 *
        (∏ n ∈ Finset.Icc 1 (3 * M), (1 - (X : Eisenstein⟦X⟧) ^ (3 * n))) := by
    rw [show expand 3 (by decide) E1 ^ 4 = expand 3 (by decide) E1 ^ 3 * expand 3 (by decide) E1
      from pow_succ _ 3]
    exact X_pow_dvd_mul_sub_mul (X_pow_dvd_pow_sub_pow h3a 3) h3b
  rw [finite_eisenstein_norm_prod] at hLHS
  have hdiff : X ^ (d + 1) ∣
      E1 * rescale eisensteinOmega E1 * rescale (eisensteinOmega ^ 2) E1 *
          expand 9 (by decide) E1 - expand 3 (by decide) E1 ^ 4 := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hLHS hRHS
  have h0 := X_pow_dvd_iff.mp hdiff d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma expand_three_hirschhornP_cube_mul_expand_nine_eisenstein :
    expand 3 (by decide) (hirschhornP Eisenstein) ^ 3 *
        expand 9 (by decide) (pentagonalSeries Eisenstein) ^ 3 -
      27 • (X ^ 3 * expand 9 (by decide) (pentagonalSeries Eisenstein) ^ 12) =
    expand 3 (by decide) (pentagonalSeries Eisenstein) ^ 12 := by
  set E1 := pentagonalSeries Eisenstein
  set P3 := expand 3 (by decide) (hirschhornP Eisenstein)
  set E9 := expand 9 (by decide) E1
  have hrescale : ∀ {α : Eisenstein}, α ^ 3 = 1 →
      rescale α E1 ^ 3 = P3 - C α * (C (3 : Eisenstein) * X * E9 ^ 3) := fun {α} hα ↦ by
    have hd0 : E1 ^ 3 = P3 - C (3 : Eisenstein) * X * E9 ^ 3 := by
      dsimp only [E1, P3, E9]
      rw [pentagonalSeries_cube_eq_hirschhornP_sub Eisenstein]
      ext n; simp [coeff_C_mul, mul_assoc]
    have h := congrArg (rescale α) hd0
    rw [map_pow, map_sub, rescale_expand_of_pow_three_eq_one hα (by decide) (dvd_refl 3),
      map_mul, map_mul, map_pow, rescale_X,
      rescale_expand_of_pow_three_eq_one hα (by decide) ⟨3, rfl⟩,
      show rescale α (C (3 : Eisenstein)) = C 3 by
        ext n; rw [coeff_rescale, coeff_C]; split_ifs with hn <;> simp [hn]] at h
    rw [h]; ring
  have hd0 : E1 ^ 3 = P3 - C (3 : Eisenstein) * X * E9 ^ 3 := by
    simpa using hrescale (one_pow 3)
  have hd1 := hrescale eisensteinOmega_cube
  have hd2 := hrescale (α := eisensteinOmega ^ 2)
    (by rw [← pow_mul, mul_comm, pow_mul, eisensteinOmega_cube, one_pow])
  have hprod : (E1 * rescale eisensteinOmega E1 * rescale (eisensteinOmega ^ 2) E1) ^ 3 =
      P3 ^ 3 - (C (3 : Eisenstein) * X * E9 ^ 3) ^ 3 := by
    rw [mul_pow, mul_pow, hd0, hd1, hd2, prod_eisenstein_sub]
  have hnorm3 : (E1 * rescale eisensteinOmega E1 * rescale (eisensteinOmega ^ 2) E1) ^ 3 *
      E9 ^ 3 = expand 3 (by decide) E1 ^ 12 := by
    have hc := congrArg (· ^ 3) eisenstein_pentagonal_norm_eq
    rwa [mul_pow, ← pow_mul] at hc
  rw [hprod, sub_mul] at hnorm3
  have h27 : (C (3 : Eisenstein) * X * E9 ^ 3) ^ 3 * E9 ^ 3 = 27 • (X ^ 3 * E9 ^ 12) := by
    have hC27 : (C (3 : Eisenstein)) ^ 3 = C (27 : Eisenstein) := by rw [← map_pow]; norm_num
    calc (C (3 : Eisenstein) * X * E9 ^ 3) ^ 3 * E9 ^ 3
        = (C (3 : Eisenstein)) ^ 3 * (X ^ 3 * E9 ^ 12) := by ring
      _ = 27 • (X ^ 3 * E9 ^ 12) := by rw [hC27]; ext n; simp [coeff_C_mul]
  rwa [h27] at hnorm3

/-- **Expanded cubic identity for `hirschhornP`**: over any commutative ring `R`,
$P(X^3)^3 E_9^3 - 27 X^3 E_9^{12} = E_3^{12}$. -/
theorem expand_three_hirschhornP_cube_mul_expand_nine (R : Type*) [CommRing R] :
    expand 3 (by decide) (hirschhornP R) ^ 3 * expand 9 (by decide) (pentagonalSeries R) ^ 3 -
      27 • (X ^ 3 * expand 9 (by decide) (pentagonalSeries R) ^ 12) =
    expand 3 (by decide) (pentagonalSeries R) ^ 12 := by
  have hZ : expand 3 (by decide) (hirschhornP ℤ) ^ 3 *
        expand 9 (by decide) (pentagonalSeries ℤ) ^ 3 -
      27 • (X ^ 3 * expand 9 (by decide) (pentagonalSeries ℤ) ^ 12) =
      expand 3 (by decide) (pentagonalSeries ℤ) ^ 12 := by
    apply PowerSeries.map_injective (Int.castRingHom Eisenstein) eisenstein_intCast_injective
    simpa only [map_sub, map_mul, map_pow, map_nsmul, map_X, map_expand, map_hirschhornP,
      map_pentagonalSeries_ringHom] using expand_three_hirschhornP_cube_mul_expand_nine_eisenstein
  simpa only [map_sub, map_mul, map_pow, map_nsmul, map_X, map_expand, map_hirschhornP,
    map_pentagonalSeries_ringHom] using congrArg (map (Int.castRingHom R)) hZ

/-- **Denominator-cleared cubic identity for `hirschhornP`**: over any commutative
ring `R`, $P(X)^3 E_3^3 = E_1^{12} + 27 X E_3^{12}$. -/
theorem hirschhornP_cube_mul_expand_three (R : Type*) [CommRing R] :
    hirschhornP R ^ 3 * expand 3 (by decide) (pentagonalSeries R) ^ 3 =
      pentagonalSeries R ^ 12 + 27 • (X * expand 3 (by decide) (pentagonalSeries R) ^ 12) := by
  have h9 : expand 9 (by decide) (pentagonalSeries R) =
      expand 3 (by decide) (expand 3 (by decide) (pentagonalSeries R)) :=
    expand_mul 3 (by decide) 3 (by decide) (pentagonalSeries R)
  have hLHS : expand 3 (by decide)
      (hirschhornP R ^ 3 * expand 3 (by decide) (pentagonalSeries R) ^ 3 -
        27 • (X * expand 3 (by decide) (pentagonalSeries R) ^ 12)) =
      expand 3 (by decide) (pentagonalSeries R ^ 12) := by
    rw [map_sub, map_mul, map_pow, map_pow, ← h9, map_nsmul, map_mul, expand_X, map_pow,
      ← h9, map_pow, expand_three_hirschhornP_cube_mul_expand_nine R]
  have hd := congrArg (dissect 3 0) hLHS
  rw [dissect_expand_zero, dissect_expand_zero] at hd
  exact sub_eq_iff_eq_add.mp hd

/-- **Unit-inverse cubic identity for `hirschhornP`**: over any field `K`,
$P(X)^3 = E_1^{12} (E_3^3)^{-1} + 27 X E_3^9$. -/
theorem hirschhornP_cube_eq_mul_inv_add (K : Type*) [Field K] :
    hirschhornP K ^ 3 =
      pentagonalSeries K ^ 12 * (expand 3 (by decide) (pentagonalSeries K) ^ 3)⁻¹ +
        27 • (X * expand 3 (by decide) (pentagonalSeries K) ^ 9) := by
  set E3 := expand 3 (by decide) (pentagonalSeries K)
  have hcc : constantCoeff (E3 ^ 3) ≠ 0 := by
    rw [map_pow, constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply]
    have h0 : pentagonal 0 = 0 := by rw [pentagonal_def]; rfl
    rw [← h0, coeff_pentagonalSeries_pentagonal]; simp
  have hinv := PowerSeries.mul_inv_cancel (E3 ^ 3) hcc
  have hmul := congrArg (· * (E3 ^ 3)⁻¹) (hirschhornP_cube_mul_expand_three K)
  have hpow : E3 ^ 12 * (E3 ^ 3)⁻¹ = E3 ^ 9 := by
    rw [show (12 : ℕ) = 9 + 3 from rfl, pow_add, mul_assoc, hinv, mul_one]
  rw [mul_assoc, hinv, mul_one, add_mul, smul_mul_assoc, mul_assoc X, hpow] at hmul
  exact hmul

end CubicIdentity

end PowerSeriesPart

section LaurentSeriesPart

open LaurentSeries

open scoped PowerSeries

/-! ### Part 2: Indeterminate `qVar`, the Huffing Operator $H_3$, and $3$-Dissection Bridges -/

section QVar

/-- The formal Laurent indeterminate $q = X \in R(\!(X)\!)$, defined as `HahnSeries.single 1 1`. -/
noncomputable def qVar (R : Type*) [Semiring R] : R⸨X⸩ := HahnSeries.single 1 1

/-- Unfolding lemma for `qVar`. -/
lemma qVar_def (R : Type*) [Semiring R] : qVar R = HahnSeries.single 1 1 := by rfl

/-- Natural powers of `qVar`: `qVar R ^ n = HahnSeries.single n 1`. -/
lemma qVar_pow {R : Type*} [Semiring R] (n : ℕ) : qVar R ^ n = HahnSeries.single (n : ℤ) 1 := by
  rw [qVar_def, ← RatFunc.single_one_eq_pow]

/-- Coercion of `PowerSeries.X` to `R⸨X⸩` equals `qVar R`. -/
lemma coe_X {R : Type*} [Semiring R] : ((PowerSeries.X : R⟦X⟧) : R⸨X⸩) = qVar R :=
  HahnSeries.ofPowerSeries_X

/-- Coercion of `PowerSeries.X ^ n` to `R⸨X⸩` equals `qVar R ^ n`. -/
lemma coe_X_pow {R : Type*} [Semiring R] (n : ℕ) :
    (((PowerSeries.X : R⟦X⟧) ^ n : R⟦X⟧) : R⸨X⸩) = qVar R ^ n := by
  rw [PowerSeries.coe_pow, coe_X]

/-- `qVar R` is nonzero over any nontrivial semiring `R`. -/
lemma qVar_ne_zero {R : Type*} [Semiring R] [Nontrivial R] : qVar R ≠ 0 :=
  HahnSeries.single_ne_zero one_ne_zero

/-- The order of `qVar R` is `1` over any nontrivial semiring `R`. -/
@[simp] lemma order_qVar {R : Type*} [Semiring R] [Nontrivial R] : (qVar R).order = 1 :=
  HahnSeries.order_single one_ne_zero

/-- Integer powers of `qVar` over a field `K`:
`qVar K ^ z = HahnSeries.single z 1`. -/
lemma qVar_zpow {K : Type*} [Field K] (z : ℤ) : qVar K ^ z = HahnSeries.single z 1 := by
  rw [qVar_def, ← RatFunc.single_zpow]

/-- The inverse of `qVar K` is `HahnSeries.single (-1) 1`. -/
lemma qVar_inv {K : Type*} [Field K] : (qVar K)⁻¹ = HahnSeries.single (-1 : ℤ) 1 := by
  simpa using qVar_zpow (-1)

/-- Coercion from `K⟦X⟧` to `K⸨X⸩` commutes with inversion on power-series units. -/
theorem coe_inv_of_constantCoeff_ne_zero {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : PowerSeries.constantCoeff f ≠ 0) : ((f⁻¹ : K⟦X⟧) : K⸨X⸩) = (f : K⸨X⸩)⁻¹ := by
  have hmul : (f : K⸨X⸩) * ((f⁻¹ : K⟦X⟧) : K⸨X⸩) = 1 := by
    rw [← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel f hf, PowerSeries.coe_one]
  have hf0 : (f : K⸨X⸩) ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hmul)
  exact mul_left_cancel₀ hf0 (hmul.trans (mul_inv_cancel₀ hf0).symm)

end QVar

section HuffingThree

/-- The $3$-adic Huffing operator $H_3(\sum_n a(n) q^n) = \sum_n a(3n) q^{3n}$ as an $R$-linear
endomorphism of `R⸨X⸩`. -/
noncomputable def huffingThree {R : Type*} [Semiring R] : R⸨X⸩ →ₗ[R] R⸨X⸩ where
  toFun f := HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ if 3 ∣ n then f.coeff n else 0)
    ⟨f.order, fun _ hn ↦ HahnSeries.order_le_of_coeff_ne_zero fun h0 ↦
      (Function.mem_support.mp hn) (by simp [h0])⟩
  map_add' f g := by
    ext n
    change (if 3 ∣ n then (f + g).coeff n else 0) =
      (if 3 ∣ n then f.coeff n else 0) + (if 3 ∣ n then g.coeff n else 0)
    rw [HahnSeries.coeff_add]; split_ifs <;> simp
  map_smul' c f := by
    ext n
    change (if 3 ∣ n then (c • f).coeff n else 0) = c • (if 3 ∣ n then f.coeff n else 0)
    rw [HahnSeries.coeff_smul]; split_ifs <;> simp

/-- Defining formula for `huffingThree`. -/
lemma huffingThree_def {R : Type*} [Semiring R] (f : R⸨X⸩) :
    huffingThree f = HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ if 3 ∣ n then f.coeff n else 0)
      ⟨f.order, fun _ hn ↦ HahnSeries.order_le_of_coeff_ne_zero fun h0 ↦
        (Function.mem_support.mp hn) (by simp [h0])⟩ := by rfl

@[simp, grind =] lemma coeff_huffingThree {R : Type*} [Semiring R] (f : R⸨X⸩) (n : ℤ) :
    (huffingThree f).coeff n = if 3 ∣ n then f.coeff n else 0 := by rfl

private lemma support_huffingThree_subset {R : Type*} [Semiring R] (f : R⸨X⸩) :
    (huffingThree f).support ⊆ f.support := fun n hn ↦ by
  rw [HahnSeries.mem_support] at hn ⊢; rw [coeff_huffingThree] at hn
  exact fun h0 ↦ hn (by simp [h0])

@[simp, grind =] lemma huffingThree_one {R : Type*} [Semiring R] : huffingThree (1 : R⸨X⸩) = 1 := by
  ext n; rw [coeff_huffingThree, HahnSeries.coeff_one]; by_cases hn : n = 0 <;> simp [hn]

lemma huffingThree_C {R : Type*} [Semiring R] (c : R) :
    huffingThree (HahnSeries.C c : R⸨X⸩) = HahnSeries.C c := by
  ext n; rw [coeff_huffingThree, HahnSeries.C_apply]; by_cases hn : n = 0 <;> simp [hn]

@[simp] lemma huffingThree_natCast {R : Type*} [Semiring R] (n : ℕ) :
    huffingThree (n : R⸨X⸩) = (n : R⸨X⸩) := by
  rw [← map_natCast (HahnSeries.C : R →+* R⸨X⸩) n, huffingThree_C]

@[simp] lemma huffingThree_ofNat {R : Type*} [Semiring R] (n : ℕ) [n.AtLeastTwo] :
    huffingThree (ofNat(n) : R⸨X⸩) = ofNat(n) := huffingThree_natCast n

@[simp] lemma huffingThree_intCast {R : Type*} [Ring R] (z : ℤ) :
    huffingThree (z : R⸨X⸩) = (z : R⸨X⸩) := by
  rw [← map_intCast (HahnSeries.C : R →+* R⸨X⸩) z, huffingThree_C]

@[simp] lemma huffingThree_idem {R : Type*} [Semiring R] (f : R⸨X⸩) :
    huffingThree (huffingThree f) = huffingThree f := by
  ext n; rw [coeff_huffingThree, coeff_huffingThree]; split_ifs <;> rfl

/-- Fixed-point characterization: `huffingThree f = f` when `f` vanishes outside multiples of
`3`. -/
lemma huffingThree_eq_self_of_supp_three_dvd {R : Type*} [Semiring R] {f : R⸨X⸩}
    (hf : ∀ n : ℤ, ¬ (3 ∣ n) → f.coeff n = 0) : huffingThree f = f := by
  ext n
  rw [coeff_huffingThree]
  split_ifs with hn
  · rfl
  · exact (hf n hn).symm

/-- Kernel characterization: `huffingThree f = 0` when `f` vanishes on multiples of `3`. -/
lemma huffingThree_eq_zero_of_supp_not_three_dvd {R : Type*} [Semiring R] {f : R⸨X⸩}
    (hf : ∀ n : ℤ, 3 ∣ n → f.coeff n = 0) : huffingThree f = 0 := by
  ext n
  rw [coeff_huffingThree, HahnSeries.coeff_zero]
  split_ifs with hn
  · exact hf n hn
  · rfl

/-- **Left $3$-series pull-out law**: if `g` is supported on exponents divisible by `3`, then
$H_3(g f) = g H_3(f)$. -/
theorem huffingThree_mul_of_left_three_dvd {R : Type*} [CommSemiring R] {g : R⸨X⸩}
    (hg : ∀ n : ℤ, ¬ (3 ∣ n) → g.coeff n = 0) (f : R⸨X⸩) :
    huffingThree (g * f) = g * huffingThree f := by
  ext n
  rw [coeff_huffingThree,
    HahnSeries.coeff_mul_right' f.isPWO_support (support_huffingThree_subset f)]
  by_cases hn : 3 ∣ n
  · simp only [hn, ↓reduceIte, HahnSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
    have hi : 3 ∣ ij.1 := by by_contra hnd; exact hij.1 (hg ij.1 hnd)
    have hj : 3 ∣ ij.2 := by obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hi; exact ⟨a - b, by omega⟩
    simp [coeff_huffingThree, hj]
  · simp only [hn, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
    have hi : 3 ∣ ij.1 := by by_contra hnd; exact hij.1 (hg ij.1 hnd)
    have hj : ¬ (3 ∣ ij.2) := fun ⟨c, hc⟩ ↦ hn (by obtain ⟨b, hb⟩ := hi; exact ⟨b + c, by omega⟩)
    simp [coeff_huffingThree, hj]

/-- **Right $3$-series pull-out law**: if `g` is supported on exponents divisible by `3`, then
$H_3(f g) = H_3(f) g$. -/
theorem huffingThree_mul_of_right_three_dvd {R : Type*} [CommSemiring R] {g : R⸨X⸩}
    (hg : ∀ n : ℤ, ¬ (3 ∣ n) → g.coeff n = 0) (f : R⸨X⸩) :
    huffingThree (f * g) = huffingThree f * g := by
  rw [mul_comm f g, huffingThree_mul_of_left_three_dvd hg, mul_comm]

end HuffingThree

/-! ### Predicate `SuppThreeDvd` and Closure Properties -/

section SuppThreeDvd

/-- Predicate that a Laurent series `g : R⸨X⸩` is supported on exponents divisible by `3`. -/
def SuppThreeDvd {R : Type*} [Zero R] (g : R⸨X⸩) : Prop :=
  ∀ n : ℤ, ¬ (3 ∣ n) → g.coeff n = 0

/-- Unfolding equivalence for `SuppThreeDvd`. -/
lemma suppThreeDvd_def {R : Type*} [Zero R] {g : R⸨X⸩} :
    SuppThreeDvd g ↔ ∀ n : ℤ, ¬ (3 ∣ n) → g.coeff n = 0 := by exact Iff.rfl

/-- Fixed-point equivalence `huffingThree f = f ↔ SuppThreeDvd f`. -/
lemma huffingThree_eq_self_iff {R : Type*} [Semiring R] {f : R⸨X⸩} :
    huffingThree f = f ↔ SuppThreeDvd f := by
  exact ⟨fun h n hn ↦ by rw [← h, coeff_huffingThree, ite_eq_right hn],
    huffingThree_eq_self_of_supp_three_dvd⟩

@[simp] lemma suppThreeDvd_zero {R : Type*} [Zero R] : SuppThreeDvd (0 : R⸨X⸩) := by
  intro _ _
  rfl

@[simp] lemma suppThreeDvd_one {R : Type*} [Semiring R] : SuppThreeDvd (1 : R⸨X⸩) :=
  huffingThree_eq_self_iff.mp huffingThree_one

lemma suppThreeDvd_C {R : Type*} [Semiring R] (c : R) :
    SuppThreeDvd (HahnSeries.C c : R⸨X⸩) := huffingThree_eq_self_iff.mp (huffingThree_C c)

lemma suppThreeDvd_natCast {R : Type*} [Semiring R] (n : ℕ) : SuppThreeDvd (n : R⸨X⸩) :=
  huffingThree_eq_self_iff.mp (huffingThree_natCast n)

lemma suppThreeDvd_ofNat {R : Type*} [Semiring R] (n : ℕ) [n.AtLeastTwo] :
    SuppThreeDvd (ofNat(n) : R⸨X⸩) := huffingThree_eq_self_iff.mp (huffingThree_ofNat n)

lemma suppThreeDvd_intCast {R : Type*} [Ring R] (z : ℤ) : SuppThreeDvd (z : R⸨X⸩) :=
  huffingThree_eq_self_iff.mp (huffingThree_intCast z)

@[simp] lemma suppThreeDvd_huffingThree {R : Type*} [Semiring R] (f : R⸨X⸩) :
    SuppThreeDvd (huffingThree f) := huffingThree_eq_self_iff.mp (huffingThree_idem f)

lemma suppThreeDvd_single {R : Type*} [Zero R] {m : ℤ} (hm : 3 ∣ m) (r : R) :
    SuppThreeDvd (HahnSeries.single m r) := by
  intro _ hn
  exact HahnSeries.coeff_single_of_ne fun h ↦ hn (h ▸ hm)

lemma suppThreeDvd_qVar_pow_three_mul {R : Type*} [Semiring R] (m : ℕ) :
    SuppThreeDvd (qVar R ^ (3 * m)) := by
  rw [qVar_pow]; exact suppThreeDvd_single ⟨m, by push_cast; ring⟩ 1

lemma suppThreeDvd_qVar_zpow_three_mul {K : Type*} [Field K] (z : ℤ) :
    SuppThreeDvd (qVar K ^ (3 * z)) := by
  rw [qVar_zpow]; exact suppThreeDvd_single ⟨z, rfl⟩ 1

/-- Any expanded power series `expand k hk p` with `3 ∣ k` coerces to a $3$-series in `R⸨X⸩`. -/
lemma suppThreeDvd_coe_expand {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0) (hdvd : 3 ∣ k)
    (p : R⟦X⟧) : SuppThreeDvd ((PowerSeries.expand k hk p : R⟦X⟧) : R⸨X⸩) := by
  intro n hn; rw [PowerSeries.coeff_coe]; split_ifs with hneg; · rfl
  refine PowerSeries.coeff_expand_of_not_dvd k hk p fun hkd ↦ hn ?_
  obtain ⟨m, hm⟩ := hdvd.trans hkd
  have hn_eq : n = (n.natAbs : ℤ) := Int.eq_natAbs_of_nonneg (not_lt.mp hneg)
  exact ⟨m, by rw [hn_eq, hm]; push_cast; rfl⟩

/-- Specialization of `suppThreeDvd_coe_expand` to `3 * m`. -/
lemma suppThreeDvd_coe_expand_three_mul {R : Type*} [CommRing R] {m : ℕ} (hm : 3 * m ≠ 0)
    (p : R⟦X⟧) : SuppThreeDvd ((PowerSeries.expand (3 * m) hm p : R⟦X⟧) : R⸨X⸩) :=
  suppThreeDvd_coe_expand hm (dvd_mul_right 3 m) p

namespace SuppThreeDvd

lemma add {R : Type*} [AddMonoid R] {f g : R⸨X⸩} (hf : SuppThreeDvd f) (hg : SuppThreeDvd g) :
    SuppThreeDvd (f + g) := fun n hn ↦ by rw [HahnSeries.coeff_add, hf n hn, hg n hn, add_zero]

lemma neg {R : Type*} [AddGroup R] {f : R⸨X⸩} (hf : SuppThreeDvd f) :
    SuppThreeDvd (-f) := fun n hn ↦ by simp [hf n hn]

lemma sub {R : Type*} [AddGroup R] {f g : R⸨X⸩} (hf : SuppThreeDvd f) (hg : SuppThreeDvd g) :
    SuppThreeDvd (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma smul {R : Type*} [Semiring R] (c : R) {f : R⸨X⸩} (hf : SuppThreeDvd f) :
    SuppThreeDvd (c • f) := fun n hn ↦ by rw [HahnSeries.coeff_smul, hf n hn, smul_zero]

lemma mul {R : Type*} [CommSemiring R] {f g : R⸨X⸩} (hf : SuppThreeDvd f) (hg : SuppThreeDvd g) :
    SuppThreeDvd (f * g) := by
  rw [← huffingThree_eq_self_iff, huffingThree_mul_of_left_three_dvd hf,
    huffingThree_eq_self_iff.mpr hg]

lemma pow {R : Type*} [CommSemiring R] {f : R⸨X⸩} (hf : SuppThreeDvd f) :
    ∀ n : ℕ, SuppThreeDvd (f ^ n)
  | 0 => by rw [pow_zero]; exact suppThreeDvd_one
  | n + 1 => by rw [pow_succ]; exact (hf.pow n).mul hf

lemma inv {K : Type*} [Field K] {g : K⸨X⸩} (hg : SuppThreeDvd g) : SuppThreeDvd g⁻¹ := by
  by_cases hg0 : g = 0; · rw [hg0, inv_zero]; exact suppThreeDvd_zero
  rw [← huffingThree_eq_self_iff]; refine mul_left_cancel₀ hg0 ?_
  rw [← huffingThree_mul_of_left_three_dvd hg, mul_inv_cancel₀ hg0, huffingThree_one]

lemma div {K : Type*} [Field K] {a b : K⸨X⸩} (ha : SuppThreeDvd a) (hb : SuppThreeDvd b) :
    SuppThreeDvd (a / b) := by rw [div_eq_mul_inv]; exact ha.mul hb.inv

lemma zpow {K : Type*} [Field K] {g : K⸨X⸩} (hg : SuppThreeDvd g) (z : ℤ) :
    SuppThreeDvd (g ^ z) := by
  cases z with
  | ofNat n => simpa using hg.pow n
  | negSucc n => rw [zpow_negSucc]; exact (hg.pow (n + 1)).inv

lemma huffingThree_mul_left {R : Type*} [CommSemiring R] {g : R⸨X⸩} (hg : SuppThreeDvd g)
    (f : R⸨X⸩) : huffingThree (g * f) = g * huffingThree f :=
  huffingThree_mul_of_left_three_dvd hg f

lemma huffingThree_mul_right {R : Type*} [CommSemiring R] {g : R⸨X⸩} (hg : SuppThreeDvd g)
    (f : R⸨X⸩) : huffingThree (f * g) = huffingThree f * g :=
  huffingThree_mul_of_right_three_dvd hg f

end SuppThreeDvd

/-- If `g` is supported on exponents divisible by `3` and `¬ (3 ∣ r)`, then
`huffingThree (single r c * g) = 0`. -/
lemma huffingThree_single_mul_eq_zero_of_suppThreeDvd {R : Type*} [Semiring R] {r : ℤ}
    (hr : ¬ (3 ∣ r)) (c : R) {g : R⸨X⸩} (hg : SuppThreeDvd g) :
    huffingThree (HahnSeries.single r c * g) = 0 := by
  refine huffingThree_eq_zero_of_supp_not_three_dvd fun n hn ↦ ?_
  rw [HahnSeries.coeff_single_mul, hg (n - r) fun hd ↦ hr ?_, mul_zero]
  obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hd; exact ⟨a - b, by omega⟩

end SuppThreeDvd

/-! ### Shifted $3$-Dissection Bridges and Expand Injectivity -/

section DissectionBridges

/-- Injectivity of `f ↦ (expand m hm f : R⸨X⸩)` for `m ≠ 0`. -/
theorem ofPowerSeries_expand_injective {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    Function.Injective fun f : R⟦X⟧ ↦ ((PowerSeries.expand m hm f : R⟦X⟧) : R⸨X⸩) := by
  intro f g hfg
  have hexp : PowerSeries.expand m hm f = PowerSeries.expand m hm g :=
    HahnSeries.ofPowerSeries_injective hfg
  ext n; simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (m * n)) hexp

/-- Un-shifted $3$-dissection bridge: $H_3(f) = (\mathrm{dissect}_{3, 0} f)(q^3)$. -/
theorem huffingThree_coe {R : Type*} [CommRing R] (f : R⟦X⟧) :
    huffingThree (f : R⸨X⸩) =
      ((PowerSeries.expand 3 (by decide) (PowerSeries.dissect 3 0 f) : R⟦X⟧) : R⸨X⸩) := by
  ext n; rw [coeff_huffingThree, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hn : 3 ∣ n
  · simp only [hn, ↓reduceIte]
    by_cases hneg : n < 0
    · simp [hneg]
    · simp only [hneg, ↓reduceIte]
      obtain ⟨z, rfl⟩ := hn
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
      rw [show ((3 : ℤ) * (m : ℤ)).natAbs = 3 * m by omega, PowerSeries.coeff_expand_mul,
        PowerSeries.coeff_dissect, add_zero]
  · simp only [hn, ↓reduceIte]
    by_cases hneg : n < 0
    · simp [hneg]
    · simp only [hneg, ↓reduceIte]
      refine (PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ fun ⟨m, hm⟩ ↦ hn ?_).symm
      have hn_eq : n = (n.natAbs : ℤ) := Int.eq_natAbs_of_nonneg (not_lt.mp hneg)
      exact ⟨m, by rw [hn_eq, hm]; push_cast; rfl⟩

/-- Shifted $3$-dissection bridge for $q f(q)$:
$H_3(q f(q)) = q^3 (\mathrm{dissect}_{3, 2} f)(q^3)$. -/
theorem huffingThree_qVar_mul_coe {R : Type*} [CommRing R] (f : R⟦X⟧) :
    huffingThree (qVar R * (f : R⸨X⸩)) =
      qVar R ^ 3 *
        ((PowerSeries.expand 3 (by decide) (PowerSeries.dissect 3 2 f) : R⟦X⟧) : R⸨X⸩) := by
  have hd : PowerSeries.dissect 3 0 (PowerSeries.X * f) =
      PowerSeries.X * PowerSeries.dissect 3 2 f := by
    ext n; cases n with
    | zero => simp [PowerSeries.coeff_dissect]
    | succ m =>
      rw [PowerSeries.coeff_dissect, add_zero,
        show 3 * (m + 1) = (3 * m + 2) + 1 by ring, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_dissect]
  rw [← coe_X, ← PowerSeries.coe_mul, huffingThree_coe, hd, map_mul, PowerSeries.expand_X,
    PowerSeries.coe_mul, PowerSeries.coe_pow, coe_X]

/-- Shifted $3$-dissection bridge for $q^2 f(q)$:
$H_3(q^2 f(q)) = q^3 (\mathrm{dissect}_{3, 1} f)(q^3)$. -/
theorem huffingThree_qVar_sq_mul_coe {R : Type*} [CommRing R] (f : R⟦X⟧) :
    huffingThree (qVar R ^ 2 * (f : R⸨X⸩)) =
      qVar R ^ 3 *
        ((PowerSeries.expand 3 (by decide) (PowerSeries.dissect 3 1 f) : R⟦X⟧) : R⸨X⸩) := by
  have hd : PowerSeries.dissect 3 0 (PowerSeries.X ^ 2 * f) =
      PowerSeries.X * PowerSeries.dissect 3 1 f := by
    ext n; cases n with
    | zero => simp [PowerSeries.coeff_dissect, sq, mul_assoc]
    | succ m =>
      rw [PowerSeries.coeff_dissect, add_zero, sq, mul_assoc,
        show 3 * (m + 1) = ((3 * m + 1) + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_dissect]
  rw [← coe_X_pow, ← PowerSeries.coe_mul, huffingThree_coe, hd, map_mul, PowerSeries.expand_X,
    PowerSeries.coe_mul, PowerSeries.coe_pow, coe_X]

/-- Shifted $3$-dissection bridge for $q^7 f(q)$:
$H_3(q^7 f(q)) = q^9 (\mathrm{dissect}_{3, 2} f)(q^3)$. -/
theorem huffingThree_qVar_pow_seven_mul_coe {R : Type*} [CommRing R] (f : R⟦X⟧) :
    huffingThree (qVar R ^ 7 * (f : R⸨X⸩)) =
      qVar R ^ 9 *
        ((PowerSeries.expand 3 (by decide) (PowerSeries.dissect 3 2 f) : R⟦X⟧) : R⸨X⸩) := by
  rw [show qVar R ^ 7 * (f : R⸨X⸩) = qVar R ^ 6 * (qVar R * (f : R⸨X⸩)) by ring,
    (suppThreeDvd_qVar_pow_three_mul 2).huffingThree_mul_left, huffingThree_qVar_mul_coe]
  ring

/-- Shifted $3$-dissection bridge for $q^{-1} f(q)$ over a field `K`:
$H_3(q^{-1} f(q)) = (\mathrm{dissect}_{3, 1} f)(q^3)$. -/
theorem huffingThree_qVar_inv_mul_coe {K : Type*} [Field K] (f : K⟦X⟧) :
    huffingThree ((qVar K)⁻¹ * (f : K⸨X⸩)) =
      ((PowerSeries.expand 3 (by decide) (PowerSeries.dissect 3 1 f) : K⟦X⟧) : K⸨X⸩) := by
  have hq : qVar K ≠ 0 := qVar_ne_zero
  have hsplit : (qVar K)⁻¹ * (f : K⸨X⸩) = (qVar K ^ 3)⁻¹ * (qVar K ^ 2 * (f : K⸨X⸩)) := by
    field_simp
  rw [hsplit, (suppThreeDvd_qVar_pow_three_mul 1).inv.huffingThree_mul_left,
    huffingThree_qVar_sq_mul_coe, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hq), one_mul]

end DissectionBridges

/-! ### Part 3: Modular Series $\zeta$ and $T$, the Modular Equation, and Initial $H_3$ Values -/

section ModularSeries

/-- The modular Laurent series $\zeta(q) = \frac{E_1^3}{q E_9^3}$ in `K⸨X⸩`. -/
noncomputable def zetaMod (K : Type*) [Field K] : K⸨X⸩ :=
  ((PowerSeries.pentagonalSeries K : K⸨X⸩) ^ 3) /
    (qVar K *
      ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^ 3)

/-- Unfolding lemma for `zetaMod`. -/
lemma zetaMod_def (K : Type*) [Field K] :
    zetaMod K = ((PowerSeries.pentagonalSeries K : K⸨X⸩) ^ 3) /
      (qVar K *
        ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) :
          K⸨X⸩) ^ 3) := by
  rfl

/-- The modular Laurent series $T(q) = \frac{E_3^{12}}{q^3 E_9^{12}}$ in `K⸨X⸩`. -/
noncomputable def modularT (K : Type*) [Field K] : K⸨X⸩ :=
  (((PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^ 12) /
    (qVar K ^ 3 *
      ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^ 12)

/-- Unfolding lemma for `modularT`. -/
lemma modularT_def (K : Type*) [Field K] :
    modularT K =
      (((PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^ 12) /
        (qVar K ^ 3 *
          ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^
            12) := by rfl

private lemma constantCoeff_pentagonalSeries_one (K : Type*) [Field K] :
    PowerSeries.constantCoeff (PowerSeries.pentagonalSeries K) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h0 : pentagonal 0 = 0 := by rw [pentagonal_def]; rfl
  rw [← h0, PowerSeries.coeff_pentagonalSeries_pentagonal]; simp

private lemma coe_ne_zero_of_constantCoeff_ne_zero {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : PowerSeries.constantCoeff f ≠ 0) : (f : K⸨X⸩) ≠ 0 := by
  refine HahnSeries.ne_zero_of_coeff_ne_zero (g := (0 : ℤ)) ?_
  have h0 : (f : K⸨X⸩).coeff 0 = PowerSeries.constantCoeff f := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) f 0
  rwa [h0]

private lemma order_coe_of_constantCoeff_ne_zero {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : PowerSeries.constantCoeff f ≠ 0) : (f : K⸨X⸩).order = 0 := by
  have h0 : (f : K⸨X⸩).coeff 0 ≠ 0 := by
    have hc : (f : K⸨X⸩).coeff 0 = PowerSeries.constantCoeff f := by
      simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) f 0
    rwa [hc]
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  rw [HahnSeries.le_order_iff_forall (coe_ne_zero_of_constantCoeff_ne_zero hf)]
  intro j hj; rw [PowerSeries.coeff_coe, ite_eq_left hj]

private lemma order_inv_laurent {K : Type*} [Field K] {x : K⸨X⸩} (hx : x ≠ 0) :
    x⁻¹.order = -x.order := by
  have hmul : (x * x⁻¹).order = 0 := by rw [mul_inv_cancel₀ hx, HahnSeries.order_one]
  rw [HahnSeries.order_mul hx (inv_ne_zero hx)] at hmul; omega

private lemma coe_pentagonalSeries_ne_zero (K : Type*) [Field K] :
    (PowerSeries.pentagonalSeries K : K⸨X⸩) ≠ 0 :=
  coe_ne_zero_of_constantCoeff_ne_zero
    (by rw [constantCoeff_pentagonalSeries_one]; exact one_ne_zero)

private lemma coe_expand_pentagonalSeries_ne_zero (K : Type*) [Field K] {m : ℕ} (hm : m ≠ 0) :
    ((PowerSeries.expand m hm (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ≠ 0 :=
  coe_ne_zero_of_constantCoeff_ne_zero (by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_pentagonalSeries_one]; exact one_ne_zero)

/-- `zetaMod K` is nonzero in `K⸨X⸩`. -/
theorem zetaMod_ne_zero (K : Type*) [Field K] : zetaMod K ≠ 0 := by
  rw [zetaMod_def]
  exact div_ne_zero (pow_ne_zero 3 (coe_pentagonalSeries_ne_zero K))
    (mul_ne_zero qVar_ne_zero (pow_ne_zero 3 (coe_expand_pentagonalSeries_ne_zero K (by decide))))

/-- `modularT K` is nonzero in `K⸨X⸩`. -/
theorem modularT_ne_zero (K : Type*) [Field K] : modularT K ≠ 0 := by
  rw [modularT_def]
  exact div_ne_zero (pow_ne_zero 12 (coe_expand_pentagonalSeries_ne_zero K (by decide)))
    (mul_ne_zero (pow_ne_zero 3 qVar_ne_zero)
      (pow_ne_zero 12 (coe_expand_pentagonalSeries_ne_zero K (by decide))))

/-- `modularT K` is supported on exponents divisible by `3`. -/
theorem suppThreeDvd_modularT (K : Type*) [Field K] : SuppThreeDvd (modularT K) := by
  rw [modularT_def]
  exact ((suppThreeDvd_coe_expand (by decide) (dvd_refl 3) _).pow 12).div
    ((suppThreeDvd_qVar_pow_three_mul 1).mul
      ((suppThreeDvd_coe_expand (by decide) ⟨3, rfl⟩ _).pow 12))

/-- `(modularT K)⁻¹` is supported on exponents divisible by `3`. -/
theorem suppThreeDvd_modularT_inv (K : Type*) [Field K] : SuppThreeDvd (modularT K)⁻¹ :=
  (suppThreeDvd_modularT K).inv

/-- Every integer power `(modularT K)⁻¹ ^ j` is supported on exponents divisible by `3`. -/
theorem suppThreeDvd_modularT_inv_zpow (K : Type*) [Field K] (j : ℤ) :
    SuppThreeDvd ((modularT K)⁻¹ ^ j) := (suppThreeDvd_modularT_inv K).zpow j

/-- Every natural power `(modularT K)⁻¹ ^ j` is supported on exponents divisible by `3`. -/
theorem suppThreeDvd_modularT_inv_pow (K : Type*) [Field K] (j : ℕ) :
    SuppThreeDvd ((modularT K)⁻¹ ^ j) := (suppThreeDvd_modularT_inv K).pow j

/-- The $q$-adic order of `(modularT K)⁻¹` is `3`. -/
@[simp]
theorem order_modularT_inv (K : Type*) [Field K] : (modularT K)⁻¹.order = 3 := by
  set E3 := ((PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  set E9 := ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  have hE3 : E3.order = 0 := order_coe_of_constantCoeff_ne_zero (by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_pentagonalSeries_one]; exact one_ne_zero)
  have hE9 : E9.order = 0 := order_coe_of_constantCoeff_ne_zero (by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_pentagonalSeries_one]; exact one_ne_zero)
  have hnum_ne : E3 ^ 12 ≠ 0 := pow_ne_zero 12 (coe_expand_pentagonalSeries_ne_zero K (by decide))
  have hden_ne : qVar K ^ 3 * E9 ^ 12 ≠ 0 := mul_ne_zero (pow_ne_zero 3 qVar_ne_zero)
    (pow_ne_zero 12 (coe_expand_pentagonalSeries_ne_zero K (by decide)))
  have hinv_eq : (modularT K)⁻¹ = (qVar K ^ 3 * E9 ^ 12) * (E3 ^ 12)⁻¹ := by
    rw [modularT_def, inv_div, div_eq_mul_inv]
  rw [hinv_eq, HahnSeries.order_mul hden_ne (inv_ne_zero hnum_ne),
    HahnSeries.order_mul (pow_ne_zero 3 qVar_ne_zero)
      (pow_ne_zero 12 (coe_expand_pentagonalSeries_ne_zero K (by decide))),
    order_inv_laurent hnum_ne, HahnSeries.order_pow, HahnSeries.order_pow, HahnSeries.order_pow,
    order_qVar, hE3, hE9]
  simp

/-- Laurent-series division form of Hirschhorn's cubic identity:
$P(q)^3 = \frac{E_1^{12}}{E_3^3} + 27 q E_3^9$ in `K⸨X⸩`. -/
theorem hirschhornP_cube_eq_div_add (K : Type*) [Field K] :
    ((hirschhornP K : K⟦X⟧) : K⸨X⸩) ^ 3 =
      ((PowerSeries.pentagonalSeries K : K⟦X⟧) : K⸨X⸩) ^ 12 /
          (((PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^
            3) +
        27 * (qVar K *
          (((PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^
            9)) := by
  have hmul := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (hirschhornP_cube_mul_expand_three K)
  simp only [map_mul, map_pow, map_add, map_nsmul, HahnSeries.ofPowerSeries_X] at hmul
  set E3 := ((PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  change ((hirschhornP K : K⟦X⟧) : K⸨X⸩) ^ 3 * E3 ^ 3 =
    ((PowerSeries.pentagonalSeries K : K⟦X⟧) : K⸨X⸩) ^ 12 + 27 • (qVar K * E3 ^ 12) at hmul
  have hE3 : E3 ^ 3 ≠ 0 := pow_ne_zero 3 (coe_expand_pentagonalSeries_ne_zero K (by decide))
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hmul
  rw [div_add' _ _ _ hE3, eq_div_iff hE3, hmul]
  ring

/-- Representation $\zeta = \frac{P(q^3)}{q E_9^3} - 3$ in `K⸨X⸩`. -/
theorem zetaMod_eq_hirschhornP_div_sub_three (K : Type*) [Field K] :
    zetaMod K =
      ((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩) /
          (qVar K *
            ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^
              3) - 3 := by
  have hc := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (pentagonalSeries_cube_eq_hirschhornP_sub K)
  simp only [map_pow, map_sub, map_nsmul, map_mul, HahnSeries.ofPowerSeries_X] at hc
  set E9 := ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  change ((PowerSeries.pentagonalSeries K : K⟦X⟧) : K⸨X⸩) ^ 3 =
    ((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩) -
      3 • (qVar K * E9 ^ 3) at hc
  have hden : qVar K * E9 ^ 3 ≠ 0 :=
    mul_ne_zero qVar_ne_zero (pow_ne_zero 3 (coe_expand_pentagonalSeries_ne_zero K (by decide)))
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hc
  rw [zetaMod_def, hc, sub_div, mul_div_cancel_right₀ _ hden]

/-- Quadratic expansion $\zeta^2 = \frac{P(q^3)^2}{q^2 E_9^6} - 6 \frac{P(q^3)}{q E_9^3} + 9$ in
`K⸨X⸩`. -/
theorem zetaMod_sq_eq (K : Type*) [Field K] :
    (zetaMod K) ^ 2 =
      ((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩) ^ 2 /
          (qVar K ^ 2 *
            ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^
              6) -
        6 * (((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩) /
          (qVar K *
            ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^
              3)) + 9 := by
  rw [zetaMod_eq_hirschhornP_div_sub_three K]
  set P3 := ((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩)
  set E9 := ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  have hsq : (P3 / (qVar K * E9 ^ 3)) ^ 2 = P3 ^ 2 / (qVar K ^ 2 * E9 ^ 6) := by
    rw [div_pow]; congr 1; ring
  rw [show (P3 / (qVar K * E9 ^ 3) - 3) ^ 2 =
    (P3 / (qVar K * E9 ^ 3)) ^ 2 - 6 * (P3 / (qVar K * E9 ^ 3)) + 9 by ring, hsq]

/-- Cubic expansion
$\zeta^3 = \frac{P(q^3)^3}{q^3 E_9^9} - 9 \frac{P(q^3)^2}{q^2 E_9^6} + 27 \frac{P(q^3)}{q E_9^3}
- 27$ in `K⸨X⸩`. -/
theorem zetaMod_cube_eq (K : Type*) [Field K] :
    (zetaMod K) ^ 3 =
      ((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩) ^ 3 /
          (qVar K ^ 3 *
            ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^
              9) -
        9 * (((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩) ^ 2 /
          (qVar K ^ 2 *
            ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^
              6)) +
        27 * (((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩) /
          (qVar K *
            ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩) ^
              3)) - 27 := by
  rw [zetaMod_eq_hirschhornP_div_sub_three K]
  set P3 := ((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩)
  set E9 := ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  have hsq : (P3 / (qVar K * E9 ^ 3)) ^ 2 = P3 ^ 2 / (qVar K ^ 2 * E9 ^ 6) := by
    rw [div_pow]; congr 1; ring
  have hcb : (P3 / (qVar K * E9 ^ 3)) ^ 3 = P3 ^ 3 / (qVar K ^ 3 * E9 ^ 9) := by
    rw [div_pow]; congr 1; ring
  rw [show (P3 / (qVar K * E9 ^ 3) - 3) ^ 3 =
    (P3 / (qVar K * E9 ^ 3)) ^ 3 - 9 * (P3 / (qVar K * E9 ^ 3)) ^ 2 +
      27 * (P3 / (qVar K * E9 ^ 3)) - 27 by ring, hcb, hsq]

/-- **Cubic modular equation for $\zeta$ and $T$**: over any field `K`,
$\zeta^3 + 9 \zeta^2 + 27 \zeta - T = 0$. -/
theorem zetaMod_cubic_eq (K : Type*) [Field K] :
    (zetaMod K) ^ 3 + 9 * (zetaMod K) ^ 2 + 27 * zetaMod K - modularT K = 0 := by
  set P3 := ((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩)
  set E3 := ((PowerSeries.expand 3 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  set E9 := ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  set u := P3 / (qVar K * E9 ^ 3)
  have hpoly : (zetaMod K) ^ 3 + 9 * (zetaMod K) ^ 2 + 27 * zetaMod K = u ^ 3 - 27 := by
    rw [zetaMod_eq_hirschhornP_div_sub_three K]; ring
  have hcub := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (expand_three_hirschhornP_cube_mul_expand_nine K)
  simp only [map_sub, map_mul, map_pow, map_nsmul, HahnSeries.ofPowerSeries_X] at hcub
  change P3 ^ 3 * E9 ^ 3 - 27 • (qVar K ^ 3 * E9 ^ 12) = E3 ^ 12 at hcub
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hcub
  have hq : qVar K ≠ 0 := qVar_ne_zero
  have hE9 : E9 ≠ 0 := coe_expand_pentagonalSeries_ne_zero K (by decide)
  have hu3 : u ^ 3 - 27 = modularT K := by
    dsimp only [u]; rw [modularT_def]
    change (P3 / (qVar K * E9 ^ 3)) ^ 3 - 27 = E3 ^ 12 / (qVar K ^ 3 * E9 ^ 12)
    rw [← hcub]; field_simp
  rw [hpoly, hu3, sub_self]

/-- Base case $i = 1$ of the inverse-$\zeta$ recurrence:
$\zeta^{-1} = T^{-1} (27 + 9 \zeta + \zeta^2)$. -/
theorem inv_zetaMod_eq (K : Type*) [Field K] :
    (zetaMod K)⁻¹ = (modularT K)⁻¹ * (27 + 9 * zetaMod K + (zetaMod K) ^ 2) := by
  have hz : zetaMod K ≠ 0 := zetaMod_ne_zero K
  have hT : modularT K ≠ 0 := modularT_ne_zero K
  have hmod : zetaMod K * (27 + 9 * zetaMod K + (zetaMod K) ^ 2) = modularT K := by
    linear_combination zetaMod_cubic_eq K
  field_simp; linear_combination hmod.symm

/-- **Three-term recurrence for $\zeta^{-i}$**: for every integer $i \in \mathbb{Z}$,
$\zeta^{-i} = T^{-1} (27 \zeta^{-(i - 1)} + 9 \zeta^{-(i - 2)} + \zeta^{-(i - 3)})$. -/
theorem inv_zetaMod_zpow_rec (K : Type*) [Field K] (i : ℤ) :
    (zetaMod K)⁻¹ ^ i =
      (modularT K)⁻¹ *
        (27 * (zetaMod K)⁻¹ ^ (i - 1) + 9 * (zetaMod K)⁻¹ ^ (i - 2) +
          (zetaMod K)⁻¹ ^ (i - 3)) := by
  set z := (zetaMod K)⁻¹
  have hz : z ≠ 0 := inv_ne_zero (zetaMod_ne_zero K)
  have hz1 : z * z ^ (i - 1) = z ^ i := by
    rw [← zpow_one_add₀ hz, show 1 + (i - 1) = i by omega]
  have hz2 : zetaMod K * z ^ (i - 1) = z ^ (i - 2) := by
    have h : z⁻¹ * z ^ (i - 1) = z ^ (i - 2) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz, show -1 + (i - 1) = i - 2 by omega]
    simpa [z] using h
  have hz3 : (zetaMod K) ^ 2 * z ^ (i - 1) = z ^ (i - 3) := by
    have h : (z⁻¹) ^ 2 * z ^ (i - 1) = z ^ (i - 3) := by
      rw [inv_pow, ← zpow_neg_coe_of_pos _ (by decide : 0 < 2), ← zpow_add₀ hz,
        show (-(2 : ℕ) : ℤ) + (i - 1) = i - 3 by omega]
    simpa [z] using h
  rw [← hz1, show z * z ^ (i - 1) = (zetaMod K)⁻¹ * z ^ (i - 1) from rfl, inv_zetaMod_eq K,
    show (modularT K)⁻¹ * (27 + 9 * zetaMod K + (zetaMod K) ^ 2) * z ^ (i - 1) =
      (modularT K)⁻¹ *
      (27 * z ^ (i - 1) + 9 * (zetaMod K * z ^ (i - 1)) + (zetaMod K) ^ 2 * z ^ (i - 1)) by ring,
    hz2, hz3]

/-- Huffing evaluation $H_3(\zeta) = -3$ in `K⸨X⸩`. -/
@[simp, grind =]
theorem huffingThree_zetaMod (K : Type*) [Field K] : huffingThree (zetaMod K) = -3 := by
  set P3 := ((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩)
  set E9 := ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  have hv : SuppThreeDvd (P3 / E9 ^ 3) :=
    (suppThreeDvd_coe_expand (by decide) (dvd_refl 3) _).div
      ((suppThreeDvd_coe_expand (by decide) ⟨3, rfl⟩ _).pow 3)
  have h0 : huffingThree (P3 / (qVar K * E9 ^ 3)) = 0 := by
    rw [show P3 / (qVar K * E9 ^ 3) = HahnSeries.single (-1 : ℤ) 1 * (P3 / E9 ^ 3) by
      rw [← qVar_inv, inv_mul_eq_div, div_div, mul_comm (E9 ^ 3)]]
    exact huffingThree_single_mul_eq_zero_of_suppThreeDvd (by decide) 1 hv
  rw [zetaMod_eq_hirschhornP_div_sub_three K, map_sub, h0, huffingThree_ofNat, zero_sub]

/-- Huffing evaluation $H_3(\zeta^2) = 9$ in `K⸨X⸩`. -/
@[simp, grind =]
theorem huffingThree_zetaMod_sq (K : Type*) [Field K] : huffingThree ((zetaMod K) ^ 2) = 9 := by
  set P3 := ((PowerSeries.expand 3 (by decide) (hirschhornP K) : K⟦X⟧) : K⸨X⸩)
  set E9 := ((PowerSeries.expand 9 (by decide) (PowerSeries.pentagonalSeries K) : K⟦X⟧) : K⸨X⸩)
  have hv : SuppThreeDvd (P3 / E9 ^ 3) :=
    (suppThreeDvd_coe_expand (by decide) (dvd_refl 3) _).div
      ((suppThreeDvd_coe_expand (by decide) ⟨3, rfl⟩ _).pow 3)
  have h01 : huffingThree (P3 / (qVar K * E9 ^ 3)) = 0 := by
    rw [show P3 / (qVar K * E9 ^ 3) = HahnSeries.single (-1 : ℤ) 1 * (P3 / E9 ^ 3) by
      rw [← qVar_inv, inv_mul_eq_div, div_div, mul_comm (E9 ^ 3)]]
    exact huffingThree_single_mul_eq_zero_of_suppThreeDvd (by decide) 1 hv
  have h02 : huffingThree (P3 ^ 2 / (qVar K ^ 2 * E9 ^ 6)) = 0 := by
    have hq2 : HahnSeries.single (-2 : ℤ) (1 : K) = (qVar K ^ 2)⁻¹ := by
      rw [← qVar_zpow, zpow_neg, zpow_ofNat]
    rw [show P3 ^ 2 / (qVar K ^ 2 * E9 ^ 6) = HahnSeries.single (-2 : ℤ) 1 * ((P3 / E9 ^ 3) ^ 2) by
      rw [hq2, div_pow, inv_mul_eq_div, div_div, mul_comm ((E9 ^ 3) ^ 2), ← pow_mul]]
    exact huffingThree_single_mul_eq_zero_of_suppThreeDvd (by decide) 1 (hv.pow 2)
  rw [zetaMod_sq_eq K, map_add, map_sub, h02, (suppThreeDvd_ofNat 6).huffingThree_mul_left, h01,
    mul_zero, huffingThree_ofNat, sub_zero, zero_add]

/-- **Three-term recurrence for $H_3(\zeta^{-i})$**: for every integer $i \in \mathbb{Z}$,
$H_3(\zeta^{-i}) = T^{-1} (27 H_3(\zeta^{-(i - 1)}) + 9 H_3(\zeta^{-(i - 2)}) +
H_3(\zeta^{-(i - 3)}))$. -/
theorem huffingThree_inv_zetaMod_zpow_rec (K : Type*) [Field K] (i : ℤ) :
    huffingThree ((zetaMod K)⁻¹ ^ i) =
      (modularT K)⁻¹ * (27 * huffingThree ((zetaMod K)⁻¹ ^ (i - 1)) +
        9 * huffingThree ((zetaMod K)⁻¹ ^ (i - 2)) + huffingThree ((zetaMod K)⁻¹ ^ (i - 3))) := by
  conv_lhs => rw [inv_zetaMod_zpow_rec K i]
  rw [(suppThreeDvd_modularT_inv K).huffingThree_mul_left, map_add, map_add,
    (suppThreeDvd_ofNat 27).huffingThree_mul_left, (suppThreeDvd_ofNat 9).huffingThree_mul_left]

/-- Initial Huffing evaluation $H_3(\zeta^{-1}) = \frac{9}{T}$ in `K⸨X⸩`. -/
@[simp, grind =]
theorem huffingThree_inv_zetaMod (K : Type*) [Field K] :
    huffingThree ((zetaMod K)⁻¹) = 9 / modularT K := by
  have h := huffingThree_inv_zetaMod_zpow_rec K 1
  have hm1 : (zetaMod K)⁻¹ ^ ((1 : ℤ) - 2) = zetaMod K := by
    rw [show (1 : ℤ) - 2 = -1 from rfl, zpow_neg_one, inv_inv]
  have hm2 : (zetaMod K)⁻¹ ^ ((1 : ℤ) - 3) = (zetaMod K) ^ 2 := by
    rw [show (1 : ℤ) - 3 = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  rw [zpow_one, sub_self, zpow_zero, huffingThree_one, hm1, hm2, huffingThree_zetaMod,
    huffingThree_zetaMod_sq] at h
  rw [h, div_eq_mul_inv]; ring

/-- Second Huffing evaluation $H_3(\zeta^{-2}) = \frac{6}{T} + \frac{243}{T^2}$ in `K⸨X⸩`. -/
theorem huffingThree_inv_zetaMod_sq (K : Type*) [Field K] :
    huffingThree ((zetaMod K)⁻¹ ^ 2) = 6 / modularT K + 243 / (modularT K) ^ 2 := by
  have h := huffingThree_inv_zetaMod_zpow_rec K 2
  have hp2 : (zetaMod K)⁻¹ ^ (2 : ℤ) = (zetaMod K)⁻¹ ^ 2 := zpow_ofNat _ 2
  have hp1 : (zetaMod K)⁻¹ ^ ((2 : ℤ) - 1) = (zetaMod K)⁻¹ := by
    rw [show (2 : ℤ) - 1 = 1 from rfl, zpow_one]
  have hp0 : (zetaMod K)⁻¹ ^ ((2 : ℤ) - 2) = 1 := by rw [sub_self, zpow_zero]
  have hm1 : (zetaMod K)⁻¹ ^ ((2 : ℤ) - 3) = zetaMod K := by
    rw [show (2 : ℤ) - 3 = -1 from rfl, zpow_neg_one, inv_inv]
  rw [hp2, hp1, hp0, hm1, huffingThree_inv_zetaMod, huffingThree_one, huffingThree_zetaMod] at h
  rw [h]; simp only [div_eq_mul_inv]; ring

/-- Third Huffing evaluation $H_3(\zeta^{-3}) = \frac{1}{T} + \frac{243}{T^2} + \frac{6561}{T^3}$
in `K⸨X⸩`. -/
theorem huffingThree_inv_zetaMod_cube (K : Type*) [Field K] :
    huffingThree ((zetaMod K)⁻¹ ^ 3) =
      1 / modularT K + 243 / (modularT K) ^ 2 + 6561 / (modularT K) ^ 3 := by
  have h := huffingThree_inv_zetaMod_zpow_rec K 3
  have hp3 : (zetaMod K)⁻¹ ^ (3 : ℤ) = (zetaMod K)⁻¹ ^ 3 := zpow_ofNat _ 3
  have hp2 : (zetaMod K)⁻¹ ^ ((3 : ℤ) - 1) = (zetaMod K)⁻¹ ^ 2 := by
    rw [show (3 : ℤ) - 1 = (2 : ℕ) from rfl, zpow_natCast]
  have hp1 : (zetaMod K)⁻¹ ^ ((3 : ℤ) - 2) = (zetaMod K)⁻¹ := by
    rw [show (3 : ℤ) - 2 = 1 from rfl, zpow_one]
  have hp0 : (zetaMod K)⁻¹ ^ ((3 : ℤ) - 3) = 1 := by rw [sub_self, zpow_zero]
  rw [hp3, hp2, hp1, hp0, huffingThree_inv_zetaMod_sq, huffingThree_inv_zetaMod,
    huffingThree_one] at h
  rw [h]; simp only [div_eq_mul_inv]; ring

end ModularSeries

end LaurentSeriesPart

end Papers.arxiv_2607_11499
