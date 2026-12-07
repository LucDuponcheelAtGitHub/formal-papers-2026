module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Bachraoui, "A $q$-microscope for mock-theta denominator patterns", arXiv:2609.05961
(v1), https://arxiv.org/abs/2609.05961v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.NumberTheory.Supercongruence.QSupercongruence

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite Theta Evaluations and Microscopic $q$-Supercongruences for $\phi$- and $\nu$-Denominators

Formalization of Sections 1, 3, and 4 of Mohamed El Bachraoui,
*"A $q$-microscope for mock-theta denominator patterns"* (`arXiv:2609.05961v1`).

We define the truncated two-parameter basic hypergeometric sums $S_m(q, a)$ and $N_m(q, a)$
attached to the third-order mock theta denominator patterns $(-q^2; q^2)_j$ and $(-q; q^2)_{j+1}$,
their symmetric Laurent polynomial lifts in $a$ and cleared-denominator integer Laurent polynomial
lifts in $(\mathbb{Z}[q, q^{-1}])[a, a^{-1}]$, and their finite theta polynomials. Using the
first-order WZ telescoping recurrences of Sections 3 and 4, we prove the exact finite theta
evaluations at $a = q^{\pm(2m+1)}$ in $\mathbb{Q}(q)$, deduce the equivalent Guo--Zudilin
creative-microscoping divisibilities modulo $(a - q^{2m+1})(1 - a q^{2m+1})$ and the $a = 1$
cyclotomic congruences modulo $\Phi_{2m+1}(q)^2$, and verify the harmless $q = 1$ limits and
small-$m$ specializations.

## Main declarations

* `Papers.arxiv_2609_05961.phiTruncatedTerm`,
  `Papers.arxiv_2609_05961.phiTruncatedSum`,
  `Papers.arxiv_2609_05961.phiTruncatedLaurent`,
  `Papers.arxiv_2609_05961.phiTruncatedIntLaurent`,
  `Papers.arxiv_2609_05961.phiThetaPoly`: truncated $\phi$-denominator series $S_m(q, a)$,
  its summands, Laurent polynomial forms, and finite theta polynomial.
* `Papers.arxiv_2609_05961.nuTruncatedTerm`,
  `Papers.arxiv_2609_05961.nuTruncatedSum`,
  `Papers.arxiv_2609_05961.nuTruncatedLaurent`,
  `Papers.arxiv_2609_05961.nuTruncatedIntLaurent`,
  `Papers.arxiv_2609_05961.nuThetaPoly`: truncated $\nu$-denominator series $N_m(q, a)$,
  its summands, Laurent polynomial forms, and finite theta polynomial.
* `Papers.arxiv_2609_05961.phiTruncatedSum_q_pow_odd`,
  `Papers.arxiv_2609_05961.phiTruncatedSum_q_inv_pow_odd`: exact finite theta evaluation of
  $S_m(q, q^{\pm(2m+1)})$ in $\mathbb{Q}(q)$.
* `Papers.arxiv_2609_05961.microscopeModulus_dvd_phiTruncatedLaurent_sub`,
  `Papers.arxiv_2609_05961.microscopeModulus_dvd_phiTruncatedLaurent_sub_iff`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_phiTruncatedSum_one`: creative-microscoping
  divisibility modulo $(a - q^{2m+1})(1 - a q^{2m+1})$ and $a = 1$ supercongruence modulo
  $\Phi_{2m+1}(q)^2$ for $S_m(q, a)$.
* `Papers.arxiv_2609_05961.nuTruncatedSum_q_pow_odd`,
  `Papers.arxiv_2609_05961.nuTruncatedSum_q_inv_pow_odd`: exact finite theta evaluation of
  $(1 + q^{2m+1}) N_m(q, q^{\pm(2m+1)})$ in $\mathbb{Q}(q)$.
* `Papers.arxiv_2609_05961.microscopeModulus_dvd_nuTruncatedLaurent_sub`,
  `Papers.arxiv_2609_05961.microscopeModulus_dvd_nuTruncatedLaurent_sub_iff`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_nuTruncatedSum_one`: creative-microscoping
  divisibility modulo $(a - q^{2m+1})(1 - a q^{2m+1})$ and $a = 1$ supercongruence modulo
  $\Phi_{2m+1}(q)^2$ for $(1 + q^{2m+1}) N_m(q, a)$.
* `Papers.arxiv_2609_05961.phiThetaPoly_one`,
  `Papers.arxiv_2609_05961.nuThetaPoly_one`,
  `Papers.arxiv_2609_05961.phiTruncatedSum_one`,
  `Papers.arxiv_2609_05961.nuTruncatedSum_one`: evaluation of both sides of Theorems 1 and 2
  to $1$ at $q = 1$.

## Source correspondence

* `q_supercongruences_2color_mock_v3.tex`:
  * `\label{eq:Sa}` (Section 1): `phiTruncatedTerm`, `phiTruncatedSum`, `phiTruncatedLaurent`,
    `phiTruncatedIntLaurent`.
  * `\label{thm:finite-theta}`, `\label{eq:finite-theta}` (Section 1) and
    `\label{sec:proof-phi}`, `\label{eq:L-recurrence}` (Section 3): `phiThetaPoly`,
    `phiTruncatedSum_q_pow_odd`, `phiTruncatedSum_q_inv_pow_odd`.
  * `\label{cor:microS}`, `\label{eq:micro-S}` (Section 1 & Section 3):
    `microscopeModulus_dvd_phiTruncatedLaurent_sub`,
    `microscopeModulus_dvd_phiTruncatedLaurent_sub_iff`,
    `modEqInt_cyclotomic_sq_phiTruncatedSum_one`.
  * `\label{thm:nu-finite-theta}`, `\label{eq:nu-finite-theta}` (Section 1) and
    `\label{sec:proof-nu}`, `\label{eq:nu-L-recurrence}` (Section 4):
    `nuTruncatedTerm`, `nuTruncatedSum`, `nuTruncatedLaurent`, `nuTruncatedIntLaurent`,
    `nuThetaPoly`, `nuTruncatedSum_q_pow_odd`, `nuTruncatedSum_q_inv_pow_odd`.
  * `\label{cor:nu-micro}`, `\label{eq:nu-micro}` (Section 1 & Section 4):
    `microscopeModulus_dvd_nuTruncatedLaurent_sub`,
    `microscopeModulus_dvd_nuTruncatedLaurent_sub_iff`,
    `modEqInt_cyclotomic_sq_nuTruncatedSum_one`.
  * `\label{rem:harmless-limits}` (Section 4): `phiThetaPoly_one`, `nuThetaPoly_one`,
    `phiTruncatedSum_one`, `nuTruncatedSum_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_05961

/-! ### Private Helpers for Rational-Function Nonvanishing, Exponents, and Descent -/

section Helpers

private lemma one_add_ratFunc_X_pow_ne_zero (k : ℕ) :
    (1 + (RatFunc.X : RatFunc ℚ) ^ k) ≠ 0 := by
  have h : (1 + Polynomial.X ^ k : Polynomial ℤ) ≠ 0 := by
    intro h0; have hev := congrArg (Polynomial.eval 1) h0; simp at hev
  simpa [Polynomial.toRatFuncInt_X] using Polynomial.toRatFuncInt_ne_zero h

private lemma one_sub_ratFunc_X_pow_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ k) ≠ 0 := by
  have h : (1 - Polynomial.X ^ k : Polynomial ℤ) ≠ 0 := by
    intro h0; have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) h0
    simp [Polynomial.coeff_one, show k ≠ 0 by omega] at hc
  simpa [Polynomial.toRatFuncInt_X] using Polynomial.toRatFuncInt_ne_zero h

private lemma one_sub_ratFunc_X_zpow_neg_even_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) ≠ 0 := by
  have hpos : (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m)) ≠ 0 :=
    one_sub_ratFunc_X_pow_ne_zero (by omega)
  intro h0; apply hpos
  have hmul : (RatFunc.X : RatFunc ℚ) ^ ((2 * m : ℕ) : ℤ) *
      (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))) = 1 := by
    rw [← zpow_add₀ RatFunc.X_ne_zero]; norm_cast; simp
  calc (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m))
      = (RatFunc.X : RatFunc ℚ) ^ ((2 * m : ℕ) : ℤ) *
          (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))) -
        (RatFunc.X : RatFunc ℚ) ^ ((2 * m : ℕ) : ℤ) := by rw [hmul, zpow_natCast]
    _ = -((RatFunc.X : RatFunc ℚ) ^ ((2 * m : ℕ) : ℤ)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) := by ring
    _ = 0 := by rw [h0, mul_zero]

private lemma qPochhammer_neg_ratFunc_X_sq_ne_zero (j : ℕ) :
    TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) j ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _ h1
  apply one_add_ratFunc_X_pow_ne_zero (2 * (k + 1))
  calc (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * (k + 1)))
      = 1 - (-(RatFunc.X : RatFunc ℚ) ^ 2 * (RatFunc.X ^ 2) ^ k) := by ring
    _ = 0 := sub_eq_zero.mpr h1.symm

private lemma qPochhammer_neg_ratFunc_X_ne_zero (j : ℕ) :
    TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) j ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _ h1
  apply one_add_ratFunc_X_pow_ne_zero (2 * k + 1)
  calc (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * k + 1))
      = 1 - (-(RatFunc.X : RatFunc ℚ) * (RatFunc.X ^ 2) ^ k) := by ring
    _ = 0 := sub_eq_zero.mpr h1.symm

private lemma sum_Icc_neg_succ_eq {M : Type*} [AddCommMonoid M] (f : ℤ → M) (m : ℕ) :
    ∑ r ∈ Finset.Icc (-(↑(m + 1) : ℤ)) ↑(m + 1), f r =
      f (-(↑(m + 1) : ℤ)) + f ↑(m + 1) + ∑ r ∈ Finset.Icc (-(m : ℤ)) m, f r := by
  have hset : Finset.Icc (-(↑(m + 1) : ℤ)) ↑(m + 1) =
      insert (-(↑(m + 1) : ℤ)) (insert ↑(m + 1) (Finset.Icc (-(m : ℤ)) m)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem1 : (-(↑(m + 1) : ℤ)) ∉ insert (↑(m + 1) : ℤ) (Finset.Icc (-(m : ℤ)) m) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hmem2 : (↑(m + 1) : ℤ) ∉ Finset.Icc (-(m : ℤ)) m := by
    simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert hmem1, Finset.sum_insert hmem2, add_assoc]

private lemma neg_one_pow_inv_eq {K : Type*} [Field K] (k : ℕ) :
    ((-1 : K) ^ k)⁻¹ = (-1 : K) ^ k := by
  induction k with | zero => simp | succ k ih => simp [pow_succ, ih]

private lemma neg_one_zpow_neg_natCast {K : Type*} [Field K] (k : ℕ) :
    ((-1 : K) ^ (-(k : ℤ))) = (-1 : K) ^ k := by
  rw [zpow_neg, zpow_natCast, neg_one_pow_inv_eq]

private lemma neg_one_zpow_eq_intCast_natAbs {K : Type*} [Field K] (r : ℤ) :
    (((-1 : ℤ) ^ r.natAbs : ℤ) : K) = (-1 : K) ^ r := by
  rcases Int.natAbs_eq r with hr | hr
  · conv_rhs => rw [hr]
    rw [zpow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · conv_rhs => rw [hr]
    rw [neg_one_zpow_neg_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma sum_Icc_neg_one_zpow {K : Type*} [Field K] (m : ℕ) :
    ∑ r ∈ Finset.Icc (-(m : ℤ)) m, (-1 : K) ^ r = (-1 : K) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_neg_succ_eq, neg_one_zpow_neg_natCast, zpow_natCast, ih, pow_succ]; ring

private lemma mapRingHom_C_laurent {S R : Type*} [CommRing S] [CommRing R]
    (φ : S →+* R) (u : S) :
    AddMonoidAlgebra.mapRingHom ℤ φ (LaurentPolynomial.C u) = LaurentPolynomial.C (φ u) := by
  ext n
  rw [AddMonoidAlgebra.coeff_mapRingHom, LaurentPolynomial.C_apply, LaurentPolynomial.C_apply]
  split_ifs <;> simp

private lemma mapRingHom_T_laurent {S R : Type*} [CommRing S] [CommRing R]
    (φ : S →+* R) (k : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ φ (LaurentPolynomial.T k : LaurentPolynomial S) =
      LaurentPolynomial.T k := by
  ext n
  rw [AddMonoidAlgebra.coeff_mapRingHom, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  split_ifs <;> simp

private lemma toRatFuncInt_qPochhammer (a q : Polynomial ℤ) (m : ℕ) :
    Polynomial.toRatFuncInt (TauCeti.qPochhammer a q m) =
      TauCeti.qPochhammer (Polynomial.toRatFuncInt a) (Polynomial.toRatFuncInt q) m :=
  TauCeti.map_qPochhammer (Polynomial.toRatFuncInt : Polynomial ℤ →+* RatFunc ℚ) a q m

private lemma ratFunc_X_zpow_add (a b : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ a * (RatFunc.X : RatFunc ℚ) ^ b =
      (RatFunc.X : RatFunc ℚ) ^ (a + b) :=
  (zpow_add₀ RatFunc.X_ne_zero a b).symm

private lemma ratFunc_X_mul_inv_pow_odd (m : ℕ) :
    (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1))⁻¹ =
      (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))) := by
  calc (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1))⁻¹
      = (RatFunc.X : RatFunc ℚ) ^ (1 : ℤ) *
          (RatFunc.X : RatFunc ℚ) ^ (-((2 * m + 1 : ℕ) : ℤ)) := by
          rw [zpow_one, ← zpow_natCast, ← zpow_neg]
    _ = (RatFunc.X : RatFunc ℚ) ^ (1 + -((2 * m + 1 : ℕ) : ℤ)) := ratFunc_X_zpow_add _ _
    _ = (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))) := by congr 1; omega

private lemma ratFunc_X_zpow_neg_even_eq_inv (m : ℕ) :
    (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))) = ((RatFunc.X : RatFunc ℚ) ^ (2 * m))⁻¹ := by
  have hm : (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by push_cast; rfl
  rw [zpow_neg, hm, zpow_natCast]

private lemma ratFunc_X_zpow_neg_even_mul_pow_even (m j : ℕ) :
    (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j =
      (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)) + 2 * (j : ℤ)) := by
  rw [← pow_mul, ← zpow_natCast (RatFunc.X : RatFunc ℚ), ratFunc_X_zpow_add,
    Nat.cast_mul, Nat.cast_ofNat]

private lemma ratFunc_X_zpow_neg_even_add_even (m j : ℕ) :
    (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)) + 2 * (j : ℤ)) =
      ((RatFunc.X : RatFunc ℚ) ^ (2 * m))⁻¹ * (RatFunc.X : RatFunc ℚ) ^ (2 * j) := by
  have hj : (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) := by push_cast; rfl
  rw [zpow_add₀ RatFunc.X_ne_zero, ratFunc_X_zpow_neg_even_eq_inv, hj, zpow_natCast]

private lemma qPochhammer_ratFunc_X_zpow_neg_even_top (m : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))))
      (RatFunc.X ^ 2) (m + 1) = 0 := by
  rw [TauCeti.qPochhammer_eq_zero_iff]
  refine ⟨m, Nat.lt_succ_self m, ?_⟩
  rw [ratFunc_X_zpow_neg_even_mul_pow_even]
  have hexp : -(2 * (m : ℤ)) + 2 * (m : ℤ) = 0 := by ring
  rw [hexp, zpow_zero]

private lemma qPochhammer_pow_even_shift (m j : ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m)) *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 2)) (RatFunc.X ^ 2) j =
      TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m)) (RatFunc.X ^ 2) j *
        (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m + 2 * j)) := by
  have hs1 := TauCeti.qPochhammer_succ_left ((RatFunc.X : RatFunc ℚ) ^ (2 * m)) (RatFunc.X ^ 2) j
  have hs2 := TauCeti.qPochhammer_succ ((RatFunc.X : RatFunc ℚ) ^ (2 * m)) (RatFunc.X ^ 2) j
  rw [← pow_add] at hs1; rw [← pow_mul, ← pow_add] at hs2; exact hs1.symm.trans hs2

private lemma qPochhammer_zpow_neg_even_shift {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * ((m - 1 : ℕ) : ℤ))))
          (RatFunc.X ^ 2) j =
      TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) (RatFunc.X ^ 2) j *
        (1 - (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)) + 2 * (j : ℤ))) := by
  have hs1 :=
    TauCeti.qPochhammer_succ_left ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) (RatFunc.X ^ 2) j
  have hs2 :=
    TauCeti.qPochhammer_succ ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) (RatFunc.X ^ 2) j
  have hbase : (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))) * RatFunc.X ^ 2 =
      (RatFunc.X : RatFunc ℚ) ^ (-(2 * ((m - 1 : ℕ) : ℤ))) := by
    rw [← zpow_natCast (RatFunc.X : RatFunc ℚ), ratFunc_X_zpow_add]; congr 1; omega
  rw [hbase] at hs1; rw [ratFunc_X_zpow_neg_even_mul_pow_even] at hs2; exact hs1.symm.trans hs2

private lemma ratFunc_X_pow_odd_unit_ne_inv (m : ℕ) :
    let u : (RatFunc ℚ)ˣ := Units.mk0 ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1))
      (pow_ne_zero _ RatFunc.X_ne_zero)
    (u : RatFunc ℚ) ≠ ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  intro u heq
  have h1 : (u : RatFunc ℚ) =
      LaurentPolynomial.toRatFuncInt (LaurentPolynomial.T ((2 * m + 1 : ℕ) : ℤ)) := by
    rw [LaurentPolynomial.toRatFuncInt_T, zpow_natCast]; rfl
  have h2 : ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      LaurentPolynomial.toRatFuncInt (LaurentPolynomial.T (-((2 * m + 1 : ℕ) : ℤ))) := by
    rw [Units.val_inv_eq_inv_val, LaurentPolynomial.toRatFuncInt_T, zpow_neg, zpow_natCast]; rfl
  rw [h1, h2] at heq
  have hT := LaurentPolynomial.toRatFuncInt_injective heq
  have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff ((2 * m + 1 : ℕ) : ℤ)) hT
  simp only [LaurentPolynomial.T_apply, ↓reduceIte] at hc
  split_ifs at hc with hne
  · omega
  · exact absurd hc one_ne_zero

private lemma modEqInt_cyclotomic_sq_of_intLaurent_lift (m : ℕ)
    {F : LaurentPolynomial (LaurentPolynomial ℤ)} {D : Polynomial ℤ} {A B : RatFunc ℚ}
    (hDcop : IsRelPrime (Polynomial.cyclotomic (2 * m + 1) ℤ) D)
    (hdvdRat : LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.toRatFuncInt F)
    (hAB : A - B = LaurentPolynomial.toRatFuncInt F.evalOne / Polynomial.toRatFuncInt D) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2) A B := by
  have hD0 : D ≠ 0 :=
    fun h0 ↦ (Polynomial.cyclotomic.irreducible (by omega : 1 ≤ 2 * m + 1)).not_isUnit
      ((h0 ▸ hDcop).isUnit_of_dvd (dvd_zero _))
  let uL : (LaurentPolynomial ℤ)ˣ :=
    ⟨LaurentPolynomial.T ((2 * m + 1 : ℕ) : ℤ),
      LaurentPolynomial.T (-((2 * m + 1 : ℕ) : ℤ)),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩
  have huL_val : (uL : LaurentPolynomial ℤ) = LaurentPolynomial.T ((2 * m + 1 : ℕ) : ℤ) := rfl
  have huL_inv : ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-((2 * m + 1 : ℕ) : ℤ)) := rfl
  have huL :
      (uL : LaurentPolynomial ℤ) ≠ ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
    rw [huL_val, huL_inv]; intro heq
    have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff ((2 * m + 1 : ℕ) : ℤ)) heq
    simp only [LaurentPolynomial.T_apply, ↓reduceIte] at hc
    split_ifs at hc with hne
    · omega
    · exact absurd hc one_ne_zero
  have hev (v : (LaurentPolynomial ℤ)ˣ) (P : LaurentPolynomial (LaurentPolynomial ℤ)) :
      LaurentPolynomial.toRatFuncInt
          (LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) v P) =
        LaurentPolynomial.eval₂ (RingHom.id (RatFunc ℚ))
          (Units.map LaurentPolynomial.toRatFuncInt.toMonoidHom v)
          (AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.toRatFuncInt P) := by
    induction P using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | C_mul_T n r =>
      have hz :
          LaurentPolynomial.toRatFuncInt ((v ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
            (LaurentPolynomial.toRatFuncInt (v : LaurentPolynomial ℤ)) ^ n := by
        change ((Units.map LaurentPolynomial.toRatFuncInt.toMonoidHom (v ^ n) :
            (RatFunc ℚ)ˣ) : RatFunc ℚ) =
          (((Units.map LaurentPolynomial.toRatFuncInt.toMonoidHom v :
            (RatFunc ℚ)ˣ) : RatFunc ℚ)) ^ n
        rw [map_zpow, Units.val_zpow_eq_zpow_val]
      simp [map_mul, hz, mapRingHom_C_laurent, mapRingHom_T_laurent]
  have heval_u (v : (LaurentPolynomial ℤ)ˣ)
      (hv : LaurentPolynomial.toRatFuncInt (v : LaurentPolynomial ℤ) =
        (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1) ∨
        LaurentPolynomial.toRatFuncInt (v : LaurentPolynomial ℤ) =
          ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1))⁻¹) :
      LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) v F = 0 := by
    apply LaurentPolynomial.toRatFuncInt_injective; rw [map_zero, hev]
    obtain ⟨G, hG⟩ := hdvdRat
    rw [hG, map_mul, LaurentPolynomial.microscopeModulus_def, map_mul, map_sub, map_sub,
      map_one, map_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C]
    rcases hv with hv1 | hv2
    · have hval : ((Units.map LaurentPolynomial.toRatFuncInt.toMonoidHom v ^ (1 : ℤ) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1) := by simpa using hv1
      rw [hval, RingHom.id_apply, sub_self, zero_mul, zero_mul]
    · have hval : ((Units.map LaurentPolynomial.toRatFuncInt.toMonoidHom v ^ (1 : ℤ) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) = ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1))⁻¹ := by
        simpa using hv2
      rw [hval, RingHom.id_apply, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero),
        sub_self, mul_zero, zero_mul]
  have hdvdF :
      LaurentPolynomial.microscopeModulus (LaurentPolynomial.T ((2 * m + 1 : ℕ) : ℤ)) ∣ F := by
    rw [← huL_val]
    refine (LaurentPolynomial.microscopeModulus_dvd_iff huL F).mpr ⟨?_, ?_⟩
    · exact heval_u uL (Or.inl (by rw [huL_val, LaurentPolynomial.toRatFuncInt_T, zpow_natCast]))
    · refine heval_u uL⁻¹ (Or.inr ?_)
      rw [huL_inv, LaurentPolynomial.toRatFuncInt_T, zpow_neg, zpow_natCast]
  exact RatFunc.modEqInt_cyclotomic_sq_of_microscope (by omega) hD0 hDcop hdvdF hAB

end Helpers

/-! ### Truncated $\phi$-Denominator Series and Finite Theta Polynomial -/

section PhiDefs

/-- The `j`-th summand $\frac{q^{2j+1} (aq, q/a; q^2)_j}{(-q^2; q^2)_j}$ of $S_m(q, a)$
over a field `K`. -/
def phiTruncatedTerm {K : Type*} [Field K] (q a : K) (j : ℕ) : K :=
  q ^ (2 * j + 1) *
    (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
    TauCeti.qPochhammer (-q ^ 2) (q ^ 2) j

/-- Unapplied definitional equation for `phiTruncatedTerm`. -/
theorem phiTruncatedTerm_def {K : Type*} [Field K] (q a : K) (j : ℕ) :
    phiTruncatedTerm q a j =
      q ^ (2 * j + 1) *
        (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
        TauCeti.qPochhammer (-q ^ 2) (q ^ 2) j := by
  rw [phiTruncatedTerm]

/-- At `j = 0`, `phiTruncatedTerm q a 0 = q`. -/
@[simp, grind =]
theorem phiTruncatedTerm_zero {K : Type*} [Field K] (q a : K) :
    phiTruncatedTerm q a 0 = q := by
  simp [phiTruncatedTerm_def]

/-- Inversion symmetry `a ↦ a⁻¹` of `phiTruncatedTerm q a j`. -/
@[simp, grind =]
theorem phiTruncatedTerm_inv {K : Type*} [Field K] (q a : K) (j : ℕ) :
    phiTruncatedTerm q a⁻¹ j = phiTruncatedTerm q a j := by
  rw [phiTruncatedTerm_def, phiTruncatedTerm_def, inv_inv, mul_comm (a⁻¹) q, mul_comm q a,
    mul_comm (TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j)]

/-- Truncated two-parameter basic hypergeometric sum attached to the $\phi$-type denominator
$(-q^2; q^2)_j$:
$$S_m(q, a) := \sum_{j=0}^{m} \frac{q^{2j+1} (a q, q / a; q^2)_j}{(-q^2; q^2)_j}.$$ -/
def phiTruncatedSum {K : Type*} [Field K] (q a : K) (m : ℕ) : K :=
  ∑ j ∈ Finset.range (m + 1), phiTruncatedTerm q a j

/-- Unapplied definitional equation for `phiTruncatedSum`. -/
theorem phiTruncatedSum_def {K : Type*} [Field K] (q a : K) (m : ℕ) :
    phiTruncatedSum q a m =
      ∑ j ∈ Finset.range (m + 1),
        q ^ (2 * j + 1) *
          (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
          TauCeti.qPochhammer (-q ^ 2) (q ^ 2) j := by
  rw [phiTruncatedSum]
  simp only [phiTruncatedTerm_def]

/-- Base evaluation $S_0(q, a) = q$. -/
@[simp, grind =]
theorem phiTruncatedSum_zero {K : Type*} [Field K] (q a : K) :
    phiTruncatedSum q a 0 = q := by
  simp [phiTruncatedSum_def]

/-- Step recurrence decomposing $S_{m+1}(q, a)$ into $S_m(q, a)$ plus its $(m+1)$-st summand. -/
theorem phiTruncatedSum_succ {K : Type*} [Field K] (q a : K) (m : ℕ) :
    phiTruncatedSum q a (m + 1) =
      phiTruncatedSum q a m +
        q ^ (2 * (m + 1) + 1) *
          (TauCeti.qPochhammer (a * q) (q ^ 2) (m + 1) *
            TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) (m + 1)) /
          TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (m + 1) := by
  rw [phiTruncatedSum_def, phiTruncatedSum_def, Finset.sum_range_succ]

/-- Inversion symmetry $S_m(q, a^{-1}) = S_m(q, a)$. -/
theorem phiTruncatedSum_inv {K : Type*} [Field K] (q a : K) (m : ℕ) :
    phiTruncatedSum q a⁻¹ m = phiTruncatedSum q a m := by
  rw [phiTruncatedSum_def, phiTruncatedSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inv_inv, mul_comm (a⁻¹) q, mul_comm q a,
    mul_comm (TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j)]

/-- Symmetric Laurent polynomial lift of $S_m(q, a)$ in $K[a, a^{-1}]$. -/
noncomputable def phiTruncatedLaurent {K : Type*} [Field K] (q : K) (m : ℕ) :
    LaurentPolynomial K :=
  ∑ j ∈ Finset.range (m + 1),
    LaurentPolynomial.C (q ^ (2 * j + 1) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) j) *
      LaurentPolynomial.pairedQPochhammer q (q ^ 2) j

/-- Unapplied definitional equation for `phiTruncatedLaurent`. -/
theorem phiTruncatedLaurent_def {K : Type*} [Field K] (q : K) (m : ℕ) :
    phiTruncatedLaurent q m =
      ∑ j ∈ Finset.range (m + 1),
        LaurentPolynomial.C (q ^ (2 * j + 1) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) j) *
          LaurentPolynomial.pairedQPochhammer q (q ^ 2) j := by
  rw [phiTruncatedLaurent]

/-- At $m = 0$, `phiTruncatedLaurent q 0` is the constant Laurent polynomial `C q`. -/
@[simp, grind =]
theorem phiTruncatedLaurent_zero {K : Type*} [Field K] (q : K) :
    phiTruncatedLaurent q 0 = LaurentPolynomial.C q := by
  simp [phiTruncatedLaurent_def]

/-- `phiTruncatedLaurent q m` is inversion-symmetric (`invert f = f`) in $K[a, a^{-1}]$. -/
theorem isSymmetric_phiTruncatedLaurent {K : Type*} [Field K] (q : K) (m : ℕ) :
    (phiTruncatedLaurent q m).IsSymmetric := by
  rw [phiTruncatedLaurent_def]
  refine LaurentPolynomial.IsSymmetric.sum fun j _ ↦ ?_
  exact (LaurentPolynomial.IsSymmetric.C _).mul
    (LaurentPolynomial.isSymmetric_pairedQPochhammer q (q ^ 2) j)

/-- Evaluating `phiTruncatedLaurent q m` at a unit $u \in K^\times$ recovers $S_m(q, u)$. -/
@[simp, grind =]
theorem eval₂_phiTruncatedLaurent {K : Type*} [Field K] (q : K) (m : ℕ) (u : Kˣ) :
    LaurentPolynomial.eval₂ (RingHom.id K) u (phiTruncatedLaurent q m) =
      phiTruncatedSum q (u : K) m := by
  rw [phiTruncatedLaurent_def, phiTruncatedSum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
    LaurentPolynomial.eval₂_pairedQPochhammer, RingHom.id_apply, RingHom.id_apply,
    Units.val_inv_eq_inv_val, mul_comm q (u : K)]
  ring

/-- Evaluating `phiTruncatedLaurent q m` at $a = 1$ recovers $S_m(q, 1)$. -/
@[simp, grind =]
theorem evalOne_phiTruncatedLaurent {K : Type*} [Field K] (q : K) (m : ℕ) :
    (phiTruncatedLaurent q m).evalOne = phiTruncatedSum q 1 m := by
  simp [LaurentPolynomial.evalOne_apply]

/-- Cleared-denominator integer Laurent polynomial lift of $(-q^2; q^2)_m S_m(q, a)$ in
$(\mathbb{Z}[q, q^{-1}])[a, a^{-1}]$. -/
noncomputable def phiTruncatedIntLaurent (m : ℕ) :
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  let qL : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  ∑ j ∈ Finset.range (m + 1),
    LaurentPolynomial.C
        (qL ^ (2 * j + 1) *
          TauCeti.qPochhammer (-qL ^ 2 * (qL ^ 2) ^ j) (qL ^ 2) (m - j)) *
      LaurentPolynomial.pairedQPochhammer qL (qL ^ 2) j

/-- Unapplied definitional equation for `phiTruncatedIntLaurent`. -/
theorem phiTruncatedIntLaurent_def (m : ℕ) :
    phiTruncatedIntLaurent m =
      let qL : LaurentPolynomial ℤ := LaurentPolynomial.T 1
      ∑ j ∈ Finset.range (m + 1),
        LaurentPolynomial.C
            (qL ^ (2 * j + 1) *
              TauCeti.qPochhammer (-qL ^ 2 * (qL ^ 2) ^ j) (qL ^ 2) (m - j)) *
          LaurentPolynomial.pairedQPochhammer qL (qL ^ 2) j := by
  rw [phiTruncatedIntLaurent]

/-- Mapping `phiTruncatedIntLaurent m` from $(\mathbb{Z}[q, q^{-1}])[a, a^{-1}]$ into
$\mathbb{Q}(q)[a, a^{-1}]$ yields $(-q^2; q^2)_m S_m(q, a)$. -/
theorem map_phiTruncatedIntLaurent (m : ℕ) :
    AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.toRatFuncInt (phiTruncatedIntLaurent m) =
      LaurentPolynomial.C
          (TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) m) *
        phiTruncatedLaurent RatFunc.X m := by
  rw [phiTruncatedIntLaurent_def, phiTruncatedLaurent_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hden : TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) j ≠ 0 :=
    qPochhammer_neg_ratFunc_X_sq_ne_zero j
  have hadd : TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) m =
      TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) j *
        TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2 * (RatFunc.X ^ 2) ^ j)
          (RatFunc.X ^ 2) (m - j) := by
    have hsplit : m = j + (m - j) := (Nat.add_sub_of_le hjm).symm
    conv_lhs => rw [hsplit]
    exact TauCeti.qPochhammer_add _ _ j (m - j)
  have hq2 :
      LaurentPolynomial.toRatFuncInt ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 2) =
        (RatFunc.X : RatFunc ℚ) ^ 2 := by
    rw [sq, map_mul, LaurentPolynomial.toRatFuncInt_T, zpow_one, sq]
  have hq2j :
      LaurentPolynomial.toRatFuncInt
          (((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 2) ^ j) =
        ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j := by
    rw [map_pow (LaurentPolynomial.toRatFuncInt : LaurentPolynomial ℤ →+* RatFunc ℚ), hq2]
  rw [map_mul, mapRingHom_C_laurent, LaurentPolynomial.map_pairedQPochhammer, map_mul, map_pow,
    LaurentPolynomial.toRatFuncInt_T, zpow_one,
    TauCeti.map_qPochhammer LaurentPolynomial.toRatFuncInt, ← mul_assoc, ← map_mul]
  congr 2
  simp only [map_mul, map_neg, hq2, hq2j]
  rw [hadd]; field_simp [hden]

/-- Evaluating `phiTruncatedIntLaurent m` at $a = 1$ and embedding into $\mathbb{Q}(q)$ yields
$(-q^2; q^2)_m S_m(q, 1)$. -/
theorem evalOne_phiTruncatedIntLaurent (m : ℕ) :
    LaurentPolynomial.toRatFuncInt (phiTruncatedIntLaurent m).evalOne =
      TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) m *
        phiTruncatedSum RatFunc.X 1 m := by
  have hcomm := LaurentPolynomial.evalOne_map LaurentPolynomial.toRatFuncInt
    (phiTruncatedIntLaurent m)
  rw [← hcomm, map_phiTruncatedIntLaurent, map_mul, LaurentPolynomial.evalOne_C,
    evalOne_phiTruncatedLaurent]

/-- Finite theta polynomial associated to the $\phi$-type denominator:
$$R_m(q) := (-1)^m q^{2m(m+1)+1} \sum_{r=-m}^{m} (-1)^r q^{-2r^2}.$$ -/
def phiThetaPoly {K : Type*} [Field K] (q : K) (m : ℕ) : K :=
  (-1 : K) ^ m * q ^ (2 * m * (m + 1) + 1) *
    ∑ r ∈ Finset.Icc (-(m : ℤ)) m, (-1 : K) ^ r * q ^ (-2 * r ^ 2)

/-- Unapplied definitional equation for `phiThetaPoly`. -/
theorem phiThetaPoly_def {K : Type*} [Field K] (q : K) (m : ℕ) :
    phiThetaPoly q m =
      (-1 : K) ^ m * q ^ (2 * m * (m + 1) + 1) *
        ∑ r ∈ Finset.Icc (-(m : ℤ)) m, (-1 : K) ^ r * q ^ (-2 * r ^ 2) := by
  rw [phiThetaPoly]

/-- Base evaluation of `phiThetaPoly` at $m = 0$: $R_0(q) = q$. -/
@[simp, grind =]
theorem phiThetaPoly_zero {K : Type*} [Field K] (q : K) :
    phiThetaPoly q 0 = q := by
  simp [phiThetaPoly_def]

/-- First-order linear recurrence satisfied by `phiThetaPoly q m` for $q \ne 0$:
$$R_{m+1}(q) + q^{4(m+1)} R_m(q) = 2 q^{2(m+1)+1}.$$ -/
theorem phiThetaPoly_succ_rec {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (m : ℕ) :
    phiThetaPoly q (m + 1) + q ^ (4 * (m + 1)) * phiThetaPoly q m = 2 * q ^ (2 * (m + 1) + 1) := by
  set Θ : ℕ → K := fun k ↦ ∑ r ∈ Finset.Icc (-(k : ℤ)) k, (-1 : K) ^ r * q ^ (-2 * r ^ 2)
  have hΘ : Θ (m + 1) - Θ m = 2 * (-1 : K) ^ (m + 1) * q ^ (-2 * (↑(m + 1) : ℤ) ^ 2) := by
    dsimp [Θ]; rw [← Nat.cast_add_one, sum_Icc_neg_succ_eq]
    have hsq : (-2 * (-(↑(m + 1) : ℤ)) ^ 2 : ℤ) = -2 * (↑(m + 1) : ℤ) ^ 2 := by ring
    rw [neg_one_zpow_neg_natCast, zpow_natCast, hsq]; ring
  rw [phiThetaPoly_def, phiThetaPoly_def]
  change (-1 : K) ^ (m + 1) * q ^ (2 * (m + 1) * (m + 1 + 1) + 1) * Θ (m + 1) +
      q ^ (4 * (m + 1)) * ((-1 : K) ^ m * q ^ (2 * m * (m + 1) + 1) * Θ m) =
    2 * q ^ (2 * (m + 1) + 1)
  have hpow1 : q ^ (4 * (m + 1)) * q ^ (2 * m * (m + 1) + 1) =
      q ^ (2 * (m + 1) * (m + 1 + 1) + 1) := by rw [← pow_add]; congr 1; ring
  have hsign : (-1 : K) ^ m = -((-1 : K) ^ (m + 1)) := by rw [pow_succ]; ring
  have hsign2 : (-1 : K) ^ (m + 1) * (-1 : K) ^ (m + 1) = 1 := by
    rw [← pow_add, ← two_mul]; simp
  have hpow2 : q ^ (2 * (m + 1) * (m + 1 + 1) + 1) * q ^ (-2 * (↑(m + 1) : ℤ) ^ 2) =
      q ^ (2 * (m + 1) + 1) := by
    rw [← zpow_natCast q, ← zpow_natCast q, ← zpow_add₀ hq]; congr 1; push_cast; ring
  calc (-1 : K) ^ (m + 1) * q ^ (2 * (m + 1) * (m + 1 + 1) + 1) * Θ (m + 1) +
        q ^ (4 * (m + 1)) * ((-1 : K) ^ m * q ^ (2 * m * (m + 1) + 1) * Θ m)
      = (-1 : K) ^ (m + 1) * q ^ (2 * (m + 1) * (m + 1 + 1) + 1) * (Θ (m + 1) - Θ m) := by
          rw [hsign, ← hpow1]; ring
    _ = 2 * ((-1 : K) ^ (m + 1) * (-1 : K) ^ (m + 1)) *
          (q ^ (2 * (m + 1) * (m + 1 + 1) + 1) * q ^ (-2 * (↑(m + 1) : ℤ) ^ 2)) := by
          rw [hΘ]; ring
    _ = 2 * q ^ (2 * (m + 1) + 1) := by rw [hsign2, hpow2, mul_one]

/-- Integer Laurent polynomial representative of `phiThetaPoly` in $\mathbb{Z}[q, q^{-1}]$. -/
noncomputable def phiThetaIntLaurent (m : ℕ) : LaurentPolynomial ℤ :=
  (-1 : LaurentPolynomial ℤ) ^ m * LaurentPolynomial.T (2 * (m : ℤ) * (m + 1) + 1) *
    ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
      LaurentPolynomial.C ((-1 : ℤ) ^ r.natAbs) * LaurentPolynomial.T (-2 * r ^ 2)

/-- Unapplied definitional equation for `phiThetaIntLaurent`. -/
theorem phiThetaIntLaurent_def (m : ℕ) :
    phiThetaIntLaurent m =
      (-1 : LaurentPolynomial ℤ) ^ m * LaurentPolynomial.T (2 * (m : ℤ) * (m + 1) + 1) *
        ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
          LaurentPolynomial.C ((-1 : ℤ) ^ r.natAbs) * LaurentPolynomial.T (-2 * r ^ 2) := by
  rw [phiThetaIntLaurent]

/-- Embedding `phiThetaIntLaurent m` into $\mathbb{Q}(q)$ recovers `phiThetaPoly RatFunc.X m`. -/
@[simp, grind =]
theorem toRatFuncInt_phiThetaIntLaurent (m : ℕ) :
    LaurentPolynomial.toRatFuncInt (phiThetaIntLaurent m) = phiThetaPoly RatFunc.X m := by
  rw [phiThetaIntLaurent_def, phiThetaPoly_def, map_mul, map_mul, map_pow, map_neg, map_one,
    LaurentPolynomial.toRatFuncInt_T, map_sum]
  have hexp : (2 * (m : ℤ) * ((m : ℤ) + 1) + 1) = ((2 * m * (m + 1) + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [hexp, zpow_natCast]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, LaurentPolynomial.toRatFuncInt_C, neg_one_zpow_eq_intCast_natAbs,
    LaurentPolynomial.toRatFuncInt_T]

end PhiDefs

/-! ### Truncated $\nu$-Denominator Series and Finite Theta Polynomial -/

section NuDefs

/-- The `j`-th summand $q^{2j+1} \frac{(aq, q/a; q^2)_j}{(-q; q^2)_{j+1}}$ of $N_m(q, a)$
over a field `K`. -/
def nuTruncatedTerm {K : Type*} [Field K] (q a : K) (j : ℕ) : K :=
  q ^ (2 * j + 1) *
    (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
    TauCeti.qPochhammer (-q) (q ^ 2) (j + 1)

/-- Unapplied definitional equation for `nuTruncatedTerm`. -/
theorem nuTruncatedTerm_def {K : Type*} [Field K] (q a : K) (j : ℕ) :
    nuTruncatedTerm q a j =
      q ^ (2 * j + 1) *
        (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
        TauCeti.qPochhammer (-q) (q ^ 2) (j + 1) := by
  rw [nuTruncatedTerm]

/-- At `j = 0`, `nuTruncatedTerm q a 0 = q / (1 + q)`. -/
@[simp, grind =]
theorem nuTruncatedTerm_zero {K : Type*} [Field K] (q a : K) :
    nuTruncatedTerm q a 0 = q / (1 + q) := by
  simp [nuTruncatedTerm_def, sub_neg_eq_add]

/-- Inversion symmetry `a ↦ a⁻¹` of `nuTruncatedTerm q a j`. -/
@[simp, grind =]
theorem nuTruncatedTerm_inv {K : Type*} [Field K] (q a : K) (j : ℕ) :
    nuTruncatedTerm q a⁻¹ j = nuTruncatedTerm q a j := by
  rw [nuTruncatedTerm_def, nuTruncatedTerm_def, inv_inv, mul_comm (a⁻¹) q, mul_comm q a,
    mul_comm (TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j)]

/-- Truncated two-parameter basic hypergeometric sum attached to the $\nu$-type denominator
$(-q; q^2)_{j+1}$:
$$N_m(q, a) := \sum_{j=0}^{m} q^{2j+1} \frac{(a q, q / a; q^2)_j}{(-q; q^2)_{j+1}}.$$ -/
def nuTruncatedSum {K : Type*} [Field K] (q a : K) (m : ℕ) : K :=
  ∑ j ∈ Finset.range (m + 1), nuTruncatedTerm q a j

/-- Unapplied definitional equation for `nuTruncatedSum`. -/
theorem nuTruncatedSum_def {K : Type*} [Field K] (q a : K) (m : ℕ) :
    nuTruncatedSum q a m =
      ∑ j ∈ Finset.range (m + 1),
        q ^ (2 * j + 1) *
          (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
          TauCeti.qPochhammer (-q) (q ^ 2) (j + 1) := by
  rw [nuTruncatedSum]
  simp only [nuTruncatedTerm_def]

/-- Base evaluation $N_0(q, a) = q / (1 + q)$. -/
@[simp, grind =]
theorem nuTruncatedSum_zero {K : Type*} [Field K] (q a : K) :
    nuTruncatedSum q a 0 = q / (1 + q) := by
  simp [nuTruncatedSum_def, sub_neg_eq_add]

/-- Step recurrence decomposing $N_{m+1}(q, a)$ into $N_m(q, a)$ plus its $(m+1)$-st summand. -/
theorem nuTruncatedSum_succ {K : Type*} [Field K] (q a : K) (m : ℕ) :
    nuTruncatedSum q a (m + 1) =
      nuTruncatedSum q a m +
        q ^ (2 * (m + 1) + 1) *
          (TauCeti.qPochhammer (a * q) (q ^ 2) (m + 1) *
            TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) (m + 1)) /
          TauCeti.qPochhammer (-q) (q ^ 2) (m + 2) := by
  rw [nuTruncatedSum_def, nuTruncatedSum_def, Finset.sum_range_succ]

/-- Inversion symmetry $N_m(q, a^{-1}) = N_m(q, a)$. -/
theorem nuTruncatedSum_inv {K : Type*} [Field K] (q a : K) (m : ℕ) :
    nuTruncatedSum q a⁻¹ m = nuTruncatedSum q a m := by
  rw [nuTruncatedSum_def, nuTruncatedSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inv_inv, mul_comm (a⁻¹) q, mul_comm q a,
    mul_comm (TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j)]

/-- Symmetric Laurent polynomial lift of $N_m(q, a)$ in $K[a, a^{-1}]$. -/
noncomputable def nuTruncatedLaurent {K : Type*} [Field K] (q : K) (m : ℕ) :
    LaurentPolynomial K :=
  ∑ j ∈ Finset.range (m + 1),
    LaurentPolynomial.C (q ^ (2 * j + 1) / TauCeti.qPochhammer (-q) (q ^ 2) (j + 1)) *
      LaurentPolynomial.pairedQPochhammer q (q ^ 2) j

/-- Unapplied definitional equation for `nuTruncatedLaurent`. -/
theorem nuTruncatedLaurent_def {K : Type*} [Field K] (q : K) (m : ℕ) :
    nuTruncatedLaurent q m =
      ∑ j ∈ Finset.range (m + 1),
        LaurentPolynomial.C (q ^ (2 * j + 1) / TauCeti.qPochhammer (-q) (q ^ 2) (j + 1)) *
          LaurentPolynomial.pairedQPochhammer q (q ^ 2) j := by
  rw [nuTruncatedLaurent]

/-- At $m = 0$, `nuTruncatedLaurent q 0` is `C (q / (1 + q))`. -/
@[simp, grind =]
theorem nuTruncatedLaurent_zero {K : Type*} [Field K] (q : K) :
    nuTruncatedLaurent q 0 = LaurentPolynomial.C (q / (1 + q)) := by
  simp [nuTruncatedLaurent_def, sub_neg_eq_add]

/-- `nuTruncatedLaurent q m` is inversion-symmetric (`invert f = f`) in $K[a, a^{-1}]$. -/
theorem isSymmetric_nuTruncatedLaurent {K : Type*} [Field K] (q : K) (m : ℕ) :
    (nuTruncatedLaurent q m).IsSymmetric := by
  rw [nuTruncatedLaurent_def]
  refine LaurentPolynomial.IsSymmetric.sum fun j _ ↦ ?_
  exact (LaurentPolynomial.IsSymmetric.C _).mul
    (LaurentPolynomial.isSymmetric_pairedQPochhammer q (q ^ 2) j)

/-- Evaluating `nuTruncatedLaurent q m` at a unit $u \in K^\times$ recovers $N_m(q, u)$. -/
@[simp, grind =]
theorem eval₂_nuTruncatedLaurent {K : Type*} [Field K] (q : K) (m : ℕ) (u : Kˣ) :
    LaurentPolynomial.eval₂ (RingHom.id K) u (nuTruncatedLaurent q m) =
      nuTruncatedSum q (u : K) m := by
  rw [nuTruncatedLaurent_def, nuTruncatedSum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
    LaurentPolynomial.eval₂_pairedQPochhammer, RingHom.id_apply, RingHom.id_apply,
    Units.val_inv_eq_inv_val, mul_comm q (u : K)]
  ring

/-- Evaluating `nuTruncatedLaurent q m` at $a = 1$ recovers $N_m(q, 1)$. -/
@[simp, grind =]
theorem evalOne_nuTruncatedLaurent {K : Type*} [Field K] (q : K) (m : ℕ) :
    (nuTruncatedLaurent q m).evalOne = nuTruncatedSum q 1 m := by
  simp [LaurentPolynomial.evalOne_apply]

/-- Cleared-denominator integer Laurent polynomial lift of $(-q; q^2)_{m+1} N_m(q, a)$ in
$(\mathbb{Z}[q, q^{-1}])[a, a^{-1}]$. -/
noncomputable def nuTruncatedIntLaurent (m : ℕ) :
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  let qL : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  ∑ j ∈ Finset.range (m + 1),
    LaurentPolynomial.C
        (qL ^ (2 * j + 1) *
          TauCeti.qPochhammer (-qL * (qL ^ 2) ^ (j + 1)) (qL ^ 2) (m - j)) *
      LaurentPolynomial.pairedQPochhammer qL (qL ^ 2) j

/-- Unapplied definitional equation for `nuTruncatedIntLaurent`. -/
theorem nuTruncatedIntLaurent_def (m : ℕ) :
    nuTruncatedIntLaurent m =
      let qL : LaurentPolynomial ℤ := LaurentPolynomial.T 1
      ∑ j ∈ Finset.range (m + 1),
        LaurentPolynomial.C
            (qL ^ (2 * j + 1) *
              TauCeti.qPochhammer (-qL * (qL ^ 2) ^ (j + 1)) (qL ^ 2) (m - j)) *
          LaurentPolynomial.pairedQPochhammer qL (qL ^ 2) j := by
  rw [nuTruncatedIntLaurent]

/-- Mapping `nuTruncatedIntLaurent m` from $(\mathbb{Z}[q, q^{-1}])[a, a^{-1}]$ into
$\mathbb{Q}(q)[a, a^{-1}]$ yields $(-q; q^2)_{m+1} N_m(q, a)$. -/
theorem map_nuTruncatedIntLaurent (m : ℕ) :
    AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.toRatFuncInt (nuTruncatedIntLaurent m) =
      LaurentPolynomial.C
          (TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) (m + 1)) *
        nuTruncatedLaurent RatFunc.X m := by
  rw [nuTruncatedIntLaurent_def, nuTruncatedLaurent_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hden : TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) (j + 1) ≠ 0 :=
    qPochhammer_neg_ratFunc_X_ne_zero (j + 1)
  have hadd : TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) (m + 1) =
      TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) (j + 1) *
        TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) * (RatFunc.X ^ 2) ^ (j + 1))
          (RatFunc.X ^ 2) (m - j) := by
    have hsplit : m + 1 = (j + 1) + (m - j) := by omega
    conv_lhs => rw [hsplit]
    exact TauCeti.qPochhammer_add _ _ (j + 1) (m - j)
  have hq2 :
      LaurentPolynomial.toRatFuncInt ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 2) =
        (RatFunc.X : RatFunc ℚ) ^ 2 := by
    rw [sq, map_mul, LaurentPolynomial.toRatFuncInt_T, zpow_one, sq]
  have hq2j :
      LaurentPolynomial.toRatFuncInt
          (((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 2) ^ (j + 1)) =
        ((RatFunc.X : RatFunc ℚ) ^ 2) ^ (j + 1) := by
    rw [map_pow (LaurentPolynomial.toRatFuncInt : LaurentPolynomial ℤ →+* RatFunc ℚ), hq2]
  rw [map_mul, mapRingHom_C_laurent, LaurentPolynomial.map_pairedQPochhammer, map_mul, map_pow,
    LaurentPolynomial.toRatFuncInt_T, zpow_one,
    TauCeti.map_qPochhammer LaurentPolynomial.toRatFuncInt, ← mul_assoc, ← map_mul]
  congr 2
  simp only [map_mul, map_neg, hq2, hq2j, LaurentPolynomial.toRatFuncInt_T, zpow_one]
  rw [hadd]; field_simp [hden]

/-- Evaluating `nuTruncatedIntLaurent m` at $a = 1$ and embedding into $\mathbb{Q}(q)$ yields
$(-q; q^2)_{m+1} N_m(q, 1)$. -/
theorem evalOne_nuTruncatedIntLaurent (m : ℕ) :
    LaurentPolynomial.toRatFuncInt (nuTruncatedIntLaurent m).evalOne =
      TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) (m + 1) *
        nuTruncatedSum RatFunc.X 1 m := by
  have hcomm := LaurentPolynomial.evalOne_map LaurentPolynomial.toRatFuncInt
    (nuTruncatedIntLaurent m)
  rw [← hcomm, map_nuTruncatedIntLaurent, map_mul, LaurentPolynomial.evalOne_C,
    evalOne_nuTruncatedLaurent]

/-- Finite theta polynomial associated to the $\nu$-type denominator:
$$R_m^{(\nu)}(q) := (-1)^m q^{(m+1)(2m+1)} \sum_{r=-m}^{m} (-1)^r q^{-2r^2-r}.$$ -/
def nuThetaPoly {K : Type*} [Field K] (q : K) (m : ℕ) : K :=
  (-1 : K) ^ m * q ^ ((m + 1) * (2 * m + 1)) *
    ∑ r ∈ Finset.Icc (-(m : ℤ)) m, (-1 : K) ^ r * q ^ (-2 * r ^ 2 - r)

/-- Unapplied definitional equation for `nuThetaPoly`. -/
theorem nuThetaPoly_def {K : Type*} [Field K] (q : K) (m : ℕ) :
    nuThetaPoly q m =
      (-1 : K) ^ m * q ^ ((m + 1) * (2 * m + 1)) *
        ∑ r ∈ Finset.Icc (-(m : ℤ)) m, (-1 : K) ^ r * q ^ (-2 * r ^ 2 - r) := by
  rw [nuThetaPoly]

/-- Base evaluation of `nuThetaPoly` at $m = 0$: $R_0^{(\nu)}(q) = q$. -/
@[simp, grind =]
theorem nuThetaPoly_zero {K : Type*} [Field K] (q : K) :
    nuThetaPoly q 0 = q := by
  simp [nuThetaPoly_def]

/-- First-order linear recurrence satisfied by `nuThetaPoly q m` for $q \ne 0$:
$$R_{m+1}^{(\nu)}(q) + q^{4(m+1)+1} R_m^{(\nu)}(q) = q^{2(m+1)+1} (1 + q^{2(m+1)}).$$ -/
theorem nuThetaPoly_succ_rec {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (m : ℕ) :
    nuThetaPoly q (m + 1) + q ^ (4 * (m + 1) + 1) * nuThetaPoly q m =
      q ^ (2 * (m + 1) + 1) * (1 + q ^ (2 * (m + 1))) := by
  set Ψ : ℕ → K := fun k ↦ ∑ r ∈ Finset.Icc (-(k : ℤ)) k, (-1 : K) ^ r * q ^ (-2 * r ^ 2 - r)
  have hΨ : Ψ (m + 1) - Ψ m =
      (-1 : K) ^ (m + 1) * q ^ (-2 * (↑(m + 1) : ℤ) ^ 2 - ↑(m + 1)) *
        (1 + q ^ (2 * (m + 1))) := by
    dsimp [Ψ]; rw [← Nat.cast_add_one, sum_Icc_neg_succ_eq, neg_one_zpow_neg_natCast, zpow_natCast]
    have hpow : q ^ (-2 * (-(↑(m + 1) : ℤ)) ^ 2 - -(↑(m + 1) : ℤ)) =
        q ^ (-2 * (↑(m + 1) : ℤ) ^ 2 - ↑(m + 1)) * q ^ (2 * (m + 1)) := by
      rw [← zpow_natCast q, ← zpow_add₀ hq]; congr 1; push_cast; ring
    rw [hpow]; ring
  rw [nuThetaPoly_def, nuThetaPoly_def]
  change (-1 : K) ^ (m + 1) * q ^ ((m + 1 + 1) * (2 * (m + 1) + 1)) * Ψ (m + 1) +
      q ^ (4 * (m + 1) + 1) * ((-1 : K) ^ m * q ^ ((m + 1) * (2 * m + 1)) * Ψ m) =
    q ^ (2 * (m + 1) + 1) * (1 + q ^ (2 * (m + 1)))
  have hpow1 : q ^ (4 * (m + 1) + 1) * q ^ ((m + 1) * (2 * m + 1)) =
      q ^ ((m + 1 + 1) * (2 * (m + 1) + 1)) := by rw [← pow_add]; congr 1; ring
  have hsign : (-1 : K) ^ m = -((-1 : K) ^ (m + 1)) := by rw [pow_succ]; ring
  have hsign2 : (-1 : K) ^ (m + 1) * (-1 : K) ^ (m + 1) = 1 := by
    rw [← pow_add, ← two_mul]; simp
  have hpow2 : q ^ ((m + 1 + 1) * (2 * (m + 1) + 1)) *
      q ^ (-2 * (↑(m + 1) : ℤ) ^ 2 - ↑(m + 1)) = q ^ (2 * (m + 1) + 1) := by
    rw [← zpow_natCast q, ← zpow_natCast q, ← zpow_add₀ hq]; congr 1; push_cast; ring
  calc (-1 : K) ^ (m + 1) * q ^ ((m + 1 + 1) * (2 * (m + 1) + 1)) * Ψ (m + 1) +
        q ^ (4 * (m + 1) + 1) * ((-1 : K) ^ m * q ^ ((m + 1) * (2 * m + 1)) * Ψ m)
      = (-1 : K) ^ (m + 1) * q ^ ((m + 1 + 1) * (2 * (m + 1) + 1)) * (Ψ (m + 1) - Ψ m) := by
          rw [hsign, ← hpow1]; ring
    _ = ((-1 : K) ^ (m + 1) * (-1 : K) ^ (m + 1)) *
          (q ^ ((m + 1 + 1) * (2 * (m + 1) + 1)) *
            q ^ (-2 * (↑(m + 1) : ℤ) ^ 2 - ↑(m + 1))) *
          (1 + q ^ (2 * (m + 1))) := by
          rw [hΨ]; ring
    _ = q ^ (2 * (m + 1) + 1) * (1 + q ^ (2 * (m + 1))) := by rw [hsign2, hpow2, one_mul]

/-- Integer Laurent polynomial representative of `nuThetaPoly` in $\mathbb{Z}[q, q^{-1}]$. -/
noncomputable def nuThetaIntLaurent (m : ℕ) : LaurentPolynomial ℤ :=
  (-1 : LaurentPolynomial ℤ) ^ m * LaurentPolynomial.T (((m + 1) * (2 * m + 1) : ℕ) : ℤ) *
    ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
      LaurentPolynomial.C ((-1 : ℤ) ^ r.natAbs) * LaurentPolynomial.T (-2 * r ^ 2 - r)

/-- Unapplied definitional equation for `nuThetaIntLaurent`. -/
theorem nuThetaIntLaurent_def (m : ℕ) :
    nuThetaIntLaurent m =
      (-1 : LaurentPolynomial ℤ) ^ m * LaurentPolynomial.T (((m + 1) * (2 * m + 1) : ℕ) : ℤ) *
        ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
          LaurentPolynomial.C ((-1 : ℤ) ^ r.natAbs) * LaurentPolynomial.T (-2 * r ^ 2 - r) := by
  rw [nuThetaIntLaurent]

/-- Embedding `nuThetaIntLaurent m` into $\mathbb{Q}(q)$ recovers `nuThetaPoly RatFunc.X m`. -/
@[simp, grind =]
theorem toRatFuncInt_nuThetaIntLaurent (m : ℕ) :
    LaurentPolynomial.toRatFuncInt (nuThetaIntLaurent m) = nuThetaPoly RatFunc.X m := by
  rw [nuThetaIntLaurent_def, nuThetaPoly_def, map_mul, map_mul, map_pow, map_neg, map_one,
    LaurentPolynomial.toRatFuncInt_T, zpow_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, LaurentPolynomial.toRatFuncInt_C, neg_one_zpow_eq_intCast_natAbs,
    LaurentPolynomial.toRatFuncInt_T]

end NuDefs

/-! ### Section 3: Proof of Theorem 1 and Corollary 1 -/

section PhiProofs

private noncomputable def phiWZTerm (m j : ℕ) : RatFunc ℚ :=
  (RatFunc.X : RatFunc ℚ) ^ (2 * j + 1) *
    (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) (RatFunc.X ^ 2) j *
      TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 2)) (RatFunc.X ^ 2) j) /
    TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) j

private noncomputable def phiWZCert (m j : ℕ) : RatFunc ℚ :=
  (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1) * (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * j)) *
    (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) (RatFunc.X ^ 2) j *
      TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m)) (RatFunc.X ^ 2) j) /
    TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) j

private lemma phiTruncatedSum_q_pow_odd_eq_sum_wz (m : ℕ) :
    phiTruncatedSum RatFunc.X (RatFunc.X ^ (2 * m + 1)) m =
      ∑ j ∈ Finset.range (m + 1), phiWZTerm m j := by
  rw [phiTruncatedSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1) * RatFunc.X = RatFunc.X ^ (2 * m + 2) :=
    (pow_succ _ _).symm
  rw [h1, ratFunc_X_mul_inv_pow_odd]; unfold phiWZTerm
  rw [mul_comm (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 2)) _ j)]

private lemma phiWZTerm_prev_top (m : ℕ) : phiWZTerm m (m + 1) = 0 := by
  unfold phiWZTerm; rw [qPochhammer_ratFunc_X_zpow_neg_even_top, zero_mul, mul_zero, zero_div]

private lemma phiWZCert_top (m : ℕ) : phiWZCert m (m + 1) = 0 := by
  unfold phiWZCert; rw [qPochhammer_ratFunc_X_zpow_neg_even_top, zero_mul, mul_zero, zero_div]

private lemma phiWZCert_zero (m : ℕ) : phiWZCert m 0 = 2 * RatFunc.X ^ (2 * m + 1) := by
  simp only [phiWZCert, TauCeti.qPochhammer_zero, mul_one, div_one]; ring

private lemma phi_wz_telescope {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    phiWZTerm m j + RatFunc.X ^ (4 * m) * phiWZTerm (m - 1) j =
      phiWZCert m j - phiWZCert m (j + 1) := by
  have hD0 : TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) j ≠ 0 :=
    qPochhammer_neg_ratFunc_X_sq_ne_zero j
  have h1m : 1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m) ≠ 0 :=
    one_sub_ratFunc_X_pow_ne_zero (by omega)
  have h1nm : 1 - (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))) ≠ 0 :=
    one_sub_ratFunc_X_zpow_neg_even_ne_zero hm
  have h1j : 1 + (RatFunc.X : RatFunc ℚ) ^ (2 * (j + 1)) ≠ 0 :=
    one_add_ratFunc_X_pow_ne_zero (2 * (j + 1))
  have h2m1 : 2 * (m - 1) + 2 = 2 * m := by omega
  have hden : (-(RatFunc.X : RatFunc ℚ) ^ 2) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j =
      -((RatFunc.X : RatFunc ℚ) ^ (2 * (j + 1))) := by
    rw [← pow_mul]; calc -RatFunc.X ^ 2 * RatFunc.X ^ (2 * j)
        = -(RatFunc.X ^ 2 * RatFunc.X ^ (2 * j)) := by ring
      _ = -(RatFunc.X ^ (2 * (j + 1))) := by rw [← pow_add]; congr 2; ring
  have hexp2 : (RatFunc.X : RatFunc ℚ) ^ (2 * m) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j =
      (RatFunc.X : RatFunc ℚ) ^ (2 * m + 2 * j) := by rw [← pow_mul, ← pow_add]
  have hz3 := ratFunc_X_zpow_neg_even_eq_inv m
  have hz2 := ratFunc_X_zpow_neg_even_add_even m j
  have hz1 : (RatFunc.X : RatFunc ℚ) ^ (2 * m + 2 * j) =
      (RatFunc.X : RatFunc ℚ) ^ (2 * m) * (RatFunc.X : RatFunc ℚ) ^ (2 * j) := pow_add _ _ _
  have hz4 : (RatFunc.X : RatFunc ℚ) ^ (4 * m) = ((RatFunc.X : RatFunc ℚ) ^ (2 * m)) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  have hz5 : (RatFunc.X : RatFunc ℚ) ^ (2 * j + 1) =
      RatFunc.X * (RatFunc.X : RatFunc ℚ) ^ (2 * j) := pow_succ' _ _
  have hz6 : (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1) =
      RatFunc.X * (RatFunc.X : RatFunc ℚ) ^ (2 * m) := pow_succ' _ _
  have hX0 : (RatFunc.X : RatFunc ℚ) ^ (2 * m) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  unfold phiWZTerm phiWZCert
  rw [h2m1, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
    hden, sub_neg_eq_add, ratFunc_X_zpow_neg_even_mul_pow_even, hexp2]
  have hps := qPochhammer_pow_even_shift m j
  have hns := qPochhammer_zpow_neg_even_shift hm j
  generalize TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) (RatFunc.X ^ 2) j =
    Pneg at hns ⊢
  generalize TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m)) (RatFunc.X ^ 2) j =
    Ppos at hps ⊢
  generalize TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) j = D at hD0 ⊢
  simp only [hz1, hz2, hz3, hz4, hz5, hz6] at h1nm hps hns ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ (2 * m) = X at h1m h1nm hX0 hps hns ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ (2 * j) = Y at hps hns ⊢
  have h1Xi : 1 - X⁻¹ = -X⁻¹ * (1 - X) := by field_simp [hX0]; ring
  rw [h1Xi] at h1nm hns
  have hF1 : RatFunc.X * Y * (Pneg * TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 2))
      (RatFunc.X ^ 2) j) / D =
      RatFunc.X * Y * (Pneg * (Ppos * (1 - X * Y))) / (D * (1 - X)) := by
    rw [← hps]; field_simp [hD0, h1m]
  have hF0 : RatFunc.X * Y *
      (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * ((m - 1 : ℕ) : ℤ))))
        (RatFunc.X ^ 2) j * Ppos) / D =
      RatFunc.X * Y * (Pneg * (1 - X⁻¹ * Y) * Ppos) / (D * (-X⁻¹ * (1 - X))) := by
    rw [← hns]; field_simp [hD0, h1nm]
  rw [hF1, hF0]; field_simp [hD0, h1j, h1m, hX0]; ring

private lemma phi_wz_recurrence (m : ℕ) :
    (∑ j ∈ Finset.range (m + 2), phiWZTerm (m + 1) j) +
      RatFunc.X ^ (4 * (m + 1)) * (∑ j ∈ Finset.range (m + 1), phiWZTerm m j) =
      2 * RatFunc.X ^ (2 * (m + 1) + 1) := by
  have hsum :
      ∑ j ∈ Finset.range (m + 2),
        (phiWZTerm (m + 1) j + RatFunc.X ^ (4 * (m + 1)) * phiWZTerm m j) =
      ∑ j ∈ Finset.range (m + 2), (phiWZCert (m + 1) j - phiWZCert (m + 1) (j + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by simpa using phi_wz_telescope (by omega : 1 ≤ m + 1) j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_succ (phiWZTerm m),
    phiWZTerm_prev_top, add_zero, Finset.sum_range_sub' (phiWZCert (m + 1)),
    phiWZCert_top, sub_zero, phiWZCert_zero] at hsum
  exact hsum

/-- **Theorem 1**: for every
$m \in \mathbb{N}$ and $n = 2m + 1$, the truncated $\phi$-denominator series at $a = q^{2m+1}$
equals the finite theta polynomial $R_m(q)$ in $\mathbb{Q}(q)$. -/
theorem phiTruncatedSum_q_pow_odd (m : ℕ) :
    phiTruncatedSum (RatFunc.X : RatFunc ℚ) (RatFunc.X ^ (2 * m + 1)) m =
      phiThetaPoly RatFunc.X m := by
  rw [phiTruncatedSum_q_pow_odd_eq_sum_wz]
  induction m with
  | zero => simp [phiWZTerm]
  | succ m ih =>
    have hL := phi_wz_recurrence m
    have hR := phiThetaPoly_succ_rec (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0) m
    rw [ih] at hL; linear_combination hL - hR

/-- **Theorem 1** (`\label{thm:finite-theta}`, inverse specialization): for every
$m \in \mathbb{N}$ and $n = 2m + 1$, $S_m(q, q^{-(2m+1)}) = R_m(q)$ in $\mathbb{Q}(q)$. -/
theorem phiTruncatedSum_q_inv_pow_odd (m : ℕ) :
    phiTruncatedSum (RatFunc.X : RatFunc ℚ) (RatFunc.X ^ (-(2 * (m : ℤ) + 1))) m =
      phiThetaPoly RatFunc.X m := by
  have hinv : (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ) + 1)) =
      ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hinv, phiTruncatedSum_inv, phiTruncatedSum_q_pow_odd]

/-- **Corollary 1**: in $\mathbb{Q}(q)[a, a^{-1}]$,
the microscopic modulus $(a - q^{2m+1})(1 - a q^{2m+1})$ divides
$S_m(q, a) - R_m(q)$. -/
theorem microscopeModulus_dvd_phiTruncatedLaurent_sub (m : ℕ) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      phiTruncatedLaurent (RatFunc.X : RatFunc ℚ) m -
        LaurentPolynomial.C (phiThetaPoly RatFunc.X m) := by
  refine LaurentPolynomial.microscopeModulus_dvd_of_isSymmetric
    (ratFunc_X_pow_odd_unit_ne_inv m) ?_ ?_
  · exact (isSymmetric_phiTruncatedLaurent RatFunc.X m).sub (LaurentPolynomial.IsSymmetric.C _)
  · simp [phiTruncatedSum_q_pow_odd]

/-- **Corollary 1** (equivalence with Theorem 1): in $\mathbb{Q}(q)[a, a^{-1}]$, divisibility of
$S_m(q, a) - R_m(q)$ by $(a - q^{2m+1})(1 - a q^{2m+1})$ is equivalent to the finite theta
evaluation $S_m(q, q^{2m+1}) = R_m(q)$. -/
theorem microscopeModulus_dvd_phiTruncatedLaurent_sub_iff (m : ℕ) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
        phiTruncatedLaurent (RatFunc.X : RatFunc ℚ) m -
          LaurentPolynomial.C (phiThetaPoly RatFunc.X m) ↔
      phiTruncatedSum (RatFunc.X : RatFunc ℚ) (RatFunc.X ^ (2 * m + 1)) m =
        phiThetaPoly RatFunc.X m :=
  ⟨fun _ ↦ phiTruncatedSum_q_pow_odd m, fun _ ↦ microscopeModulus_dvd_phiTruncatedLaurent_sub m⟩

/-- **Corollary 1** ($a = 1$ cyclotomic supercongruence): for every $m \in \mathbb{N}$,
$$S_m(q, 1) \equiv R_m(q) \pmod{\Phi_{2m+1}(q)^2}$$
over $\mathbb{Z}[q]$. -/
theorem modEqInt_cyclotomic_sq_phiTruncatedSum_one (m : ℕ) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      (phiTruncatedSum (RatFunc.X : RatFunc ℚ) 1 m) (phiThetaPoly RatFunc.X m) := by
  let qL : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  let F : LaurentPolynomial (LaurentPolynomial ℤ) :=
    phiTruncatedIntLaurent m -
      LaurentPolynomial.C (TauCeti.qPochhammer (-qL ^ 2) (qL ^ 2) m * phiThetaIntLaurent m)
  let D : Polynomial ℤ := TauCeti.qPochhammer (-Polynomial.X ^ 2) (Polynomial.X ^ 2) m
  have hdvdRat :
      LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
        AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.toRatFuncInt F := by
    have hmapF :
        AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.toRatFuncInt F =
          LaurentPolynomial.C
              (TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) m) *
            (phiTruncatedLaurent RatFunc.X m - LaurentPolynomial.C (phiThetaPoly RatFunc.X m)) := by
      dsimp [F]
      rw [map_sub, map_phiTruncatedIntLaurent, mapRingHom_C_laurent, map_mul,
        TauCeti.map_qPochhammer LaurentPolynomial.toRatFuncInt, toRatFuncInt_phiThetaIntLaurent,
        map_mul LaurentPolynomial.C, mul_sub]
      simp only [qL, map_neg, map_pow, LaurentPolynomial.toRatFuncInt_T, zpow_one]
    rw [hmapF]; exact dvd_mul_of_dvd_right (microscopeModulus_dvd_phiTruncatedLaurent_sub m) _
  have hAB :
      phiTruncatedSum (RatFunc.X : RatFunc ℚ) 1 m - phiThetaPoly RatFunc.X m =
        LaurentPolynomial.toRatFuncInt F.evalOne / Polynomial.toRatFuncInt D := by
    have hDrat : Polynomial.toRatFuncInt D =
        TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) m := by
      dsimp [D]; rw [toRatFuncInt_qPochhammer]; simp [Polynomial.toRatFuncInt_X]
    have hFeval : LaurentPolynomial.toRatFuncInt F.evalOne =
        TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X ^ 2) m *
          (phiTruncatedSum RatFunc.X 1 m - phiThetaPoly RatFunc.X m) := by
      have hFeval1 : F.evalOne =
          (phiTruncatedIntLaurent m).evalOne -
            TauCeti.qPochhammer (-qL ^ 2) (qL ^ 2) m * phiThetaIntLaurent m := by
        simp [F]
      rw [hFeval1, map_sub, evalOne_phiTruncatedIntLaurent, map_mul,
        TauCeti.map_qPochhammer LaurentPolynomial.toRatFuncInt, toRatFuncInt_phiThetaIntLaurent]
      simp only [qL, map_neg, map_pow, LaurentPolynomial.toRatFuncInt_T, zpow_one]; ring
    rw [hFeval, hDrat, mul_div_cancel_left₀ _ (qPochhammer_neg_ratFunc_X_sq_ne_zero m)]
  exact modEqInt_cyclotomic_sq_of_intLaurent_lift m
    (Polynomial.isRelPrime_cyclotomic_qPochhammer_neg_X_sq ⟨m, rfl⟩ m) hdvdRat hAB

end PhiProofs

/-! ### Section 4: Proof of Theorem 2, Corollary 2, and Harmless $q = 1$ Limits -/

section NuProofs

private noncomputable def nuWZTerm (m j : ℕ) : RatFunc ℚ :=
  (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) * (RatFunc.X : RatFunc ℚ) ^ (2 * j + 1) *
    (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) (RatFunc.X ^ 2) j *
      TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 2)) (RatFunc.X ^ 2) j) /
    TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) (j + 1)

private noncomputable def nuWZCert (m j : ℕ) : RatFunc ℚ :=
  (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1) * (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m)) *
    (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) (RatFunc.X ^ 2) j *
      TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m)) (RatFunc.X ^ 2) j) /
    TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) j

private lemma nuTruncatedSum_q_pow_odd_eq_sum_wz (m : ℕ) :
    (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
        nuTruncatedSum RatFunc.X (RatFunc.X ^ (2 * m + 1)) m =
      ∑ j ∈ Finset.range (m + 1), nuWZTerm m j := by
  rw [nuTruncatedSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1) * RatFunc.X = RatFunc.X ^ (2 * m + 2) :=
    (pow_succ _ _).symm
  rw [h1, ratFunc_X_mul_inv_pow_odd]; unfold nuWZTerm
  rw [mul_comm (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 2)) _ j)]; ring

private lemma nuWZTerm_prev_top (m : ℕ) : nuWZTerm m (m + 1) = 0 := by
  unfold nuWZTerm; rw [qPochhammer_ratFunc_X_zpow_neg_even_top, zero_mul, mul_zero, zero_div]

private lemma nuWZCert_top (m : ℕ) : nuWZCert m (m + 1) = 0 := by
  unfold nuWZCert; rw [qPochhammer_ratFunc_X_zpow_neg_even_top, zero_mul, mul_zero, zero_div]

private lemma nuWZCert_zero (m : ℕ) :
    nuWZCert m 0 = RatFunc.X ^ (2 * m + 1) * (1 + RatFunc.X ^ (2 * m)) := by
  simp [nuWZCert]

private lemma nu_wz_telescope {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    nuWZTerm m j + RatFunc.X ^ (4 * m + 1) * nuWZTerm (m - 1) j =
      nuWZCert m j - nuWZCert m (j + 1) := by
  have hD0 : TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) j ≠ 0 :=
    qPochhammer_neg_ratFunc_X_ne_zero j
  have h1j : 1 + (RatFunc.X : RatFunc ℚ) ^ (2 * j + 1) ≠ 0 :=
    one_add_ratFunc_X_pow_ne_zero (2 * j + 1)
  have h1m : 1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m) ≠ 0 :=
    one_sub_ratFunc_X_pow_ne_zero (by omega)
  have h1nm : 1 - (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))) ≠ 0 :=
    one_sub_ratFunc_X_zpow_neg_even_ne_zero hm
  have h2m1 : 2 * (m - 1) + 2 = 2 * m := by omega
  have h2m1' : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have hden : (-(RatFunc.X : RatFunc ℚ)) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j =
      -((RatFunc.X : RatFunc ℚ) ^ (2 * j + 1)) := by
    rw [← pow_mul]; calc -RatFunc.X * RatFunc.X ^ (2 * j)
        = -(RatFunc.X ^ (2 * j) * RatFunc.X) := by ring
      _ = -(RatFunc.X ^ (2 * j + 1)) := by rw [← pow_succ]
  have hexp2 : (RatFunc.X : RatFunc ℚ) ^ (2 * m) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j =
      (RatFunc.X : RatFunc ℚ) ^ (2 * m + 2 * j) := by rw [← pow_mul, ← pow_add]
  have hz3 := ratFunc_X_zpow_neg_even_eq_inv m
  have hz2 := ratFunc_X_zpow_neg_even_add_even m j
  have hq0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX0 : (RatFunc.X : RatFunc ℚ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hq0
  have hz1 : (RatFunc.X : RatFunc ℚ) ^ (2 * m + 2 * j) =
      (RatFunc.X : RatFunc ℚ) ^ (2 * m) * (RatFunc.X : RatFunc ℚ) ^ (2 * j) := pow_add _ _ _
  have hz4 : (RatFunc.X : RatFunc ℚ) ^ (4 * m + 1) =
      RatFunc.X * ((RatFunc.X : RatFunc ℚ) ^ (2 * m)) ^ 2 := by
    rw [pow_succ', ← pow_mul]; congr 2; ring
  have hz5 : (RatFunc.X : RatFunc ℚ) ^ (2 * j + 1) =
      RatFunc.X * (RatFunc.X : RatFunc ℚ) ^ (2 * j) := pow_succ' _ _
  have hz6 : (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1) =
      RatFunc.X * (RatFunc.X : RatFunc ℚ) ^ (2 * m) := pow_succ' _ _
  have hz7 : (RatFunc.X : RatFunc ℚ) ^ (2 * m - 1) =
      (RatFunc.X : RatFunc ℚ) ^ (2 * m) * (RatFunc.X : RatFunc ℚ)⁻¹ := by
    have hsplit : 2 * m = (2 * m - 1) + 1 := by omega
    have hpow : (RatFunc.X : RatFunc ℚ) ^ (2 * m) = (RatFunc.X : RatFunc ℚ) ^ (2 * m - 1) *
        RatFunc.X := by conv_lhs => rw [hsplit, pow_succ]
    rw [hpow, mul_inv_cancel_right₀ hq0]
  unfold nuWZTerm nuWZCert
  rw [h2m1, h2m1', TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
    hden, sub_neg_eq_add, ratFunc_X_zpow_neg_even_mul_pow_even, hexp2]
  have hps := qPochhammer_pow_even_shift m j
  have hns := qPochhammer_zpow_neg_even_shift hm j
  generalize TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ)))) (RatFunc.X ^ 2) j =
    Pneg at hns ⊢
  generalize TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m)) (RatFunc.X ^ 2) j =
    Ppos at hps ⊢
  generalize TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) j = D at hD0 ⊢
  simp only [hz1, hz2, hz3, hz4, hz5, hz6, hz7] at h1j h1nm hps hns ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ (2 * m) = X at h1m h1nm hX0 hps hns ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ (2 * j) = Y at h1j hps hns ⊢
  have h1Xi : 1 - X⁻¹ = -X⁻¹ * (1 - X) := by field_simp [hX0]; ring
  rw [h1Xi] at h1nm hns
  have hF1 : (1 + RatFunc.X * X) * (RatFunc.X * Y) *
      (Pneg * TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 2)) (RatFunc.X ^ 2) j) /
      (D * (1 + RatFunc.X * Y)) =
      (1 + RatFunc.X * X) * (RatFunc.X * Y) * (Pneg * (Ppos * (1 - X * Y))) /
        (D * (1 + RatFunc.X * Y) * (1 - X)) := by
    rw [← hps]; field_simp [hD0, h1j, h1m]
  have hF0 : (1 + X * RatFunc.X⁻¹) * (RatFunc.X * Y) *
      (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * ((m - 1 : ℕ) : ℤ))))
        (RatFunc.X ^ 2) j * Ppos) /
      (D * (1 + RatFunc.X * Y)) =
      (1 + X * RatFunc.X⁻¹) * (RatFunc.X * Y) * (Pneg * (1 - X⁻¹ * Y) * Ppos) /
        (D * (1 + RatFunc.X * Y) * (-X⁻¹ * (1 - X))) := by
    rw [← hns]; field_simp [hD0, h1j, h1nm]
  rw [hF1, hF0]; field_simp [hD0, h1j, h1m, hq0, hX0]; ring

private lemma nu_wz_recurrence (m : ℕ) :
    (∑ j ∈ Finset.range (m + 2), nuWZTerm (m + 1) j) +
      RatFunc.X ^ (4 * (m + 1) + 1) * (∑ j ∈ Finset.range (m + 1), nuWZTerm m j) =
      RatFunc.X ^ (2 * (m + 1) + 1) * (1 + RatFunc.X ^ (2 * (m + 1))) := by
  have hsum :
      ∑ j ∈ Finset.range (m + 2),
        (nuWZTerm (m + 1) j + RatFunc.X ^ (4 * (m + 1) + 1) * nuWZTerm m j) =
      ∑ j ∈ Finset.range (m + 2), (nuWZCert (m + 1) j - nuWZCert (m + 1) (j + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by simpa using nu_wz_telescope (by omega : 1 ≤ m + 1) j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_succ (nuWZTerm m),
    nuWZTerm_prev_top, add_zero, Finset.sum_range_sub' (nuWZCert (m + 1)),
    nuWZCert_top, sub_zero, nuWZCert_zero] at hsum
  exact hsum

/-- **Theorem 2**: for every
$m \in \mathbb{N}$ and $n = 2m + 1$, $(1 + q^{2m+1}) N_m(q, q^{2m+1}) = R_m^{(\nu)}(q)$ in
$\mathbb{Q}(q)$. -/
theorem nuTruncatedSum_q_pow_odd (m : ℕ) :
    (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
        nuTruncatedSum RatFunc.X (RatFunc.X ^ (2 * m + 1)) m =
      nuThetaPoly RatFunc.X m := by
  rw [nuTruncatedSum_q_pow_odd_eq_sum_wz]
  induction m with
  | zero =>
    have h1 : (1 + (RatFunc.X : RatFunc ℚ)) ≠ 0 := by simpa using one_add_ratFunc_X_pow_ne_zero 1
    simp only [Finset.range_one, Finset.sum_singleton, nuWZTerm, pow_one, mul_zero,
      zero_add, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, mul_one,
      sub_neg_eq_add, nuThetaPoly_zero]
    exact mul_div_cancel_left₀ _ h1
  | succ m ih =>
    have hL := nu_wz_recurrence m
    have hR := nuThetaPoly_succ_rec (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0) m
    rw [ih] at hL; linear_combination hL - hR

/-- **Theorem 2** (`\label{thm:nu-finite-theta}`, inverse specialization): for every
$m \in \mathbb{N}$ and $n = 2m + 1$, $(1 + q^{2m+1}) N_m(q, q^{-(2m+1)}) = R_m^{(\nu)}(q)$ in
$\mathbb{Q}(q)$. -/
theorem nuTruncatedSum_q_inv_pow_odd (m : ℕ) :
    (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
        nuTruncatedSum RatFunc.X (RatFunc.X ^ (-(2 * (m : ℤ) + 1))) m =
      nuThetaPoly RatFunc.X m := by
  have hinv : (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ) + 1)) =
      ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hinv, nuTruncatedSum_inv, nuTruncatedSum_q_pow_odd]

/-- **Corollary 2**: in $\mathbb{Q}(q)[a, a^{-1}]$,
the microscopic modulus $(a - q^{2m+1})(1 - a q^{2m+1})$ divides
$(1 + q^{2m+1}) N_m(q, a) - R_m^{(\nu)}(q)$. -/
theorem microscopeModulus_dvd_nuTruncatedLaurent_sub (m : ℕ) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      LaurentPolynomial.C (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
          nuTruncatedLaurent RatFunc.X m -
        LaurentPolynomial.C (nuThetaPoly RatFunc.X m) := by
  refine LaurentPolynomial.microscopeModulus_dvd_of_isSymmetric
    (ratFunc_X_pow_odd_unit_ne_inv m) ?_ ?_
  · exact ((LaurentPolynomial.IsSymmetric.C _).mul (isSymmetric_nuTruncatedLaurent RatFunc.X m)).sub
      (LaurentPolynomial.IsSymmetric.C _)
  · simp [nuTruncatedSum_q_pow_odd]

/-- **Corollary 2** (equivalence with Theorem 2): in $\mathbb{Q}(q)[a, a^{-1}]$, divisibility of
$(1 + q^{2m+1}) N_m(q, a) - R_m^{(\nu)}(q)$ by $(a - q^{2m+1})(1 - a q^{2m+1})$ is equivalent
to $(1 + q^{2m+1}) N_m(q, q^{2m+1}) = R_m^{(\nu)}(q)$. -/
theorem microscopeModulus_dvd_nuTruncatedLaurent_sub_iff (m : ℕ) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
        LaurentPolynomial.C (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
            nuTruncatedLaurent RatFunc.X m -
          LaurentPolynomial.C (nuThetaPoly RatFunc.X m) ↔
      (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
          nuTruncatedSum RatFunc.X (RatFunc.X ^ (2 * m + 1)) m =
        nuThetaPoly RatFunc.X m :=
  ⟨fun _ ↦ nuTruncatedSum_q_pow_odd m, fun _ ↦ microscopeModulus_dvd_nuTruncatedLaurent_sub m⟩

/-- **Corollary 2** ($a = 1$ cyclotomic supercongruence): for every $m \in \mathbb{N}$,
$$(1 + q^{2m+1}) N_m(q, 1) \equiv R_m^{(\nu)}(q) \pmod{\Phi_{2m+1}(q)^2}$$
over $\mathbb{Z}[q]$. -/
theorem modEqInt_cyclotomic_sq_nuTruncatedSum_one (m : ℕ) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      ((1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) * nuTruncatedSum RatFunc.X 1 m)
      (nuThetaPoly RatFunc.X m) := by
  let qL : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  let F : LaurentPolynomial (LaurentPolynomial ℤ) :=
    LaurentPolynomial.C (1 + qL ^ (2 * m + 1)) * nuTruncatedIntLaurent m -
      LaurentPolynomial.C (TauCeti.qPochhammer (-qL) (qL ^ 2) (m + 1) * nuThetaIntLaurent m)
  let D : Polynomial ℤ := TauCeti.qPochhammer (-Polynomial.X) (Polynomial.X ^ 2) (m + 1)
  have hdvdRat :
      LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
        AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.toRatFuncInt F := by
    have hmapF :
        AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.toRatFuncInt F =
          LaurentPolynomial.C
              (TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) (m + 1)) *
            (LaurentPolynomial.C (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
                nuTruncatedLaurent RatFunc.X m -
              LaurentPolynomial.C (nuThetaPoly RatFunc.X m)) := by
      dsimp [F]
      rw [map_sub, map_mul, mapRingHom_C_laurent, map_nuTruncatedIntLaurent, mapRingHom_C_laurent,
        map_mul, TauCeti.map_qPochhammer LaurentPolynomial.toRatFuncInt,
        toRatFuncInt_nuThetaIntLaurent, map_mul LaurentPolynomial.C]
      simp only [qL, map_add, map_one, map_neg, map_pow, LaurentPolynomial.toRatFuncInt_T, zpow_one]
      ring
    rw [hmapF]; exact dvd_mul_of_dvd_right (microscopeModulus_dvd_nuTruncatedLaurent_sub m) _
  have hAB :
      (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) * nuTruncatedSum RatFunc.X 1 m -
          nuThetaPoly RatFunc.X m =
        LaurentPolynomial.toRatFuncInt F.evalOne / Polynomial.toRatFuncInt D := by
    have hDrat : Polynomial.toRatFuncInt D =
        TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) (m + 1) := by
      dsimp [D]; rw [toRatFuncInt_qPochhammer]; simp [Polynomial.toRatFuncInt_X]
    have hFeval : LaurentPolynomial.toRatFuncInt F.evalOne =
        TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) (RatFunc.X ^ 2) (m + 1) *
          ((1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) * nuTruncatedSum RatFunc.X 1 m -
            nuThetaPoly RatFunc.X m) := by
      have hFeval1 : F.evalOne =
          (1 + qL ^ (2 * m + 1)) * (nuTruncatedIntLaurent m).evalOne -
            TauCeti.qPochhammer (-qL) (qL ^ 2) (m + 1) * nuThetaIntLaurent m := by
        simp [F]
      rw [hFeval1, map_sub, map_mul, evalOne_nuTruncatedIntLaurent, map_mul,
        TauCeti.map_qPochhammer LaurentPolynomial.toRatFuncInt, toRatFuncInt_nuThetaIntLaurent]
      simp only [qL, map_add, map_one, map_neg, map_pow, LaurentPolynomial.toRatFuncInt_T, zpow_one]
      ring
    rw [hFeval, hDrat, mul_div_cancel_left₀ _ (qPochhammer_neg_ratFunc_X_ne_zero (m + 1))]
  exact modEqInt_cyclotomic_sq_of_intLaurent_lift m
    (Polynomial.isRelPrime_cyclotomic_qPochhammer_neg_X ⟨m, rfl⟩ (m + 1)) hdvdRat hAB

end NuProofs

/-! ### Harmless $q = 1$ Limits and Small-$m$ Benchmark Evaluations -/

section Benchmarks

/-- **Remark** (`\label{rem:harmless-limits}`, $\phi$-case): evaluating `phiThetaPoly 1 m` yields
`1` for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem phiThetaPoly_one (m : ℕ) : phiThetaPoly (1 : ℚ) m = 1 := by
  rw [phiThetaPoly_def, one_pow, mul_one]
  simp only [one_zpow, mul_one, sum_Icc_neg_one_zpow]; rw [← pow_add, ← two_mul]; simp

/-- **Remark** (`\label{rem:harmless-limits}`, $\nu$-case): evaluating `nuThetaPoly 1 m` yields
`1` for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem nuThetaPoly_one (m : ℕ) : nuThetaPoly (1 : ℚ) m = 1 := by
  rw [nuThetaPoly_def, one_pow, mul_one]
  simp only [one_zpow, mul_one, sum_Icc_neg_one_zpow]; rw [← pow_add, ← two_mul]; simp

/-- **Remark** (`\label{rem:harmless-limits}`, $\phi$-case LHS): letting $q = 1$ in Theorem 1
gives $S_m(1, 1^{2m+1}) = 1$ for every $m \in \mathbb{N}$. -/
theorem phiTruncatedSum_one (m : ℕ) :
    phiTruncatedSum (1 : ℚ) ((1 : ℚ) ^ (2 * m + 1)) m = 1 := by
  rw [phiTruncatedSum_def, Finset.sum_range_succ']
  simp [TauCeti.qPochhammer_succ_left]

/-- **Remark** (`\label{rem:harmless-limits}`, $\nu$-case LHS): letting $q = 1$ in Theorem 2
gives $(1 + 1^{2m+1}) N_m(1, 1^{2m+1}) = 1$ for every $m \in \mathbb{N}$. -/
theorem nuTruncatedSum_one (m : ℕ) :
    (1 + (1 : ℚ) ^ (2 * m + 1)) * nuTruncatedSum (1 : ℚ) ((1 : ℚ) ^ (2 * m + 1)) m = 1 := by
  rw [nuTruncatedSum_def, Finset.sum_range_succ']
  norm_num [TauCeti.qPochhammer_succ_left]

/-- Small-$m$ benchmark check ($m = 0$): $S_0(q, q) = q$. -/
theorem phiTruncatedSum_q_pow_odd_zero :
    phiTruncatedSum (RatFunc.X : RatFunc ℚ) (RatFunc.X ^ 1) 0 = RatFunc.X := by
  simp

/-- Small-$m$ benchmark check ($m = 1$): $S_1(q, q^3) = 2 q^3 - q^5$. -/
theorem phiTruncatedSum_q_pow_odd_one :
    phiTruncatedSum (RatFunc.X : RatFunc ℚ) (RatFunc.X ^ 3) 1 =
      2 * RatFunc.X ^ 3 - RatFunc.X ^ 5 := by
  have h := phiTruncatedSum_q_pow_odd 1
  have h1 : (2 * 1 + 1 : ℕ) = 3 := rfl
  rw [h1] at h; rw [h, phiThetaPoly_def]
  have hset : Finset.Icc (-(↑(1 : ℕ) : ℤ)) ↑(1 : ℕ) = {-1, 0, 1} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hneg2 : (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ) = (RatFunc.X ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  have h0 : (RatFunc.X : RatFunc ℚ) ^ (0 : ℤ) = 1 := zpow_zero _
  norm_num only [pow_one]
  rw [hneg2, h0]
  have hx : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  field_simp [hx]; ring

/-- Small-$m$ benchmark check ($m = 0$): $(1 + q) N_0(q, q) = q$. -/
theorem nuTruncatedSum_q_pow_odd_zero :
    (1 + (RatFunc.X : RatFunc ℚ) ^ 1) * nuTruncatedSum RatFunc.X (RatFunc.X ^ 1) 0 = RatFunc.X := by
  simpa using nuTruncatedSum_q_pow_odd 0

/-- Small-$m$ benchmark check ($m = 1$): $(1 + q^3) N_1(q, q^3) = q^3 + q^5 - q^6$. -/
theorem nuTruncatedSum_q_pow_odd_one :
    (1 + (RatFunc.X : RatFunc ℚ) ^ 3) * nuTruncatedSum RatFunc.X (RatFunc.X ^ 3) 1 =
      RatFunc.X ^ 3 + RatFunc.X ^ 5 - RatFunc.X ^ 6 := by
  have h := nuTruncatedSum_q_pow_odd 1
  have h1 : (2 * 1 + 1 : ℕ) = 3 := rfl
  rw [h1] at h; rw [h, nuThetaPoly_def]
  have hset : Finset.Icc (-(↑(1 : ℕ) : ℤ)) ↑(1 : ℕ) = {-1, 0, 1} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hneg1 : (RatFunc.X : RatFunc ℚ) ^ (-1 : ℤ) = (RatFunc.X ^ 1)⁻¹ := by
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  have hneg3 : (RatFunc.X : RatFunc ℚ) ^ (-3 : ℤ) = (RatFunc.X ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  have h0 : (RatFunc.X : RatFunc ℚ) ^ (0 : ℤ) = 1 := zpow_zero _
  norm_num only [pow_one]
  rw [hneg1, hneg3, h0]
  have hx : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  field_simp [hx]; ring

end Benchmarks

end Papers.arxiv_2609_05961
