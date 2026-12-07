module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Bachraoui, "A $q$-microscope for mock-theta denominator patterns", arXiv:2609.05961
(v1), https://arxiv.org/abs/2609.05961v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2609_05961.DenominatorFamily
public import Papers.arxiv_2609_05961.FiniteTheta

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shared $q$-Integer and Cyclotomic-Reversal Helpers for Two-Color Descendants

Internal `Papers.arxiv_2609_05961` infrastructure shared between the $q^{2k}$-subfamily
(`TwoColorSubfamily.lean`) and the $p$-adic prime $q \to 1$ descents (`PadicDescents.lean`):

1. Nonvanishing lemmas in `RatFunc ℚ` and `Polynomial ℤ` for $q$-Pochhammer symbols and
   $q$-integer polynomials $[n]_q = \sum_{i=0}^{n-1} q^i$ (`qIntPoly`).
2. Cleared-denominator Laurent descent to `RatFunc.ModEqInt (cyclotomic n ℤ ^ 2)`.
3. $q$-Pochhammer ratios in terms of `qIntPoly` and binomial-coefficient product formulas at
   $q = 1$, plus prime-coprimality lemmas for the evaluated denominators.
4. Polynomial reversal invariance for `cyclotomic n ℤ` (`n ≥ 2`) and `aeval (RatFunc.X⁻¹)`
   clearing identities used for the $q \mapsto q^{-1}$ inverted Guo--Zeng congruence.

## Main declarations

* `Papers.arxiv_2609_05961.qIntPoly`: the $q$-integer polynomial $[n]_q \in \mathbb{Z}[q]$.
* `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_of_microscopeRat`: creative-microscoping
  descent from `RatFunc ℚ` divisibility to `RatFunc.ModEqInt (cyclotomic n ℤ ^ 2)`.
* `Papers.arxiv_2609_05961.cyclotomic_eq_reverse`: self-reciprocality $\Phi_n(X)^* = \Phi_n(X)$
  for $n \ge 2$ over $\mathbb{Z}[X]$.

## Source correspondence

* `q_supercongruences_2color_mock_v3.tex`,
  Section 2, proofs of `\label{cor:Fk}`, and `\label{rem:k1-gz}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_05961

/-! ### Nonvanishing, Cleared $q$-Pochhammer Splitting, and Laurent Descent -/

section Helpers

/-- Positive powers of `RatFunc.X` in `RatFunc ℚ` are distinct from `1`. -/
theorem ratFunc_X_pow_ne_one_of_pos {k : ℕ} (hk : 1 ≤ k) : (RatFunc.X : RatFunc ℚ) ^ k ≠ 1 :=
  fun h1 ↦ by
    have hPoly : (Polynomial.X : Polynomial ℚ) ^ k = 1 :=
      RatFunc.algebraMap_injective ℚ (by rw [map_pow, RatFunc.algebraMap_X, map_one]; exact h1)
    have hDeg := congrArg Polynomial.natDegree hPoly
    simp at hDeg; omega

/-- Nonvanishing of `(q²; q²)ₘ` in `RatFunc ℚ`. -/
theorem ratFunc_qPochhammer_X_sq_ne_zero (m : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro i _hi hi1
  rw [← pow_succ', ← pow_mul] at hi1
  exact ratFunc_X_pow_ne_one_of_pos (k := 2 * (i + 1)) (by omega) hi1

/-- Nonvanishing of `(q; q²)ₘ` in `RatFunc ℚ`. -/
theorem ratFunc_qPochhammer_X_ne_zero (m : ℕ) :
    TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro i _hi hi1
  rw [← pow_mul, ← pow_succ'] at hi1
  exact ratFunc_X_pow_ne_one_of_pos (k := 2 * i + 1) (by omega) hi1

/-- Nonvanishing of `(q^(2k); q²)ₘ` in `RatFunc ℚ` for `k ≥ 1`. -/
theorem ratFunc_qPochhammer_X_even_pow_ne_zero {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k))
      ((RatFunc.X : RatFunc ℚ) ^ 2) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro i _hi hi1
  rw [← pow_mul, ← pow_add] at hi1
  exact ratFunc_X_pow_ne_one_of_pos (k := 2 * k + 2 * i) (by omega) hi1

/-- Nonvanishing of a $q$-Pochhammer symbol passes downward to smaller lengths `j ≤ m`. -/
theorem qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a Q : K} {m j : ℕ} (hjm : j ≤ m)
    (hm : TauCeti.qPochhammer a Q m ≠ 0) : TauCeti.qPochhammer a Q j ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
  rw [TauCeti.qPochhammer_add] at hm; exact left_ne_zero_of_mul hm

/-- An integer-polynomial $q$-Pochhammer symbol `(a; X²)_m` is nonzero whenever `a.eval 0 = 0`. -/
theorem poly_qPochhammer_ne_zero_of_eval_zero {a : Polynomial ℤ} (ha : a.eval 0 = 0) (m : ℕ) :
    TauCeti.qPochhammer a (Polynomial.X ^ 2) m ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 0) h0
  have hmap : (TauCeti.qPochhammer a (Polynomial.X ^ 2) m).eval 0 = 1 := by
    simpa [ha] using
      TauCeti.map_qPochhammer (Polynomial.evalRingHom (0 : ℤ)) a (Polynomial.X ^ 2) m
  rw [hmap, Polynomial.eval_zero] at hev; exact one_ne_zero hev

/-- Splitting `(a; q)_m = (a; q)_j * (a q^j; q)_{m - j}` for `j ≤ m` over any commutative ring. -/
theorem cleared_qPochhammer_mul {R : Type*} [CommRing R] (a q : R) {j m : ℕ} (hjm : j ≤ m) :
    TauCeti.qPochhammer a q j * TauCeti.qPochhammer (a * q ^ j) q (m - j) =
      TauCeti.qPochhammer a q m := by
  rw [← TauCeti.qPochhammer_add, Nat.add_sub_of_le hjm]

/-- Embedding `(a; q)_m` from `Polynomial ℤ` into `RatFunc ℚ` via `Polynomial.toRatFuncInt`. -/
theorem toRatFuncInt_qPochhammer (a q : Polynomial ℤ) (m : ℕ) :
    Polynomial.toRatFuncInt (TauCeti.qPochhammer a q m) =
      TauCeti.qPochhammer (Polynomial.toRatFuncInt a) (Polynomial.toRatFuncInt q) m :=
  TauCeti.map_qPochhammer (Polynomial.toRatFuncInt : Polynomial ℤ →+* RatFunc ℚ) a q m

/-- Coefficientwise ring homomorphism action on constant Laurent polynomials. -/
theorem mapRingHom_C_laurent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : R) :
    AddMonoidAlgebra.mapRingHom ℤ φ (LaurentPolynomial.C u) = LaurentPolynomial.C (φ u) := by
  ext n
  rw [AddMonoidAlgebra.coeff_mapRingHom, LaurentPolynomial.C_apply, LaurentPolynomial.C_apply]
  split_ifs <;> simp

private lemma mapRingHom_T_laurent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ φ (LaurentPolynomial.T k : LaurentPolynomial R) =
      LaurentPolynomial.T k := by
  ext n
  rw [AddMonoidAlgebra.coeff_mapRingHom, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  split_ifs <;> simp

private lemma eval₂_mapRingHom_laurent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : Rˣ) (F : LaurentPolynomial R) :
    φ (LaurentPolynomial.eval₂ (RingHom.id R) u F) =
      LaurentPolynomial.eval₂ (RingHom.id S) (Units.map φ.toMonoidHom u)
        (AddMonoidAlgebra.mapRingHom ℤ φ F) := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n r =>
    simp only [RingHom.id_apply, map_mul, mapRingHom_C_laurent, mapRingHom_T_laurent,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.toMonoidHom_eq_coe]
    congr 1
    rw [← map_zpow (Units.map (φ : R →* S)) u n]
    rfl

/-- Cleared-denominator creative-microscoping descent from `LaurentPolynomial (RatFunc ℚ)` to
`RatFunc.ModEqInt (Polynomial.cyclotomic n ℤ ^ 2)`. -/
theorem modEqInt_cyclotomic_sq_of_microscopeRat {n : ℕ} (hn : 1 ≤ n)
    {G : LaurentPolynomial (RatFunc ℚ)} (F : LaurentPolynomial (LaurentPolynomial ℤ))
    {D : Polynomial ℤ} {A B : RatFunc ℚ}
    (hD0 : D ≠ 0) (hDcop : IsRelPrime (Polynomial.cyclotomic n ℤ) D)
    (hFG : AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.toRatFuncInt F =
      LaurentPolynomial.C (Polynomial.toRatFuncInt D) * G)
    (hdvd : LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ n) ∣ G)
    (hAB : A - B = G.evalOne) :
    RatFunc.ModEqInt (Polynomial.cyclotomic n ℤ ^ 2) A B := by
  let u₀ : (LaurentPolynomial ℤ)ˣ :=
    ⟨LaurentPolynomial.T (n : ℤ), LaurentPolynomial.T (-(n : ℤ)),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩
  have hu₀ : (u₀ : LaurentPolynomial ℤ) ≠
      ((u₀⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := fun heq ↦ by
    have hcoeff := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff (n : ℤ)) heq
    change (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial ℤ).coeff (n : ℤ) =
      (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial ℤ).coeff (n : ℤ) at hcoeff
    rw [LaurentPolynomial.T_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      LaurentPolynomial.T_apply, ite_eq_right_iff.mpr (fun h ↦ by omega)] at hcoeff
    exact one_ne_zero hcoeff
  let u₁ : (RatFunc ℚ)ˣ := Units.map LaurentPolynomial.toRatFuncInt.toMonoidHom u₀
  have hu₁ : (u₁ : RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ n := by
    change LaurentPolynomial.toRatFuncInt (LaurentPolynomial.T (n : ℤ)) = _
    rw [LaurentPolynomial.toRatFuncInt_T, zpow_natCast]
  have hG_roots : LaurentPolynomial.eval₂ (RingHom.id (RatFunc ℚ)) u₁ G = 0 ∧
      LaurentPolynomial.eval₂ (RingHom.id (RatFunc ℚ)) u₁⁻¹ G = 0 := by
    rw [← LaurentPolynomial.microscopeModulus_dvd_iff
      (fun h ↦ hu₀ (LaurentPolynomial.toRatFuncInt_injective (by simpa [u₁] using h))) G, hu₁]
    exact hdvd
  have hF_dvd : LaurentPolynomial.microscopeModulus (LaurentPolynomial.T (n : ℤ)) ∣ F := by
    change LaurentPolynomial.microscopeModulus (u₀ : LaurentPolynomial ℤ) ∣ F
    rw [LaurentPolynomial.microscopeModulus_dvd_iff hu₀ F]
    refine ⟨LaurentPolynomial.toRatFuncInt_injective ?_,
      LaurentPolynomial.toRatFuncInt_injective ?_⟩
    · rw [map_zero, eval₂_mapRingHom_laurent, hFG, map_mul, hG_roots.1, mul_zero]
    · rw [map_zero, eval₂_mapRingHom_laurent, hFG, map_mul, map_inv, hG_roots.2, mul_zero]
  have hEvalOne : A - B =
      LaurentPolynomial.toRatFuncInt F.evalOne / Polynomial.toRatFuncInt D := by
    have h1 := congrArg LaurentPolynomial.evalOne hFG
    rw [LaurentPolynomial.evalOne_map, map_mul, LaurentPolynomial.evalOne_C, ← hAB] at h1
    rw [h1, mul_comm, mul_div_cancel_right₀ _ (Polynomial.toRatFuncInt_ne_zero hD0)]
  exact RatFunc.modEqInt_cyclotomic_sq_of_microscope hn hD0 hDcop hF_dvd hEvalOne

end Helpers

/-! ### $q$-Integer Polynomials, Factorial Ratios, and Prime Coprimality -/

section QIntegers

/-- The $q$-integer polynomial $[n]_q = 1 + q + \dots + q^{n-1} \in \mathbb{Z}[q]$. -/
noncomputable def qIntPoly (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range n, Polynomial.X ^ i

/-- Definitional expansion of `qIntPoly`. -/
theorem qIntPoly_def (n : ℕ) :
    qIntPoly n = ∑ i ∈ Finset.range n, Polynomial.X ^ i := by
  simp [qIntPoly]

/-- Evaluating `qIntPoly n` at `1` yields `(n : ℤ)`. -/
@[simp, grind =]
theorem qIntPoly_eval_one (n : ℕ) : (qIntPoly n).eval 1 = (n : ℤ) := by
  simp [qIntPoly_def]

/-- The $q$-integer polynomial `qIntPoly n` is nonzero for `n ≥ 1`. -/
theorem qIntPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : qIntPoly n ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 1) h0
  rw [qIntPoly_eval_one, Polynomial.eval_zero] at hev; omega

/-- Evaluating a finite product of `qIntPoly` factors at `1` gives the rational product. -/
theorem prod_qIntPoly_eval_one_rat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ x ∈ s, ((Polynomial.eval (1 : ℤ) (qIntPoly (f x)) : ℤ) : ℚ)) =
      ∏ x ∈ s, ((f x : ℕ) : ℚ) :=
  Finset.prod_congr rfl fun x _ ↦ by
    rw [qIntPoly_eval_one]; exact Rat.intCast_natCast (f x)

/-- Clearing identity `[n]_q (1 - q) = 1 - q^n` in `RatFunc ℚ`. -/
theorem toRatFuncInt_qIntPoly_mul_one_sub (n : ℕ) :
    Polynomial.toRatFuncInt (qIntPoly n) * (1 - (RatFunc.X : RatFunc ℚ)) =
      1 - (RatFunc.X : RatFunc ℚ) ^ n := by
  have hPolyId : qIntPoly n * (1 - Polynomial.X) = 1 - Polynomial.X ^ n := by
    rw [qIntPoly_def]
    have hgs := geom_sum_mul (Polynomial.X : Polynomial ℤ) n
    linear_combination -hgs
  have hRat := congrArg Polynomial.toRatFuncInt hPolyId
  simpa only [map_mul, map_sub, map_one, map_pow, Polynomial.toRatFuncInt_X] using hRat

/-- `1 - q` is nonzero in `RatFunc ℚ`. -/
theorem ratFunc_one_sub_X_ne_zero : 1 - (RatFunc.X : RatFunc ℚ) ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ ratFunc_X_pow_ne_one_of_pos (k := 1) le_rfl (by simpa using h.symm)

/-- The rational-function embedding of `qIntPoly n` is nonzero for `n ≥ 1`. -/
theorem toRatFuncInt_qIntPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.toRatFuncInt (qIntPoly n) ≠ 0 :=
  Polynomial.toRatFuncInt_ne_zero (qIntPoly_ne_zero hn)

private lemma qPochhammer_X_pow_eq_qIntPoly (c d j : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ c) ((RatFunc.X : RatFunc ℚ) ^ d) j =
      (∏ i ∈ Finset.range j, Polynomial.toRatFuncInt (qIntPoly (c + d * i))) *
        (1 - (RatFunc.X : RatFunc ℚ)) ^ j := by
  rw [TauCeti.qPochhammer_def]
  have hPow : (1 - (RatFunc.X : RatFunc ℚ)) ^ j =
      ∏ _i ∈ Finset.range j, (1 - (RatFunc.X : RatFunc ℚ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hPow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _hi ↦ ?_
  rw [toRatFuncInt_qIntPoly_mul_one_sub, ← pow_mul, ← pow_add]

/-- Factorization of `(q; q²)_j` into odd $q$-integer polynomials and `(1 - q)^j`. -/
theorem qPochhammer_odd_eq_qIntPoly (j : ℕ) :
    TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j =
      (∏ i ∈ Finset.range j, Polynomial.toRatFuncInt (qIntPoly (2 * i + 1))) *
        (1 - (RatFunc.X : RatFunc ℚ)) ^ j := by
  simpa only [pow_one, add_comm 1 (2 * _)] using qPochhammer_X_pow_eq_qIntPoly 1 2 j

/-- Factorization of `(q²; q²)_j` into even $q$-integer polynomials and `(1 - q)^j`. -/
theorem qPochhammer_even_eq_qIntPoly (j : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j =
      (∏ i ∈ Finset.range j, Polynomial.toRatFuncInt (qIntPoly (2 * i + 2))) *
        (1 - (RatFunc.X : RatFunc ℚ)) ^ j := by
  simpa only [add_comm 2 (2 * _)] using qPochhammer_X_pow_eq_qIntPoly 2 2 j

/-- Factorization of `(q^(2k); q²)_j` into shifted even $q$-integer polynomials and `(1 - q)^j`. -/
theorem qPochhammer_even_shift_eq_qIntPoly (k j : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k)) ((RatFunc.X : RatFunc ℚ) ^ 2) j =
      (∏ i ∈ Finset.range j, Polynomial.toRatFuncInt (qIntPoly (2 * (k + i)))) *
        (1 - (RatFunc.X : RatFunc ℚ)) ^ j := by
  simpa only [mul_add] using qPochhammer_X_pow_eq_qIntPoly (2 * k) 2 j

/-- Cancellation of `(1 - q)^j` in the ratio `(q; q²)_j / (q²; q²)_j`. -/
theorem qPochhammer_odd_div_even_eq_qIntPoly (j : ℕ) :
    TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j =
      Polynomial.toRatFuncInt (∏ i ∈ Finset.range j, qIntPoly (2 * i + 1)) /
        Polynomial.toRatFuncInt (∏ i ∈ Finset.range j, qIntPoly (2 * i + 2)) := by
  rw [qPochhammer_odd_eq_qIntPoly, qPochhammer_even_eq_qIntPoly, map_prod, map_prod]
  exact mul_div_mul_right _ _ (pow_ne_zero j ratFunc_one_sub_X_ne_zero)

/-- Cancellation of `(1 - q)^(2j)` in `(q; q²)_j² / ((q²; q²)_j (q^(2k); q²)_j)`. -/
theorem qPochhammer_odd_sq_div_even_shift_eq_qIntPoly (k j : ℕ) :
    TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 /
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k))
            ((RatFunc.X : RatFunc ℚ) ^ 2) j) =
      Polynomial.toRatFuncInt ((∏ i ∈ Finset.range j, qIntPoly (2 * i + 1)) ^ 2) /
        Polynomial.toRatFuncInt
          ((∏ i ∈ Finset.range j, qIntPoly (2 * i + 2)) *
            (∏ i ∈ Finset.range j, qIntPoly (2 * (k + i)))) := by
  rw [qPochhammer_odd_eq_qIntPoly, qPochhammer_even_eq_qIntPoly,
    qPochhammer_even_shift_eq_qIntPoly, map_pow, map_mul, map_prod, map_prod, map_prod,
    mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add, ← two_mul, mul_comm j 2]
  exact mul_div_mul_right _ _ (pow_ne_zero (2 * j) ratFunc_one_sub_X_ne_zero)

/-- Rational identity `(∏_{i<j} (2i+1)) / (∏_{i<j} (2i+2)) = C(2j, j) / 4^j`. -/
theorem prod_odd_nat_div_even_nat (j : ℕ) :
    ((∏ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ℚ)) /
        (∏ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ℚ))) =
      ((Nat.choose (2 * j) j : ℚ) / (4 : ℚ) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_div_mul_comm, ih]
    have hChoose : (Nat.choose (2 * (j + 1)) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
        2 * ((2 * j + 1 : ℕ) : ℚ) * (Nat.choose (2 * j) j : ℚ) := by
      have h1 : (2 * j + 2).choose (j + 1) * (j + 1) = (2 * j + 2) * (2 * j + 1).choose j :=
        (Nat.add_one_mul_choose_eq (2 * j + 1) j).symm
      have h2 : (2 * j + 1).choose j * (j + 1) = (2 * j + 1).choose (j + 1) * (j + 1) := by
        rw [Nat.choose_symm_of_eq_add (show 2 * j + 1 = j + (j + 1) by omega)]
      have h3 : (2 * j + 1) * (2 * j).choose j = (2 * j + 1).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq (2 * j) j
      have hNat : Nat.choose (2 * (j + 1)) (j + 1) * (j + 1) =
          2 * (2 * j + 1) * Nat.choose (2 * j) j := by
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, h1]
        have hstep : (2 * j + 1).choose j * (j + 1) = (2 * j + 1) * (2 * j).choose j :=
          h2.trans h3.symm
        nlinarith [show 2 * j + 2 = 2 * (j + 1) by ring]
      exact_mod_cast hNat
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h4 : (4 : ℚ) ≠ 0 := by norm_num
    rw [pow_succ, show ((2 * j + 2 : ℕ) : ℚ) = 2 * ((j + 1 : ℕ) : ℚ) by push_cast; ring]
    field_simp [hj1, h4]
    linarith [hChoose]

/-- Rational identity `(∏_{i<j} (2i+2)) / (∏_{i<j} 2(k+i)) = C(k+j-1, j)⁻¹` for `k ≥ 1`. -/
theorem prod_even_nat_div_even_shift_nat {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    ((∏ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ℚ)) /
        (∏ i ∈ Finset.range j, ((2 * (k + i) : ℕ) : ℚ))) =
      ((Nat.choose (k + j - 1) j : ℚ))⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_div_mul_comm, ih]
    have hChoose : (Nat.choose (k + (j + 1) - 1) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
        ((k + j : ℕ) : ℚ) * (Nat.choose (k + j - 1) j : ℚ) := by
      have hNat : Nat.choose (k + (j + 1) - 1) (j + 1) * (j + 1) =
          (k + j) * Nat.choose (k + j - 1) j := by
        have hIdx : k + (j + 1) - 1 = (k + j - 1) + 1 := by omega
        have hEq := (Nat.add_one_mul_choose_eq (k + j - 1) j).symm
        have hTop : (k + j - 1) + 1 = k + j := by omega
        rw [hIdx, hEq, hTop]
      exact_mod_cast hNat
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hkj : ((k + j : ℕ) : ℚ) ≠ 0 := by positivity
    have hChoosePos : (Nat.choose (k + j - 1) j : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : j ≤ k + j - 1)).ne'
    have hChoosePos' : (Nat.choose (k + (j + 1) - 1) (j + 1) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : j + 1 ≤ k + (j + 1) - 1)).ne'
    rw [show ((2 * j + 2 : ℕ) : ℚ) = 2 * ((j + 1 : ℕ) : ℚ) by push_cast; ring,
      show ((2 * (k + j) : ℕ) : ℚ) = 2 * ((k + j : ℕ) : ℚ) by push_cast; ring]
    field_simp [hj1, hkj, hChoosePos, hChoosePos']
    linarith [hChoose]

/-- Coprimality of `∏_{i<r} [2i+2]_{1}` with prime `p` when `r ≤ (p - 1) / 2`. -/
theorem coprime_prod_qIntPoly_even {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : r ≤ (p - 1) / 2) :
    ((∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)).eval 1).natAbs.Coprime p := by
  rw [Polynomial.eval_prod, Int.natAbs_prod]
  refine Nat.Coprime.prod_left fun i hi ↦ ?_
  have hir : i < r := Finset.mem_range.mp hi
  rw [qIntPoly_eval_one, Int.natAbs_natCast]
  refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Coprimality of `∏_{i<r} [2(k+i)]_{1}` with prime `p` for `1 ≤ k ≤ (p - 1)/2 + 1`. -/
theorem coprime_prod_qIntPoly_even_shift {p k : ℕ} (hp : p.Prime)
    (hk1 : 1 ≤ k) (hkm : k ≤ (p - 1) / 2 + 1) {r : ℕ} (hr : r ≤ (p - 1) / 2) :
    ((∏ i ∈ Finset.range r, qIntPoly (2 * (k + i))).eval 1).natAbs.Coprime p := by
  rw [Polynomial.eval_prod, Int.natAbs_prod]
  refine Nat.Coprime.prod_left fun i hi ↦ ?_
  have hir : i < r := Finset.mem_range.mp hi
  rw [qIntPoly_eval_one, Int.natAbs_natCast]
  refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have hOdd : Odd p := hp.odd_of_ne_two fun hp2 ↦ by subst hp2; simp at hkm; omega
  have h2 : p ∣ k + i := hOdd.coprime_two_right.dvd_of_dvd_mul_left hdvd
  have hle := Nat.le_of_dvd (by omega) h2
  omega

/-- Inversion formula `(q^(-2m); q²)_m = (-1)^m q^(-m(m+1)) (q²; q²)_m` in `RatFunc ℚ`. -/
theorem qPochhammer_ratFunc_neg_two_mul_eq (m : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ))))
        ((RatFunc.X : RatFunc ℚ) ^ 2) m =
      (-1 : RatFunc ℚ) ^ m * ((RatFunc.X : RatFunc ℚ) ^ (m * (m + 1)))⁻¹ *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : (RatFunc.X : RatFunc ℚ) ^ (-(2 * ((k + 1 : ℕ) : ℤ))) *
        (RatFunc.X : RatFunc ℚ) ^ 2 =
        (RatFunc.X : RatFunc ℚ) ^ (-(2 * (k : ℤ))) := by
      rw [← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]; congr 1; push_cast; ring
    have h1 : 1 - (RatFunc.X : RatFunc ℚ) ^ (-(2 * ((k + 1 : ℕ) : ℤ))) =
        (-1 : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ (2 * (k + 1)))⁻¹ *
          (1 - (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ k) := by
      rw [show -(2 * ((k + 1 : ℕ) : ℤ)) = -((2 * (k + 1) : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, ← pow_mul, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]
      have hpow0 : (RatFunc.X : RatFunc ℚ) ^ (2 * (k + 1)) ≠ 0 :=
        pow_ne_zero _ RatFunc.X_ne_zero
      field_simp [hpow0]; ring
    have hexp2 : (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) := by ring
    rw [TauCeti.qPochhammer_succ_left, hstep, ih, TauCeti.qPochhammer_succ, h1,
      pow_succ (-1 : RatFunc ℚ) k, hexp2, pow_add, mul_inv]
    ring

end QIntegers

/-! ### Polynomial Reversal, Cyclotomic Symmetry, and `RatFunc.X⁻¹` Clearing -/

section PolynomialReversal

/-- Evaluating `P : Polynomial ℤ` at `RatFunc.X⁻¹` multiplied by `RatFunc.X ^ d` (`d ≥ P.natDegree`)
recovers `Polynomial.toRatFuncInt (P.reverse * Polynomial.X ^ (d - P.natDegree))`. -/
theorem ratFunc_X_pow_mul_aeval_inv (P : Polynomial ℤ) {d : ℕ} (hd : P.natDegree ≤ d) :
    (RatFunc.X : RatFunc ℚ) ^ d * Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) P =
      Polynomial.toRatFuncInt (P.reverse * Polynomial.X ^ (d - P.natDegree)) := by
  have hx0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hxInv0 : (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := inv_ne_zero hx0
  have : Invertible (RatFunc.X : RatFunc ℚ)⁻¹ := invertibleOfNonzero hxInv0
  have hRevRev := Polynomial.eval₂_reverse_mul_pow
    (algebraMap ℤ (RatFunc ℚ)) ((RatFunc.X : RatFunc ℚ)⁻¹) P
  have hInvOf : (⅟((RatFunc.X : RatFunc ℚ)⁻¹)) = (RatFunc.X : RatFunc ℚ) := by
    rw [invOf_eq_inv, inv_inv]
  rw [hInvOf] at hRevRev
  have hMul : (RatFunc.X : RatFunc ℚ) ^ P.natDegree *
      Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) P =
      Polynomial.toRatFuncInt P.reverse := by
    change (RatFunc.X : RatFunc ℚ) ^ P.natDegree *
        Polynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) (RatFunc.X : RatFunc ℚ)⁻¹ P =
      Polynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) (RatFunc.X : RatFunc ℚ) P.reverse
    have hpow : (RatFunc.X : RatFunc ℚ) ^ P.natDegree *
        ((RatFunc.X : RatFunc ℚ)⁻¹) ^ P.natDegree = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    calc (RatFunc.X : RatFunc ℚ) ^ P.natDegree *
          Polynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) (RatFunc.X : RatFunc ℚ)⁻¹ P
        = Polynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) (RatFunc.X : RatFunc ℚ) P.reverse *
            ((RatFunc.X : RatFunc ℚ) ^ P.natDegree *
              ((RatFunc.X : RatFunc ℚ)⁻¹) ^ P.natDegree) := by
            rw [← hRevRev]; ring
      _ = Polynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) (RatFunc.X : RatFunc ℚ) P.reverse := by
          rw [hpow, mul_one]
  have hSplit : (RatFunc.X : RatFunc ℚ) ^ d =
      (RatFunc.X : RatFunc ℚ) ^ (d - P.natDegree) * (RatFunc.X : RatFunc ℚ) ^ P.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hSplit, mul_assoc, hMul, map_mul, map_pow, Polynomial.toRatFuncInt_X, mul_comm]

private lemma cyclotomic_isPrimitiveRoot_in_closure {n : ℕ} (hn : 0 < n) :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ n := by
  let K := AlgebraicClosure ℚ
  have : NeZero n := NeZero.of_pos hn
  have hDeg : (Polynomial.cyclotomic n K).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    have hTot : 0 < n.totient := Nat.totient_pos.mpr hn
    exact_mod_cast hTot.ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n K) hDeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (R := K)).mp hζ⟩

/-- For every `n ≥ 2`, the cyclotomic polynomial `cyclotomic n ℤ` is self-reciprocal:
`(Polynomial.cyclotomic n ℤ).reverse = Polynomial.cyclotomic n ℤ`. -/
theorem cyclotomic_eq_reverse {n : ℕ} (hn : 2 ≤ n) :
    (Polynomial.cyclotomic n ℤ).reverse = Polynomial.cyclotomic n ℤ := by
  have hPos : 0 < n := by omega
  have hMon : (Polynomial.cyclotomic n ℤ).Monic := Polynomial.cyclotomic.monic n ℤ
  have hCyc0 : (Polynomial.cyclotomic n ℤ).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.cyclotomic_coeff_zero ℤ hn]
  have hTrail : (Polynomial.cyclotomic n ℤ).natTrailingDegree = 0 := by
    rw [Polynomial.natTrailingDegree_eq_zero]
    right
    rw [Polynomial.coeff_zero_eq_eval_zero, hCyc0]
    exact one_ne_zero
  have hDeg : (Polynomial.cyclotomic n ℤ).reverse.natDegree =
      (Polynomial.cyclotomic n ℤ).natDegree := by
    rw [Polynomial.reverse_natDegree, hTrail, Nat.sub_zero]
  have hMonRev : (Polynomial.cyclotomic n ℤ).reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hTrail,
      Polynomial.coeff_zero_eq_eval_zero, hCyc0]
  let K := AlgebraicClosure ℚ
  have : NeZero n := NeZero.of_pos hPos
  obtain ⟨ζ, hPrim⟩ := cyclotomic_isPrimitiveRoot_in_closure hPos
  have hInvRoot : IsPrimitiveRoot ζ⁻¹ n := hPrim.inv
  have hζ0 : ζ ≠ 0 := hPrim.ne_zero hPos.ne'
  have : Invertible ζ := invertibleOfNonzero hζ0
  have hRootRev :
      ((Polynomial.cyclotomic n ℤ).reverse.map (Int.castRingHom K)).IsRoot ζ := by
    have hIsRootInv : (Polynomial.cyclotomic n K).IsRoot ζ⁻¹ :=
      (Polynomial.isRoot_cyclotomic_iff (R := K)).mpr hInvRoot
    rw [Polynomial.IsRoot, ← Polynomial.map_cyclotomic_int n K, Polynomial.eval_map]
      at hIsRootInv
    have : Invertible ζ⁻¹ := invertibleOfNonzero (inv_ne_zero hζ0)
    have hRev := (Polynomial.eval₂_reverse_eq_zero_iff (Int.castRingHom K) ζ⁻¹
      (Polynomial.cyclotomic n ℤ)).mpr
    rw [invOf_eq_inv, inv_inv] at hRev
    have hZero : Polynomial.eval₂ (Int.castRingHom K) ζ (Polynomial.cyclotomic n ℤ).reverse = 0 :=
      hRev hIsRootInv
    simpa only [Polynomial.IsRoot, Polynomial.eval_map] using hZero
  have hDvdRat : Polynomial.cyclotomic n ℚ ∣
      (Polynomial.cyclotomic n ℤ).reverse.map (Int.castRingHom ℚ) := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hPrim hPos]
    refine minpoly.dvd ℚ ζ ?_
    have hSub : ((Polynomial.cyclotomic n ℤ).reverse.map (Int.castRingHom ℚ)).map
        (algebraMap ℚ K) =
        (Polynomial.cyclotomic n ℤ).reverse.map (Int.castRingHom K) := by
      rw [Polynomial.map_map]; rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hSub]
    exact hRootRev.eq_zero
  have hDvdInt : Polynomial.cyclotomic n ℤ ∣ (Polynomial.cyclotomic n ℤ).reverse := by
    have hRat : (Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℚ) ∣
        (Polynomial.cyclotomic n ℤ).reverse.map (Int.castRingHom ℚ) := by
      simpa [Polynomial.map_cyclotomic_int] using hDvdRat
    exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast
      (Polynomial.cyclotomic n ℤ) (Polynomial.cyclotomic n ℤ).reverse
      (Polynomial.cyclotomic.monic n ℤ).isPrimitive).mpr hRat
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hMon hMonRev hDvdInt hDeg.le

/-- Reversing an integer polynomial preserves divisibility by `cyclotomic n ℤ ^ 2` when `n ≥ 2`. -/
theorem cyclotomic_sq_dvd_reverse {n : ℕ} (hn : 2 ≤ n) {P : Polynomial ℤ}
    (hdvd : Polynomial.cyclotomic n ℤ ^ 2 ∣ P) :
    Polynomial.cyclotomic n ℤ ^ 2 ∣ P.reverse := by
  obtain ⟨Q, rfl⟩ := hdvd
  have hPow : ((Polynomial.cyclotomic n ℤ ^ 2).reverse) = Polynomial.cyclotomic n ℤ ^ 2 := by
    rw [sq, Polynomial.reverse_mul_of_domain, cyclotomic_eq_reverse hn, ← sq]
  rw [Polynomial.reverse_mul_of_domain, hPow]
  exact dvd_mul_right _ _

/-- Reversing an integer polynomial coprime to `cyclotomic n ℤ ^ 2` preserves coprimality
when `n ≥ 2`. -/
theorem isRelPrime_cyclotomic_sq_reverse {n : ℕ} (hn : 2 ≤ n) {P : Polynomial ℤ}
    (hcop : IsRelPrime (Polynomial.cyclotomic n ℤ ^ 2) P) :
    IsRelPrime (Polynomial.cyclotomic n ℤ ^ 2) P.reverse := by
  have hPos : 0 < n := by omega
  have hirr : Irreducible (Polynomial.cyclotomic n ℤ) :=
    Polynomial.cyclotomic.irreducible hPos
  have hNotDvd : ¬ Polynomial.cyclotomic n ℤ ∣ P := fun hd ↦
    hirr.not_isUnit (hcop (dvd_pow_self _ (by decide)) hd)
  have hNotDvdRev : ¬ Polynomial.cyclotomic n ℤ ∣ P.reverse := by
    intro hdRev
    let K := AlgebraicClosure ℚ
    have : NeZero n := NeZero.of_pos hPos
    obtain ⟨ζ, hPrim⟩ := cyclotomic_isPrimitiveRoot_in_closure hPos
    have hInvRoot : IsPrimitiveRoot ζ⁻¹ n := hPrim.inv
    have hζ0 : ζ ≠ 0 := hPrim.ne_zero hPos.ne'
    have : Invertible ζ := invertibleOfNonzero hζ0
    have hRootRevInv : Polynomial.eval₂ (Int.castRingHom K) ζ⁻¹ P.reverse = 0 := by
      have hIsRoot := (Polynomial.isRoot_cyclotomic_iff (R := K)).mpr hInvRoot
      rw [Polynomial.IsRoot, ← Polynomial.map_cyclotomic_int n K] at hIsRoot
      have hdK : (Polynomial.cyclotomic n ℤ).map (Int.castRingHom K) ∣
          P.reverse.map (Int.castRingHom K) := Polynomial.map_dvd (Int.castRingHom K) hdRev
      have hEv := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdK hIsRoot
      simpa only [Polynomial.eval_map] using hEv
    have hRootP : Polynomial.eval₂ (Int.castRingHom K) ζ P = 0 := by
      have hEq := (Polynomial.eval₂_reverse_eq_zero_iff (Int.castRingHom K) ζ P).mp
      rw [invOf_eq_inv] at hEq
      exact hEq hRootRevInv
    have hMinDvd : minpoly ℚ ζ ∣ P.map (Int.castRingHom ℚ) := by
      refine minpoly.dvd ℚ ζ ?_
      have hSub : (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) =
          P.map (Int.castRingHom K) := by
        rw [Polynomial.map_map]; rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hSub, Polynomial.eval_map]
      exact hRootP
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hPrim hPos,
      ← Polynomial.map_cyclotomic_int n ℚ] at hMinDvd
    exact hNotDvd <| (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast
      (Polynomial.cyclotomic n ℤ) P (Polynomial.cyclotomic.monic n ℤ).isPrimitive).mpr hMinDvd
  have hRel1 : IsRelPrime (Polynomial.cyclotomic n ℤ) P.reverse := by
    intro d hdC hdR
    obtain ⟨c, hc⟩ := hdC
    rcases hirr.isUnit_or_isUnit hc with hd | hcU
    · exact hd
    · obtain ⟨u, rfl⟩ := hcU
      have hCd : Polynomial.cyclotomic n ℤ ∣ d := ⟨(u⁻¹ : (Polynomial ℤ)ˣ), by simp [hc]⟩
      exact (hNotDvdRev (hCd.trans hdR)).elim
  exact hRel1.pow_left

end PolynomialReversal

end Papers.arxiv_2609_05961
