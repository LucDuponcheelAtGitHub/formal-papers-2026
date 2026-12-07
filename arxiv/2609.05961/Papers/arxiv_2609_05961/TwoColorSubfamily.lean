module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Bachraoui, "A $q$-microscope for mock-theta denominator patterns", arXiv:2609.05961
(v1), https://arxiv.org/abs/2609.05961v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2609_05961.TwoColorHelpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Color $q^{2k}$-Subfamily, Zero Congruences, and $q$-Inverted Congruence

Formalization of Section 2 (Corollary 6, Remark 3, Remark 4) of Mohamed El Bachraoui,
*"A $q$-microscope for mock-theta denominator patterns"* (`arXiv:2609.05961v1`):

1. **Two-color $q^{2k}$-subfamily (`twoColorSubfamilyTruncated`,
   `twoColorSubfamilyTruncatedLaurent`, `twoColorSubfamilyOne`)**: defines
   $\mathcal{F}_{m,k}(q, a) := \sum_{j=0}^{m} q^{2j}
   \frac{(aq, q/a; q^2)_j}{(q^2; q^2)_j (q^{2k}; q^2)_j}$, its symmetric Laurent-polynomial lift
   in $K[a, a^{-1}]$, and its $a = 1$ specialization $\mathcal{F}_{m,k}(q, 1)$, proving the
   Guo--Zudilin microscopic congruence modulo $(a - q^{2m+1})(1 - a q^{2m+1})$ and the $a = 1$
   cyclotomic supercongruence modulo $\Phi_{2m+1}(q)^2$ (Corollary 6).
2. **Zero congruences and $k \to \infty$ comparison
   (`modEqInt_cyclotomic_sq_twoColorSubfamily_zero`, `twoColorSubfamily_k_limit_denom_compare`)**:
   proves $\mathcal{F}_{m,k}(q, 1) \equiv 0 \pmod{\Phi_n(q)^2}$ for all $k \ge 2$ and odd
   $n = 2m + 1 \ge 2k - 1$, and records the algebraic comparison showing $(q^{2k}; q^2)_j$ clears
   to the base $b = 0$ denominator companion identity as $k \to \infty$ (Remark 4).
3. **$q$-Inversion at $k = 1$ (`qPochhammer_inv_odd_base`, `qPochhammer_inv_even_base`,
   `twoColorSubfamily_k1_term_inv`, `modEqInt_cyclotomic_sq_twoColorSubfamily_k1_inverted`)**:
   proves the $q \mapsto q^{-1}$ Guo--Zeng $s = 0$ supercongruence
   $\sum_{j=0}^{m} \frac{(q; q^2)_j^2}{(q^2; q^2)_j^2} \equiv (-1)^m q^{-m(m+1)}
   \pmod{\Phi_n(q)^2}$ (Remark 3).

## Main declarations

* `Papers.arxiv_2609_05961.twoColorSubfamilyTruncated`,
  `Papers.arxiv_2609_05961.twoColorSubfamilyTruncatedLaurent`,
  `Papers.arxiv_2609_05961.twoColorSubfamilyOne`
* `Papers.arxiv_2609_05961.microscopeModulus_dvd_twoColorSubfamilyTruncatedLaurent_sub`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_twoColorSubfamily_of_isRelPrime`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_twoColorSubfamily`
* `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_twoColorSubfamily_zero`,
  `Papers.arxiv_2609_05961.twoColorSubfamily_k_limit_denom_compare`
* `Papers.arxiv_2609_05961.qPochhammer_inv_odd_base`,
  `Papers.arxiv_2609_05961.qPochhammer_inv_even_base`,
  `Papers.arxiv_2609_05961.twoColorSubfamily_k1_term_inv`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_twoColorSubfamily_k1_inverted`

## Source correspondence

* `q_supercongruences_2color_mock_v3.tex`, `\label{eq:Fk-phi2-new}`:
  `twoColorSubfamilyTruncated`, `twoColorSubfamilyTruncatedLaurent`, `twoColorSubfamilyOne`,
  `microscopeModulus_dvd_twoColorSubfamilyTruncatedLaurent_sub`,
  `modEqInt_cyclotomic_sq_twoColorSubfamily_of_isRelPrime`,
  `modEqInt_cyclotomic_sq_twoColorSubfamily`.
* `q_supercongruences_2color_mock_v3.tex`,
  `\label{rem:zero-family}`: `modEqInt_cyclotomic_sq_twoColorSubfamily_zero`,
  `twoColorSubfamily_k_limit_denom_compare`.
* `q_supercongruences_2color_mock_v3.tex`,
  `\label{rem:k1-gz}`: `qPochhammer_inv_odd_base`, `qPochhammer_inv_even_base`,
  `twoColorSubfamily_k1_term_inv`, `modEqInt_cyclotomic_sq_twoColorSubfamily_k1_inverted`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_05961

/-! ### Two-Color $q^{2k}$-Subfamily (Corollary 6, Remarks 3 and 4) -/

section TwoColorSubfamily

variable {K : Type*} [Field K]

/-- The truncated two-color $q^{2k}$-subfamily
$\mathcal{F}_{m,k}(q, a) := \sum_{j=0}^{m} q^{2j}
\frac{(aq, q/a; q^2)_j}{(q^2; q^2)_j (q^{2k}; q^2)_j}$ over a field `K`. -/
def twoColorSubfamilyTruncated (q a : K) (m k : ℕ) : K :=
  denomFamilyTruncated q a (q ^ (2 * k)) m

/-- Definitional unfolding of `twoColorSubfamilyTruncated`. -/
theorem twoColorSubfamilyTruncated_def (q a : K) (m k : ℕ) :
    twoColorSubfamilyTruncated q a m k = denomFamilyTruncated q a (q ^ (2 * k)) m := by
  simp [twoColorSubfamilyTruncated]

/-- Laurent polynomial lift of $\mathcal{F}_{m,k}(q, a)$ in `LaurentPolynomial K`. -/
noncomputable def twoColorSubfamilyTruncatedLaurent (q : K) (m k : ℕ) : LaurentPolynomial K :=
  denomFamilyTruncatedLaurent q (q ^ (2 * k)) m

/-- Definitional unfolding of `twoColorSubfamilyTruncatedLaurent`. -/
theorem twoColorSubfamilyTruncatedLaurent_def (q : K) (m k : ℕ) :
    twoColorSubfamilyTruncatedLaurent q m k = denomFamilyTruncatedLaurent q (q ^ (2 * k)) m := by
  simp [twoColorSubfamilyTruncatedLaurent]

/-- The $a = 1$ specialization $\mathcal{F}_{m,k}(q, 1) := \sum_{j=0}^{m} q^{2j}
\frac{(q; q^2)_j^2}{(q^2; q^2)_j (q^{2k}; q^2)_j}$ over a field `K`. -/
def twoColorSubfamilyOne (q : K) (m k : ℕ) : K :=
  ∑ j ∈ Finset.range (m + 1),
    q ^ (2 * j) * TauCeti.qPochhammer q (q ^ 2) j ^ 2 /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer (q ^ (2 * k)) (q ^ 2) j)

/-- Definitional expansion of `twoColorSubfamilyOne`. -/
theorem twoColorSubfamilyOne_def (q : K) (m k : ℕ) :
    twoColorSubfamilyOne q m k =
      ∑ j ∈ Finset.range (m + 1),
        q ^ (2 * j) * TauCeti.qPochhammer q (q ^ 2) j ^ 2 /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ (2 * k)) (q ^ 2) j) := by
  simp [twoColorSubfamilyOne]

/-- Evaluating `twoColorSubfamilyTruncated q 1 m k` yields `twoColorSubfamilyOne q m k`. -/
@[simp, grind =]
theorem twoColorSubfamilyTruncated_one (q : K) (m k : ℕ) :
    twoColorSubfamilyTruncated q 1 m k = twoColorSubfamilyOne q m k := by
  rw [twoColorSubfamilyTruncated_def, twoColorSubfamilyOne_def, denomFamilyTruncated_def]
  refine Finset.sum_congr rfl fun j _hj ↦ ?_
  rw [denomFamilyTerm_def, one_mul, inv_one, mul_one, ← sq (TauCeti.qPochhammer q (q ^ 2) j)]

/-- **Corollary 6, first part**: for every
$k \ge 1$ and $m \in \mathbb{N}$ ($n = 2m + 1$), in $\mathbb{Q}(q)[a, a^{-1}]$,
$$\mathcal{F}_{m,k}(q, a) \equiv q^{2m(m+1)} \frac{(q^{2k - n - 1}; q^2)_m}{(q^{2k}; q^2)_m}
\pmod{(a - q^n)(1 - a q^n)}.$$ -/
theorem microscopeModulus_dvd_twoColorSubfamilyTruncatedLaurent_sub (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      twoColorSubfamilyTruncatedLaurent (RatFunc.X : RatFunc ℚ) m k -
        LaurentPolynomial.C
          ((RatFunc.X : RatFunc ℚ) ^ (2 * m * (m + 1)) *
            TauCeti.qPochhammer
              ((RatFunc.X : RatFunc ℚ) ^ (2 * (k : ℤ) - (2 * (m : ℤ) + 1) - 1))
              ((RatFunc.X : RatFunc ℚ) ^ 2) m /
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k))
              ((RatFunc.X : RatFunc ℚ) ^ 2) m) := by
  rw [twoColorSubfamilyTruncatedLaurent_def]
  have h := microscopeModulus_dvd_denomFamilyTruncatedLaurent_sub
    (b := (RatFunc.X : RatFunc ℚ) ^ (2 * k)) m RatFunc.X_ne_zero
    (by rw [← pow_mul]; exact ratFunc_X_pow_ne_one_of_pos (by omega))
    (ratFunc_qPochhammer_X_sq_ne_zero m) (ratFunc_qPochhammer_X_even_pow_ne_zero hk m)
  have hexp : (RatFunc.X : RatFunc ℚ) ^ (2 * k) *
      (RatFunc.X : RatFunc ℚ) ^ (-(2 * (m : ℤ) + 2)) =
      (RatFunc.X : RatFunc ℚ) ^ (2 * (k : ℤ) - (2 * (m : ℤ) + 1) - 1) := by
    rw [← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]; congr 1; push_cast; ring
  rw [hexp] at h
  exact h

/-- **Corollary 6, second part (general coprimality form)**: if $k \ge 1$ and $\Phi_{2m+1}(q)$
is coprime to $(q^{2k}; q^2)_m$ in
$\mathbb{Z}[q]$, then in $\mathbb{Q}(q)$,
$$\mathcal{F}_{m,k}(q, 1) \equiv q^{2m(m+1)} \frac{(q^{2k - (2m+1) - 1}; q^2)_m}{(q^{2k}; q^2)_m}
\pmod{\Phi_{2m+1}(q)^2}.$$ -/
theorem modEqInt_cyclotomic_sq_twoColorSubfamily_of_isRelPrime (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hcop : IsRelPrime (Polynomial.cyclotomic (2 * m + 1) ℤ)
      (TauCeti.qPochhammer (Polynomial.X ^ (2 * k)) (Polynomial.X ^ 2) m)) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      (twoColorSubfamilyOne (RatFunc.X : RatFunc ℚ) m k)
      ((RatFunc.X : RatFunc ℚ) ^ (2 * m * (m + 1)) *
        TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) ^ (2 * (k : ℤ) - (2 * (m : ℤ) + 1) - 1))
          ((RatFunc.X : RatFunc ℚ) ^ 2) m /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k))
          ((RatFunc.X : RatFunc ℚ) ^ 2) m) := by
  let D : Polynomial ℤ :=
    TauCeti.qPochhammer (Polynomial.X ^ 2) (Polynomial.X ^ 2) m *
      TauCeti.qPochhammer (Polynomial.X ^ (2 * k)) (Polynomial.X ^ 2) m
  have hD0 : D ≠ 0 := mul_ne_zero (poly_qPochhammer_ne_zero_of_eval_zero (by simp) m)
    (poly_qPochhammer_ne_zero_of_eval_zero (by simp [show 2 * k ≠ 0 by omega]) m)
  have hDcop : IsRelPrime (Polynomial.cyclotomic (2 * m + 1) ℤ) D :=
    (Polynomial.isRelPrime_cyclotomic_qPochhammer_X_sq rfl le_rfl).mul_right hcop
  let qL : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  let rhsL : LaurentPolynomial ℤ :=
    qL ^ (2 * m * (m + 1)) *
      TauCeti.qPochhammer (LaurentPolynomial.T (2 * (k : ℤ) - (2 * (m : ℤ) + 1) - 1))
        (qL ^ 2) m
  let F : LaurentPolynomial (LaurentPolynomial ℤ) :=
    (∑ j ∈ Finset.range (m + 1),
      LaurentPolynomial.C
        (((Polynomial.X : Polynomial ℤ) ^ (2 * j) *
          TauCeti.qPochhammer ((Polynomial.X ^ 2) * (Polynomial.X ^ 2) ^ j)
            (Polynomial.X ^ 2) (m - j) *
          TauCeti.qPochhammer ((Polynomial.X ^ (2 * k)) * (Polynomial.X ^ 2) ^ j)
            (Polynomial.X ^ 2) (m - j)).toLaurent) *
        LaurentPolynomial.pairedQPochhammer Polynomial.X.toLaurent
          (Polynomial.X.toLaurent ^ 2) j) -
    LaurentPolynomial.C ((TauCeti.qPochhammer (Polynomial.X ^ 2) (Polynomial.X ^ 2) m).toLaurent *
      rhsL)
  refine modEqInt_cyclotomic_sq_of_microscopeRat (by omega) F hD0 hDcop ?_
    (microscopeModulus_dvd_twoColorSubfamilyTruncatedLaurent_sub m hk) ?_
  · rw [twoColorSubfamilyTruncatedLaurent_def, map_sub, map_sum,
      denomFamilyTruncatedLaurent_def, mul_sub]
    refine congr_arg₂ (· - ·) ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hD_rat : Polynomial.toRatFuncInt D =
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
            TauCeti.qPochhammer (((RatFunc.X : RatFunc ℚ) ^ 2) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
              ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j)) *
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k))
              ((RatFunc.X : RatFunc ℚ) ^ 2) j *
            TauCeti.qPochhammer
              (((RatFunc.X : RatFunc ℚ) ^ (2 * k)) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
              ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j)) := by
        dsimp only [D]
        rw [← cleared_qPochhammer_mul (Polynomial.X ^ 2) (Polynomial.X ^ 2) hjm,
          ← cleared_qPochhammer_mul (Polynomial.X ^ (2 * k)) (Polynomial.X ^ 2) hjm,
          map_mul, map_mul, map_mul,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer]
        simp only [map_mul, map_pow, Polynomial.toRatFuncInt_X]
      have hQj := qPochhammer_ne_zero_of_le hjm (ratFunc_qPochhammer_X_sq_ne_zero m)
      have hBj := qPochhammer_ne_zero_of_le hjm (ratFunc_qPochhammer_X_even_pow_ne_zero hk m)
      have hCoeff : Polynomial.toRatFuncInt
          ((Polynomial.X : Polynomial ℤ) ^ (2 * j) *
            TauCeti.qPochhammer ((Polynomial.X ^ 2) * (Polynomial.X ^ 2) ^ j)
              (Polynomial.X ^ 2) (m - j) *
            TauCeti.qPochhammer ((Polynomial.X ^ (2 * k)) * (Polynomial.X ^ 2) ^ j)
              (Polynomial.X ^ 2) (m - j)) =
          Polynomial.toRatFuncInt D *
            ((RatFunc.X : RatFunc ℚ) ^ (2 * j) /
              (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
                TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k))
                  ((RatFunc.X : RatFunc ℚ) ^ 2) j)) := by
        rw [map_mul, map_mul, map_pow, Polynomial.toRatFuncInt_X,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer]
        simp only [map_mul, map_pow, Polynomial.toRatFuncInt_X]
        rw [hD_rat]; field_simp [hQj, hBj]
      rw [map_mul, mapRingHom_C_laurent, LaurentPolynomial.toRatFuncInt_toLaurent,
        LaurentPolynomial.map_pairedQPochhammer, map_pow, LaurentPolynomial.toRatFuncInt_toLaurent,
        Polynomial.toRatFuncInt_X, ← mul_assoc, ← map_mul LaurentPolynomial.C, hCoeff]
    · have hRhsRat : LaurentPolynomial.toRatFuncInt
          ((TauCeti.qPochhammer (Polynomial.X ^ 2) (Polynomial.X ^ 2) m).toLaurent * rhsL) =
          Polynomial.toRatFuncInt D *
            ((RatFunc.X : RatFunc ℚ) ^ (2 * m * (m + 1)) *
              TauCeti.qPochhammer
                ((RatFunc.X : RatFunc ℚ) ^ (2 * (k : ℤ) - (2 * (m : ℤ) + 1) - 1))
                ((RatFunc.X : RatFunc ℚ) ^ 2) m /
              TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k))
                ((RatFunc.X : RatFunc ℚ) ^ 2) m) := by
        dsimp only [D, rhsL, qL]
        rw [map_mul, LaurentPolynomial.toRatFuncInt_toLaurent, map_mul, map_pow,
          TauCeti.map_qPochhammer LaurentPolynomial.toRatFuncInt, map_pow,
          LaurentPolynomial.toRatFuncInt_T, LaurentPolynomial.toRatFuncInt_T, zpow_one,
          map_mul, toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer]
        simp only [map_pow, Polynomial.toRatFuncInt_X]
        have hBm := ratFunc_qPochhammer_X_even_pow_ne_zero hk m
        field_simp [hBm]
      rw [mapRingHom_C_laurent, hRhsRat, map_mul LaurentPolynomial.C]
  · rw [twoColorSubfamilyTruncatedLaurent_def, map_sub, LaurentPolynomial.evalOne_C,
      ← twoColorSubfamilyTruncated_one (RatFunc.X : RatFunc ℚ) m k, twoColorSubfamilyTruncated_def]
    simp [evalOne_denomFamilyTruncatedLaurent]

/-- **Corollary 6, coprime range `1 ≤ k ≤ m + 1`**:
for every $m \in \mathbb{N}$ and $1 \le k \le m + 1$,
$$\mathcal{F}_{m,k}(q, 1) \equiv q^{2m(m+1)} \frac{(q^{2k - (2m+1) - 1}; q^2)_m}{(q^{2k}; q^2)_m}
\pmod{\Phi_{2m+1}(q)^2}.$$ -/
theorem modEqInt_cyclotomic_sq_twoColorSubfamily {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      (twoColorSubfamilyOne (RatFunc.X : RatFunc ℚ) m k)
      ((RatFunc.X : RatFunc ℚ) ^ (2 * m * (m + 1)) *
        TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) ^ (2 * (k : ℤ) - (2 * (m : ℤ) + 1) - 1))
          ((RatFunc.X : RatFunc ℚ) ^ 2) m /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k))
          ((RatFunc.X : RatFunc ℚ) ^ 2) m) :=
  modEqInt_cyclotomic_sq_twoColorSubfamily_of_isRelPrime m hk1
    (Polynomial.isRelPrime_cyclotomic_qPochhammer_X_even_pow rfl hk1 hkm le_rfl)

/-- **Remark 4, zero-congruence family**: for fixed $k \ge 2$ and
every odd $n = 2m + 1 \ge 2k - 1$,
$$\sum_{j=0}^{m} q^{2j} \frac{(q; q^2)_j^2}{(q^2; q^2)_j (q^{2k}; q^2)_j}
\equiv 0 \pmod{\Phi_n(q)^2}.$$ -/
theorem modEqInt_cyclotomic_sq_twoColorSubfamily_zero {m k : ℕ} (hk2 : 2 ≤ k)
    (hn : 2 * k - 1 ≤ 2 * m + 1) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      (twoColorSubfamilyOne (RatFunc.X : RatFunc ℚ) m k) 0 := by
  have hkm : k ≤ m + 1 := by omega
  have hCong := modEqInt_cyclotomic_sq_twoColorSubfamily (by omega : 1 ≤ k) hkm
  have hZero : TauCeti.qPochhammer
      ((RatFunc.X : RatFunc ℚ) ^ (2 * (k : ℤ) - (2 * (m : ℤ) + 1) - 1))
      ((RatFunc.X : RatFunc ℚ) ^ 2) m = 0 := by
    rw [TauCeti.qPochhammer_eq_zero_iff]
    refine ⟨m + 1 - k, by omega, ?_⟩
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]
    have hexp : 2 * (k : ℤ) - (2 * (m : ℤ) + 1) - 1 +
        ((2 * (m + 1 - k) : ℕ) : ℤ) = 0 := by
      zify [hkm]; ring
    rw [hexp, zpow_zero]
  rw [hZero, mul_zero, zero_div] at hCong
  exact hCong

/-- **Remark 4, $k \to \infty$ comparison**:
clearing the $(q^{2k}; q^2)_j$ factor from the `j`-th term of $\mathcal{F}_{m,k}(q, a)$ yields the
`j`-th term of the $b = 0$ companion $\mathcal{T}_m(q, a; 0)$ over any field `K` (corresponding
formally to $(q^{2k}; q^2)_j \to 1$ as $k \to \infty$ in `\label{eq:b0-micro}`). -/
theorem twoColorSubfamily_k_limit_denom_compare {q : K} (a : K) (j k : ℕ)
    (hkDen : TauCeti.qPochhammer (q ^ (2 * k)) (q ^ 2) j ≠ 0) :
    TauCeti.qPochhammer (q ^ (2 * k)) (q ^ 2) j *
        denomFamilyTerm q a (q ^ (2 * k)) j =
      denomFamilyTerm q a 0 j := by
  rw [denomFamilyTerm_def, denomFamilyTerm_def, TauCeti.qPochhammer_zero_left]
  field_simp [hkDen]

/-- $q$-inversion identity for $(q^{-1}; q^{-2})_j$:
$(q^{-1}; q^{-2})_j = (-1)^j q^{-j^2} (q; q^2)_j$ over any field `K` with `q ≠ 0`. -/
theorem qPochhammer_inv_odd_base {q : K} (hq : q ≠ 0) (j : ℕ) :
    TauCeti.qPochhammer q⁻¹ (q⁻¹ ^ 2) j =
      (-1 : K) ^ j * q⁻¹ ^ (j ^ 2) * TauCeti.qPochhammer q (q ^ 2) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih]
    have h1 : 1 - q⁻¹ * (q⁻¹ ^ 2) ^ j =
        (-1 : K) * q⁻¹ ^ (2 * j + 1) * (1 - q * (q ^ 2) ^ j) := by
      rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_succ']
      calc 1 - q⁻¹ ^ (2 * j + 1)
          = (q⁻¹ * q) ^ (2 * j + 1) - q⁻¹ ^ (2 * j + 1) := by
              rw [inv_mul_cancel₀ hq, one_pow]
        _ = (-1 : K) * q⁻¹ ^ (2 * j + 1) * (1 - q ^ (2 * j + 1)) := by
              rw [mul_pow]; ring
    have hexp : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
    rw [h1, pow_succ (-1 : K) j, hexp, pow_add]; ring

/-- $q$-inversion identity for $(q^{-2}; q^{-2})_j$:
$(q^{-2}; q^{-2})_j = (-1)^j q^{-j(j+1)} (q^2; q^2)_j$ over any field `K` with `q ≠ 0`. -/
theorem qPochhammer_inv_even_base {q : K} (hq : q ≠ 0) (j : ℕ) :
    TauCeti.qPochhammer (q⁻¹ ^ 2) (q⁻¹ ^ 2) j =
      (-1 : K) ^ j * q⁻¹ ^ (j * (j + 1)) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih]
    have h1 : 1 - q⁻¹ ^ 2 * (q⁻¹ ^ 2) ^ j =
        (-1 : K) * q⁻¹ ^ (2 * (j + 1)) * (1 - q ^ 2 * (q ^ 2) ^ j) := by
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
      have hidx : 2 + 2 * j = 2 * (j + 1) := by ring
      rw [hidx]
      calc 1 - q⁻¹ ^ (2 * (j + 1))
          = (q⁻¹ * q) ^ (2 * (j + 1)) - q⁻¹ ^ (2 * (j + 1)) := by
              rw [inv_mul_cancel₀ hq, one_pow]
        _ = (-1 : K) * q⁻¹ ^ (2 * (j + 1)) * (1 - q ^ (2 * (j + 1))) := by
              rw [mul_pow]; ring
    have hexp : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
    rw [h1, pow_succ (-1 : K) j, hexp, pow_add]; ring

/-- Termwise $q \mapsto q^{-1}$ invariance at $k = 1$:
$q^{-2j} \frac{(q^{-1}; q^{-2})_j^2}{(q^{-2}; q^{-2})_j^2} =
\frac{(q; q^2)_j^2}{(q^2; q^2)_j^2}$ whenever $q \ne 0$ and $(q^2; q^2)_j \ne 0$. -/
theorem twoColorSubfamily_k1_term_inv {q : K} (hq : q ≠ 0) {j : ℕ}
    (hEven : TauCeti.qPochhammer (q ^ 2) (q ^ 2) j ≠ 0) :
    (q⁻¹) ^ (2 * j) *
        (TauCeti.qPochhammer q⁻¹ (q⁻¹ ^ 2) j ^ 2 /
          TauCeti.qPochhammer (q⁻¹ ^ 2) (q⁻¹ ^ 2) j ^ 2) =
      TauCeti.qPochhammer q (q ^ 2) j ^ 2 / TauCeti.qPochhammer (q ^ 2) (q ^ 2) j ^ 2 := by
  rw [qPochhammer_inv_odd_base hq j, qPochhammer_inv_even_base hq j]
  have hqinv : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hexp : 2 * j + 2 * j ^ 2 = 2 * (j * (j + 1)) := by ring
  calc (q⁻¹) ^ (2 * j) *
        (((-1 : K) ^ j * q⁻¹ ^ (j ^ 2) * TauCeti.qPochhammer q (q ^ 2) j) ^ 2 /
          ((-1 : K) ^ j * q⁻¹ ^ (j * (j + 1)) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) j) ^ 2)
      = ((q⁻¹ ^ (2 * j) * (q⁻¹ ^ (j ^ 2)) ^ 2) / (q⁻¹ ^ (j * (j + 1))) ^ 2) *
          (TauCeti.qPochhammer q (q ^ 2) j ^ 2 / TauCeti.qPochhammer (q ^ 2) (q ^ 2) j ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp [hqinv, hEven]
    _ = ((q⁻¹ ^ (2 * j) * q⁻¹ ^ (2 * j ^ 2)) / q⁻¹ ^ (2 * (j * (j + 1)))) *
          (TauCeti.qPochhammer q (q ^ 2) j ^ 2 / TauCeti.qPochhammer (q ^ 2) (q ^ 2) j ^ 2) := by
        rw [← pow_mul, ← pow_mul, mul_comm (j ^ 2) 2, mul_comm (j * (j + 1)) 2]
    _ = TauCeti.qPochhammer q (q ^ 2) j ^ 2 / TauCeti.qPochhammer (q ^ 2) (q ^ 2) j ^ 2 := by
        rw [← pow_add, hexp, div_self (pow_ne_zero _ hqinv), one_mul]

/-- **Remark 3** (`\label{rem:k1-gz}`, inverted Guo--Zeng $s = 0$ form): for every odd
$n = 2m + 1$ with $m \ge 1$ (in particular, every odd prime $p = 2m + 1$),
$$\sum_{j=0}^{m} \frac{(q; q^2)_j^2}{(q^2; q^2)_j^2}
\equiv (-1)^m q^{-m(m+1)} \pmod{\Phi_n(q)^2}.$$ -/
theorem modEqInt_cyclotomic_sq_twoColorSubfamily_k1_inverted {m : ℕ} (hm : 1 ≤ m) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      (∑ j ∈ Finset.range (m + 1),
        TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 /
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2)
      ((-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (-((m * (m + 1) : ℕ) : ℤ))) := by
  have hn2 : 2 ≤ 2 * m + 1 := by omega
  have hBase := modEqInt_cyclotomic_sq_twoColorSubfamily (m := m) (k := 1) le_rfl (by omega)
  have hRhsEval : (RatFunc.X : RatFunc ℚ) ^ (2 * m * (m + 1)) *
      TauCeti.qPochhammer
        ((RatFunc.X : RatFunc ℚ) ^ (2 * ((1 : ℕ) : ℤ) - (2 * (m : ℤ) + 1) - 1))
        ((RatFunc.X : RatFunc ℚ) ^ 2) m /
      TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * 1))
        ((RatFunc.X : RatFunc ℚ) ^ 2) m =
      (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m * (m + 1)) := by
    have hexp : 2 * ((1 : ℕ) : ℤ) - (2 * (m : ℤ) + 1) - 1 = -(2 * (m : ℤ)) := by ring
    rw [hexp, mul_one, qPochhammer_ratFunc_neg_two_mul_eq]
    have hpow2 : (RatFunc.X : RatFunc ℚ) ^ (2 * m * (m + 1)) =
        (RatFunc.X : RatFunc ℚ) ^ (m * (m + 1)) * (RatFunc.X : RatFunc ℚ) ^ (m * (m + 1)) := by
      rw [← pow_add]; congr 1; ring
    have hq2 := ratFunc_qPochhammer_X_sq_ne_zero m
    have hxm : (RatFunc.X : RatFunc ℚ) ^ (m * (m + 1)) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    rw [hpow2]; field_simp [hq2, hxm]
  rw [hRhsEval] at hBase
  obtain ⟨A₁, A₂, hA₂0, hEq, hDvd, hCop⟩ := hBase
  let D₀ : Polynomial ℤ :=
    TauCeti.qPochhammer (Polynomial.X ^ 2) (Polynomial.X ^ 2) m ^ 2
  have hD₀0 : D₀ ≠ 0 := pow_ne_zero 2 (poly_qPochhammer_ne_zero_of_eval_zero (by simp) m)
  let N₀ : Polynomial ℤ :=
    (∑ j ∈ Finset.range (m + 1),
      (Polynomial.X : Polynomial ℤ) ^ (2 * j) *
        TauCeti.qPochhammer Polynomial.X (Polynomial.X ^ 2) j ^ 2 *
        TauCeti.qPochhammer ((Polynomial.X ^ 2) * (Polynomial.X ^ 2) ^ j)
          (Polynomial.X ^ 2) (m - j) ^ 2) -
    (-1 : Polynomial ℤ) ^ m * Polynomial.X ^ (m * (m + 1)) * D₀
  have hN₀_rat : Polynomial.toRatFuncInt N₀ / Polynomial.toRatFuncInt D₀ =
      twoColorSubfamilyOne (RatFunc.X : RatFunc ℚ) m 1 -
        (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m * (m + 1)) := by
    have hD₀rat : Polynomial.toRatFuncInt D₀ =
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) m ^ 2 := by
      dsimp only [D₀]; rw [map_pow, toRatFuncInt_qPochhammer]; simp
    have hN₀rat : Polynomial.toRatFuncInt N₀ =
        Polynomial.toRatFuncInt D₀ *
          (twoColorSubfamilyOne (RatFunc.X : RatFunc ℚ) m 1 -
            (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m * (m + 1))) := by
      dsimp only [N₀]
      rw [map_sub, map_sum, twoColorSubfamilyOne_def, mul_sub]
      refine congr_arg₂ (· - ·) ?_ ?_
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hSplit : Polynomial.toRatFuncInt D₀ =
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 *
              TauCeti.qPochhammer
                (((RatFunc.X : RatFunc ℚ) ^ 2) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
                ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j) ^ 2 := by
          rw [hD₀rat, ← cleared_qPochhammer_mul ((RatFunc.X : RatFunc ℚ) ^ 2)
            ((RatFunc.X : RatFunc ℚ) ^ 2) hjm, mul_pow]
        have hQj : TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2)
            ((RatFunc.X : RatFunc ℚ) ^ 2) j ≠ 0 :=
          qPochhammer_ne_zero_of_le hjm (ratFunc_qPochhammer_X_sq_ne_zero m)
        rw [map_mul, map_mul, map_pow, map_pow, map_pow, Polynomial.toRatFuncInt_X,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer]
        simp only [map_mul, map_pow, Polynomial.toRatFuncInt_X, mul_one]
        rw [hSplit]; field_simp [hQj]
      · rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, Polynomial.toRatFuncInt_X]; ring
    rw [hN₀rat, mul_div_cancel_left₀ _ (Polynomial.toRatFuncInt_ne_zero hD₀0)]
  have hCross : N₀ * A₂ = A₁ * D₀ := by
    apply Polynomial.toRatFuncInt_injective
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (Polynomial.toRatFuncInt_ne_zero hD₀0)
      (Polynomial.toRatFuncInt_ne_zero hA₂0)).mp (hN₀_rat.trans hEq)
  set d₁ := max A₁.natDegree A₂.natDegree
  set d₂ := D₀.natDegree
  let R₁ : Polynomial ℤ :=
    (A₁.reverse * Polynomial.X ^ (d₁ - A₁.natDegree)) * D₀.reverse
  let R₂ : Polynomial ℤ :=
    (A₂.reverse * Polynomial.X ^ (d₁ - A₂.natDegree)) * D₀.reverse
  have hD₀_rev0 : D₀.reverse ≠ 0 := mt Polynomial.reverse_eq_zero.mp hD₀0
  have hA₂_rev0 : A₂.reverse ≠ 0 := mt Polynomial.reverse_eq_zero.mp hA₂0
  have hR₂0 : R₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA₂_rev0 (pow_ne_zero _ Polynomial.X_ne_zero)) hD₀_rev0
  have hDvdR₁ : Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2 ∣ R₁ :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (cyclotomic_sq_dvd_reverse hn2 hDvd) _) _
  have hCopR₂ : IsRelPrime (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2) R₂ := by
    refine ((isRelPrime_cyclotomic_sq_reverse hn2 hCop).mul_right ?_).mul_right ?_
    · exact (Polynomial.isRelPrime_cyclotomic_X (by omega)).pow_left.pow_right
    · refine isRelPrime_cyclotomic_sq_reverse hn2 ?_
      exact ((Polynomial.isRelPrime_cyclotomic_qPochhammer_X_sq rfl le_rfl).pow_right).pow_left
  refine ⟨R₁, R₂, hR₂0, ?_, hDvdR₁, hCopR₂⟩
  have hAevalCross :
      Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) N₀ *
        Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₂ =
      Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₁ *
        Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀ := by
    simpa only [map_mul] using congrArg (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹)) hCross
  have hInvN₀ : Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) N₀ =
      Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀ *
        ((∑ j ∈ Finset.range (m + 1),
          TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 /
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2) -
          (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (-((m * (m + 1) : ℕ) : ℤ))) := by
    let ev : Polynomial ℤ →+* RatFunc ℚ :=
      (Polynomial.aeval (R := ℤ) ((RatFunc.X : RatFunc ℚ)⁻¹)).toRingHom
    change ev N₀ = ev D₀ * _
    dsimp only [N₀, D₀]
    rw [map_sub, map_sum, mul_sub]
    refine congr_arg₂ (· - ·) ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hD₀inv : (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹)
            (TauCeti.qPochhammer ((Polynomial.X : Polynomial ℤ) ^ 2)
              ((Polynomial.X : Polynomial ℤ) ^ 2) m)) ^ 2 =
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2)
              ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) j ^ 2 *
            TauCeti.qPochhammer
              (((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) * ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) ^ j)
              ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) (m - j) ^ 2 := by
        change (ev (TauCeti.qPochhammer ((Polynomial.X : Polynomial ℤ) ^ 2)
            ((Polynomial.X : Polynomial ℤ) ^ 2) m)) ^ 2 = _
        rw [TauCeti.map_qPochhammer ev]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
        rw [← cleared_qPochhammer_mul ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2)
          ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) hjm, mul_pow]
      have hQj_even : TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2)
          ((RatFunc.X : RatFunc ℚ) ^ 2) j ≠ 0 :=
        qPochhammer_ne_zero_of_le hjm (ratFunc_qPochhammer_X_sq_ne_zero m)
      have hQj_inv : TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2)
          ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) j ≠ 0 := by
        rw [qPochhammer_inv_even_base RatFunc.X_ne_zero j]
        exact mul_ne_zero
          (mul_ne_zero (pow_ne_zero _ (by norm_num))
            (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)))
          hQj_even
      rw [map_mul, map_mul, map_pow, map_pow, map_pow,
        TauCeti.map_qPochhammer ev, TauCeti.map_qPochhammer ev]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_mul, map_pow, Polynomial.aeval_X]
      rw [hD₀inv]
      have hTerm := twoColorSubfamily_k1_term_inv RatFunc.X_ne_zero hQj_even
      have hTermMul :
          (RatFunc.X : RatFunc ℚ)⁻¹ ^ (2 * j) *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ)⁻¹) ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) j ^ 2 =
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2)
              ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) j ^ 2 *
            (TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 /
              TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2)
                ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2) := by
        rw [← hTerm, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero 2 hQj_inv)]
      rw [hTermMul]; ring
    · rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X,
        zpow_neg, zpow_natCast, inv_pow]
      ring
  have hRatId :
      (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
        (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀ *
          (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₂ *
            ((∑ j ∈ Finset.range (m + 1),
              TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 /
                TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2)
                  ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2) -
              (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (-((m * (m + 1) : ℕ) : ℤ))))) =
      (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
        (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₁ *
          Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀) := by
    calc (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
          (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀ *
            (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₂ * _))
        = (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
            (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) N₀ *
              Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₂) := by
            rw [hInvN₀]; ring
      _ = (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
            (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₁ *
              Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀) := by
            rw [hAevalCross]
  have hLHS_poly : (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
      (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀ *
        Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₂) =
      Polynomial.toRatFuncInt R₂ := by
    have hA₂_inv :=
      ratFunc_X_pow_mul_aeval_inv A₂ (d := d₁) (le_max_right A₁.natDegree A₂.natDegree)
    have hD₀_inv := ratFunc_X_pow_mul_aeval_inv D₀ (d := d₂) (le_refl d₂)
    rw [Nat.sub_self, pow_zero, mul_one] at hD₀_inv
    dsimp only [R₂]
    rw [map_mul, ← hA₂_inv, ← hD₀_inv, pow_add]
    ring
  have hRHS_poly : (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
      (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₁ *
        Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀) =
      Polynomial.toRatFuncInt R₁ := by
    have hA₁_inv :=
      ratFunc_X_pow_mul_aeval_inv A₁ (d := d₁) (le_max_left A₁.natDegree A₂.natDegree)
    have hD₀_inv := ratFunc_X_pow_mul_aeval_inv D₀ (d := d₂) (le_refl d₂)
    rw [Nat.sub_self, pow_zero, mul_one] at hD₀_inv
    dsimp only [R₁]
    rw [map_mul, ← hA₁_inv, ← hD₀_inv, pow_add]
    ring
  rw [eq_div_iff (Polynomial.toRatFuncInt_ne_zero hR₂0), ← hLHS_poly, ← hRHS_poly, mul_comm
    ((∑ j ∈ Finset.range (m + 1), _) - _)]
  calc (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
        (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀ *
          Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₂) *
        ((∑ j ∈ Finset.range (m + 1),
          TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 /
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2) -
          (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (-((m * (m + 1) : ℕ) : ℤ)))
      = (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
          (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀ *
            (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₂ *
              ((∑ j ∈ Finset.range (m + 1),
                TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 /
                  TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2)
                    ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2) -
                (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (-((m * (m + 1) : ℕ) : ℤ))))) := by
          ring
    _ = (RatFunc.X : RatFunc ℚ) ^ (d₁ + d₂) *
          (Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) A₁ *
            Polynomial.aeval ((RatFunc.X : RatFunc ℚ)⁻¹) D₀) := hRatId

end TwoColorSubfamily

end Papers.arxiv_2609_05961
