module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Bachraoui, "A $q$-microscope for mock-theta denominator patterns", arXiv:2609.05961
(v1), https://arxiv.org/abs/2609.05961v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.NumberTheory.Supercongruence.QSupercongruence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-Parameter Mock-Theta Denominator Family and Creative Microscoping

Formalization of Sections 1, 5, and 6 of Mohamed El Bachraoui, *"A $q$-microscope for mock-theta
denominator patterns"*, `arXiv:2609.05961v1`:

1. **Terminating ${}_2\phi_1$ $q$-Chu--Vandermonde summation (`terminating_twoPhiOne_sum`)**:
   proves $\sum_{j=0}^{m} \frac{(Q^{-m}, A; Q)_j}{(Q, C; Q)_j} Q^j
   = A^m \frac{(C / A; Q)_m}{(C; Q)_m}$ over an arbitrary field `K` by induction on `m`.
2. **One-parameter truncated denominator family (`denomFamilyTerm`, `denomFamilyTruncated`,
   `denomFamilyTruncatedLaurent`)**: defines
   $\mathcal{T}_m(q, a; b) := \sum_{j=0}^{m} q^{2j}
   \frac{(aq, q/a; q^2)_j}{(q^2; q^2)_j (b; q^2)_j}$, its Laurent-polynomial lift in
   $K[a, a^{-1}]$, its $a \leftrightarrow a^{-1}$ inversion symmetry, and its evaluations at
   units $a \in K^\times$ and at $a = 1$.
3. **Exact evaluations at $a = q^{\pm(2m+1)}$ (`denomFamilyTruncated_q_pow_odd`,
   `denomFamilyTruncated_q_inv_pow_odd`, `denomFamilyTruncated_generic_q_pow_odd`)**:
   proves $\mathcal{T}_m(q, q^{\pm n}; b) = q^{2m(m+1)} (b q^{-n-1}; q^2)_m / (b; q^2)_m$ for
   $n = 2m + 1$ over any field `K` and unconditionally in `RatFunc (RatFunc ℚ)`.
4. **Microscopic congruence and Cauchy convolution square
   (`microscopeModulus_dvd_denomFamilyTruncatedLaurent_sub`,
   `denomFamilyTerm_q_pow_odd_eq_zero_of_gt`, `denomFamilyTerm_convolution_q_pow_odd`,
   `microscopeModulus_dvd_denomFamilyTerm_convolution_sub`)**:
   deduces divisibility modulo $(a - q^n)(1 - a q^n)$ and establishes the Cauchy convolution square
   identity and its microscopic congruence.
5. **Mock-theta and auxiliary specializations (`b = 0`, `b = q^3`, `b = -q^2`, `b = q`, `b = -q`)**:
   proves all five microscopic congruences in `LaurentPolynomial (RatFunc ℚ)`, the balanced exact
   identity at $b = q^3$, and all five $a = 1$ cyclotomic supercongruences modulo $\Phi_{2m+1}(q)^2$
   in `RatFunc ℚ`.

## Main declarations

* `Papers.arxiv_2609_05961.terminating_twoPhiOne_sum`
* `Papers.arxiv_2609_05961.denomFamilyTerm`, `Papers.arxiv_2609_05961.denomFamilyTruncated`,
  `Papers.arxiv_2609_05961.denomFamilyTruncatedLaurent`,
  `Papers.arxiv_2609_05961.denomFamilyConvolutionLaurent`
* `Papers.arxiv_2609_05961.denomFamilyTruncated_q_pow_odd`,
  `Papers.arxiv_2609_05961.denomFamilyTruncated_q_inv_pow_odd`,
  `Papers.arxiv_2609_05961.denomFamilyTruncated_generic_q_pow_odd`,
  `Papers.arxiv_2609_05961.denomFamilyTruncated_generic_q_inv_pow_odd`
* `Papers.arxiv_2609_05961.microscopeModulus_dvd_denomFamilyTruncatedLaurent_sub`,
  `Papers.arxiv_2609_05961.microscopeModulus_dvd_denomFamilyTruncatedLaurent_generic_sub`
* `Papers.arxiv_2609_05961.denomFamilyTerm_q_pow_odd_eq_zero_of_gt`,
  `Papers.arxiv_2609_05961.denomFamilyTerm_q_inv_pow_odd_eq_zero_of_gt`,
  `Papers.arxiv_2609_05961.denomFamilyTerm_convolution_q_pow_odd`,
  `Papers.arxiv_2609_05961.denomFamilyTerm_convolution_q_inv_pow_odd`,
  `Papers.arxiv_2609_05961.microscopeModulus_dvd_denomFamilyTerm_convolution_sub`
* `Papers.arxiv_2609_05961.microscopeModulus_dvd_denomFamilyTruncatedLaurent_zero`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_denomFamily_zero`,
  `Papers.arxiv_2609_05961.omegaShifted_q_pow_odd_exact`,
  `Papers.arxiv_2609_05961.microscopeModulus_dvd_omegaShiftedLaurent`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_omegaShifted`,
  `Papers.arxiv_2609_05961.microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_sq`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_denomFamily_neg_sq`
* `Papers.arxiv_2609_05961.microscopeModulus_dvd_denomFamilyTruncatedLaurent_q`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_denomFamily_q`,
  `Papers.arxiv_2609_05961.microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_q`,
  `Papers.arxiv_2609_05961.modEqInt_cyclotomic_sq_denomFamily_neg_q`

## Source correspondence

* `q_supercongruences_2color_mock_v3.tex`,
  `\label{eq:Tmb}`: `denomFamilyTerm`, `denomFamilyTruncated`, `denomFamilyTruncatedLaurent`.
* `q_supercongruences_2color_mock_v3.tex`, `\label{sec:proof-Tfamily}`:
  `terminating_twoPhiOne_sum`, `denomFamilyTruncated_q_pow_odd`,
  `denomFamilyTruncated_q_inv_pow_odd`, `denomFamilyTruncated_generic_q_pow_odd`,
  `denomFamilyTruncated_generic_q_inv_pow_odd`.
* `q_supercongruences_2color_mock_v3.tex`, `\label{eq:Tmb-micro}`:
  `microscopeModulus_dvd_denomFamilyTruncatedLaurent_sub`,
  `microscopeModulus_dvd_denomFamilyTruncatedLaurent_generic_sub`.
* `q_supercongruences_2color_mock_v3.tex`,
  Section 1 Remark 1 (lines 222--245): `denomFamilyTerm_q_pow_odd_eq_zero_of_gt`,
  `denomFamilyTerm_q_inv_pow_odd_eq_zero_of_gt`, `denomFamilyTerm_convolution_q_pow_odd`,
  `denomFamilyTerm_convolution_q_inv_pow_odd`, `denomFamilyConvolutionLaurent`,
  `microscopeModulus_dvd_denomFamilyTerm_convolution_sub`.
* `q_supercongruences_2color_mock_v3.tex`, `\label{eq:bminusq2-phi2}`:
  `microscopeModulus_dvd_denomFamilyTruncatedLaurent_zero`,
  `modEqInt_cyclotomic_sq_denomFamily_zero`, `omegaShifted_q_pow_odd_exact`,
  `microscopeModulus_dvd_omegaShiftedLaurent`, `modEqInt_cyclotomic_sq_omegaShifted`,
  `microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_sq`,
  `modEqInt_cyclotomic_sq_denomFamily_neg_sq`.
* `q_supercongruences_2color_mock_v3.tex`, `\label{eq:bminusq-phi2}`:
  `microscopeModulus_dvd_denomFamilyTruncatedLaurent_q`,
  `modEqInt_cyclotomic_sq_denomFamily_q`,
  `microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_q`,
  `modEqInt_cyclotomic_sq_denomFamily_neg_q`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_05961

/-! ### Terminating ${}_2\phi_1$ $q$-Chu--Vandermonde Summation -/

section TwoPhiOne

variable {K : Type*} [Field K]

private lemma qPochhammer_inv_pow_succ_sub {Q : K} (hQ0 : Q ≠ 0) (m j : ℕ) :
    TauCeti.qPochhammer (Q⁻¹ ^ (m + 1)) Q (j + 1) =
      TauCeti.qPochhammer (Q⁻¹ ^ m) Q (j + 1) -
        Q⁻¹ ^ (m + 1) * (1 - Q ^ (j + 1)) * TauCeti.qPochhammer (Q⁻¹ ^ m) Q j := by
  have h1 : TauCeti.qPochhammer (Q⁻¹ ^ (m + 1)) Q (j + 1) =
      (1 - Q⁻¹ ^ (m + 1)) * TauCeti.qPochhammer (Q⁻¹ ^ m) Q j := by
    rw [TauCeti.qPochhammer_succ_left, pow_succ', mul_assoc, mul_comm (Q⁻¹ ^ m) Q,
      ← mul_assoc, inv_mul_cancel₀ hQ0, one_mul]
  have hpow : Q⁻¹ ^ m * Q ^ j = Q⁻¹ ^ (m + 1) * Q ^ (j + 1) := by
    symm; rw [pow_succ' Q⁻¹ m, pow_succ' Q j]
    calc Q⁻¹ * Q⁻¹ ^ m * (Q * Q ^ j) = (Q⁻¹ * Q) * (Q⁻¹ ^ m * Q ^ j) := by ring
      _ = Q⁻¹ ^ m * Q ^ j := by rw [inv_mul_cancel₀ hQ0, one_mul]
  rw [h1, TauCeti.qPochhammer_succ, hpow]; ring

private lemma qPochhammer_ne_zero_of_le {a Q : K} {m k : ℕ} (hkm : k ≤ m)
    (hm : TauCeti.qPochhammer a Q m ≠ 0) : TauCeti.qPochhammer a Q k ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [TauCeti.qPochhammer_add] at hm; exact left_ne_zero_of_mul hm

/-- Terminating ${}_2\phi_1$ $q$-Chu--Vandermonde summation over a field `K`:
$\sum_{j=0}^{m} \frac{(Q^{-m}, A; Q)_j}{(Q, C; Q)_j} Q^j = A^m \frac{(C / A; Q)_m}{(C; Q)_m}$. -/
theorem terminating_twoPhiOne_sum {Q A C : K} (m : ℕ)
    (hQ0 : Q ≠ 0) (hA : A ≠ 0)
    (hQ : TauCeti.qPochhammer Q Q m ≠ 0) (hC : TauCeti.qPochhammer C Q m ≠ 0) :
    ∑ j ∈ Finset.range (m + 1),
      TauCeti.qPochhammer (Q⁻¹ ^ m) Q j * TauCeti.qPochhammer A Q j /
        (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer C Q j) * Q ^ j =
      A ^ m * TauCeti.qPochhammer (C * A⁻¹) Q m / TauCeti.qPochhammer C Q m := by
  induction m generalizing A C with
  | zero => simp
  | succ m ih =>
    have hQm := qPochhammer_ne_zero_of_le (Nat.le_succ m) hQ
    have hCm := qPochhammer_ne_zero_of_le (Nat.le_succ m) hC
    have hC_succ := TauCeti.qPochhammer_succ_left C Q m
    have h1C : 1 - C ≠ 0 := left_ne_zero_of_mul (hC_succ ▸ hC)
    have hCQ : TauCeti.qPochhammer (C * Q) Q m ≠ 0 := right_ne_zero_of_mul (hC_succ ▸ hC)
    rw [Finset.sum_range_succ']
    simp only [TauCeti.qPochhammer_zero, pow_zero, mul_one, one_div, inv_one]
    have hSplit : ∑ k ∈ Finset.range (m + 1),
        TauCeti.qPochhammer (Q⁻¹ ^ (m + 1)) Q (k + 1) * TauCeti.qPochhammer A Q (k + 1) /
          (TauCeti.qPochhammer Q Q (k + 1) * TauCeti.qPochhammer C Q (k + 1)) * Q ^ (k + 1) =
        (∑ k ∈ Finset.range (m + 1),
          TauCeti.qPochhammer (Q⁻¹ ^ m) Q (k + 1) * TauCeti.qPochhammer A Q (k + 1) /
            (TauCeti.qPochhammer Q Q (k + 1) * TauCeti.qPochhammer C Q (k + 1)) * Q ^ (k + 1)) -
        (Q⁻¹ ^ m * ((1 - A) / (1 - C)) *
          ∑ k ∈ Finset.range (m + 1),
            TauCeti.qPochhammer (Q⁻¹ ^ m) Q k * TauCeti.qPochhammer (A * Q) Q k /
              (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer (C * Q) Q k) * Q ^ k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hQstep : TauCeti.qPochhammer Q Q (k + 1) =
          TauCeti.qPochhammer Q Q k * (1 - Q ^ (k + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
      have hQk1 := qPochhammer_ne_zero_of_le (Nat.add_le_add_right hkm 1) hQ
      have h1Q : 1 - Q ^ (k + 1) ≠ 0 := right_ne_zero_of_mul (hQstep ▸ hQk1)
      have hQk := qPochhammer_ne_zero_of_le hkm hQm
      have hCk := qPochhammer_ne_zero_of_le hkm hCQ
      rw [qPochhammer_inv_pow_succ_sub hQ0 m k, sub_mul, sub_div, sub_mul]
      congr 1
      rw [hQstep, TauCeti.qPochhammer_succ_left A Q k, TauCeti.qPochhammer_succ_left C Q k,
        pow_succ' Q⁻¹ m]
      have hqPow : Q ^ (k + 1) = Q * Q ^ k := pow_succ' Q k
      rw [hqPow] at h1Q ⊢
      field_simp [hQ0, h1Q, hQk, h1C, hCk]
    have hFirst : 1 + ∑ k ∈ Finset.range (m + 1),
        TauCeti.qPochhammer (Q⁻¹ ^ m) Q (k + 1) * TauCeti.qPochhammer A Q (k + 1) /
          (TauCeti.qPochhammer Q Q (k + 1) * TauCeti.qPochhammer C Q (k + 1)) * Q ^ (k + 1) =
        ∑ j ∈ Finset.range (m + 1),
          TauCeti.qPochhammer (Q⁻¹ ^ m) Q j * TauCeti.qPochhammer A Q j /
            (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer C Q j) * Q ^ j := by
      have hShift : ∑ j ∈ Finset.range (m + 2),
          TauCeti.qPochhammer (Q⁻¹ ^ m) Q j * TauCeti.qPochhammer A Q j /
            (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer C Q j) * Q ^ j =
          1 + ∑ k ∈ Finset.range (m + 1),
            TauCeti.qPochhammer (Q⁻¹ ^ m) Q (k + 1) * TauCeti.qPochhammer A Q (k + 1) /
              (TauCeti.qPochhammer Q Q (k + 1) * TauCeti.qPochhammer C Q (k + 1)) *
                Q ^ (k + 1) := by
        rw [Finset.sum_range_succ']
        simp only [TauCeti.qPochhammer_zero, pow_zero, mul_one, one_div, inv_one, add_comm]
      have hZeroTop : TauCeti.qPochhammer (Q⁻¹ ^ m) Q (m + 1) = 0 :=
        TauCeti.qPochhammer_eq_zero_iff.mpr
          ⟨m, Nat.lt_succ_self m, by rw [← mul_pow, inv_mul_cancel₀ hQ0, one_pow]⟩
      rw [← hShift, Finset.sum_range_succ, hZeroTop, zero_mul, zero_div, zero_mul, add_zero]
    have hCAQ : C * Q * (A * Q)⁻¹ = C * A⁻¹ := by
      rw [mul_inv, mul_comm A⁻¹ Q⁻¹]
      calc C * Q * (Q⁻¹ * A⁻¹) = C * (Q * Q⁻¹) * A⁻¹ := by ring
        _ = C * A⁻¹ := by rw [mul_inv_cancel₀ hQ0, mul_one]
    rw [hSplit, add_comm _ 1, ← add_sub_assoc, hFirst, ih hA hQm hCm,
      ih (mul_ne_zero hA hQ0) hQm hCQ, hCAQ]
    have hQinvQ : (Q⁻¹ * Q) ^ m = 1 := by rw [inv_mul_cancel₀ hQ0, one_pow]
    have hCm_rel := TauCeti.qPochhammer_succ C Q m
    have h1Cm : 1 - C * Q ^ m ≠ 0 := right_ne_zero_of_mul (hCm_rel ▸ hC)
    have hDiff : (1 - C * Q ^ m) - (1 - A) = A * (1 - C * A⁻¹ * Q ^ m) := by
      calc (1 - C * Q ^ m) - (1 - A) = A - C * (A * A⁻¹) * Q ^ m := by
            rw [mul_inv_cancel₀ hA, mul_one]; ring
        _ = A * (1 - C * A⁻¹ * Q ^ m) := by ring
    have hTerm1 : A ^ m * TauCeti.qPochhammer (C * A⁻¹) Q m / TauCeti.qPochhammer C Q m =
        A ^ m * TauCeti.qPochhammer (C * A⁻¹) Q m *
          ((1 - C * Q ^ m) / TauCeti.qPochhammer C Q (m + 1)) := by
      rw [hCm_rel]; field_simp [hCm, h1Cm]
    have hTerm2 : Q⁻¹ ^ m * ((1 - A) / (1 - C)) *
        ((A * Q) ^ m * TauCeti.qPochhammer (C * A⁻¹) Q m / TauCeti.qPochhammer (C * Q) Q m) =
        A ^ m * TauCeti.qPochhammer (C * A⁻¹) Q m *
          (((Q⁻¹ * Q) ^ m * (1 - A)) / TauCeti.qPochhammer C Q (m + 1)) := by
      rw [hC_succ, mul_pow, inv_pow]; field_simp [h1C, hCQ, hQ0]; ring
    calc A ^ m * TauCeti.qPochhammer (C * A⁻¹) Q m / TauCeti.qPochhammer C Q m -
          Q⁻¹ ^ m * ((1 - A) / (1 - C)) *
            ((A * Q) ^ m * TauCeti.qPochhammer (C * A⁻¹) Q m / TauCeti.qPochhammer (C * Q) Q m)
        = A ^ m * TauCeti.qPochhammer (C * A⁻¹) Q m *
            ((1 - C * Q ^ m) / TauCeti.qPochhammer C Q (m + 1) -
              ((Q⁻¹ * Q) ^ m * (1 - A)) / TauCeti.qPochhammer C Q (m + 1)) := by
            rw [hTerm1, hTerm2, ← mul_sub]
      _ = A ^ m * TauCeti.qPochhammer (C * A⁻¹) Q m *
            (((1 - C * Q ^ m) - (1 - A)) / TauCeti.qPochhammer C Q (m + 1)) := by
            rw [hQinvQ, one_mul, ← sub_div]
      _ = A ^ (m + 1) * TauCeti.qPochhammer (C * A⁻¹) Q (m + 1) /
            TauCeti.qPochhammer C Q (m + 1) := by
            rw [hDiff, TauCeti.qPochhammer_succ (C * A⁻¹) Q m, pow_succ A m]; ring

end TwoPhiOne

/-! ### One-Parameter Denominator Family and Laurent Lift -/

section DenominatorFamily

variable {K : Type*} [Field K]

/-- The `j`-th summand $c_j(q, a; b) = q^{2j} (aq, q/a; q^2)_j / ((q^2; q^2)_j (b; q^2)_j)$
of the truncated one-parameter denominator family over a field `K`. -/
def denomFamilyTerm (q a b : K) (j : ℕ) : K :=
  q ^ (2 * j) *
    (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
    (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer b (q ^ 2) j)

/-- Unapplied definitional equation for `denomFamilyTerm`. -/
theorem denomFamilyTerm_def (q a b : K) (j : ℕ) :
    denomFamilyTerm q a b j =
      q ^ (2 * j) *
        (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer b (q ^ 2) j) := by
  rw [denomFamilyTerm]

/-- At `j = 0`, `denomFamilyTerm q a b 0 = 1`. -/
@[simp, grind =]
theorem denomFamilyTerm_zero (q a b : K) : denomFamilyTerm q a b 0 = 1 := by
  simp [denomFamilyTerm_def]

/-- Inversion symmetry `a ↦ a⁻¹` of `denomFamilyTerm q a b j`. -/
@[simp, grind =]
theorem denomFamilyTerm_inv (q a b : K) (j : ℕ) :
    denomFamilyTerm q a⁻¹ b j = denomFamilyTerm q a b j := by
  rw [denomFamilyTerm_def, denomFamilyTerm_def, inv_inv, mul_comm (a⁻¹) q, mul_comm q a,
    mul_comm (TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j)]

/-- The truncated one-parameter denominator family
$\mathcal{T}_m(q, a; b) := \sum_{j=0}^{m} q^{2j} \frac{(aq, q/a; q^2)_j}{(q^2; q^2)_j (b; q^2)_j}$
over a field `K`. -/
def denomFamilyTruncated (q a b : K) (m : ℕ) : K :=
  ∑ j ∈ Finset.range (m + 1), denomFamilyTerm q a b j

/-- Definitional expansion of `denomFamilyTruncated`. -/
theorem denomFamilyTruncated_def (q a b : K) (m : ℕ) :
    denomFamilyTruncated q a b m = ∑ j ∈ Finset.range (m + 1), denomFamilyTerm q a b j := by
  rw [denomFamilyTruncated]

/-- At `m = 0`, `denomFamilyTruncated q a b 0 = 1`. -/
@[simp, grind =]
theorem denomFamilyTruncated_zero (q a b : K) : denomFamilyTruncated q a b 0 = 1 := by
  simp [denomFamilyTruncated_def]

/-- Inversion symmetry `a ↦ a⁻¹` of `denomFamilyTruncated q a b m`. -/
@[simp, grind =]
theorem denomFamilyTruncated_inv (q a b : K) (m : ℕ) :
    denomFamilyTruncated q a⁻¹ b m = denomFamilyTruncated q a b m := by
  simp [denomFamilyTruncated_def]

/-- Laurent polynomial lift of $\mathcal{T}_m(q, a; b)$ in `LaurentPolynomial K`, representing
`a` by `T 1` and `a⁻¹` by `T (-1)` via `LaurentPolynomial.pairedQPochhammer`. -/
noncomputable def denomFamilyTruncatedLaurent (q b : K) (m : ℕ) : LaurentPolynomial K :=
  ∑ j ∈ Finset.range (m + 1),
    LaurentPolynomial.C
      (q ^ (2 * j) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer b (q ^ 2) j)) *
      LaurentPolynomial.pairedQPochhammer q (q ^ 2) j

/-- Definitional expansion of `denomFamilyTruncatedLaurent`. -/
theorem denomFamilyTruncatedLaurent_def (q b : K) (m : ℕ) :
    denomFamilyTruncatedLaurent q b m =
      ∑ j ∈ Finset.range (m + 1),
        LaurentPolynomial.C
          (q ^ (2 * j) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer b (q ^ 2) j)) *
          LaurentPolynomial.pairedQPochhammer q (q ^ 2) j := by
  rw [denomFamilyTruncatedLaurent]

/-- At `m = 0`, `denomFamilyTruncatedLaurent q b 0 = 1`. -/
@[simp, grind =]
theorem denomFamilyTruncatedLaurent_zero (q b : K) : denomFamilyTruncatedLaurent q b 0 = 1 := by
  simp [denomFamilyTruncatedLaurent_def]

/-- `denomFamilyTruncatedLaurent q b m` is inversion-symmetric in `LaurentPolynomial K`. -/
theorem isSymmetric_denomFamilyTruncatedLaurent (q b : K) (m : ℕ) :
    (denomFamilyTruncatedLaurent q b m).IsSymmetric := by
  rw [denomFamilyTruncatedLaurent_def]
  exact LaurentPolynomial.IsSymmetric.sum fun j _hj ↦
    (LaurentPolynomial.IsSymmetric.C _).mul
      (LaurentPolynomial.isSymmetric_pairedQPochhammer q (q ^ 2) j)

/-- Evaluating `denomFamilyTruncatedLaurent q b m` at a unit `a : Kˣ` recovers
`denomFamilyTruncated q (a : K) b m`. -/
theorem eval₂_denomFamilyTruncatedLaurent (q b : K) (m : ℕ) (a : Kˣ) :
    LaurentPolynomial.eval₂ (RingHom.id K) a (denomFamilyTruncatedLaurent q b m) =
      denomFamilyTruncated q (a : K) b m := by
  rw [denomFamilyTruncatedLaurent_def, denomFamilyTruncated_def, map_sum]
  refine Finset.sum_congr rfl fun j _hj ↦ ?_
  rw [map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
    LaurentPolynomial.eval₂_pairedQPochhammer, RingHom.id_apply, RingHom.id_apply,
    Units.val_inv_eq_inv_val, mul_comm q (a : K), denomFamilyTerm_def]
  ring

/-- Evaluating `denomFamilyTruncatedLaurent q b m` at `T = 1` gives
`denomFamilyTruncated q 1 b m`. -/
@[simp, grind =]
theorem evalOne_denomFamilyTruncatedLaurent (q b : K) (m : ℕ) :
    (denomFamilyTruncatedLaurent q b m).evalOne = denomFamilyTruncated q 1 b m := by
  rw [LaurentPolynomial.evalOne_apply, eval₂_denomFamilyTruncatedLaurent, Units.val_one]

/-! ### Exact Evaluation at $a = q^{\pm(2m+1)}$ and Microscopic Congruence -/

/-- Exact evaluation of $\mathcal{T}_m(q, q^{2m+1}; b)$ over a field `K`:
$\mathcal{T}_m(q, q^{2m+1}; b) = q^{2m(m+1)} \frac{(b q^{-(2m+2)}; q^2)_m}{(b; q^2)_m}$. -/
theorem denomFamilyTruncated_q_pow_odd {q b : K} (m : ℕ)
    (hq : q ≠ 0) (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (hb : TauCeti.qPochhammer b (q ^ 2) m ≠ 0) :
    denomFamilyTruncated q (q ^ (2 * m + 1)) b m =
      q ^ (2 * m * (m + 1)) *
        TauCeti.qPochhammer (b * q ^ (-(2 * (m : ℤ) + 2))) (q ^ 2) m /
        TauCeti.qPochhammer b (q ^ 2) m := by
  set Q : K := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hSum : denomFamilyTruncated q (q ^ (2 * m + 1)) b m =
      ∑ j ∈ Finset.range (m + 1),
        TauCeti.qPochhammer (Q⁻¹ ^ m) Q j * TauCeti.qPochhammer (Q ^ (m + 1)) Q j /
          (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer b Q j) * Q ^ j := by
    rw [denomFamilyTruncated_def]
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    rw [denomFamilyTerm_def]
    have haq : q ^ (2 * m + 1) * q = Q ^ (m + 1) := by
      dsimp only [Q]; rw [← pow_succ, ← pow_mul]; ring_nf
    have hqa : q * (q ^ (2 * m + 1))⁻¹ = Q⁻¹ ^ m := by
      dsimp only [Q]; rw [inv_pow, ← pow_mul, pow_succ' q (2 * m), mul_inv,
        mul_left_comm, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    have hqj : q ^ (2 * j) = Q ^ j := by dsimp only [Q]; rw [pow_mul]
    rw [haq, hqa, hqj]; ring
  rw [hSum, terminating_twoPhiOne_sum m hQ0 (pow_ne_zero (m + 1) hQ0) hQ hb]
  have hAm : (Q ^ (m + 1)) ^ m = q ^ (2 * m * (m + 1)) := by
    dsimp only [Q]; rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hCA : b * (Q ^ (m + 1))⁻¹ = b * q ^ (-(2 * (m : ℤ) + 2)) := by
    dsimp only [Q]
    rw [← pow_mul, show -(2 * (m : ℤ) + 2) = -((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
  rw [hAm, hCA]

/-- Exact evaluation of $\mathcal{T}_m(q, q^{-(2m+1)}; b)$ over a field `K`. -/
theorem denomFamilyTruncated_q_inv_pow_odd {q b : K} (m : ℕ)
    (hq : q ≠ 0) (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (hb : TauCeti.qPochhammer b (q ^ 2) m ≠ 0) :
    denomFamilyTruncated q ((q ^ (2 * m + 1))⁻¹) b m =
      q ^ (2 * m * (m + 1)) *
        TauCeti.qPochhammer (b * q ^ (-(2 * (m : ℤ) + 2))) (q ^ 2) m /
        TauCeti.qPochhammer b (q ^ 2) m := by
  rw [denomFamilyTruncated_inv]; exact denomFamilyTruncated_q_pow_odd m hq hQ hb

/-- Creative-microscoping congruence for $\mathcal{T}_m(q, a; b)$ modulo $(a - q^n)(1 - a q^n)$
($n = 2m + 1$) in `LaurentPolynomial K`. -/
theorem microscopeModulus_dvd_denomFamilyTruncatedLaurent_sub {q b : K} (m : ℕ)
    (hq : q ≠ 0) (hqpow : (q ^ (2 * m + 1)) ^ 2 ≠ 1)
    (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (hb : TauCeti.qPochhammer b (q ^ 2) m ≠ 0) :
    LaurentPolynomial.microscopeModulus (q ^ (2 * m + 1)) ∣
      denomFamilyTruncatedLaurent q b m -
        LaurentPolynomial.C
          (q ^ (2 * m * (m + 1)) *
            TauCeti.qPochhammer (b * q ^ (-(2 * (m : ℤ) + 2))) (q ^ 2) m /
            TauCeti.qPochhammer b (q ^ 2) m) := by
  set u : Kˣ := Units.mk0 (q ^ (2 * m + 1)) (pow_ne_zero _ hq)
  have hu : (u : K) ≠ ((u⁻¹ : Kˣ) : K) := fun heq ↦ hqpow <| by
    have hmul := congrArg (fun x : K ↦ x * (u : K)) heq
    rw [Units.inv_mul] at hmul; simpa [u, sq] using hmul
  refine LaurentPolynomial.microscopeModulus_dvd_of_isSymmetric hu
    ((isSymmetric_denomFamilyTruncatedLaurent q b m).sub (LaurentPolynomial.IsSymmetric.C _)) ?_
  rw [map_sub, eval₂_denomFamilyTruncatedLaurent, LaurentPolynomial.eval₂_C, RingHom.id_apply]
  exact sub_eq_zero.mpr (denomFamilyTruncated_q_pow_odd m hq hQ hb)

/-! ### Vanishing Tail and Cauchy Convolution Square (Remark 1) -/

/-- For $j > m$, the summand $c_j(q, q^{2m+1}; b)$ vanishes identically. -/
theorem denomFamilyTerm_q_pow_odd_eq_zero_of_gt (q b : K) {m j : ℕ} (hj : m < j) :
    denomFamilyTerm q (q ^ (2 * m + 1)) b j = 0 := by
  by_cases hq : q = 0
  · subst hq; rw [denomFamilyTerm_def, zero_pow (by omega), zero_mul, zero_div]
  · rw [denomFamilyTerm_def]
    have hZero : TauCeti.qPochhammer (q * (q ^ (2 * m + 1))⁻¹) (q ^ 2) j = 0 := by
      rw [TauCeti.qPochhammer_eq_zero_iff]
      exact ⟨m, hj, by rw [← pow_mul, pow_succ' q (2 * m), mul_inv,
        mul_left_comm, ← mul_assoc, inv_mul_cancel₀ hq, one_mul,
        inv_mul_cancel₀ (pow_ne_zero _ hq)]⟩
    rw [hZero, mul_zero, mul_zero, zero_div]

/-- For $j > m$, the summand $c_j(q, q^{-(2m+1)}; b)$ vanishes identically. -/
theorem denomFamilyTerm_q_inv_pow_odd_eq_zero_of_gt (q b : K) {m j : ℕ} (hj : m < j) :
    denomFamilyTerm q ((q ^ (2 * m + 1))⁻¹) b j = 0 := by
  rw [denomFamilyTerm_inv]; exact denomFamilyTerm_q_pow_odd_eq_zero_of_gt q b hj

private lemma cauchy_convolution_eq_sq_of_eq_zero_of_gt {c : ℕ → K} {m : ℕ}
    (hc : ∀ j : ℕ, m < j → c j = 0) :
    ∑ r ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (r + 1), c j * c (r - j) =
      (∑ j ∈ Finset.range (m + 1), c j) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  let S := Finset.range (m + 1) ×ˢ Finset.range (m + 1)
  have hMaps : ∀ p ∈ S, p.1 + p.2 ∈ Finset.range (2 * m + 1) := by
    intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2 ⊢; omega
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  refine Finset.sum_congr rfl fun r _hr ↦ ?_
  have hTail : ∑ j ∈ Finset.range (r + 1), c j * c (r - j) =
      ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ j ≤ m ∧ r - j ≤ m), c j * c (r - j) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter] at hnot
    by_cases hjm : m < j
    · rw [hc j hjm, zero_mul]
    · have hrj : m < r - j := by
        by_contra hle
        exact hnot ⟨Finset.mem_range.mpr hj, Nat.not_lt.mp hjm, Nat.not_lt.mp hle⟩
      rw [hc (r - j) hrj, mul_zero]
  rw [hTail]
  refine Finset.sum_nbij' (fun j ↦ (j, r - j)) (fun p ↦ p.1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjR, hle⟩
    rw [Finset.mem_range] at hjR
    rw [Finset.mem_filter]; dsimp only [S]
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
  · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpS, hsum⟩
    rcases Finset.mem_product.mp hpS with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2
    rw [Finset.mem_filter, Finset.mem_range]; omega
  · intro _j _hj; rfl
  · intro p hp; rcases Finset.mem_filter.mp hp with ⟨_, hsum⟩
    ext <;> [rfl; (dsimp only; omega)]
  · intro _j _hj; rfl

/-- Cauchy convolution square evaluation at $a = q^{2m+1}$ (Remark 1):
$\sum_{r=0}^{2m} \sum_{j=0}^{r} c_j(q, q^{2m+1}; b) c_{r-j}(q, q^{2m+1}; b)
  = q^{4m(m+1)} \frac{(b q^{-(2m+2)}; q^2)_m^2}{(b; q^2)_m^2}$. -/
theorem denomFamilyTerm_convolution_q_pow_odd {q b : K} (m : ℕ)
    (hq : q ≠ 0) (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (hb : TauCeti.qPochhammer b (q ^ 2) m ≠ 0) :
    ∑ r ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (r + 1),
      denomFamilyTerm q (q ^ (2 * m + 1)) b j *
        denomFamilyTerm q (q ^ (2 * m + 1)) b (r - j) =
      q ^ (4 * m * (m + 1)) *
        TauCeti.qPochhammer (b * q ^ (-(2 * (m : ℤ) + 2))) (q ^ 2) m ^ 2 /
        TauCeti.qPochhammer b (q ^ 2) m ^ 2 := by
  rw [cauchy_convolution_eq_sq_of_eq_zero_of_gt (fun _j hj ↦
    denomFamilyTerm_q_pow_odd_eq_zero_of_gt q b hj),
    ← denomFamilyTruncated_def, denomFamilyTruncated_q_pow_odd m hq hQ hb,
    div_pow, mul_pow, ← pow_mul]
  congr 2; ring

/-- Cauchy convolution square evaluation at $a = q^{-(2m+1)}$ (Remark 1). -/
theorem denomFamilyTerm_convolution_q_inv_pow_odd {q b : K} (m : ℕ)
    (hq : q ≠ 0) (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (hb : TauCeti.qPochhammer b (q ^ 2) m ≠ 0) :
    ∑ r ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (r + 1),
      denomFamilyTerm q ((q ^ (2 * m + 1))⁻¹) b j *
        denomFamilyTerm q ((q ^ (2 * m + 1))⁻¹) b (r - j) =
      q ^ (4 * m * (m + 1)) *
        TauCeti.qPochhammer (b * q ^ (-(2 * (m : ℤ) + 2))) (q ^ 2) m ^ 2 /
        TauCeti.qPochhammer b (q ^ 2) m ^ 2 := by
  simp only [denomFamilyTerm_inv]; exact denomFamilyTerm_convolution_q_pow_odd m hq hQ hb

/-- Laurent polynomial lift of the truncated Cauchy convolution sum
$\sum_{r=0}^{2m} \sum_{j=0}^{r} c_j(q, a; b) c_{r-j}(q, a; b)$ in `LaurentPolynomial K`. -/
noncomputable def denomFamilyConvolutionLaurent (q b : K) (m : ℕ) : LaurentPolynomial K :=
  ∑ r ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (r + 1),
    (LaurentPolynomial.C
      (q ^ (2 * j) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer b (q ^ 2) j)) *
      LaurentPolynomial.pairedQPochhammer q (q ^ 2) j) *
    (LaurentPolynomial.C
      (q ^ (2 * (r - j)) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r - j) *
          TauCeti.qPochhammer b (q ^ 2) (r - j))) *
      LaurentPolynomial.pairedQPochhammer q (q ^ 2) (r - j))

/-- Definitional expansion of `denomFamilyConvolutionLaurent`. -/
theorem denomFamilyConvolutionLaurent_def (q b : K) (m : ℕ) :
    denomFamilyConvolutionLaurent q b m =
      ∑ r ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (r + 1),
        (LaurentPolynomial.C
          (q ^ (2 * j) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer b (q ^ 2) j)) *
          LaurentPolynomial.pairedQPochhammer q (q ^ 2) j) *
        (LaurentPolynomial.C
          (q ^ (2 * (r - j)) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r - j) *
              TauCeti.qPochhammer b (q ^ 2) (r - j))) *
          LaurentPolynomial.pairedQPochhammer q (q ^ 2) (r - j)) := by
  rw [denomFamilyConvolutionLaurent]

/-- Evaluating `denomFamilyConvolutionLaurent q b m` at a unit `a : Kˣ` recovers the Cauchy
convolution sum of `denomFamilyTerm q (a : K) b`. -/
theorem eval₂_denomFamilyConvolutionLaurent (q b : K) (m : ℕ) (a : Kˣ) :
    LaurentPolynomial.eval₂ (RingHom.id K) a (denomFamilyConvolutionLaurent q b m) =
      ∑ r ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (r + 1),
        denomFamilyTerm q (a : K) b j * denomFamilyTerm q (a : K) b (r - j) := by
  rw [denomFamilyConvolutionLaurent_def, map_sum]
  refine Finset.sum_congr rfl fun r _hr ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _hj ↦ ?_
  rw [map_mul, map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C,
    RingHom.id_apply, RingHom.id_apply, LaurentPolynomial.eval₂_pairedQPochhammer,
    LaurentPolynomial.eval₂_pairedQPochhammer, RingHom.id_apply, RingHom.id_apply,
    Units.val_inv_eq_inv_val, mul_comm q (a : K), denomFamilyTerm_def, denomFamilyTerm_def]
  ring

/-- Microscopic congruence modulo $(a - q^n)(1 - a q^n)$ for the Cauchy convolution sum of
`denomFamilyTerm` (Remark 1). -/
theorem microscopeModulus_dvd_denomFamilyTerm_convolution_sub {q b : K} (m : ℕ)
    (hq : q ≠ 0) (hqpow : (q ^ (2 * m + 1)) ^ 2 ≠ 1)
    (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (hb : TauCeti.qPochhammer b (q ^ 2) m ≠ 0) :
    LaurentPolynomial.microscopeModulus (q ^ (2 * m + 1)) ∣
      denomFamilyConvolutionLaurent q b m -
        LaurentPolynomial.C
          (q ^ (4 * m * (m + 1)) *
            TauCeti.qPochhammer (b * q ^ (-(2 * (m : ℤ) + 2))) (q ^ 2) m ^ 2 /
            TauCeti.qPochhammer b (q ^ 2) m ^ 2) := by
  set u : Kˣ := Units.mk0 (q ^ (2 * m + 1)) (pow_ne_zero _ hq)
  have hu : (u : K) ≠ ((u⁻¹ : Kˣ) : K) := fun heq ↦ hqpow <| by
    have hmul := congrArg (fun x : K ↦ x * (u : K)) heq
    rw [Units.inv_mul] at hmul; simpa [u, sq] using hmul
  have hSym : (denomFamilyConvolutionLaurent q b m).IsSymmetric := by
    rw [denomFamilyConvolutionLaurent_def]
    exact LaurentPolynomial.IsSymmetric.sum fun r _hr ↦
      LaurentPolynomial.IsSymmetric.sum fun j _hj ↦
        ((LaurentPolynomial.IsSymmetric.C _).mul
          (LaurentPolynomial.isSymmetric_pairedQPochhammer q (q ^ 2) j)).mul
          ((LaurentPolynomial.IsSymmetric.C _).mul
            (LaurentPolynomial.isSymmetric_pairedQPochhammer q (q ^ 2) (r - j)))
  refine LaurentPolynomial.microscopeModulus_dvd_of_isSymmetric hu
    (hSym.sub (LaurentPolynomial.IsSymmetric.C _)) ?_
  rw [map_sub, eval₂_denomFamilyConvolutionLaurent, LaurentPolynomial.eval₂_C, RingHom.id_apply]
  exact sub_eq_zero.mpr (denomFamilyTerm_convolution_q_pow_odd m hq hQ hb)

end DenominatorFamily

/-! ### Generic-`b` Specializations in `RatFunc (RatFunc ℚ)` -/

section GenericB

private abbrev GenericField := RatFunc (RatFunc ℚ)

private noncomputable def genericQ : GenericField := RatFunc.C RatFunc.X

private noncomputable def genericB : GenericField := RatFunc.X

private lemma genericQ_ne_zero : genericQ ≠ 0 := fun h0 ↦
  RatFunc.X_ne_zero (RatFunc.C_injective (h0.trans (map_zero RatFunc.C).symm))

private lemma genericQ_pow_ne_one {k : ℕ} (hk : 1 ≤ k) : genericQ ^ k ≠ 1 := fun h1 ↦ by
  have hPoly : (Polynomial.X : Polynomial ℚ) ^ k = 1 :=
    RatFunc.algebraMap_injective ℚ (by
      rw [map_pow, RatFunc.algebraMap_X, map_one]
      exact RatFunc.C_injective (by rw [map_pow, map_one]; exact h1))
  have hDeg := congrArg Polynomial.natDegree hPoly
  simp at hDeg; omega

private lemma genericQ_qPochhammer_ne_zero (m : ℕ) :
    TauCeti.qPochhammer (genericQ ^ 2) (genericQ ^ 2) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _hk hk1
  rw [← pow_succ', ← pow_mul] at hk1
  exact genericQ_pow_ne_one (k := 2 * (k + 1)) (by omega) hk1

private lemma genericB_qPochhammer_ne_zero (m : ℕ) :
    TauCeti.qPochhammer genericB (genericQ ^ 2) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _hk hk1
  have hAlg : algebraMap (Polynomial (RatFunc ℚ)) GenericField
      (Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (2 * k)) * Polynomial.X) =
      algebraMap (Polynomial (RatFunc ℚ)) GenericField 1 := by
    rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_one, mul_comm]
    have hqpow : (genericQ ^ 2) ^ k = RatFunc.C ((RatFunc.X : RatFunc ℚ) ^ (2 * k)) := by
      dsimp only [genericQ]; rw [← pow_mul, map_pow]
    rw [← hqpow]; exact hk1
  have hEval := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective (RatFunc ℚ) hAlg)
  simp at hEval

/-- Unconditional generic-`b` evaluation of $\mathcal{T}_m(q, q^{2m+1}; b)$ in
`RatFunc (RatFunc ℚ)` with $q = \mathrm{RatFunc.C}\;\mathrm{RatFunc.X}$ and
$b = \mathrm{RatFunc.X}$. -/
theorem denomFamilyTruncated_generic_q_pow_odd (m : ℕ) :
    denomFamilyTruncated (RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ))
        ((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ (2 * m + 1))
        (RatFunc.X : RatFunc (RatFunc ℚ)) m =
      (RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ (2 * m * (m + 1)) *
        TauCeti.qPochhammer
          ((RatFunc.X : RatFunc (RatFunc ℚ)) *
            (RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ (-(2 * (m : ℤ) + 2)))
          ((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ 2) m /
        TauCeti.qPochhammer (RatFunc.X : RatFunc (RatFunc ℚ))
          ((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ 2) m :=
  denomFamilyTruncated_q_pow_odd m genericQ_ne_zero
    (genericQ_qPochhammer_ne_zero m) (genericB_qPochhammer_ne_zero m)

/-- Unconditional generic-`b` evaluation of $\mathcal{T}_m(q, q^{-(2m+1)}; b)$ in
`RatFunc (RatFunc ℚ)`. -/
theorem denomFamilyTruncated_generic_q_inv_pow_odd (m : ℕ) :
    denomFamilyTruncated (RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ))
        (((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ (2 * m + 1))⁻¹)
        (RatFunc.X : RatFunc (RatFunc ℚ)) m =
      (RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ (2 * m * (m + 1)) *
        TauCeti.qPochhammer
          ((RatFunc.X : RatFunc (RatFunc ℚ)) *
            (RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ (-(2 * (m : ℤ) + 2)))
          ((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ 2) m /
        TauCeti.qPochhammer (RatFunc.X : RatFunc (RatFunc ℚ))
          ((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ 2) m :=
  denomFamilyTruncated_q_inv_pow_odd m genericQ_ne_zero
    (genericQ_qPochhammer_ne_zero m) (genericB_qPochhammer_ne_zero m)

/-- Unconditional generic-`b` microscopic congruence for $\mathcal{T}_m(q, a; b)$ in
`LaurentPolynomial (RatFunc (RatFunc ℚ))`. -/
theorem microscopeModulus_dvd_denomFamilyTruncatedLaurent_generic_sub (m : ℕ) :
    LaurentPolynomial.microscopeModulus
        ((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ (2 * m + 1)) ∣
      denomFamilyTruncatedLaurent (RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ))
          (RatFunc.X : RatFunc (RatFunc ℚ)) m -
        LaurentPolynomial.C
          ((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ (2 * m * (m + 1)) *
            TauCeti.qPochhammer
              ((RatFunc.X : RatFunc (RatFunc ℚ)) *
                (RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ (-(2 * (m : ℤ) + 2)))
              ((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ 2) m /
            TauCeti.qPochhammer (RatFunc.X : RatFunc (RatFunc ℚ))
              ((RatFunc.C RatFunc.X : RatFunc (RatFunc ℚ)) ^ 2) m) :=
  microscopeModulus_dvd_denomFamilyTruncatedLaurent_sub m genericQ_ne_zero
    (by rw [← pow_mul]; exact genericQ_pow_ne_one (by omega))
    (genericQ_qPochhammer_ne_zero m) (genericB_qPochhammer_ne_zero m)

end GenericB

/-! ### $q$-Pochhammer Reversal and Cyclotomic Descent Helpers -/

section Helpers

private lemma qPochhammer_reversal {K : Type*} [Field K] {x Q : K}
    (hx : x ≠ 0) (hQ : Q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (x⁻¹ * (Q⁻¹) ^ (m - 1)) Q m =
      (-1 : K) ^ m * (x⁻¹) ^ m * (Q⁻¹) ^ (∑ i ∈ Finset.range m, i) *
        TauCeti.qPochhammer x Q m := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  have hTerm : ∀ k ∈ Finset.range m,
      1 - x⁻¹ * (Q⁻¹) ^ (m - 1) * Q ^ k =
        (-1 : K) * x⁻¹ * (Q⁻¹) ^ (m - 1 - k) * (1 - x * Q ^ (m - 1 - k)) := by
    intro k hk
    have hkm : k ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    have hQpow : (Q⁻¹) ^ (m - 1) * Q ^ k = (Q⁻¹) ^ (m - 1 - k) := by
      conv_lhs =>
        rw [← Nat.sub_add_cancel hkm, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hQ,
          one_pow, mul_one]
    have hCancel : x⁻¹ * (Q⁻¹) ^ (m - 1 - k) * (x * Q ^ (m - 1 - k)) = 1 := by
      calc x⁻¹ * (Q⁻¹) ^ (m - 1 - k) * (x * Q ^ (m - 1 - k))
          = (x⁻¹ * x) * (Q⁻¹ * Q) ^ (m - 1 - k) := by rw [mul_pow]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hx, inv_mul_cancel₀ hQ, one_pow, mul_one]
    rw [mul_assoc x⁻¹, hQpow]
    calc 1 - x⁻¹ * (Q⁻¹) ^ (m - 1 - k)
        = x⁻¹ * (Q⁻¹) ^ (m - 1 - k) * (x * Q ^ (m - 1 - k)) -
            x⁻¹ * (Q⁻¹) ^ (m - 1 - k) := by rw [hCancel]
      _ = (-1 : K) * x⁻¹ * (Q⁻¹) ^ (m - 1 - k) * (1 - x * Q ^ (m - 1 - k)) := by ring
  rw [Finset.prod_congr rfl hTerm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_range,
    Finset.prod_pow_eq_pow_sum, Finset.sum_range_reflect (fun i ↦ i) m,
    Finset.prod_range_reflect (fun i ↦ 1 - x * Q ^ i) m]

private lemma two_mul_sum_range (m : ℕ) : 2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma qPochhammer_q_sq_reversal {K : Type*} [Field K] {x q : K}
    (hx : x ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (x * q ^ (-(2 * (m : ℤ) + 2))) (q ^ 2) m =
      (-1 : K) ^ m * (x * q⁻¹ ^ 4) ^ m * q⁻¹ ^ (m * (m - 1)) *
        TauCeti.qPochhammer (x⁻¹ * q ^ 4) (q ^ 2) m := by
  cases m with
  | zero => simp
  | succ m =>
    have hRev := qPochhammer_reversal (mul_ne_zero (inv_ne_zero hx) (pow_ne_zero 4 hq))
      (pow_ne_zero 2 hq) (m + 1)
    have hArg : (x⁻¹ * q ^ 4)⁻¹ * ((q ^ 2)⁻¹) ^ ((m + 1) - 1) =
        x * q ^ (-(2 * ((m + 1 : ℕ) : ℤ) + 2)) := by
      simp only [Nat.add_sub_cancel, mul_inv, inv_inv, inv_pow, ← pow_mul]
      rw [show -(2 * ((m + 1 : ℕ) : ℤ) + 2) = -((2 * m + 4 : ℕ) : ℤ) by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring,
        zpow_neg, zpow_natCast, show 2 * m + 4 = 4 + 2 * m by ring, pow_add, mul_inv]
      ring
    have hPowSum : ((q ^ 2)⁻¹) ^ (∑ i ∈ Finset.range (m + 1), i) =
        q⁻¹ ^ ((m + 1) * ((m + 1) - 1)) := by
      rw [inv_pow, inv_pow, ← pow_mul, two_mul_sum_range]
    rw [hArg, hPowSum, mul_inv, inv_inv, inv_pow] at hRev
    rw [inv_pow, inv_pow]
    exact hRev

private lemma mapRingHom_C_laurent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : R) :
    AddMonoidAlgebra.mapRingHom ℤ φ (LaurentPolynomial.C u) = LaurentPolynomial.C (φ u) := by
  ext n
  rw [AddMonoidAlgebra.coeff_mapRingHom, LaurentPolynomial.C_apply, LaurentPolynomial.C_apply]
  split_ifs <;> simp

private lemma mapRingHom_T_laurent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℤ) :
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
    simp only [map_mul, mapRingHom_C_laurent, mapRingHom_T_laurent, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, RingHom.id_apply]
    congr 1
    rw [← map_zpow (Units.map φ.toMonoidHom)]
    rfl

private lemma modEqInt_cyclotomic_sq_of_microscope_ratFunc {n : ℕ} (hn : 1 ≤ n)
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

private lemma ratFunc_X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero

private lemma ratFunc_X_pow_ne_one {k : ℕ} (hk : 1 ≤ k) : (RatFunc.X : RatFunc ℚ) ^ k ≠ 1 :=
  fun h1 ↦ by
    have hPoly : (Polynomial.X : Polynomial ℚ) ^ k = 1 :=
      RatFunc.algebraMap_injective ℚ (by rw [map_pow, RatFunc.algebraMap_X, map_one]; exact h1)
    have hDeg := congrArg Polynomial.natDegree hPoly
    simp at hDeg; omega

private lemma ratFunc_one_add_X_pow_ne_zero (k : ℕ) :
    1 + (RatFunc.X : RatFunc ℚ) ^ k ≠ 0 := by
  have hPoly : (1 + Polynomial.X ^ k : Polynomial ℤ) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval 0) h0
    cases k with | zero => norm_num at hev | succ k => simp at hev
  simpa [map_add, map_pow, Polynomial.toRatFuncInt_X] using Polynomial.toRatFuncInt_ne_zero hPoly

private lemma ratFunc_qPochhammer_X_sq_ne_zero (m : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _hk hk1
  rw [← pow_succ', ← pow_mul] at hk1
  exact ratFunc_X_pow_ne_one (k := 2 * (k + 1)) (by omega) hk1

private lemma ratFunc_qPochhammer_X_ne_zero (m : ℕ) :
    TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _hk hk1
  rw [← pow_mul, ← pow_succ'] at hk1
  exact ratFunc_X_pow_ne_one (k := 2 * k + 1) (by omega) hk1

private lemma ratFunc_qPochhammer_neg_X_ne_zero (m : ℕ) :
    TauCeti.qPochhammer (-(RatFunc.X : RatFunc ℚ)) ((RatFunc.X : RatFunc ℚ) ^ 2) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _hk hk1
  apply ratFunc_one_add_X_pow_ne_zero (2 * k + 1)
  have h1 := sub_eq_zero.mpr hk1.symm
  rw [← pow_mul, neg_mul, sub_neg_eq_add, ← pow_succ'] at h1; exact h1

private lemma ratFunc_qPochhammer_neg_X_sq_ne_zero (m : ℕ) :
    TauCeti.qPochhammer (-((RatFunc.X : RatFunc ℚ) ^ 2)) ((RatFunc.X : RatFunc ℚ) ^ 2) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _hk hk1
  apply ratFunc_one_add_X_pow_ne_zero (2 * (k + 1))
  have h1 := sub_eq_zero.mpr hk1.symm
  rw [← pow_mul, neg_mul, sub_neg_eq_add, ← pow_add] at h1
  convert h1 using 3; ring

private lemma poly_qPochhammer_ne_zero {a : Polynomial ℤ} (ha : a.eval 0 = 0) (m : ℕ) :
    TauCeti.qPochhammer a (Polynomial.X ^ 2) m ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 0) h0
  have hmap : (TauCeti.qPochhammer a (Polynomial.X ^ 2) m).eval 0 = 1 := by
    simpa [ha] using TauCeti.map_qPochhammer (Polynomial.evalRingHom (0 : ℤ)) a (Polynomial.X ^ 2) m
  rw [hmap, Polynomial.eval_zero] at hev; exact one_ne_zero hev

private lemma cleared_qPochhammer_mul {R : Type*} [CommRing R] (a q : R) {j m : ℕ} (hjm : j ≤ m) :
    TauCeti.qPochhammer a q j * TauCeti.qPochhammer (a * q ^ j) q (m - j) =
      TauCeti.qPochhammer a q m := by
  rw [← TauCeti.qPochhammer_add, Nat.add_sub_of_le hjm]

private lemma toRatFuncInt_qPochhammer (a q : Polynomial ℤ) (m : ℕ) :
    Polynomial.toRatFuncInt (TauCeti.qPochhammer a q m) =
      TauCeti.qPochhammer (Polynomial.toRatFuncInt a) (Polynomial.toRatFuncInt q) m :=
  TauCeti.map_qPochhammer Polynomial.toRatFuncInt.toRingHom a q m

private lemma microscopeModulus_dvd_denomFamily_of_q_sq_reversal (m : ℕ)
    {b b' R : RatFunc ℚ} (hb0 : b ≠ 0)
    (hb : TauCeti.qPochhammer b ((RatFunc.X : RatFunc ℚ) ^ 2) m ≠ 0)
    (hSimp : b⁻¹ * (RatFunc.X : RatFunc ℚ) ^ 4 = b')
    (hScalar : (RatFunc.X : RatFunc ℚ) ^ (2 * m * (m + 1)) *
        ((-1 : RatFunc ℚ) ^ m * (b * (RatFunc.X : RatFunc ℚ)⁻¹ ^ 4) ^ m *
          (RatFunc.X : RatFunc ℚ)⁻¹ ^ (m * (m - 1)) *
          TauCeti.qPochhammer b' ((RatFunc.X : RatFunc ℚ) ^ 2) m) /
        TauCeti.qPochhammer b ((RatFunc.X : RatFunc ℚ) ^ 2) m = R) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      denomFamilyTruncatedLaurent (RatFunc.X : RatFunc ℚ) b m - LaurentPolynomial.C R := by
  have h := microscopeModulus_dvd_denomFamilyTruncatedLaurent_sub (b := b) m
    ratFunc_X_ne_zero (by rw [← pow_mul]; exact ratFunc_X_pow_ne_one (by omega))
    (ratFunc_qPochhammer_X_sq_ne_zero m) hb
  have hRev := qPochhammer_q_sq_reversal hb0 ratFunc_X_ne_zero m
  rw [hSimp] at hRev
  rw [hRev, hScalar] at h
  exact h

private lemma modEqInt_cyclotomic_sq_of_denomFamily_poly (m : ℕ)
    {B RPoly : Polynomial ℤ} {LHS RHS : RatFunc ℚ}
    (hB0 : B.eval 0 = 0)
    (hBcop : IsRelPrime (Polynomial.cyclotomic (2 * m + 1) ℤ)
      (TauCeti.qPochhammer B (Polynomial.X ^ 2) m))
    (hBrat : TauCeti.qPochhammer (Polynomial.toRatFuncInt B) ((RatFunc.X : RatFunc ℚ) ^ 2) m ≠ 0)
    (hdvd : LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      denomFamilyTruncatedLaurent (RatFunc.X : RatFunc ℚ) (Polynomial.toRatFuncInt B) m -
        LaurentPolynomial.C (Polynomial.toRatFuncInt RPoly))
    (hLHS : LHS = denomFamilyTruncated (RatFunc.X : RatFunc ℚ) 1 (Polynomial.toRatFuncInt B) m)
    (hRHS : RHS = Polynomial.toRatFuncInt RPoly) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2) LHS RHS := by
  let D : Polynomial ℤ :=
    TauCeti.qPochhammer (Polynomial.X ^ 2) (Polynomial.X ^ 2) m *
      TauCeti.qPochhammer B (Polynomial.X ^ 2) m
  have hD0 : D ≠ 0 := mul_ne_zero (poly_qPochhammer_ne_zero (by simp) m)
    (poly_qPochhammer_ne_zero hB0 m)
  have hDcop : IsRelPrime (Polynomial.cyclotomic (2 * m + 1) ℤ) D :=
    (Polynomial.isRelPrime_cyclotomic_qPochhammer_X_sq rfl le_rfl).mul_right hBcop
  let F : LaurentPolynomial (LaurentPolynomial ℤ) :=
    (∑ j ∈ Finset.range (m + 1),
      LaurentPolynomial.C
        ((Polynomial.X ^ (2 * j) *
          TauCeti.qPochhammer ((Polynomial.X ^ 2) * (Polynomial.X ^ 2) ^ j)
            (Polynomial.X ^ 2) (m - j) *
          TauCeti.qPochhammer (B * (Polynomial.X ^ 2) ^ j)
            (Polynomial.X ^ 2) (m - j)).toLaurent) *
        LaurentPolynomial.pairedQPochhammer Polynomial.X.toLaurent
          (Polynomial.X.toLaurent ^ 2) j) -
    LaurentPolynomial.C ((D * RPoly).toLaurent)
  refine modEqInt_cyclotomic_sq_of_microscope_ratFunc (by omega) F hD0 hDcop ?_ hdvd ?_
  · rw [map_sub, map_sum, denomFamilyTruncatedLaurent_def, mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hD_rat : Polynomial.toRatFuncInt D =
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
            TauCeti.qPochhammer (((RatFunc.X : RatFunc ℚ) ^ 2) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
              ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j)) *
          (TauCeti.qPochhammer (Polynomial.toRatFuncInt B) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
            TauCeti.qPochhammer (Polynomial.toRatFuncInt B * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
              ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j)) := by
        dsimp only [D]
        rw [← cleared_qPochhammer_mul (Polynomial.X ^ 2) (Polynomial.X ^ 2) hjm,
          ← cleared_qPochhammer_mul B (Polynomial.X ^ 2) hjm,
          map_mul, map_mul, map_mul,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer]
        simp only [map_mul, map_pow, Polynomial.toRatFuncInt_X]
      have hQj := qPochhammer_ne_zero_of_le hjm (ratFunc_qPochhammer_X_sq_ne_zero m)
      have hBj := qPochhammer_ne_zero_of_le hjm hBrat
      have hCoeff : Polynomial.toRatFuncInt
          (Polynomial.X ^ (2 * j) *
            TauCeti.qPochhammer ((Polynomial.X ^ 2) * (Polynomial.X ^ 2) ^ j)
              (Polynomial.X ^ 2) (m - j) *
            TauCeti.qPochhammer (B * (Polynomial.X ^ 2) ^ j)
              (Polynomial.X ^ 2) (m - j)) =
          Polynomial.toRatFuncInt D *
            ((RatFunc.X : RatFunc ℚ) ^ (2 * j) /
              (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
                TauCeti.qPochhammer (Polynomial.toRatFuncInt B)
                  ((RatFunc.X : RatFunc ℚ) ^ 2) j)) := by
        rw [map_mul, map_mul, map_pow, Polynomial.toRatFuncInt_X,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer]
        simp only [map_mul, map_pow, Polynomial.toRatFuncInt_X]
        rw [hD_rat]; field_simp [hQj, hBj]
      rw [map_mul, mapRingHom_C_laurent, LaurentPolynomial.toRatFuncInt_toLaurent,
        LaurentPolynomial.map_pairedQPochhammer, LaurentPolynomial.toRatFuncInt_toLaurent,
        Polynomial.toRatFuncInt_X, ← mul_assoc, ← map_mul LaurentPolynomial.C, hCoeff,
        map_pow, LaurentPolynomial.toRatFuncInt_toLaurent, Polynomial.toRatFuncInt_X]
    · rw [mapRingHom_C_laurent, LaurentPolynomial.toRatFuncInt_toLaurent, map_mul,
        map_mul LaurentPolynomial.C]
  · rw [map_sub, evalOne_denomFamilyTruncatedLaurent, LaurentPolynomial.evalOne_C, hLHS, hRHS]

end Helpers

/-! ### Mock-Theta Specializations (`b = 0`, `b = q^3`, `b = -q^2`, Corollary 4) -/

section MockSpecializations

/-- Microscopic congruence at $b = 0$ modulo $(a - q^{2m+1})(1 - a q^{2m+1})$ in
`LaurentPolynomial (RatFunc ℚ)`:
$\sum_{j=0}^{m} q^{2j} \frac{(aq, q/a; q^2)_j}{(q^2; q^2)_j}
  \equiv q^{2m(m+1)} \pmod{(a - q^{2m+1})(1 - a q^{2m+1})}$. -/
theorem microscopeModulus_dvd_denomFamilyTruncatedLaurent_zero (m : ℕ) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      denomFamilyTruncatedLaurent (RatFunc.X : RatFunc ℚ) 0 m -
        LaurentPolynomial.C ((RatFunc.X : RatFunc ℚ) ^ (2 * m * (m + 1))) := by
  have h := microscopeModulus_dvd_denomFamilyTruncatedLaurent_sub (b := (0 : RatFunc ℚ)) m
    ratFunc_X_ne_zero (by rw [← pow_mul]; exact ratFunc_X_pow_ne_one (by omega))
    (ratFunc_qPochhammer_X_sq_ne_zero m) (by simp)
  simpa using h

/-- Cyclotomic congruence at $a = 1$ and $b = 0$ in `RatFunc ℚ`:
$\sum_{j=0}^{m} q^{2j} \frac{(q; q^2)_j^2}{(q^2; q^2)_j}
  \equiv q^{2m(m+1)} \pmod{\Phi_{2m+1}(q)^2}$. -/
theorem modEqInt_cyclotomic_sq_denomFamily_zero (m : ℕ) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      (denomFamilyTruncated (RatFunc.X : RatFunc ℚ) 1 0 m)
      ((RatFunc.X : RatFunc ℚ) ^ (2 * m * (m + 1))) := by
  refine modEqInt_cyclotomic_sq_of_denomFamily_poly m
    (B := 0) (RPoly := Polynomial.X ^ (2 * m * (m + 1)))
    (by simp) (by simp [isRelPrime_one_right]) (by simp) ?_ (by simp) (by simp)
  simpa using microscopeModulus_dvd_denomFamilyTruncatedLaurent_zero m

/-- Exact balanced evaluation at $b = q^3$ over a field `K`:
$(1 - q^{2m+1}) \sum_{j=0}^{m} q^{2j}
    \frac{(q^{2m+2}, q^{-2m}; q^2)_j}{(q^2; q^2)_j (q; q^2)_{j+1}}
  = (-1)^m q^{m^2 + 2m}$. -/
theorem omegaShifted_q_pow_odd_exact {K : Type*} [Field K] {q : K} (m : ℕ)
    (hq : q ≠ 0) (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (hqodd : TauCeti.qPochhammer q (q ^ 2) (m + 1) ≠ 0) :
    (1 - q ^ (2 * m + 1)) *
      ∑ j ∈ Finset.range (m + 1),
        q ^ (2 * j) *
          (TauCeti.qPochhammer (q ^ (2 * m + 1) * q) (q ^ 2) j *
            TauCeti.qPochhammer (q * (q ^ (2 * m + 1))⁻¹) (q ^ 2) j) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer q (q ^ 2) (j + 1)) =
      (-1 : K) ^ m * q ^ (m ^ 2 + 2 * m) := by
  have hqodd_m := qPochhammer_ne_zero_of_le (Nat.le_succ m) hqodd
  have hq3_eq : q * q ^ 2 = q ^ 3 := by ring
  have h1q : 1 - q ≠ 0 := by
    have h0 := hqodd; rw [TauCeti.qPochhammer_succ_left] at h0; exact left_ne_zero_of_mul h0
  have hq3 : TauCeti.qPochhammer (q ^ 3) (q ^ 2) m ≠ 0 := by
    have h0 := hqodd
    rw [TauCeti.qPochhammer_succ_left, hq3_eq] at h0
    exact right_ne_zero_of_mul h0
  have h1qn : 1 - q ^ (2 * m + 1) ≠ 0 := by
    have h0 := hqodd
    rw [TauCeti.qPochhammer_succ, show q * (q ^ 2) ^ m = q ^ (2 * m + 1) by rw [← pow_mul]; ring]
      at h0
    exact right_ne_zero_of_mul h0
  have hSumEq : ∑ j ∈ Finset.range (m + 1),
      q ^ (2 * j) *
        (TauCeti.qPochhammer (q ^ (2 * m + 1) * q) (q ^ 2) j *
          TauCeti.qPochhammer (q * (q ^ (2 * m + 1))⁻¹) (q ^ 2) j) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer q (q ^ 2) (j + 1)) =
      (1 - q)⁻¹ * denomFamilyTruncated q (q ^ (2 * m + 1)) (q ^ 3) m := by
    rw [denomFamilyTruncated_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    rw [denomFamilyTerm_def, TauCeti.qPochhammer_succ_left q (q ^ 2) j, hq3_eq]; field_simp [h1q]
  rw [hSumEq, denomFamilyTruncated_q_pow_odd m hq hQ hq3]
  have hRev := qPochhammer_q_sq_reversal (pow_ne_zero 3 hq) hq m
  have hSimpArgs : (q ^ 3)⁻¹ * q ^ 4 = q ∧ q ^ 3 * q⁻¹ ^ 4 = q⁻¹ :=
    ⟨by field_simp [hq], by field_simp [hq]⟩
  rw [hSimpArgs.1, hSimpArgs.2] at hRev
  have hq3_rel : (1 - q) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) m =
      TauCeti.qPochhammer q (q ^ 2) m * (1 - q ^ (2 * m + 1)) := by
    rw [← hq3_eq, ← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ,
      show q * (q ^ 2) ^ m = q ^ (2 * m + 1) by rw [← pow_mul]; ring]
  have hq_pow_cancel : q ^ (2 * m * (m + 1)) * q⁻¹ ^ m * q⁻¹ ^ (m * (m - 1)) =
      q ^ (m ^ 2 + 2 * m) := by
    rw [inv_pow, inv_pow]
    have hsplit : q ^ (2 * m * (m + 1)) = q ^ (m ^ 2 + 2 * m) * q ^ m * q ^ (m * (m - 1)) := by
      rw [← pow_add, ← pow_add]; congr 1
      cases m with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hsplit]; field_simp [hq]
  rw [hRev]
  calc (1 - q ^ (2 * m + 1)) *
        ((1 - q)⁻¹ * (q ^ (2 * m * (m + 1)) *
          ((-1 : K) ^ m * q⁻¹ ^ m * q⁻¹ ^ (m * (m - 1)) * TauCeti.qPochhammer q (q ^ 2) m) /
          TauCeti.qPochhammer (q ^ 3) (q ^ 2) m))
      = (-1 : K) ^ m * (q ^ (2 * m * (m + 1)) * q⁻¹ ^ m * q⁻¹ ^ (m * (m - 1))) *
          ((TauCeti.qPochhammer q (q ^ 2) m * (1 - q ^ (2 * m + 1))) /
            ((1 - q) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) m)) := by field_simp [h1q, hq3]
    _ = (-1 : K) ^ m * q ^ (m ^ 2 + 2 * m) := by
          rw [hq_pow_cancel, hq3_rel, div_self (mul_ne_zero hqodd_m h1qn), mul_one]

/-- Microscopic congruence at $b = q^3$ in
`LaurentPolynomial (RatFunc ℚ)`:
$(1 - q^{2m+1}) \sum_{j=0}^{m} q^{2j}
    \frac{(aq, q/a; q^2)_j}{(q^2; q^2)_j (q; q^2)_{j+1}}
  \equiv (-1)^m q^{m^2 + 2m} \pmod{(a - q^{2m+1})(1 - a q^{2m+1})}$. -/
theorem microscopeModulus_dvd_omegaShiftedLaurent (m : ℕ) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      LaurentPolynomial.C (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
        (∑ j ∈ Finset.range (m + 1),
          LaurentPolynomial.C
            ((RatFunc.X : RatFunc ℚ) ^ (2 * j) /
              (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2)
                ((RatFunc.X : RatFunc ℚ) ^ 2) j *
                TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
                  ((RatFunc.X : RatFunc ℚ) ^ 2) (j + 1))) *
            LaurentPolynomial.pairedQPochhammer (RatFunc.X : RatFunc ℚ)
              ((RatFunc.X : RatFunc ℚ) ^ 2) j) -
      LaurentPolynomial.C ((-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m ^ 2 + 2 * m)) := by
  let q : RatFunc ℚ := RatFunc.X
  set u : (RatFunc ℚ)ˣ := Units.mk0 (q ^ (2 * m + 1)) (pow_ne_zero _ ratFunc_X_ne_zero)
  have hu : (u : RatFunc ℚ) ≠ ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := fun heq ↦
    ratFunc_X_pow_ne_one (k := 2 * (2 * m + 1)) (by omega) <| by
      have hmul := congrArg (fun x : RatFunc ℚ ↦ x * (u : RatFunc ℚ)) heq
      rw [Units.inv_mul] at hmul
      simpa [u, ← pow_add, ← two_mul] using hmul
  have hSym : (LaurentPolynomial.C (1 - q ^ (2 * m + 1)) *
      ∑ j ∈ Finset.range (m + 1),
        LaurentPolynomial.C
          (q ^ (2 * j) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer q (q ^ 2) (j + 1))) *
          LaurentPolynomial.pairedQPochhammer q (q ^ 2) j).IsSymmetric :=
    (LaurentPolynomial.IsSymmetric.C _).mul (LaurentPolynomial.IsSymmetric.sum fun j _hj ↦
      (LaurentPolynomial.IsSymmetric.C _).mul
        (LaurentPolynomial.isSymmetric_pairedQPochhammer q (q ^ 2) j))
  refine LaurentPolynomial.microscopeModulus_dvd_of_isSymmetric hu
    (hSym.sub (LaurentPolynomial.IsSymmetric.C _)) ?_
  rw [map_sub, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C,
    RingHom.id_apply, RingHom.id_apply, map_sum]
  have hEval : (1 - q ^ (2 * m + 1)) *
      ∑ j ∈ Finset.range (m + 1),
        LaurentPolynomial.eval₂ (RingHom.id (RatFunc ℚ)) u
          (LaurentPolynomial.C
            (q ^ (2 * j) /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer q (q ^ 2) (j + 1))) *
            LaurentPolynomial.pairedQPochhammer q (q ^ 2) j) =
      (-1 : RatFunc ℚ) ^ m * q ^ (m ^ 2 + 2 * m) := by
    have hEq := omegaShifted_q_pow_odd_exact m ratFunc_X_ne_zero
      (ratFunc_qPochhammer_X_sq_ne_zero m) (ratFunc_qPochhammer_X_ne_zero (m + 1))
    convert hEq using 2
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    rw [map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
      LaurentPolynomial.eval₂_pairedQPochhammer, RingHom.id_apply, RingHom.id_apply,
      Units.val_inv_eq_inv_val, mul_comm q (u : RatFunc ℚ)]
    dsimp only [u, Units.val_mk0]; ring
  exact sub_eq_zero.mpr hEval

/-- Cyclotomic congruence at $a = 1$ and $b = q^3$ in `RatFunc ℚ`:
$(1 - q^{2m+1}) \sum_{j=0}^{m} q^{2j}
    \frac{(q; q^2)_j^2}{(q^2; q^2)_j (q; q^2)_{j+1}}
  \equiv (-1)^m q^{m^2 + 2m} \pmod{\Phi_{2m+1}(q)^2}$. -/
theorem modEqInt_cyclotomic_sq_omegaShifted (m : ℕ) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
        ∑ j ∈ Finset.range (m + 1),
          (RatFunc.X : RatFunc ℚ) ^ (2 * j) *
            TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 /
            (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
              TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) (j + 1)))
      ((-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m ^ 2 + 2 * m)) := by
  let D : Polynomial ℤ :=
    TauCeti.qPochhammer (Polynomial.X ^ 2) (Polynomial.X ^ 2) m *
      TauCeti.qPochhammer Polynomial.X (Polynomial.X ^ 2) m
  have hD0 : D ≠ 0 := mul_ne_zero (poly_qPochhammer_ne_zero (by simp) m)
    (poly_qPochhammer_ne_zero (by simp) m)
  have hDcop : IsRelPrime (Polynomial.cyclotomic (2 * m + 1) ℤ) D :=
    (Polynomial.isRelPrime_cyclotomic_qPochhammer_X_sq rfl le_rfl).mul_right
      (Polynomial.isRelPrime_cyclotomic_qPochhammer_X rfl le_rfl)
  let F : LaurentPolynomial (LaurentPolynomial ℤ) :=
    (∑ j ∈ Finset.range (m + 1),
      LaurentPolynomial.C
        (((Polynomial.X : Polynomial ℤ) ^ (2 * j) *
          TauCeti.qPochhammer ((Polynomial.X ^ 2) * (Polynomial.X ^ 2) ^ j)
            (Polynomial.X ^ 2) (m - j) *
          TauCeti.qPochhammer (Polynomial.X * (Polynomial.X ^ 2) ^ (j + 1))
            (Polynomial.X ^ 2) (m - j)).toLaurent) *
        LaurentPolynomial.pairedQPochhammer Polynomial.X.toLaurent
          (Polynomial.X.toLaurent ^ 2) j) -
    LaurentPolynomial.C ((D * ((-1 : Polynomial ℤ) ^ m * Polynomial.X ^ (m ^ 2 + 2 * m))).toLaurent)
  refine modEqInt_cyclotomic_sq_of_microscope_ratFunc (by omega) F hD0 hDcop ?_
    (microscopeModulus_dvd_omegaShiftedLaurent m) ?_
  · rw [map_sub, map_sum, mul_sub]
    refine congr_arg₂ (· - ·) ?_ ?_
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hStep := TauCeti.qPochhammer_succ (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j
      have hTopSplit : TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
          ((RatFunc.X : RatFunc ℚ) ^ 2) (m + 1 - j) =
          (1 - (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j) *
            TauCeti.qPochhammer
              ((RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ (j + 1))
              ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j) := by
        rw [show m + 1 - j = (m - j) + 1 by omega, TauCeti.qPochhammer_succ_left]
        congr 2; rw [pow_succ']; ring
      have hTopRel : (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
            ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j) =
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
            ((RatFunc.X : RatFunc ℚ) ^ 2) (m + 1 - j) := by
        rw [show m + 1 - j = (m - j) + 1 by omega, TauCeti.qPochhammer_succ, mul_comm]
        congr 2; rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]; congr 1; omega
      have hQj := qPochhammer_ne_zero_of_le hjm (ratFunc_qPochhammer_X_sq_ne_zero m)
      have hqodd_j1 := qPochhammer_ne_zero_of_le (Nat.add_le_add_right hjm 1)
        (ratFunc_qPochhammer_X_ne_zero (m + 1))
      have hqodd_j := qPochhammer_ne_zero_of_le hjm (ratFunc_qPochhammer_X_ne_zero m)
      have hfac : 1 - (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j ≠ 0 :=
        right_ne_zero_of_mul (hStep ▸ hqodd_j1)
      have hD_rat : Polynomial.toRatFuncInt D =
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
            TauCeti.qPochhammer (((RatFunc.X : RatFunc ℚ) ^ 2) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
              ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j)) *
          (TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
              ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j)) := by
        dsimp only [D]
        rw [← cleared_qPochhammer_mul (Polynomial.X ^ 2) (Polynomial.X ^ 2) hjm,
          ← cleared_qPochhammer_mul Polynomial.X (Polynomial.X ^ 2) hjm,
          map_mul, map_mul, map_mul,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer]
        simp only [map_mul, map_pow, Polynomial.toRatFuncInt_X]
      have hCoeff : Polynomial.toRatFuncInt
          ((Polynomial.X : Polynomial ℤ) ^ (2 * j) *
            TauCeti.qPochhammer ((Polynomial.X ^ 2) * (Polynomial.X ^ 2) ^ j)
              (Polynomial.X ^ 2) (m - j) *
            TauCeti.qPochhammer (Polynomial.X * (Polynomial.X ^ 2) ^ (j + 1))
              (Polynomial.X ^ 2) (m - j)) =
          Polynomial.toRatFuncInt D *
            ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
              ((RatFunc.X : RatFunc ℚ) ^ (2 * j) /
                (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
                  TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
                    ((RatFunc.X : RatFunc ℚ) ^ 2) (j + 1)))) := by
        rw [map_mul, map_mul, map_pow, Polynomial.toRatFuncInt_X,
          toRatFuncInt_qPochhammer, toRatFuncInt_qPochhammer]
        simp only [map_mul, map_pow, Polynomial.toRatFuncInt_X]
        have hMid : TauCeti.qPochhammer
            ((RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ (j + 1))
            ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j) =
            (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) *
              TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j)
                ((RatFunc.X : RatFunc ℚ) ^ 2) (m - j) /
              (1 - (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ j) := by
          rw [hTopRel, hTopSplit]; field_simp [hfac]
        rw [hD_rat, hMid, hStep]; field_simp [hQj, hqodd_j, hfac]
      rw [map_mul, mapRingHom_C_laurent, LaurentPolynomial.toRatFuncInt_toLaurent,
        LaurentPolynomial.map_pairedQPochhammer, LaurentPolynomial.toRatFuncInt_toLaurent,
        Polynomial.toRatFuncInt_X, ← mul_assoc, ← map_mul LaurentPolynomial.C, hCoeff,
        ← mul_assoc (Polynomial.toRatFuncInt D), map_mul LaurentPolynomial.C, mul_assoc,
        map_pow, LaurentPolynomial.toRatFuncInt_toLaurent, Polynomial.toRatFuncInt_X]
    · rw [mapRingHom_C_laurent, LaurentPolynomial.toRatFuncInt_toLaurent, map_mul,
        map_mul LaurentPolynomial.C]
      congr 2
      simp [Polynomial.toRatFuncInt_X]
  · rw [map_sub, map_mul, LaurentPolynomial.evalOne_C, LaurentPolynomial.evalOne_C, map_sum]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    rw [map_mul, LaurentPolynomial.evalOne_C, LaurentPolynomial.evalOne_pairedQPochhammer]
    ring

/-- Microscopic congruence at $b = -q^2$ modulo
$(a - q^{2m+1})(1 - a q^{2m+1})$ in `LaurentPolynomial (RatFunc ℚ)`:
$\sum_{j=0}^{m} q^{2j} \frac{(aq, q/a; q^2)_j}{(q^2; q^2)_j (-q^2; q^2)_j}
  \equiv q^{m(m+1)} \pmod{(a - q^{2m+1})(1 - a q^{2m+1})}$. -/
theorem microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_sq (m : ℕ) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      denomFamilyTruncatedLaurent (RatFunc.X : RatFunc ℚ) (-((RatFunc.X : RatFunc ℚ) ^ 2)) m -
        LaurentPolynomial.C ((RatFunc.X : RatFunc ℚ) ^ (m * (m + 1))) := by
  let q : RatFunc ℚ := RatFunc.X
  have hq0 : q ≠ 0 := ratFunc_X_ne_zero
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hSimp : (-(q ^ 2))⁻¹ * q ^ 4 = -(q ^ 2) := by
    calc (-(q ^ 2))⁻¹ * q ^ 4 = -((q ^ 2)⁻¹ * q ^ 2 * q ^ 2) := by rw [inv_neg]; ring
      _ = -(q ^ 2) := by rw [inv_mul_cancel₀ hq2, one_mul]
  refine microscopeModulus_dvd_denomFamily_of_q_sq_reversal m
    (neg_ne_zero.mpr hq2) (ratFunc_qPochhammer_neg_X_sq_ne_zero m) hSimp ?_
  have hBase : -(q ^ 2) * q⁻¹ ^ 4 = (-1 : RatFunc ℚ) * (q ^ 2)⁻¹ := by
    calc -(q ^ 2) * q⁻¹ ^ 4 = (-1 : RatFunc ℚ) * ((q ^ 2 * (q ^ 2)⁻¹) * (q ^ 2)⁻¹) := by
          rw [inv_pow]; ring_nf
      _ = (-1 : RatFunc ℚ) * (q ^ 2)⁻¹ := by rw [mul_inv_cancel₀ hq2, one_mul]
  have hBm : (-(q ^ 2) * q⁻¹ ^ 4) ^ m = (-1 : RatFunc ℚ) ^ m * (q ^ (2 * m))⁻¹ := by
    rw [hBase, mul_pow, inv_pow, ← pow_mul]
  have hSign : (-1 : RatFunc ℚ) ^ m * (-1 : RatFunc ℚ) ^ m * (q ^ (2 * m))⁻¹ =
      (q ^ (2 * m))⁻¹ := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul m), one_mul]
  have hsplit : q ^ (2 * m * (m + 1)) = q ^ (m * (m + 1)) * q ^ (2 * m) * q ^ (m * (m - 1)) := by
    rw [← pow_add, ← pow_add]; congr 1
    cases m with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  calc q ^ (2 * m * (m + 1)) *
        ((-1 : RatFunc ℚ) ^ m * (-(q ^ 2) * q⁻¹ ^ 4) ^ m *
          q⁻¹ ^ (m * (m - 1)) * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m) /
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m
      = q ^ (2 * m * (m + 1)) *
          (((-1 : RatFunc ℚ) ^ m * (-1 : RatFunc ℚ) ^ m * (q ^ (2 * m))⁻¹) *
            q⁻¹ ^ (m * (m - 1)) * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m) /
          TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m := by rw [hBm]; ring
    _ = q ^ (m * (m + 1)) * (q ^ (2 * m) * (q ^ (2 * m))⁻¹) *
          (q ^ (m * (m - 1)) * (q ^ (m * (m - 1)))⁻¹) *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m /
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m) := by
        rw [hSign, inv_pow, hsplit]; ring
    _ = q ^ (m * (m + 1)) := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_inv_cancel₀ (pow_ne_zero _ hq0),
          div_self (ratFunc_qPochhammer_neg_X_sq_ne_zero m), mul_one, mul_one, mul_one]

/-- Cyclotomic congruence at $a = 1$ and $b = -q^2$ in `RatFunc ℚ`:
$\sum_{j=0}^{m} q^{2j} \frac{(q; q^2)_j^2}{(q^2; q^2)_j (-q^2; q^2)_j}
  \equiv q^{m(m+1)} \pmod{\Phi_{2m+1}(q)^2}$. -/
theorem modEqInt_cyclotomic_sq_denomFamily_neg_sq (m : ℕ) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      (denomFamilyTruncated (RatFunc.X : RatFunc ℚ) 1 (-((RatFunc.X : RatFunc ℚ) ^ 2)) m)
      ((RatFunc.X : RatFunc ℚ) ^ (m * (m + 1))) := by
  refine modEqInt_cyclotomic_sq_of_denomFamily_poly m
    (B := -Polynomial.X ^ 2) (RPoly := Polynomial.X ^ (m * (m + 1)))
    (by simp) (Polynomial.isRelPrime_cyclotomic_qPochhammer_neg_X_sq ⟨m, rfl⟩ m)
    (by simpa [Polynomial.toRatFuncInt_X] using ratFunc_qPochhammer_neg_X_sq_ne_zero m)
    ?_ (by simp [Polynomial.toRatFuncInt_X]) (by simp [Polynomial.toRatFuncInt_X])
  simpa [Polynomial.toRatFuncInt_X] using
    microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_sq m

end MockSpecializations

/-! ### Auxiliary Specializations (`b = q`, `b = -q`, Corollary 5) -/

section AuxSpecializations

/-- Microscopic congruence at $b = q$ modulo
$(a - q^{2m+1})(1 - a q^{2m+1})$ in `LaurentPolynomial (RatFunc ℚ)`:
$\sum_{j=0}^{m} q^{2j} \frac{(aq, q/a; q^2)_j}{(q^2; q^2)_j (q; q^2)_j}
  \equiv (-1)^m q^{m^2} \frac{1 - q^{2m+1}}{1 - q}
  \pmod{(a - q^{2m+1})(1 - a q^{2m+1})}$. -/
theorem microscopeModulus_dvd_denomFamilyTruncatedLaurent_q (m : ℕ) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      denomFamilyTruncatedLaurent (RatFunc.X : RatFunc ℚ) (RatFunc.X : RatFunc ℚ) m -
        LaurentPolynomial.C
          ((-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m ^ 2) *
            ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) / (1 - (RatFunc.X : RatFunc ℚ)))) := by
  let q : RatFunc ℚ := RatFunc.X
  have hq0 : q ≠ 0 := ratFunc_X_ne_zero
  have hSimp : q⁻¹ * q ^ 4 = q ^ 3 := by
    calc q⁻¹ * q ^ 4 = (q⁻¹ * q) * q ^ 3 := by ring
      _ = q ^ 3 := by rw [inv_mul_cancel₀ hq0, one_mul]
  refine microscopeModulus_dvd_denomFamily_of_q_sq_reversal m
    hq0 (ratFunc_qPochhammer_X_ne_zero m) hSimp ?_
  have hBase : q * q⁻¹ ^ 4 = (q ^ 3)⁻¹ := by
    calc q * q⁻¹ ^ 4 = (q * q⁻¹) * (q ^ 3)⁻¹ := by rw [inv_pow]; ring_nf
      _ = (q ^ 3)⁻¹ := by rw [mul_inv_cancel₀ hq0, one_mul]
  have hBm : (q * q⁻¹ ^ 4) ^ m = (q ^ (3 * m))⁻¹ := by
    rw [hBase, inv_pow, ← pow_mul]
  have hq3_eq : q * q ^ 2 = q ^ 3 := by ring
  have hq3_rel : (1 - q) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) m =
      TauCeti.qPochhammer q (q ^ 2) m * (1 - q ^ (2 * m + 1)) := by
    rw [← hq3_eq, ← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ,
      show q * (q ^ 2) ^ m = q ^ (2 * m + 1) by rw [← pow_mul]; ring]
  have hsplit : q ^ (2 * m * (m + 1)) = q ^ (m ^ 2) * q ^ (3 * m) * q ^ (m * (m - 1)) := by
    rw [← pow_add, ← pow_add]; congr 1
    cases m with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  have h1q : 1 - q ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ ratFunc_X_pow_ne_one (k := 1) le_rfl (by simpa using h.symm)
  have hqm := ratFunc_qPochhammer_X_ne_zero m
  calc q ^ (2 * m * (m + 1)) *
        ((-1 : RatFunc ℚ) ^ m * (q * q⁻¹ ^ 4) ^ m *
          q⁻¹ ^ (m * (m - 1)) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) m) /
        TauCeti.qPochhammer q (q ^ 2) m
      = (-1 : RatFunc ℚ) ^ m * q ^ (m ^ 2) *
          (q ^ (3 * m) * (q ^ (3 * m))⁻¹) *
          (q ^ (m * (m - 1)) * (q ^ (m * (m - 1)))⁻¹) *
          (((1 - q) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) m) /
            (TauCeti.qPochhammer q (q ^ 2) m * (1 - q))) := by
        rw [hBm, inv_pow, hsplit]; field_simp [h1q, hqm]
    _ = (-1 : RatFunc ℚ) ^ m * q ^ (m ^ 2) * ((1 - q ^ (2 * m + 1)) / (1 - q)) := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_inv_cancel₀ (pow_ne_zero _ hq0), hq3_rel,
          mul_div_mul_left _ _ hqm, mul_one, mul_one]

/-- Cyclotomic congruence at $a = 1$ and $b = q$ in `RatFunc ℚ`:
$\sum_{j=0}^{m} q^{2j} \frac{(q; q^2)_j}{(q^2; q^2)_j}
  \equiv (-1)^m q^{m^2} \frac{1 - q^{2m+1}}{1 - q} \pmod{\Phi_{2m+1}(q)^2}$. -/
theorem modEqInt_cyclotomic_sq_denomFamily_q (m : ℕ) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      (∑ j ∈ Finset.range (m + 1),
        (RatFunc.X : RatFunc ℚ) ^ (2 * j) *
          TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j /
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j)
      ((-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m ^ 2) *
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) / (1 - (RatFunc.X : RatFunc ℚ)))) := by
  let geomPoly : Polynomial ℤ := ∑ i ∈ Finset.range (2 * m + 1), Polynomial.X ^ i
  have hGeomRat : Polynomial.toRatFuncInt ((-1 : Polynomial ℤ) ^ m * Polynomial.X ^ (m ^ 2) *
      geomPoly) =
      (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m ^ 2) *
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) / (1 - (RatFunc.X : RatFunc ℚ))) := by
    have h1q : 1 - (RatFunc.X : RatFunc ℚ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ ratFunc_X_pow_ne_one (k := 1) le_rfl (by simpa using h.symm)
    have hPolyId : geomPoly * (1 - Polynomial.X) = 1 - Polynomial.X ^ (2 * m + 1) := by
      dsimp only [geomPoly]
      have hgs := geom_sum_mul (Polynomial.X : Polynomial ℤ) (2 * m + 1)
      linear_combination -hgs
    have hRat := congrArg Polynomial.toRatFuncInt hPolyId
    simp only [map_mul, map_sub, map_one, map_pow, Polynomial.toRatFuncInt_X] at hRat
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, Polynomial.toRatFuncInt_X,
      ← mul_div_assoc, eq_div_iff h1q, mul_assoc, hRat]
  refine modEqInt_cyclotomic_sq_of_denomFamily_poly m
    (B := Polynomial.X)
    (RPoly := (-1 : Polynomial ℤ) ^ m * Polynomial.X ^ (m ^ 2) * geomPoly)
    (by simp) (Polynomial.isRelPrime_cyclotomic_qPochhammer_X rfl le_rfl)
    (by simpa [Polynomial.toRatFuncInt_X] using ratFunc_qPochhammer_X_ne_zero m)
    ?_ ?_ hGeomRat.symm
  · simpa [Polynomial.toRatFuncInt_X, hGeomRat] using
      microscopeModulus_dvd_denomFamilyTruncatedLaurent_q m
  · rw [Polynomial.toRatFuncInt_X, denomFamilyTruncated_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hqodd_j := qPochhammer_ne_zero_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (ratFunc_qPochhammer_X_ne_zero m)
    rw [denomFamilyTerm_def, one_mul, inv_one, mul_one, sq]; field_simp [hqodd_j]

/-- Microscopic congruence at $b = -q$ modulo
$(a - q^{2m+1})(1 - a q^{2m+1})$ in `LaurentPolynomial (RatFunc ℚ)`:
$\sum_{j=0}^{m} q^{2j} \frac{(aq, q/a; q^2)_j}{(q^2; q^2)_j (-q; q^2)_j}
  \equiv q^{m^2} \frac{1 + q^{2m+1}}{1 + q} \pmod{(a - q^{2m+1})(1 - a q^{2m+1})}$. -/
theorem microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_q (m : ℕ) :
    LaurentPolynomial.microscopeModulus ((RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) ∣
      denomFamilyTruncatedLaurent (RatFunc.X : RatFunc ℚ) (-(RatFunc.X : RatFunc ℚ)) m -
        LaurentPolynomial.C
          ((RatFunc.X : RatFunc ℚ) ^ (m ^ 2) *
            ((1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) / (1 + (RatFunc.X : RatFunc ℚ)))) := by
  let q : RatFunc ℚ := RatFunc.X
  have hq0 : q ≠ 0 := ratFunc_X_ne_zero
  have hSimp : (-q)⁻¹ * q ^ 4 = -(q ^ 3) := by
    calc (-q)⁻¹ * q ^ 4 = -((q⁻¹ * q) * q ^ 3) := by rw [inv_neg]; ring
      _ = -(q ^ 3) := by rw [inv_mul_cancel₀ hq0, one_mul]
  refine microscopeModulus_dvd_denomFamily_of_q_sq_reversal m
    (neg_ne_zero.mpr hq0) (ratFunc_qPochhammer_neg_X_ne_zero m) hSimp ?_
  have hBase : -q * q⁻¹ ^ 4 = (-1 : RatFunc ℚ) * (q ^ 3)⁻¹ := by
    calc -q * q⁻¹ ^ 4 = (-1 : RatFunc ℚ) * ((q * q⁻¹) * (q ^ 3)⁻¹) := by rw [inv_pow]; ring_nf
      _ = (-1 : RatFunc ℚ) * (q ^ 3)⁻¹ := by rw [mul_inv_cancel₀ hq0, one_mul]
  have hBm : (-q * q⁻¹ ^ 4) ^ m = (-1 : RatFunc ℚ) ^ m * (q ^ (3 * m))⁻¹ := by
    rw [hBase, mul_pow, inv_pow, ← pow_mul]
  have hnegq3_rel : (1 + q) * TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) m =
      TauCeti.qPochhammer (-q) (q ^ 2) m * (1 + q ^ (2 * m + 1)) := by
    have h1 := TauCeti.qPochhammer_succ_left (-q) (q ^ 2) m
    have h2 := TauCeti.qPochhammer_succ (-q) (q ^ 2) m
    rw [sub_neg_eq_add, show -q * q ^ 2 = -(q ^ 3) by ring] at h1
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ'] at h2
    exact h1.symm.trans h2
  have hSign : (-1 : RatFunc ℚ) ^ m * (-1 : RatFunc ℚ) ^ m * (q ^ (3 * m))⁻¹ =
      (q ^ (3 * m))⁻¹ := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul m), one_mul]
  have hsplit : q ^ (2 * m * (m + 1)) = q ^ (m ^ 2) * q ^ (3 * m) * q ^ (m * (m - 1)) := by
    rw [← pow_add, ← pow_add]; congr 1
    cases m with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  have h1q : 1 + q ≠ 0 := by simpa using ratFunc_one_add_X_pow_ne_zero 1
  have hnegqm := ratFunc_qPochhammer_neg_X_ne_zero m
  calc q ^ (2 * m * (m + 1)) *
        ((-1 : RatFunc ℚ) ^ m * (-q * q⁻¹ ^ 4) ^ m *
          q⁻¹ ^ (m * (m - 1)) * TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) m) /
        TauCeti.qPochhammer (-q) (q ^ 2) m
      = q ^ (2 * m * (m + 1)) *
          (((-1 : RatFunc ℚ) ^ m * (-1 : RatFunc ℚ) ^ m * (q ^ (3 * m))⁻¹) *
            q⁻¹ ^ (m * (m - 1)) * TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) m) /
          TauCeti.qPochhammer (-q) (q ^ 2) m := by rw [hBm]; ring
    _ = q ^ (m ^ 2) * (q ^ (3 * m) * (q ^ (3 * m))⁻¹) *
          (q ^ (m * (m - 1)) * (q ^ (m * (m - 1)))⁻¹) *
          (((1 + q) * TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) m) /
            (TauCeti.qPochhammer (-q) (q ^ 2) m * (1 + q))) := by
        rw [hSign, inv_pow, hsplit]; field_simp [h1q, hnegqm]
    _ = q ^ (m ^ 2) * ((1 + q ^ (2 * m + 1)) / (1 + q)) := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_inv_cancel₀ (pow_ne_zero _ hq0), hnegq3_rel,
          mul_div_mul_left _ _ hnegqm, mul_one, mul_one]

/-- Cyclotomic congruence at $a = 1$ and $b = -q$ in `RatFunc ℚ`:
$\sum_{j=0}^{m} q^{2j} \frac{(q; q^2)_j^2}{(q^2; q^2)_j (-q; q^2)_j}
  \equiv q^{m^2} \frac{1 + q^{2m+1}}{1 + q} \pmod{\Phi_{2m+1}(q)^2}$. -/
theorem modEqInt_cyclotomic_sq_denomFamily_neg_q (m : ℕ) :
    RatFunc.ModEqInt (Polynomial.cyclotomic (2 * m + 1) ℤ ^ 2)
      (denomFamilyTruncated (RatFunc.X : RatFunc ℚ) 1 (-(RatFunc.X : RatFunc ℚ)) m)
      ((RatFunc.X : RatFunc ℚ) ^ (m ^ 2) *
        ((1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) / (1 + (RatFunc.X : RatFunc ℚ)))) := by
  let altGeomPoly : Polynomial ℤ :=
    ∑ i ∈ Finset.range (2 * m + 1), (-1 : Polynomial ℤ) ^ i * Polynomial.X ^ i
  have hAltGeomRat : Polynomial.toRatFuncInt (Polynomial.X ^ (m ^ 2) * altGeomPoly) =
      (RatFunc.X : RatFunc ℚ) ^ (m ^ 2) *
        ((1 + (RatFunc.X : RatFunc ℚ) ^ (2 * m + 1)) / (1 + (RatFunc.X : RatFunc ℚ))) := by
    have h1q : 1 + (RatFunc.X : RatFunc ℚ) ≠ 0 := by simpa using ratFunc_one_add_X_pow_ne_zero 1
    have hPolyId : altGeomPoly * (1 + Polynomial.X) = 1 + Polynomial.X ^ (2 * m + 1) := by
      dsimp only [altGeomPoly]
      have hgs := geom_sum_mul (-Polynomial.X : Polynomial ℤ) (2 * m + 1)
      have hsum : (∑ i ∈ Finset.range (2 * m + 1), (-Polynomial.X : Polynomial ℤ) ^ i) =
          ∑ i ∈ Finset.range (2 * m + 1), (-1 : Polynomial ℤ) ^ i * Polynomial.X ^ i :=
        Finset.sum_congr rfl fun i _hi ↦ neg_pow Polynomial.X i
      have hodd : (-Polynomial.X : Polynomial ℤ) ^ (2 * m + 1) = -Polynomial.X ^ (2 * m + 1) :=
        Odd.neg_pow ⟨m, rfl⟩ Polynomial.X
      rw [hsum, hodd] at hgs
      linear_combination -hgs
    have hRat := congrArg Polynomial.toRatFuncInt hPolyId
    simp only [map_mul, map_add, map_one, map_pow, Polynomial.toRatFuncInt_X] at hRat
    rw [map_mul, map_pow, Polynomial.toRatFuncInt_X, ← mul_div_assoc, eq_div_iff h1q,
      mul_assoc, hRat]
  refine modEqInt_cyclotomic_sq_of_denomFamily_poly m
    (B := -Polynomial.X) (RPoly := Polynomial.X ^ (m ^ 2) * altGeomPoly)
    (by simp) (Polynomial.isRelPrime_cyclotomic_qPochhammer_neg_X ⟨m, rfl⟩ m)
    (by simpa [Polynomial.toRatFuncInt_X] using ratFunc_qPochhammer_neg_X_ne_zero m)
    ?_ (by simp [Polynomial.toRatFuncInt_X]) hAltGeomRat.symm
  simpa [Polynomial.toRatFuncInt_X, hAltGeomRat] using
    microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_q m

end AuxSpecializations

end Papers.arxiv_2609_05961
