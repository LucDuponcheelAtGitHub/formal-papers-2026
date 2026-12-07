module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Bachraoui, "A $q$-microscope for mock-theta denominator patterns", arXiv:2609.05961
(v1), https://arxiv.org/abs/2609.05961v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2609_05961.TwoColorSubfamily

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime $q \to 1$ $p$-Adic Supercongruences and $\nu$-Denominator Renormalizations

Formalization of Corollaries 7, 8, and 9 and Remark 2 in Section 2 of
Mohamed El Bachraoui, *"A $q$-microscope for mock-theta denominator patterns"*
(`arXiv:2609.05961v1`):

1. **Corollary 7 (`padic_twoColorSubfamily_k_one`, `padic_twoColorSubfamily_zero`,
   `padic_twoColorSubfamily`)**: specializes the $a = 1$ cyclotomic supercongruence for
   $\mathcal{F}_{m,k}(q, 1)$ at $n = p$ (an odd prime) and $m = (p - 1) / 2$, proving
   $$\sum_{r=0}^{m} \frac{\binom{2r}{r}^2}{16^r \binom{k + r - 1}{r}}
   \equiv \begin{cases} (-1)^m & (k = 1), \\ 0 & (k \ge 2 \text{ and } p \ge 2k - 1) \end{cases}
   \pmod{p^2}.$$
2. **Corollary 8 (`padic_denomFamily_q`)**: specializes the $b = q$ auxiliary congruence at $n = p$
   to obtain $\sum_{r=0}^{(p-1)/2} \binom{2r}{r} / 4^r \equiv (-1)^{(p-1)/2} p \pmod{p^2}$.
3. **Remark 2 (`nuTerm_renormalize_twoColor_one`, `nuTerm_renormalize_denomFamily_q`)**: records
   the termwise algebraic normalizations transforming the $j$-th summand of $N_m(q, a)$ into the
   $j$-th summand of $\mathcal{F}_{m,1}(q, a)$ and $\mathcal{T}_m(q, a; q)$.
4. **Corollary 9 (`padic_omegaShifted`)**: specializes the shifted $\omega$-denominator $b = q^3$
   congruence at $n = p$ to obtain $p \sum_{r=0}^{(p-1)/2} \frac{\binom{2r}{r}}{4^r (2r + 1)}
   \equiv (-1)^{(p-1)/2} \pmod{p^2}$.

## Main declarations

* `Papers.arxiv_2609_05961.padic_twoColorSubfamily_k_one`
* `Papers.arxiv_2609_05961.padic_twoColorSubfamily_zero`
* `Papers.arxiv_2609_05961.padic_twoColorSubfamily`
* `Papers.arxiv_2609_05961.padic_denomFamily_q`
* `Papers.arxiv_2609_05961.nuTerm_renormalize_twoColor_one`
* `Papers.arxiv_2609_05961.nuTerm_renormalize_denomFamily_q`
* `Papers.arxiv_2609_05961.padic_omegaShifted`

## Source correspondence

* `q_supercongruences_2color_mock_v3.tex`, `\label{eq:padic}`: `padic_twoColorSubfamily_k_one`,
  `padic_twoColorSubfamily_zero`, `padic_twoColorSubfamily`.
* `q_supercongruences_2color_mock_v3.tex`, `\label{eq:padic-q}`: `padic_denomFamily_q`.
* `q_supercongruences_2color_mock_v3.tex`,
  `\label{rem:nu-renormalized}`: `nuTerm_renormalize_twoColor_one`,
  `nuTerm_renormalize_denomFamily_q`.
* `q_supercongruences_2color_mock_v3.tex`, `\label{eq:padic-q3}`: `padic_omegaShifted`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_05961

section PadicDescents

private lemma qIntPoly_prod_eval_one_rat (s : Finset ℕ) (f : ℕ → ℕ) :
    ((Polynomial.eval (1 : ℤ) (∏ i ∈ s, qIntPoly (f i)) : ℤ) : ℚ) =
      ∏ i ∈ s, ((f i : ℕ) : ℚ) := by
  rw [Polynomial.eval_prod, Int.cast_prod]
  exact prod_qIntPoly_eval_one_rat s f

private lemma eval_one_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    (∑ i ∈ s, f i).eval 1 = ∑ i ∈ s, (f i).eval 1 :=
  map_sum (Polynomial.evalRingHom (1 : ℤ)) f s

private lemma eval_one_rat_sum_div_range_eq {m : ℕ} {D : Polynomial ℤ}
    {numTerm : ℕ → Polynomial ℤ} {targetTerm : ℕ → ℚ}
    (hD0 : (↑(D.eval 1) : ℚ) ≠ 0)
    (hCon : ∀ r ∈ Finset.range (m + 1),
      ((↑((numTerm r).eval 1) : ℚ) = targetTerm r * (↑(D.eval 1) : ℚ))) :
    ((↑((∑ r ∈ Finset.range (m + 1), numTerm r).eval 1) : ℚ) / (↑(D.eval 1) : ℚ)) =
      ∑ r ∈ Finset.range (m + 1), targetTerm r := by
  refine (div_eq_iff hD0).mpr ?_
  rw [eval_one_finset_sum, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl hCon

/-- **Corollary 7, $k = 1$ case**: for every odd prime
$p$ and $m = (p - 1) / 2$,
$$\sum_{r=0}^{m} \frac{\binom{2r}{r}^2}{16^r} \equiv (-1)^m \pmod{p^2}$$
in $\mathbb{Q}$. -/
theorem padic_twoColorSubfamily_k_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Rat.QModEq (p ^ 2)
      (∑ r ∈ Finset.range ((p - 1) / 2 + 1),
        ((Nat.choose (2 * r) r : ℚ) ^ 2) / ((16 : ℚ) ^ r))
      ((-1 : ℚ) ^ ((p - 1) / 2)) := by
  have hOdd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hOdd
  set m := (p - 1) / 2
  have hp_eq : 2 * m + 1 = p := by omega
  have hCong := modEqInt_cyclotomic_sq_twoColorSubfamily (m := m) (k := 1) le_rfl (by omega)
  rw [hp_eq] at hCong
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
  rw [hRhsEval] at hCong
  let D₁ : Polynomial ℤ := (∏ i ∈ Finset.range m, qIntPoly (2 * i + 2)) ^ 2
  let N₁ : Polynomial ℤ :=
    ∑ r ∈ Finset.range (m + 1),
      (Polynomial.X : Polynomial ℤ) ^ (2 * r) *
        (∏ i ∈ Finset.range r, qIntPoly (2 * i + 1)) ^ 2 *
        (∏ i ∈ Finset.Ico r m, qIntPoly (2 * i + 2)) ^ 2
  let N₂ : Polynomial ℤ := (-1 : Polynomial ℤ) ^ m * Polynomial.X ^ (m * (m + 1))
  have hD₁_cop : (D₁.eval 1).natAbs.Coprime p := by
    dsimp only [D₁]
    rw [Polynomial.eval_pow, Int.natAbs_pow]
    exact (coprime_prod_qIntPoly_even hp le_rfl).pow_left 2
  have hD₁0 : D₁ ≠ 0 := fun h0 ↦ hp.ne_one (by simpa [h0] using hD₁_cop)
  have hLhsEq : twoColorSubfamilyOne (RatFunc.X : RatFunc ℚ) m 1 =
      Polynomial.toRatFuncInt N₁ / Polynomial.toRatFuncInt D₁ := by
    rw [twoColorSubfamilyOne_def, eq_div_iff (Polynomial.toRatFuncInt_ne_zero hD₁0)]
    dsimp only [N₁, D₁]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hD₁split : Polynomial.toRatFuncInt
        ((∏ i ∈ Finset.range m, qIntPoly (2 * i + 2)) ^ 2) =
        Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) ^ 2 *
          Polynomial.toRatFuncInt (∏ i ∈ Finset.Ico r m, qIntPoly (2 * i + 2)) ^ 2 := by
      rw [map_pow, ← mul_pow, ← map_mul, Finset.prod_range_mul_prod_Ico _ hrm]
    have hTerm := qPochhammer_odd_div_even_eq_qIntPoly r
    have hDen0 : Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) ≠ 0 :=
      Polynomial.toRatFuncInt_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qIntPoly_ne_zero (by omega))
    have hTermSq : (RatFunc.X : RatFunc ℚ) ^ (2 * r) *
        TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) r ^ 2 /
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) r *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * 1))
              ((RatFunc.X : RatFunc ℚ) ^ 2) r) =
        (RatFunc.X : RatFunc ℚ) ^ (2 * r) *
          (Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 1)) ^ 2 /
            Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) ^ 2) := by
      rw [mul_one, ← sq, mul_div_assoc, ← div_pow, hTerm, div_pow]
    rw [hTermSq, hD₁split]
    simp only [map_mul, map_pow, Polynomial.toRatFuncInt_X]
    field_simp [hDen0]
  have hRhsEq : (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m * (m + 1)) =
      Polynomial.toRatFuncInt N₂ / Polynomial.toRatFuncInt (1 : Polynomial ℤ) := by
    dsimp only [N₂]; simp [Polynomial.toRatFuncInt_X]
  have hPadic := RatFunc.qModEq_prime_sq_of_modEqInt_cyclotomic_sq_eq_div hp hCong
    hLhsEq hRhsEq hD₁_cop (by simp)
  have hD₁ev : (↑(D₁.eval 1) : ℚ) = (∏ i ∈ Finset.range m, ((2 * i + 2 : ℕ) : ℚ)) ^ 2 := by
    dsimp only [D₁]; rw [Polynomial.eval_pow, Int.cast_pow, qIntPoly_prod_eval_one_rat]
  have hD₁ev0 : (↑(D₁.eval 1) : ℚ) ≠ 0 := by
    rw [hD₁ev]; exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity)
  have hEvalLhs : ((↑(N₁.eval 1) : ℚ) / (↑(D₁.eval 1) : ℚ)) =
      ∑ r ∈ Finset.range (m + 1), ((Nat.choose (2 * r) r : ℚ) ^ 2) / ((16 : ℚ) ^ r) := by
    dsimp only [N₁]
    refine eval_one_rat_sum_div_range_eq hD₁ev0 fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hD₁evSplit : (↑(D₁.eval 1) : ℚ) =
        (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) ^ 2 *
          (∏ i ∈ Finset.Ico r m, ((2 * i + 2 : ℕ) : ℚ)) ^ 2 := by
      rw [hD₁ev, ← mul_pow, Finset.prod_range_mul_prod_Ico _ hrm]
    have hDen0 : (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity)
    have h16 : (16 : ℚ) ^ r = ((4 : ℚ) ^ r) ^ 2 := by
      rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_pow, qIntPoly_prod_eval_one_rat, qIntPoly_prod_eval_one_rat,
      hD₁evSplit, h16, ← div_pow, ← prod_odd_nat_div_even_nat r, div_pow]
    field_simp [hDen0]
  have hEvalRhs : ((↑(N₂.eval 1) : ℚ) / (↑((1 : Polynomial ℤ).eval 1) : ℚ)) =
      (-1 : ℚ) ^ m := by
    dsimp only [N₂]; simp
  rw [hEvalLhs, hEvalRhs] at hPadic
  exact hPadic

/-- **Corollary 7, `k ≥ 2` and `p ≥ 2k - 1` zero case**: for every odd prime $p$, $m = (p - 1) /
2$, and integer $k \ge 2$ with
$p \ge 2k - 1$,
$$\sum_{r=0}^{m} \frac{\binom{2r}{r}^2}{16^r \binom{k + r - 1}{r}} \equiv 0 \pmod{p^2}$$
in $\mathbb{Q}$. -/
theorem padic_twoColorSubfamily_zero {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk2 : 2 ≤ k) (hpk : 2 * k - 1 ≤ p) :
    Rat.QModEq (p ^ 2)
      (∑ r ∈ Finset.range ((p - 1) / 2 + 1),
        ((Nat.choose (2 * r) r : ℚ) ^ 2) /
          ((16 : ℚ) ^ r * (Nat.choose (k + r - 1) r : ℚ)))
      0 := by
  have hOdd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hOdd
  set m := (p - 1) / 2
  have hp_eq : 2 * m + 1 = p := by omega
  have hkm : k ≤ m + 1 := by omega
  have hCong := modEqInt_cyclotomic_sq_twoColorSubfamily_zero (m := m) hk2 (by omega)
  rw [hp_eq] at hCong
  let D₁ : Polynomial ℤ :=
    (∏ i ∈ Finset.range m, qIntPoly (2 * i + 2)) *
      (∏ i ∈ Finset.range m, qIntPoly (2 * (k + i)))
  let N₁ : Polynomial ℤ :=
    ∑ r ∈ Finset.range (m + 1),
      (Polynomial.X : Polynomial ℤ) ^ (2 * r) *
        (∏ i ∈ Finset.range r, qIntPoly (2 * i + 1)) ^ 2 *
        ((∏ i ∈ Finset.Ico r m, qIntPoly (2 * i + 2)) *
          (∏ i ∈ Finset.Ico r m, qIntPoly (2 * (k + i))))
  have hD₁_cop : (D₁.eval 1).natAbs.Coprime p := by
    dsimp only [D₁]
    rw [Polynomial.eval_mul, Int.natAbs_mul]
    exact (coprime_prod_qIntPoly_even hp le_rfl).mul_left
      (coprime_prod_qIntPoly_even_shift hp (by omega) hkm le_rfl)
  have hD₁0 : D₁ ≠ 0 := fun h0 ↦ hp.ne_one (by simpa [h0] using hD₁_cop)
  have hLhsEq : twoColorSubfamilyOne (RatFunc.X : RatFunc ℚ) m k =
      Polynomial.toRatFuncInt N₁ / Polynomial.toRatFuncInt D₁ := by
    rw [twoColorSubfamilyOne_def, eq_div_iff (Polynomial.toRatFuncInt_ne_zero hD₁0)]
    dsimp only [N₁, D₁]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hD₁split : Polynomial.toRatFuncInt D₁ =
        Polynomial.toRatFuncInt
            ((∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) *
              (∏ i ∈ Finset.range r, qIntPoly (2 * (k + i)))) *
          Polynomial.toRatFuncInt
            ((∏ i ∈ Finset.Ico r m, qIntPoly (2 * i + 2)) *
              (∏ i ∈ Finset.Ico r m, qIntPoly (2 * (k + i)))) := by
      dsimp only [D₁]
      rw [← map_mul, ← Finset.prod_range_mul_prod_Ico _ hrm,
        ← Finset.prod_range_mul_prod_Ico _ hrm]
      congr 1; ring
    have hTerm := qPochhammer_odd_sq_div_even_shift_eq_qIntPoly k r
    have hDen0 : Polynomial.toRatFuncInt
        ((∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) *
          (∏ i ∈ Finset.range r, qIntPoly (2 * (k + i)))) ≠ 0 :=
      Polynomial.toRatFuncInt_ne_zero (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qIntPoly_ne_zero (by omega))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qIntPoly_ne_zero (by omega)))
    have hTermMul : (RatFunc.X : RatFunc ℚ) ^ (2 * r) *
        TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) r ^ 2 /
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) r *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 * k))
              ((RatFunc.X : RatFunc ℚ) ^ 2) r) =
        (RatFunc.X : RatFunc ℚ) ^ (2 * r) *
          (Polynomial.toRatFuncInt ((∏ i ∈ Finset.range r, qIntPoly (2 * i + 1)) ^ 2) /
            Polynomial.toRatFuncInt
              ((∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) *
                (∏ i ∈ Finset.range r, qIntPoly (2 * (k + i))))) := by
      rw [mul_div_assoc, hTerm]
    rw [hTermMul, hD₁split]
    simp only [map_mul, map_pow, Polynomial.toRatFuncInt_X]
    have hDen1 : Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) ≠ 0 :=
      Polynomial.toRatFuncInt_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qIntPoly_ne_zero (by omega))
    have hDen2 : Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * (k + i))) ≠ 0 :=
      Polynomial.toRatFuncInt_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qIntPoly_ne_zero (by omega))
    field_simp [hDen1, hDen2]
  have hZeroDiv : (0 : RatFunc ℚ) =
      Polynomial.toRatFuncInt (0 : Polynomial ℤ) / Polynomial.toRatFuncInt (1 : Polynomial ℤ) := by
    simp
  have hPadic := RatFunc.qModEq_prime_sq_of_modEqInt_cyclotomic_sq_eq_div hp hCong
    hLhsEq hZeroDiv hD₁_cop (by simp)
  have hD₁ev : (↑(D₁.eval 1) : ℚ) =
      (∏ i ∈ Finset.range m, ((2 * i + 2 : ℕ) : ℚ)) *
        (∏ i ∈ Finset.range m, ((2 * (k + i) : ℕ) : ℚ)) := by
    dsimp only [D₁]
    rw [Polynomial.eval_mul, Int.cast_mul, qIntPoly_prod_eval_one_rat, qIntPoly_prod_eval_one_rat]
  have hD₁ev0 : (↑(D₁.eval 1) : ℚ) ≠ 0 := by
    rw [hD₁ev]; exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity)
  have hEvalLhs : ((↑(N₁.eval 1) : ℚ) / (↑(D₁.eval 1) : ℚ)) =
      ∑ r ∈ Finset.range (m + 1),
        ((Nat.choose (2 * r) r : ℚ) ^ 2) /
          ((16 : ℚ) ^ r * (Nat.choose (k + r - 1) r : ℚ)) := by
    dsimp only [N₁]
    refine eval_one_rat_sum_div_range_eq hD₁ev0 fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hD₁evSplit : (↑(D₁.eval 1) : ℚ) =
        ((∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) ^ 2 *
          ((∏ i ∈ Finset.range r, ((2 * (k + i) : ℕ) : ℚ)) /
            (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)))) *
          ((∏ i ∈ Finset.Ico r m, ((2 * i + 2 : ℕ) : ℚ)) *
            (∏ i ∈ Finset.Ico r m, ((2 * (k + i) : ℕ) : ℚ))) := by
      have hEven0 : (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
      rw [hD₁ev, ← Finset.prod_range_mul_prod_Ico _ hrm, ← Finset.prod_range_mul_prod_Ico _ hrm]
      field_simp [hEven0]
    have hTerm1 := prod_odd_nat_div_even_nat r
    have hTerm2 := prod_even_nat_div_even_shift_nat (by omega : 1 ≤ k) r
    have hDen0 : (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity)
    have hEven0 : (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    have hChoose0 : (Nat.choose (k + r - 1) r : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : r ≤ k + r - 1)).ne'
    have h16 : (16 : ℚ) ^ r = ((4 : ℚ) ^ r) ^ 2 := by
      rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      Int.cast_mul, Int.cast_pow]
    rw [qIntPoly_prod_eval_one_rat, qIntPoly_prod_eval_one_rat,
      qIntPoly_prod_eval_one_rat, hD₁evSplit, h16]
    have hOddProd : (∏ i ∈ Finset.range r, ((2 * i + 1 : ℕ) : ℚ)) =
        (Nat.choose (2 * r) r : ℚ) / (4 : ℚ) ^ r *
          (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) := by
      exact (div_eq_iff hEven0).mp hTerm1
    have hInvShift : (∏ x ∈ Finset.range r, ((2 * (k + x) : ℕ) : ℚ)) /
        (∏ x ∈ Finset.range r, ((2 * x + 2 : ℕ) : ℚ)) =
        (Nat.choose (k + r - 1) r : ℚ) := by
      have hInv := congrArg Inv.inv hTerm2
      rw [inv_div, inv_inv] at hInv
      exact hInv
    rw [hOddProd, hInvShift]
    field_simp [hDen0, hEven0, hChoose0]
  rw [hEvalLhs] at hPadic
  simpa using hPadic

/-- **Corollary 7 (combined statement)**:
for every odd prime $p$, $m = (p - 1) / 2$, and integer $k \ge 1$ with $k = 1$ or $p \ge 2k - 1$,
$$\sum_{r=0}^{m} \frac{\binom{2r}{r}^2}{16^r \binom{k + r - 1}{r}}
\equiv \begin{cases} (-1)^m & (k = 1), \\ 0 & (k \ge 2), \end{cases} \pmod{p^2}.$$ -/
theorem padic_twoColorSubfamily {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk1 : 1 ≤ k) (hpk : k = 1 ∨ 2 * k - 1 ≤ p) :
    Rat.QModEq (p ^ 2)
      (∑ r ∈ Finset.range ((p - 1) / 2 + 1),
        ((Nat.choose (2 * r) r : ℚ) ^ 2) /
          ((16 : ℚ) ^ r * (Nat.choose (k + r - 1) r : ℚ)))
      (if k = 1 then (-1 : ℚ) ^ ((p - 1) / 2) else 0) := by
  rcases hpk with rfl | hpk
  · simpa using padic_twoColorSubfamily_k_one hp hp2
  · by_cases hk : k = 1
    · subst hk; simpa using padic_twoColorSubfamily_k_one hp hp2
    · simp only [hk, ↓reduceIte]
      exact padic_twoColorSubfamily_zero hp hp2 (by omega) hpk

/-- **Corollary 8**: for every odd prime $p$,
$$\sum_{r=0}^{(p - 1) / 2} \frac{\binom{2r}{r}}{4^r}
\equiv (-1)^{(p - 1) / 2} p \pmod{p^2}$$
in $\mathbb{Q}$. -/
theorem padic_denomFamily_q {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Rat.QModEq (p ^ 2)
      (∑ r ∈ Finset.range ((p - 1) / 2 + 1),
        (Nat.choose (2 * r) r : ℚ) / (4 : ℚ) ^ r)
      ((-1 : ℚ) ^ ((p - 1) / 2) * (p : ℚ)) := by
  have hOdd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hOdd
  set m := (p - 1) / 2
  have hp_eq : 2 * m + 1 = p := by omega
  have hCong := modEqInt_cyclotomic_sq_denomFamily_q m
  rw [hp_eq] at hCong
  let D₁ : Polynomial ℤ := ∏ i ∈ Finset.range m, qIntPoly (2 * i + 2)
  let N₁ : Polynomial ℤ :=
    ∑ r ∈ Finset.range (m + 1),
      (Polynomial.X : Polynomial ℤ) ^ (2 * r) *
        (∏ i ∈ Finset.range r, qIntPoly (2 * i + 1)) *
        (∏ i ∈ Finset.Ico r m, qIntPoly (2 * i + 2))
  let N₂ : Polynomial ℤ := (-1 : Polynomial ℤ) ^ m * Polynomial.X ^ (m ^ 2) * qIntPoly p
  have hD₁_cop : (D₁.eval 1).natAbs.Coprime p := coprime_prod_qIntPoly_even hp le_rfl
  have hD₁0 : D₁ ≠ 0 := fun h0 ↦ hp.ne_one (by simpa [h0] using hD₁_cop)
  have hLhsEq :
      (∑ j ∈ Finset.range (m + 1),
        (RatFunc.X : RatFunc ℚ) ^ (2 * j) *
          TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j /
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j) =
      Polynomial.toRatFuncInt N₁ / Polynomial.toRatFuncInt D₁ := by
    rw [eq_div_iff (Polynomial.toRatFuncInt_ne_zero hD₁0)]
    dsimp only [N₁, D₁]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hD₁split : Polynomial.toRatFuncInt (∏ i ∈ Finset.range m, qIntPoly (2 * i + 2)) =
        Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) *
          Polynomial.toRatFuncInt (∏ i ∈ Finset.Ico r m, qIntPoly (2 * i + 2)) := by
      rw [← map_mul, Finset.prod_range_mul_prod_Ico _ hrm]
    have hTerm := qPochhammer_odd_div_even_eq_qIntPoly r
    have hDen0 : Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) ≠ 0 :=
      Polynomial.toRatFuncInt_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qIntPoly_ne_zero (by omega))
    rw [mul_div_assoc, hTerm, hD₁split, map_mul, map_mul, map_pow, Polynomial.toRatFuncInt_X]
    field_simp [hDen0]
  have hRhsEq : (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m ^ 2) *
      ((1 - (RatFunc.X : RatFunc ℚ) ^ p) / (1 - (RatFunc.X : RatFunc ℚ))) =
      Polynomial.toRatFuncInt N₂ / Polynomial.toRatFuncInt (1 : Polynomial ℤ) := by
    dsimp only [N₂]
    have hQ : (1 - (RatFunc.X : RatFunc ℚ) ^ p) / (1 - (RatFunc.X : RatFunc ℚ)) =
        Polynomial.toRatFuncInt (qIntPoly p) := by
      exact (div_eq_iff ratFunc_one_sub_X_ne_zero).mpr
        (toRatFuncInt_qIntPoly_mul_one_sub p).symm
    rw [hQ, map_one, div_one, map_mul, map_mul, map_pow, map_neg, map_one, map_pow,
      Polynomial.toRatFuncInt_X]
  have hPadic := RatFunc.qModEq_prime_sq_of_modEqInt_cyclotomic_sq_eq_div hp hCong
    hLhsEq hRhsEq hD₁_cop (by simp)
  have hD₁ev : (↑(D₁.eval 1) : ℚ) = ∏ i ∈ Finset.range m, ((2 * i + 2 : ℕ) : ℚ) := by
    dsimp only [D₁]; exact qIntPoly_prod_eval_one_rat _ _
  have hD₁ev0 : (↑(D₁.eval 1) : ℚ) ≠ 0 := by
    rw [hD₁ev]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hEvalLhs : ((↑(N₁.eval 1) : ℚ) / (↑(D₁.eval 1) : ℚ)) =
      ∑ r ∈ Finset.range (m + 1), (Nat.choose (2 * r) r : ℚ) / (4 : ℚ) ^ r := by
    dsimp only [N₁]
    refine eval_one_rat_sum_div_range_eq hD₁ev0 fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hD₁evSplit : (↑(D₁.eval 1) : ℚ) =
        (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) *
          (∏ i ∈ Finset.Ico r m, ((2 * i + 2 : ℕ) : ℚ)) := by
      rw [hD₁ev, Finset.prod_range_mul_prod_Ico _ hrm]
    have hDen0 : (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      Int.cast_mul]
    rw [qIntPoly_prod_eval_one_rat, qIntPoly_prod_eval_one_rat,
      hD₁evSplit, ← prod_odd_nat_div_even_nat r]
    field_simp [hDen0]
  have hEvalRhs : ((↑(N₂.eval 1) : ℚ) / (↑((1 : Polynomial ℤ).eval 1) : ℚ)) =
      (-1 : ℚ) ^ m * (p : ℚ) := by
    dsimp only [N₂]; simp [qIntPoly_eval_one]
  rw [hEvalLhs, hEvalRhs] at hPadic
  exact hPadic

/-- **Remark 2, first renormalization**: multiplying the `j`-th
summand of $N_m(q, a)$ by $q^{-1} (-q; q^2)_{j+1} / (q^2; q^2)_j^2$ yields the `j`-th summand of
$\mathcal{F}_{m,1}(q, a)$ over any field `K` with `q ≠ 0` and `(-q; q^2)_{j+1} ≠ 0`. -/
theorem nuTerm_renormalize_twoColor_one {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (a : K)
    (j : ℕ) (hNuDen : TauCeti.qPochhammer (-q) (q ^ 2) (j + 1) ≠ 0) :
    (q⁻¹ * (TauCeti.qPochhammer (-q) (q ^ 2) (j + 1) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) j ^ 2)) *
      nuTruncatedTerm q a j =
    denomFamilyTerm q a (q ^ 2) j := by
  rw [nuTruncatedTerm_def, denomFamilyTerm_def, sq, pow_succ q (2 * j)]
  field_simp [hq, hNuDen]

/-- **Remark 2, second renormalization**: multiplying the `j`-th
summand of $N_m(q, a)$ by $q^{-1} (-q; q^2)_{j+1} / ((q^2; q^2)_j (q; q^2)_j)$ yields the `j`-th
summand of $\mathcal{T}_m(q, a; q)$ over any field `K` with `q ≠ 0` and `(-q; q^2)_{j+1} ≠ 0`. -/
theorem nuTerm_renormalize_denomFamily_q {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (a : K)
    (j : ℕ) (hNuDen : TauCeti.qPochhammer (-q) (q ^ 2) (j + 1) ≠ 0) :
    (q⁻¹ * (TauCeti.qPochhammer (-q) (q ^ 2) (j + 1) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer q (q ^ 2) j))) *
      nuTruncatedTerm q a j =
    denomFamilyTerm q a q j := by
  rw [nuTruncatedTerm_def, denomFamilyTerm_def, pow_succ q (2 * j)]
  field_simp [hq, hNuDen]

/-- **Corollary 9**: for every odd prime $p$,
$$p \sum_{r=0}^{(p - 1) / 2} \frac{\binom{2r}{r}}{4^r (2r + 1)}
\equiv (-1)^{(p - 1) / 2} \pmod{p^2}$$
in $\mathbb{Q}$. -/
theorem padic_omegaShifted {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Rat.QModEq (p ^ 2)
      ((p : ℚ) * ∑ r ∈ Finset.range ((p - 1) / 2 + 1),
        (Nat.choose (2 * r) r : ℚ) / ((4 : ℚ) ^ r * ((2 * r + 1 : ℕ) : ℚ)))
      ((-1 : ℚ) ^ ((p - 1) / 2)) := by
  have hOdd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hOdd
  set m := (p - 1) / 2
  have hp_eq : 2 * m + 1 = p := by omega
  have hCong := modEqInt_cyclotomic_sq_omegaShifted m
  rw [hp_eq] at hCong
  let D₁ : Polynomial ℤ :=
    (∏ i ∈ Finset.range m, qIntPoly (2 * i + 2)) *
      (∏ r ∈ Finset.range m, qIntPoly (2 * r + 1))
  let N₁₀ : Polynomial ℤ :=
    ∑ r ∈ Finset.range m,
      (Polynomial.X : Polynomial ℤ) ^ (2 * r) * qIntPoly p *
        (∏ i ∈ Finset.range r, qIntPoly (2 * i + 1)) *
        (∏ i ∈ Finset.Ico r m, qIntPoly (2 * i + 2)) *
        (∏ s ∈ (Finset.range m).erase r, qIntPoly (2 * s + 1))
  let N₁₁ : Polynomial ℤ :=
    (Polynomial.X : Polynomial ℤ) ^ (2 * m) *
      (∏ i ∈ Finset.range m, qIntPoly (2 * i + 1)) *
      (∏ s ∈ Finset.range m, qIntPoly (2 * s + 1))
  let N₁ : Polynomial ℤ := N₁₀ + N₁₁
  let N₂ : Polynomial ℤ := (-1 : Polynomial ℤ) ^ m * Polynomial.X ^ (m ^ 2 + 2 * m)
  have hCopOddProd : ((∏ r ∈ Finset.range m, qIntPoly (2 * r + 1)).eval 1).natAbs.Coprime p := by
    rw [Polynomial.eval_prod, Int.natAbs_prod]
    refine Nat.Coprime.prod_left fun r hr ↦ ?_
    have hrm : r < m := Finset.mem_range.mp hr
    rw [qIntPoly_eval_one, Int.natAbs_natCast]
    refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hD₁_cop : (D₁.eval 1).natAbs.Coprime p := by
    dsimp only [D₁]
    rw [Polynomial.eval_mul, Int.natAbs_mul]
    exact (coprime_prod_qIntPoly_even hp le_rfl).mul_left hCopOddProd
  have hD₁0 : D₁ ≠ 0 := fun h0 ↦ hp.ne_one (by simpa [h0] using hD₁_cop)
  have hLhsEq :
      ((1 - (RatFunc.X : RatFunc ℚ) ^ p) *
        ∑ j ∈ Finset.range (m + 1),
          (RatFunc.X : RatFunc ℚ) ^ (2 * j) *
            TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) j ^ 2 /
            (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) j *
              TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) (j + 1))) =
      Polynomial.toRatFuncInt N₁ / Polynomial.toRatFuncInt D₁ := by
    rw [eq_div_iff (Polynomial.toRatFuncInt_ne_zero hD₁0), Finset.sum_range_succ, mul_add,
      add_mul]
    dsimp only [N₁]
    rw [map_add]
    refine congr_arg₂ (· + ·) ?_ ?_
    · dsimp only [N₁₀]
      rw [Finset.mul_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r < m := Finset.mem_range.mp hr
      have hStep := TauCeti.qPochhammer_succ (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) r
      have hqodd_r1 := ratFunc_qPochhammer_X_ne_zero (r + 1)
      have hqodd_r := ratFunc_qPochhammer_X_ne_zero r
      have hfac : 1 - (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ r ≠ 0 :=
        right_ne_zero_of_mul (hStep ▸ hqodd_r1)
      have hFacRat : (1 - (RatFunc.X : RatFunc ℚ) ^ p) /
          (1 - (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ r) =
          Polynomial.toRatFuncInt (qIntPoly p) /
            Polynomial.toRatFuncInt (qIntPoly (2 * r + 1)) := by
        rw [← toRatFuncInt_qIntPoly_mul_one_sub p, ← pow_mul, ← pow_succ',
          ← toRatFuncInt_qIntPoly_mul_one_sub (2 * r + 1)]
        exact mul_div_mul_right _ _ ratFunc_one_sub_X_ne_zero
      have hTerm := qPochhammer_odd_div_even_eq_qIntPoly r
      have hD₁split : Polynomial.toRatFuncInt D₁ =
          (Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) *
            Polynomial.toRatFuncInt (qIntPoly (2 * r + 1))) *
          (Polynomial.toRatFuncInt (∏ i ∈ Finset.Ico r m, qIntPoly (2 * i + 2)) *
            Polynomial.toRatFuncInt
              (∏ s ∈ (Finset.range m).erase r, qIntPoly (2 * s + 1))) := by
        dsimp only [D₁]
        rw [map_mul, ← Finset.prod_range_mul_prod_Ico _ (Nat.le_of_lt hrm),
          ← Finset.mul_prod_erase (Finset.range m) _ hr, map_mul, map_mul]
        ring
      have hDen1 : Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 2)) ≠ 0 :=
        Polynomial.toRatFuncInt_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qIntPoly_ne_zero (by omega))
      have hDen2 : Polynomial.toRatFuncInt (qIntPoly (2 * r + 1)) ≠ 0 :=
        toRatFuncInt_qIntPoly_ne_zero (by omega)
      have hTermRw : (1 - (RatFunc.X : RatFunc ℚ) ^ p) *
          ((RatFunc.X : RatFunc ℚ) ^ (2 * r) *
            TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) r ^ 2 /
            (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) r *
              TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
                ((RatFunc.X : RatFunc ℚ) ^ 2) (r + 1))) =
          (RatFunc.X : RatFunc ℚ) ^ (2 * r) *
            (Polynomial.toRatFuncInt (qIntPoly p) /
              Polynomial.toRatFuncInt (qIntPoly (2 * r + 1))) *
            (Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 1)) /
              Polynomial.toRatFuncInt (∏ i ∈ Finset.range r, qIntPoly (2 * i + 2))) := by
        rw [hStep, sq, ← hFacRat, ← hTerm]; field_simp [hqodd_r, hfac]
      rw [hTermRw, hD₁split, map_mul, map_mul, map_mul, map_mul, map_pow, Polynomial.toRatFuncInt_X]
      field_simp [hDen1, hDen2]
    · dsimp only [N₁₁]
      have hStep := TauCeti.qPochhammer_succ (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) m
      have hqodd_m1 := ratFunc_qPochhammer_X_ne_zero (m + 1)
      have hqodd_m := ratFunc_qPochhammer_X_ne_zero m
      have hLastFac : 1 - (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2) ^ m =
          1 - (RatFunc.X : RatFunc ℚ) ^ p := by
        rw [← pow_mul, ← pow_succ', hp_eq]
      have hfac : 1 - (RatFunc.X : RatFunc ℚ) ^ p ≠ 0 := by
        rw [← hLastFac]; exact right_ne_zero_of_mul (hStep ▸ hqodd_m1)
      have hTerm := qPochhammer_odd_div_even_eq_qIntPoly m
      have hDen1 : Polynomial.toRatFuncInt (∏ i ∈ Finset.range m, qIntPoly (2 * i + 2)) ≠ 0 :=
        Polynomial.toRatFuncInt_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qIntPoly_ne_zero (by omega))
      have hTopTerm : (1 - (RatFunc.X : RatFunc ℚ) ^ p) *
          ((RatFunc.X : RatFunc ℚ) ^ (2 * m) *
            TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ 2) m ^ 2 /
            (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 2) ((RatFunc.X : RatFunc ℚ) ^ 2) m *
              TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
                ((RatFunc.X : RatFunc ℚ) ^ 2) (m + 1))) =
          (RatFunc.X : RatFunc ℚ) ^ (2 * m) *
            (Polynomial.toRatFuncInt (∏ i ∈ Finset.range m, qIntPoly (2 * i + 1)) /
              Polynomial.toRatFuncInt (∏ i ∈ Finset.range m, qIntPoly (2 * i + 2))) := by
        rw [hStep, hLastFac, sq, ← hTerm]; field_simp [hqodd_m, hfac]
      dsimp only [D₁]
      rw [hTopTerm, map_mul, map_mul, map_mul, map_pow, Polynomial.toRatFuncInt_X]
      field_simp [hDen1]
  have hRhsEq : (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m ^ 2 + 2 * m) =
      Polynomial.toRatFuncInt N₂ / Polynomial.toRatFuncInt (1 : Polynomial ℤ) := by
    dsimp only [N₂]; simp [Polynomial.toRatFuncInt_X]
  have hPadic := RatFunc.qModEq_prime_sq_of_modEqInt_cyclotomic_sq_eq_div hp hCong
    hLhsEq hRhsEq hD₁_cop (by simp)
  have hEvalLhs : ((↑(N₁.eval 1) : ℚ) / (↑(D₁.eval 1) : ℚ)) =
      (p : ℚ) * ∑ r ∈ Finset.range (m + 1),
        (Nat.choose (2 * r) r : ℚ) / ((4 : ℚ) ^ r * ((2 * r + 1 : ℕ) : ℚ)) := by
    have hD₁ev : (↑(D₁.eval 1) : ℚ) =
        (∏ i ∈ Finset.range m, ((2 * i + 2 : ℕ) : ℚ)) *
          (∏ r ∈ Finset.range m, ((2 * r + 1 : ℕ) : ℚ)) := by
      dsimp only [D₁]
      rw [Polynomial.eval_mul, Int.cast_mul, qIntPoly_prod_eval_one_rat, qIntPoly_prod_eval_one_rat]
    have hD₁ev0 : (↑(D₁.eval 1) : ℚ) ≠ 0 := by
      rw [hD₁ev]; exact mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity)
        (Finset.prod_ne_zero_iff.mpr fun r _ ↦ by positivity)
    rw [div_eq_iff hD₁ev0, Finset.sum_range_succ, mul_add, add_mul]
    dsimp only [N₁]
    rw [Polynomial.eval_add, Int.cast_add]
    refine congr_arg₂ (· + ·) ?_ ?_
    · dsimp only [N₁₀]
      rw [eval_one_finset_sum, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r < m := Finset.mem_range.mp hr
      have hD₁evSplit : (↑(D₁.eval 1) : ℚ) =
          ((∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) * ((2 * r + 1 : ℕ) : ℚ)) *
            ((∏ i ∈ Finset.Ico r m, ((2 * i + 2 : ℕ) : ℚ)) *
              (∏ s ∈ (Finset.range m).erase r, ((2 * s + 1 : ℕ) : ℚ))) := by
        rw [hD₁ev, ← Finset.prod_range_mul_prod_Ico _ (Nat.le_of_lt hrm),
          ← Finset.mul_prod_erase (Finset.range m) _ hr]
        ring
      have hDen0 : (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
      have hOdd0 : ((2 * r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h4 : (4 : ℚ) ^ r ≠ 0 := by positivity
      have hTermr := prod_odd_nat_div_even_nat r
      have hOddProdr : (∏ i ∈ Finset.range r, ((2 * i + 1 : ℕ) : ℚ)) =
          (Nat.choose (2 * r) r : ℚ) / (4 : ℚ) ^ r *
            (∏ i ∈ Finset.range r, ((2 * i + 2 : ℕ) : ℚ)) :=
        (div_eq_iff hDen0).mp hTermr
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
        Int.cast_mul, qIntPoly_eval_one, Int.cast_natCast]
      rw [qIntPoly_prod_eval_one_rat, qIntPoly_prod_eval_one_rat, qIntPoly_prod_eval_one_rat,
        hD₁evSplit, hOddProdr]
      field_simp [hDen0, hOdd0, h4]
    · dsimp only [N₁₁]
      have hDen0 : (∏ i ∈ Finset.range m, ((2 * i + 2 : ℕ) : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
      have h4 : (4 : ℚ) ^ m ≠ 0 := by positivity
      have hpPos : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have h2m1p : ((2 * m + 1 : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast hp_eq
      have hTermm := prod_odd_nat_div_even_nat m
      have hOddProd : (∏ i ∈ Finset.range m, ((2 * i + 1 : ℕ) : ℚ)) =
          (Nat.choose (2 * m) m : ℚ) / (4 : ℚ) ^ m *
            (∏ i ∈ Finset.range m, ((2 * i + 2 : ℕ) : ℚ)) :=
        (div_eq_iff hDen0).mp hTermm
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
        Int.cast_mul, Polynomial.eval_prod, Int.cast_prod, qIntPoly_eval_one, Int.cast_natCast]
      rw [hD₁ev, h2m1p, hOddProd]
      field_simp [hDen0, h4, hpPos]
  have hEvalRhs : ((↑(N₂.eval 1) : ℚ) / (↑((1 : Polynomial ℤ).eval 1) : ℚ)) =
      (-1 : ℚ) ^ m := by
    dsimp only [N₂]; simp
  rw [hEvalLhs, hEvalRhs] at hPadic
  exact hPadic

end PadicDescents

end Papers.arxiv_2609_05961
