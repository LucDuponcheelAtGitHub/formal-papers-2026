module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa and Guillermo Núñez Ponasso,
"The Minimal Absolute Value of Sums of Fifth Roots of Unity", arXiv:2607.00825 (v2),
https://arxiv.org/abs/2607.00825. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.Dynamics.Circle.ConvergentError

import PaperLib.Dynamics.Circle.OstrowskiBirkhoff

/-!
# Ostrowski Numeration and Continued-Fraction Approximations for $\varphi$ and $\varphi + 2$

This module formalizes the continued-fraction and Ostrowski numeration preliminaries from Section 2
of Akihiro Munemasa and Guillermo Núñez Ponasso, *The Minimal Absolute Value of Sums of Fifth Roots
of Unity* (`arXiv:2607.00825v2`):

1. Signed convergent differences `cfSignedDiff` ($D_k = B_k t - A_k$), their alternating sign
   formula and two-step linear recurrence, and coprimality of convergent numerators and
   denominators (`isCoprime_convNum_convDen`).
2. Canonical top-indexed (`IsOstrowskiTopRep`) and reduced support-range (`IsOstrowskiRangeRep`)
   Ostrowski representations of positive integers $b \ge 1$ with respect to an irrational real
   parameter $t > 0$, their existence and uniqueness, two-sided signed-difference bounds, exact
   nearest-integer distance formula, and nearest-integer rounding identity when the lowest active
   index satisfies $r \ge 2$.
3. Explicit continued-fraction partial quotients, convergent numerators and denominators, and
   signed differences for the golden ratio $\varphi$ and $\alpha = \varphi + 2$, together with the
   Fibonacci Ostrowski representation `IsFibOstrowskiRep`, its rounding formulas in terms of
   Fibonacci and Lucas numbers, the universal lower bound $\|b t\| > 1 / \varphi^{r + 1}$, and
   support-interval bounds on Fibonacci sums.

## Main declarations

- `Papers.arxiv_2607_00825.cfSignedDiff`,
  `Papers.arxiv_2607_00825.abs_cfSignedDiff_eq_cfApproxDist`,
  `Papers.arxiv_2607_00825.cfSignedDiff_eq_neg_one_pow_mul`,
  `Papers.arxiv_2607_00825.cfSignedDiff_add_two`,
  `Papers.arxiv_2607_00825.isCoprime_convNum_convDen`: signed convergent differences and
  convergent coprimality.
- `Papers.arxiv_2607_00825.IsOstrowskiTopRep`,
  `Papers.arxiv_2607_00825.existsUnique_isOstrowskiTopRep`,
  `Papers.arxiv_2607_00825.IsOstrowskiRangeRep`,
  `Papers.arxiv_2607_00825.existsUnique_isOstrowskiRangeRep`: canonical Ostrowski expansions and
  support-range expansions of positive integers.
- `Papers.arxiv_2607_00825.ostrowski_signedDiff_bounds`,
  `Papers.arxiv_2607_00825.distInt_mul_eq_abs_sum_cfSignedDiff`,
  `Papers.arxiv_2607_00825.round_mul_eq_sum_convNum`: two-sided linear-form error bounds,
  nearest-integer distance formula, and rounding formula for Ostrowski expansions.
- `Papers.arxiv_2607_00825.cfPartQuot_goldenRatio`,
  `Papers.arxiv_2607_00825.convDen_goldenRatio`,
  `Papers.arxiv_2607_00825.convNum_goldenRatio`,
  `Papers.arxiv_2607_00825.cfSignedDiff_goldenRatio`,
  `Papers.arxiv_2607_00825.cfPartQuot_goldenRatio_add_two_zero`,
  `Papers.arxiv_2607_00825.cfPartQuot_goldenRatio_add_two_succ`,
  `Papers.arxiv_2607_00825.convDen_goldenRatio_add_two`,
  `Papers.arxiv_2607_00825.convNum_goldenRatio_add_two`,
  `Papers.arxiv_2607_00825.cfSignedDiff_goldenRatio_add_two`: explicit continued-fraction
  evaluations at $\varphi$ and $\varphi + 2$.
- `Papers.arxiv_2607_00825.IsFibOstrowskiRep`,
  `Papers.arxiv_2607_00825.isOstrowskiRangeRep_iff_isFibOstrowskiRep`,
  `Papers.arxiv_2607_00825.existsUnique_isFibOstrowskiRep`,
  `Papers.arxiv_2607_00825.round_mul_goldenRatio_of_isFibOstrowskiRep`,
  `Papers.arxiv_2607_00825.round_mul_goldenRatio_add_two_of_isFibOstrowskiRep`,
  `Papers.arxiv_2607_00825.inv_goldenRatio_pow_lt_distInt_of_isFibOstrowskiRep`: Fibonacci
  Ostrowski representations, Fibonacci/Lucas rounding identities, and nearest-integer lower bound.
- `Papers.arxiv_2607_00825.IsFibOstrowskiRep.fib_le_left`,
  `Papers.arxiv_2607_00825.IsFibOstrowskiRep.fib_le_right`,
  `Papers.arxiv_2607_00825.IsFibOstrowskiRep.lt_fib_succ`,
  `Papers.arxiv_2607_00825.IsFibOstrowskiRep.sum_tail_lt_fib_pred`: Fibonacci interval and
  tail-sum bounds.

## Source correspondence

- `2605_minsums.tex` (, lines 225–418):
  - Lines 275–281: `cfSignedDiff`, `cfSignedDiff_def`, `abs_cfSignedDiff_eq_cfApproxDist`,
    `cfSignedDiff_eq_neg_one_pow_mul`, `cfSignedDiff_add_two`, `isCoprime_convNum_convDen`.
  - : `IsOstrowskiTopRep`, `isOstrowskiTopRep_def`, `isOstrowskiTopRep_iff`,
    `existsUnique_isOstrowskiTopRep`, `IsOstrowskiRangeRep`, `isOstrowskiRangeRep_def`,
    `isOstrowskiRangeRep_iff`, `existsUnique_isOstrowskiRangeRep`.
  - : `distInt_mul_eq_abs_sum_cfSignedDiff`.
  - : `round_mul_eq_sum_convNum`.
  - : `ostrowski_signedDiff_bounds`.
  - Lines 338–363 and : `cfPartQuot_goldenRatio`, `cfPartQuotNat_goldenRatio`,
    `convDen_goldenRatio`, `convNum_goldenRatio`, `cfSignedDiff_goldenRatio`,
    `cfPartQuot_goldenRatio_add_two_zero`, `cfPartQuot_goldenRatio_add_two_succ`,
    `cfPartQuotNat_goldenRatio_add_two_succ`, `convDen_goldenRatio_add_two`,
    `convNum_goldenRatio_add_two`, `cfSignedDiff_goldenRatio_add_two`.
  - : `IsFibOstrowskiRep`, `isFibOstrowskiRep_def`, `isFibOstrowskiRep_iff`,
    `isOstrowskiRangeRep_iff_isFibOstrowskiRep`, `existsUnique_isFibOstrowskiRep`,
    `round_mul_goldenRatio_of_isFibOstrowskiRep`,
    `round_mul_goldenRatio_add_two_of_isFibOstrowskiRep`, `IsFibOstrowskiRep.fib_le_left`,
    `IsFibOstrowskiRep.fib_le_right`, `IsFibOstrowskiRep.lt_fib_succ`,
    `IsFibOstrowskiRep.sum_tail_lt_fib_pred`.
  - : `inv_goldenRatio_pow_lt_distInt_of_isFibOstrowskiRep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_00825

open Dynamics PaperLib.Dynamics

/-! ### Signed Convergent Differences and Coprimality -/

/-- The `k`-th signed continued-fraction convergent difference `D_k = B_k * t - A_k` of `t : ℝ`. -/
noncomputable def cfSignedDiff (t : ℝ) (k : ℕ) : ℝ :=
  (convDen t k : ℝ) * t - (convNum t k : ℝ)

/-- Definitional formula for `Dynamics.cfSignedDiff`. -/
theorem cfSignedDiff_def (t : ℝ) (k : ℕ) :
    cfSignedDiff t k = (convDen t k : ℝ) * t - (convNum t k : ℝ) := rfl

/-- The absolute value of `cfSignedDiff t k` coincides with `cfApproxDist t k`. -/
@[simp, grind =]
theorem abs_cfSignedDiff_eq_cfApproxDist (t : ℝ) (k : ℕ) :
    |cfSignedDiff t k| = cfApproxDist t k := by
  rw [cfSignedDiff_def, cfApproxDist_def]

/-- For irrational `t : ℝ`, the signed difference satisfies
`cfSignedDiff t k = (-1)^k * cfApproxDist t k`. -/
theorem cfSignedDiff_eq_neg_one_pow_mul {t : ℝ} (ht : Irrational t) (k : ℕ) :
    cfSignedDiff t k = (-1 : ℝ) ^ k * cfApproxDist t k := by
  have h := cfApproxDist_eq_neg_one_pow_mul ht k
  rw [← cfSignedDiff_def] at h
  rw [h, ← mul_assoc, ← mul_pow]; norm_num

/-- Two-step linear recurrence `D_{k+2} = a_{k+2} * D_{k+1} + D_k` for signed convergent
differences of an irrational real number `t`. -/
theorem cfSignedDiff_add_two {t : ℝ} (ht : Irrational t) (k : ℕ) :
    cfSignedDiff t (k + 2) =
      (cfPartQuot t (k + 2) : ℝ) * cfSignedDiff t (k + 1) + cfSignedDiff t k := by
  have ha : ((cfPartQuotNat t (k + 2) : ℕ) : ℝ) = (cfPartQuot t (k + 2) : ℝ) := by
    rw [cfPartQuotNat_def, ← Int.cast_natCast,
      Int.toNat_of_nonneg (by linarith [one_le_cfPartQuot_succ ht (k + 1)])]
  rw [cfSignedDiff_def, cfSignedDiff_def, cfSignedDiff_def, convDen_add_two, convNum_add_two]
  push_cast; rw [ha]; ring

/-- For irrational `t : ℝ` and every `k : ℕ`, the `k`-th convergent numerator `convNum t k` and
denominator `convDen t k` are coprime in `ℤ`. -/
theorem isCoprime_convNum_convDen {t : ℝ} (ht : Irrational t) (k : ℕ) :
    IsCoprime (convNum t k) (convDen t k : ℤ) := by
  refine ⟨-((-1 : ℤ) ^ k * (convDenPred t k : ℤ)), (-1 : ℤ) ^ k * convNumPred t k, ?_⟩
  have hdet := congrArg ((-1 : ℤ) ^ k * ·) (convNumPred_mul_convDen_sub ht k)
  have hpow : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination hdet + hpow

/-! ### Top-Indexed and Support-Range Ostrowski Representations -/

/-- Canonical top-indexed Ostrowski representation of a positive integer `b` with respect to `t`:
`b = ∑_{k=0}^R c_{k+1} B_k` with `c_0 = 0`, `c_k = 0` for `k > R + 1`, `c_{R+1} ≠ 0`,
`c_1 < a_1`, `c_{k+1} ≤ a_{k+1}` for `k ≥ 1`, and the Markov admissibility rule
`c_{k+1} = a_{k+1} → c_k = 0`. -/
def IsOstrowskiTopRep (t : ℝ) (b R : ℕ) (c : ℕ → ℕ) : Prop :=
  b = ∑ k ∈ Finset.Icc 0 R, c (k + 1) * convDen t k ∧ c 0 = 0 ∧ (∀ k > R + 1, c k = 0) ∧
    c (R + 1) ≠ 0 ∧ c 1 < cfPartQuotNat t 1 ∧ (∀ k ≥ 1, c (k + 1) ≤ cfPartQuotNat t (k + 1)) ∧
    (∀ k, c (k + 1) = cfPartQuotNat t (k + 1) → c k = 0)

/-- Definitional equality for `Dynamics.IsOstrowskiTopRep`. -/
theorem isOstrowskiTopRep_def (t : ℝ) (b R : ℕ) (c : ℕ → ℕ) :
    IsOstrowskiTopRep t b R c =
      (b = ∑ k ∈ Finset.Icc 0 R, c (k + 1) * convDen t k ∧ c 0 = 0 ∧ (∀ k > R + 1, c k = 0) ∧
        c (R + 1) ≠ 0 ∧ c 1 < cfPartQuotNat t 1 ∧
        (∀ k ≥ 1, c (k + 1) ≤ cfPartQuotNat t (k + 1)) ∧
        (∀ k, c (k + 1) = cfPartQuotNat t (k + 1) → c k = 0)) := rfl

/-- Characterization of `Dynamics.IsOstrowskiTopRep`. -/
@[simp, grind =]
theorem isOstrowskiTopRep_iff {t : ℝ} {b R : ℕ} {c : ℕ → ℕ} :
    IsOstrowskiTopRep t b R c ↔
      b = ∑ k ∈ Finset.Icc 0 R, c (k + 1) * convDen t k ∧ c 0 = 0 ∧ (∀ k > R + 1, c k = 0) ∧
        c (R + 1) ≠ 0 ∧ c 1 < cfPartQuotNat t 1 ∧
        (∀ k ≥ 1, c (k + 1) ≤ cfPartQuotNat t (k + 1)) ∧
        (∀ k, c (k + 1) = cfPartQuotNat t (k + 1) → c k = 0) := Iff.rfl

private lemma isOstrowskiAdmissible_of_isOstrowskiTopRep {t : ℝ} {b R K : ℕ} {c : ℕ → ℕ}
    (hc : IsOstrowskiTopRep t b R c) :
    IsOstrowskiAdmissible t K (fun ℓ ↦ c (ℓ + 1)) := by
  rw [isOstrowskiAdmissible_iff]
  refine ⟨fun _ ↦ hc.2.2.2.2.1, fun ℓ _ ↦ ?_, fun ℓ _ heq ↦ hc.2.2.2.2.2.2 (ℓ + 1) heq⟩
  cases ℓ with
  | zero => exact hc.2.2.2.2.1.le
  | succ m => exact hc.2.2.2.2.2.1 (m + 1) (Nat.succ_pos m)

private lemma sum_range_eq_of_isOstrowskiTopRep {t : ℝ} {b R K : ℕ} {c : ℕ → ℕ}
    (hc : IsOstrowskiTopRep t b R c) (hRK : R < K) :
    ∑ ℓ ∈ Finset.range K, c (ℓ + 1) * convDen t ℓ = b := by
  rw [hc.1, ← Nat.range_succ_eq_Icc_zero]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.add_one_le_of_lt hRK)) fun ℓ _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rw [hc.2.2.1 (ℓ + 1) (by omega), zero_mul]

/-- Every positive integer `1 ≤ b` admits a unique canonical top-indexed Ostrowski representation
with respect to an irrational real number `t > 0`. -/
theorem existsUnique_isOstrowskiTopRep {t : ℝ} (ht : Irrational t) (ht_pos : 0 < t) {b : ℕ}
    (hb : 1 ≤ b) : ∃! p : ℕ × (ℕ → ℕ), IsOstrowskiTopRep t b p.1 p.2 := by
  classical
  have htop : cfLength t = ⊤ := cfLength_eq_top_iff.mpr ht
  let K : ℕ := b + 1
  have hK_len : (K : ℕ∞) ≤ cfLength t := by simp [htop]
  have hbK : b < convDen t K := by
    have hle : K ≤ convDen t K := le_convDen_of_le_cfLength hK_len
    omega
  have hadm : IsOstrowskiAdmissible t K (ostrowskiDigit t b) :=
    isOstrowskiAdmissible_ostrowskiDigit hK_len hbK
  have hsum : ∑ ℓ ∈ Finset.range K, ostrowskiDigit t b ℓ * convDen t ℓ = b :=
    sum_ostrowskiDigit_mul_convDen_eq hK_len hbK
  let S : Finset ℕ := (Finset.range K).filter fun ℓ ↦ ostrowskiDigit t b ℓ ≠ 0
  have hbt_pos : 0 < (b : ℝ) * t := mul_pos (Nat.cast_pos.mpr hb) ht_pos
  have hS_ne : S.Nonempty := by
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    have hb0 : b = 0 := by
      rw [← hsum]
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hd0 : ostrowskiDigit t b ℓ = 0 := by
        by_contra hne
        have hmem : ℓ ∈ S := Finset.mem_filter.mpr ⟨hℓ, hne⟩
        rw [hS0] at hmem; exact Finset.notMem_empty ℓ hmem
      rw [hd0, zero_mul]
    rw [hb0, Nat.cast_zero, zero_mul] at hbt_pos
    exact lt_irrefl 0 hbt_pos
  let R : ℕ := S.max' hS_ne
  have hR_mem : R ∈ S := Finset.max'_mem S hS_ne
  have hRK : R < K := Finset.mem_range.mp (Finset.mem_filter.mp hR_mem).1
  have hR_nz : ostrowskiDigit t b R ≠ 0 := (Finset.mem_filter.mp hR_mem).2
  have hd_zero_gt : ∀ ℓ > R, ostrowskiDigit t b ℓ = 0 := fun ℓ hℓ ↦ by
    by_cases hℓK : ℓ < K
    · by_contra hne
      exact hℓ.not_ge (Finset.le_max' S ℓ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓK, hne⟩))
    · exact ostrowskiDigit_eq_zero_of_ge hK_len hbK (Nat.le_of_not_lt hℓK)
  let c : ℕ → ℕ := fun k ↦ match k with | 0 => 0 | ℓ + 1 => ostrowskiDigit t b ℓ
  have hc_rep : IsOstrowskiTopRep t b R c := by
    rw [isOstrowskiAdmissible_iff] at hadm
    refine ⟨?_, rfl, ?_, hR_nz, hadm.1 (Nat.succ_pos b), ?_, ?_⟩
    · rw [← Nat.range_succ_eq_Icc_zero, ← hsum]; symm
      refine Finset.sum_subset (Finset.range_mono (Nat.add_one_le_of_lt hRK)) fun ℓ _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      change ostrowskiDigit t b ℓ * convDen t ℓ = 0
      rw [hd_zero_gt ℓ (by omega), zero_mul]
    · rintro (_ | ℓ) hk; · omega
      exact hd_zero_gt ℓ (by omega)
    · intro k _
      by_cases hkK : k < K
      · exact hadm.2.1 k hkK
      · rw [show c (k + 1) = ostrowskiDigit t b k from rfl,
          ostrowskiDigit_eq_zero_of_ge hK_len hbK (Nat.le_of_not_lt hkK)]
        exact Nat.zero_le _
    · rintro (_ | ℓ) heq; · rfl
      have ha_pos : 1 ≤ cfPartQuotNat t (ℓ + 2) := one_le_cfPartQuotNat_succ ht (ℓ + 1)
      rw [show c (ℓ + 1 + 1) = ostrowskiDigit t b (ℓ + 1) from rfl,
        show ℓ + 1 + 1 = ℓ + 2 from rfl] at heq
      have hd_ne : ostrowskiDigit t b (ℓ + 1) ≠ 0 := by omega
      have hℓK : ℓ + 1 < K := by
        by_contra hge
        exact hd_ne (ostrowskiDigit_eq_zero_of_ge hK_len hbK (Nat.le_of_not_lt hge))
      exact hadm.2.2 ℓ hℓK heq
  refine ⟨(R, c), hc_rep, ?_⟩
  rintro ⟨R', c'⟩ (hc' : IsOstrowskiTopRep t b R' c')
  let M : ℕ := max R R' + 2
  have hM_len : (M : ℕ∞) ≤ cfLength t := by simp [htop]
  have huniq1 := ostrowskiDigit_unique hM_len
    (isOstrowskiAdmissible_of_isOstrowskiTopRep (K := M) hc_rep)
    (sum_range_eq_of_isOstrowskiTopRep hc_rep (by omega))
  have huniq2 := ostrowskiDigit_unique hM_len
    (isOstrowskiAdmissible_of_isOstrowskiTopRep (K := M) hc')
    (sum_range_eq_of_isOstrowskiTopRep hc' (by omega))
  have hc_eq : c' = c := by
    funext k; cases k with
    | zero => exact hc'.2.1.trans hc_rep.2.1.symm
    | succ ℓ =>
      by_cases hℓM : ℓ < M
      · exact (huniq2 ℓ hℓM).trans (huniq1 ℓ hℓM).symm
      · rw [hc'.2.2.1 (ℓ + 1) (by omega), hc_rep.2.2.1 (ℓ + 1) (by omega)]
  subst hc_eq
  have hR_eq : R' = R := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hc_rep.2.2.2.1 (hc'.2.2.1 (R + 1) (by omega))
    · exact hc'.2.2.2.1 (hc_rep.2.2.1 (R' + 1) (by omega))
  exact Prod.ext hR_eq rfl

/-- Reduced support-range Ostrowski representation of `b` on `[r, R]` with respect to `t`:
`r ≤ R`, `b = ∑_{k=r}^R c_{k+1} B_k`, `c_{r+1} ≠ 0`, `c_k = 0` for `1 ≤ k ≤ r`, and `(R, c)` is a
canonical top-indexed Ostrowski representation of `b`. -/
def IsOstrowskiRangeRep (t : ℝ) (b r R : ℕ) (c : ℕ → ℕ) : Prop :=
  r ≤ R ∧ b = ∑ k ∈ Finset.Icc r R, c (k + 1) * convDen t k ∧ c (r + 1) ≠ 0 ∧
    (∀ k, 1 ≤ k → k ≤ r → c k = 0) ∧ IsOstrowskiTopRep t b R c

/-- Definitional equality for `Dynamics.IsOstrowskiRangeRep`. -/
theorem isOstrowskiRangeRep_def (t : ℝ) (b r R : ℕ) (c : ℕ → ℕ) :
    IsOstrowskiRangeRep t b r R c =
      (r ≤ R ∧ b = ∑ k ∈ Finset.Icc r R, c (k + 1) * convDen t k ∧ c (r + 1) ≠ 0 ∧
        (∀ k, 1 ≤ k → k ≤ r → c k = 0) ∧ IsOstrowskiTopRep t b R c) := rfl

/-- Characterization of `Dynamics.IsOstrowskiRangeRep`. -/
@[simp, grind =]
theorem isOstrowskiRangeRep_iff {t : ℝ} {b r R : ℕ} {c : ℕ → ℕ} :
    IsOstrowskiRangeRep t b r R c ↔
      r ≤ R ∧ b = ∑ k ∈ Finset.Icc r R, c (k + 1) * convDen t k ∧ c (r + 1) ≠ 0 ∧
        (∀ k, 1 ≤ k → k ≤ r → c k = 0) ∧ IsOstrowskiTopRep t b R c := Iff.rfl

/-- Every positive integer `1 ≤ b` admits a unique support-range Ostrowski representation
`(r, R, c)` with respect to an irrational real number `t > 0`. -/
theorem existsUnique_isOstrowskiRangeRep {t : ℝ} (ht : Irrational t) (ht_pos : 0 < t) {b : ℕ}
    (hb : 1 ≤ b) : ∃! p : ℕ × ℕ × (ℕ → ℕ), IsOstrowskiRangeRep t b p.1 p.2.1 p.2.2 := by
  classical
  obtain ⟨⟨R, c⟩, hc, huniq⟩ := existsUnique_isOstrowskiTopRep ht ht_pos hb
  let S : Finset ℕ := (Finset.Icc 0 R).filter fun k ↦ c (k + 1) ≠ 0
  have hR_mem : R ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le R, le_rfl⟩,
    hc.2.2.2.1⟩
  let r : ℕ := S.min' ⟨R, hR_mem⟩
  have hr_mem : r ∈ S := Finset.min'_mem S ⟨R, hR_mem⟩
  have hrR : r ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1).2
  have hr_nz : c (r + 1) ≠ 0 := (Finset.mem_filter.mp hr_mem).2
  have hc_low : ∀ k, 1 ≤ k → k ≤ r → c k = 0 := by
    intro k hk1 hkr
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    by_contra hne
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le j, by omega⟩, hne⟩
    have hmin : r ≤ j := Finset.min'_le S j hj_mem
    omega
  have hsum_eq : b = ∑ k ∈ Finset.Icc r R, c (k + 1) * convDen t k := by
    rw [hc.1]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le r)) fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk hnot
    rw [hc_low (k + 1) (Nat.succ_pos k) (by omega), zero_mul]
  refine ⟨(r, R, c), ⟨hrR, hsum_eq, hr_nz, hc_low, hc⟩, ?_⟩
  rintro ⟨r', R', c'⟩ ⟨hrR', _, hr'_nz, hc'_low, hc'⟩
  have htop_eq := huniq (R', c') hc'
  have hR_eq : R' = R := congrArg Prod.fst htop_eq
  have hc_eq : c' = c := congrArg Prod.snd htop_eq
  subst hR_eq hc_eq
  have hr_eq : r' = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hr'_nz (hc_low (r' + 1) (Nat.succ_pos r') (by omega))
    · exact hr_nz (hc'_low (r + 1) (Nat.succ_pos r) (by omega))
  exact Prod.ext hr_eq rfl

/-! ### Signed-Difference Bounds, Nearest-Integer Distance, and Rounding -/

private lemma sum_Icc_eq_add_Icc_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b : ℕ}
    (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hins : insert a (Finset.Icc (a + 1) b) = Finset.Icc a b := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hins, Finset.sum_insert (by simp)]

private lemma sum_Icc_neg_one_pow_step (t : ℝ) (c : ℕ → ℕ) {m R : ℕ} (hmR : m + 1 ≤ R) :
    ∑ k ∈ Finset.Icc (m + 1) R, (-1 : ℝ) ^ (k - m) * (c (k + 1) : ℝ) * cfApproxDist t k =
      -(c (m + 2) : ℝ) * cfApproxDist t (m + 1) -
        ∑ k ∈ Finset.Icc (m + 2) R,
          (-1 : ℝ) ^ (k - (m + 1)) * (c (k + 1) : ℝ) * cfApproxDist t k := by
  rw [sum_Icc_eq_add_Icc_succ _ hmR, show m + 1 - m = 1 by omega, pow_one]
  have htail : ∑ k ∈ Finset.Icc (m + 1 + 1) R,
        (-1 : ℝ) ^ (k - m) * (c (k + 1) : ℝ) * cfApproxDist t k =
      -(∑ k ∈ Finset.Icc (m + 2) R,
        (-1 : ℝ) ^ (k - (m + 1)) * (c (k + 1) : ℝ) * cfApproxDist t k) := by
    rw [show m + 1 + 1 = m + 2 from rfl, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show k - m = (k - (m + 1)) + 1 by omega, pow_succ]
    ring
  rw [htail]; ring

private lemma abs_mul_cfSignedDiff_sub_succ {t : ℝ} (ht : Irrational t) {u : ℝ} (hu : 0 ≤ u)
    (k : ℕ) :
    |u * cfSignedDiff t k - cfSignedDiff t (k + 1)| =
      u * cfApproxDist t k + cfApproxDist t (k + 1) := by
  have hpos : 0 < u * cfApproxDist t k + cfApproxDist t (k + 1) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hu (cfApproxDist_nonneg t k)) (cfApproxDist_pos ht (k + 1))
  rw [cfSignedDiff_eq_neg_one_pow_mul ht k, cfSignedDiff_eq_neg_one_pow_mul ht (k + 1), pow_succ,
    show u * ((-1 : ℝ) ^ k * cfApproxDist t k) - (-1 : ℝ) ^ k * -1 * cfApproxDist t (k + 1) =
      (-1 : ℝ) ^ k * (u * cfApproxDist t k + cfApproxDist t (k + 1)) by ring,
    abs_mul, abs_neg_one_pow, one_mul, abs_of_pos hpos]

private lemma ostrowski_tail_bounds {t : ℝ} (ht : Irrational t) {b R : ℕ} {c : ℕ → ℕ}
    (hc : IsOstrowskiTopRep t b R c) :
    ∀ m : ℕ, c (m + 2) < cfPartQuotNat t (m + 2) →
      -cfApproxDist t m + cfApproxDist t (m + 1) <
          ∑ k ∈ Finset.Icc (m + 1) R,
            (-1 : ℝ) ^ (k - m) * (c (k + 1) : ℝ) * cfApproxDist t k ∧
        ∑ k ∈ Finset.Icc (m + 1) R,
            (-1 : ℝ) ^ (k - m) * (c (k + 1) : ℝ) * cfApproxDist t k <
          cfApproxDist t (m + 1) := by
  intro m hm_lt
  generalize hn : R + 1 - m = n
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hmR : R < m + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact ⟨by linarith [cfApproxDist_succ_lt ht m], cfApproxDist_pos ht (m + 1)⟩
    · push Not at hmR
      rw [sum_Icc_neg_one_pow_step t c hmR]
      rcases lt_or_eq_of_le (hc.2.2.2.2.2.1 (m + 2) (by omega)) with hcm3_lt | hcm3_eq
      · obtain ⟨hlo1, hhi1⟩ := ih (R + 1 - (m + 1)) (by omega) (m + 1) hcm3_lt rfl
        have hrec := cfApproxDist_add_two_add_mul_eq ht m
        have hd1_pos := cfApproxDist_pos ht (m + 1)
        have hd2_pos := cfApproxDist_pos ht (m + 2)
        have hcm2_le : (c (m + 2) : ℝ) ≤ (cfPartQuotNat t (m + 2) : ℝ) - 1 := by
          have hcast : ((c (m + 2) + 1 : ℕ) : ℝ) ≤ (cfPartQuotNat t (m + 2) : ℝ) := by
            exact_mod_cast Nat.add_one_le_of_lt hm_lt
          push_cast at hcast; linarith
        have hcm2_nn : (0 : ℝ) ≤ c (m + 2) := Nat.cast_nonneg _
        exact ⟨by nlinarith, by nlinarith⟩
      · have hcm3_eq' : c (m + 3) = cfPartQuotNat t (m + 3) := hcm3_eq
        have hcm2_zero : c (m + 2) = 0 := hc.2.2.2.2.2.2 (m + 2) hcm3_eq'
        have ha3_pos : 1 ≤ cfPartQuotNat t (m + 3) := one_le_cfPartQuotNat_succ ht (m + 2)
        have hcm3_nz : c (m + 3) ≠ 0 := by omega
        have hm2R : m + 2 ≤ R := by
          by_contra hgt; exact hcm3_nz (hc.2.2.1 (m + 3) (by omega))
        have hcm4_lt : c (m + 4) < cfPartQuotNat t (m + 4) :=
          lt_of_le_of_ne (hc.2.2.2.2.2.1 (m + 3) (by omega)) fun heq4 ↦
            hcm3_nz (hc.2.2.2.2.2.2 (m + 3) heq4)
        rw [hcm2_zero, Nat.cast_zero, neg_zero, zero_mul, zero_sub,
          sum_Icc_neg_one_pow_step t c hm2R, show c (m + 1 + 2) = cfPartQuotNat t (m + 3) from
            hcm3_eq']
        obtain ⟨hlo2, hhi2⟩ := ih (R + 1 - (m + 2)) (by omega) (m + 2) hcm4_lt rfl
        have hrec2 := cfApproxDist_add_two_add_mul_eq ht (m + 1)
        have hd2_pos := cfApproxDist_pos ht (m + 2)
        have hd3_pos := cfApproxDist_pos ht (m + 3)
        have hdec := cfApproxDist_succ_lt ht m
        have ha3_real : (1 : ℝ) ≤ cfPartQuotNat t (m + 3) := by exact_mod_cast ha3_pos
        exact ⟨by nlinarith, by linarith⟩

/-- Two-sided strict bounds on `|∑_{k=r}^R c_{k+1} D_k|` for the support-range Ostrowski
representation of `b ≥ 1` with respect to an irrational real number `t > 0`. -/
theorem ostrowski_signedDiff_bounds {t : ℝ} (ht : Irrational t) (ht_pos : 0 < t)
    {b r R : ℕ} {c : ℕ → ℕ} (hb : 1 ≤ b) (hc : IsOstrowskiRangeRep t b r R c) :
    |((c (r + 1) : ℝ) - 1) * cfSignedDiff t r - cfSignedDiff t (r + 1)| <
        |∑ k ∈ Finset.Icc r R, (c (k + 1) : ℝ) * cfSignedDiff t k| ∧
      |∑ k ∈ Finset.Icc r R, (c (k + 1) : ℝ) * cfSignedDiff t k| <
        |(c (r + 1) : ℝ) * cfSignedDiff t r - cfSignedDiff t (r + 1)| := by
  have hcr_ge_one : 1 ≤ c (r + 1) := by
    by_cases hrR_eq : r = R
    · subst hrR_eq
      have hbt_pos : 0 < (b : ℝ) * t := mul_pos (Nat.cast_pos.mpr hb) ht_pos
      have hb_eq : b = c (r + 1) * convDen t r := by simpa using hc.2.1
      rw [hb_eq, Nat.cast_mul, mul_assoc] at hbt_pos
      have hqt_pos : 0 < (convDen t r : ℝ) * t :=
        mul_pos (Nat.cast_pos.mpr (one_le_convDen ht r)) ht_pos
      exact_mod_cast pos_of_mul_pos_left hbt_pos hqt_pos.le
    · have := hc.2.2.1; omega
  have hcr_real : (1 : ℝ) ≤ c (r + 1) := by exact_mod_cast hcr_ge_one
  have hdr_pos : 0 < cfApproxDist t r := cfApproxDist_pos ht r
  have hsum_sign : ∑ k ∈ Finset.Icc r R, (c (k + 1) : ℝ) * cfSignedDiff t k =
      (-1 : ℝ) ^ r * ((c (r + 1) : ℝ) * cfApproxDist t r +
        ∑ k ∈ Finset.Icc (r + 1) R,
          (-1 : ℝ) ^ (k - r) * (c (k + 1) : ℝ) * cfApproxDist t k) := by
    rw [sum_Icc_eq_add_Icc_succ _ hc.1, cfSignedDiff_eq_neg_one_pow_mul ht r]
    have htail : ∑ k ∈ Finset.Icc (r + 1) R, (c (k + 1) : ℝ) * cfSignedDiff t k =
        (-1 : ℝ) ^ r * ∑ k ∈ Finset.Icc (r + 1) R,
          (-1 : ℝ) ^ (k - r) * (c (k + 1) : ℝ) * cfApproxDist t k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ r * (-1 : ℝ) ^ (k - r) := by
        rw [← pow_add, show r + (k - r) = k by omega]
      rw [cfSignedDiff_eq_neg_one_pow_mul ht k, hpow]
      ring
    rw [htail]; ring
  have htop : IsOstrowskiTopRep t b R c := hc.2.2.2.2
  have hcr2_lt : c (r + 2) < cfPartQuotNat t (r + 2) :=
    lt_of_le_of_ne (htop.2.2.2.2.2.1 (r + 1) (Nat.succ_pos r)) fun heq ↦
      hc.2.2.1 (htop.2.2.2.2.2.2 (r + 1) heq)
  obtain ⟨htail_lo, htail_hi⟩ := ostrowski_tail_bounds ht htop r hcr2_lt
  have hmid_pos : 0 < (c (r + 1) : ℝ) * cfApproxDist t r +
      ∑ k ∈ Finset.Icc (r + 1) R,
        (-1 : ℝ) ^ (k - r) * (c (k + 1) : ℝ) * cfApproxDist t k := by
    nlinarith [cfApproxDist_pos ht (r + 1)]
  rw [abs_mul_cfSignedDiff_sub_succ ht (by linarith) r,
    abs_mul_cfSignedDiff_sub_succ ht (Nat.cast_nonneg _) r, hsum_sign, abs_mul, abs_neg_one_pow,
    one_mul, abs_of_pos hmid_pos]
  exact ⟨by linarith, by linarith⟩

private lemma mul_sub_sum_convNum_eq_sum_cfSignedDiff {t : ℝ} {b r R : ℕ} {c : ℕ → ℕ}
    (hb_eq : b = ∑ k ∈ Finset.Icc r R, c (k + 1) * convDen t k) :
    (b : ℝ) * t - ((∑ k ∈ Finset.Icc r R, (c (k + 1) : ℤ) * convNum t k : ℤ) : ℝ) =
      ∑ k ∈ Finset.Icc r R, (c (k + 1) : ℝ) * cfSignedDiff t k := by
  rw [hb_eq]; push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cfSignedDiff_def]; ring

private lemma abs_sum_cfSignedDiff_lt_half {t : ℝ} (ht : Irrational t) (ht_pos : 0 < t)
    {b r R : ℕ} {c : ℕ → ℕ} (hb : 1 ≤ b) (hc : IsOstrowskiRangeRep t b r R c) (hr : 2 ≤ r) :
    |∑ k ∈ Finset.Icc r R, (c (k + 1) : ℝ) * cfSignedDiff t k| < 1 / 2 := by
  have hhi := (ostrowski_signedDiff_bounds ht ht_pos hb hc).2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [abs_mul_cfSignedDiff_sub_succ ht (Nat.cast_nonneg _) (m + 2)] at hhi
  have hcm_le : (c (m + 3) : ℝ) ≤ cfPartQuotNat t (m + 3) := by
    exact_mod_cast (hc.2.2.2.2).2.2.2.2.2.1 (m + 2) (by omega)
  have hrec := cfApproxDist_add_two_add_mul_eq ht (m + 1)
  have hd_lt := cfApproxDist_lt_one_div_convDen ht (m + 1)
  have hq2 : (2 : ℝ) ≤ convDen t (m + 2) := by exact_mod_cast two_le_convDen_add_two ht m
  have hd_nn : 0 ≤ cfApproxDist t (m + 2) := cfApproxDist_nonneg t (m + 2)
  calc |∑ k ∈ Finset.Icc (m + 2) R, (c (k + 1) : ℝ) * cfSignedDiff t k|
      < (c (m + 3) : ℝ) * cfApproxDist t (m + 2) + cfApproxDist t (m + 3) := hhi
    _ ≤ (cfPartQuotNat t (m + 3) : ℝ) * cfApproxDist t (m + 2) + cfApproxDist t (m + 3) := by
        nlinarith
    _ = cfApproxDist t (m + 1) := by linarith
    _ < 1 / (convDen t (m + 2) : ℝ) := hd_lt
    _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq2

/-- When `t > 0` is irrational and `b > 1` has support-range Ostrowski representation on `[r, R]`
with `2 ≤ r`, the nearest-integer distance `‖b t‖` equals `|∑_{k=r}^R c_{k+1} D_k|`. -/
theorem distInt_mul_eq_abs_sum_cfSignedDiff {t : ℝ} (ht : Irrational t) (ht_pos : 0 < t)
    {b r R : ℕ} {c : ℕ → ℕ} (hb : 1 < b) (hc : IsOstrowskiRangeRep t b r R c) (hr : 2 ≤ r) :
    Real.distInt ((b : ℝ) * t) =
      |∑ k ∈ Finset.Icc r R, (c (k + 1) : ℝ) * cfSignedDiff t k| := by
  have hlt := abs_sum_cfSignedDiff_lt_half ht ht_pos (Nat.one_le_of_lt hb) hc hr
  have hdiff := mul_sub_sum_convNum_eq_sum_cfSignedDiff hc.2.1
  rw [← hdiff] at hlt ⊢
  exact PaperLib.Real.distInt_eq_abs_sub_int_of_le_half hlt.le

/-- When `t > 0` is irrational and `b ≥ 1` has support-range Ostrowski representation on `[r, R]`
with `2 ≤ r`, the nearest integer to `b t` equals `∑_{k=r}^R c_{k+1} A_k`. -/
theorem round_mul_eq_sum_convNum {t : ℝ} (ht : Irrational t) (ht_pos : 0 < t)
    {b r R : ℕ} {c : ℕ → ℕ} (hb : 1 ≤ b) (hc : IsOstrowskiRangeRep t b r R c) (hr : 2 ≤ r) :
    round ((b : ℝ) * t) = ∑ k ∈ Finset.Icc r R, (c (k + 1) : ℤ) * convNum t k := by
  have hlt := abs_sum_cfSignedDiff_lt_half ht ht_pos hb hc hr
  rw [← mul_sub_sum_convNum_eq_sum_cfSignedDiff hc.2.1, abs_lt] at hlt
  rw [round_eq_iff, Set.mem_Ico]
  exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

/-! ### Specializations to `Real.goldenRatio` and `Real.goldenRatio + 2` -/

private lemma fract_goldenRatio : Int.fract Real.goldenRatio = Real.goldenRatio - 1 := by
  have hfl : ⌊Real.goldenRatio⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; exact Real.one_lt_goldenRatio.le,
      by push_cast; linarith [Real.goldenRatio_lt_two]⟩
  rw [Int.fract, hfl, Int.cast_one]

private lemma inv_fract_goldenRatio : (Int.fract Real.goldenRatio)⁻¹ = Real.goldenRatio := by
  rw [fract_goldenRatio]
  have hmul : (Real.goldenRatio - 1) * Real.goldenRatio = 1 := by
    linear_combination Real.goldenRatio_sq
  exact inv_eq_of_mul_eq_one_right hmul

private lemma cfIter_goldenRatio (k : ℕ) : cfIter Real.goldenRatio k = Real.goldenRatio := by
  induction k with
  | zero => rw [cfIter_zero]
  | succ k ih => rw [cfIter_succ, ih, inv_fract_goldenRatio]

/-- Every integer continued-fraction partial quotient of `Real.goldenRatio` equals `1`. -/
@[simp, grind =]
theorem cfPartQuot_goldenRatio (k : ℕ) : cfPartQuot Real.goldenRatio k = 1 := by
  rw [cfPartQuot_def, cfIter_goldenRatio]
  exact Int.floor_eq_iff.mpr ⟨by push_cast; exact Real.one_lt_goldenRatio.le,
    by push_cast; linarith [Real.goldenRatio_lt_two]⟩

/-- Every natural continued-fraction partial quotient of `Real.goldenRatio` equals `1`. -/
@[simp, grind =]
theorem cfPartQuotNat_goldenRatio (k : ℕ) : cfPartQuotNat Real.goldenRatio k = 1 := by
  rw [cfPartQuotNat_def, cfPartQuot_goldenRatio]; rfl

/-- The `k`-th convergent denominator of `Real.goldenRatio` equals `Nat.fib (k + 1)`. -/
@[simp, grind =]
theorem convDen_goldenRatio (k : ℕ) : convDen Real.goldenRatio k = Nat.fib (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [convDen_zero]
  | one => simp [convDen_one]
  | more k ih0 ih1 =>
    rw [convDen_add_two, cfPartQuotNat_goldenRatio, one_mul, ih1, ih0, add_comm]
    exact Nat.fib_add_two.symm

/-- The `k`-th convergent numerator of `Real.goldenRatio` equals `(Nat.fib (k + 2) : ℤ)`. -/
@[simp, grind =]
theorem convNum_goldenRatio (k : ℕ) :
    convNum Real.goldenRatio k = (Nat.fib (k + 2) : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [convNum_zero, cfPartQuot_goldenRatio]; rfl
  | one => rw [convNum_one, cfPartQuot_goldenRatio, cfPartQuot_goldenRatio]; rfl
  | more k ih0 ih1 =>
    have hfib : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 1 + 2) := Nat.fib_add_two
    rw [convNum_add_two, cfPartQuot_goldenRatio, one_mul, ih1, ih0, hfib]; push_cast; ring

/-- The `k`-th signed convergent difference of `Real.goldenRatio` equals
`(-1)^k / Real.goldenRatio^(k + 1)`. -/
theorem cfSignedDiff_goldenRatio (k : ℕ) :
    cfSignedDiff Real.goldenRatio k = (-1 : ℝ) ^ k / Real.goldenRatio ^ (k + 1) := by
  rw [cfSignedDiff_def, convDen_goldenRatio, convNum_goldenRatio, Int.cast_natCast]
  have hlin : (Nat.fib (k + 1) : ℝ) * Real.goldenRatio - (Nat.fib (k + 2) : ℝ) =
      -(Real.goldenConj ^ (k + 1)) := by linarith [Real.fib_succ_sub_goldenRatio_mul_fib (k + 1)]
  have hconj : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
  rw [hlin, hconj, show -((-Real.goldenRatio⁻¹) ^ (k + 1)) =
    -((-1 : ℝ) * Real.goldenRatio⁻¹) ^ (k + 1) by ring, mul_pow, inv_pow, pow_succ (-1 : ℝ)]
  ring

private lemma irrational_goldenRatio_add_two : Irrational (Real.goldenRatio + 2) := by
  simpa using Real.goldenRatio_irrational.add_intCast 2

private lemma cfIter_goldenRatio_add_two_succ (k : ℕ) :
    cfIter (Real.goldenRatio + 2) (k + 1) = Real.goldenRatio := by
  rw [cfIter_succ_eq_cfIter_inv_fract,
    show Real.goldenRatio + 2 = Real.goldenRatio + ((2 : ℤ) : ℝ) by push_cast; rfl,
    Int.fract_add_intCast, inv_fract_goldenRatio, cfIter_goldenRatio]

/-- The `0`-th integer continued-fraction partial quotient of `Real.goldenRatio + 2` equals `3`. -/
@[grind =]
theorem cfPartQuot_goldenRatio_add_two_zero : cfPartQuot (Real.goldenRatio + 2) 0 = 3 := by
  rw [cfPartQuot_zero]
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith [Real.one_lt_goldenRatio],
    by push_cast; linarith [Real.goldenRatio_lt_two]⟩

/-- For every `k : ℕ`, the `(k + 1)`-st integer partial quotient of `Real.goldenRatio + 2`
equals `1`. -/
@[simp, grind =]
theorem cfPartQuot_goldenRatio_add_two_succ (k : ℕ) :
    cfPartQuot (Real.goldenRatio + 2) (k + 1) = 1 := by
  rw [cfPartQuot_def, cfIter_goldenRatio_add_two_succ, ← cfIter_goldenRatio 0, ← cfPartQuot_def,
    cfPartQuot_goldenRatio]

/-- For every `k : ℕ`, the `(k + 1)`-st natural partial quotient of `Real.goldenRatio + 2`
equals `1`. -/
@[simp, grind =]
theorem cfPartQuotNat_goldenRatio_add_two_succ (k : ℕ) :
    cfPartQuotNat (Real.goldenRatio + 2) (k + 1) = 1 := by
  rw [cfPartQuotNat_def, cfPartQuot_goldenRatio_add_two_succ]; rfl

/-- The `k`-th convergent denominator of `Real.goldenRatio + 2` equals `Nat.fib (k + 1)`. -/
@[simp, grind =]
theorem convDen_goldenRatio_add_two (k : ℕ) :
    convDen (Real.goldenRatio + 2) k = Nat.fib (k + 1) := by
  rw [convDen_def, ← convDen_goldenRatio, convDen_def]
  exact GenContFract.cfDen_congr fun j _ ↦ by
    rw [cfPartQuotNat_goldenRatio_add_two_succ, cfPartQuotNat_goldenRatio]

/-- The `k`-th convergent numerator of `Real.goldenRatio + 2` equals `(Nat.lucas (k + 2) : ℤ)`. -/
@[simp, grind =]
theorem convNum_goldenRatio_add_two (k : ℕ) :
    convNum (Real.goldenRatio + 2) k = (Nat.lucas (k + 2) : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [convNum_zero, cfPartQuot_goldenRatio_add_two_zero, Nat.lucas_two]; rfl
  | one =>
    have h3 : Nat.lucas (1 + 2) = Nat.lucas 1 + Nat.lucas 2 := Nat.lucas_add_two 1
    rw [convNum_one, cfPartQuot_goldenRatio_add_two_succ, cfPartQuot_goldenRatio_add_two_zero, h3,
      Nat.lucas_one, Nat.lucas_two]; norm_num
  | more k ih0 ih1 =>
    rw [convNum_add_two, cfPartQuot_goldenRatio_add_two_succ, one_mul, ih1, ih0,
      Nat.lucas_add_two (k + 2)]; push_cast; ring

/-- The `k`-th signed convergent difference of `Real.goldenRatio + 2` equals
`(-1)^k / Real.goldenRatio^(k + 1)`. -/
theorem cfSignedDiff_goldenRatio_add_two (k : ℕ) :
    cfSignedDiff (Real.goldenRatio + 2) k = (-1 : ℝ) ^ k / Real.goldenRatio ^ (k + 1) := by
  rw [cfSignedDiff_def, convDen_goldenRatio_add_two, convNum_goldenRatio_add_two, Int.cast_natCast,
    show k + 2 = (k + 1) + 1 from rfl, Nat.lucas_succ_eq_fib_add_fib_add_two,
    show k + 1 + 2 = (k + 1) + 2 from rfl, Nat.fib_add_two]
  push_cast
  rw [show (Nat.fib (k + 1) : ℝ) * (Real.goldenRatio + 2) -
      ((Nat.fib (k + 1) : ℝ) + ((Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ))) =
      (Nat.fib (k + 1) : ℝ) * Real.goldenRatio - (Nat.fib (k + 2) : ℝ) by ring,
    ← convDen_goldenRatio, ← Int.cast_natCast (Nat.fib (k + 2)), ← convNum_goldenRatio,
    ← cfSignedDiff_def, cfSignedDiff_goldenRatio]

/-! ### Fibonacci Ostrowski Representations -/

/-- Fibonacci Ostrowski (Zeckendorf) representation of a positive integer `b` on `[r, R]`:
`2 ≤ r ≤ R`, `b = ∑_{k=r}^R c_k F_k`, `c_k ∈ {0, 1}`, `c_r = c_R = 1`, `c_k = 0` outside `[r, R]`,
and `c_k * c_{k+1} = 0` for all `k ≥ 2`. -/
def IsFibOstrowskiRep (b r R : ℕ) (c : ℕ → ℕ) : Prop :=
  2 ≤ r ∧ r ≤ R ∧ b = ∑ k ∈ Finset.Icc r R, c k * Nat.fib k ∧ (∀ k, c k = 0 ∨ c k = 1) ∧
    c r = 1 ∧ c R = 1 ∧ (∀ k, (k < r ∨ R < k) → c k = 0) ∧ (∀ k ≥ 2, c k * c (k + 1) = 0)

/-- Definitional equality for `Dynamics.IsFibOstrowskiRep`. -/
theorem isFibOstrowskiRep_def (b r R : ℕ) (c : ℕ → ℕ) :
    IsFibOstrowskiRep b r R c =
      (2 ≤ r ∧ r ≤ R ∧ b = ∑ k ∈ Finset.Icc r R, c k * Nat.fib k ∧ (∀ k, c k = 0 ∨ c k = 1) ∧
        c r = 1 ∧ c R = 1 ∧ (∀ k, (k < r ∨ R < k) → c k = 0) ∧
        (∀ k ≥ 2, c k * c (k + 1) = 0)) := rfl

/-- Characterization of `Dynamics.IsFibOstrowskiRep`. -/
@[simp, grind =]
theorem isFibOstrowskiRep_iff {b r R : ℕ} {c : ℕ → ℕ} :
    IsFibOstrowskiRep b r R c ↔
      2 ≤ r ∧ r ≤ R ∧ b = ∑ k ∈ Finset.Icc r R, c k * Nat.fib k ∧ (∀ k, c k = 0 ∨ c k = 1) ∧
        c r = 1 ∧ c R = 1 ∧ (∀ k, (k < r ∨ R < k) → c k = 0) ∧
        (∀ k ≥ 2, c k * c (k + 1) = 0) := Iff.rfl

private lemma sum_Icc_shift_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, f (k + 1) = ∑ k ∈ Finset.Icc (a + 1) (b + 1), f k := by
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro _ _ _ _ h; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma cfPartQuotNat_succ_eq_one_of_goldenRatio_or_add_two {t : ℝ}
    (ht : t = Real.goldenRatio ∨ t = Real.goldenRatio + 2) (k : ℕ) :
    cfPartQuotNat t (k + 1) = 1 := by
  rcases ht with rfl | rfl
  · exact cfPartQuotNat_goldenRatio (k + 1)
  · exact cfPartQuotNat_goldenRatio_add_two_succ k

private lemma convDen_eq_fib_of_goldenRatio_or_add_two {t : ℝ}
    (ht : t = Real.goldenRatio ∨ t = Real.goldenRatio + 2) (k : ℕ) :
    convDen t k = Nat.fib (k + 1) := by
  rcases ht with rfl | rfl; · exact convDen_goldenRatio k
  exact convDen_goldenRatio_add_two k

private lemma irrational_of_goldenRatio_or_add_two {t : ℝ}
    (ht : t = Real.goldenRatio ∨ t = Real.goldenRatio + 2) : Irrational t := by
  rcases ht with rfl | rfl; · exact Real.goldenRatio_irrational
  exact irrational_goldenRatio_add_two

private lemma pos_of_goldenRatio_or_add_two {t : ℝ}
    (ht : t = Real.goldenRatio ∨ t = Real.goldenRatio + 2) : 0 < t := by
  rcases ht with rfl | rfl; · exact Real.goldenRatio_pos
  linarith [Real.goldenRatio_pos]

/-- For `t = Real.goldenRatio` or `t = Real.goldenRatio + 2`, `(r, R, c)` is a support-range
Ostrowski representation of `b` with respect to `t` if and only if `(r + 1, R + 1, c)` is a
Fibonacci Ostrowski representation of `b`. -/
theorem isOstrowskiRangeRep_iff_isFibOstrowskiRep {t : ℝ}
    (ht : t = Real.goldenRatio ∨ t = Real.goldenRatio + 2) {b r R : ℕ} {c : ℕ → ℕ} :
    IsOstrowskiRangeRep t b r R c ↔ IsFibOstrowskiRep b (r + 1) (R + 1) c := by
  have ha1 : cfPartQuotNat t 1 = 1 := cfPartQuotNat_succ_eq_one_of_goldenRatio_or_add_two ht 0
  have hsum_shift : ∑ k ∈ Finset.Icc r R, c (k + 1) * convDen t k =
      ∑ k ∈ Finset.Icc (r + 1) (R + 1), c k * Nat.fib k := by
    simp_rw [convDen_eq_fib_of_goldenRatio_or_add_two ht]
    exact sum_Icc_shift_add_one (fun k ↦ c k * Nat.fib k) r R
  constructor
  · rintro ⟨hrR, hb_eq, hcr_nz, hc_low, hb_top, hc0, hc_high, hcR_nz, hc1_lt, hc_le, hc_adm⟩
    have hc1_zero : c 1 = 0 := by omega
    have hr1 : 2 ≤ r + 1 := by
      by_contra hlt; have hr0 : r = 0 := by omega
      subst hr0; exact hcr_nz hc1_zero
    have hc_bin : ∀ k, c k = 0 ∨ c k = 1 := fun k ↦ by
      rcases k with _ | _ | m
      · exact Or.inl hc0
      · exact Or.inl hc1_zero
      · have hle := hc_le (m + 1) (Nat.succ_pos m)
        rw [cfPartQuotNat_succ_eq_one_of_goldenRatio_or_add_two ht (m + 1)] at hle; omega
    refine ⟨hr1, Nat.add_le_add_right hrR 1, hsum_shift ▸ hb_eq, hc_bin, ?_, ?_, ?_, ?_⟩
    · rcases hc_bin (r + 1) with h0 | h1; · exact absurd h0 hcr_nz
      exact h1
    · rcases hc_bin (R + 1) with h0 | h1; · exact absurd h0 hcR_nz
      exact h1
    · rintro k (hlt | hgt)
      · rcases k with _ | m; · exact hc0
        exact hc_low (m + 1) (Nat.succ_pos m) (by omega)
      · exact hc_high k hgt
    · intro k _
      rcases hc_bin (k + 1) with h0 | h1
      · rw [h0, mul_zero]
      · rw [hc_adm k (h1.trans (cfPartQuotNat_succ_eq_one_of_goldenRatio_or_add_two ht k).symm),
          zero_mul]
  · rintro ⟨hr2, hrR, hb_eq, hc_bin, hcr1, hcR1, hc_out, hc_adj⟩
    have hc0 : c 0 = 0 := hc_out 0 (Or.inl (by omega))
    have hc1 : c 1 = 0 := hc_out 1 (Or.inl (by omega))
    have hsum_rR : b = ∑ k ∈ Finset.Icc r R, c (k + 1) * convDen t k := hb_eq.trans hsum_shift.symm
    refine ⟨by omega, hsum_rR, by omega, fun k _ hkr ↦ hc_out k (Or.inl (by omega)), ?_, hc0,
      fun k hk ↦ hc_out k (Or.inr hk), by omega, by omega, ?_, ?_⟩
    · rw [hsum_rR]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le r)) fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      rw [hc_out (k + 1) (Or.inl (by omega)), zero_mul]
    · intro k _
      rw [cfPartQuotNat_succ_eq_one_of_goldenRatio_or_add_two ht k]
      rcases hc_bin (k + 1) with h0 | h1 <;> omega
    · rintro (_ | _ | m) heq; · exact hc0
      · exact hc1
      · rw [cfPartQuotNat_succ_eq_one_of_goldenRatio_or_add_two ht (m + 2)] at heq
        have hadj := hc_adj (m + 2) (by omega)
        rw [heq, mul_one] at hadj; exact hadj

private lemma isOstrowskiRangeRep_of_isFibOstrowskiRep {t : ℝ}
    (ht : t = Real.goldenRatio ∨ t = Real.goldenRatio + 2) {b r R : ℕ} {c : ℕ → ℕ}
    (hc : IsFibOstrowskiRep b r R c) :
    IsOstrowskiRangeRep t b (r - 1) (R - 1) c := by
  have hr2 : 2 ≤ r := hc.1
  have hrR : r ≤ R := hc.2.1
  have hc_sub : IsFibOstrowskiRep b ((r - 1) + 1) ((R - 1) + 1) c := by
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
  exact (isOstrowskiRangeRep_iff_isFibOstrowskiRep ht).mpr hc_sub

/-- Every positive integer `0 < b` has a unique Fibonacci Ostrowski representation `(r, R, c)`. -/
theorem existsUnique_isFibOstrowskiRep {b : ℕ} (hb : 0 < b) :
    ∃! p : ℕ × ℕ × (ℕ → ℕ), IsFibOstrowskiRep b p.1 p.2.1 p.2.2 := by
  obtain ⟨⟨r', R', c⟩, hc, huniq⟩ := existsUnique_isOstrowskiRangeRep
    Real.goldenRatio_irrational Real.goldenRatio_pos hb
  refine ⟨(r' + 1, R' + 1, c),
    (isOstrowskiRangeRep_iff_isFibOstrowskiRep (t := Real.goldenRatio) (Or.inl rfl)).mp hc, ?_⟩
  rintro ⟨r, R, d⟩ (hd : IsFibOstrowskiRep b r R d)
  have hr2 : 2 ≤ r := hd.1
  have hrR : r ≤ R := hd.2.1
  have heq := huniq (r - 1, R - 1, d) (isOstrowskiRangeRep_of_isFibOstrowskiRep (Or.inl rfl) hd)
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨hr_eq, hR_eq, rfl⟩
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨by omega, by omega, rfl⟩

/-- In any Fibonacci Ostrowski representation of `b` on `[r, R]`, `Nat.fib r ≤ b`. -/
theorem IsFibOstrowskiRep.fib_le_left {b r R : ℕ} {c : ℕ → ℕ} (hc : IsFibOstrowskiRep b r R c) :
    Nat.fib r ≤ b := by
  have hle : c r * Nat.fib r ≤ ∑ k ∈ Finset.Icc r R, c k * Nat.fib k :=
    Finset.single_le_sum (f := fun k ↦ c k * Nat.fib k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, hc.2.1⟩)
  rw [hc.2.2.2.2.1, one_mul, ← hc.2.2.1] at hle
  exact hle

/-- In any Fibonacci Ostrowski representation of `b` on `[r, R]`, `Nat.fib R ≤ b`. -/
theorem IsFibOstrowskiRep.fib_le_right {b r R : ℕ} {c : ℕ → ℕ} (hc : IsFibOstrowskiRep b r R c) :
    Nat.fib R ≤ b := by
  have hle : c R * Nat.fib R ≤ ∑ k ∈ Finset.Icc r R, c k * Nat.fib k :=
    Finset.single_le_sum (f := fun k ↦ c k * Nat.fib k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨hc.2.1, le_rfl⟩)
  rw [hc.2.2.2.2.2.1, one_mul, ← hc.2.2.1] at hle
  exact hle

private lemma sum_fib_lt_succ_of_nonconsec {c : ℕ → ℕ}
    (hbin : ∀ k, c k = 0 ∨ c k = 1) (hadj : ∀ k ≥ 2, c k * c (k + 1) = 0) :
    ∀ M : ℕ, 1 ≤ M → ∑ k ∈ Finset.Icc 2 M, c k * Nat.fib k < Nat.fib (M + 1) := by
  intro M hM
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases eq_or_lt_of_le hM with rfl | hM1
    · simp
    · rcases eq_or_lt_of_le (Nat.add_one_le_of_lt hM1) with rfl | hM2
      · rw [Finset.Icc_self, Finset.sum_singleton]
        rcases hbin 2 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> decide
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.add_one_le_of_lt hM2)
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 3)]
        rcases hbin (m + 3) with h0 | h1
        · rw [h0, zero_mul, add_zero]
          exact (ih (m + 2) (by omega) (by omega)).trans_le (Nat.fib_mono (by omega))
        · have hm2_zero : c (m + 2) = 0 := by
            have hadj' := hadj (m + 2) (by omega); rw [h1, mul_one] at hadj'; exact hadj'
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2), hm2_zero, zero_mul, add_zero,
            h1, one_mul]
          have hlt := ih (m + 1) (by omega) (by omega)
          have hfib : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 2 + 1) := Nat.fib_add_two
          rw [show m + 1 + 1 = m + 2 from rfl] at hlt
          rw [show m + (1 + 1 + 1) + 1 = m + 2 + 2 by omega,
            show m + (1 + 1 + 1) = m + 2 + 1 by omega, hfib]; omega

/-- In any Fibonacci Ostrowski representation of `b` on `[r, R]`, `b < Nat.fib (R + 1)`. -/
theorem IsFibOstrowskiRep.lt_fib_succ {b r R : ℕ} {c : ℕ → ℕ} (hc : IsFibOstrowskiRep b r R c) :
    b < Nat.fib (R + 1) := by
  have hle : b ≤ ∑ k ∈ Finset.Icc 2 R, c k * Nat.fib k :=
    hc.2.2.1 ▸ Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hc.1)
  exact hle.trans_lt (sum_fib_lt_succ_of_nonconsec hc.2.2.2.1 hc.2.2.2.2.2.2.2 R
    (by linarith [hc.1, hc.2.1]))

/-- In any Fibonacci Ostrowski representation on `[r, R]` with `3 ≤ R`, the lower tail sum
`∑_{k=r}^{R-1} c_k F_k` is strictly less than `F_{R-1}`. -/
theorem IsFibOstrowskiRep.sum_tail_lt_fib_pred {b r R : ℕ} {c : ℕ → ℕ}
    (hc : IsFibOstrowskiRep b r R c) (hR : 3 ≤ R) :
    ∑ k ∈ Finset.Icc r (R - 1), c k * Nat.fib k < Nat.fib (R - 1) := by
  have hc_pred_zero : c (R - 1) = 0 := by
    have hadj := hc.2.2.2.2.2.2.2 (R - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), hc.2.2.2.2.2.1, mul_one] at hadj; exact hadj
  have hle : ∑ k ∈ Finset.Icc r (R - 1), c k * Nat.fib k ≤
      ∑ k ∈ Finset.Icc 2 (R - 2), c k * Nat.fib k := by
    have hsub : ∑ k ∈ Finset.Icc r (R - 1), c k * Nat.fib k ≤
        ∑ k ∈ Finset.Icc 2 (R - 1), c k * Nat.fib k :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hc.1)
    have htop : ∑ k ∈ Finset.Icc 2 (R - 1), c k * Nat.fib k =
        ∑ k ∈ Finset.Icc 2 (R - 2), c k * Nat.fib k := by
      rw [show R - 1 = (R - 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        show (R - 2) + 1 = R - 1 by omega, hc_pred_zero, zero_mul, add_zero]
    exact htop ▸ hsub
  have hlt := sum_fib_lt_succ_of_nonconsec hc.2.2.2.1 hc.2.2.2.2.2.2.2 (R - 2) (by omega)
  rw [show (R - 2) + 1 = R - 1 by omega] at hlt; exact hle.trans_lt hlt

/-- If `b` has Fibonacci Ostrowski representation on `[r, R]` with `3 ≤ r`, then
`round (b * Real.goldenRatio) = ∑_{k=r}^R c_k F_{k+1}`. -/
theorem round_mul_goldenRatio_of_isFibOstrowskiRep {b r R : ℕ} {c : ℕ → ℕ}
    (hc : IsFibOstrowskiRep b r R c) (hr : 3 ≤ r) :
    round ((b : ℝ) * Real.goldenRatio) =
      ∑ k ∈ Finset.Icc r R, (c k : ℤ) * (Nat.fib (k + 1) : ℤ) := by
  have hb : 1 ≤ b := (Nat.fib_pos.mpr (by omega)).trans_le hc.fib_le_left
  have hrR : r ≤ R := hc.2.1
  rw [round_mul_eq_sum_convNum Real.goldenRatio_irrational Real.goldenRatio_pos hb
    (isOstrowskiRangeRep_of_isFibOstrowskiRep (Or.inl rfl) hc) (by omega)]
  simp_rw [convNum_goldenRatio]
  exact sum_Icc_shift_add_one (fun k ↦ (c k : ℤ) * (Nat.fib (k + 1) : ℤ)) (r - 1) (R - 1) ▸
    by rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]

/-- If `b` has Fibonacci Ostrowski representation on `[r, R]` with `3 ≤ r`, then
`round (b * (Real.goldenRatio + 2)) = ∑_{k=r}^R c_k L_{k+1}`. -/
theorem round_mul_goldenRatio_add_two_of_isFibOstrowskiRep {b r R : ℕ} {c : ℕ → ℕ}
    (hc : IsFibOstrowskiRep b r R c) (hr : 3 ≤ r) :
    round ((b : ℝ) * (Real.goldenRatio + 2)) =
      ∑ k ∈ Finset.Icc r R, (c k : ℤ) * (Nat.lucas (k + 1) : ℤ) := by
  have hb : 1 ≤ b := (Nat.fib_pos.mpr (by omega)).trans_le hc.fib_le_left
  have hrR : r ≤ R := hc.2.1
  have ht_pos : 0 < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
  rw [round_mul_eq_sum_convNum irrational_goldenRatio_add_two ht_pos hb
    (isOstrowskiRangeRep_of_isFibOstrowskiRep (Or.inr rfl) hc) (by omega)]
  simp_rw [convNum_goldenRatio_add_two]
  exact sum_Icc_shift_add_one (fun k ↦ (c k : ℤ) * (Nat.lucas (k + 1) : ℤ)) (r - 1) (R - 1) ▸
    by rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]

private lemma cfSignedDiff_eq_of_goldenRatio_or_add_two {t : ℝ}
    (ht : t = Real.goldenRatio ∨ t = Real.goldenRatio + 2) (k : ℕ) :
    cfSignedDiff t k = (-1 : ℝ) ^ k / Real.goldenRatio ^ (k + 1) := by
  rcases ht with rfl | rfl; · exact cfSignedDiff_goldenRatio k
  exact cfSignedDiff_goldenRatio_add_two k

private lemma distInt_eq_min_abs_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    Real.distInt x = min |x| (1 - |x|) := by
  have hsymm : Real.distInt x = Real.distInt |x| := by
    rcases le_or_gt 0 x with h0 | h0; · rw [abs_of_nonneg h0]
    rw [abs_of_neg h0, Real.distInt_neg]
  rw [hsymm]
  have hnn : 0 ≤ |x| := abs_nonneg x
  by_cases hle : |x| ≤ 1 / 2
  · have h0 := PaperLib.Real.distInt_eq_abs_sub_int_of_le_half
      (y := |x|) (m := 0) (by simpa using hle)
    have hdist : Real.distInt |x| = |x| := by simpa [abs_of_nonneg hnn] using h0
    rw [hdist, min_eq_left (by linarith)]
  · have h1 : |(|x| - (1 : ℤ))| ≤ 1 / 2 := by
      rw [Int.cast_one, abs_of_neg (by linarith)]; linarith
    have hdist : Real.distInt |x| = 1 - |x| := by
      rw [PaperLib.Real.distInt_eq_abs_sub_int_of_le_half h1, Int.cast_one,
        abs_of_neg (by linarith)]; ring
    rw [hdist, min_eq_right (by linarith)]

/-- For `t = Real.goldenRatio` or `t = Real.goldenRatio + 2`, if `b > 0` has Fibonacci Ostrowski
representation on `[r, R]`, then `1 / Real.goldenRatio^(r + 1) < Real.distInt (b * t)`. -/
theorem inv_goldenRatio_pow_lt_distInt_of_isFibOstrowskiRep {t : ℝ}
    (ht : t = Real.goldenRatio ∨ t = Real.goldenRatio + 2) {b r R : ℕ} {c : ℕ → ℕ}
    (hb : 0 < b) (hc : IsFibOstrowskiRep b r R c) :
    1 / Real.goldenRatio ^ (r + 1) < Real.distInt ((b : ℝ) * t) := by
  have hr2 : 2 ≤ r := hc.1
  have hrR : r ≤ R := hc.2.1
  have hc_range := isOstrowskiRangeRep_of_isFibOstrowskiRep ht hc
  obtain ⟨hlo, hhi⟩ := ostrowski_signedDiff_bounds (irrational_of_goldenRatio_or_add_two ht)
    (pos_of_goldenRatio_or_add_two ht) hb hc_range
  rw [Nat.sub_add_cancel (by omega), hc.2.2.2.2.1, Nat.cast_one, sub_self, zero_mul, zero_sub,
    abs_neg] at hlo
  rw [Nat.sub_add_cancel (by omega), hc.2.2.2.2.1, Nat.cast_one, one_mul] at hhi
  set x : ℝ := ∑ k ∈ Finset.Icc (r - 1) (R - 1), (c (k + 1) : ℝ) * cfSignedDiff t k
  have hdist_eq : Real.distInt ((b : ℝ) * t) = Real.distInt x := by
    have hdiff := mul_sub_sum_convNum_eq_sum_cfSignedDiff hc_range.2.1
    have hbt : (b : ℝ) * t =
        x + ((∑ k ∈ Finset.Icc (r - 1) (R - 1), (c (k + 1) : ℤ) * convNum t k : ℤ) : ℝ) := by
      linarith
    rw [hbt, Real.distInt_add_intCast]
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hDr : |cfSignedDiff t r| = 1 / Real.goldenRatio ^ (r + 1) := by
    rw [cfSignedDiff_eq_of_goldenRatio_or_add_two ht r, abs_div, abs_neg_one_pow,
      abs_of_pos (pow_pos hφ_pos _)]
  have hDr_sub : |cfSignedDiff t (r - 1) - cfSignedDiff t r| =
      1 / Real.goldenRatio ^ (r - 1) := by
    rw [cfSignedDiff_eq_of_goldenRatio_or_add_two ht (r - 1),
      cfSignedDiff_eq_of_goldenRatio_or_add_two ht r]
    have hr_succ : (r - 1) + 1 = r := by omega
    have hpow_r : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
      conv_lhs => rw [← hr_succ, pow_succ]
      ring
    rw [hr_succ, hpow_r,
      show (-1 : ℝ) ^ (r - 1) / Real.goldenRatio ^ r -
        -((-1 : ℝ) ^ (r - 1)) / Real.goldenRatio ^ (r + 1) =
        (-1 : ℝ) ^ (r - 1) * (1 / Real.goldenRatio ^ r + 1 / Real.goldenRatio ^ (r + 1)) by ring,
      abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (by positivity)]
    have hsq := Real.goldenRatio_sq
    have hpow2 :
        Real.goldenRatio ^ (r + 1) = Real.goldenRatio ^ (r - 1) * Real.goldenRatio ^ 2 := by
      rw [← pow_add, show (r - 1) + 2 = r + 1 by omega]
    have hpow1 : Real.goldenRatio ^ r = Real.goldenRatio ^ (r - 1) * Real.goldenRatio := by
      rw [← pow_succ, hr_succ]
    have hstep : 1 / (Real.goldenRatio ^ (r - 1) * Real.goldenRatio) =
        Real.goldenRatio / (Real.goldenRatio ^ (r - 1) * Real.goldenRatio ^ 2) := by
      have hm :=
        mul_div_mul_right (1 : ℝ) (Real.goldenRatio ^ (r - 1) * Real.goldenRatio) hφ_pos.ne'
      rw [one_mul, mul_assoc, ← sq] at hm; exact hm.symm
    rw [hpow2, hpow1, hstep, ← add_div, ← hsq, mul_comm (Real.goldenRatio ^ (r - 1)),
      div_mul_eq_div_div, div_self (pow_ne_zero 2 hφ_pos.ne')]
  rw [hDr] at hlo; rw [hDr_sub] at hhi
  have hpow_gt1 : 1 < Real.goldenRatio ^ (r - 1) := one_lt_pow₀ hφ_gt1 (by omega)
  have hx_lt1 : |x| < 1 := hhi.trans ((div_lt_one (pow_pos hφ_pos _)).mpr hpow_gt1)
  rw [hdist_eq, distInt_eq_min_abs_of_abs_lt_one hx_lt1, lt_min_iff]
  refine ⟨hlo, ?_⟩
  have hge3 : Real.goldenRatio ^ 3 ≤ Real.goldenRatio ^ (r + 1) :=
    pow_le_pow_right₀ hφ_gt1.le (by omega)
  have hφ3 : Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 + Real.goldenRatio := by
    nlinarith [Real.goldenRatio_sq]
  have hnum_gt1 : 1 < Real.goldenRatio ^ (r + 1) - Real.goldenRatio ^ 2 := by linarith
  have h1_sub : 1 - 1 / Real.goldenRatio ^ (r - 1) =
      (Real.goldenRatio ^ (r + 1) - Real.goldenRatio ^ 2) / Real.goldenRatio ^ (r + 1) := by
    have hpow2 :
        Real.goldenRatio ^ (r + 1) = Real.goldenRatio ^ (r - 1) * Real.goldenRatio ^ 2 := by
      rw [← pow_add, show (r - 1) + 2 = r + 1 by omega]
    rw [sub_div, div_self (pow_ne_zero _ hφ_pos.ne'), hpow2,
      mul_comm (Real.goldenRatio ^ (r - 1)), div_mul_eq_div_div,
      div_self (pow_ne_zero 2 hφ_pos.ne')]
  have hdiv_gt : 1 / Real.goldenRatio ^ (r + 1) < 1 - 1 / Real.goldenRatio ^ (r - 1) := by
    rw [h1_sub]; exact div_lt_div_of_pos_right hnum_gt1 (pow_pos hφ_pos _)
  linarith

end Papers.arxiv_2607_00825
