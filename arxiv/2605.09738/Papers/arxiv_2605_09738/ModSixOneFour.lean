module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liubomir Chiriac and Andrei Jorza,
"Lacunary recurrences and 2-adic properties of Eisenstein series", arXiv:2605.09738
(2026-06-02), https://arxiv.org/abs/2605.09738v2. Original paper copyright (c) 2026 Liubomir
Chiriac and Andrei Jorza, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Papers.arxiv_2605_09738.EisensteinCoeff

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recurrence and 2-Adic Valuation Analysis for Weights $6n + 2$ and $6n + 4$

This module formalizes Section 3 Case 1 ($k = 6n + 2$, $n \ge 1$) and Case 3 ($k = 6n + 4$,
$n \ge 1$) of the paper. Starting from Romik's recurrence for $G_{6n + 2}$ and the
Mertens–Rolen recurrence for $G_{6n + 4}$, we fold symmetric summands into paired sums over
`Finset.Icc 1 ((n + 1) / 2)` and `Finset.Icc 1 (n / 2 + 1)`, derive exact $2$-adic valuation
formulas for the paired coefficients, identify the unique distinguished summand containing a
power-of-two weight $P$ with $v_2(k) < v_2(P)$, and establish the lower-bound and $\mu$-strictness
inequalities for every remaining summand.

## Main declarations

- `romikCoeff`, `romikCoeff_symm`, `romikCoeff_pos`, `v2_romikCoeff`, `romikPairedCoeff`:
  Romik's weight-$(6n + 2)$ coefficients, symmetry, positivity, and $2$-adic valuation.
- `eisensteinG_six_mul_add_two_eq_paired_sum`, `six_mul_add_two_recurrence_analysis`: paired
  recurrence for $G_{6n + 2}$ and full distinguished/non-distinguished valuation analysis.
- `mrFourLHS`, `mrFourA`, `mrFourB`, `mrFourPairedCoeff`, `mul_mrFourLHS`, `v2_mrFourLHS`,
  `mrFourA_symm`, `mrFour_middle_mul`, `v2_mrFour_middle`, `mrFour_paired_mul`, `v2_mrFour_paired`,
  `v2_mrFourA`: Mertens–Rolen weight-$(6n + 4)$ coefficients, combinatorial identities, and $2$-adic
  valuations.
- `eisensteinG_six_mul_add_four_eq_paired_sum`, `six_mul_add_four_recurrence_analysis`: paired
  recurrence for $G_{6n + 4}$ and full distinguished/non-distinguished valuation analysis.

## Source correspondence

- `EisenRecCoefv3.tex`:
  - Section 3, Case 1 (lines 143–192): Romik's identity for $k = 6n + 2$, pairing, and valuation
    analysis for the middle term, one-power-of-$2$ term, and non-power-of-$2$ terms.
  - Section 3, Case 3 (lines 270–317): Mertens–Rolen identity for $k = 6n + 4$, pairing, and
    valuation analysis for the middle term, one-power-of-$2$ term, and non-power-of-$2$ terms.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_09738

open UpperHalfPlane _root_.ModularForm
open scoped MatrixGroups ModularForm

/-- Local decidability instance for `IsPowerOfTwo` via `Nat.popcount`. -/
local instance instDecidablePredIsPowerOfTwo : DecidablePred IsPowerOfTwo :=
  fun n ↦ decidable_of_iff (n.popcount = 1) popcount_eq_one_iff_isPowerOfTwo

/-! ### 1. Combinatorial, Multiplicity, and Pairing Helpers -/

private lemma distinguished_pow_pair_facts {k Q r : ℕ} (hk2 : ¬ IsPowerOfTwo k)
    (hQ2 : ¬ IsPowerOfTwo Q) (hQ1 : 1 ≤ Q) (hQlt : Q < 2 ^ (r + 1)) (hk_eq : k = 2 ^ r + Q) :
    multiplicity 2 k < multiplicity 2 (2 ^ r) ∧ multiplicity 2 Q = multiplicity 2 k ∧
      mu Q = mu k := by
  have hq_mult := multiplicity_two_lt_of_lt_two_pow hQ1 hQlt hQ2
  have hr_mult : multiplicity 2 (2 ^ r) = r := multiplicity_two_two_pow r
  have hne : multiplicity 2 (2 ^ r) ≠ multiplicity 2 Q := by omega
  have hadd := multiplicity_two_add_eq_min (Nat.two_pow_pos r) hQ1 hne
  rw [← hk_eq] at hadd
  rw [hr_mult] at hadd ⊢
  have heq : multiplicity 2 Q = multiplicity 2 k := by omega
  exact ⟨by omega, heq, by rw [mu_of_not_isPowerOfTwo hQ2, mu_of_not_isPowerOfTwo hk2, heq]⟩

private lemma mu_lt_add_of_multiplicity_le {k A B : ℕ} (hk2 : ¬ IsPowerOfTwo k)
    (hA2 : ¬ IsPowerOfTwo A) (hB2 : ¬ IsPowerOfTwo B) (hk0 : k ≠ 0) (hdvd : 2 ∣ k)
    (hkA : multiplicity 2 k ≤ multiplicity 2 A) (hkB : multiplicity 2 k ≤ multiplicity 2 B) :
    mu k < mu A + mu B := by
  have hk_pos : 1 ≤ multiplicity 2 k := by
    rcases hdvd with ⟨q, hq⟩
    exact (multiplicity_dvd_iff_le hk0).mp ⟨q, by omega⟩
  rw [mu_of_not_isPowerOfTwo hk2, mu_of_not_isPowerOfTwo hA2, mu_of_not_isPowerOfTwo hB2]
  have hpowA : 2 ^ (multiplicity 2 k - 1) ≤ 2 ^ (multiplicity 2 A - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpowB : 2 ^ (multiplicity 2 k - 1) ≤ 2 ^ (multiplicity 2 B - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ (multiplicity 2 k - 1) := Nat.two_pow_pos _
  omega

private lemma multiplicity_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity 2 (a * b) = multiplicity 2 a + multiplicity 2 b := by
  have hcast : ((multiplicity 2 (a * b) : ℤ) : WithTop ℤ) =
      (((multiplicity 2 a + multiplicity 2 b : ℕ) : ℤ) : WithTop ℤ) := by
    rw [← v2_natCast (mul_ne_zero ha hb), Nat.cast_mul, v2_mul, v2_natCast ha, v2_natCast hb]
    push_cast; rfl
  exact Int.ofNat.inj (WithTop.coe_inj.mp hcast)

private lemma multiplicity_two_of_odd {a : ℕ} (ha : a % 2 = 1) : multiplicity 2 a = 0 := by
  by_contra hpos
  have hdvd : 2 ^ 1 ∣ a := (multiplicity_dvd_iff_le (by omega : a ≠ 0)).mpr (by omega)
  omega

private lemma min_multiplicity_two_le_add {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    min (multiplicity 2 a) (multiplicity 2 b) ≤ multiplicity 2 (a + b) := by
  have hdvd_a : 2 ^ min (multiplicity 2 a) (multiplicity 2 b) ∣ a :=
    (multiplicity_dvd_iff_le ha).mpr (min_le_left _ _)
  have hdvd_b : 2 ^ min (multiplicity 2 a) (multiplicity 2 b) ∣ b :=
    (multiplicity_dvd_iff_le hb).mpr (min_le_right _ _)
  exact (multiplicity_dvd_iff_le (by omega : a + b ≠ 0)).mp (Nat.dvd_add hdvd_a hdvd_b)

private lemma v2_div_eq_sub {x y : ℚ} {a b : ℤ}
    (hx : v2 x = (a : WithTop ℤ)) (hy : v2 y = (b : WithTop ℤ)) :
    v2 (x / y) = ((a - b : ℤ) : WithTop ℤ) := by
  obtain ⟨hx0, hxa⟩ := v2_eq_coe_iff.mp hx
  obtain ⟨hy0, hyb⟩ := v2_eq_coe_iff.mp hy
  rw [v2_div_of_ne_zero hx0 hy0, hxa, hyb]

private lemma popcount_add_popcount_of_add_eq_two_pow_sub_one {r a b : ℕ}
    (h : a + b = 2 ^ r - 1) : a.popcount + b.popcount = r := by
  rcases r with _ | r
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [ha0, hb0]
  · have hlt : a < 2 ^ (r + 1) := by
      have hpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hsub : b = 2 ^ (r + 1) - 1 - a := by omega
    rw [hsub, add_comm]
    exact Nat.popcount_two_pow_sub_one_sub hlt

private lemma eisensteinG_congr {a b : ℕ} (hab : a = b) (ha : 3 ≤ a) (τ : ℍ) :
    _root_.ModularForm.eisensteinG ha τ = _root_.ModularForm.eisensteinG (hab ▸ ha) τ := by
  subst hab; rfl

private lemma sum_Icc_paired (M : ℕ) (f : ℕ → ℂ)
    (hf : ∀ j ∈ Finset.Icc 1 M, f (M + 1 - j) = f j) :
    ∑ j ∈ Finset.Icc 1 M, f j =
      ∑ j ∈ Finset.Icc 1 ((M + 1) / 2), if 2 * j = M + 1 then f j else 2 * f j := by
  rcases Nat.even_or_odd M with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : (m + m + 1) / 2 = m := by omega
    rw [hhalf]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m + m)) (fun j ↦ j ≤ m) f
    rw [← hsplit]
    have hleft : (Finset.Icc 1 (m + m)).filter (fun j ↦ j ≤ m) = Finset.Icc 1 m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hright : ∑ j ∈ (Finset.Icc 1 (m + m)).filter (fun j ↦ ¬ j ≤ m), f j =
        ∑ j ∈ Finset.Icc 1 m, f j := by
      refine Finset.sum_bij (fun j _ ↦ m + m + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro j hj
        refine ⟨m + m + 1 - j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          omega
        · simp only [Finset.mem_Icc] at hj
          omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        exact (hf j (Finset.mem_Icc.mpr hj.1)).symm
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [ite_eq_right (by omega), two_mul]
  · have hhalf : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hhalf]
    have hsplit :=
      Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * m + 1)) (fun j ↦ j ≤ m) f
    rw [← hsplit]
    have hleft : (Finset.Icc 1 (2 * m + 1)).filter (fun j ↦ j ≤ m) = Finset.Icc 1 m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hS2 : (Finset.Icc 1 (2 * m + 1)).filter (fun j ↦ ¬ j ≤ m) =
        insert (m + 1) ((Finset.Icc 1 (2 * m + 1)).filter (fun j ↦ m + 2 ≤ j)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ (Finset.Icc 1 (2 * m + 1)).filter (fun j ↦ m + 2 ≤ j) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hright : ∑ j ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun j ↦ m + 2 ≤ j), f j =
        ∑ j ∈ Finset.Icc 1 m, f j := by
      refine Finset.sum_bij (fun j _ ↦ 2 * m + 1 + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro j hj
        refine ⟨2 * m + 1 + 1 - j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          omega
        · simp only [Finset.mem_Icc] at hj
          omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        exact (hf j (Finset.mem_Icc.mpr hj.1)).symm
    have hsplitR : ∑ j ∈ Finset.Icc 1 (m + 1),
        (if 2 * j = 2 * m + 1 + 1 then f j else 2 * f j) =
        f (m + 1) + ∑ j ∈ Finset.Icc 1 m, 2 * f j := by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hm1 : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hm1, ite_eq_left (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      exact ite_eq_right (by omega)
    rw [hleft, hS2, Finset.sum_insert hnot, hright, hsplitR]
    have hsum_two : ∑ x ∈ Finset.Icc 1 m, (f x + f x) = ∑ j ∈ Finset.Icc 1 m, 2 * f j :=
      Finset.sum_congr rfl fun j _ ↦ (two_mul (f j)).symm
    calc (∑ x ∈ Finset.Icc 1 m, f x) + (f (m + 1) + ∑ x ∈ Finset.Icc 1 m, f x)
      _ = f (m + 1) + ∑ x ∈ Finset.Icc 1 m, (f x + f x) := by
        rw [add_left_comm, ← Finset.sum_add_distrib]
      _ = f (m + 1) + ∑ j ∈ Finset.Icc 1 m, 2 * f j := by rw [hsum_two]

private lemma unique_isPowerOfTwo_in_Icc {a b x y : ℕ} (hb : b < 2 * a)
    (hxa : a ≤ x) (hxb : x ≤ b) (hx : IsPowerOfTwo x)
    (hya : a ≤ y) (hyb : y ≤ b) (hy : IsPowerOfTwo y) : x = y := by
  rw [isPowerOfTwo_def] at hx hy
  rcases hx with ⟨r, rfl⟩
  rcases hy with ⟨s, rfl⟩
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · have h2 : 2 * 2 ^ r ≤ 2 ^ s := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hlt
    omega
  · rfl
  · have h2 : 2 * 2 ^ s ≤ 2 ^ r := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hgt
    omega

private lemma exists_two_pow_in_even_Icc {n b : ℕ} (hn : 1 ≤ n) (hb4 : 4 * n ≤ b)
    (hb : b ≤ 4 * n + 2) :
    ∃ r : ℕ, 2 ≤ r ∧ 2 * n + 2 ≤ 2 ^ r ∧ 2 ^ r ≤ b := by
  set r : ℕ := Nat.log 2 b
  have hb0 : b ≠ 0 := by omega
  have hle : 2 ^ r ≤ b := Nat.pow_log_le_self 2 hb0
  have hlt : b < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two b
  have hr2 : 2 ≤ r := by
    by_contra hr
    have hr_le : r ≤ 1 := by omega
    have hpow_le : 2 ^ r ≤ 2 := by
      calc 2 ^ r ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hr_le
        _ = 2 := by decide
    rw [pow_succ'] at hlt
    omega
  have hev : 2 ∣ 2 ^ r := ⟨2 ^ (r - 1), by
    rw [← pow_succ', show r - 1 + 1 = r by omega]⟩
  rw [pow_succ'] at hlt
  refine ⟨r, hr2, ?_, hle⟩
  rcases hev with ⟨q, hq⟩
  omega

/-! ### 2. Case 1: $k = 6n + 2$ ($n \ge 1$) -/

/-- Romik's recurrence coefficient $c_j$ in
$G_{6n + 2} = \sum_{j = 1}^n c_j G_{2n + 2j} G_{4n - 2j + 2}$ ($n \ge 1$, $1 \le j \le n$). -/
def romikCoeff (n j : ℕ) : ℚ :=
  ((4 * n + 1).factorial : ℚ) / ((6 * n + 1 : ℚ) * ((2 * n).factorial : ℚ) ^ 2) *
    (((2 * n).choose (2 * j - 1) : ℚ) / ((6 * n).choose (2 * n + 2 * j - 1) : ℚ))

theorem romikCoeff_def (n j : ℕ) :
    romikCoeff n j =
      ((4 * n + 1).factorial : ℚ) / ((6 * n + 1 : ℚ) * ((2 * n).factorial : ℚ) ^ 2) *
        (((2 * n).choose (2 * j - 1) : ℚ) / ((6 * n).choose (2 * n + 2 * j - 1) : ℚ)) := by
  rw [romikCoeff]

/-- Symmetry of Romik's coefficients: $c_{n + 1 - j} = c_j$ for $1 \le j \le n$. -/
theorem romikCoeff_symm {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    romikCoeff n (n + 1 - j) = romikCoeff n j := by
  have hj' := Finset.mem_Icc.mp hj
  rw [romikCoeff_def, romikCoeff_def]
  have h1 : 2 * (n + 1 - j) - 1 = 2 * n - (2 * j - 1) := by omega
  have h2 : 2 * n + 2 * (n + 1 - j) - 1 = 6 * n - (2 * n + 2 * j - 1) := by omega
  rw [h1, Nat.choose_symm (by omega : 2 * j - 1 ≤ 2 * n),
    h2, Nat.choose_symm (by omega : 2 * n + 2 * j - 1 ≤ 6 * n)]

/-- Positivity of Romik's coefficients for $n \ge 1$ and $1 \le j \le n$. -/
theorem romikCoeff_pos {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Finset.Icc 1 n) :
    0 < romikCoeff n j := by
  have hj' := Finset.mem_Icc.mp hj
  rw [romikCoeff_def]
  have hc1 : (0 : ℚ) < (2 * n).choose (2 * j - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : (0 : ℚ) < (6 * n).choose (2 * n + 2 * j - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfac1 : (0 : ℚ) < (4 * n + 1).factorial :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac2 : (0 : ℚ) < (2 * n).factorial :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlin : (0 : ℚ) < 6 * n + 1 := by exact_mod_cast (by omega : 0 < 6 * n + 1)
  exact mul_pos (div_pos hfac1 (mul_pos hlin (pow_pos hfac2 2))) (div_pos hc1 hc2)

private lemma romikCoeff_eq_factorial_div {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    romikCoeff n j =
      (((4 * n + 1).factorial * (2 * n + 2 * j - 1).factorial *
          (4 * n - 2 * j + 1).factorial : ℕ) : ℚ) /
        (((6 * n + 1).factorial * (2 * n).factorial * (2 * j - 1).factorial *
            (2 * n - 2 * j + 1).factorial : ℕ) : ℚ) := by
  have hj' := Finset.mem_Icc.mp hj
  rw [romikCoeff_def]
  have hch1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j - 1 ≤ 2 * n)
  have hch2 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * n + 2 * j - 1 ≤ 6 * n)
  have hsub1 : 2 * n - (2 * j - 1) = 2 * n - 2 * j + 1 := by omega
  have hsub2 : 6 * n - (2 * n + 2 * j - 1) = 4 * n - 2 * j + 1 := by omega
  rw [hsub1] at hch1
  rw [hsub2] at hch2
  have hq1 : ((2 * n).choose (2 * j - 1) : ℚ) * ((2 * j - 1).factorial : ℚ) *
      ((2 * n - 2 * j + 1).factorial : ℚ) = ((2 * n).factorial : ℚ) := by exact_mod_cast hch1
  have hq2 : ((6 * n).choose (2 * n + 2 * j - 1) : ℚ) *
      ((2 * n + 2 * j - 1).factorial : ℚ) * ((4 * n - 2 * j + 1).factorial : ℚ) =
      ((6 * n).factorial : ℚ) := by exact_mod_cast hch2
  have hfac6 : ((6 * n + 1).factorial : ℚ) = (6 * n + 1 : ℚ) * ((6 * n).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne_c2 : ((6 * n).choose (2 * n + 2 * j - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hne_f2n : ((2 * n).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_f2j : ((2 * j - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_f2nj : ((2 * n - 2 * j + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_6n1 : (6 * n + 1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : 6 * n + 1 ≠ 0)
  have hne_f6n : ((6 * n).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_fA : ((2 * n + 2 * j - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_fB : ((4 * n - 2 * j + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc1_eq : ((2 * n).choose (2 * j - 1) : ℚ) =
      ((2 * n).factorial : ℚ) /
        (((2 * j - 1).factorial : ℚ) * ((2 * n - 2 * j + 1).factorial : ℚ)) := by
    rw [← hq1]; field_simp [hne_f2j, hne_f2nj]
  have hc2_eq : ((6 * n).choose (2 * n + 2 * j - 1) : ℚ) =
      ((6 * n).factorial : ℚ) /
        (((2 * n + 2 * j - 1).factorial : ℚ) * ((4 * n - 2 * j + 1).factorial : ℚ)) := by
    rw [← hq2]; field_simp [hne_fA, hne_fB]
  rw [hc1_eq, hc2_eq]
  push_cast
  rw [hfac6]
  field_simp [hne_6n1, hne_f2n, hne_f2j, hne_f2nj, hne_f6n, hne_fA, hne_fB]

/-- Exact $2$-adic valuation of Romik's coefficient $c_j$ for $n \ge 1$ and $1 \le j \le n$. -/
theorem v2_romikCoeff {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Finset.Icc 1 n) :
    v2 (romikCoeff n j) =
      (((((6 * n + 2).popcount : ℤ) - 2 + (multiplicity 2 (6 * n + 2) : ℤ) +
        ((2 * j - 1).popcount : ℤ) + ((2 * n - 2 * j + 1).popcount : ℤ) -
        ((2 * n + 2 * j - 1).popcount : ℤ) - ((4 * n - 2 * j + 1).popcount : ℤ)) : ℤ) :
        WithTop ℤ) := by
  have hj' := Finset.mem_Icc.mp hj
  rw [romikCoeff_eq_factorial_div hj]
  set A : ℕ :=
    (4 * n + 1).factorial * (2 * n + 2 * j - 1).factorial * (4 * n - 2 * j + 1).factorial
  set B : ℕ :=
    (6 * n + 1).factorial * (2 * n).factorial * (2 * j - 1).factorial *
      (2 * n - 2 * j + 1).factorial
  have hA0 : A ≠ 0 := by positivity
  have hB0 : B ≠ 0 := by positivity
  rw [v2_div_eq_sub (v2_natCast hA0) (v2_natCast hB0)]
  have hmA : multiplicity 2 A =
      multiplicity 2 (4 * n + 1).factorial +
        multiplicity 2 (2 * n + 2 * j - 1).factorial +
        multiplicity 2 (4 * n - 2 * j + 1).factorial := by
    dsimp [A]
    rw [multiplicity_two_mul (by positivity) (by positivity),
      multiplicity_two_mul (by positivity) (by positivity)]
  have hmB : multiplicity 2 B =
      multiplicity 2 (6 * n + 1).factorial + multiplicity 2 (2 * n).factorial +
        multiplicity 2 (2 * j - 1).factorial +
        multiplicity 2 (2 * n - 2 * j + 1).factorial := by
    dsimp [B]
    rw [multiplicity_two_mul (by positivity) (by positivity),
      multiplicity_two_mul (by positivity) (by positivity),
      multiplicity_two_mul (by positivity) (by positivity)]
  have hleg1 := Nat.multiplicity_two_factorial_add_popcount (4 * n + 1)
  have hleg2 := Nat.multiplicity_two_factorial_add_popcount (2 * n + 2 * j - 1)
  have hleg3 := Nat.multiplicity_two_factorial_add_popcount (4 * n - 2 * j + 1)
  have hleg4 := Nat.multiplicity_two_factorial_add_popcount (6 * n + 1)
  have hleg5 := Nat.multiplicity_two_factorial_add_popcount (2 * n)
  have hleg6 := Nat.multiplicity_two_factorial_add_popcount (2 * j - 1)
  have hleg7 := Nat.multiplicity_two_factorial_add_popcount (2 * n - 2 * j + 1)
  have hs4n1 : (4 * n + 1).popcount = (2 * n).popcount + 1 := by
    rw [show 4 * n + 1 = 2 * (2 * n) + 1 by ring, Nat.popcount_two_mul_add_one]
  have hsub := popcount_sub_one_eq (n := 6 * n + 2) (by omega)
  have h6n1 : 6 * n + 2 - 1 = 6 * n + 1 := by omega
  rw [h6n1] at hsub
  congr 1
  omega

/-- Paired Romik coefficient for $k = 6n + 2$, doubling non-middle symmetric summands. -/
def romikPairedCoeff (n j : ℕ) : ℚ :=
  if 2 * j = n + 1 then romikCoeff n j else 2 * romikCoeff n j

theorem romikPairedCoeff_def (n j : ℕ) :
    romikPairedCoeff n j = if 2 * j = n + 1 then romikCoeff n j else 2 * romikCoeff n j := by
  rw [romikPairedCoeff]

/-- Positivity of `romikPairedCoeff n j` for $n \ge 1$ and $1 \le j \le (n + 1) / 2$. -/
theorem romikPairedCoeff_pos {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Finset.Icc 1 ((n + 1) / 2)) :
    0 < romikPairedCoeff n j := by
  have hj' := Finset.mem_Icc.mp hj
  have hj_le : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
  have hc := romikCoeff_pos hn hj_le
  rw [romikPairedCoeff_def]
  split_ifs <;> linarith

/-- **Paired weight-$(6n + 2)$ recurrence** for $G_{6n + 2}$ ($n \ge 1$). -/
theorem eisensteinG_six_mul_add_two_eq_paired_sum {n : ℕ} (hn : 1 ≤ n) (τ : ℍ) :
    _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 2) τ =
      ∑ j ∈ (Finset.Icc 1 ((n + 1) / 2)).attach,
        ((romikPairedCoeff n j.1 : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG
            (by have := Finset.mem_Icc.mp j.2; omega : 3 ≤ 2 * n + 2 * j.1) τ *
          _root_.ModularForm.eisensteinG
            (by have := Finset.mem_Icc.mp j.2; omega : 3 ≤ 4 * n - 2 * j.1 + 2) τ := by
  have hrec := _root_.ModularForm.romik_six_mul_add_two_eisensteinG_recurrence hn τ
  have hden : ((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2) ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    exact_mod_cast (by omega : 6 * n + 1 ≠ 0)
  have hsum_unpaired :
      _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 2) τ =
        ∑ j ∈ Finset.Icc 1 n,
          if hj : 1 ≤ j ∧ j ≤ n then
            ((romikCoeff n j : ℚ) : ℂ) *
              _root_.ModularForm.eisensteinG (by omega : 3 ≤ 2 * n + 2 * j) τ *
              _root_.ModularForm.eisensteinG (by omega : 3 ≤ 4 * n - 2 * j + 2) τ
          else 0 := by
    have hdiv : _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 2) τ =
        (((4 * n + 1).factorial : ℂ) /
            ((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2)) *
          ∑ j ∈ (Finset.Icc 1 n).attach,
            (((2 * n).choose (2 * j.1 - 1) : ℂ) /
                ((6 * n).choose (2 * n + 2 * j.1 - 1) : ℂ)) *
              _root_.ModularForm.eisensteinG
                (by have := Finset.mem_Icc.mp j.2; omega : 3 ≤ 2 * n + 2 * j.1) τ *
              _root_.ModularForm.eisensteinG
                (by have := Finset.mem_Icc.mp j.2; omega : 3 ≤ 4 * n - 2 * j.1 + 2) τ := by
      calc _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 2) τ
        _ = (((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2) *
              _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 2) τ) /
            ((6 * n + 1 : ℂ) * ((2 * n).factorial : ℂ) ^ 2) := by
          rw [mul_div_cancel_left₀ _ hden]
        _ = _ := by rw [hrec]; ring
    rw [hdiv, Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 n)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj' := Finset.mem_Icc.mp j.2
    rw [dite_eq_left hj', romikCoeff_def]
    push_cast
    ring
  let f : ℕ → ℂ := fun j ↦
    if hj : 1 ≤ j ∧ j ≤ n then
      ((romikCoeff n j : ℚ) : ℂ) *
        _root_.ModularForm.eisensteinG (by omega : 3 ≤ 2 * n + 2 * j) τ *
        _root_.ModularForm.eisensteinG (by omega : 3 ≤ 4 * n - 2 * j + 2) τ
    else 0
  have hf_symm : ∀ j ∈ Finset.Icc 1 n, f (n + 1 - j) = f j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj_sym : 1 ≤ n + 1 - j ∧ n + 1 - j ≤ n := by omega
    dsimp [f]
    rw [dite_eq_left hj_sym, dite_eq_left hj', romikCoeff_symm hj]
    have hA : 2 * n + 2 * (n + 1 - j) = 4 * n - 2 * j + 2 := by omega
    have hB : 4 * n - 2 * (n + 1 - j) + 2 = 2 * n + 2 * j := by omega
    rw [eisensteinG_congr hA (by omega) τ, eisensteinG_congr hB (by omega) τ]
    ring
  rw [hsum_unpaired, sum_Icc_paired n f hf_symm, ← Finset.sum_attach (Finset.Icc 1 ((n + 1) / 2))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj' := Finset.mem_Icc.mp j.2
  have hj_n : 1 ≤ j.1 ∧ j.1 ≤ n := ⟨hj'.1, by omega⟩
  dsimp [f]
  rw [dite_eq_left hj_n, romikPairedCoeff_def]
  split_ifs <;> push_cast <;> ring

/-- **Complete valuation and $\mu$-analysis for Case 1 ($k = 6n + 2$, $n \ge 1$)**: identifies the
unique distinguished non-middle summand containing a power-of-$2$ weight $P$ with
$v_2(k) < v_2(P)$, and proves every other summand either has valuation strictly exceeding
$\lambda(k)$ or equals $\lambda(k)$ with $\mu(k) < \mu(A) + \mu(B)$. -/
theorem six_mul_add_two_recurrence_analysis {n : ℕ} (hn : 1 ≤ n)
    (hk2 : ¬ IsPowerOfTwo (6 * n + 2)) :
    ∃ j₀ ∈ Finset.Icc 1 ((n + 1) / 2),
      2 * j₀ ≠ n + 1 ∧
      let P := if IsPowerOfTwo (2 * n + 2 * j₀) then 2 * n + 2 * j₀ else 4 * n - 2 * j₀ + 2
      let Q := if IsPowerOfTwo (2 * n + 2 * j₀) then 4 * n - 2 * j₀ + 2 else 2 * n + 2 * j₀
      IsPowerOfTwo P ∧ ¬ IsPowerOfTwo Q ∧
        multiplicity 2 (6 * n + 2) < multiplicity 2 P ∧
        multiplicity 2 Q = multiplicity 2 (6 * n + 2) ∧
        mu Q = mu (6 * n + 2) ∧
        v2 (romikPairedCoeff n j₀) + ((lambda Q : ℤ) : WithTop ℤ) =
          ((lambda (6 * n + 2) : ℤ) : WithTop ℤ) ∧
        ∀ j ∈ Finset.Icc 1 ((n + 1) / 2), j ≠ j₀ →
          let A := 2 * n + 2 * j
          let B := 4 * n - 2 * j + 2
          ((lambda (6 * n + 2) : ℤ) + 1 : WithTop ℤ) ≤
              v2 (romikPairedCoeff n j) + ((lambda A : ℤ) : WithTop ℤ) +
                ((lambda B : ℤ) : WithTop ℤ) ∨
            (v2 (romikPairedCoeff n j) + ((lambda A : ℤ) : WithTop ℤ) +
                ((lambda B : ℤ) : WithTop ℤ) = ((lambda (6 * n + 2) : ℤ) : WithTop ℤ) ∧
              mu (6 * n + 2) < mu A + mu B) := by
  obtain ⟨r, hr2, hlow, hhigh⟩ := exists_two_pow_in_even_Icc hn (b := 4 * n) le_rfl (by omega)
  set j₁ : ℕ := (2 ^ r - 2 * n) / 2
  have hj₁_eq : 2 * n + 2 * j₁ = 2 ^ r := by
    have hev : 2 ∣ 2 ^ r := ⟨2 ^ (r - 1), by
      rw [← pow_succ', show r - 1 + 1 = r by omega]⟩
    rcases hev with ⟨q, hq⟩
    omega
  have hj₁_mem : j₁ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (by omega)
  have hj₁_not_mid : 2 * j₁ ≠ n + 1 := by
    intro hmid
    apply hk2
    rw [isPowerOfTwo_def]
    refine ⟨r + 1, ?_⟩
    rw [pow_succ']
    omega
  set j₀ : ℕ := min j₁ (n + 1 - j₁)
  have hj₀_mem : j₀ ∈ Finset.Icc 1 ((n + 1) / 2) := Finset.mem_Icc.mpr (by omega)
  have hj₀_not_mid : 2 * j₀ ≠ n + 1 := by omega
  have hj₁_pow : IsPowerOfTwo (2 * n + 2 * j₁) := by
    rw [hj₁_eq]
    exact isPowerOfTwo_two_pow r
  have hQ_not_pow : ¬ IsPowerOfTwo (4 * n - 2 * j₁ + 2) := by
    intro hqpow
    have huniq := unique_isPowerOfTwo_in_Icc (a := 2 * n + 2) (b := 4 * n) (by omega)
      (by omega) (by omega) hj₁_pow (by omega) (by omega) hqpow
    apply hk2
    rw [isPowerOfTwo_def]
    refine ⟨r + 1, ?_⟩
    rw [pow_succ']
    omega
  obtain ⟨hP_lt, hQ_eq, hmu_eq⟩ := distinguished_pow_pair_facts hk2 hQ_not_pow (by omega)
    (by rw [pow_succ']; omega) (by omega : 6 * n + 2 = 2 ^ r + (4 * n - 2 * j₁ + 2))
  have hv2_j₁ : v2 (2 * romikCoeff n j₁) + ((lambda (4 * n - 2 * j₁ + 2) : ℤ) : WithTop ℤ) =
      ((lambda (6 * n + 2) : ℤ) : WithTop ℤ) := by
    have hv_c := v2_romikCoeff hn hj₁_mem
    have hsum_pow : (2 * j₁ - 1).popcount + (2 * n - 2 * j₁ + 1).popcount = r := by
      have hsub := popcount_add_popcount_of_add_eq_two_pow_sub_one (r := r)
        (a := 2 * (2 * j₁ - 1)) (b := 2 * n - 2 * j₁ + 1) (by omega)
      rwa [Nat.popcount_two_mul] at hsub
    have hpow_sub : (2 * n + 2 * j₁ - 1).popcount = r := by
      rw [hj₁_eq, Nat.popcount_two_pow_sub_one]
    have hQ_sub := popcount_sub_one_eq (n := 4 * n - 2 * j₁ + 2) (by omega)
    have hQ_m1 : 4 * n - 2 * j₁ + 2 - 1 = 4 * n - 2 * j₁ + 1 := by omega
    rw [hQ_m1, hQ_eq] at hQ_sub
    have h2s_k : 2 ≤ (6 * n + 2).popcount := two_le_popcount_of_not_isPowerOfTwo (by omega) hk2
    have h2s_Q : 2 ≤ (4 * n - 2 * j₁ + 2).popcount :=
      two_le_popcount_of_not_isPowerOfTwo (by omega) hQ_not_pow
    rw [v2_mul, v2_two, hv_c, lambda_of_not_isPowerOfTwo hQ_not_pow,
      lambda_of_not_isPowerOfTwo hk2, Nat.cast_sub h2s_Q, Nat.cast_sub h2s_k]
    rw [show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
    omega
  have hPQ_pair :
      (if IsPowerOfTwo (2 * n + 2 * j₀) then 2 * n + 2 * j₀ else 4 * n - 2 * j₀ + 2) = 2 ^ r ∧
      (if IsPowerOfTwo (2 * n + 2 * j₀) then 4 * n - 2 * j₀ + 2 else 2 * n + 2 * j₀) =
        4 * n - 2 * j₁ + 2 ∧
      romikPairedCoeff n j₀ = 2 * romikCoeff n j₁ := by
    rcases le_total j₁ (n + 1 - j₁) with hle | hge
    · have hj₀_eq : j₀ = j₁ := min_eq_left hle
      rw [hj₀_eq, ite_eq_left hj₁_pow, ite_eq_left hj₁_pow, hj₁_eq, romikPairedCoeff_def,
        ite_eq_right hj₁_not_mid]
      exact ⟨rfl, rfl, rfl⟩
    · have hj₀_eq : j₀ = n + 1 - j₁ := min_eq_right hge
      have hA_eq : 2 * n + 2 * j₀ = 4 * n - 2 * j₁ + 2 := by omega
      have hB_eq : 4 * n - 2 * j₀ + 2 = 2 ^ r := by omega
      rw [hA_eq, ite_eq_right hQ_not_pow, ite_eq_right hQ_not_pow, hB_eq, romikPairedCoeff_def,
        ite_eq_right hj₀_not_mid, hj₀_eq, romikCoeff_symm hj₁_mem]
      exact ⟨rfl, rfl, rfl⟩
  refine ⟨j₀, hj₀_mem, hj₀_not_mid, ?_⟩
  dsimp only
  rw [hPQ_pair.1, hPQ_pair.2.1, hPQ_pair.2.2]
  refine ⟨isPowerOfTwo_two_pow r, hQ_not_pow, hP_lt, hQ_eq, hmu_eq, hv2_j₁, ?_⟩
  intro j hj hjne
  have hj' := Finset.mem_Icc.mp hj
  have hj_n : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
  by_cases hmid : 2 * j = n + 1
  · left
    have hA_eq : 2 * n + 2 * j = 3 * n + 1 := by omega
    have hB_eq : 4 * n - 2 * j + 2 = 3 * n + 1 := by omega
    have hnot_3n1 : ¬ IsPowerOfTwo (3 * n + 1) := by
      intro hpow
      apply hk2
      rw [show 6 * n + 2 = 2 * (3 * n + 1) by ring]
      exact isPowerOfTwo_two_mul_iff.mpr hpow
    have halt := alternating_binary_bound hn hnot_3n1
    have h2s_k : 2 ≤ (6 * n + 2).popcount := two_le_popcount_of_not_isPowerOfTwo (by omega) hk2
    have h2s_3 : 2 ≤ (3 * n + 1).popcount :=
      two_le_popcount_of_not_isPowerOfTwo (by omega) hnot_3n1
    have hsub3 := popcount_sub_one_eq (n := 3 * n + 1) (by omega)
    have h3m1 : 3 * n + 1 - 1 = 3 * n := by omega
    rw [h3m1] at hsub3
    have hs6 : (6 * n + 2).popcount = (3 * n + 1).popcount := by
      rw [show 6 * n + 2 = 2 * (3 * n + 1) by ring, Nat.popcount_two_mul]
    have hm6 : multiplicity 2 (6 * n + 2) = multiplicity 2 (3 * n + 1) + 1 := by
      rw [show 6 * n + 2 = 2 * (3 * n + 1) by ring]
      exact multiplicity_two_two_mul (by omega)
    have hv := v2_romikCoeff hn hj_n
    have h2j1 : 2 * j - 1 = n := by omega
    have h2nj1 : 2 * n - 2 * j + 1 = n := by omega
    have h2n2j1 : 2 * n + 2 * j - 1 = 3 * n := by omega
    have h4n2j1 : 4 * n - 2 * j + 1 = 3 * n := by omega
    rw [h2j1, h2nj1, h2n2j1, h4n2j1] at hv
    rw [romikPairedCoeff_def, ite_eq_left hmid, hA_eq, hB_eq, hv,
      lambda_of_not_isPowerOfTwo hk2, lambda_of_not_isPowerOfTwo hnot_3n1,
      Nat.cast_sub h2s_k, Nat.cast_sub h2s_3,
      ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_le_coe]
    omega
  · have hA_not_pow : ¬ IsPowerOfTwo (2 * n + 2 * j) := by
      intro hApow
      have huniq := unique_isPowerOfTwo_in_Icc (a := 2 * n + 2) (b := 4 * n) (by omega)
        (by omega) (by omega) hApow (by omega) (by omega) hj₁_pow
      have hjj₁ : j = j₁ := by omega
      have hle_sym : j ≤ n + 1 - j := by omega
      have hj₀_eq : j₀ = j := by
        dsimp [j₀]
        rw [min_eq_left (by omega : j₁ ≤ n + 1 - j₁)]
        exact hjj₁.symm
      exact hjne hj₀_eq.symm
    have hB_not_pow : ¬ IsPowerOfTwo (4 * n - 2 * j + 2) := by
      intro hBpow
      have huniq := unique_isPowerOfTwo_in_Icc (a := 2 * n + 2) (b := 4 * n) (by omega)
        (by omega) (by omega) hBpow (by omega) (by omega) hj₁_pow
      have hjj₁ : n + 1 - j = j₁ := by omega
      have hj₀_eq : j₀ = j := by
        dsimp [j₀]
        rw [min_eq_right (by omega : n + 1 - j₁ ≤ j₁)]
        omega
      exact hjne hj₀_eq.symm
    have h2s_k : 2 ≤ (6 * n + 2).popcount := two_le_popcount_of_not_isPowerOfTwo (by omega) hk2
    have h2s_A : 2 ≤ (2 * n + 2 * j).popcount :=
      two_le_popcount_of_not_isPowerOfTwo (by omega) hA_not_pow
    have h2s_B : 2 ≤ (4 * n - 2 * j + 2).popcount :=
      two_le_popcount_of_not_isPowerOfTwo (by omega) hB_not_pow
    have hsubA := popcount_sub_one_eq (n := 2 * n + 2 * j) (by omega)
    have hsubB := popcount_sub_one_eq (n := 4 * n - 2 * j + 2) (by omega)
    have hBm1 : 4 * n - 2 * j + 2 - 1 = 4 * n - 2 * j + 1 := by omega
    rw [hBm1] at hsubB
    have hcarryA := popcount_add_ge_one_add_multiplicity
      (x := 2 * j - 1) (y := 2 * n - 2 * j + 1) (N := 2 * n + 2 * j) (by omega) hA_not_pow
    have hcarryB := popcount_add_ge_one_add_multiplicity
      (x := 2 * n - 2 * j + 1) (y := 2 * j - 1) (N := 4 * n - 2 * j + 2) (by omega) hB_not_pow
    have hmin_le := min_multiplicity_two_le_add (a := 2 * n + 2 * j) (b := 4 * n - 2 * j + 2)
      (by omega) (by omega)
    have hk_sum : 2 * n + 2 * j + (4 * n - 2 * j + 2) = 6 * n + 2 := by omega
    rw [hk_sum] at hmin_le
    set V : ℤ :=
      1 + (((6 * n + 2).popcount : ℤ) - 2 + (multiplicity 2 (6 * n + 2) : ℤ) +
        ((2 * j - 1).popcount : ℤ) + ((2 * n - 2 * j + 1).popcount : ℤ) -
        ((2 * n + 2 * j - 1).popcount : ℤ) - ((4 * n - 2 * j + 1).popcount : ℤ)) +
      (((2 * n + 2 * j).popcount : ℤ) - 2) +
      (((4 * n - 2 * j + 2).popcount : ℤ) - 2)
    have hV_eq :
        v2 (romikPairedCoeff n j) + ((lambda (2 * n + 2 * j) : ℤ) : WithTop ℤ) +
          ((lambda (4 * n - 2 * j + 2) : ℤ) : WithTop ℤ) = (V : WithTop ℤ) := by
      rw [romikPairedCoeff_def, ite_eq_right hmid, v2_mul, v2_two, v2_romikCoeff hn hj_n,
        lambda_of_not_isPowerOfTwo hA_not_pow, lambda_of_not_isPowerOfTwo hB_not_pow,
        Nat.cast_sub h2s_A, Nat.cast_sub h2s_B,
        show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl,
        ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add]
      rfl
    have hlam_k : ((lambda (6 * n + 2) : ℤ) : WithTop ℤ) =
        ((((6 * n + 2).popcount : ℤ) - 2 : ℤ) : WithTop ℤ) := by
      rw [lambda_of_not_isPowerOfTwo hk2, Nat.cast_sub h2s_k]; norm_num
    have hV_ge : ((6 * n + 2).popcount : ℤ) - 2 ≤ V := by
      dsimp [V]
      omega
    rw [hV_eq, hlam_k]
    rcases lt_or_eq_of_le hV_ge with hlt | heq
    · left
      rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
      omega
    · right
      refine ⟨congrArg WithTop.some heq.symm, ?_⟩
      exact mu_lt_add_of_multiplicity_le hk2 hA_not_pow hB_not_pow (by omega) ⟨3 * n + 1, by ring⟩
        (by dsimp [V] at heq; omega) (by dsimp [V] at heq; omega)

/-! ### 3. Case 3: $k = 6n + 4$ ($n \ge 1$) -/

/-- Left-hand scalar $L_n = \binom{6n + 3}{2n + 2} + 2\binom{6n + 3}{2n}$ in the Mertens–Rolen
weight-$(6n + 4)$ recurrence. -/
def mrFourLHS (n : ℕ) : ℕ :=
  (6 * n + 3).choose (2 * n + 2) + 2 * (6 * n + 3).choose (2 * n)

theorem mrFourLHS_def (n : ℕ) :
    mrFourLHS n = (6 * n + 3).choose (2 * n + 2) + 2 * (6 * n + 3).choose (2 * n) := by
  rw [mrFourLHS]

theorem mrFourLHS_pos (n : ℕ) : 0 < mrFourLHS n := by
  rw [mrFourLHS_def]
  have h : 0 < (6 * n + 3).choose (2 * n) := Nat.choose_pos (by omega)
  omega

/-- First Mertens–Rolen numerator term
$a_j = \binom{2n + 2j - 1}{2n} \binom{4n - 2j + 3}{2n}$ for $k = 6n + 4$. -/
def mrFourA (n j : ℕ) : ℕ :=
  (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 3).choose (2 * n)

theorem mrFourA_def (n j : ℕ) :
    mrFourA n j = (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 3).choose (2 * n) := by
  rw [mrFourA]

theorem mrFourA_pos {n j : ℕ} (hj : j ∈ Finset.Icc 1 (n + 1)) : 0 < mrFourA n j := by
  have hj' := Finset.mem_Icc.mp hj
  rw [mrFourA_def]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- Second Mertens–Rolen numerator term
$b_j = 2 \binom{2n + 2j - 1}{2n} \binom{4n - 2j + 3}{2n + 2}$ for $k = 6n + 4$. -/
def mrFourB (n j : ℕ) : ℕ :=
  2 * (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 3).choose (2 * n + 2)

theorem mrFourB_def (n j : ℕ) :
    mrFourB n j =
      2 * (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j + 3).choose (2 * n + 2) := by
  rw [mrFourB]

/-- Paired rational coefficient for the weight-$(6n + 4)$ recurrence. -/
def mrFourPairedCoeff (n j : ℕ) : ℚ :=
  if 2 * j = n + 2 then ((mrFourA n j + mrFourB n j : ℕ) : ℚ) / (mrFourLHS n : ℚ)
  else ((2 * mrFourA n j + mrFourB n j + mrFourB n (n + 2 - j) : ℕ) : ℚ) / (mrFourLHS n : ℚ)

theorem mrFourPairedCoeff_def (n j : ℕ) :
    mrFourPairedCoeff n j =
      if 2 * j = n + 2 then ((mrFourA n j + mrFourB n j : ℕ) : ℚ) / (mrFourLHS n : ℚ)
      else ((2 * mrFourA n j + mrFourB n j + mrFourB n (n + 2 - j) : ℕ) : ℚ) /
        (mrFourLHS n : ℚ) := by
  rw [mrFourPairedCoeff]

/-- Positivity of `mrFourPairedCoeff n j` for $1 \le j \le n / 2 + 1$. -/
theorem mrFourPairedCoeff_pos {n j : ℕ} (hj : j ∈ Finset.Icc 1 (n / 2 + 1)) :
    0 < mrFourPairedCoeff n j := by
  have hj' := Finset.mem_Icc.mp hj
  have hj_le : j ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
  have hA : 0 < mrFourA n j := mrFourA_pos hj_le
  have hL : 0 < mrFourLHS n := mrFourLHS_pos n
  rw [mrFourPairedCoeff_def]
  split_ifs
  · exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hL)
  · exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hL)

/-- Key combinatorial identity: $(n + 1) L_n = (6n + 5) \binom{6n + 3}{2n}$. -/
theorem mul_mrFourLHS (n : ℕ) :
    (n + 1) * mrFourLHS n = (6 * n + 5) * (6 * n + 3).choose (2 * n) := by
  have h1 := Nat.choose_succ_right_eq (6 * n + 3) (2 * n)
  have h2 := Nat.choose_succ_right_eq (6 * n + 3) (2 * n + 1)
  have hs1 : 6 * n + 3 - 2 * n = 4 * n + 3 := by omega
  have hs2 : 6 * n + 3 - (2 * n + 1) = 4 * n + 2 := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hmul : (6 * n + 3).choose (2 * n + 2) * ((2 * n + 2) * (2 * n + 1)) =
      (6 * n + 3).choose (2 * n) * ((4 * n + 3) * (4 * n + 2)) := by
    calc (6 * n + 3).choose (2 * n + 2) * ((2 * n + 2) * (2 * n + 1))
      _ = ((6 * n + 3).choose (2 * n + 1 + 1) * (2 * n + 1 + 1)) * (2 * n + 1) := by ring
      _ = ((6 * n + 3).choose (2 * n + 1) * (2 * n + 1)) * (4 * n + 2) := by rw [h2]; ring
      _ = (6 * n + 3).choose (2 * n) * ((4 * n + 3) * (4 * n + 2)) := by rw [h1]; ring
  have hcancel : (n + 1) * (6 * n + 3).choose (2 * n + 2) =
      (4 * n + 3) * (6 * n + 3).choose (2 * n) := by
    have hpos : 0 < 2 * (2 * n + 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
  rw [mrFourLHS_def, mul_add, hcancel]
  ring

/-- Exact $2$-adic valuation of $L_n$:
$v_2(L_n) = s(n) + s(n + 1) + 2 - s(6n + 4) - v_2(6n + 4)$. -/
theorem v2_mrFourLHS (n : ℕ) :
    v2 (mrFourLHS n : ℚ) =
      ((((n.popcount : ℤ) + ((n + 1).popcount : ℤ) + 2 - ((6 * n + 4).popcount : ℤ) -
        (multiplicity 2 (6 * n + 4) : ℤ)) : ℤ) : WithTop ℤ) := by
  have hmul := mul_mrFourLHS n
  have hL0 : mrFourLHS n ≠ 0 := (mrFourLHS_pos n).ne'
  have hc0 : (6 * n + 3).choose (2 * n) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hodd : multiplicity 2 (6 * n + 5) = 0 := multiplicity_two_of_odd (by omega)
  have hmL : multiplicity 2 (n + 1) + multiplicity 2 (mrFourLHS n) =
      multiplicity 2 ((6 * n + 3).choose (2 * n)) := by
    rw [← multiplicity_two_mul (by omega) hL0, hmul,
      multiplicity_two_mul (by omega) hc0, hodd, zero_add]
  have hkum := Nat.popcount_add_add_multiplicity_two_choose (2 * n) (4 * n + 3)
  have hsum_eq : 2 * n + (4 * n + 3) = 6 * n + 3 := by omega
  rw [hsum_eq] at hkum
  have hs4n3 : (4 * n + 3).popcount = n.popcount + 2 := by
    rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring, Nat.popcount_two_mul_add_one,
      Nat.popcount_two_mul_add_one]
  have hsub_n := popcount_sub_one_eq (n := n + 1) (by omega)
  have hnm1 : n + 1 - 1 = n := by omega
  rw [hnm1] at hsub_n
  have hsub_6 := popcount_sub_one_eq (n := 6 * n + 4) (by omega)
  have h6m1 : 6 * n + 4 - 1 = 6 * n + 3 := by omega
  rw [h6m1] at hsub_6
  rw [v2_natCast hL0, WithTop.coe_inj]
  rw [Nat.popcount_two_mul] at hkum
  omega

/-- Symmetry of $a_j$: $a_{n + 2 - j} = a_j$ for $1 \le j \le n + 1$ ($n \ge 1$). -/
theorem mrFourA_symm {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Finset.Icc 1 (n + 1)) :
    mrFourA n (n + 2 - j) = mrFourA n j := by
  have hj' := Finset.mem_Icc.mp hj
  rw [mrFourA_def, mrFourA_def]
  have h1 : 2 * n + 2 * (n + 2 - j) - 1 = 4 * n - 2 * j + 3 := by omega
  have h2 : 4 * n - 2 * (n + 2 - j) + 3 = 2 * n + 2 * j - 1 := by omega
  rw [h1, h2, mul_comm]

/-- Middle-term identity when $n = 2m$:
$(4m + 1)(a_{m + 1} + b_{m + 1}) = (6m + 1) a_{m + 1}$. -/
theorem mrFour_middle_mul {m : ℕ} (hm : 1 ≤ m) :
    (4 * m + 1) * (mrFourA (2 * m) (m + 1) + mrFourB (2 * m) (m + 1)) =
      (6 * m + 1) * mrFourA (2 * m) (m + 1) := by
  have h1 := Nat.choose_succ_right_eq (6 * m + 1) (4 * m)
  have h2 := Nat.choose_succ_right_eq (6 * m + 1) (4 * m + 1)
  have hs1 : 6 * m + 1 - 4 * m = 2 * m + 1 := by omega
  have hs2 : 6 * m + 1 - (4 * m + 1) = 2 * m := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hmul : (6 * m + 1).choose (4 * m + 2) * ((4 * m + 2) * (4 * m + 1)) =
      (6 * m + 1).choose (4 * m) * ((2 * m + 1) * (2 * m)) := by
    calc (6 * m + 1).choose (4 * m + 2) * ((4 * m + 2) * (4 * m + 1))
      _ = ((6 * m + 1).choose (4 * m + 1 + 1) * (4 * m + 1 + 1)) * (4 * m + 1) := by ring
      _ = ((6 * m + 1).choose (4 * m + 1) * (4 * m + 1)) * (2 * m) := by rw [h2]; ring
      _ = (6 * m + 1).choose (4 * m) * ((2 * m + 1) * (2 * m)) := by rw [h1]; ring
  have hcancel : (4 * m + 1) * (6 * m + 1).choose (4 * m + 2) =
      m * (6 * m + 1).choose (4 * m) := by
    have hpos : 0 < 2 * (2 * m + 1) := by omega
    have hmul2 : ((4 * m + 1) * (6 * m + 1).choose (4 * m + 2)) * (2 * (2 * m + 1)) =
        (m * (6 * m + 1).choose (4 * m)) * (2 * (2 * m + 1)) := by
      calc ((4 * m + 1) * (6 * m + 1).choose (4 * m + 2)) * (2 * (2 * m + 1))
        _ = (6 * m + 1).choose (4 * m + 2) * ((4 * m + 2) * (4 * m + 1)) := by ring
        _ = (6 * m + 1).choose (4 * m) * ((2 * m + 1) * (2 * m)) := hmul
        _ = (m * (6 * m + 1).choose (4 * m)) * (2 * (2 * m + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul2
  rw [mrFourA_def, mrFourB_def]
  have hw1 : 2 * (2 * m) + 2 * (m + 1) - 1 = 6 * m + 1 := by omega
  have hw2 : 4 * (2 * m) - 2 * (m + 1) + 3 = 6 * m + 1 := by omega
  have hw3 : 2 * (2 * m) = 4 * m := by omega
  rw [hw1, hw2, hw3]
  calc (4 * m + 1) *
        ((6 * m + 1).choose (4 * m) * (6 * m + 1).choose (4 * m) +
          2 * (6 * m + 1).choose (4 * m) * (6 * m + 1).choose (4 * m + 2))
    _ = (4 * m + 1) * ((6 * m + 1).choose (4 * m) * (6 * m + 1).choose (4 * m)) +
        2 * (6 * m + 1).choose (4 * m) * ((4 * m + 1) * (6 * m + 1).choose (4 * m + 2)) := by
      ring
    _ = (4 * m + 1) * ((6 * m + 1).choose (4 * m) * (6 * m + 1).choose (4 * m)) +
        2 * (6 * m + 1).choose (4 * m) * (m * (6 * m + 1).choose (4 * m)) := by
      rw [hcancel]
    _ = (6 * m + 1) * ((6 * m + 1).choose (4 * m) * (6 * m + 1).choose (4 * m)) := by ring

/-- Valuation equality for the middle term when $n = 2m$:
$v_2(a_{m + 1} + b_{m + 1}) = v_2(a_{m + 1})$. -/
theorem v2_mrFour_middle {m : ℕ} (hm : 1 ≤ m) :
    v2 ((mrFourA (2 * m) (m + 1) + mrFourB (2 * m) (m + 1) : ℕ) : ℚ) =
      v2 (mrFourA (2 * m) (m + 1) : ℚ) := by
  have hA0 : mrFourA (2 * m) (m + 1) ≠ 0 :=
    (mrFourA_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
  have hAB0 : mrFourA (2 * m) (m + 1) + mrFourB (2 * m) (m + 1) ≠ 0 := by omega
  have hodd1 : multiplicity 2 (4 * m + 1) = 0 := multiplicity_two_of_odd (by omega)
  have hodd2 : multiplicity 2 (6 * m + 1) = 0 := multiplicity_two_of_odd (by omega)
  have hmid := congrArg (multiplicity 2) (mrFour_middle_mul hm)
  rw [multiplicity_two_mul (by omega) hAB0, multiplicity_two_mul (by omega) hA0,
    hodd1, hodd2, zero_add, zero_add] at hmid
  rw [v2_natCast hAB0, v2_natCast hA0, hmid]

/-- Exact paired numerator identity for $n \ge 1$ and $1 \le j \le n + 1$:
$(n + 1)(2n + 1)(2a_j + b_j + b_{n + 2 - j}) =
  2 a_j (4((j - 1)^2 + (j - 1)(n + 1 - j) + (n + 1 - j)^2 + (j - 1) + (n + 1 - j)) + 1)$. -/
theorem mrFour_paired_mul {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Finset.Icc 1 (n + 1)) :
    (n + 1) * (2 * n + 1) * (2 * mrFourA n j + mrFourB n j + mrFourB n (n + 2 - j)) =
      2 * mrFourA n j *
        (4 * ((j - 1) ^ 2 + (j - 1) * (n + 1 - j) + (n + 1 - j) ^ 2 +
          (j - 1) + (n + 1 - j)) + 1) := by
  have hj' := Finset.mem_Icc.mp hj
  set u : ℕ := j - 1
  set v : ℕ := n + 1 - j
  have hn_uv : n = u + v := by dsimp [u, v]; omega
  set p : ℕ := 2 * n + 2 * j - 1
  set q : ℕ := 4 * n - 2 * j + 3
  have hp_sub1 : p - 2 * n = 2 * u + 1 := by dsimp [p, u]; omega
  have hp_sub2 : p - (2 * n + 1) = 2 * u := by dsimp [p, u]; omega
  have hq_sub1 : q - 2 * n = 2 * v + 1 := by dsimp [q, v]; omega
  have hq_sub2 : q - (2 * n + 1) = 2 * v := by dsimp [q, v]; omega
  have hp1 := Nat.choose_succ_right_eq p (2 * n)
  have hp2 := Nat.choose_succ_right_eq p (2 * n + 1)
  rw [hp_sub1] at hp1
  rw [hp_sub2] at hp2
  have hpmul : p.choose (2 * n + 2) * ((2 * n + 2) * (2 * n + 1)) =
      p.choose (2 * n) * ((2 * u + 1) * (2 * u)) := by
    calc p.choose (2 * n + 2) * ((2 * n + 2) * (2 * n + 1))
      _ = (p.choose (2 * n + 1 + 1) * (2 * n + 1 + 1)) * (2 * n + 1) := by ring
      _ = (p.choose (2 * n + 1) * (2 * n + 1)) * (2 * u) := by rw [hp2]; ring
      _ = p.choose (2 * n) * ((2 * u + 1) * (2 * u)) := by rw [hp1]; ring
  have hp_eq : (n + 1) * (2 * n + 1) * p.choose (2 * n + 2) =
      u * (2 * u + 1) * p.choose (2 * n) := by
    have h2 : 2 * ((n + 1) * (2 * n + 1) * p.choose (2 * n + 2)) =
        2 * (u * (2 * u + 1) * p.choose (2 * n)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  have hq1 := Nat.choose_succ_right_eq q (2 * n)
  have hq2 := Nat.choose_succ_right_eq q (2 * n + 1)
  rw [hq_sub1] at hq1
  rw [hq_sub2] at hq2
  have hqmul : q.choose (2 * n + 2) * ((2 * n + 2) * (2 * n + 1)) =
      q.choose (2 * n) * ((2 * v + 1) * (2 * v)) := by
    calc q.choose (2 * n + 2) * ((2 * n + 2) * (2 * n + 1))
      _ = (q.choose (2 * n + 1 + 1) * (2 * n + 1 + 1)) * (2 * n + 1) := by ring
      _ = (q.choose (2 * n + 1) * (2 * n + 1)) * (2 * v) := by rw [hq2]; ring
      _ = q.choose (2 * n) * ((2 * v + 1) * (2 * v)) := by rw [hq1]; ring
  have hq_eq : (n + 1) * (2 * n + 1) * q.choose (2 * n + 2) =
      v * (2 * v + 1) * q.choose (2 * n) := by
    have h2 : 2 * ((n + 1) * (2 * n + 1) * q.choose (2 * n + 2)) =
        2 * (v * (2 * v + 1) * q.choose (2 * n)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  have hs1 : 2 * n + 2 * (n + 2 - j) - 1 = q := by dsimp [q]; omega
  have hs2 : 4 * n - 2 * (n + 2 - j) + 3 = p := by dsimp [p]; omega
  rw [mrFourA_def, mrFourB_def, mrFourB_def, hs1, hs2]
  change (n + 1) * (2 * n + 1) *
      (2 * (p.choose (2 * n) * q.choose (2 * n)) +
        2 * p.choose (2 * n) * q.choose (2 * n + 2) +
        2 * q.choose (2 * n) * p.choose (2 * n + 2)) =
      2 * (p.choose (2 * n) * q.choose (2 * n)) *
        (4 * (u ^ 2 + u * v + v ^ 2 + u + v) + 1)
  calc (n + 1) * (2 * n + 1) *
        (2 * (p.choose (2 * n) * q.choose (2 * n)) +
          2 * p.choose (2 * n) * q.choose (2 * n + 2) +
          2 * q.choose (2 * n) * p.choose (2 * n + 2))
    _ = 2 * (p.choose (2 * n) * q.choose (2 * n)) * ((n + 1) * (2 * n + 1)) +
        2 * p.choose (2 * n) * ((n + 1) * (2 * n + 1) * q.choose (2 * n + 2)) +
        2 * q.choose (2 * n) * ((n + 1) * (2 * n + 1) * p.choose (2 * n + 2)) := by ring
    _ = 2 * (p.choose (2 * n) * q.choose (2 * n)) * ((n + 1) * (2 * n + 1)) +
        2 * p.choose (2 * n) * (v * (2 * v + 1) * q.choose (2 * n)) +
        2 * q.choose (2 * n) * (u * (2 * u + 1) * p.choose (2 * n)) := by
      rw [hq_eq, hp_eq]
    _ = 2 * (p.choose (2 * n) * q.choose (2 * n)) *
        ((u + v + 1) * (2 * (u + v) + 1) + v * (2 * v + 1) + u * (2 * u + 1)) := by
      rw [hn_uv]; ring
    _ = 2 * (p.choose (2 * n) * q.choose (2 * n)) *
        (4 * (u ^ 2 + u * v + v ^ 2 + u + v) + 1) := by ring

/-- Exact $2$-adic valuation of the paired numerator $2a_j + b_j + b_{n + 2 - j}$:
$v_2(2a_j + b_j + b_{n + 2 - j}) = v_2(a_j) + 1 - v_2(n + 1)$. -/
theorem v2_mrFour_paired {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Finset.Icc 1 (n + 1)) :
    v2 ((2 * mrFourA n j + mrFourB n j + mrFourB n (n + 2 - j) : ℕ) : ℚ) =
      v2 (mrFourA n j : ℚ) + ((1 - (multiplicity 2 (n + 1) : ℤ) : ℤ) : WithTop ℤ) := by
  have hA0 : mrFourA n j ≠ 0 := (mrFourA_pos hj).ne'
  have hnum0 : 2 * mrFourA n j + mrFourB n j + mrFourB n (n + 2 - j) ≠ 0 := by omega
  have hmul := mrFour_paired_mul hn hj
  set F : ℕ :=
    4 * ((j - 1) ^ 2 + (j - 1) * (n + 1 - j) + (n + 1 - j) ^ 2 +
      (j - 1) + (n + 1 - j)) + 1
  have hodd1 : multiplicity 2 (2 * n + 1) = 0 := multiplicity_two_of_odd (by omega)
  have hodd2 : multiplicity 2 F = 0 := multiplicity_two_of_odd (by omega)
  have hm2 : multiplicity 2 2 = 1 := by
    have hpow := multiplicity_two_two_pow 1
    rwa [pow_one] at hpow
  have hm := congrArg (multiplicity 2) hmul
  rw [multiplicity_two_mul (by positivity) hnum0,
    multiplicity_two_mul (by omega) (by omega),
    multiplicity_two_mul (by omega) (by omega),
    multiplicity_two_mul (by positivity) hA0,
    hm2, hodd1, hodd2, add_zero, add_zero] at hm
  rw [v2_natCast hnum0, v2_natCast hA0, ← WithTop.coe_add, WithTop.coe_inj]
  omega

/-- Exact $2$-adic valuation of $a_j$ for $n \ge 1$ and $1 \le j \le n + 1$:
$v_2(a_j) = 2 s(n) + s(2j - 1) + s(2n + 3 - 2j) - s(2n + 2j - 1) - s(4n - 2j + 3)$. -/
theorem v2_mrFourA {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Finset.Icc 1 (n + 1)) :
    v2 (mrFourA n j : ℚ) =
      (((2 * (n.popcount : ℤ) + ((2 * j - 1).popcount : ℤ) +
        ((2 * n + 3 - 2 * j).popcount : ℤ) - ((2 * n + 2 * j - 1).popcount : ℤ) -
        ((4 * n - 2 * j + 3).popcount : ℤ)) : ℤ) : WithTop ℤ) := by
  have hj' := Finset.mem_Icc.mp hj
  have hA0 : mrFourA n j ≠ 0 := (mrFourA_pos hj).ne'
  have hc1 : (2 * n + 2 * j - 1).choose (2 * n) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hc2 : (4 * n - 2 * j + 3).choose (2 * n) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hkum1 := Nat.popcount_add_add_multiplicity_two_choose (2 * n) (2 * j - 1)
  have hkum2 := Nat.popcount_add_add_multiplicity_two_choose (2 * n) (2 * n + 3 - 2 * j)
  have hs1 : 2 * n + (2 * j - 1) = 2 * n + 2 * j - 1 := by omega
  have hs2 : 2 * n + (2 * n + 3 - 2 * j) = 4 * n - 2 * j + 3 := by omega
  rw [hs1] at hkum1
  rw [hs2] at hkum2
  rw [Nat.popcount_two_mul] at hkum1 hkum2
  rw [v2_natCast hA0, mrFourA_def, multiplicity_two_mul hc1 hc2, WithTop.coe_inj]
  omega

/-- **Paired weight-$(6n + 4)$ recurrence** for $G_{6n + 4}$ ($n \ge 1$). -/
theorem eisensteinG_six_mul_add_four_eq_paired_sum {n : ℕ} (hn : 1 ≤ n) (τ : ℍ) :
    _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 4) τ =
      ∑ j ∈ (Finset.Icc 1 (n / 2 + 1)).attach,
        ((mrFourPairedCoeff n j.1 : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG
            (by have := Finset.mem_Icc.mp j.2; omega : 3 ≤ 2 * n + 2 * j.1) τ *
          _root_.ModularForm.eisensteinG
            (by have := Finset.mem_Icc.mp j.2; omega : 3 ≤ 4 * n - 2 * j.1 + 4) τ := by
  have hrec := _root_.ModularForm.mertens_rolen_six_mul_add_four_eisensteinG_recurrence hn τ
  have hL0 : (mrFourLHS n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mrFourLHS_pos n).ne'
  have hsum_unpaired :
      _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 4) τ =
        ∑ j ∈ Finset.Icc 1 (n + 1),
          if hj : 1 ≤ j ∧ j ≤ n + 1 then
            (((mrFourA n j + mrFourB n j : ℕ) : ℚ) / (mrFourLHS n : ℚ) : ℂ) *
              _root_.ModularForm.eisensteinG (by omega : 3 ≤ 2 * n + 2 * j) τ *
              _root_.ModularForm.eisensteinG (by omega : 3 ≤ 4 * n - 2 * j + 4) τ
          else 0 := by
    have hdiv : _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 4) τ =
        ((mrFourLHS n : ℂ)⁻¹) *
          ∑ j ∈ (Finset.Icc 1 (n + 1)).attach,
            ((mrFourA n j.1 + mrFourB n j.1 : ℕ) : ℂ) *
              _root_.ModularForm.eisensteinG
                (by have := Finset.mem_Icc.mp j.2; omega : 3 ≤ 2 * n + 2 * j.1) τ *
              _root_.ModularForm.eisensteinG
                (by have := Finset.mem_Icc.mp j.2; omega : 3 ≤ 4 * n - 2 * j.1 + 4) τ := by
      have hLHS_cast :
          (((6 * n + 3).choose (2 * n + 2) + 2 * (6 * n + 3).choose (2 * n) : ℕ) : ℂ) =
            (mrFourLHS n : ℂ) := by
        rw [mrFourLHS_def]
      calc _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 4) τ
        _ = (mrFourLHS n : ℂ)⁻¹ *
              ((mrFourLHS n : ℂ) *
                _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n + 4) τ) := by
          field_simp [hL0]
        _ = _ := by
          rw [← hLHS_cast, hrec]
          rfl
    rw [hdiv, Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 (n + 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj' := Finset.mem_Icc.mp j.2
    rw [dite_eq_left hj']
    push_cast
    ring
  let g : ℕ → ℂ := fun j ↦
    if hj : 1 ≤ j ∧ j ≤ n + 1 then
      (((mrFourA n j + mrFourB n j : ℕ) : ℚ) / (mrFourLHS n : ℚ) : ℂ) *
        _root_.ModularForm.eisensteinG (by omega : 3 ≤ 2 * n + 2 * j) τ *
        _root_.ModularForm.eisensteinG (by omega : 3 ≤ 4 * n - 2 * j + 4) τ
    else 0
  let f : ℕ → ℂ := fun j ↦
    if hj : 1 ≤ j ∧ j ≤ n + 1 then
      (((2 * mrFourA n j + mrFourB n j + mrFourB n (n + 2 - j) : ℕ) : ℚ) /
          ((2 : ℚ) * (mrFourLHS n : ℚ)) : ℂ) *
        _root_.ModularForm.eisensteinG (by omega : 3 ≤ 2 * n + 2 * j) τ *
        _root_.ModularForm.eisensteinG (by omega : 3 ≤ 4 * n - 2 * j + 4) τ
    else 0
  have hgf : ∑ j ∈ Finset.Icc 1 (n + 1), g j = ∑ j ∈ Finset.Icc 1 (n + 1), f j := by
    have hsplit : ∑ j ∈ Finset.Icc 1 (n + 1), g j =
        (∑ j ∈ Finset.Icc 1 (n + 1), (1 / 2 : ℂ) * g j) +
          (∑ j ∈ Finset.Icc 1 (n + 1), (1 / 2 : ℂ) * g (n + 2 - j)) := by
      have hbij : ∑ j ∈ Finset.Icc 1 (n + 1), g (n + 2 - j) =
          ∑ j ∈ Finset.Icc 1 (n + 1), g j := by
        refine Finset.sum_bij (fun j _ ↦ n + 2 - j) ?_ ?_ ?_ ?_
        · intro j hj
          have hj' := Finset.mem_Icc.mp hj
          exact Finset.mem_Icc.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ h
          have hj₁' := Finset.mem_Icc.mp hj₁
          have hj₂' := Finset.mem_Icc.mp hj₂
          omega
        · intro j hj
          have hj' := Finset.mem_Icc.mp hj
          exact ⟨n + 2 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j _; rfl
      rw [← Finset.mul_sum, ← Finset.mul_sum, hbij, ← add_mul]
      norm_num
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    have hj_sym : 1 ≤ n + 2 - j ∧ n + 2 - j ≤ n + 1 := by omega
    dsimp [g, f]
    rw [dite_eq_left hj', dite_eq_left hj_sym, dite_eq_left hj', mrFourA_symm hn hj]
    have hA : 2 * n + 2 * (n + 2 - j) = 4 * n - 2 * j + 4 := by omega
    have hB : 4 * n - 2 * (n + 2 - j) + 4 = 2 * n + 2 * j := by omega
    rw [eisensteinG_congr hA (by omega) τ, eisensteinG_congr hB (by omega) τ]
    push_cast
    ring
  have hf_symm : ∀ j ∈ Finset.Icc 1 (n + 1), f (n + 1 + 1 - j) = f j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj_sym : 1 ≤ n + 2 - j ∧ n + 2 - j ≤ n + 1 := by omega
    rw [show n + 1 + 1 - j = n + 2 - j by omega]
    dsimp [f]
    rw [dite_eq_left hj_sym, dite_eq_left hj', show n + 2 - (n + 2 - j) = j by omega,
      mrFourA_symm hn hj]
    have hA : 2 * n + 2 * (n + 2 - j) = 4 * n - 2 * j + 4 := by omega
    have hB : 4 * n - 2 * (n + 2 - j) + 4 = 2 * n + 2 * j := by omega
    rw [eisensteinG_congr hA (by omega) τ, eisensteinG_congr hB (by omega) τ]
    push_cast
    ring
  have hhalf : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  rw [hsum_unpaired, hgf, sum_Icc_paired (n + 1) f hf_symm, hhalf,
    ← Finset.sum_attach (Finset.Icc 1 (n / 2 + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj' := Finset.mem_Icc.mp j.2
  have hj_n : 1 ≤ j.1 ∧ j.1 ≤ n + 1 := ⟨hj'.1, by omega⟩
  dsimp [f]
  rw [dite_eq_left hj_n, mrFourPairedCoeff_def, show n + 1 + 1 = n + 2 by omega]
  split_ifs with hmid
  · have hj_self : n + 2 - j.1 = j.1 := by omega
    rw [hj_self]
    push_cast
    ring
  · push_cast
    ring

/-- **Complete valuation and $\mu$-analysis for Case 3 ($k = 6n + 4$, $n \ge 1$)**: identifies the
unique distinguished non-middle summand containing a power-of-$2$ weight $P$ with
$v_2(k) < v_2(P)$, and proves every other summand either has valuation strictly exceeding
$\lambda(k)$ or equals $\lambda(k)$ with $\mu(k) < \mu(A) + \mu(B)$. -/
theorem six_mul_add_four_recurrence_analysis {n : ℕ} (hn : 1 ≤ n)
    (hk2 : ¬ IsPowerOfTwo (6 * n + 4)) :
    ∃ j₀ ∈ Finset.Icc 1 (n / 2 + 1),
      2 * j₀ ≠ n + 2 ∧
      let P := if IsPowerOfTwo (2 * n + 2 * j₀) then 2 * n + 2 * j₀ else 4 * n - 2 * j₀ + 4
      let Q := if IsPowerOfTwo (2 * n + 2 * j₀) then 4 * n - 2 * j₀ + 4 else 2 * n + 2 * j₀
      IsPowerOfTwo P ∧ ¬ IsPowerOfTwo Q ∧
        multiplicity 2 (6 * n + 4) < multiplicity 2 P ∧
        multiplicity 2 Q = multiplicity 2 (6 * n + 4) ∧
        mu Q = mu (6 * n + 4) ∧
        v2 (mrFourPairedCoeff n j₀) + ((lambda Q : ℤ) : WithTop ℤ) =
          ((lambda (6 * n + 4) : ℤ) : WithTop ℤ) ∧
        ∀ j ∈ Finset.Icc 1 (n / 2 + 1), j ≠ j₀ →
          let A := 2 * n + 2 * j
          let B := 4 * n - 2 * j + 4
          ((lambda (6 * n + 4) : ℤ) + 1 : WithTop ℤ) ≤
              v2 (mrFourPairedCoeff n j) + ((lambda A : ℤ) : WithTop ℤ) +
                ((lambda B : ℤ) : WithTop ℤ) ∨
            (v2 (mrFourPairedCoeff n j) + ((lambda A : ℤ) : WithTop ℤ) +
                ((lambda B : ℤ) : WithTop ℤ) = ((lambda (6 * n + 4) : ℤ) : WithTop ℤ) ∧
              mu (6 * n + 4) < mu A + mu B) := by
  obtain ⟨r, hr2, hlow, hhigh⟩ :=
    exists_two_pow_in_even_Icc hn (b := 4 * n + 2) (by omega) le_rfl
  set j₁ : ℕ := (2 ^ r - 2 * n) / 2
  have hj₁_eq : 2 * n + 2 * j₁ = 2 ^ r := by
    have hev : 2 ∣ 2 ^ r := ⟨2 ^ (r - 1), by
      rw [← pow_succ', show r - 1 + 1 = r by omega]⟩
    rcases hev with ⟨q, hq⟩
    omega
  have hj₁_not_n1 : j₁ ≠ n + 1 := by
    intro hne
    have heq : 2 ^ r = 4 * n + 2 := by omega
    have hd4 : 4 ∣ 2 ^ r := ⟨2 ^ (r - 2), by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (r - 2) = r by omega]⟩
    omega
  have hj₁_mem : j₁ ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr (by omega)
  have hj₁_not_mid : 2 * j₁ ≠ n + 2 := by
    intro hmid
    apply hk2
    rw [isPowerOfTwo_def]
    refine ⟨r + 1, ?_⟩
    rw [pow_succ']
    omega
  set j₀ : ℕ := min j₁ (n + 2 - j₁)
  have hj₀_mem : j₀ ∈ Finset.Icc 1 (n / 2 + 1) := Finset.mem_Icc.mpr (by omega)
  have hj₀_not_mid : 2 * j₀ ≠ n + 2 := by omega
  have hj₁_pow : IsPowerOfTwo (2 * n + 2 * j₁) := by
    rw [hj₁_eq]
    exact isPowerOfTwo_two_pow r
  have hQ_not_pow : ¬ IsPowerOfTwo (4 * n - 2 * j₁ + 4) := by
    intro hqpow
    have huniq := unique_isPowerOfTwo_in_Icc (a := 2 * n + 2) (b := 4 * n + 2) (by omega)
      (by omega) (by omega) hj₁_pow (by omega) (by omega) hqpow
    apply hk2
    rw [isPowerOfTwo_def]
    refine ⟨r + 1, ?_⟩
    rw [pow_succ']
    omega
  obtain ⟨hP_lt, hQ_eq, hmu_eq⟩ := distinguished_pow_pair_facts hk2 hQ_not_pow (by omega)
    (by rw [pow_succ']; omega) (by omega : 6 * n + 4 = 2 ^ r + (4 * n - 2 * j₁ + 4))
  have hv2_paired_form : ∀ j ∈ Finset.Icc 1 (n + 1), 2 * j ≠ n + 2 →
      v2 (mrFourPairedCoeff n j) =
        (((((6 * n + 4).popcount : ℤ) - 2 + (multiplicity 2 (6 * n + 4) : ℤ) +
          ((2 * j - 1).popcount : ℤ) + ((2 * n + 3 - 2 * j).popcount : ℤ) -
          ((2 * n + 2 * j - 1).popcount : ℤ) - ((4 * n - 2 * j + 3).popcount : ℤ)) : ℤ) :
          WithTop ℤ) := by
    intro j hj hj_mid
    have hv_p := v2_mrFour_paired hn hj
    rw [v2_mrFourA hn hj, ← WithTop.coe_add] at hv_p
    have hsub_n := popcount_sub_one_eq (n := n + 1) (by omega)
    have hnm1 : n + 1 - 1 = n := by omega
    rw [hnm1] at hsub_n
    rw [mrFourPairedCoeff_def, ite_eq_right hj_mid, v2_div_eq_sub hv_p (v2_mrFourLHS n),
      WithTop.coe_inj]
    omega
  have hv2_j₁ :
      v2 (mrFourPairedCoeff n j₁) + ((lambda (4 * n - 2 * j₁ + 4) : ℤ) : WithTop ℤ) =
        ((lambda (6 * n + 4) : ℤ) : WithTop ℤ) := by
    have hv_c := hv2_paired_form j₁ hj₁_mem hj₁_not_mid
    have hsum_pow : (2 * j₁ - 1).popcount + (2 * n - 2 * j₁ + 1).popcount = r := by
      have hsub := popcount_add_popcount_of_add_eq_two_pow_sub_one (r := r)
        (a := 2 * (2 * j₁ - 1)) (b := 2 * n - 2 * j₁ + 1) (by omega)
      rwa [Nat.popcount_two_mul] at hsub
    have hev_nj : 2 ∣ n - j₁ := by
      have hdvd2 : 2 ∣ 2 ^ (r - 1) := ⟨2 ^ (r - 2), by
        rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]⟩
      have hsum_half : n + j₁ = 2 ^ (r - 1) := by
        have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
          rw [← pow_succ', show r - 1 + 1 = r by omega]
        omega
      rcases hdvd2 with ⟨t, ht⟩
      refine ⟨t - j₁, ?_⟩
      omega
    have hs_step : (2 * n + 3 - 2 * j₁).popcount = 1 + (2 * n - 2 * j₁ + 1).popcount := by
      rcases hev_nj with ⟨t, ht⟩
      have heq1 : 2 * n + 3 - 2 * j₁ = 2 * (2 * t + 1) + 1 := by omega
      have heq2 : 2 * n - 2 * j₁ + 1 = 2 * (2 * t) + 1 := by omega
      rw [heq1, heq2, Nat.popcount_two_mul_add_one, Nat.popcount_two_mul_add_one,
        Nat.popcount_two_mul_add_one, Nat.popcount_two_mul]
      omega
    have hpow_sub : (2 * n + 2 * j₁ - 1).popcount = r := by
      rw [hj₁_eq, Nat.popcount_two_pow_sub_one]
    have hQ_sub := popcount_sub_one_eq (n := 4 * n - 2 * j₁ + 4) (by omega)
    have hQ_m1 : 4 * n - 2 * j₁ + 4 - 1 = 4 * n - 2 * j₁ + 3 := by omega
    rw [hQ_m1, hQ_eq] at hQ_sub
    have h2s_k : 2 ≤ (6 * n + 4).popcount := two_le_popcount_of_not_isPowerOfTwo (by omega) hk2
    have h2s_Q : 2 ≤ (4 * n - 2 * j₁ + 4).popcount :=
      two_le_popcount_of_not_isPowerOfTwo (by omega) hQ_not_pow
    rw [hv_c, lambda_of_not_isPowerOfTwo hQ_not_pow, lambda_of_not_isPowerOfTwo hk2,
      Nat.cast_sub h2s_Q, Nat.cast_sub h2s_k, ← WithTop.coe_add, WithTop.coe_inj]
    omega
  have hPQ_pair :
      (if IsPowerOfTwo (2 * n + 2 * j₀) then 2 * n + 2 * j₀ else 4 * n - 2 * j₀ + 4) = 2 ^ r ∧
      (if IsPowerOfTwo (2 * n + 2 * j₀) then 4 * n - 2 * j₀ + 4 else 2 * n + 2 * j₀) =
        4 * n - 2 * j₁ + 4 ∧
      mrFourPairedCoeff n j₀ = mrFourPairedCoeff n j₁ := by
    rcases le_total j₁ (n + 2 - j₁) with hle | hge
    · have hj₀_eq : j₀ = j₁ := min_eq_left hle
      rw [hj₀_eq, ite_eq_left hj₁_pow, ite_eq_left hj₁_pow, hj₁_eq]
      exact ⟨rfl, rfl, rfl⟩
    · have hj₀_eq : j₀ = n + 2 - j₁ := min_eq_right hge
      have hA_eq : 2 * n + 2 * j₀ = 4 * n - 2 * j₁ + 4 := by omega
      have hB_eq : 4 * n - 2 * j₀ + 4 = 2 ^ r := by omega
      rw [hA_eq, ite_eq_right hQ_not_pow, ite_eq_right hQ_not_pow, hB_eq]
      refine ⟨rfl, rfl, ?_⟩
      rw [mrFourPairedCoeff_def, ite_eq_right hj₀_not_mid, mrFourPairedCoeff_def,
        ite_eq_right hj₁_not_mid, hj₀_eq, mrFourA_symm hn hj₁_mem,
        show n + 2 - (n + 2 - j₁) = j₁ by omega]
      congr 1
      push_cast
      ring
  refine ⟨j₀, hj₀_mem, hj₀_not_mid, ?_⟩
  dsimp only
  rw [hPQ_pair.1, hPQ_pair.2.1, hPQ_pair.2.2]
  refine ⟨isPowerOfTwo_two_pow r, hQ_not_pow, hP_lt, hQ_eq, hmu_eq, hv2_j₁, ?_⟩
  intro j hj hjne
  have hj' := Finset.mem_Icc.mp hj
  have hj_n : j ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
  by_cases hmid : 2 * j = n + 2
  · left
    rcases Nat.even_or_odd n with ⟨m, hnm⟩ | ⟨m, hodd⟩
    · have hm1 : 1 ≤ m := by omega
      have hjm : j = m + 1 := by omega
      have hn_eq : n = 2 * m := by omega
      have hk_eq : 6 * (2 * m) + 4 = 4 * (3 * m + 1) := by ring
      have hnot_3m1 : ¬ IsPowerOfTwo (3 * m + 1) := by
        intro hpow
        apply hk2
        rw [hn_eq, hk_eq, show 4 * (3 * m + 1) = 2 * (2 * (3 * m + 1)) by ring]
        exact isPowerOfTwo_two_mul_iff.mpr (isPowerOfTwo_two_mul_iff.mpr hpow)
      have hnot_6m2 : ¬ IsPowerOfTwo (6 * m + 2) := by
        rw [show 6 * m + 2 = 2 * (3 * m + 1) by ring]
        exact mt isPowerOfTwo_two_mul_iff.mp hnot_3m1
      have halt := alternating_binary_bound hm1 hnot_3m1
      have hA_eq : 2 * (2 * m) + 2 * (m + 1) = 6 * m + 2 := by omega
      have hB_eq : 4 * (2 * m) - 2 * (m + 1) + 4 = 6 * m + 2 := by omega
      have hv_A := v2_mrFourA (n := 2 * m) (j := m + 1) (by omega)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hv_L := v2_mrFourLHS (2 * m)
      have hv_mid_num :
          v2 ((mrFourA (2 * m) (m + 1) + mrFourB (2 * m) (m + 1) : ℕ) : ℚ) =
            v2 (mrFourA (2 * m) (m + 1) : ℚ) := v2_mrFour_middle hm1
      rw [hv_A] at hv_mid_num
      have hmid_eq : 2 * (m + 1) = 2 * m + 2 := by omega
      have hv_mid : v2 (mrFourPairedCoeff (2 * m) (m + 1)) =
          (((2 * ((2 * m).popcount : ℤ) + ((2 * (m + 1) - 1).popcount : ℤ) +
            ((2 * (2 * m) + 3 - 2 * (m + 1)).popcount : ℤ) -
            ((2 * (2 * m) + 2 * (m + 1) - 1).popcount : ℤ) -
            ((4 * (2 * m) - 2 * (m + 1) + 3).popcount : ℤ)) -
            (((2 * m).popcount : ℤ) + ((2 * m + 1).popcount : ℤ) + 2 -
              ((6 * (2 * m) + 4).popcount : ℤ) - (multiplicity 2 (6 * (2 * m) + 4) : ℤ)) : ℤ) :
            WithTop ℤ) := by
        rw [mrFourPairedCoeff_def, ite_eq_left hmid_eq, v2_div_eq_sub hv_mid_num hv_L]
      have h2s_k : 2 ≤ (6 * (2 * m) + 4).popcount :=
        two_le_popcount_of_not_isPowerOfTwo (by omega) (by rw [← hn_eq]; exact hk2)
      have h2s_6m2 : 2 ≤ (6 * m + 2).popcount :=
        two_le_popcount_of_not_isPowerOfTwo (by omega) hnot_6m2
      have hsub_3m : (6 * m + 2).popcount = (3 * m + 1).popcount := by
        rw [show 6 * m + 2 = 2 * (3 * m + 1) by ring, Nat.popcount_two_mul]
      have hsub_k : (6 * (2 * m) + 4).popcount = (3 * m + 1).popcount := by
        rw [hk_eq, show 4 * (3 * m + 1) = 2 * (2 * (3 * m + 1)) by ring,
          Nat.popcount_two_mul, Nat.popcount_two_mul]
      have hsub_3 := popcount_sub_one_eq (n := 3 * m + 1) (by omega)
      have h3m1 : 3 * m + 1 - 1 = 3 * m := by omega
      rw [h3m1] at hsub_3
      have hm_k : multiplicity 2 (6 * (2 * m) + 4) = multiplicity 2 (3 * m + 1) + 2 := by
        rw [hk_eq, show 4 * (3 * m + 1) = 2 * (2 * (3 * m + 1)) by ring,
          multiplicity_two_two_mul (by omega), multiplicity_two_two_mul (by omega)]
      have hs2m : (2 * m).popcount = m.popcount := Nat.popcount_two_mul m
      have hs2m1 : (2 * m + 1).popcount = m.popcount + 1 := Nat.popcount_two_mul_add_one m
      have hs6m1 : (6 * m + 1).popcount = (3 * m).popcount + 1 := by
        rw [show 6 * m + 1 = 2 * (3 * m) + 1 by ring, Nat.popcount_two_mul_add_one]
      have hw1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hw2 : 2 * (2 * m) + 3 - 2 * (m + 1) = 2 * m + 1 := by omega
      have hw3 : 2 * (2 * m) + 2 * (m + 1) - 1 = 6 * m + 1 := by omega
      have hw4 : 4 * (2 * m) - 2 * (m + 1) + 3 = 6 * m + 1 := by omega
      rw [hw1, hw2, hw3, hw4] at hv_mid
      rw [hn_eq, hjm, hA_eq, hB_eq, hv_mid,
        lambda_of_not_isPowerOfTwo (by rw [← hn_eq]; exact hk2),
        lambda_of_not_isPowerOfTwo hnot_6m2, Nat.cast_sub h2s_k, Nat.cast_sub h2s_6m2,
        ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_le_coe]
      omega
    · exfalso; omega
  · have hA_not_pow : ¬ IsPowerOfTwo (2 * n + 2 * j) := by
      intro hApow
      have huniq := unique_isPowerOfTwo_in_Icc (a := 2 * n + 2) (b := 4 * n + 2) (by omega)
        (by omega) (by omega) hApow (by omega) (by omega) hj₁_pow
      have hjj₁ : j = j₁ := by omega
      have hj₀_eq : j₀ = j := by
        dsimp [j₀]
        rw [min_eq_left (by omega : j₁ ≤ n + 2 - j₁)]
        exact hjj₁.symm
      exact hjne hj₀_eq.symm
    have hB_not_pow : ¬ IsPowerOfTwo (4 * n - 2 * j + 4) := by
      intro hBpow
      have huniq := unique_isPowerOfTwo_in_Icc (a := 2 * n + 2) (b := 4 * n + 2) (by omega)
        (by omega) (by omega) hBpow (by omega) (by omega) hj₁_pow
      have hjj₁ : n + 2 - j = j₁ := by omega
      have hj₀_eq : j₀ = j := by
        dsimp [j₀]
        rw [min_eq_right (by omega : n + 2 - j₁ ≤ j₁)]
        omega
      exact hjne hj₀_eq.symm
    have h2s_k : 2 ≤ (6 * n + 4).popcount := two_le_popcount_of_not_isPowerOfTwo (by omega) hk2
    have h2s_A : 2 ≤ (2 * n + 2 * j).popcount :=
      two_le_popcount_of_not_isPowerOfTwo (by omega) hA_not_pow
    have h2s_B : 2 ≤ (4 * n - 2 * j + 4).popcount :=
      two_le_popcount_of_not_isPowerOfTwo (by omega) hB_not_pow
    have hsubA := popcount_sub_one_eq (n := 2 * n + 2 * j) (by omega)
    have hsubB := popcount_sub_one_eq (n := 4 * n - 2 * j + 4) (by omega)
    have hBm1 : 4 * n - 2 * j + 4 - 1 = 4 * n - 2 * j + 3 := by omega
    rw [hBm1] at hsubB
    have hs_2j1 : (2 * j - 1).popcount = (j - 1).popcount + 1 := by
      rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega, Nat.popcount_two_mul_add_one]
    have h2nj_eq : 2 * n + 3 - 2 * j = 2 * (n - j + 1) + 1 := by omega
    have hs_2nj3 : (2 * n + 3 - 2 * j).popcount = (n - j + 1).popcount + 1 := by
      rw [h2nj_eq, Nat.popcount_two_mul_add_one]
    have hnot_nj : ¬ IsPowerOfTwo (n + j) := by
      intro hpow
      apply hA_not_pow
      rw [show 2 * n + 2 * j = 2 * (n + j) by ring]
      exact isPowerOfTwo_two_mul_iff.mpr hpow
    have hnot_2nj2 : ¬ IsPowerOfTwo (2 * n - j + 2) := by
      intro hpow
      apply hB_not_pow
      rw [show 4 * n - 2 * j + 4 = 2 * (2 * n - j + 2) by omega]
      exact isPowerOfTwo_two_mul_iff.mpr hpow
    have hm_A : multiplicity 2 (2 * n + 2 * j) = multiplicity 2 (n + j) + 1 := by
      rw [show 2 * n + 2 * j = 2 * (n + j) by ring]
      exact multiplicity_two_two_mul (by omega)
    have hm_B : multiplicity 2 (4 * n - 2 * j + 4) = multiplicity 2 (2 * n - j + 2) + 1 := by
      rw [show 4 * n - 2 * j + 4 = 2 * (2 * n - j + 2) by omega]
      exact multiplicity_two_two_mul (by omega)
    have hcarryA := popcount_add_ge_one_add_multiplicity
      (x := j - 1) (y := n - j + 1) (N := n + j) (by omega) hnot_nj
    have hcarryB := popcount_add_ge_one_add_multiplicity
      (x := n - j + 1) (y := j - 1) (N := 2 * n - j + 2) (by omega) hnot_2nj2
    have hmin_le := min_multiplicity_two_le_add (a := 2 * n + 2 * j) (b := 4 * n - 2 * j + 4)
      (by omega) (by omega)
    have hk_sum : 2 * n + 2 * j + (4 * n - 2 * j + 4) = 6 * n + 4 := by omega
    rw [hk_sum] at hmin_le
    set V : ℤ :=
      ((6 * n + 4).popcount : ℤ) - 2 + (multiplicity 2 (6 * n + 4) : ℤ) +
        ((2 * j - 1).popcount : ℤ) + ((2 * n + 3 - 2 * j).popcount : ℤ) -
        ((2 * n + 2 * j - 1).popcount : ℤ) - ((4 * n - 2 * j + 3).popcount : ℤ) +
      (((2 * n + 2 * j).popcount : ℤ) - 2) +
      (((4 * n - 2 * j + 4).popcount : ℤ) - 2)
    have hV_eq :
        v2 (mrFourPairedCoeff n j) + ((lambda (2 * n + 2 * j) : ℤ) : WithTop ℤ) +
          ((lambda (4 * n - 2 * j + 4) : ℤ) : WithTop ℤ) = (V : WithTop ℤ) := by
      rw [hv2_paired_form j hj_n hmid, lambda_of_not_isPowerOfTwo hA_not_pow,
        lambda_of_not_isPowerOfTwo hB_not_pow, Nat.cast_sub h2s_A, Nat.cast_sub h2s_B,
        ← WithTop.coe_add, ← WithTop.coe_add]
      rfl
    have hlam_k : ((lambda (6 * n + 4) : ℤ) : WithTop ℤ) =
        ((((6 * n + 4).popcount : ℤ) - 2 : ℤ) : WithTop ℤ) := by
      rw [lambda_of_not_isPowerOfTwo hk2, Nat.cast_sub h2s_k]; norm_num
    have hV_ge : ((6 * n + 4).popcount : ℤ) - 2 ≤ V := by
      dsimp [V]
      omega
    rw [hV_eq, hlam_k]
    rcases lt_or_eq_of_le hV_ge with hlt | heq
    · left
      rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
      omega
    · right
      refine ⟨congrArg WithTop.some heq.symm, ?_⟩
      exact mu_lt_add_of_multiplicity_le hk2 hA_not_pow hB_not_pow (by omega) ⟨3 * n + 2, by ring⟩
        (by dsimp [V] at heq; omega) (by dsimp [V] at heq; omega)

end Papers.arxiv_2605_09738

end
