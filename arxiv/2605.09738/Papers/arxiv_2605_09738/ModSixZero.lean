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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paired Weight-$6n$ Eisenstein Recurrence and 2-Adic Coefficient Valuations

This module develops the paired Mertens–Rolen recurrence at weight $k = 6n$ ($n \ge 2$), exact
$2$-adic valuations of the paired recurrence coefficients, and the recurrence valuation summary
theorems for both non-power-of-two $n$ and dyadic $n = 2^m$.

## Main declarations

- `mrZeroLHS`, `mrZeroA`, `mrZeroB`, `mrZeroPairedCoeff`: binomial constituents and rational
  paired recurrence coefficients for $G_{6n}$.
- `eisensteinG_six_mul_eq_paired_sum`: paired Mertens–Rolen recurrence for $G_{6n}$ over
  `insert n (Finset.Icc 1 (n / 2))`.
- `mrZeroA_symm`, `v2_mrZeroLHS`, `v2_mrZeroPairedCoeff_self`, `v2_mrZeroPairedCoeff_half`,
  `v2_mrZeroPairedCoeff_paired_lt`, `v2_mrZeroPairedCoeff_paired_eq`,
  `v2_mrZeroPairedCoeff_paired_gt`: symmetry identities and exact $2$-adic valuations for the
  boundary, middle, and paired coefficients.
- `six_mul_recurrence_analysis_not_pow2`, `six_mul_recurrence_analysis_pow2`: summary
  recurrence analyses at weight $6n$ for non-power-of-two $n$ and dyadic $n = 2^m$.

## Source correspondence

- `EisenRecCoefv3.tex`:
  - Section 3, Case 2 (lines 214–264): Mertens–Rolen weight-$6n$ recurrence, paired summation,
    middle/boundary/one-power-of-two/no-power-of-two $2$-adic valuation bounds.
  - Section 4 (lines 381–389): valuation structure of $G_{6n}$ for $n = 2^m \ge 2$.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_09738

open UpperHalfPlane _root_.ModularForm

/-! ### 1. Paired Recurrence Coefficients and Weight-$6n$ Identity -/

/-- Left-hand binomial normalizer $\binom{6n + 1}{2n}$ for the weight-$6n$ recurrence. -/
def mrZeroLHS (n : ℕ) : ℕ :=
  (6 * n + 1).choose (2 * n)

theorem mrZeroLHS_def (n : ℕ) : mrZeroLHS n = (6 * n + 1).choose (2 * n) := by
  rw [mrZeroLHS]

theorem mrZeroLHS_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mrZeroLHS n := by
  rw [mrZeroLHS_def]; exact Nat.choose_pos (by omega)

theorem mrZeroLHS_ne_zero {n : ℕ} (hn : 1 ≤ n) : mrZeroLHS n ≠ 0 :=
  (mrZeroLHS_pos hn).ne'

/-- First binomial numerator constituent $\binom{2n + 2j - 1}{2n}\binom{4n - 2j - 1}{2n}$. -/
def mrZeroA (n j : ℕ) : ℕ :=
  (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j - 1).choose (2 * n)

theorem mrZeroA_def (n j : ℕ) :
    mrZeroA n j = (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j - 1).choose (2 * n) := by
  rw [mrZeroA]

@[simp]
theorem mrZeroA_self {n : ℕ} (hn : 1 ≤ n) : mrZeroA n n = 0 := by
  rw [mrZeroA_def]
  have h0 : (4 * n - 2 * n - 1).choose (2 * n) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [h0, mul_zero]

theorem mrZeroA_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) : 0 < mrZeroA n j := by
  rw [mrZeroA_def]; exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem mrZeroA_ne_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) : mrZeroA n j ≠ 0 :=
  (mrZeroA_pos hj1 hjn).ne'

/-- Reflection symmetry `mrZeroA n (n - j) = mrZeroA n j` for $1 \le j < n$. -/
theorem mrZeroA_symm {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    mrZeroA n (n - j) = mrZeroA n j := by
  rw [mrZeroA_def, mrZeroA_def,
    show 2 * n + 2 * (n - j) - 1 = 4 * n - 2 * j - 1 by omega,
    show 4 * n - 2 * (n - j) - 1 = 2 * n + 2 * j - 1 by omega, mul_comm]

/-- Second binomial numerator constituent
$2 \binom{2n + 2j - 1}{2n}\binom{4n - 2j - 1}{2n - 2}$. -/
def mrZeroB (n j : ℕ) : ℕ :=
  2 * (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j - 1).choose (2 * n - 2)

theorem mrZeroB_def (n j : ℕ) :
    mrZeroB n j =
      2 * (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j - 1).choose (2 * n - 2) := by
  rw [mrZeroB]

theorem mrZeroB_pos {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < mrZeroB n j := by
  rw [mrZeroB_def]
  exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
    (Nat.choose_pos (by omega))

theorem mrZeroB_ne_zero {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    mrZeroB n j ≠ 0 :=
  (mrZeroB_pos hn hj1 hjn).ne'

/-- Paired rational recurrence coefficient of $G_{2n + 2j} G_{4n - 2j}$ in the weight-$6n$
recurrence indexed by `insert n (Finset.Icc 1 (n / 2))`. -/
def mrZeroPairedCoeff (n j : ℕ) : ℚ :=
  if j = n then (mrZeroB n n : ℚ) / (mrZeroLHS n : ℚ)
  else if 2 * j = n then ((mrZeroA n j + mrZeroB n j : ℕ) : ℚ) / (mrZeroLHS n : ℚ)
  else ((2 * mrZeroA n j + mrZeroB n j + mrZeroB n (n - j) : ℕ) : ℚ) / (mrZeroLHS n : ℚ)

theorem mrZeroPairedCoeff_def (n j : ℕ) :
    mrZeroPairedCoeff n j =
      if j = n then (mrZeroB n n : ℚ) / (mrZeroLHS n : ℚ)
      else if 2 * j = n then ((mrZeroA n j + mrZeroB n j : ℕ) : ℚ) / (mrZeroLHS n : ℚ)
      else ((2 * mrZeroA n j + mrZeroB n j + mrZeroB n (n - j) : ℕ) : ℚ) / (mrZeroLHS n : ℚ) := by
  rw [mrZeroPairedCoeff]

@[simp]
theorem mrZeroPairedCoeff_self (n : ℕ) :
    mrZeroPairedCoeff n n = (mrZeroB n n : ℚ) / (mrZeroLHS n : ℚ) := by
  rw [mrZeroPairedCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

theorem mrZeroPairedCoeff_half_eq {n j : ℕ} (hjn : j < n) (hhalf : 2 * j = n) :
    mrZeroPairedCoeff n j =
      ((mrZeroA n j + mrZeroB n j : ℕ) : ℚ) / (mrZeroLHS n : ℚ) := by
  rw [mrZeroPairedCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hjn.ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hhalf h)]

theorem mrZeroPairedCoeff_half {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    mrZeroPairedCoeff n (n / 2) =
      ((mrZeroA n (n / 2) + mrZeroB n (n / 2) : ℕ) : ℚ) / (mrZeroLHS n : ℚ) :=
  mrZeroPairedCoeff_half_eq (by omega) (by rcases heven with ⟨m, rfl⟩; omega)

theorem mrZeroPairedCoeff_paired {n j : ℕ} (hjn : j < n) (hjhalf : 2 * j ≠ n) :
    mrZeroPairedCoeff n j =
      ((2 * mrZeroA n j + mrZeroB n j + mrZeroB n (n - j) : ℕ) : ℚ) / (mrZeroLHS n : ℚ) := by
  rw [mrZeroPairedCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hjn.ne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hjhalf)]

theorem mrZeroPairedCoeff_ne_zero {n j : ℕ} (hn : 2 ≤ n)
    (hj : j ∈ insert n (Finset.Icc 1 (n / 2))) : mrZeroPairedCoeff n j ≠ 0 := by
  have hL : (mrZeroLHS n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mrZeroLHS_ne_zero (by omega))
  rcases Finset.mem_insert.mp hj with rfl | hj_icc
  · rw [mrZeroPairedCoeff_self]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (mrZeroB_ne_zero hn (by omega) le_rfl)) hL
  · have hj1 := (Finset.mem_Icc.mp hj_icc).1
    have hjle := (Finset.mem_Icc.mp hj_icc).2
    have hB := mrZeroB_pos hn hj1 (by omega)
    by_cases hhalf : 2 * j = n
    · rw [mrZeroPairedCoeff_half_eq (by omega) hhalf]
      exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hL
    · rw [mrZeroPairedCoeff_paired (by omega) hhalf]
      exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hL

/-- **Paired Mertens–Rolen weight-$6n$ recurrence**: for $n \ge 2$ and $\tau \in \mathbb{H}$,
$G_{6n}(\tau) = \sum_{j \in \{n\} \cup [1, n/2]} c_j\, G_{2n + 2j}(\tau) G_{4n - 2j}(\tau)$. -/
theorem eisensteinG_six_mul_eq_paired_sum {n : ℕ} (hn : 2 ≤ n) (τ : ℍ) :
    _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n) τ =
      ∑ j ∈ (insert n (Finset.Icc 1 (n / 2))).attach,
        ((mrZeroPairedCoeff n j.1 : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG
            (by have hj := j.2; simp only [Finset.mem_insert, Finset.mem_Icc] at hj; omega :
              3 ≤ 2 * n + 2 * j.1) τ *
          _root_.ModularForm.eisensteinG
            (by have hj := j.2; simp only [Finset.mem_insert, Finset.mem_Icc] at hj; omega :
              3 ≤ 4 * n - 2 * j.1) τ := by
  let L := τ.periodPair
  have hLHS0 : ((mrZeroLHS n : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mrZeroLHS_ne_zero (by omega))
  let g : ℕ → ℂ := fun j ↦
    (((mrZeroA n j + mrZeroB n j : ℕ) : ℚ) / (mrZeroLHS n : ℚ) : ℂ) *
      (L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j))
  have hsum_full : L.G (6 * n) = ∑ j ∈ Finset.Icc 1 n, g j := by
    have hmul : ((mrZeroLHS n : ℕ) : ℂ) * L.G (6 * n) =
        ∑ j ∈ Finset.Icc 1 n, ((mrZeroLHS n : ℕ) : ℂ) * g j := by
      rw [mrZeroLHS_def, L.mertens_rolen_six_mul_G_recurrence hn]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]; rw [← mrZeroLHS_def, ← mrZeroA_def, ← mrZeroB_def]; push_cast
      field_simp [hLHS0]
    rw [← Finset.mul_sum] at hmul; exact mul_left_cancel₀ hLHS0 hmul
  have hsplit_top : ∑ j ∈ Finset.Icc 1 n, g j = g n + ∑ j ∈ Finset.Icc 1 (n - 1), g j := by
    rw [← Finset.add_sum_erase _ g (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hsplit_mid : ∑ j ∈ Finset.Icc 1 (n - 1), g j =
      (∑ j ∈ Finset.Icc 1 (n / 2), g j) + ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 1), g j := by
    have hu : Finset.Icc 1 (n - 1) =
        Finset.Icc 1 (n / 2) ∪ Finset.Icc (n / 2 + 1) (n - 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hd : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Icc (n / 2 + 1) (n - 1)) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  have hbij : ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 1), g j =
      ∑ j ∈ Finset.Icc 1 (n / 2), (if 2 * j = n then 0 else g (n - j)) := by
    have hlow : ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 1), g j =
        ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), g (n - j) := by
      refine Finset.sum_bij (fun j _ ↦ n - j)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨n - k, by simp only [Finset.mem_Icc] at hk ⊢; omega,
          by simp only [Finset.mem_Icc] at hk; omega⟩)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; rw [show n - (n - j) = j by omega])
    have hfil : Finset.Icc 1 ((n - 1) / 2) =
        (Finset.Icc 1 (n / 2)).filter (fun j ↦ 2 * j ≠ n) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hlow, hfil, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : 2 * j = n <;> simp [h]
  have hrhs : (∑ j ∈ (insert n (Finset.Icc 1 (n / 2))).attach,
      ((mrZeroPairedCoeff n j.1 : ℚ) : ℂ) *
        _root_.ModularForm.eisensteinG
          (by have hj := j.2; simp only [Finset.mem_insert, Finset.mem_Icc] at hj; omega :
            3 ≤ 2 * n + 2 * j.1) τ *
        _root_.ModularForm.eisensteinG
          (by have hj := j.2; simp only [Finset.mem_insert, Finset.mem_Icc] at hj; omega :
            3 ≤ 4 * n - 2 * j.1) τ) =
      ∑ j ∈ insert n (Finset.Icc 1 (n / 2)),
        ((mrZeroPairedCoeff n j : ℚ) : ℂ) * (L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j)) := by
    trans ∑ j ∈ (insert n (Finset.Icc 1 (n / 2))).attach,
        ((mrZeroPairedCoeff n j.1 : ℚ) : ℂ) * (L.G (2 * n + 2 * j.1) * L.G (4 * n - 2 * j.1))
    · refine Finset.sum_congr rfl fun j _ ↦ by
        rw [_root_.ModularForm.eisensteinG_eq_G_periodPair,
          _root_.ModularForm.eisensteinG_eq_G_periodPair, mul_assoc]
    · exact Finset.sum_attach (insert n (Finset.Icc 1 (n / 2))) fun j ↦
        ((mrZeroPairedCoeff n j : ℚ) : ℂ) * (L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j))
  rw [_root_.ModularForm.eisensteinG_eq_G_periodPair, hsum_full, hsplit_top, hsplit_mid, hbij,
    ← Finset.sum_add_distrib, hrhs,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega : n ∉ Finset.Icc 1 (n / 2))]
  congr 1
  · rw [mrZeroPairedCoeff_self]; dsimp only [g]; rw [mrZeroA_self (by omega), zero_add]
    push_cast; rfl
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_icc := Finset.mem_Icc.mp hj
    have hjn : j < n := by omega
    dsimp only [g]
    split_ifs with hhalf
    · rw [add_zero, mrZeroPairedCoeff_half_eq hjn hhalf]; push_cast; rfl
    · have hG : L.G (2 * n + 2 * (n - j)) * L.G (4 * n - 2 * (n - j)) =
          L.G (2 * n + 2 * j) * L.G (4 * n - 2 * j) := by
        rw [show 2 * n + 2 * (n - j) = 4 * n - 2 * j by omega,
          show 4 * n - 2 * (n - j) = 2 * n + 2 * j by omega, mul_comm]
      rw [hG, ← add_mul, mrZeroPairedCoeff_paired hjn hhalf, mrZeroA_symm hj_icc.1 hjn]
      congr 1; push_cast; ring

/-! ### 2. Combinatorial Identities and Exact 2-Adic Valuations -/

private lemma multiplicity_two_eq_zero_of_odd {m : ℕ} (hm : m % 2 = 1) :
    multiplicity 2 m = 0 := by
  by_contra h0
  have hd : 2 ^ 1 ∣ m := (multiplicity_dvd_iff_le (by omega)).mpr (Nat.pos_of_ne_zero h0)
  omega

private lemma multiplicity_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity 2 (a * b) = multiplicity 2 a + multiplicity 2 b := by
  have hcast : ((multiplicity 2 (a * b) : ℤ) : WithTop ℤ) =
      (((multiplicity 2 a + multiplicity 2 b : ℕ) : ℤ) : WithTop ℤ) := by
    rw [← v2_natCast (Nat.mul_ne_zero ha hb), Nat.cast_mul, v2_mul,
      v2_natCast ha, v2_natCast hb]
    push_cast; rfl
  exact Int.ofNat.inj (WithTop.coe_inj.mp hcast)

private lemma multiplicity_two_three_mul {n : ℕ} (hn : 1 ≤ n) :
    multiplicity 2 (3 * n) = multiplicity 2 n := by
  rw [multiplicity_two_mul (by decide) (by omega),
    multiplicity_two_eq_zero_of_odd (by decide), zero_add]

private lemma multiplicity_two_six_mul {n : ℕ} (hn : 1 ≤ n) :
    multiplicity 2 (6 * n) = multiplicity 2 n + 1 := by
  rw [show 6 * n = 2 * (3 * n) by ring, multiplicity_two_two_mul (by omega),
    multiplicity_two_three_mul hn]

private lemma multiplicity_two_eq_of_add_lt {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsum : a + b = c) (hlt : multiplicity 2 c < multiplicity 2 a) :
    multiplicity 2 b = multiplicity 2 c := by
  have hne : multiplicity 2 b ≠ multiplicity 2 a := by
    intro heq
    obtain ⟨r, hr⟩ : ∃ r, multiplicity 2 a = r := ⟨_, rfl⟩
    have hd1 : 2 ^ r ∣ a := (multiplicity_dvd_iff_le (by omega)).mpr hr.ge
    have hd2 : 2 ^ r ∣ b := (multiplicity_dvd_iff_le (by omega)).mpr (hr ▸ heq.ge)
    have hdc : 2 ^ r ∣ c := hsum ▸ dvd_add hd1 hd2
    have hle := (multiplicity_dvd_iff_le (by omega : c ≠ 0)).mp hdc
    omega
  have hadd := multiplicity_two_add_eq_min ha hb hne.symm
  rw [hsum] at hadd; omega

private lemma choose_add_two_mul (M k : ℕ) :
    M.choose (k + 2) * (k + 2) * (k + 1) = M.choose k * (M - k) * (M - (k + 1)) := by
  calc M.choose (k + 2) * (k + 2) * (k + 1)
    _ = M.choose (k + 1) * (M - (k + 1)) * (k + 1) := by rw [Nat.choose_succ_right_eq M (k + 1)]
    _ = M.choose (k + 1) * (k + 1) * (M - (k + 1)) := by ring
    _ = M.choose k * (M - k) * (M - (k + 1)) := by rw [Nat.choose_succ_right_eq M k]

/-- Middle-term proportionality
`(n + 1) * mrZeroB n (n / 2) = 4 * (2 * n - 1) * mrZeroA n (n / 2)` for even $n \ge 2$. -/
theorem mrZeroB_half_mul {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (n + 1) * mrZeroB n (n / 2) = 4 * (2 * n - 1) * mrZeroA n (n / 2) := by
  have h2j : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
  have hc := choose_add_two_mul (3 * n - 1) (2 * n - 2)
  rw [show 2 * n - 2 + 2 = 2 * n by omega, show 2 * n - 2 + 1 = 2 * n - 1 by omega,
    show 3 * n - 1 - (2 * n - 2) = n + 1 by omega,
    show 3 * n - 1 - (2 * n - 1) = n by omega] at hc
  have hc' : (3 * n - 1).choose (2 * n) * 2 * (2 * n - 1) =
      (3 * n - 1).choose (2 * n - 2) * (n + 1) :=
    Nat.mul_right_cancel (by omega : 0 < n) (by linear_combination hc)
  rw [mrZeroB_def, mrZeroA_def, show 2 * n + 2 * (n / 2) - 1 = 3 * n - 1 by omega,
    show 4 * n - 2 * (n / 2) - 1 = 3 * n - 1 by omega]
  calc (n + 1) * (2 * (3 * n - 1).choose (2 * n) * (3 * n - 1).choose (2 * n - 2))
    _ = 2 * (3 * n - 1).choose (2 * n) * ((3 * n - 1).choose (2 * n - 2) * (n + 1)) := by ring
    _ = 2 * (3 * n - 1).choose (2 * n) *
          ((3 * n - 1).choose (2 * n) * 2 * (2 * n - 1)) := by rw [← hc']
    _ = 4 * (2 * n - 1) * ((3 * n - 1).choose (2 * n) * (3 * n - 1).choose (2 * n)) := by ring

/-- Paired-term proportionality relating `mrZeroB n j` to `mrZeroA n j` for $j < n$. -/
theorem mrZeroB_mul_eq {n j : ℕ} (hn : 2 ≤ n) (hjn : j < n) :
    (n - j) * (2 * n - 2 * j + 1) * mrZeroB n j = 2 * n * (2 * n - 1) * mrZeroA n j := by
  have hc := choose_add_two_mul (4 * n - 2 * j - 1) (2 * n - 2)
  rw [show 2 * n - 2 + 2 = 2 * n by omega, show 2 * n - 2 + 1 = 2 * n - 1 by omega,
    show 4 * n - 2 * j - 1 - (2 * n - 2) = 2 * n - 2 * j + 1 by omega,
    show 4 * n - 2 * j - 1 - (2 * n - 1) = 2 * (n - j) by omega] at hc
  rw [mrZeroB_def, mrZeroA_def]
  calc (n - j) * (2 * n - 2 * j + 1) *
        (2 * (2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j - 1).choose (2 * n - 2))
    _ = (2 * n + 2 * j - 1).choose (2 * n) *
          ((4 * n - 2 * j - 1).choose (2 * n - 2) * (2 * n - 2 * j + 1) * (2 * (n - j))) := by
        ring
    _ = (2 * n + 2 * j - 1).choose (2 * n) *
          ((4 * n - 2 * j - 1).choose (2 * n) * (2 * n) * (2 * n - 1)) := by rw [← hc]
    _ = 2 * n * (2 * n - 1) *
          ((2 * n + 2 * j - 1).choose (2 * n) * (4 * n - 2 * j - 1).choose (2 * n)) := by ring

/-- Reflected paired-term proportionality relating `mrZeroB n (n - j)` to `mrZeroA n j` for
$1 \le j < n$. -/
theorem mrZeroB_symm_mul_eq {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n) :
    j * (2 * j + 1) * mrZeroB n (n - j) = 2 * n * (2 * n - 1) * mrZeroA n j := by
  have h := mrZeroB_mul_eq (n := n) (j := n - j) hn (by omega)
  rwa [show n - (n - j) = j by omega,
    show 2 * n - 2 * (n - j) + 1 = 2 * j + 1 by omega, mrZeroA_symm hj1 hjn] at h

/-- Exact $2$-adic valuation of the binomial normalizer `mrZeroLHS n`. -/
theorem v2_mrZeroLHS {n : ℕ} (hn : 1 ≤ n) :
    v2 (mrZeroLHS n : ℚ) =
      ((2 * (n.popcount : ℤ) - ((6 * n).popcount : ℤ) : ℤ) : WithTop ℤ) := by
  rw [v2_natCast (mrZeroLHS_ne_zero hn), mrZeroLHS_def]
  have hch := Nat.popcount_add_add_multiplicity_two_choose (2 * n) (4 * n + 1)
  have hp1 : (2 * n).popcount = n.popcount := Nat.popcount_two_mul n
  have hp2 : (4 * n + 1).popcount = n.popcount + 1 := by
    rw [show 4 * n + 1 = 2 * (2 * n) + 1 by ring, Nat.popcount_two_mul_add_one,
      Nat.popcount_two_mul]
  have hp3 : (6 * n + 1).popcount = (6 * n).popcount + 1 := by
    rw [show 6 * n + 1 = 2 * (3 * n) + 1 by ring, Nat.popcount_two_mul_add_one,
      show 6 * n = 2 * (3 * n) by ring, Nat.popcount_two_mul]
  rw [show 2 * n + (4 * n + 1) = 6 * n + 1 by omega, hp1, hp2, hp3] at hch
  congr 1; omega

private lemma v2_inv_mrZeroLHS {n : ℕ} (hn : 1 ≤ n) :
    v2 ((mrZeroLHS n : ℚ)⁻¹) =
      (((-(2 * (n.popcount : ℤ) - ((6 * n).popcount : ℤ)) : ℤ)) : WithTop ℤ) := by
  have hL : (mrZeroLHS n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mrZeroLHS_ne_zero hn)
  have h1 := v2_div (1 : ℚ) hL
  rw [one_div, v2_one, zero_add] at h1
  have hLval := v2_mrZeroLHS hn
  rw [v2_of_ne_zero hL] at hLval
  rw [h1, WithTop.coe_inj.mp hLval]

/-- Exact $2$-adic valuation of `mrZeroA n j / mrZeroLHS n` for $1 \le j < n$. -/
theorem v2_mrZeroA_div_mrZeroLHS {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    v2 ((mrZeroA n j : ℚ) / (mrZeroLHS n : ℚ)) =
      ((((6 * n).popcount : ℤ) + ((2 * j - 1).popcount : ℤ) +
        ((2 * n - 2 * j - 1).popcount : ℤ) - ((2 * n + 2 * j - 1).popcount : ℤ) -
        ((4 * n - 2 * j - 1).popcount : ℤ) : ℤ) : WithTop ℤ) := by
  have hch1 := Nat.popcount_add_add_multiplicity_two_choose (2 * n) (2 * j - 1)
  have hch2 := Nat.popcount_add_add_multiplicity_two_choose (2 * n) (2 * n - 2 * j - 1)
  rw [show 2 * n + (2 * j - 1) = 2 * n + 2 * j - 1 by omega, Nat.popcount_two_mul] at hch1
  rw [show 2 * n + (2 * n - 2 * j - 1) = 4 * n - 2 * j - 1 by omega, Nat.popcount_two_mul] at hch2
  have hA : v2 (mrZeroA n j : ℚ) =
      (((2 * (n.popcount : ℤ) + ((2 * j - 1).popcount : ℤ) +
        ((2 * n - 2 * j - 1).popcount : ℤ) - ((2 * n + 2 * j - 1).popcount : ℤ) -
        ((4 * n - 2 * j - 1).popcount : ℤ) : ℤ)) : WithTop ℤ) := by
    rw [mrZeroA_def, Nat.cast_mul, v2_mul, v2_natCast (Nat.choose_pos (by omega)).ne',
      v2_natCast (Nat.choose_pos (by omega)).ne', ← WithTop.coe_add]
    congr 1; omega
  rw [div_eq_mul_inv, v2_mul, hA, v2_inv_mrZeroLHS (by omega : 1 ≤ n), ← WithTop.coe_add]
  congr 1; omega

/-- Exact $2$-adic valuation of `mrZeroB n j / mrZeroLHS n` for $n \ge 2$ and $1 \le j < n$. -/
theorem v2_mrZeroB_div_mrZeroLHS {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n) :
    v2 ((mrZeroB n j : ℚ) / (mrZeroLHS n : ℚ)) =
      ((((6 * n).popcount : ℤ) + (multiplicity 2 n : ℤ) + ((2 * j - 1).popcount : ℤ) +
        ((2 * n - 2 * j + 1).popcount : ℤ) - ((2 * n + 2 * j - 1).popcount : ℤ) -
        ((4 * n - 2 * j - 1).popcount : ℤ) : ℤ) : WithTop ℤ) := by
  have hch1 := Nat.popcount_add_add_multiplicity_two_choose (2 * n) (2 * j - 1)
  have hch2 := Nat.popcount_add_add_multiplicity_two_choose (2 * n - 2) (2 * n - 2 * j + 1)
  have hp2n : (2 * n - 2).popcount = (n - 1).popcount := by
    rw [show 2 * n - 2 = 2 * (n - 1) by omega, Nat.popcount_two_mul]
  have hsub := popcount_sub_one_eq (by omega : 1 ≤ n)
  rw [show 2 * n + (2 * j - 1) = 2 * n + 2 * j - 1 by omega, Nat.popcount_two_mul] at hch1
  rw [show (2 * n - 2) + (2 * n - 2 * j + 1) = 4 * n - 2 * j - 1 by omega, hp2n] at hch2
  have hB : v2 (mrZeroB n j : ℚ) =
      (((2 * (n.popcount : ℤ) + (multiplicity 2 n : ℤ) + ((2 * j - 1).popcount : ℤ) +
        ((2 * n - 2 * j + 1).popcount : ℤ) - ((2 * n + 2 * j - 1).popcount : ℤ) -
        ((4 * n - 2 * j - 1).popcount : ℤ) : ℤ)) : WithTop ℤ) := by
    rw [mrZeroB_def, mul_assoc, Nat.cast_mul, Nat.cast_ofNat, v2_mul, v2_two, Nat.cast_mul,
      v2_mul, v2_natCast (Nat.choose_pos (by omega)).ne',
      v2_natCast (Nat.choose_pos (by omega)).ne',
      show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_add, ← WithTop.coe_add]
    congr 1; omega
  rw [div_eq_mul_inv, v2_mul, hB, v2_inv_mrZeroLHS (by omega : 1 ≤ n), ← WithTop.coe_add]
  congr 1; omega

/-- Exact $2$-adic valuation of the boundary coefficient `mrZeroPairedCoeff n n` ($n \ge 2$). -/
theorem v2_mrZeroPairedCoeff_self {n : ℕ} (hn : 2 ≤ n) :
    v2 (mrZeroPairedCoeff n n) =
      ((((6 * n).popcount : ℤ) - (n.popcount : ℤ) : ℤ) : WithTop ℤ) := by
  have hch1 := Nat.popcount_add_add_multiplicity_two_choose (2 * n) (2 * n - 1)
  have hch2 := Nat.popcount_add_add_multiplicity_two_choose (2 * n - 2) 1
  have hp2n : (2 * n - 2).popcount = (n - 1).popcount := by
    rw [show 2 * n - 2 = 2 * (n - 1) by omega, Nat.popcount_two_mul]
  have hsub := popcount_sub_one_eq (by omega : 1 ≤ n)
  have hsub4 := popcount_sub_one_eq (by omega : 1 ≤ 4 * n)
  have hp4 : (4 * n).popcount = n.popcount := by
    rw [show 4 * n = 2 * (2 * n) by ring, Nat.popcount_two_mul, Nat.popcount_two_mul]
  have hm4 : multiplicity 2 (4 * n) = multiplicity 2 n + 2 := by
    rw [show 4 * n = 2 * (2 * n) by ring, multiplicity_two_two_mul (by omega),
      multiplicity_two_two_mul (by omega)]
  rw [hp4, hm4] at hsub4
  rw [show 2 * n + (2 * n - 1) = 4 * n - 1 by omega, Nat.popcount_two_mul] at hch1
  rw [show (2 * n - 2) + 1 = 2 * n - 1 by omega, hp2n, Nat.popcount_one] at hch2
  have hB : v2 (mrZeroB n n : ℚ) = ((n.popcount : ℤ) : WithTop ℤ) := by
    rw [mrZeroB_def, show 2 * n + 2 * n - 1 = 4 * n - 1 by omega,
      show 4 * n - 2 * n - 1 = 2 * n - 1 by omega, mul_assoc, Nat.cast_mul, Nat.cast_ofNat,
      v2_mul, v2_two, Nat.cast_mul, v2_mul, v2_natCast (Nat.choose_pos (by omega)).ne',
      v2_natCast (Nat.choose_pos (by omega)).ne',
      show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_add, ← WithTop.coe_add]
    congr 1; omega
  rw [mrZeroPairedCoeff_self, div_eq_mul_inv, v2_mul, hB, v2_inv_mrZeroLHS (by omega : 1 ≤ n),
    ← WithTop.coe_add]
  congr 1; omega

/-- Exact $2$-adic valuation of the middle coefficient `mrZeroPairedCoeff n (n / 2)` for even
$n \ge 2$. -/
theorem v2_mrZeroPairedCoeff_half {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    v2 (mrZeroPairedCoeff n (n / 2)) =
      ((2 * (n.popcount : ℤ) - ((3 * n).popcount : ℤ) : ℤ) : WithTop ℤ) := by
  have h2j : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
  have hmul : (n + 1) * (mrZeroA n (n / 2) + mrZeroB n (n / 2)) =
      (9 * n - 3) * mrZeroA n (n / 2) := by
    rw [mul_add, mrZeroB_half_mul hn heven, ← add_mul,
      show (n + 1) + 4 * (2 * n - 1) = 9 * n - 3 by omega]
  have hv1 : v2 ((n + 1 : ℕ) : ℚ) = 0 := by
    rw [v2_natCast (by omega),
      multiplicity_two_eq_zero_of_odd (by rcases heven with ⟨m, rfl⟩; omega)]; rfl
  have hv2 : v2 ((9 * n - 3 : ℕ) : ℚ) = 0 := by
    rw [v2_natCast (by omega),
      multiplicity_two_eq_zero_of_odd (by rcases heven with ⟨m, rfl⟩; omega)]; rfl
  have hsum_eq : v2 ((mrZeroA n (n / 2) + mrZeroB n (n / 2) : ℕ) : ℚ) =
      v2 (mrZeroA n (n / 2) : ℚ) := by
    have hq := congrArg (fun k : ℕ ↦ v2 (k : ℚ)) hmul
    rwa [Nat.cast_mul, Nat.cast_mul, v2_mul, v2_mul, hv1, hv2, zero_add, zero_add] at hq
  have hAdiv : v2 ((mrZeroA n (n / 2) : ℚ) / (mrZeroLHS n : ℚ)) =
      ((2 * (n.popcount : ℤ) - ((3 * n).popcount : ℤ) : ℤ) : WithTop ℤ) := by
    rw [v2_mrZeroA_div_mrZeroLHS (by omega : 1 ≤ n / 2) (by omega : n / 2 < n)]
    have hsub1 := popcount_sub_one_eq (by omega : 1 ≤ n)
    have hsub3 := popcount_sub_one_eq (by omega : 1 ≤ 3 * n)
    rw [multiplicity_two_three_mul (by omega : 1 ≤ n)] at hsub3
    have hp6 : (6 * n).popcount = (3 * n).popcount := by
      rw [show 6 * n = 2 * (3 * n) by ring, Nat.popcount_two_mul]
    rw [show 2 * (n / 2) - 1 = n - 1 by omega, show 2 * n - 2 * (n / 2) - 1 = n - 1 by omega,
      show 2 * n + 2 * (n / 2) - 1 = 3 * n - 1 by omega,
      show 4 * n - 2 * (n / 2) - 1 = 3 * n - 1 by omega, hp6]
    congr 1; omega
  rw [mrZeroPairedCoeff_half hn heven, div_eq_mul_inv, v2_mul, hsum_eq, ← v2_mul,
    ← div_eq_mul_inv, hAdiv]

private lemma multiplicity_two_sub_eq_left_of_lt {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hlt : multiplicity 2 j < multiplicity 2 n) :
    multiplicity 2 (n - j) = multiplicity 2 j := by
  by_contra hne
  have hadd := multiplicity_two_add_eq_min (a := n - j) (b := j) (by omega) hj1 hne
  rw [show n - j + j = n by omega] at hadd; omega

private lemma multiplicity_two_lt_sub_of_eq {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (heq : multiplicity 2 n = multiplicity 2 j) :
    multiplicity 2 n < multiplicity 2 (n - j) := by
  obtain ⟨v, hv⟩ : ∃ v, multiplicity 2 n = v := ⟨_, rfl⟩
  rcases (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mpr hv.ge with ⟨q₁, hq₁⟩
  rcases (multiplicity_dvd_iff_le (by omega : j ≠ 0)).mpr (hv ▸ heq.le) with ⟨q₂, hq₂⟩
  have hodd : ∀ m q, m = 2 ^ v * q → m ≠ 0 → multiplicity 2 m = v → q % 2 = 1 := by
    intro m q hmq hm0 hmv
    by_contra h
    rcases (by omega : 2 ∣ q) with ⟨r, rfl⟩
    have hd : 2 ^ (v + 1) ∣ m := ⟨r, by rw [hmq, pow_succ']; ring⟩
    have hle := (multiplicity_dvd_iff_le hm0).mp hd
    omega
  have hq1 := hodd n q₁ hq₁ (by omega) hv
  have hq2 := hodd j q₂ hq₂ (by omega) (hv ▸ heq.symm)
  have hpow_pos : 0 < 2 ^ v := Nat.two_pow_pos v
  have hq_lt : q₂ < q₁ := by nlinarith
  have hd_sub : 2 ^ (v + 1) ∣ n - j := by
    refine ⟨(q₁ - q₂) / 2, ?_⟩
    have hdiv2 : 2 * ((q₁ - q₂) / 2) = q₁ - q₂ := by omega
    calc n - j = 2 ^ v * (q₁ - q₂) := by rw [hq₁, hq₂, ← Nat.mul_sub]
      _ = 2 ^ v * (2 * ((q₁ - q₂) / 2)) := by rw [hdiv2]
      _ = 2 ^ (v + 1) * ((q₁ - q₂) / 2) := by rw [pow_succ']; ring
  have hle := (multiplicity_dvd_iff_le (by omega : n - j ≠ 0)).mp hd_sub
  omega

private lemma multiplicity_two_mrZeroB_rel {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n) :
    multiplicity 2 (mrZeroB n j) + multiplicity 2 (n - j) =
      1 + multiplicity 2 (mrZeroA n j) + multiplicity 2 n := by
  have hmul := congrArg (multiplicity 2) (mrZeroB_mul_eq hn hjn)
  have hm1 : multiplicity 2 (2 * n - 2 * j + 1) = 0 := multiplicity_two_eq_zero_of_odd (by omega)
  have hm2 : multiplicity 2 (2 * n - 1) = 0 := multiplicity_two_eq_zero_of_odd (by omega)
  have hBne := mrZeroB_ne_zero hn hj1 hjn.le
  have hAne := mrZeroA_ne_zero hj1 hjn
  have hn1 : (n - j) * (2 * n - 2 * j + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hn2 : 2 * n * (2 * n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  rw [multiplicity_two_mul hn1 hBne, multiplicity_two_mul (by omega) (by omega), hm1, add_zero,
    multiplicity_two_mul hn2 hAne, multiplicity_two_mul (by omega) (by omega), hm2, add_zero,
    multiplicity_two_two_mul (by omega)] at hmul
  omega

private lemma v2_mrZeroB_cmp_two_mul_A {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n) :
    v2 (mrZeroB n j : ℚ) = ((multiplicity 2 (mrZeroB n j) : ℤ) : WithTop ℤ) ∧
      v2 (2 * (mrZeroA n j : ℚ)) =
        (((1 + multiplicity 2 (mrZeroA n j) : ℕ) : ℤ) : WithTop ℤ) ∧
      v2 (mrZeroB n (n - j) : ℚ) =
        ((multiplicity 2 (mrZeroB n (n - j)) : ℤ) : WithTop ℤ) := by
  refine ⟨v2_natCast (mrZeroB_ne_zero hn hj1 hjn.le), ?_,
    v2_natCast (mrZeroB_ne_zero hn (by omega) (by omega))⟩
  rw [v2_mul, v2_two, v2_natCast (mrZeroA_ne_zero hj1 hjn),
    show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add]
  congr 1

/-- Valuation of paired coefficient when $v_2(j) < v_2(n)$ ($1 \le j < n - j$). -/
theorem v2_mrZeroPairedCoeff_paired_lt {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hj_lt : j < n - j) (hv : multiplicity 2 j < multiplicity 2 n) :
    v2 (mrZeroPairedCoeff n j) = v2 (2 * (mrZeroA n j : ℚ) / (mrZeroLHS n : ℚ)) := by
  have hjn : j < n := by omega
  have hsub := multiplicity_two_sub_eq_left_of_lt hj1 hjn hv
  have hr1 := multiplicity_two_mrZeroB_rel hn hj1 hjn
  have hr2 := multiplicity_two_mrZeroB_rel hn (by omega : 1 ≤ n - j) (by omega : n - j < n)
  rw [show n - (n - j) = j by omega, mrZeroA_symm hj1 hjn] at hr2
  obtain ⟨hvB1, hv2A, hvB2⟩ := v2_mrZeroB_cmp_two_mul_A hn hj1 hjn
  have hlt1 : v2 (2 * (mrZeroA n j : ℚ)) < v2 (mrZeroB n j : ℚ) := by
    rw [hv2A, hvB1, WithTop.coe_lt_coe]; omega
  have hlt2 : v2 (2 * (mrZeroA n j : ℚ)) < v2 (mrZeroB n (n - j) : ℚ) := by
    rw [hv2A, hvB2, WithTop.coe_lt_coe]; omega
  have hsum_lt : v2 (2 * (mrZeroA n j : ℚ)) <
      v2 ((mrZeroB n j : ℚ) + (mrZeroB n (n - j) : ℚ)) :=
    lt_of_lt_of_le (lt_min hlt1 hlt2) (min_v2_le_v2_add _ _)
  rw [mrZeroPairedCoeff_paired hjn (by omega), div_eq_mul_inv, div_eq_mul_inv, v2_mul, v2_mul]
  congr 1; push_cast; rw [add_assoc, v2_add_eq_min_of_lt hsum_lt]

/-- Valuation of paired coefficient when $v_2(n) = v_2(j)$ ($1 \le j < n - j$). -/
theorem v2_mrZeroPairedCoeff_paired_eq {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hj_lt : j < n - j) (hv : multiplicity 2 n = multiplicity 2 j) :
    v2 (mrZeroPairedCoeff n j) = v2 ((mrZeroB n j : ℚ) / (mrZeroLHS n : ℚ)) := by
  have hjn : j < n := by omega
  have hsub := multiplicity_two_lt_sub_of_eq hj1 hjn hv
  have hr1 := multiplicity_two_mrZeroB_rel hn hj1 hjn
  have hr2 := multiplicity_two_mrZeroB_rel hn (by omega : 1 ≤ n - j) (by omega : n - j < n)
  rw [show n - (n - j) = j by omega, mrZeroA_symm hj1 hjn] at hr2
  obtain ⟨hvB1, hv2A, hvB2⟩ := v2_mrZeroB_cmp_two_mul_A hn hj1 hjn
  have hltA : v2 (mrZeroB n j : ℚ) < v2 (2 * (mrZeroA n j : ℚ)) := by
    rw [hvB1, hv2A, WithTop.coe_lt_coe]; omega
  have heqB : v2 (mrZeroB n (n - j) : ℚ) = v2 (2 * (mrZeroA n j : ℚ)) := by
    rw [hvB2, hv2A, WithTop.coe_inj]; omega
  have hsum_lt : v2 (mrZeroB n j : ℚ) <
      v2 (2 * (mrZeroA n j : ℚ) + (mrZeroB n (n - j) : ℚ)) :=
    lt_of_lt_of_le (lt_min hltA (heqB ▸ hltA)) (min_v2_le_v2_add _ _)
  rw [mrZeroPairedCoeff_paired hjn (by omega), div_eq_mul_inv, div_eq_mul_inv, v2_mul, v2_mul]
  congr 1; push_cast
  rw [show 2 * (mrZeroA n j : ℚ) + (mrZeroB n j : ℚ) + (mrZeroB n (n - j) : ℚ) =
      (mrZeroB n j : ℚ) + (2 * (mrZeroA n j : ℚ) + (mrZeroB n (n - j) : ℚ)) by ring,
    v2_add_eq_min_of_lt hsum_lt]

/-- Valuation of paired coefficient when $v_2(n) < v_2(j)$ ($1 \le j < n - j$). -/
theorem v2_mrZeroPairedCoeff_paired_gt {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hj_lt : j < n - j) (hv : multiplicity 2 n < multiplicity 2 j) :
    v2 (mrZeroPairedCoeff n j) = v2 ((mrZeroB n (n - j) : ℚ) / (mrZeroLHS n : ℚ)) := by
  have hjn : j < n := by omega
  have hsub := multiplicity_two_eq_of_add_lt hj1 (by omega : 1 ≤ n - j)
    (by omega : j + (n - j) = n) hv
  have hr1 := multiplicity_two_mrZeroB_rel hn hj1 hjn
  have hr2 := multiplicity_two_mrZeroB_rel hn (by omega : 1 ≤ n - j) (by omega : n - j < n)
  rw [show n - (n - j) = j by omega, mrZeroA_symm hj1 hjn] at hr2
  obtain ⟨hvB1, hv2A, hvB2⟩ := v2_mrZeroB_cmp_two_mul_A hn hj1 hjn
  have hltA : v2 (mrZeroB n (n - j) : ℚ) < v2 (2 * (mrZeroA n j : ℚ)) := by
    rw [hvB2, hv2A, WithTop.coe_lt_coe]; omega
  have heqB : v2 (mrZeroB n j : ℚ) = v2 (2 * (mrZeroA n j : ℚ)) := by
    rw [hvB1, hv2A, WithTop.coe_inj]; omega
  have hsum_lt : v2 (mrZeroB n (n - j) : ℚ) <
      v2 (2 * (mrZeroA n j : ℚ) + (mrZeroB n j : ℚ)) :=
    lt_of_lt_of_le (lt_min hltA (heqB ▸ hltA)) (min_v2_le_v2_add _ _)
  rw [mrZeroPairedCoeff_paired hjn (by omega), div_eq_mul_inv, div_eq_mul_inv, v2_mul, v2_mul]
  congr 1; push_cast
  rw [add_comm (2 * (mrZeroA n j : ℚ) + (mrZeroB n j : ℚ)) (mrZeroB n (n - j) : ℚ),
    v2_add_eq_min_of_lt hsum_lt]

/-! ### 3. Summary Analysis for Non-Power-of-Two $n$ -/

private lemma not_isPowerOfTwo_three_mul (n : ℕ) : ¬ IsPowerOfTwo (3 * n) := by
  intro h
  rcases (isPowerOfTwo_def (3 * n)).mp h with ⟨k, hk⟩
  have h3 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨n, hk.symm⟩
  omega

private lemma not_isPowerOfTwo_six_mul (n : ℕ) : ¬ IsPowerOfTwo (6 * n) := by
  rw [show 6 * n = 3 * (2 * n) by ring]; exact not_isPowerOfTwo_three_mul (2 * n)

private lemma exists_unique_pow2_interval {n : ℕ} (hn : 2 ≤ n) (hn2 : ¬ IsPowerOfTwo n) :
    let r := Nat.log 2 (4 * n)
    let P := 2 ^ r
    2 * n < P ∧ P < 4 * n ∧ P ≠ 3 * n ∧ 2 ∣ P ∧
      multiplicity 2 (6 * n) + 1 < r ∧
      ∀ X : ℕ, 2 * n < X → X < 4 * n → IsPowerOfTwo X → X = P := by
  set r := Nat.log 2 (4 * n)
  set P := 2 ^ r
  have hPle : P ≤ 4 * n := Nat.pow_log_le_self 2 (by omega)
  have hlt2P : 4 * n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) (4 * n)
  have h2n_lt : 2 * n < P := by rw [pow_succ'] at hlt2P; omega
  have hr3 : 3 ≤ r := by
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2 ^ 3 < 2 ^ (r + 1))
    omega
  have hP_even : 2 ∣ P := ⟨2 ^ (r - 1), by
    dsimp only [P]; rw [← pow_succ', show r - 1 + 1 = r by omega]⟩
  have hP_ne_4n : P ≠ 4 * n := by
    intro heq; apply hn2; rw [isPowerOfTwo_def]; refine ⟨r - 2, ?_⟩
    have hpow : 4 * 2 ^ (r - 2) = P := by
      dsimp only [P]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, mul_comm, ← pow_add,
        show r - 2 + 2 = r by omega]
    omega
  have hP_ne_3n : P ≠ 3 * n := fun heq ↦
    not_isPowerOfTwo_three_mul n (heq ▸ isPowerOfTwo_two_pow r)
  have hmult : multiplicity 2 (6 * n) + 1 < r := by
    obtain ⟨v, hv⟩ : ∃ v, multiplicity 2 n = v := ⟨_, rfl⟩
    rcases (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mpr hv.ge with ⟨q, hq⟩
    have hq_odd : q % 2 = 1 := by
      by_contra h
      rcases (by omega : 2 ∣ q) with ⟨t, rfl⟩
      have hd : 2 ^ (v + 1) ∣ n := ⟨t, by rw [hq, pow_succ']; ring⟩
      have hle := (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp hd
      omega
    have hq_ne1 : q ≠ 1 := fun h1 ↦ hn2 ((isPowerOfTwo_def n).mpr ⟨v, by rw [hq, h1, mul_one]⟩)
    have hq3 : 3 ≤ q := by omega
    have h2n_ge : 6 * 2 ^ v ≤ 2 * n := by
      calc 6 * 2 ^ v = 2 * (2 ^ v * 3) := by ring
        _ ≤ 2 * (2 ^ v * q) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hq3)
        _ = 2 * n := by rw [← hq]
    have hpow_lt : 2 ^ (v + 2) < 2 ^ r :=
      lt_trans (by rw [pow_add]; have := Nat.two_pow_pos v; omega) h2n_lt
    have hv_lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    rw [multiplicity_two_six_mul (by omega : 1 ≤ n), hv]; omega
  refine ⟨h2n_lt, lt_of_le_of_ne hPle hP_ne_4n, hP_ne_3n, hP_even, hmult, ?_⟩
  intro X hX1 hX2 hXp
  rcases (isPowerOfTwo_def X).mp hXp with ⟨s, rfl⟩
  have hs_le := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans hX2 hlt2P)
  have hr_le := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (by rw [pow_succ']; omega : 2 ^ r < 2 ^ (s + 1))
  congr 1; omega

private lemma v2_mrZeroB_div_mrZeroLHS_of_pow2 {n j' r : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j')
    (hjn : j' < n) (hP : 2 * n + 2 * j' = 2 ^ r) (hmult : multiplicity 2 (6 * n) < r) :
    v2 ((mrZeroB n j' : ℚ) / (mrZeroLHS n : ℚ)) =
      ((((6 * n).popcount : ℤ) - ((4 * n - 2 * j').popcount : ℤ) : ℤ) : WithTop ℤ) := by
  rw [v2_mrZeroB_div_mrZeroLHS hn hj1 hjn]
  have hp_pow : (2 * n + 2 * j' - 1).popcount = r := by rw [hP, Nat.popcount_two_pow_sub_one]
  have hlt_pow : 2 * (2 * j' - 1) < 2 ^ r := by
    have h4n : 2 ^ r < 4 * n := by rw [← hP]; omega
    omega
  have hsum_pop := Nat.popcount_two_pow_sub_one_sub hlt_pow
  rw [show 2 ^ r - 1 - 2 * (2 * j' - 1) = 2 * n - 2 * j' + 1 by omega,
    Nat.popcount_two_mul] at hsum_pop
  have hQpos : 1 ≤ 4 * n - 2 * j' := by omega
  have hsubQ := popcount_sub_one_eq hQpos
  have hmQ : multiplicity 2 (4 * n - 2 * j') = multiplicity 2 (6 * n) :=
    multiplicity_two_eq_of_add_lt (a := 2 * n + 2 * j') (b := 4 * n - 2 * j') (c := 6 * n)
      (by omega) hQpos (by omega) (by rw [hP, multiplicity_two_two_pow]; exact hmult)
  rw [hmQ, multiplicity_two_six_mul (by omega : 1 ≤ n)] at hsubQ
  congr 1; omega

private lemma one_le_mu_of_not_isPowerOfTwo {k : ℕ} (hk : ¬ IsPowerOfTwo k) : 1 ≤ mu k := by
  rw [mu_of_not_isPowerOfTwo hk]; exact Nat.one_le_pow _ 2 (by decide)

private lemma lt_add_of_le_of_one_le {a b c : ℕ} (h1 : 1 ≤ b) (h2 : a = c) : a < b + c := by
  omega

private lemma paired_other_ineq {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj_lt : j < n - j)
    (hAnp : ¬ IsPowerOfTwo (2 * n + 2 * j)) (hBnp : ¬ IsPowerOfTwo (4 * n - 2 * j)) :
    let A := 2 * n + 2 * j
    let B := 4 * n - 2 * j
    ((lambda (6 * n) : ℤ) + 1 : WithTop ℤ) ≤
        v2 (mrZeroPairedCoeff n j) + ((lambda A : ℤ) : WithTop ℤ) +
          ((lambda B : ℤ) : WithTop ℤ) ∨
      (v2 (mrZeroPairedCoeff n j) + ((lambda A : ℤ) : WithTop ℤ) +
          ((lambda B : ℤ) : WithTop ℤ) = ((lambda (6 * n) : ℤ) : WithTop ℤ) ∧
        mu (6 * n) < mu A + mu B) := by
  intro A B
  have hjn : j < n := by omega
  have h6np := not_isPowerOfTwo_six_mul n
  rw [lambda_of_not_isPowerOfTwo h6np, lambda_of_not_isPowerOfTwo hAnp,
    lambda_of_not_isPowerOfTwo hBnp]
  have h6p := two_le_popcount_of_not_isPowerOfTwo (by omega : 1 ≤ 6 * n) h6np
  have hAp := two_le_popcount_of_not_isPowerOfTwo (by omega : 1 ≤ A) hAnp
  have hBp := two_le_popcount_of_not_isPowerOfTwo (by omega : 1 ≤ B) hBnp
  have hsubA := popcount_sub_one_eq (by omega : 1 ≤ 2 * n + 2 * j)
  have hsubB := popcount_sub_one_eq (by omega : 1 ≤ 4 * n - 2 * j)
  have hmA : multiplicity 2 (2 * n + 2 * j) = multiplicity 2 (n + j) + 1 := by
    rw [show 2 * n + 2 * j = 2 * (n + j) by ring, multiplicity_two_two_mul (by omega)]
  have hmB : multiplicity 2 (4 * n - 2 * j) = multiplicity 2 (2 * n - j) + 1 := by
    rw [show 4 * n - 2 * j = 2 * (2 * n - j) by omega, multiplicity_two_two_mul (by omega)]
  rw [hmA] at hsubA; rw [hmB] at hsubB
  have hm6 := multiplicity_two_six_mul (by omega : 1 ≤ n)
  rcases lt_trichotomy (multiplicity 2 j) (multiplicity 2 n) with hvlt | hveq | hvgt
  · left
    rw [v2_mrZeroPairedCoeff_paired_lt hn hj1 hj_lt hvlt, div_eq_mul_inv,
      show 2 * (mrZeroA n j : ℚ) * (mrZeroLHS n : ℚ)⁻¹ =
        2 * ((mrZeroA n j : ℚ) / (mrZeroLHS n : ℚ)) by ring,
      v2_mul, v2_two, v2_mrZeroA_div_mrZeroLHS hj1 hjn,
      show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_le_coe]
    have hmnj : multiplicity 2 (n + j) = multiplicity 2 j := by
      have := multiplicity_two_add_eq_min (a := n) (b := j) (by omega) hj1 hvlt.ne'; omega
    have hm2nj : multiplicity 2 (2 * n - j) = multiplicity 2 j :=
      multiplicity_two_sub_eq_left_of_lt hj1 (by omega : j < 2 * n)
        (by rw [multiplicity_two_two_mul (by omega)]; omega)
    have hsub_j := popcount_sub_one_eq (by omega : 1 ≤ 2 * j)
    rw [Nat.popcount_two_mul, multiplicity_two_two_mul hj1] at hsub_j
    have hsub_nj := popcount_sub_one_eq (by omega : 1 ≤ 2 * n - 2 * j)
    rw [show 2 * n - 2 * j = 2 * (n - j) by omega, Nat.popcount_two_mul,
      show 2 * (n - j) - 1 = 2 * n - 2 * j - 1 by omega,
      multiplicity_two_two_mul (by omega : 1 ≤ n - j),
      multiplicity_two_sub_eq_left_of_lt hj1 hjn hvlt] at hsub_nj
    have hj_pop := Nat.popcount_pos_iff.mpr hj1
    have hnj_pop := Nat.popcount_pos_iff.mpr (by omega : 0 < n - j)
    dsimp only [A, B] at hAp hBp
    omega
  · have hm2nj : multiplicity 2 (2 * n - j) = multiplicity 2 n := by
      rw [multiplicity_two_sub_eq_left_of_lt hj1 (by omega : j < 2 * n)
        (by rw [multiplicity_two_two_mul (by omega)]; omega), hveq]
    have hcarry := popcount_add_ge_one_add_multiplicity
      (x := 2 * j - 1) (y := 2 * n - 2 * j + 1) (N := 2 * n + 2 * j) (by omega) hAnp
    rw [hmA] at hcarry
    have hmu : mu (6 * n) < mu A + mu B := by
      rw [mu_of_not_isPowerOfTwo h6np, mu_of_not_isPowerOfTwo hBnp]
      exact lt_add_of_le_of_one_le (one_le_mu_of_not_isPowerOfTwo hAnp)
        (congrArg (fun t ↦ 2 ^ (t - 1)) (by omega))
    rw [v2_mrZeroPairedCoeff_paired_eq hn hj1 hj_lt hveq.symm,
      v2_mrZeroB_div_mrZeroLHS hn hj1 hjn, ← WithTop.coe_add, ← WithTop.coe_add]
    dsimp only [A, B] at hAp hBp ⊢
    set S : ℤ := ((6 * n).popcount : ℤ) + (multiplicity 2 n : ℤ) + ((2 * j - 1).popcount : ℤ) +
      ((2 * n - 2 * j + 1).popcount : ℤ) - ((2 * n + 2 * j - 1).popcount : ℤ) -
      ((4 * n - 2 * j - 1).popcount : ℤ) + (((2 * n + 2 * j).popcount - 2 : ℕ) : ℤ) +
      (((4 * n - 2 * j).popcount - 2 : ℕ) : ℤ)
    by_cases hgt : (((6 * n).popcount - 2 : ℕ) : ℤ) + 1 ≤ S
    · left; rw [show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add,
        WithTop.coe_le_coe]; exact hgt
    · right; exact ⟨WithTop.coe_inj.mpr (by omega), hmu⟩
  · have hm_nj : multiplicity 2 (n + j) = multiplicity 2 n := by
      have := multiplicity_two_add_eq_min (a := n) (b := j) (by omega) hj1 hvgt.ne; omega
    have hcarry := popcount_add_ge_one_add_multiplicity
      (x := 2 * n - 2 * j - 1) (y := 2 * j + 1) (N := 4 * n - 2 * j) (by omega) hBnp
    rw [hmB] at hcarry
    have hmu : mu (6 * n) < mu A + mu B := by
      rw [mu_of_not_isPowerOfTwo h6np, mu_of_not_isPowerOfTwo hAnp, add_comm]
      exact lt_add_of_le_of_one_le (one_le_mu_of_not_isPowerOfTwo hBnp)
        (congrArg (fun t ↦ 2 ^ (t - 1)) (by omega))
    rw [v2_mrZeroPairedCoeff_paired_gt hn hj1 hj_lt hvgt,
      v2_mrZeroB_div_mrZeroLHS hn (by omega : 1 ≤ n - j) (by omega : n - j < n),
      show 2 * (n - j) - 1 = 2 * n - 2 * j - 1 by omega,
      show 2 * n - 2 * (n - j) + 1 = 2 * j + 1 by omega,
      show 2 * n + 2 * (n - j) - 1 = 4 * n - 2 * j - 1 by omega,
      show 4 * n - 2 * (n - j) - 1 = 2 * n + 2 * j - 1 by omega,
      ← WithTop.coe_add, ← WithTop.coe_add]
    dsimp only [A, B] at hAp hBp ⊢
    set S : ℤ := ((6 * n).popcount : ℤ) + (multiplicity 2 n : ℤ) +
      ((2 * n - 2 * j - 1).popcount : ℤ) + ((2 * j + 1).popcount : ℤ) -
      ((4 * n - 2 * j - 1).popcount : ℤ) - ((2 * n + 2 * j - 1).popcount : ℤ) +
      (((2 * n + 2 * j).popcount - 2 : ℕ) : ℤ) + (((4 * n - 2 * j).popcount - 2 : ℕ) : ℤ)
    by_cases hgt : (((6 * n).popcount - 2 : ℕ) : ℤ) + 1 ≤ S
    · left; rw [show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add,
        WithTop.coe_le_coe]; exact hgt
    · right; exact ⟨WithTop.coe_inj.mpr (by omega), hmu⟩

/-- **Weight-$6n$ recurrence valuation summary for non-power-of-two $n \ge 2$**:
there is a unique distinguished paired index $j_0 \in \{1, \dots, \lfloor n/2 \rfloor\}$ whose
factors split as $P$ (a power of $2$) and $Q$ with $v_2(Q) = v_2(6n)$, $\mu(Q) = \mu(6n)$, and
$v_2(c_{j_0}) + \lambda(Q) = \lambda(6n)$, while every other index $j \neq j_0$ in
`insert n (Finset.Icc 1 (n / 2))` gives either strictly larger valuation or equal valuation with
strictly larger $\mu(A) + \mu(B)$. -/
theorem six_mul_recurrence_analysis_not_pow2 {n : ℕ} (hn : 2 ≤ n) (hn2 : ¬ IsPowerOfTwo n) :
    ¬ IsPowerOfTwo (6 * n) ∧
      ∃ j₀ ∈ insert n (Finset.Icc 1 (n / 2)),
        j₀ < n ∧ 2 * j₀ ≠ n ∧
        (let P := by
          classical
          exact if IsPowerOfTwo (2 * n + 2 * j₀) then 2 * n + 2 * j₀ else 4 * n - 2 * j₀
         let Q := by
          classical
          exact if IsPowerOfTwo (2 * n + 2 * j₀) then 4 * n - 2 * j₀ else 2 * n + 2 * j₀
         IsPowerOfTwo P ∧ ¬ IsPowerOfTwo Q ∧
           multiplicity 2 (6 * n) < multiplicity 2 P ∧
           multiplicity 2 Q = multiplicity 2 (6 * n) ∧
           mu Q = mu (6 * n) ∧
           v2 (mrZeroPairedCoeff n j₀) + ((lambda Q : ℤ) : WithTop ℤ) =
             ((lambda (6 * n) : ℤ) : WithTop ℤ)) ∧
        ∀ j ∈ insert n (Finset.Icc 1 (n / 2)), j ≠ j₀ →
          let A := 2 * n + 2 * j
          let B := 4 * n - 2 * j
          ((lambda (6 * n) : ℤ) + 1 : WithTop ℤ) ≤
              v2 (mrZeroPairedCoeff n j) + ((lambda A : ℤ) : WithTop ℤ) +
                ((lambda B : ℤ) : WithTop ℤ) ∨
            (v2 (mrZeroPairedCoeff n j) + ((lambda A : ℤ) : WithTop ℤ) +
                ((lambda B : ℤ) : WithTop ℤ) = ((lambda (6 * n) : ℤ) : WithTop ℤ) ∧
              mu (6 * n) < mu A + mu B) := by
  have h6np := not_isPowerOfTwo_six_mul n
  refine ⟨h6np, ?_⟩
  obtain ⟨h2n_lt, hP_lt, hP_ne3, hP_even, hmult, huniq⟩ := exists_unique_pow2_interval hn hn2
  set r := Nat.log 2 (4 * n)
  set P₀ := 2 ^ r
  let j₀ := if P₀ < 3 * n then (P₀ - 2 * n) / 2 else (4 * n - P₀) / 2
  have hr1 : 1 ≤ r := by
    by_contra hr0; have hreq : r = 0 := by omega
    have h1 : P₀ = 1 := by simp [P₀, hreq]
    omega
  have hP₀_half : 2 * 2 ^ (r - 1) = P₀ := by
    dsimp only [P₀]; rw [← pow_succ', show r - 1 + 1 = r by omega]
  have hj₀_spec : 1 ≤ j₀ ∧ j₀ ≤ n / 2 ∧ j₀ < n ∧ 2 * j₀ ≠ n ∧ j₀ < n - j₀ := by
    rcases hP_even with ⟨t, ht⟩; dsimp only [j₀]; split_ifs <;> omega
  rcases hj₀_spec with ⟨hj₀_1, hj₀_le, hj₀_lt, hj₀_half, hj₀_lt_sub⟩
  have hj₀_eq : (P₀ < 3 * n ∧ 2 * n + 2 * j₀ = P₀) ∨ (3 * n ≤ P₀ ∧ 4 * n - 2 * j₀ = P₀) := by
    rcases hP_even with ⟨t, ht⟩
    by_cases hlt : P₀ < 3 * n
    · left; refine ⟨hlt, ?_⟩
      dsimp only [j₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]; omega
    · right; refine ⟨by omega, ?_⟩
      dsimp only [j₀]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]; omega
  refine ⟨j₀, Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hj₀_1, hj₀_le⟩),
    hj₀_lt, hj₀_half, ?_, ?_⟩
  · classical
    have hP₀_pow : IsPowerOfTwo P₀ := isPowerOfTwo_two_pow r
    have hQ₀_np : ¬ IsPowerOfTwo (6 * n - P₀) := fun hq ↦ by
      have := huniq (6 * n - P₀) (by omega) (by omega) hq; omega
    have hmult_lt : multiplicity 2 (6 * n) < multiplicity 2 P₀ := by
      rw [show multiplicity 2 P₀ = r from multiplicity_two_two_pow r]; omega
    have hmult_Q : multiplicity 2 (6 * n - P₀) = multiplicity 2 (6 * n) :=
      multiplicity_two_eq_of_add_lt (by omega) (by omega) (by omega) hmult_lt
    have hmu_Q : mu (6 * n - P₀) = mu (6 * n) := by
      rw [mu_of_not_isPowerOfTwo hQ₀_np, mu_of_not_isPowerOfTwo h6np, hmult_Q]
    have hm6 := multiplicity_two_six_mul (by omega : 1 ≤ n)
    have hPQ_v2 :
        ((if IsPowerOfTwo (2 * n + 2 * j₀) then 2 * n + 2 * j₀ else 4 * n - 2 * j₀) = P₀ ∧
         (if IsPowerOfTwo (2 * n + 2 * j₀) then 4 * n - 2 * j₀ else 2 * n + 2 * j₀) =
           6 * n - P₀) ∧
        v2 (mrZeroPairedCoeff n j₀) =
          ((((6 * n).popcount : ℤ) - ((6 * n - P₀).popcount : ℤ) : ℤ) : WithTop ℤ) := by
      rcases hj₀_eq with ⟨_, hA⟩ | ⟨_, hB⟩
      · have hB : 4 * n - 2 * j₀ = 6 * n - P₀ := by omega
        refine ⟨?_, ?_⟩
        · simp only [hA, hB, ite_eq_left_iff.mpr (fun h ↦ absurd hP₀_pow h), and_self]
        · have hm_eq : multiplicity 2 n = multiplicity 2 j₀ := by
            have hm_lt : multiplicity 2 n < multiplicity 2 (2 ^ (r - 1)) := by
              rw [multiplicity_two_two_pow]; omega
            rw [show j₀ = 2 ^ (r - 1) - n by omega]
            exact (multiplicity_two_sub_eq_left_of_lt (by omega : 1 ≤ n) (by omega) hm_lt).symm
          rw [v2_mrZeroPairedCoeff_paired_eq hn hj₀_1 hj₀_lt_sub hm_eq,
            v2_mrZeroB_div_mrZeroLHS_of_pow2 hn hj₀_1 hj₀_lt hA (by omega), hB]
      · have hA : 2 * n + 2 * j₀ = 6 * n - P₀ := by omega
        refine ⟨?_, ?_⟩
        · simp only [hA, hB, ite_eq_right_iff.mpr (fun h ↦ absurd h hQ₀_np), and_self]
        · have hm_gt : multiplicity 2 n < multiplicity 2 j₀ := by
            have hlt2n : multiplicity 2 (2 * n) < multiplicity 2 (2 ^ (r - 1)) := by
              rw [multiplicity_two_two_mul (by omega), multiplicity_two_two_pow]; omega
            have heq := multiplicity_two_eq_of_add_lt (a := 2 ^ (r - 1)) (b := j₀) (c := 2 * n)
              (Nat.one_le_pow _ 2 (by decide)) hj₀_1 (by omega) hlt2n
            rw [multiplicity_two_two_mul (by omega : 1 ≤ n)] at heq; omega
          rw [v2_mrZeroPairedCoeff_paired_gt hn hj₀_1 hj₀_lt_sub hm_gt,
            v2_mrZeroB_div_mrZeroLHS_of_pow2 (r := r) hn (by omega : 1 ≤ n - j₀)
              (by omega : n - j₀ < n) (by omega) (by omega),
            show 4 * n - 2 * (n - j₀) = 6 * n - P₀ by omega]
    rw [hPQ_v2.1.1, hPQ_v2.1.2]
    have h6p := two_le_popcount_of_not_isPowerOfTwo (by omega : 1 ≤ 6 * n) h6np
    have hQp := two_le_popcount_of_not_isPowerOfTwo (by omega : 1 ≤ 6 * n - P₀) hQ₀_np
    refine ⟨hP₀_pow, hQ₀_np, hmult_lt, hmult_Q, hmu_Q, ?_⟩
    rw [hPQ_v2.2, lambda_of_not_isPowerOfTwo hQ₀_np, lambda_of_not_isPowerOfTwo h6np,
      ← WithTop.coe_add, WithTop.coe_inj]; omega
  · intro j hj hne_j₀ A B
    have h6p := two_le_popcount_of_not_isPowerOfTwo (by omega : 1 ≤ 6 * n) h6np
    rcases Finset.mem_insert.mp hj with hjn | hj_icc
    · rw [hjn] at hne_j₀ ⊢
      have hAnp : ¬ IsPowerOfTwo (4 * n) := by
        rwa [show 4 * n = 2 * (2 * n) by ring, isPowerOfTwo_two_mul_iff,
          isPowerOfTwo_two_mul_iff]
      have hBnp : ¬ IsPowerOfTwo (2 * n) := by rwa [isPowerOfTwo_two_mul_iff]
      have hnp := two_le_popcount_of_not_isPowerOfTwo (by omega : 1 ≤ n) hn2
      have hval : v2 (mrZeroPairedCoeff n n) + ((lambda (4 * n) : ℤ) : WithTop ℤ) +
          ((lambda (2 * n) : ℤ) : WithTop ℤ) =
          ((((6 * n).popcount : ℤ) + (n.popcount : ℤ) - 4 : ℤ) : WithTop ℤ) := by
        rw [v2_mrZeroPairedCoeff_self hn, lambda_of_not_isPowerOfTwo hAnp,
          lambda_of_not_isPowerOfTwo hBnp,
          show (4 * n).popcount = n.popcount by
            rw [show 4 * n = 2 * (2 * n) by ring, Nat.popcount_two_mul, Nat.popcount_two_mul],
          Nat.popcount_two_mul, ← WithTop.coe_add, ← WithTop.coe_add]
        congr 1; omega
      rw [show A = 4 * n by dsimp only [A]; omega, show B = 2 * n by dsimp only [B]; omega,
        hval, lambda_of_not_isPowerOfTwo h6np]
      by_cases hn3 : 3 ≤ n.popcount
      · left; rw [show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add,
          WithTop.coe_le_coe]; omega
      · right; refine ⟨WithTop.coe_inj.mpr (by omega), ?_⟩
        rw [mu_of_not_isPowerOfTwo h6np, mu_of_not_isPowerOfTwo hBnp]
        exact lt_add_of_le_of_one_le (one_le_mu_of_not_isPowerOfTwo hAnp)
          (congrArg (fun t ↦ 2 ^ (t - 1))
            (by rw [multiplicity_two_two_mul (by omega : 1 ≤ n),
              multiplicity_two_six_mul (by omega : 1 ≤ n)]))
    · have hj1 := (Finset.mem_Icc.mp hj_icc).1
      have hjle := (Finset.mem_Icc.mp hj_icc).2
      by_cases hhalf : 2 * j = n
      · have heven : Even n := ⟨j, by omega⟩
        have hj_eq : j = n / 2 := by omega
        subst hj_eq
        have h3np := not_isPowerOfTwo_three_mul n
        have h3p := two_le_popcount_of_not_isPowerOfTwo (by omega : 1 ≤ 3 * n) h3np
        have hp6 : (6 * n).popcount = (3 * n).popcount := by
          rw [show 6 * n = 2 * (3 * n) by ring, Nat.popcount_two_mul]
        have hnp := two_le_popcount_of_not_isPowerOfTwo (by omega : 1 ≤ n) hn2
        left
        rw [show A = 3 * n by dsimp only [A]; omega, show B = 3 * n by dsimp only [B]; omega,
          v2_mrZeroPairedCoeff_half hn heven, lambda_of_not_isPowerOfTwo h3np,
          lambda_of_not_isPowerOfTwo h6np, hp6,
          show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl,
          ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
        omega
      · have hj_lt : j < n - j := by omega
        have hAnp : ¬ IsPowerOfTwo A := fun hAp ↦ by
          have := huniq A (by dsimp only [A]; omega) (by dsimp only [A]; omega) hAp
          rcases hj₀_eq with ⟨_, _⟩ | ⟨_, _⟩ <;> exact hne_j₀ (by omega)
        have hBnp : ¬ IsPowerOfTwo B := fun hBp ↦ by
          have := huniq B (by dsimp only [B]; omega) (by dsimp only [B]; omega) hBp
          rcases hj₀_eq with ⟨_, _⟩ | ⟨_, _⟩ <;> exact hne_j₀ (by omega)
        exact paired_other_ineq hn hj1 hj_lt hAnp hBnp

/-! ### 4. Summary Analysis for Dyadic $n = 2^m$ -/

/-- For $m \ge 1$, $\lambda(3 \cdot 2^m) = 0$ and $\mu(3 \cdot 2^m) = 2^{m - 1}$. -/
theorem lambda_and_mu_three_mul_two_pow {m : ℕ} (hm : 1 ≤ m) :
    lambda (3 * 2 ^ m) = 0 ∧ mu (3 * 2 ^ m) = 2 ^ m / 2 := by
  have hnp := not_isPowerOfTwo_three_mul (2 ^ m)
  have hpop : (3 * 2 ^ m).popcount = 2 := by
    rw [mul_comm, Nat.popcount_two_pow_mul,
      show (3 : ℕ) = 2 * 1 + 1 by norm_num, Nat.popcount_two_mul_add_one, Nat.popcount_one]
  have hmult : multiplicity 2 (3 * 2 ^ m) = m := by
    rw [multiplicity_two_three_mul (Nat.one_le_pow m 2 (by decide)), multiplicity_two_two_pow]
  have hdiv : 2 ^ m / 2 = 2 ^ (m - 1) := by
    have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
    omega
  rw [lambda_of_not_isPowerOfTwo hnp, mu_of_not_isPowerOfTwo hnp, hpop, hmult, hdiv]
  exact ⟨rfl, rfl⟩

/-- **Weight-$6n$ recurrence valuation summary for dyadic $n = 2^m$ ($m \ge 1$)**:
$\lambda(6n) = 0$, $\mu(6n) = n$, the middle term $j = n / 2$ has $v_2(c_{n/2}) = 0$, the
boundary term $j = n$ has $v_2(c_n) = 1$ with both $4n$ and $2n$ powers of $2$, and every
remaining paired term has $v_2(c_j) = 1$ and $\lambda(2n + 2j) + \lambda(4n - 2j) \ge 1$. -/
theorem six_mul_recurrence_analysis_pow2 {m : ℕ} (hm : 1 ≤ m) :
    let n := 2 ^ m
    lambda (6 * n) = 0 ∧ mu (6 * n) = n ∧ lambda (3 * n) = 0 ∧ mu (3 * n) = n / 2 ∧
      (n / 2 ∈ insert n (Finset.Icc 1 (n / 2)) ∧
        2 * (n / 2) = n ∧ 2 * n + 2 * (n / 2) = 3 * n ∧ 4 * n - 2 * (n / 2) = 3 * n ∧
        v2 (mrZeroPairedCoeff n (n / 2)) = 0) ∧
      (n ∈ insert n (Finset.Icc 1 (n / 2)) ∧
        2 * n + 2 * n = 4 * n ∧ 4 * n - 2 * n = 2 * n ∧
        IsPowerOfTwo (4 * n) ∧ IsPowerOfTwo (2 * n) ∧
        v2 (mrZeroPairedCoeff n n) = 1) ∧
      (∀ j ∈ insert n (Finset.Icc 1 (n / 2)), j ≠ n → j ≠ n / 2 →
        let A := 2 * n + 2 * j
        let B := 4 * n - 2 * j
        v2 (mrZeroPairedCoeff n j) = 1 ∧ 1 ≤ lambda A + lambda B ∧
          (2 : WithTop ℤ) ≤
            v2 (mrZeroPairedCoeff n j) + ((lambda A : ℤ) : WithTop ℤ) +
              ((lambda B : ℤ) : WithTop ℤ)) := by
  intro n
  have hn2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have heven : Even n := ⟨2 ^ (m - 1), by
    dsimp only [n]; rw [← two_mul, ← pow_succ', show m - 1 + 1 = m by omega]⟩
  have h2half : 2 * (n / 2) = n := by rcases heven with ⟨k, hk⟩; omega
  have hnp6 := not_isPowerOfTwo_six_mul n
  have hp_n : n.popcount = 1 := Nat.popcount_two_pow m
  have hp_3n : (3 * n).popcount = 2 := by
    rw [show 3 * n = 2 ^ m * 3 by dsimp only [n]; ring, Nat.popcount_two_pow_mul,
      show (3 : ℕ) = 2 * 1 + 1 by norm_num, Nat.popcount_two_mul_add_one, Nat.popcount_one]
  have hp_6n : (6 * n).popcount = 2 := by
    rw [show 6 * n = 2 * (3 * n) by ring, Nat.popcount_two_mul, hp_3n]
  have hm_6n : multiplicity 2 (6 * n) = m + 1 := by
    rw [multiplicity_two_six_mul (by omega : 1 ≤ n), multiplicity_two_two_pow]
  have hlam6 : lambda (6 * n) = 0 := by rw [lambda_of_not_isPowerOfTwo hnp6, hp_6n]
  have hmu6 : mu (6 * n) = n := by rw [mu_of_not_isPowerOfTwo hnp6, hm_6n]; rfl
  obtain ⟨hlam3, hmu3⟩ := lambda_and_mu_three_mul_two_pow hm
  have hv2_mid : v2 (mrZeroPairedCoeff n (n / 2)) = 0 := by
    rw [v2_mrZeroPairedCoeff_half hn2 heven, hp_n, hp_3n]; norm_num
  have hpow4 : IsPowerOfTwo (4 * n) := by
    rw [show 4 * n = 2 ^ (m + 2) by dsimp only [n]; rw [pow_add]; ring]
    exact isPowerOfTwo_two_pow (m + 2)
  have hpow2 : IsPowerOfTwo (2 * n) := by
    rw [show 2 * n = 2 ^ (m + 1) by dsimp only [n]; rw [pow_succ']]
    exact isPowerOfTwo_two_pow (m + 1)
  have hv2_bnd : v2 (mrZeroPairedCoeff n n) = 1 := by
    rw [v2_mrZeroPairedCoeff_self hn2, hp_6n, hp_n]; norm_num
  refine ⟨hlam6, hmu6, hlam3, hmu3,
    ⟨Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
      h2half, by omega, by omega, hv2_mid⟩,
    ⟨Finset.mem_insert_self _ _, by omega, by omega, hpow4, hpow2, hv2_bnd⟩, ?_⟩
  intro j hj hj_ne hj_half A B
  have hj_icc := (Finset.mem_insert.mp hj).resolve_left hj_ne
  have hj1 := (Finset.mem_Icc.mp hj_icc).1
  have hj_le := (Finset.mem_Icc.mp hj_icc).2
  have hj_lt : j < n - j := by omega
  have hjn : j < n := by omega
  have hmult_lt : multiplicity 2 j < multiplicity 2 n := by
    have hpow_le :=
      Nat.le_of_dvd hj1 ((multiplicity_dvd_iff_le (p := 2) (by omega : j ≠ 0)).mpr le_rfl)
    have hlt_m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hpow_le hjn)
    rwa [show multiplicity 2 n = m from multiplicity_two_two_pow m]
  have hv2_j : v2 (mrZeroPairedCoeff n j) = 1 := by
    rw [v2_mrZeroPairedCoeff_paired_lt hn2 hj1 hj_lt hmult_lt, div_eq_mul_inv,
      show 2 * (mrZeroA n j : ℚ) * (mrZeroLHS n : ℚ)⁻¹ =
        2 * ((mrZeroA n j : ℚ) / (mrZeroLHS n : ℚ)) by ring,
      v2_mul, v2_two, v2_mrZeroA_div_mrZeroLHS hj1 hjn, hp_6n]
    have hpA : (2 * n + 2 * j - 1).popcount = 1 + (2 * j - 1).popcount := by
      rw [show 2 * n + 2 * j - 1 = 2 ^ (m + 1) * 1 + (2 * j - 1) by
            dsimp only [n]; rw [pow_succ']; omega,
        popcount_two_pow_mul_add (m + 1) 1 (2 * j - 1)
          (by dsimp only [n] at *; rw [pow_succ']; omega),
        Nat.popcount_one]
    have hpB : (4 * n - 2 * j - 1).popcount = 1 + (2 * n - 2 * j - 1).popcount := by
      rw [show 4 * n - 2 * j - 1 = 2 ^ (m + 1) * 1 + (2 * n - 2 * j - 1) by
            dsimp only [n]; rw [pow_succ']; omega,
        popcount_two_pow_mul_add (m + 1) 1 (2 * n - 2 * j - 1)
          (by dsimp only [n] at *; rw [pow_succ']; omega),
        Nat.popcount_one]
    rw [hpA, hpB, show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add]
    have h1 : (1 : ℤ) + (((2 : ℕ) : ℤ) + ((2 * j - 1).popcount : ℤ) +
        ((2 * n - 2 * j - 1).popcount : ℤ) - ((1 + (2 * j - 1).popcount : ℕ) : ℤ) -
        ((1 + (2 * n - 2 * j - 1).popcount : ℕ) : ℤ)) = 1 := by
      push_cast; ring
    rw [h1]
  have hp_A : A.popcount = 1 + j.popcount := by
    rw [show A = 2 ^ (m + 1) * 1 + 2 * j by dsimp only [A, n]; rw [pow_succ']; omega,
      popcount_two_pow_mul_add (m + 1) 1 (2 * j) (by dsimp only [n] at *; rw [pow_succ']; omega),
      Nat.popcount_one, Nat.popcount_two_mul]
  have hp_B : B.popcount = 1 + (n - j).popcount := by
    rw [show B = 2 ^ (m + 1) * 1 + (2 * n - 2 * j) by dsimp only [B, n]; rw [pow_succ']; omega,
      popcount_two_pow_mul_add (m + 1) 1 (2 * n - 2 * j)
        (by dsimp only [n] at *; rw [pow_succ']; omega),
      Nat.popcount_one, show 2 * n - 2 * j = 2 * (n - j) by omega, Nat.popcount_two_mul]
  have hj_pop := Nat.popcount_pos_iff.mpr hj1
  have hnj_pop := Nat.popcount_pos_iff.mpr (by omega : 0 < n - j)
  have hAnp : ¬ IsPowerOfTwo A := fun hAp ↦ by have := hAp.popcount_eq_one; omega
  have hBnp : ¬ IsPowerOfTwo B := fun hBp ↦ by have := hBp.popcount_eq_one; omega
  have hlam_sum : 1 ≤ lambda A + lambda B := by
    rw [lambda_of_not_isPowerOfTwo hAnp, lambda_of_not_isPowerOfTwo hBnp, hp_A, hp_B]
    by_contra h0
    obtain ⟨a, ha⟩ := (isPowerOfTwo_def j).mp (popcount_eq_one_iff_isPowerOfTwo.mp (by omega))
    obtain ⟨b, hb⟩ := (isPowerOfTwo_def (n - j)).mp
      (popcount_eq_one_iff_isPowerOfTwo.mp (by omega))
    have hab : a < b :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (calc 2 ^ a = j := ha.symm
          _ < n - j := hj_lt
          _ = 2 ^ b := hb)
    have hsum : 2 ^ m = 2 ^ a * (1 + 2 ^ (b - a)) := by
      calc 2 ^ m = n := rfl
        _ = j + (n - j) := by omega
        _ = 2 ^ a + 2 ^ b := by rw [hb, ha]
        _ = 2 ^ a * (1 + 2 ^ (b - a)) := by
            rw [mul_add, mul_one, ← pow_add, show a + (b - a) = b by omega]
    have hmult_sum := multiplicity_two_mul (a := 2 ^ a) (b := 1 + 2 ^ (b - a))
      (Nat.two_pow_pos a).ne' (Nat.add_pos_left one_pos _).ne'
    have hodd : (1 + 2 ^ (b - a)) % 2 = 1 := by
      have hp2 : 2 ∣ 2 ^ (b - a) := ⟨2 ^ (b - a - 1), by
        rw [← pow_succ', show b - a - 1 + 1 = b - a by omega]⟩
      omega
    rw [← hsum, multiplicity_two_two_pow, multiplicity_two_two_pow,
      multiplicity_two_eq_zero_of_odd hodd, add_zero] at hmult_sum
    have h3 : 3 ≤ 1 + 2 ^ (b - a) := by
      have : 2 ≤ 2 ^ (b - a) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpow_gt : 2 ^ a < 2 ^ a * (1 + 2 ^ (b - a)) := by nlinarith [Nat.two_pow_pos a]
    rw [← hsum, hmult_sum] at hpow_gt
    exact lt_irrefl _ hpow_gt
  refine ⟨hv2_j, hlam_sum, ?_⟩
  rw [hv2_j, show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl,
    ← WithTop.coe_add, ← WithTop.coe_add, show (2 : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) from rfl,
    WithTop.coe_le_coe]
  omega

end Papers.arxiv_2605_09738

end
