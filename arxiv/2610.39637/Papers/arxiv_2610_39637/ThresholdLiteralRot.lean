module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination

/-!
# Literal Threshold Counterexample and Dyadic Rotation Blocks

This module formalizes Subsections 6.1 and 6.2 (`sections/integers_A.tex`, lines 1–185) of
Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), studying unrestricted sumsets `B + B` at the lower natural density
threshold `3 / 4`:

* **Literal reading (`thm_u32a_a`)**: constructs `S = ⋃_{n ≥ 1} [4^n, 2 · 4^n - 2n)` and
  `A = (2ℕ - 1) ∪ (S ∩ 2ℕ) ⊆ posNatSet`, proves the exact prefix excess identity
  `|A ∩ [1, N_n]| - (3 / 4) N_n = 4^n / 6 - n^2 / 2 + 1 / 12` at `N_n = 2 · 4^n - 2n - 1`, and
  deduces that `|A ∩ [1, N]| > (3 / 4) N + C log N` infinitely often for every `C > 0` while
  `B + B ⊈ A` for every infinite `B ⊆ posNatSet`.
* **Parity reduction and rotation blocks (`lem_parity`, `prop_rot`, `lem_excess`)**: reduces
  avoidance in `(2ℕ - 1) ∪ 2E` to `D + D + {t} ⊈ E` (`t ∈ {0, 1}`), constructs the dyadic Bohr
  rotation-block sets `R`, `G`, and `E = R \ G`, proves `D + D + {t} ⊈ E` whenever `w_i → ∞`, and
  establishes the twisted discrepancy counting lower bound for `|E ∩ [1, M)|`.

## Main declarations

* `Papers.arxiv_2610_39637.literalBlockSet`, `Papers.arxiv_2610_39637.literalThresholdSet`,
  `Papers.arxiv_2610_39637.literalCutoff`: sets `S`, `A`, and cutoffs `N_n` for the literal
  counterexample.
* `Papers.arxiv_2610_39637.literalThresholdSet_count_exact`,
  `Papers.arxiv_2610_39637.thm_u32a_a`: exact prefix count and resolution of the literal reading
  of Question §3.2(a) under standard Lean axioms.
* `Papers.arxiv_2610_39637.parityThresholdSet`, `Papers.arxiv_2610_39637.lem_parity`: parity
  reduction and prefix cardinality identity for `(2ℕ - 1) ∪ 2E`.
* `Papers.arxiv_2610_39637.sawtoothHalf`, `Papers.arxiv_2610_39637.dyadicSign`,
  `Papers.arxiv_2610_39637.twistedSum`, `Papers.arxiv_2610_39637.twistedDiscrepancy`: sawtooth
  oscillation `ρ`, dyadic sign `ε(n) = (-1)^{⌊log₂ n⌋}`, and twisted discrepancy `S_{α, β}(M)`.
* `Papers.arxiv_2610_39637.rotHalfCircle`, `Papers.arxiv_2610_39637.rotBohrSet`,
  `Papers.arxiv_2610_39637.rotGapSet`, `Papers.arxiv_2610_39637.rotBlockSet`: rotation-block
  sets `J_0, J_1`, `R`, `G`, and `E = R \ G`.
* `Papers.arxiv_2610_39637.prop_rot`, `Papers.arxiv_2610_39637.lem_excess`,
  `Papers.arxiv_2610_39637.lem_excess_le_Icc`: sumset avoidance when `w_i → ∞` and excess lower
  bound for `|E ∩ [1, M)|`.

## Source correspondence

* `sections/integers_A.tex`:
  * Question `\label{IA:q:u32a}` and `\label{IA:it:u32a-io}` (lines 20–34, 66–94):
    `literalBlockSet`, `literalThresholdSet`, `literalThresholdSet_count_exact`, `thm_u32a_a`,
    `not_question_3_2a_literal`.
  * Lemma `\label{IA:lem:parity}` (lines 100–111): `parityThresholdSet`, `lem_parity`.
  * Equation `\label{IA:eq:lambda}` and Definition `\label{IA:def:rot}` (lines 113–127):
    `natLog_two_mul_add`, `rotHalfCircle`, `rotBohrSet`, `rotGapSet`, `rotBlockSet`.
  * Proposition `\label{IA:prop:rot}` (lines 134–163): `prop_rot`.
  * Lemma `\label{IA:lem:excess}` (lines 165–180): `lem_excess`, `lem_excess_le_Icc`.

## Formalization Notes

None.
-/

public section

open Finset Filter Real Set
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Subsection 6.1: Literal Counterexample and Exact Prefix Count -/

/-- Union of dyadic-power intervals `S = ⋃_{n ≥ 1} [4^n, 2 · 4^n - 2n) ∩ ℕ`. -/
def literalBlockSet : Set ℕ :=
  {k : ℕ | ∃ n : ℕ, 1 ≤ n ∧ 4 ^ n ≤ k ∧ k < 2 * 4 ^ n - 2 * n}

lemma literalBlockSet_def :
    literalBlockSet = {k : ℕ | ∃ n : ℕ, 1 ≤ n ∧ 4 ^ n ≤ k ∧ k < 2 * 4 ^ n - 2 * n} := by
  rfl

@[simp, grind =]
lemma mem_literalBlockSet_iff {k : ℕ} :
    k ∈ literalBlockSet ↔ ∃ n : ℕ, 1 ≤ n ∧ 4 ^ n ≤ k ∧ k < 2 * 4 ^ n - 2 * n := by
  rfl

/-- Set `A = (2ℕ - 1) ∪ (S ∩ 2ℕ)` consisting of all odd natural numbers together with all even
elements of `literalBlockSet`. -/
def literalThresholdSet : Set ℕ :=
  {k : ℕ | Odd k} ∪ {k : ℕ | k ∈ literalBlockSet ∧ Even k}

lemma literalThresholdSet_def :
    literalThresholdSet = {k : ℕ | Odd k} ∪ {k : ℕ | k ∈ literalBlockSet ∧ Even k} := by
  rfl

@[simp, grind =]
lemma mem_literalThresholdSet_iff {k : ℕ} :
    k ∈ literalThresholdSet ↔ Odd k ∨ k ∈ literalBlockSet ∧ Even k := by
  rfl

/-- Right-endpoint evaluation cutoffs `N_n = 2 · 4^n - 2n - 1` at which the prefix excess of
`literalThresholdSet` above `(3 / 4) N_n` is computed explicitly. -/
def literalCutoff (n : ℕ) : ℕ :=
  2 * 4 ^ n - 2 * n - 1

lemma literalCutoff_def (n : ℕ) : literalCutoff n = 2 * 4 ^ n - 2 * n - 1 := by
  rfl

private lemma two_mul_add_one_le_four_pow (m : ℕ) : 2 * m + 1 ≤ 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    omega

private lemma four_le_of_mem_literalBlockSet {k : ℕ} (hk : k ∈ literalBlockSet) : 4 ≤ k := by
  obtain ⟨n, hn, h1, -⟩ := hk
  have hpow : 4 ^ 1 ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-- Every element of `literalBlockSet` is at least `4`, hence positive. -/
theorem literalBlockSet_subset_posNatSet : literalBlockSet ⊆ posNatSet := by
  intro k hk
  rw [mem_posNatSet_iff]
  have h4 := four_le_of_mem_literalBlockSet hk
  omega

/-- `literalThresholdSet` is contained in `posNatSet`. -/
theorem literalThresholdSet_subset_posNatSet : literalThresholdSet ⊆ posNatSet := by
  rintro k (hodd | ⟨hkS, -⟩)
  · obtain ⟨r, rfl⟩ := hodd
    rw [mem_posNatSet_iff]
    omega
  · exact literalBlockSet_subset_posNatSet hkS

private lemma mem_literalBlockSet_iff_of_lt_pow {k n : ℕ} (hk : k < 4 ^ (n + 1)) :
    k ∈ literalBlockSet ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ 4 ^ m ≤ k ∧ k < 2 * 4 ^ m - 2 * m := by
  constructor
  · rintro ⟨m, hm1, hm2, hm3⟩
    refine ⟨m, hm1, ?_, hm2, hm3⟩
    by_contra hgt
    have hpow : 4 ^ (n + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rintro ⟨m, hm1, -, hm2, hm3⟩
    exact ⟨m, hm1, hm2, hm3⟩

private lemma not_mem_literalBlockSet_gap {k m : ℕ} (h1 : 2 * 4 ^ m ≤ k)
    (h2 : k < 4 ^ (m + 1)) : k ∉ literalBlockSet := by
  rintro ⟨j, -, hj1, hj2⟩
  rcases le_or_gt j m with hjm | hjm
  · have hpow : 4 ^ j ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hjm
    omega
  · have hpow : 4 ^ (m + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hjm
    omega

/-- `literalBlockSet` contains no unrestricted sumset `D + D` with `D ⊆ ℕ` infinite. -/
theorem literalBlockSet_not_sumset {D : Set ℕ} (hD : D.Infinite) :
    ¬ (D + D ⊆ literalBlockSet) := by
  intro hsub
  obtain ⟨d', hd'⟩ := hD.nonempty
  obtain ⟨d, hd, hdbig⟩ := hD.exists_gt (4 ^ d')
  have h2d : 2 * d ∈ D + D := by
    rw [two_mul]
    exact Set.add_mem_add hd hd
  obtain ⟨m, hm1, hm2, hm3⟩ := hsub h2d
  have hdm : d' < m := by
    by_contra hle
    have hpow : 4 ^ m ≤ 4 ^ d' := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j + 1 := ⟨m - 1, by omega⟩
  have hp : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [pow_succ]; ring
  exact not_mem_literalBlockSet_gap (k := d + d') (m := j) (by omega) (by omega)
    (hsub (Set.add_mem_add hd hd'))

/-- `literalThresholdSet` contains no unrestricted sumset `B + B` with `B ⊆ ℕ` infinite. -/
theorem literalThresholdSet_not_sumset {B : Set ℕ} (hB : B.Infinite) :
    ¬ (B + B ⊆ literalThresholdSet) := by
  intro hsub
  have hsplit : B = {b ∈ B | Even b} ∪ {b ∈ B | Odd b} := by
    ext b
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases Nat.even_or_odd b with he | ho
    · exact ⟨fun hb ↦ Or.inl ⟨hb, he⟩, fun h ↦ h.elim And.left And.left⟩
    · exact ⟨fun hb ↦ Or.inr ⟨hb, ho⟩, fun h ↦ h.elim And.left And.left⟩
  have key : ∀ B' : Set ℕ, B' ⊆ B → B'.Infinite →
      (∀ b ∈ B', ∀ b' ∈ B', Even (b + b')) → False := by
    intro B' hB'B hB' hpar
    refine literalBlockSet_not_sumset hB' ?_
    rintro x ⟨b, hb, b', hb', rfl⟩
    rcases hsub (Set.add_mem_add (hB'B hb) (hB'B hb')) with hodd | ⟨hkS, -⟩
    · exact absurd (hpar b hb b' hb') (Nat.not_even_iff_odd.mpr hodd)
    · exact hkS
  rw [hsplit, Set.infinite_union] at hB
  rcases hB with hev | hod
  · exact key {b ∈ B | Even b} (fun _ hb ↦ hb.1) hev fun _ hb _ hb' ↦ hb.2.add hb'.2
  · exact key {b ∈ B | Odd b} (fun _ hb ↦ hb.1) hod fun _ hb _ hb' ↦ hb.2.add_odd hb'.2

private def oddIndNat (k : ℕ) : ℕ := if Odd k then 1 else 0

private def evenIndNat (k : ℕ) : ℕ := if Even k then 1 else 0

private noncomputable def evenBlockIndNat (k : ℕ) : ℕ := by
  classical
  exact if k ∈ literalBlockSet ∧ Even k then 1 else 0

private lemma sum_oddIndNat (L : ℕ) : ∑ k ∈ range (2 * L), oddIndNat k = L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have h1 : ¬ Odd (2 * L) := Nat.not_odd_iff_even.mpr (even_two_mul L)
    have h2 : Odd (2 * L + 1) := odd_two_mul_add_one L
    simp [oddIndNat, h1, h2]

private lemma sum_evenIndNat_Ico (a L : ℕ) (ha : Even a) :
    ∑ k ∈ Ico a (a + 2 * L), evenIndNat k = L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show a + 2 * (L + 1) = a + 2 * L + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih]
    have h1 : Even (a + 2 * L) := ha.add (even_two_mul L)
    have h2 : ¬ Even (a + 2 * L + 1) := Nat.not_even_iff_odd.mpr h1.add_one
    simp [evenIndNat, h1, h2]

private def literalBlockEnd (n : ℕ) : ℕ := 2 * 4 ^ n - 2 * n

private lemma literalBlockEnd_mono : Monotone literalBlockEnd := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h4 := two_mul_add_one_le_four_pow k
  have hp : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
  change 2 * 4 ^ k - 2 * k ≤ 2 * 4 ^ (k + 1) - 2 * (k + 1)
  omega

private lemma sum_evenBlockIndNat (n : ℕ) :
    6 * ∑ k ∈ range (literalBlockEnd n), evenBlockIndNat k + 3 * n * (n + 1) + 4 =
      4 ^ (n + 1) := by
  classical
  induction n with
  | zero =>
    have h0 : ∑ k ∈ range (literalBlockEnd 0), evenBlockIndNat k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [literalBlockEnd, pow_zero, mul_one, mul_zero, Nat.sub_zero,
        Finset.mem_range] at hk
      have hkS : k ∉ literalBlockSet := fun h ↦ by
        have := four_le_of_mem_literalBlockSet h
        omega
      simp [evenBlockIndNat, hkS]
    rw [h0]
    norm_num
  | succ n ih =>
    have h4 := two_mul_add_one_le_four_pow n
    have h4' := two_mul_add_one_le_four_pow (n + 1)
    have hp : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
    have he : literalBlockEnd n ≤ 4 ^ (n + 1) := by change 2 * 4 ^ n - 2 * n ≤ _; omega
    have he' : 4 ^ (n + 1) ≤ literalBlockEnd (n + 1) := by change _ ≤ 2 * 4 ^ (n + 1) - _; omega
    rw [← sum_range_add_sum_Ico _ (he.trans he'), ← sum_Ico_consecutive _ he he']
    have hgap : ∑ k ∈ Ico (literalBlockEnd n) (4 ^ (n + 1)), evenBlockIndNat k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hkS : k ∉ literalBlockSet := by
        rw [mem_literalBlockSet_iff_of_lt_pow hk.2]
        rintro ⟨m, -, hmn, hm1, hm2⟩
        have hmono : literalBlockEnd m ≤ literalBlockEnd n := literalBlockEnd_mono hmn
        change 2 * 4 ^ m - 2 * m ≤ 2 * 4 ^ n - 2 * n at hmono
        change 2 * 4 ^ n - 2 * n ≤ k ∧ _ at hk
        omega
      simp [evenBlockIndNat, hkS]
    have hblock :
        ∑ k ∈ Ico (4 ^ (n + 1)) (literalBlockEnd (n + 1)), evenBlockIndNat k =
          2 * 4 ^ n - (n + 1) := by
      have hlen : literalBlockEnd (n + 1) = 4 ^ (n + 1) + 2 * (2 * 4 ^ n - (n + 1)) := by
        dsimp only [literalBlockEnd]
        omega
      have hE : ∑ k ∈ Ico (4 ^ (n + 1)) (literalBlockEnd (n + 1)), evenBlockIndNat k =
          ∑ k ∈ Ico (4 ^ (n + 1)) (4 ^ (n + 1) + 2 * (2 * 4 ^ n - (n + 1))), evenIndNat k := by
        rw [hlen]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hkS : k ∈ literalBlockSet := ⟨n + 1, by omega, hk.1, by omega⟩
        simp [evenBlockIndNat, evenIndNat, hkS]
      rw [hE, sum_evenIndNat_Ico _ _ (by rw [hp]; exact ⟨2 * 4 ^ n, by ring⟩)]
    rw [hgap, hblock]
    have hle : n + 1 ≤ 2 * 4 ^ n := by omega
    zify [hle] at ih ⊢
    linear_combination ih

private lemma prefixCardIcc_literalThresholdSet_eq_sum (N : ℕ) :
    Dynamics.prefixCardIcc literalThresholdSet N =
      ∑ k ∈ range (N + 1), (oddIndNat k + evenBlockIndNat k) := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter]
  have hfilt : (Finset.Icc 1 N).filter (· ∈ literalThresholdSet) =
      (range (N + 1)).filter (· ∈ literalThresholdSet) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hkN⟩, hkA⟩
      exact ⟨by omega, hkA⟩
    · rintro ⟨hkN, hkA⟩
      have hk1 : 1 ≤ k := mem_posNatSet_iff.mp (literalThresholdSet_subset_posNatSet hkA)
      exact ⟨⟨hk1, by omega⟩, hkA⟩
  rw [hfilt, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with he | ho
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    by_cases hS : k ∈ literalBlockSet
    · have hkA : k ∈ literalThresholdSet := Or.inr ⟨hS, he⟩
      simp [oddIndNat, evenBlockIndNat, he, hno, hS, hkA]
    · have hkA : k ∉ literalThresholdSet := by
        rintro (h1 | h2)
        · exact hno h1
        · exact hS h2.1
      simp [oddIndNat, evenBlockIndNat, hno, hS, hkA]
  · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
    have hkA : k ∈ literalThresholdSet := Or.inl ho
    simp [oddIndNat, evenBlockIndNat, ho, hne, hkA]

/-- Real cast identity for `literalCutoff n = 2 · 4^n - 2n - 1`. -/
theorem literalCutoff_cast_real (n : ℕ) :
    (literalCutoff n : ℝ) = 2 * (4 : ℝ) ^ n - 2 * (n : ℝ) - 1 := by
  have h4 := two_mul_add_one_le_four_pow n
  rw [literalCutoff_def, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Exact prefix-excess identity at `N_n = literalCutoff n`:
`|A ∩ [1, N_n]| - (3 / 4) N_n = 4^n / 6 - n^2 / 2 + 1 / 12`. -/
theorem literalThresholdSet_count_exact (n : ℕ) :
    (Dynamics.prefixCardIcc literalThresholdSet (literalCutoff n) : ℝ) -
      (3 / 4 : ℝ) * (literalCutoff n : ℝ) =
        (4 : ℝ) ^ n / 6 - (n : ℝ) ^ 2 / 2 + 1 / 12 := by
  have h4 := two_mul_add_one_le_four_pow n
  have hp : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
  have hN : literalCutoff n + 1 = literalBlockEnd n := by
    dsimp only [literalCutoff, literalBlockEnd]
    omega
  rw [prefixCardIcc_literalThresholdSet_eq_sum, hN, sum_add_distrib]
  have hO : ∑ k ∈ range (literalBlockEnd n), oddIndNat k = 4 ^ n - n := by
    rw [show literalBlockEnd n = 2 * (4 ^ n - n) by dsimp only [literalBlockEnd]; omega,
      sum_oddIndNat]
  have hE := sum_evenBlockIndNat n
  rw [hO]
  set E := ∑ k ∈ range (literalBlockEnd n), evenBlockIndNat k
  rw [hp] at hE
  have hE' : (6 : ℝ) * (E : ℝ) + 3 * (n : ℝ) * ((n : ℝ) + 1) + 4 = 4 * (4 : ℝ) ^ n := by
    exact_mod_cast hE
  have hn1 : n ≤ 4 ^ n := by omega
  rw [literalCutoff_cast_real]
  push_cast [Nat.cast_sub hn1]
  linear_combination hE' / 6

/-- For every `C : ℝ`, `|A ∩ [1, N]| > (3 / 4) N + C log N` holds for infinitely many `N`. -/
theorem literalThresholdSet_excess_infinite (C : ℝ) :
    {N : ℕ | (3 / 4 : ℝ) * (N : ℝ) + C * Real.log (N : ℝ) <
      (Dynamics.prefixCardIcc literalThresholdSet N : ℝ)}.Infinite := by
  set g : ℕ → ℝ := fun n ↦
    1 / 6 - ((n : ℝ) ^ 2 / (4 : ℝ) ^ n) / 2 - 3 * |C| * ((n : ℝ) ^ 1 / (4 : ℝ) ^ n) -
      3 * |C| * ((n : ℝ) ^ 0 / (4 : ℝ) ^ n)
  have hg : Tendsto g atTop (𝓝 (1 / 6 - 0 / 2 - 3 * |C| * 0 - 3 * |C| * 0)) := by
    have h := fun k ↦ tendsto_pow_const_div_const_pow_of_one_lt k (r := (4 : ℝ)) (by norm_num)
    exact ((tendsto_const_nhds.sub ((h 2).div_const 2)).sub
      ((h 1).const_mul _)).sub ((h 0).const_mul _)
  have hev : ∀ᶠ n : ℕ in atTop, 0 < g n := hg.eventually_const_lt (by norm_num)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  rw [← Nat.frequently_atTop_iff_infinite, frequently_atTop]
  intro a
  set n := max n₀ (a + 1)
  have hgn := hn₀ n (le_max_left _ _)
  have h4 := two_mul_add_one_le_four_pow n
  refine ⟨literalCutoff n, by dsimp only [literalCutoff]; omega, ?_⟩
  show _ < _
  have hex := literalThresholdSet_count_exact n
  set N := literalCutoff n
  have hN1 : 1 ≤ N := by dsimp only [N, literalCutoff]; omega
  have hNle : N ≤ 4 ^ (n + 1) := by dsimp only [N, literalCutoff]; rw [pow_succ]; omega
  have hlog : Real.log (N : ℝ) ≤ 3 * ((n : ℝ) + 1) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((4 : ℝ) ^ (n + 1)) :=
      Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast hNle)
    rw [Real.log_pow] at h1
    have h2 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    push_cast at h1
    nlinarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hClog : C * Real.log (N : ℝ) ≤ |C| * (3 * ((n : ℝ) + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hlog0).trans
      (mul_le_mul_of_nonneg_left hlog (abs_nonneg C))
  have hpos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hmain : 3 * |C| * ((n : ℝ) + 1) < (4 : ℝ) ^ n / 6 - (n : ℝ) ^ 2 / 2 := by
    have hmul : 0 < (4 : ℝ) ^ n * g n := mul_pos hpos hgn
    simp only [g, pow_one, pow_zero] at hmul
    field_simp at hmul
    nlinarith [hmul]
  nlinarith [hex, hClog, hmain]

/-- Literal resolution of Question §3.2(a): there exists `A ⊆ posNatSet` such that for every
`C > 0`, `|A ∩ [1, N]| > (3 / 4) N + C log N` holds for infinitely many `N`, while `B + B ⊈ A`
for every infinite `B ⊆ posNatSet`. Proved under standard Lean axioms. -/
theorem thm_u32a_a :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧
      (∀ C : ℝ, 0 < C →
        {N : ℕ | (3 / 4 : ℝ) * (N : ℝ) + C * Real.log (N : ℝ) <
          (Dynamics.prefixCardIcc A N : ℝ)}.Infinite) ∧
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ (B + B ⊆ A) :=
  ⟨literalThresholdSet, literalThresholdSet_subset_posNatSet,
    fun C _ ↦ literalThresholdSet_excess_infinite C,
    fun _ _ hB ↦ literalThresholdSet_not_sumset hB⟩

/-- Negative answer to Question §3.2(a) as literally stated (`|A ∩ [1, N]| > (3 / 4) N + log N`
for infinitely many `N`). -/
theorem not_question_3_2a_literal :
    ¬ ∀ A : Set ℕ, A ⊆ posNatSet →
      {N : ℕ | (3 / 4 : ℝ) * (N : ℝ) + Real.log (N : ℝ) <
        (Dynamics.prefixCardIcc A N : ℝ)}.Infinite →
      ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ B + B ⊆ A := by
  intro hQ
  obtain ⟨A, hApos, hAinf, hAavoid⟩ := thm_u32a_a
  have hex := hAinf 1 one_pos
  simp only [one_mul] at hex
  obtain ⟨B, hBpos, hBinf, hBA⟩ := hQ A hApos hex
  exact hAavoid B hBpos hBinf hBA

/-! ### 2. Subsection 6.2: Parity Reduction, Sawtooth Function, and Rotation Blocks -/

/-- Set `(2ℕ - 1) ∪ 2E` combining all odd natural numbers with twice the elements of `E`. -/
def parityThresholdSet (E : Set ℕ) : Set ℕ :=
  {k : ℕ | Odd k} ∪ ((2 * ·) '' E)

lemma parityThresholdSet_def (E : Set ℕ) :
    parityThresholdSet E = {k : ℕ | Odd k} ∪ ((2 * ·) '' E) := by
  rfl

@[simp, grind =]
lemma mem_parityThresholdSet_iff {E : Set ℕ} {k : ℕ} :
    k ∈ parityThresholdSet E ↔ Odd k ∨ ∃ e ∈ E, 2 * e = k := by
  rfl

/-- Whenever `E ⊆ posNatSet`, `parityThresholdSet E ⊆ posNatSet`. -/
theorem parityThresholdSet_subset_posNatSet {E : Set ℕ} (hE : E ⊆ posNatSet) :
    parityThresholdSet E ⊆ posNatSet := by
  rintro k (hodd | ⟨e, he, rfl⟩)
  · obtain ⟨r, rfl⟩ := hodd
    rw [mem_posNatSet_iff]
    omega
  · have he1 : 1 ≤ e := mem_posNatSet_iff.mp (hE he)
    rw [mem_posNatSet_iff]
    change 1 ≤ 2 * e
    omega

private lemma card_filter_odd_Icc (N : ℕ) : ((Finset.Icc 1 N).filter Odd).card = (N + 1) / 2 := by
  induction N with
  | zero => decide
  | succ N ih =>
    have hins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : N + 1 ∉ (Finset.Icc 1 N).filter Odd := by simp [Finset.mem_Icc]
    rw [hins, Finset.filter_insert]
    by_cases h : Odd (N + 1)
    · rw [ite_eq_left h, Finset.card_insert_of_notMem hnot, ih]
      rw [Nat.odd_iff] at h
      omega
    · rw [ite_eq_right h, ih]
      rw [Nat.not_odd_iff_even, Nat.even_iff] at h
      omega

/-- Parity reduction and counting lemma for `A = (2ℕ - 1) ∪ 2E` (`E ⊆ posNatSet`):
(1) if `B + B ⊆ A` for some infinite `B ⊆ ℕ`, then `D + D + {t} ⊆ E` for some infinite `D ⊆ ℕ`
and `t ∈ {0, 1}`;
(2) `|A ∩ [1, N]| = ⌈N / 2⌉ + |E ∩ [1, ⌊N / 2⌋]|` for every `N : ℕ`. -/
theorem lem_parity {E : Set ℕ} (hE : E ⊆ posNatSet) :
    (∀ B : Set ℕ, B.Infinite → B + B ⊆ parityThresholdSet E →
      ∃ D : Set ℕ, D.Infinite ∧ ∃ t : ℕ, t ≤ 1 ∧ D + D + {t} ⊆ E) ∧
    ∀ N : ℕ,
      Dynamics.prefixCardIcc (parityThresholdSet E) N =
        (N + 1) / 2 + Dynamics.prefixCardIcc E (N / 2) := by
  constructor
  · intro B hB hBA
    have key : ∀ t : ℕ, t ≤ 1 → ∀ B' : Set ℕ, B' ⊆ B → B'.Infinite →
        (∀ b ∈ B', b % 2 = t) →
          ∃ D : Set ℕ, D.Infinite ∧ ∃ t' : ℕ, t' ≤ 1 ∧ D + D + {t'} ⊆ E := by
      intro t ht B' hB'B hB' hpar
      refine ⟨(· / 2) '' B', hB'.image fun b hb b' hb' hdiv ↦ ?_, t, ht, ?_⟩
      · change b / 2 = b' / 2 at hdiv
        have hb1 := hpar b hb
        have hb2 := hpar b' hb'
        omega
      · rintro x ⟨y, ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩, z, hz, rfl⟩
        rw [Set.mem_singleton_iff.mp hz]
        have hb1 := hpar b hb
        have hb2 := hpar b' hb'
        rcases hBA (Set.add_mem_add (hB'B hb) (hB'B hb')) with hodd | ⟨e, he, hee⟩
        · exfalso
          change Odd (b + b') at hodd
          rw [Nat.odd_iff] at hodd
          omega
        · change 2 * e = b + b' at hee
          have he_eq : e = b / 2 + b' / 2 + t := by omega
          change b / 2 + b' / 2 + t ∈ E
          rwa [← he_eq]
    have hsplit : B = {b ∈ B | b % 2 = 0} ∪ {b ∈ B | b % 2 = 1} := by
      ext b
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exact ⟨fun hb ↦ Or.inl ⟨hb, h0⟩, fun h ↦ h.elim And.left And.left⟩
      · exact ⟨fun hb ↦ Or.inr ⟨hb, h1⟩, fun h ↦ h.elim And.left And.left⟩
    rw [hsplit, Set.infinite_union] at hB
    rcases hB with h0 | h1
    · exact key 0 (by norm_num) {b ∈ B | b % 2 = 0} (fun _ hb ↦ hb.1) h0 fun _ hb ↦ hb.2
    · exact key 1 le_rfl {b ∈ B | b % 2 = 1} (fun _ hb ↦ hb.1) h1 fun _ hb ↦ hb.2
  · intro N
    classical
    simp only [Dynamics.prefixCardIcc_eq_card_filter]
    set Fo := (Finset.Icc 1 N).filter Odd
    set Fe := ((Finset.Icc 1 (N / 2)).filter (· ∈ E)).image (2 * ·)
    have hset : (Finset.Icc 1 N).filter (· ∈ parityThresholdSet E) = Fo ∪ Fe := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_parityThresholdSet_iff, Finset.mem_union,
        Finset.mem_image, Fo, Fe]
      constructor
      · rintro ⟨⟨hk1, hkN⟩, hodd | ⟨e, he, rfl⟩⟩
        · exact Or.inl ⟨⟨hk1, hkN⟩, hodd⟩
        · have he1 : 1 ≤ e := mem_posNatSet_iff.mp (hE he)
          exact Or.inr ⟨e, ⟨⟨he1, by omega⟩, he⟩, rfl⟩
      · rintro (⟨⟨hk1, hkN⟩, hodd⟩ | ⟨e, ⟨⟨he1, heN⟩, he⟩, rfl⟩)
        · exact ⟨⟨hk1, hkN⟩, Or.inl hodd⟩
        · exact ⟨⟨by omega, by omega⟩, Or.inr ⟨e, he, rfl⟩⟩
    have hdisj : Disjoint Fo Fe := by
      rw [Finset.disjoint_left]
      intro k hkFo hkFe
      simp only [Fo, Fe, Finset.mem_filter, Finset.mem_image] at hkFo hkFe
      obtain ⟨e, -, rfl⟩ := hkFe
      exact (Nat.not_odd_iff_even.mpr (even_two_mul e)) hkFo.2
    rw [hset, Finset.card_union_of_disjoint hdisj, card_filter_odd_Icc,
      Finset.card_image_of_injective _ (fun a b h ↦ by change 2 * a = 2 * b at h; omega)]

/-- Right-continuous `1`-periodic sawtooth step function `ρ(x) = 𝟙_{[0, 1/2)}({x}) - 1 / 2`. -/
noncomputable def sawtoothHalf (x : ℝ) : ℝ :=
  if Int.fract x < 1 / 2 then 1 / 2 else -1 / 2

lemma sawtoothHalf_def (x : ℝ) :
    sawtoothHalf x = if Int.fract x < 1 / 2 then 1 / 2 else -1 / 2 := by
  rfl

/-- Characterization of `sawtoothHalf x` via the parity of `⌊2x⌋`. -/
theorem sawtoothHalf_eq_ite_even_floor (x : ℝ) :
    sawtoothHalf x = if Even ⌊2 * x⌋ then 1 / 2 else -1 / 2 := by
  have h1 : ⌊2 * x⌋ = 2 * ⌊x⌋ + ⌊2 * Int.fract x⌋ := by
    conv_lhs => rw [← Int.floor_add_fract x]
    rw [mul_add, show (2 : ℝ) * ⌊x⌋ = ((2 * ⌊x⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast_add]
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  rw [sawtoothHalf_def]
  by_cases h : Int.fract x < 1 / 2
  · have hf2 : ⌊2 * Int.fract x⌋ = 0 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [ite_eq_left h, ite_eq_left]
    rw [h1, hf2, add_zero]
    exact even_two_mul _
  · have hf2 : ⌊2 * Int.fract x⌋ = 1 := by
      replace h := not_lt.mp h
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [ite_eq_right h, ite_eq_right]
    rw [h1, hf2, Int.not_even_iff_odd]
    exact odd_two_mul_add_one _

/-- `{y} < 1 / 2` holds if and only if `⌊2y⌋` is even. -/
theorem fract_lt_half_iff_even_floor (y : ℝ) : Int.fract y < 1 / 2 ↔ Even ⌊2 * y⌋ := by
  have h := sawtoothHalf_eq_ite_even_floor y
  rw [sawtoothHalf_def] at h
  constructor
  · intro hy
    rw [ite_eq_left hy] at h
    by_contra hc
    rw [ite_eq_right hc] at h
    norm_num at h
  · intro hy
    rw [ite_eq_left hy] at h
    by_contra hc
    rw [ite_eq_right hc] at h
    norm_num at h

/-- Half-period antiperiodicity `ρ(x + 1 / 2) = -ρ(x)`. -/
theorem sawtoothHalf_add_half (x : ℝ) : sawtoothHalf (x + 1 / 2) = -sawtoothHalf x := by
  rw [sawtoothHalf_eq_ite_even_floor, sawtoothHalf_eq_ite_even_floor,
    show 2 * (x + 1 / 2) = 2 * x + 1 by ring, Int.floor_add_one]
  by_cases h : Even ⌊2 * x⌋
  · have hno : ¬ Even (⌊2 * x⌋ + 1) := Int.not_even_iff_odd.mpr h.add_one
    rw [ite_eq_left h, ite_eq_right hno]
    norm_num
  · have hev : Even (⌊2 * x⌋ + 1) := (Int.not_even_iff_odd.mp h).add_one
    rw [ite_eq_right h, ite_eq_left hev]
    norm_num

/-- Unit periodicity `ρ(x + m) = ρ(x)` for `m : ℤ`. -/
@[simp]
theorem sawtoothHalf_add_int (x : ℝ) (m : ℤ) : sawtoothHalf (x + m) = sawtoothHalf x := by
  rw [sawtoothHalf_def, sawtoothHalf_def, Int.fract_add_intCast]

/-- Pointwise bound `|ρ(x)| ≤ 1 / 2`. -/
theorem abs_sawtoothHalf_le (x : ℝ) : |sawtoothHalf x| ≤ 1 / 2 := by
  rw [sawtoothHalf_def]
  split_ifs <;> norm_num [abs_of_pos]

/-- Jump-counting bound `|ρ(x) - ρ(y)| ≤ ⌊2y⌋ - ⌊2x⌋` whenever `x ≤ y`. -/
theorem abs_sawtoothHalf_sub_le {x y : ℝ} (hxy : x ≤ y) :
    |sawtoothHalf x - sawtoothHalf y| ≤ ((⌊2 * y⌋ - ⌊2 * x⌋ : ℤ) : ℝ) := by
  have hmono : ⌊2 * x⌋ ≤ ⌊2 * y⌋ := Int.floor_le_floor (by linarith)
  rcases eq_or_lt_of_le hmono with heq | hlt
  · rw [sawtoothHalf_eq_ite_even_floor, sawtoothHalf_eq_ite_even_floor, heq]
    simp
  · have h1 : (1 : ℝ) ≤ ((⌊2 * y⌋ - ⌊2 * x⌋ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1 : ℤ) ≤ ⌊2 * y⌋ - ⌊2 * x⌋)
    linarith [abs_sub (sawtoothHalf x) (sawtoothHalf y), abs_sawtoothHalf_le x,
      abs_sawtoothHalf_le y]

/-- Explicit value of `sawtoothHalf w` on `[-1 / 2, 1)`. -/
theorem sawtoothHalf_of_mem_Ico {w : ℝ} (h1 : -1 / 2 ≤ w) (h2 : w < 1) :
    sawtoothHalf w = if 0 ≤ w ∧ w < 1 / 2 then 1 / 2 else -1 / 2 := by
  rw [sawtoothHalf_def]
  rcases le_or_gt 0 w with h0 | h0
  · rw [Int.fract_eq_self.mpr ⟨h0, h2⟩]
    simp only [h0, true_and]
  · have hfr : Int.fract w = w + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    rw [hfr, ite_eq_right (by linarith), ite_eq_right (by intro h; linarith [h.1])]

/-- Dyadic logarithm shift identity `⌊log₂(2n + t)⌋ = ⌊log₂ n⌋ + 1` for `n ≥ 1` and `t ∈ {0, 1}`. -/
theorem natLog_two_mul_add {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ 1) :
    Nat.log 2 (2 * n + t) = Nat.log 2 n + 1 := by
  have h1 := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_succ]
    omega
  · rw [pow_succ, pow_succ] at *
    omega

/-- Dyadic sign `ε(n) = (-1)^{⌊log₂ n⌋}`. -/
noncomputable def dyadicSign (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ Nat.log 2 n

lemma dyadicSign_def (n : ℕ) : dyadicSign n = (-1 : ℝ) ^ Nat.log 2 n := by
  rfl

/-- Constant value `ε(n) = (-1)^j` on the dyadic block `[2^j, 2^{j+1})`. -/
theorem dyadicSign_of_mem_Ico {n j : ℕ} (h1 : 2 ^ j ≤ n) (h2 : n < 2 ^ (j + 1)) :
    dyadicSign n = (-1 : ℝ) ^ j := by
  rw [dyadicSign_def, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

/-- General dyadic-sign twisted partial sum `∑_{1 ≤ n < M} ε(n) f(n)`. -/
noncomputable def twistedSum (f : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 M, dyadicSign n * f n

lemma twistedSum_def (f : ℕ → ℝ) (M : ℕ) :
    twistedSum f M = ∑ n ∈ Finset.Ico 1 M, dyadicSign n * f n := by
  rfl

/-- Congruence of `twistedSum` when `f` and `g` agree on `[1, M)`. -/
theorem twistedSum_congr {f g : ℕ → ℝ} {M : ℕ} (h : ∀ n : ℕ, 1 ≤ n → n < M → f n = g n) :
    twistedSum f M = twistedSum g M :=
  Finset.sum_congr rfl fun n hn ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    rw [h n h1 h2]

/-- Dyadic decomposition `twistedSum f M = twistedSum f (2^j) + (-1)^j ∑_{2^j ≤ n < M} f(n)` for
`2^j ≤ M ≤ 2^{j+1}`. -/
theorem twistedSum_dyadic (f : ℕ → ℝ) {j M : ℕ} (h1 : 2 ^ j ≤ M) (h2 : M ≤ 2 ^ (j + 1)) :
    twistedSum f M = twistedSum f (2 ^ j) + (-1 : ℝ) ^ j * ∑ n ∈ Finset.Ico (2 ^ j) M, f n := by
  rw [twistedSum_def, twistedSum_def, ← Finset.sum_Ico_consecutive _ Nat.one_le_two_pow h1,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
  rw [dyadicSign_of_mem_Ico hn1 (hn2.trans_le h2)]

/-- Multi-block discrepancy bound: if `|∑_{u ≤ n < v} f(n)| ≤ B` for all `u, v : ℕ`, then
`|twistedSum f M - twistedSum f (2^j)| ≤ (k - j) B` whenever `j ≤ k` and `2^j ≤ M ≤ 2^k`. -/
theorem twistedSum_sub_le (f : ℕ → ℝ) {B : ℝ}
    (hB : ∀ u v : ℕ, |∑ n ∈ Finset.Ico u v, f n| ≤ B) {j k M : ℕ}
    (hjk : j ≤ k) (h1 : 2 ^ j ≤ M) (h2 : M ≤ 2 ^ k) :
    |twistedSum f M - twistedSum f (2 ^ j)| ≤ ((k - j : ℕ) : ℝ) * B := by
  have hB0 : 0 ≤ B := by simpa using hB 0 0
  induction k, hjk using Nat.le_induction generalizing M with
  | base =>
    obtain rfl : M = 2 ^ j := le_antisymm h2 h1
    simp
  | succ k hjk ih =>
    rcases le_or_gt M (2 ^ k) with hle | hgt
    · refine (ih h1 hle).trans ?_
      gcongr
      omega
    · rw [twistedSum_dyadic f hgt.le h2]
      have h3 : |(-1 : ℝ) ^ k * ∑ n ∈ Finset.Ico (2 ^ k) M, f n| ≤ B := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hB _ _
      have hk' := ih (M := 2 ^ k) (Nat.pow_le_pow_right (by norm_num) hjk) le_rfl
      calc
        |twistedSum f (2 ^ k) + (-1 : ℝ) ^ k * ∑ n ∈ Finset.Ico (2 ^ k) M, f n -
            twistedSum f (2 ^ j)|
            ≤ |twistedSum f (2 ^ k) - twistedSum f (2 ^ j)| +
                |(-1 : ℝ) ^ k * ∑ n ∈ Finset.Ico (2 ^ k) M, f n| := by
          rw [show twistedSum f (2 ^ k) + (-1 : ℝ) ^ k * ∑ n ∈ Finset.Ico (2 ^ k) M, f n -
            twistedSum f (2 ^ j) =
              (twistedSum f (2 ^ k) - twistedSum f (2 ^ j)) +
                (-1 : ℝ) ^ k * ∑ n ∈ Finset.Ico (2 ^ k) M, f n by ring]
          exact abs_add_le _ _
        _ ≤ ((k - j : ℕ) : ℝ) * B + B := add_le_add hk' h3
        _ = ((k + 1 - j : ℕ) : ℝ) * B := by
          rw [show k + 1 - j = (k - j) + 1 by omega]
          push_cast
          ring

/-- Logarithmic growth transfer from dyadic powers `2^j` (`j ≥ j₁`) to all integers `M ≥ 2^{j₁}`. -/
theorem twistedSum_growth (f : ℕ → ℝ) {B G c : ℝ}
    (hB : ∀ u v : ℕ, |∑ n ∈ Finset.Ico u v, f n| ≤ B) (j₁ : ℕ)
    (hdy : ∀ j : ℕ, j₁ ≤ j → twistedSum f (2 ^ j) = twistedSum f (2 ^ j₁) + ((j - j₁ : ℕ) : ℝ) * G)
    (hc : 0 ≤ c) (hG : c * Real.log 2 ≤ G)
    (hS : c * ((j₁ : ℝ) + 1) * Real.log 2 + B ≤ twistedSum f (2 ^ j₁)) :
    ∀ M : ℕ, 2 ^ j₁ ≤ M → c * Real.log (M : ℝ) ≤ twistedSum f M := by
  intro M hM
  have hM0 : M ≠ 0 := by
    have := Nat.one_le_two_pow (n := j₁)
    omega
  set j := Nat.log 2 M
  have hj1 : 2 ^ j ≤ M := Nat.pow_log_le_self 2 hM0
  have hj2 : M < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hjj : j₁ ≤ j := by
    by_contra hlt
    have hpow : 2 ^ (j + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hblock := twistedSum_sub_le f hB (Nat.le_succ j) hj1 hj2.le
  rw [show j + 1 - j = 1 by omega] at hblock
  have h1 : twistedSum f (2 ^ j) - B ≤ twistedSum f M := by
    have habs := neg_abs_le (twistedSum f M - twistedSum f (2 ^ j))
    push_cast at hblock
    linarith
  have h2 := hdy j hjj
  have hlog : Real.log (M : ℝ) ≤ ((j : ℝ) + 1) * Real.log 2 := by
    have hle : Real.log (M : ℝ) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hj2.le)
    rw [Real.log_pow] at hle
    push_cast at hle
    linarith
  have hjj' : ((j - j₁ : ℕ) : ℝ) = (j : ℝ) - (j₁ : ℝ) := by
    push_cast [Nat.cast_sub hjj]
    ring
  rw [hjj'] at h2
  have hdiff : c * ((j : ℝ) - (j₁ : ℝ)) * Real.log 2 ≤ ((j : ℝ) - (j₁ : ℝ)) * G := by
    have hnn : 0 ≤ (j : ℝ) - (j₁ : ℝ) := by
      have : (j₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjj
      linarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlog hc]

/-- Twisted discrepancy `S_{α, β}(M) = ∑_{1 ≤ n < M} ε(n) ρ(nα - β)`. -/
noncomputable def twistedDiscrepancy (α β : ℝ) (M : ℕ) : ℝ :=
  twistedSum (fun n : ℕ ↦ sawtoothHalf ((n : ℝ) * α - β)) M

lemma twistedDiscrepancy_def (α β : ℝ) (M : ℕ) :
    twistedDiscrepancy α β M =
      ∑ n ∈ Finset.Ico 1 M, dyadicSign n * sawtoothHalf ((n : ℝ) * α - β) := by
  rfl

/-- Trivial upper bound `|S_{α, β}(M)| ≤ (M - 1) / 2`. -/
theorem abs_twistedDiscrepancy_le (α β : ℝ) (M : ℕ) :
    |twistedDiscrepancy α β M| ≤ ((M - 1 : ℕ) : ℝ) / 2 := by
  rw [twistedDiscrepancy_def]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ n ∈ Finset.Ico 1 M,
      |dyadicSign n * sawtoothHalf ((n : ℝ) * α - β)| ≤ 1 / 2 := by
    intro n _
    rw [abs_mul, dyadicSign_def, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_sawtoothHalf_le _
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  linarith

/-- Half-circle sets `J_0(β) = {x ∈ ℝ | {x - β} ∈ [0, 1 / 2)}` (`j` even) and
`J_1(β) = ℝ \ J_0(β)` (`j` odd). -/
def rotHalfCircle (β : ℝ) (j : ℕ) : Set ℝ :=
  if j % 2 = 0 then {x : ℝ | Int.fract (x - β) < 1 / 2}
  else {x : ℝ | ¬ Int.fract (x - β) < 1 / 2}

lemma rotHalfCircle_def (β : ℝ) (j : ℕ) :
    rotHalfCircle β j =
      if j % 2 = 0 then {x : ℝ | Int.fract (x - β) < 1 / 2}
      else {x : ℝ | ¬ Int.fract (x - β) < 1 / 2} := by
  rfl

/-- Dyadic Bohr set `R = {n ∈ ℕ_{≥ 1} : (nα mod 1) ∈ J_{⌊log₂ n⌋ mod 2}}`. -/
def rotBohrSet (α β : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ Int.fract ((n : ℝ) * α) ∈ rotHalfCircle β (Nat.log 2 n)}

lemma rotBohrSet_def (α β : ℝ) :
    rotBohrSet α β =
      {n : ℕ | 1 ≤ n ∧ Int.fract ((n : ℝ) * α) ∈ rotHalfCircle β (Nat.log 2 n)} := by
  rfl

/-- Equivalence of `n ∈ rotBohrSet α β` with `1 ≤ n ∧ ({nα - β} < 1 / 2 ↔ Even ⌊log₂ n⌋)`. -/
theorem mem_rotBohrSet_iff (α β : ℝ) {n : ℕ} :
    n ∈ rotBohrSet α β ↔
      1 ≤ n ∧ (Int.fract ((n : ℝ) * α - β) < 1 / 2 ↔ Even (Nat.log 2 n)) := by
  have hfr : Int.fract (Int.fract ((n : ℝ) * α) - β) = Int.fract ((n : ℝ) * α - β) := by
    have heq : Int.fract ((n : ℝ) * α) - β = ((n : ℝ) * α - β) + (-⌊(n : ℝ) * α⌋ : ℤ) := by
      rw [Int.fract]
      push_cast
      ring
    rw [heq, Int.fract_add_intCast]
  rw [rotBohrSet_def, Set.mem_ofPred_eq, rotHalfCircle_def]
  rcases Nat.even_or_odd (Nat.log 2 n) with hev | hod
  · have hm : Nat.log 2 n % 2 = 0 := Nat.even_iff.mp hev
    rw [ite_eq_left hm, Set.mem_ofPred_eq, hfr]
    exact ⟨fun ⟨hn, hf⟩ ↦ ⟨hn, iff_of_true hf hev⟩, fun ⟨hn, hiff⟩ ↦ ⟨hn, hiff.mpr hev⟩⟩
  · have hm : Nat.log 2 n % 2 ≠ 0 := by rw [Nat.odd_iff.mp hod]; decide
    have hne : ¬ Even (Nat.log 2 n) := Nat.not_even_iff_odd.mpr hod
    rw [ite_eq_right hm, Set.mem_ofPred_eq, hfr]
    exact ⟨fun ⟨hn, hf⟩ ↦ ⟨hn, iff_of_false hf hne⟩,
      fun ⟨hn, hiff⟩ ↦ ⟨hn, fun hf ↦ hne (hiff.mp hf)⟩⟩

/-- Gap neighbourhood `G = ⋃_{i ≥ 1} [2^i - w_i, 2^i + w_i) ∩ ℕ`, formulated over `ℤ` to avoid
truncated natural subtraction. -/
def rotGapSet (w : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | ∃ i : ℕ, 1 ≤ i ∧
    ((2 : ℤ) ^ i - (w i : ℤ) ≤ (n : ℤ)) ∧ (n : ℤ) < (2 : ℤ) ^ i + (w i : ℤ)}

lemma rotGapSet_def (w : ℕ → ℕ) :
    rotGapSet w = {n : ℕ | ∃ i : ℕ, 1 ≤ i ∧
      ((2 : ℤ) ^ i - (w i : ℤ) ≤ (n : ℤ)) ∧ (n : ℤ) < (2 : ℤ) ^ i + (w i : ℤ)} := by
  rfl

/-- Punctured dyadic rotation-block set `E = R \ G`. -/
def rotBlockSet (α β : ℝ) (w : ℕ → ℕ) : Set ℕ :=
  rotBohrSet α β \ rotGapSet w

lemma rotBlockSet_def (α β : ℝ) (w : ℕ → ℕ) :
    rotBlockSet α β w = rotBohrSet α β \ rotGapSet w := by
  rfl

/-- `rotBlockSet α β w` is contained in `posNatSet`. -/
theorem rotBlockSet_subset_posNatSet (α β : ℝ) (w : ℕ → ℕ) :
    rotBlockSet α β w ⊆ posNatSet :=
  fun _ hn ↦ mem_posNatSet_iff.mpr hn.1.1

private lemma floor_two_add_mod {x x' : ℝ} {k : ℤ} (hx : ⌊4 * x⌋ % 4 = k)
    (hx' : ⌊4 * x'⌋ % 4 = k) : ⌊2 * (x + x')⌋ % 2 = k % 2 := by
  have h1 := Int.emod_add_mul_ediv ⌊4 * x⌋ 4
  have h2 := Int.emod_add_mul_ediv ⌊4 * x'⌋ 4
  rw [hx] at h1
  rw [hx'] at h2
  set j := ⌊4 * x⌋ / 4
  set j' := ⌊4 * x'⌋ / 4
  have hf : ⌊2 * (x + x')⌋ = 2 * (j + j') + k := by
    rw [Int.floor_eq_iff]
    have a1 := Int.floor_le (4 * x)
    have a2 := Int.lt_floor_add_one (4 * x)
    have a3 := Int.floor_le (4 * x')
    have a4 := Int.lt_floor_add_one (4 * x')
    rw [← h1] at a1 a2
    rw [← h2] at a3 a4
    push_cast at a1 a2 a3 a4 ⊢
    constructor <;> linarith
  rw [hf]
  omega

private lemma exists_infinite_fiber {D : Set ℕ} (hD : D.Infinite) {γ : Type*} (f : ℕ → γ)
    (hf : (f '' D).Finite) : ∃ y : γ, (D ∩ f ⁻¹' {y}).Infinite := by
  by_contra hcon
  push Not at hcon
  apply hD
  have hunion : D = ⋃ y ∈ f '' D, D ∩ f ⁻¹' {y} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_image]
    exact ⟨fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  rw [hunion]
  exact hf.biUnion fun y _ ↦ hcon y

/-- Sumset avoidance in `rotBlockSet`: when `w_i → ∞`, no infinite `D ⊆ ℕ` and `t ∈ {0, 1}`
satisfy `D + D + {t} ⊆ rotBlockSet α β w`. -/
theorem prop_rot (α β : ℝ) (w : ℕ → ℕ) (hw : Tendsto w atTop atTop) {D : Set ℕ}
    (hD : D.Infinite) {t : ℕ} (ht : t ≤ 1) :
    ¬ (D + D + {t} ⊆ rotBlockSet α β w) := by
  intro hsub
  have hDE : ∀ d ∈ D, ∀ d' ∈ D, d + d' + t ∈ rotBlockSet α β w := fun d hd d' hd' ↦
    hsub (Set.add_mem_add (Set.add_mem_add hd hd') (Set.mem_singleton t))
  set D₁ := D \ {0}
  have hD₁ : D₁.Infinite := hD.sdiff (Set.finite_singleton 0)
  set z : ℕ → ℝ := fun d ↦ (d : ℝ) * α + (t : ℝ) * α / 2
  have hz : ∀ d d' : ℕ, ((d + d' + t : ℕ) : ℝ) * α - β = (z d - β / 2) + (z d' - β / 2) := by
    intro d d'
    simp only [z]
    push_cast
    ring
  set κ : ℕ → ℕ × ℤ := fun d ↦ (Nat.log 2 d % 2, ⌊4 * (z d - β / 2)⌋ % 4)
  have hκ : (κ '' D₁).Finite := by
    refine Set.Finite.subset
      (Finset.finite_toSet (Finset.range 2 ×ˢ Finset.Ico (0 : ℤ) 4)) ?_
    rintro _ ⟨d, -, rfl⟩
    simp only [κ, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_Ico]
    omega
  obtain ⟨⟨σ, k⟩, hD₂⟩ := exists_infinite_fiber hD₁ κ hκ
  set D₂ := D₁ ∩ κ ⁻¹' {(σ, k)}
  have hmem : ∀ d ∈ D₂, d ∈ D ∧ 1 ≤ d ∧ Nat.log 2 d % 2 = σ ∧ ⌊4 * (z d - β / 2)⌋ % 4 = k := by
    rintro d ⟨⟨hd, hd0⟩, hκd⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, κ, Prod.mk.injEq] at hκd
    simp only [Set.mem_singleton_iff] at hd0
    exact ⟨hd, by omega, hκd.1, hκd.2⟩
  have hR : ∀ d ∈ D₂, ∀ d' ∈ D₂, Even (Nat.log 2 (d + d' + t)) ↔ k % 2 = 0 := by
    intro d hd d' hd'
    have hE := hDE d (hmem d hd).1 d' (hmem d' hd').1
    have hRn := ((mem_rotBohrSet_iff α β).mp hE.1).2
    rw [fract_lt_half_iff_even_floor, hz] at hRn
    rw [← hRn, Int.even_iff, floor_two_add_mod (hmem d hd).2.2.2 (hmem d' hd').2.2.2]
  obtain ⟨d₀, hd₀⟩ := hD₂.nonempty
  have hσk : (σ + 1) % 2 = 0 ↔ k % 2 = 0 := by
    have hdiag := hR d₀ hd₀ d₀ hd₀
    rw [show d₀ + d₀ + t = 2 * d₀ + t by ring, natLog_two_mul_add (hmem d₀ hd₀).2.1 ht,
      Nat.even_iff] at hdiag
    rw [← hdiag, ← (hmem d₀ hd₀).2.2.1]
    omega
  obtain ⟨I, hI⟩ := (tendsto_atTop_atTop.mp hw) (d₀ + t + 1)
  obtain ⟨d', hd', hd'big⟩ := hD₂.exists_gt (d₀ + 2 ^ I)
  set n := d₀ + d' + t with hn_def
  have hn := hDE d₀ (hmem d₀ hd₀).1 d' (hmem d' hd').1
  rw [← hn_def] at hn
  have hpar : Nat.log 2 n % 2 ≠ Nat.log 2 d' % 2 := by
    have h1 := hR d₀ hd₀ d' hd'
    rw [← hn_def, Nat.even_iff, ← hσk, ← (hmem d' hd').2.2.1] at h1
    omega
  have hlog_le : Nat.log 2 d' ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  have hlog_lt : Nat.log 2 d' < Nat.log 2 n :=
    lt_of_le_of_ne hlog_le fun h ↦ hpar (congrArg (· % 2) h.symm)
  set i := Nat.log 2 n
  have hd'1 := (hmem d' hd').2.1
  have hi1 : 2 ^ i ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hdi : d' < 2 ^ i :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d').trans_le
      (Nat.pow_le_pow_right (by norm_num) hlog_lt)
  have hiI : I ≤ i := by
    have hpow : 2 ^ I ≤ d' := by omega
    have hlogI : I ≤ Nat.log 2 d' := Nat.le_log_of_pow_le (by norm_num) hpow
    omega
  have hi0 : 1 ≤ i := by
    by_contra h0
    have hi_eq : i = 0 := by omega
    rw [hi_eq] at hdi
    omega
  have hnG : n ∉ rotGapSet w := hn.2
  have hn_ge : 2 ^ i + w i ≤ n := by
    by_contra hlt
    apply hnG
    refine ⟨i, hi0, ?_, ?_⟩
    · have hi1z : ((2 : ℤ) ^ i) ≤ (n : ℤ) := by exact_mod_cast hi1
      have hw0 : (0 : ℤ) ≤ (w i : ℤ) := Int.natCast_nonneg _
      omega
    · exact_mod_cast (not_le.mp hlt)
  have hw_ge := hI i hiI
  omega

private lemma indicator_rotBohrSet (α β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    [Decidable (n ∈ rotBohrSet α β)] :
    (if n ∈ rotBohrSet α β then (1 : ℝ) else 0) - 1 / 2 =
      dyadicSign n * sawtoothHalf ((n : ℝ) * α - β) := by
  rw [dyadicSign_def, sawtoothHalf_def]
  rcases Nat.even_or_odd (Nat.log 2 n) with hev | hod
  · rw [hev.neg_one_pow, one_mul]
    by_cases hf : Int.fract ((n : ℝ) * α - β) < 1 / 2
    · have hmem : n ∈ rotBohrSet α β := (mem_rotBohrSet_iff α β).mpr ⟨hn, iff_of_true hf hev⟩
      rw [ite_eq_left hmem, ite_eq_left hf]
      norm_num
    · have hnot : n ∉ rotBohrSet α β := fun h ↦ hf (((mem_rotBohrSet_iff α β).mp h).2.mpr hev)
      rw [ite_eq_right hnot, ite_eq_right hf]
      norm_num
  · rw [hod.neg_one_pow]
    have hne : ¬ Even (Nat.log 2 n) := Nat.not_even_iff_odd.mpr hod
    by_cases hf : Int.fract ((n : ℝ) * α - β) < 1 / 2
    · have hnot : n ∉ rotBohrSet α β :=
        fun h ↦ hne (((mem_rotBohrSet_iff α β).mp h).2.mp hf)
      rw [ite_eq_right hnot, ite_eq_left hf]
      norm_num
    · have hmem : n ∈ rotBohrSet α β := (mem_rotBohrSet_iff α β).mpr ⟨hn, iff_of_false hf hne⟩
      rw [ite_eq_left hmem, ite_eq_right hf]
      norm_num

/-- Exact prefix count for the dyadic Bohr set `rotBohrSet α β`:
`|R ∩ [1, M)| = (M - 1) / 2 + S_{α, β}(M)` for `1 ≤ M`. -/
theorem ncard_rotBohrSet_inter_Ico (α β : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ((rotBohrSet α β ∩ Set.Ico 1 M).ncard : ℝ) =
      ((M : ℝ) - 1) / 2 + twistedDiscrepancy α β M := by
  classical
  have hset : rotBohrSet α β ∩ Set.Ico 1 M = ↑((Finset.Ico 1 M).filter (· ∈ rotBohrSet α β)) := by
    ext n
    simp [Set.mem_inter_iff, Set.mem_Ico, Finset.mem_Ico, and_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  have hsum : ∑ n ∈ Finset.Ico 1 M, (if n ∈ rotBohrSet α β then (1 : ℝ) else 0) =
      ∑ n ∈ Finset.Ico 1 M,
        ((1 : ℝ) / 2 + dyadicSign n * sawtoothHalf ((n : ℝ) * α - β)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← indicator_rotBohrSet α β (Finset.mem_Ico.mp hn).1]
    ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hM, Nat.cast_one, twistedDiscrepancy_def]
  ring

/-- Excess lower bound for `E = rotBlockSet α β w`: whenever `{i ≥ 1 : 2^i - w_i < M}` is finite
and `M ≥ 1`, `|E ∩ [1, M)| ≥ (M - 1) / 2 + S_{α, β}(M) - ∑_{i ≥ 1 : 2^i - w_i < M} 2 w_i`. -/
theorem lem_excess (α β : ℝ) (w : ℕ → ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hfin : {i : ℕ | 1 ≤ i ∧ (2 : ℤ) ^ i - (w i : ℤ) < (M : ℤ)}.Finite) :
    ((M : ℝ) - 1) / 2 + twistedDiscrepancy α β M -
      ∑ i ∈ hfin.toFinset, (2 * w i : ℝ) ≤
        ((rotBlockSet α β w ∩ Set.Ico 1 M).ncard : ℝ) := by
  classical
  have hR_eq := ncard_rotBohrSet_inter_Ico α β hM
  have hsubR : rotBohrSet α β ∩ Set.Ico 1 M ⊆
      (rotBlockSet α β w ∩ Set.Ico 1 M) ∪ (rotGapSet w ∩ Set.Ico 1 M) := by
    intro n ⟨hnR, hnI⟩
    by_cases hnG : n ∈ rotGapSet w
    · exact Or.inr ⟨hnG, hnI⟩
    · exact Or.inl ⟨⟨hnR, hnG⟩, hnI⟩
  have hfinE : (rotBlockSet α β w ∩ Set.Ico 1 M).Finite :=
    (Set.finite_Ico 1 M).subset Set.inter_subset_right
  have hfinG : (rotGapSet w ∩ Set.Ico 1 M).Finite :=
    (Set.finite_Ico 1 M).subset Set.inter_subset_right
  have hncard_le : (rotBohrSet α β ∩ Set.Ico 1 M).ncard ≤
      (rotBlockSet α β w ∩ Set.Ico 1 M).ncard + (rotGapSet w ∩ Set.Ico 1 M).ncard :=
    (Set.ncard_le_ncard hsubR (hfinE.union hfinG)).trans (Set.ncard_union_le _ _)
  let gapFinset : ℕ → Finset ℕ := fun i ↦
    Finset.Ico ((2 : ℕ) ^ i - w i) (2 ^ i + w i)
  have hG_sub : hfinG.toFinset ⊆ hfin.toFinset.biUnion gapFinset := by
    intro n hn
    rw [Set.Finite.mem_toFinset] at hn
    obtain ⟨⟨i, hi1, hlo, hhi⟩, ⟨_, hnM⟩⟩ := hn
    rw [Finset.mem_biUnion]
    refine ⟨i, hfin.mem_toFinset.mpr ⟨hi1, ?_⟩, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · have hnMz : (n : ℤ) < (M : ℤ) := by exact_mod_cast hnM
      omega
    · have hpow_eq : ((2 : ℕ) ^ i : ℤ) = (2 : ℤ) ^ i := by push_cast; rfl
      omega
    · exact_mod_cast hhi
  have hG_card : ((rotGapSet w ∩ Set.Ico 1 M).ncard : ℝ) ≤
      ∑ i ∈ hfin.toFinset, (2 * w i : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hfinG]
    refine (Nat.cast_le.mpr ((Finset.card_le_card hG_sub).trans Finset.card_biUnion_le)).trans ?_
    push_cast
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [gapFinset]
    rw [Nat.card_Ico]
    have hlen : 2 ^ i + w i - (2 ^ i - w i) ≤ 2 * w i := by omega
    exact_mod_cast hlen
  have hncard_r : ((rotBohrSet α β ∩ Set.Ico 1 M).ncard : ℝ) ≤
      ((rotBlockSet α β w ∩ Set.Ico 1 M).ncard : ℝ) +
        ((rotGapSet w ∩ Set.Ico 1 M).ncard : ℝ) := by
    exact_mod_cast hncard_le
  linarith

/-- Convenient cutoff form of `lem_excess` when every gap index `i ≥ 1` with `2^i - w_i < M`
satisfies `i ≤ K`. -/
theorem lem_excess_le_Icc (α β : ℝ) (w : ℕ → ℕ) {M : ℕ} (hM : 1 ≤ M) (K : ℕ)
    (hK : ∀ i : ℕ, 1 ≤ i → (2 : ℤ) ^ i - (w i : ℤ) < (M : ℤ) → i ≤ K) :
    ((M : ℝ) - 1) / 2 + twistedDiscrepancy α β M -
      ∑ i ∈ Finset.Icc 1 K, (2 * w i : ℝ) ≤
        ((rotBlockSet α β w ∩ Set.Ico 1 M).ncard : ℝ) := by
  have hsub : {i : ℕ | 1 ≤ i ∧ (2 : ℤ) ^ i - (w i : ℤ) < (M : ℤ)} ⊆ Set.Icc 1 K :=
    fun i ⟨hi1, hlt⟩ ↦ ⟨hi1, hK i hi1 hlt⟩
  have hfin : {i : ℕ | 1 ≤ i ∧ (2 : ℤ) ^ i - (w i : ℤ) < (M : ℤ)}.Finite :=
    (Set.finite_Icc 1 K).subset hsub
  have hfsub : hfin.toFinset ⊆ Finset.Icc 1 K := by
    intro i hi
    obtain ⟨hi1, hlt⟩ := hfin.mem_toFinset.mp hi
    exact Finset.mem_Icc.mpr ⟨hi1, hK i hi1 hlt⟩
  have hsum_le : ∑ i ∈ hfin.toFinset, (2 * w i : ℝ) ≤ ∑ i ∈ Finset.Icc 1 K, (2 * w i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hfsub fun _ _ _ ↦ by positivity
  linarith [lem_excess α β w hM hfin]

end Papers.arxiv_2610_39637
