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

public import Papers.arxiv_2610_39637.MonochromaticDilatedLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic Density Avoidance and Question 3.23 (`arXiv:2610.39637v1`, §9.2)

This module formalizes Subsection 9.2 (`sections/integers_A2.tex`, lines 473–616) of Shisheng Li
and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`):

* Construction of the doubly-exponential block scales `towerTwo k = 2^{2^k}`,
  `logBlockStart k = k T_k`, `logBlockEnd k = T_{k+1} / k`, middle residue sets
  `middleResidues η k`, and the avoidance set `logAvoidSet η ⊆ posNatSet` for `0 < η < 1 / 6`.
* Residue sum-freeness (`lem_sumfree`), inter-block ratio separation (`lem_blocksep`), and the
  full `J`-subinterval periodic harmonic discrepancy bound (`lem_perblock` and
  `lem_perblock_subintervals`).
* `thm_323`: (a) `logAvoidSet η` has harmonic logarithmic density `1 / 3 - 2 η` (both as a
  `Tendsto` limit and via `upperHarmonicLogDensity` and `lowerHarmonicLogDensity`); (b) for all
  `ℓ, m ≥ 1`, `t : ℤ`, and `c ∈ B`, only finitely many `b ∈ B` place `ℓ b + m c + t`,
  `ℓ c + m b + t`, and `(ℓ + m) b + t` simultaneously in `logAvoidSet η`, so no infinite
  `B ⊆ posNatSet` satisfies `ℓ B + m B + t ⊆ logAvoidSet η`.
* `not_question_323`: negative resolution of Question 3.23 simultaneously for all `m ≥ 2` and
  `t ≥ 0`.
* `rem_323_i`: sharpness of the diagonal obstruction — for every odd `m ≥ 3` and `0 < η < 1 / 6`,
  there exists an infinite `B ⊆ posNatSet` whose restricted dilated sumset `B ⊕ mB` is contained
  in `logAvoidSet η`.

All proofs in this module rely only on standard Lean axioms.

## Source correspondence
* `sections/integers_A2.tex` (`\label{IA:sec:q323}`, lines 473–616):
  `\label{IA:q:323}` (`Question323`, `not_question_323`), `\label{IA:thm:323}`
  (`\label{IA:it:323dens}`, `thm_323`), `\label{IA:rem:323}`
  (`rem_323_i`), `\label{IA:lem:sumfree}` (`lem_sumfree`), `\label{IA:lem:blocksep}`
  (`lem_blocksep`), `\label{IA:lem:perblock}` (`lem_perblock`).

## Formalization Notes
None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Doubly-Exponential Block Scales and the Set `logAvoidSet η` -/

/-- Doubly-exponential scale `T_k = 2^{2^k}`. -/
def towerTwo (k : ℕ) : ℕ :=
  2 ^ 2 ^ k

lemma towerTwo_def (k : ℕ) : towerTwo k = 2 ^ 2 ^ k := by
  rfl

/-- Block left endpoint `X_k = k T_k`. -/
def logBlockStart (k : ℕ) : ℕ :=
  k * towerTwo k

lemma logBlockStart_def (k : ℕ) : logBlockStart k = k * towerTwo k := by
  rfl

/-- Block right endpoint `Y_k = T_{k+1} / k` in `ℝ`. -/
noncomputable def logBlockEnd (k : ℕ) : ℝ :=
  (towerTwo (k + 1) : ℝ) / (k : ℝ)

lemma logBlockEnd_def (k : ℕ) : logBlockEnd k = (towerTwo (k + 1) : ℝ) / (k : ℝ) := by
  rfl

/-- Middle open interval `U_η = (1 / 3 + η, 2 / 3 - η)`. -/
noncomputable def middleOpenInterval (η : ℝ) : Set ℝ :=
  Set.Ioo (1 / 3 + η) (2 / 3 - η)

lemma middleOpenInterval_def (η : ℝ) :
    middleOpenInterval η = Set.Ioo (1 / 3 + η) (2 / 3 - η) := by
  rfl

/-- Middle residue set `R_k = {s ∈ {0, ..., k - 1} : s / k ∈ U_η}`. -/
noncomputable def middleResidues (η : ℝ) (k : ℕ) : Finset ℕ := by
  classical exact (Finset.range k).filter fun s ↦ (s : ℝ) / (k : ℝ) ∈ middleOpenInterval η

@[simp]
lemma mem_middleResidues_iff {η : ℝ} {k s : ℕ} :
    s ∈ middleResidues η k ↔
      s < k ∧ 1 / 3 + η < (s : ℝ) / (k : ℝ) ∧ (s : ℝ) / (k : ℝ) < 2 / 3 - η := by
  classical
  simp [middleResidues, middleOpenInterval]

/-- Membership of `n : ℕ` in the `k`-th active block `[X_k, Y_k)` (`k ≥ 1`). -/
def inLogBlock (k n : ℕ) : Prop :=
  1 ≤ k ∧ logBlockStart k ≤ n ∧ (n : ℝ) < logBlockEnd k

lemma inLogBlock_def (k n : ℕ) :
    inLogBlock k n = (1 ≤ k ∧ logBlockStart k ≤ n ∧ (n : ℝ) < logBlockEnd k) := by
  rfl

/-- The avoidance set `A_η = ⋃_{k ≥ 1} {n ∈ ℕ : X_k ≤ n < Y_k, n mod k ∈ R_k}`. -/
def logAvoidSet (η : ℝ) : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ logBlockStart k ≤ n ∧ (n : ℝ) < logBlockEnd k ∧
    n % k ∈ middleResidues η k}

lemma logAvoidSet_def (η : ℝ) :
    logAvoidSet η =
      {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ logBlockStart k ≤ n ∧ (n : ℝ) < logBlockEnd k ∧
        n % k ∈ middleResidues η k} := by
  rfl

lemma mem_logAvoidSet_iff {η : ℝ} {n : ℕ} :
    n ∈ logAvoidSet η ↔ ∃ k : ℕ, inLogBlock k n ∧ n % k ∈ middleResidues η k := by
  simp [logAvoidSet_def, inLogBlock_def, and_assoc]

/-- Unrestricted linear translated sumset `ℓ B + m B + t = {ℓ b + m b' + t : b, b' ∈ B}` in `ℤ`. -/
def linearTranslatedSumset (ℓ m : ℕ) (B : Set ℕ) (t : ℤ) : Set ℤ :=
  {x : ℤ | ∃ b ∈ B, ∃ b' ∈ B, x = (ℓ : ℤ) * (b : ℤ) + (m : ℤ) * (b' : ℤ) + t}

@[simp, grind =]
lemma mem_linearTranslatedSumset_iff {ℓ m : ℕ} {B : Set ℕ} {t x : ℤ} :
    x ∈ linearTranslatedSumset ℓ m B t ↔
      ∃ b ∈ B, ∃ b' ∈ B, x = (ℓ : ℤ) * (b : ℤ) + (m : ℤ) * (b' : ℤ) + t := by
  rfl

private lemma towerTwo_succ (k : ℕ) : towerTwo (k + 1) = towerTwo k ^ 2 := by
  rw [towerTwo_def, towerTwo_def, pow_succ, pow_mul]

private lemma towerTwo_pos (k : ℕ) : 0 < towerTwo k := by
  rw [towerTwo_def]
  positivity

private lemma towerTwo_ge_two (k : ℕ) : 2 ≤ towerTwo k := by
  rw [towerTwo_def]
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow

private lemma towerTwo_mono {k k' : ℕ} (h : k ≤ k') : towerTwo k ≤ towerTwo k' := by
  rw [towerTwo_def, towerTwo_def]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private lemma lt_logBlockEnd_iff {k n : ℕ} (hk : 1 ≤ k) :
    (n : ℝ) < logBlockEnd k ↔ n * k < towerTwo k ^ 2 := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [logBlockEnd_def, lt_div_iff₀ hk', towerTwo_succ]
  exact_mod_cast Iff.rfl

private lemma inLogBlock_iff_nat {k n : ℕ} :
    inLogBlock k n ↔ 1 ≤ k ∧ logBlockStart k ≤ n ∧ n * k < towerTwo k ^ 2 := by
  rw [inLogBlock_def]
  constructor
  · rintro ⟨hk, hX, hY⟩
    exact ⟨hk, hX, (lt_logBlockEnd_iff hk).mp hY⟩
  · rintro ⟨hk, hX, hY⟩
    exact ⟨hk, hX, (lt_logBlockEnd_iff hk).mpr hY⟩

/-- Every element of `logAvoidSet η` is positive (`logAvoidSet η ⊆ posNatSet`). -/
theorem logAvoidSet_subset_posNatSet (η : ℝ) : logAvoidSet η ⊆ posNatSet := by
  rintro n ⟨k, hk, hX, -, -⟩
  rw [logBlockStart_def] at hX
  have hpos : 1 ≤ k * towerTwo k := Nat.mul_pos hk (towerTwo_pos k)
  exact mem_posNatSet_iff.mpr (hpos.trans hX)

/-! ### 2. Residue Sum-Freeness (`lem_sumfree`) and Block Separation (`lem_blocksep`) -/

/-- Residue sum-freeness (`lem_sumfree`, Subsection 9.2): for `k ≥ 1`, `s₁, s₂, s₃ ∈ R_k`, and
`s : ℤ` with `|s| < η k`, `s₁ + s₂ - s₃ ≢ s (mod k)`. -/
theorem lem_sumfree {η : ℝ} {k : ℕ} (hk : 1 ≤ k) {s₁ s₂ s₃ : ℕ}
    (h₁ : s₁ ∈ middleResidues η k) (h₂ : s₂ ∈ middleResidues η k)
    (h₃ : s₃ ∈ middleResidues η k) {s : ℤ} (hs : |(s : ℝ)| < η * (k : ℝ)) :
    ¬ ((s₁ : ℤ) + (s₂ : ℤ) - (s₃ : ℤ) ≡ s [ZMOD (k : ℤ)]) := by
  intro hmod
  obtain ⟨q, hq⟩ := hmod.symm.dvd
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have bnd : ∀ {x : ℕ}, x ∈ middleResidues η k →
      (k : ℝ) * (1 / 3 + η) < (x : ℝ) ∧ (x : ℝ) < (k : ℝ) * (2 / 3 - η) := by
    intro x hx
    obtain ⟨-, a, b⟩ := mem_middleResidues_iff.mp hx
    rw [lt_div_iff₀ hk'] at a
    rw [div_lt_iff₀ hk'] at b
    exact ⟨by linarith, by linarith⟩
  obtain ⟨a1, b1⟩ := bnd h₁
  obtain ⟨a2, b2⟩ := bnd h₂
  obtain ⟨a3, b3⟩ := bnd h₃
  have hs1 := neg_abs_le (s : ℝ)
  have hs2 := le_abs_self (s : ℝ)
  have hq' : (s₁ : ℝ) + (s₂ : ℝ) - (s₃ : ℝ) - (s : ℝ) = (k : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  have l1 : (0 : ℝ) < (k : ℝ) * (q : ℝ) := by
    rw [← hq']
    nlinarith
  have l2 : (k : ℝ) * (q : ℝ) < (k : ℝ) * 1 := by
    rw [← hq']
    nlinarith
  have q1 : (0 : ℝ) < (q : ℝ) := pos_of_mul_pos_right l1 hk'.le
  have q2 : (q : ℝ) < 1 := lt_of_mul_lt_mul_left l2 hk'.le
  have hq_pos : (0 : ℤ) < q := by exact_mod_cast q1
  have hq_lt : q < (1 : ℤ) := by exact_mod_cast q2
  omega

private lemma block_sep_nat {k k' n n' : ℕ} (h : inLogBlock k n) (h' : inLogBlock k' n')
    (hkk : k < k') : n * k * (k + 1) < n' := by
  obtain ⟨-, -, h3⟩ := inLogBlock_iff_nat.mp h
  obtain ⟨-, h2', -⟩ := inLogBlock_iff_nat.mp h'
  have e1 : towerTwo k ^ 2 ≤ towerTwo k' := by
    rw [← towerTwo_succ]
    exact towerTwo_mono hkk
  have e2 : n * k < towerTwo k' := lt_of_lt_of_le h3 e1
  have e3 : (k + 1) * towerTwo k' ≤ logBlockStart k' := by
    rw [logBlockStart_def]
    exact Nat.mul_le_mul_right _ hkk
  calc n * k * (k + 1) < towerTwo k' * (k + 1) :=
        Nat.mul_lt_mul_of_pos_right e2 (Nat.succ_pos k)
    _ = (k + 1) * towerTwo k' := mul_comm _ _
    _ ≤ n' := e3.trans h2'

private lemma block_ge_of_towerTwo {k K n : ℕ} (h : inLogBlock k n)
    (hn : towerTwo (K + 1) ≤ n) : K + 1 ≤ k := by
  by_contra hcon
  obtain ⟨h1, -, h3⟩ := inLogBlock_iff_nat.mp h
  have e1 : towerTwo k ^ 2 ≤ towerTwo (K + 1) := by
    rw [← towerTwo_succ]
    exact towerTwo_mono (by omega)
  have hn_le : n ≤ n * k := Nat.le_mul_of_pos_right n h1
  omega

/-- Inter-block separation and index lower bound (`lem_blocksep`, Subsection 9.2):
(1) if `n` and `n'` lie in blocks of indices `k < k'`, then `n' / n > k (k + 1)` (and
`n k (k + 1) < n'`); (2) if `n` lies in block `k` and `n ≥ T_{K+1}`, then `k ≥ K + 1`. -/
theorem lem_blocksep :
    (∀ {k k' n n' : ℕ}, inLogBlock k n → inLogBlock k' n' → k < k' →
      (k : ℝ) * ((k : ℝ) + 1) < (n' : ℝ) / (n : ℝ) ∧ n * k * (k + 1) < n') ∧
    (∀ {k K n : ℕ}, inLogBlock k n → towerTwo (K + 1) ≤ n → K + 1 ≤ k) := by
  refine ⟨fun {k k' n n'} h h' hkk ↦ ?_, fun h hn ↦ block_ge_of_towerTwo h hn⟩
  have hnat := block_sep_nat h h' hkk
  refine ⟨?_, hnat⟩
  obtain ⟨hk, hX, -⟩ := inLogBlock_iff_nat.mp h
  rw [logBlockStart_def] at hX
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk (towerTwo_pos k)) hX
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  rw [lt_div_iff₀ hn_pos]
  have hcast : ((n * k * (k + 1) : ℕ) : ℝ) < (n' : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  linarith

private lemma inLogBlock_unique {k k' n : ℕ} (h : inLogBlock k n) (h' : inLogBlock k' n) :
    k = k' := by
  have key : ∀ {a b : ℕ}, inLogBlock a n → inLogBlock b n → ¬ a < b := by
    intro a b ha hb hab
    have hlt := block_sep_nat ha hb hab
    have ha1 : 1 ≤ a := (inLogBlock_iff_nat.mp ha).1
    have hle : n ≤ n * a * (a + 1) := by
      calc n = n * 1 * 1 := by ring
        _ ≤ n * a * (a + 1) := by gcongr; omega
    omega
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd hlt (key h h')
  · exact heq
  · exact absurd hgt (key h' h)

private lemma same_logBlock {x y kx ky C : ℕ} (hx : inLogBlock kx x) (hy : inLogBlock ky y)
    (hxy : y ≤ 2 * C * x) (hyx : x ≤ 2 * C * y) (hkx : 2 * C < kx) (hky : 2 * C < ky) :
    kx = ky := by
  have key : ∀ {a b ka kb : ℕ}, inLogBlock ka a → inLogBlock kb b → b ≤ 2 * C * a →
      2 * C < ka → ¬ ka < kb := by
    intro a b ka kb ha hb hba hka hlt
    have h1 := block_sep_nat ha hb hlt
    have h2 : a * (2 * C + 1) ≤ a * ka * (ka + 1) := by
      calc a * (2 * C + 1) ≤ a * ka := Nat.mul_le_mul_left _ hka
        _ = a * ka * 1 := by ring
        _ ≤ a * ka * (ka + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  rcases lt_trichotomy kx ky with hlt | heq | hgt
  · exact absurd hlt (key hx hy hxy hkx)
  · exact heq
  · exact absurd hgt (key hy hx hyx hky)

/-! ### 3. Periodic Harmonic Discrepancy on `J` Subintervals (`lem_perblock`) -/

private lemma sum_Ico_mod_nat (φ : ℕ → ℝ) (k c : ℕ) :
    ∑ n ∈ Finset.Ico c (c + k), φ (n % k) = ∑ r ∈ Finset.range k, φ r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  induction c with
  | zero =>
    rw [zero_add, ← Finset.range_eq_Ico]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
  | succ c ih =>
    rw [← ih, Finset.sum_eq_sum_Ico_succ_bot (by omega : c < c + k),
      show c + 1 + k = c + k + 1 by ring, Finset.sum_Ico_succ_top (by omega : c + 1 ≤ c + k),
      Nat.add_mod_right]
    ring

private lemma abs_sum_period_nat {k : ℕ} {φ : ℕ → ℝ} (hφ : ∀ r : ℕ, |φ r| ≤ 1)
    (h0 : ∑ r ∈ Finset.range k, φ r = 0) {c : ℕ} (hc : 1 ≤ c) :
    |∑ n ∈ Finset.Ico c (c + k), φ (n % k) * (1 / (n : ℝ))| ≤
      (k : ℝ) * (1 / (c : ℝ) - 1 / ((c : ℝ) + (k : ℝ))) := by
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have e : ∑ n ∈ Finset.Ico c (c + k), φ (n % k) * (1 / (n : ℝ)) =
      ∑ n ∈ Finset.Ico c (c + k), φ (n % k) * (1 / (n : ℝ) - 1 / (c : ℝ)) := by
    have hzero : ∑ n ∈ Finset.Ico c (c + k), φ (n % k) * (1 / (c : ℝ)) = 0 := by
      rw [← Finset.sum_mul, sum_Ico_mod_nat, h0, zero_mul]
    rw [← sub_zero (∑ n ∈ Finset.Ico c (c + k), φ (n % k) * (1 / (n : ℝ))), ← hzero,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ n ∈ Finset.Ico c (c + k),
      |φ (n % k) * (1 / (n : ℝ) - 1 / (c : ℝ))| ≤ 1 / (c : ℝ) - 1 / ((c : ℝ) + (k : ℝ)) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    have h1' : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have h2' : (n : ℝ) < (c : ℝ) + (k : ℝ) := by exact_mod_cast h2
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [abs_mul]
    have i1 : 1 / (n : ℝ) ≤ 1 / (c : ℝ) := one_div_le_one_div_of_le hc' h1'
    have i2 : 1 / ((c : ℝ) + (k : ℝ)) < 1 / (n : ℝ) := one_div_lt_one_div_of_lt hn0 h2'
    have habs : |1 / (n : ℝ) - 1 / (c : ℝ)| = 1 / (c : ℝ) - 1 / (n : ℝ) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs]
    nlinarith [hφ (n % k), abs_nonneg (φ (n % k))]
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [Nat.card_Ico, nsmul_eq_mul, show c + k - c = k by omega]

private lemma abs_sum_periods_nat {k : ℕ} {φ : ℕ → ℝ} (hφ : ∀ r : ℕ, |φ r| ≤ 1)
    (h0 : ∑ r ∈ Finset.range k, φ r = 0) (q : ℕ) :
    ∀ c : ℕ, 1 ≤ c →
      |∑ n ∈ Finset.Ico c (c + q * k), φ (n % k) * (1 / (n : ℝ))| ≤
        (k : ℝ) * (1 / (c : ℝ) - 1 / ((c : ℝ) + (q : ℝ) * (k : ℝ))) := by
  induction q with
  | zero =>
    intro c _
    simp
  | succ q ih =>
    intro c hc
    rw [← Finset.sum_Ico_consecutive _ (by omega : c ≤ c + k)
      (by nlinarith : c + k ≤ c + (q + 1) * k),
      show c + (q + 1) * k = c + k + q * k by ring]
    refine (abs_add_le _ _).trans ?_
    have e1 := abs_sum_period_nat hφ h0 hc
    have e2 := ih (c + k) (by omega)
    push_cast at e1 e2 ⊢
    rw [show (c : ℝ) + ((q : ℝ) + 1) * (k : ℝ) = (c : ℝ) + (k : ℝ) + (q : ℝ) * (k : ℝ) by ring]
    linarith

private lemma abs_sum_mod_le_nat {k : ℕ} {φ : ℕ → ℝ} (hk : 1 ≤ k) (hφ : ∀ r : ℕ, |φ r| ≤ 1)
    (h0 : ∑ r ∈ Finset.range k, φ r = 0) {c d : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d) :
    |∑ n ∈ Finset.Ico c d, φ (n % k) * (1 / (n : ℝ))| ≤ 2 * (k : ℝ) / (c : ℝ) := by
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  set q := (d - c) / k
  have hqk : q * k ≤ d - c := Nat.div_mul_le_self _ _
  have hrem : d - (c + q * k) < k := by
    have hlt := Nat.lt_div_mul_add (a := d - c) (by omega : 0 < k)
    change d - c < q * k + k at hlt
    omega
  rw [← Finset.sum_Ico_consecutive _ (by omega : c ≤ c + q * k) (by omega : c + q * k ≤ d)]
  refine (abs_add_le _ _).trans ?_
  have e1 := abs_sum_periods_nat hφ h0 q c hc
  have e1' : (k : ℝ) * (1 / (c : ℝ) - 1 / ((c : ℝ) + (q : ℝ) * (k : ℝ))) ≤ (k : ℝ) / (c : ℝ) := by
    have hnn : (0 : ℝ) ≤ 1 / ((c : ℝ) + (q : ℝ) * (k : ℝ)) := by positivity
    rw [mul_sub, mul_one_div]
    linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ)) hnn]
  have e2 : |∑ n ∈ Finset.Ico (c + q * k) d, φ (n % k) * (1 / (n : ℝ))| ≤ (k : ℝ) / (c : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ n ∈ Finset.Ico (c + q * k) d, |φ (n % k) * (1 / (n : ℝ))| ≤ 1 / (c : ℝ) := by
      intro n hn
      have hcn : c ≤ n := by
        obtain ⟨h1, -⟩ := Finset.mem_Ico.mp hn
        omega
      have h1' : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
      have i1 : 1 / (n : ℝ) ≤ 1 / (c : ℝ) := one_div_le_one_div_of_le hc' h1'
      nlinarith [hφ (n % k), abs_nonneg (φ (n % k)), (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul, mul_one_div]
    gcongr
  have htwo : 2 * (k : ℝ) / (c : ℝ) = (k : ℝ) / (c : ℝ) + (k : ℝ) / (c : ℝ) := by ring
  linarith

private lemma single_int_Ico_perblock {k : ℕ} (hk : 1 ≤ k) {R : Finset ℕ}
    (hR : R ⊆ Finset.range k) {P : ℝ} (hP : 1 ≤ P) {a b : ℤ} (hPa : ⌈P⌉ ≤ a) (hab : a ≤ b) :
    |∑ n ∈ (Finset.Ico a b).filter (fun n : ℤ ↦ (n % (k : ℤ)).toNat ∈ R), (1 : ℝ) / (n : ℝ) -
      ((R.card : ℝ) / (k : ℝ)) * ∑ n ∈ Finset.Ico a b, (1 : ℝ) / (n : ℝ)| ≤
      2 * (k : ℝ) / P := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hP_pos : 0 < P := by linarith
  have ha1 : (1 : ℤ) ≤ a := by
    have hPa_r : (⌈P⌉ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hPa
    have h1a_r : (1 : ℝ) ≤ (a : ℝ) := by linarith [Int.le_ceil P]
    exact_mod_cast h1a_r
  set c : ℕ := a.toNat
  set d : ℕ := b.toNat
  have hca : (c : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hdb : (d : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hc1 : 1 ≤ c := by omega
  have hcd : c ≤ d := by omega
  have hPc : P ≤ (c : ℝ) := by
    have hceil : P ≤ (⌈P⌉ : ℝ) := Int.le_ceil P
    have hac : (⌈P⌉ : ℝ) ≤ (c : ℝ) := by exact_mod_cast (hca.symm ▸ hPa)
    exact hceil.trans hac
  have hsum_all : ∑ n ∈ Finset.Ico a b, (1 : ℝ) / (n : ℝ) =
      ∑ m ∈ Finset.Ico c d, (1 : ℝ) / (m : ℝ) := by
    refine Finset.sum_nbij' Int.toNat Nat.cast ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_Ico.mp hz
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro z hz
      obtain ⟨hz1, -⟩ := Finset.mem_Ico.mp hz
      exact Int.toNat_of_nonneg (by omega)
    · intro m _
      exact Int.toNat_natCast m
    · intro z hz
      obtain ⟨hz1, -⟩ := Finset.mem_Ico.mp hz
      have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
      rw [hcast]
  have hsum_filt :
      ∑ n ∈ (Finset.Ico a b).filter (fun n : ℤ ↦ (n % (k : ℤ)).toNat ∈ R), (1 : ℝ) / (n : ℝ) =
        ∑ m ∈ (Finset.Ico c d).filter (fun m : ℕ ↦ m % k ∈ R), (1 : ℝ) / (m : ℝ) := by
    refine Finset.sum_nbij' Int.toNat Nat.cast ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz_mem, hz_mod⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_Ico.mp hz_mem
      have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
      have hmod_eq : z.toNat % k = (z % (k : ℤ)).toNat := by
        conv_rhs => rw [← hz_eq, ← Int.natCast_emod, Int.toNat_natCast]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hmod_eq ▸ hz_mod⟩
    · intro m hm
      obtain ⟨hm_mem, hm_mod⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm_mem
      have hmod_eq : (((m : ℤ) % (k : ℤ)).toNat) = m % k := by
        rw [← Int.natCast_emod, Int.toNat_natCast]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hmod_eq ▸ hm_mod⟩
    · intro z hz
      obtain ⟨hz1, -⟩ := Finset.mem_Ico.mp (Finset.mem_of_mem_filter z hz)
      exact Int.toNat_of_nonneg (by omega)
    · intro m _
      exact Int.toNat_natCast m
    · intro z hz
      obtain ⟨hz1, -⟩ := Finset.mem_Ico.mp (Finset.mem_of_mem_filter z hz)
      have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
      rw [hcast]
  rw [hsum_filt, hsum_all]
  set ρ : ℝ := (R.card : ℝ) / (k : ℝ)
  set φ : ℕ → ℝ := fun r ↦ (if r ∈ R then 1 else 0) - ρ
  have hRk : R.card ≤ k := (Finset.card_le_card hR).trans (Finset.card_range k).le
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hRk)
  have hφ1 : ∀ r : ℕ, |φ r| ≤ 1 := by
    intro r
    dsimp only [φ]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hφ0 : ∑ r ∈ Finset.range k, φ r = 0 := by
    dsimp only [φ]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hR]
    dsimp only [ρ]
    field_simp
    ring
  have hrew : ∑ m ∈ (Finset.Ico c d).filter (fun m : ℕ ↦ m % k ∈ R), (1 : ℝ) / (m : ℝ) -
      ρ * ∑ m ∈ Finset.Ico c d, (1 : ℝ) / (m : ℝ) =
      ∑ m ∈ Finset.Ico c d, φ (m % k) * (1 / (m : ℝ)) := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [φ]
    split_ifs <;> ring
  rw [hrew]
  refine (abs_sum_mod_le_nat hk hφ1 hφ0 hc1 hcd).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hP_pos hPc

/-- Full `J`-subinterval periodic harmonic discrepancy bound (`lem_perblock`, Subsection 9.2):
let `k ≥ 1`, `R ⊆ {0, ..., k - 1}`, `1 ≤ P < Q`, and let `I : Fin J → Set ℝ` be a pairwise
disjoint partition of `[P, Q)` into `J` intervals (`Set.OrdConnected`) on each of which
`g : ℤ → ℝ` takes a constant value in `{0, 1}`. Then
`|∑_{P ≤ n < Q, n mod k ∈ R} g(n)/n - (|R|/k) ∑_{P ≤ n < Q} g(n)/n| ≤ 2 J k / P`. -/
theorem lem_perblock {k : ℕ} (hk : 1 ≤ k) {R : Finset ℕ} (hR : R ⊆ Finset.range k)
    {P Q : ℝ} (hP : 1 ≤ P) (_hPQ : P < Q) {J : ℕ} {I : Fin J → Set ℝ}
    (hOrd : ∀ j : Fin J, (I j).OrdConnected)
    (hDisj : Pairwise fun i j ↦ Disjoint (I i) (I j))
    (hCov : (⋃ j : Fin J, I j) = Set.Ico P Q)
    {g : ℤ → ℝ}
    (hg : ∀ j : Fin J, ∃ v : ℝ, (v = 0 ∨ v = 1) ∧ ∀ n : ℤ, (n : ℝ) ∈ I j → g n = v) :
    |∑ n ∈ (Finset.Ico ⌈P⌉ ⌈Q⌉).filter (fun n : ℤ ↦ (n % (k : ℤ)).toNat ∈ R), g n / (n : ℝ) -
      ((R.card : ℝ) / (k : ℝ)) * ∑ n ∈ Finset.Ico ⌈P⌉ ⌈Q⌉, g n / (n : ℝ)| ≤
      2 * (J : ℝ) * (k : ℝ) / P := by
  classical
  set S : Finset ℤ := Finset.Ico ⌈P⌉ ⌈Q⌉
  let Sj : Fin J → Finset ℤ := fun j ↦ S.filter fun n : ℤ ↦ (n : ℝ) ∈ I j
  have hmem_S : ∀ n : ℤ, n ∈ S ↔ (n : ℝ) ∈ Set.Ico P Q := by
    intro n
    simp only [S, Finset.mem_Ico, Set.mem_Ico, Int.ceil_le, Int.lt_ceil]
  have hbiU : (Finset.univ : Finset (Fin J)).biUnion Sj = S := by
    ext n
    simp only [Sj, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hnS, -⟩
      exact hnS
    · intro hnS
      have hnIco : (n : ℝ) ∈ ⋃ j : Fin J, I j := hCov.symm ▸ (hmem_S n).mp hnS
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hnIco
      exact ⟨j, hnS, hj⟩
  have hSj_disj : ((Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint Sj := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro n hni hnj
    have hi : (n : ℝ) ∈ I i := (Finset.mem_filter.mp hni).2
    have hj : (n : ℝ) ∈ I j := (Finset.mem_filter.mp hnj).2
    exact Set.disjoint_left.mp (hDisj hij) hi hj
  let p : ℤ → Prop := fun n ↦ (n % (k : ℤ)).toNat ∈ R
  have hSj_filt_disj :
      ((Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint
        (fun j ↦ (Sj j).filter p) := by
    intro i hi j hj hij
    exact (hSj_disj hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_full : ∑ n ∈ S, g n / (n : ℝ) = ∑ j : Fin J, ∑ n ∈ Sj j, g n / (n : ℝ) := by
    rw [← hbiU, Finset.sum_biUnion hSj_disj]
  have hsum_p : ∑ n ∈ S.filter p, g n / (n : ℝ) =
      ∑ j : Fin J, ∑ n ∈ (Sj j).filter p, g n / (n : ℝ) := by
    rw [← hbiU, Finset.filter_biUnion, Finset.sum_biUnion hSj_filt_disj]
  rw [hsum_p, hsum_full, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpiece : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      |∑ n ∈ (Sj j).filter p, g n / (n : ℝ) -
        ((R.card : ℝ) / (k : ℝ)) * ∑ n ∈ Sj j, g n / (n : ℝ)| ≤ 2 * (k : ℝ) / P := by
    intro j _
    obtain ⟨v, hv01, hgv⟩ := hg j
    have hg_eq : ∀ n ∈ Sj j, g n / (n : ℝ) = v * ((1 : ℝ) / (n : ℝ)) := by
      intro n hn
      rw [hgv n (Finset.mem_filter.mp hn).2]
      ring
    have hg_eq_p : ∀ n ∈ (Sj j).filter p, g n / (n : ℝ) = v * ((1 : ℝ) / (n : ℝ)) :=
      fun n hn ↦ hg_eq n (Finset.mem_of_mem_filter n hn)
    rw [Finset.sum_congr rfl hg_eq_p, Finset.sum_congr rfl hg_eq, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rcases hv01 with rfl | rfl
    · simp only [zero_mul, mul_zero, sub_self, abs_zero]
      have hP0 : 0 < P := by linarith
      positivity
    · simp only [one_mul]
      rcases (Sj j).eq_empty_or_nonempty with hempty | hne
      · rw [hempty]
        simp only [Finset.filter_empty, Finset.sum_empty, mul_zero, sub_self, abs_zero]
        have hP0 : 0 < P := by linarith
        positivity
      · set a : ℤ := (Sj j).min' hne
        set b : ℤ := (Sj j).max' hne + 1
        have hSj_eq : Sj j = Finset.Ico a b := by
          ext n
          rw [Finset.mem_Ico]
          constructor
          · intro hn
            exact ⟨Finset.min'_le _ _ hn, Int.lt_add_one_iff.mpr (Finset.le_max' _ _ hn)⟩
          · rintro ⟨han, hnb⟩
            have ha_mem : a ∈ Sj j := Finset.min'_mem _ hne
            have hm_mem : (Sj j).max' hne ∈ Sj j := Finset.max'_mem _ hne
            have haS : a ∈ S := (Finset.mem_filter.mp ha_mem).1
            have hmS : (Sj j).max' hne ∈ S := (Finset.mem_filter.mp hm_mem).1
            have hn_le_m : n ≤ (Sj j).max' hne := Int.lt_add_one_iff.mp hnb
            have hnS : n ∈ S := Finset.mem_Ico.mpr
              ⟨(Finset.mem_Ico.mp haS).1.trans han, hn_le_m.trans_lt (Finset.mem_Ico.mp hmS).2⟩
            have hnI : (n : ℝ) ∈ I j := (hOrd j).out
              (Finset.mem_filter.mp ha_mem).2 (Finset.mem_filter.mp hm_mem).2
              ⟨by exact_mod_cast han, by exact_mod_cast hn_le_m⟩
            exact Finset.mem_filter.mpr ⟨hnS, hnI⟩
        have hPa : ⌈P⌉ ≤ a := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1).1
        have hab : a ≤ b := by
          have hle := Finset.min'_le (Sj j) ((Sj j).max' hne) (Finset.max'_mem _ hne)
          change a ≤ (Sj j).max' hne at hle
          omega
        rw [hSj_eq]
        exact single_int_Ico_perblock hk hR hP hPa hab
  refine (Finset.sum_le_card_nsmul _ _ _ hpiece).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Endpoint-partition specialization of `lem_perblock`: if `P = pts 0 ≤ pts 1 ≤ ... ≤ pts J = Q`
partitions `[P, Q)` into `J` consecutive half-open subintervals `[pts j, pts (j + 1))` on each of
which `g` takes a constant value in `{0, 1}`, the same bound `2 J k / P` holds. -/
theorem lem_perblock_subintervals {k : ℕ} (hk : 1 ≤ k) {R : Finset ℕ}
    (hR : R ⊆ Finset.range k) {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P < Q) {J : ℕ}
    {pts : ℕ → ℝ} (h0 : pts 0 = P) (hJ : pts J = Q) (hmono : ∀ j < J, pts j ≤ pts (j + 1))
    {g : ℤ → ℝ}
    (hg : ∀ j < J, ∃ v : ℝ, (v = 0 ∨ v = 1) ∧
      ∀ n : ℤ, pts j ≤ (n : ℝ) → (n : ℝ) < pts (j + 1) → g n = v) :
    |∑ n ∈ (Finset.Ico ⌈P⌉ ⌈Q⌉).filter (fun n : ℤ ↦ (n % (k : ℤ)).toNat ∈ R), g n / (n : ℝ) -
      ((R.card : ℝ) / (k : ℝ)) * ∑ n ∈ Finset.Ico ⌈P⌉ ⌈Q⌉, g n / (n : ℝ)| ≤
      2 * (J : ℝ) * (k : ℝ) / P := by
  have hpts_le : ∀ {a b : ℕ}, a ≤ b → b ≤ J → pts a ≤ pts b := by
    intro a b hab hbJ
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hmono b (by omega))
  let I : Fin J → Set ℝ := fun j ↦ Set.Ico (pts j.1) (pts (j.1 + 1))
  have hDisj : Pairwise fun i j ↦ Disjoint (I i) (I j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle := hpts_le (show i.1 + 1 ≤ j.1 by omega) (by omega)
      linarith [hxi.2, hxj.1]
    · have hle := hpts_le (show j.1 + 1 ≤ i.1 by omega) (by omega)
      linarith [hxj.2, hxi.1]
  have hCov : (⋃ j : Fin J, I j) = Set.Ico P Q := by
    have haux : ∀ m ≤ J, (⋃ j : Fin m, Set.Ico (pts j.1) (pts (j.1 + 1))) =
        Set.Ico (pts 0) (pts m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        ext x
        have h0m : pts 0 ≤ pts m := hpts_le (Nat.zero_le m) (by omega)
        have hmm1 : pts m ≤ pts (m + 1) := hmono m (by omega)
        simp only [Set.mem_iUnion, Set.mem_Ico]
        constructor
        · rintro ⟨j, hxj1, hxj2⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.2) with hj_eq | hj_lt
          · rw [hj_eq] at hxj1 hxj2
            exact ⟨by linarith, hxj2⟩
          · have hmem : x ∈ ⋃ i : Fin m, Set.Ico (pts i.1) (pts (i.1 + 1)) :=
              Set.mem_iUnion.mpr ⟨⟨j.1, hj_lt⟩, hxj1, hxj2⟩
            rw [ih (by omega)] at hmem
            exact ⟨hmem.1, by linarith [hmem.2]⟩
        · rintro ⟨hx1, hx2⟩
          rcases lt_or_ge x (pts m) with hlt | hge
          · have hmem : x ∈ ⋃ i : Fin m, Set.Ico (pts i.1) (pts (i.1 + 1)) := by
              rw [ih (by omega)]
              exact ⟨hx1, hlt⟩
            obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.mp hmem
            exact ⟨⟨i.1, by omega⟩, hi1, hi2⟩
          · exact ⟨⟨m, by omega⟩, hge, hx2⟩
    simpa [I, h0, hJ] using haux J le_rfl
  exact lem_perblock hk hR hP hPQ (fun _ ↦ Set.ordConnected_Ico) hDisj hCov
    (fun j ↦ by
      obtain ⟨v, hv, hjv⟩ := hg j.1 j.2
      exact ⟨v, hv, fun n hn ↦ hjv n hn.1 hn.2⟩)

/-! ### 4. Sumset Avoidance (`thm_323` Part (b)) -/

/-- Quantitative finiteness claim of `thm_323` part (b): for `η > 0`, `ℓ, m ≥ 1`, `t : ℤ`, and
`c : ℕ`, only finitely many `b : ℕ` satisfy `ℓ b + m c + t`, `ℓ c + m b + t`, and
`(ℓ + m) b + t ∈ (↑) '' logAvoidSet η`. -/
theorem thm_323_finite_bad {η : ℝ} (hη : 0 < η) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (t : ℤ) (c : ℕ) :
    {b : ℕ |
      ((ℓ : ℤ) * (b : ℤ) + (m : ℤ) * (c : ℤ) + t) ∈ ((↑) : ℕ → ℤ) '' logAvoidSet η ∧
      ((ℓ : ℤ) * (c : ℤ) + (m : ℤ) * (b : ℤ) + t) ∈ ((↑) : ℕ → ℤ) '' logAvoidSet η ∧
      (((ℓ : ℤ) + (m : ℤ)) * (b : ℤ) + t) ∈ ((↑) : ℕ → ℤ) '' logAvoidSet η}.Finite := by
  set s : ℤ := ((ℓ : ℤ) + (m : ℤ)) * (c : ℤ) + t
  set C : ℕ := ℓ + m + 1
  set K : ℕ := ⌈|(s : ℝ)| / η⌉₊ + 2 * C
  obtain ⟨TK, hTK_eq⟩ : ∃ TK : ℕ, TK = towerTwo (K + 1) := ⟨towerTwo (K + 1), rfl⟩
  set b₀ : ℕ := 2 * (t.natAbs + (ℓ + m) * c) + 2 * TK
  refine (Set.finite_Iio b₀).subset fun b hb ↦ ?_
  rw [Set.mem_Iio]
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨nu, hu, eu⟩, ⟨nv, hv, ev⟩, ⟨nw, hw, ew⟩⟩ := hb
  obtain ⟨ku, hku, ru⟩ := mem_logAvoidSet_iff.mp hu
  obtain ⟨kv, hkv, rv⟩ := mem_logAvoidSet_iff.mp hv
  obtain ⟨kw, hkw, rw'⟩ := mem_logAvoidSet_iff.mp hw
  have hb' : (2 * (t.natAbs + (ℓ + m) * c) + 2 * TK : ℤ) ≤ (b : ℤ) := by exact_mod_cast hlt
  have hta : |t| = (t.natAbs : ℤ) := Int.abs_eq_natAbs t
  have ht1 := neg_abs_le t
  have ht2 := le_abs_self t
  have hbℓ : (b : ℤ) ≤ (ℓ : ℤ) * (b : ℤ) := by
    have hℓ' : (1 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
    nlinarith [(Nat.cast_nonneg b : (0 : ℤ) ≤ (b : ℤ))]
  have hbm : (b : ℤ) ≤ (m : ℤ) * (b : ℤ) := by
    have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith [(Nat.cast_nonneg b : (0 : ℤ) ≤ (b : ℤ))]
  have hmc : (0 : ℤ) ≤ (m : ℤ) * (c : ℤ) := by positivity
  have hℓc : (0 : ℤ) ≤ (ℓ : ℤ) * (c : ℤ) := by positivity
  have hlmc : ((ℓ : ℤ) + (m : ℤ)) * (c : ℤ) = (ℓ : ℤ) * (c : ℤ) + (m : ℤ) * (c : ℤ) := by ring
  have hTK_nn : (0 : ℤ) ≤ (TK : ℤ) := by positivity
  push_cast at hb'
  have hCb : ((C * b : ℕ) : ℤ) = (ℓ : ℤ) * (b : ℤ) + (m : ℤ) * (b : ℤ) + (b : ℤ) := by
    dsimp only [C]
    push_cast
    ring
  have bnds : ∀ n : ℕ,
      (n : ℤ) = (ℓ : ℤ) * (b : ℤ) + (m : ℤ) * (c : ℤ) + t ∨
      (n : ℤ) = (ℓ : ℤ) * (c : ℤ) + (m : ℤ) * (b : ℤ) + t ∨
      (n : ℤ) = (ℓ : ℤ) * (b : ℤ) + (m : ℤ) * (b : ℤ) + t →
      b ≤ 2 * n ∧ n ≤ C * b ∧ towerTwo (K + 1) ≤ n := by
    intro n hn
    have h1 : (b : ℤ) ≤ 2 * (n : ℤ) ∧ (n : ℤ) ≤ ((C * b : ℕ) : ℤ) ∧ (TK : ℤ) ≤ (n : ℤ) := by
      rw [hCb]
      rcases hn with e | e | e <;> rw [e] <;> exact ⟨by linarith, by linarith, by linarith⟩
    rw [← hTK_eq]
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2.1, by exact_mod_cast h1.2.2⟩
  obtain ⟨u1, u2, u3⟩ := bnds nu (Or.inl eu)
  obtain ⟨v1, v2, v3⟩ := bnds nv (Or.inr (Or.inl ev))
  obtain ⟨w1, w2, w3⟩ := bnds nw (Or.inr (Or.inr (by rw [ew]; ring)))
  have gu := block_ge_of_towerTwo hku u3
  have gv := block_ge_of_towerTwo hkv v3
  have gw := block_ge_of_towerTwo hkw w3
  have ratio : ∀ {x y : ℕ}, b ≤ 2 * x → y ≤ C * b → y ≤ 2 * C * x := by
    intro x y h1 h2
    calc y ≤ C * b := h2
      _ ≤ C * (2 * x) := Nat.mul_le_mul_left _ h1
      _ = 2 * C * x := by ring
  have euv : ku = kv := same_logBlock hku hkv (ratio u1 v2) (ratio v1 u2) (by omega) (by omega)
  have euw : ku = kw := same_logBlock hku hkw (ratio u1 w2) (ratio w1 u2) (by omega) (by omega)
  subst euv euw
  have hsk : |(s : ℝ)| < η * (ku : ℝ) := by
    have h1 : |(s : ℝ)| / η ≤ (⌈|(s : ℝ)| / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈|(s : ℝ)| / η⌉₊ : ℝ) < (ku : ℝ) := by
      exact_mod_cast (by omega : ⌈|(s : ℝ)| / η⌉₊ < ku)
    rw [div_le_iff₀ hη] at h1
    nlinarith
  refine lem_sumfree hku.1 ru rv rw' hsk ?_
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  have duv : (nu : ℤ) + (nv : ℤ) - (nw : ℤ) = s := by
    rw [eu, ev, ew]
    dsimp only [s]
    ring
  refine ⟨-(((nu / ku : ℕ) : ℤ) + ((nv / ku : ℕ) : ℤ) - ((nw / ku : ℕ) : ℤ)), ?_⟩
  have m1' : ((nu % ku : ℕ) : ℤ) + (ku : ℤ) * ((nu / ku : ℕ) : ℤ) = (nu : ℤ) := by
    exact_mod_cast Nat.mod_add_div nu ku
  have m2' : ((nv % ku : ℕ) : ℤ) + (ku : ℤ) * ((nv / ku : ℕ) : ℤ) = (nv : ℤ) := by
    exact_mod_cast Nat.mod_add_div nv ku
  have m3' : ((nw % ku : ℕ) : ℤ) + (ku : ℤ) * ((nw / ku : ℕ) : ℤ) = (nw : ℤ) := by
    exact_mod_cast Nat.mod_add_div nw ku
  rw [← duv]
  linear_combination m1' + m2' - m3'

/-- Avoidance of unrestricted linear translated sumsets (`thm_323` part (b)): for `η > 0`,
`ℓ, m ≥ 1`, `t : ℤ`, and any infinite `B ⊆ ℕ`, `ℓ B + m B + t` is not contained in
`logAvoidSet η`. -/
theorem thm_323_avoid {η : ℝ} (hη : 0 < η) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (t : ℤ)
    {B : Set ℕ} (hB : B.Infinite) :
    ¬ (linearTranslatedSumset ℓ m B t ⊆ ((↑) : ℕ → ℤ) '' logAvoidSet η) := by
  intro hsub
  obtain ⟨c, hc⟩ := hB.nonempty
  obtain ⟨b, hbB, hbF⟩ := (hB.sdiff (thm_323_finite_bad hη hℓ hm t c)).nonempty
  refine hbF ⟨hsub ⟨b, hbB, c, hc, rfl⟩, hsub ⟨c, hc, b, hbB, rfl⟩, hsub ⟨b, hbB, b, hbB, ?_⟩⟩
  ring

/-! ### 5. Logarithmic Density (`thm_323` Part (a)) and Negative Answer to Question 3.23 -/

private noncomputable def harmIco (a b : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico a b, (1 : ℝ) / (n : ℝ)

private lemma sum_Icc_eq_harmonic_real (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp only [one_div]

private lemma harmIco_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    harmIco a b ≤ 1 + Real.log (b : ℝ) - Real.log (a : ℝ) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e : harmIco (a' + 1) (b' + 1) = (harmonic b' : ℝ) - (harmonic a' : ℝ) := by
    rw [← sum_Icc_eq_harmonic_real, ← sum_Icc_eq_harmonic_real, harmIco,
      ← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ a' + 1) (by omega : a' + 1 ≤ b' + 1)]
    ring
  rw [e]
  have h1 := harmonic_le_one_add_log b'
  have h2 := log_add_one_le_harmonic a'
  have h3 : Real.log (b' : ℝ) ≤ Real.log ((b' + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos b' with rfl | h0
    · simp
    · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
  linarith

private lemma harmIco_mono {a b b' : ℕ} (hbb : b ≤ b') : harmIco a b ≤ harmIco a b' :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hn ↦ Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2.trans_le hbb⟩)
    fun _ _ _ ↦ by positivity

private lemma card_middleResidues {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) {k : ℕ} (hk : 1 ≤ k) :
    |((middleResidues η k).card : ℝ) - (k : ℝ) * (1 / 3 - 2 * η)| ≤ 1 := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set α : ℝ := (k : ℝ) * (1 / 3 + η) with hα
  set β : ℝ := (k : ℝ) * (2 / 3 - η) with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := mul_nonneg hk'.le (by linarith)
  have hβk : β < (k : ℝ) := by rw [hβ]; nlinarith
  have hαβ : α < β := by rw [hα, hβ]; nlinarith
  have key : middleResidues η k = Finset.Ioo ⌊α⌋₊ ⌈β⌉₊ := by
    ext s
    rw [mem_middleResidues_iff, Finset.mem_Ioo, lt_div_iff₀ hk', div_lt_iff₀ hk',
      Nat.floor_lt hα0, Nat.lt_ceil]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨by rw [hα]; linarith, by rw [hβ]; linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by rw [hα] at h1; linarith, by rw [hβ] at h2; linarith⟩
      exact_mod_cast (show (s : ℝ) < (k : ℝ) by linarith)
  rw [key, Nat.card_Ioo]
  have f1 := Nat.floor_le hα0
  have f2 := Nat.lt_floor_add_one α
  have c1 := Nat.le_ceil β
  have c2 := Nat.ceil_lt_add_one hβ0
  have hlt : ⌊α⌋₊ < ⌈β⌉₊ := by exact_mod_cast (show (⌊α⌋₊ : ℝ) < (⌈β⌉₊ : ℝ) by linarith)
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  have e : (k : ℝ) * (1 / 3 - 2 * η) = β - α := by
    rw [hα, hβ]
    ring
  rw [e, abs_le]
  constructor <;> linarith

private noncomputable def muAvoid (η : ℝ) : ℝ :=
  1 / 3 - 2 * η

private noncomputable def ddAvoid (η : ℝ) (n : ℕ) : ℝ :=
  (logAvoidSet η).indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n - muAvoid η * (1 / (n : ℝ))

private noncomputable def logBlockCeil (k : ℕ) : ℕ :=
  ⌈logBlockEnd k⌉₊

private lemma abs_ddAvoid_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) (n : ℕ) :
    |ddAvoid η n| ≤ 1 / (n : ℝ) := by
  have hx : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hμ0 : 0 < muAvoid η := by unfold muAvoid; linarith
  have hμ1 : muAvoid η < 1 := by unfold muAvoid; linarith
  unfold ddAvoid
  by_cases hn : n ∈ logAvoidSet η
  · rw [Set.indicator_of_mem hn, abs_le]
    constructor <;> nlinarith
  · rw [Set.indicator_of_notMem hn, abs_le]
    constructor <;> nlinarith

private lemma log_towerTwo (k : ℕ) : Real.log (towerTwo k : ℝ) = (2 : ℝ) ^ k * Real.log 2 := by
  rw [towerTwo_def]
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

private lemma logBlockEnd_pos {k : ℕ} (hk : 1 ≤ k) : 0 < logBlockEnd k := by
  rw [logBlockEnd_def]
  have hT : (0 : ℝ) < (towerTwo (k + 1) : ℝ) := by exact_mod_cast towerTwo_pos (k + 1)
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

private lemma block_sum_ddAvoid {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) {k : ℕ} (hk : 1 ≤ k)
    {b : ℕ} (hb : b ≤ logBlockCeil k) :
    |∑ n ∈ Finset.Ico (logBlockStart k) b, ddAvoid η n| ≤
      2 * (k : ℝ) / (logBlockStart k : ℝ) + harmIco (logBlockStart k) b / (k : ℝ) := by
  classical
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set ρ : ℝ := ((middleResidues η k).card : ℝ) / (k : ℝ)
  set φ : ℕ → ℝ := fun r ↦ (if r ∈ middleResidues η k then 1 else 0) - ρ
  have hRsub : middleResidues η k ⊆ Finset.range k := by
    intro s hs
    exact Finset.mem_range.mpr (mem_middleResidues_iff.mp hs).1
  have hRk : (middleResidues η k).card ≤ k :=
    (Finset.card_le_card hRsub).trans (Finset.card_range k).le
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one hk').mpr (by exact_mod_cast hRk)
  have hφ1 : ∀ r : ℕ, |φ r| ≤ 1 := by
    intro r
    dsimp only [φ]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hφ0 : ∑ r ∈ Finset.range k, φ r = 0 := by
    dsimp only [φ]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hRsub]
    dsimp only [ρ]
    field_simp
    ring
  have hdd : ∀ n ∈ Finset.Ico (logBlockStart k) b,
      ddAvoid η n = φ (n % k) * (1 / (n : ℝ)) + (ρ - muAvoid η) * (1 / (n : ℝ)) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    have hblk : inLogBlock k n := ⟨hk, h1, Nat.lt_ceil.mp (lt_of_lt_of_le h2 hb)⟩
    have hmem : n ∈ logAvoidSet η ↔ n % k ∈ middleResidues η k := by
      rw [mem_logAvoidSet_iff]
      constructor
      · rintro ⟨j, hj, hR⟩
        rwa [inLogBlock_unique hblk hj]
      · exact fun hR ↦ ⟨k, hblk, hR⟩
    unfold ddAvoid
    dsimp only [φ]
    by_cases hR : n % k ∈ middleResidues η k
    · rw [Set.indicator_of_mem (hmem.mpr hR)]
      simp only [hR, ↓reduceIte]
      ring
    · rw [Set.indicator_of_notMem (fun h ↦ hR (hmem.mp h))]
      simp only [hR, ↓reduceIte]
      ring
  rw [Finset.sum_congr rfl hdd, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rcases le_or_gt (logBlockStart k) b with hXb | hXb
    · have hXpos : 1 ≤ logBlockStart k := by
        rw [logBlockStart_def]
        exact Nat.mul_pos hk (towerTwo_pos k)
      exact abs_sum_mod_le_nat hk hφ1 hφ0 hXpos hXb
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, abs_zero]
      positivity
  · have hsum_nn : (0 : ℝ) ≤ ∑ n ∈ Finset.Ico (logBlockStart k) b, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [abs_mul, abs_of_nonneg hsum_nn, ← harmIco, div_eq_mul_inv,
      mul_comm (harmIco (logBlockStart k) b)]
    refine mul_le_mul_of_nonneg_right ?_ hsum_nn
    have hc := card_middleResidues hη0 hη1 hk
    have e : ρ - muAvoid η =
        (((middleResidues η k).card : ℝ) - (k : ℝ) * (1 / 3 - 2 * η)) / (k : ℝ) := by
      dsimp only [ρ]
      unfold muAvoid
      field_simp
    rw [e, abs_div, abs_of_pos hk', ← one_div]
    exact div_le_div_of_nonneg_right hc hk'.le

private noncomputable def cbBound (k : ℕ) : ℝ :=
  3 + 4 * (k : ℝ) ^ 2 + (2 : ℝ) ^ k / (k : ℝ)

private lemma cbBound_nonneg (k : ℕ) : 0 ≤ cbBound k := by
  unfold cbBound
  positivity

private lemma piece_ddAvoid {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) {k : ℕ} (hk : 1 ≤ k)
    {g b : ℕ} (hg : 1 ≤ g) (hgX : g ≤ logBlockStart k)
    (hXg : logBlockStart k ≤ 4 * k ^ 2 * g) (hgb : g ≤ b) (hbY : b ≤ logBlockCeil k) :
    |∑ n ∈ Finset.Ico g b, ddAvoid η n| ≤ cbBound k := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hg' : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hT2 : (2 : ℝ) ≤ (towerTwo k : ℝ) := by exact_mod_cast towerTwo_ge_two k
  have hX : (logBlockStart k : ℝ) = (k : ℝ) * (towerTwo k : ℝ) := by
    rw [logBlockStart_def]
    push_cast
    ring
  have hXpos : (0 : ℝ) < (logBlockStart k : ℝ) := by
    rw [hX]
    positivity
  rw [← Finset.sum_Ico_consecutive _ (le_min hgb hgX) (min_le_left b (logBlockStart k))]
  refine (abs_add_le _ _).trans ?_
  have gap : |∑ n ∈ Finset.Ico g (min b (logBlockStart k)), ddAvoid η n| ≤
      4 * (k : ℝ) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ ↦ abs_ddAvoid_le hη0 hη1 n).trans ?_
    refine (harmIco_mono (min_le_right b (logBlockStart k))).trans ?_
    refine (harmIco_le hg hgX).trans ?_
    have h1 : Real.log (logBlockStart k : ℝ) ≤ Real.log (4 * (k : ℝ) ^ 2) + Real.log (g : ℝ) := by
      rw [← Real.log_mul (by positivity) hg'.ne']
      exact Real.log_le_log hXpos (by exact_mod_cast hXg)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * (k : ℝ) ^ 2 by positivity)
    linarith
  have blk : |∑ n ∈ Finset.Ico (min b (logBlockStart k)) b, ddAvoid η n| ≤
      3 + (2 : ℝ) ^ k / (k : ℝ) := by
    rcases le_or_gt b (logBlockStart k) with hbX | hbX
    · rw [min_eq_left hbX, Finset.Ico_self, Finset.sum_empty, abs_zero]
      positivity
    rw [min_eq_right hbX.le]
    refine (block_sum_ddAvoid hη0 hη1 hk hbY).trans ?_
    have e1 : 2 * (k : ℝ) / (logBlockStart k : ℝ) ≤ 1 := by
      rw [hX, div_le_one (by positivity)]
      nlinarith
    have hX1 : 1 ≤ logBlockStart k := by
      rw [logBlockStart_def]
      exact Nat.mul_pos hk (towerTwo_pos k)
    have hb1 : 1 ≤ b := hX1.trans hbX.le
    have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have e2 : harmIco (logBlockStart k) b ≤ 2 + (2 : ℝ) ^ k := by
      refine (harmIco_le hX1 hbX.le).trans ?_
      have hbT : (b : ℝ) ≤ 2 * (towerTwo k : ℝ) * (logBlockStart k : ℝ) := by
        have i1 : (b : ℝ) ≤ (logBlockCeil k : ℝ) := by exact_mod_cast hbY
        have i2 : (logBlockCeil k : ℝ) < logBlockEnd k + 1 :=
          Nat.ceil_lt_add_one (logBlockEnd_pos hk).le
        have i3 : logBlockEnd k ≤ (towerTwo k : ℝ) ^ 2 := by
          rw [logBlockEnd_def, towerTwo_succ]
          push_cast
          exact div_le_self (by positivity) (by exact_mod_cast hk)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hkT : (towerTwo k : ℝ) ^ 2 ≤ (k : ℝ) * (towerTwo k : ℝ) ^ 2 :=
          le_mul_of_one_le_left (by positivity) hk1
        have hT4 : (1 : ℝ) ≤ (towerTwo k : ℝ) ^ 2 := by nlinarith
        rw [hX]
        nlinarith
      have h1 : Real.log (b : ℝ) ≤
          Real.log 2 + Real.log (towerTwo k : ℝ) + Real.log (logBlockStart k : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by positivity), ← Real.log_mul (by positivity) hXpos.ne']
        exact Real.log_le_log hb' hbT
      have hl2 := Real.log_two_lt_d9
      rw [log_towerTwo] at h1
      have hpow_le : (2 : ℝ) ^ k * Real.log 2 ≤ (2 : ℝ) ^ k := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        nlinarith
      linarith
    have e3 : harmIco (logBlockStart k) b / (k : ℝ) ≤ 2 + (2 : ℝ) ^ k / (k : ℝ) := by
      rw [div_le_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne']
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    linarith
  unfold cbBound
  linarith

private lemma logBlockCeil_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ logBlockCeil k :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (logBlockEnd_pos hk)).ne'

private lemma logBlockCeil_le_start {K : ℕ} (hK : 1 ≤ K) :
    logBlockCeil K ≤ logBlockStart (K + 1) := by
  unfold logBlockCeil
  rw [Nat.ceil_le, logBlockEnd_def, div_le_iff₀ (by exact_mod_cast hK), logBlockStart_def]
  push_cast
  have hT : (0 : ℝ) ≤ (towerTwo (K + 1) : ℝ) := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h1 : (1 : ℝ) ≤ ((K : ℝ) + 1) * (K : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hT]

private lemma start_le_logBlockCeil {K : ℕ} (hK : 1 ≤ K) :
    logBlockStart (K + 1) ≤ 4 * (K + 1) ^ 2 * logBlockCeil K := by
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h1 : (logBlockStart (K + 1) : ℝ) = ((K : ℝ) + 1) * (K : ℝ) * logBlockEnd K := by
    rw [logBlockStart_def, logBlockEnd_def]
    push_cast
    field_simp
  have h2 : logBlockEnd K ≤ (logBlockCeil K : ℝ) := Nat.le_ceil _
  have h3 := logBlockEnd_pos hK
  have hle : (logBlockStart (K + 1) : ℝ) ≤ 4 * ((K : ℝ) + 1) ^ 2 * (logBlockCeil K : ℝ) := by
    rw [h1]
    nlinarith
  exact_mod_cast hle

private lemma partial_ddAvoid_bound {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) {K : ℕ}
    (hK : 1 ≤ K) :
    ∀ M : ℕ, 1 ≤ M → M ≤ logBlockCeil K →
      |∑ n ∈ Finset.Ico 1 M, ddAvoid η n| ≤ ∑ k ∈ Finset.Icc 1 K, cbBound k := by
  induction K, hK using Nat.le_induction with
  | base =>
    intro M hM hMY
    rw [Finset.Icc_self, Finset.sum_singleton]
    exact piece_ddAvoid hη0 hη1 le_rfl le_rfl
      (by rw [logBlockStart_def, towerTwo_def]; norm_num)
      (by rw [logBlockStart_def, towerTwo_def]; norm_num) hM hMY
  | succ K hK ih =>
    intro M hM hMY
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases le_or_gt M (logBlockCeil K) with h | h
    · linarith [ih M hM h, cbBound_nonneg (K + 1)]
    · rw [← Finset.sum_Ico_consecutive _ (logBlockCeil_pos hK) h.le]
      refine (abs_add_le _ _).trans
        (add_le_add (ih _ (logBlockCeil_pos hK) le_rfl) ?_)
      exact piece_ddAvoid hη0 hη1 (by omega) (logBlockCeil_pos hK)
        (logBlockCeil_le_start hK) (start_le_logBlockCeil hK) h.le hMY

private lemma sum_pow_div_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k / (k : ℝ) ≤ 4 * (2 : ℝ) ^ K / (K : ℝ) := by
  rcases lt_or_ge K 2 with h | h
  · obtain rfl : K = 1 := by omega
    norm_num
  clear hK
  induction K, h using Nat.le_induction with
  | base => norm_num [Finset.sum_Icc_succ_top]
  | succ K hK ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hK' : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hx : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hstep : 4 * (2 : ℝ) ^ K / (K : ℝ) + (2 : ℝ) ^ (K + 1) / ((K + 1 : ℕ) : ℝ) ≤
        4 * (2 : ℝ) ^ (K + 1) / ((K + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      nlinarith [mul_pos hx (show (0 : ℝ) < (K : ℝ) by positivity)]
    linarith

private lemma sum_cbBound_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, cbBound k ≤
      3 * (K : ℝ) + 4 * (K : ℝ) ^ 3 + 4 * (2 : ℝ) ^ K / (K : ℝ) := by
  unfold cbBound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have h1 : ∑ k ∈ Finset.Icc 1 K, 4 * (k : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ 3 := by
    have hb : ∀ k ∈ Finset.Icc 1 K, 4 * (k : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by
      intro k hk
      have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans (le_of_eq ?_)
    rw [Nat.card_Icc, nsmul_eq_mul]
    push_cast
    ring
  have h2 := sum_pow_div_le hK
  push_cast [show K + 1 - 1 = K by omega]
  linarith

private def towerLevel (N : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 N)

private lemma towerTwo_level_le {N : ℕ} (hN : 2 ≤ N) : towerTwo (towerLevel N) ≤ N := by
  have h1 : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le one_lt_two (by simpa using hN)
  rw [towerTwo_def, towerLevel]
  calc 2 ^ 2 ^ Nat.log 2 (Nat.log 2 N) ≤ 2 ^ Nat.log 2 N :=
        Nat.pow_le_pow_right two_pos (Nat.pow_log_le_self 2 (by omega))
    _ ≤ N := Nat.pow_log_le_self 2 (by omega)

private lemma lt_towerTwo_level (N : ℕ) : N < towerTwo (towerLevel N + 1) := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two N
  have h2 := Nat.lt_pow_succ_log_self one_lt_two (Nat.log 2 N)
  rw [towerTwo_def, towerLevel]
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right two_pos h2)

private lemma tendsto_towerLevel : Tendsto towerLevel atTop atTop :=
  tendsto_atTop.mpr fun m ↦ eventually_atTop.mpr ⟨2 ^ 2 ^ m, fun _ hN ↦
    Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two hN)⟩

private lemma succ_le_towerTwo (k : ℕ) : k + 1 ≤ towerTwo k := by
  rw [towerTwo_def]
  have h1 := Nat.lt_two_pow_self (n := k)
  have h2 := Nat.lt_two_pow_self (n := 2 ^ k)
  omega

private lemma towerTwo_le_logBlockCeil (K : ℕ) :
    towerTwo (K + 1) ≤ logBlockCeil (K + 1) := by
  have h : (towerTwo (K + 1) : ℝ) ≤ logBlockEnd (K + 1) := by
    rw [logBlockEnd_def, le_div_iff₀ (by positivity), towerTwo_succ (K + 1)]
    push_cast
    have hK_le : ((K + 1 : ℕ) : ℝ) ≤ (towerTwo (K + 1) : ℝ) := by
      exact_mod_cast (show K + 1 ≤ towerTwo (K + 1) by have := succ_le_towerTwo (K + 1); omega)
    push_cast at hK_le
    have hT0 : (0 : ℝ) ≤ (towerTwo (K + 1) : ℝ) := by positivity
    nlinarith
  exact_mod_cast h.trans (Nat.le_ceil _)

private noncomputable def errBoundAvoid (K : ℕ) : ℝ :=
  (14 * ((K + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (K + 1) + 8 / ((K + 1 : ℕ) : ℝ)) / Real.log 2

private lemma tendsto_errBoundAvoid : Tendsto errBoundAvoid atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 3 one_lt_two
  have h2 : Tendsto (fun n : ℕ ↦ 8 / (n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ)
  have h3 : Tendsto (fun n : ℕ ↦ (14 * (n : ℝ) ^ 3 / (2 : ℝ) ^ n + 8 / (n : ℝ)) / Real.log 2)
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using ((h1.const_mul 14).add h2).div_const (Real.log 2)
  exact (tendsto_add_atTop_iff_nat 1).mpr h3

private lemma partial_ddAvoid_div_log_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) {N : ℕ}
    (hN : 1 ≤ towerLevel N) (hN2 : 2 ≤ N) :
    |∑ n ∈ Finset.Ico 1 (N + 1), ddAvoid η n| / Real.log (N : ℝ) ≤
      errBoundAvoid (towerLevel N) := by
  set K := towerLevel N
  have hTN := towerTwo_level_le hN2
  have hlog : (2 : ℝ) ^ K * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [← log_towerTwo]
    exact Real.log_le_log (by exact_mod_cast towerTwo_pos K) (by exact_mod_cast hTN)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < (2 : ℝ) ^ K * Real.log 2 := by positivity
  have hE := partial_ddAvoid_bound hη0 hη1 (K := K + 1) (by omega) (N + 1) (by omega)
    ((lt_towerTwo_level N).trans_le (towerTwo_le_logBlockCeil K))
  have hF := sum_cbBound_le (K := K + 1) (by omega)
  have hF' : 3 * ((K + 1 : ℕ) : ℝ) + 4 * ((K + 1 : ℕ) : ℝ) ^ 3 +
      4 * (2 : ℝ) ^ (K + 1) / ((K + 1 : ℕ) : ℝ) ≤
      7 * ((K + 1 : ℕ) : ℝ) ^ 3 + 8 * (2 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ) := by
    push_cast
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hK2 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith
    have hK3 : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hK2 (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)
      nlinarith
    have hpow : 4 * (2 : ℝ) ^ (K + 1) / ((K : ℝ) + 1) = 8 * (2 : ℝ) ^ K / ((K : ℝ) + 1) := by ring
    linarith
  have hEF : |∑ n ∈ Finset.Ico 1 (N + 1), ddAvoid η n| ≤
      7 * ((K + 1 : ℕ) : ℝ) ^ 3 + 8 * (2 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ) := by linarith
  have hnum : 0 ≤ 7 * ((K + 1 : ℕ) : ℝ) ^ 3 + 8 * (2 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ) := by positivity
  calc |∑ n ∈ Finset.Ico 1 (N + 1), ddAvoid η n| / Real.log (N : ℝ)
      ≤ (7 * ((K + 1 : ℕ) : ℝ) ^ 3 + 8 * (2 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hEF (hpos.le.trans hlog)
    _ ≤ (7 * ((K + 1 : ℕ) : ℝ) ^ 3 + 8 * (2 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ)) /
        ((2 : ℝ) ^ K * Real.log 2) := div_le_div_of_nonneg_left hnum hpos hlog
    _ = errBoundAvoid K := by
        unfold errBoundAvoid
        rw [pow_succ]
        field_simp
        ring

/-- Convergence of the normalized harmonic partial sums of `logAvoidSet η` to `1 / 3 - 2 η`
(`thm_323` part (a)). -/
theorem thm_323_tendsto_logDensity {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) :
    Tendsto (fun N : ℕ ↦ harmonicPrefixSum (logAvoidSet η) N / Real.log (N : ℝ))
      atTop (𝓝 (1 / 3 - 2 * η)) := by
  have hdec : ∀ N : ℕ, harmonicPrefixSum (logAvoidSet η) N =
      ∑ n ∈ Finset.Ico 1 (N + 1), ddAvoid η n + muAvoid η * (harmonic N : ℝ) := by
    intro N
    rw [harmonicPrefixSum_def, ← sum_Icc_eq_harmonic_real, Finset.mul_sum,
      Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by unfold ddAvoid; ring
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico 1 (N + 1), ddAvoid η n) / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_errBoundAvoid.comp tendsto_towerLevel)
    filter_upwards [tendsto_towerLevel.eventually (eventually_ge_atTop 1),
      eventually_ge_atTop 2] with N hN hN2
    have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
    exact partial_ddAvoid_div_log_le hη0 hη1 hN hN2
  have hH : Tendsto (fun N : ℕ ↦ (harmonic N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have hup : Tendsto (fun N : ℕ ↦ 1 + 1 / Real.log (N : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hlogN.inv_tendsto_atTop.congr fun _ ↦ by simp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [le_div_iff₀ hl, one_mul]
      have h1 := log_add_one_le_harmonic N
      have h2 : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by push_cast; linarith)
      linarith
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [div_le_iff₀ hl, add_mul, one_mul, one_div, inv_mul_cancel₀ hl.ne']
      linarith [harmonic_le_one_add_log N]
  have hlim := hE.add (hH.const_mul (muAvoid η))
  rw [zero_add, mul_one] at hlim
  change Tendsto _ atTop (𝓝 (muAvoid η))
  refine hlim.congr fun N ↦ ?_
  rw [hdec N, add_div, mul_div_assoc]

/-- Equality of both `upperHarmonicLogDensity` and `lowerHarmonicLogDensity` of `logAvoidSet η`
with `1 / 3 - 2 η` (`0 < η < 1 / 6`). -/
theorem thm_323_logDensity {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) :
    upperHarmonicLogDensity (logAvoidSet η) = 1 / 3 - 2 * η ∧
    lowerHarmonicLogDensity (logAvoidSet η) = 1 / 3 - 2 * η := by
  have ht := thm_323_tendsto_logDensity hη0 hη1
  exact ⟨by rw [upperHarmonicLogDensity_def]; exact ht.limsup_eq,
    by rw [lowerHarmonicLogDensity_def]; exact ht.liminf_eq⟩

/-- Complete statement of `thm_323` (`sections/integers_A2.tex`, Subsection 9.2): for
`0 < η < 1 / 6`, (a) `logAvoidSet η ⊆ posNatSet` has harmonic logarithmic density `1 / 3 - 2 η`;
(b) for all `ℓ, m ≥ 1`, `t : ℤ`, and `B ⊆ posNatSet`, only finitely many `b ∈ B` place
`ℓ b + m c + t`, `ℓ c + m b + t`, and `(ℓ + m) b + t` in `logAvoidSet η`, so no infinite
`B ⊆ posNatSet` satisfies `ℓ B + m B + t ⊆ logAvoidSet η`. -/
theorem thm_323 {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) :
    logAvoidSet η ⊆ posNatSet ∧
    Tendsto (fun N : ℕ ↦ harmonicPrefixSum (logAvoidSet η) N / Real.log (N : ℝ))
      atTop (𝓝 (1 / 3 - 2 * η)) ∧
    upperHarmonicLogDensity (logAvoidSet η) = 1 / 3 - 2 * η ∧
    lowerHarmonicLogDensity (logAvoidSet η) = 1 / 3 - 2 * η ∧
    (∀ ℓ m : ℕ, 1 ≤ ℓ → 1 ≤ m → ∀ t : ℤ, ∀ B : Set ℕ, B ⊆ posNatSet → ∀ c ∈ B,
      {b ∈ B |
        ((ℓ : ℤ) * (b : ℤ) + (m : ℤ) * (c : ℤ) + t) ∈ ((↑) : ℕ → ℤ) '' logAvoidSet η ∧
        ((ℓ : ℤ) * (c : ℤ) + (m : ℤ) * (b : ℤ) + t) ∈ ((↑) : ℕ → ℤ) '' logAvoidSet η ∧
        (((ℓ : ℤ) + (m : ℤ)) * (b : ℤ) + t) ∈ ((↑) : ℕ → ℤ) '' logAvoidSet η}.Finite) ∧
    (∀ ℓ m : ℕ, 1 ≤ ℓ → 1 ≤ m → ∀ t : ℤ, ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite →
      ¬ (linearTranslatedSumset ℓ m B t ⊆ ((↑) : ℕ → ℤ) '' logAvoidSet η)) := by
  obtain ⟨hup, hlow⟩ := thm_323_logDensity hη0 hη1
  exact ⟨logAvoidSet_subset_posNatSet η, thm_323_tendsto_logDensity hη0 hη1, hup, hlow,
    fun _ _ hℓ hm t _ _ c _ ↦ (thm_323_finite_bad hη0 hℓ hm t c).subset fun _ hb ↦ hb.2,
    fun _ _ hℓ hm t _ _ hB ↦ thm_323_avoid hη0 hℓ hm t hB⟩

/-- Literal statement of Question 3.23 (`sections/integers_A2.tex`, Subsection 9.2): does every
`A ⊆ posNatSet` with `upperHarmonicLogDensity A > 0` contain `B + mB + t` for some `m ≥ 2`,
`t : ℕ`, and infinite `B ⊆ posNatSet`? -/
def Question323 : Prop :=
  ∀ A : Set ℕ, A ⊆ posNatSet → 0 < upperHarmonicLogDensity A →
    ∃ m : ℕ, 2 ≤ m ∧ ∃ t : ℕ, ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      {x : ℕ | ∃ b ∈ B, ∃ b' ∈ B, x = b + m * b' + t} ⊆ A

/-- Negative resolution of Question 3.23 (`not_question_323`, Subsection 9.2), witnessed by
`logAvoidSet (1 / 12)` (which has harmonic logarithmic density `1 / 6 > 0`). -/
theorem not_question_323 : ¬ Question323 := by
  intro hQ
  have hη0 : (0 : ℝ) < 1 / 12 := by norm_num
  have hη1 : (1 / 12 : ℝ) < 1 / 6 := by norm_num
  have hsub_pos := logAvoidSet_subset_posNatSet (1 / 12)
  have hd : 0 < upperHarmonicLogDensity (logAvoidSet (1 / 12)) := by
    rw [(thm_323_logDensity hη0 hη1).1]
    norm_num
  obtain ⟨m, hm, t, B, -, hBinf, hsub⟩ := hQ (logAvoidSet (1 / 12)) hsub_pos hd
  refine thm_323_avoid hη0 le_rfl (by omega : 1 ≤ m) (t : ℤ) hBinf ?_
  rintro _ ⟨b, hb, b', hb', rfl⟩
  exact ⟨b + m * b' + t, hsub ⟨b, hb, b', hb', rfl⟩, by push_cast; ring⟩

/-! ### 6. Sharpness of the Diagonal Obstruction (`rem_323_i`) -/

private lemma middleResidues_mem_of_half_window {η : ℝ} (hη0 : 0 < η)
    {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hs_hi : (s : ℝ) < (r : ℝ) + ((1 / 6 - η) / 2) * ((2 * r : ℕ) : ℝ)) :
    s ∈ middleResidues η (2 * r) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hk_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by
    push_cast
    linarith
  have hrs_r : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  push_cast at hs_hi
  have hs_lt_k : (s : ℝ) < ((2 * r : ℕ) : ℝ) := by
    push_cast
    nlinarith
  rw [mem_middleResidues_iff]
  refine ⟨by exact_mod_cast hs_lt_k, ?_, ?_⟩
  · rw [lt_div_iff₀ hk_pos]
    push_cast
    nlinarith
  · rw [div_lt_iff₀ hk_pos]
    push_cast
    nlinarith

private lemma exists_next_restricted_step {η : ℝ} (_hη0 : 0 < η) (hη1 : η < 1 / 6)
    {m : ℕ} (_hm : 3 ≤ m) (prev : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧
      prev < logBlockStart (2 * r) + r ∧
      (((m + 1) * prev : ℕ) : ℝ) < ((1 / 6 - η) / 2) * ((2 * r : ℕ) : ℝ) ∧
      (((m + 1) * (logBlockStart (2 * r) + r) : ℕ) : ℝ) < logBlockEnd (2 * r) := by
  set ε : ℝ := (1 / 6 - η) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hlim1 : Tendsto (fun r : ℕ ↦ ε * (2 * (r : ℝ))) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_mul_atTop hε)
  have hev1 := hlim1.eventually_gt_atTop (((m + 1) * prev : ℕ) : ℝ)
  have hlim2 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 / (2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two
  have hdouble : Tendsto (fun r : ℕ ↦ 2 * r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun r hr ↦ by omega⟩
  have hev2 := (hlim2.comp hdouble).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) by positivity))
  obtain ⟨r, hr_all⟩ := eventually_atTop.mp
    (hev1.and (hev2.and (eventually_ge_atTop (prev + 1))))
  obtain ⟨hr_eps, hr_pow, hr_prev⟩ := hr_all r le_rfl
  have hr1 : 1 ≤ r := by omega
  refine ⟨r, hr1, ?_, ?_, ?_⟩
  · have hT : 1 ≤ towerTwo (2 * r) := towerTwo_pos (2 * r)
    rw [logBlockStart_def]
    nlinarith
  · push_cast at hr_eps ⊢
    exact hr_eps
  · set k := 2 * r with hk_def
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    dsimp only [Function.comp_def] at hr_pow
    change (k : ℝ) ^ 2 / (2 : ℝ) ^ k < 1 / (2 * ((m : ℝ) + 1)) at hr_pow
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hr_pow
    have h2k_le_T : (2 : ℝ) ^ k ≤ (towerTwo k : ℝ) := by
      have hnat : 2 ^ k ≤ towerTwo k := by
        rw [towerTwo_def]
        exact Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
      exact_mod_cast hnat
    have hquad_lt_T : 2 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 < (towerTwo k : ℝ) := by linarith
    rw [logBlockEnd_def, lt_div_iff₀ hk_pos, towerTwo_succ, logBlockStart_def]
    have hr_le : r ≤ k * towerTwo k := by
      have hT : 1 ≤ towerTwo k := towerTwo_pos k
      nlinarith [hk_def]
    have hb_le : ((m + 1) * (k * towerTwo k + r)) * k ≤
        2 * (m + 1) * k ^ 2 * towerTwo k := by
      calc ((m + 1) * (k * towerTwo k + r)) * k
          ≤ ((m + 1) * (k * towerTwo k + k * towerTwo k)) * k := by gcongr
        _ = 2 * (m + 1) * k ^ 2 * towerTwo k := by ring
    have hb_le_r : (((m : ℝ) + 1) * ((k : ℝ) * (towerTwo k : ℝ) + (r : ℝ))) * (k : ℝ) ≤
        2 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 * (towerTwo k : ℝ) := by
      exact_mod_cast hb_le
    have hT_pos : (0 : ℝ) < (towerTwo k : ℝ) := by exact_mod_cast towerTwo_pos k
    have hmul_lt := mul_lt_mul_of_pos_right hquad_lt_T hT_pos
    have hsq : (towerTwo k : ℝ) ^ 2 = (towerTwo k : ℝ) * (towerTwo k : ℝ) := sq _
    push_cast
    linarith

private noncomputable def restrictedStepR (η : ℝ) (m : ℕ) (hη0 : 0 < η) (hη1 : η < 1 / 6)
    (hm : 3 ≤ m) (prev : ℕ) : ℕ :=
  (exists_next_restricted_step hη0 hη1 hm prev).choose

private noncomputable def restrictedAvoidSeq (η : ℝ) (m : ℕ) (hη0 : 0 < η) (hη1 : η < 1 / 6)
    (hm : 3 ≤ m) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let r := restrictedStepR η m hη0 hη1 hm (restrictedAvoidSeq η m hη0 hη1 hm j)
    logBlockStart (2 * r) + r

/-- Sharpness of the diagonal obstruction (`rem_323_i`, Subsection 9.2): for `0 < η < 1 / 6` and
every odd integer `m ≥ 3`, there exists an infinite set `B ⊆ posNatSet` whose restricted dilated
sumset `B ⊕ mB = {b + m b' : b, b' ∈ B, b ≠ b'}` is contained in `logAvoidSet η`. -/
theorem rem_323_i {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 6) {m : ℕ} (hm : 3 ≤ m)
    (hmodd : Odd m) :
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      restrictedDilatedSumset m B ⊆ logAvoidSet η := by
  let bSeq := restrictedAvoidSeq η m hη0 hη1 hm
  have hspec : ∀ t : ℕ,
      let r := restrictedStepR η m hη0 hη1 hm (bSeq t)
      1 ≤ r ∧
      bSeq t < bSeq (t + 1) ∧
      (((m + 1) * bSeq t : ℕ) : ℝ) < ((1 / 6 - η) / 2) * ((2 * r : ℕ) : ℝ) ∧
      (((m + 1) * bSeq (t + 1) : ℕ) : ℝ) < logBlockEnd (2 * r) := fun t ↦
    (exists_next_restricted_step hη0 hη1 hm (bSeq t)).choose_spec
  have hmono : StrictMono bSeq := strictMono_nat_of_lt_succ fun t ↦ (hspec t).2.1
  have hb_pos : ∀ j : ℕ, 1 ≤ bSeq j := fun j ↦ by
    have h0 : bSeq 0 = 1 := rfl
    linarith [hmono.monotone (Nat.zero_le j)]
  have hpair : ∀ {i j : ℕ}, i < j →
      bSeq j + m * bSeq i ∈ logAvoidSet η ∧ bSeq i + m * bSeq j ∈ logAvoidSet η := by
    intro i j hij
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = t + 1 := ⟨j - 1, by omega⟩
    have hit : i ≤ t := by omega
    have hbi_le : bSeq i ≤ bSeq t := hmono.monotone hit
    set r := restrictedStepR η m hη0 hη1 hm (bSeq t)
    obtain ⟨hr1, hlt_bt, heps, hblk_hi⟩ := hspec t
    have hbj_eq : bSeq (t + 1) = logBlockStart (2 * r) + r := rfl
    set k := 2 * r
    have hk1 : 1 ≤ k := by omega
    have hu1_lo : logBlockStart k ≤ bSeq (t + 1) + m * bSeq i := by omega
    have hu2_lo : logBlockStart k ≤ bSeq i + m * bSeq (t + 1) := by
      have h1 : bSeq (t + 1) ≤ m * bSeq (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hu1_lt_top : bSeq (t + 1) + m * bSeq i < (m + 1) * bSeq (t + 1) := by
      have hbi_lt : bSeq i < bSeq (t + 1) := lt_of_le_of_lt hbi_le hlt_bt
      nlinarith
    have hu2_lt_top : bSeq i + m * bSeq (t + 1) < (m + 1) * bSeq (t + 1) := by
      have hbi_lt : bSeq i < bSeq (t + 1) := lt_of_le_of_lt hbi_le hlt_bt
      nlinarith
    have hu1_hi : ((bSeq (t + 1) + m * bSeq i : ℕ) : ℝ) < logBlockEnd k :=
      lt_trans (by exact_mod_cast hu1_lt_top) hblk_hi
    have hu2_hi : ((bSeq i + m * bSeq (t + 1) : ℕ) : ℝ) < logBlockEnd k :=
      lt_trans (by exact_mod_cast hu2_lt_top) hblk_hi
    set s₁ : ℕ := r + m * bSeq i
    set s₂ : ℕ := r + bSeq i
    have hs1_hi : (s₁ : ℝ) < (r : ℝ) + ((1 / 6 - η) / 2) * ((2 * r : ℕ) : ℝ) := by
      have hle_nat : m * bSeq i ≤ (m + 1) * bSeq t := by nlinarith
      have hle_r : ((m * bSeq i : ℕ) : ℝ) ≤ (((m + 1) * bSeq t : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      dsimp only [s₁]
      rw [Nat.cast_add]
      linarith
    have hs2_hi : (s₂ : ℝ) < (r : ℝ) + ((1 / 6 - η) / 2) * ((2 * r : ℕ) : ℝ) := by
      have hle_nat : bSeq i ≤ (m + 1) * bSeq t := by nlinarith
      have hle_r : (bSeq i : ℝ) ≤ (((m + 1) * bSeq t : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      dsimp only [s₂]
      rw [Nat.cast_add]
      linarith
    have hs1_mem : s₁ ∈ middleResidues η k :=
      middleResidues_mem_of_half_window hη0 hr1 (by omega) hs1_hi
    have hs2_mem : s₂ ∈ middleResidues η k :=
      middleResidues_mem_of_half_window hη0 hr1 (by omega) hs2_hi
    have hs1_lt : s₁ < k := (mem_middleResidues_iff.mp hs1_mem).1
    have hs2_lt : s₂ < k := (mem_middleResidues_iff.mp hs2_mem).1
    have hu1_mod : (bSeq (t + 1) + m * bSeq i) % k = s₁ := by
      have heq : bSeq (t + 1) + m * bSeq i = s₁ + towerTwo k * k := by
        rw [hbj_eq, logBlockStart_def]
        dsimp only [s₁]
        ring
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs1_lt]
    obtain ⟨q, hq⟩ := hmodd
    have hu2_mod : (bSeq i + m * bSeq (t + 1)) % k = s₂ := by
      have heq : bSeq i + m * bSeq (t + 1) =
          s₂ + ((2 * q + 1) * towerTwo k + q) * k := by
        rw [hbj_eq, hq, logBlockStart_def]
        dsimp only [s₂, k]
        ring
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs2_lt]
    exact ⟨⟨k, hk1, hu1_lo, hu1_hi, hu1_mod ▸ hs1_mem⟩,
      ⟨k, hk1, hu2_lo, hu2_hi, hu2_mod ▸ hs2_mem⟩⟩
  refine ⟨Set.range bSeq, ?_, Set.infinite_range_of_injective hmono.injective, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact mem_posNatSet_iff.mpr (hb_pos j)
  · rintro x hx
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, hne, rfl⟩ := mem_restrictedDilatedSumset_iff.mp hx
    have hac_ne : a ≠ c := fun h ↦ hne (congrArg bSeq h)
    rcases lt_or_gt_of_ne hac_ne with hlt | hgt
    · exact (hpair hlt).2
    · exact (hpair hgt).1

end Papers.arxiv_2610_39637
