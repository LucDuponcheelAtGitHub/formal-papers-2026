module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dyachenko, "Algebraic Proof of
   Completeness of a Positional Numeral System in the Normalized Mersenne Basis",
   arXiv:2609.25091 (v1), https://arxiv.org/abs/2609.25091. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2609_25091.BasisAndForms

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Extraction Algorithm and Existence of Canonical Representations

This module formalizes under standard Lean axioms the greedy extraction algorithm, strict
descent and finite convergence of the remainder sequence, the constructive existence theorem for
canonical representations in the normalized Mersenne basis, and the concrete worked decompositions
from Section 5 and Appendices A and B of E. Dyachenko, *Algebraic Proof of Completeness of a
Positional Numeral System in the Normalized Mersenne Basis* (`arXiv:2609.25091v1`).

## Main declarations

* `Papers.arxiv_2609_25091.greedyIndex`, `Papers.arxiv_2609_25091.greedyCoeff`,
  `Papers.arxiv_2609_25091.greedyNextRem`: single-step greedy index, coefficient
  $\lfloor R / M_k \rfloor \in \{1, 2\}$, and remainder operators on $\mathbb{Q}$.
* `Papers.arxiv_2609_25091.greedyRemSeq`, `Papers.arxiv_2609_25091.greedySteps`,
  `Papers.arxiv_2609_25091.greedyTerms`: iterated remainder sequence, exact termination step
  bound $n \le 3 x$, and strictly index-decreasing sparse decomposition list.
* `Papers.arxiv_2609_25091.greedyLen`, `Papers.arxiv_2609_25091.greedyDigits`,
  `Papers.arxiv_2609_25091.greedyFinsupp`: dense digit sequence and `Finsupp` representation.
* `Papers.arxiv_2609_25091.isCanonicalForm_greedyDigits`,
  `Papers.arxiv_2609_25091.isCanonicalFinsupp_greedyFinsupp`,
  `Papers.arxiv_2609_25091.exists_isCanonicalForm`,
  `Papers.arxiv_2609_25091.exists_isCanonicalFinsupp`: completeness (existence of canonical
  representations for every $x \in \mathbb{N}$).
* Concrete benchmark verifications for $x = 7$, $x = 27$, and $x = 19$ in both spectral and
  canonical forms.

## Source correspondence

* Section 5.1, Steps 1–3, Equations (27)–(30): `greedyIndex`, `greedyCoeff`, `greedyNextRem`,
  `mersenneNorm_greedyIndex_le`, `lt_mersenneNorm_greedyIndex_add_one`, `greedyCoeff_le_two`,
  `greedyCoeff_mem_one_two`, and `greedyNextRem_lt_mersenneNorm_greedyIndex`.
* Section 5.2, Equations (31)–(32): `greedyRemSeq`, `greedyRemSeq_succ_lt`,
  `three_mul_greedyRemSeq_strict_desc`, and `greedyIndex_greedyNextRem_lt`.
* Section 5.3, Theorem 5.1 (Existence of Canonical Representation,
  `dyachenko_norm_mersenn_eng.tex:325-327`), Equations (33)–(34):
  `greedyRemSeq_eq_zero_of_le`, `exists_greedyRemSeq_eq_zero`, `greedyTerms`, `sum_greedyTerms_eq`,
  `isCanonicalForm_greedyDigits`, `isCanonicalFinsupp_greedyFinsupp`, `exists_isCanonicalForm`,
  and `exists_isCanonicalFinsupp`.
* Appendix A (`dyachenko_norm_mersenn_eng.tex:448-498`): `isSpectralForm_seven`,
  `isCanonicalForm_seven`, `isSpectralForm_twentySeven`, and `isCanonicalForm_twentySeven`.
* Appendix B (`dyachenko_norm_mersenn_eng.tex:500-536`): `greedyRemSeq_nineteen_zero` through
  `greedyRemSeq_nineteen_five`, `greedyDigits_nineteen`, and `isCanonicalForm_nineteen`.
-/

public section

namespace Papers.arxiv_2609_25091

/-! ### Step 1: Greedy index determination -/

/-- Maximum basis index `k ≥ 1` with `mersenneNorm k ≤ R`, returning `0` when
`R < mersenneNorm 1`. -/
def greedyIndex (R : ℚ) : ℕ := if 0 ≤ R then Nat.find (exists_lt_mersenneNorm R) - 1 else 0
/-- Definitional unfolding of `greedyIndex`. -/
theorem greedyIndex_def (R : ℚ) :
    greedyIndex R = if 0 ≤ R then Nat.find (exists_lt_mersenneNorm R) - 1 else 0 := by rfl

/-- When `R < mersenneNorm 1`, the greedy index is `0`. -/
theorem greedyIndex_of_lt_one {R : ℚ} (hR : R < mersenneNorm 1) : greedyIndex R = 0 := by
  rw [greedyIndex_def]; split_ifs
  · have h1 := (Nat.find_spec (exists_lt_mersenneNorm R)).1
    have hle : Nat.find (exists_lt_mersenneNorm R) ≤ 1 := Nat.find_min' _ ⟨le_rfl, hR⟩
    omega
  · rfl

/-- At `R = 0`, the greedy index is `0`. -/
@[simp, grind =] theorem greedyIndex_zero : greedyIndex 0 = 0 :=
  greedyIndex_of_lt_one (mersenneNorm_pos (k := 1) le_rfl)

/-- Whenever `mersenneNorm 1 ≤ R`, the greedy index satisfies `1 ≤ greedyIndex R`. -/
theorem one_le_greedyIndex {R : ℚ} (hR : mersenneNorm 1 ≤ R) : 1 ≤ greedyIndex R := by
  have h0 : 0 ≤ R := le_trans (mersenneNorm_nonneg 1) hR
  rw [greedyIndex_def, ite_eq_left h0]
  have hspec := Nat.find_spec (exists_lt_mersenneNorm R)
  by_contra hlt
  have h1 : Nat.find (exists_lt_mersenneNorm R) = 1 := by omega
  have hlt1 : R < mersenneNorm 1 := by simpa [h1] using hspec.2
  linarith

/-- Characterization of vanishing of `greedyIndex R`. -/
theorem greedyIndex_eq_zero_iff {R : ℚ} : greedyIndex R = 0 ↔ R < mersenneNorm 1 := by
  refine ⟨fun h ↦ ?_, greedyIndex_of_lt_one⟩
  by_contra hge; push Not at hge
  have := one_le_greedyIndex hge; omega

/-- Lower basis bound `mersenneNorm (greedyIndex R) ≤ R` whenever `mersenneNorm 1 ≤ R`. -/
theorem mersenneNorm_greedyIndex_le {R : ℚ} (hR : mersenneNorm 1 ≤ R) :
    mersenneNorm (greedyIndex R) ≤ R := by
  have hk1 : 1 ≤ greedyIndex R := one_le_greedyIndex hR
  have h0 : 0 ≤ R := le_trans (mersenneNorm_nonneg 1) hR
  rw [greedyIndex_def, ite_eq_left h0] at hk1 ⊢
  have hspec := Nat.find_spec (exists_lt_mersenneNorm R)
  have hmin := Nat.find_min (exists_lt_mersenneNorm R) (by omega :
    Nat.find (exists_lt_mersenneNorm R) - 1 < Nat.find (exists_lt_mersenneNorm R))
  rw [not_and, not_lt] at hmin
  exact hmin hk1

/-- Strict upper basis bound `R < mersenneNorm (greedyIndex R + 1)` for nonnegative `R`. -/
theorem lt_mersenneNorm_greedyIndex_add_one {R : ℚ} (hR : 0 ≤ R) :
    R < mersenneNorm (greedyIndex R + 1) := by
  have hspec := Nat.find_spec (exists_lt_mersenneNorm R)
  rw [greedyIndex_def, ite_eq_left hR, Nat.sub_add_cancel hspec.1]
  exact hspec.2

/-- Uniqueness characterization of `greedyIndex R = k` when `mersenneNorm 1 ≤ R` and `1 ≤ k`. -/
theorem greedyIndex_eq_iff {R : ℚ} {k : ℕ} (hR : mersenneNorm 1 ≤ R) (hk : 1 ≤ k) :
    greedyIndex R = k ↔ mersenneNorm k ≤ R ∧ R < mersenneNorm (k + 1) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · subst heq
    exact ⟨mersenneNorm_greedyIndex_le hR,
      lt_mersenneNorm_greedyIndex_add_one (le_trans (mersenneNorm_nonneg 1) hR)⟩
  · have hge := mersenneNorm_greedyIndex_le hR
    have hlt := lt_mersenneNorm_greedyIndex_add_one (le_trans (mersenneNorm_nonneg 1) hR)
    rcases Nat.lt_trichotomy (greedyIndex R) k with hlt_idx | rfl | hgt_idx
    · have := mersenneNorm_le_mersenneNorm_iff.mpr hlt_idx; linarith
    · rfl
    · have := mersenneNorm_le_mersenneNorm_iff.mpr hgt_idx; linarith

/-- At a basis element `mersenneNorm k` with `k ≥ 1`, `greedyIndex` recovers `k`. -/
@[simp, grind =] theorem greedyIndex_mersenneNorm {k : ℕ} (hk : 1 ≤ k) :
    greedyIndex (mersenneNorm k) = k :=
  (greedyIndex_eq_iff (mersenneNorm_le_mersenneNorm_iff.mpr hk) hk).mpr
    ⟨le_rfl, mersenneNorm_lt_mersenneNorm_iff.mpr (Nat.lt_succ_self k)⟩

/-- The greedy index function `greedyIndex : ℚ → ℕ` is monotone. -/
theorem monotone_greedyIndex : Monotone greedyIndex := by
  intro R₁ R₂ h12
  by_cases h1 : R₁ < mersenneNorm 1
  · rw [greedyIndex_of_lt_one h1]; exact Nat.zero_le _
  · push Not at h1
    have h2 : mersenneNorm 1 ≤ R₂ := le_trans h1 h12
    have hle1 := mersenneNorm_greedyIndex_le h1
    have hlt2 := lt_mersenneNorm_greedyIndex_add_one (le_trans (mersenneNorm_nonneg 1) h2)
    by_contra hgt; push Not at hgt
    have := mersenneNorm_le_mersenneNorm_iff.mpr hgt; linarith

/-! ### Step 2: Greedy coefficient determination -/

/-- Greedy integer coefficient `⌊R / mersenneNorm (greedyIndex R)⌋₊` at remainder `R`. -/
def greedyCoeff (R : ℚ) : ℕ := ⌊R / mersenneNorm (greedyIndex R)⌋₊
/-- Definitional unfolding of `greedyCoeff`. -/
theorem greedyCoeff_def (R : ℚ) : greedyCoeff R = ⌊R / mersenneNorm (greedyIndex R)⌋₊ := by rfl
/-- When `R < mersenneNorm 1`, the greedy coefficient is `0`. -/
theorem greedyCoeff_of_lt_one {R : ℚ} (hR : R < mersenneNorm 1) : greedyCoeff R = 0 := by
  rw [greedyCoeff_def, greedyIndex_of_lt_one hR, mersenneNorm_zero, div_zero, Nat.floor_zero]
/-- At `R = 0`, the greedy coefficient is `0`. -/
@[simp, grind =] theorem greedyCoeff_zero : greedyCoeff 0 = 0 :=
  greedyCoeff_of_lt_one (mersenneNorm_pos (k := 1) le_rfl)

/-- Characterization of `greedyCoeff R = a` via lower and upper multiples of
`mersenneNorm (greedyIndex R)` when `mersenneNorm 1 ≤ R`. -/
theorem greedyCoeff_eq_iff {R : ℚ} {a : ℕ} (hR : mersenneNorm 1 ≤ R) :
    greedyCoeff R = a ↔
      (a : ℚ) * mersenneNorm (greedyIndex R) ≤ R ∧
        R < ((a + 1 : ℕ) : ℚ) * mersenneNorm (greedyIndex R) := by
  have hMpos : 0 < mersenneNorm (greedyIndex R) := mersenneNorm_pos (one_le_greedyIndex hR)
  have hdiv : 0 ≤ R / mersenneNorm (greedyIndex R) :=
    div_nonneg (le_trans (mersenneNorm_nonneg 1) hR) hMpos.le
  rw [greedyCoeff_def, Nat.floor_eq_iff hdiv, le_div_iff₀ hMpos, div_lt_iff₀ hMpos]
  push_cast; rfl

/-- Whenever `mersenneNorm 1 ≤ R`, the greedy coefficient is at least `1`. -/
theorem one_le_greedyCoeff {R : ℚ} (hR : mersenneNorm 1 ≤ R) : 1 ≤ greedyCoeff R := by
  have hMpos : 0 < mersenneNorm (greedyIndex R) := mersenneNorm_pos (one_le_greedyIndex hR)
  rw [greedyCoeff_def]
  exact Nat.le_floor ((one_le_div hMpos).mpr (mersenneNorm_greedyIndex_le hR))

/-- Whenever `mersenneNorm 1 ≤ R`, the greedy coefficient is at most `2`. -/
theorem greedyCoeff_le_two {R : ℚ} (hR : mersenneNorm 1 ≤ R) : greedyCoeff R ≤ 2 := by
  have hk1 : 1 ≤ greedyIndex R := one_le_greedyIndex hR
  have hMpos : 0 < mersenneNorm (greedyIndex R) := mersenneNorm_pos hk1
  have hR0 : 0 ≤ R := le_trans (mersenneNorm_nonneg 1) hR
  have hlt1 := lt_mersenneNorm_greedyIndex_add_one hR0
  have hle2 := mersenneNorm_succ_le_three_mul hk1
  have hlt3 : R / mersenneNorm (greedyIndex R) < ((3 : ℕ) : ℚ) := by
    rw [div_lt_iff₀ hMpos]; push_cast; linarith
  have hfloor := (Nat.floor_lt (div_nonneg hR0 hMpos.le)).mpr hlt3
  rw [greedyCoeff_def]; omega

/-- Whenever `mersenneNorm 1 ≤ R`, `greedyCoeff R` belongs to `{1, 2}`. -/
theorem greedyCoeff_mem_one_two {R : ℚ} (hR : mersenneNorm 1 ≤ R) :
    greedyCoeff R ∈ ({1, 2} : Finset ℕ) := by
  have h1 := one_le_greedyCoeff hR; have h2 := greedyCoeff_le_two hR
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- For nonnegative `R`, the subtracted greedy term never exceeds `R`. -/
theorem greedyCoeff_mul_mersenneNorm_le {R : ℚ} (hR : 0 ≤ R) :
    (greedyCoeff R : ℚ) * mersenneNorm (greedyIndex R) ≤ R := by
  by_cases h1 : R < mersenneNorm 1
  · rw [greedyCoeff_of_lt_one h1, greedyIndex_of_lt_one h1]; simpa using hR
  · push Not at h1; exact ((greedyCoeff_eq_iff h1).mp rfl).1

/-- Whenever `mersenneNorm 1 ≤ R`, `R` is strictly below
`(greedyCoeff R + 1) * mersenneNorm (greedyIndex R)`. -/
theorem lt_greedyCoeff_add_one_mul_mersenneNorm {R : ℚ} (hR : mersenneNorm 1 ≤ R) :
    R < ((greedyCoeff R + 1 : ℕ) : ℚ) * mersenneNorm (greedyIndex R) :=
  ((greedyCoeff_eq_iff hR).mp rfl).2

/-! ### Step 3: Next remainder and single-step descent -/

/-- Updated remainder `R - greedyCoeff R * mersenneNorm (greedyIndex R)` after one greedy step. -/
def greedyNextRem (R : ℚ) : ℚ := R - (greedyCoeff R : ℚ) * mersenneNorm (greedyIndex R)
/-- Definitional unfolding of `greedyNextRem`. -/
theorem greedyNextRem_def (R : ℚ) :
    greedyNextRem R = R - (greedyCoeff R : ℚ) * mersenneNorm (greedyIndex R) := by rfl
/-- When `R < mersenneNorm 1`, `greedyNextRem R = R`. -/
theorem greedyNextRem_of_lt_one {R : ℚ} (hR : R < mersenneNorm 1) : greedyNextRem R = R := by
  rw [greedyNextRem_def, greedyCoeff_of_lt_one hR, greedyIndex_of_lt_one hR]; simp
/-- At `R = 0`, `greedyNextRem 0 = 0`. -/
@[simp, grind =] theorem greedyNextRem_zero : greedyNextRem 0 = 0 := by
  rw [greedyNextRem_def, greedyCoeff_zero]; simp
/-- Reconstruction identity splitting `R` into `greedyNextRem R` plus the extracted greedy term. -/
theorem greedyNextRem_add_term (R : ℚ) :
    greedyNextRem R + (greedyCoeff R : ℚ) * mersenneNorm (greedyIndex R) = R := by
  rw [greedyNextRem_def]; ring
/-- Nonnegativity of `greedyNextRem R` for nonnegative `R`. -/
theorem greedyNextRem_nonneg {R : ℚ} (hR : 0 ≤ R) : 0 ≤ greedyNextRem R := by
  rw [greedyNextRem_def]; linarith [greedyCoeff_mul_mersenneNorm_le hR]

/-- The updated remainder is strictly smaller than `mersenneNorm (greedyIndex R)` whenever
`mersenneNorm 1 ≤ R`. -/
theorem greedyNextRem_lt_mersenneNorm_greedyIndex {R : ℚ} (hR : mersenneNorm 1 ≤ R) :
    greedyNextRem R < mersenneNorm (greedyIndex R) := by
  have hlt := lt_greedyCoeff_add_one_mul_mersenneNorm hR
  rw [greedyNextRem_def]; push_cast at hlt; linarith

/-- Strict decrease of the greedy index across a single extraction step when
`mersenneNorm 1 ≤ R`. -/
theorem greedyIndex_greedyNextRem_lt {R : ℚ} (hR : mersenneNorm 1 ≤ R) :
    greedyIndex (greedyNextRem R) < greedyIndex R := by
  have hk1 : 1 ≤ greedyIndex R := one_le_greedyIndex hR
  by_cases hnext : greedyNextRem R < mersenneNorm 1
  · rw [greedyIndex_of_lt_one hnext]; omega
  · push Not at hnext
    exact mersenneNorm_lt_mersenneNorm_iff.mp
      (lt_of_le_of_lt (mersenneNorm_greedyIndex_le hnext)
        (greedyNextRem_lt_mersenneNorm_greedyIndex hR))

/-- Strict decrease of the remainder `greedyNextRem R < R` whenever `mersenneNorm 1 ≤ R`. -/
theorem greedyNextRem_lt_self {R : ℚ} (hR : mersenneNorm 1 ≤ R) : greedyNextRem R < R := by
  have hMpos : 0 < mersenneNorm (greedyIndex R) := mersenneNorm_pos (one_le_greedyIndex hR)
  have hapos : (1 : ℚ) ≤ (greedyCoeff R : ℚ) := by exact_mod_cast one_le_greedyCoeff hR
  have hterm : 0 < (greedyCoeff R : ℚ) * mersenneNorm (greedyIndex R) := by positivity
  rw [greedyNextRem_def]; linarith

/-- Integer descent after scaling by `3`: if `3 * R = m` with `m ≥ 1`, then
`3 * greedyNextRem R = m'` for some `m' : ℕ` with `m' < m`. -/
theorem exists_nat_lt_three_mul_greedyNextRem {R : ℚ} {m : ℕ} (hm : 1 ≤ m)
    (hR : 3 * R = (m : ℚ)) : ∃ m' : ℕ, m' < m ∧ 3 * greedyNextRem R = (m' : ℚ) := by
  have hRge : mersenneNorm 1 ≤ R := by
    rw [mersenneNorm_one]
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hk1 := one_le_greedyIndex hRge; have ha1 := one_le_greedyCoeff hRge
  have hnonneg : 0 ≤ 3 * greedyNextRem R :=
    mul_nonneg (by norm_num) (greedyNextRem_nonneg (le_trans (mersenneNorm_nonneg 1) hRge))
  have h3 : 3 * ((greedyCoeff R : ℚ) * mersenneNorm (greedyIndex R)) =
      (greedyCoeff R : ℚ) * (3 * mersenneNorm (greedyIndex R)) := by ring
  have hcalc : 3 * greedyNextRem R =
      (m : ℚ) - ((greedyCoeff R * mersenne (greedyIndex R) : ℕ) : ℚ) := by
    rw [greedyNextRem_def, mul_sub, h3, three_mul_mersenneNorm_nat, hR]; push_cast; ring
  have hle : greedyCoeff R * mersenne (greedyIndex R) ≤ m := by
    have hq : ((greedyCoeff R * mersenne (greedyIndex R) : ℕ) : ℚ) ≤ (m : ℚ) := by linarith
    exact_mod_cast hq
  have hsub_pos := Nat.mul_pos ha1 (mersenne_pos.mpr hk1)
  refine ⟨m - greedyCoeff R * mersenne (greedyIndex R), by omega, ?_⟩
  rw [Nat.cast_sub hle, hcalc]

/-! ### Iterated remainder sequence and finite convergence -/

/-- Sequence of greedy remainders starting from `greedyRemSeq x 0 = x`. -/
def greedyRemSeq (x : ℕ) : ℕ → ℚ
  | 0 => (x : ℚ)
  | i + 1 => if mersenneNorm 1 ≤ greedyRemSeq x i then greedyNextRem (greedyRemSeq x i) else 0
/-- Initial greedy remainder `greedyRemSeq x 0 = x`. -/
@[simp, grind =] theorem greedyRemSeq_zero (x : ℕ) : greedyRemSeq x 0 = (x : ℚ) := by rfl
/-- Step recurrence for `greedyRemSeq x (i + 1)`. -/
theorem greedyRemSeq_succ (x i : ℕ) :
    greedyRemSeq x (i + 1) =
      if mersenneNorm 1 ≤ greedyRemSeq x i then greedyNextRem (greedyRemSeq x i) else 0 := by rfl

private theorem greedyRemSeq_succ_of_le {x i : ℕ} (h : mersenneNorm 1 ≤ greedyRemSeq x i) :
    greedyRemSeq x (i + 1) = greedyNextRem (greedyRemSeq x i) := by
  rw [greedyRemSeq_succ]; split_ifs; rfl

private theorem greedyRemSeq_succ_of_lt {x i : ℕ} (h : ¬ mersenneNorm 1 ≤ greedyRemSeq x i) :
    greedyRemSeq x (i + 1) = 0 := by
  rw [greedyRemSeq_succ]; split_ifs; rfl

/-- Every greedy remainder `greedyRemSeq x i` is nonnegative. -/
theorem greedyRemSeq_nonneg (x i : ℕ) : 0 ≤ greedyRemSeq x i := by
  induction i with
  | zero => simp
  | succ k ih => rw [greedyRemSeq_succ]; split_ifs; exacts [greedyNextRem_nonneg ih, le_rfl]

/-- Every greedy remainder becomes a natural number when multiplied by `3`. -/
theorem exists_nat_eq_three_mul_greedyRemSeq (x i : ℕ) :
    ∃ m : ℕ, 3 * greedyRemSeq x i = (m : ℚ) := by
  induction i with
  | zero => exact ⟨3 * x, by simp⟩
  | succ k ih =>
    rw [greedyRemSeq_succ]; split_ifs with h
    · obtain ⟨m, hm⟩ := ih
      have hm1 : 1 ≤ m := by
        have hq : (1 : ℚ) ≤ (m : ℚ) := by rw [← hm, mersenneNorm_one] at *; linarith
        exact_mod_cast hq
      obtain ⟨m', _, hm'⟩ := exists_nat_lt_three_mul_greedyNextRem hm1 hm; exact ⟨m', hm'⟩
    · exact ⟨0, by norm_num⟩

/-- For any greedy remainder `greedyRemSeq x i`, `mersenneNorm 1 ≤ greedyRemSeq x i` holds if and
only if `0 < greedyRemSeq x i`. -/
theorem mersenneNorm_one_le_greedyRemSeq_iff_pos {x i : ℕ} :
    mersenneNorm 1 ≤ greedyRemSeq x i ↔ 0 < greedyRemSeq x i := by
  refine ⟨fun h ↦ lt_of_lt_of_le (mersenneNorm_pos (k := 1) le_rfl) h, fun hpos ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_eq_three_mul_greedyRemSeq x i
  have hm_pos : 0 < m := by
    by_contra hm0; have hmz : m = 0 := by omega
    rw [hmz, Nat.cast_zero] at hm; linarith
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_pos
  rw [mersenneNorm_one]; linarith

/-- Strict decrease `greedyRemSeq x (i + 1) < greedyRemSeq x i` whenever `0 < greedyRemSeq x i`. -/
theorem greedyRemSeq_succ_lt {x i : ℕ} (hpos : 0 < greedyRemSeq x i) :
    greedyRemSeq x (i + 1) < greedyRemSeq x i := by
  have hge := mersenneNorm_one_le_greedyRemSeq_iff_pos.mpr hpos
  rw [greedyRemSeq_succ_of_le hge]; exact greedyNextRem_lt_self hge

/-- Strict decrease `3 * greedyRemSeq x (i + 1) < 3 * greedyRemSeq x i` when
`0 < greedyRemSeq x i`. -/
theorem three_mul_greedyRemSeq_strict_desc {x i : ℕ} (hpos : 0 < greedyRemSeq x i) :
    3 * greedyRemSeq x (i + 1) < 3 * greedyRemSeq x i := by linarith [greedyRemSeq_succ_lt hpos]

/-- Weak monotonicity `greedyRemSeq x (i + 1) ≤ greedyRemSeq x i` at every step. -/
theorem greedyRemSeq_succ_le (x i : ℕ) : greedyRemSeq x (i + 1) ≤ greedyRemSeq x i := by
  rcases eq_or_lt_of_le (greedyRemSeq_nonneg x i) with h0 | hpos
  · have hlt : ¬ mersenneNorm 1 ≤ greedyRemSeq x i := by rw [← h0, mersenneNorm_one]; norm_num
    rw [greedyRemSeq_succ_of_lt hlt, ← h0]
  · exact (greedyRemSeq_succ_lt hpos).le

/-- The remainder sequence `greedyRemSeq x` is antitone in the step index. -/
theorem antitone_greedyRemSeq (x : ℕ) : Antitone (greedyRemSeq x) :=
  antitone_nat_of_succ_le (greedyRemSeq_succ_le x)

private theorem greedyRemSeq_step_invariant (x i : ℕ) :
    greedyRemSeq x i = 0 ∨ ∃ m : ℕ, 3 * greedyRemSeq x i = (m : ℚ) ∧ m + i ≤ 3 * x := by
  induction i with
  | zero => exact Or.inr ⟨3 * x, by simp, by omega⟩
  | succ k ih =>
    rcases ih with hk0 | ⟨m, hm, hle⟩
    · left; refine greedyRemSeq_succ_of_lt ?_; rw [hk0, mersenneNorm_one]; norm_num
    · by_cases hm0 : m = 0
      · left; refine greedyRemSeq_succ_of_lt ?_
        have hk0 : greedyRemSeq x k = 0 := by rw [hm0, Nat.cast_zero] at hm; linarith
        rw [hk0, mersenneNorm_one]; norm_num
      · right; have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hge : mersenneNorm 1 ≤ greedyRemSeq x k := by
          rw [mersenneNorm_one]
          have hmq : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
          linarith
        obtain ⟨m', _, hm'_eq⟩ := exists_nat_lt_three_mul_greedyNextRem hm1 hm
        exact ⟨m', by rw [greedyRemSeq_succ_of_le hge, hm'_eq], by omega⟩

/-- Once the step index reaches `3 * x`, the greedy remainder is identically `0`. -/
theorem greedyRemSeq_eq_zero_of_le (x : ℕ) {n : ℕ} (hn : 3 * x ≤ n) : greedyRemSeq x n = 0 := by
  have hbase : greedyRemSeq x (3 * x) = 0 := by
    rcases greedyRemSeq_step_invariant x (3 * x) with h0 | ⟨m, hm, hle⟩
    · exact h0
    · have hm0 : m = 0 := by omega
      rw [hm0, Nat.cast_zero] at hm; linarith
  have hle := antitone_greedyRemSeq x hn; have hnn := greedyRemSeq_nonneg x n; linarith

/-- Finite convergence: every natural number `x` reaches remainder `0` within at most `3 * x`
steps. -/
theorem exists_greedyRemSeq_eq_zero (x : ℕ) : ∃ n ≤ 3 * x, greedyRemSeq x n = 0 :=
  ⟨3 * x, le_rfl, greedyRemSeq_eq_zero_of_le x le_rfl⟩

private theorem greedyRemSeq_step_of_bounds {x i k a : ℕ} {R R' : ℚ}
    (hRi : greedyRemSeq x i = R) (hk1 : 1 ≤ k) (hlo : mersenneNorm k ≤ R)
    (hhi : R < mersenneNorm (k + 1)) (halo : (a : ℚ) * mersenneNorm k ≤ R)
    (hahi : R < ((a + 1 : ℕ) : ℚ) * mersenneNorm k) (hR' : R - (a : ℚ) * mersenneNorm k = R') :
    greedyIndex (greedyRemSeq x i) = k ∧ greedyCoeff (greedyRemSeq x i) = a ∧
      greedyRemSeq x (i + 1) = R' := by
  have hR : mersenneNorm 1 ≤ R := le_trans (mersenneNorm_le_mersenneNorm_iff.mpr hk1) hlo
  have hk := (greedyIndex_eq_iff hR hk1).mpr ⟨hlo, hhi⟩
  have ha := (greedyCoeff_eq_iff hR).mpr (by rw [hk]; exact ⟨halo, hahi⟩)
  refine ⟨by rw [hRi, hk], by rw [hRi, ha], ?_⟩
  rw [greedyRemSeq_succ_of_le (hRi ▸ hR), greedyNextRem_def, hRi, hk, ha, hR']

private theorem greedyRemSeq_step_one {x i k : ℕ} {R R' : ℚ}
    (hRi : greedyRemSeq x i = R) (hk1 : 1 ≤ k) (hlo : mersenneNorm k ≤ R)
    (hhi : R < mersenneNorm (k + 1)) (hhi2 : R < 2 * mersenneNorm k)
    (hR' : R - mersenneNorm k = R') :
    greedyIndex (greedyRemSeq x i) = k ∧ greedyCoeff (greedyRemSeq x i) = 1 ∧
      greedyRemSeq x (i + 1) = R' :=
  greedyRemSeq_step_of_bounds hRi hk1 hlo hhi (by simpa using hlo) (by simpa using hhi2)
    (by simpa using hR')

private theorem greedyRemSeq_step_one_vals {x i k : ℕ} {R R' Mk Mk1 : ℚ}
    (hRi : greedyRemSeq x i = R) (hk1 : 1 ≤ k)
    (hMk : mersenneNorm k = Mk) (hMk1 : mersenneNorm (k + 1) = Mk1)
    (hb : Mk ≤ R ∧ R < Mk1 ∧ R < 2 * Mk ∧ R - Mk = R') :
    greedyIndex (greedyRemSeq x i) = k ∧ greedyCoeff (greedyRemSeq x i) = 1 ∧
      greedyRemSeq x (i + 1) = R' :=
  greedyRemSeq_step_one hRi hk1 (hMk ▸ hb.1) (hMk1 ▸ hb.2.1) (hMk ▸ hb.2.2.1) (hMk ▸ hb.2.2.2)

/-- Boundary witness `x = 3` at step `1`: `greedyRemSeq 3 1 = 2 / 3`. -/
theorem greedyRemSeq_three_one : greedyRemSeq 3 1 = 2 / 3 :=
  (greedyRemSeq_step_one_vals (k := 3) (greedyRemSeq_zero 3) (by omega)
    mersenneNorm_three mersenneNorm_four (by norm_num)).2.2

/-- Boundary witness `x = 3` at step `1`: `greedyIndex (greedyRemSeq 3 1) = 1`. -/
theorem greedyIndex_greedyRemSeq_three_one : greedyIndex (greedyRemSeq 3 1) = 1 := by
  rw [greedyRemSeq_three_one]
  refine (greedyIndex_eq_iff (by rw [mersenneNorm_one]; norm_num) le_rfl).mpr ?_
  rw [mersenneNorm_one, mersenneNorm_two]; constructor <;> norm_num

/-- Boundary witness `x = 3` at step `1`: equality `M_{k+1} = 3 M_k` holds at `k = 1`. -/
theorem mersenneNorm_greedyIndex_three_one_succ :
    mersenneNorm (greedyIndex (greedyRemSeq 3 1) + 1) =
      3 * mersenneNorm (greedyIndex (greedyRemSeq 3 1)) := by
  rw [greedyIndex_greedyRemSeq_three_one, mersenneNorm_one, mersenneNorm_two]; norm_num

/-- Boundary witness `x = 3` at step `1`: `greedyCoeff (greedyRemSeq 3 1) = 2`. -/
theorem greedyCoeff_greedyRemSeq_three_one : greedyCoeff (greedyRemSeq 3 1) = 2 := by
  rw [greedyRemSeq_three_one]
  refine (greedyCoeff_eq_iff (by rw [mersenneNorm_one]; norm_num)).mpr ?_
  rw [← greedyRemSeq_three_one, greedyIndex_greedyRemSeq_three_one,
    greedyRemSeq_three_one, mersenneNorm_one]
  constructor <;> norm_num

/-! ### Exact termination step, sparse greedy terms, and Theorem of Existence -/

/-- The exact number of positive-remainder greedy steps required for `x : ℕ`. -/
def greedySteps (x : ℕ) : ℕ := Nat.find (exists_greedyRemSeq_eq_zero x)
/-- Definitional unfolding of `greedySteps`. -/
theorem greedySteps_def (x : ℕ) :
    greedySteps x = Nat.find (exists_greedyRemSeq_eq_zero x) := by rfl
/-- At `x = 0`, `greedySteps 0 = 0`. -/
@[simp, grind =] theorem greedySteps_zero : greedySteps 0 = 0 := by
  rw [greedySteps_def]; exact Nat.le_zero.mp (Nat.find_min' _ ⟨le_rfl, rfl⟩)
/-- At step `greedySteps x`, the remainder vanishes. -/
theorem greedyRemSeq_greedySteps (x : ℕ) : greedyRemSeq x (greedySteps x) = 0 :=
  (Nat.find_spec (exists_greedyRemSeq_eq_zero x)).2
/-- `greedySteps x ≤ 3 * x` for every `x : ℕ`. -/
theorem greedySteps_le_three_mul (x : ℕ) : greedySteps x ≤ 3 * x :=
  (Nat.find_spec (exists_greedyRemSeq_eq_zero x)).1

/-- For every `i < greedySteps x`, the remainder `greedyRemSeq x i` is strictly positive. -/
theorem greedyRemSeq_pos_of_lt_greedySteps {x i : ℕ} (hi : i < greedySteps x) :
    0 < greedyRemSeq x i := by
  have hle : i ≤ 3 * x := le_trans hi.le (greedySteps_le_three_mul x)
  have hne : greedyRemSeq x i ≠ 0 :=
    fun h0 ↦ Nat.find_min (exists_greedyRemSeq_eq_zero x) hi ⟨hle, h0⟩
  exact lt_of_le_of_ne (greedyRemSeq_nonneg x i) hne.symm

/-- Characterization of `greedySteps x = n` as the first index where `greedyRemSeq x` hits `0`. -/
theorem greedySteps_eq_iff {x n : ℕ} :
    greedySteps x = n ↔ greedyRemSeq x n = 0 ∧ ∀ i < n, 0 < greedyRemSeq x i := by
  refine ⟨fun heq ↦ ?_, fun ⟨hn0, hpos⟩ ↦ ?_⟩
  · subst heq; exact ⟨greedyRemSeq_greedySteps x, fun _ hi ↦ greedyRemSeq_pos_of_lt_greedySteps hi⟩
  · have hle : n ≤ 3 * x := by
      by_contra hgt; push Not at hgt
      have hpos3 := hpos (3 * x) hgt
      rw [greedyRemSeq_eq_zero_of_le x le_rfl] at hpos3; exact lt_irrefl 0 hpos3
    rw [greedySteps_def, Nat.find_eq_iff]
    exact ⟨⟨hle, hn0⟩, fun i hi hcond ↦ (hpos i hi).ne' hcond.2⟩

/-- Whenever `i < greedySteps x`, `mersenneNorm 1 ≤ greedyRemSeq x i`. -/
theorem mersenneNorm_one_le_of_lt_greedySteps {x i : ℕ} (hi : i < greedySteps x) :
    mersenneNorm 1 ≤ greedyRemSeq x i :=
  mersenneNorm_one_le_greedyRemSeq_iff_pos.mpr (greedyRemSeq_pos_of_lt_greedySteps hi)

/-- Strict antitone property of step indices `i ↦ greedyIndex (greedyRemSeq x i)` below
`greedySteps x`. -/
theorem greedyIndex_greedyRemSeq_strictAnti {x i j : ℕ} (hij : i < j) (hj : j < greedySteps x) :
    greedyIndex (greedyRemSeq x j) < greedyIndex (greedyRemSeq x i) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hge := mersenneNorm_one_le_of_lt_greedySteps (lt_of_lt_of_le (Nat.lt_succ_self i) hj.le)
    rw [greedyRemSeq_succ_of_le hge]; exact greedyIndex_greedyNextRem_lt hge
  | succ k _ ih =>
    have hk_lt : k < greedySteps x := lt_of_lt_of_le (Nat.lt_succ_self k) hj.le
    have hge := mersenneNorm_one_le_of_lt_greedySteps hk_lt
    have hstep : greedyIndex (greedyRemSeq x (k + 1)) < greedyIndex (greedyRemSeq x k) := by
      rw [greedyRemSeq_succ_of_le hge]; exact greedyIndex_greedyNextRem_lt hge
    exact lt_trans hstep (ih hk_lt)

/-- The sparse list of `(index, coefficient)` pairs produced by the greedy algorithm on `x`. -/
def greedyTerms (x : ℕ) : List (ℕ × ℕ) :=
  (List.range (greedySteps x)).map fun i ↦
    (greedyIndex (greedyRemSeq x i), greedyCoeff (greedyRemSeq x i))
/-- Definitional unfolding of `greedyTerms`. -/
theorem greedyTerms_def (x : ℕ) :
    greedyTerms x = (List.range (greedySteps x)).map fun i ↦
      (greedyIndex (greedyRemSeq x i), greedyCoeff (greedyRemSeq x i)) := by rfl
/-- At `x = 0`, the sparse greedy term list is empty. -/
@[simp, grind =] theorem greedyTerms_zero : greedyTerms 0 = [] := by
  rw [greedyTerms_def, greedySteps_zero, List.range_zero, List.map_nil]

private theorem pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_range] at ha; rw [List.mem_singleton] at hb; omega

/-- The indices of `greedyTerms x` are strictly decreasing. -/
theorem greedyTerms_pairwise_gt (x : ℕ) : (greedyTerms x).Pairwise (fun p q ↦ q.1 < p.1) := by
  rw [greedyTerms_def, List.pairwise_map]
  refine (pairwise_lt_range (greedySteps x)).imp_of_mem fun {i j} hi hj hij ↦ ?_
  rw [List.mem_range] at hi hj; exact greedyIndex_greedyRemSeq_strictAnti hij hj

/-- Every pair `(k, a)` in `greedyTerms x` satisfies `1 ≤ k` and `a ∈ {1, 2}`. -/
theorem greedyTerms_mem_spec {x : ℕ} {p : ℕ × ℕ} (hp : p ∈ greedyTerms x) :
    1 ≤ p.1 ∧ p.2 ∈ ({1, 2} : Finset ℕ) := by
  rw [greedyTerms_def, List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp; rw [List.mem_range] at hi
  have hge := mersenneNorm_one_le_of_lt_greedySteps hi
  exact ⟨one_le_greedyIndex hge, greedyCoeff_mem_one_two hge⟩

private theorem list_sum_map_range (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

private theorem greedyRemSeq_sub_eq_sum_Ico {x j k : ℕ} (hjk : j ≤ k) (hk : k ≤ greedySteps x) :
    greedyRemSeq x j - greedyRemSeq x k = ∑ i ∈ Finset.Ico j k,
      (greedyCoeff (greedyRemSeq x i) : ℚ) * mersenneNorm (greedyIndex (greedyRemSeq x i)) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_lt : m < greedySteps x := lt_of_lt_of_le (Nat.lt_succ_self m) hk
    have hge := mersenneNorm_one_le_of_lt_greedySteps hm_lt
    have hstep : greedyRemSeq x m - greedyRemSeq x (m + 1) =
        (greedyCoeff (greedyRemSeq x m) : ℚ) * mersenneNorm (greedyIndex (greedyRemSeq x m)) := by
      rw [greedyRemSeq_succ_of_le hge]; linarith [greedyNextRem_add_term (greedyRemSeq x m)]
    rw [Finset.sum_Ico_succ_top hm, ← ih hm_lt.le, ← hstep]; ring

/-- The sum of the extracted sparse greedy terms equals `x` in `ℚ`. -/
theorem sum_greedyTerms_eq (x : ℕ) :
    (x : ℚ) = ((greedyTerms x).map fun p ↦ (p.2 : ℚ) * mersenneNorm p.1).sum := by
  have hdiff := greedyRemSeq_sub_eq_sum_Ico (Nat.zero_le (greedySteps x)) le_rfl
  have hIco : Finset.Ico 0 (greedySteps x) = Finset.range (greedySteps x) := by ext; simp
  rw [greedyRemSeq_zero, greedyRemSeq_greedySteps, sub_zero, hIco] at hdiff
  rw [greedyTerms_def, List.map_map]
  exact hdiff.trans (list_sum_map_range (greedySteps x) _).symm

/-- Canonical greedy length `greedyLen x := greedyIndex (x : ℚ)`. -/
def greedyLen (x : ℕ) : ℕ := greedyIndex (x : ℚ)
/-- Definitional unfolding of `greedyLen`. -/
theorem greedyLen_def (x : ℕ) : greedyLen x = greedyIndex (x : ℚ) := by rfl
/-- At `x = 0`, `greedyLen 0 = 0`. -/
@[simp, grind =] theorem greedyLen_zero : greedyLen 0 = 0 := by
  rw [greedyLen_def, Nat.cast_zero, greedyIndex_zero]

/-- For nonzero `x`, `1 ≤ greedyLen x`. -/
theorem one_le_greedyLen {x : ℕ} (hx : x ≠ 0) : 1 ≤ greedyLen x := by
  rw [greedyLen_def]
  have hx1 : mersenneNorm 1 ≤ (x : ℚ) := by
    rw [mersenneNorm_one]
    have hxq : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
    linarith
  exact one_le_greedyIndex hx1

/-- Dense digit sequence obtained from `greedyTerms x` by placing `0` at skipped indices. -/
def greedyDigits (x k : ℕ) : ℕ :=
  ((greedyTerms x).map fun p ↦ if p.1 = k then p.2 else 0).sum
/-- Definitional unfolding of `greedyDigits`. -/
theorem greedyDigits_def (x k : ℕ) :
    greedyDigits x k = ((greedyTerms x).map fun p ↦ if p.1 = k then p.2 else 0).sum := by rfl
/-- At `x = 0`, every greedy digit is `0`. -/
@[simp, grind =] theorem greedyDigits_zero_left (k : ℕ) : greedyDigits 0 k = 0 := by
  rw [greedyDigits_def, greedyTerms_zero, List.map_nil, List.sum_nil]

private theorem sum_map_eq_zero_of_forall {α : Type*} (L : List α) (f : α → ℕ)
    (hf : ∀ a ∈ L, f a = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, hf a List.mem_cons_self,
      ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)]

/-- At index `0`, every greedy digit sequence takes the value `0`. -/
@[simp, grind =] theorem greedyDigits_zero_right (x : ℕ) : greedyDigits x 0 = 0 := by
  rw [greedyDigits_def]; refine sum_map_eq_zero_of_forall _ _ fun p hp ↦ ?_
  have h1 := (greedyTerms_mem_spec hp).1; split_ifs with h <;> omega

/-- Every greedy digit at an index strictly above `greedyLen x` vanishes. -/
theorem greedyDigits_eq_zero_of_gt {x k : ℕ} (hk : greedyLen x < k) : greedyDigits x k = 0 := by
  rw [greedyDigits_def]; refine sum_map_eq_zero_of_forall _ _ fun p hp ↦ ?_
  rw [greedyTerms_def, List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp
  have hle : greedyIndex (greedyRemSeq x i) ≤ greedyLen x := by
    rw [greedyLen_def]
    exact monotone_greedyIndex (by simpa using antitone_greedyRemSeq x (Nat.zero_le i))
  split_ifs with h <;> omega

private theorem digitsOfList_mem {L : List (ℕ × ℕ)} (hpair : L.Pairwise (fun p q ↦ q.1 < p.1))
    {p : ℕ × ℕ} (hp : p ∈ L) : (L.map fun q ↦ if q.1 = p.1 then q.2 else 0).sum = p.2 := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    rw [List.pairwise_cons] at hpair; rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hpL
    · have hz : (L.map fun r ↦ if r.1 = p.1 then r.2 else 0).sum = 0 :=
        sum_map_eq_zero_of_forall _ _ fun r hr ↦ by simp [(hpair.1 r hr).ne]
      simp [hz]
    · simp [(hpair.1 p hpL).ne', ih hpair.2 hpL]

/-- For nonzero `x`, the leading greedy digit at index `greedyLen x` is nonzero. -/
theorem greedyDigits_top_ne_zero {x : ℕ} (hx : x ≠ 0) : greedyDigits x (greedyLen x) ≠ 0 := by
  have hpos0 : 0 < greedyRemSeq x 0 := by
    rw [greedyRemSeq_zero]; exact_mod_cast Nat.pos_of_ne_zero hx
  have hsteps : 0 < greedySteps x := by
    by_contra h0; have hz : greedySteps x = 0 := by omega
    have hrem := greedyRemSeq_greedySteps x; rw [hz] at hrem; linarith
  have hmem : (greedyLen x, greedyCoeff (x : ℚ)) ∈ greedyTerms x := by
    rw [greedyTerms_def, List.mem_map]
    exact ⟨0, List.mem_range.mpr hsteps, by simp [greedyLen_def, greedyRemSeq_zero]⟩
  rw [greedyDigits_def, digitsOfList_mem (greedyTerms_pairwise_gt x) hmem]
  have hx1 : mersenneNorm 1 ≤ (x : ℚ) := by
    rw [mersenneNorm_one]
    have hxq : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
    linarith
  have hc1 := one_le_greedyCoeff hx1; omega

/-- Every digit of `greedyDigits x` is at most `2`. -/
theorem greedyDigits_le_two (x k : ℕ) : greedyDigits x k ≤ 2 := by
  by_cases hex : ∃ p ∈ greedyTerms x, p.1 = k
  · obtain ⟨p, hp, rfl⟩ := hex
    rw [greedyDigits_def, digitsOfList_mem (greedyTerms_pairwise_gt x) hp]
    have hmem := (greedyTerms_mem_spec hp).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  · push Not at hex
    rw [greedyDigits_def, sum_map_eq_zero_of_forall _ _ fun p hp ↦ by simp [hex p hp]]; omega

private theorem evalBasisSum_digitsOfList (K : ℕ) (L : List (ℕ × ℕ)) (h1 : ∀ p ∈ L, 1 ≤ p.1) :
    evalBasisSum K (fun k ↦ (L.map fun p ↦ if p.1 = k then p.2 else 0).sum) =
      (L.map fun p ↦ if p.1 ≤ K then (p.2 : ℚ) * mersenneNorm p.1 else 0).sum := by
  induction L with
  | nil => simp [evalBasisSum_eq_zero_iff]
  | cons p L ih =>
    have hadd : (fun k ↦ (((p :: L).map fun q ↦ if q.1 = k then q.2 else 0).sum)) =
        fun k ↦ (if k = p.1 then p.2 else 0) +
          (L.map fun q ↦ if q.1 = k then q.2 else 0).sum := by ext k; simp [eq_comm]
    rw [hadd, evalBasisSum_add, evalBasisSum_single,
      ih (fun q hq ↦ h1 q (List.mem_cons_of_mem p hq))]
    have hmem : p.1 ∈ Finset.Icc 1 K ↔ p.1 ≤ K := by
      rw [Finset.mem_Icc]; exact and_iff_right (h1 p List.mem_cons_self)
    rw [List.map_cons, List.sum_cons]; simp only [hmem]

private theorem evalBasisSum_greedyDigits_eq_sum_filter (x K : ℕ) :
    evalBasisSum K (greedyDigits x) = ∑ i ∈ Finset.range (greedySteps x),
      if greedyIndex (greedyRemSeq x i) ≤ K then
        (greedyCoeff (greedyRemSeq x i) : ℚ) * mersenneNorm (greedyIndex (greedyRemSeq x i))
      else 0 := by
  have hev := evalBasisSum_digitsOfList K (greedyTerms x) (fun _ hp ↦ (greedyTerms_mem_spec hp).1)
  have hfun : greedyDigits x =
      fun k ↦ ((greedyTerms x).map fun p ↦ if p.1 = k then p.2 else 0).sum :=
    funext (greedyDigits_def x)
  rw [hfun, hev, greedyTerms_def, List.map_map]; exact list_sum_map_range (greedySteps x) _

/-- Existence of canonical representation: `greedyDigits x` gives a valid canonical
representation of `x` of length `greedyLen x`. -/
theorem isCanonicalForm_greedyDigits (x : ℕ) :
    IsCanonicalForm x (greedyLen x) (greedyDigits x) := by
  rw [isCanonicalForm_iff]
  refine ⟨fun k _ ↦ greedyDigits_le_two x k, fun k hk ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc] at hk; rw [evalBasisSum_greedyDigits_eq_sum_filter]
    by_cases hall : ∀ i < greedySteps x, k ≤ greedyIndex (greedyRemSeq x i)
    · have hz : (∑ i ∈ Finset.range (greedySteps x),
          if greedyIndex (greedyRemSeq x i) ≤ k - 1 then
            (greedyCoeff (greedyRemSeq x i) : ℚ) * mersenneNorm (greedyIndex (greedyRemSeq x i))
          else 0) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have := hall i (Finset.mem_range.mp hi); split_ifs <;> first | omega | rfl
      rw [hz]; exact mersenneNorm_pos hk.1
    · push Not at hall
      set j0 := Nat.find hall
      have hj0 : j0 < greedySteps x ∧ greedyIndex (greedyRemSeq x j0) < k := Nat.find_spec hall
      have hj0_min : ∀ i < j0, k ≤ greedyIndex (greedyRemSeq x i) := fun i hi ↦ by
        have hnot := Nat.find_min hall hi; push Not at hnot; exact hnot (lt_trans hi hj0.1)
      have hsum_congr : (∑ i ∈ Finset.Ico j0 (greedySteps x),
          if greedyIndex (greedyRemSeq x i) ≤ k - 1 then
            (greedyCoeff (greedyRemSeq x i) : ℚ) * mersenneNorm (greedyIndex (greedyRemSeq x i))
          else 0) = ∑ i ∈ Finset.Ico j0 (greedySteps x),
            (greedyCoeff (greedyRemSeq x i) : ℚ) *
              mersenneNorm (greedyIndex (greedyRemSeq x i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
        have hle : greedyIndex (greedyRemSeq x i) ≤ greedyIndex (greedyRemSeq x j0) := by
          rcases eq_or_lt_of_le hi.1 with rfl | hlt
          · exact le_rfl
          · exact (greedyIndex_greedyRemSeq_strictAnti hlt hi.2).le
        split_ifs <;> first | rfl | omega
      have hsplit : (∑ i ∈ Finset.range (greedySteps x),
          if greedyIndex (greedyRemSeq x i) ≤ k - 1 then
            (greedyCoeff (greedyRemSeq x i) : ℚ) * mersenneNorm (greedyIndex (greedyRemSeq x i))
          else 0) = ∑ i ∈ Finset.Ico j0 (greedySteps x),
            if greedyIndex (greedyRemSeq x i) ≤ k - 1 then
              (greedyCoeff (greedyRemSeq x i) : ℚ) *
                mersenneNorm (greedyIndex (greedyRemSeq x i))
            else 0 := by
        symm
        refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) ?_
        intro i hi hni; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hni
        have := hj0_min i (by omega); split_ifs <;> first | omega | rfl
      have hrem : (∑ i ∈ Finset.Ico j0 (greedySteps x),
          (greedyCoeff (greedyRemSeq x i) : ℚ) *
            mersenneNorm (greedyIndex (greedyRemSeq x i))) = greedyRemSeq x j0 := by
        rw [← greedyRemSeq_sub_eq_sum_Ico hj0.1.le le_rfl, greedyRemSeq_greedySteps, sub_zero]
      rw [hsplit, hsum_congr, hrem]
      exact lt_of_lt_of_le (lt_mersenneNorm_greedyIndex_add_one (greedyRemSeq_nonneg x j0))
        (mersenneNorm_le_mersenneNorm_iff.mpr hj0.2)
  · rw [evalBasisSum_greedyDigits_eq_sum_filter]
    have hcongr : (∑ i ∈ Finset.range (greedySteps x),
        if greedyIndex (greedyRemSeq x i) ≤ greedyLen x then
          (greedyCoeff (greedyRemSeq x i) : ℚ) * mersenneNorm (greedyIndex (greedyRemSeq x i))
        else 0) = ∑ i ∈ Finset.range (greedySteps x),
          (greedyCoeff (greedyRemSeq x i) : ℚ) * mersenneNorm (greedyIndex (greedyRemSeq x i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : greedyIndex (greedyRemSeq x i) ≤ greedyLen x := by
        rw [greedyLen_def]
        exact monotone_greedyIndex (by simpa using antitone_greedyRemSeq x (Nat.zero_le i))
      split_ifs; rfl
    rw [hcongr, ← list_sum_map_range]
    have hsum := sum_greedyTerms_eq x; rw [greedyTerms_def, List.map_map] at hsum; exact hsum

/-- Canonical greedy representation packaged as a finitely supported function `ℕ →₀ ℕ`. -/
noncomputable def greedyFinsupp (x : ℕ) : ℕ →₀ ℕ := finsuppOfBasis (greedyLen x) (greedyDigits x)
/-- Definitional unfolding of `greedyFinsupp`. -/
theorem greedyFinsupp_def (x : ℕ) :
    greedyFinsupp x = finsuppOfBasis (greedyLen x) (greedyDigits x) := by rfl
/-- At `x = 0`, `greedyFinsupp 0 = 0`. -/
@[simp, grind =] theorem greedyFinsupp_zero : greedyFinsupp 0 = 0 := by
  rw [greedyFinsupp_def, greedyLen_zero, finsuppOfBasis_def, Finset.Icc_eq_empty (by omega),
    Finset.sum_empty]
/-- Pointwise evaluation `greedyFinsupp x k = greedyDigits x k` for all `k : ℕ`. -/
@[simp, grind =] theorem greedyFinsupp_apply (x k : ℕ) :
    greedyFinsupp x k = greedyDigits x k := by
  rw [greedyFinsupp_def, finsuppOfBasis_apply]; split_ifs with hk
  · rfl
  · rw [Finset.mem_Icc] at hk
    by_cases hk0 : k = 0
    · subst hk0; exact (greedyDigits_zero_right x).symm
    · exact (greedyDigits_eq_zero_of_gt (by omega)).symm

/-- Existence of canonical representation in `Finsupp` form for `greedyFinsupp x`. -/
theorem isCanonicalFinsupp_greedyFinsupp (x : ℕ) : IsCanonicalFinsupp x (greedyFinsupp x) :=
  (isCanonicalForm_greedyDigits x).isCanonicalFinsupp_finsuppOfBasis
/-- Every natural number `x` admits a canonical representation `IsCanonicalForm x K a`. -/
theorem exists_isCanonicalForm (x : ℕ) : ∃ K a, IsCanonicalForm x K a :=
  ⟨greedyLen x, greedyDigits x, isCanonicalForm_greedyDigits x⟩
/-- Every natural number `x` admits a canonical finitely supported representation
`IsCanonicalFinsupp x a`. -/
theorem exists_isCanonicalFinsupp (x : ℕ) : ∃ a : ℕ →₀ ℕ, IsCanonicalFinsupp x a :=
  ⟨greedyFinsupp x, isCanonicalFinsupp_greedyFinsupp x⟩

/-! ### Concrete benchmark decompositions (Appendices A and B) -/

private theorem spectralCoeff_pos_eq {x k : ℕ} (hk : 1 ≤ k) {v : ℤ}
    (hv : (if (3 * x).testBit (k - 1) then (1 : ℤ) else 0) -
      (if (3 * x).testBit k then 1 else 0) = v) : spectralCoeff x k = v := by
  rw [spectralCoeff_apply, spectralDiff_of_pos _ hk, spectralBit_def, spectralBit_def]; exact hv

/-- Spectral length of `x = 7` is `5` (`3 * 7 = 21 = 10101₂`). -/
theorem spectralLen_seven : spectralLen 7 = 5 := by rw [spectralLen_def]; decide
/-- Spectral coefficient `c_1 = 1` for `x = 7`. -/
theorem spectralCoeff_seven_one : spectralCoeff 7 1 = 1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_2 = -1` for `x = 7`. -/
theorem spectralCoeff_seven_two : spectralCoeff 7 2 = -1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_3 = 1` for `x = 7`. -/
theorem spectralCoeff_seven_three : spectralCoeff 7 3 = 1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_4 = -1` for `x = 7`. -/
theorem spectralCoeff_seven_four : spectralCoeff 7 4 = -1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_5 = 1` for `x = 7`. -/
theorem spectralCoeff_seven_five : spectralCoeff 7 5 = 1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Verified spectral form `7 = M_1 - M_2 + M_3 - M_4 + M_5`. -/
theorem isSpectralForm_seven : IsSpectralForm 7 5 (spectralCoeff 7) :=
  spectralLen_seven ▸ isSpectralForm_spectralCoeff 7

private theorem greedyStep_seven_zero :
    greedyIndex (greedyRemSeq 7 0) = 4 ∧ greedyCoeff (greedyRemSeq 7 0) = 1 ∧
      greedyRemSeq 7 1 = 2 :=
  greedyRemSeq_step_one_vals (greedyRemSeq_zero 7) (by omega) mersenneNorm_four mersenneNorm_five
    (by norm_num)
private theorem greedyStep_seven_one :
    greedyIndex (greedyRemSeq 7 1) = 2 ∧ greedyCoeff (greedyRemSeq 7 1) = 2 ∧
      greedyRemSeq 7 2 = 0 :=
  greedyRemSeq_step_of_bounds greedyStep_seven_zero.2.2 (by omega)
    (by rw [mersenneNorm_two]; norm_num) (by rw [mersenneNorm_three]; norm_num)
    (by rw [mersenneNorm_two]; norm_num) (by rw [mersenneNorm_two]; norm_num)
    (by rw [mersenneNorm_two]; norm_num)

/-- Sparse greedy decomposition of `x = 7` is `[(4, 1), (2, 2)]`. -/
theorem greedyTerms_seven : greedyTerms 7 = [(4, 1), (2, 2)] := by
  have hsteps : greedySteps 7 = 2 := by
    refine greedySteps_eq_iff.mpr ⟨greedyStep_seven_one.2.2, fun i hi ↦ ?_⟩
    interval_cases i; exacts [by rw [greedyRemSeq_zero]; norm_num,
      by rw [greedyStep_seven_zero.2.2]; norm_num]
  have hr : List.range 2 = [0, 1] := by decide
  rw [greedyTerms_def, hsteps, hr, List.map_cons, List.map_cons, List.map_nil,
    greedyStep_seven_zero.1, greedyStep_seven_zero.2.1,
    greedyStep_seven_one.1, greedyStep_seven_one.2.1]

/-- Canonical greedy length of `x = 7` is `4`. -/
theorem greedyLen_seven : greedyLen 7 = 4 := by
  simpa [greedyLen_def, greedyRemSeq_zero] using greedyStep_seven_zero.1
/-- Canonical digit `a_1 = 0` for `x = 7`. -/
theorem greedyDigits_seven_one : greedyDigits 7 1 = 0 := by
  rw [greedyDigits_def, greedyTerms_seven]; norm_num
/-- Canonical digit `a_2 = 2` for `x = 7`. -/
theorem greedyDigits_seven_two : greedyDigits 7 2 = 2 := by
  rw [greedyDigits_def, greedyTerms_seven]; norm_num
/-- Canonical digit `a_3 = 0` for `x = 7`. -/
theorem greedyDigits_seven_three : greedyDigits 7 3 = 0 := by
  rw [greedyDigits_def, greedyTerms_seven]; norm_num
/-- Canonical digit `a_4 = 1` for `x = 7`. -/
theorem greedyDigits_seven_four : greedyDigits 7 4 = 1 := by
  rw [greedyDigits_def, greedyTerms_seven]; norm_num
/-- Verified canonical form `7 = 2 * M_2 + 1 * M_4`. -/
theorem isCanonicalForm_seven : IsCanonicalForm 7 4 (greedyDigits 7) :=
  greedyLen_seven ▸ isCanonicalForm_greedyDigits 7

/-- Spectral length of `x = 27` is `7` (`3 * 27 = 81 = 1010001₂`). -/
theorem spectralLen_twentySeven : spectralLen 27 = 7 := by rw [spectralLen_def]; decide
/-- Spectral coefficient `c_1 = 1` for `x = 27`. -/
theorem spectralCoeff_twentySeven_one : spectralCoeff 27 1 = 1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_2 = 0` for `x = 27`. -/
theorem spectralCoeff_twentySeven_two : spectralCoeff 27 2 = 0 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_3 = 0` for `x = 27`. -/
theorem spectralCoeff_twentySeven_three : spectralCoeff 27 3 = 0 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_4 = -1` for `x = 27`. -/
theorem spectralCoeff_twentySeven_four : spectralCoeff 27 4 = -1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_5 = 1` for `x = 27`. -/
theorem spectralCoeff_twentySeven_five : spectralCoeff 27 5 = 1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_6 = -1` for `x = 27`. -/
theorem spectralCoeff_twentySeven_six : spectralCoeff 27 6 = -1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Spectral coefficient `c_7 = 1` for `x = 27`. -/
theorem spectralCoeff_twentySeven_seven : spectralCoeff 27 7 = 1 :=
  spectralCoeff_pos_eq (by omega) (by decide)
/-- Verified spectral form `27 = M_1 - M_4 + M_5 - M_6 + M_7`. -/
theorem isSpectralForm_twentySeven : IsSpectralForm 27 7 (spectralCoeff 27) :=
  spectralLen_twentySeven ▸ isSpectralForm_spectralCoeff 27

private theorem greedyStep_twentySeven_zero :
    greedyIndex (greedyRemSeq 27 0) = 6 ∧ greedyCoeff (greedyRemSeq 27 0) = 1 ∧
      greedyRemSeq 27 1 = 6 :=
  greedyRemSeq_step_one_vals (greedyRemSeq_zero 27) (by omega) mersenneNorm_six mersenneNorm_seven
    (by norm_num)
private theorem greedyStep_twentySeven_one :
    greedyIndex (greedyRemSeq 27 1) = 4 ∧ greedyCoeff (greedyRemSeq 27 1) = 1 ∧
      greedyRemSeq 27 2 = 1 :=
  greedyRemSeq_step_one_vals greedyStep_twentySeven_zero.2.2 (by omega) mersenneNorm_four
    mersenneNorm_five (by norm_num)
private theorem greedyStep_twentySeven_two :
    greedyIndex (greedyRemSeq 27 2) = 2 ∧ greedyCoeff (greedyRemSeq 27 2) = 1 ∧
      greedyRemSeq 27 3 = 0 :=
  greedyRemSeq_step_one_vals greedyStep_twentySeven_one.2.2 (by omega) mersenneNorm_two
    mersenneNorm_three (by norm_num)

/-- Sparse greedy decomposition of `x = 27` is `[(6, 1), (4, 1), (2, 1)]`. -/
theorem greedyTerms_twentySeven : greedyTerms 27 = [(6, 1), (4, 1), (2, 1)] := by
  have hsteps : greedySteps 27 = 3 := by
    refine greedySteps_eq_iff.mpr ⟨greedyStep_twentySeven_two.2.2, fun i hi ↦ ?_⟩
    interval_cases i; exacts [by rw [greedyRemSeq_zero]; norm_num,
      by rw [greedyStep_twentySeven_zero.2.2]; norm_num,
      by rw [greedyStep_twentySeven_one.2.2]; norm_num]
  have hr : List.range 3 = [0, 1, 2] := by decide
  rw [greedyTerms_def, hsteps, hr, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    greedyStep_twentySeven_zero.1, greedyStep_twentySeven_zero.2.1,
    greedyStep_twentySeven_one.1, greedyStep_twentySeven_one.2.1,
    greedyStep_twentySeven_two.1, greedyStep_twentySeven_two.2.1]

/-- Canonical greedy length of `x = 27` is `6`. -/
theorem greedyLen_twentySeven : greedyLen 27 = 6 := by
  simpa [greedyLen_def, greedyRemSeq_zero] using greedyStep_twentySeven_zero.1
/-- Canonical digit `a_1 = 0` for `x = 27`. -/
theorem greedyDigits_twentySeven_one : greedyDigits 27 1 = 0 := by
  rw [greedyDigits_def, greedyTerms_twentySeven]; norm_num
/-- Canonical digit `a_2 = 1` for `x = 27`. -/
theorem greedyDigits_twentySeven_two : greedyDigits 27 2 = 1 := by
  rw [greedyDigits_def, greedyTerms_twentySeven]; norm_num
/-- Canonical digit `a_3 = 0` for `x = 27`. -/
theorem greedyDigits_twentySeven_three : greedyDigits 27 3 = 0 := by
  rw [greedyDigits_def, greedyTerms_twentySeven]; norm_num
/-- Canonical digit `a_4 = 1` for `x = 27`. -/
theorem greedyDigits_twentySeven_four : greedyDigits 27 4 = 1 := by
  rw [greedyDigits_def, greedyTerms_twentySeven]; norm_num
/-- Canonical digit `a_5 = 0` for `x = 27`. -/
theorem greedyDigits_twentySeven_five : greedyDigits 27 5 = 0 := by
  rw [greedyDigits_def, greedyTerms_twentySeven]; norm_num
/-- Canonical digit `a_6 = 1` for `x = 27`. -/
theorem greedyDigits_twentySeven_six : greedyDigits 27 6 = 1 := by
  rw [greedyDigits_def, greedyTerms_twentySeven]; norm_num
/-- Verified canonical form `27 = M_2 + M_4 + M_6`. -/
theorem isCanonicalForm_twentySeven : IsCanonicalForm 27 6 (greedyDigits 27) :=
  greedyLen_twentySeven ▸ isCanonicalForm_greedyDigits 27

private theorem greedyStep_nineteen_zero :
    greedyIndex (greedyRemSeq 19 0) = 5 ∧ greedyCoeff (greedyRemSeq 19 0) = 1 ∧
      greedyRemSeq 19 1 = 26 / 3 :=
  greedyRemSeq_step_one_vals (greedyRemSeq_zero 19) (by omega) mersenneNorm_five mersenneNorm_six
    (by norm_num)
private theorem greedyStep_nineteen_one :
    greedyIndex (greedyRemSeq 19 1) = 4 ∧ greedyCoeff (greedyRemSeq 19 1) = 1 ∧
      greedyRemSeq 19 2 = 11 / 3 :=
  greedyRemSeq_step_one_vals greedyStep_nineteen_zero.2.2 (by omega) mersenneNorm_four
    mersenneNorm_five (by norm_num)
private theorem greedyStep_nineteen_two :
    greedyIndex (greedyRemSeq 19 2) = 3 ∧ greedyCoeff (greedyRemSeq 19 2) = 1 ∧
      greedyRemSeq 19 3 = 4 / 3 :=
  greedyRemSeq_step_one_vals greedyStep_nineteen_one.2.2 (by omega) mersenneNorm_three
    mersenneNorm_four (by norm_num)
private theorem greedyStep_nineteen_three :
    greedyIndex (greedyRemSeq 19 3) = 2 ∧ greedyCoeff (greedyRemSeq 19 3) = 1 ∧
      greedyRemSeq 19 4 = 1 / 3 :=
  greedyRemSeq_step_one_vals greedyStep_nineteen_two.2.2 (by omega) mersenneNorm_two
    mersenneNorm_three (by norm_num)
private theorem greedyStep_nineteen_four :
    greedyIndex (greedyRemSeq 19 4) = 1 ∧ greedyCoeff (greedyRemSeq 19 4) = 1 ∧
      greedyRemSeq 19 5 = 0 :=
  greedyRemSeq_step_one_vals greedyStep_nineteen_three.2.2 (by omega) mersenneNorm_one
    mersenneNorm_two (by norm_num)

/-- Initial remainder `R_0 = 19`. -/
theorem greedyRemSeq_nineteen_zero : greedyRemSeq 19 0 = 19 := by rw [greedyRemSeq_zero]; norm_num
/-- Remainder `R_1 = 26 / 3` for `x = 19`. -/
theorem greedyRemSeq_nineteen_one : greedyRemSeq 19 1 = 26 / 3 := greedyStep_nineteen_zero.2.2
/-- Remainder `R_2 = 11 / 3` for `x = 19`. -/
theorem greedyRemSeq_nineteen_two : greedyRemSeq 19 2 = 11 / 3 := greedyStep_nineteen_one.2.2
/-- Remainder `R_3 = 4 / 3` for `x = 19`. -/
theorem greedyRemSeq_nineteen_three : greedyRemSeq 19 3 = 4 / 3 := greedyStep_nineteen_two.2.2
/-- Remainder `R_4 = 1 / 3` for `x = 19`. -/
theorem greedyRemSeq_nineteen_four : greedyRemSeq 19 4 = 1 / 3 := greedyStep_nineteen_three.2.2
/-- Final remainder `R_5 = 0` for `x = 19`. -/
theorem greedyRemSeq_nineteen_five : greedyRemSeq 19 5 = 0 := greedyStep_nineteen_four.2.2

/-- Sparse greedy decomposition of `x = 19` is `[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1)]`. -/
theorem greedyTerms_nineteen :
    greedyTerms 19 = [(5, 1), (4, 1), (3, 1), (2, 1), (1, 1)] := by
  have hsteps : greedySteps 19 = 5 := by
    refine greedySteps_eq_iff.mpr ⟨greedyRemSeq_nineteen_five, fun i hi ↦ ?_⟩
    interval_cases i
    · rw [greedyRemSeq_nineteen_zero]; norm_num
    · rw [greedyRemSeq_nineteen_one]; norm_num
    · rw [greedyRemSeq_nineteen_two]; norm_num
    · rw [greedyRemSeq_nineteen_three]; norm_num
    · rw [greedyRemSeq_nineteen_four]; norm_num
  have hr : List.range 5 = [0, 1, 2, 3, 4] := by decide
  rw [greedyTerms_def, hsteps, hr, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, List.map_cons, List.map_nil,
    greedyStep_nineteen_zero.1, greedyStep_nineteen_zero.2.1,
    greedyStep_nineteen_one.1, greedyStep_nineteen_one.2.1,
    greedyStep_nineteen_two.1, greedyStep_nineteen_two.2.1,
    greedyStep_nineteen_three.1, greedyStep_nineteen_three.2.1,
    greedyStep_nineteen_four.1, greedyStep_nineteen_four.2.1]

/-- Canonical greedy length of `x = 19` is `5`. -/
theorem greedyLen_nineteen : greedyLen 19 = 5 := by
  simpa [greedyLen_def, greedyRemSeq_zero] using greedyStep_nineteen_zero.1

/-- All canonical digits on `1 ≤ k ≤ 5` for `x = 19` equal `1`. -/
theorem greedyDigits_nineteen : ∀ k ∈ Finset.Icc 1 5, greedyDigits 19 k = 1 := by
  intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  rw [greedyDigits_def, greedyTerms_nineteen]; interval_cases k <;> norm_num

/-- Verified canonical form `19 = M_5 + M_4 + M_3 + M_2 + M_1`. -/
theorem isCanonicalForm_nineteen : IsCanonicalForm 19 5 (greedyDigits 19) :=
  greedyLen_nineteen ▸ isCanonicalForm_greedyDigits 19

attribute [nolint defsWithUnderscore]
  greedyIndex greedyCoeff greedyNextRem greedyRemSeq greedySteps greedyTerms greedyLen greedyDigits
  greedyFinsupp

end Papers.arxiv_2609_25091
