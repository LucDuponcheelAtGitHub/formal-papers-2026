module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.Prerequisites.NumberTheory.UnitEquation.NConjecture.LowerBound
public import Papers.arxiv_2610_16323.Four

import Papers.arxiv_2610_16323.GeneralCase
import Papers.arxiv_2610_16323.OddCase

/-!
# Complete Synthesis and Disproof of Ramaekers's Conjecture for All $n \ge 4$

This module synthesizes the case-by-case lower bounds formalized in `arXiv:2610.16323v1` — namely
Adamczewski's quartic polynomial construction at $n = 4$ (`Papers.arxiv_2610_16323.Four`),
Hölzl, Kleine, and Stephan's Pell-type odd-arity construction at $n = 5$
(`Papers.arxiv_2610_16323.OddCase`), and Hölzl, Kleine, and Stephan's factorial-power general
construction for $n \ge 6$ (`Papers.arxiv_2610_16323.GeneralCase`) — together with Browkin and
Brzeziński's $n = 3$ equivalence (`PaperLib.NumberTheory.UnitEquation.NConjecture.LowerBound`)
to give the complete status of `DiophantineQuality.RamaekersConjecture n` across all arities
$n \in \mathbb{N}$:

1. **Degenerate arities $n < 3$**: for $n \in \{0, 1, 2\}$, `ramaekersTuples n` is finite and
   therefore satisfies $\mathrm{quality}(R(n)) = 0$
   (`Papers.arxiv_2610_16323.quality_ramaekersTuples_eq_zero_of_lt_three`).
2. **Uniform lower bound and disproof for all $n \ge 4$**: for every integer $n \ge 4$,
   $\mathrm{quality}(R(n)) \ge 9 / 8 > 1$
   (`Papers.arxiv_2610_16323.quality_ramaekersTuples_ge_nine_eighths`,
   `Papers.arxiv_2610_16323.one_lt_quality_ramaekersTuples`), refuting
   `DiophantineQuality.RamaekersConjecture n` for every $n \ge 4$
   (`Papers.arxiv_2610_16323.not_ramaekersConjecture`,
   `Papers.arxiv_2610_16323.not_forall_ramaekersConjecture`) and reducing
   `RamaekersConjecture n` for $n \ge 3$ to $n = 3 \wedge \mathrm{AbcConjecture}$
   (`Papers.arxiv_2610_16323.ramaekersConjecture_iff_of_three_le`).
3. **Proof-step sign witness in Section 6**: concrete verification at $k = 0$ (`evalSeq 0 = 19`)
   that omitting absolute values on $(8 - u_k)$ in the displayed radical bound on lines 676–678
   reverses the sign of the right-hand side
   (`Papers.arxiv_2610_16323.Four.not_radical_prod_tup_evalSeq_zero_le_unflipped`).

## Main declarations

* `Papers.arxiv_2610_16323.quality_ramaekersTuples_eq_zero_of_lt_three`: vanishing of
  $\mathrm{quality}(R(n))$ for $n < 3$.
* `Papers.arxiv_2610_16323.quality_ramaekersTuples_ge_nine_eighths`,
  `Papers.arxiv_2610_16323.one_lt_quality_ramaekersTuples`: uniform lower bound
  $9 / 8 \le \mathrm{quality}(R(n))$ and strict inequality $1 < \mathrm{quality}(R(n))$ for all
  $n \ge 4$.
* `Papers.arxiv_2610_16323.not_ramaekersConjecture`,
  `Papers.arxiv_2610_16323.not_forall_ramaekersConjecture`,
  `Papers.arxiv_2610_16323.ramaekersConjecture_iff_of_three_le`: disproof of
  `RamaekersConjecture n` for all $n \ge 4$, refutation of the universally quantified conjecture
  for $n \ge 3$, and exact equivalence with $n = 3 \wedge \mathrm{AbcConjecture}$ in the range
  $n \ge 3$.
* `Papers.arxiv_2610_16323.Four.not_radical_prod_tup_evalSeq_zero_le_unflipped`: witness at
  $k = 0$ confirming the sign flip `(u_k - 8)` vs. `(8 - u_k)` in the displayed radical inequality
  of Section 6.

## Source correspondence

* Title, Abstract, and Section 1 (`\label{introduction}`, line 93 of
  `main.tex`, `arXiv:2610.16323v1`), combining Sections 4.1, 4.2,
  4.3, and 6:
  * Degenerate arities $n < 3$:
    `Papers.arxiv_2610_16323.quality_ramaekersTuples_eq_zero_of_lt_three`.
  * Disproof of Ramaekers's conjecture for all $n \ge 4$ (line 93, Section 4.1 lines 503–505,
    Section 4.2 lines 595–597, Section 6 lines 639–641):
    `Papers.arxiv_2610_16323.quality_ramaekersTuples_ge_nine_eighths`,
    `Papers.arxiv_2610_16323.one_lt_quality_ramaekersTuples`,
    `Papers.arxiv_2610_16323.not_ramaekersConjecture`,
    `Papers.arxiv_2610_16323.not_forall_ramaekersConjecture`.
  * Classification for $n \ge 3$ combining Section 4.3 (line 616) and `LowerBound`:
    `Papers.arxiv_2610_16323.ramaekersConjecture_iff_of_three_le`.
  * Section 6 displayed radical bound sign note (lines 676–678):
    `Papers.arxiv_2610_16323.Four.not_radical_prod_tup_evalSeq_zero_le_unflipped`.

## Formalization Notes

* In the displayed radical calculation in Section 6 (lines 676–678), the second factor is written
  `(8 - u_k)` without absolute values; since `u_k ≥ 19`, `8 - u_k < 0` makes the literal product
  negative whereas `radical` is strictly positive, as witnessed at `k = 0` (`u_0 = 19`) by
  `Papers.arxiv_2610_16323.Four.not_radical_prod_tup_evalSeq_zero_le_unflipped` (repaired as
  `evalSeq k - 8` in `Papers.arxiv_2610_16323.Four.radical_prod_tup_evalSeq_le_poly`).
-/

public section

open DiophantineQuality UniqueFactorizationMonoid
open TauCeti (AbcConjecture)

namespace Papers.arxiv_2610_16323

/-! ### 1. Degenerate Arities $n < 3$ -/

/-- For degenerate arities $n < 3$ ($n \in \{0, 1, 2\}$), Ramaekers's set $R(n)$ is finite and
therefore has set quality $\mathrm{quality}(R(n)) = 0$. -/
theorem quality_ramaekersTuples_eq_zero_of_lt_three {n : ℕ} (hn : n < 3) :
    quality (ramaekersTuples n) = 0 := by
  match n with
  | 0 =>
    exact quality_eq_zero_of_finite (Set.toFinite _)
  | 1 =>
    refine quality_eq_zero_of_finite ((Set.finite_singleton (0 : Fin 1 → ℤ)).subset fun a ha ↦ ?_)
    have hsum := (mem_ramaekersTuples_iff.mp ha).1
    rw [Fin.sum_univ_one] at hsum
    ext i
    rw [Subsingleton.elim i 0]
    exact hsum
  | 2 =>
    have hle := quality_ramaekersTuples_le_nConjectureTuples (by decide : 2 ≤ 2)
    rw [quality_nConjectureTuples_eq_zero_of_lt_three (by decide : 2 < 3)] at hle
    exact le_antisymm hle zero_le
  | n + 3 => omega

/-! ### 2. Global Disproof of Ramaekers's Conjecture for All $n \ge 4$ -/

private lemma nine_eighths_le_five_thirds : (9 / 8 : ENNReal) ≤ 5 / 3 := by
  have h53 : ENNReal.ofReal ((5 : ℝ) / 3) = (5 / 3 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h98 : ENNReal.ofReal ((9 : ℝ) / 8) = (9 / 8 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← h98, ← h53]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private lemma nine_eighths_le_five_fourths : (9 / 8 : ENNReal) ≤ 5 / 4 := by
  have h54 : ENNReal.ofReal ((5 : ℝ) / 4) = (5 / 4 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h98 : ENNReal.ofReal ((9 : ℝ) / 8) = (9 / 8 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← h98, ← h54]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Uniform quality lower bound across all arities $n \ge 4$: combining $n = 4$ (`9 / 8`), $n = 5$
(`5 / 3`), and $n \ge 6$ (`5 / 4`) gives $(9 / 8 : \text{ENNReal}) \le \mathrm{quality}(R(n))$ for
every $n \ge 4$. -/
theorem quality_ramaekersTuples_ge_nine_eighths {n : ℕ} (hn : 4 ≤ n) :
    (9 / 8 : ENNReal) ≤ quality (ramaekersTuples n) := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · exact quality_ramaekersTuples_four_ge
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn5) with rfl | hn6
    · have h5 : (5 / 3 : ENNReal) ≤ quality (ramaekersTuples 5) :=
        le_trans
          (quality_factorFreeTuples_ge_of_odd_of_disjoint ⟨2, rfl⟩ (by decide)
            (Finset.disjoint_empty_left _))
          (quality_factorFreeTuples_le_ramaekersTuples ∅ 5)
      exact le_trans nine_eighths_le_five_thirds h5
    · have h6 : (5 / 4 : ENNReal) ≤ quality (ramaekersTuples n) :=
        le_trans
          (quality_factorFreeTuples_ge (Nat.succ_le_of_lt hn6) (Finset.disjoint_empty_left _))
          (quality_factorFreeTuples_le_ramaekersTuples ∅ n)
      exact le_trans nine_eighths_le_five_fourths h6

/-- For every integer $n \ge 4$, the set quality of `ramaekersTuples n` strictly exceeds $1$. -/
theorem one_lt_quality_ramaekersTuples {n : ℕ} (hn : 4 ≤ n) :
    1 < quality (ramaekersTuples n) := by
  have hlt : (1 : ENNReal) < 9 / 8 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  exact lt_of_lt_of_le hlt (quality_ramaekersTuples_ge_nine_eighths hn)

/-- **Disproof of Ramaekers's conjecture for all $n \ge 4$**: for every integer $n \ge 4$,
`DiophantineQuality.RamaekersConjecture n` ($\mathrm{quality}(R(n)) = 1$) is false. -/
theorem not_ramaekersConjecture {n : ℕ} (hn : 4 ≤ n) : ¬RamaekersConjecture n := by
  rw [ramaekersConjecture_def]
  exact (one_lt_quality_ramaekersTuples hn).ne'

/-- Ramaekers's conjecture fails globally over the arity range $n \ge 3$. -/
theorem not_forall_ramaekersConjecture : ¬∀ n ≥ 3, RamaekersConjecture n :=
  fun h ↦ not_ramaekersConjecture (by decide : 4 ≤ 4) (h 4 (by decide))

/-- Complete classification of `DiophantineQuality.RamaekersConjecture n` for $n \ge 3$: it holds
if and only if $n = 3$ and the Masser–Oesterlé $abc$-conjecture (`TauCeti.AbcConjecture`) holds. -/
theorem ramaekersConjecture_iff_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    RamaekersConjecture n ↔ n = 3 ∧ AbcConjecture := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · simpa using ramaekersConjecture_three_iff_abcConjecture
  · have hne : n ≠ 3 := by omega
    exact ⟨fun hR ↦ (not_ramaekersConjecture (Nat.succ_le_of_lt hn4) hR).elim,
      fun ⟨heq, _⟩ ↦ (hne heq).elim⟩

/-! ### 3. Proof-Step Sign Witness for Section 6 -/

/-- At `k = 0` (`Four.evalSeq 0 = 19`), the literal unflipped expression in lines 676–678 of
Section 6 with factor `(8 - evalSeq 0) = -11` is strictly negative while the product radical on the
left-hand side is strictly positive, confirming the necessity of the absolute-value sign flip
`evalSeq k - 8` in `Four.radical_prod_tup_evalSeq_le_poly`. -/
theorem Four.not_radical_prod_tup_evalSeq_zero_le_unflipped :
    ¬((UniqueFactorizationMonoid.radical (∏ i, Four.tup (Four.evalSeq 0) i) : ℤ) ≤
      105 * Four.evalSeq 0 * (8 - Four.evalSeq 0) *
        (Four.evalSeq 0 ^ 2 + 20 * Four.evalSeq 0 + 280) *
        UniqueFactorizationMonoid.radical (2 * Four.evalSeq 0 - 3) *
        Four.tup (Four.evalSeq 0) 3) := by
  have heval0 : Four.evalSeq 0 = 19 := by
    rw [Four.evalSeq_def]
    norm_num
  have hrad_lhs : 0 < (UniqueFactorizationMonoid.radical
      (∏ i, Four.tup (Four.evalSeq 0) i) : ℤ) :=
    Int.radical_pos _
  have hrad_35 : 0 < (UniqueFactorizationMonoid.radical (2 * Four.evalSeq 0 - 3) : ℤ) :=
    Int.radical_pos _
  have htup3 : 0 < Four.tup (Four.evalSeq 0) 3 :=
    zero_lt_one.trans (Four.one_lt_tup_three (Four.nineteen_le_evalSeq 0))
  have hneg_coeff :
      105 * Four.evalSeq 0 * (8 - Four.evalSeq 0) *
        (Four.evalSeq 0 ^ 2 + 20 * Four.evalSeq 0 + 280) < 0 := by
    rw [heval0]
    norm_num
  have hrhs_neg :
      105 * Four.evalSeq 0 * (8 - Four.evalSeq 0) *
        (Four.evalSeq 0 ^ 2 + 20 * Four.evalSeq 0 + 280) *
        UniqueFactorizationMonoid.radical (2 * Four.evalSeq 0 - 3) *
        Four.tup (Four.evalSeq 0) 3 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg_coeff hrad_35) htup3
  exact not_le_of_gt (hrhs_neg.trans hrad_lhs)

end Papers.arxiv_2610_16323
