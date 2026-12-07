module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Kui Cai, Tony Q. S. Quek, "On
   the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel",
   arXiv:2601.07547 (v2), https://arxiv.org/abs/2601.07547. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07547.SwapIntersections
public import Papers.arxiv_2601_07547.NonSwapBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Claim 4, Lemma 5, Theorem 1 Upper Bounds, Binary Refutation, and Reconstruction Corollaries

This module assembles the adjacent-swap intersection analysis from `SwapIntersections.lean` with
the non-swap pairwise bounds from `NonSwapBounds.lean` to prove the main upper bounds and
reconstruction-code corollaries of Wentu Song, Kui Cai, and Tony Q. S. Quek, *On the Sequence
Reconstruction Problem for the Single-Deletion Two-Substitution Channel*, `arXiv:2601.07547v2`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.m_le_n_sub_sigmas`: run-count bound $m + \sigma_1 + \sigma_2 \le n$.
* `Papers.arxiv_2601_07547.claim_four_one_exact`,
  `Papers.arxiv_2601_07547.claim_four_two_exact`,
  `Papers.arxiv_2601_07547.claim_four_one_le`,
  `Papers.arxiv_2601_07547.claim_four_two_le`: repaired exact forms and verbatim upper-bound
  forms of Claim 4.
* `Papers.arxiv_2601_07547.eq_Sum_L_EE`: boundary diagonal-union upper bound at $\tau = m - 1$.
* `Papers.arxiv_2601_07547.lem_both_i1_i2`: Lemma 5 quadratic upper bound for adjacent-swap
  pairs over any alphabet size $q \ge 2$.
* `Papers.arxiv_2601_07547.main_thm_upper`: Theorem 1 upper bound for all pairs with
  $d_{\mathrm{H}}(\bm x, \bm x') \ge 2$.
* `Papers.arxiv_2601_07547.lem_both_i1_i2_binary`,
  `Papers.arxiv_2601_07547.main_thm_upper_binary`,
  `Papers.arxiv_2601_07547.forall_lt_binary_claimed_tight`,
  `Papers.arxiv_2601_07547.not_main_thm_tight_binary`,
  `Papers.arxiv_2601_07547.not_main_thm_tight_binary_eventually`: sharper binary upper bound
  $3n^2 - 18n + O(1)$ and disproof of the claimed $3n^2 - 17n + O(1)$ binary tightness.
* `Papers.arxiv_2601_07547.readCoverage_delSubBall_le`,
  `Papers.arxiv_2601_07547.isReconstructionCode_delSubBall_of_minDist`,
  `Papers.arxiv_2601_07547.main_thm_nonvacuous`: read-coverage bound, reconstruction-code
  sufficiency, and a concrete non-degenerate ternary code witness.

## Source correspondence

* Section III.A, Claim 4 (lines 1244–1256): `claim_four_one_exact`, `claim_four_two_exact`,
  `claim_four_one_le`, `claim_four_two_le`.
* Section III.A, Eq. (11) (`\label{Sum-L-EE}`, lines 1293–1304): `m_le_n_sub_sigmas`,
  `eq_Sum_L_EE`.
* Section III.A, Lemma 5 (`\label{lem-both-i1-i2}`, lines 1289–1389): `lem_both_i1_i2`.
* Section II, Theorem 1 (`\label{main-thm}`, lines 269–299): `main_thm_upper`,
  `readCoverage_delSubBall_le`, `isReconstructionCode_delSubBall_of_minDist`.

## Formalization Notes

* Claim 4 (lines 1244–1256): exact linear terms decrease by $\delta_1 (q - 1) n$ on the left and
  $\delta_2 (q - 1) n$ on the right due to the Claim 8 / Claim 8' overlaps; the stated upper
  bounds hold verbatim (`claim_four_one_le`, `claim_four_two_le`).
* Eq. (11) (lines 1299–1302): dropping $-(q^2 - 8q + 4)(\sigma_1 + \sigma_2)$ requires $q \ge 8$;
  retaining the full factor $2(q - 1)n + q^2 - 8q + 4 \ge 0$ (for $n \ge 4$) makes the proof of
  Lemma 5 valid for every $q \ge 2$.
* Theorem 1 tightness at $q = 2$ (lines 278–282, 1391–1401): for $q = 2$, every pair with
  $d_{\mathrm{H}}(\bm x, \bm x') \ge 2$ satisfies
  $|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \le 3n^2 - 18n + O(1)$ (`main_thm_upper_binary`),
  refuting asymptotic attainability of $3n^2 - 17n + O(1)$ (`not_main_thm_tight_binary`,
  `not_main_thm_tight_binary_eventually`).
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Run Count Bound, Claim 4, and Boundary Diagonal-Union Estimate -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

/-- Additive run-count bound $m + \sigma_1 + \sigma_2 \le n$ for any adjacent-swap run
decomposition. -/
theorem m_le_n_sub_sigmas (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    m + sigma1 j τ + sigma2 j τ ≤ n := by
  have h1 := hs.numRuns_le_sub
  have h2 := hs.tau_succ_lt_left
  omega

/-- Repaired exact cardinality bounds for the left diagonal union minus $E^{i_1} \cup E^{i_2}$
when $1 \le \tau$ ($0$-based), incorporating the correction indicator $\delta_1$. -/
theorem claim_four_one_exact (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') (hτ : 1 ≤ τ.val) :
    let M := eSingle x x' i₁ ∪ eSingle x x' i₂
    let δ₁ : ℤ := if sigma1 j τ = 0 ∧ 2 ≤ τ.val then
        if x (j ⟨τ.val - 1, by omega⟩) = x i₂ then 1 else 0 else 0
    let main : ℤ := ((q : ℤ) - 1) *
        (2 * (τ.val : ℤ) - 2 + (if 0 < sigma1 j τ then 1 else 0) - δ₁) * (n : ℤ) +
      ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * ((τ.val : ℤ) + 1)
    main - (2 * (q : ℤ) ^ 2 + 18 * (q : ℤ)) ≤ ((leftDiagUnion x x' j τ \ M).card : ℤ) ∧
      ((leftDiagUnion x x' j τ \ M).card : ℤ) ≤ main + 18 * (q : ℤ) :=
  card_leftDiagUnion_sdiff_eSingle hs hτ

/-- Repaired exact cardinality bounds for the right diagonal union minus $E^{i_1} \cup E^{i_2}$
when $\tau + 2 < m$ ($0$-based), incorporating the correction indicator $\delta_2$. -/
theorem claim_four_two_exact (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') (hτ : τ.val + 2 < m) :
    let M := eSingle x x' i₁ ∪ eSingle x x' i₂
    let δ₂ : ℤ := if sigma2 j τ = 0 ∧ τ.val + 3 < m then
        if x (j ⟨τ.val + 2, by omega⟩) = x i₁ then 1 else 0 else 0
    let r : ℤ := ((m - 2 - τ.val : ℕ) : ℤ)
    let main : ℤ := ((q : ℤ) - 1) *
        (2 * r - 2 + (if 0 < sigma2 j τ then 1 else 0) - δ₂) * (n : ℤ) +
      ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * (r + 1)
    main - (2 * (q : ℤ) ^ 2 + 18 * (q : ℤ)) ≤ ((rightDiagUnion x x' j τ \ M).card : ℤ) ∧
      ((rightDiagUnion x x' j τ \ M).card : ℤ) ≤ main + 18 * (q : ℤ) :=
  card_rightDiagUnion_sdiff_eSingle hs hτ

/-- Verbatim upper-bound form of the left diagonal-union estimate when $1 \le \tau$ ($0$-based). -/
theorem claim_four_one_le (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') (hτ : 1 ≤ τ.val) :
    ((leftDiagUnion x x' j τ \ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) ≤
      ((q : ℤ) - 1) * (2 * (τ.val : ℤ) - 2 + (if 0 < sigma1 j τ then 1 else 0)) * (n : ℤ) +
        ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * ((τ.val : ℤ) + 1) + 18 * (q : ℤ) := by
  have h := (claim_four_one_exact hs hτ).2
  have hq : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hs.swap.two_le_q
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  set δ : ℤ := if sigma1 j τ = 0 ∧ 2 ≤ τ.val then
      if x (j ⟨τ.val - 1, by omega⟩) = x i₂ then 1 else 0 else 0
  have hδ : (0 : ℤ) ≤ δ := by dsimp [δ]; split_ifs <;> omega
  have hprod : (0 : ℤ) ≤ ((q : ℤ) - 1) * δ * (n : ℤ) :=
    mul_nonneg (mul_nonneg (by omega) hδ) hn
  linarith

/-- Verbatim upper-bound form of the right diagonal-union estimate when $\tau + 2 < m$
($0$-based). -/
theorem claim_four_two_le (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') (hτ : τ.val + 2 < m) :
    ((rightDiagUnion x x' j τ \ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) ≤
      ((q : ℤ) - 1) *
          (2 * ((m - 2 - τ.val : ℕ) : ℤ) - 2 + (if 0 < sigma2 j τ then 1 else 0)) * (n : ℤ) +
        ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * (((m - 2 - τ.val : ℕ) : ℤ) + 1) + 18 * (q : ℤ) := by
  have h := (claim_four_two_exact hs hτ).2
  have hq : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hs.swap.two_le_q
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  set δ : ℤ := if sigma2 j τ = 0 ∧ τ.val + 3 < m then
      if x (j ⟨τ.val + 2, by omega⟩) = x i₁ then 1 else 0 else 0
  have hδ : (0 : ℤ) ≤ δ := by dsimp [δ]; split_ifs <;> omega
  have hprod : (0 : ℤ) ≤ ((q : ℤ) - 1) * δ * (n : ℤ) :=
    mul_nonneg (mul_nonneg (by omega) hδ) hn
  linarith

private lemma coeff_nonneg_of_four_le {n q : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n) :
    (0 : ℤ) ≤ 2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) := by
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hn' : (4 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith

private lemma sigma_excess_nonpos {n q s : ℕ} (hq : 2 ≤ q) (hn : 8 ≤ n) :
    -((2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4)) * (s : ℤ)) +
        (if 0 < s then (1 : ℤ) else 0) * (((q : ℤ) - 1) * (n : ℤ)) ≤ 0 := by
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hn' : (8 : ℤ) ≤ n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hs1 : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hA : (0 : ℤ) ≤ 2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) :=
      coeff_nonneg_of_four_le hq (by omega)
    nlinarith

/-- Upper bound on the left diagonal union minus $E^{i_1} \cup E^{i_2}$ at the right boundary
$\tau + 2 = m$ ($0$-based) for $n \ge 8$, retaining the nonnegative factor
$2(q - 1)n + q^2 - 8q + 4$ on $\sigma_2$. -/
theorem eq_Sum_L_EE (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτm : τ.val + 2 = m) (hτ1 : 1 ≤ τ.val) (hn : 8 ≤ n) :
    ((leftDiagUnion x x' j τ \ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) ≤
      2 * ((q : ℤ) - 1) * (n : ℤ) ^ 2 + ((q : ℤ) ^ 2 - 14 * (q : ℤ) + 10) * (n : ℤ) -
        (2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4)) * (sigma2 j τ : ℤ) -
        (q : ℤ) ^ 2 + 26 * (q : ℤ) - 4 := by
  have hq := hs.swap.two_le_q
  have h4 := claim_four_one_le hs hτ1
  have hm_le : (m : ℤ) ≤ (n : ℤ) - (sigma1 j τ : ℤ) - (sigma2 j τ : ℤ) := by
    have := m_le_n_sub_sigmas hs; omega
  have hτ_eq : (τ.val : ℤ) = (m : ℤ) - 2 := by omega
  have hA : (0 : ℤ) ≤ 2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) :=
    coeff_nonneg_of_four_le hq (by omega)
  have hm_mul : (m : ℤ) * (2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4)) ≤
      ((n : ℤ) - (sigma1 j τ : ℤ) - (sigma2 j τ : ℤ)) *
        (2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4)) :=
    mul_le_mul_of_nonneg_right hm_le hA
  have hσ₁ := sigma_excess_nonpos (s := sigma1 j τ) hq hn
  rw [hτ_eq] at h4
  linarith

/-! ### Auxiliary Structural Lemmas for Adjacent-Swap Bounds -/

private lemma card_delSubBallInter_le_pow {N Q : ℕ} (u u' : Fin N → Fin Q) :
    (delSubBallInter 1 2 u u').card ≤ Q ^ (N - 1) := by
  simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (delSubBallInter 1 2 u u')

private lemma leftDiagUnion_eq_empty_of_zero (hτ : τ.val = 0) :
    leftDiagUnion x x' j τ = ∅ := by
  ext v; simp [mem_leftDiagUnion, hτ]

private lemma rightDiagUnion_eq_empty_of_end (hτm : τ.val + 2 = m) :
    rightDiagUnion x x' j τ = ∅ := by
  ext v; simp only [mem_rightDiagUnion, notMem_empty, iff_false, not_exists, not_and]
  intro ℓ hℓ; have := ℓ.isLt; omega

private lemma card_delSubBallInter_le_decomp (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤
      ((leftDiagUnion x x' j τ \ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) +
        ((rightDiagUnion x x' j τ \ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) +
        ((eSingle x x' i₁ ∪ eSingle x x' i₂).card : ℤ) +
        (if 1 ≤ τ.val ∧ τ'.val + 2 < m' then ((q : ℤ) - 1) * (n : ℤ) else 0) +
        (if τ.val + 2 < m ∧ 1 ≤ τ'.val then ((q : ℤ) - 1) * (n : ℤ) else 0) +
        84 * (q : ℤ) - 80 := by
  have hq := hs.swap.two_le_q
  obtain ⟨A, _, hA_card, hdecomp⟩ := claim_two hs
  set L := leftDiagUnion x x' j τ
  set R := rightDiagUnion x x' j τ
  set M := eSingle x x' i₁ ∪ eSingle x x' i₂
  set Ω := omegaSet x x' i₁ i₂ j τ
  set C₁ := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
  set C₂ := runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)
  have hΩ_sub : Ω ⊆ (L \ M) ∪ (R \ M) ∪ M := fun v hv ↦ by
    rcases mem_omegaSet.mp hv with hvL | hvR | hvM
    · by_cases hm : v ∈ M
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hvL, hm⟩))
    · by_cases hm : v ∈ M
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hvR, hm⟩))
    · exact mem_union_right _ hvM
  have hΩ_le : Ω.card ≤ (L \ M).card + (R \ M).card + M.card :=
    (card_le_card hΩ_sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hcross := card_omega_union_cross_le hs
  dsimp only at hcross
  have htop : (delSubBallInter 1 2 x x').card ≤ (Ω ∪ C₁ ∪ C₂).card + A.card := by
    rw [hdecomp, ← omegaSet_def]; exact card_union_le (Ω ∪ C₁ ∪ C₂) A
  have hA_z : (A.card : ℤ) ≤ 84 * (q : ℤ) - 84 := by
    have : (A.card : ℤ) ≤ (14 * (6 * q - 6) : ℕ) := by exact_mod_cast hA_card
    have h6 : 6 ≤ 6 * q := by omega
    zify [h6] at this; linarith
  zify at hΩ_le htop
  linarith

private lemma tau'_end_of_tau_end_sigma2_zero (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτm : τ.val + 2 = m) (hσ₂ : sigma2 j τ = 0) :
    τ'.val + 2 = m' := by
  have hτ1 := hs.tau_succ_lt_left
  have hτ'1 := hs.tau_succ_lt_right
  have hs2 := (eq_seqx_form hs).2.1
  rw [hσ₂, add_zero] at hs2
  obtain ⟨_, hend, _, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  obtain ⟨hmono', _, _, _⟩ := isRunEndpoints_def x' j' ▸ hs.isRunEndpoints_right
  rcases hend with ⟨rfl, _⟩ | ⟨_, hlast⟩
  · exact Fin.elim0 i₁
  · have hidx : (⟨τ.val + 1, hτ1⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hs2
    have hi₂_end : i₂.val + 1 = n := by omega
    have hi₂_le' : i₂.val ≤ (j' ⟨τ'.val + 1, hτ'1⟩).val := hs.i2_le_succ_right hτ'1
    by_contra hne
    have h2 : τ'.val + 2 < m' := by omega
    have hlt : (j' ⟨τ'.val + 1, hτ'1⟩).val < (j' ⟨τ'.val + 2, h2⟩).val :=
      hmono' (Fin.mk_lt_mk.mpr (by omega))
    have := (j' ⟨τ'.val + 2, h2⟩).isLt
    omega

private lemma lem_both_i1_i2_right_boundary (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτm : τ.val + 2 = m) (hτ1 : 1 ≤ τ.val) (hn : 10 ≤ n) :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤
      ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 - (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) +
        (3 * (q : ℤ) ^ 2 + 109 * (q : ℤ) - 78) := by
  have hq : (2 : ℤ) ≤ q := by exact_mod_cast hs.swap.two_le_q
  have hn' : (10 : ℤ) ≤ n := by exact_mod_cast hn
  have hdec := card_delSubBallInter_le_decomp hs
  have hR0 : rightDiagUnion x x' j τ = ∅ := rightDiagUnion_eq_empty_of_end hτm
  have hM := (claim_one_card hs.swap).2
  have hL := eq_Sum_L_EE hs hτm hτ1 (by omega)
  have hno2 : ¬ (τ.val + 2 < m ∧ 1 ≤ τ'.val) := by omega
  rw [hR0, empty_sdiff, card_empty, Nat.cast_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h hno2] at hdec
  rcases Nat.eq_zero_or_pos (sigma2 j τ) with hσ₂ | hσ₂
  · have hτ'm := tau'_end_of_tau_end_sigma2_zero hs hτm hσ₂
    have hno1 : ¬ (1 ≤ τ.val ∧ τ'.val + 2 < m') := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1] at hdec
    rw [hσ₂, Nat.cast_zero, mul_zero] at hL
    nlinarith
  · have hI1 : (if 1 ≤ τ.val ∧ τ'.val + 2 < m' then ((q : ℤ) - 1) * (n : ℤ) else 0) ≤
        ((q : ℤ) - 1) * (n : ℤ) := by
      split_ifs <;> nlinarith
    have hA : (0 : ℤ) ≤ 2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) :=
      coeff_nonneg_of_four_le hs.swap.two_le_q (by omega)
    have hσ₂1 : (1 : ℤ) ≤ (sigma2 j τ : ℤ) := by exact_mod_cast hσ₂
    have hσ₂_mul : 2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) ≤
        (2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4)) * (sigma2 j τ : ℤ) := by
      nlinarith
    nlinarith

private lemma lem_both_i1_i2_ge_ten (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hn : 10 ≤ n) :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤
      ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 - (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) +
        (4 * (q : ℤ) ^ 2 + 111 * (q : ℤ) - 74) := by
  have hq : (2 : ℤ) ≤ q := by exact_mod_cast hs.swap.two_le_q
  have hn' : (10 : ℤ) ≤ n := by exact_mod_cast hn
  have hτ1_lt := hs.tau_succ_lt_left
  rcases Nat.eq_zero_or_pos τ.val with hτ0 | hτ1
  · rcases eq_or_lt_of_le (show τ.val + 2 ≤ m by omega) with hτm | hτ_lt
    · have hdec := card_delSubBallInter_le_decomp hs
      have hL0 := leftDiagUnion_eq_empty_of_zero (x := x) (x' := x') (j := j) hτ0
      have hR0 := rightDiagUnion_eq_empty_of_end (x := x) (x' := x') (j := j) hτm
      have hM := (claim_one_card hs.swap).2
      rw [hL0, hR0, empty_sdiff, card_empty, Nat.cast_zero,
        ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_right_iff.mpr fun h ↦ by omega] at hdec
      have hdiff : (0 : ℤ) ≤
          (n : ℤ) * (2 * ((q : ℤ) - 1) * ((n : ℤ) - 10) + ((q : ℤ) ^ 2 + 6 * (q : ℤ) - 10)) :=
        mul_nonneg (by omega) (by nlinarith)
      linarith
    · have hrev := lem_both_i1_i2_right_boundary hs.rev (by dsimp; omega) (by dsimp; omega) hn
      rw [delSubBallInter_revWord, card_map] at hrev
      nlinarith
  · rcases eq_or_lt_of_le (show τ.val + 2 ≤ m by omega) with hτm | hτ_lt
    · have h := lem_both_i1_i2_right_boundary hs hτm hτ1 hn
      nlinarith
    · have hdec := card_delSubBallInter_le_decomp hs
      have hL := claim_four_one_le hs hτ1
      have hR := claim_four_two_le hs hτ_lt
      have hM := (claim_one_card hs.swap).2
      have hm_le : (m : ℤ) ≤ (n : ℤ) - (sigma1 j τ : ℤ) - (sigma2 j τ : ℤ) := by
        have := m_le_n_sub_sigmas hs; omega
      have hA : (0 : ℤ) ≤ 2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) :=
        coeff_nonneg_of_four_le hs.swap.two_le_q (by omega)
      have hm_mul : (m : ℤ) * (2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4)) ≤
          ((n : ℤ) - (sigma1 j τ : ℤ) - (sigma2 j τ : ℤ)) *
            (2 * ((q : ℤ) - 1) * (n : ℤ) + ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4)) :=
        mul_le_mul_of_nonneg_right hm_le hA
      have hσ₁ := sigma_excess_nonpos (n := n) (s := sigma1 j τ) hs.swap.two_le_q (by omega)
      have hσ₂ := sigma_excess_nonpos (n := n) (s := sigma2 j τ) hs.swap.two_le_q (by omega)
      have hr_eq : ((m - 2 - τ.val : ℕ) : ℤ) = (m : ℤ) - 2 - (τ.val : ℤ) := by omega
      rw [hr_eq] at hR
      have hI1 : (if 1 ≤ τ.val ∧ τ'.val + 2 < m' then ((q : ℤ) - 1) * (n : ℤ) else 0) ≤
          ((q : ℤ) - 1) * (n : ℤ) := by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by omega) (by omega)
      have hI2 : (if τ.val + 2 < m ∧ 1 ≤ τ'.val then ((q : ℤ) - 1) * (n : ℤ) else 0) ≤
          ((q : ℤ) - 1) * (n : ℤ) := by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by omega) (by omega)
      linarith

end

/-! ### Lemma 5 and Theorem 1 Upper Bound -/

/-- Pairwise single-deletion two-substitution ball intersection upper bound for adjacent-swap
sequence pairs over any alphabet size $q$. -/
theorem lem_both_i1_i2 (q : ℕ) :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin q) (i₁ i₂ : Fin n),
      IsAdjacentSwap x x' i₁ i₂ →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  refine ⟨(q : ℤ) ^ 9 + 34 * (q : ℤ) ^ 2 + 161 * (q : ℤ), fun n x x' i₁ i₂ hswap ↦ ?_⟩
  have hq : (2 : ℤ) ≤ q := by exact_mod_cast hswap.two_le_q
  by_cases hn : 10 ≤ n
  · have h := lem_both_i1_i2_ge_ten (exists_isAdjacentSwapRuns hswap) hn
    have hq9 : (0 : ℤ) ≤ (q : ℤ) ^ 9 := by positivity
    nlinarith
  · have hcard : ((delSubBallInter 1 2 x x').card : ℤ) ≤ (q : ℤ) ^ 9 := by
      have hpow : (delSubBallInter 1 2 x x').card ≤ q ^ 9 :=
        (card_delSubBallInter_le_pow x x').trans
          (Nat.pow_le_pow_right (by have := hswap.two_le_q; omega) (by omega))
      exact_mod_cast hpow
    have hn_le : (n : ℤ) ≤ 9 := by omega
    have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    nlinarith

/-- Main upper bound: for every alphabet size $q$, there exists a constant $C$ depending only on
$q$ such that every pair $\bm x, \bm x' \in \Sigma_q^n$ at Hamming distance at least $2$ satisfies
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \le (q^2 - 1)n^2 - (3q^2 + 5q - 5)n + C$. -/
theorem main_thm_upper (q : ℕ) :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin q),
      2 ≤ hammingDist x x' →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  obtain ⟨C₁, hC₁⟩ := lem_both_i1_i2 q
  obtain ⟨C₂, hC₂⟩ := non_swap_delSubBallInter_le q
  refine ⟨max C₁ C₂, fun n x x' hd ↦ ?_⟩
  by_cases hswap : ∃ i₁ i₂ : Fin n, IsAdjacentSwap x x' i₁ i₂
  · obtain ⟨i₁, i₂, hs⟩ := hswap
    exact (hC₁ n x x' i₁ i₂ hs).trans (by linarith [le_max_left C₁ C₂])
  · exact (hC₂ n x x' hd hswap).trans (by linarith [le_max_right C₁ C₂])

/-! ### Sharper Binary Upper Bound and Tightness Refutation at $q = 2$ -/

section

variable {n m m' : ℕ} {x x' : Fin n → Fin 2} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

private lemma fin2_eq_of_ne_of_ne {a b c : Fin 2} (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  ext; have := a.isLt; have := b.isLt; have := c.isLt
  have h1 : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have h2 : c.val ≠ a.val := fun h ↦ hca (Fin.ext h)
  omega

private lemma binary_prev_eq_xi2 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτ : 0 < τ.val) : x (j ⟨τ.val - 1, by omega⟩) = x i₂ :=
  fin2_eq_of_ne_of_ne (form_x_xp_1 hs).2.2.1.2.2 ((form_x_xp_1 hs).2.2.2.2.2.1 hτ)

private lemma binary_next_eq_xi1 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτ : τ.val + 2 < m) : x (j ⟨τ.val + 2, hτ⟩) = x i₁ :=
  fin2_eq_of_ne_of_ne (form_x_xp_1 hs).2.2.1.2.2.symm ((form_x_xp_2 hs).2.2.2 hτ)

private lemma binary_tau'_eq_zero_of_tau_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτ : τ.val = 1) (hσ₁ : sigma1 j τ = 0) : τ'.val = 0 := by
  have hprev_eq := binary_prev_eq_xi2 hs (by omega)
  have hidx : (⟨τ.val - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
  have hprev_lt : (j ⟨0, by omega⟩).val < i₁.val := by
    have := hs.prev_lt_left (by omega); rwa [hidx] at this
  have hσ₁_eq := sigma1_of_pos j (by omega : 0 < τ.val)
  rw [hs.end_eq_i1_left, hσ₁, hidx] at hσ₁_eq
  have hj0_val : (j ⟨0, by omega⟩).val + 1 = i₁.val := by omega
  obtain ⟨_, _, hconst, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  obtain ⟨_, _, _, hsep'⟩ := isRunEndpoints_def x' j' ▸ hs.isRunEndpoints_right
  obtain ⟨heq_lt, _, ⟨hb_xp, _, _⟩, _⟩ := form_x_xp_1 hs
  have hxp_le : ∀ k : Fin n, k.val ≤ i₁.val → x' k = x i₂ := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with heq | hlt
    · rw [show k = i₁ from Fin.ext heq, hb_xp]
    · rw [heq_lt k hlt]
      have hkx := hconst ⟨0, by omega⟩ k (j ⟨0, by omega⟩)
        (fun h ↦ by dsimp at h; omega) (Fin.le_iff_val_le_val.mpr (by omega))
        (fun h ↦ by dsimp at h; omega) le_rfl
      rw [hidx] at hprev_eq
      exact hkx.trans hprev_eq
  by_contra hne
  have hτ'_pos : 0 < τ'.val := by omega
  have hp_lt : (j' ⟨τ'.val - 1, by omega⟩).val < i₁.val := hs.prev_lt_right hτ'_pos
  have hp_succ : (j' ⟨τ'.val - 1, by omega⟩).val + 1 < n := by have := i₁.isLt; omega
  exact hsep' ⟨τ'.val - 1, by omega⟩ hp_succ
    ((hxp_le _ (by omega)).trans (hxp_le ⟨_, hp_succ⟩ (by dsimp; omega)).symm)

private lemma binary_tau'_end_of_r_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hr : τ.val + 3 = m) (hσ₂ : sigma2 j τ = 0) : τ'.val + 2 = m' := by
  have hτ'1 := hs.tau_succ_lt_right
  have hrev := binary_tau'_eq_zero_of_tau_one hs.rev (by dsimp; omega)
    (by rw [hs.sigma1_rev_left]; exact hσ₂)
  dsimp at hrev; omega

private lemma binary_right_boundary (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτm : τ.val + 2 = m) (hτ1 : 1 ≤ τ.val) (hn : 10 ≤ n) :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤
      3 * (n : ℤ) ^ 2 - 18 * (n : ℤ) + 180 := by
  have hn' : (10 : ℤ) ≤ n := by exact_mod_cast hn
  have hdec := card_delSubBallInter_le_decomp hs
  have hR0 : rightDiagUnion x x' j τ = ∅ := rightDiagUnion_eq_empty_of_end hτm
  have hM := (claim_one_card hs.swap).2
  have hno2 : ¬ (τ.val + 2 < m ∧ 1 ≤ τ'.val) := by omega
  rw [hR0, empty_sdiff, card_empty, Nat.cast_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h hno2] at hdec
  push_cast at hdec hM
  rcases Nat.eq_zero_or_pos (sigma2 j τ) with hσ₂ | hσ₂
  · have hτ'm := tau'_end_of_tau_end_sigma2_zero hs hτm hσ₂
    have hno1 : ¬ (1 ≤ τ.val ∧ τ'.val + 2 < m') := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1] at hdec
    have hL := (claim_four_one_exact hs hτ1).2
    push_cast at hL
    rcases Nat.eq_zero_or_pos (sigma1 j τ) with hσ₁ | hσ₁
    · rcases eq_or_lt_of_le hτ1 with hτ_eq1 | hτ2
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at hL
        have hτz : (τ.val : ℤ) = 1 := by omega
        rw [hτz] at hL; nlinarith
      · have hprev := binary_prev_eq_xi2 hs (by omega)
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ₁, hτ2⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hprev h] at hL
        have hm_le : (m : ℤ) ≤ (n : ℤ) := by have := m_le_n_sub_sigmas hs; omega
        have hτ_eq : (τ.val : ℤ) = (m : ℤ) - 2 := by omega
        rw [hτ_eq] at hL
        have hmul : (m : ℤ) * (2 * (n : ℤ) - 8) ≤ (n : ℤ) * (2 * (n : ℤ) - 8) :=
          mul_le_mul_of_nonneg_right hm_le (by linarith)
        nlinarith
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ₁ h,
        ite_eq_right_iff.mpr fun h ↦ by omega] at hL
      have hm_le : (m : ℤ) ≤ (n : ℤ) - (sigma1 j τ : ℤ) := by
        have := m_le_n_sub_sigmas hs; omega
      have hτ_eq : (τ.val : ℤ) = (m : ℤ) - 2 := by omega
      rw [hτ_eq] at hL
      have hmul : (m : ℤ) * (2 * (n : ℤ) - 8) ≤
          ((n : ℤ) - (sigma1 j τ : ℤ)) * (2 * (n : ℤ) - 8) :=
        mul_le_mul_of_nonneg_right hm_le (by linarith)
      have hσ₁1 : (1 : ℤ) ≤ (sigma1 j τ : ℤ) := by exact_mod_cast hσ₁
      nlinarith
  · have hL := eq_Sum_L_EE hs hτm hτ1 (by omega)
    push_cast at hL
    have hI1 : (if 1 ≤ τ.val ∧ τ'.val + 2 < m' then (1 : ℤ) * (n : ℤ) else 0) ≤ (n : ℤ) := by
      split_ifs <;> linarith
    have hσ₂1 : (1 : ℤ) ≤ (sigma2 j τ : ℤ) := by exact_mod_cast hσ₂
    have hmul : (2 * (n : ℤ) - 8) ≤ (2 * (n : ℤ) - 8) * (sigma2 j τ : ℤ) := by nlinarith
    linarith

private lemma binary_ge_ten (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') (hn : 10 ≤ n) :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤
      3 * (n : ℤ) ^ 2 - 18 * (n : ℤ) + 180 := by
  have hn' : (10 : ℤ) ≤ n := by exact_mod_cast hn
  have hτ1_lt := hs.tau_succ_lt_left
  rcases Nat.eq_zero_or_pos τ.val with hτ0 | hτ1
  · rcases eq_or_lt_of_le (show τ.val + 2 ≤ m by omega) with hτm | hτ_lt
    · have hdec := card_delSubBallInter_le_decomp hs
      have hL0 := leftDiagUnion_eq_empty_of_zero (x := x) (x' := x') (j := j) hτ0
      have hR0 := rightDiagUnion_eq_empty_of_end (x := x) (x' := x') (j := j) hτm
      have hM := (claim_one_card hs.swap).2
      rw [hL0, hR0, empty_sdiff, card_empty, Nat.cast_zero,
        ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_right_iff.mpr fun h ↦ by omega] at hdec
      push_cast at hdec hM
      nlinarith
    · have hrev := binary_right_boundary hs.rev (by dsimp; omega) (by dsimp; omega) hn
      rwa [delSubBallInter_revWord, card_map] at hrev
  · rcases eq_or_lt_of_le (show τ.val + 2 ≤ m by omega) with hτm | hτ_lt
    · exact binary_right_boundary hs hτm hτ1 hn
    · have hdec := card_delSubBallInter_le_decomp hs
      have hL := (claim_four_one_exact hs hτ1).2
      have hR := (claim_four_two_exact hs hτ_lt).2
      have hM := (claim_one_card hs.swap).2
      push_cast at hdec hL hR hM
      have hm_le : (m : ℤ) ≤ (n : ℤ) - (sigma1 j τ : ℤ) - (sigma2 j τ : ℤ) := by
        have := m_le_n_sub_sigmas hs; omega
      have hr_eq : ((m - 2 - τ.val : ℕ) : ℤ) = (m : ℤ) - 2 - (τ.val : ℤ) := by omega
      rw [hr_eq] at hR
      have hm_mul : (m : ℤ) * (2 * (n : ℤ) - 8) ≤
          ((n : ℤ) - (sigma1 j τ : ℤ) - (sigma2 j τ : ℤ)) * (2 * (n : ℤ) - 8) :=
        mul_le_mul_of_nonneg_right hm_le (by linarith)
      set δ₁ : ℤ := if sigma1 j τ = 0 ∧ 2 ≤ τ.val then
          if x (j ⟨τ.val - 1, by omega⟩) = x i₂ then 1 else 0 else 0
      set δ₂ : ℤ := if sigma2 j τ = 0 ∧ τ.val + 3 < m then
          if x (j ⟨τ.val + 2, by omega⟩) = x i₁ then 1 else 0 else 0
      set I₁ : ℤ := if 1 ≤ τ.val ∧ τ'.val + 2 < m' then (1 : ℤ) * (n : ℤ) else 0
      set I₂ : ℤ := if τ.val + 2 < m ∧ 1 ≤ τ'.val then (1 : ℤ) * (n : ℤ) else 0
      have hpair1 : -(sigma1 j τ : ℤ) * (2 * (n : ℤ) - 8) +
          (if 0 < sigma1 j τ then (1 : ℤ) else 0) * (n : ℤ) - δ₁ * (n : ℤ) + I₂ ≤ 8 := by
        rcases Nat.eq_zero_or_pos (sigma1 j τ) with hσ₁ | hσ₁
        · rcases eq_or_lt_of_le (show 1 ≤ τ.val by omega) with hτ_eq1 | hτ2
          · have hτ'0 := binary_tau'_eq_zero_of_tau_one hs hτ_eq1.symm hσ₁
            have hI20 : I₂ = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
            have hδ0 : δ₁ = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
            simp [hσ₁, hI20, hδ0]
          · have hprev := binary_prev_eq_xi2 hs (by omega)
            have hδ1 : δ₁ = 1 := by simp [δ₁, hσ₁, hτ2, hprev]
            have hI2_le : I₂ ≤ (n : ℤ) := by dsimp [I₂]; split_ifs <;> linarith
            simp [hσ₁, hδ1]; linarith
        · have h11 : (if 0 < sigma1 j τ then (1 : ℤ) else 0) = 1 := by simp [hσ₁]
          have hδ0 : δ₁ = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
          have hI2_le : I₂ ≤ (n : ℤ) := by dsimp [I₂]; split_ifs <;> linarith
          have hσ₁1 : (1 : ℤ) ≤ (sigma1 j τ : ℤ) := by exact_mod_cast hσ₁
          rw [h11, hδ0]; nlinarith
      have hpair2 : -(sigma2 j τ : ℤ) * (2 * (n : ℤ) - 8) +
          (if 0 < sigma2 j τ then (1 : ℤ) else 0) * (n : ℤ) - δ₂ * (n : ℤ) + I₁ ≤ 8 := by
        rcases Nat.eq_zero_or_pos (sigma2 j τ) with hσ₂ | hσ₂
        · rcases eq_or_lt_of_le (show τ.val + 3 ≤ m by omega) with hr1 | hr2
          · have hτ'm := binary_tau'_end_of_r_one hs hr1 hσ₂
            have hI10 : I₁ = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
            have hδ0 : δ₂ = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
            simp [hσ₂, hI10, hδ0]
          · have hnxt := binary_next_eq_xi1 hs hτ_lt
            have hδ1 : δ₂ = 1 := by simp [δ₂, hσ₂, hr2, hnxt]
            have hI1_le : I₁ ≤ (n : ℤ) := by dsimp [I₁]; split_ifs <;> linarith
            simp [hσ₂, hδ1]; linarith
        · have h21 : (if 0 < sigma2 j τ then (1 : ℤ) else 0) = 1 := by simp [hσ₂]
          have hδ0 : δ₂ = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
          have hI1_le : I₁ ≤ (n : ℤ) := by dsimp [I₁]; split_ifs <;> linarith
          have hσ₂1 : (1 : ℤ) ≤ (sigma2 j τ : ℤ) := by exact_mod_cast hσ₂
          rw [h21, hδ0]; nlinarith
      linarith

end

/-- Sharper binary ($q = 2$) adjacent-swap bound: $|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \le
3n^2 - 18n + C$. -/
theorem lem_both_i1_i2_binary :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin 2) (i₁ i₂ : Fin n),
      IsAdjacentSwap x x' i₁ i₂ →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤ 3 * (n : ℤ) ^ 2 - 18 * (n : ℤ) + C := by
  refine ⟨700, fun n x x' i₁ i₂ hswap ↦ ?_⟩
  by_cases hn : 10 ≤ n
  · exact (binary_ge_ten (exists_isAdjacentSwapRuns hswap) hn).trans (by linarith)
  · have hpow : (delSubBallInter 1 2 x x').card ≤ 2 ^ 9 :=
      (card_delSubBallInter_le_pow x x').trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hcard : ((delSubBallInter 1 2 x x').card : ℤ) ≤ 512 := by exact_mod_cast hpow
    have hn_le : (n : ℤ) ≤ 9 := by omega
    have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    nlinarith [sq_nonneg ((n : ℤ) - 3)]

private lemma binary_one_sided_le {n : ℕ} {x x' : Fin n → Fin 2} {i₁ i₂ : Fin n}
    (hS : diffSupp x x' = {i₁, i₂}) (hi12 : i₁ < i₂)
    (h1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂)
    (h2 : TauCeti.deleteAt x i₂ ≠ TauCeti.deleteAt x' i₁) :
    ((delSubBallInter 1 2 x x').card : ℤ) ≤ 3 * (n : ℤ) ^ 2 - 18 * (n : ℤ) + 2000 := by
  by_cases hn : 4 ≤ n
  · have hcard := one_sided_card_le_xi hS hi12 h1 h2 hn
    have hm_le : ((numRuns x : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast numRuns_le_length x
    have h0 := xi0_two_sub_one_mul_two (q := 2) (by decide) (by omega : 1 ≤ n)
    have h1' := xi_one_two_int (q := 2) (by decide) (by omega : 2 ≤ n)
    have h2' := xi_two_two_int (q := 2) (by decide) (by omega : 3 ≤ n)
    push_cast at h0 h1' h2'
    have h3' : ((xi 2 (n - 1) 3 2 : ℕ) : ℤ) = 6 := by
      have := xi_three_two (q := 2) (by decide) (n - 1); omega
    have hcard_z : ((delSubBallInter 1 2 x x').card : ℤ) ≤
        ((xi0 2 (n - 1) 2 : ℕ) : ℤ) + 2 * ((xi 2 (n - 1) 1 2 : ℕ) : ℤ) +
          (((numRuns x : ℕ) : ℤ) + 3) * ((xi 2 (n - 1) 2 2 : ℕ) : ℤ) +
          20 * ((xi 2 (n - 1) 3 2 : ℕ) : ℤ) := by exact_mod_cast hcard
    have hmul : (((numRuns x : ℕ) : ℤ) + 3) * ((xi 2 (n - 1) 2 2 : ℕ) : ℤ) ≤
        ((n : ℤ) + 3) * ((xi 2 (n - 1) 2 2 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Int.natCast_nonneg _)
    nlinarith [sq_nonneg ((n : ℤ) - 26)]
  · have hpow : (delSubBallInter 1 2 x x').card ≤ 2 ^ 3 :=
      (card_delSubBallInter_le_pow x x').trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hcard : ((delSubBallInter 1 2 x x').card : ℤ) ≤ 8 := by exact_mod_cast hpow
    have hn_le : (n : ℤ) ≤ 3 := by omega
    have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    nlinarith

/-- Sharper binary ($q = 2$) upper bound for all sequence pairs with
$d_{\mathrm{H}}(\bm x, \bm x') \ge 2$:
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \le 3n^2 - 18n + C$. -/
theorem main_thm_upper_binary :
    ∃ C : ℤ, ∀ (n : ℕ) (x x' : Fin n → Fin 2),
      2 ≤ hammingDist x x' →
      ((delSubBallInter 1 2 x x').card : ℤ) ≤ 3 * (n : ℤ) ^ 2 - 18 * (n : ℤ) + C := by
  obtain ⟨C₀, hC₀⟩ := lem_both_i1_i2_binary
  refine ⟨max C₀ 2000, fun n x x' hd ↦ ?_⟩
  rcases show hammingDist x x' = 2 ∨ hammingDist x x' = 3 ∨ hammingDist x x' = 4 ∨
      5 ≤ hammingDist x x' by omega with h2 | h3 | h4 | h5
  · rw [← card_diffSupp_eq_hammingDist] at h2
    obtain ⟨a, b, hab, hS_ab⟩ := Finset.card_eq_two.mp h2
    have hpair : ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ diffSupp x x' = {i₁, i₂} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, hS_ab⟩
      · exact ⟨b, a, hgt, hS_ab.trans (Finset.pair_comm a b)⟩
    obtain ⟨i₁, i₂, hi12, hS⟩ := hpair
    by_cases hd1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂
    · by_cases hd2 : TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁
      · exact (hC₀ n x x' i₁ i₂ (isAdjacentSwap_iff.mpr ⟨hS, hi12, hd1, hd2⟩)).trans
          (by linarith [le_max_left C₀ 2000])
      · exact (binary_one_sided_le hS hi12 hd1 hd2).trans (by linarith [le_max_right C₀ 2000])
    · by_cases hd2 : TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁
      · rw [delSubBallInter_comm]
        exact (binary_one_sided_le ((diffSupp_comm x' x).trans hS) hi12 hd2.symm
          (Ne.symm hd1)).trans (by linarith [le_max_right C₀ 2000])
      · by_cases hn : 3 ≤ n
        · have hp := eq2_pf_main_thm_poly hS hi12 hd1 hd2 hn
          push_cast at hp
          nlinarith [sq_nonneg ((n : ℤ) - 36), le_max_right C₀ 2000]
        · have hpow : (delSubBallInter 1 2 x x').card ≤ 2 ^ 2 :=
            (card_delSubBallInter_le_pow x x').trans (Nat.pow_le_pow_right (by decide) (by omega))
          have hcard : ((delSubBallInter 1 2 x x').card : ℤ) ≤ 4 := by exact_mod_cast hpow
          have hn_le : (n : ℤ) ≤ 2 := by omega
          have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
          nlinarith [le_max_right C₀ 2000]
  · have hp := eq3_pf_main_thm_poly h3
    push_cast at hp
    nlinarith [sq_nonneg ((n : ℤ) - 23), le_max_right C₀ 2000]
  · have hp := eq4_pf_main_thm_poly h4
    push_cast at hp
    nlinarith [sq_nonneg ((n : ℤ) - 20), le_max_right C₀ 2000]
  · have hp := eq5_pf_main_thm_poly h5
    push_cast at hp
    nlinarith [sq_nonneg ((n : ℤ) - 18), le_max_right C₀ 2000]

/-- For every additive constant $C \in \mathbb{Z}$, all sufficiently large lengths $n$ satisfy
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| < 3n^2 - 17n - C$ uniformly over all binary pairs
$\bm x, \bm x' \in \Sigma_2^n$ with $d_{\mathrm{H}}(\bm x, \bm x') \ge 2$. -/
theorem forall_lt_binary_claimed_tight (C : ℤ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (x x' : Fin n → Fin 2),
      2 ≤ hammingDist x x' →
      ((delSubBallInter 1 2 x x').card : ℤ) < 3 * (n : ℤ) ^ 2 - 17 * (n : ℤ) - C := by
  obtain ⟨C₀, hC₀⟩ := main_thm_upper_binary
  refine ⟨(max (C₀ + C) 0).toNat + 1, fun n hn x x' hd ↦ ?_⟩
  have hle := hC₀ n x x' hd
  have hlt : C₀ + C < (n : ℤ) := by omega
  linarith

/-- Disproof of asymptotic tightness at $q = 2$ for any starting threshold $N_0$: there is no
constant $C$ and threshold $N_0$ such that every length $n \ge N_0$ admits binary words
$\bm x, \bm x' \in \Sigma_2^n$ at Hamming distance $2$ achieving
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \ge 3n^2 - 17n - C$. -/
theorem not_main_thm_tight_binary_eventually :
    ¬ (∃ (C : ℤ) (N₀ : ℕ), ∀ n : ℕ, N₀ ≤ n → ∃ x x' : Fin n → Fin 2,
      hammingDist x x' = 2 ∧
        3 * (n : ℤ) ^ 2 - 17 * (n : ℤ) - C ≤ ((delSubBallInter 1 2 x x').card : ℤ)) := by
  rintro ⟨C, N₀, h⟩
  obtain ⟨N₁, hlt⟩ := forall_lt_binary_claimed_tight C
  obtain ⟨x, x', hd, hge⟩ := h (max N₀ N₁) (le_max_left N₀ N₁)
  exact not_lt_of_ge hge (hlt (max N₀ N₁) (le_max_right N₀ N₁) x x' (by omega))

/-- Disproof of the binary ($q = 2$) tightness claim: there is no constant $C \in \mathbb{Z}$ such
that every length $n$ admits binary words $\bm x, \bm x' \in \Sigma_2^n$ with
$d_{\mathrm{H}}(\bm x, \bm x') = 2$ and
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \ge 3n^2 - 17n - C$. -/
theorem not_main_thm_tight_binary :
    ¬ (∃ C : ℤ, ∀ n : ℕ, ∃ x x' : Fin n → Fin 2,
      hammingDist x x' = 2 ∧
        3 * (n : ℤ) ^ 2 - 17 * (n : ℤ) - C ≤ ((delSubBallInter 1 2 x x').card : ℤ)) := by
  rintro ⟨C, h⟩
  exact not_main_thm_tight_binary_eventually ⟨C, 0, fun n _ ↦ h n⟩

/-! ### Read Coverage, Reconstruction Codes, and Non-Vacuity Witness -/

/-- Read-coverage upper bound for any $q$-ary code ($q \ge 2$) of minimum Hamming distance at least
$2$ under the single-deletion two-substitution channel $B^{\mathrm{DS}}_{1,2}$. -/
theorem readCoverage_delSubBall_le (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℤ, ∀ (n : ℕ) (𝒞 : Finset (Fin n → Fin q)),
      (∀ x ∈ 𝒞, ∀ x' ∈ 𝒞, x ≠ x' → 2 ≤ hammingDist x x') →
      (readCoverage 𝒞 (delSubBallFinset 1 2) : ℤ) ≤
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C := by
  obtain ⟨C₀, hC₀⟩ := main_thm_upper q
  let B : ℤ := 3 * (q : ℤ) ^ 2 + 5 * (q : ℤ)
  refine ⟨max C₀ (B ^ 2), fun n 𝒞 hdist ↦ ?_⟩
  set rhs : ℤ := ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
    (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + max C₀ (B ^ 2)
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hn' : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have hrhs_nn : (0 : ℤ) ≤ rhs := by
    have hB : (0 : ℤ) ≤ B := by dsimp [B]; positivity
    have hmax : B ^ 2 ≤ max C₀ (B ^ 2) := le_max_right C₀ (B ^ 2)
    have hsq : (0 : ℤ) ≤ ((n : ℤ) - B) ^ 2 := sq_nonneg _
    have hq2 : (1 : ℤ) ≤ (q : ℤ) ^ 2 - 1 := by nlinarith
    have hqn : (n : ℤ) ^ 2 ≤ ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hq2 (sq_nonneg (n : ℤ)); linarith
    dsimp [rhs, B] at hB hmax hsq ⊢
    nlinarith
  have hnat : readCoverage 𝒞 (delSubBallFinset 1 2) ≤ rhs.toNat := by
    rw [readCoverage_le_iff]
    intro x hx x' hx' hne
    rw [ballInter_delSubBallFinset]
    have hle := hC₀ n x x' (hdist x hx x' hx' hne)
    have hmax : C₀ ≤ max C₀ (B ^ 2) := le_max_left C₀ (B ^ 2)
    have hle' : ((delSubBallInter 1 2 x x').card : ℤ) ≤ rhs := by dsimp [rhs]; linarith
    omega
  omega

/-- Sufficient number of channel reads $N$ for a $q$-ary code ($q \ge 2$) of minimum Hamming
distance at least $2$ to be an $(n, N, B^{\mathrm{DS}}_{1,2})$-reconstruction code. -/
theorem isReconstructionCode_delSubBall_of_minDist (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℤ, ∀ (n N : ℕ) (𝒞 : Finset (Fin n → Fin q)),
      (∀ x ∈ 𝒞, ∀ x' ∈ 𝒞, x ≠ x' → 2 ≤ hammingDist x x') →
      ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
        (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C < (N : ℤ) →
      IsReconstructionCode N (delSubBallFinset 1 2) 𝒞 := by
  obtain ⟨C, hC⟩ := readCoverage_delSubBall_le q hq
  refine ⟨C, fun n N 𝒞 hdist hN ↦ ?_⟩
  rw [isReconstructionCode_iff]
  have hle := hC n 𝒞 hdist
  omega

/-- Concrete non-vacuity witness: a non-degenerate ternary code $\mathscr{C} \subseteq \Sigma_3^8$
with $|\mathscr{C}| \ge 2$ and minimum Hamming distance at least $2$ containing an adjacent-swap
pair $(x, x')$ at $(3, 4)$, simultaneously inhabiting all hypotheses of `lem_both_i1_i2`,
`main_thm_upper`, and `readCoverage_delSubBall_le`. -/
theorem main_thm_nonvacuous :
    ∃ (𝒞 : Finset (Fin 8 → Fin 3)) (x x' : Fin 8 → Fin 3) (i₁ i₂ : Fin 8),
      2 ≤ 𝒞.card ∧
      x ∈ 𝒞 ∧ x' ∈ 𝒞 ∧
      (∀ u ∈ 𝒞, ∀ v ∈ 𝒞, u ≠ v → 2 ≤ hammingDist u v) ∧
      IsAdjacentSwap x x' i₁ i₂ ∧
      2 ≤ hammingDist x x' := by
  let x : Fin 8 → Fin 3 := fun k ↦ ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩
  let x' : Fin 8 → Fin 3 := fun k ↦
    if k.val = 3 then (1 : Fin 3) else if k.val = 4 then (0 : Fin 3) else x k
  let i₁ : Fin 8 := ⟨3, by decide⟩
  let i₂ : Fin 8 := ⟨4, by decide⟩
  have hne : x ≠ x' := fun h ↦ by
    have := congrFun h i₁
    revert this; decide
  have hS : diffSupp x x' = {i₁, i₂} := by
    ext k; simp only [mem_diffSupp, mem_insert, mem_singleton]
    fin_cases k <;> decide
  have hdel1 : TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂ := by
    funext k; rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
    fin_cases k <;> decide
  have hdel2 : TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁ := by
    funext k; rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
    fin_cases k <;> decide
  have hswap : IsAdjacentSwap x x' i₁ i₂ :=
    isAdjacentSwap_iff.mpr ⟨hS, by decide, hdel1, hdel2⟩
  have hdist : hammingDist x x' = 2 := by
    rw [← card_diffSupp_eq_hammingDist, hS, card_pair (by decide)]
  refine ⟨{x, x'}, x, x', i₁, i₂, ?_, by simp, by simp, ?_, hswap, by omega⟩
  · rw [card_pair hne]
  · intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · omega
    · rw [hammingDist_comm]; omega
    · exact absurd rfl huv

end Papers.arxiv_2601_07547
