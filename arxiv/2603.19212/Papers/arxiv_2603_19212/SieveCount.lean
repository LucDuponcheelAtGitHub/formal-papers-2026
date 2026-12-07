module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.SelbergDelange.DivisorPower
import PaperLib.NumberTheory.Sieve.IntervalDivisorFree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting
import Papers.arxiv_2603_19212.MultiplicativeBounds
import Papers.arxiv_2603_19212.PrimeDensity

/-!
# Sieve Count for Restricted Integers with Large Least Prime Factor (Lemma 2.3)

Formalization under standard Lean axioms of Lemma 2.3 of Jeremy Schlitt,
*Multiplication tables for integers with restricted prime factors* (`arXiv:2603.19212v2`, lines
378–415), together with its specialization to `|S_Q(N)| = restrictedIntsCount Q N`.

## Main declarations

- `Papers.arxiv_2603_19212.sieveRestrictedCount`, `sieveRestrictedCount_def`,
  `sieveRestrictedCount_eq_restrictedIntsCount`
- `Papers.arxiv_2603_19212.sieveRestrictedCount_asymp`
- `Papers.arxiv_2603_19212.restrictedIntsCount_asymp`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`, Section 2, Lemma 2.3): `sieveRestrictedCount`,
`sieveRestrictedCount_asymp`,
`restrictedIntsCount_asymp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19212

open Finset
open scoped ArithmeticFunction

/-! ### Definition and Basic Reduction -/

/-- Count `∑_{n ≤ x, n ∈ S_Q, P^-(n) > z} 1` of positive integers `n ∈ S_Q ∩ [1, x]` all of whose
prime factors exceed `z`. -/
noncomputable def sieveRestrictedCount (Q : Set ℕ) (x z : ℝ) : ℕ :=
  Set.ncard {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ x ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)}

/-- Definitional unfolding of `sieveRestrictedCount`. -/
lemma sieveRestrictedCount_def (Q : Set ℕ) (x z : ℝ) :
    sieveRestrictedCount Q x z = Set.ncard
      {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ x ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)} := by
  rfl

/-- For `z < 2`, the condition `∀ p ∈ n.primeFactors, z < p` is automatic, so
`sieveRestrictedCount Q x z = restrictedIntsCount Q x`. -/
lemma sieveRestrictedCount_eq_restrictedIntsCount {Q : Set ℕ} {x z : ℝ} (hz : z < 2) :
    sieveRestrictedCount Q x z = restrictedIntsCount Q x := by
  rw [sieveRestrictedCount_def, restrictedIntsCount_def]; congr 1; ext n
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun p hp ↦
    hz.trans_le (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)⟩⟩

/-! ### Private Helpers for Both Sieve Regimes -/

private lemma sieveRestrictedCount_eq_card_filter (Q : Set ℕ) (x z : ℝ)
    [DecidablePred fun n : ℕ ↦ n ∈ restrictedInts Q ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)] :
    sieveRestrictedCount Q x z = ((Icc 1 ⌊x⌋₊).filter fun n ↦
      n ∈ restrictedInts Q ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)).card := by
  rw [sieveRestrictedCount_def, ← Set.ncard_coe_finset]; congr 1; ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hnQ, hnx, hpf⟩ ↦ ?_, fun ⟨⟨hn1, hnfl⟩, hnQ, hpf⟩ ↦ ?_⟩
  · have hn1 : 1 ≤ n := (mem_restrictedInts_iff.mp hnQ).1
    exact ⟨⟨hn1, (Nat.le_floor_iff (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn1])).mpr hnx⟩,
      hnQ, hpf⟩
  · have hx0 : 0 ≤ x := by
      by_contra hneg; push Not at hneg; rw [Nat.floor_of_nonpos hneg.le] at hnfl; omega
    exact ⟨hnQ, (Nat.cast_le.mpr hnfl).trans (Nat.floor_le hx0), hpf⟩

private lemma primeCountIn_sub_ge {Q : Set ℕ} {δ κ c y z : ℝ} (hQ : HasPrimeDensity Q δ κ)
    (hc : 0 < c) (hcδ : c ≤ δ) (hy16 : 16 ≤ y) (hlogy : 24 * κ / c ≤ Real.log y)
    (hzy : z ≤ y / 2) :
    (c / 4) * y / Real.log y ≤ (primeCountIn Q y : ℝ) - (primeCountIn Q z : ℝ) := by
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log y / 4 := by
    have h := Real.log_le_log (by positivity) (by norm_num; linarith : (2 : ℝ) ^ (4 : ℕ) ≤ y)
    rw [Real.log_pow] at h; norm_num at h; linarith
  have hlog_half : (3 / 4 : ℝ) * Real.log y ≤ Real.log (y / 2) := by
    rw [Real.log_div (by linarith) two_ne_zero]; linarith
  have hmono : (primeCountIn Q z : ℝ) ≤ (primeCountIn Q (y / 2) : ℝ) :=
    Nat.cast_le.mpr (primeCountIn_mono Q hzy)
  have hlo := (abs_le.mp (hQ.2.2.2.2 y (by linarith))).1
  have hhi := (abs_le.mp (hQ.2.2.2.2 (y / 2) (by linarith))).2
  have hmain_sub : δ * (y / 2) / Real.log (y / 2) ≤ (2 / 3 : ℝ) * (δ * y / Real.log y) :=
    (div_le_div_of_nonneg_left (by nlinarith [hQ.2.1]) (by linarith) hlog_half).trans_eq (by ring)
  have herr_half : κ * (y / 2) / (Real.log (y / 2)) ^ 2 ≤ κ * y / (Real.log y) ^ 2 := by
    have hsq : (1 / 2 : ℝ) * (Real.log y) ^ 2 ≤ (Real.log (y / 2)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlog_half 2; nlinarith [sq_nonneg (Real.log y)]
    exact (div_le_div_of_nonneg_left (by nlinarith [hQ.2.2.2.1]) (by positivity) hsq).trans_eq
      (by ring)
  have herr_le : 2 * κ * y / (Real.log y) ^ 2 ≤ (c / 12) * y / Real.log y := by
    have hr : 2 * κ / Real.log y ≤ c / 12 :=
      (div_le_iff₀ hlog_pos).mpr (by linarith [(div_le_iff₀ hc).mp hlogy])
    exact (by ring : _ = (2 * κ / Real.log y) * (y / Real.log y)).trans_le
      ((mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring))
  have hδ_main : (c / 3) * y / Real.log y ≤ (1 / 3 : ℝ) * (δ * y / Real.log y) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : c / 3 ≤ δ / 3)
      (by linarith)) hlog_pos.le).trans_eq (by ring)
  linarith [show δ * y / Real.log y - (2 / 3 : ℝ) * (δ * y / Real.log y) =
      (1 / 3 : ℝ) * (δ * y / Real.log y) by ring,
    show 2 * κ * y / (Real.log y) ^ 2 = κ * y / (Real.log y) ^ 2 + κ * y / (Real.log y) ^ 2 by ring,
    show (c / 3) * y / Real.log y - (c / 12) * y / Real.log y = (c / 4) * y / Real.log y by ring]

private lemma sum_prime_indicator_eq {Q : Set ℕ} (hprime : ∀ p ∈ Q, p.Prime) {y z : ℝ}
    (hz0 : 0 ≤ z) (hzy : z ≤ y) (f : ℕ → ℝ)
    (hf1 : ∀ p : ℕ, p ∈ Q → z < (p : ℝ) → f p = 1)
    (hf0 : ∀ p : ℕ, p.Prime → ¬ (p ∈ Q ∧ z < (p : ℝ)) → f p = 0) :
    ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, f p =
      (primeCountIn Q y : ℝ) - (primeCountIn Q z : ℝ) := by
  classical
  have hsub : (Icc 1 ⌊z⌋₊).filter (· ∈ Q) ⊆ (Icc 1 ⌊y⌋₊).filter (· ∈ Q) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hzy))
  rw [primeCountIn_eq_card_filter, primeCountIn_eq_card_filter,
    ← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
  calc ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, f p
      = ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, if p ∈ Q ∧ z < (p : ℝ) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun p hp ↦ by
          split_ifs with h
          · exact hf1 p h.1 h.2
          · exact hf0 p (Finset.mem_filter.mp hp).2 h
    _ = ∑ p ∈ ((Icc 1 ⌊y⌋₊).filter Nat.Prime).filter (fun p ↦ p ∈ Q ∧ z < (p : ℝ)), (1 : ℝ) := by
        rw [← Finset.sum_filter]
    _ = ∑ p ∈ (Icc 1 ⌊y⌋₊).filter (· ∈ Q) \ (Icc 1 ⌊z⌋₊).filter (· ∈ Q), (1 : ℝ) := by
        congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hI, _⟩, hpQ, hzp⟩ ↦ ⟨⟨hI, hpQ⟩, fun h ↦
            not_le.mpr hzp ((Nat.cast_le.mpr h.1.2).trans (Nat.floor_le hz0))⟩,
          fun ⟨⟨hI, hpQ⟩, hnot⟩ ↦ ⟨⟨hI, hprime p hpQ⟩, hpQ, ?_⟩⟩
        by_contra hle; push Not at hle; exact hnot ⟨⟨hI.1, (Nat.le_floor_iff hz0).mpr hle⟩, hpQ⟩
    _ = (((Icc 1 ⌊y⌋₊).filter (· ∈ Q) \ (Icc 1 ⌊z⌋₊).filter (· ∈ Q)).card : ℝ) := by simp

private lemma sum_prime_sub_one_div_eq {Q : Set ℕ} [DecidablePred (· ∈ Q)]
    (hprime : ∀ p ∈ Q, p.Prime) {x z : ℝ} (hz0 : 0 ≤ z) (hzx : z ≤ x) (f : ℕ → ℝ)
    (hf1 : ∀ p : ℕ, p ∈ Q → z < (p : ℝ) → f p = 1)
    (hf0 : ∀ p : ℕ, p.Prime → ¬ (p ∈ Q ∧ z < (p : ℝ)) → f p = 0) :
    ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (f p - 1) / (p : ℝ) =
      -(∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q), (1 : ℝ) / (p : ℝ)) -
        primeRecipSumIn Q z := by
  classical
  let Px := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  let S₁ := (Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q)
  let S₂ := (Icc 1 ⌊z⌋₊).filter (· ∈ Q)
  let S₃ := (Icc 1 ⌊x⌋₊).filter (fun p ↦ p ∈ Q ∧ z < (p : ℝ))
  have hunion : Px = (S₁ ∪ S₂) ∪ S₃ := by
    ext p; simp only [Px, S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hp1, hpx⟩, hpP⟩ ↦ ?_, ?_⟩
    · by_cases hpQ : p ∈ Q
      · rcases le_or_gt (p : ℝ) z with hpz | hzp
        · exact Or.inl (Or.inr ⟨⟨hp1, (Nat.le_floor_iff hz0).mpr hpz⟩, hpQ⟩)
        · exact Or.inr ⟨⟨hp1, hpx⟩, hpQ, hzp⟩
      · exact Or.inl (Or.inl ⟨⟨hp1, hpx⟩, hpP, hpQ⟩)
    · rintro ((⟨hI, hpP, _⟩ | ⟨⟨hp1, hpz⟩, hpQ⟩) | ⟨hI, hpQ, _⟩)
      · exact ⟨hI, hpP⟩
      · exact ⟨⟨hp1, hpz.trans (Nat.floor_mono hzx)⟩, hprime p hpQ⟩
      · exact ⟨hI, hprime p hpQ⟩
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦
    (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
    have ⟨_, hpQ, hzp⟩ := Finset.mem_filter.mp h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact (Finset.mem_filter.mp h1).2.2 hpQ
    · exact not_le.mpr hzp
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).2).trans
          (Nat.floor_le hz0))
  have hsum1 : ∑ p ∈ S₁, (f p - 1) / (p : ℝ) = -∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have ⟨_, hpP, hpQ⟩ := Finset.mem_filter.mp hp; rw [hf0 p hpP (fun h ↦ hpQ h.1)]; ring
  have hsum2 : ∑ p ∈ S₂, (f p - 1) / (p : ℝ) = -primeRecipSumIn Q z := by
    rw [primeRecipSumIn_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have ⟨hI, hpQ⟩ := Finset.mem_filter.mp hp
    rw [hf0 p (hprime p hpQ) fun h ↦ not_le.mpr h.2
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2).trans (Nat.floor_le hz0))]; ring
  have hsum3 : ∑ p ∈ S₃, (f p - 1) / (p : ℝ) = 0 := Finset.sum_eq_zero fun p hp ↦ by
    have ⟨_, hpQ, hzp⟩ := Finset.mem_filter.mp hp; rw [hf1 p hpQ hzp]; ring
  change ∑ p ∈ Px, (f p - 1) / (p : ℝ) = _
  rw [hunion, Finset.sum_union hd123, Finset.sum_union hd12, hsum1, hsum2, hsum3]; ring

private lemma abs_recip_sum_sub_log_log_le {Q : Set ℕ} [DecidablePred (· ∈ Q)] {δ κ x z : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hx : 2 ≤ x) (hz : (3 / 2 : ℝ) ≤ z) :
    |((∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q), (1 : ℝ) / (p : ℝ)) +
        primeRecipSumIn Q z) -
        ((1 - δ) * Real.log (Real.log x) + δ * Real.log (Real.log z))| ≤
      32 * κ + |EulerProduct.meisselMertensConstant| + (-Real.log (Real.log (3 / 2))) := by
  let S := ∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q), (1 : ℝ) / (p : ℝ)
  let B := EulerProduct.meisselMertensConstant; let C := primeDensityConst Q δ
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx : (1 / 2 : ℝ) < Real.log x := hlog2.trans_le (Real.log_le_log two_pos hx)
  have hκ0 : 0 ≤ κ := by linarith [hQ.2.2.2.1]
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hneg : 0 < -Real.log (Real.log (3 / 2 : ℝ)) := neg_pos.mpr (Real.log_neg hlog32
    ((Real.log_le_sub_one_of_pos (by norm_num)).trans_lt (by norm_num)))
  have hcomp : |S - ((1 - δ) * Real.log (Real.log x) + (B - C))| ≤ 12 * κ / Real.log x :=
    abs_sum_inv_primes_notMem_sub_le hQ hx
  have hcomp_err : 12 * κ / Real.log x ≤ 24 * κ :=
    (div_le_div_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) hlogx.le).trans_eq
      (by ring)
  change |(S + primeRecipSumIn Q z) - _| ≤ _
  rcases le_or_gt 2 z with hz2 | hz2
  · have hlogz : (1 / 2 : ℝ) < Real.log z := hlog2.trans_le (Real.log_le_log two_pos hz2)
    have hQsum : |primeRecipSumIn Q z - (δ * Real.log (Real.log z) + C)| ≤ 4 * κ / Real.log z :=
      abs_primeRecipSumIn_sub_le hQ hz2
    have hQ_err : 4 * κ / Real.log z ≤ 8 * κ :=
      (div_le_div_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) hlogz.le).trans_eq
        (by ring)
    rw [show (S + primeRecipSumIn Q z) - ((1 - δ) * Real.log (Real.log x) +
          δ * Real.log (Real.log z)) = (S - ((1 - δ) * Real.log (Real.log x) + (B - C))) +
          (primeRecipSumIn Q z - (δ * Real.log (Real.log z) + C)) + B by ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  · have hQzero : primeRecipSumIn Q z = 0 := by
      rw [primeRecipSumIn_def]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have ⟨hI, hpQ⟩ := Finset.mem_filter.mp hp; have hp2 : 2 ≤ p := (hQ.1 p hpQ).two_le
      have hpfl : ⌊z⌋₊ < 2 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
      have := (Finset.mem_Icc.mp hI).2; omega
    have hlogz_lo : Real.log (3 / 2 : ℝ) ≤ Real.log z := Real.log_le_log (by norm_num) hz
    have hlogz_lt : Real.log z < 1 :=
      (Real.log_le_log (by linarith) hz2.le).trans_lt (by linarith [Real.log_two_lt_d9])
    have hδllz : |δ * Real.log (Real.log z)| ≤ -Real.log (Real.log (3 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos hQ.2.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hQ.2.2.1).trans ?_
      rw [abs_of_nonpos (Real.log_nonpos (hlog32.trans_le hlogz_lo).le hlogz_lt.le)]
      linarith [Real.log_le_log hlog32 hlogz_lo]
    have hC : |C| ≤ 3 * κ := abs_primeDensityConst_le hQ
    rw [hQzero, add_zero, show S - ((1 - δ) * Real.log (Real.log x) + δ * Real.log (Real.log z)) =
        (S - ((1 - δ) * Real.log (Real.log x) + (B - C))) + B - C -
          δ * Real.log (Real.log z) by ring]
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans (by linarith)

private lemma isMultiplicative_sieveIndicator (Q : Set ℕ) (z : ℝ)
    [DecidablePred fun n : ℕ ↦ n ∈ restrictedInts Q ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)] :
    ArithmeticFunction.IsMultiplicative
      (⟨fun n ↦ if n ∈ restrictedInts Q ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0,
        by simp⟩ : ArithmeticFunction ℝ) := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, fun {a b} ha0 hb0 _ ↦ ?_⟩
  · simp only [ArithmeticFunction.coe_mk, one_mem_restrictedInts, Nat.primeFactors_one,
      Finset.notMem_empty, false_implies, implies_true, and_self, ↓reduceIte]
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0; have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
    have hiff : (a * b ∈ restrictedInts Q ∧ ∀ p ∈ (a * b).primeFactors, z < (p : ℝ)) ↔
        (a ∈ restrictedInts Q ∧ ∀ p ∈ a.primeFactors, z < (p : ℝ)) ∧
          (b ∈ restrictedInts Q ∧ ∀ p ∈ b.primeFactors, z < (p : ℝ)) := by
      simp only [mem_restrictedInts_iff, Nat.primeFactors_mul ha0 hb0, Finset.mem_union,
        ha1, hb1, hab1, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun p hp ↦ h1 p (Or.inl hp), fun p hp ↦ h2 p (Or.inl hp)⟩,
          ⟨fun p hp ↦ h1 p (Or.inr hp), fun p hp ↦ h2 p (Or.inr hp)⟩⟩,
        fun ⟨⟨h1a, h2a⟩, ⟨h1b, h2b⟩⟩ ↦ ⟨fun p hp ↦ hp.elim (h1a p) (h1b p),
          fun p hp ↦ hp.elim (h2a p) (h2b p)⟩⟩
    have hite : ∀ (P R : Prop) [Decidable P] [Decidable R],
        (if P ∧ R then (1 : ℝ) else 0) = (if P then 1 else 0) * (if R then 1 else 0) :=
      fun P R _ _ ↦ by by_cases hP : P <;> by_cases hR : R <;> simp [hP, hR]
    simp only [ArithmeticFunction.coe_mk, hiff]; exact hite _ _

/-! ### Lemma 2.3 and Specialization to `restrictedIntsCount` -/

/-- **Lemma 2.3**: for `c ∈ (0, 1 / 10]` and `κ ≥ 2`, there exist
`y₀ > exp (exp 1)` and `C₁, C₂ > 0` such that uniformly over all prime sets `Q` satisfying
`HasPrimeDensity Q δ κ` with `c ≤ δ`, every `x > y₀`, and every `z ∈ [3 / 2, x / 2]`,
`∑_{n ≤ x, n ∈ S_Q, P^-(n) > z} 1 ≍_{c, κ} x / ((log x)^{1 - δ} (log z)^δ)`. -/
theorem sieveRestrictedCount_asymp {c κ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {x : ℝ}, y₀ < x →
          ∀ {z : ℝ}, z ∈ Set.Icc (3 / 2 : ℝ) (x / 2) →
            C₁ * (x / ((Real.log x) ^ (1 - δ) * (Real.log z) ^ δ)) ≤
                (sieveRestrictedCount Q x z : ℝ) ∧
              (sieveRestrictedCount Q x z : ℝ) ≤
                C₂ * (x / ((Real.log x) ^ (1 - δ) * (Real.log z) ^ δ)) := by
  classical
  obtain ⟨x₀, D₁, D₂, _, hD₁, hD₂, hmult_asymp⟩ :=
    sum_multiplicative_asymp_of_le_divisorPow (k := 1) le_rfl (by positivity : (0 : ℝ) < c / 4)
  let M : ℝ := 32 * κ + |EulerProduct.meisselMertensConstant| + (-Real.log (Real.log (3 / 2)))
  let y₀ : ℝ := max x₀ (Real.exp (48 * κ / c))
  let C₁ : ℝ := min (D₁ * Real.exp (-M)) (c / 16)
  let C₂ : ℝ := max (D₂ * Real.exp M) (4 * Nat.intervalDivisorFreeConst)
  have h960 : 960 ≤ 48 * κ / c := (le_div_iff₀ hc0).mpr (by linarith)
  have hy₀_gt : Real.exp (Real.exp 1) < y₀ :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith [Real.exp_one_lt_d9])) (le_max_right _ _)
  refine ⟨y₀, C₁, C₂, hy₀_gt, lt_min (by positivity) (by positivity),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {Q} {δ} hQ hcδ {x} hx {z} hz ↦ ?_⟩
  have hx₀ : x₀ ≤ x := (le_max_left _ _).trans hx.le
  have hxexp : Real.exp (48 * κ / c) ≤ x := (le_max_right _ _).trans hx.le
  have hx256 : 256 ≤ x := by linarith [Real.add_one_le_exp (48 * κ / c)]
  have hsq16 : 16 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hlog_sq : 24 * κ / c ≤ Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (by linarith)]
    have hle := Real.log_le_log (Real.exp_pos _) hxexp
    rw [Real.log_exp] at hle; linarith [show (48 * κ / c) / 2 = 24 * κ / c by ring]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith [hz.1])
  set D : ℝ := (Real.log x) ^ (1 - δ) * (Real.log z) ^ δ
  have hD_pos : 0 < D :=
    mul_pos (Real.rpow_pos_of_pos hlogx_pos _) (Real.rpow_pos_of_pos hlogz_pos _)
  let f : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if n ∈ restrictedInts Q ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0, by simp⟩
  have hf_sum : (sieveRestrictedCount Q x z : ℝ) = ∑ n ∈ Icc 1 ⌊x⌋₊, f n := by
    rw [sieveRestrictedCount_eq_card_filter, ← Finset.sum_boole]; rfl
  have hf1 (p : ℕ) (hpQ : p ∈ Q) (hzp : z < (p : ℝ)) : f p = 1 := by
    have hp := hQ.1 p hpQ
    simp only [f, ArithmeticFunction.coe_mk, mem_restrictedInts_iff, hp.primeFactors,
      Finset.mem_singleton, forall_eq, hp.one_le, hpQ, hzp, and_self, ↓reduceIte]
  have hf0 (p : ℕ) (hp : p.Prime) (hnot : ¬ (p ∈ Q ∧ z < (p : ℝ))) : f p = 0 := by
    simp only [f, ArithmeticFunction.coe_mk, mem_restrictedInts_iff, hp.primeFactors,
      Finset.mem_singleton, forall_eq, hp.one_le, true_and]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rcases le_or_gt z (Real.sqrt x / 2) with hcase1 | hcase2
  · have hf_le (n : ℕ) : f n ≤ ArithmeticFunction.divisorPow ((1 : ℕ) : ℝ) n := by
      rw [Nat.cast_one, ArithmeticFunction.divisorPow_one_left, ArithmeticFunction.natCoe_apply]
      by_cases hn : n = 0
      · subst hn; simp [f]
      · rw [ArithmeticFunction.zeta_apply_ne hn, Nat.cast_one]; dsimp [f]; split_ifs <;> norm_num
    have hf_pr (y : ℝ) (hsqy : Real.sqrt x ≤ y) (_ : y ≤ x) :
        (c / 4) * y / Real.log y ≤ ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, f p := by
      rw [sum_prime_indicator_eq hQ.1 (by linarith [hz.1]) (by linarith) f hf1 hf0]
      exact primeCountIn_sub_ge hQ hc0 hcδ (hsq16.trans hsqy)
        (hlog_sq.trans (Real.log_le_log (by linarith) hsqy)) (by linarith)
    obtain ⟨hlo, hhi⟩ := hmult_asymp hx₀ (isMultiplicative_sieveIndicator Q z)
      (fun n ↦ by dsimp [f]; split_ifs <;> norm_num) hf_le hf_pr
    rw [← hf_sum, sum_prime_sub_one_div_eq hQ.1 (by linarith [hz.1]) (by linarith [hz.2]) f
      hf1 hf0] at hlo hhi
    set E : ℝ := (∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q), (1 : ℝ) / (p : ℝ)) +
      primeRecipSumIn Q z
    rw [show -(∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ Q), (1 : ℝ) / (p : ℝ)) -
        primeRecipSumIn Q z = -E by simp only [E]; ring] at hlo hhi
    obtain ⟨hE1, hE2⟩ := abs_le.mp (abs_recip_sum_sub_log_log_le (x := x) hQ (by linarith) hz.1)
    have hD_exp : Real.exp (-((1 - δ) * Real.log (Real.log x) + δ * Real.log (Real.log z))) =
        D⁻¹ := by
      rw [Real.exp_neg, Real.exp_add, mul_comm (1 - δ), mul_comm δ,
        ← Real.rpow_def_of_pos hlogx_pos (1 - δ), ← Real.rpow_def_of_pos hlogz_pos δ]
    have hexp_lo : Real.exp (-M) * D⁻¹ ≤ Real.exp (-E) := by
      rw [← hD_exp, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hexp_hi : Real.exp (-E) ≤ Real.exp M * D⁻¹ := by
      rw [← hD_exp, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    constructor
    · calc C₁ * (x / D) ≤ (D₁ * Real.exp (-M)) * (x * D⁻¹) := by
              rw [div_eq_mul_inv]; gcongr; exact min_le_left _ _
        _ = D₁ * x * (Real.exp (-M) * D⁻¹) := by ring
        _ ≤ D₁ * x * Real.exp (-E) := by gcongr
        _ ≤ (sieveRestrictedCount Q x z : ℝ) := hlo
    · calc (sieveRestrictedCount Q x z : ℝ) ≤ D₂ * x * Real.exp (-E) := hhi
        _ ≤ D₂ * x * (Real.exp M * D⁻¹) := by gcongr
        _ = (D₂ * Real.exp M) * (x / D) := by rw [div_eq_mul_inv]; ring
        _ ≤ C₂ * (x / D) := by gcongr; exact le_max_left _ _
  · have hz2 : 2 ≤ z := by linarith
    have hzx : z ≤ x := by linarith [hz.2]
    have hlogz_ge : (1 / 4 : ℝ) * Real.log x ≤ Real.log z := by
      have h := Real.log_le_log (by positivity) (by norm_num; linarith : (2 : ℝ) ^ (4 : ℕ) ≤ x)
      rw [Real.log_pow] at h; norm_num at h
      have h1 := Real.log_le_log (by linarith : 0 < Real.sqrt x / 2) hcase2.le
      rw [Real.log_div (by linarith) two_ne_zero, Real.log_sqrt (by linarith)] at h1; linarith
    have hD_le : D ≤ Real.log x :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogz_pos.le
          (Real.log_le_log (by linarith) hzx) hQ.2.1.le)
        (Real.rpow_nonneg hlogx_pos.le _)).trans_eq <| by
          rw [← Real.rpow_add hlogx_pos, sub_add_cancel, Real.rpow_one]
    have hD_ge : (1 / 4 : ℝ) * Real.log x ≤ D := by
      have hq : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ δ := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hQ.2.2.1
      calc (1 / 4 : ℝ) * Real.log x ≤ (1 / 4 : ℝ) ^ δ * Real.log x :=
              mul_le_mul_of_nonneg_right hq hlogx_pos.le
        _ = (Real.log x) ^ (1 - δ) * ((1 / 4 : ℝ) * Real.log x) ^ δ := by
              rw [Real.mul_rpow (by norm_num) hlogx_pos.le,
                show (Real.log x) ^ (1 - δ) * ((1 / 4 : ℝ) ^ δ * (Real.log x) ^ δ) =
                  (1 / 4 : ℝ) ^ δ * ((Real.log x) ^ (1 - δ) * (Real.log x) ^ δ) by ring,
                ← Real.rpow_add hlogx_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ D := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlogz_ge hQ.2.1.le)
              (Real.rpow_nonneg hlogx_pos.le _)
    constructor
    · have hpr_le : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, f n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun n _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
      rw [sum_prime_indicator_eq hQ.1 (by linarith) hzx f hf1 hf0, ← hf_sum] at hpr_le
      have hlogx_ge : 24 * κ / c ≤ Real.log x := hlog_sq.trans (Real.log_le_log (by linarith)
        (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))))
      calc C₁ * (x / D) ≤ (c / 16) * (x / D) := by gcongr; exact min_le_right _ _
        _ ≤ (c / 16) * (x / ((1 / 4 : ℝ) * Real.log x)) := by gcongr
        _ = (c / 4) * x / Real.log x := by ring
        _ ≤ (primeCountIn Q x : ℝ) - (primeCountIn Q z : ℝ) :=
            primeCountIn_sub_ge hQ hc0 hcδ (by linarith) hlogx_ge hz.2
        _ ≤ (sieveRestrictedCount Q x z : ℝ) := hpr_le
    · have hsub : {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ x ∧
          ∀ p ∈ n.primeFactors, z < (p : ℝ)} ⊆ ↑(Nat.intervalPrimeFreeFinset x 2 z) := by
        intro n ⟨hnQ, hnx, hpf⟩; rw [Finset.mem_coe, Nat.mem_intervalPrimeFreeFinset_iff]
        exact ⟨(mem_restrictedInts_iff.mp hnQ).1, hnx,
          fun p hp ⟨_, hpz⟩ ↦ not_le.mpr (hpf p hp) hpz⟩
      have hcard_le : (sieveRestrictedCount Q x z : ℝ) ≤
          ((Nat.intervalPrimeFreeFinset x 2 z).card : ℝ) := by
        rw [sieveRestrictedCount_def]
        exact_mod_cast (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
          (Set.ncard_coe_finset _)
      calc (sieveRestrictedCount Q x z : ℝ)
          ≤ Nat.intervalDivisorFreeConst * x * Real.log 2 / Real.log z :=
            hcard_le.trans (Nat.card_intervalPrimeFreeFinset_le le_rfl hz2 hzx)
        _ ≤ Nat.intervalDivisorFreeConst * x * 1 / ((1 / 4 : ℝ) * D) := by
            have := Nat.intervalDivisorFreeConst_pos
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity))
              (by positivity) (by linarith)
        _ = (4 * Nat.intervalDivisorFreeConst) * (x / D) := by ring
        _ ≤ C₂ * (x / D) := by gcongr; exact le_max_right _ _

/-- Corollary of Lemma 2.3: for `c ∈ (0, 1 / 10]` and `κ ≥ 2`, uniformly
over all prime sets `Q` satisfying `HasPrimeDensity Q δ κ` with `c ≤ δ` and all `N > y₀`,
`|S_Q(N)| ≍_{c, κ} N / (log N)^{1 - δ}`. -/
theorem restrictedIntsCount_asymp {c κ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {N : ℝ}, y₀ < N →
          C₁ * (N / (Real.log N) ^ (1 - δ)) ≤ (restrictedIntsCount Q N : ℝ) ∧
            (restrictedIntsCount Q N : ℝ) ≤ C₂ * (N / (Real.log N) ^ (1 - δ)) := by
  obtain ⟨y₀, C₁, C₂, hy₀, hC₁, hC₂, hmain⟩ := sieveRestrictedCount_asymp hc0 hc1 hκ
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog32_le : Real.log (3 / 2 : ℝ) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  refine ⟨y₀, C₁, C₂ / Real.log (3 / 2 : ℝ), hy₀, hC₁, div_pos hC₂ hlog32,
    fun {Q} {δ} hQ hcδ {N} hN ↦ ?_⟩
  have h3_le : 3 ≤ N := by
    have : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    linarith [Real.add_one_lt_exp (Real.exp_pos 1).ne']
  obtain ⟨hlo, hhi⟩ := hmain hQ hcδ hN ⟨le_rfl, by linarith⟩
  rw [sieveRestrictedCount_eq_restrictedIntsCount (by norm_num : (3 / 2 : ℝ) < 2)] at hlo hhi
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hpow_lo : Real.log (3 / 2 : ℝ) ≤ (Real.log (3 / 2 : ℝ)) ^ δ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hlog32 hlog32_le hQ.2.2.1
  have hpow_hi : (Real.log (3 / 2 : ℝ)) ^ δ ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hlog32 hlog32_le hQ.2.1.le
  refine ⟨le_trans ?_ hlo, hhi.trans ?_⟩
  · gcongr
    exact (mul_le_mul_of_nonneg_left hpow_hi (Real.rpow_nonneg hlogN.le _)).trans_eq (mul_one _)
  · calc C₂ * (N / ((Real.log N) ^ (1 - δ) * (Real.log (3 / 2 : ℝ)) ^ δ))
        ≤ C₂ * (N / ((Real.log N) ^ (1 - δ) * Real.log (3 / 2 : ℝ))) := by gcongr
      _ = (C₂ / Real.log (3 / 2 : ℝ)) * (N / (Real.log N) ^ (1 - δ)) := by ring

end Papers.arxiv_2603_19212
