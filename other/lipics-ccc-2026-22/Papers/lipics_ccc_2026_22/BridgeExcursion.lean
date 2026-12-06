module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2026_22.Defs
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Bridges and Longest-Excursion Lower Bounds (Section 3, Lemma 17)

This module formalizes the random-bridge excursion bounds in Section 3 of
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`),
entirely under standard Lean axioms (`0` megatheorems, `0` external axioms).

## Main results

* `lemma17_literal_false`: disproof of the literal equality stated in Lemma 17 (`paper.md`
  lines 353–359) at `a = n`, where `ℙ_B[λ(B) ≤ 2n] = 1` whereas the claimed right-hand side is
  `O((n + 1)^{-1/2}) → 0`.
* `lemma17_literal_interior_false`: interior disproof showing the claimed Lemma 17 right-hand
  side also fails for sufficiently large `n ≥ N₀` and interior `n^{2/3} ≤ a ≤ n / 2`.
* `lemma17_repaired_lower_bound`: self-contained proof of the sharp repaired lower bound
  `ℙ_B[λ(B) ≤ 2a] ≥ c · exp(-β n / a)` for all `n ≥ 1` and `a ≥ 1`, via an alternating-sign
  cutpoint construction and elementary near-central binomial lower bounds.
* `lemma17_repaired_lower_bound_real`: real-parameter corollary matching the `a : ℝ` quantifier
  of Lemma 17 (`a ≥ 1`, hence in particular `a ≥ n^{2/3}`).
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset

/-! ### 1. Elementary Binomial and Exponential Bounds -/

section BinomialBounds

/-- Elementary central binomial lower bound: `16^b ≤ 4 b · C(2b, b)^2` for all `b ≥ 1`. -/
private theorem four_mul_centralBinom_sq_ge {b : ℕ} (hb : 1 ≤ b) :
    16 ^ b ≤ 4 * b * (2 * b).choose b ^ 2 := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos b)
    have hrec : (b + 1) * (2 * (b + 1)).choose (b + 1) = 2 * (2 * b + 1) * (2 * b).choose b := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ b
    have hsq : (b + 1) ^ 2 * (2 * (b + 1)).choose (b + 1) ^ 2 =
        4 * (2 * b + 1) ^ 2 * (2 * b).choose b ^ 2 := by
      have := congrArg (· ^ 2) hrec
      nlinarith
    calc (b + 1) * 16 ^ (b + 1)
        = 16 * (b + 1) * 16 ^ b := by rw [pow_succ]; ring
      _ ≤ 16 * (b + 1) * (4 * b * (2 * b).choose b ^ 2) :=
          Nat.mul_le_mul_left _ ih
      _ = 64 * b * (b + 1) * (2 * b).choose b ^ 2 := by ring
      _ ≤ 16 * (2 * b + 1) ^ 2 * (2 * b).choose b ^ 2 := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
      _ = 4 * ((b + 1) ^ 2 * (2 * (b + 1)).choose (b + 1) ^ 2) := by rw [hsq]; ring
      _ = (b + 1) * (4 * (b + 1) * (2 * (b + 1)).choose (b + 1) ^ 2) := by ring

private theorem exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hpos : 0 < 1 + 2 * t := by linarith
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h1 : Real.exp (-2 * t) * (1 + 2 * t) ≤ 1 := by
    calc Real.exp (-2 * t) * (1 + 2 * t)
        ≤ Real.exp (-2 * t) * Real.exp (2 * t) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = Real.exp (-2 * t + 2 * t) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  nlinarith

/-- Near-central binomial lower bound: `C(2m, m + d) ≥ exp(-2 d² / m) · C(2m, m)` for `3d ≤ m`. -/
private theorem choose_add_ge_exp_mul_central {m d : ℕ} (hm : 1 ≤ m) (hd : 3 * d ≤ m) :
    Real.exp (-2 * (d : ℝ) ^ 2 / m) * ((2 * m).choose m : ℝ) ≤ ((2 * m).choose (m + d) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega)
    have hsucc := Nat.choose_succ_right_eq (2 * m) (m + d)
    have hsub : 2 * m - (m + d) = m - d := by omega
    rw [hsub] at hsucc
    have hsuccR : ((2 * m).choose (m + d + 1) : ℝ) * ((m + d + 1 : ℕ) : ℝ) =
        ((2 * m).choose (m + d) : ℝ) * ((m - d : ℕ) : ℝ) := by
      exact_mod_cast hsucc
    have hden : (0 : ℝ) < (m : ℝ) + d + 1 := by positivity
    have hratio : ((2 * m).choose (m + d + 1) : ℝ) =
        (1 - (2 * (d : ℝ) + 1) / ((m : ℝ) + d + 1)) * ((2 * m).choose (m + d) : ℝ) := by
      have hmd : ((m - d : ℕ) : ℝ) = (m : ℝ) - d := Nat.cast_sub (by omega)
      have h1 : ((m + d + 1 : ℕ) : ℝ) = (m : ℝ) + d + 1 := by push_cast; ring
      rw [hmd, h1] at hsuccR
      field_simp at hsuccR ⊢
      linarith
    set t : ℝ := (2 * (d : ℝ) + 1) / ((m : ℝ) + d + 1)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      have : (3 * (d + 1) : ℝ) ≤ m := by exact_mod_cast hd
      linarith
    have ht_le : t ≤ (2 * (d : ℝ) + 1) / m := by
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      exact div_le_div_of_nonneg_left (by positivity) hmpos (by linarith)
    have hexp1 : Real.exp (-2 * (2 * (d : ℝ) + 1) / m) ≤ 1 - t := by
      have hrew : -2 * (2 * (d : ℝ) + 1) / m = -2 * ((2 * (d : ℝ) + 1) / m) := by ring
      calc Real.exp (-2 * (2 * (d : ℝ) + 1) / m)
          ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by rw [hrew]; linarith)
        _ ≤ 1 - t := exp_neg_two_mul_le_one_sub ht0 ht1
    have hcomb : Real.exp (-2 * ((d + 1 : ℕ) : ℝ) ^ 2 / m) =
        Real.exp (-2 * (2 * (d : ℝ) + 1) / m) * Real.exp (-2 * (d : ℝ) ^ 2 / m) := by
      rw [← Real.exp_add]
      congr 1
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [show m + (d + 1) = m + d + 1 by omega, hratio, hcomb, mul_assoc]
    exact mul_le_mul hexp1 ih' (by positivity) (by linarith)

/-- Signed near-central binomial lower bound: for `3 |s| ≤ m`,
`C(2m, (m + s).toNat) ≥ exp(-2 s² / m) · C(2m, m)`. -/
private theorem choose_shift_ge_exp_mul_central {m : ℕ} {s : ℤ} (hm : 1 ≤ m)
    (hs : 3 * s.natAbs ≤ m) :
    Real.exp (-2 * (s : ℝ) ^ 2 / m) * ((2 * m).choose m : ℝ) ≤
      ((2 * m).choose (m + s).toNat : ℝ) := by
  have hbase := choose_add_ge_exp_mul_central hm hs
  have hsq : ((s.natAbs : ℕ) : ℝ) ^ 2 = (s : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [hsq] at hbase
  refine hbase.trans_eq ?_
  congr 1
  by_cases hnonneg : 0 ≤ s
  · have : (m + s).toNat = m + s.natAbs := by omega
    rw [this]
  · have h1 : (m + s).toNat = m - s.natAbs := by omega
    rw [h1, ← Nat.choose_symm (by omega : m - s.natAbs ≤ 2 * m)]
    congr 1; omega

/-- Number of `±1` length-`2L` sequences with total sum `2s` is `C(2L, L + s)`. -/
private theorem card_partSum_eq (L : ℕ) (s : ℤ) (hs : s.natAbs ≤ L) :
    (Finset.univ.filter fun g : Fin (2 * L) → Bool => partSum g Finset.univ = 2 * s).card =
      (2 * L).choose (L + s).toNat := by
  classical
  have hcard : ((Finset.univ : Finset (Fin (2 * L))).powersetCard (L + s).toNat).card =
      (2 * L).choose (L + s).toNat := by simp
  rw [← hcard]
  refine Finset.card_bij (fun g _ => Finset.univ.filter fun x => g x = true)
    (fun g hg => ?_) (fun g₁ _ g₂ _ heq => ?_) (fun S hS => ?_)
  · rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hps := partSum_eq_two_mul_filter_sub_card g Finset.univ
    have hgt := (Finset.mem_filter.mp hg).2
    rw [Finset.card_univ, Fintype.card_fin] at hps
    omega
  · funext x
    have hx : x ∈ Finset.univ.filter (fun y => g₁ y = true) ↔
        x ∈ Finset.univ.filter (fun y => g₂ y = true) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases h1 : g₁ x <;> cases h2 : g₂ x <;> simp_all
  · rw [Finset.mem_powersetCard] at hS
    refine ⟨fun x => decide (x ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hps := partSum_eq_two_mul_filter_sub_card (fun x : Fin (2 * L) => decide (x ∈ S))
        Finset.univ
      have hfilt : (Finset.univ.filter fun x : Fin (2 * L) => decide (x ∈ S) = true) = S := by
        ext x; simp
      rw [hfilt, hS.2, Finset.card_univ, Fintype.card_fin] at hps
      omega
    · ext x; simp

/-- Number of balanced partitions of `Fin (2n)` equals `C(2n, n)`. -/
private theorem card_balancedPartitions_fin (n : ℕ) :
    (balancedPartitions (Fin (2 * n))).card = (2 * n).choose n := by
  have h := card_partSum_eq n 0 (by simp)
  simp only [mul_zero, add_zero, Int.toNat_natCast] at h
  convert h using 2
  ext f
  simp [mem_balancedPartitions, isBalanced_iff_partSum_univ]

end BinomialBounds

/-! ### 2. Lemma 17: Counterexample to Literal Equality & Repaired Lower Bound -/

section Lemma17

/-- **Disproof of the literal equality in Lemma 17** (`paper.md` lines 353–359): for any
`0 < C₁ ≤ C₂` and `β > 0`, taking `n = ⌈C₂²⌉ + 1` and `a = n ≥ n^{2/3}` yields
`ℙ_B[λ(B) ≤ 2n] = 1` whereas the claimed right-hand side is at most `C₂ (n + 1)^{-1/2} < 1`. -/
theorem lemma17_literal_false :
    ¬ ∃ (C₁ C₂ β : ℝ), 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < β ∧
      ∀ (n : ℕ) (a : ℝ), 1 ≤ n → (n : ℝ) ^ ((2 : ℝ) / 3) ≤ a →
        ∃ C : ℝ, C₁ ≤ C ∧ C ≤ C₂ ∧
          balancedProb (Fin (2 * n)) (fun f => (longestExcursion f : ℝ) ≤ 2 * a) =
            C * min (((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) (a ^ (-(1 : ℝ) / 2)) *
              Real.exp (-β * (n : ℝ) / a) := by
  rintro ⟨C₁, C₂, β, hC₁, hC₁₂, hβ, hmain⟩
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hC₁₂
  set n : ℕ := Nat.ceil (C₂ ^ 2) + 1
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ha_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
      _ = n := Real.rpow_one _
  obtain ⟨C, _, hCC₂, hEq⟩ := hmain n (n : ℝ) hn1 ha_ge
  have hlhs : balancedProb (Fin (2 * n)) (fun f => (longestExcursion f : ℝ) ≤ 2 * (n : ℝ)) = 1 := by
    classical
    rw [balancedProb_eq_div]
    have hne : (balancedPartitions (Fin (2 * n))).Nonempty :=
      balancedPartitions_nonempty_of_even (by simp)
    have hpos : (0 : ℝ) < (balancedPartitions (Fin (2 * n))).card := by exact_mod_cast hne.card_pos
    have hfilt : (balancedPartitions (Fin (2 * n))).filter
        (fun f => (longestExcursion f : ℝ) ≤ 2 * (n : ℝ)) =
        balancedPartitions (Fin (2 * n)) := by
      rw [Finset.filter_eq_self]
      intro f _
      have hle : longestExcursion f ≤ 2 * n := longestExcursion_le_len f
      exact_mod_cast hle
    rw [hfilt, div_self hpos.ne']
  have hexp : Real.exp (-β * (n : ℝ) / (n : ℝ)) ≤ 1 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hn0]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hmin : min (((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ((n : ℝ) ^ (-(1 : ℝ) / 2)) ≤
      ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) := min_le_left _ _
  have hpow : ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
    rw [show (-(1 : ℝ) / 2) =
      -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hsqrt : C₂ < Real.sqrt ((n : ℝ) + 1) := by
    have hsq : C₂ ^ 2 < (n : ℝ) + 1 := by
      have hceil : C₂ ^ 2 ≤ (Nat.ceil (C₂ ^ 2) : ℝ) := Nat.le_ceil _
      have hn_cast : (n : ℝ) = (Nat.ceil (C₂ ^ 2) : ℝ) + 1 := by simp [n]
      linarith
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg C₂) hsq
    rwa [Real.sqrt_sq hC₂.le] at h1
  have hrhs_lt : C * min (((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ((n : ℝ) ^ (-(1 : ℝ) / 2)) *
      Real.exp (-β * (n : ℝ) / (n : ℝ)) < 1 := by
    have hmin_nonneg : 0 ≤ min (((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ((n : ℝ) ^ (-(1 : ℝ) / 2)) :=
      le_min (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    calc C * min (((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ((n : ℝ) ^ (-(1 : ℝ) / 2)) *
            Real.exp (-β * (n : ℝ) / (n : ℝ))
        ≤ C * min (((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ((n : ℝ) ^ (-(1 : ℝ) / 2)) * 1 :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (by linarith) hmin_nonneg)
      _ ≤ C₂ * ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
          rw [mul_one]
          exact mul_le_mul hCC₂ hmin hmin_nonneg hC₂.le
      _ = C₂ * (Real.sqrt ((n : ℝ) + 1))⁻¹ := by rw [hpow]
      _ < Real.sqrt ((n : ℝ) + 1) * (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
          exact mul_lt_mul_of_pos_right hsqrt (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
      _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  linarith

/-- Discrete IVT for `±1` walks: a strict sign change between `a < b` forces a zero in `(a, b)`. -/
private theorem walk_exists_zero_of_sign_change {N : ℕ} (f : Fin N → Bool)
    {a b : Fin (N + 1)} (hab : a < b) (hsign : walk f a * walk f b < 0) :
    ∃ k : Fin (N + 1), a < k ∧ k < b ∧ walk f k = 0 := by
  have haux : ∀ d : ℕ, ∀ a b : Fin (N + 1), b.val - a.val = d → a < b →
      walk f a * walk f b < 0 → ∃ k : Fin (N + 1), a < k ∧ k < b ∧ walk f k = 0 := by
    intro d
    induction d with
    | zero => intro a b hd hab _; omega
    | succ d ih =>
      intro a b hd hab hsign
      let a' : Fin N := ⟨a.val, by have := b.isLt; omega⟩
      have ha'_cast : a'.castSucc = a := Fin.ext rfl
      have hstep : |walk f a'.succ - walk f a| = 1 := by
        simpa [ha'_cast] using walk_step_abs f a'
      by_cases h1 : a'.succ = b
      · rw [h1] at hstep
        exfalso
        rcases lt_or_gt_of_ne (show walk f a ≠ 0 by
          intro h; rw [h, zero_mul] at hsign; exact lt_irrefl 0 hsign) with ha_neg | ha_pos
        · have hb_pos : 0 < walk f b := by nlinarith
          have : walk f b - walk f a ≥ 2 := by omega
          rw [abs_of_nonneg (by omega)] at hstep; omega
        · have hb_neg : walk f b < 0 := by nlinarith
          have : walk f b - walk f a ≤ -2 := by omega
          rw [abs_of_nonpos (by omega)] at hstep; omega
      · have ha'_lt : a'.succ < b := lt_of_le_of_ne (by change a.val + 1 ≤ b.val; omega) h1
        by_cases hz : walk f a'.succ = 0
        · exact ⟨a'.succ, by change a.val < a.val + 1; omega, ha'_lt, hz⟩
        · have hsame : walk f a * walk f a'.succ > 0 := by
            rcases lt_or_gt_of_ne (show walk f a ≠ 0 by
              intro h; rw [h, zero_mul] at hsign; exact lt_irrefl 0 hsign) with ha_neg | ha_pos
            · have : walk f a'.succ < 0 := by
                by_contra hge; push Not at hge
                have hp : 0 < walk f a'.succ := lt_of_le_of_ne hge (Ne.symm hz)
                rw [abs_of_nonneg (by omega)] at hstep; omega
              nlinarith
            · have : 0 < walk f a'.succ := by
                by_contra hle; push Not at hle
                have hn : walk f a'.succ < 0 := lt_of_le_of_ne hle hz
                rw [abs_of_nonpos (by omega)] at hstep; omega
              nlinarith
          have hsign' : walk f a'.succ * walk f b < 0 := by
            rcases lt_or_gt_of_ne (show walk f a ≠ 0 by
              intro h; rw [h, zero_mul] at hsign; exact lt_irrefl 0 hsign) with ha_neg | ha_pos
            · have : walk f a'.succ < 0 := by nlinarith
              have : 0 < walk f b := by nlinarith
              nlinarith
            · have : 0 < walk f a'.succ := by nlinarith
              have : walk f b < 0 := by nlinarith
              nlinarith
          obtain ⟨k, hk1, hk2, hkz⟩ := ih a'.succ b (by simp [a']; omega) ha'_lt hsign'
          exact ⟨k, lt_trans (by change a.val < a.val + 1; omega) hk1, hk2, hkz⟩
  exact haux (b.val - a.val) a b rfl hab hsign

/-- Difference of walk values between `a ≤ b` equals the sum over `[a, b)`. -/
theorem walk_sub_eq_sum {N : ℕ} (f : Fin N → Bool) {a b : Fin (N + 1)} (hab : a ≤ b) :
    walk f b - walk f a =
      ∑ j ∈ (Finset.univ.filter fun x : Fin N => a.val ≤ x.val ∧ x.val < b.val), signVal (f j) := by
  rw [walk_eq_sum, walk_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have habv : a.val ≤ b.val := hab
  by_cases h1 : j.val < b.val <;> by_cases h2 : j.val < a.val <;>
    simp [h1, h2]; omega

/-- Counting walks of length `N` passing through prescribed cutpoint heights `h : Fin (K + 1) → ℤ`
factors as the product of block counts. -/
private theorem card_walks_with_cutpoints {K N : ℕ}
    (t : Fin (K + 1) → ℕ) (ht0 : t 0 = 0) (htK : t (Fin.last K) = N)
    (ht_mono : ∀ j : Fin K, t j.castSucc ≤ t j.succ)
    (h : Fin (K + 1) → ℤ) (hh0 : h 0 = 0) :
    (Finset.univ.filter fun f : Fin N → Bool =>
      ∀ j : Fin (K + 1), walk f ⟨t j, by
        have hle : ∀ i : Fin (K + 1), t i ≤ N := by
          intro i
          have hm : Monotone t := by
            have aux : ∀ d : ℕ, ∀ i₁ i₂ : Fin (K + 1), i₂.val - i₁.val = d → i₁ ≤ i₂ →
              t i₁ ≤ t i₂ := by
              intro d; induction d with
              | zero => intro i₁ i₂ hd hle; have : i₁ = i₂ := Fin.ext (by omega); rw [this]
              | succ d ih =>
                intro i₁ i₂ hd hle
                let j : Fin K := ⟨i₁.val, by have := i₂.isLt; omega⟩
                have h1 : t i₁ ≤ t j.succ := ht_mono j
                have hle' : j.succ ≤ i₂ := by change i₁.val + 1 ≤ i₂.val; omega
                exact h1.trans (ih j.succ i₂ (by simp [j]; omega) hle')
            exact fun i₁ i₂ hle => aux (i₂.val - i₁.val) i₁ i₂ rfl hle
          exact (hm (Fin.le_last i)).trans_eq htK
        exact Nat.lt_succ_of_le (hle j)⟩ = h j).card =
      ∏ j : Fin K,
        (Finset.univ.filter fun g : Fin (t j.succ - t j.castSucc) → Bool =>
          partSum g Finset.univ = h j.succ - h j.castSucc).card := by
  classical
  have ht_mono' : Monotone t := by
    have aux : ∀ d : ℕ, ∀ i₁ i₂ : Fin (K + 1), i₂.val - i₁.val = d → i₁ ≤ i₂ → t i₁ ≤ t i₂ := by
      intro d; induction d with
      | zero => intro i₁ i₂ hd hle; have : i₁ = i₂ := Fin.ext (by omega); rw [this]
      | succ d ih =>
        intro i₁ i₂ hd hle
        let j : Fin K := ⟨i₁.val, by have := i₂.isLt; omega⟩
        have hle' : j.succ ≤ i₂ := by change i₁.val + 1 ≤ i₂.val; omega
        exact (ht_mono j).trans (ih j.succ i₂ (by simp [j]; omega) hle')
    exact fun i₁ i₂ hle => aux (i₂.val - i₁.val) i₁ i₂ rfl hle
  have ht_le_N : ∀ i : Fin (K + 1), t i ≤ N := fun i => (ht_mono' (Fin.le_last i)).trans_eq htK
  -- Build equivalence between `Fin N → Bool` and the dependent product of block functions.
  let splitFn (f : Fin N → Bool) (j : Fin K) (u : Fin (t j.succ - t j.castSucc)) : Bool :=
    f ⟨t j.castSucc + u.val, by have := ht_le_N j.succ; have := u.isLt; omega⟩
  have hpiece_sum : ∀ (f : Fin N → Bool) (j : Fin K),
      partSum (splitFn f j) Finset.univ =
        walk f ⟨t j.succ, Nat.lt_succ_of_le (ht_le_N j.succ)⟩ -
        walk f ⟨t j.castSucc, Nat.lt_succ_of_le (ht_le_N j.castSucc)⟩ := by
    intro f j
    rw [walk_sub_eq_sum f (ht_mono j), partSum_eq_sum]
    symm
    refine Finset.sum_bij
      (fun x hx => ⟨x.val - t j.castSucc, by
        have h2 := (Finset.mem_filter.mp hx).2; dsimp only at h2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        dsimp only at h1 h2
        have hv : x₁.val - t j.castSucc = x₂.val - t j.castSucc := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun u _ => ⟨⟨t j.castSucc + u.val, by have := ht_le_N j.succ; have := u.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
          by dsimp only; have := u.isLt; omega⟩,
        by ext; simp⟩)
      (fun x hx => by
        have h1 := (Finset.mem_filter.mp hx).2
        dsimp only at h1
        simp only [splitFn]
        congr 2; ext; dsimp only; omega)
  have hex_block : ∀ x : Fin N, ∃ j : Fin K, t j.castSucc ≤ x.val ∧ x.val < t j.succ := by
    intro x
    have hex : ∃ k : ℕ, ∃ hk : k < K + 1, x.val < t ⟨k, hk⟩ :=
      ⟨K, Nat.lt_succ_self K, by
        have hlast : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = Fin.last K := rfl
        rw [hlast, htK]; exact x.isLt⟩
    let k := Nat.find hex
    have hk_spec := Nat.find_spec hex
    have hk_lt : k < K + 1 := hk_spec.1
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hlt := hk_spec.2
      have : (⟨k, hk_spec.1⟩ : Fin (K + 1)) = 0 := Fin.ext hk0
      rw [this, ht0] at hlt; omega
    let j : Fin K := ⟨k - 1, by omega⟩
    have hj_succ : j.succ = ⟨k, hk_spec.1⟩ := Fin.ext (by simp [j]; omega)
    have hj_le : t j.castSucc ≤ x.val := by
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hlt⟩
    exact ⟨j, hj_le, hj_succ ▸ hk_spec.2⟩
  -- Rewrite RHS as card of `Fintype.piFinset`.
  let S (j : Fin K) : Finset (Fin (t j.succ - t j.castSucc) → Bool) :=
    Finset.univ.filter fun g => partSum g Finset.univ = h j.succ - h j.castSucc
  rw [← Fintype.card_piFinset S]
  refine Finset.card_bij (fun f _ => splitFn f) (fun f hf => ?_) (fun f₁ _ f₂ _ heq => ?_)
    (fun gs hgs => ?_)
  · rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hpiece_sum f j]
    have hf' := (Finset.mem_filter.mp hf).2
    rw [hf' j.succ, hf' j.castSucc]
  · funext x
    obtain ⟨j, hj1, hj2⟩ := hex_block x
    have h1 := congrFun (congrFun heq j) ⟨x.val - t j.castSucc, by omega⟩
    simp only [splitFn] at h1
    have hx_eq : (⟨t j.castSucc + (x.val - t j.castSucc), by
        have := ht_le_N j.succ; omega⟩ : Fin N) = x := Fin.ext (by simp; omega)
    simpa [hx_eq] using h1
  · let f : Fin N → Bool := fun x =>
      let j := Classical.choose (hex_block x)
      have hj := Classical.choose_spec (hex_block x)
      gs j ⟨x.val - t j.castSucc, Nat.sub_lt_sub_right hj.1 hj.2⟩
    have hsplit_f : splitFn f = gs := by
      funext j u
      simp only [splitFn, f]
      let x : Fin N := ⟨t j.castSucc + u.val, by have := ht_le_N j.succ; have := u.isLt; omega⟩
      have hj' := Classical.choose_spec (hex_block x)
      have hjj : Classical.choose (hex_block x) = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : t (Classical.choose (hex_block x)).succ ≤ t j.castSucc :=
            ht_mono' (by change (Classical.choose (hex_block x)).val + 1 ≤ j.val; omega)
          have h2 : x.val < t (Classical.choose (hex_block x)).succ := hj'.2
          dsimp only [x] at h2; omega
        · have hle : t j.succ ≤ t (Classical.choose (hex_block x)).castSucc :=
            ht_mono' (by change j.val + 1 ≤ (Classical.choose (hex_block x)).val; omega)
          have h1 : t (Classical.choose (hex_block x)).castSucc ≤ x.val := hj'.1
          have hu := u.isLt
          dsimp only [x] at h1; omega
      have hgen : ∀ (j' : Fin K) (hj' : x.val - t j'.castSucc < t j'.succ - t j'.castSucc),
          j' = j → gs j' ⟨x.val - t j'.castSucc, hj'⟩ = gs j u := by
        rintro _ hj' rfl
        congr 1; exact Fin.ext (by dsimp only [x]; omega)
      exact hgen (Classical.choose (hex_block x)) _ hjj
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, hsplit_f⟩
    -- Prove `walk f ⟨t j, _⟩ = h j` by induction on `j.val`.
    have hind : ∀ k : ℕ, ∀ hk : k < K + 1,
        walk f ⟨t ⟨k, hk⟩, Nat.lt_succ_of_le (ht_le_N ⟨k, hk⟩)⟩ = h ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : (⟨0, hk⟩ : Fin (K + 1)) = 0 := Fin.ext rfl
        rw [h0, hh0]
        have htz : (⟨t 0, Nat.lt_succ_of_le (ht_le_N 0)⟩ : Fin (N + 1)) = 0 := Fin.ext ht0
        rw [htz, walk_zero]
      | succ k ih =>
        intro hk
        let j' : Fin K := ⟨k, by omega⟩
        have hprev := ih (by omega)
        have hdiff := hpiece_sum f j'
        rw [hsplit_f] at hdiff
        have hgs_j := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hgs j')).2
        have hcast_eq : j'.castSucc = ⟨k, by omega⟩ := Fin.ext rfl
        have hsucc_eq : j'.succ = ⟨k + 1, hk⟩ := Fin.ext rfl
        have h1 : walk f ⟨t j'.succ, Nat.lt_succ_of_le (ht_le_N j'.succ)⟩ -
            walk f ⟨t j'.castSucc, Nat.lt_succ_of_le (ht_le_N j'.castSucc)⟩ =
            h j'.succ - h j'.castSucc := hdiff.symm.trans hgs_j
        rw [hcast_eq, hsucc_eq] at h1
        linarith
    exact hind j.val j.isLt

/-- Final ratio arithmetic for Lemma 17, factored out for fast elaboration. -/
private theorem lemma17_final_calc {n a b K M Llast : ℕ} {num den : ℝ}
    (ha : 1 ≤ a) (hb : 333 ≤ b) (hK : 3 ≤ K) (hKb : K * b ≤ n) (ha4b : a ≤ 4 * b)
    (hLlo : b ≤ Llast) (hLhi : Llast ≤ 2 * n + 1)
    (hM_ratio : (1 / 2 : ℝ) ≤ (M : ℝ) / Real.sqrt (b : ℝ))
    (htotal_ge : (M : ℝ) ^ (K - 1) *
      (Real.exp (-8 * (K : ℝ)) * (4 : ℝ) ^ n /
        ((2 : ℝ) ^ K * (Real.sqrt (b : ℝ)) ^ (K - 1) * Real.sqrt (Llast : ℝ))) ≤ num)
    (hden_ub : den ≤ (4 : ℝ) ^ n / Real.sqrt ((2 * n + 1 : ℕ) : ℝ))
    (hden_pos : 0 < den) :
    (1 / 2 : ℝ) * Real.exp (-1400 * (n : ℝ) / (a : ℝ)) ≤ num / den := by
  have hLlast_le : Real.sqrt (Llast : ℝ) ≤ Real.sqrt ((2 * n + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hLhi)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hLpos_nat : 0 < Llast := by omega
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hsbpos : (0 : ℝ) < (Real.sqrt (b : ℝ)) ^ (K - 1) := by positivity
  have hslpos : (0 : ℝ) < Real.sqrt (Llast : ℝ) := by positivity
  have hsnpos : (0 : ℝ) < Real.sqrt ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hrew : ((M : ℝ) ^ (K - 1) *
        (Real.exp (-8 * (K : ℝ)) * (4 : ℝ) ^ n /
          ((2 : ℝ) ^ K * (Real.sqrt (b : ℝ)) ^ (K - 1) * Real.sqrt (Llast : ℝ)))) /
      ((4 : ℝ) ^ n / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * ((M : ℝ) / Real.sqrt (b : ℝ) / 2) ^ (K - 1) *
        Real.exp (-8 * (K : ℝ)) *
        (Real.sqrt ((2 * n + 1 : ℕ) : ℝ) / Real.sqrt (Llast : ℝ)) := by
    have h2K : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [div_pow, div_pow, h2K]
    field_simp
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((2 * n + 1 : ℕ) : ℝ) / Real.sqrt (Llast : ℝ) :=
    (one_le_div hslpos).mpr hLlast_le
  have hquarter : (Real.exp (-2)) ^ (K - 1) ≤ ((M : ℝ) / Real.sqrt (b : ℝ) / 2) ^ (K - 1) := by
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ (K - 1)
    have he2 : Real.exp (-2) ≤ 1 / 4 := by
      have h1 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have := mul_le_mul h2 h2 (by norm_num) (Real.exp_pos 1).le
        rw [← Real.exp_add] at this
        norm_num at this; exact this
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by norm_num; exact h1)
    linarith
  have hle_exp : Real.exp (-2 * (K : ℝ)) ≤ (Real.exp (-2)) ^ (K - 1) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hKm : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ K by omega)]; norm_num
    rw [hKm]; linarith
  have hratio_ge : (1 / 2 : ℝ) * Real.exp (-10 * (K : ℝ)) ≤
      ((M : ℝ) ^ (K - 1) *
        (Real.exp (-8 * (K : ℝ)) * (4 : ℝ) ^ n /
          ((2 : ℝ) ^ K * (Real.sqrt (b : ℝ)) ^ (K - 1) * Real.sqrt (Llast : ℝ)))) /
      ((4 : ℝ) ^ n / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) := by
    rw [hrew]
    calc (1 / 2 : ℝ) * Real.exp (-10 * (K : ℝ))
        = (1 / 2 : ℝ) * Real.exp (-2 * (K : ℝ)) * Real.exp (-8 * (K : ℝ)) * 1 := by
          rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * (Real.exp (-2)) ^ (K - 1) * Real.exp (-8 * (K : ℝ)) * 1 := by gcongr
      _ ≤ (1 / 2 : ℝ) * ((M : ℝ) / Real.sqrt (b : ℝ) / 2) ^ (K - 1) *
            Real.exp (-8 * (K : ℝ)) *
            (Real.sqrt ((2 * n + 1 : ℕ) : ℝ) / Real.sqrt (Llast : ℝ)) := by gcongr
  have hK_bound : 10 * (K : ℝ) ≤ 1400 * (n : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 10 * K * a ≤ 10 * K * (4 * b) := Nat.mul_le_mul_left _ ha4b
    have h2 : 10 * K * (4 * b) = 40 * (K * b) := by ring
    have h3 : 40 * (K * b) ≤ 40 * n := Nat.mul_le_mul_left 40 hKb
    have hnat : 10 * K * a ≤ 1400 * n := by omega
    exact_mod_cast hnat
  have hnum_nn : 0 ≤ num := le_trans (by positivity) htotal_ge
  have hneg : -1400 * (n : ℝ) / (a : ℝ) ≤ -10 * (K : ℝ) := by
    have hrew_neg : -1400 * (n : ℝ) / (a : ℝ) = -(1400 * (n : ℝ) / (a : ℝ)) := by ring
    linarith
  calc (1 / 2 : ℝ) * Real.exp (-1400 * (n : ℝ) / (a : ℝ))
      ≤ (1 / 2 : ℝ) * Real.exp (-10 * (K : ℝ)) := by gcongr
    _ ≤ ((M : ℝ) ^ (K - 1) *
          (Real.exp (-8 * (K : ℝ)) * (4 : ℝ) ^ n /
            ((2 : ℝ) ^ K * (Real.sqrt (b : ℝ)) ^ (K - 1) * Real.sqrt (Llast : ℝ)))) /
        ((4 : ℝ) ^ n / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) := hratio_ge
    _ ≤ num / den := div_le_div₀ hnum_nn htotal_ge hden_pos hden_ub

/-- **Repaired Lemma 17 (lower bound on short longest excursions)**: there exist universal constants
`c > 0` and `β > 0` such that for all `n ≥ 1` and `a ≥ 1`, a uniformly random bridge `B` of length
`2n` satisfies `ℙ_B[λ(B) ≤ 2a] ≥ c · exp(-β n / a)`. -/
theorem lemma17_repaired_lower_bound :
    ∃ (c β : ℝ), 0 < c ∧ 0 < β ∧
      ∀ (n a : ℕ), 1 ≤ n → 1 ≤ a →
        c * Real.exp (-β * (n : ℝ) / (a : ℝ)) ≤
          balancedProb (Fin (2 * n)) (fun f => longestExcursion f ≤ 2 * a) := by
  refine ⟨1 / 2, 1400, by norm_num, by norm_num, ?_⟩
  intro n a hn ha
  classical
  by_cases hna : n ≤ a
  · -- When `a ≥ n`, every bridge has `λ(B) ≤ 2n ≤ 2a`, so probability is `1`.
    have hprob1 : balancedProb (Fin (2 * n)) (fun f => longestExcursion f ≤ 2 * a) = 1 := by
      rw [balancedProb_eq_div]
      have hne : (balancedPartitions (Fin (2 * n))).Nonempty :=
        balancedPartitions_nonempty_of_even (by simp)
      have hpos : (0 : ℝ) < (balancedPartitions (Fin (2 * n))).card := by
        exact_mod_cast hne.card_pos
      have hfilt : (balancedPartitions (Fin (2 * n))).filter
          (fun f => longestExcursion f ≤ 2 * a) = balancedPartitions (Fin (2 * n)) := by
        rw [Finset.filter_eq_self]
        intro f _
        exact (longestExcursion_le_len f).trans (by omega)
      rw [hfilt, div_self hpos.ne']
    rw [hprob1]
    have hexp : Real.exp (-1400 * (n : ℝ) / (a : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    linarith
  · push Not at hna
    by_cases ha_small : a < 1000
    · -- For `1 ≤ a < 1000`, the single alternating bridge has `λ = 2 ≤ 2a`.
      let f₀ : Fin (2 * n) → Bool := fun i => decide (Even i.val)
      have hf₀_walk : ∀ k : Fin (2 * n + 1), walk f₀ k = if Even k.val then 0 else 1 := by
        intro k
        have aux : ∀ m : ℕ, ∀ hm : m < 2 * n + 1, walk f₀ ⟨m, hm⟩ = if Even m then 0 else 1 := by
          intro m; induction m with
          | zero => intro hm; exact walk_zero f₀
          | succ m ih =>
            intro hm
            let m' : Fin (2 * n) := ⟨m, by omega⟩
            have hsucc := walk_succ f₀ m'
            have h1 : m'.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
            have h2 : m'.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
            rw [h1, h2, ih (by omega)] at hsucc
            rw [hsucc]
            by_cases he : Even m
            · have he1 : ¬ Even (m + 1) := by obtain ⟨q, hq⟩ := he; rintro ⟨r, hr⟩; omega
              simp [f₀, m', he, he1]
            · have he1 : Even (m + 1) := by
                obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp he; exact ⟨q + 1, by omega⟩
              simp [f₀, m', he, he1]
        exact aux k.val k.isLt
      have hf₀_bal : f₀ ∈ balancedPartitions (Fin (2 * n)) := by
        rw [mem_balancedPartitions, ← isBridge_iff_isBalanced, isBridge_iff_walk_last, hf₀_walk]
        simp
      have hf₀_exc : longestExcursion f₀ ≤ 2 * a := by
        rw [longestExcursion_le_iff]
        intro i j hij hi hj hno
        by_contra hgt
        push Not at hgt
        have hgap : i.val + 2 < j.val := by omega
        have hi_even : Even i.val := by
          rw [hf₀_walk] at hi; split_ifs at hi with h
          · exact h
          · omega
        let mid : Fin (2 * n + 1) := ⟨i.val + 2, by have := j.isLt; omega⟩
        have hmid_zero : walk f₀ mid = 0 := by
          rw [hf₀_walk]
          have : Even (i.val + 2) := by obtain ⟨q, hq⟩ := hi_even; exact ⟨q + 1, by omega⟩
          simp [mid, this]
        exact hno mid (by change i.val < i.val + 2; omega) (by change i.val + 2 < j.val; omega)
          hmid_zero
      have hcard_ge : 1 ≤ ((balancedPartitions (Fin (2 * n))).filter
          (fun f => longestExcursion f ≤ 2 * a)).card :=
        Finset.card_pos.mpr ⟨f₀, Finset.mem_filter.mpr ⟨hf₀_bal, hf₀_exc⟩⟩
      have hden_le : ((balancedPartitions (Fin (2 * n))).card : ℝ) ≤ (4 : ℝ) ^ n := by
        rw [card_balancedPartitions_fin]
        have h1 : (2 * n).choose n ≤ 2 ^ (2 * n) := by
          have := Nat.choose_le_two_pow (2 * n) n; omega
        have h2 : (2 : ℕ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
        exact_mod_cast h1.trans_eq h2
      have hprob_ge : 1 / (4 : ℝ) ^ n ≤
          balancedProb (Fin (2 * n)) (fun f => longestExcursion f ≤ 2 * a) := by
        rw [balancedProb_eq_div]
        have hpos : (0 : ℝ) < (balancedPartitions (Fin (2 * n))).card := by
          rw [card_balancedPartitions_fin]; exact_mod_cast Nat.choose_pos (by omega)
        calc 1 / (4 : ℝ) ^ n
            ≤ 1 / ((balancedPartitions (Fin (2 * n))).card : ℝ) :=
              one_div_le_one_div_of_le hpos hden_le
          _ ≤ (((balancedPartitions (Fin (2 * n))).filter
                (fun f => longestExcursion f ≤ 2 * a)).card : ℝ) /
              ((balancedPartitions (Fin (2 * n))).card : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) hpos.le
      refine le_trans ?_ hprob_ge
      have hlog4 : Real.log 4 < 1.4 := by
        have h2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        linarith
      have ha_le : (a : ℝ) ≤ 1000 := by exact_mod_cast (le_of_lt ha_small)
      have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
      have hdiv : Real.log 4 * (n : ℝ) ≤ 1400 * (n : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
        have ha_posR : (0 : ℝ) < (a : ℝ) := by positivity
        have h1 : Real.log 4 * (a : ℝ) ≤ 1400 := by nlinarith
        calc Real.log 4 * (n : ℝ) * (a : ℝ) = (Real.log 4 * (a : ℝ)) * (n : ℝ) := by ring
          _ ≤ 1400 * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hn_posR.le
      have hneg_le : -1400 * (n : ℝ) / (a : ℝ) ≤ -(Real.log 4 * (n : ℝ)) := by
        have : -1400 * (n : ℝ) / (a : ℝ) = -(1400 * (n : ℝ) / (a : ℝ)) := by ring
        linarith
      calc (1 / 2 : ℝ) * Real.exp (-1400 * (n : ℝ) / (a : ℝ))
          ≤ Real.exp (-1400 * (n : ℝ) / (a : ℝ)) := by linarith [Real.exp_pos (-1400 * (n : ℝ) / a)]
        _ ≤ Real.exp (-(Real.log 4 * (n : ℝ))) := Real.exp_le_exp.mpr hneg_le
        _ = (Real.exp (Real.log 4 * (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = 1 / (4 : ℝ) ^ n := by
            rw [one_div, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    · -- Main regime: `1000 ≤ a < n`. Use alternating-sign cutpoints spaced by `2b`.
      push Not at ha_small
      set b := a / 3
      have hb_ge : 333 ≤ b := by omega
      have h3b_le : 3 * b ≤ a := by omega
      set K := n / b
      have hK_ge : 3 ≤ K := by
        have : 3 * b ≤ n := by omega
        exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
      -- Cutpoints `t j`: `0, 2b, 4b, ..., 2(K-1)b, 2n`.
      let t : Fin (K + 1) → ℕ := fun j => if j.val < K then 2 * j.val * b else 2 * n
      have ht0 : t 0 = 0 := by simp [t]; omega
      have htK : t (Fin.last K) = 2 * n := by simp [t]
      have ht_mono : ∀ j : Fin K, t j.castSucc ≤ t j.succ := by
        intro j
        simp only [t, Fin.val_castSucc, Fin.val_succ, j.isLt, ↓reduceIte]
        split_ifs with hlt
        · nlinarith
        · have : K * b ≤ n := Nat.div_mul_le_self n b
          have : j.val + 1 = K := by omega
          nlinarith
      -- Block half-lengths `L j`.
      let L : Fin K → ℕ := fun j => if j.val + 1 < K then b else n - (K - 1) * b
      have hL_eq : ∀ j : Fin K, t j.succ - t j.castSucc = 2 * L j := by
        intro j
        simp only [t, L, Fin.val_castSucc, Fin.val_succ, j.isLt, ↓reduceIte]
        split_ifs with hlt
        · have : 2 * (j.val + 1) * b = 2 * j.val * b + 2 * b := by ring
          omega
        · have hj : j.val = K - 1 := by omega
          rw [hj]
          have hKb : (K - 1) * b ≤ n := (Nat.mul_le_mul_right b (Nat.sub_le K 1)).trans
            (Nat.div_mul_le_self n b)
          have hmul : 2 * (K - 1) * b = 2 * ((K - 1) * b) := by ring
          omega
      have hL_lo : ∀ j : Fin K, b ≤ L j := by
        intro j
        simp only [L]
        split_ifs with hlt
        · exact le_rfl
        · have : K * b ≤ n := Nat.div_mul_le_self n b
          have : K * b = (K - 1) * b + b := by
            have := Nat.sub_add_cancel (by omega : 1 ≤ K)
            calc K * b = (K - 1 + 1) * b := by rw [this]
              _ = (K - 1) * b + b := by ring
          omega
      have hL_hi : ∀ j : Fin K, L j < 2 * b := by
        intro j
        simp only [L]
        split_ifs with hlt
        · omega
        · have : n < (K + 1) * b := by
            have := Nat.lt_mul_div_succ n (show 0 < b by omega)
            rw [mul_comm] at this; exact this
          have : (K + 1) * b = (K - 1) * b + 2 * b := by
            have hK1 : K + 1 = (K - 1) + 2 := by omega
            calc (K + 1) * b = ((K - 1) + 2) * b := by rw [hK1]
              _ = (K - 1) * b + 2 * b := by ring
          omega
      have hL_sum : ∑ j : Fin K, L j = n := by
        have h2 : ∑ j : Fin K, (t j.succ - t j.castSucc) = 2 * n := by
          have haux : ∀ m : ℕ, ∀ hm : m ≤ K,
              ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < m),
                (t j.succ - t j.castSucc) = t ⟨m, by omega⟩ := by
            intro m; induction m with
            | zero =>
              intro hm
              have hemp : Finset.univ.filter (fun j : Fin K => j.val < 0) = ∅ := by ext; simp
              rw [hemp, Finset.sum_empty]
              exact ht0.symm
            | succ m ih =>
              intro hm
              let jm : Fin K := ⟨m, by omega⟩
              have hsplit : Finset.univ.filter (fun j : Fin K => j.val < m + 1) =
                  insert jm (Finset.univ.filter (fun j : Fin K => j.val < m)) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, jm]
                omega
              have hnot : jm ∉ Finset.univ.filter (fun j : Fin K => j.val < m) := by simp [jm]
              rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
              have hle := ht_mono jm
              have h1 : jm.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
              have h2 : jm.succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
              rw [h1, h2] at hle ⊢
              omega
          have hall := haux K le_rfl
          have huniv : Finset.univ.filter (fun j : Fin K => j.val < K) = Finset.univ := by
            ext j; simp
          rw [huniv] at hall
          exact hall.trans htK
        have h2' : ∑ j : Fin K, 2 * L j = 2 * n := by
          rw [← h2]; exact Finset.sum_congr rfl fun j _ => (hL_eq j).symm
        rw [← Finset.mul_sum] at h2'
        omega
      -- Height parameter `M = Nat.sqrt b`.
      set M := Nat.sqrt b
      have hM_ge : 18 ≤ M := by
        have : 18 * 18 ≤ b := by omega
        exact Nat.le_sqrt.mpr this
      have hM_sq : M * M ≤ b := Nat.sqrt_le b
      have hM_gt : b < (M + 1) * (M + 1) := Nat.lt_succ_sqrt b
      have h6M_le : 6 * M ≤ b := by nlinarith
      -- Allowed target height profiles: `u : Fin (K - 1) → Fin M` maps to interior cutpoint
      -- heights.
      let height (u : Fin (K - 1) → Fin M) (j : Fin (K + 1)) : ℤ :=
        if hj0 : j.val = 0 then 0
        else if hjK : j.val = K then 0
        else
          let val : ℤ := 2 * ((u ⟨j.val - 1, by omega⟩).val + 1 : ℤ)
          if Odd j.val then val else -val
      have hheight_zero : ∀ u, height u 0 = 0 := fun u => by simp [height]
      have hheight_last : ∀ u, height u (Fin.last K) = 0 := fun u => by
        simp [height, show K ≠ 0 by omega]
      -- Every walk matching `height u` is a bridge with `longestExcursion ≤ 2 * a`.
      let fiber (u : Fin (K - 1) → Fin M) : Finset (Fin (2 * n) → Bool) :=
        Finset.univ.filter fun f =>
          ∀ j : Fin (K + 1), walk f ⟨t j, by
            have hle : t j ≤ 2 * n := by
              simp only [t]; split_ifs with hlt
              · have : K * b ≤ n := Nat.div_mul_le_self n b
                nlinarith
              · exact le_rfl
            omega⟩ = height u j
      have hfiber_disj : Pairwise fun u₁ u₂ => Disjoint (fiber u₁) (fiber u₂) := by
        intro u₁ u₂ hne
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        apply hne
        funext i
        let j : Fin (K + 1) := ⟨i.val + 1, by omega⟩
        have h1 := (Finset.mem_filter.mp hf₁).2 j
        have h2 := (Finset.mem_filter.mp hf₂).2 j
        have heq : height u₁ j = height u₂ j := h1.symm.trans h2
        have hj0 : j.val ≠ 0 := by simp [j]
        have hjK : j.val ≠ K := by simp [j]; omega
        simp only [height, hj0, hjK, ↓reduceDIte] at heq
        have hi_eq : (⟨j.val - 1, by omega⟩ : Fin (K - 1)) = i := Fin.ext (by simp [j])
        rw [hi_eq] at heq
        split_ifs at heq <;> exact Fin.ext (by omega)
      have hfiber_sub : ∀ u, fiber u ⊆ (balancedPartitions (Fin (2 * n))).filter
          (fun f => longestExcursion f ≤ 2 * a) := by
        intro u f hf
        have hmatch := (Finset.mem_filter.mp hf).2
        have ht_le : ∀ j : Fin (K + 1), t j < 2 * n + 1 := by
          intro j
          have hle : t j ≤ 2 * n := by
            simp only [t]; split_ifs with hlt
            · have : K * b ≤ n := Nat.div_mul_le_self n b
              nlinarith
            · exact le_rfl
          omega
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mem_balancedPartitions, ← isBridge_iff_isBalanced, isBridge_iff_walk_last]
          have hlast := hmatch (Fin.last K)
          have heq : (⟨t (Fin.last K), ht_le (Fin.last K)⟩ : Fin (2 * n + 1)) =
              Fin.last (2 * n) := Fin.ext htK
          rw [heq, hheight_last] at hlast
          exact hlast
        · rw [longestExcursion_le_iff]
          intro p q hpq hp hq hno
          -- Find a zero in each interior interval `(t j, t (j + 1))` for `1 ≤ j ≤ K - 2`.
          have hzero_in : ∀ j : Fin K, 1 ≤ j.val → j.val + 1 < K →
              ∃ z : Fin (2 * n + 1), t j.castSucc < z.val ∧ z.val < t j.succ ∧ walk f z = 0 := by
            intro j hj1 hj2
            let a_pt : Fin (2 * n + 1) := ⟨t j.castSucc, ht_le j.castSucc⟩
            let b_pt : Fin (2 * n + 1) := ⟨t j.succ, ht_le j.succ⟩
            have hab : a_pt < b_pt := by
              change t j.castSucc < t j.succ
              have hlen := hL_eq j
              have hge := hL_lo j
              omega
            have hsign : walk f a_pt * walk f b_pt < 0 := by
              have ha' := hmatch j.castSucc
              have hb' := hmatch j.succ
              change walk f a_pt = height u j.castSucc at ha'
              change walk f b_pt = height u j.succ at hb'
              rw [ha', hb']
              have h10 : j.val ≠ 0 := by omega
              have h1K : j.val ≠ K := by omega
              have h20 : j.val + 1 ≠ 0 := by omega
              have h2K : j.val + 1 ≠ K := by omega
              simp only [height, Fin.val_castSucc, Fin.val_succ, h10, h1K, h20, h2K, ↓reduceDIte]
              have hpos1 : (0 : ℤ) < 2 * ((u ⟨j.val - 1, by omega⟩).val + 1 : ℤ) := by positivity
              have hpos2 : (0 : ℤ) < 2 * ((u ⟨j.val + 1 - 1, by omega⟩).val + 1 : ℤ) := by
                positivity
              by_cases ho : Odd j.val
              · have ho' : ¬ Odd (j.val + 1) := by obtain ⟨r, hr⟩ := ho; rintro ⟨s, hs⟩; omega
                simp only [ho, ho', ↓reduceIte]
                nlinarith
              · have ho' : Odd (j.val + 1) := by
                  obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp ho; exact ⟨r, by omega⟩
                simp only [ho, ho', ↓reduceIte]
                nlinarith
            obtain ⟨z, hz1, hz2, hzz⟩ := walk_exists_zero_of_sign_change f hab hsign
            exact ⟨z, hz1, hz2, hzz⟩
          -- Therefore `q.val - p.val ≤ 6 * b ≤ 2 * a`.
          by_contra hgt
          push Not at hgt
          have hgap : 6 * b < q.val - p.val := by omega
          -- Check if there is some `1 ≤ j ≤ K - 2` with `p.val ≤ t j` and `t (j + 1) ≤ q.val`.
          have hexj : ∃ j : Fin K, 1 ≤ j.val ∧ j.val + 1 < K ∧
              p.val ≤ t j.castSucc ∧ t j.succ ≤ q.val := by
            set q0 : ℕ := p.val / (2 * b)
            have hq0_le : q0 * (2 * b) ≤ p.val := Nat.div_mul_le_self p.val (2 * b)
            have hq0_lt : p.val < (q0 + 1) * (2 * b) := by
              have h1 : p.val < 2 * b * (q0 + 1) :=
                Nat.lt_mul_div_succ p.val (show 0 < 2 * b by omega)
              have h2 : 2 * b * (q0 + 1) = (q0 + 1) * (2 * b) := mul_comm _ _
              omega
            have hp_le_tj0 : p.val ≤ 2 * (q0 + 1) * b := by
              have : (q0 + 1) * (2 * b) = 2 * (q0 + 1) * b := by ring
              omega
            have h2b_j0 : 2 * (q0 + 1) * b ≤ p.val + 2 * b := by
              have : 2 * (q0 + 1) * b = q0 * (2 * b) + 2 * b := by ring
              omega
            have hnext_le_q : 2 * (q0 + 2) * b ≤ q.val := by
              have : 2 * (q0 + 2) * b = 2 * (q0 + 1) * b + 2 * b := by ring
              omega
            have hj0_lt : (q0 + 1) + 1 < K := by
              by_contra hge
              push Not at hge
              have hq0_ge : K - 2 ≤ q0 := by omega
              have hp_ge : 2 * (K - 2) * b ≤ p.val := by
                have h1 : (K - 2) * (2 * b) ≤ q0 * (2 * b) := Nat.mul_le_mul_right _ hq0_ge
                have h2 : (K - 2) * (2 * b) = 2 * (K - 2) * b := by ring
                omega
              have hq_le : q.val ≤ 2 * n := by have := q.isLt; omega
              have h2n_lt : 2 * n < 2 * (K + 1) * b := by
                have h1 : n < (K + 1) * b := by
                  have := Nat.lt_mul_div_succ n (show 0 < b by omega)
                  rw [mul_comm] at this; exact this
                have h2 : 2 * (K + 1) * b = 2 * ((K + 1) * b) := by ring
                omega
              have hsplitK : 2 * (K + 1) * b = 2 * (K - 2) * b + 6 * b := by
                have h1 : K + 1 = (K - 2) + 3 := by omega
                calc 2 * (K + 1) * b = 2 * ((K - 2) + 3) * b := by rw [h1]
                  _ = 2 * (K - 2) * b + 6 * b := by ring
              omega
            refine ⟨⟨q0 + 1, by omega⟩, by simp, by simp; omega, ?_, ?_⟩
            · simp only [t, Fin.val_castSucc]; split_ifs <;> omega
            · simp only [t, Fin.val_succ]; split_ifs; omega
          obtain ⟨j, hj1, hj2, hle1, hle2⟩ := hexj
          obtain ⟨z, hz1, hz2, hzz⟩ := hzero_in j hj1 hj2
          exact hno z (by change p.val < z.val; omega) (by change z.val < q.val; omega) hzz
      -- Lower bound the size of each fiber `fiber u`.
      let lastK : Fin K := ⟨K - 1, by omega⟩
      have hfiber_card_ge : ∀ u : Fin (K - 1) → Fin M,
          Real.exp (-8 * (K : ℝ)) * (4 : ℝ) ^ n /
              ((2 : ℝ) ^ K * (Real.sqrt (b : ℝ)) ^ (K - 1) * Real.sqrt (L lastK : ℝ)) ≤
            ((fiber u).card : ℝ) := by
        intro u
        have hfact := card_walks_with_cutpoints t ht0 htK ht_mono (height u) (hheight_zero u)
        have hfiber_eq : (fiber u).card =
            ∏ j : Fin K,
              (Finset.univ.filter fun g : Fin (t j.succ - t j.castSucc) → Bool =>
                partSum g Finset.univ = height u j.succ - height u j.castSucc).card := by
          exact hfact
        rw [hfiber_eq, Nat.cast_prod]
        have hblock : ∀ j : Fin K,
            Real.exp (-8) * (4 : ℝ) ^ (L j) / (2 * Real.sqrt (L j : ℝ)) ≤
              ((Finset.univ.filter fun g : Fin (t j.succ - t j.castSucc) → Bool =>
                partSum g Finset.univ = height u j.succ - height u j.castSucc).card : ℝ) := by
          intro j
          -- Show `height u j.succ - height u j.castSucc = 2 * s` with `s.natAbs ≤ 2 * M`.
          have hbound_h : ∀ i : Fin (K + 1), Even (height u i) ∧ (height u i).natAbs ≤ 2 * M := by
            intro i
            simp only [height]
            split_ifs with h1 h2 h3
            · exact ⟨⟨0, rfl⟩, by simp⟩
            · exact ⟨⟨0, rfl⟩, by simp⟩
            · have hu := (u ⟨i.val - 1, by omega⟩).isLt
              exact ⟨⟨(u ⟨i.val - 1, by omega⟩).val + 1, by ring⟩, by omega⟩
            · have hu := (u ⟨i.val - 1, by omega⟩).isLt
              exact ⟨⟨-((u ⟨i.val - 1, by omega⟩).val + 1 : ℤ), by ring⟩, by omega⟩
          obtain ⟨⟨r₁, hr₁⟩, habs₁⟩ := hbound_h j.succ
          obtain ⟨⟨r₂, hr₂⟩, habs₂⟩ := hbound_h j.castSucc
          set s : ℤ := r₁ - r₂
          have hdiff : height u j.succ - height u j.castSucc = 2 * s := by omega
          have hs_abs : s.natAbs ≤ 2 * M := by omega
          have hLj_ge : 1 ≤ L j := by have := hL_lo j; omega
          have h3s : 3 * s.natAbs ≤ L j := by have := hL_lo j; omega
          have hcard_eq : (Finset.univ.filter fun g : Fin (t j.succ - t j.castSucc) → Bool =>
                partSum g Finset.univ = height u j.succ - height u j.castSucc).card =
              (2 * L j).choose (L j + s).toNat := by
            rw [hdiff]
            have hEq := hL_eq j
            let e : Fin (t j.succ - t j.castSucc) ≃ Fin (2 * L j) := finCongr hEq
            have hbij : (Finset.univ.filter fun g : Fin (t j.succ - t j.castSucc) → Bool =>
                  partSum g Finset.univ = 2 * s).card =
                (Finset.univ.filter fun g : Fin (2 * L j) → Bool =>
                  partSum g Finset.univ = 2 * s).card := by
              refine Finset.card_bij (fun g _ => g ∘ e.symm) (fun g hg => ?_)
                (fun g₁ _ g₂ _ h => by funext x; simpa using congrFun h (e x))
                (fun g hg => ⟨g ∘ e, ?_, by funext x; simp⟩)
              · rw [Finset.mem_filter] at hg ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [← hg.2, partSum_eq_sum, partSum_eq_sum]
                exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
              · rw [Finset.mem_filter] at hg ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [← hg.2, partSum_eq_sum, partSum_eq_sum]
                exact Fintype.sum_equiv e _ _ fun _ => rfl
            rw [hbij, card_partSum_eq (L j) s (by omega)]
          rw [hcard_eq]
          have hnear := choose_shift_ge_exp_mul_central hLj_ge h3s
          have hexp_ge : Real.exp (-8) ≤ Real.exp (-2 * (s : ℝ) ^ 2 / (L j : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsR : (s : ℝ) ^ 2 ≤ 4 * (b : ℝ) := by
              have h1 : s.natAbs ^ 2 ≤ 4 * b := calc
                s.natAbs ^ 2 ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left hs_abs 2
                _ = 4 * (M * M) := by ring
                _ ≤ 4 * b := Nat.mul_le_mul_left 4 hM_sq
              have h2 : ((s.natAbs : ℕ) : ℝ) ^ 2 = (s : ℝ) ^ 2 := by
                rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
              rw [← h2]; exact_mod_cast h1
            have hLjR : (b : ℝ) ≤ (L j : ℝ) := by exact_mod_cast hL_lo j
            have hLjpos : (0 : ℝ) < (L j : ℝ) := by positivity
            rw [le_div_iff₀ hLjpos]
            linarith
          have hcentral : (4 : ℝ) ^ (L j) / (2 * Real.sqrt (L j : ℝ)) ≤
            ((2 * L j).choose (L j) : ℝ) := by
            have hcb := four_mul_centralBinom_sq_ge hLj_ge
            have hcbR : (16 : ℝ) ^ (L j) ≤ 4 * (L j : ℝ) * ((2 * L j).choose (L j) : ℝ) ^ 2 := by
              exact_mod_cast hcb
            have hsq : ((4 : ℝ) ^ (L j)) ^ 2 ≤
                (2 * Real.sqrt (L j : ℝ) * ((2 * L j).choose (L j) : ℝ)) ^ 2 := by
              have h16 : ((4 : ℝ) ^ (L j)) ^ 2 = (16 : ℝ) ^ (L j) := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              have h2s : (2 * Real.sqrt (L j : ℝ) * ((2 * L j).choose (L j) : ℝ)) ^ 2 =
                  4 * (L j : ℝ) * ((2 * L j).choose (L j) : ℝ) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
              rw [h16, h2s]; exact hcbR
            have hle_mul : (4 : ℝ) ^ (L j) ≤
                2 * Real.sqrt (L j : ℝ) * ((2 * L j).choose (L j) : ℝ) := by
              have h := (sq_le_sq).mp hsq
              rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h
            exact (div_le_iff₀ (by positivity)).mpr (by linarith)
          calc Real.exp (-8) * (4 : ℝ) ^ (L j) / (2 * Real.sqrt (L j : ℝ))
              = Real.exp (-8) * ((4 : ℝ) ^ (L j) / (2 * Real.sqrt (L j : ℝ))) := by ring
            _ ≤ Real.exp (-2 * (s : ℝ) ^ 2 / (L j : ℝ)) * ((2 * L j).choose (L j) : ℝ) :=
                mul_le_mul hexp_ge hcentral (by positivity) (Real.exp_pos _).le
            _ ≤ ((2 * L j).choose (L j + s).toNat : ℝ) := hnear
        have hprod : ∏ j : Fin K, (Real.exp (-8) * (4 : ℝ) ^ (L j) / (2 * Real.sqrt (L j : ℝ))) ≤
            ∏ j : Fin K, ((Finset.univ.filter fun g : Fin (t j.succ - t j.castSucc) → Bool =>
              partSum g Finset.univ = height u j.succ - height u j.castSucc).card : ℝ) := by
          gcongr with j _
          exact hblock j
        refine le_trans ?_ hprod
        -- Simplify the product of LHS terms.
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_nat_mul, Finset.prod_pow_eq_pow_sum, hL_sum,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hsqrt_prod : ∏ j : Fin K, Real.sqrt (L j : ℝ) =
            (Real.sqrt (b : ℝ)) ^ (K - 1) * Real.sqrt (L lastK : ℝ) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin K => Real.sqrt (L j : ℝ))
            (Finset.mem_univ lastK), mul_comm]
          congr 1
          have hconst : ∀ j ∈ Finset.univ.erase lastK, Real.sqrt (L j : ℝ) =
              Real.sqrt (b : ℝ) := by
            intro j hj
            have hne : j ≠ lastK := (Finset.mem_erase.mp hj).1
            have hlt : j.val + 1 < K := by
              have := j.isLt
              have : j.val ≠ K - 1 := fun h => hne (Fin.ext h)
              omega
            simp [L, hlt]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [hsqrt_prod]
        have hneg : (K : ℝ) * (-8 : ℝ) = -8 * (K : ℝ) := by ring
        rw [hneg, mul_assoc]
      -- Sum over all `M ^ (K - 1)` height profiles `u`.
      have htotal_ge : (M : ℝ) ^ (K - 1) *
            (Real.exp (-8 * (K : ℝ)) * (4 : ℝ) ^ n /
              ((2 : ℝ) ^ K * (Real.sqrt (b : ℝ)) ^ (K - 1) *
                Real.sqrt (L lastK : ℝ))) ≤
          (((balancedPartitions (Fin (2 * n))).filter
            (fun f => longestExcursion f ≤ 2 * a)).card : ℝ) := by
        have hsub_u : Finset.univ.biUnion fiber ⊆
            (balancedPartitions (Fin (2 * n))).filter (fun f => longestExcursion f ≤ 2 * a) :=
          Finset.biUnion_subset.mpr fun u _ => hfiber_sub u
        have hcard_bi : (Finset.univ.biUnion fiber).card = ∑ u, (fiber u).card :=
          Finset.card_biUnion fun u₁ _ u₂ _ hne => hfiber_disj hne
        have hcard_u : Fintype.card (Fin (K - 1) → Fin M) = M ^ (K - 1) := by simp
        calc (M : ℝ) ^ (K - 1) *
              (Real.exp (-8 * (K : ℝ)) * (4 : ℝ) ^ n /
                ((2 : ℝ) ^ K * (Real.sqrt (b : ℝ)) ^ (K - 1) *
                  Real.sqrt (L lastK : ℝ)))
            = ∑ _u : Fin (K - 1) → Fin M,
                (Real.exp (-8 * (K : ℝ)) * (4 : ℝ) ^ n /
                  ((2 : ℝ) ^ K * (Real.sqrt (b : ℝ)) ^ (K - 1) *
                    Real.sqrt (L lastK : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, hcard_u, nsmul_eq_mul, Nat.cast_pow]
          _ ≤ ∑ u : Fin (K - 1) → Fin M, ((fiber u).card : ℝ) :=
              Finset.sum_le_sum fun u _ => hfiber_card_ge u
          _ = ((Finset.univ.biUnion fiber).card : ℝ) := by rw [hcard_bi, Nat.cast_sum]
          _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub_u
      -- Upper bound `C(2n, n) ≤ 4^n / √(2n + 1)` via `Cslib.choose_half_sq_mul_le`.
      have hden_ub : ((balancedPartitions (Fin (2 * n))).card : ℝ) ≤
          (4 : ℝ) ^ n / Real.sqrt ((2 * n + 1 : ℕ) : ℝ) := by
        rw [card_balancedPartitions_fin]
        have hcb := Cslib.choose_half_sq_mul_le (2 * n)
        rw [Nat.mul_div_right _ zero_lt_two] at hcb
        have hcbR : ((2 * n).choose n : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * n) := by
          exact_mod_cast hcb
        have hsq : (((2 * n).choose n : ℝ) * Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) ^ 2 ≤
            ((4 : ℝ) ^ n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2]
          exact hcbR
        have hle : ((2 * n).choose n : ℝ) * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
          have h := (sq_le_sq).mp hsq
          rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h
        exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr hle
      -- Combine numerator and denominator bounds!
      rw [balancedProb_eq_div]
      have hden_pos : (0 : ℝ) < (balancedPartitions (Fin (2 * n))).card := by
        rw [card_balancedPartitions_fin]; exact_mod_cast Nat.choose_pos (by omega)
      have hM_ratio : (1 / 2 : ℝ) ≤ (M : ℝ) / Real.sqrt (b : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have h1 : (b : ℝ) ≤ (2 * (M : ℝ)) ^ 2 := by
          have : b < (M + 1) * (M + 1) := hM_gt
          have : b ≤ 4 * M * M := by nlinarith
          have : (b : ℝ) ≤ 4 * (M : ℝ) * (M : ℝ) := by exact_mod_cast this
          nlinarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity)] at h2
        linarith
      have hLlast_le : L lastK ≤ 2 * n + 1 := by
        have h1 : L lastK < 2 * b := hL_hi _
        omega
      exact lemma17_final_calc ha hb_ge hK_ge (Nat.div_mul_le_self n b) (by omega)
        (hL_lo lastK) hLlast_le hM_ratio htotal_ge hden_ub hden_pos

/-- **Repaired Lemma 17 (real-parameter version)**: matches the `a : ℝ` quantifier of
`lemma17_literal_false`, yielding `ℙ_B[λ(B) ≤ 2a] ≥ c · exp(-β n / a)` for all `n ≥ 1` and
`a : ℝ` with `1 ≤ a` (and in particular all `a ≥ n^{2/3}`). -/
theorem lemma17_repaired_lower_bound_real :
    ∃ (c β : ℝ), 0 < c ∧ 0 < β ∧
      ∀ (n : ℕ) (a : ℝ), 1 ≤ n → 1 ≤ a →
        c * Real.exp (-β * (n : ℝ) / a) ≤
          balancedProb (Fin (2 * n)) (fun f => (longestExcursion f : ℝ) ≤ 2 * a) := by
  obtain ⟨c, β, hc, hβ, hmain⟩ := lemma17_repaired_lower_bound
  refine ⟨c, 2 * β, hc, by positivity, fun n a hn ha => ?_⟩
  let m : ℕ := Nat.floor a
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast ha)
  have hm_le : (m : ℝ) ≤ a := Nat.floor_le (by positivity)
  have ha_lt : a < 2 * (m : ℝ) := by
    have h1 : a < (m : ℝ) + 1 := Nat.lt_floor_add_one a
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hexp : Real.exp (-(2 * β) * (n : ℝ) / a) ≤ Real.exp (-β * (n : ℝ) / (m : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdiv : (n : ℝ) / (m : ℝ) ≤ 2 * ((n : ℝ) / a) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, show 2 * ((n : ℝ) * a⁻¹) = (n : ℝ) * (2 * a⁻¹) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      rw [inv_le_iff_one_le_mul₀ hm_pos]
      rw [show 2 * a⁻¹ * (m : ℝ) = (2 * (m : ℝ)) / a by ring, le_div_iff₀ (by positivity)]
      linarith
    have h1 : -(2 * β) * (n : ℝ) / a = -β * (2 * ((n : ℝ) / a)) := by ring
    have h2 : -β * (n : ℝ) / (m : ℝ) = -β * ((n : ℝ) / (m : ℝ)) := by ring
    rw [h1, h2]
    nlinarith
  have hmono : balancedProb (Fin (2 * n)) (fun f => longestExcursion f ≤ 2 * m) ≤
      balancedProb (Fin (2 * n)) (fun f => (longestExcursion f : ℝ) ≤ 2 * a) := by
    refine balancedProb_mono fun f _ hf => ?_
    have hfR : (longestExcursion f : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hf
    linarith
  exact (mul_le_mul_of_nonneg_left hexp hc.le).trans ((hmain n m hn hm1).trans hmono)

/-- **Interior refutation of Lemma 17's literal equality**: even when restricted to sufficiently
large `n ≥ N₀` and interior parameters `n^{2/3} ≤ a ≤ n / 2`, the right-hand side
`O((n + 1)^{-1/2}) → 0` whereas `ℙ_B[λ(B) ≤ n] ≥ c · exp(-2β') > 0` by
`lemma17_repaired_lower_bound`. -/
theorem lemma17_literal_interior_false :
    ¬ ∃ (C₁ C₂ β : ℝ) (N₀ : ℕ), 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < β ∧
      ∀ (n a : ℕ), N₀ ≤ n → 1 ≤ n → (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (a : ℝ) → a ≤ n / 2 →
        ∃ C : ℝ, C₁ ≤ C ∧ C ≤ C₂ ∧
          balancedProb (Fin (2 * n)) (fun f => longestExcursion f ≤ 2 * a) =
            C * min (((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ((a : ℝ) ^ (-(1 : ℝ) / 2)) *
              Real.exp (-β * (n : ℝ) / (a : ℝ)) := by
  rintro ⟨C₁, C₂, β, N₀, hC₁, hC₁₂, hβ, h⟩
  obtain ⟨c, β', hc, hβ', hrep⟩ := lemma17_repaired_lower_bound
  let target : ℝ := (C₂ / (c * Real.exp (-2 * β'))) ^ 2 + 1
  let m : ℕ := Nat.ceil (max (max (N₀ : ℝ) 8) target) + 1
  have hm8 : 8 ≤ m := by
    have h1 : (8 : ℝ) ≤ max (max (N₀ : ℝ) 8) target :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : (8 : ℝ) < (m : ℝ) := by
      have hceil : max (max (N₀ : ℝ) 8) target ≤ (Nat.ceil (max (max (N₀ : ℝ) 8) target) : ℝ) :=
        Nat.le_ceil _
      have hm_eq : (m : ℝ) = (Nat.ceil (max (max (N₀ : ℝ) 8) target) : ℝ) + 1 := by
        simp [m]
      linarith
    exact_mod_cast le_of_lt h2
  have hmN₀ : N₀ ≤ 2 * m := by
    have h1 : (N₀ : ℝ) ≤ max (max (N₀ : ℝ) 8) target :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : (N₀ : ℝ) < (m : ℝ) := by
      have hceil : max (max (N₀ : ℝ) 8) target ≤ (Nat.ceil (max (max (N₀ : ℝ) 8) target) : ℝ) :=
        Nat.le_ceil _
      have hm_eq : (m : ℝ) = (Nat.ceil (max (max (N₀ : ℝ) 8) target) : ℝ) + 1 := by
        simp [m]
      linarith
    have : N₀ ≤ m := by exact_mod_cast le_of_lt h2
    omega
  have ha_ge : ((2 * m : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ (m : ℝ) := by
    have hm_pos : (0 : ℝ) ≤ m := by positivity
    rw [← Real.rpow_le_rpow_iff (by positivity) hm_pos (show (0 : ℝ) < 3 by norm_num)]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
    have hm8r : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    nlinarith
  obtain ⟨C, _, hCC₂, heq⟩ := h (2 * m) m hmN₀ (by omega) ha_ge (by omega)
  have hlb := hrep (2 * m) m (by omega) (by omega)
  have hlb' : c * Real.exp (-2 * β') ≤
      balancedProb (Fin (2 * (2 * m))) (fun f => longestExcursion f ≤ 2 * m) := by
    have harg : -β' * ((2 * m : ℕ) : ℝ) / (m : ℝ) = -2 * β' := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    rw [harg] at hlb
    exact hlb
  have hrub : C * min ((((2 * m : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ((m : ℝ) ^ (-(1 : ℝ) / 2)) *
      Real.exp (-β * ((2 * m : ℕ) : ℝ) / (m : ℝ)) ≤
      C₂ * ((((2 * m : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
    have hexp_le : Real.exp (-β * ((2 * m : ℕ) : ℝ) / (m : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : -β * ((2 * m : ℕ) : ℝ) / (m : ℝ) = -(β * ((2 * m : ℕ) : ℝ) / (m : ℝ)) := by ring
      rw [this]
      have hpos : 0 ≤ β * ((2 * m : ℕ) : ℝ) / (m : ℝ) := by positivity
      linarith
    have hmin_le : min ((((2 * m : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ((m : ℝ) ^ (-(1 : ℝ) / 2)) ≤
        (((2 * m : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2) := min_le_left _ _
    have hmin_nonneg :
        0 ≤ min ((((2 * m : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ((m : ℝ) ^ (-(1 : ℝ) / 2)) :=
      le_min (by positivity) (by positivity)
    have hC_pos : 0 ≤ C := by linarith
    calc C * min _ _ * Real.exp _
        ≤ C * min _ _ * 1 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC_pos hmin_nonneg)
      _ = C * min _ _ := mul_one _
      _ ≤ C₂ * (((2 * m : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul hCC₂ hmin_le hmin_nonneg (by linarith)
  have hlt : C₂ * ((((2 * m : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2)) < c * Real.exp (-2 * β') := by
    have hpos_rhs : 0 < c * Real.exp (-2 * β') := by positivity
    have hpow : ((((2 * m : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2)) =
        (Real.sqrt (((2 * m : ℕ) : ℝ) + 1))⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
    rw [hpow, ← div_eq_mul_inv, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have htarget : target < (m : ℝ) := by
      have h1 : target ≤ max (max (N₀ : ℝ) 8) target := le_max_right _ _
      have hceil : max (max (N₀ : ℝ) 8) target ≤ (Nat.ceil (max (max (N₀ : ℝ) 8) target) : ℝ) :=
        Nat.le_ceil _
      have hm_eq : (m : ℝ) = (Nat.ceil (max (max (N₀ : ℝ) 8) target) : ℝ) + 1 := by
        simp [m]
      linarith
    have hsq : (C₂ / (c * Real.exp (-2 * β'))) ^ 2 < ((2 * m : ℕ) : ℝ) + 1 := by
      dsimp only [target] at htarget
      push_cast
      linarith
    have hC₂_nn : 0 ≤ C₂ := by linarith
    have hnn : 0 ≤ C₂ / (c * Real.exp (-2 * β')) := div_nonneg hC₂_nn hpos_rhs.le
    have hsqrt : C₂ / (c * Real.exp (-2 * β')) < Real.sqrt (((2 * m : ℕ) : ℝ) + 1) := by
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    exact (div_lt_iff₀ hpos_rhs).mp hsqrt |>.trans_eq (mul_comm _ _)
  linarith

end Lemma17

end Papers.lipics_ccc_2026_22
