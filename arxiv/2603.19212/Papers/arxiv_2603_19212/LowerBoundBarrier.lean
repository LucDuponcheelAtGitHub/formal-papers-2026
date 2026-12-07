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

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2603_19212.LowerBoundBlockSums
import Papers.arxiv_2603_19212.LowerBoundBlocks
import Papers.arxiv_2603_19212.UpperSimplexBound

/-!
# Lower Bound Barrier Region Estimate (Lemma 3.6)

Formalization under standard Lean axioms of Lemma 3.6 of Jeremy
Schlitt, *Multiplication tables for integers with restricted prime factors* (`arXiv:2603.19212v2`).

## Main declarations

- `Papers.arxiv_2603_19212.exists_restricted_propinquity_ge_volume_lowerBarrierRegion`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Section 3, Lemma 3.6:
  `exists_restricted_propinquity_ge_volume_lowerBarrierRegion`

## Formalization Notes

None. (Uses the repaired prime blocks from `LowerBoundBlocks.lean` and the block sum lower bound
from `LowerBoundBlockSums.lean`.)
-/

public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Set Finset
open scoped ENNReal Pointwise

/-! ### Elementary Analytic and Summation Helpers -/

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h2 : (Real.exp (2 * t))⁻¹ ≤ (1 + 2 * t)⁻¹ := inv_anti₀ (by linarith) h1
  rw [show (-2 * t : ℝ) = -(2 * t) by ring, Real.exp_neg]
  refine h2.trans ?_
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  nlinarith

private lemma thresholdIdx_ge_of_exp_exp {N : ℕ} {y : ℝ}
    (hy : Real.exp (Real.exp ((N : ℝ) * Real.log 2)) < y) : N ≤ thresholdIdx y := by
  rw [thresholdIdx_def]
  apply Nat.le_floor
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.exp ((N : ℝ) * Real.log 2) < Real.log y := by
    rw [← Real.log_exp (Real.exp ((N : ℝ) * Real.log 2))]
    exact Real.log_lt_log (Real.exp_pos _) hy
  have hlog2_lt : (N : ℝ) * Real.log 2 < Real.log (Real.log y) := by
    rw [← Real.log_exp ((N : ℝ) * Real.log 2)]
    exact Real.log_lt_log (Real.exp_pos _) hlog1
  exact (le_div_iff₀ hlog2).mpr hlog2_lt.le

private lemma two_rpow_thresholdIdx_le_log {y : ℝ} (hy : Real.exp (Real.exp 1) < y) :
    (2 : ℝ) ^ (thresholdIdx y : ℝ) ≤ Real.log y := by
  have hlogy : Real.exp 1 < Real.log y := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hy
  have hlogy_pos : 0 < Real.log y := (Real.exp_pos 1).trans hlogy
  have hll_gt : 1 < Real.log (Real.log y) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hlogy
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfl : (thresholdIdx y : ℝ) ≤ Real.log (Real.log y) / Real.log 2 := by
    rw [thresholdIdx_def]
    exact Nat.floor_le (div_nonneg (by linarith) hlog2.le)
  have hmul : (thresholdIdx y : ℝ) * Real.log 2 ≤ Real.log (Real.log y) :=
    (le_div_iff₀ hlog2).mp hfl
  rw [Real.rpow_def_of_pos two_pos, mul_comm]
  exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log hlogy_pos)

private lemma sum_half_pow_succ_le_one (N : ℕ) :
    ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) ≤ 1 := by
  have h : ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) = 1 - (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma sum_sq_mul_half_pow_succ_le_six (N : ℕ) :
    ∑ r ∈ Finset.range N, (((r + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (r + 1) ≤ 6 := by
  have h : ∑ r ∈ Finset.range N, (((r + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (r + 1) =
      6 - ((N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [h]
  have : 0 ≤ ((N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) * (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma sq_le_two_pow_of_four_le {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma exists_M0_two_rpow_mul_le (R : ℝ) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (2 : ℝ) ^ (-(M : ℝ) + R) * ((M : ℝ) + 6) ≤ 1 / 8 := by
  let r₀ : ℕ := Nat.ceil R
  refine ⟨max 2 (2 * r₀ + 12), le_max_left _ _, fun M hM ↦ ?_⟩
  have hM_ge : 2 * r₀ + 12 ≤ M := le_trans (le_max_right _ _) hM
  set n : ℕ := M - (r₀ + 3)
  have hn4 : 4 ≤ n := by omega
  have hM_eq : M + 6 = n + (r₀ + 9) := by omega
  have hnat : M + 6 ≤ 2 ^ n := by
    have hsq : n ^ 2 ≤ 2 ^ n := sq_le_two_pow_of_four_le hn4
    have hlin : M + 6 ≤ n ^ 2 := by rw [hM_eq]; nlinarith
    exact hlin.trans hsq
  have h8 : 8 * (M + 6) ≤ 2 ^ (M - r₀) := by
    have hexp : M - r₀ = n + 3 := by omega
    calc 8 * (M + 6) ≤ 8 * 2 ^ n := Nat.mul_le_mul_left 8 hnat
      _ = 2 ^ n * 2 ^ 3 := by ring
      _ = 2 ^ (n + 3) := (pow_add 2 n 3).symm
      _ = 2 ^ (M - r₀) := by rw [hexp]
  have h8r : (8 : ℝ) * ((M : ℝ) + 6) ≤ (2 : ℝ) ^ (M - r₀) := by exact_mod_cast h8
  have hR_le : R ≤ (r₀ : ℝ) := Nat.le_ceil R
  have hr₀_le : r₀ ≤ M := by omega
  have hexp_le : -(M : ℝ) + R ≤ -((M - r₀ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr₀_le]
    linarith
  have hpow_le : (2 : ℝ) ^ (-(M : ℝ) + R) ≤ ((2 : ℝ) ^ (M - r₀))⁻¹ := by
    calc (2 : ℝ) ^ (-(M : ℝ) + R)
        ≤ (2 : ℝ) ^ (-((M - r₀ : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 : ℝ) ^ (M - r₀))⁻¹ := by
          rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - r₀) := by positivity
  calc (2 : ℝ) ^ (-(M : ℝ) + R) * ((M : ℝ) + 6)
      ≤ ((2 : ℝ) ^ (M - r₀))⁻¹ * ((M : ℝ) + 6) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ ≤ 1 / 8 := by
        rw [inv_mul_eq_div, div_le_iff₀ hpos]
        linarith

private lemma bernoulli_twenty_one_twentieths (n : ℕ) :
    1 + (n : ℝ) / 20 ≤ (21 / 20 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

private lemma sum_two_rpow_neg_seventh_le (N : ℕ) :
    ∑ m ∈ Finset.range N, (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7))) ≤ 4 * (20 : ℝ) ^ 7 := by
  classical
  let f : ℕ → ℕ := fun m ↦ ⌊(m : ℝ) ^ ((1 : ℝ) / 7)⌋₊
  let L : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 7)⌋₊ + 1
  have hmaps : ∀ m ∈ Finset.range N, f m ∈ Finset.range L := by
    intro m hm
    rw [Finset.mem_range] at hm ⊢
    have hle : (m : ℝ) ^ ((1 : ℝ) / 7) ≤ (N : ℝ) ^ ((1 : ℝ) / 7) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm.le) (by norm_num)
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ n ∈ Finset.range L,
      ∑ m ∈ (Finset.range N).filter (fun m ↦ f m = n),
          (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7))) ≤
        (20 : ℝ) ^ 7 * (3 / 4 : ℝ) ^ n := by
    intro n _
    have hsub : (Finset.range N).filter (fun m ↦ f m = n) ⊆ Finset.range ((n + 1) ^ 7) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      rw [Finset.mem_range]
      have hlt : (m : ℝ) ^ ((1 : ℝ) / 7) < (n : ℝ) + 1 := by
        rw [← hm.2]
        exact Nat.lt_floor_add_one _
      have h7 : ((m : ℝ) ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) < ((n : ℝ) + 1) ^ (7 : ℕ) :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
      have hm_eq : ((m : ℝ) ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) = (m : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rw [hm_eq] at h7
      have h7' : (m : ℝ) < (((n + 1) ^ 7 : ℕ) : ℝ) := by push_cast; exact h7
      exact_mod_cast h7'
    have hcard : (((Finset.range N).filter (fun m ↦ f m = n)).card : ℝ) ≤
        ((n : ℝ) + 1) ^ 7 := by
      have hc : ((Finset.range N).filter (fun m ↦ f m = n)).card ≤ (n + 1) ^ 7 :=
        (Finset.card_le_card hsub).trans (by simp)
      exact_mod_cast hc
    have hterm : ∀ m ∈ (Finset.range N).filter (fun m ↦ f m = n),
        (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7))) ≤ (1 / 2 : ℝ) ^ n := by
      intro m hm
      rw [Finset.mem_filter] at hm
      have hge : (n : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 7) := by
        rw [← hm.2]
        exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      calc (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7)))
          ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (1 / 2 : ℝ) ^ n := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    have hpoly : ((n : ℝ) + 1) ^ 7 ≤ (20 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n := by
      have h1 : (n : ℝ) + 1 ≤ 20 * (21 / 20 : ℝ) ^ n := by
        have hb := bernoulli_twenty_one_twentieths n
        linarith
      have h2 : ((n : ℝ) + 1) ^ 7 ≤ (20 * (21 / 20 : ℝ) ^ n) ^ 7 :=
        pow_le_pow_left₀ (by positivity) h1 7
      have h3 : ((21 / 20 : ℝ) ^ 7) ≤ 3 / 2 := by norm_num
      have h4 : ((21 / 20 : ℝ) ^ n) ^ 7 ≤ (3 / 2 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h3 n
      rw [mul_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    calc ∑ m ∈ (Finset.range N).filter (fun m ↦ f m = n),
            (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7)))
        ≤ ∑ _m ∈ (Finset.range N).filter (fun m ↦ f m = n), (1 / 2 : ℝ) ^ n :=
          Finset.sum_le_sum hterm
      _ = (((Finset.range N).filter (fun m ↦ f m = n)).card : ℝ) * (1 / 2 : ℝ) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) ^ 7 * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ((20 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = (20 : ℝ) ^ 7 * (3 / 4 : ℝ) ^ n := by
          rw [mul_assoc, ← mul_pow]
          norm_num
  calc ∑ n ∈ Finset.range L,
          ∑ m ∈ (Finset.range N).filter (fun m ↦ f m = n),
            (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7)))
      ≤ ∑ n ∈ Finset.range L, (20 : ℝ) ^ 7 * (3 / 4 : ℝ) ^ n := Finset.sum_le_sum hfiber
    _ = (20 : ℝ) ^ 7 * ∑ n ∈ Finset.range L, (3 / 4 : ℝ) ^ n := by rw [← Finset.mul_sum]
    _ = (20 : ℝ) ^ 7 * (((3 / 4 : ℝ) ^ L - 1) / (3 / 4 - 1)) := by
        rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    _ = 4 * (20 : ℝ) ^ 7 * (1 - (3 / 4 : ℝ) ^ L) := by ring
    _ ≤ 4 * (20 : ℝ) ^ 7 := by
        have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ L := by positivity
        nlinarith

private lemma pow_vTilde_ge_exp_neg_four_mul {M v k : ℕ} (h4M : 4 * M ≤ v) (hkv : k ≤ v) :
    Real.exp (-4 * (M : ℝ)) * (v : ℝ) ^ k ≤ ((v - 2 * M : ℕ) : ℝ) ^ k := by
  by_cases hv0 : v = 0
  · have hM0 : M = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hv0 hM0 hk0
    simp
  have hv_pos_r : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  set t : ℝ := 2 * (M : ℝ) / (v : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht12 : t ≤ 1 / 2 := by
    dsimp only [t]
    rw [div_le_iff₀ hv_pos_r]
    have : (4 * M : ℝ) ≤ (v : ℝ) := by exact_mod_cast h4M
    linarith
  have h1sub : Real.exp (-2 * t) ≤ ((v - 2 * M : ℕ) : ℝ) / (v : ℝ) := by
    have hcast : ((v - 2 * M : ℕ) : ℝ) = (v : ℝ) - 2 * (M : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    have hratio : ((v - 2 * M : ℕ) : ℝ) / (v : ℝ) = 1 - t := by
      rw [hcast]; dsimp only [t]; field_simp [hv_pos_r.ne']
    rw [hratio]
    exact exp_neg_two_mul_le_one_sub ht0 ht12
  have hpow : (Real.exp (-2 * t)) ^ k ≤ (((v - 2 * M : ℕ) : ℝ) / (v : ℝ)) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1sub k
  have hexp_ge : Real.exp (-4 * (M : ℝ)) ≤ (Real.exp (-2 * t)) ^ k := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hkt : (k : ℝ) * t ≤ 2 * (M : ℝ) := by
      dsimp only [t]
      rw [mul_div_assoc', div_le_iff₀ hv_pos_r]
      have hkv_r : (k : ℝ) ≤ (v : ℝ) := by exact_mod_cast hkv
      nlinarith
    linarith
  have hcomb := hexp_ge.trans hpow
  rw [div_pow, le_div_iff₀ (pow_pos hv_pos_r k)] at hcomb
  exact hcomb

/-! ### Measure-Preserving Block Partition and `R_box` Volume -/

private lemma measurePreserving_piCurry_volume {m : ℕ} (g : Fin m → ℕ) :
    MeasurePreserving
      (MeasurableEquiv.piCurry (fun (i : Fin m) (_ : Fin (g i)) ↦ ℝ)) volume volume := by
  let e := MeasurableEquiv.piCurry (fun (i : Fin m) (_ : Fin (g i)) ↦ ℝ)
  have hsymm : MeasurePreserving e.symm volume volume := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun t ht ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht)]
    have hpre : e.symm ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun i : Fin m ↦ Set.univ.pi (fun r : Fin (g i) ↦ t ⟨i, r⟩)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h i r ↦ h ⟨i, r⟩, fun h ⟨i, r⟩ ↦ h i r⟩
    rw [hpre, volume_pi_pi]
    simp_rw [volume_pi_pi]
    exact (Fintype.prod_sigma (fun p : (i : Fin m) × Fin (g i) ↦ volume (t p))).symm
  exact hsymm.symm

private def G_prev {m : ℕ} (g : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), g j

private def G_incl {m : ℕ} (g : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1), g j

private lemma G_incl_eq_G_prev_add {m : ℕ} (g : Fin m → ℕ) (i : Fin m) :
    G_incl g i = G_prev g i + g i := by
  unfold G_incl G_prev
  have hset : Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1) =
      insert i (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases eq_or_lt_of_le hj with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr h
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
  rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma G_incl_le_sum {m : ℕ} (g : Fin m → ℕ) (i : Fin m) :
    G_incl g i ≤ ∑ j : Fin m, g j :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma G_incl_le_G_prev_of_lt {m : ℕ} (g : Fin m → ℕ) {i₁ i₂ : Fin m}
    (hlt : i₁.1 < i₂.1) : G_incl g i₁ ≤ G_prev g i₂ := by
  unfold G_incl G_prev
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

private noncomputable def sigmaBlockEquiv {m k : ℕ} (g : Fin m → ℕ)
    (hsum : ∑ i : Fin m, g i = k) : (Σ i : Fin m, Fin (g i)) ≃ Fin k := by
  let f : (Σ i : Fin m, Fin (g i)) → Fin k := fun p ↦
    ⟨G_prev g p.1 + p.2.1, by
      have h1 : G_prev g p.1 + g p.1 ≤ k := by
        rw [← G_incl_eq_G_prev_add, ← hsum]
        exact G_incl_le_sum g p.1
      omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
    have hval : G_prev g i₁ + t₁.1 = G_prev g i₂ + t₂.1 := congr_arg Fin.val h
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · have := G_incl_le_G_prev_of_lt g hlt
      rw [G_incl_eq_G_prev_add] at this
      omega
    · have hi : i₁ = i₂ := Fin.ext heq
      subst hi
      have ht : t₁ = t₂ := Fin.ext (by omega)
      subst ht
      rfl
    · have := G_incl_le_G_prev_of_lt g hgt
      rw [G_incl_eq_G_prev_add] at this
      omega
  have hcard : Fintype.card (Σ i : Fin m, Fin (g i)) = Fintype.card (Fin k) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp_rw [Fintype.card_fin]
    exact hsum
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma sigmaBlockEquiv_apply {m k : ℕ} (g : Fin m → ℕ) (hsum : ∑ i : Fin m, g i = k)
    (i : Fin m) (t : Fin (g i)) :
    (sigmaBlockEquiv g hsum ⟨i, t⟩).1 = G_prev g i + t.1 := rfl

private noncomputable def bucketFinset {k : ℕ} (x : Fin k → ℝ) (j : ℕ) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun r : Fin k ↦ (j : ℝ) ≤ x r ∧ x r < (j : ℝ) + 1

private lemma mem_bucketFinset_iff {k : ℕ} {x : Fin k → ℝ} {j : ℕ} {r : Fin k} :
    r ∈ bucketFinset x j ↔ (j : ℝ) ≤ x r ∧ x r < (j : ℝ) + 1 := by
  classical
  unfold bucketFinset
  simp

private lemma card_lt_eq_sum_buckets {vTilde k : ℕ} {x : Fin k → ℝ}
    (hx0 : ∀ r, 0 ≤ x r) (m : ℕ) (hm : m ≤ vTilde)
    [DecidablePred fun r : Fin k ↦ x r < (m : ℝ)] :
    (Finset.univ.filter fun r : Fin k ↦ x r < (m : ℝ)).card =
      ∑ j ∈ Finset.univ.filter (fun j : Fin vTilde ↦ j.1 < m), (bucketFinset x j.1).card := by
  have hunion : (Finset.univ.filter fun r : Fin k ↦ x r < (m : ℝ)) =
      (Finset.univ.filter (fun j : Fin vTilde ↦ j.1 < m)).biUnion
        (fun j ↦ bucketFinset x j.1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_bucketFinset_iff]
    constructor
    · intro hr
      have hfl_lt : ⌊x r⌋₊ < m := (Nat.floor_lt (hx0 r)).mpr hr
      refine ⟨⟨⌊x r⌋₊, lt_of_lt_of_le hfl_lt hm⟩, hfl_lt,
        Nat.floor_le (hx0 r), Nat.lt_floor_add_one (x r)⟩
    · rintro ⟨j, hj, _, hhi⟩
      have hj1 : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
      linarith
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter (fun j : Fin vTilde ↦ j.1 < m)) : Set (Fin vTilde))
      (fun j ↦ bucketFinset x j.1) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [mem_bucketFinset_iff] at hr₁ hr₂
    have hne' : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast h
      linarith
    · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast h
      linarith
  rw [hunion, Finset.card_biUnion hdisj]

private noncomputable def R_box (vTilde k : ℕ) (g : Fin vTilde → ℕ) : Set (Fin k → ℝ) :=
  {x | (∀ r, 0 ≤ x r) ∧ (∀ r, x r < (vTilde : ℝ)) ∧ Monotone x ∧
    ∀ i : Fin vTilde, (bucketFinset x i.1).card = g i}

private lemma volume_R_box_le {vTilde k : ℕ} (g : Fin vTilde → ℕ)
    (hsum : ∑ i : Fin vTilde, g i = k) :
    volume (R_box vTilde k g) ≤
      ENNReal.ofReal (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ)) := by
  classical
  let e_idx : (Σ i : Fin vTilde, Fin (g i)) ≃ Fin k := sigmaBlockEquiv g hsum
  let e₁ : ((Σ i : Fin vTilde, Fin (g i)) → ℝ) ≃ᵐ (Fin k → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_idx
  let e₂ : ((Σ i : Fin vTilde, Fin (g i)) → ℝ) ≃ᵐ (∀ i : Fin vTilde, Fin (g i) → ℝ) :=
    MeasurableEquiv.piCurry (fun (i : Fin vTilde) (_ : Fin (g i)) ↦ ℝ)
  let e : (Fin k → ℝ) ≃ᵐ (∀ i : Fin vTilde, Fin (g i) → ℝ) := e₁.symm.trans e₂
  have hmp₁ : MeasurePreserving e₁ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e_idx
  have hmp₂ : MeasurePreserving e₂ volume volume := measurePreserving_piCurry_volume g
  have hmp : MeasurePreserving e volume volume := hmp₂.comp hmp₁.symm
  let S : ∀ i : Fin vTilde, Set (Fin (g i) → ℝ) := fun i ↦
    {z | (∀ t, (i.1 : ℝ) ≤ z t) ∧ (∀ t, z t ≤ (i.1 + 1 : ℝ)) ∧ Monotone z}
  have hmeas_S : ∀ i : Fin vTilde, MeasurableSet (S i) := by
    intro i
    have hEq : S i =
        (⋂ t : Fin (g i), {z : Fin (g i) → ℝ | (i.1 : ℝ) ≤ z t}) ∩
        (⋂ t : Fin (g i), {z : Fin (g i) → ℝ | z t ≤ (i.1 + 1 : ℝ)}) ∩
        (⋂ t₁ : Fin (g i), ⋂ t₂ : Fin (g i), ⋂ (_ : t₁ ≤ t₂),
          {z : Fin (g i) → ℝ | z t₁ ≤ z t₂}) := by
      ext z
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Monotone]
      tauto
    rw [hEq]
    exact ((MeasurableSet.iInter fun t ↦ measurableSet_le measurable_const (measurable_pi_apply t))
      |>.inter (MeasurableSet.iInter fun t ↦
        measurableSet_le (measurable_pi_apply t) measurable_const))
      |>.inter (MeasurableSet.iInter fun t₁ ↦ MeasurableSet.iInter fun t₂ ↦
        MeasurableSet.iInter fun _ ↦
          measurableSet_le (measurable_pi_apply t₁) (measurable_pi_apply t₂))
  have hsub : R_box vTilde k g ⊆ e ⁻¹' (Set.univ.pi S) := by
    intro x hx
    rcases hx with ⟨hx0, _, hmono, hbuck⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    intro i
    have he_val : ∀ t : Fin (g i), e x i t = x (e_idx ⟨i, t⟩) := fun t ↦ by
      simp [e, e₁, e₂, MeasurableEquiv.piCurry, MeasurableEquiv.piCongrLeft, Sigma.curry]
    have hcard_lt_i :
        (Finset.univ.filter fun r : Fin k ↦ x r < (i.1 : ℝ)).card = G_prev g i := by
      rw [card_lt_eq_sum_buckets hx0 i.1 i.isLt.le]
      exact Finset.sum_congr rfl fun j _ ↦ hbuck j
    have hcard_lt_i1 :
        (Finset.univ.filter fun r : Fin k ↦ x r < ((i.1 + 1 : ℕ) : ℝ)).card =
        G_prev g i + g i := by
      rw [card_lt_eq_sum_buckets hx0 (i.1 + 1) i.isLt, ← G_incl_eq_G_prev_add]
      unfold G_incl
      refine Finset.sum_congr ?_ fun j _ ↦ hbuck j
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t₁ t₂ ht ↦ ?_⟩
    · rw [he_val]
      by_contra hlt
      push Not at hlt
      have hsub_r : (Finset.univ.filter fun r : Fin k ↦ r.1 ≤ G_prev g i + t.1) ⊆
          (Finset.univ.filter fun r : Fin k ↦ x r < (i.1 : ℝ)) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hle : r ≤ e_idx ⟨i, t⟩ := by
          change r.1 ≤ (e_idx ⟨i, t⟩).1
          rw [sigmaBlockEquiv_apply]
          exact hr
        exact lt_of_le_of_lt (hmono hle) hlt
      have hcard_le := Finset.card_le_card hsub_r
      rw [hcard_lt_i] at hcard_le
      have hcard_idx : (Finset.univ.filter fun r : Fin k ↦ r.1 ≤ G_prev g i + t.1).card =
          G_prev g i + t.1 + 1 := by
        have hlt_k : G_prev g i + t.1 < k := (e_idx ⟨i, t⟩).isLt
        have hbij : (Finset.univ.filter fun r : Fin k ↦ r.1 ≤ G_prev g i + t.1).image Fin.val =
            Finset.range (G_prev g i + t.1 + 1) := by
          ext n
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨r, hr, rfl⟩; omega
          · intro hn; exact ⟨⟨n, by omega⟩, by dsimp; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      omega
    · rw [he_val]
      by_contra hgt
      push Not at hgt
      have hsub_r : (Finset.univ.filter fun r : Fin k ↦ x r < ((i.1 + 1 : ℕ) : ℝ)) ⊆
          (Finset.univ.filter fun r : Fin k ↦ r.1 < G_prev g i + t.1) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        by_contra hge
        push Not at hge
        have hle : e_idx ⟨i, t⟩ ≤ r := by
          change (e_idx ⟨i, t⟩).1 ≤ r.1
          rw [sigmaBlockEquiv_apply]
          exact hge
        have hr' : x r < (i.1 : ℝ) + 1 := by push_cast at hr; exact hr
        linarith [hmono hle]
      have hcard_le := Finset.card_le_card hsub_r
      rw [hcard_lt_i1] at hcard_le
      have hcard_idx : (Finset.univ.filter fun r : Fin k ↦ r.1 < G_prev g i + t.1).card ≤
          G_prev g i + t.1 := by
        have hbij : (Finset.univ.filter fun r : Fin k ↦ r.1 < G_prev g i + t.1).image Fin.val ⊆
            Finset.range (G_prev g i + t.1) := by
          intro n hn
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hn ⊢
          rcases hn with ⟨r, hr, rfl⟩; exact hr
        calc (Finset.univ.filter fun r : Fin k ↦ r.1 < G_prev g i + t.1).card
            = ((Finset.univ.filter fun r : Fin k ↦ r.1 < G_prev g i + t.1).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range (G_prev g i + t.1)).card := Finset.card_le_card hbij
          _ = G_prev g i + t.1 := Finset.card_range _
      have ht_lt : t.1 < g i := t.isLt
      omega
    · rw [he_val, he_val]
      refine hmono ?_
      change (e_idx ⟨i, t₁⟩).1 ≤ (e_idx ⟨i, t₂⟩).1
      rw [sigmaBlockEquiv_apply, sigmaBlockEquiv_apply]
      exact Nat.add_le_add_left ht _
  have hvol_S : ∀ i : Fin vTilde,
      volume (S i) = ENNReal.ofReal (1 / ((g i).factorial : ℝ)) := by
    intro i
    have hfin : volume (S i) ≠ ⊤ := by
      have hbox :
          S i ⊆ Set.univ.pi (fun _ : Fin (g i) ↦ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1)) := by
        intro z hz t _
        exact ⟨hz.1 t, hz.2.1 t⟩
      have hle : volume (S i) ≤ 1 := by
        calc volume (S i)
            ≤ volume (Set.univ.pi (fun _ : Fin (g i) ↦ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1))) :=
              measure_mono hbox
          _ = ∏ _ : Fin (g i), volume (Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1)) := volume_pi_pi _
          _ = 1 := by simp [Real.volume_Icc]
      exact (hle.trans_lt ENNReal.one_lt_top).ne
    have htoReal := volume_orderedSimplex_Icc (g i) (by linarith : (i.1 : ℝ) ≤ (i.1 : ℝ) + 1)
    rw [show ((i.1 : ℝ) + 1) - (i.1 : ℝ) = 1 by ring, one_pow] at htoReal
    rw [← ENNReal.ofReal_toReal hfin, htoReal]
  calc volume (R_box vTilde k g)
      ≤ volume (e ⁻¹' (Set.univ.pi S)) := measure_mono hsub
    _ = volume (Set.univ.pi S) :=
        hmp.measure_preimage (MeasurableSet.univ_pi hmeas_S).nullMeasurableSet
    _ = ∏ i : Fin vTilde, volume (S i) := volume_pi_pi S
    _ = ∏ i : Fin vTilde, ENNReal.ofReal (1 / ((g i).factorial : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ hvol_S i
    _ = ENNReal.ofReal (∏ i : Fin vTilde, 1 / ((g i).factorial : ℝ)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity).symm
    _ = ENNReal.ofReal (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ)) := by
        congr 1
        simp only [one_div, Finset.prod_inv_distrib]

/-! ### Barrier Sum and Volume Comparison Helpers -/

private lemma sum_two_rpow_barrier_le {vTilde k M : ℕ} {C : ℝ} (hM : 2 ≤ M)
    (g : Fin vTilde → ℕ) (hg_sum : ∑ i : Fin vTilde, g i = k)
    (hg_bar : ∀ j : Fin vTilde,
      let Gj := G_incl g j
      max (-1 : ℝ) (((min Gj (k - Gj) : ℕ) : ℝ) ^ ((1 : ℝ) / 7) - C) ≤
        ((j.1 : ℝ) + 1) - (Gj : ℝ)) :
    ∑ i : Fin vTilde, (2 : ℝ) ^ (-(M + i.1 : ℝ) + (G_incl g i : ℝ)) ≤
      (16 * (20 : ℝ) ^ 7) * (2 : ℝ) ^ C := by
  classical
  have hfactor : ∀ i : Fin vTilde,
      (2 : ℝ) ^ (-(M + i.1 : ℝ) + (G_incl g i : ℝ)) =
        (2 : ℝ) ^ (1 - (M : ℝ)) * (2 : ℝ) ^ (-(((i.1 : ℝ) + 1) - (G_incl g i : ℝ))) := by
    intro i
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  simp_rw [hfactor, ← Finset.mul_sum]
  have hmaps :
      ∀ i ∈ (Finset.univ : Finset (Fin vTilde)), G_incl g i ∈ Finset.range (k + 1) := by
    intro i _
    rw [Finset.mem_range]
    have := G_incl_le_sum g i
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ m ∈ Finset.range (k + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin vTilde ↦ G_incl g i = m),
          (2 : ℝ) ^ (-(((i.1 : ℝ) + 1) - (G_incl g i : ℝ))) ≤
        2 * (2 : ℝ) ^ C * (2 : ℝ) ^ (-(((min m (k - m) : ℕ) : ℝ) ^ ((1 : ℝ) / 7))) := by
    intro m _
    set Im := Finset.univ.filter (fun i : Fin vTilde ↦ G_incl g i = m)
    by_cases hne : Im.Nonempty
    · let i₀ : Fin vTilde := Im.min' hne
      have hi₀_mem : i₀ ∈ Im := Finset.min'_mem Im hne
      have hi₀_eq : G_incl g i₀ = m := (Finset.mem_filter.mp hi₀_mem).2
      have hi₀_le : ∀ i ∈ Im, i₀.1 ≤ i.1 := fun i hi ↦ Finset.min'_le Im i hi
      have hterm : ∀ i ∈ Im,
          (2 : ℝ) ^ (-(((i.1 : ℝ) + 1) - (G_incl g i : ℝ))) =
            (2 : ℝ) ^ (-(((i₀.1 : ℝ) + 1) - (m : ℝ))) * (1 / 2 : ℝ) ^ (i.1 - i₀.1) := by
        intro i hi
        have him : G_incl g i = m := (Finset.mem_filter.mp hi).2
        have hle : i₀.1 ≤ i.1 := hi₀_le i hi
        rw [him, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le,
          ← Real.rpow_add two_pos]
        congr 1
        rw [Nat.cast_sub hle]
        ring
      have hsum_eq : ∑ i ∈ Im, (2 : ℝ) ^ (-(((i.1 : ℝ) + 1) - (G_incl g i : ℝ))) =
          (2 : ℝ) ^ (-(((i₀.1 : ℝ) + 1) - (m : ℝ))) *
            ∑ i ∈ Im, (1 / 2 : ℝ) ^ (i.1 - i₀.1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hterm
      have hinj : Set.InjOn (fun i : Fin vTilde ↦ i.1 - i₀.1) ↑Im := by
        intro i₁ h₁ i₂ h₂ heq
        dsimp only at heq
        have hle₁ : i₀.1 ≤ i₁.1 := hi₀_le i₁ h₁
        have hle₂ : i₀.1 ≤ i₂.1 := hi₀_le i₂ h₂
        exact Fin.ext (by omega)
      have hsub_img : Im.image (fun i : Fin vTilde ↦ i.1 - i₀.1) ⊆ Finset.range vTilde := by
        intro d hd
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        rw [Finset.mem_range]
        omega
      have hgeom : ∑ i ∈ Im, (1 / 2 : ℝ) ^ (i.1 - i₀.1) ≤ 2 := by
        rw [← Finset.sum_image (f := fun d : ℕ ↦ (1 / 2 : ℝ) ^ d) hinj]
        calc ∑ d ∈ Im.image (fun i : Fin vTilde ↦ i.1 - i₀.1), (1 / 2 : ℝ) ^ d
            ≤ ∑ d ∈ Finset.range vTilde, (1 / 2 : ℝ) ^ d :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity
          _ = ((1 / 2 : ℝ) ^ vTilde - 1) / (1 / 2 - 1) :=
              geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) vTilde
          _ = 2 * (1 - (1 / 2 : ℝ) ^ vTilde) := by ring
          _ ≤ 2 := by
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ vTilde := by positivity
              linarith
      have hbar := (max_le_iff.mp (hg_bar i₀)).2
      rw [hi₀_eq] at hbar
      have hexp : (2 : ℝ) ^ (-(((i₀.1 : ℝ) + 1) - (m : ℝ))) ≤
          (2 : ℝ) ^ C * (2 : ℝ) ^ (-(((min m (k - m) : ℕ) : ℝ) ^ ((1 : ℝ) / 7))) := by
        rw [← Real.rpow_add two_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [hsum_eq]
      calc (2 : ℝ) ^ (-(((i₀.1 : ℝ) + 1) - (m : ℝ))) * ∑ i ∈ Im, (1 / 2 : ℝ) ^ (i.1 - i₀.1)
          ≤ ((2 : ℝ) ^ C * (2 : ℝ) ^ (-(((min m (k - m) : ℕ) : ℝ) ^ ((1 : ℝ) / 7)))) * 2 :=
            mul_le_mul hexp hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 2 * (2 : ℝ) ^ C * (2 : ℝ) ^ (-(((min m (k - m) : ℕ) : ℝ) ^ ((1 : ℝ) / 7))) := by
            ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      positivity
  have hsym : ∑ m ∈ Finset.range (k + 1),
      (2 : ℝ) ^ (-(((min m (k - m) : ℕ) : ℝ) ^ ((1 : ℝ) / 7))) ≤ 8 * (20 : ℝ) ^ 7 := by
    have hpw : ∀ m ∈ Finset.range (k + 1),
        (2 : ℝ) ^ (-(((min m (k - m) : ℕ) : ℝ) ^ ((1 : ℝ) / 7))) ≤
          (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7))) +
            (2 : ℝ) ^ (-(((k - m : ℕ) : ℝ) ^ ((1 : ℝ) / 7))) := by
      intro m _
      rcases le_total m (k - m) with h | h
      · rw [min_eq_left h]
        linarith [Real.rpow_pos_of_pos two_pos (-(((k - m : ℕ) : ℝ) ^ ((1 : ℝ) / 7)))]
      · rw [min_eq_right h]
        linarith [Real.rpow_pos_of_pos two_pos (-((m : ℝ) ^ ((1 : ℝ) / 7)))]
    have href :
        ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(((k - m : ℕ) : ℝ) ^ ((1 : ℝ) / 7))) =
        ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7))) := by
      simpa [Nat.succ_sub_succ_eq_sub] using
        Finset.sum_range_reflect (fun m : ℕ ↦ (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7)))) (k + 1)
    calc ∑ m ∈ Finset.range (k + 1),
            (2 : ℝ) ^ (-(((min m (k - m) : ℕ) : ℝ) ^ ((1 : ℝ) / 7)))
        ≤ ∑ m ∈ Finset.range (k + 1),
            ((2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7))) +
              (2 : ℝ) ^ (-(((k - m : ℕ) : ℝ) ^ ((1 : ℝ) / 7)))) := Finset.sum_le_sum hpw
      _ = 2 * ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ (-((m : ℝ) ^ ((1 : ℝ) / 7))) := by
          rw [Finset.sum_add_distrib, href]; ring
      _ ≤ 2 * (4 * (20 : ℝ) ^ 7) :=
          mul_le_mul_of_nonneg_left (sum_two_rpow_neg_seventh_le (k + 1)) (by norm_num)
      _ = 8 * (20 : ℝ) ^ 7 := by ring
  have h2M : (2 : ℝ) ^ (1 - (M : ℝ)) ≤ 1 := by
    have : 1 - (M : ℝ) ≤ 0 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) this).trans_eq (Real.rpow_zero 2)
  calc (2 : ℝ) ^ (1 - (M : ℝ)) *
        ∑ m ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin vTilde ↦ G_incl g i = m),
            (2 : ℝ) ^ (-(((i.1 : ℝ) + 1) - (G_incl g i : ℝ)))
      ≤ 1 * ∑ m ∈ Finset.range (k + 1),
          (2 * (2 : ℝ) ^ C * (2 : ℝ) ^ (-(((min m (k - m) : ℕ) : ℝ) ^ ((1 : ℝ) / 7)))) :=
        mul_le_mul h2M (Finset.sum_le_sum hfiber)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_one
    _ = 2 * (2 : ℝ) ^ C * ∑ m ∈ Finset.range (k + 1),
          (2 : ℝ) ^ (-(((min m (k - m) : ℕ) : ℝ) ^ ((1 : ℝ) / 7))) := by
        rw [one_mul, ← Finset.mul_sum]
    _ ≤ 2 * (2 : ℝ) ^ C * (8 * (20 : ℝ) ^ 7) :=
        mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = (16 * (20 : ℝ) ^ 7) * (2 : ℝ) ^ C := by ring

private noncomputable def validBlockCounts (vTilde k M : ℕ) (C : ℝ) :
    Finset (Fin vTilde → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin vTilde ↦ Finset.range (k + 1))).filter fun g ↦
    (∑ i : Fin vTilde, g i = k) ∧
    (∀ i : Fin vTilde, g i ≤ M + (i.1 + 1) ^ 2 ∧
      g ⟨vTilde - 1 - i.1, by omega⟩ ≤ M + (i.1 + 1) ^ 2) ∧
    (∀ j : Fin vTilde,
      max (-1 : ℝ) (((min (G_incl g j) (k - G_incl g j) : ℕ) : ℝ) ^ ((1 : ℝ) / 7) - C) ≤
        ((j.1 : ℝ) + 1) - (G_incl g j : ℝ))

private lemma mem_validBlockCounts_iff {vTilde k M : ℕ} {C : ℝ} {g : Fin vTilde → ℕ} :
    g ∈ validBlockCounts vTilde k M C ↔
      (∀ i : Fin vTilde, g i < k + 1) ∧
      (∑ i : Fin vTilde, g i = k) ∧
      (∀ i : Fin vTilde, g i ≤ M + (i.1 + 1) ^ 2 ∧
        g ⟨vTilde - 1 - i.1, by omega⟩ ≤ M + (i.1 + 1) ^ 2) ∧
      (∀ j : Fin vTilde,
        max (-1 : ℝ) (((min (G_incl g j) (k - G_incl g j) : ℕ) : ℝ) ^ ((1 : ℝ) / 7) - C) ≤
          ((j.1 : ℝ) + 1) - (G_incl g j : ℝ)) := by
  classical
  unfold validBlockCounts
  simp [Fintype.mem_piFinset, Finset.mem_range]

private def shiftedBlock (M vTilde : ℕ) (g : Fin vTilde → ℕ) (j : ℕ) : ℕ :=
  if hj : M ≤ j ∧ j < M + vTilde then g ⟨j - M, by omega⟩ else 0

private lemma shiftedBlock_of_not {M vTilde : ℕ} (g : Fin vTilde → ℕ) {j : ℕ}
    (hj : ¬(M ≤ j ∧ j < M + vTilde)) : shiftedBlock M vTilde g j = 0 := by
  unfold shiftedBlock
  split_ifs
  rfl

private lemma shiftedBlock_of_mem {M vTilde : ℕ} (g : Fin vTilde → ℕ) {j : ℕ}
    (hj : M ≤ j ∧ j < M + vTilde) :
    shiftedBlock M vTilde g j = g ⟨j - M, by omega⟩ := by
  unfold shiftedBlock
  split_ifs
  rfl

private lemma shiftedBlock_add {M vTilde : ℕ} (g : Fin vTilde → ℕ) (i : Fin vTilde) :
    shiftedBlock M vTilde g (M + i.1) = g i := by
  have hcond : M ≤ M + i.1 ∧ M + i.1 < M + vTilde := ⟨by omega, by omega⟩
  rw [shiftedBlock_of_mem g hcond]
  congr 1
  exact Fin.ext (by dsimp; omega)

private lemma finset_Icc_shift_eq_image {M vTilde : ℕ} (hvT : 0 < vTilde) :
    Finset.Icc M (vTilde + M - 1) = Finset.univ.image (fun i : Fin vTilde ↦ M + i.1) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hj; exact ⟨⟨j - M, by omega⟩, by dsimp; omega⟩
  · rintro ⟨i, rfl⟩; omega

private lemma sum_shiftedBlock {M vTilde : ℕ} (hvT : 0 < vTilde) (g : Fin vTilde → ℕ) :
    ∑ j ∈ Finset.Icc M (vTilde + M - 1), shiftedBlock M vTilde g j = ∑ i : Fin vTilde, g i := by
  rw [finset_Icc_shift_eq_image hvT,
    Finset.sum_image (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))]
  exact Finset.sum_congr rfl fun i _ ↦ shiftedBlock_add g i

private lemma prod_factorial_shiftedBlock {M vTilde : ℕ} (hvT : 0 < vTilde) (g : Fin vTilde → ℕ) :
    ∏ j ∈ Finset.Icc M (vTilde + M - 1), ((shiftedBlock M vTilde g j).factorial : ℝ) =
      ∏ i : Fin vTilde, ((g i).factorial : ℝ) := by
  rw [finset_Icc_shift_eq_image hvT,
    Finset.prod_image (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [shiftedBlock_add]

private lemma sum_shiftedBlock_prefix {M vTilde : ℕ} (g : Fin vTilde → ℕ) (i : Fin vTilde) :
    ∑ j ∈ Finset.Icc M (M + i.1), shiftedBlock M vTilde g j = G_incl g i := by
  symm
  unfold G_incl
  refine Finset.sum_nbij (fun u : Fin vTilde ↦ M + u.1)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_ ?_ ?_
  · intro u₁ _ u₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    refine ⟨⟨j - M, by omega⟩, ?_, by dsimp; omega⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro u _
    exact (shiftedBlock_add g u).symm

private lemma sum_two_rpow_shiftedBlock {M vTilde : ℕ} (hvT : 0 < vTilde) (g : Fin vTilde → ℕ) :
    ∑ j ∈ Finset.Icc M (vTilde + M - 1),
        (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, shiftedBlock M vTilde g i : ℕ) : ℝ)) =
      ∑ i : Fin vTilde, (2 : ℝ) ^ (-(M + i.1 : ℝ) + (G_incl g i : ℝ)) := by
  rw [finset_Icc_shift_eq_image hvT,
    Finset.sum_image (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_shiftedBlock_prefix g i, Nat.cast_add]

private lemma volume_lowerBarrierRegion_le_sum_inv_factorial {vTilde k M : ℕ} {C : ℝ}
    (hvT : 0 < vTilde) (hC : 2 < C) :
    (vTilde : ℝ) ^ k * (volume (lowerBarrierRegion k M (vTilde : ℝ) C)).toReal ≤
      ∑ g ∈ validBlockCounts vTilde k M C, (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ)) := by
  classical
  have hvT_pos_r : (0 : ℝ) < (vTilde : ℝ) := by exact_mod_cast hvT
  let Y : Set (Fin k → ℝ) := lowerBarrierRegion k M (vTilde : ℝ) C
  let Y' : Set (Fin k → ℝ) := Y ∩ {ξ : Fin k → ℝ | ∀ r, ξ r < 1}
  have hY_vol_eq : volume Y = volume Y' := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hcov : Y ⊆ Y' ∪ ⋃ r : Fin k, (Y ∩ {ξ : Fin k → ℝ | ξ r = 1}) := by
      intro ξ hξ
      by_cases hall : ∀ r, ξ r < 1
      · exact Or.inl ⟨hξ, hall⟩
      · push Not at hall
        obtain ⟨r, hr⟩ := hall
        have hr1 : ξ r ≤ 1 := (mem_lowerBarrierRegion_iff.mp hξ).2.1 r
        exact Or.inr (Set.mem_iUnion.mpr ⟨r, hξ, le_antisymm hr1 hr⟩)
    have hnull : volume (⋃ r : Fin k, (Y ∩ {ξ : Fin k → ℝ | ξ r = 1})) = 0 := by
      refine measure_iUnion_null fun r ↦ ?_
      have hbox : Y ∩ {ξ : Fin k → ℝ | ξ r = 1} ⊆
          Set.univ.pi (Function.update (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) r {(1 : ℝ)}) := by
        intro ξ ⟨hξ, hxr⟩ j _
        by_cases hqr : j = r
        · subst hqr
          simp only [Function.update_self, Set.mem_singleton_iff]
          exact hxr
        · rw [Function.update_of_ne hqr]
          have hm := mem_lowerBarrierRegion_iff.mp hξ
          exact ⟨hm.1 j, hm.2.1 j⟩
      refine measure_mono_null hbox ?_
      rw [volume_pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      simp
    calc volume Y
        ≤ volume (Y' ∪ ⋃ r : Fin k, (Y ∩ {ξ : Fin k → ℝ | ξ r = 1})) := measure_mono hcov
      _ ≤ volume Y' + volume (⋃ r : Fin k, (Y ∩ {ξ : Fin k → ℝ | ξ r = 1})) :=
          measure_union_le _ _
      _ = volume Y' := by rw [hnull, add_zero]
  have hsmul_sub : (vTilde : ℝ) • Y' ⊆ ⋃ g ∈ validBlockCounts vTilde k M C, R_box vTilde k g := by
    intro x hx
    rcases Set.mem_smul_set.mp hx with ⟨ξ, ⟨hξY, hξlt1⟩, rfl⟩
    have hm := mem_lowerBarrierRegion_iff.mp hξY
    set x' : Fin k → ℝ := (vTilde : ℝ) • ξ
    have hx'0 : ∀ r, 0 ≤ x' r := fun r ↦ mul_nonneg hvT_pos_r.le (hm.1 r)
    have hx'lt : ∀ r, x' r < (vTilde : ℝ) := fun r ↦ by
      change (vTilde : ℝ) * ξ r < (vTilde : ℝ)
      nlinarith [hξlt1 r]
    have hx'mono : Monotone x' := fun _ _ hr ↦ mul_le_mul_of_nonneg_left (hm.2.2.1 hr) hvT_pos_r.le
    let g : Fin vTilde → ℕ := fun i ↦ (bucketFinset x' i.1).card
    have hg_sum : ∑ i : Fin vTilde, g i = k := by
      have h1 := card_lt_eq_sum_buckets hx'0 vTilde le_rfl
      have hfilt1 : (Finset.univ.filter fun r : Fin k ↦ x' r < (vTilde : ℝ)) = Finset.univ :=
        Finset.filter_true_of_mem fun r _ ↦ hx'lt r
      have hfilt2 : (Finset.univ.filter fun j : Fin vTilde ↦ j.1 < vTilde) = Finset.univ :=
        Finset.filter_true_of_mem fun j _ ↦ j.isLt
      rw [hfilt1, hfilt2, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have hg_le_k : ∀ i : Fin vTilde, g i ≤ k := fun i ↦ by
      dsimp only [g]
      calc (bucketFinset x' i.1).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = k := by simp
    have hg_bounds : ∀ i : Fin vTilde, g i ≤ M + (i.1 + 1) ^ 2 ∧
        g ⟨vTilde - 1 - i.1, by omega⟩ ≤ M + (i.1 + 1) ^ 2 := by
      intro i
      have hsq_pos : 1 ≤ (i.1 + 1) ^ 2 := Nat.one_le_pow 2 (i.1 + 1) (by omega)
      constructor
      · by_cases hmk : M + (i.1 + 1) ^ 2 ≤ k
        · have h1 : M + (i.1 + 1) ^ 2 - 1 < k := by omega
          have hgt := (hm.2.2.2.1 (i.1 + 1) (by omega) hmk).1 h1
          have hxgt : ((i.1 + 1 : ℕ) : ℝ) < x' ⟨M + (i.1 + 1) ^ 2 - 1, h1⟩ := by
            change ((i.1 + 1 : ℕ) : ℝ) < (vTilde : ℝ) * ξ ⟨M + (i.1 + 1) ^ 2 - 1, h1⟩
            have := (div_lt_iff₀ hvT_pos_r).mp hgt
            linarith
          have hsub : bucketFinset x' i.1 ⊆
              (Finset.univ.filter fun r : Fin k ↦ r.1 < M + (i.1 + 1) ^ 2 - 1) := by
            intro r hr
            rw [mem_bucketFinset_iff] at hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge
            push Not at hge
            have hle : (⟨M + (i.1 + 1) ^ 2 - 1, h1⟩ : Fin k) ≤ r := hge
            have hcast : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by push_cast; ring
            linarith [hx'mono hle]
          have hcard : g i ≤ M + (i.1 + 1) ^ 2 - 1 := by
            calc g i ≤ (Finset.univ.filter fun r : Fin k ↦ r.1 < M + (i.1 + 1) ^ 2 - 1).card :=
                  Finset.card_le_card hsub
              _ = ((Finset.univ.filter fun r : Fin k ↦
                    r.1 < M + (i.1 + 1) ^ 2 - 1).image Fin.val).card :=
                  (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ (Finset.range (M + (i.1 + 1) ^ 2 - 1)).card :=
                  Finset.card_le_card fun n hn ↦ by
                    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
                    exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
              _ = M + (i.1 + 1) ^ 2 - 1 := Finset.card_range _
          omega
        · exact (hg_le_k i).trans (by omega)
      · by_cases hmk : M + (i.1 + 1) ^ 2 ≤ k
        · have h2 : k - (M + (i.1 + 1) ^ 2) < k := by omega
          have hlt := (hm.2.2.2.1 (i.1 + 1) (by omega) hmk).2 h2
          have hxlt : x' ⟨k - (M + (i.1 + 1) ^ 2), h2⟩ < ((vTilde - 1 - i.1 : ℕ) : ℝ) := by
            change (vTilde : ℝ) * ξ ⟨k - (M + (i.1 + 1) ^ 2), h2⟩ < ((vTilde - 1 - i.1 : ℕ) : ℝ)
            have hmul := mul_lt_mul_of_pos_left hlt hvT_pos_r
            have hcast : (vTilde : ℝ) * (1 - ((i.1 + 1 : ℕ) : ℝ) / (vTilde : ℝ)) =
                ((vTilde - 1 - i.1 : ℕ) : ℝ) := by
              have hsub_nat : (vTilde - 1 - i.1 : ℕ) + (i.1 + 1) = vTilde := by omega
              have hsub_r : ((vTilde - 1 - i.1 : ℕ) : ℝ) + ((i.1 + 1 : ℕ) : ℝ) = (vTilde : ℝ) := by
                exact_mod_cast hsub_nat
              field_simp [hvT_pos_r.ne']
              linarith
            linarith
          have hsub : bucketFinset x' (vTilde - 1 - i.1) ⊆
              (Finset.univ.filter fun r : Fin k ↦ k - (M + (i.1 + 1) ^ 2) < r.1) := by
            intro r hr
            rw [mem_bucketFinset_iff] at hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hle
            push Not at hle
            have hle' : r ≤ (⟨k - (M + (i.1 + 1) ^ 2), h2⟩ : Fin k) := hle
            linarith [hx'mono hle']
          have hcard : g ⟨vTilde - 1 - i.1, by omega⟩ ≤ M + (i.1 + 1) ^ 2 - 1 := by
            calc g ⟨vTilde - 1 - i.1, by omega⟩
                ≤ (Finset.univ.filter fun r : Fin k ↦ k - (M + (i.1 + 1) ^ 2) < r.1).card :=
                  Finset.card_le_card hsub
              _ = ((Finset.univ.filter fun r : Fin k ↦
                    k - (M + (i.1 + 1) ^ 2) < r.1).image Fin.val).card :=
                  (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ (Finset.Ico (k - (M + (i.1 + 1) ^ 2) + 1) k).card :=
                  Finset.card_le_card fun n hn ↦ by
                    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
                    exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hr).2; omega, r.isLt⟩
              _ = k - (k - (M + (i.1 + 1) ^ 2) + 1) := Nat.card_Ico _ _
              _ ≤ M + (i.1 + 1) ^ 2 - 1 := by omega
          omega
        · exact (hg_le_k ⟨vTilde - 1 - i.1, by omega⟩).trans (by omega)
    have hg_bar : ∀ j : Fin vTilde,
        max (-1 : ℝ) (((min (G_incl g j) (k - G_incl g j) : ℕ) : ℝ) ^ ((1 : ℝ) / 7) - C) ≤
          ((j.1 : ℝ) + 1) - (G_incl g j : ℝ) := by
      intro j
      set Gj := G_incl g j
      by_cases hGj0 : Gj = 0
      · rw [hGj0]
        simp only [Nat.zero_min, Nat.cast_zero,
          Real.zero_rpow (by norm_num : ((1 : ℝ) / 7) ≠ 0), zero_sub, sub_zero]
        have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
        exact max_le (by linarith) (by linarith)
      · have hGj_le : Gj ≤ k := by rw [← hg_sum]; exact G_incl_le_sum g j
        have hr0_lt : Gj - 1 < k := by omega
        let r₀ : Fin k := ⟨Gj - 1, hr0_lt⟩
        have hcard_lt :
            (Finset.univ.filter fun r : Fin k ↦ x' r < ((j.1 + 1 : ℕ) : ℝ)).card = Gj := by
          rw [card_lt_eq_sum_buckets hx'0 (j.1 + 1) j.isLt]
          dsimp only [Gj, G_incl, g]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hxr0_lt : x' r₀ < (j.1 : ℝ) + 1 := by
          by_contra hge
          push Not at hge
          have hsub : (Finset.univ.filter fun r : Fin k ↦ x' r < ((j.1 + 1 : ℕ) : ℝ)) ⊆
              (Finset.univ.filter fun r : Fin k ↦ r.1 < Gj - 1) := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            by_contra hger
            push Not at hger
            have hle : r₀ ≤ r := hger
            have hr' : x' r < (j.1 : ℝ) + 1 := by push_cast at hr; exact hr
            linarith [hx'mono hle]
          have hcard_le := Finset.card_le_card hsub
          rw [hcard_lt] at hcard_le
          have hcard_ub : (Finset.univ.filter fun r : Fin k ↦ r.1 < Gj - 1).card ≤ Gj - 1 := by
            calc (Finset.univ.filter fun r : Fin k ↦ r.1 < Gj - 1).card
                = ((Finset.univ.filter fun r : Fin k ↦ r.1 < Gj - 1).image Fin.val).card :=
                  (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ (Finset.range (Gj - 1)).card := Finset.card_le_card fun n hn ↦ by
                  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
              _ = Gj - 1 := Finset.card_range _
          omega
        have hbar_r0 := hm.2.2.2.2 r₀
        have hr0_succ : r₀.1 + 1 = Gj := by dsimp only [r₀]; omega
        have hr0_cast : (r₀.1 : ℝ) = (Gj : ℝ) - 1 := by
          dsimp only [r₀]
          rw [Nat.cast_sub (by omega : 1 ≤ Gj), Nat.cast_one]
        rw [hr0_succ, hr0_cast] at hbar_r0
        have h1 := (max_le_iff.mp hbar_r0).1
        have h2 := (max_le_iff.mp hbar_r0).2
        change _ ≤ x' r₀ at h1 h2
        exact max_le (by linarith) (by linarith)
    refine Set.mem_iUnion₂.mpr ⟨g, mem_validBlockCounts_iff.mpr
      ⟨fun i ↦ Nat.lt_succ_of_le (hg_le_k i), hg_sum, hg_bounds, hg_bar⟩, ?_⟩
    exact ⟨hx'0, hx'lt, hx'mono, fun _ ↦ rfl⟩
  have h1 : volume ((vTilde : ℝ) • Y') ≤
      ENNReal.ofReal
        (∑ g ∈ validBlockCounts vTilde k M C, (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ))) := by
    calc volume ((vTilde : ℝ) • Y')
        ≤ volume (⋃ g ∈ validBlockCounts vTilde k M C, R_box vTilde k g) := measure_mono hsmul_sub
      _ ≤ ∑ g ∈ validBlockCounts vTilde k M C, volume (R_box vTilde k g) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ g ∈ validBlockCounts vTilde k M C,
            ENNReal.ofReal (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ)) :=
          Finset.sum_le_sum fun g hg ↦ volume_R_box_le g (mem_validBlockCounts_iff.mp hg).2.1
      _ = ENNReal.ofReal (∑ g ∈ validBlockCounts vTilde k M C,
            (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ))) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
  have hsmul_eq : volume ((vTilde : ℝ) • Y') = ENNReal.ofReal ((vTilde : ℝ) ^ k) * volume Y := by
    rw [Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin,
      abs_of_pos (pow_pos hvT_pos_r k), hY_vol_eq]
  rw [hsmul_eq] at h1
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)] at h2
  exact h2

private lemma mem_blockSquarefreeSet_shifted_bounds {Q : Set ℕ} {δ κ c R y C : ℝ} {M k a : ℕ}
    (hQ : HasPrimeDensity Q δ κ) (hlam_ub : ∀ j : ℕ, 1 ≤ j →
      Real.log (lambdaSeq Q δ c j) ≤ (2 : ℝ) ^ ((j : ℝ) + R))
    (hM2 : 2 ≤ M) (hy_ee : Real.exp (Real.exp 1) < y)
    (h4M : 4 * M ≤ thresholdIdx y)
    (hM_bd : (2 : ℝ) ^ (-(M : ℝ) + R) * ((M : ℝ) + 6) ≤ 1 / 8)
    {g : Fin (thresholdIdx y - 2 * M) → ℕ}
    (hg : g ∈ validBlockCounts (thresholdIdx y - 2 * M) k M C)
    (hag : a ∈ blockSquarefreeSet Q δ c ((thresholdIdx y - 2 * M) + M - 1)
      (shiftedBlock M (thresholdIdx y - 2 * M) g)) :
    a ∈ restrictedInts Q ∧ Squarefree a ∧ (a : ℝ) ≤ y ^ ((1 : ℝ) / 8) ∧
      a.primeFactors.card = k := by
  classical
  let v : ℕ := thresholdIdx y
  let vTilde : ℕ := v - 2 * M
  let h : ℕ := vTilde + M - 1
  have hvT_pos : 0 < vTilde := by omega
  have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy_ee
  have hmem := (mem_blockSquarefreeSet_iff hQ.1).mp hag
  have hg' := mem_validBlockCounts_iff.mp hg
  have hcard : a.primeFactors.card = k := by
    rw [card_primeFactors_of_mem_blockSquarefreeSet hQ.1 hag]
    have hsplit : ∑ j ∈ Finset.Icc 1 h, shiftedBlock M vTilde g j =
        ∑ j ∈ Finset.Icc M h, shiftedBlock M vTilde g j := by
      refine (Finset.sum_subset (fun j hj ↦ Finset.mem_Icc.mpr ⟨by
        have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩) ?_).symm
      intro j hj hnot
      have hj' := Finset.mem_Icc.mp hj
      have hlt : j < M := by
        by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)
      exact shiftedBlock_of_not g (by omega)
    rw [hsplit, sum_shiftedBlock hvT_pos g, hg'.2.1]
  have ha_le : (a : ℝ) ≤ y ^ ((1 : ℝ) / 8) := by
    have ha1 : 1 ≤ a := hmem.1.1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hprod_a : a = ∏ p ∈ a.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree hmem.2.1).symm
    have hlog_a : Real.log (a : ℝ) = ∑ p ∈ a.primeFactors, Real.log (p : ℝ) := by
      conv_lhs => rw [hprod_a]
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hpart : a.primeFactors =
        (Finset.Icc M h).biUnion (fun j ↦ a.primeFactors ∩ primeBlockFinset Q δ c j) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_inter, mem_primeBlockFinset_iff]
      constructor
      · intro hp
        obtain ⟨j, hj, hpj⟩ := hmem.2.2.1 p hp
        by_cases hjM : M ≤ j
        · exact ⟨j, Finset.mem_Icc.mpr ⟨hjM, (Finset.mem_Icc.mp hj).2⟩, hp, hpj⟩
        · have hzero : (a.primeFactors ∩ primeBlockFinset Q δ c j).card = 0 := by
            rw [hmem.2.2.2 j hj]
            exact shiftedBlock_of_not g (by omega)
          have hne : (a.primeFactors ∩ primeBlockFinset Q δ c j).Nonempty :=
            ⟨p, Finset.mem_inter.mpr ⟨hp, mem_primeBlockFinset_iff.mpr hpj⟩⟩
          exact absurd (Finset.card_pos.mpr hne) (by omega)
      · rintro ⟨_, _, hp, _⟩; exact hp
    have hdisj_p : Set.PairwiseDisjoint (↑(Finset.Icc M h) : Set ℕ)
        (fun j ↦ a.primeFactors ∩ primeBlockFinset Q δ c j) := fun i _ j _ hij ↦
      (pairwise_disjoint_primeBlockFinset Q δ c hij).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hlog_le : Real.log (a : ℝ) ≤
        ∑ j ∈ Finset.Icc M h, (shiftedBlock M vTilde g j : ℝ) * (2 : ℝ) ^ ((j : ℝ) + R) := by
      rw [hlog_a, hpart, Finset.sum_biUnion hdisj_p]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      have hj1 : 1 ≤ j := by omega
      have hterm : ∀ p ∈ a.primeFactors ∩ primeBlockFinset Q δ c j,
          Real.log (p : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) + R) := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
        have hp_bl := mem_primeBlockFinset_iff.mp (Finset.mem_inter.mp hp).2
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [mem_primeBlock_succ_iff] at hp_bl
        exact (Real.log_le_log (by exact_mod_cast hp_pr.pos) hp_bl.2.2).trans
          (hlam_ub (j' + 1) hj1)
      calc ∑ p ∈ a.primeFactors ∩ primeBlockFinset Q δ c j, Real.log (p : ℝ)
          ≤ ∑ _p ∈ a.primeFactors ∩ primeBlockFinset Q δ c j, (2 : ℝ) ^ ((j : ℝ) + R) :=
            Finset.sum_le_sum hterm
        _ = ((a.primeFactors ∩ primeBlockFinset Q δ c j).card : ℝ) *
              (2 : ℝ) ^ ((j : ℝ) + R) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (shiftedBlock M vTilde g j : ℝ) * (2 : ℝ) ^ ((j : ℝ) + R) := by
            rw [hmem.2.2.2 j (Finset.mem_Icc.mpr ⟨hj1, hj'.2⟩)]
    have hsum_top :
        ∑ j ∈ Finset.Icc M h, (shiftedBlock M vTilde g j : ℝ) * (2 : ℝ) ^ ((j : ℝ) + R) =
        ∑ r ∈ Finset.range vTilde,
          ((g ⟨vTilde - 1 - r, by omega⟩ : ℝ) *
            (2 : ℝ) ^ ((v : ℝ) - (M : ℝ) + R) * (1 / 2 : ℝ) ^ (r + 1)) := by
      refine Finset.sum_nbij (fun j ↦ h - j) (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj; rw [Finset.mem_range]; omega) ?_ ?_ ?_
      · intro j₁ h₁ j₂ h₂ heq
        have hj₁ := Finset.mem_Icc.mp h₁
        have hj₂ := Finset.mem_Icc.mp h₂
        dsimp only at heq; omega
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        exact ⟨h - r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp; omega⟩
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hcond : M ≤ j ∧ j < M + vTilde := ⟨hj'.1, by omega⟩
        have hb_eq : shiftedBlock M vTilde g j = g ⟨vTilde - 1 - (h - j), by omega⟩ := by
          rw [shiftedBlock_of_mem g hcond]
          congr 1
          exact Fin.ext (by dsimp; omega)
        rw [hb_eq, mul_assoc]
        congr 1
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le,
          ← Real.rpow_add two_pos]
        congr 1
        have hv_eq : (j : ℝ) + ((h - j + 1 : ℕ) : ℝ) = (v : ℝ) - (M : ℝ) := by
          have hnat : j + (h - j + 1) + M = v := by omega
          have hcast : (j : ℝ) + ((h - j + 1 : ℕ) : ℝ) + (M : ℝ) = (v : ℝ) := by
            exact_mod_cast hnat
          linarith
        linarith
    have hgeom_bd : ∑ r ∈ Finset.range vTilde,
        ((g ⟨vTilde - 1 - r, by omega⟩ : ℝ) *
          (2 : ℝ) ^ ((v : ℝ) - (M : ℝ) + R) * (1 / 2 : ℝ) ^ (r + 1)) ≤
        (2 : ℝ) ^ ((v : ℝ) - (M : ℝ) + R) * ((M : ℝ) + 6) := by
      have hpull : ∑ r ∈ Finset.range vTilde,
          ((g ⟨vTilde - 1 - r, by omega⟩ : ℝ) *
            (2 : ℝ) ^ ((v : ℝ) - (M : ℝ) + R) * (1 / 2 : ℝ) ^ (r + 1)) =
          (2 : ℝ) ^ ((v : ℝ) - (M : ℝ) + R) *
            ∑ r ∈ Finset.range vTilde,
              (g ⟨vTilde - 1 - r, by omega⟩ : ℝ) * (1 / 2 : ℝ) ^ (r + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hg_right : ∀ r ∈ Finset.range vTilde,
          (g ⟨vTilde - 1 - r, by omega⟩ : ℝ) * (1 / 2 : ℝ) ^ (r + 1) ≤
            (M : ℝ) * (1 / 2 : ℝ) ^ (r + 1) +
              (((r + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (r + 1) := by
        intro r hr
        have hr' : r < vTilde := Finset.mem_range.mp hr
        have hgr := (hg'.2.2.1 ⟨r, hr'⟩).2
        have hgr' : (g ⟨vTilde - 1 - r, by omega⟩ : ℝ) ≤ (M : ℝ) + ((r + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast hgr
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) := by positivity
        nlinarith
      calc ∑ r ∈ Finset.range vTilde,
              (g ⟨vTilde - 1 - r, by omega⟩ : ℝ) * (1 / 2 : ℝ) ^ (r + 1)
          ≤ ∑ r ∈ Finset.range vTilde,
              ((M : ℝ) * (1 / 2 : ℝ) ^ (r + 1) +
                (((r + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (r + 1)) :=
            Finset.sum_le_sum hg_right
        _ = (M : ℝ) * (∑ r ∈ Finset.range vTilde, (1 / 2 : ℝ) ^ (r + 1)) +
              ∑ r ∈ Finset.range vTilde, (((r + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (r + 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (M : ℝ) * 1 + 6 :=
            add_le_add (mul_le_mul_of_nonneg_left (sum_half_pow_succ_le_one vTilde)
              (Nat.cast_nonneg _)) (sum_sq_mul_half_pow_succ_le_six vTilde)
        _ = (M : ℝ) + 6 := by ring
    have hlog_final : Real.log (a : ℝ) ≤ ((1 : ℝ) / 8) * Real.log y := by
      have hsplit : (2 : ℝ) ^ ((v : ℝ) - (M : ℝ) + R) =
          (2 : ℝ) ^ (-(M : ℝ) + R) * (2 : ℝ) ^ (v : ℝ) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      calc Real.log (a : ℝ)
          ≤ (2 : ℝ) ^ ((v : ℝ) - (M : ℝ) + R) * ((M : ℝ) + 6) :=
            hlog_le.trans (by rw [hsum_top]; exact hgeom_bd)
        _ = ((2 : ℝ) ^ (-(M : ℝ) + R) * ((M : ℝ) + 6)) * (2 : ℝ) ^ (v : ℝ) := by
            rw [hsplit]; ring
        _ ≤ (1 / 8 : ℝ) * Real.log y :=
            mul_le_mul hM_bd (two_rpow_thresholdIdx_le_log hy_ee) (by positivity) (by norm_num)
    rw [← Real.exp_log ha_pos, Real.rpow_def_of_pos hy_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  exact ⟨hmem.1, hmem.2.1, ha_le, hcard⟩

/-! ### Lemma 3.6: From `∑ L(a) / a` to `Vol(lowerBarrierRegion)` -/

/-- **Lemma 3.6**: for `0 < c ≤ 1/10` and `κ ≥ 2`, there exists
`M₀ ≥ 2` such that for all `M ≥ M₀` there exist `y₀ > exp(exp 1)` and `C₁ > 0` for which every
prime set `Q` with `HasPrimeDensity Q δ κ`, `c ≤ δ`, every `y > y₀`, `C > 2`, and every
`M + 1 ≤ k ≤ thresholdIdx y`, admits a finite set `A` of squarefree integers in `S_Q ∩ [1, y^(1/8)]`
with `ω(a) = k` whose weighted propinquity sum `∑_{a ∈ A} L(a) / a` dominates
`C₁ (2 v δ log 2)^k Vol(Y_k(ṽ, C)) / 2^C`. -/
theorem exists_restricted_propinquity_ge_volume_lowerBarrierRegion {c κ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ {M : ℕ}, M₀ ≤ M →
      ∃ y₀ C₁ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧
        ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
          ∀ {y C : ℝ}, y₀ < y → 2 < C →
            let v := thresholdIdx y
            let vTilde := v - 2 * M
            2 * M < v ∧ ∀ {k : ℕ}, M + 1 ≤ k → k ≤ v →
              ∃ A : Finset ℕ,
                (∀ a ∈ A, a ∈ restrictedInts Q ∧ Squarefree a ∧
                  (a : ℝ) ≤ y ^ ((1 : ℝ) / 8) ∧ a.primeFactors.card = k) ∧
                C₁ * (2 * (v : ℝ) * δ * Real.log 2) ^ k *
                    ((volume (lowerBarrierRegion k M (vTilde : ℝ) C)).toReal / (2 : ℝ) ^ C) ≤
                  ∑ a ∈ A, divisorPropinquity a / (a : ℝ) := by
  classical
  obtain ⟨R, _, hlam⟩ := exists_log_lambdaSeq_bounds hc0 hc1 hκ
  obtain ⟨M₁, hM₁2, C₃, hC₃, hL_lb⟩ := exists_blockSquarefree_divisorPropinquity_lower hc0 hc1 hκ
  obtain ⟨M₂, _, hM₂_bd⟩ := exists_M0_two_rpow_mul_le R
  let M₀ : ℕ := max M₁ M₂
  refine ⟨M₀, le_trans hM₁2 (le_max_left _ _), fun {M} hM ↦ ?_⟩
  have hM₁ : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM₂ : M₂ ≤ M := le_trans (le_max_right _ _) hM
  have hM2 : 2 ≤ M := le_trans hM₁2 hM₁
  let y₀ : ℝ := max (Real.exp (Real.exp 1) + 1)
    (Real.exp (Real.exp (((4 * M : ℕ) : ℝ) * Real.log 2)))
  let B₀ : ℝ := 1 + 16 * (20 : ℝ) ^ 7
  let C₁ : ℝ := (C₃ / B₀) * Real.exp (-4 * (M : ℝ))
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨y₀, C₁, lt_of_lt_of_le (by linarith) (le_max_left _ _), hC₁_pos,
    fun {Q δ} hQ hcδ {y C} hy hC ↦ ?_⟩
  have hy_ee : Real.exp (Real.exp 1) < y :=
    lt_trans (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hy
  have hv_ge4M : 4 * M ≤ thresholdIdx y :=
    thresholdIdx_ge_of_exp_exp (lt_of_le_of_lt (le_max_right _ _) hy)
  set v : ℕ := thresholdIdx y
  set vTilde : ℕ := v - 2 * M
  have h2Mv : 2 * M < v := by omega
  refine ⟨h2Mv, fun {k} _ hkv ↦ ?_⟩
  have hvT_pos : 0 < vTilde := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ : 0 < δ := hQ.2.1
  let h : ℕ := vTilde + M - 1
  have hMh : M ≤ h := by omega
  let G_set : Finset (Fin vTilde → ℕ) := validBlockCounts vTilde k M C
  let A : Finset ℕ := G_set.biUnion fun g ↦ blockSquarefreeSet Q δ c h (shiftedBlock M vTilde g)
  have hA_mem : ∀ a ∈ A, a ∈ restrictedInts Q ∧ Squarefree a ∧
      (a : ℝ) ≤ y ^ ((1 : ℝ) / 8) ∧ a.primeFactors.card = k := by
    intro a ha
    obtain ⟨g, hg, hag⟩ := Finset.mem_biUnion.mp ha
    exact mem_blockSquarefreeSet_shifted_bounds hQ (fun j hj ↦ (hlam hQ hcδ j hj).2)
      hM2 hy_ee hv_ge4M (hM₂_bd M hM₂) hg hag
  have hdisj_G : Set.PairwiseDisjoint (↑G_set : Set (Fin vTilde → ℕ))
      (fun g ↦ blockSquarefreeSet Q δ c h (shiftedBlock M vTilde g)) := by
    intro g₁ _ g₂ _ hne
    have hex : ∃ i : Fin vTilde, g₁ i ≠ g₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine disjoint_blockSquarefreeSet hQ.1
      ⟨M + i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [shiftedBlock_add g₁ i, shiftedBlock_add g₂ i]
    exact hi
  have hsum_A : ∑ a ∈ A, divisorPropinquity a / (a : ℝ) =
      ∑ g ∈ G_set, ∑ a ∈ blockSquarefreeSet Q δ c h (shiftedBlock M vTilde g),
        divisorPropinquity a / (a : ℝ) := Finset.sum_biUnion hdisj_G
  have hinner_lb : ∀ g ∈ G_set,
      (C₃ / B₀) * ((2 * δ * Real.log 2) ^ k / (2 : ℝ) ^ C) *
          (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ)) ≤
        ∑ a ∈ blockSquarefreeSet Q δ c h (shiftedBlock M vTilde g),
          divisorPropinquity a / (a : ℝ) := by
    intro g hg
    have hg' := mem_validBlockCounts_iff.mp hg
    have hb0 : ∀ j < M, shiftedBlock M vTilde g j = 0 := fun j hj ↦
      shiftedBlock_of_not g (by omega)
    have hbsq : ∀ j ∈ Finset.Icc M h, shiftedBlock M vTilde g j ≤ j ^ 2 + j := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hcond : M ≤ j ∧ j < M + vTilde := ⟨hj'.1, by omega⟩
      rw [shiftedBlock_of_mem g hcond]
      have h1 := (hg'.2.2.1 ⟨j - M, by omega⟩).1
      dsimp only at h1
      have h2 : M + (j - M + 1) ^ 2 ≤ j ^ 2 + j := by
        set u := j - M
        have hj_eq : j = M + u := by omega
        rw [hj_eq]
        nlinarith
      exact h1.trans h2
    have hcs := hL_lb hQ hcδ M h (shiftedBlock M vTilde g) hM₁ hMh hb0 hbsq
    rw [sum_shiftedBlock hvT_pos g, hg'.2.1, prod_factorial_shiftedBlock hvT_pos g] at hcs
    have hS_le : 1 + ∑ j ∈ Finset.Icc M h,
        (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, shiftedBlock M vTilde g i : ℕ) : ℝ)) ≤
        B₀ * (2 : ℝ) ^ C := by
      rw [sum_two_rpow_shiftedBlock hvT_pos g]
      have hbd := sum_two_rpow_barrier_le hM2 g hg'.2.1 hg'.2.2.2
      have h1C : (1 : ℝ) ≤ (2 : ℝ) ^ C := by
        rw [← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      dsimp only [B₀]
      linarith
    have hS_pos : 0 < 1 + ∑ j ∈ Finset.Icc M h,
        (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, shiftedBlock M vTilde g i : ℕ) : ℝ)) := by
      have : 0 ≤ ∑ j ∈ Finset.Icc M h,
          (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, shiftedBlock M vTilde g i : ℕ) : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hinv : (B₀ * (2 : ℝ) ^ C)⁻¹ ≤
        (1 + ∑ j ∈ Finset.Icc M h,
          (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, shiftedBlock M vTilde g i : ℕ) : ℝ)))⁻¹ :=
      inv_anti₀ hS_pos hS_le
    refine le_trans ?_ hcs
    have hfac_pos : (0 : ℝ) < ∏ i : Fin vTilde, ((g i).factorial : ℝ) :=
      Finset.prod_pos fun i _ ↦ by exact_mod_cast Nat.factorial_pos (g i)
    calc (C₃ / B₀) * ((2 * δ * Real.log 2) ^ k / (2 : ℝ) ^ C) *
            (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ))
        = C₃ * ((2 * δ * Real.log 2) ^ k / ∏ i : Fin vTilde, ((g i).factorial : ℝ)) *
            (B₀ * (2 : ℝ) ^ C)⁻¹ := by
          field_simp [hB₀_pos.ne', hfac_pos.ne', (Real.rpow_pos_of_pos two_pos C).ne']
      _ ≤ C₃ * ((2 * δ * Real.log 2) ^ k / ∏ i : Fin vTilde, ((g i).factorial : ℝ)) *
            (1 + ∑ j ∈ Finset.Icc M h,
              (2 : ℝ) ^ (-(j : ℝ) +
                ((∑ i ∈ Finset.Icc M j, shiftedBlock M vTilde g i : ℕ) : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
  have hvol_ineq := volume_lowerBarrierRegion_le_sum_inv_factorial (M := M) (k := k) hvT_pos hC
  have hv_pow_le := pow_vTilde_ge_exp_neg_four_mul hv_ge4M hkv
  refine ⟨A, hA_mem, ?_⟩
  rw [hsum_A]
  have hsum_G : (C₃ / B₀) * ((2 * δ * Real.log 2) ^ k / (2 : ℝ) ^ C) *
      ∑ g ∈ G_set, (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ)) ≤
      ∑ g ∈ G_set, ∑ a ∈ blockSquarefreeSet Q δ c h (shiftedBlock M vTilde g),
        divisorPropinquity a / (a : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hinner_lb
  refine le_trans ?_ hsum_G
  have hstep1 :
      Real.exp (-4 * (M : ℝ)) * (v : ℝ) ^ k *
          (volume (lowerBarrierRegion k M (vTilde : ℝ) C)).toReal ≤
        ∑ g ∈ G_set, (1 / ∏ i : Fin vTilde, ((g i).factorial : ℝ)) :=
    (mul_le_mul_of_nonneg_right hv_pow_le ENNReal.toReal_nonneg).trans hvol_ineq
  have hstep2 := mul_le_mul_of_nonneg_left hstep1
    (show 0 ≤ (C₃ / B₀) * ((2 * δ * Real.log 2) ^ k / (2 : ℝ) ^ C) by positivity)
  refine le_trans ?_ hstep2
  apply le_of_eq
  have hpow_mul :
      (2 * (v : ℝ) * δ * Real.log 2) ^ k = (v : ℝ) ^ k * (2 * δ * Real.log 2) ^ k := by
    rw [show (2 * (v : ℝ) * δ * Real.log 2 : ℝ) = (v : ℝ) * (2 * δ * Real.log 2) by ring, mul_pow]
  dsimp only [C₁]
  rw [hpow_mul]
  ring

end Papers.arxiv_2603_19212
