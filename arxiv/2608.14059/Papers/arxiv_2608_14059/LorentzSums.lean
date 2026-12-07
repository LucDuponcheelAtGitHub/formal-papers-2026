module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Sharp refined-direction Kakeya estimates in finite Heisenberg groups",
   arXiv:2608.14059v1, https://arxiv.org/abs/2608.14059v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_14059.PhaseGeometry

import Mathlib.Analysis.MeanInequalities

/-!
# Discrete Lorentz Embedding and Hardy Partial-Sum Inequalities

This module establishes the finite-sequence discrete Lorentz $\ell^{q, p} \hookrightarrow \ell^q$
embedding, positive- and negative-exponent Hardy-type partial-sum estimates, and nonincreasing
rearrangement head/tail cutoff bounds for $\ell^p$ spaces under standard Lean axioms.

## Main declarations

- `sum_rpow_le_lorentz_sum`: discrete Lorentz embedding bounding $(\sum_k a_k^s)^{1/s}$ by
  $(\sum_k (k + 1)^{r/s - 1} a_k^r)^{1/r}$ for nonincreasing $a_k \ge 0$ and $0 < r \le s$.
- `exists_sum_rpow_pos_le`, `exists_sum_rpow_neg_ge`: uniform partial-sum bounds
  $\sum_{k+1 \le R} (k+1)^{s-1} \le C R^s$ and $\sum_{k+1 \ge R} (k+1)^{-s-1} \le C R^{-s}$ for
  $s > 0$.
- `head_norm_rpow_le`, `tail_norm_rpow_le`: discrete $K$-functional head ($\ell^{p_1}$) and tail
  ($\ell^{p_0}$) norm bounds along the nonincreasing rearrangement of $|f|$.

## Source correspondence

- Section 2 (`eq:marcinkiewicz-interpolation` Lorentz-space embedding and real-interpolation
  rearrangement machinery): `sum_rpow_le_lorentz_sum`, `exists_sum_rpow_pos_le`,
  `exists_sum_rpow_neg_ge`, `head_norm_rpow_le`, `tail_norm_rpow_le`.
-/

public section

namespace Papers.arxiv_2608_14059

open scoped ENNReal

section LorentzSums

/-- Discrete Lorentz embedding $(\sum_k a_k^s)^{1/s} \le (\sum_k (k + 1)^{r/s - 1} a_k^r)^{1/r}$
for nonincreasing $a_k \ge 0$ and $0 < r \le s$. -/
theorem sum_rpow_le_lorentz_sum {N : ℕ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {a : Fin N → ℝ} (ha : ∀ k, 0 ≤ a k) (hanti : Antitone a) :
    (∑ k : Fin N, a k ^ s) ^ (1 / s) ≤
      (∑ k : Fin N, ((k : ℝ) + 1) ^ (r / s - 1) * a k ^ r) ^ (1 / r) := by
  have hs : 0 < s := hr.trans_le hrs
  set L : ℝ := ∑ j : Fin N, ((j : ℝ) + 1) ^ (r / s - 1) * a j ^ r
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (ha j) _)
  set S : ℝ := L ^ (1 / r)
  have hS_nonneg : 0 ≤ S := Real.rpow_nonneg hL_nonneg _
  have hSr : S ^ r = L := by
    dsimp [S]; rw [← Real.rpow_mul hL_nonneg, one_div_mul_cancel hr.ne', Real.rpow_one]
  have hexp_nonpos : r / s - 1 ≤ 0 := sub_nonpos.mpr (div_le_one_of_le₀ hrs hs.le)
  have hpt : ∀ k : Fin N, ((k : ℝ) + 1) ^ (1 / s) * a k ≤ S := fun k ↦ by
    have hcard_sum : ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ (r / s - 1) * a k ^ r) ≤ L := by
      calc
        ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ (r / s - 1) * a k ^ r)
          = ∑ _j ∈ Finset.Iic k, ((k : ℝ) + 1) ^ (r / s - 1) * a k ^ r := by
              rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ j ∈ Finset.Iic k, ((j : ℝ) + 1) ^ (r / s - 1) * a j ^ r := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjk : j ≤ k := Finset.mem_Iic.mp hj
              have hjk_real : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by
                exact_mod_cast Nat.add_le_add_right hjk 1
              exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hjk_real hexp_nonpos)
                (Real.rpow_le_rpow (ha k) (hanti hjk) hr.le)
                (Real.rpow_nonneg (ha k) _) (Real.rpow_nonneg (by positivity) _)
        _ ≤ L := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
              mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (ha j) _)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hbase : ((k : ℝ) + 1) ^ (r / s) * a k ^ r ≤ S ^ r := by
      rw [hSr]; refine (le_of_eq ?_).trans hcard_sum
      rw [← mul_assoc]; congr 1
      rw [← Real.rpow_one_add' hk_pos.le (by linarith [div_pos hr hs])]; congr 1; ring
    calc
      ((k : ℝ) + 1) ^ (1 / s) * a k
        = (((k : ℝ) + 1) ^ (r / s) * a k ^ r) ^ (1 / r) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg (ha k) _),
              ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul (ha k), mul_one_div_cancel hr.ne',
              Real.rpow_one]
            congr 2; field_simp [hr.ne']
      _ ≤ (S ^ r) ^ (1 / r) := Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg (ha k) _))
            hbase (by positivity)
      _ = S := by rw [← Real.rpow_mul hS_nonneg, mul_one_div_cancel hr.ne', Real.rpow_one]
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have ha0 : ∀ k : Fin N, a k = 0 := fun k ↦
      le_antisymm (nonpos_of_mul_nonpos_right ((hpt k).trans_eq hS0.symm)
        (Real.rpow_pos_of_pos (by positivity) _)) (ha k)
    have hlhs : (∑ k : Fin N, a k ^ s) ^ (1 / s) = 0 := by
      simp [ha0, Real.zero_rpow hs.ne', Real.zero_rpow (inv_ne_zero hs.ne')]
    rw [hlhs, ← hS0]
  · have hsum_s : ∑ k : Fin N, a k ^ s ≤ S ^ s := by
      calc
        ∑ k : Fin N, a k ^ s
          ≤ ∑ k : Fin N, S ^ (s - r) * (((k : ℝ) + 1) ^ (r / s - 1) * a k ^ r) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rcases eq_or_lt_of_le (ha k) with hk0 | hk_pos
              · rw [← hk0, Real.zero_rpow hs.ne']; positivity
              · have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                have hpow := Real.rpow_le_rpow
                  (mul_nonneg (Real.rpow_nonneg hk1_pos.le _) hk_pos.le)
                  (hpt k) (sub_nonneg.mpr hrs)
                rw [Real.mul_rpow (Real.rpow_nonneg hk1_pos.le _) hk_pos.le,
                  ← Real.rpow_mul hk1_pos.le] at hpow
                have hmul := mul_le_mul_of_nonneg_right hpow
                  (mul_nonneg (Real.rpow_nonneg hk1_pos.le (r / s - 1))
                    (Real.rpow_nonneg hk_pos.le r))
                have h1 :
                    ((k : ℝ) + 1) ^ (1 / s * (s - r)) * ((k : ℝ) + 1) ^ (r / s - 1) = 1 := by
                  rw [← Real.rpow_add hk1_pos]
                  convert Real.rpow_zero ((k : ℝ) + 1) using 2
                  field_simp [hs.ne']; ring
                have h2 : a k ^ (s - r) * a k ^ r = a k ^ s := by
                  rw [← Real.rpow_add hk_pos, sub_add_cancel]
                have heq : (((k : ℝ) + 1) ^ (1 / s * (s - r)) * a k ^ (s - r)) *
                    (((k : ℝ) + 1) ^ (r / s - 1) * a k ^ r) = a k ^ s := by
                  calc
                    (((k : ℝ) + 1) ^ (1 / s * (s - r)) * a k ^ (s - r)) *
                        (((k : ℝ) + 1) ^ (r / s - 1) * a k ^ r)
                      = (((k : ℝ) + 1) ^ (1 / s * (s - r)) * ((k : ℝ) + 1) ^ (r / s - 1)) *
                          (a k ^ (s - r) * a k ^ r) := by ring
                    _ = a k ^ s := by rw [h1, h2, one_mul]
                exact heq ▸ hmul
        _ = S ^ (s - r) * L := by rw [← Finset.mul_sum]
        _ = S ^ s := by rw [← hSr, ← Real.rpow_add hS_pos, sub_add_cancel]
    calc
      (∑ k : Fin N, a k ^ s) ^ (1 / s)
        ≤ (S ^ s) ^ (1 / s) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha k) _) hsum_s (by positivity)
      _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hs.ne', Real.rpow_one]

private def finSuccEmb (N : ℕ) : Fin N ↪ ℕ :=
  ⟨fun k ↦ (k : ℕ) + 1, fun _ _ hab ↦ Fin.ext (Nat.add_right_cancel hab)⟩

private lemma finSuccEmb_apply {N : ℕ} (k : Fin N) : finSuccEmb N k = (k : ℕ) + 1 := rfl

/-- Positive-exponent partial-sum bound $\sum_{k+1 \le R} (k + 1)^{s - 1} \le C R^s$ for
$s > 0$ and $R > 0$. -/
theorem exists_sum_rpow_pos_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {R : ℝ}, 0 < R →
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R),
        ((k : ℕ) + 1 : ℝ) ^ (s - 1) ≤ C * R ^ s := by
  rcases lt_or_ge s 1 with hs1 | hs1
  · obtain ⟨C, hC, hsum⟩ := exists_sum_rpow_neg_le_rpow (sub_pos.mpr hs1) (by linarith : 1 - s < 1)
    refine ⟨C, hC, fun N R hR ↦ ?_⟩
    rcases lt_or_ge R 1 with hR1 | hR1
    · have hemp : Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _
        have hk1 : (1 : ℝ) ≤ ((k : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 (k : ℕ)
        linarith
      rw [hemp, Finset.sum_empty]; positivity
    · set M : ℕ := ⌊R⌋₊
      have hM1 : 1 ≤ M := (Nat.le_floor_iff hR.le).mpr (by exact_mod_cast hR1)
      have hMR : (M : ℝ) ≤ R := Nat.floor_le hR.le
      have hsub :
          (Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R)).map (finSuccEmb N) ⊆
            Finset.Icc 1 M := by
        intro j hj; rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _,
          (Nat.le_floor_iff hR.le).mpr (by exact_mod_cast (Finset.mem_filter.mp hk).2)⟩
      calc
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R),
            ((k : ℕ) + 1 : ℝ) ^ (s - 1)
          = ∑ j ∈ (Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R)).map (finSuccEmb N),
              (j : ℝ) ^ (-(1 - s)) := by
              rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [finSuccEmb_apply, Nat.cast_add, Nat.cast_one]; congr 1; ring
        _ ≤ ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ (-(1 - s)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
                Real.rpow_nonneg (Nat.cast_nonneg j) _
        _ ≤ C * (M : ℝ) ^ (1 - (1 - s)) := hsum M hM1
        _ = C * (M : ℝ) ^ s := by ring_nf
        _ ≤ C * R ^ s := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg M) hMR hs.le) hC.le
  · refine ⟨1, zero_lt_one, fun N R hR ↦ ?_⟩
    rw [one_mul]
    rcases lt_or_ge R 1 with hR1 | hR1
    · have hemp : Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _
        have hk1 : (1 : ℝ) ≤ ((k : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 (k : ℕ)
        linarith
      rw [hemp, Finset.sum_empty]; positivity
    · set M : ℕ := ⌊R⌋₊
      have hMR : (M : ℝ) ≤ R := Nat.floor_le hR.le
      have hsub :
          (Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R)).map (finSuccEmb N) ⊆
            Finset.Icc 1 M := by
        intro j hj; rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _,
          (Nat.le_floor_iff hR.le).mpr (by exact_mod_cast (Finset.mem_filter.mp hk).2)⟩
      calc
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R),
            ((k : ℕ) + 1 : ℝ) ^ (s - 1)
          = ∑ j ∈ (Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R)).map (finSuccEmb N),
              (j : ℝ) ^ (s - 1) := by
              rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [finSuccEmb_apply, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ (s - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
                Real.rpow_nonneg (Nat.cast_nonneg j) _
        _ ≤ ∑ _j ∈ Finset.Icc 1 M, R ^ (s - 1) := Finset.sum_le_sum fun j hj ↦
              Real.rpow_le_rpow (Nat.cast_nonneg j)
                ((Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans hMR) (sub_nonneg.mpr hs1)
        _ = ((Finset.Icc 1 M).card : ℝ) * R ^ (s - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ R * R ^ (s - 1) := by
              have hcard : (Finset.Icc 1 M).card ≤ M := by simp [Nat.card_Icc]
              exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hMR)
                (Real.rpow_nonneg hR.le _)
        _ = R ^ s := by
              rw [← Real.rpow_one_add' hR.le (by linarith : 1 + (s - 1) ≠ 0)]; congr 1; ring

private lemma telescoping_rpow_neg_step {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : 2 ≤ j) :
    s * (j : ℝ) ^ (-s - 1) ≤ ((j - 1 : ℕ) : ℝ) ^ (-s) - (j : ℝ) ^ (-s) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by lia : 0 < j)
  have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < j - 1)
  have hj1_le : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
  have hcast_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by lia : 1 ≤ j), Nat.cast_one]
  rcases le_or_gt s 1 with hs1 | hs1
  · have hx : -1 ≤ -(1 / (j : ℝ)) := by
      have h1j : 1 / (j : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (by lia : 1 ≤ j)) hj_pos.le
      linarith
    have hbern := rpow_one_add_le_one_add_mul_self hx hs.le hs1
    have hbase : 1 + -(1 / (j : ℝ)) = ((j - 1 : ℕ) : ℝ) / (j : ℝ) := by
      rw [hcast_sub, ← sub_eq_add_neg, one_sub_div hj_pos.ne']
    rw [hbase, Real.div_rpow hj1_pos.le hj_pos.le] at hbern
    have hmul := mul_le_mul_of_nonneg_right hbern (Real.rpow_nonneg hj1_pos.le (-s))
    have hcancel : ((j - 1 : ℕ) : ℝ) ^ s / (j : ℝ) ^ s * ((j - 1 : ℕ) : ℝ) ^ (-s) =
        (j : ℝ) ^ (-s) := by
      rw [div_eq_mul_inv, mul_comm (((j - 1 : ℕ) : ℝ) ^ s), mul_assoc,
        ← Real.rpow_add hj1_pos, add_neg_cancel, Real.rpow_zero, mul_one,
        ← Real.rpow_neg hj_pos.le]
    have hrhs_eq : (1 + s * -(1 / (j : ℝ))) * ((j - 1 : ℕ) : ℝ) ^ (-s) =
        ((j - 1 : ℕ) : ℝ) ^ (-s) - (s / (j : ℝ)) * ((j - 1 : ℕ) : ℝ) ^ (-s) := by ring
    rw [hcancel, hrhs_eq] at hmul
    have hmono : (j : ℝ) ^ (-s) ≤ ((j - 1 : ℕ) : ℝ) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hj1_pos hj1_le (neg_nonpos.mpr hs.le)
    have hterm : s * (j : ℝ) ^ (-s - 1) ≤ (s / (j : ℝ)) * ((j - 1 : ℕ) : ℝ) ^ (-s) := by
      have hexp : (j : ℝ) ^ (-s - 1) = (1 / (j : ℝ)) * (j : ℝ) ^ (-s) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hj_pos]; congr 1; ring
      rw [hexp, ← mul_assoc, mul_one_div]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    linarith
  · set x : ℝ := 1 / ((j - 1 : ℕ) : ℝ)
    have hx_nonneg : 0 ≤ x := by positivity
    have hbern := rpow_one_add_le_one_add_mul_self (s := s * x)
      (by linarith [mul_nonneg hs.le hx_nonneg])
      (by positivity : 0 ≤ 1 / s) (div_le_one_of_le₀ hs1.le hs.le)
    rw [← mul_assoc, one_div_mul_cancel hs.ne', one_mul] at hbern
    have hpow := Real.rpow_le_rpow (by positivity) hbern hs.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] at hpow
    have hbase : 1 + x = (j : ℝ) / ((j - 1 : ℕ) : ℝ) := by
      dsimp [x]; rw [one_add_div hj1_pos.ne', hcast_sub, sub_add_cancel]
    rw [hbase, Real.div_rpow hj_pos.le hj1_pos.le] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hj_pos.le (-s))
    have hcancel : (j : ℝ) ^ s / ((j - 1 : ℕ) : ℝ) ^ s * (j : ℝ) ^ (-s) =
        ((j - 1 : ℕ) : ℝ) ^ (-s) := by
      rw [div_eq_mul_inv, mul_right_comm, ← Real.rpow_add hj_pos, add_neg_cancel, Real.rpow_zero,
        one_mul, ← Real.rpow_neg hj1_pos.le]
    rw [hcancel, add_mul, one_mul] at hmul
    have hterm : s * (j : ℝ) ^ (-s - 1) ≤ s * x * (j : ℝ) ^ (-s) := by
      have hexp : (j : ℝ) ^ (-s - 1) = (1 / (j : ℝ)) * (j : ℝ) ^ (-s) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hj_pos]; congr 1; ring
      rw [hexp, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hj1_pos hj1_le) hs.le)
        (Real.rpow_nonneg hj_pos.le _)
    linarith

private lemma sum_Icc_rpow_neg_le {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    ∑ j ∈ Finset.Icc m N, (j : ℝ) ^ (-s - 1) ≤ (1 / s) * ((m - 1 : ℕ) : ℝ) ^ (-s) := by
  rcases lt_or_ge N m with hNm | hNm
  · rw [Finset.Icc_eq_empty (by lia), Finset.sum_empty]; positivity
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNm
    have htel : ∑ j ∈ Finset.Icc m (m + d), s * (j : ℝ) ^ (-s - 1) ≤
        ((m - 1 : ℕ) : ℝ) ^ (-s) - ((m + d : ℕ) : ℝ) ^ (-s) := by
      induction d with
      | zero =>
        simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
        exact telescoping_rpow_neg_step hs hm
      | succ k ih =>
        have hIcc : Finset.Icc m (m + (k + 1)) =
            insert (m + k + 1) (Finset.Icc m (m + k)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
        have hnotMem : m + k + 1 ∉ Finset.Icc m (m + k) := by simp only [Finset.mem_Icc]; lia
        rw [hIcc, Finset.sum_insert hnotMem]
        have hstep := telescoping_rpow_neg_step hs (j := m + k + 1) (by lia)
        have hsub_eq : (m + k + 1 - 1 : ℕ) = m + k := by lia
        have hadd_eq : (m + (k + 1) : ℕ) = m + k + 1 := by lia
        rw [hsub_eq] at hstep; rw [hadd_eq]
        linarith [ih (Nat.le_add_right m k)]
    rw [← Finset.mul_sum] at htel
    rw [one_div, le_inv_mul_iff₀ hs]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (m + d)) (-s)]

/-- Negative-exponent tail-sum bound $\sum_{k+1 \ge R} (k + 1)^{-s - 1} \le C R^{-s}$ for
$s > 0$ and $R > 0$. -/
theorem exists_sum_rpow_neg_ge {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {R : ℝ}, 0 < R →
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ)),
        ((k : ℕ) + 1 : ℝ) ^ (-s - 1) ≤ C * R ^ (-s) := by
  refine ⟨(1 + 1 / s) * (2 : ℝ) ^ s, by positivity, fun N R hR ↦ ?_⟩
  rcases le_or_gt R 2 with hR2 | hR2
  · have hsub :
        (Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ))).map (finSuccEmb N) ⊆
          insert 1 (Finset.Icc 2 N) := by
      intro j hj; rcases Finset.mem_map.mp hj with ⟨k, _, rfl⟩
      rw [finSuccEmb_apply, Finset.mem_insert, Finset.mem_Icc]
      have hk := k.isLt; lia
    have hnotMem : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
    have hbound1 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ)),
        ((k : ℕ) + 1 : ℝ) ^ (-s - 1) ≤ 1 + 1 / s := by
      calc
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ)),
            ((k : ℕ) + 1 : ℝ) ^ (-s - 1)
          = ∑ j ∈ (Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ))).map (finSuccEmb N),
              (j : ℝ) ^ (-s - 1) := by
              rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [finSuccEmb_apply, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ j ∈ insert 1 (Finset.Icc 2 N), (j : ℝ) ^ (-s - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
                Real.rpow_nonneg (Nat.cast_nonneg j) _
        _ = 1 + ∑ j ∈ Finset.Icc 2 N, (j : ℝ) ^ (-s - 1) := by
              rw [Finset.sum_insert hnotMem, Nat.cast_one, Real.one_rpow]
        _ ≤ 1 + 1 / s := by
              have h2 := sum_Icc_rpow_neg_le hs (le_refl 2) N
              have h21 : (2 - 1 : ℕ) = 1 := rfl
              rw [h21, Nat.cast_one, Real.one_rpow, mul_one] at h2
              linarith
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ s * R ^ (-s) := by
      have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hR zero_lt_two)
        (div_le_one_of_le₀ hR2 zero_le_two) (neg_nonpos.mpr hs.le)
      rw [Real.one_rpow, Real.div_rpow hR.le zero_le_two, div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two, neg_neg, mul_comm] at hpow
      exact hpow
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ)),
          ((k : ℕ) + 1 : ℝ) ^ (-s - 1)
        ≤ (1 + 1 / s) * 1 := by linarith
      _ ≤ (1 + 1 / s) * ((2 : ℝ) ^ s * R ^ (-s)) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (1 + 1 / s) * (2 : ℝ) ^ s * R ^ (-s) := by ring
  · set m : ℕ := ⌈R⌉₊
    have hm2 : 2 ≤ m := by have := Nat.lt_ceil.mpr (by exact_mod_cast hR2 : (2 : ℝ) < R); lia
    have hsub :
        (Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ))).map (finSuccEmb N) ⊆
          Finset.Icc m N := by
      intro j hj; rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
      rw [finSuccEmb_apply]
      refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by exact_mod_cast (Finset.mem_filter.mp hk).2),
        ?_⟩
      have hk_lt := k.isLt; lia
    have hm1_gt : R / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
      have hRm : R ≤ (m : ℝ) := Nat.le_ceil R
      rw [Nat.cast_sub (by lia : 1 ≤ m), Nat.cast_one]; linarith
    have hm1_pow : ((m - 1 : ℕ) : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * R ^ (-s) := by
      have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hR zero_lt_two) hm1_gt
        (neg_nonpos.mpr hs.le)
      rw [Real.div_rpow hR.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
        neg_neg, mul_comm] at hpow
      exact hpow
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ)),
          ((k : ℕ) + 1 : ℝ) ^ (-s - 1)
        = ∑ j ∈ (Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ))).map (finSuccEmb N),
            (j : ℝ) ^ (-s - 1) := by
            rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [finSuccEmb_apply, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.Icc m N, (j : ℝ) ^ (-s - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
              Real.rpow_nonneg (Nat.cast_nonneg j) _
      _ ≤ (1 / s) * ((m - 1 : ℕ) : ℝ) ^ (-s) := sum_Icc_rpow_neg_le hs hm2 N
      _ ≤ (1 + 1 / s) * ((2 : ℝ) ^ s * R ^ (-s)) :=
            mul_le_mul (by linarith) hm1_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (by positivity)
      _ = (1 + 1 / s) * (2 : ℝ) ^ s * R ^ (-s) := by ring


/-- Discrete $K$-functional head cutoff bound in $\ell^{p_1}$ along the nonincreasing
rearrangement of $|f|$ when $1/p < 1/p_1$. -/
theorem head_norm_rpow_le {p₁ p : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hlt : (p⁻¹).toReal < (p₁⁻¹).toReal) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {α : Type*} [Fintype α] (f : α → ℂ) {R : ℝ}, 0 < R →
      let eX := nonincreasingEnum (fun x : α ↦ ‖f x‖)
      let δ₁ := p.toReal * ((p₁⁻¹).toReal - (p⁻¹).toReal) / 2
      ‖WithLp.toLp p₁ (fun x : α ↦ if ((eX.symm x : ℕ) + 1 : ℝ) ≤ R then f x else 0)‖ ^
          p.toReal ≤
        C₁ * R ^ δ₁ *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card α) ↦ ((i : ℕ) + 1 : ℝ) ≤ R),
            ((i : ℕ) + 1 : ℝ) ^ δ₁ * ‖f (eX i)‖ ^ p.toReal := by
  have : Fact (1 ≤ p₁) := ⟨hp₁⟩
  have hp₁_top : p₁ ≠ ∞ := by
    rintro rfl; simp only [ENNReal.inv_top, ENNReal.toReal_zero] at hlt
    exact not_lt_of_ge ENNReal.toReal_nonneg hlt
  set r : ℝ := p.toReal
  set r₁ : ℝ := p₁.toReal
  have hr : 0 < r := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hr₁ : 0 < r₁ := ENNReal.toReal_pos (zero_lt_one.trans_le hp₁).ne' hp₁_top
  have hinv_p : (p⁻¹).toReal = 1 / r := by rw [ENNReal.toReal_inv, one_div]
  have hinv_p₁ : (p₁⁻¹).toReal = 1 / r₁ := by rw [ENNReal.toReal_inv, one_div]
  have hr₁_lt : r₁ < r := (one_div_lt_one_div hr hr₁).mp (by rwa [← hinv_p, ← hinv_p₁])
  set u : ℝ := r / r₁
  have hu1 : 1 < u := (one_lt_div hr₁).mpr hr₁_lt
  set u' : ℝ := u.conjExponent
  have hu_conj : u.HolderConjugate u' := Real.HolderConjugate.conjExponent hu1
  have hu'_pos : 0 < u' := zero_lt_one.trans hu_conj.symm.lt
  have huu' : u / u' = r * ((p₁⁻¹).toReal - (p⁻¹).toReal) := by
    have h1 := hu_conj.inv_add_inv_eq_one
    have hu'_inv : u'⁻¹ = 1 - r₁ / r := by
      have : u⁻¹ = r₁ / r := by dsimp [u]; rw [inv_div]
      linarith
    rw [div_eq_mul_inv, hu'_inv, hinv_p₁, hinv_p]
    dsimp [u]; field_simp [hr.ne', hr₁.ne']
  set δ₁ : ℝ := r * ((p₁⁻¹).toReal - (p⁻¹).toReal) / 2
  have hδ₁_eq : δ₁ = (u / u') / 2 := by dsimp [δ₁]; rw [huu']
  set η : ℝ := 1 / (2 * u')
  obtain ⟨C_half, hC_half, hsum_half⟩ := exists_sum_rpow_pos_le (s := (1 : ℝ) / 2) (by norm_num)
  refine ⟨C_half ^ (u / u'), by positivity, fun {α} _ f R hR ↦ ?_⟩
  set eX := nonincreasingEnum (fun x : α ↦ ‖f x‖)
  set S_head := Finset.univ.filter (fun i : Fin (Fintype.card α) ↦ ((i : ℕ) + 1 : ℝ) ≤ R)
  have hnorm_sum :
      ‖WithLp.toLp p₁ (fun x : α ↦ if ((eX.symm x : ℕ) + 1 : ℝ) ≤ R then f x else 0)‖ ^ r =
        (∑ i ∈ S_head, ‖f (eX i)‖ ^ r₁) ^ u := by
    rw [PiLp.norm_eq_sum hr₁, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp : 1 / r₁ * r = u := by dsimp [u]; ring
    rw [hexp]; congr 1
    rw [← Equiv.sum_comp eX (fun x ↦
      ‖(WithLp.toLp p₁ (fun y : α ↦ if ((eX.symm y : ℕ) + 1 : ℝ) ≤ R then f y else 0)) x‖ ^ r₁),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    split_ifs with hi
    · rfl
    · rw [norm_zero, Real.zero_rpow hr₁.ne']
  have hholder : ∑ i ∈ S_head, ‖f (eX i)‖ ^ r₁ ≤
      (∑ i ∈ S_head, ((i : ℕ) + 1 : ℝ) ^ δ₁ * ‖f (eX i)‖ ^ r) ^ (1 / u) *
        (C_half * R ^ ((1 : ℝ) / 2)) ^ (1 / u') := by
    have hsplit : ∑ i ∈ S_head, ‖f (eX i)‖ ^ r₁ =
        ∑ i ∈ S_head, (‖f (eX i)‖ ^ r₁ * ((i : ℕ) + 1 : ℝ) ^ η) *
          ((i : ℕ) + 1 : ℝ) ^ (-η) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
    have hlp := Real.inner_le_Lp_mul_Lq S_head
      (fun i ↦ ‖f (eX i)‖ ^ r₁ * ((i : ℕ) + 1 : ℝ) ^ η)
      (fun i ↦ ((i : ℕ) + 1 : ℝ) ^ (-η)) hu_conj
    rw [← hsplit] at hlp
    refine hlp.trans (mul_le_mul ?_ ?_
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _)) _))
    · refine le_of_eq (congrArg (· ^ (1 / u)) (Finset.sum_congr rfl fun i _ ↦ ?_))
      have hnn : 0 ≤ ‖f (eX i)‖ ^ r₁ * ((i : ℕ) + 1 : ℝ) ^ η := by positivity
      rw [abs_of_nonneg hnn, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_mul (by positivity)]
      have h1 : r₁ * u = r := by dsimp [u]; exact mul_div_cancel₀ r hr₁.ne'
      have h2 : η * u = δ₁ := by dsimp [η]; rw [hδ₁_eq]; field_simp [hu'_pos.ne']
      rw [h1, h2, mul_comm]
    · have hsum_q : ∑ i ∈ S_head, |((i : ℕ) + 1 : ℝ) ^ (-η)| ^ u' ≤
          C_half * R ^ ((1 : ℝ) / 2) := by
        refine (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)).trans
          (hsum_half (Fintype.card α) hR)
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity)]
        congr 1; dsimp [η]; field_simp [hu'_pos.ne']; norm_num
      exact Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_q (by positivity)
  dsimp only
  rw [hnorm_sum]
  calc
    (∑ i ∈ S_head, ‖f (eX i)‖ ^ r₁) ^ u
      ≤ ((∑ i ∈ S_head, ((i : ℕ) + 1 : ℝ) ^ δ₁ * ‖f (eX i)‖ ^ r) ^ (1 / u) *
          (C_half * R ^ ((1 : ℝ) / 2)) ^ (1 / u')) ^ u :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hholder (by positivity)
    _ = C_half ^ (u / u') * R ^ δ₁ *
          ∑ i ∈ S_head, ((i : ℕ) + 1 : ℝ) ^ δ₁ * ‖f (eX i)‖ ^ r := by
          have hS_nn : 0 ≤ ∑ i ∈ S_head, ((i : ℕ) + 1 : ℝ) ^ δ₁ * ‖f (eX i)‖ ^ r :=
            Finset.sum_nonneg fun i _ ↦
              mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _)
          rw [Real.mul_rpow (Real.rpow_nonneg hS_nn _) (by positivity),
            ← Real.rpow_mul hS_nn, one_div_mul_cancel (zero_lt_one.trans hu1).ne', Real.rpow_one,
            ← Real.rpow_mul (by positivity), one_div_mul_eq_div u' u,
            Real.mul_rpow hC_half.le (Real.rpow_nonneg hR.le _),
            ← Real.rpow_mul hR.le]
          have hexp : 1 / 2 * (u / u') = δ₁ := by rw [hδ₁_eq]; ring
          rw [hexp, mul_comm]

private lemma bm_rpow_le_sum_half {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m < M) {r α₀ R : ℝ}
    (hr : 0 < r) (hα₀ : r * α₀ ≤ 1) (hm_eq : m = ⌊R⌋₊) {b : Fin M → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hanti : Antitone b) :
    (m : ℝ) ^ (r * α₀) * b ⟨m, hmM⟩ ^ r ≤
      (2 : ℝ) ^ (2 - r * α₀) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R / 2 < ((i : ℕ) + 1 : ℝ)),
          ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r := by
  let emb : {j : ℕ // j ∈ Finset.Icc (m / 2) m} ↪ Fin M :=
    ⟨fun j ↦ ⟨j.1, lt_of_le_of_lt (Finset.mem_Icc.mp j.2).2 hmM⟩,
      fun a b hab ↦ Subtype.ext (Fin.mk.inj hab)⟩
  have hsub : Finset.univ.map emb ⊆
      Finset.univ.filter (fun i : Fin M ↦ R / 2 < ((i : ℕ) + 1 : ℝ)) := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨⟨j, hj⟩, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hj_ge : m / 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hR_lt : R < (m : ℝ) + 1 := hm_eq ▸ Nat.lt_floor_add_one R
    have h2j : m + 1 ≤ 2 * (j + 1) := by lia
    have h2j_real : (m : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by exact_mod_cast h2j
    change R / 2 < (j : ℝ) + 1
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hcard : (m : ℝ) / 2 ≤ ((Finset.Icc (m / 2) m).card : ℝ) := by
    have hnat : m ≤ 2 * (Finset.Icc (m / 2) m).card := by simp [Nat.card_Icc]; lia
    have hreal : (m : ℝ) ≤ 2 * ((Finset.Icc (m / 2) m).card : ℝ) := by exact_mod_cast hnat
    linarith
  have hlow : (2 : ℝ) ^ (r * α₀ - 2) * ((m : ℝ) ^ (r * α₀) * b ⟨m, hmM⟩ ^ r) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R / 2 < ((i : ℕ) + 1 : ℝ)),
        ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r := by
    calc
      (2 : ℝ) ^ (r * α₀ - 2) * ((m : ℝ) ^ (r * α₀) * b ⟨m, hmM⟩ ^ r)
        = ((m : ℝ) / 2) * ((2 * (m : ℝ)) ^ (r * α₀ - 1) * b ⟨m, hmM⟩ ^ r) := by
            rw [Real.mul_rpow zero_le_two hm_pos.le]
            have h2 : (2 : ℝ) ^ (r * α₀ - 1) / 2 = (2 : ℝ) ^ (r * α₀ - 2) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add zero_lt_two]
              congr 1; ring
            have hm_exp : (m : ℝ) * (m : ℝ) ^ (r * α₀ - 1) = (m : ℝ) ^ (r * α₀) := by
              have hadd := Real.rpow_add hm_pos 1 (r * α₀ - 1)
              rw [Real.rpow_one] at hadd
              rw [← hadd]; congr 1; ring
            calc
              (2 : ℝ) ^ (r * α₀ - 2) * ((m : ℝ) ^ (r * α₀) * b ⟨m, hmM⟩ ^ r)
                = ((2 : ℝ) ^ (r * α₀ - 1) / 2) *
                    (((m : ℝ) * (m : ℝ) ^ (r * α₀ - 1)) * b ⟨m, hmM⟩ ^ r) := by rw [h2, hm_exp]
              _ = ((m : ℝ) / 2) *
                    (((2 : ℝ) ^ (r * α₀ - 1) * (m : ℝ) ^ (r * α₀ - 1)) * b ⟨m, hmM⟩ ^ r) := by
                    ring
      _ ≤ ((Finset.Icc (m / 2) m).card : ℝ) *
            ((2 * (m : ℝ)) ^ (r * α₀ - 1) * b ⟨m, hmM⟩ ^ r) :=
            mul_le_mul_of_nonneg_right hcard
              (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (Real.rpow_nonneg (hb ⟨m, hmM⟩) _))
      _ = ∑ _j ∈ (Finset.Icc (m / 2) m).attach,
            (2 * (m : ℝ)) ^ (r * α₀ - 1) * b ⟨m, hmM⟩ ^ r := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ ∑ j ∈ (Finset.Icc (m / 2) m).attach,
            ((emb j : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b (emb j) ^ r := by
            refine Finset.sum_le_sum fun ⟨j, hj⟩ _ ↦ ?_
            have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
            have hj_le_2m : ((j : ℝ) + 1) ≤ 2 * (m : ℝ) := by
              have : j + 1 ≤ 2 * m := by lia
              exact_mod_cast this
            exact mul_le_mul
              (Real.rpow_le_rpow_of_nonpos (by positivity) hj_le_2m (sub_nonpos.mpr hα₀))
              (Real.rpow_le_rpow (hb ⟨m, hmM⟩) (hanti (Fin.mk_le_mk.mpr hjm)) hr.le)
              (Real.rpow_nonneg (hb ⟨m, hmM⟩) _) (Real.rpow_nonneg (by positivity) _)
      _ = ∑ i ∈ Finset.univ.map emb, ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R / 2 < ((i : ℕ) + 1 : ℝ)),
            ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
              mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hb i) _)
  have hmul := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg zero_le_two (2 - r * α₀))
  refine (le_of_eq ?_).trans hmul
  rw [← mul_assoc, ← Real.rpow_add zero_lt_two]
  have : (2 - r * α₀) + (r * α₀ - 2) = 0 := by ring
  rw [this, Real.rpow_zero, one_mul]

/-- Discrete $K$-functional tail cutoff bound in $\ell^{p_0}$ along the nonincreasing
rearrangement of $|f|$ when $1/p_0 < 1/p$. -/
theorem tail_norm_rpow_le {p₀ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hlt : (p₀⁻¹).toReal < (p⁻¹).toReal) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {α : Type*} [Fintype α] (f : α → ℂ) {R : ℝ}, 0 < R →
      let eX := nonincreasingEnum (fun x : α ↦ ‖f x‖)
      ‖WithLp.toLp p₀ (fun x : α ↦ if R < ((eX.symm x : ℕ) + 1 : ℝ) then f x else 0)‖ ^
          p.toReal ≤
        C₀ *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card α) ↦ R / 2 < ((i : ℕ) + 1 : ℝ)),
            ((i : ℕ) + 1 : ℝ) ^ (p.toReal * (p₀⁻¹).toReal - 1) * ‖f (eX i)‖ ^ p.toReal := by
  have : Fact (1 ≤ p₀) := ⟨hp₀⟩
  set r : ℝ := p.toReal
  have hr : 0 < r := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hinv_p : (p⁻¹).toReal = 1 / r := by rw [ENNReal.toReal_inv, one_div]
  set α₀ : ℝ := (p₀⁻¹).toReal
  have hrα₀_lt : r * α₀ < 1 := by
    have := mul_lt_mul_of_pos_left (hlt.trans_eq hinv_p) hr
    rwa [mul_one_div_cancel hr.ne'] at this
  rcases eq_or_ne p₀ ∞ with rfl | hp₀_top
  · refine ⟨4, by norm_num, fun {α} _ f R hR ↦ ?_⟩
    have hα₀_zero : α₀ = 0 := by simp [α₀]
    rw [hα₀_zero, mul_zero, zero_sub]
    set M : ℕ := Fintype.card α
    set eX := nonincreasingEnum (fun x : α ↦ ‖f x‖)
    set b : Fin M → ℝ := fun i ↦ ‖f (eX i)‖
    set g_R : α → ℂ := fun x ↦ if R < ((eX.symm x : ℕ) + 1 : ℝ) then f x else 0
    set m : ℕ := ⌊R⌋₊
    rcases le_or_gt M m with hMm | hmM
    · have hg0 : g_R = 0 := by
        ext x; dsimp [g_R]
        split_ifs with hx
        · exfalso
          have hlt_m : m < (eX.symm x : ℕ) + 1 := by
            by_contra! hle
            exact not_le_of_gt hx ((by exact_mod_cast hle : ((eX.symm x : ℕ) + 1 : ℝ) ≤ m).trans
              (Nat.floor_le hR.le))
          have := (eX.symm x).isLt; lia
        · rfl
      dsimp only
      change ‖WithLp.toLp ∞ g_R‖ ^ r ≤ _
      rw [hg0, WithLp.toLp_zero, norm_zero, Real.zero_rpow hr.ne']
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _))
    · have hnorm_le : ‖WithLp.toLp ∞ g_R‖ ≤ b ⟨m, hmM⟩ := by
        rw [PiLp.norm_toLp]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x ↦ ?_
        dsimp [g_R]
        split_ifs with hx
        · have hm_le : m ≤ (eX.symm x : ℕ) := by
            by_contra! hlt_m
            have hle_m : (eX.symm x : ℕ) + 1 ≤ m := by lia
            exact not_le_of_gt hx ((by exact_mod_cast hle_m : ((eX.symm x : ℕ) + 1 : ℝ) ≤ m).trans
              (Nat.floor_le hR.le))
          have hfx : ‖f x‖ = b (eX.symm x) := by dsimp [b]; rw [eX.apply_symm_apply]
          rw [hfx]
          exact antitone_nonincreasingEnum (fun y : α ↦ ‖f y‖) (Fin.mk_le_mk.mpr hm_le)
        · rw [norm_zero]; exact norm_nonneg _
      have hpow_le : ‖WithLp.toLp ∞ g_R‖ ^ r ≤ b ⟨m, hmM⟩ ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_le hr.le
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · have h0M : 0 < M := hm0 ▸ hmM
        have h0_mem : (⟨0, h0M⟩ : Fin M) ∈
            Finset.univ.filter (fun i : Fin M ↦ R / 2 < ((i : ℕ) + 1 : ℝ)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hR1 : R < 1 := by
            have hfl : R < (m : ℝ) + 1 := Nat.lt_floor_add_one R
            rw [hm0] at hfl; simpa using hfl
          simp; linarith
        have hterm : b ⟨0, h0M⟩ ^ r ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R / 2 < ((i : ℕ) + 1 : ℝ)),
              ((i : ℕ) + 1 : ℝ) ^ (-1 : ℝ) * b i ^ r := by
          have heq : b ⟨0, h0M⟩ ^ r = (((⟨0, h0M⟩ : Fin M) : ℕ) + 1 : ℝ) ^ (-1 : ℝ) *
              b ⟨0, h0M⟩ ^ r := by simp
          rw [heq]
          exact Finset.single_le_sum
            (f := fun i : Fin M ↦ ((i : ℕ) + 1 : ℝ) ^ (-1 : ℝ) * b i ^ r)
            (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg (norm_nonneg _) _)) h0_mem
        have hm_b : b ⟨m, hmM⟩ = b ⟨0, h0M⟩ := by congr 1; ext; exact hm0
        rw [hm_b] at hpow_le
        have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R / 2 < ((i : ℕ) + 1 : ℝ)),
            ((i : ℕ) + 1 : ℝ) ^ (-1 : ℝ) * b i ^ r :=
          Finset.sum_nonneg fun i _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _)
        linarith
      · have hbm := bm_rpow_le_sum_half hm_pos hmM hr (by norm_num : r * (0 : ℝ) ≤ 1) rfl
          (b := b) (fun i ↦ norm_nonneg _) (antitone_nonincreasingEnum (fun y : α ↦ ‖f y‖))
        simp only [mul_zero, Real.rpow_zero, one_mul, sub_zero] at hbm
        norm_num at hbm
        exact hpow_le.trans hbm
  · set r₀ : ℝ := p₀.toReal
    have hr₀ : 0 < r₀ := ENNReal.toReal_pos (zero_lt_one.trans_le hp₀).ne' hp₀_top
    have hα₀_eq : α₀ = 1 / r₀ := by dsimp [α₀]; rw [ENNReal.toReal_inv, one_div]
    have hrr₀ : r ≤ r₀ := by
      have hlt_div : 1 / r₀ < 1 / r := by rwa [← hα₀_eq, ← hinv_p]
      exact ((one_div_lt_one_div hr₀ hr).mp hlt_div).le
    have hrα₀_pos : 0 < r * α₀ := by rw [hα₀_eq]; positivity
    obtain ⟨C_pos, hC_pos, hsum_pos⟩ := exists_sum_rpow_pos_le hrα₀_pos
    refine ⟨(2 : ℝ) ^ (1 - r * α₀) + C_pos * (2 : ℝ) ^ (2 - r * α₀), by positivity,
      fun {α} _ f R hR ↦ ?_⟩
    set M : ℕ := Fintype.card α
    set eX := nonincreasingEnum (fun x : α ↦ ‖f x‖)
    set b : Fin M → ℝ := fun i ↦ ‖f (eX i)‖
    set g_R : α → ℂ := fun x ↦ if R < ((eX.symm x : ℕ) + 1 : ℝ) then f x else 0
    set m : ℕ := ⌊R⌋₊
    rcases le_or_gt M m with hMm | hmM
    · have hg0 : g_R = 0 := by
        ext x; dsimp [g_R]
        split_ifs with hx
        · exfalso
          have hlt_m : m < (eX.symm x : ℕ) + 1 := by
            by_contra! hle
            exact not_le_of_gt hx ((by exact_mod_cast hle : ((eX.symm x : ℕ) + 1 : ℝ) ≤ m).trans
              (Nat.floor_le hR.le))
          have := (eX.symm x).isLt; lia
        · rfl
      dsimp only
      change ‖WithLp.toLp p₀ g_R‖ ^ r ≤ _
      rw [hg0, WithLp.toLp_zero, norm_zero, Real.zero_rpow hr.ne']
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _))
    · let shiftEmb : Fin (M - m) ↪ Fin M :=
        ⟨fun t ↦ ⟨m + t.1, by lia⟩, fun _ _ hab ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj hab))⟩
      let c : Fin (M - m) → ℝ := fun t ↦ b (shiftEmb t)
      have hc_nn : ∀ t, 0 ≤ c t := fun t ↦ norm_nonneg _
      have hc_anti : Antitone c := fun t₁ t₂ ht ↦
        antitone_nonincreasingEnum (fun y : α ↦ ‖f y‖) (Fin.mk_le_mk.mpr (Nat.add_le_add_left ht m))
      have hsum_g : ∑ x : α, ‖g_R x‖ ^ r₀ = ∑ t : Fin (M - m), c t ^ r₀ := by
        rw [← Equiv.sum_comp eX (fun x ↦ ‖g_R x‖ ^ r₀)]
        have hmap_eq : Finset.univ.map shiftEmb =
            Finset.univ.filter (fun i : Fin M ↦ R < ((i : ℕ) + 1 : ℝ)) := by
          ext i
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨t, rfl⟩
            have hRm : R < (m : ℝ) + 1 := Nat.lt_floor_add_one R
            have hmt : (m : ℝ) + 1 ≤ ((shiftEmb t : ℕ) + 1 : ℝ) := by
              dsimp [shiftEmb]; exact_mod_cast (by lia : m + 1 ≤ m + t.1 + 1)
            linarith
          · intro hi
            have hm_le : m ≤ (i : ℕ) := by
              by_contra! hlt_m
              have hle_m : (i : ℕ) + 1 ≤ m := by lia
              exact not_le_of_gt hi ((by exact_mod_cast hle_m : ((i : ℕ) + 1 : ℝ) ≤ m).trans
                (Nat.floor_le hR.le))
            exact ⟨⟨(i : ℕ) - m, by have := i.isLt; lia⟩, Fin.ext (Nat.add_sub_of_le hm_le)⟩
        calc
          ∑ i : Fin M, ‖g_R (eX i)‖ ^ r₀
            = ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R < ((i : ℕ) + 1 : ℝ)), b i ^ r₀ := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp [g_R, b]; rw [Equiv.symm_apply_apply]
                split_ifs with hi
                · rfl
                · rw [norm_zero, Real.zero_rpow hr₀.ne']
          _ = ∑ i ∈ Finset.univ.map shiftEmb, b i ^ r₀ := by rw [hmap_eq]
          _ = ∑ t : Fin (M - m), c t ^ r₀ := Finset.sum_map _ shiftEmb _
      have hlor : ‖WithLp.toLp p₀ g_R‖ ^ r ≤
          ∑ t : Fin (M - m), ((t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * c t ^ r := by
        have hnorm : ‖WithLp.toLp p₀ g_R‖ = (∑ t : Fin (M - m), c t ^ r₀) ^ (1 / r₀) := by
          rw [PiLp.norm_eq_sum hr₀]; congr 1
        rw [hnorm]
        have h1 := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg (hc_nn t) _) _)
          (sum_rpow_le_lorentz_sum hr hrr₀ hc_nn hc_anti) hr.le
        rw [← Real.rpow_mul (Finset.sum_nonneg fun t _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hc_nn t) _)),
          one_div_mul_cancel hr.ne', Real.rpow_one] at h1
        have hdiv_eq : r / r₀ = r * α₀ := by rw [hα₀_eq]; ring
        simpa only [hdiv_eq] using h1
      have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t : Fin (M - m) ↦ m ≤ (t : ℕ))
        (fun t : Fin (M - m) ↦ ((t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * c t ^ r)).symm
      set S_half := Finset.univ.filter (fun i : Fin M ↦ R / 2 < ((i : ℕ) + 1 : ℝ))
      have hS_nn : 0 ≤ ∑ i ∈ S_half, ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _)
      have hge_m : ∑ t ∈ Finset.univ.filter (fun t : Fin (M - m) ↦ m ≤ (t : ℕ)),
          ((t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * c t ^ r ≤
          (2 : ℝ) ^ (1 - r * α₀) * ∑ i ∈ S_half, ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r := by
        have hsub' :
            (Finset.univ.filter (fun t : Fin (M - m) ↦ m ≤ (t : ℕ))).map shiftEmb ⊆ S_half := by
          intro i hi
          rcases Finset.mem_map.mp hi with ⟨t, _, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hRm : R < (m : ℝ) + 1 := Nat.lt_floor_add_one R
          have hmt : (m : ℝ) + 1 ≤ ((shiftEmb t : ℕ) + 1 : ℝ) := by
            dsimp [shiftEmb]; exact_mod_cast (by lia : m + 1 ≤ m + t.1 + 1)
          linarith
        calc
          ∑ t ∈ Finset.univ.filter (fun t : Fin (M - m) ↦ m ≤ (t : ℕ)),
              ((t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * c t ^ r
            ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (M - m) ↦ m ≤ (t : ℕ)),
                (2 : ℝ) ^ (1 - r * α₀) *
                  (((shiftEmb t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b (shiftEmb t) ^ r) := by
                refine Finset.sum_le_sum fun t ht ↦ ?_
                have hmt : m ≤ (t : ℕ) := (Finset.mem_filter.mp ht).2
                have hle2 : (((shiftEmb t : ℕ) + 1 : ℝ) / 2) ≤ ((t : ℕ) + 1 : ℝ) := by
                  have hnat : m + (t : ℕ) + 1 ≤ 2 * ((t : ℕ) + 1) := by lia
                  have hreal : ((shiftEmb t : ℕ) + 1 : ℝ) ≤ 2 * ((t : ℕ) + 1 : ℝ) := by
                    change ((m + (t : ℕ) : ℕ) + 1 : ℝ) ≤ _
                    exact_mod_cast hnat
                  linarith
                have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle2
                  (sub_nonpos.mpr hrα₀_lt.le)
                rw [Real.div_rpow (by positivity) zero_le_two, div_eq_mul_inv,
                  ← Real.rpow_neg zero_le_two] at hpow
                have hexp : -(r * α₀ - 1) = 1 - r * α₀ := by ring
                rw [hexp] at hpow
                have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hc_nn t) r)
                refine hmul.trans_eq ?_
                dsimp [c]; ring
          _ = (2 : ℝ) ^ (1 - r * α₀) *
                ∑ i ∈ (Finset.univ.filter (fun t : Fin (M - m) ↦ m ≤ (t : ℕ))).map shiftEmb,
                  ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r := by
                rw [← Finset.mul_sum, Finset.sum_map]
          _ ≤ (2 : ℝ) ^ (1 - r * α₀) * ∑ i ∈ S_half,
                ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun i _ _ ↦
                    mul_nonneg (Real.rpow_nonneg (by positivity) _)
                      (Real.rpow_nonneg (norm_nonneg _) _))
                  (by positivity)
      have hlt_m : ∑ t ∈ Finset.univ.filter (fun t : Fin (M - m) ↦ ¬ m ≤ (t : ℕ)),
          ((t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * c t ^ r ≤
          C_pos * (2 : ℝ) ^ (2 - r * α₀) *
            ∑ i ∈ S_half, ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · have hemp : Finset.univ.filter (fun t : Fin (M - m) ↦ ¬ m ≤ (t : ℕ)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro t _; simp [hm0]
          rw [hemp, Finset.sum_empty]
          exact mul_nonneg (by positivity) hS_nn
        · have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
          have hsub_t : Finset.univ.filter (fun t : Fin (M - m) ↦ ¬ m ≤ (t : ℕ)) ⊆
              Finset.univ.filter (fun t : Fin (M - m) ↦ ((t : ℕ) + 1 : ℝ) ≤ (m : ℝ)) := by
            intro t ht
            have ht_lt : (t : ℕ) < m := not_le.mp (Finset.mem_filter.mp ht).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
            exact_mod_cast (by lia : (t : ℕ) + 1 ≤ m)
          have hct_le : ∀ t : Fin (M - m), c t ≤ b ⟨m, hmM⟩ := fun t ↦
            antitone_nonincreasingEnum (fun y : α ↦ ‖f y‖)
              (Fin.mk_le_mk.mpr (Nat.le_add_right m t.1))
          calc
            ∑ t ∈ Finset.univ.filter (fun t : Fin (M - m) ↦ ¬ m ≤ (t : ℕ)),
                ((t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * c t ^ r
              ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (M - m) ↦ ((t : ℕ) + 1 : ℝ) ≤ (m : ℝ)),
                  ((t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b ⟨m, hmM⟩ ^ r := by
                  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun t _ _ ↦
                    mul_nonneg (Real.rpow_nonneg (by positivity) _)
                      (Real.rpow_nonneg (hc_nn t) _)).trans (Finset.sum_le_sum fun t _ ↦ ?_)
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (hc_nn t) (hct_le t) hr.le)
                    (Real.rpow_nonneg (by positivity) _)
            _ = (∑ t ∈ Finset.univ.filter (fun t : Fin (M - m) ↦ ((t : ℕ) + 1 : ℝ) ≤ (m : ℝ)),
                  ((t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1)) * b ⟨m, hmM⟩ ^ r := by rw [← Finset.sum_mul]
            _ ≤ (C_pos * (m : ℝ) ^ (r * α₀)) * b ⟨m, hmM⟩ ^ r :=
                  mul_le_mul_of_nonneg_right (hsum_pos (M - m) hm_real_pos)
                    (Real.rpow_nonneg (norm_nonneg _) _)
            _ = C_pos * ((m : ℝ) ^ (r * α₀) * b ⟨m, hmM⟩ ^ r) := by ring
            _ ≤ C_pos * ((2 : ℝ) ^ (2 - r * α₀) *
                  ∑ i ∈ S_half, ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r) :=
                  mul_le_mul_of_nonneg_left
                    (bm_rpow_le_sum_half hm_pos hmM hr hrα₀_lt.le rfl
                      (fun i ↦ norm_nonneg _) (antitone_nonincreasingEnum (fun y : α ↦ ‖f y‖)))
                    hC_pos.le
            _ = C_pos * (2 : ℝ) ^ (2 - r * α₀) *
                  ∑ i ∈ S_half, ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r := by ring
      calc
        ‖WithLp.toLp p₀ g_R‖ ^ r
          ≤ ∑ t : Fin (M - m), ((t : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * c t ^ r := hlor
        _ ≤ ((2 : ℝ) ^ (1 - r * α₀) + C_pos * (2 : ℝ) ^ (2 - r * α₀)) *
              ∑ i ∈ S_half, ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r := by
              rw [hsplit, add_mul]; linarith


end LorentzSums

end Papers.arxiv_2608_14059
