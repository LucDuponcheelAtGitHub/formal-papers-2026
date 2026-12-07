module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2601_00193.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor

/-!
# Compact Taylor Approximations and Truncation Error Estimates for BBMB

Fourth-order compact spatial Taylor approximations (nonlinear Burgers advection, compact first
derivative, and Padé second derivative under $C^6$ regularity), equivalence between the BBMB
equation and its order-reduced system, discrete truncation error residuals, and uniform
spatial-derivative and $\mathcal{O}(\tau^2 + h^4)$ / $\mathcal{O}(h^4)$ truncation bounds under
standard Lean axioms.

## Source correspondence

`V2.tex` (`arXiv:2601.00193v1`), Lemma 2.3 (`V2.tex:242-252`), Section 3.1 Eqs. (3.1a)–(3.4)
(`V2.tex:329-364`), and Section 5.1. See `README.md#formalization-notes` for the $C^6$ regularity
requirement in Lemma 2.3(3) and the $C^7$ regularity requirement in Eq. (3.4) for
$|\delta_t Q| \le C h^4$.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2601_00193

private lemma spatialStep_pos {L : ℝ} (hL : 0 < L) (M : ℕ) [NeZero M] :
    0 < spatialStep L M := by
  rw [spatialStep_apply]
  exact div_pos hL (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))

private lemma spatialNode_add_one_or {M : ℕ} [NeZero M] (a L : ℝ) (q : ZMod M) :
    spatialNode a L M (q + 1) = spatialNode a L M q + spatialStep L M ∨
      spatialNode a L M (q + 1) = spatialNode a L M q + spatialStep L M - L := by
  have hnd : ∀ p, spatialNode a L M p = a + (periodicRepNat p : ℝ) * spatialStep L M :=
    congrFun (spatialNode_def a L M)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  by_cases hq0 : q.val = 0
  · right; obtain rfl : q = 0 := (ZMod.val_eq_zero q).mp hq0
    have hp1 : periodicRepNat (1 : ZMod M) = 1 := by
      rw [periodicRepNat_apply]; rcases eq_or_ne M 1 with rfl | hM1
      · have := ZMod.val_lt (1 : ZMod 1); simp [show (1 : ZMod 1).val = 0 by omega]
      · simp [ZMod.val_one'' hM1]
    rw [hnd, hnd, zero_add, hp1, show periodicRepNat (0 : ZMod M) = M by simp,
      spatialStep_apply, Nat.cast_one, one_mul]; field_simp [hM]; ring
  · left; have hlt := ZMod.val_lt q
    have hv1 : (1 : ZMod M).val = 1 := ZMod.val_one'' (by omega)
    have hrep_q : periodicRepNat q = q.val := by simp [hq0]
    by_cases hsum : q.val + 1 = M
    · have hv_add : (q + 1).val = 0 := by rw [ZMod.val_add, hv1, hsum, Nat.mod_self]
      rw [hnd, hnd, show periodicRepNat (q + 1) = q.val + 1 by
        simp [periodicRepNat_apply, hv_add, hsum], hrep_q, Nat.cast_add, Nat.cast_one]; ring
    · have hv_add : (q + 1).val = q.val + 1 := by
        rw [ZMod.val_add, hv1, Nat.mod_eq_of_lt (by omega)]
      rw [hnd, hnd, show periodicRepNat (q + 1) = q.val + 1 by
        simp [periodicRepNat_apply, hv_add], hrep_q, Nat.cast_add, Nat.cast_one]; ring

private lemma sampleSpatial_shifts {M : ℕ} [NeZero M] {g : ℝ → ℝ} {L : ℝ}
    (hg : Function.Periodic g L) (a : ℝ) (p : ZMod M) :
    sampleSpatial a L M g (p + 1) = g (spatialNode a L M p + spatialStep L M) ∧
      sampleSpatial a L M g (p - 1) = g (spatialNode a L M p - spatialStep L M) ∧
      sampleSpatial a L M g p = g (spatialNode a L M p) := by
  refine ⟨?_, ?_, sampleSpatial_apply a L M g p⟩
  · rw [sampleSpatial_apply]; rcases spatialNode_add_one_or a L p with h | h
    · rw [h]
    · rw [h]; simpa [sub_add_cancel] using (hg (spatialNode a L M p + spatialStep L M - L)).symm
  · rw [sampleSpatial_apply]
    rcases spatialNode_add_one_or a L (p - 1) with h | h <;> rw [sub_add_cancel] at h
    · rw [show spatialNode a L M (p - 1) = spatialNode a L M p - spatialStep L M by linarith]
    · rw [show spatialNode a L M (p - 1) = spatialNode a L M p - spatialStep L M + L by
        linarith, hg (spatialNode a L M p - spatialStep L M)]

private lemma centerDiffX_sampleSpatial {M : ℕ} [NeZero M] {g : ℝ → ℝ} {L : ℝ}
    (hg : Function.Periodic g L) (a : ℝ) (p : ZMod M) :
    centerDiffX (spatialStep L M) (sampleSpatial a L M g) p =
      (g (spatialNode a L M p + spatialStep L M) -
        g (spatialNode a L M p - spatialStep L M)) / (2 * spatialStep L M) := by
  obtain ⟨hp, hm, _⟩ := sampleSpatial_shifts hg a p; rw [centerDiffX_apply, hp, hm]; ring

private lemma secondDiffX_sampleSpatial {M : ℕ} [NeZero M] {g : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hg : Function.Periodic g L) (a : ℝ) (p : ZMod M) :
    secondDiffX (spatialStep L M) (sampleSpatial a L M g) p =
      (g (spatialNode a L M p + spatialStep L M) - 2 * g (spatialNode a L M p) +
        g (spatialNode a L M p - spatialStep L M)) / spatialStep L M ^ 2 := by
  have hh : spatialStep L M ≠ 0 := (spatialStep_pos hL M).ne'
  obtain ⟨hp, hm, h0⟩ := sampleSpatial_shifts hg a p
  rw [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply, hp, hm, h0]
  field_simp [hh]; ring

private lemma periodic_iteratedDeriv {g : ℝ → ℝ} {L : ℝ} (hg : Function.Periodic g L) :
    ∀ k : ℕ, Function.Periodic (iteratedDeriv k g) L
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | k + 1 => fun x ↦ by
    rw [iteratedDeriv_succ, ← deriv_comp_add_const (iteratedDeriv k g) L x,
      funext (periodic_iteratedDeriv hg k)]

private lemma iteratedDeriv_iteratedDeriv (k m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (iteratedDeriv m g) x = iteratedDeriv (k + m) g x := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

private lemma abs_cmul_mul_le {c a b A B : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |c * a * b| ≤ c * A * B := by
  rw [abs_mul, abs_mul, abs_of_nonneg hc, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)) hc

private lemma abs_cmul_add_le {c a b B : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |c * (a + b)| ≤ (2 * c) * B := by
  rw [abs_mul, abs_of_nonneg hc]
  linarith [mul_le_mul_of_nonneg_left (show |a + b| ≤ 2 * B by linarith [abs_add_le a b]) hc]

private lemma abs_four_le (a b c d : ℝ) : |a - b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]

private lemma abs_seven_le (a b c d e f g : ℝ) :
    |a - b - c + d - e + f - g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  linarith [abs_sub (a - b - c + d - e + f) g, abs_add_le (a - b - c + d - e) f,
    abs_sub (a - b - c + d) e, abs_add_le (a - b - c) d, abs_sub (a - b) c, abs_sub a b]

private lemma abs_sub_le_of_deriv_le {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : Differentiable ℝ g) (hB : ∀ x ∈ Set.Icc a b, |deriv g x| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hd x)
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hB x hx)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h

private lemma compact_iteratedDeriv_bound {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (x₀ : ℝ) (k : ℕ) (hk : k ≤ n) :
    ∃ B : ℝ, ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1), |iteratedDeriv k f x| ≤ B := by
  obtain ⟨z, _, hz⟩ := (isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).exists_isMaxOn
    ⟨x₀, by linarith, by linarith⟩
    (continuous_abs.comp (hf.continuous_iteratedDeriv k (by exact_mod_cast hk))).continuousOn
  exact ⟨|iteratedDeriv k f z|, fun x hx ↦ hz hx⟩

private lemma iteratedDerivWithin_eq_of_mem_Ioo {f : ℝ → ℝ} {a b c : ℝ} {n k : ℕ}
    (hcd : ContDiffOn ℝ (n : ℕ) f (Set.Icc a b)) (hkn : k ≤ n) (hc : c ∈ Set.Ioo a b)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hcs : c ∈ s) :
    iteratedDerivWithin k f s c = iteratedDeriv k f c := by
  have hca := (hcd.contDiffAt (Icc_mem_nhds hc.1 hc.2)).of_le (m := (k : ℕ))
    (by exact_mod_cast hkn)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv hs hca hcs]

private lemma iteratedDerivWithin_two_eq_of_contDiff {f : ℝ → ℝ} {x₀ h : ℝ} {n : ℕ∞ω}
    (hh : 0 < h) (hn : 2 ≤ n) (hf : ContDiff ℝ n f) {y : ℝ}
    (hy : y ∈ Set.Icc (x₀ - h) (x₀ + h)) :
    iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) y = iteratedDeriv 2 f y := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (by linarith))
      (hf.contDiffAt.of_le hn) hy]

private lemma contDiffOn_iteratedDerivWithin_two {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hf : ContDiffOn ℝ (m + 2 : ℕ) f (Set.Icc a b)) :
    ContDiffOn ℝ (m : ℕ) (iteratedDerivWithin 2 f (Set.Icc a b)) (Set.Icc a b) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact (hf.derivWithin huniq (m := (m + 1 : ℕ)) (by exact_mod_cast le_rfl)).derivWithin
    huniq (by exact_mod_cast le_rfl)

private lemma taylor_lagrange_center {g : ℝ → ℝ} {x₀ h : ℝ} {n : ℕ} (hh : 0 < h)
    (hg : ContDiffOn ℝ (n + 1 : ℕ) g (Set.Icc (x₀ - h) (x₀ + h))) {s : ℝ}
    (hs : s = h ∨ s = -h) :
    ∃ ξ ∈ Set.Ioo (x₀ - h) (x₀ + h), g (x₀ + s) = (∑ j ∈ Finset.range (n + 1),
        (s ^ j / (Nat.factorial j : ℝ)) * iteratedDeriv j g x₀) +
      (s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * iteratedDeriv (n + 1) g ξ := by
  have hx₀ : x₀ ∈ Set.Ioo (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  have hxs_mem : x₀ + s ∈ Set.Icc (x₀ - h) (x₀ + h) := by
    rcases hs with rfl | rfl <;> constructor <;> linarith
  have hne : x₀ ≠ x₀ + s := by rcases hs with rfl | rfl <;> linarith
  obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hne
    (hg.mono (Set.uIcc_subset_Icc ⟨hx₀.1.le, hx₀.2.le⟩ hxs_mem))
  have hξ_ioo : ξ ∈ Set.Ioo (x₀ - h) (x₀ + h) := by
    rcases hs with rfl | rfl
    · rw [Set.uIoo_of_lt (by linarith)] at hξ; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    · rw [Set.uIoo_of_gt (by linarith)] at hξ; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hsum : taylorWithinEval g n (Set.uIcc x₀ (x₀ + s)) x₀ (x₀ + s) =
      ∑ j ∈ Finset.range (n + 1), (s ^ j / (Nat.factorial j : ℝ)) * iteratedDeriv j g x₀ := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [iteratedDerivWithin_eq_of_mem_Ioo hg hj_le hx₀ (uniqueDiffOn_uIcc hne)
      Set.left_mem_uIcc, add_sub_cancel_left]; ring
  rw [hsum, add_sub_cancel_left] at hlag
  have hrem : iteratedDeriv (n + 1) g ξ * s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) =
      (s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * iteratedDeriv (n + 1) g ξ := by ring
  exact ⟨ξ, hξ_ioo, by linarith⟩

private lemma centerDiff_order4 {g : ℝ → ℝ} {x₀ h : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ (5 : ℕ) g (Set.Icc (x₀ - h) (x₀ + h))) :
    ∃ ξ₁ ∈ Set.Ioo (x₀ - h) (x₀ + h), ∃ ξ₂ ∈ Set.Ioo (x₀ - h) (x₀ + h),
      (g (x₀ + h) - g (x₀ - h)) / (2 * h) = deriv g x₀ + (h ^ 2 / 6) * iteratedDeriv 3 g x₀ +
        (h ^ 4 / 240) * (iteratedDeriv 5 g ξ₁ + iteratedDeriv 5 g ξ₂) := by
  obtain ⟨ξ₁, hξ₁, hp⟩ := taylor_lagrange_center (n := 4) hh hg (Or.inl rfl)
  obtain ⟨ξ₂, hξ₂, hm⟩ := taylor_lagrange_center (n := 4) hh hg (Or.inr rfl)
  rw [show x₀ + -h = x₀ - h by ring] at hm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one] at hp hm
  norm_num at hp hm; exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, by rw [hp, hm]; field_simp [hh.ne']; ring⟩

private lemma centerDiff_order2 {g : ℝ → ℝ} {x₀ h : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ (3 : ℕ) g (Set.Icc (x₀ - h) (x₀ + h))) :
    ∃ ξ₁ ∈ Set.Ioo (x₀ - h) (x₀ + h), ∃ ξ₂ ∈ Set.Ioo (x₀ - h) (x₀ + h),
      (g (x₀ + h) - g (x₀ - h)) / (2 * h) = deriv g x₀ +
        (h ^ 2 / 12) * (iteratedDeriv 3 g ξ₁ + iteratedDeriv 3 g ξ₂) := by
  obtain ⟨ξ₁, hξ₁, hp⟩ := taylor_lagrange_center (n := 2) hh hg (Or.inl rfl)
  obtain ⟨ξ₂, hξ₂, hm⟩ := taylor_lagrange_center (n := 2) hh hg (Or.inr rfl)
  rw [show x₀ + -h = x₀ - h by ring] at hm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one] at hp hm
  norm_num at hp hm; exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, by rw [hp, hm]; field_simp [hh.ne']; ring⟩

private lemma secondDiff_order5 {g : ℝ → ℝ} {x₀ h : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ (6 : ℕ) g (Set.Icc (x₀ - h) (x₀ + h))) :
    ∃ ξ₁ ∈ Set.Ioo (x₀ - h) (x₀ + h), ∃ ξ₂ ∈ Set.Ioo (x₀ - h) (x₀ + h),
      (g (x₀ + h) - 2 * g x₀ + g (x₀ - h)) / h ^ 2 = iteratedDeriv 2 g x₀ +
        (h ^ 2 / 12) * iteratedDeriv 4 g x₀ +
        (h ^ 4 / 720) * (iteratedDeriv 6 g ξ₁ + iteratedDeriv 6 g ξ₂) := by
  obtain ⟨ξ₁, hξ₁, hp⟩ := taylor_lagrange_center (n := 5) hh hg (Or.inl rfl)
  obtain ⟨ξ₂, hξ₂, hm⟩ := taylor_lagrange_center (n := 5) hh hg (Or.inr rfl)
  rw [show x₀ + -h = x₀ - h by ring] at hm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one] at hp hm
  norm_num at hp hm; exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, by rw [hp, hm]; field_simp [hh.ne']; ring⟩

private lemma secondDiff_order3 {g : ℝ → ℝ} {x₀ h : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ (4 : ℕ) g (Set.Icc (x₀ - h) (x₀ + h))) :
    ∃ ξ₁ ∈ Set.Ioo (x₀ - h) (x₀ + h), ∃ ξ₂ ∈ Set.Ioo (x₀ - h) (x₀ + h),
      (g (x₀ + h) - 2 * g x₀ + g (x₀ - h)) / h ^ 2 = iteratedDeriv 2 g x₀ +
        (h ^ 2 / 24) * (iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂) := by
  obtain ⟨ξ₁, hξ₁, hp⟩ := taylor_lagrange_center (n := 3) hh hg (Or.inl rfl)
  obtain ⟨ξ₂, hξ₂, hm⟩ := taylor_lagrange_center (n := 3) hh hg (Or.inr rfl)
  rw [show x₀ + -h = x₀ - h by ring] at hm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one] at hp hm
  norm_num at hp hm; exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, by rw [hp, hm]; field_simp [hh.ne']; ring⟩

private lemma burgers_leibniz_sq {f : ℝ → ℝ} {y : ℝ} (hf : ContDiffAt ℝ (5 : ℕ) f y) :
    deriv (fun x ↦ f x ^ 2) y = 2 * f y * deriv f y ∧
      iteratedDeriv 3 (fun x ↦ f x ^ 2) y =
        6 * deriv f y * iteratedDeriv 2 f y + 2 * f y * iteratedDeriv 3 f y ∧
      iteratedDeriv 5 (fun x ↦ f x ^ 2) y = 20 * iteratedDeriv 2 f y * iteratedDeriv 3 f y +
        10 * deriv f y * iteratedDeriv 4 f y + 2 * f y * iteratedDeriv 5 f y := by
  have hsq : (fun x ↦ f x ^ 2) = fun x ↦ f x * f x := by ext x; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← iteratedDeriv_one, hsq,
      iteratedDeriv_fun_mul (hf.of_le (by norm_num)) (hf.of_le (by norm_num))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose]
    norm_num [iteratedDeriv_zero, iteratedDeriv_one]; ring
  · rw [hsq, iteratedDeriv_fun_mul (hf.of_le (by norm_num)) (hf.of_le (by norm_num))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose]
    norm_num [iteratedDeriv_zero, iteratedDeriv_one]; ring
  · rw [hsq, iteratedDeriv_fun_mul hf hf]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose]
    norm_num [iteratedDeriv_zero, iteratedDeriv_one]; ring

private lemma burgers_leibniz_f2_mul {f : ℝ → ℝ} {a b y : ℝ}
    (hf : ContDiffOn ℝ (5 : ℕ) f (Set.Icc a b)) (hy : y ∈ Set.Ioo a b) :
    deriv (fun x ↦ iteratedDerivWithin 2 f (Set.Icc a b) x * f x) y =
        iteratedDeriv 3 f y * f y + iteratedDeriv 2 f y * deriv f y ∧
      iteratedDeriv 3 (fun x ↦ iteratedDerivWithin 2 f (Set.Icc a b) x * f x) y =
        iteratedDeriv 5 f y * f y + 3 * iteratedDeriv 4 f y * deriv f y +
          4 * iteratedDeriv 3 f y * iteratedDeriv 2 f y := by
  have huniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc (by linarith [hy.1, hy.2])
  have hev : (fun x ↦ iteratedDerivWithin 2 f (Set.Icc a b) x * f x) =ᶠ[𝓝 y]
      (fun x ↦ iteratedDeriv 2 f x * f x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    rw [iteratedDerivWithin_eq_of_mem_Ioo hf (by omega) hz huniq ⟨hz.1.le, hz.2.le⟩]
  have hf_at : ContDiffAt ℝ (5 : ℕ) f y := hf.contDiffAt (Icc_mem_nhds hy.1 hy.2)
  have hf2_at : ContDiffAt ℝ (3 : ℕ) (iteratedDeriv 2 f) y := by
    rw [iteratedDeriv_eq_iterate]
    exact (((hf.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (m := 4)
      (by exact_mod_cast le_rfl)).deriv_of_isOpen isOpen_Ioo (m := 3)
      (by exact_mod_cast le_rfl)).contDiffAt (isOpen_Ioo.mem_nhds hy)
  refine ⟨?_, ?_⟩
  · rw [hev.deriv_eq, ← iteratedDeriv_one,
      iteratedDeriv_fun_mul (hf2_at.of_le (by norm_num)) (hf_at.of_le (by norm_num))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose]
    norm_num [iteratedDeriv_iteratedDeriv, iteratedDeriv_zero, iteratedDeriv_one]; ring
  · rw [hev.iteratedDeriv_eq 3, iteratedDeriv_fun_mul hf2_at (hf_at.of_le (by norm_num))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose]
    norm_num [iteratedDeriv_iteratedDeriv, iteratedDeriv_zero, iteratedDeriv_one]; ring

private lemma burgers_algebra_ident (f0 f1 f2 f3 h d1 dsq dq r1_4 r1_2 rsq rq : ℝ)
    (hd1_4 : d1 = f1 + (h ^ 2 / 6) * f3 + (h ^ 4 / 240) * r1_4)
    (hd1_2 : d1 = f1 + (h ^ 2 / 12) * r1_2)
    (hdsq : dsq = 2 * f0 * f1 + (h ^ 2 / 6) * (6 * f1 * f2 + 2 * f0 * f3) + (h ^ 4 / 240) * rsq)
    (hdq : dq = (f3 * f0 + f2 * f1) + (h ^ 2 / 12) * rq) :
    f0 * f1 - ((1 / 3 : ℝ) * (f0 * d1 + dsq) - (h ^ 2 / 6) * (f2 * d1 + dq)) =
      (-(1 / 720 : ℝ) * f0 * r1_4 - (1 / 720 : ℝ) * rsq +
        (1 / 72 : ℝ) * f2 * r1_2 + (1 / 72 : ℝ) * rq) * h ^ 4 := by
  have hmain : f0 * d1 = f0 * (f1 + (h ^ 2 / 6) * f3 + (h ^ 4 / 240) * r1_4) := by rw [hd1_4]
  have hsub : f2 * d1 = f2 * (f1 + (h ^ 2 / 12) * r1_2) := by rw [hd1_2]
  rw [hmain, hsub, hdsq, hdq]; ring

/-! ### Compact fourth-order spatial Taylor approximations -/

/-- Fourth-order Taylor remainder bound on $[x_0 - h, x_0 + h]$ for the compact Burgers
nonlinear advection stencil with interval second derivatives `iteratedDerivWithin`. -/
theorem abs_burgersCompact_within_le {f : ℝ → ℝ} {x₀ h B₀ B₁ B₂ B₃ B₄ B₅ : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 5 f (Set.Icc (x₀ - h) (x₀ + h)))
    (hB₀ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |f x| ≤ B₀)
    (hB₁ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |deriv f x| ≤ B₁)
    (hB₂ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 2 f x| ≤ B₂)
    (hB₃ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 3 f x| ≤ B₃)
    (hB₄ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 4 f x| ≤ B₄)
    (hB₅ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 5 f x| ≤ B₅) :
    |f x₀ * deriv f x₀ - ((1 / 3 : ℝ) * (f x₀ * ((f (x₀ + h) - f (x₀ - h)) / (2 * h)) +
        (f (x₀ + h) ^ 2 - f (x₀ - h) ^ 2) / (2 * h)) - (h ^ 2 / 6) *
        (iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) x₀ *
            ((f (x₀ + h) - f (x₀ - h)) / (2 * h)) +
          (iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) (x₀ + h) * f (x₀ + h) -
            iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) (x₀ - h) * f (x₀ - h)) /
            (2 * h)))| ≤
      ((13 / 360 : ℝ) * B₀ * B₅ + (1 / 9 : ℝ) * B₁ * B₄ + (7 / 36 : ℝ) * B₂ * B₃) * h ^ 4 := by
  have hf5 : ContDiffOn ℝ (5 : ℕ) f (Set.Icc (x₀ - h) (x₀ + h)) := by exact_mod_cast hf
  set I := Set.Icc (x₀ - h) (x₀ + h); set f₂ := iteratedDerivWithin 2 f I
  have hx₀_ioo : x₀ ∈ Set.Ioo (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  have hx₀_icc : x₀ ∈ I := ⟨hx₀_ioo.1.le, hx₀_ioo.2.le⟩
  have hf₂_x₀ : f₂ x₀ = iteratedDeriv 2 f x₀ :=
    iteratedDerivWithin_eq_of_mem_Ioo hf5 (by omega) hx₀_ioo (uniqueDiffOn_Icc (by linarith))
      hx₀_icc
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hD1_4⟩ := centerDiff_order4 hh hf5
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hD1_2⟩ := centerDiff_order2 hh (hf5.of_le (by norm_num))
  obtain ⟨α₁, hα₁, α₂, hα₂, hDsq⟩ := centerDiff_order4 hh (hf5.pow 2)
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hDq⟩ := centerDiff_order2 hh
    ((contDiffOn_iteratedDerivWithin_two (by linarith) hf5).mul (hf5.of_le (by norm_num)))
  obtain ⟨hsq1, hsq3, _⟩ :=
    burgers_leibniz_sq (hf5.contDiffAt (Icc_mem_nhds hx₀_ioo.1 hx₀_ioo.2))
  rw [hsq1, hsq3] at hDsq; rw [(burgers_leibniz_f2_mul hf5 hx₀_ioo).1] at hDq
  rw [hf₂_x₀, burgers_algebra_ident (f x₀) (deriv f x₀) (iteratedDeriv 2 f x₀)
    (iteratedDeriv 3 f x₀) h _ _ _ _ _ _ _ hD1_4 hD1_2 hDsq hDq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  refine mul_le_mul_of_nonneg_right ((abs_four_le _ _ _ _).trans ?_) (by positivity)
  have hb_sq : ∀ y ∈ Set.Ioo (x₀ - h) (x₀ + h), |iteratedDeriv 5 (fun x ↦ f x ^ 2) y| ≤
      20 * B₂ * B₃ + 10 * B₁ * B₄ + 2 * B₀ * B₅ := fun y hy ↦ by
    have hyc : y ∈ I := ⟨hy.1.le, hy.2.le⟩
    rw [(burgers_leibniz_sq (hf5.contDiffAt (Icc_mem_nhds hy.1 hy.2))).2.2]
    linarith [abs_add_three (20 * iteratedDeriv 2 f y * iteratedDeriv 3 f y)
        (10 * deriv f y * iteratedDeriv 4 f y) (2 * f y * iteratedDeriv 5 f y),
      abs_cmul_mul_le (c := 20) (by norm_num) (hB₂ y hyc) (hB₃ y hyc),
      abs_cmul_mul_le (c := 10) (by norm_num) (hB₁ y hyc) (hB₄ y hyc),
      abs_cmul_mul_le (c := 2) (by norm_num) (hB₀ y hyc) (hB₅ y hyc)]
  have hb_q : ∀ y ∈ Set.Ioo (x₀ - h) (x₀ + h), |iteratedDeriv 3 (fun x ↦ f₂ x * f x) y| ≤
      B₀ * B₅ + 3 * B₁ * B₄ + 4 * B₂ * B₃ := fun y hy ↦ by
    have hyc : y ∈ I := ⟨hy.1.le, hy.2.le⟩; rw [(burgers_leibniz_f2_mul hf5 hy).2]
    have t1 := abs_cmul_mul_le (c := 1) (by norm_num) (hB₅ y hyc) (hB₀ y hyc)
    rw [one_mul, one_mul, mul_comm B₅ B₀] at t1
    linarith [abs_add_three (iteratedDeriv 5 f y * f y) (3 * iteratedDeriv 4 f y * deriv f y)
        (4 * iteratedDeriv 3 f y * iteratedDeriv 2 f y), t1,
      abs_cmul_mul_le (c := 3) (by norm_num) (hB₄ y hyc) (hB₁ y hyc),
      abs_cmul_mul_le (c := 4) (by norm_num) (hB₃ y hyc) (hB₂ y hyc)]
  have hsum5 : |iteratedDeriv 5 f ξ₁ + iteratedDeriv 5 f ξ₂| ≤ 2 * B₅ := by
    linarith [abs_add_le (iteratedDeriv 5 f ξ₁) (iteratedDeriv 5 f ξ₂),
      hB₅ ξ₁ ⟨hξ₁.1.le, hξ₁.2.le⟩, hB₅ ξ₂ ⟨hξ₂.1.le, hξ₂.2.le⟩]
  have hsum3 : |iteratedDeriv 3 f ζ₁ + iteratedDeriv 3 f ζ₂| ≤ 2 * B₃ := by
    linarith [abs_add_le (iteratedDeriv 3 f ζ₁) (iteratedDeriv 3 f ζ₂),
      hB₃ ζ₁ ⟨hζ₁.1.le, hζ₁.2.le⟩, hB₃ ζ₂ ⟨hζ₂.1.le, hζ₂.2.le⟩]
  have p1 : |-(1 / 720 : ℝ) * f x₀ * (iteratedDeriv 5 f ξ₁ + iteratedDeriv 5 f ξ₂)| ≤
      (1 / 720 : ℝ) * B₀ * (2 * B₅) := by
    rw [neg_mul, neg_mul, abs_neg]; exact abs_cmul_mul_le (by norm_num) (hB₀ x₀ hx₀_icc) hsum5
  exact (add_le_add (add_le_add (add_le_add p1
      (abs_cmul_add_le (c := (1 / 720 : ℝ)) (by norm_num) (hb_sq α₁ hα₁) (hb_sq α₂ hα₂)))
      (abs_cmul_mul_le (c := (1 / 72 : ℝ)) (by norm_num) (hB₂ x₀ hx₀_icc) hsum3))
      (abs_cmul_add_le (c := (1 / 72 : ℝ)) (by norm_num) (hb_q β₁ hβ₁) (hb_q β₂ hβ₂))).trans_eq
    (by ring)

/-- Fourth-order Taylor remainder bound at $x_0$ for the compact Burgers nonlinear advection
stencil of $f \in C^5(\mathbb{R})$. -/
theorem abs_burgersCompact_le {f : ℝ → ℝ} {x₀ h B₀ B₁ B₂ B₃ B₄ B₅ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 5 f)
    (hB₀ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |f x| ≤ B₀)
    (hB₁ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |deriv f x| ≤ B₁)
    (hB₂ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 2 f x| ≤ B₂)
    (hB₃ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 3 f x| ≤ B₃)
    (hB₄ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 4 f x| ≤ B₄)
    (hB₅ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 5 f x| ≤ B₅) :
    |f x₀ * deriv f x₀ - ((1 / 3 : ℝ) * (f x₀ * ((f (x₀ + h) - f (x₀ - h)) / (2 * h)) +
        (f (x₀ + h) ^ 2 - f (x₀ - h) ^ 2) / (2 * h)) - (h ^ 2 / 6) *
        (iteratedDeriv 2 f x₀ * ((f (x₀ + h) - f (x₀ - h)) / (2 * h)) +
          (iteratedDeriv 2 f (x₀ + h) * f (x₀ + h) -
            iteratedDeriv 2 f (x₀ - h) * f (x₀ - h)) / (2 * h)))| ≤
      ((13 / 360 : ℝ) * B₀ * B₅ + (1 / 9 : ℝ) * B₁ * B₄ + (7 / 36 : ℝ) * B₂ * B₃) * h ^ 4 := by
  have hmain := abs_burgersCompact_within_le hh hf.contDiffOn hB₀ hB₁ hB₂ hB₃ hB₄ hB₅
  rwa [iteratedDerivWithin_two_eq_of_contDiff hh (by norm_num) hf ⟨by linarith, by linarith⟩,
    iteratedDerivWithin_two_eq_of_contDiff hh (by norm_num) hf ⟨by linarith, by linarith⟩,
    iteratedDerivWithin_two_eq_of_contDiff hh (by norm_num) hf ⟨by linarith, by linarith⟩]
    at hmain

/-- Grid-sampled fourth-order compact Burgers advection error bound on `ZMod M` for an
$L$-periodic function $f \in C^5(\mathbb{R})$. -/
theorem abs_burgersCompact_grid_le {M : ℕ} [NeZero M] {f : ℝ → ℝ}
    {a L B₀ B₁ B₂ B₃ B₄ B₅ : ℝ} (hL : 0 < L) (hf : ContDiff ℝ 5 f)
    (hper : Function.Periodic f L)
    (hB₀ : ∀ x : ℝ, |f x| ≤ B₀) (hB₁ : ∀ x : ℝ, |deriv f x| ≤ B₁)
    (hB₂ : ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂) (hB₃ : ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃)
    (hB₄ : ∀ x : ℝ, |iteratedDeriv 4 f x| ≤ B₄) (hB₅ : ∀ x : ℝ, |iteratedDeriv 5 f x| ≤ B₅)
    (p : ZMod M) :
    let h := spatialStep L M; let F := sampleSpatial a L M f
    let F_hat := sampleSpatial a L M (iteratedDeriv 2 f)
    |f (spatialNode a L M p) * deriv f (spatialNode a L M p) -
        (advectionPsi h F F p - (h ^ 2 / 2) * advectionPsi h F_hat F p)| ≤
      ((13 / 360 : ℝ) * B₀ * B₅ + (1 / 9 : ℝ) * B₁ * B₄ + (7 / 36 : ℝ) * B₂ * B₃) * h ^ 4 := by
  dsimp only; obtain ⟨hFp, hFm, hF0⟩ := sampleSpatial_shifts hper a p
  obtain ⟨hFhp, hFhm, hFh0⟩ := sampleSpatial_shifts (periodic_iteratedDeriv hper 2) a p
  refine le_of_eq_of_le (congrArg abs ?_)
    (abs_burgersCompact_le (x₀ := spatialNode a L M p) (spatialStep_pos hL M) hf
      (fun x _ ↦ hB₀ x) (fun x _ ↦ hB₁ x) (fun x _ ↦ hB₂ x) (fun x _ ↦ hB₃ x)
      (fun x _ ↦ hB₄ x) (fun x _ ↦ hB₅ x))
  simp only [advectionPsi_apply, centerDiffX_apply, hFp, hFm, hFhp, hFhm, hF0, hFh0]; ring

/-- Fourth-order $\mathcal{O}(h^4)$ asymptotic bound as $h \to 0^+$ for the compact Burgers
nonlinear advection stencil of $f \in C^5(\mathbb{R})$. -/
theorem burgersCompact_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) (x₀ : ℝ) :
    (fun h : ℝ ↦ f x₀ * deriv f x₀ -
      ((1 / 3 : ℝ) * (f x₀ * ((f (x₀ + h) - f (x₀ - h)) / (2 * h)) +
          (f (x₀ + h) ^ 2 - f (x₀ - h) ^ 2) / (2 * h)) - (h ^ 2 / 6) *
        (iteratedDeriv 2 f x₀ * ((f (x₀ + h) - f (x₀ - h)) / (2 * h)) +
          (iteratedDeriv 2 f (x₀ + h) * f (x₀ + h) -
            iteratedDeriv 2 f (x₀ - h) * f (x₀ - h)) / (2 * h)))) =O[𝓝[>] 0]
      (fun h : ℝ ↦ h ^ 4) := by
  have hf5 : ContDiff ℝ (5 : ℕ) f := by exact_mod_cast hf
  obtain ⟨B₀, hB₀⟩ := compact_iteratedDeriv_bound hf5 x₀ 0 (by omega)
  obtain ⟨B₁, hB₁⟩ := compact_iteratedDeriv_bound hf5 x₀ 1 (by omega)
  obtain ⟨B₂, hB₂⟩ := compact_iteratedDeriv_bound hf5 x₀ 2 (by omega)
  obtain ⟨B₃, hB₃⟩ := compact_iteratedDeriv_bound hf5 x₀ 3 (by omega)
  obtain ⟨B₄, hB₄⟩ := compact_iteratedDeriv_bound hf5 x₀ 4 (by omega)
  obtain ⟨B₅, hB₅⟩ := compact_iteratedDeriv_bound hf5 x₀ 5 (by omega)
  refine Asymptotics.IsBigO.of_bound
    ((13 / 360 : ℝ) * B₀ * B₅ + (1 / 9 : ℝ) * B₁ * B₄ + (7 / 36 : ℝ) * B₂ * B₃) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h ⟨hh0, hh1⟩
  have hs : Set.Icc (x₀ - h) (x₀ + h) ⊆ Set.Icc (x₀ - 1) (x₀ + 1) :=
    fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  exact abs_burgersCompact_le hh0 hf
    (fun x hx ↦ by simpa [iteratedDeriv_zero] using hB₀ x (hs hx))
    (fun x hx ↦ by simpa [iteratedDeriv_one] using hB₁ x (hs hx))
    (fun x hx ↦ hB₂ x (hs hx)) (fun x hx ↦ hB₃ x (hs hx))
    (fun x hx ↦ hB₄ x (hs hx)) (fun x hx ↦ hB₅ x (hs hx))

/-- Fourth-order Taylor remainder bound on $[x_0 - h, x_0 + h]$ for the compact centered
first-derivative stencil with interval second derivatives `iteratedDerivWithin`. -/
theorem abs_firstDerivCompact_within_le {f : ℝ → ℝ} {x₀ h B₅ : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 5 f (Set.Icc (x₀ - h) (x₀ + h)))
    (hB₅ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 5 f x| ≤ B₅) :
    |deriv f x₀ - ((f (x₀ + h) - f (x₀ - h)) / (2 * h) - (h ^ 2 / 6) *
        ((iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) (x₀ + h) -
          iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) (x₀ - h)) / (2 * h)))| ≤
      (13 / 360 : ℝ) * B₅ * h ^ 4 := by
  have hf5 : ContDiffOn ℝ (5 : ℕ) f (Set.Icc (x₀ - h) (x₀ + h)) := by exact_mod_cast hf
  set f₂ := iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h))
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hD1⟩ := centerDiff_order4 hh hf5
  obtain ⟨η₁, hη₁, η₂, hη₂, hDf₂⟩ :=
    centerDiff_order2 hh (contDiffOn_iteratedDerivWithin_two (by linarith) hf5)
  have hf₂_eq : Set.EqOn f₂ (iteratedDeriv 2 f) (Set.Ioo (x₀ - h) (x₀ + h)) := fun y hy ↦
    iteratedDerivWithin_eq_of_mem_Ioo hf5 (by omega) hy (uniqueDiffOn_Icc (by linarith))
      ⟨hy.1.le, hy.2.le⟩
  have hident : deriv f x₀ - ((f (x₀ + h) - f (x₀ - h)) / (2 * h) -
      (h ^ 2 / 6) * ((f₂ (x₀ + h) - f₂ (x₀ - h)) / (2 * h))) =
      (-(1 / 240 : ℝ) * (iteratedDeriv 5 f ξ₁ + iteratedDeriv 5 f ξ₂) +
        (1 / 72 : ℝ) * (iteratedDeriv 5 f η₁ + iteratedDeriv 5 f η₂)) * h ^ 4 := by
    rw [hD1, hDf₂, ← iteratedDeriv_one (f := f₂), hf₂_eq.iteratedDeriv_of_isOpen isOpen_Ioo 1
      ⟨by linarith, by linarith⟩, hf₂_eq.iteratedDeriv_of_isOpen isOpen_Ioo 3 hη₁,
      hf₂_eq.iteratedDeriv_of_isOpen isOpen_Ioo 3 hη₂, iteratedDeriv_iteratedDeriv,
      iteratedDeriv_iteratedDeriv, iteratedDeriv_iteratedDeriv]; ring
  rw [hident, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := abs_cmul_add_le (c := (1 / 240 : ℝ)) (by norm_num)
    (hB₅ ξ₁ ⟨hξ₁.1.le, hξ₁.2.le⟩) (hB₅ ξ₂ ⟨hξ₂.1.le, hξ₂.2.le⟩)
  have h2 := abs_cmul_add_le (c := (1 / 72 : ℝ)) (by norm_num)
    (hB₅ η₁ ⟨hη₁.1.le, hη₁.2.le⟩) (hB₅ η₂ ⟨hη₂.1.le, hη₂.2.le⟩)
  rw [← abs_neg (1 / 240 * (iteratedDeriv 5 f ξ₁ + iteratedDeriv 5 f ξ₂)), ← neg_mul] at h1
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Fourth-order Taylor remainder bound at $x_0$ for the compact centered first-derivative
stencil of $f \in C^5(\mathbb{R})$. -/
theorem abs_firstDerivCompact_le {f : ℝ → ℝ} {x₀ h B₅ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 5 f)
    (hB₅ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 5 f x| ≤ B₅) :
    |deriv f x₀ - ((f (x₀ + h) - f (x₀ - h)) / (2 * h) - (h ^ 2 / 6) *
        ((iteratedDeriv 2 f (x₀ + h) - iteratedDeriv 2 f (x₀ - h)) / (2 * h)))| ≤
      (13 / 360 : ℝ) * B₅ * h ^ 4 := by
  have hmain := abs_firstDerivCompact_within_le hh hf.contDiffOn hB₅
  rwa [iteratedDerivWithin_two_eq_of_contDiff hh (by norm_num) hf ⟨by linarith, by linarith⟩,
    iteratedDerivWithin_two_eq_of_contDiff hh (by norm_num) hf ⟨by linarith, by linarith⟩]
    at hmain

/-- Grid-sampled fourth-order compact first-derivative error bound on `ZMod M` for an
$L$-periodic function $f \in C^5(\mathbb{R})$. -/
theorem abs_firstDerivCompact_grid_le {M : ℕ} [NeZero M] {f : ℝ → ℝ}
    {a L B₅ : ℝ} (hL : 0 < L) (hf : ContDiff ℝ 5 f) (hper : Function.Periodic f L)
    (hB₅ : ∀ x : ℝ, |iteratedDeriv 5 f x| ≤ B₅) (p : ZMod M) :
    let h := spatialStep L M; let F := sampleSpatial a L M f
    let F_hat := sampleSpatial a L M (iteratedDeriv 2 f)
    |deriv f (spatialNode a L M p) -
        (centerDiffX h F p - (h ^ 2 / 6) * centerDiffX h F_hat p)| ≤
      (13 / 360 : ℝ) * B₅ * h ^ 4 := by
  dsimp only; rw [centerDiffX_sampleSpatial hper a p,
    centerDiffX_sampleSpatial (periodic_iteratedDeriv hper 2) a p]
  exact abs_firstDerivCompact_le (spatialStep_pos hL M) hf (fun x _ ↦ hB₅ x)

/-- Fourth-order $\mathcal{O}(h^4)$ asymptotic bound as $h \to 0^+$ for the compact centered
first-derivative stencil of $f \in C^5(\mathbb{R})$. -/
theorem firstDerivCompact_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) (x₀ : ℝ) :
    (fun h : ℝ ↦ deriv f x₀ - ((f (x₀ + h) - f (x₀ - h)) / (2 * h) -
      (h ^ 2 / 6) * ((iteratedDeriv 2 f (x₀ + h) -
        iteratedDeriv 2 f (x₀ - h)) / (2 * h)))) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ 4) := by
  obtain ⟨B₅, hB₅⟩ := compact_iteratedDeriv_bound (by exact_mod_cast hf : ContDiff ℝ (5 : ℕ) f)
    x₀ 5 le_rfl
  refine Asymptotics.IsBigO.of_bound ((13 / 360 : ℝ) * B₅) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h ⟨hh0, hh1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  exact abs_firstDerivCompact_le hh0 hf fun x ⟨hx1, hx2⟩ ↦ hB₅ x ⟨by linarith, by linarith⟩

/-- Fourth-order Taylor remainder bound on $[x_0 - h, x_0 + h]$ for the compact Padé
second-derivative stencil under $C^6$ regularity on $[x_0 - h, x_0 + h]$. -/
theorem abs_secondDerivPade_within_le {f : ℝ → ℝ} {x₀ h B₆ : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 6 f (Set.Icc (x₀ - h) (x₀ + h)))
    (hB₆ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 6 f x| ≤ B₆) :
    |iteratedDeriv 2 f x₀ - ((f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2 - (h ^ 2 / 12) *
        ((iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) (x₀ + h) -
          2 * iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) x₀ +
          iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) (x₀ - h)) / h ^ 2))| ≤
      (7 / 720 : ℝ) * B₆ * h ^ 4 := by
  have hf6 : ContDiffOn ℝ (6 : ℕ) f (Set.Icc (x₀ - h) (x₀ + h)) := by exact_mod_cast hf
  set f₂ := iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h))
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hS1⟩ := secondDiff_order5 hh hf6
  obtain ⟨η₁, hη₁, η₂, hη₂, hSf₂⟩ :=
    secondDiff_order3 hh (contDiffOn_iteratedDerivWithin_two (by linarith) hf6)
  have hf₂_eq : Set.EqOn f₂ (iteratedDeriv 2 f) (Set.Ioo (x₀ - h) (x₀ + h)) := fun y hy ↦
    iteratedDerivWithin_eq_of_mem_Ioo hf6 (by omega) hy (uniqueDiffOn_Icc (by linarith))
      ⟨hy.1.le, hy.2.le⟩
  have hident : iteratedDeriv 2 f x₀ - ((f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2 -
      (h ^ 2 / 12) * ((f₂ (x₀ + h) - 2 * f₂ x₀ + f₂ (x₀ - h)) / h ^ 2)) =
      (-(1 / 720 : ℝ) * (iteratedDeriv 6 f ξ₁ + iteratedDeriv 6 f ξ₂) +
        (1 / 288 : ℝ) * (iteratedDeriv 6 f η₁ + iteratedDeriv 6 f η₂)) * h ^ 4 := by
    rw [hS1, hSf₂, hf₂_eq.iteratedDeriv_of_isOpen isOpen_Ioo 2 ⟨by linarith, by linarith⟩,
      hf₂_eq.iteratedDeriv_of_isOpen isOpen_Ioo 4 hη₁,
      hf₂_eq.iteratedDeriv_of_isOpen isOpen_Ioo 4 hη₂,
      iteratedDeriv_iteratedDeriv, iteratedDeriv_iteratedDeriv, iteratedDeriv_iteratedDeriv]
    ring
  rw [hident, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := abs_cmul_add_le (c := (1 / 720 : ℝ)) (by norm_num)
    (hB₆ ξ₁ ⟨hξ₁.1.le, hξ₁.2.le⟩) (hB₆ ξ₂ ⟨hξ₂.1.le, hξ₂.2.le⟩)
  have h2 := abs_cmul_add_le (c := (1 / 288 : ℝ)) (by norm_num)
    (hB₆ η₁ ⟨hη₁.1.le, hη₁.2.le⟩) (hB₆ η₂ ⟨hη₂.1.le, hη₂.2.le⟩)
  rw [← abs_neg (1 / 720 * (iteratedDeriv 6 f ξ₁ + iteratedDeriv 6 f ξ₂)), ← neg_mul] at h1
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Fourth-order Taylor remainder bound at $x_0$ for the compact Padé second-derivative stencil
of $f \in C^6(\mathbb{R})$. -/
theorem abs_secondDerivPade_le {f : ℝ → ℝ} {x₀ h B₆ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 6 f)
    (hB₆ : ∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 6 f x| ≤ B₆) :
    |iteratedDeriv 2 f x₀ - ((f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2 - (h ^ 2 / 12) *
        ((iteratedDeriv 2 f (x₀ + h) - 2 * iteratedDeriv 2 f x₀ +
          iteratedDeriv 2 f (x₀ - h)) / h ^ 2))| ≤ (7 / 720 : ℝ) * B₆ * h ^ 4 := by
  have hmain := abs_secondDerivPade_within_le hh hf.contDiffOn hB₆
  rwa [iteratedDerivWithin_two_eq_of_contDiff hh (by norm_num) hf ⟨by linarith, by linarith⟩,
    iteratedDerivWithin_two_eq_of_contDiff hh (by norm_num) hf ⟨by linarith, by linarith⟩,
    iteratedDerivWithin_two_eq_of_contDiff hh (by norm_num) hf ⟨by linarith, by linarith⟩]
    at hmain

/-- Grid-sampled fourth-order compact Padé second-derivative error bound on `ZMod M` for an
$L$-periodic function $f \in C^6(\mathbb{R})$. -/
theorem abs_secondDerivPade_grid_le {M : ℕ} [NeZero M] {f : ℝ → ℝ}
    {a L B₆ : ℝ} (hL : 0 < L) (hf : ContDiff ℝ 6 f) (hper : Function.Periodic f L)
    (hB₆ : ∀ x : ℝ, |iteratedDeriv 6 f x| ≤ B₆) (p : ZMod M) :
    let h := spatialStep L M; let F := sampleSpatial a L M f
    let F_hat := sampleSpatial a L M (iteratedDeriv 2 f)
    |iteratedDeriv 2 f (spatialNode a L M p) -
        (secondDiffX h F p - (h ^ 2 / 12) * secondDiffX h F_hat p)| ≤
      (7 / 720 : ℝ) * B₆ * h ^ 4 := by
  dsimp only; rw [secondDiffX_sampleSpatial hL hper a p,
    secondDiffX_sampleSpatial hL (periodic_iteratedDeriv hper 2) a p]
  exact abs_secondDerivPade_le (spatialStep_pos hL M) hf (fun x _ ↦ hB₆ x)

/-- Fourth-order $\mathcal{O}(h^4)$ asymptotic bound as $h \to 0^+$ for the compact Padé
second-derivative stencil of $f \in C^6(\mathbb{R})$. -/
theorem secondDerivPade_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x₀ : ℝ) :
    (fun h : ℝ ↦ iteratedDeriv 2 f x₀ - ((f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2 -
      (h ^ 2 / 12) * ((iteratedDeriv 2 f (x₀ + h) - 2 * iteratedDeriv 2 f x₀ +
        iteratedDeriv 2 f (x₀ - h)) / h ^ 2))) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ 4) := by
  obtain ⟨B₆, hB₆⟩ := compact_iteratedDeriv_bound (by exact_mod_cast hf : ContDiff ℝ (6 : ℕ) f)
    x₀ 6 le_rfl
  refine Asymptotics.IsBigO.of_bound ((7 / 720 : ℝ) * B₆) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h ⟨hh0, hh1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  exact abs_secondDerivPade_le hh0 hf fun x ⟨hx1, hx2⟩ ↦ hB₆ x ⟨by linarith, by linarith⟩

/-! ### Order-reduced BBMB system equivalence and truncation error system -/

/-- Equivalence between a classical solution `u` of the periodic BBMB problem with source `f`
and its order-reduced system with `w (x, t) = u_{xx}(x, t)`. -/
theorem isBBMBSolutionWithSource_iff_system (μ lam L T : ℝ) (φ : ℝ → ℝ) (f u : ℝ × ℝ → ℝ) :
    IsBBMBSolutionWithSource μ lam L T φ f u ↔
      IsBBMBSystemWithSource μ lam L T φ f u (fun xt ↦ partialXX u xt.1 xt.2) := by
  rw [isBBMBSolutionWithSource_iff, isBBMBSystemWithSource_iff]
  simp only [bbmbOperator_apply, partialT_apply, partialXXT_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun _ _ _ ↦ trivial, h2, h3⟩,
    fun ⟨h1, _, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence between a classical solution `u` of the homogeneous periodic BBMB problem and
its homogeneous order-reduced system with `w (x, t) = u_{xx}(x, t)`. -/
theorem isBBMBSolution_iff_system (μ lam L T : ℝ) (φ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsBBMBSolution μ lam L T φ u ↔
      IsBBMBSystemSolution μ lam L T φ u (fun xt ↦ partialXX u xt.1 xt.2) := by
  rw [isBBMBSolution_def, isBBMBSystemSolution_def]
  exact isBBMBSolutionWithSource_iff_system μ lam L T φ (fun _ ↦ 0) u

/-- Discrete midpoint PDE truncation error residual of `(u, w)` with source `f`. -/
noncomputable def truncErrorR (μ lam a L τ : ℝ) (M : ℕ) (f u w : ℝ × ℝ → ℝ) (l : ℕ) :
    ZMod M → ℝ :=
  fun p ↦ ncdStepResidual μ lam (spatialStep L M) τ (sampleSpaceTime a L τ M u)
    (sampleSpaceTime a L τ M w) l p - f (spatialNode a L M p, timeMidNode τ l)

/-- Unapplied definitional equality for `truncErrorR`. -/
theorem truncErrorR_def (μ lam a L τ : ℝ) (M : ℕ) (f u w : ℝ × ℝ → ℝ) (l : ℕ) :
    truncErrorR μ lam a L τ M f u w l = fun p ↦ ncdStepResidual μ lam (spatialStep L M) τ
      (sampleSpaceTime a L τ M u) (sampleSpaceTime a L τ M w) l p -
      f (spatialNode a L M p, timeMidNode τ l) := by rfl

/-- Pointwise evaluation of `truncErrorR` at grid index `p`. -/
@[simp] theorem truncErrorR_apply (μ lam a L τ : ℝ) (M : ℕ)
    (f u w : ℝ × ℝ → ℝ) (l : ℕ) (p : ZMod M) :
    truncErrorR μ lam a L τ M f u w l p = ncdStepResidual μ lam (spatialStep L M) τ
      (sampleSpaceTime a L τ M u) (sampleSpaceTime a L τ M w) l p -
      f (spatialNode a L M p, timeMidNode τ l) := by rfl

/-- Discrete midpoint PDE truncation error residual for the homogeneous BBMB system. -/
noncomputable def truncErrorRHom (μ lam a L τ : ℝ) (M : ℕ) (u w : ℝ × ℝ → ℝ) (l : ℕ) :
    ZMod M → ℝ := truncErrorR μ lam a L τ M (fun _ ↦ 0) u w l

/-- Unapplied definitional equality for `truncErrorRHom`. -/
theorem truncErrorRHom_def (μ lam a L τ : ℝ) (M : ℕ) (u w : ℝ × ℝ → ℝ) (l : ℕ) :
    truncErrorRHom μ lam a L τ M u w l = truncErrorR μ lam a L τ M (fun _ ↦ 0) u w l := by rfl

/-- Pointwise evaluation of `truncErrorRHom` at grid index `p`. -/
@[simp] theorem truncErrorRHom_apply (μ lam a L τ : ℝ) (M : ℕ)
    (u w : ℝ × ℝ → ℝ) (l : ℕ) (p : ZMod M) :
    truncErrorRHom μ lam a L τ M u w l p = ncdStepResidual μ lam (spatialStep L M) τ
      (sampleSpaceTime a L τ M u) (sampleSpaceTime a L τ M w) l p := by
  simp [truncErrorRHom_def]

/-- Discrete Padé auxiliary truncation error residual of `(u, w)` at time level `l`. -/
noncomputable def truncErrorQ (a L τ : ℝ) (M : ℕ) (u w : ℝ × ℝ → ℝ) (l : ℕ) : ZMod M → ℝ :=
  compactAuxResidual (spatialStep L M)
    (sampleSpaceTime a L τ M u l) (sampleSpaceTime a L τ M w l)

/-- Unapplied definitional equality for `truncErrorQ`. -/
theorem truncErrorQ_def (a L τ : ℝ) (M : ℕ) (u w : ℝ × ℝ → ℝ) (l : ℕ) :
    truncErrorQ a L τ M u w l = compactAuxResidual (spatialStep L M)
      (sampleSpaceTime a L τ M u l) (sampleSpaceTime a L τ M w l) := by rfl

/-- Pointwise evaluation of `truncErrorQ` at grid index `p`. -/
@[simp] theorem truncErrorQ_apply (a L τ : ℝ) (M : ℕ)
    (u w : ℝ × ℝ → ℝ) (l : ℕ) (p : ZMod M) :
    truncErrorQ a L τ M u w l p = compactAuxResidual (spatialStep L M)
      (sampleSpaceTime a L τ M u l) (sampleSpaceTime a L τ M w l) p := by rfl

/-- Exact midpoint residual identity expressing `ncdStepResidual` via `f` and `truncErrorR`. -/
theorem ncdStepResidual_exact_eq_truncErrorR (μ lam a L τ : ℝ) (M : ℕ)
    (f u w : ℝ × ℝ → ℝ) (l : ℕ) (p : ZMod M) :
    ncdStepResidual μ lam (spatialStep L M) τ
        (sampleSpaceTime a L τ M u) (sampleSpaceTime a L τ M w) l p =
      f (spatialNode a L M p, timeMidNode τ l) + truncErrorR μ lam a L τ M f u w l p := by
  simp [truncErrorR_apply]

/-- Exact midpoint residual identity in the homogeneous case (`f = 0`). -/
theorem ncdStepResidual_exact_eq_truncErrorRHom (μ lam a L τ : ℝ) (M : ℕ)
    (u w : ℝ × ℝ → ℝ) (l : ℕ) (p : ZMod M) :
    ncdStepResidual μ lam (spatialStep L M) τ
        (sampleSpaceTime a L τ M u) (sampleSpaceTime a L τ M w) l p =
      truncErrorRHom μ lam a L τ M u w l p := by simp

/-- Exact Padé auxiliary equation satisfied by sampled fields `(U, W)` with `truncErrorQ`. -/
theorem compactAux_exact_eq_truncErrorQ (a L τ : ℝ) (M : ℕ)
    (u w : ℝ × ℝ → ℝ) (l : ℕ) (p : ZMod M) :
    sampleSpaceTime a L τ M w l p =
      secondDiffX (spatialStep L M) (sampleSpaceTime a L τ M u l) p -
        (spatialStep L M ^ 2 / 12) *
          secondDiffX (spatialStep L M) (sampleSpaceTime a L τ M w l) p +
        truncErrorQ a L τ M u w l p := by
  simp only [truncErrorQ_apply, compactAuxResidual_apply]; ring

/-! ### Space-time mixed partial derivatives and uniform bounds -/

private noncomputable def pX (v : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun xt ↦ deriv (fun ξ ↦ v (ξ, xt.2)) xt.1

private lemma contDiff_pX {m : ℕ} {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (m + 1 : ℕ) v) :
    ContDiff ℝ (m : ℕ) (pX v) := by
  have heq : pX v = fun xt ↦ fderiv ℝ v xt (1, 0) := funext fun xt ↦
    ((hv.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt xt.1
      ((hasDerivAt_id xt.1).prodMk (hasDerivAt_const xt.1 xt.2))).deriv
  rw [heq]; fun_prop

private lemma pX_iterate_apply : ∀ (j : ℕ) (v : ℝ × ℝ → ℝ) (x t : ℝ),
    (pX^[j] v) (x, t) = iteratedDeriv j (fun ξ ↦ v (ξ, t)) x
  | 0, _, _, _ => by simp [iteratedDeriv_zero]
  | j + 1, v, x, t => by
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    change deriv (fun ξ ↦ (pX^[j] v) (ξ, t)) x = _; simp_rw [pX_iterate_apply j v]

private lemma contDiff_pX_iterate : ∀ (j m : ℕ) {v : ℝ × ℝ → ℝ},
    ContDiff ℝ (m + j : ℕ) v → ContDiff ℝ (m : ℕ) (pX^[j] v)
  | 0, _, _, hv => by simpa using hv
  | j + 1, m, _, hv => by
    rw [Function.iterate_succ_apply']
    exact contDiff_pX (contDiff_pX_iterate j (m + 1) (by convert hv using 2; omega))

private lemma exists_mixedPartial_bound {L T : ℝ} {u : ℝ × ℝ → ℝ} (j k n : ℕ)
    (hjk : j + k ≤ n) (hL : 0 < L) (hT : 0 < T) (hu : ContDiff ℝ (n : ℕ) u)
    (hper : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDeriv k (fun s ↦ iteratedDeriv j (fun ξ ↦ u (ξ, s)) x) t| ≤ B := by
  let ψ : ℝ × ℝ → ℝ := fun tx ↦ (pX^[j] u) (tx.2, tx.1)
  let Φ : ℝ × ℝ → ℝ := fun xt ↦ (pX^[k] ψ) (xt.2, xt.1)
  have hu_ord : ContDiff ℝ (((n - (j + k)) + k) + j : ℕ) u := by convert hu using 2; omega
  have hψ_cd : ContDiff ℝ ((n - (j + k)) + k : ℕ) ψ :=
    (contDiff_pX_iterate j ((n - (j + k)) + k) hu_ord).comp (by fun_prop)
  have hΦ_cont : Continuous Φ :=
    (contDiff_pX_iterate k (n - (j + k)) hψ_cd).continuous.comp (by fun_prop)
  have hΦ_eq : ∀ x t : ℝ, Φ (x, t) =
      iteratedDeriv k (fun s ↦ iteratedDeriv j (fun ξ ↦ u (ξ, s)) x) t := fun x t ↦ by
    dsimp [Φ, ψ]; rw [pX_iterate_apply]; simp_rw [pX_iterate_apply]
  have hΦ_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ Φ (x, t)) L := fun t ht x ↦ by
    have hioo : Set.EqOn (fun s ↦ Φ (x + L, s)) (fun s ↦ Φ (x, s)) (Set.Ioo 0 T) :=
      fun s hs ↦ by
        dsimp only; rw [hΦ_eq, hΦ_eq]; refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with τ hτ
        exact periodic_iteratedDeriv (fun y ↦ hper y τ hτ) j x
    have hcl := hioo.closure (hΦ_cont.comp (continuous_const.prodMk continuous_id))
      (hΦ_cont.comp (continuous_const.prodMk continuous_id))
    rw [closure_Ioo hT.ne] at hcl; exact hcl ht
  obtain ⟨z, _, hz⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Set.Icc 0 L ×ˢ Set.Icc 0 T) ⟨(0, 0), ⟨⟨le_rfl, hL.le⟩, ⟨le_rfl, hT.le⟩⟩⟩
    (continuous_abs.comp hΦ_cont).continuousOn
  refine ⟨|Φ z|, abs_nonneg _, fun x t ht ↦ ?_⟩; rw [← hΦ_eq x t]
  let m : ℤ := ⌊x / L⌋; let y : ℝ := x - (m : ℝ) * L
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x / L)) hL.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / L)) hL
  rw [div_mul_cancel₀ x hL.ne'] at h1 h2; have hshift := (hΦ_per t ht).int_mul m y
  rw [show y + (m : ℝ) * L = x by dsimp [y]; ring] at hshift
  rw [hshift]; exact hz ⟨⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩, ht⟩

private lemma exists_row_mixedPartial_bound {L T : ℝ} {u : ℝ × ℝ → ℝ} (k n : ℕ)
    (hL : 0 < L) (hT : 0 < T) (hu : ContDiff ℝ (n : ℕ) u)
    (hper : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) :
    ∀ m : ℕ, m + k ≤ n → ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ m, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDeriv k (fun s ↦ iteratedDeriv j (fun ξ ↦ u (ξ, s)) x) t| ≤ B
  | 0, h0 => by
    obtain ⟨B, hB0, hB⟩ := exists_mixedPartial_bound 0 k n h0 hL hT hu hper
    exact ⟨B, hB0, fun j hj x t ht ↦ Nat.eq_zero_of_le_zero hj ▸ hB x t ht⟩
  | m + 1, hm => by
    obtain ⟨B₁, hB₁0, hB₁⟩ := exists_row_mixedPartial_bound k n hL hT hu hper m (by omega)
    obtain ⟨B₂, _, hB₂⟩ := exists_mixedPartial_bound (m + 1) k n hm hL hT hu hper
    refine ⟨max B₁ B₂, le_trans hB₁0 (le_max_left _ _), fun j hj x t ht ↦ ?_⟩
    rcases Nat.of_le_succ hj with hle | rfl
    · exact (hB₁ j hle x t ht).trans (le_max_left _ _)
    · exact (hB₂ x t ht).trans (le_max_right _ _)

private lemma gridMaxNorm_diffs_sampleSpatial_le {M : ℕ} [NeZero M] {g : ℝ → ℝ}
    {a L C : ℝ} (hL : 0 < L) (hg_per : Function.Periodic g L)
    (hg_diff : Differentiable ℝ g) (hB : ∀ x : ℝ, |deriv g x| ≤ C) :
    gridMaxNorm (centerDiffX (spatialStep L M) (sampleSpatial a L M g)) ≤ C ∧
      gridMaxNorm (backwardDiffX (spatialStep L M) (sampleSpatial a L M g)) ≤ C ∧
      gridMaxNorm (forwardDiffX (spatialStep L M) (sampleSpatial a L M g)) ≤ C := by
  have hh := spatialStep_pos hL M; have hh2 := mul_pos zero_lt_two hh
  refine ⟨?_, ?_, ?_⟩ <;> rw [gridMaxNorm_apply] <;> refine Finset.sup'_le _ _ fun p _ ↦ ?_
  · rw [centerDiffX_sampleSpatial hg_per a p, abs_div, abs_of_pos hh2, div_le_iff₀ hh2]
    exact (abs_sub_le_of_deriv_le (by linarith) hg_diff (fun x _ ↦ hB x)).trans_eq (by ring)
  · obtain ⟨_, hm, h0⟩ := sampleSpatial_shifts hg_per a p
    rw [backwardDiffX_apply, h0, hm, one_div_mul_eq_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact (abs_sub_le_of_deriv_le (by linarith) hg_diff (fun x _ ↦ hB x)).trans_eq (by ring)
  · obtain ⟨hp, _, h0⟩ := sampleSpatial_shifts hg_per a p
    rw [forwardDiffX_apply, hp, h0, one_div_mul_eq_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact (abs_sub_le_of_deriv_le (by linarith) hg_diff (fun x _ ↦ hB x)).trans_eq (by ring)

/-- Uniform bound $C_0 \ge 0$ on $|u|, |u_x|, |u_{xx}|, |u_{xxx}|$ over
$\mathbb{R} \times [0, T]$ and on the discrete maximum norms of sampled grid functions and
their first spatial differences. -/
theorem exists_uniform_c0_bound {μ lam L T : ℝ} {φ : ℝ → ℝ} {f u w : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemWithSource μ lam L T φ f u w) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        |u (x, t)| ≤ C₀ ∧ |partialX u x t| ≤ C₀ ∧
          |partialXX u x t| ≤ C₀ ∧ |iteratedDeriv 3 (fun ξ ↦ u (ξ, t)) x| ≤ C₀) ∧
      (∀ (a τ : ℝ) (M : ℕ) [NeZero M] (l : ℕ), timeNode τ l ∈ Set.Icc 0 T →
        let h := spatialStep L M; let U := sampleSpaceTime a L τ M u
        let W := sampleSpaceTime a L τ M w
        gridMaxNorm (U l) ≤ C₀ ∧ gridMaxNorm (W l) ≤ C₀ ∧
          gridMaxNorm (centerDiffX h (U l)) ≤ C₀ ∧ gridMaxNorm (backwardDiffX h (U l)) ≤ C₀ ∧
          gridMaxNorm (forwardDiffX h (U l)) ≤ C₀ ∧ gridMaxNorm (centerDiffX h (W l)) ≤ C₀ ∧
          gridMaxNorm (backwardDiffX h (W l)) ≤ C₀ ∧
          gridMaxNorm (forwardDiffX h (W l)) ≤ C₀) := by
  have hu7 : ContDiff ℝ (7 : ℕ) u := by exact_mod_cast hu
  obtain ⟨_, hw_eq, hper, _⟩ := (isBBMBSystemWithSource_iff μ lam L T φ f u w).mp hsys
  obtain ⟨C₀, hC₀_nn, hB⟩ := exists_row_mixedPartial_bound 0 7 hL hT hu7 hper 3 (by omega)
  have hcont_bd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |u (x, t)| ≤ C₀ ∧ |partialX u x t| ≤ C₀ ∧
        |partialXX u x t| ≤ C₀ ∧ |iteratedDeriv 3 (fun ξ ↦ u (ξ, t)) x| ≤ C₀ := fun x t ht ↦
    ⟨by simpa [iteratedDeriv_zero] using hB 0 (by omega) x t ht,
      by simpa [partialX_apply, iteratedDeriv_zero, iteratedDeriv_one] using
        hB 1 (by omega) x t ht,
      by simpa [partialXX_apply, iteratedDeriv_zero] using hB 2 (by omega) x t ht,
      by simpa [iteratedDeriv_zero] using hB 3 (by omega) x t ht⟩
  refine ⟨C₀, hC₀_nn, hcont_bd, fun a τ M _ l htl ↦ ?_⟩; dsimp only
  have hUl : sampleSpaceTime a L τ M u l = sampleSpatial a L M (fun ξ ↦ u (ξ, timeNode τ l)) :=
    funext fun _ ↦ by rw [sampleSpaceTime_apply, sampleSpatial_apply]
  have hWl : sampleSpaceTime a L τ M w l =
      sampleSpatial a L M (fun ξ ↦ partialXX u ξ (timeNode τ l)) :=
    funext fun _ ↦ by rw [sampleSpaceTime_apply, sampleSpatial_apply, hw_eq _ _ htl]
  have hg_cd : ContDiff ℝ (7 : ℕ) (fun ξ ↦ u (ξ, timeNode τ l)) := hu7.comp (by fun_prop)
  have hg2_cd : ContDiff ℝ (5 : ℕ) (fun ξ ↦ partialXX u ξ (timeNode τ l)) := by
    rw [show (fun ξ ↦ partialXX u ξ (timeNode τ l)) = deriv^[2] (fun ξ ↦ u (ξ, timeNode τ l))
      by ext ξ; rw [partialXX_apply, iteratedDeriv_eq_iterate]]
    exact hg_cd.iterate_deriv' 5 2
  have hper_u : Function.Periodic (fun ξ ↦ u (ξ, timeNode τ l)) L := fun x ↦ hper x _ htl
  have hU_diffs := gridMaxNorm_diffs_sampleSpatial_le (M := M) (a := a) hL hper_u
    (hg_cd.differentiable (by simp))
    (fun x ↦ by rw [← partialX_apply]; exact (hcont_bd x _ htl).2.1)
  have hW_diffs := gridMaxNorm_diffs_sampleSpatial_le (M := M) (a := a) hL
    (fun x ↦ by simp only [partialXX_apply]; exact periodic_iteratedDeriv hper_u 2 x)
    (hg2_cd.differentiable (by simp)) (fun x ↦ by
      rw [show deriv (fun ξ ↦ partialXX u ξ (timeNode τ l)) x =
        iteratedDeriv 3 (fun ξ ↦ u (ξ, timeNode τ l)) x by
        simp only [partialXX_apply, ← iteratedDeriv_succ]]
      exact (hcont_bd x _ htl).2.2.2)
  rw [← hUl] at hU_diffs; rw [← hWl] at hW_diffs
  refine ⟨?_, ?_, hU_diffs.1, hU_diffs.2.1, hU_diffs.2.2,
    hW_diffs.1, hW_diffs.2.1, hW_diffs.2.2⟩
  · rw [gridMaxNorm_apply]; exact Finset.sup'_le _ _ fun p _ ↦ by
      rw [sampleSpaceTime_apply]; exact (hcont_bd _ _ htl).1
  · rw [gridMaxNorm_apply]; exact Finset.sup'_le _ _ fun p _ ↦ by
      rw [sampleSpaceTime_apply, hw_eq _ _ htl]; exact (hcont_bd _ _ htl).2.2.1

private lemma timeStep_nodes_mem {T : ℝ} {N l : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hl : l ∈ Finset.Icc 1 N) :
    let τ := T / (N : ℝ)
    0 < τ ∧ timeNode τ l = timeNode τ (l - 1) + τ ∧
      timeMidNode τ l = timeNode τ (l - 1) + τ / 2 ∧
      timeNode τ (l - 1) ∈ Set.Icc 0 T ∧ timeNode τ l ∈ Set.Icc 0 T ∧
      timeMidNode τ l ∈ Set.Ioo 0 T := by
  dsimp only; obtain ⟨hl1, hlN⟩ := Finset.mem_Icc.mp hl; set τ := T / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; have hτ_pos := div_pos hT hN_pos
  have ht0 : timeNode τ (l - 1) = ((l : ℝ) - 1) * τ := by
    rw [timeNode_apply, Nat.cast_sub hl1, Nat.cast_one]
  have ht1 : timeNode τ l = timeNode τ (l - 1) + τ := by rw [timeNode_apply, ht0]; ring
  have htm : timeMidNode τ l = timeNode τ (l - 1) + τ / 2 := by
    rw [timeMidNode_apply, ht0]; ring
  have hl_le_T : (l : ℝ) * τ ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlN)
    hτ_pos.le).trans_eq (mul_div_cancel₀ T hN_pos.ne')
  have ht0_mem : timeNode τ (l - 1) ∈ Set.Icc 0 T := by
    rw [ht0]; exact ⟨mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hl1)) hτ_pos.le,
      by linarith [hτ_pos, hl_le_T]⟩
  have ht1_mem : timeNode τ l ∈ Set.Icc 0 T := by
    rw [timeNode_apply]; exact ⟨by positivity, hl_le_T⟩
  exact ⟨hτ_pos, ht1, htm, ht0_mem, ht1_mem,
    by rw [htm]; exact ⟨by linarith [ht0_mem.1], by linarith [ht1_mem.2, ht1]⟩⟩

private lemma abs_pX_cn_avg_le {T : ℝ} {u : ℝ × ℝ → ℝ} (hu7 : ContDiff ℝ (7 : ℕ) u)
    {B2 B3 x₀ t₀ τ : ℝ} (hτ : 0 < τ) (hsub : Set.Icc t₀ (t₀ + τ) ⊆ Set.Icc 0 T)
    (hB2 : ∀ j ≤ 2, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDeriv 2 (fun s ↦ iteratedDeriv j (fun ξ ↦ u (ξ, s)) x) t| ≤ B2)
    (hB3 : ∀ j ≤ 2, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDeriv 3 (fun s ↦ iteratedDeriv j (fun ξ ↦ u (ξ, s)) x) t| ≤ B3)
    (j : ℕ) (hj : j ≤ 2) :
    let g := fun s ↦ (pX^[j] u) (x₀, s)
    |(g (t₀ + τ) - g t₀) / τ - deriv g (t₀ + τ / 2)| ≤ (1 / 24 : ℝ) * B3 * τ ^ 2 ∧
      |(1 / 2 : ℝ) * (g (t₀ + τ) + g t₀) - g (t₀ + τ / 2)| ≤ (1 / 8 : ℝ) * B2 * τ ^ 2 := by
  dsimp only
  have hu_ord : ContDiff ℝ ((7 - j) + j : ℕ) u := by convert hu7 using 2; omega
  have hg_cd : ContDiff ℝ (7 - j : ℕ) (fun s ↦ (pX^[j] u) (x₀, s)) :=
    (contDiff_pX_iterate j (7 - j) hu_ord).comp (by fun_prop)
  have hg_eq : (fun s ↦ (pX^[j] u) (x₀, s)) = fun s ↦ iteratedDeriv j (fun ξ ↦ u (ξ, s)) x₀ :=
    funext fun s ↦ pX_iterate_apply j u x₀ s
  refine ⟨NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le hτ
      (hg_cd.contDiffOn.of_le (by exact_mod_cast (show 3 ≤ 7 - j by omega)))
      (fun s hs ↦ by rw [hg_eq]; exact hB3 j hj x₀ s (hsub hs)), ?_⟩
  simpa [NumericalAnalysis.thetaWeight_zero, NumericalAnalysis.thetaTime_zero, add_comm] using
    NumericalAnalysis.abs_thetaWeight_sub_eval_le (f := fun s ↦ (pX^[j] u) (x₀, s))
      (t₀ := t₀) (dt := τ) (θ := 0) (M₂ := B2) (n := 0) ⟨by norm_num, by norm_num⟩ hτ.le
      (by simpa using (hg_cd.of_le (by exact_mod_cast (show 2 ≤ 7 - j by omega))).contDiffOn)
      (fun s hs ↦ by rw [hg_eq]; exact hB2 j hj x₀ s (hsub (by simpa using hs)))

private lemma linComb_slice {L T : ℝ} {u : ℝ × ℝ → ℝ} (hu7 : ContDiff ℝ (7 : ℕ) u)
    (hper : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t))
    {t₁ t₀ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₀ : t₀ ∈ Set.Icc 0 T) (c₁ c₀ : ℝ) :
    let g := fun x ↦ c₁ * u (x, t₁) + c₀ * u (x, t₀)
    ContDiff ℝ 6 g ∧ Function.Periodic g L ∧ ∀ j ≤ 7, ∀ x : ℝ,
      iteratedDeriv j g x =
        c₁ * iteratedDeriv j (fun ξ ↦ u (ξ, t₁)) x +
          c₀ * iteratedDeriv j (fun ξ ↦ u (ξ, t₀)) x := by
  dsimp only
  have hu1 : ContDiff ℝ (7 : ℕ) (fun x ↦ u (x, t₁)) := hu7.comp (by fun_prop)
  have hu0 : ContDiff ℝ (7 : ℕ) (fun x ↦ u (x, t₀)) := hu7.comp (by fun_prop)
  have hcd7 : ContDiff ℝ (7 : ℕ) (fun x ↦ c₁ * u (x, t₁) + c₀ * u (x, t₀)) :=
    (contDiff_const.mul hu1).add (contDiff_const.mul hu0)
  have hcd6 : ContDiff ℝ 6 (fun x ↦ c₁ * u (x, t₁) + c₀ * u (x, t₀)) := by
    exact_mod_cast hcd7.of_le (by norm_num : (6 : ℕ∞ω) ≤ 7)
  refine ⟨hcd6, fun x ↦ by dsimp only; rw [hper x t₁ ht₁, hper x t₀ ht₀], fun j hj x ↦ ?_⟩
  rw [iteratedDeriv_fun_add ((contDiff_const.mul hu1).contDiffAt.of_le (by exact_mod_cast hj))
      ((contDiff_const.mul hu0).contDiffAt.of_le (by exact_mod_cast hj)),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

/-- Uniform truncation error bounds for an exact smooth solution `(u, w)` of the periodic BBMB
order-reduced system with source `f`: $|R_p^{l - 1/2}| \le C_{\mathrm{tr}}(\tau^2 + h^4)$,
$|Q_p^l| \le C_{\mathrm{tr}} h^4$, and $|\delta_t Q_p^{l - 1/2}| \le C_{\mathrm{tr}} h^4$. -/
theorem exists_truncation_bounds {μ lam L T : ℝ} {φ : ℝ → ℝ} {f u w : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemWithSource μ lam L T φ f u w) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N : ℕ), 0 < N →
        let τ := T / (N : ℝ)
        (∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
          |truncErrorR μ lam a L τ M f u w l p| ≤ C_tr * (τ ^ 2 + spatialStep L M ^ 4)) ∧
        (∀ l ∈ Finset.Icc 0 N, ∀ p : ZMod M,
          |truncErrorQ a L τ M u w l p| ≤ C_tr * spatialStep L M ^ 4) ∧
        (∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
          |timeDiff τ (truncErrorQ a L τ M u w) l p| ≤ C_tr * spatialStep L M ^ 4) := by
  have hu7 : ContDiff ℝ (7 : ℕ) u := by exact_mod_cast hu
  obtain ⟨hpde, hw_eq, hper, _⟩ := (isBBMBSystemWithSource_iff μ lam L T φ f u w).mp hsys
  obtain ⟨B0, hB0_nn, hB0⟩ := exists_row_mixedPartial_bound 0 7 hL hT hu7 hper 6 (by omega)
  obtain ⟨B61, hB61_nn, hB61⟩ := exists_mixedPartial_bound 6 1 7 (by omega) hL hT hu7 hper
  obtain ⟨B2, hB2_nn, hB2⟩ := exists_row_mixedPartial_bound 2 7 hL hT hu7 hper 2 (by omega)
  obtain ⟨B3, hB3_nn, hB3⟩ := exists_row_mixedPartial_bound 3 7 hL hT hu7 hper 2 (by omega)
  let C_psi := ((13 / 360 : ℝ) + (1 / 9 : ℝ) + (7 / 36 : ℝ)) * B0 * B0
  let C_tau := (1 / 24 : ℝ) * B3 + |μ| * ((1 / 24 : ℝ) * B3) +
    (1 / 4 : ℝ) * B0 * B2 + (1 / 8 : ℝ) * B2 + |lam| * ((1 / 8 : ℝ) * B2)
  let C_h := C_psi + (13 / 360 : ℝ) * B0 + (7 / 720 : ℝ) * B0 + (7 / 720 : ℝ) * B61
  let C_tr := C_tau + C_h + 1
  have hCpsi_nn : 0 ≤ C_psi := by dsimp [C_psi]; positivity
  have hCtau_nn : 0 ≤ C_tau := by dsimp [C_tau]; positivity
  have hCh_nn : 0 ≤ C_h := by dsimp [C_h]; positivity
  refine ⟨C_tr, by dsimp [C_tr]; positivity, fun a M _ N hN ↦ ?_⟩
  dsimp only; set τ := T / (N : ℝ); set h := spatialStep L M
  have hw_st : ∀ m, timeNode τ m ∈ Set.Icc 0 T → sampleSpaceTime a L τ M w m =
      sampleSpatial a L M (iteratedDeriv 2 fun x ↦ u (x, timeNode τ m)) := fun m hm ↦
    funext fun _ ↦ by
      rw [sampleSpaceTime_apply, sampleSpatial_apply, hw_eq _ _ hm, partialXX_apply]
  refine ⟨fun l hl p ↦ ?_, fun l hl p ↦ ?_, fun l hl p ↦ ?_⟩
  · obtain ⟨hτ_pos, ht₁_eq, htm_eq, ht₀_mem, ht₁_mem, htm_ioo⟩ := timeStep_nodes_mem hT hN hl
    set t₀ := timeNode τ (l - 1); set t₁ := timeNode τ l; set tm := timeMidNode τ l
    set x₀ := spatialNode a L M p
    have htm_mem : tm ∈ Set.Icc 0 T := ⟨htm_ioo.1.le, htm_ioo.2.le⟩
    have hsub : Set.Icc t₀ (t₀ + τ) ⊆ Set.Icc 0 T :=
      fun _ hs ↦ ⟨by linarith [ht₀_mem.1, hs.1], by linarith [ht₁_mem.2, ht₁_eq, hs.2]⟩
    obtain ⟨hCN0, hAv0⟩ := abs_pX_cn_avg_le hu7 hτ_pos hsub hB2 hB3 0 (by omega) (x₀ := x₀)
    obtain ⟨_, hAv1⟩ := abs_pX_cn_avg_le hu7 hτ_pos hsub hB2 hB3 1 (by omega) (x₀ := x₀)
    obtain ⟨hCN2, hAv2⟩ := abs_pX_cn_avg_le hu7 hτ_pos hsub hB2 hB3 2 (by omega) (x₀ := x₀)
    have hpX0 : (fun s ↦ (pX^[0] u) (x₀, s)) = fun s ↦ u (x₀, s) := rfl
    have hpX1 : (fun s ↦ (pX^[1] u) (x₀, s)) = partialX u x₀ :=
      funext fun s ↦ by rw [pX_iterate_apply, partialX_apply, iteratedDeriv_one]
    have hpX2 : (fun s ↦ (pX^[2] u) (x₀, s)) = partialXX u x₀ :=
      funext fun s ↦ by rw [pX_iterate_apply, partialXX_apply]
    rw [hpX0, ← ht₁_eq, ← htm_eq, ← partialT_apply] at hCN0
    rw [hpX0, ← ht₁_eq, ← htm_eq] at hAv0
    rw [hpX1, ← ht₁_eq, ← htm_eq] at hAv1
    have hw_t_eq : deriv (partialXX u x₀) tm = partialT w x₀ tm := by
      rw [partialT_apply]; refine (Filter.EventuallyEq.deriv_eq ?_).symm
      filter_upwards [Icc_mem_nhds htm_ioo.1 htm_ioo.2] with s hs; exact hw_eq x₀ s hs
    rw [hpX2, ← ht₁_eq, ← htm_eq, hw_t_eq, ← hw_eq x₀ t₁ ht₁_mem, ← hw_eq x₀ t₀ ht₀_mem] at hCN2
    rw [hpX2, ← ht₁_eq, ← htm_eq, ← hw_eq x₀ t₁ ht₁_mem, ← hw_eq x₀ t₀ ht₀_mem,
      ← hw_eq x₀ tm htm_mem] at hAv2
    obtain ⟨hub_cd6, hub_per, hub_iter⟩ :=
      linComb_slice hu7 hper ht₁_mem ht₀_mem (1 / 2) (1 / 2)
    set u_bar := fun x ↦ (1 / 2 : ℝ) * u (x, t₁) + (1 / 2 : ℝ) * u (x, t₀)
    have hub_cd5 : ContDiff ℝ 5 u_bar := hub_cd6.of_le (by norm_num)
    have hub_B : ∀ j ≤ 5, ∀ x : ℝ, |iteratedDeriv j u_bar x| ≤ B0 := fun j hj x ↦ by
      rw [hub_iter j (by omega) x, ← mul_add]
      exact (abs_cmul_add_le (c := (1 / 2 : ℝ)) (by norm_num)
        (by simpa [iteratedDeriv_zero] using hB0 j (by omega) x t₁ ht₁_mem)
        (by simpa [iteratedDeriv_zero] using hB0 j (by omega) x t₀ ht₀_mem)).trans_eq (by ring)
    set U := sampleSpaceTime a L τ M u; set W := sampleSpaceTime a L τ M w
    have hU_avg : timeAvg U l = sampleSpatial a L M u_bar := funext fun _ ↦ by
      simp [U, u_bar, t₁, t₀]; ring
    have hW_avg : timeAvg W l = sampleSpatial a L M (iteratedDeriv 2 u_bar) := funext fun _ ↦ by
      simp only [W, timeAvg_apply, hw_st l ht₁_mem, hw_st (l - 1) ht₀_mem, sampleSpatial_apply,
        hub_iter 2 (by omega), t₁, t₀]; ring
    have hSp_burgers : |u_bar x₀ * deriv u_bar x₀ -
        (advectionPsi h (timeAvg U l) (timeAvg U l) p -
          (h ^ 2 / 2) * advectionPsi h (timeAvg W l) (timeAvg U l) p)| ≤ C_psi * h ^ 4 := by
      rw [hU_avg, hW_avg]; exact (abs_burgersCompact_grid_le hL hub_cd5 hub_per
        (fun x ↦ by simpa [iteratedDeriv_zero] using hub_B 0 (by omega) x)
        (fun x ↦ by simpa [iteratedDeriv_one] using hub_B 1 (by omega) x)
        (hub_B 2 (by omega)) (hub_B 3 (by omega)) (hub_B 4 (by omega))
        (hub_B 5 (by omega)) p).trans_eq (by dsimp [C_psi]; ring)
    have hSp_ux : |deriv u_bar x₀ - (centerDiffX h (timeAvg U l) p -
        (h ^ 2 / 6) * centerDiffX h (timeAvg W l) p)| ≤ (13 / 360 : ℝ) * B0 * h ^ 4 := by
      rw [hU_avg, hW_avg]; exact abs_firstDerivCompact_grid_le hL hub_cd5 hub_per
        (hub_B 5 (by omega)) p
    have hub_d : deriv u_bar x₀ = (1 / 2 : ℝ) * (partialX u x₀ t₁ + partialX u x₀ t₀) := by
      rw [← iteratedDeriv_one, hub_iter 1 (by omega) x₀, iteratedDeriv_one, iteratedDeriv_one,
        partialX_apply, partialX_apply]; ring
    have hub0 : u_bar x₀ = (1 / 2 : ℝ) * (u (x₀, t₁) + u (x₀, t₀)) := by dsimp [u_bar]; ring
    have hd_sub : |deriv u_bar x₀ - partialX u x₀ tm| ≤ (1 / 8 : ℝ) * B2 * τ ^ 2 := by
      rw [hub_d]; exact hAv1
    have hu_sub : |u_bar x₀ - u (x₀, tm)| ≤ (1 / 8 : ℝ) * B2 * τ ^ 2 := by
      rw [hub0]; exact hAv0
    have hProd_t : |u_bar x₀ * deriv u_bar x₀ - u (x₀, tm) * partialX u x₀ tm| ≤
        (1 / 4 : ℝ) * B0 * B2 * τ ^ 2 := by
      rw [show u_bar x₀ * deriv u_bar x₀ - u (x₀, tm) * partialX u x₀ tm =
        1 * (u_bar x₀ - u (x₀, tm)) * deriv u_bar x₀ +
          1 * u (x₀, tm) * (deriv u_bar x₀ - partialX u x₀ tm) by ring]
      exact (abs_add_le _ _).trans ((add_le_add
        (abs_cmul_mul_le (c := 1) (by norm_num) hu_sub
          (by simpa [iteratedDeriv_one] using hub_B 1 (by omega) x₀))
        (abs_cmul_mul_le (c := 1) (by norm_num)
          (by simpa [iteratedDeriv_zero] using hB0 0 (by omega) x₀ tm htm_mem) hd_sub)).trans_eq
        (by ring))
    have hmu_bd : |μ * ((w (x₀, t₁) - w (x₀, t₀)) / τ - partialT w x₀ tm)| ≤
        |μ| * ((1 / 24 : ℝ) * B3 * τ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hCN2 (abs_nonneg μ)
    have hlam_bd : |lam * ((1 / 2 : ℝ) * (w (x₀, t₁) + w (x₀, t₀)) - w (x₀, tm))| ≤
        |lam| * ((1 / 8 : ℝ) * B2 * τ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAv2 (abs_nonneg lam)
    rw [show truncErrorR μ lam a L τ M f u w l p =
        ((u (x₀, t₁) - u (x₀, t₀)) / τ - partialT u x₀ tm) -
          μ * ((w (x₀, t₁) - w (x₀, t₀)) / τ - partialT w x₀ tm) -
          (u_bar x₀ * deriv u_bar x₀ - (advectionPsi h (timeAvg U l) (timeAvg U l) p -
            (h ^ 2 / 2) * advectionPsi h (timeAvg W l) (timeAvg U l) p)) +
          (u_bar x₀ * deriv u_bar x₀ - u (x₀, tm) * partialX u x₀ tm) -
          (deriv u_bar x₀ - (centerDiffX h (timeAvg U l) p -
            (h ^ 2 / 6) * centerDiffX h (timeAvg W l) p)) +
          ((1 / 2 : ℝ) * (partialX u x₀ t₁ + partialX u x₀ t₀) - partialX u x₀ tm) -
          lam * ((1 / 2 : ℝ) * (w (x₀, t₁) + w (x₀, t₀)) - w (x₀, tm)) by
      rw [truncErrorR_apply, ← hpde x₀ tm htm_mem, ncdStepResidual_apply, timeDiff_apply,
        timeDiff_apply, timeAvg_apply, sampleSpaceTime_apply, sampleSpaceTime_apply,
        sampleSpaceTime_apply, sampleSpaceTime_apply, hub_d]
      dsimp only [U, W, h, x₀, t₁, t₀]; ring]
    have hsum := ((abs_seven_le _ _ _ _ _ _ _).trans
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add hCN0 hmu_bd) hSp_burgers) hProd_t) hSp_ux) hAv1) hlam_bd)).trans_eq
      (show (1 / 24 : ℝ) * B3 * τ ^ 2 + |μ| * ((1 / 24 : ℝ) * B3 * τ ^ 2) + C_psi * h ^ 4 +
          (1 / 4 : ℝ) * B0 * B2 * τ ^ 2 + (13 / 360 : ℝ) * B0 * h ^ 4 +
          (1 / 8 : ℝ) * B2 * τ ^ 2 + |lam| * ((1 / 8 : ℝ) * B2 * τ ^ 2) =
        C_tau * τ ^ 2 + (C_psi + (13 / 360 : ℝ) * B0) * h ^ 4 by dsimp [C_tau]; ring)
    have hc1 : C_tau ≤ C_tr := by dsimp [C_tr]; linarith [hCh_nn]
    have hc2 : C_psi + (13 / 360 : ℝ) * B0 ≤ C_tr := by
      dsimp [C_tr, C_h]; linarith [hCtau_nn, hB0_nn, hB61_nn]
    exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg τ))
      (mul_le_mul_of_nonneg_right hc2 (by positivity))).trans_eq (by ring))
  · obtain ⟨_, hlN⟩ := Finset.mem_Icc.mp hl
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have htl_mem : timeNode τ l ∈ Set.Icc 0 T := by
      rw [timeNode_apply]; exact ⟨by positivity, (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hlN) (div_pos hT hN_pos).le).trans_eq (mul_div_cancel₀ T hN_pos.ne')⟩
    let gl : ℝ → ℝ := fun x ↦ u (x, timeNode τ l)
    have hgl_cd : ContDiff ℝ 6 gl := by
      exact_mod_cast (hu7.comp (by fun_prop)).of_le (by norm_num : (6 : ℕ∞ω) ≤ 7)
    have hUl : sampleSpaceTime a L τ M u l = sampleSpatial a L M gl :=
      funext fun _ ↦ by rw [sampleSpaceTime_apply, sampleSpatial_apply]
    have hbd := abs_secondDerivPade_grid_le (a := a) hL hgl_cd (fun x ↦ hper x _ htl_mem)
      (fun x ↦ by simpa [gl, iteratedDeriv_zero] using hB0 6 (by omega) x _ htl_mem) p
    dsimp only at hbd
    rw [show truncErrorQ a L τ M u w l p = iteratedDeriv 2 gl (spatialNode a L M p) -
      (secondDiffX h (sampleSpatial a L M gl) p -
        (h ^ 2 / 12) * secondDiffX h (sampleSpatial a L M (iteratedDeriv 2 gl)) p) by
      rw [truncErrorQ_apply, compactAuxResidual_apply, hUl, hw_st l htl_mem,
        sampleSpatial_apply]; ring]
    have hle : (7 / 720 : ℝ) * B0 ≤ C_tr := by
      dsimp [C_tr, C_h]; linarith [hCtau_nn, hCpsi_nn, hB0_nn, hB61_nn]
    exact hbd.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · obtain ⟨hτ_pos, ht₁_eq, _, ht₀_mem, ht₁_mem, _⟩ := timeStep_nodes_mem hT hN hl
    set t₀ := timeNode τ (l - 1); set t₁ := timeNode τ l
    obtain ⟨hdl_cd6, hdl_per, hdl_iter⟩ :=
      linComb_slice hu7 hper ht₁_mem ht₀_mem (1 / τ) (-(1 / τ))
    set dl := fun x ↦ (1 / τ) * u (x, t₁) + -(1 / τ) * u (x, t₀)
    have hdl_B6 : ∀ x : ℝ, |iteratedDeriv 6 dl x| ≤ B61 := fun x ↦ by
      rw [hdl_iter 6 (by omega) x, show (1 / τ) * iteratedDeriv 6 (fun ξ ↦ u (ξ, t₁)) x +
        -(1 / τ) * iteratedDeriv 6 (fun ξ ↦ u (ξ, t₀)) x =
        (iteratedDeriv 6 (fun ξ ↦ u (ξ, t₁)) x - iteratedDeriv 6 (fun ξ ↦ u (ξ, t₀)) x) / τ
        by ring, abs_div, abs_of_pos hτ_pos, div_le_iff₀ hτ_pos]
      let φ6 : ℝ → ℝ := fun s ↦ iteratedDeriv 6 (fun ξ ↦ u (ξ, s)) x
      have hφ6_cd : ContDiff ℝ (1 : ℕ) φ6 := by
        rw [show φ6 = fun s ↦ (pX^[6] u) (x, s) by ext s; rw [pX_iterate_apply]]
        exact (contDiff_pX_iterate 6 1 hu7).comp (by fun_prop)
      exact (abs_sub_le_of_deriv_le (g := φ6) (by linarith)
        (hφ6_cd.differentiable (by simp)) (fun s hs ↦ by
          simpa [φ6, iteratedDeriv_one] using hB61 x s
            ⟨by linarith [ht₀_mem.1, hs.1], by linarith [ht₁_mem.2, hs.2]⟩)).trans_eq
        (by rw [ht₁_eq]; ring)
    have hbd := abs_secondDerivPade_grid_le (a := a) hL hdl_cd6 hdl_per hdl_B6 p
    dsimp only at hbd
    rw [show timeDiff τ (truncErrorQ a L τ M u w) l p = iteratedDeriv 2 dl (spatialNode a L M p)
      - (secondDiffX h (sampleSpatial a L M dl) p -
          (h ^ 2 / 12) * secondDiffX h (sampleSpatial a L M (iteratedDeriv 2 dl)) p) by
      simp only [timeDiff_apply, truncErrorQ_apply, hw_st l ht₁_mem, hw_st (l - 1) ht₀_mem,
        compactAuxResidual_apply, secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply,
        sampleSpaceTime_apply, sampleSpatial_apply, hdl_iter 2 (by omega), dl, t₁, t₀]; ring]
    have hle : (7 / 720 : ℝ) * B61 ≤ C_tr := by
      dsimp [C_tr, C_h]; linarith [hCtau_nn, hCpsi_nn, hB0_nn]
    exact hbd.trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-- Homogeneous specialization of `exists_truncation_bounds` for an exact smooth solution
`(u, w)` of `IsBBMBSystemSolution` (`f = 0`). -/
theorem exists_truncation_bounds_hom {μ lam L T : ℝ} {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N : ℕ), 0 < N →
        let τ := T / (N : ℝ)
        (∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
          |truncErrorRHom μ lam a L τ M u w l p| ≤ C_tr * (τ ^ 2 + spatialStep L M ^ 4)) ∧
        (∀ l ∈ Finset.Icc 0 N, ∀ p : ZMod M,
          |truncErrorQ a L τ M u w l p| ≤ C_tr * spatialStep L M ^ 4) ∧
        (∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
          |timeDiff τ (truncErrorQ a L τ M u w) l p| ≤ C_tr * spatialStep L M ^ 4) := by
  rw [isBBMBSystemSolution_def] at hsys
  obtain ⟨C_tr, hpos, hbd⟩ := exists_truncation_bounds hL hT hu hsys
  refine ⟨C_tr, hpos, fun a M _ N hN ↦ ?_⟩; obtain ⟨hR, hQ, hdtQ⟩ := hbd a M N hN
  exact ⟨fun l hl p ↦ by rw [truncErrorRHom_apply]; simpa using hR l hl p, hQ, hdtQ⟩

end Papers.arxiv_2601_00193
