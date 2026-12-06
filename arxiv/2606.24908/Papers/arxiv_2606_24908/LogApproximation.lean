module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "On common values of $F_n$
   and Nathanson's totient function $\Phi(m)$", arXiv:2606.24908 (v1),
   https://arxiv.org/abs/2606.24908v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# High-Precision Logarithm Bounds & Continued Fraction Convergents (`arXiv:2606.24908`, Section 3)

This module establishes 42-digit certified rational enclosures for $\log 2$, $\log 5$,
$\log \phi$, $\gamma = \log 2 / \log \phi$, and $\mu = \log \sqrt{5} / \log \phi$, together
with rational bounds on $\log(32/27)$, $\log(\phi / 1.5)$, and $\log(4.5 / \log \phi)$ and the
exact continued fraction convergent evaluations for $\gamma$ (including $p_{37}/q_{37}$ and
$p_{36}/q_{36}$ used in Section 3 of `arXiv:2606.24908v1`).
-/

public section

namespace Papers.arxiv_2606_24908

/-- Truncated Taylor lower bound $\sum_{k=1}^{n} x^k / k - x^{n+1} / (1 - x)$ for
$-\log(1 - x)$. -/
@[expose] def taylorLogLower (x : ℚ) (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range n, x ^ (k + 1) / ((k + 1 : ℕ) : ℚ)) - x ^ (n + 1) / (1 - x)

/-- Truncated Taylor upper bound $\sum_{k=1}^{n} x^k / k + x^{n+1} / (1 - x)$ for
$-\log(1 - x)$. -/
@[expose] def taylorLogUpper (x : ℚ) (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range n, x ^ (k + 1) / ((k + 1 : ℕ) : ℚ)) + x ^ (n + 1) / (1 - x)

/-- Lower bound $\sum_{k=1}^n x^k / k - x^{n+1} / (1 - x) \le -\log(1 - x)$ for $0 \le x < 1$. -/
theorem taylorLogLower_le_neg_log_one_sub {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (taylorLogLower x n : ℝ) ≤ -Real.log (1 - (x : ℝ)) := by
  have hx0R : (0 : ℝ) ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx0
  have hx1R : (x : ℝ) < 1 := by exact_mod_cast hx1
  set S : ℝ := ∑ i ∈ Finset.range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1)
  have habs : |-Real.log (1 - (x : ℝ)) - S| ≤ (x : ℝ) ^ (n + 1) / (1 - (x : ℝ)) := by
    have h := Real.abs_log_sub_add_sum_range_le (abs_lt.mpr ⟨by linarith, hx1R⟩) n
    rw [abs_of_nonneg hx0R, ← sub_neg_eq_add, abs_sub_comm] at h
    exact h
  have hcast : (taylorLogLower x n : ℝ) = S - (x : ℝ) ^ (n + 1) / (1 - (x : ℝ)) := by
    simp [taylorLogLower, S]
  rw [hcast]
  have h1 := (abs_le.mp habs).1
  linarith

/-- Upper bound $-\log(1 - x) \le \sum_{k=1}^n x^k / k + x^{n+1} / (1 - x)$ for $0 \le x < 1$. -/
theorem neg_log_one_sub_le_taylorLogUpper {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    -Real.log (1 - (x : ℝ)) ≤ (taylorLogUpper x n : ℝ) := by
  have hx0R : (0 : ℝ) ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx0
  have hx1R : (x : ℝ) < 1 := by exact_mod_cast hx1
  set S : ℝ := ∑ i ∈ Finset.range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1)
  have habs : |-Real.log (1 - (x : ℝ)) - S| ≤ (x : ℝ) ^ (n + 1) / (1 - (x : ℝ)) := by
    have h := Real.abs_log_sub_add_sum_range_le (abs_lt.mpr ⟨by linarith, hx1R⟩) n
    rw [abs_of_nonneg hx0R, ← sub_neg_eq_add, abs_sub_comm] at h
    exact h
  have hcast : (taylorLogUpper x n : ℝ) = S + (x : ℝ) ^ (n + 1) / (1 - (x : ℝ)) := by
    simp [taylorLogUpper, S]
  rw [hcast]
  have h2 := (abs_le.mp habs).2
  linarith

private lemma neg_log_one_sub_16_mem :
    (taylorLogLower (1 / 16) 44 : ℝ) ≤ -Real.log (1 - (1 / 16 : ℝ)) ∧
      -Real.log (1 - (1 / 16 : ℝ)) ≤ (taylorLogUpper (1 / 16) 44 : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using taylorLogLower_le_neg_log_one_sub (x := 1 / 16) (by norm_num) (by norm_num) 44
  · simpa using neg_log_one_sub_le_taylorLogUpper (x := 1 / 16) (by norm_num) (by norm_num) 44

private lemma neg_log_one_sub_25_mem :
    (taylorLogLower (1 / 25) 38 : ℝ) ≤ -Real.log (1 - (1 / 25 : ℝ)) ∧
      -Real.log (1 - (1 / 25 : ℝ)) ≤ (taylorLogUpper (1 / 25) 38 : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using taylorLogLower_le_neg_log_one_sub (x := 1 / 25) (by norm_num) (by norm_num) 38
  · simpa using neg_log_one_sub_le_taylorLogUpper (x := 1 / 25) (by norm_num) (by norm_num) 38

private lemma neg_log_one_sub_81_mem :
    (taylorLogLower (1 / 81) 28 : ℝ) ≤ -Real.log (1 - (1 / 81 : ℝ)) ∧
      -Real.log (1 - (1 / 81 : ℝ)) ≤ (taylorLogUpper (1 / 81) 28 : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using taylorLogLower_le_neg_log_one_sub (x := 1 / 81) (by norm_num) (by norm_num) 28
  · simpa using neg_log_one_sub_le_taylorLogUpper (x := 1 / 81) (by norm_num) (by norm_num) 28

private lemma log_two_three_five_identities :
    Real.log 2 =
        7 * (-Real.log (1 - (1 / 16 : ℝ))) + 5 * (-Real.log (1 - (1 / 25 : ℝ))) +
          3 * (-Real.log (1 - (1 / 81 : ℝ))) ∧
      Real.log 3 =
        11 * (-Real.log (1 - (1 / 16 : ℝ))) + 8 * (-Real.log (1 - (1 / 25 : ℝ))) +
          5 * (-Real.log (1 - (1 / 81 : ℝ))) ∧
      Real.log 5 =
        16 * (-Real.log (1 - (1 / 16 : ℝ))) + 12 * (-Real.log (1 - (1 / 25 : ℝ))) +
          7 * (-Real.log (1 - (1 / 81 : ℝ))) := by
  have hl16 : -Real.log (1 - (1 / 16 : ℝ)) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    have h1 : 1 - (1 / 16 : ℝ) = (3 * 5) / (2 : ℝ) ^ 4 := by norm_num
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    push_cast
    ring
  have hl25 : -Real.log (1 - (1 / 25 : ℝ)) = 2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
    have h1 : 1 - (1 / 25 : ℝ) = ((2 : ℝ) ^ 3 * 3) / (5 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hl81 : -Real.log (1 - (1 / 81 : ℝ)) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    have h1 : 1 - (1 / 81 : ℝ) = ((2 : ℝ) ^ 4 * 5) / (3 : ℝ) ^ 4 := by norm_num
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Rational lower bound for $\log 2$ accurate to $10^{-45}$. -/
@[expose] def log2Lo : ℚ :=
  693147180559945309417232121458176568075500134 / 10 ^ 45

/-- Rational upper bound for $\log 2$ accurate to $10^{-45}$. -/
@[expose] def log2Hi : ℚ :=
  693147180559945309417232121458176568075500135 / 10 ^ 45

/-- Rational lower bound for $\log 3$ accurate to $10^{-45}$. -/
@[expose] def log3Lo : ℚ :=
  1098612288668109691395245236922525704647490557 / 10 ^ 45

/-- Rational upper bound for $\log 3$ accurate to $10^{-45}$. -/
@[expose] def log3Hi : ℚ :=
  1098612288668109691395245236922525704647490558 / 10 ^ 45

/-- Rational lower bound for $\log 5$ accurate to $10^{-45}$. -/
@[expose] def log5Lo : ℚ :=
  1609437912434100374600759333226187639525601354 / 10 ^ 45

/-- Rational upper bound for $\log 5$ accurate to $10^{-45}$. -/
@[expose] def log5Hi : ℚ :=
  1609437912434100374600759333226187639525601355 / 10 ^ 45

/-- 45-digit enclosure for $\log 2$. -/
theorem log_two_mem_Icc : (log2Lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Hi : ℝ) := by
  obtain ⟨h16l, h16u⟩ := neg_log_one_sub_16_mem
  obtain ⟨h25l, h25u⟩ := neg_log_one_sub_25_mem
  obtain ⟨h81l, h81u⟩ := neg_log_one_sub_81_mem
  obtain ⟨hid2, _, _⟩ := log_two_three_five_identities
  have hqlo :
      log2Lo ≤
        7 * taylorLogLower (1 / 16) 44 + 5 * taylorLogLower (1 / 25) 38 +
          3 * taylorLogLower (1 / 81) 28 := by
    norm_num [log2Lo, taylorLogLower, Finset.sum_range_succ]
  have hqhi :
      7 * taylorLogUpper (1 / 16) 44 + 5 * taylorLogUpper (1 / 25) 38 +
        3 * taylorLogUpper (1 / 81) 28 ≤ log2Hi := by
    norm_num [log2Hi, taylorLogUpper, taylorLogLower, Finset.sum_range_succ]
  have hrlo :
      (log2Lo : ℝ) ≤
        7 * (taylorLogLower (1 / 16) 44 : ℝ) + 5 * (taylorLogLower (1 / 25) 38 : ℝ) +
          3 * (taylorLogLower (1 / 81) 28 : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hqlo
    push_cast at h
    exact h
  have hrhi :
      7 * (taylorLogUpper (1 / 16) 44 : ℝ) + 5 * (taylorLogUpper (1 / 25) 38 : ℝ) +
        3 * (taylorLogUpper (1 / 81) 28 : ℝ) ≤ (log2Hi : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hqhi
    push_cast at h
    exact h
  refine ⟨?_, ?_⟩ <;> linarith

/-- 45-digit enclosure for $\log 3$. -/
theorem log_three_mem_Icc : (log3Lo : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (log3Hi : ℝ) := by
  obtain ⟨h16l, h16u⟩ := neg_log_one_sub_16_mem
  obtain ⟨h25l, h25u⟩ := neg_log_one_sub_25_mem
  obtain ⟨h81l, h81u⟩ := neg_log_one_sub_81_mem
  obtain ⟨_, hid3, _⟩ := log_two_three_five_identities
  have hqlo :
      log3Lo ≤
        11 * taylorLogLower (1 / 16) 44 + 8 * taylorLogLower (1 / 25) 38 +
          5 * taylorLogLower (1 / 81) 28 := by
    norm_num [log3Lo, taylorLogLower, Finset.sum_range_succ]
  have hqhi :
      11 * taylorLogUpper (1 / 16) 44 + 8 * taylorLogUpper (1 / 25) 38 +
        5 * taylorLogUpper (1 / 81) 28 ≤ log3Hi := by
    norm_num [log3Hi, taylorLogUpper, taylorLogLower, Finset.sum_range_succ]
  have hrlo :
      (log3Lo : ℝ) ≤
        11 * (taylorLogLower (1 / 16) 44 : ℝ) + 8 * (taylorLogLower (1 / 25) 38 : ℝ) +
          5 * (taylorLogLower (1 / 81) 28 : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hqlo
    push_cast at h
    exact h
  have hrhi :
      11 * (taylorLogUpper (1 / 16) 44 : ℝ) + 8 * (taylorLogUpper (1 / 25) 38 : ℝ) +
        5 * (taylorLogUpper (1 / 81) 28 : ℝ) ≤ (log3Hi : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hqhi
    push_cast at h
    exact h
  refine ⟨?_, ?_⟩ <;> linarith

/-- 45-digit enclosure for $\log 5$. -/
theorem log_five_mem_Icc : (log5Lo : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (log5Hi : ℝ) := by
  obtain ⟨h16l, h16u⟩ := neg_log_one_sub_16_mem
  obtain ⟨h25l, h25u⟩ := neg_log_one_sub_25_mem
  obtain ⟨h81l, h81u⟩ := neg_log_one_sub_81_mem
  obtain ⟨_, _, hid5⟩ := log_two_three_five_identities
  have hqlo :
      log5Lo ≤
        16 * taylorLogLower (1 / 16) 44 + 12 * taylorLogLower (1 / 25) 38 +
          7 * taylorLogLower (1 / 81) 28 := by
    norm_num [log5Lo, taylorLogLower, Finset.sum_range_succ]
  have hqhi :
      16 * taylorLogUpper (1 / 16) 44 + 12 * taylorLogUpper (1 / 25) 38 +
        7 * taylorLogUpper (1 / 81) 28 ≤ log5Hi := by
    norm_num [log5Hi, taylorLogUpper, taylorLogLower, Finset.sum_range_succ]
  have hrlo :
      (log5Lo : ℝ) ≤
        16 * (taylorLogLower (1 / 16) 44 : ℝ) + 12 * (taylorLogLower (1 / 25) 38 : ℝ) +
          7 * (taylorLogLower (1 / 81) 28 : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hqlo
    push_cast at h
    exact h
  have hrhi :
      16 * (taylorLogUpper (1 / 16) 44 : ℝ) + 12 * (taylorLogUpper (1 / 25) 38 : ℝ) +
        7 * (taylorLogUpper (1 / 81) 28 : ℝ) ≤ (log5Hi : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hqhi
    push_cast at h
    exact h
  refine ⟨?_, ?_⟩ <;> linarith

private lemma goldenRatio_pow_96 :
    Real.goldenRatio ^ 96 = 57780789062419261441 + 25840354427429161536 * Real.sqrt 5 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ1 : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  have hφ12 : Real.goldenRatio ^ 12 = 161 + 72 * Real.sqrt 5 := by
    have h2 : Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
      rw [hφ1]; ring_nf; rw [hs5]; ring
    have h4 : Real.goldenRatio ^ 4 = (7 + 3 * Real.sqrt 5) / 2 := by
      calc Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
        _ = ((3 + Real.sqrt 5) / 2) ^ 2 := by rw [h2]
        _ = (9 + 6 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
        _ = (7 + 3 * Real.sqrt 5) / 2 := by rw [hs5]; ring
    have h6 : Real.goldenRatio ^ 6 = 9 + 4 * Real.sqrt 5 := by
      calc Real.goldenRatio ^ 6 = Real.goldenRatio ^ 4 * Real.goldenRatio ^ 2 := by ring
        _ = ((7 + 3 * Real.sqrt 5) / 2) * ((3 + Real.sqrt 5) / 2) := by rw [h4, h2]
        _ = (21 + 16 * Real.sqrt 5 + 3 * Real.sqrt 5 ^ 2) / 4 := by ring
        _ = 9 + 4 * Real.sqrt 5 := by rw [hs5]; ring
    calc Real.goldenRatio ^ 12 = (Real.goldenRatio ^ 6) ^ 2 := by ring
      _ = (9 + 4 * Real.sqrt 5) ^ 2 := by rw [h6]
      _ = 81 + 72 * Real.sqrt 5 + 16 * Real.sqrt 5 ^ 2 := by ring
      _ = 161 + 72 * Real.sqrt 5 := by rw [hs5]; ring
  have hφ24 : Real.goldenRatio ^ 24 = 51841 + 23184 * Real.sqrt 5 := by
    calc Real.goldenRatio ^ 24 = (Real.goldenRatio ^ 12) ^ 2 := by ring
      _ = (161 + 72 * Real.sqrt 5) ^ 2 := by rw [hφ12]
      _ = 25921 + 23184 * Real.sqrt 5 + 5184 * Real.sqrt 5 ^ 2 := by ring
      _ = 51841 + 23184 * Real.sqrt 5 := by rw [hs5]; ring
  have hφ48 : Real.goldenRatio ^ 48 = 5374978561 + 2403763488 * Real.sqrt 5 := by
    calc Real.goldenRatio ^ 48 = (Real.goldenRatio ^ 24) ^ 2 := by ring
      _ = (51841 + 23184 * Real.sqrt 5) ^ 2 := by rw [hφ24]
      _ = 2687489281 + 2403763488 * Real.sqrt 5 + 537497856 * Real.sqrt 5 ^ 2 := by ring
      _ = 5374978561 + 2403763488 * Real.sqrt 5 := by rw [hs5]; ring
  calc Real.goldenRatio ^ 96 = (Real.goldenRatio ^ 48) ^ 2 := by ring
    _ = (5374978561 + 2403763488 * Real.sqrt 5) ^ 2 := by rw [hφ48]
    _ = 28890394531209630721 + 25840354427429161536 * Real.sqrt 5 +
          5778078906241926144 * Real.sqrt 5 ^ 2 := by ring
    _ = 57780789062419261441 + 25840354427429161536 * Real.sqrt 5 := by rw [hs5]; ring

/-- Rational lower bound for $\log \phi$ accurate to $10^{-42}$. -/
@[expose] def logPhiLo : ℚ :=
  481211825059603447497758913424368423135180 / 10 ^ 42

/-- Rational upper bound for $\log \phi$ accurate to $10^{-42}$. -/
@[expose] def logPhiHi : ℚ :=
  481211825059603447497758913424368423135186 / 10 ^ 42

/-- 42-digit enclosure for $\log \phi$. -/
theorem log_goldenRatio_mem_Icc :
    (logPhiLo : ℝ) ≤ Real.log Real.goldenRatio ∧ Real.log Real.goldenRatio ≤ (logPhiHi : ℝ) := by
  let P4 : ℕ := 57780789062419261441
  let Q4 : ℕ := 25840354427429161536
  let D4 : ℕ := 2 ^ 57 * 3 ^ 4 * 5
  let x : ℚ := 1 - (P4 : ℚ) / (D4 : ℚ)
  have hP4_ne : (P4 : ℝ) ≠ 0 := by dsimp [P4]; norm_num
  have hx0 : 0 ≤ x := by dsimp [x, P4, D4]; norm_num
  have hx1 : x < 1 := by dsimp [x, P4, D4]; norm_num
  have hxl := taylorLogLower_le_neg_log_one_sub hx0 hx1 28
  have hxu := neg_log_one_sub_le_taylorLogUpper hx0 hx1 28
  have hlog_P4_id :
      Real.log (P4 : ℝ) =
        57 * Real.log 2 + 4 * Real.log 3 + Real.log 5 - (-Real.log (1 - (x : ℝ))) := by
    have h1 : 1 - (x : ℝ) = (P4 : ℝ) / ((2 : ℝ) ^ 57 * (3 : ℝ) ^ 4 * 5) := by
      dsimp [x, P4, D4]
      push_cast
      ring
    rw [h1, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h96_eq : Real.goldenRatio ^ 96 = (P4 : ℝ) + (Q4 : ℝ) * Real.sqrt 5 := by
    simpa [P4, Q4] using goldenRatio_pow_96
  have hpell : (P4 : ℝ) ^ 2 - 5 * (Q4 : ℝ) ^ 2 = 1 := by
    dsimp [P4, Q4]; norm_num
  have hconj : ((P4 : ℝ) + (Q4 : ℝ) * Real.sqrt 5) * ((P4 : ℝ) - (Q4 : ℝ) * Real.sqrt 5) = 1 := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc ((P4 : ℝ) + (Q4 : ℝ) * Real.sqrt 5) * ((P4 : ℝ) - (Q4 : ℝ) * Real.sqrt 5)
        = (P4 : ℝ) ^ 2 - (Q4 : ℝ) ^ 2 * Real.sqrt 5 ^ 2 := by ring
      _ = (P4 : ℝ) ^ 2 - (Q4 : ℝ) ^ 2 * 5 := by rw [hs5]
      _ = (P4 : ℝ) ^ 2 - 5 * (Q4 : ℝ) ^ 2 := by ring
      _ = 1 := hpell
  have hφ96_pos : 0 < Real.goldenRatio ^ 96 := pow_pos Real.goldenRatio_pos 96
  have hinv_eq : (Real.goldenRatio ^ 96)⁻¹ = (P4 : ℝ) - (Q4 : ℝ) * Real.sqrt 5 := by
    rw [h96_eq]
    exact inv_eq_of_mul_eq_one_right hconj
  let z : ℝ := ((P4 : ℝ) - (Q4 : ℝ) * Real.sqrt 5) / (2 * (P4 : ℝ))
  have hz_pos : 0 < z := by
    have hinv_pos : 0 < (Real.goldenRatio ^ 96)⁻¹ := inv_pos.mpr hφ96_pos
    rw [hinv_eq] at hinv_pos
    dsimp [z]
    positivity
  have hz_lt : z < (1 : ℝ) / (6 * 10 ^ 39) := by
    have hsum_gt : (P4 : ℝ) < (P4 : ℝ) + (Q4 : ℝ) * Real.sqrt 5 := by
      have : 0 < (Q4 : ℝ) * Real.sqrt 5 := by dsimp [Q4]; positivity
      linarith
    have hdiff_eq : (P4 : ℝ) - (Q4 : ℝ) * Real.sqrt 5 = ((P4 : ℝ) + (Q4 : ℝ) * Real.sqrt 5)⁻¹ :=
      (inv_eq_of_mul_eq_one_right hconj).symm
    have hdiff_lt : (P4 : ℝ) - (Q4 : ℝ) * Real.sqrt 5 < ((P4 : ℝ))⁻¹ := by
      rw [hdiff_eq]
      exact inv_strictAnti₀ (by dsimp [P4]; positivity) hsum_gt
    calc z = ((P4 : ℝ) - (Q4 : ℝ) * Real.sqrt 5) / (2 * (P4 : ℝ)) := rfl
      _ < ((P4 : ℝ))⁻¹ / (2 * (P4 : ℝ)) :=
          div_lt_div_of_pos_right hdiff_lt (by dsimp [P4]; positivity)
      _ = 1 / (2 * (P4 : ℝ) ^ 2) := by field_simp [hP4_ne]
      _ < (1 : ℝ) / (6 * 10 ^ 39) := by dsimp [P4]; norm_num
  have h1z_eq : 1 - z = (Real.goldenRatio ^ 96) / (2 * (P4 : ℝ)) := by
    rw [h96_eq]
    dsimp [z]
    field_simp [hP4_ne]
    linarith
  have h1z_pos : 0 < 1 - z := by linarith
  have hneg_log_z_nonneg : 0 ≤ -Real.log (1 - z) := by
    have hle := Real.log_nonpos h1z_pos.le (by linarith)
    linarith
  have hneg_log_z_le : -Real.log (1 - z) ≤ (1 : ℝ) / (5 * 10 ^ 39) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1z_pos)
    rw [Real.log_inv] at h1
    have h2 : (1 - z)⁻¹ - 1 = z / (1 - z) := by
      field_simp [h1z_pos.ne']
      linarith
    rw [h2] at h1
    have h3 : z / (1 - z) ≤ (1 : ℝ) / (5 * 10 ^ 39) := by
      rw [div_le_iff₀ h1z_pos]
      linarith
    linarith
  have hlog96 :
      96 * Real.log Real.goldenRatio =
        Real.log 2 + Real.log (P4 : ℝ) - (-Real.log (1 - z)) := by
    have h := congrArg Real.log h1z_eq
    rw [Real.log_div hφ96_pos.ne' (by dsimp [P4]; positivity),
      Real.log_mul (by norm_num) (by dsimp [P4]; positivity), Real.log_pow] at h
    push_cast at h
    linarith
  obtain ⟨h2l, h2u⟩ := log_two_mem_Icc
  obtain ⟨h3l, h3u⟩ := log_three_mem_Icc
  obtain ⟨h5l, h5u⟩ := log_five_mem_Icc
  have hqlo :
      96 * logPhiLo ≤
        log2Lo + (57 * log2Lo + 4 * log3Lo + log5Lo - taylorLogUpper x 28) -
          1 / (5 * 10 ^ 39) := by
    dsimp [x, P4, D4, logPhiLo, log2Lo, log3Lo, log5Lo, taylorLogUpper, taylorLogLower]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hqhi :
      log2Hi + (57 * log2Hi + 4 * log3Hi + log5Hi - taylorLogLower x 28) ≤ 96 * logPhiHi := by
    dsimp [x, P4, D4, logPhiHi, log2Hi, log3Hi, log5Hi, taylorLogLower]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hrlo :
      96 * (logPhiLo : ℝ) ≤
        (log2Lo : ℝ) +
          (57 * (log2Lo : ℝ) + 4 * (log3Lo : ℝ) + (log5Lo : ℝ) - (taylorLogUpper x 28 : ℝ)) -
            (1 : ℝ) / (5 * 10 ^ 39) := by
    have h := Rat.cast_le (K := ℝ).mpr hqlo
    push_cast at h
    exact h
  have hrhi :
      (log2Hi : ℝ) +
          (57 * (log2Hi : ℝ) + 4 * (log3Hi : ℝ) + (log5Hi : ℝ) - (taylorLogLower x 28 : ℝ)) ≤
        96 * (logPhiHi : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hqhi
    push_cast at h
    exact h
  have h96_lo : 96 * (logPhiLo : ℝ) ≤ 96 * Real.log Real.goldenRatio := by
    have hP4_lo :
        (log2Lo : ℝ) +
          (57 * (log2Lo : ℝ) + 4 * (log3Lo : ℝ) + (log5Lo : ℝ) - (taylorLogUpper x 28 : ℝ)) ≤
            Real.log 2 + Real.log (P4 : ℝ) := by
      rw [hlog_P4_id]
      linarith
    norm_num at hneg_log_z_le hrlo hP4_lo
    dsimp [P4] at hlog96
    rw [hlog96]
    linarith
  have h96_hi : 96 * Real.log Real.goldenRatio ≤ 96 * (logPhiHi : ℝ) := by
    have hz_term :
        Real.log 2 + Real.log (P4 : ℝ) - (-Real.log (1 - z)) ≤
          Real.log 2 + Real.log (P4 : ℝ) := by linarith
    have hx_term :
        57 * Real.log 2 + 4 * Real.log 3 + Real.log 5 - (-Real.log (1 - (x : ℝ))) ≤
          57 * Real.log 2 + 4 * Real.log 3 + Real.log 5 - (taylorLogLower x 28 : ℝ) := by linarith
    rw [hlog96, hlog_P4_id]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Rational lower bound for $\gamma = \log 2 / \log \phi$ accurate to $10^{-42}$. -/
@[expose] def gammaLo : ℚ :=
  1440420090412556479017551499587863802458590 / 10 ^ 42

/-- Unfolding characterization of `gammaLo`. -/
theorem gammaLo_def :
    gammaLo = 1440420090412556479017551499587863802458590 / 10 ^ 42 :=
  rfl

/-- Rational upper bound for $\gamma = \log 2 / \log \phi$ accurate to $10^{-42}$. -/
@[expose] def gammaHi : ℚ :=
  1440420090412556479017551499587863802458620 / 10 ^ 42

/-- Unfolding characterization of `gammaHi`. -/
theorem gammaHi_def :
    gammaHi = 1440420090412556479017551499587863802458620 / 10 ^ 42 :=
  rfl

/-- Rational lower bound for $\mu = \log \sqrt{5} / \log \phi$ accurate to $10^{-42}$. -/
@[expose] def muLo : ℚ :=
  1672275938184554746170319126394436553928490 / 10 ^ 42

/-- Unfolding characterization of `muLo`. -/
theorem muLo_def :
    muLo = 1672275938184554746170319126394436553928490 / 10 ^ 42 :=
  rfl

/-- Rational upper bound for $\mu = \log \sqrt{5} / \log \phi$ accurate to $10^{-42}$. -/
@[expose] def muHi : ℚ :=
  1672275938184554746170319126394436553928530 / 10 ^ 42

/-- Unfolding characterization of `muHi`. -/
theorem muHi_def :
    muHi = 1672275938184554746170319126394436553928530 / 10 ^ 42 :=
  rfl

/-- 42-digit enclosure for $\gamma = \log 2 / \log \phi$. -/
theorem gammaApprox_mem_Icc :
    (gammaLo : ℝ) ≤ Real.log 2 / Real.log Real.goldenRatio ∧
      Real.log 2 / Real.log Real.goldenRatio ≤ (gammaHi : ℝ) := by
  obtain ⟨h2l, h2u⟩ := log_two_mem_Icc
  obtain ⟨hφl, hφu⟩ := log_goldenRatio_mem_Icc
  have hφl_pos : (0 : ℝ) < (logPhiLo : ℝ) := by norm_num [logPhiLo]
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := lt_of_lt_of_le hφl_pos hφl
  refine ⟨?_, ?_⟩
  · have hq : (gammaLo : ℝ) * (logPhiHi : ℝ) ≤ (log2Lo : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr
        (by norm_num [gammaLo, logPhiHi, log2Lo] : gammaLo * logPhiHi ≤ log2Lo)
      push_cast at h
      exact h
    rw [le_div_iff₀ hlogφ_pos]
    have h1 : (gammaLo : ℝ) * Real.log Real.goldenRatio ≤ (gammaLo : ℝ) * (logPhiHi : ℝ) :=
      mul_le_mul_of_nonneg_left hφu (by norm_num [gammaLo])
    linarith
  · have hq : (log2Hi : ℝ) ≤ (gammaHi : ℝ) * (logPhiLo : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr
        (by norm_num [gammaHi, logPhiLo, log2Hi] : log2Hi ≤ gammaHi * logPhiLo)
      push_cast at h
      exact h
    rw [div_le_iff₀ hlogφ_pos]
    have h1 : (gammaHi : ℝ) * (logPhiLo : ℝ) ≤ (gammaHi : ℝ) * Real.log Real.goldenRatio :=
      mul_le_mul_of_nonneg_left hφl (by norm_num [gammaHi])
    linarith

/-- 42-digit enclosure for $\mu = \log \sqrt{5} / \log \phi$. -/
theorem muApprox_mem_Icc :
    (muLo : ℝ) ≤ Real.log (Real.sqrt 5) / Real.log Real.goldenRatio ∧
      Real.log (Real.sqrt 5) / Real.log Real.goldenRatio ≤ (muHi : ℝ) := by
  obtain ⟨h5l, h5u⟩ := log_five_mem_Icc
  obtain ⟨hφl, hφu⟩ := log_goldenRatio_mem_Icc
  have hφl_pos : (0 : ℝ) < (logPhiLo : ℝ) := by norm_num [logPhiLo]
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := lt_of_lt_of_le hφl_pos hφl
  have hlog_s5 : Real.log (Real.sqrt 5) = Real.log 5 / 2 := Real.log_sqrt (by norm_num)
  rw [hlog_s5]
  refine ⟨?_, ?_⟩
  · have hq : (muLo : ℝ) * (logPhiHi : ℝ) ≤ (log5Lo : ℝ) / 2 := by
      have h := Rat.cast_le (K := ℝ).mpr
        (by norm_num [muLo, logPhiHi, log5Lo] : muLo * logPhiHi ≤ log5Lo / 2)
      push_cast at h
      exact h
    rw [le_div_iff₀ hlogφ_pos]
    have h1 : (muLo : ℝ) * Real.log Real.goldenRatio ≤ (muLo : ℝ) * (logPhiHi : ℝ) :=
      mul_le_mul_of_nonneg_left hφu (by norm_num [muLo])
    linarith
  · have hq : (log5Hi : ℝ) / 2 ≤ (muHi : ℝ) * (logPhiLo : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr
        (by norm_num [muHi, logPhiLo, log5Hi] : log5Hi / 2 ≤ muHi * logPhiLo)
      push_cast at h
      exact h
    rw [div_le_iff₀ hlogφ_pos]
    have h1 : (muHi : ℝ) * (logPhiLo : ℝ) ≤ (muHi : ℝ) * Real.log Real.goldenRatio :=
      mul_le_mul_of_nonneg_left hφl (by norm_num [muHi])
    linarith

/-- Rational upper bound $\log(32/27) \le 1699/10000$. -/
theorem log_32_div_27_le : Real.log (32 / 27) ≤ 1699 / 10000 := by
  have hu := neg_log_one_sub_le_taylorLogUpper (x := 5 / 32) (by norm_num) (by norm_num) 8
  have h1 : 1 - ((5 / 32 : ℚ) : ℝ) = ((32 / 27 : ℝ))⁻¹ := by norm_num
  rw [h1, Real.log_inv, neg_neg] at hu
  have hq : taylorLogUpper (5 / 32) 8 ≤ 1699 / 10000 := by
    norm_num [taylorLogUpper, taylorLogLower, Finset.sum_range_succ]
  have hr : (taylorLogUpper (5 / 32) 8 : ℝ) ≤ 1699 / 10000 := by
    have h := Rat.cast_le (K := ℝ).mpr hq
    push_cast at h
    exact h
  exact hu.trans hr

/-- Rational lower bound $7574/100000 \le \log(\phi / 1.5)$. -/
theorem le_log_goldenRatio_div_15 : (7574 / 100000 : ℝ) ≤ Real.log (Real.goldenRatio / 1.5) := by
  have hφ_gt : (16180339 / 10000000 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    have hs5 : (22360678 / 10000000 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hratio_gt : (16180339 / 15000000 : ℝ) < Real.goldenRatio / 1.5 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hl :=
    taylorLogLower_le_neg_log_one_sub (x := 1180339 / 16180339) (by norm_num) (by norm_num) 4
  have h1 : 1 - ((1180339 / 16180339 : ℚ) : ℝ) = ((16180339 / 15000000 : ℝ))⁻¹ := by
    rw [Rat.cast_div]
    norm_num
  rw [h1, Real.log_inv, neg_neg] at hl
  have hq : 7574 / 100000 ≤ taylorLogLower (1180339 / 16180339) 4 := by
    norm_num [taylorLogLower, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hr : (7574 / 100000 : ℝ) ≤ (taylorLogLower (1180339 / 16180339) 4 : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hq
    push_cast at h
    exact h
  have hmono := Real.log_le_log (by norm_num) hratio_gt.le
  linarith

/-- Rational upper bound $\log(4.5 / \log \phi) \le 224 / 100$. -/
theorem log_four_point_five_div_log_phi_le :
    Real.log (4.5 / Real.log Real.goldenRatio) ≤ 224 / 100 := by
  obtain ⟨hφl, _⟩ := log_goldenRatio_mem_Icc
  obtain ⟨_, h2u⟩ := log_two_mem_Icc
  obtain ⟨_, h3u⟩ := log_three_mem_Icc
  obtain ⟨_, h5u⟩ := log_five_mem_Icc
  have hφl_pos : (0 : ℝ) < (logPhiLo : ℝ) := by norm_num [logPhiLo]
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := lt_of_lt_of_le hφl_pos hφl
  have hdiv_le : (4.5 : ℝ) / Real.log Real.goldenRatio ≤ (3 * (5 : ℝ) ^ 2) / (2 : ℝ) ^ 3 := by
    rw [div_le_iff₀ hlogφ_pos]
    have hq : (4.5 : ℝ) ≤ ((3 * (5 : ℝ) ^ 2) / (2 : ℝ) ^ 3) * (logPhiLo : ℝ) := by
      norm_num [logPhiLo]
    nlinarith
  have hmono := Real.log_le_log (div_pos (by norm_num : (0 : ℝ) < 4.5) hlogφ_pos) hdiv_le
  have hlog75_8 :
      Real.log ((3 * (5 : ℝ) ^ 2) / (2 : ℝ) ^ 3) =
        Real.log 3 + 2 * Real.log 5 - 3 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog75_8] at hmono
  have hq224 : (log3Hi : ℝ) + 2 * (log5Hi : ℝ) - 3 * (log2Lo : ℝ) ≤ 224 / 100 := by
    norm_num [log3Hi, log5Hi, log2Lo]
  linarith

/-- Initial 37 partial quotients $[a_0; a_1, \dots, a_{36}]$ of $\gamma = \log 2 / \log \phi$,
yielding $p_{37}/q_{37}$ at index $36$ and $p_{36}/q_{36}$ at index $35$. -/
@[expose] def cfListGamma : List ℤ :=
  [1, 2, 3, 1, 2, 3, 2, 4, 2, 1, 2, 11, 2, 1, 11, 1, 1, 134, 2, 2, 2, 1, 4, 1, 1, 3, 1, 7, 1,
    13, 1, 3, 5, 1, 1, 1, 8]

/-- Unfolding characterization of `cfListGamma`. -/
theorem cfListGamma_def :
    cfListGamma =
      [1, 2, 3, 1, 2, 3, 2, 4, 2, 1, 2, 11, 2, 1, 11, 1, 1, 134, 2, 2, 2, 1, 4, 1, 1, 3, 1, 7, 1,
        13, 1, 3, 5, 1, 1, 1, 8] :=
  rfl

/-- Evaluate a finite simple continued fraction $[a_0; a_1, \dots, a_s]$ in $\mathbb{Q}$. -/
@[expose] def cfEval : List ℤ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: rest => a + (cfEval (b :: rest))⁻¹

@[simp]
theorem cfEval_nil : cfEval [] = 0 :=
  rfl

@[simp]
theorem cfEval_singleton (a : ℤ) : cfEval [a] = a :=
  rfl

@[simp]
theorem cfEval_cons_cons (a b : ℤ) (rest : List ℤ) :
    cfEval (a :: b :: rest) = a + (cfEval (b :: rest))⁻¹ :=
  rfl

/-- Computable rational interval certificate verifying that every partial quotient of a real
number $\xi \in [l, u]$ matches the list `xs`. -/
@[expose] def checkCFInterval : List ℤ → ℚ → ℚ → Bool
  | [], _, _ => true
  | [a], l, u => decide ((a : ℚ) < l ∧ u < (a : ℚ) + 1)
  | a :: b :: rest, l, u =>
      decide ((a : ℚ) < l ∧ u < (a : ℚ) + 1) &&
        checkCFInterval (b :: rest) (1 / (u - (a : ℚ))) (1 / (l - (a : ℚ)))

private theorem convergent_eq_cfEval_of_checkCFInterval :
    ∀ (xs : List ℤ) (l u : ℚ) (ξ : ℝ),
      xs ≠ [] → (l : ℝ) ≤ ξ → ξ ≤ (u : ℝ) → checkCFInterval xs l u = true →
      ξ.convergent (xs.length - 1) = cfEval xs
  | [], _, _, _, hne, _, _, _ => absurd rfl hne
  | [a], l, u, ξ, _, hl, hu, hchk => by
    simp only [checkCFInterval, decide_eq_true_eq] at hchk
    obtain ⟨hal, hau⟩ := hchk
    have halR : (a : ℝ) < (l : ℝ) := by exact_mod_cast hal
    have hauR : (u : ℝ) < (a : ℝ) + 1 := by exact_mod_cast hau
    have hfl : ⌊ξ⌋ = a := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    simp [Real.convergent_zero, cfEval, hfl]
  | a :: b :: rest, l, u, ξ, _, hl, hu, hchk => by
    simp only [checkCFInterval, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hal, hau⟩, hrest⟩ := hchk
    have halR : (a : ℝ) < (l : ℝ) := by exact_mod_cast hal
    have hauR : (u : ℝ) < (a : ℝ) + 1 := by exact_mod_cast hau
    have hfl : ⌊ξ⌋ = a := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr_eq : Int.fract ξ = ξ - (a : ℝ) := by simp [Int.fract, hfl]
    have hfr_pos : 0 < Int.fract ξ := by linarith
    have hfr_lo : (l : ℝ) - (a : ℝ) ≤ Int.fract ξ := by linarith
    have hfr_hi : Int.fract ξ ≤ (u : ℝ) - (a : ℝ) := by linarith
    have hla_pos : (0 : ℝ) < (l : ℝ) - (a : ℝ) := by linarith
    have hua_pos : (0 : ℝ) < (u : ℝ) - (a : ℝ) := by linarith
    have hinv_lo : ((1 / (u - (a : ℚ)) : ℚ) : ℝ) ≤ (Int.fract ξ)⁻¹ := by
      push_cast
      rw [one_div]
      exact inv_anti₀ hfr_pos hfr_hi
    have hinv_hi : (Int.fract ξ)⁻¹ ≤ ((1 / (l - (a : ℚ)) : ℚ) : ℝ) := by
      push_cast
      rw [one_div]
      exact inv_anti₀ hla_pos hfr_lo
    have ih := convergent_eq_cfEval_of_checkCFInterval (b :: rest)
      (1 / (u - (a : ℚ))) (1 / (l - (a : ℚ))) (Int.fract ξ)⁻¹
      (List.cons_ne_nil _ _) hinv_lo hinv_hi hrest
    have hlen : (b :: rest).length - 1 = rest.length := rfl
    rw [hlen] at ih
    simp only [List.length_cons, Nat.add_sub_cancel, Real.convergent_succ, hfl, cfEval, ih]

private lemma checkCFInterval_take_of_prefix :
    ∀ (xs : List ℤ) (l u : ℚ) (k : ℕ),
      1 ≤ k → k ≤ xs.length → checkCFInterval xs l u = true →
      checkCFInterval (xs.take k) l u = true
  | [], _, _, _, hk1, hk2, _ => by simp at hk2; omega
  | [a], l, u, k, hk1, hk2, hchk => by
    have hk_eq : k = 1 := by simp at hk2; omega
    subst hk_eq
    simpa using hchk
  | a :: b :: rest, l, u, k, hk1, hk2, hchk => by
    rcases k with _ | _ | m
    · omega
    · simp only [List.take_succ_cons, List.take_zero, checkCFInterval] at hchk ⊢
      simp only [Bool.and_eq_true] at hchk
      exact hchk.1
    · rw [List.take_succ_cons, List.take_succ_cons]
      simp only [checkCFInterval, Bool.and_eq_true] at hchk ⊢
      refine ⟨hchk.1, ?_⟩
      rw [← List.take_succ_cons]
      apply checkCFInterval_take_of_prefix (b :: rest)
      · omega
      · simp only [List.length_cons] at hk2 ⊢; omega
      · exact hchk.2

/-- Exact rational evaluation of every convergent $p_s / q_s$ ($0 \le s \le 36$) of
$\gamma = \log 2 / \log \phi$. -/
theorem gamma_convergent_eq {s : ℕ} (hs : s < cfListGamma.length) :
    Real.convergent (Real.log 2 / Real.log Real.goldenRatio) s =
      cfEval (cfListGamma.take (s + 1)) := by
  have hchk_all : checkCFInterval cfListGamma gammaLo gammaHi = true := by
    norm_num [checkCFInterval, cfListGamma, gammaLo, gammaHi]
  have hchk_take : checkCFInterval (cfListGamma.take (s + 1)) gammaLo gammaHi = true :=
    checkCFInterval_take_of_prefix cfListGamma gammaLo gammaHi (s + 1) (by omega) (by omega)
      hchk_all
  have hne : cfListGamma.take (s + 1) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_take, List.length_nil] at hlen
    omega
  have hlen : (cfListGamma.take (s + 1)).length - 1 = s := by
    simp only [List.length_take]
    omega
  obtain ⟨hgl, hgu⟩ := gammaApprox_mem_Icc
  have h := convergent_eq_cfEval_of_checkCFInterval
    (cfListGamma.take (s + 1)) gammaLo gammaHi
    (Real.log 2 / Real.log Real.goldenRatio) hne hgl hgu hchk_take
  rwa [hlen] at h

/-- Convergent $p_{37}/q_{37} = 78462338394551841 / 54471843954966727$ of
$\gamma = \log 2 / \log \phi$ (index $36$). -/
theorem gamma_convergent_36 :
    Real.convergent (Real.log 2 / Real.log Real.goldenRatio) 36 =
      78462338394551841 / 54471843954966727 := by
  rw [gamma_convergent_eq (by norm_num [cfListGamma])]
  norm_num [cfEval, cfListGamma]

/-- Convergent $p_{36}/q_{36} = 9072992347323886 / 6298851569562081$ of
$\gamma = \log 2 / \log \phi$ (index $35$). -/
theorem gamma_convergent_35 :
    Real.convergent (Real.log 2 / Real.log Real.goldenRatio) 35 =
      9072992347323886 / 6298851569562081 := by
  rw [gamma_convergent_eq (by norm_num [cfListGamma])]
  norm_num [cfEval, cfListGamma]

private lemma goldenRatio_pow_succ_eq_fib :
    ∀ n : ℕ, Real.goldenRatio ^ (n + 1) =
      (Nat.fib (n + 1) : ℝ) * Real.goldenRatio + (Nat.fib n : ℝ)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, goldenRatio_pow_succ_eq_fib n]
    have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
      rw [← sq]
      exact Real.goldenRatio_sq
    calc ((Nat.fib (n + 1) : ℝ) * Real.goldenRatio + (Nat.fib n : ℝ)) * Real.goldenRatio
        = (Nat.fib (n + 1) : ℝ) * (Real.goldenRatio * Real.goldenRatio) +
            (Nat.fib n : ℝ) * Real.goldenRatio := by ring
      _ = (Nat.fib (n + 1) : ℝ) * (Real.goldenRatio + 1) +
            (Nat.fib n : ℝ) * Real.goldenRatio := by rw [hsq]
      _ = ((Nat.fib n + Nat.fib (n + 1) : ℕ) : ℝ) * Real.goldenRatio +
            (Nat.fib (n + 1) : ℝ) := by push_cast; ring
      _ = (Nat.fib (n + 2) : ℝ) * Real.goldenRatio + (Nat.fib (n + 1) : ℝ) := by
          rw [Nat.fib_add_two]

/-- Irrationality of $\gamma = \log 2 / \log \phi$. -/
theorem irrational_gamma : Irrational (Real.log 2 / Real.log Real.goldenRatio) := by
  rintro ⟨q, hq⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hq_pos : 0 < q := by
    have hqR : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos hlog2_pos hlogφ_pos
    exact_mod_cast hqR
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := q.num.toNat
  let b : ℕ := q.den
  have ha_pos : 0 < a := by dsimp [a]; omega
  have hb_pos : 0 < b := q.den_pos
  have ha_cast : (a : ℝ) = (q.num : ℝ) := by
    have h1 : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast h1
  have hmul_log : (b : ℝ) * Real.log 2 = (a : ℝ) * Real.log Real.goldenRatio := by
    have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
      rw [Rat.cast_def, ha_cast]
    rw [hq_eq, div_eq_div_iff (by positivity) hlogφ_pos.ne'] at hq
    linarith
  have hexp_eq : (2 : ℝ) ^ b = Real.goldenRatio ^ a := by
    have h := congrArg Real.exp hmul_log
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_nat_mul,
      Real.exp_log Real.goldenRatio_pos] at h
    exact h
  obtain ⟨a', ha_eq⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
  rw [ha_eq, goldenRatio_pow_succ_eq_fib] at hexp_eq
  have hfib_ne : Nat.fib (a' + 1) ≠ 0 := (Nat.fib_pos.mpr (Nat.succ_pos a')).ne'
  have hirr : Irrational ((Nat.fib (a' + 1) : ℝ) * Real.goldenRatio + (Nat.fib a' : ℝ)) :=
    (Real.goldenRatio_irrational.natCast_mul hfib_ne).add_natCast (Nat.fib a')
  rw [← hexp_eq] at hirr
  exact hirr ⟨((2 ^ b : ℕ) : ℚ), by push_cast; rfl⟩

end Papers.arxiv_2606_24908
