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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Poisson Saddlepoint Approximation (Lemma 5.1)

Formalization of Lemma 5.1 of Jeremy Schlitt,
*Multiplication tables for integers with restricted prime factors* (`arXiv:2603.19212v2`), together
with explicit two-sided Stirling, logarithm Taylor, Gaussian tail, and finite Poisson Chebyshev
estimates used in the phase-transition analysis of Section 5.

## Main declarations

- `Papers.arxiv_2603_19212.factorial_le_stirling_mul_exp`
- `Papers.arxiv_2603_19212.abs_log_one_add_sub_le`
- `Papers.arxiv_2603_19212.integral_gaussian_Iic_zero`
- `Papers.arxiv_2603_19212.integral_gaussian_Iic_pos`
- `Papers.arxiv_2603_19212.poisson_saddlepoint_isEquivalent`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Section 5, Lemma 5.1:
  `poisson_saddlepoint_isEquivalent`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19212

open Filter Finset MeasureTheory Set
open scoped Asymptotics Topology

/-! ### Explicit Stirling and Logarithm Taylor Estimates -/

/-- Robbins-type upper bound on `log (Stirling.stirlingSeq n)`: for all `n ≥ 1`,
`log (stirlingSeq n) - log √π ≤ 1 / (12 n)`. -/
private lemma log_stirlingSeq_sub_log_sqrt_pi_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have hstep : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + N : ℕ) : ℝ)) := by
    intro N
    let f : ℕ → ℝ := fun j ↦ Real.log (Stirling.stirlingSeq (n + j))
    let g : ℕ → ℝ := fun j ↦ 1 / (12 * ((n + j : ℕ) : ℝ))
    have hdiff : ∀ j ∈ Finset.range N, f j - f (j + 1) ≤ g j - g (j + 1) := by
      intro j _
      have hj : 0 < ((n + j : ℕ) : ℝ) := by positivity
      have h1 := Stirling.log_stirlingSeq_sdiff_le (n + j)
      have halg : 1 / (12 * ((n + j : ℕ) : ℝ) * (((n + j : ℕ) : ℝ) + 1)) = g j - g (j + 1) := by
        dsimp only [g]; push_cast; field_simp [hj.ne']; ring
      simpa only [f, ← Nat.add_assoc, halg] using h1
    have hsum := Finset.sum_le_sum hdiff
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    simpa [f, g] using hsum
  have htend_log : Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (n + N))) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have hshift : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (n + N)) atTop
        (𝓝 (Real.sqrt Real.pi)) := by
      simpa only [Function.comp_def, Nat.add_comm] using
        Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)
    exact (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hshift
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)))
      atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub htend_log
  have htend_inv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (12 * ((n + N : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((n + N : ℕ) : ℝ)) atTop atTop := by
      simpa only [Function.comp_def, Nat.add_comm] using
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n)
    have h2 : Tendsto (fun N : ℕ ↦ 12 * ((n + N : ℕ) : ℝ)) atTop atTop :=
      h1.const_mul_atTop (by norm_num)
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h2
  have htend_rhs : Tendsto (fun N : ℕ ↦ 1 / (12 * (n : ℝ)) - 1 / (12 * ((n + N : ℕ) : ℝ)))
      atTop (𝓝 (1 / (12 * (n : ℝ)))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htend_inv
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hstep)

/-- Explicit Stirling upper bound for all `n ≥ 1`:
`n! ≤ √(2 π n) · (n / e)^n · exp(1 / (12 n))`. -/
theorem factorial_le_stirling_mul_exp {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
        Real.exp (1 / (12 * (n : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hs_pos : 0 < Stirling.stirlingSeq n := by
    rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨m, rfl⟩
    exact Stirling.stirlingSeq'_pos m
  have hlog := log_stirlingSeq_sub_log_sqrt_pi_le hn
  have hseq : Stirling.stirlingSeq n ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
    have h1 : Real.log (Stirling.stirlingSeq n) ≤
        Real.log (Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ)))) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]; linarith
    exact (Real.log_le_log_iff hs_pos (by positivity)).mp h1
  have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hfac : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    unfold Stirling.stirlingSeq; field_simp [hden_pos.ne']
  rw [hfac]
  calc Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)
      ≤ (Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ)))) *
          (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by gcongr
    _ = Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ))) := by
        have hsq : Real.sqrt (2 * Real.pi * (n : ℝ)) =
            Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) := by
          rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
        rw [hsq]; ring

/-- Second-order Taylor bound for `log (1 + u)` on `|u| ≤ 1 / 2`:
`|log (1 + u) - (u - u^2 / 2)| ≤ 2 * |u|^3`. -/
theorem abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have hlt : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, pow_one, div_one, sub_neg_eq_add, abs_neg] at h
  have hrew : (-u + (-u) ^ 2 / (1 + 1) + Real.log (1 + u)) =
      Real.log (1 + u) - (u - u ^ 2 / 2) := by ring
  rw [hrew] at h
  calc |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 / (1 - |u|) := h
    _ ≤ |u| ^ 3 / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 2 * |u| ^ 3 := by ring

/-- First-order bound `|log (1 + u)| ≤ 2 * |u|` for `|u| ≤ 1 / 2`. -/
private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h2 := abs_log_one_add_sub_le hu
  have htri : |Real.log (1 + u)| ≤ |u - u ^ 2 / 2| + |Real.log (1 + u) - (u - u ^ 2 / 2)| := by
    convert abs_add_le (u - u ^ 2 / 2) (Real.log (1 + u) - (u - u ^ 2 / 2)) using 2; ring
  have hlin : |u - u ^ 2 / 2| ≤ |u| + |u| ^ 2 / 2 := by
    calc |u - u ^ 2 / 2| ≤ |u| + |u ^ 2 / 2| := abs_sub _ _
      _ = |u| + |u| ^ 2 / 2 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : |u| ^ 2 ≤ (1 / 2) * |u| := by nlinarith [abs_nonneg u]
  have hcu : |u| ^ 3 ≤ (1 / 4) * |u| := by nlinarith [abs_nonneg u]
  linarith [abs_nonneg u]

/-- Unnormalized standard Gaussian density `x ↦ exp (-x^2 / 2)`. -/
private noncomputable def stdGauss (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2)

private lemma stdGauss_pos (x : ℝ) : 0 < stdGauss x := Real.exp_pos _

private lemma stdGauss_nonneg (x : ℝ) : 0 ≤ stdGauss x := (stdGauss_pos x).le

/-- Standardized Poisson lattice coordinate `k ↦ (k - λ) / √λ`. -/
private noncomputable def stdGrid (lam : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - lam) / Real.sqrt lam

/-- Pointwise Poisson-to-Gaussian approximation inside `|k - lam| ≤ lam / 2`: writing
`t = (k - lam) / √lam`, the Poisson term `e^{-λ} λ^k / k!` differs from
`exp(-t^2 / 2) / √(2 π λ)` by a multiplicative factor `exp(E)` with
`|E| ≤ 1 / (6 λ) + |t| / √λ + 4 |t|^3 / √λ`. -/
private lemma poisson_term_gaussian_approx {lam : ℝ} {k : ℕ} (hlam : 2 ≤ lam)
    (hk : |(k : ℝ) - lam| ≤ lam / 2) :
    ∃ E : ℝ,
      |E| ≤ 1 / (6 * lam) + |stdGrid lam k| / Real.sqrt lam +
          4 * |stdGrid lam k| ^ 3 / Real.sqrt lam ∧
      Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) =
        (1 / Real.sqrt (2 * Real.pi * lam)) * stdGauss (stdGrid lam k) * Real.exp E := by
  have hlam_pos : 0 < lam := by linarith
  have hk_ge : lam / 2 ≤ (k : ℝ) := by linarith [(abs_le.mp hk).1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  set t := stdGrid lam k
  set u := ((k : ℝ) - lam) / lam
  have hu_le : |u| ≤ 1 / 2 := by
    rw [show u = ((k : ℝ) - lam) / lam from rfl, abs_div, abs_of_pos hlam_pos]
    exact (div_le_iff₀ hlam_pos).mpr (by linarith)
  have h1u : 1 + u = (k : ℝ) / lam := by dsimp only [u]; field_simp [hlam_pos.ne']; ring
  have ht_eq : u = t / Real.sqrt lam := by
    dsimp only [u, t, stdGrid]; rw [div_div, Real.mul_self_sqrt hlam_pos.le]
  have hlhs_pos : 0 < Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) := by positivity
  have hrhs_pos : 0 < (1 / Real.sqrt (2 * Real.pi * lam)) * stdGauss t := by
    dsimp only [stdGauss]; positivity
  let E := Real.log (Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))) -
    Real.log ((1 / Real.sqrt (2 * Real.pi * lam)) * stdGauss t)
  refine ⟨E, ?_, ?_⟩
  · have hlog_lhs : Real.log (Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))) =
        -lam + (k : ℝ) * Real.log lam - Real.log (k.factorial : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
        Real.log_div (by positivity) (by positivity), Real.log_pow]
      ring
    have hlog_rhs : Real.log ((1 / Real.sqrt (2 * Real.pi * lam)) * stdGauss t) =
        -(1 / 2) * Real.log (2 * Real.pi * lam) - t ^ 2 / 2 := by
      dsimp only [stdGauss]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div one_ne_zero (by positivity),
        Real.log_one, zero_sub, Real.log_sqrt (by positivity), Real.log_exp]
      ring
    have hst_expand :
        Real.log (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) =
          (1 / 2) * Real.log (2 * Real.pi * (k : ℝ)) + (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
        Real.log_pow, Real.log_div hk_pos.ne' (by positivity), Real.log_exp]
      ring
    have hst_lo : (1 / 2) * Real.log (2 * Real.pi * (k : ℝ)) + (k : ℝ) * Real.log (k : ℝ) -
        (k : ℝ) ≤ Real.log (k.factorial : ℝ) :=
      hst_expand ▸ Real.log_le_log (by positivity) (Stirling.le_factorial_stirling k)
    have hst_hi : Real.log (k.factorial : ℝ) ≤
        (1 / 2) * Real.log (2 * Real.pi * (k : ℝ)) + (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) +
          1 / (12 * (k : ℝ)) := by
      have h := Real.log_le_log (by positivity) (factorial_le_stirling_mul_exp hk1)
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp, hst_expand] at h
    set E1 := (1 / 2) * Real.log (2 * Real.pi * (k : ℝ)) + (k : ℝ) * Real.log (k : ℝ) -
      (k : ℝ) - Real.log (k.factorial : ℝ)
    have hE1 : |E1| ≤ 1 / (6 * lam) := by
      have h12 : 1 / (12 * (k : ℝ)) ≤ 1 / (6 * lam) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      rw [abs_le]; dsimp only [E1]
      exact ⟨by linarith, by linarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 6 * lam)]⟩
    have hlog_ratio : Real.log (2 * Real.pi * lam) - Real.log (2 * Real.pi * (k : ℝ)) =
        -Real.log (1 + u) := by
      rw [h1u, Real.log_div hk_pos.ne' hlam_pos.ne',
        Real.log_mul (by positivity) hlam_pos.ne', Real.log_mul (by positivity) hk_pos.ne']
      ring
    have hk_log : (k : ℝ) * Real.log lam - (k : ℝ) * Real.log (k : ℝ) =
        -lam * (1 + u) * Real.log (1 + u) := by
      rw [h1u, Real.log_div hk_pos.ne' hlam_pos.ne']; field_simp [hlam_pos.ne']; ring
    have hE_split : E = E1 + (-(1 / 2) * Real.log (1 + u)) +
        (lam * (u - (1 + u) * Real.log (1 + u)) + t ^ 2 / 2) := by
      dsimp only [E, E1]
      rw [hlog_lhs, hlog_rhs]
      have hkl : (k : ℝ) - lam = lam * u := by dsimp only [u]; field_simp [hlam_pos.ne']
      linarith [hlog_ratio, hk_log, hkl]
    have hE2 : |-(1 / 2) * Real.log (1 + u)| ≤ |t| / Real.sqrt lam := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2) * |Real.log (1 + u)| ≤ (1 / 2) * (2 * |u|) := by
              gcongr; exact abs_log_one_add_le hu_le
        _ = |u| := by ring
        _ = |t| / Real.sqrt lam := by
              rw [ht_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr hlam_pos)]
    have hE3 : |lam * (u - (1 + u) * Real.log (1 + u)) + t ^ 2 / 2| ≤
        4 * |t| ^ 3 / Real.sqrt lam := by
      set r := Real.log (1 + u) - (u - u ^ 2 / 2)
      have hr : |r| ≤ 2 * |u| ^ 3 := abs_log_one_add_sub_le hu_le
      have hlam_u2 : lam * u ^ 2 = t ^ 2 := by
        rw [ht_eq, div_pow, Real.sq_sqrt hlam_pos.le]; field_simp [hlam_pos.ne']
      have halg : lam * (u - (1 + u) * Real.log (1 + u)) + t ^ 2 / 2 =
          lam * (u ^ 3 / 2 - (1 + u) * r) := by dsimp only [r]; linarith [hlam_u2]
      rw [halg, abs_mul, abs_of_pos hlam_pos]
      have h1u_abs : |1 + u| ≤ 3 / 2 := abs_le.mpr
        ⟨by linarith [(abs_le.mp hu_le).1], by linarith [(abs_le.mp hu_le).2]⟩
      have hinner : |u ^ 3 / 2 - (1 + u) * r| ≤ 4 * |u| ^ 3 := by
        calc |u ^ 3 / 2 - (1 + u) * r|
            ≤ |u ^ 3 / 2| + |(1 + u) * r| := abs_sub _ _
          _ = |u| ^ 3 / 2 + |1 + u| * |r| := by
                rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
          _ ≤ |u| ^ 3 / 2 + (3 / 2) * (2 * |u| ^ 3) := by gcongr
          _ ≤ 4 * |u| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg u) 3]
      have hlam_u3 : lam * |u| ^ 3 = |t| ^ 3 / Real.sqrt lam := by
        rw [ht_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr hlam_pos), div_pow]
        have hsq : Real.sqrt lam ^ 3 = lam * Real.sqrt lam := by
          rw [pow_succ, pow_two, Real.mul_self_sqrt hlam_pos.le]
        rw [hsq]; field_simp [hlam_pos.ne', (Real.sqrt_pos.mpr hlam_pos).ne']
      calc lam * |u ^ 3 / 2 - (1 + u) * r| ≤ lam * (4 * |u| ^ 3) := by gcongr
        _ = 4 * (lam * |u| ^ 3) := by ring
        _ = 4 * |t| ^ 3 / Real.sqrt lam := by rw [hlam_u3]; ring
    rw [hE_split]
    calc |E1 + -(1 / 2) * Real.log (1 + u) +
            (lam * (u - (1 + u) * Real.log (1 + u)) + t ^ 2 / 2)|
        ≤ |E1 + -(1 / 2) * Real.log (1 + u)| +
            |lam * (u - (1 + u) * Real.log (1 + u)) + t ^ 2 / 2| := abs_add_le _ _
      _ ≤ (|E1| + |-(1 / 2) * Real.log (1 + u)|) +
            |lam * (u - (1 + u) * Real.log (1 + u)) + t ^ 2 / 2| := by gcongr; exact abs_add_le _ _
      _ ≤ 1 / (6 * lam) + |t| / Real.sqrt lam + 4 * |t| ^ 3 / Real.sqrt lam := by linarith
  · dsimp only [E]
    rw [Real.exp_sub, Real.exp_log hlhs_pos, Real.exp_log hrhs_pos]
    field_simp [hrhs_pos.ne', (stdGauss_pos t).ne']

/-! ### Gaussian Integrals and Tail Estimates -/

/-- Integrability of `stdGauss`. -/
private lemma integrable_stdGauss : Integrable stdGauss := by
  have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  change Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.exp (-(x ^ 2) / 2)
  congr 1; ring

/-- Symmetry of the standard Gaussian tail: `∫_{(-∞, u]} stdGauss = ∫_{(-u, ∞)} stdGauss`. -/
private lemma integral_stdGauss_Iic_eq_Ioi (u : ℝ) :
    ∫ t in Set.Iic u, stdGauss t = ∫ t in Set.Ioi (-u), stdGauss t := by
  have h := (integral_comp_neg_Ioi (-u) stdGauss).symm
  simpa only [neg_neg, stdGauss, neg_sq] using h

/-- Half-line standard Gaussian integral: `∫_{(-∞, 0]} exp(-t^2 / 2) = √(2 π) / 2`. -/
theorem integral_gaussian_Iic_zero :
    ∫ t in Set.Iic (0 : ℝ), Real.exp (-(t ^ 2) / 2) = Real.sqrt (2 * Real.pi) / 2 := by
  change ∫ t in Set.Iic (0 : ℝ), stdGauss t = _
  rw [integral_stdGauss_Iic_eq_Ioi, neg_zero]
  have h := integral_gaussian_Ioi (1 / 2 : ℝ)
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), stdGauss t) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    change Real.exp (-(t ^ 2) / 2) = Real.exp (-(1 / 2 : ℝ) * t ^ 2)
    congr 1; ring
  rw [hcongr, h]; congr 2; ring

/-- Upper bound (Mills ratio) for the Gaussian upper tail: for `x > 0`,
`∫_{(x, ∞)} stdGauss ≤ (1 / x) * stdGauss x`. -/
private lemma integral_stdGauss_Ioi_le {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, stdGauss t ≤ (1 / x) * stdGauss x := by
  have hint_t : IntegrableOn (fun t : ℝ ↦ t * stdGauss t) (Set.Ioi x) := by
    have h := (integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).integrableOn
      (s := Set.Ioi x)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    change t * Real.exp (-(1 / 2 : ℝ) * t ^ 2) = t * Real.exp (-(t ^ 2) / 2)
    congr 2; ring
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt (fun s : ℝ ↦ -stdGauss s) (t * stdGauss t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-t) t :=
      (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring)
    exact (h1.exp.neg).congr_deriv (by dsimp only [stdGauss]; ring)
  have htend : Tendsto (fun s : ℝ ↦ -stdGauss s) atTop (𝓝 0) := by
    have hsq : Tendsto (fun s : ℝ ↦ -(s ^ 2) / 2) atTop atBot :=
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (show -(1 / 2 : ℝ) < 0 by norm_num)).congr (fun s ↦ by ring)
    simpa only [Function.comp_def, stdGauss, neg_zero] using (Real.tendsto_exp_atBot.comp hsq).neg
  have hexact : ∫ t in Set.Ioi x, t * stdGauss t = stdGauss x := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_t htend
  have hmono : ∫ t in Set.Ioi x, stdGauss t ≤ ∫ t in Set.Ioi x, (1 / x) * (t * stdGauss t) := by
    refine setIntegral_mono_on integrable_stdGauss.integrableOn (hint_t.const_mul _)
      measurableSet_Ioi fun t ht ↦ ?_
    have hle : 1 ≤ (1 / x) * t := by
      rw [one_div_mul_eq_div, one_le_div hx]; exact le_of_lt ht
    have hpos : 0 ≤ stdGauss t := (Real.exp_pos _).le
    calc stdGauss t = 1 * stdGauss t := (one_mul _).symm
      _ ≤ ((1 / x) * t) * stdGauss t := by gcongr
      _ = (1 / x) * (t * stdGauss t) := by ring
  rwa [integral_const_mul, hexact] at hmono

/-- Lower bound for the Gaussian tail: for `x ≥ 1`,
`(1 / x) * exp(-3 / 2) * stdGauss x ≤ ∫_{(x, ∞)} stdGauss`. -/
private lemma integral_stdGauss_Ioi_ge {x : ℝ} (hx : 1 ≤ x) :
    (1 / x) * Real.exp (-(3 / 2 : ℝ)) * stdGauss x ≤ ∫ t in Set.Ioi x, stdGauss t := by
  have hx_pos : 0 < x := by linarith
  have h1 : ∫ t in Set.Ioc x (x + 1 / x), stdGauss t ≤ ∫ t in Set.Ioi x, stdGauss t :=
    setIntegral_mono_set integrable_stdGauss.integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ ht ↦ ht.1)
  have h2 : ∫ _ in Set.Ioc x (x + 1 / x), Real.exp (-(3 / 2 : ℝ)) * stdGauss x ≤
      ∫ t in Set.Ioc x (x + 1 / x), stdGauss t := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      integrable_stdGauss.integrableOn measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [stdGauss]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hinv : 1 / x ≤ 1 := div_le_one_of_le₀ hx hx_pos.le
    have hstep : (x + 1 / x) ^ 2 = x ^ 2 + 2 + (1 / x) ^ 2 := by field_simp [hx_pos.ne']; ring
    have ht_lo : 0 ≤ t := by linarith [ht.1]
    have hsq1 : t ^ 2 ≤ (x + 1 / x) ^ 2 := by nlinarith [ht.2]
    nlinarith
  have hconst : ∫ _ in Set.Ioc x (x + 1 / x), Real.exp (-(3 / 2 : ℝ)) * stdGauss x =
      (1 / x) * Real.exp (-(3 / 2 : ℝ)) * stdGauss x := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      show x + 1 / x - x = 1 / x by ring, ENNReal.toReal_ofReal (by positivity)]
    ring
  linarith

/-- Positivity of `∫_{(-∞, u]} exp(-t^2 / 2)` for every real `u`. -/
theorem integral_gaussian_Iic_pos (u : ℝ) :
    0 < ∫ t in Set.Iic u, Real.exp (-(t ^ 2) / 2) := by
  change 0 < ∫ t in Set.Iic u, stdGauss t
  by_cases hu : u ≤ -1
  · rw [integral_stdGauss_Iic_eq_Ioi]
    have hmu : 0 < -u := by linarith
    have h := integral_stdGauss_Ioi_ge (x := -u) (by linarith)
    exact lt_of_lt_of_le (by dsimp only [stdGauss]; positivity) h
  · push Not at hu
    have hmono := setIntegral_mono_set integrable_stdGauss.integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall (Set.Iic_subset_Iic.mpr hu.le))
    rw [integral_stdGauss_Iic_eq_Ioi, neg_neg] at hmono
    have hge := integral_stdGauss_Ioi_ge (x := 1) le_rfl
    have hpos : (0 : ℝ) < (1 / 1) * Real.exp (-(3 / 2 : ℝ)) * stdGauss 1 := by
      dsimp only [stdGauss]; positivity
    linarith

/-- Gaussian tail ratio for `u ≤ -1` and `C > 0`:
`∫_{(-∞, u - C / |u|]} stdGauss ≤ exp(3 / 2 - C) * ∫_{(-∞, u]} stdGauss`. -/
private lemma integral_stdGauss_Iic_shift_le {u C : ℝ} (hu : u ≤ -1) (hC : 0 < C) :
    ∫ t in Set.Iic (u - C / |u|), stdGauss t ≤
      Real.exp (3 / 2 - C) * ∫ t in Set.Iic u, stdGauss t := by
  have hx : 1 ≤ -u := by linarith
  have hx_pos : 0 < -u := by linarith
  rw [abs_of_neg (by linarith : u < 0), integral_stdGauss_Iic_eq_Ioi, integral_stdGauss_Iic_eq_Ioi]
  set x := -u
  rw [show -(u - C / x) = x + C / x by dsimp only [x]; ring]
  have hhi := integral_stdGauss_Ioi_le (x := x + C / x) (by positivity)
  have hlo := integral_stdGauss_Ioi_ge hx
  have hexp : stdGauss (x + C / x) ≤ stdGauss x * Real.exp (-C) := by
    dsimp only [stdGauss]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (x + C / x) ^ 2 = x ^ 2 + 2 * C + (C / x) ^ 2 := by field_simp [hx_pos.ne']; ring
    nlinarith [sq_nonneg (C / x)]
  have hinv : 1 / (x + C / x) ≤ 1 / x :=
    div_le_div_of_nonneg_left zero_le_one hx_pos (by linarith [div_pos hC hx_pos])
  calc ∫ t in Set.Ioi (x + C / x), stdGauss t
      ≤ (1 / (x + C / x)) * stdGauss (x + C / x) := hhi
    _ ≤ (1 / x) * (stdGauss x * Real.exp (-C)) :=
        mul_le_mul hinv hexp (stdGauss_nonneg _) (by positivity)
    _ = Real.exp (3 / 2 - C) * ((1 / x) * Real.exp (-(3 / 2 : ℝ)) * stdGauss x) := by
          rw [show (3 : ℝ) / 2 - C = 3 / 2 + -C by ring, Real.exp_add]
          have hcan : Real.exp (3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linear_combination ((1 / x) * stdGauss x * Real.exp (-C)) * hcan.symm
    _ ≤ Real.exp (3 / 2 - C) * ∫ t in Set.Ioi x, stdGauss t := by gcongr

/-! ### Monotone Riemann-Sum Comparison for the Gaussian Density -/

/-- Shifting index by `1` on `Finset.Ico a b` equals summing over `Finset.Ioc a b`. -/
private lemma sum_Ico_succ_eq_sum_Ioc (g : ℕ → ℝ) (a b : ℕ) :
    ∑ k ∈ Finset.Ico a b, g (k + 1) = ∑ m ∈ Finset.Ioc a b, g m := by
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk ⊢; omega
  · intro _ _ _ _ h; dsimp only at h; omega
  · intro m hm; simp only [Finset.mem_coe, Finset.mem_Ioc] at hm
    exact ⟨m - 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
  · intro _ _; rfl

/-- On the increasing half-line `(-∞, 0]`, the step-`1/√λ` Gaussian Riemann sum over `k ∈ [a, b]`
exceeds the integral by at most one endpoint term `(1 / √λ) * stdGauss (stdGrid lam b)`. -/
private lemma riemann_gaussian_nonpos {lam : ℝ} {a b : ℕ} (hlam : 0 < lam) (hab : a ≤ b)
    (hb : (b : ℝ) ≤ lam) :
    (∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) ≤
        (∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) ∧
      (∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) ≤
        (∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) +
          (1 / Real.sqrt lam) * stdGauss (stdGrid lam b) := by
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hstep : ∀ k : ℕ, stdGrid lam (k + 1) - stdGrid lam k = 1 / Real.sqrt lam := fun k ↦ by
    dsimp only [stdGrid]; push_cast; field_simp [hsq.ne']; ring
  have htel : ∑ k ∈ Finset.Ico a b, ∫ x in stdGrid lam k..stdGrid lam (k + 1), stdGauss x =
      ∫ x in stdGrid lam a..stdGrid lam b, stdGauss x :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hab
      (fun _ _ ↦ integrable_stdGauss.intervalIntegrable)
  have hcell : ∀ k ∈ Finset.Ico a b,
      (1 / Real.sqrt lam) * stdGauss (stdGrid lam k) ≤
        ∫ x in stdGrid lam k..stdGrid lam (k + 1), stdGauss x ∧
      ∫ x in stdGrid lam k..stdGrid lam (k + 1), stdGauss x ≤
        (1 / Real.sqrt lam) * stdGauss (stdGrid lam (k + 1)) := fun k hk ↦ by
    have htk : stdGrid lam k ≤ stdGrid lam (k + 1) := by linarith [hstep k, div_pos one_pos hsq]
    have htk1 : stdGrid lam (k + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by have : ((k + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
          linarith) hsq.le
    have hlo := intervalIntegral.integral_mono_on htk
      (intervalIntegrable_const (c := stdGauss (stdGrid lam k)))
      integrable_stdGauss.intervalIntegrable
      (fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, htk1]))
    have hhi := intervalIntegral.integral_mono_on htk integrable_stdGauss.intervalIntegrable
      (intervalIntegrable_const (c := stdGauss (stdGrid lam (k + 1))))
      (fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hx.2, htk1]))
    rw [intervalIntegral.integral_const, smul_eq_mul, hstep k] at hlo hhi; exact ⟨hlo, hhi⟩
  have hsum_lo := htel ▸ Finset.sum_le_sum fun k hk ↦ (hcell k hk).1
  have hsum_hi := htel ▸ Finset.sum_le_sum fun k hk ↦ (hcell k hk).2
  have hsplit : ∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k) =
      (∑ k ∈ Finset.Ico a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) +
        (1 / Real.sqrt lam) * stdGauss (stdGrid lam b) := by
    have hEq : Finset.Icc a b = insert b (Finset.Ico a b) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hEq, Finset.sum_insert (by simp), add_comm]
  have hshift : ∑ k ∈ Finset.Ico a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam (k + 1)) ≤
      ∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k) := by
    rw [sum_Ico_succ_eq_sum_Ioc (fun m ↦ (1 / Real.sqrt lam) * stdGauss (stdGrid lam m))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ ↦ by dsimp only [stdGauss]; positivity)
  exact ⟨hsum_hi.trans hshift, by linarith⟩

/-- On `[0, ∞)`, the step-`1/√λ` Gaussian Riemann sum over `k ∈ [a, b]` matches the integral
within `(1 / √λ) * stdGauss (stdGrid lam a)`. -/
private lemma riemann_gaussian_nonneg {lam : ℝ} {a b : ℕ} (hlam : 0 < lam) (hab : a ≤ b)
    (ha : lam ≤ (a : ℝ)) :
    (∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) ≤
        (∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) ∧
      (∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) ≤
        (∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) +
          (1 / Real.sqrt lam) * stdGauss (stdGrid lam a) := by
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hstep : ∀ k : ℕ, stdGrid lam (k + 1) - stdGrid lam k = 1 / Real.sqrt lam := fun k ↦ by
    dsimp only [stdGrid]; push_cast; field_simp [hsq.ne']; ring
  have htel : ∑ k ∈ Finset.Ico a b, ∫ x in stdGrid lam k..stdGrid lam (k + 1), stdGauss x =
      ∫ x in stdGrid lam a..stdGrid lam b, stdGauss x :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hab
      (fun _ _ ↦ integrable_stdGauss.intervalIntegrable)
  have hcell : ∀ k ∈ Finset.Ico a b,
      (1 / Real.sqrt lam) * stdGauss (stdGrid lam (k + 1)) ≤
        ∫ x in stdGrid lam k..stdGrid lam (k + 1), stdGauss x ∧
      ∫ x in stdGrid lam k..stdGrid lam (k + 1), stdGauss x ≤
        (1 / Real.sqrt lam) * stdGauss (stdGrid lam k) := fun k hk ↦ by
    have htk : stdGrid lam k ≤ stdGrid lam (k + 1) := by linarith [hstep k, div_pos one_pos hsq]
    have htk0 : 0 ≤ stdGrid lam k := div_nonneg
      (by have : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
          linarith) hsq.le
    have hlo := intervalIntegral.integral_mono_on htk
      (intervalIntegrable_const (c := stdGauss (stdGrid lam (k + 1))))
      integrable_stdGauss.intervalIntegrable
      (fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [htk0, hx.1, hx.2]))
    have hhi := intervalIntegral.integral_mono_on htk integrable_stdGauss.intervalIntegrable
      (intervalIntegrable_const (c := stdGauss (stdGrid lam k)))
      (fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [htk0, hx.1]))
    rw [intervalIntegral.integral_const, smul_eq_mul, hstep k] at hlo hhi; exact ⟨hlo, hhi⟩
  have hsum_lo := htel ▸ Finset.sum_le_sum fun k hk ↦ (hcell k hk).1
  have hsum_hi := htel ▸ Finset.sum_le_sum fun k hk ↦ (hcell k hk).2
  have hsplit : ∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k) =
      (1 / Real.sqrt lam) * stdGauss (stdGrid lam a) +
        ∑ k ∈ Finset.Ico a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam (k + 1)) := by
    rw [sum_Ico_succ_eq_sum_Ioc (fun m ↦ (1 / Real.sqrt lam) * stdGauss (stdGrid lam m))]
    have hEq : Finset.Icc a b = insert a (Finset.Ioc a b) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hEq, Finset.sum_insert (by simp)]
  have hsub : ∑ k ∈ Finset.Ico a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k) ≤
      ∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ ↦ by dsimp only [stdGauss]; positivity)
  exact ⟨hsum_hi.trans hsub, by linarith⟩

/-- General Gaussian Riemann-sum error on any integer interval `[a, b]`:
`|∑_{k=a}^b (1/√λ) stdGauss (stdGrid lam k) - ∫_{t_a}^{t_b} stdGauss| ≤ 3 / √λ`. -/
private lemma abs_riemann_gaussian_sub_le {lam : ℝ} {a b : ℕ} (hlam : 0 < lam) (hab : a ≤ b) :
    |(∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) -
        ∫ x in stdGrid lam a..stdGrid lam b, stdGauss x| ≤ 3 / Real.sqrt lam := by
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have h3 : (3 : ℝ) / Real.sqrt lam = 3 * (1 / Real.sqrt lam) := by ring
  have hf_le1 : ∀ x : ℝ, stdGauss x ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  by_cases hb : (b : ℝ) ≤ lam
  · have ⟨hlo, hhi⟩ := riemann_gaussian_nonpos hlam hab hb
    have h1 : (1 / Real.sqrt lam) * stdGauss (stdGrid lam b) ≤ 1 / Real.sqrt lam := by
      simpa using mul_le_mul_of_nonneg_left (hf_le1 _) (by positivity : 0 ≤ 1 / Real.sqrt lam)
    rw [abs_le, h3]; constructor <;> linarith [div_pos one_pos hsq]
  · push Not at hb
    by_cases ha : lam ≤ (a : ℝ)
    · have ⟨hlo, hhi⟩ := riemann_gaussian_nonneg hlam hab ha
      have h1 : (1 / Real.sqrt lam) * stdGauss (stdGrid lam a) ≤ 1 / Real.sqrt lam := by
        simpa using mul_le_mul_of_nonneg_left (hf_le1 _) (by positivity : 0 ≤ 1 / Real.sqrt lam)
      rw [abs_le, h3]; constructor <;> linarith [div_pos one_pos hsq]
    · push Not at ha
      set m := ⌊lam⌋₊
      have hm_le : (m : ℝ) ≤ lam := Nat.floor_le hlam.le
      have hlam_lt : lam < ((m + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one lam
      have ham : a ≤ m := Nat.le_floor ha.le
      have hmb : m + 1 ≤ b := by
        by_contra h
        have : (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : b ≤ m)
        linarith
      have hsplit_sum :
          ∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k) =
            (∑ k ∈ Finset.Icc a m, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) +
              (∑ k ∈ Finset.Icc (m + 1) b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) := by
        rw [← Finset.sum_union]
        · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
      have hsplit_int :
          ∫ x in stdGrid lam a..stdGrid lam b, stdGauss x =
            (∫ x in stdGrid lam a..stdGrid lam m, stdGauss x) +
              (∫ x in stdGrid lam m..stdGrid lam (m + 1), stdGauss x) +
              (∫ x in stdGrid lam (m + 1)..stdGrid lam b, stdGauss x) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (a := stdGrid lam a) (b := stdGrid lam m) (c := stdGrid lam (m + 1))
          integrable_stdGauss.intervalIntegrable integrable_stdGauss.intervalIntegrable
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (a := stdGrid lam a) (b := stdGrid lam (m + 1)) (c := stdGrid lam b)
          integrable_stdGauss.intervalIntegrable integrable_stdGauss.intervalIntegrable
        linarith
      have ⟨hL1, hL2⟩ := riemann_gaussian_nonpos hlam ham hm_le
      have ⟨hR1, hR2⟩ := riemann_gaussian_nonneg hlam hmb hlam_lt.le
      have htm_le : stdGrid lam m ≤ stdGrid lam (m + 1) := by
        dsimp only [stdGrid]; push_cast; gcongr; linarith
      have hgap_lo : 0 ≤ ∫ x in stdGrid lam m..stdGrid lam (m + 1), stdGauss x :=
        intervalIntegral.integral_nonneg htm_le (fun _ _ ↦ (Real.exp_pos _).le)
      have hgap_hi : ∫ x in stdGrid lam m..stdGrid lam (m + 1), stdGauss x ≤ 1 / Real.sqrt lam := by
        have h1 := intervalIntegral.integral_mono_on htm_le
          integrable_stdGauss.intervalIntegrable intervalIntegrable_const (fun x _ ↦ hf_le1 x)
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
        have hdiff : stdGrid lam (m + 1) - stdGrid lam m = 1 / Real.sqrt lam := by
          dsimp only [stdGrid]; push_cast; field_simp [hsq.ne']; ring
        linarith
      have hfL : (1 / Real.sqrt lam) * stdGauss (stdGrid lam m) ≤ 1 / Real.sqrt lam := by
        simpa using mul_le_mul_of_nonneg_left (hf_le1 _) (by positivity : 0 ≤ 1 / Real.sqrt lam)
      have hfR : (1 / Real.sqrt lam) * stdGauss (stdGrid lam (m + 1)) ≤ 1 / Real.sqrt lam := by
        simpa using mul_le_mul_of_nonneg_left (hf_le1 _) (by positivity : 0 ≤ 1 / Real.sqrt lam)
      rw [hsplit_sum, hsplit_int, abs_le, h3]
      constructor <;> linarith [div_pos one_pos hsq]

/-! ### Finite Poisson Chebyshev and Geometric Tail Bounds -/

/-- Exact finite-truncation Poisson variance bound: for `lam ≥ 0` and `N ≥ 2` with `lam ≤ N`,
`∑_{k=0}^N (k - λ)^2 (λ^k / k!) ≤ λ e^λ`. -/
private lemma poisson_finite_chebyshev {lam : ℝ} {N : ℕ} (hlam : 0 ≤ lam) (hN2 : 2 ≤ N)
    (hlamN : lam ≤ (N : ℝ)) :
    ∑ k ∈ Finset.range (N + 1), ((k : ℝ) - lam) ^ 2 * (lam ^ k / (k.factorial : ℝ)) ≤
      lam * Real.exp lam := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), lam ^ k / (k.factorial : ℝ)
  have h1 : ∑ k ∈ Finset.range (M + 3), (k : ℝ) * (lam ^ k / (k.factorial : ℝ)) =
      lam * S (M + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.factorial_succ, pow_succ]; push_cast
    field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]
  have h2 : ∑ k ∈ Finset.range (M + 3),
      (k : ℝ) * ((k : ℝ) - 1) * (lam ^ k / (k.factorial : ℝ)) = lam ^ 2 * S M := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, sub_self, mul_zero]
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]; push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [hk1, hk2]; ring
  have hexpand :
      ∑ k ∈ Finset.range (M + 3), ((k : ℝ) - lam) ^ 2 * (lam ^ k / (k.factorial : ℝ)) =
        lam * S (M + 1) + lam ^ 2 * (S M - 2 * S (M + 1) + S (M + 2)) := by
    have hterm : ∀ k : ℕ, ((k : ℝ) - lam) ^ 2 * (lam ^ k / (k.factorial : ℝ)) =
        (k : ℝ) * ((k : ℝ) - 1) * (lam ^ k / (k.factorial : ℝ)) +
          (1 - 2 * lam) * ((k : ℝ) * (lam ^ k / (k.factorial : ℝ))) +
            lam ^ 2 * (lam ^ k / (k.factorial : ℝ)) := fun k ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2]
    change lam ^ 2 * S M + (1 - 2 * lam) * (lam * S (M + 1)) + lam ^ 2 * S (M + 2) = _
    ring
  have hdiff_nonpos : S M - 2 * S (M + 1) + S (M + 2) ≤ 0 := by
    have hS1 : S (M + 1) = S M + lam ^ (M + 1) / ((M + 1).factorial : ℝ) :=
      Finset.sum_range_succ _ _
    have hS2 : S (M + 2) = S (M + 1) + lam ^ (M + 2) / ((M + 2).factorial : ℝ) :=
      Finset.sum_range_succ _ _
    have hstep : lam ^ (M + 2) / ((M + 2).factorial : ℝ) ≤
        lam ^ (M + 1) / ((M + 1).factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]; push_cast
      have hpos : 0 < ((M : ℝ) + 1 + 1) := by positivity
      have hrw : lam ^ (M + 1) * lam / (((M : ℝ) + 1 + 1) * ((M + 1).factorial : ℝ)) =
          (lam / ((M : ℝ) + 1 + 1)) * (lam ^ (M + 1) / ((M + 1).factorial : ℝ)) := by
        rw [div_mul_div_comm, mul_comm lam]
      rw [hrw]
      have hratio : lam / ((M : ℝ) + 1 + 1) ≤ 1 := by
        rw [div_le_one hpos]; push_cast at hlamN; linarith
      calc (lam / ((M : ℝ) + 1 + 1)) * (lam ^ (M + 1) / ((M + 1).factorial : ℝ))
          ≤ 1 * (lam ^ (M + 1) / ((M + 1).factorial : ℝ)) := by gcongr
        _ = lam ^ (M + 1) / ((M + 1).factorial : ℝ) := one_mul _
    linarith
  have hS_le : S (M + 1) ≤ Real.exp lam := Real.sum_le_exp_of_nonneg hlam _
  rw [hexpand]
  nlinarith [sq_nonneg lam]

/-- Poisson Chebyshev tail bound on any subset of indices with `|k - λ| ≥ M √λ`. -/
private lemma poisson_chebyshev_subset_le {lam M : ℝ} {s : Finset ℕ} (hlam : 0 < lam)
    (hM : 0 < M) (hs : ∀ k ∈ s, M * Real.sqrt lam ≤ |(k : ℝ) - lam|) :
    ∑ k ∈ s, Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) ≤ 1 / M ^ 2 := by
  let N := max (s.sup id) (⌈lam⌉₊ + 2)
  have hN2 : 2 ≤ N := le_trans (by omega) (le_max_right _ _)
  have hlamN : lam ≤ (N : ℝ) := by
    have h1 : lam ≤ (⌈lam⌉₊ : ℝ) := Nat.le_ceil lam
    have h2 : (⌈lam⌉₊ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (by omega : ⌈lam⌉₊ ≤ ⌈lam⌉₊ + 2) (le_max_right _ _)
    linarith
  have hsub : s ⊆ Finset.range (N + 1) := fun k hk ↦ by
    rw [Finset.mem_range]
    have h1 : k ≤ s.sup id := Finset.le_sup (f := id) hk
    have h2 : s.sup id ≤ N := le_max_left _ _
    omega
  have hsum_le :
      (M ^ 2 * lam) * (∑ k ∈ s, lam ^ k / (k.factorial : ℝ)) ≤
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) - lam) ^ 2 * (lam ^ k / (k.factorial : ℝ)) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity))
    have hsq : M ^ 2 * lam ≤ ((k : ℝ) - lam) ^ 2 := by
      have h1 := hs k hk
      have h2 : (M * Real.sqrt lam) ^ 2 ≤ |(k : ℝ) - lam| ^ 2 := by
        nlinarith [mul_nonneg hM.le (Real.sqrt_nonneg lam), abs_nonneg ((k : ℝ) - lam)]
      rwa [mul_pow, Real.sq_sqrt hlam.le, sq_abs] at h2
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hbound : ∑ k ∈ s, lam ^ k / (k.factorial : ℝ) ≤ Real.exp lam / M ^ 2 := by
    have h1 := hsum_le.trans (poisson_finite_chebyshev hlam.le hN2 hlamN)
    rw [le_div_iff₀ (pow_pos hM 2)]; nlinarith
  rw [← Finset.mul_sum]
  calc Real.exp (-lam) * ∑ k ∈ s, lam ^ k / (k.factorial : ℝ)
      ≤ Real.exp (-lam) * (Real.exp lam / M ^ 2) := by gcongr
    _ = 1 / M ^ 2 := by rw [mul_div_assoc', ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Geometric lower tail bound: for `k₁ < λ`,
`∑_{k < k₁} λ^k / k! ≤ (λ / (λ - k₁)) * (λ^{k₁} / k₁!)`. -/
private lemma poisson_geometric_lower_tail {lam : ℝ} {k₁ : ℕ} (hlam : 0 < lam)
    (hk₁ : (k₁ : ℝ) < lam) :
    ∑ k ∈ Finset.range k₁, lam ^ k / (k.factorial : ℝ) ≤
      (lam / (lam - (k₁ : ℝ))) * (lam ^ k₁ / (k₁.factorial : ℝ)) := by
  let r := (k₁ : ℝ) / lam
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := (div_lt_one hlam).mpr hk₁
  have hstep : ∀ m : ℕ, m ≤ k₁ →
      lam ^ (k₁ - m) / ((k₁ - m).factorial : ℝ) ≤ r ^ m * (lam ^ k₁ / (k₁.factorial : ℝ)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hsub : k₁ - m = (k₁ - (m + 1)) + 1 := by omega
      have hcast : (((k₁ - (m + 1) : ℕ) : ℝ) + 1) = ((k₁ - m : ℕ) : ℝ) := by
        exact_mod_cast hsub.symm
      have hratio : lam ^ (k₁ - (m + 1)) / ((k₁ - (m + 1)).factorial : ℝ) =
          (((k₁ - m : ℕ) : ℝ) / lam) * (lam ^ (k₁ - m) / ((k₁ - m).factorial : ℝ)) := by
        nth_rw 2 [hsub]; nth_rw 2 [hsub]
        rw [pow_succ, Nat.factorial_succ]; push_cast
        rw [hcast]
        have hpos : ((k₁ - m : ℕ) : ℝ) ≠ 0 := by
          have : 0 < k₁ - m := by omega
          positivity
        have hfac : (((k₁ - (m + 1)).factorial : ℝ)) ≠ 0 := by positivity
        field_simp [hlam.ne', hpos, hfac]
      have hcoef : (((k₁ - m : ℕ) : ℝ) / lam) ≤ r := by
        dsimp only [r]; gcongr; exact_mod_cast Nat.sub_le k₁ m
      rw [hratio, pow_succ']
      calc (((k₁ - m : ℕ) : ℝ) / lam) * (lam ^ (k₁ - m) / ((k₁ - m).factorial : ℝ))
          ≤ r * (r ^ m * (lam ^ k₁ / (k₁.factorial : ℝ))) :=
            mul_le_mul hcoef hih (by positivity) hr_nonneg
        _ = r * r ^ m * (lam ^ k₁ / (k₁.factorial : ℝ)) := by ring
  have hrew : ∑ k ∈ Finset.range k₁, lam ^ k / (k.factorial : ℝ) =
      ∑ m ∈ Finset.Icc 1 k₁, lam ^ (k₁ - m) / ((k₁ - m).factorial : ℝ) := by
    refine Finset.sum_nbij (fun k ↦ k₁ - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at h; omega
    · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨k₁ - m, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro k hk; simp only [Finset.mem_range] at hk; rw [Nat.sub_sub_self (by omega)]
  rw [hrew]
  calc ∑ m ∈ Finset.Icc 1 k₁, lam ^ (k₁ - m) / ((k₁ - m).factorial : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 k₁, r ^ m * (lam ^ k₁ / (k₁.factorial : ℝ)) :=
        Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Icc.mp hm).2
    _ = (∑ m ∈ Finset.Icc 1 k₁, r ^ m) * (lam ^ k₁ / (k₁.factorial : ℝ)) := by rw [Finset.sum_mul]
    _ ≤ (∑ m ∈ Finset.range (k₁ + 1), r ^ m) * (lam ^ k₁ / (k₁.factorial : ℝ)) := by
        gcongr
        intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    _ ≤ (1 / (1 - r)) * (lam ^ k₁ / (k₁.factorial : ℝ)) := by
        gcongr
        rw [geom_sum_eq hr_lt1.ne]
        have h1 : (r ^ (k₁ + 1) - 1) / (r - 1) = (1 - r ^ (k₁ + 1)) / (1 - r) := by
          field_simp [sub_ne_zero.mpr hr_lt1.ne, sub_ne_zero.mpr hr_lt1.ne']; ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nonneg (k₁ + 1)]) (by linarith)
    _ = (lam / (lam - (k₁ : ℝ))) * (lam ^ k₁ / (k₁.factorial : ℝ)) := by
        congr 1; dsimp only [r]; field_simp [hlam.ne', (sub_pos.mpr hk₁).ne']

/-! ### Main Theorem: Lemma 5.1 (Poisson Saddlepoint Approximation) -/

/-- Uniform window comparison between normalized Poisson terms and the Gaussian Riemann sum. -/
private lemma poisson_window_stirling_err {lam ε' δE : ℝ} {a b : ℕ} (hlam : 2 ≤ lam)
    (hδE_half : δE ≤ 1 / 2) (hδE_eps : δE ≤ ε' / 32)
    (hcond : ∀ k ∈ Finset.Icc a b, |(k : ℝ) - lam| ≤ lam / 2 ∧
      1 / (6 * lam) + |stdGrid lam k| / Real.sqrt lam +
        4 * |stdGrid lam k| ^ 3 / Real.sqrt lam ≤ δE) :
    |(∑ k ∈ Finset.Icc a b, Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))) -
        (1 / Real.sqrt (2 * Real.pi)) *
          ∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)| ≤
      (ε' / 16) * ((1 / Real.sqrt (2 * Real.pi)) *
        ∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) := by
  have hlam_pos : 0 < lam := by linarith
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  obtain ⟨hk_half, hk_err⟩ := hcond k hk
  obtain ⟨E, hE_le, hE_eq⟩ := poisson_term_gaussian_approx hlam hk_half
  have hE_δ : |E| ≤ δE := hE_le.trans hk_err
  have hexp_err : |Real.exp E - 1| ≤ ε' / 16 := by
    have h1 := Real.abs_exp_sub_one_le (x := E) (by linarith)
    linarith
  have hsq_split : Real.sqrt (2 * Real.pi * lam) = Real.sqrt (2 * Real.pi) * Real.sqrt lam :=
    Real.sqrt_mul (by positivity) lam
  have hterm_eq :
      Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) -
          1 / Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam * stdGauss (stdGrid lam k)) =
        (1 / Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam * stdGauss (stdGrid lam k))) *
          (Real.exp E - 1) := by
    rw [hE_eq, hsq_split]; ring
  have hpos : 0 < 1 / Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam * stdGauss (stdGrid lam k)) := by
    dsimp only [stdGauss]; positivity
  rw [hterm_eq, abs_mul, abs_of_pos hpos]
  calc 1 / Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam * stdGauss (stdGrid lam k)) *
          |Real.exp E - 1|
      ≤ 1 / Real.sqrt (2 * Real.pi) * (1 / Real.sqrt lam * stdGauss (stdGrid lam k)) *
          (ε' / 16) := by gcongr
    _ = ε' / 16 * (1 / Real.sqrt (2 * Real.pi) *
          (1 / Real.sqrt lam * stdGauss (stdGrid lam k))) := by ring

/-- Combine tail, Stirling-window, and Riemann-sum errors into the final `(7/8) ε'` bound. -/
private lemma saddlepoint_combine {S P R T ε' : ℝ} (hε'_pos : 0 < ε') (hε'_half : ε' ≤ 1 / 2)
    (hT_pos : 0 < T) (htail : |S - P| ≤ (ε' / 8) * T)
    (hwin : |P - R| ≤ (ε' / 16) * R) (hR : |R - T| ≤ (ε' / 4) * T) :
    |S - T| ≤ (7 / 8) * ε' * T := by
  have hR_le : R ≤ T + (ε' / 4) * T := by linarith only [(abs_le.mp hR).2]
  have h1 := abs_add_le (S - P) (P - T)
  have h2 := abs_add_le (P - R) (R - T)
  rw [show (S - P) + (P - T) = S - T by ring] at h1
  rw [show (P - R) + (R - T) = P - T by ring] at h2
  have hεT : 0 < ε' * T := mul_pos hε'_pos hT_pos
  have hwin_le : |P - R| ≤ (1 / 16) * (ε' * T) + (1 / 64) * (ε' * (ε' * T)) :=
    (hwin.trans (mul_le_mul_of_nonneg_left hR_le (by positivity))).trans_eq (by ring)
  have hε_sq : ε' * (ε' * T) ≤ (1 / 2) * (ε' * T) := mul_le_mul_of_nonneg_right hε'_half hεT.le
  rw [show (ε' / 8) * T = (1 / 8) * (ε' * T) by ring] at htail
  rw [show (ε' / 4) * T = (1 / 4) * (ε' * T) by ring] at hR
  rw [show (7 / 8) * ε' * T = (7 / 8) * (ε' * T) by ring]
  linarith only [h1, h2, htail, hwin_le, hε_sq, hR, hεT]

/-- Central regime (`-1 ≤ u`) of Lemma 5.1. -/
private lemma poisson_saddlepoint_central {lam zv ε' M δE : ℝ}
    (hlam16 : 16 ≤ lam) (hε'_pos : 0 < ε') (hε'_half : ε' ≤ 1 / 2)
    (hM2 : 2 ≤ M) (hδE_half : δE ≤ 1 / 2) (hδE_eps : δE ≤ ε' / 32)
    (hu : -1 ≤ zv / Real.sqrt lam) (hM_sqrt : 2 * M ≤ Real.sqrt lam)
    (hinv_lam_E : 1 / (6 * lam) ≤ δE / 3)
    (hM_err : (M + 4 * M ^ 3) / Real.sqrt lam ≤ δE / 3)
    (hM_cheb : 2 / M ^ 2 ≤ (ε' / 8) * ((∫ t in Set.Iic (-1 : ℝ), stdGauss t) /
      Real.sqrt (2 * Real.pi)))
    (hM_gauss : (2 / Real.sqrt (2 * Real.pi)) * (1 / M) ≤
      (ε' / 8) * ((∫ t in Set.Iic (-1 : ℝ), stdGauss t) / Real.sqrt (2 * Real.pi)))
    (hsq_bd : 1 / Real.sqrt (2 * Real.pi) * (5 / Real.sqrt lam) ≤
      (ε' / 8) * ((∫ t in Set.Iic (-1 : ℝ), stdGauss t) / Real.sqrt (2 * Real.pi))) :
    |(∑ k ∈ Finset.range (⌊lam + zv⌋₊ + 1), Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))) -
        (∫ t in Set.Iic (zv / Real.sqrt lam), stdGauss t) / Real.sqrt (2 * Real.pi)| ≤
      (7 / 8) * ε' *
        ((∫ t in Set.Iic (zv / Real.sqrt lam), stdGauss t) / Real.sqrt (2 * Real.pi)) := by
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq4 : 4 ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsq2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set u := zv / Real.sqrt lam
  set G := ∫ x in Set.Iic u, stdGauss x
  set c₁ := (∫ x in Set.Iic (-1 : ℝ), stdGauss x) / Real.sqrt (2 * Real.pi)
  set target := G / Real.sqrt (2 * Real.pi)
  have htarget_pos : 0 < target := div_pos (integral_gaussian_Iic_pos u) hsq2pi
  have ht_ge_c₁ : c₁ ≤ target := div_le_div_of_nonneg_right
    (setIntegral_mono_set integrable_stdGauss.integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall (Set.Iic_subset_Iic.mpr hu))) hsq2pi.le
  set k₀ := ⌊lam + zv⌋₊
  set a := ⌈lam - M * Real.sqrt lam⌉₊
  set b := min k₀ ⌊lam + M * Real.sqrt lam⌋₊
  have hMsq_half : M * Real.sqrt lam ≤ lam / 2 := by nlinarith [Real.sq_sqrt hlam_pos.le]
  have ha_ge : lam - M * Real.sqrt lam ≤ (a : ℝ) := Nat.le_ceil _
  have ha_lt : (a : ℝ) < lam - M * Real.sqrt lam + 1 := Nat.ceil_lt_add_one (by linarith)
  have hzv_eq : zv = u * Real.sqrt lam := by dsimp only [u]; field_simp [hsq_pos.ne']
  have hb_eq : b = ⌊lam + min u M * Real.sqrt lam⌋₊ := by
    dsimp only [b, k₀]
    by_cases huM : u ≤ M
    · rw [min_eq_left huM, ← hzv_eq]
      exact min_eq_left (Nat.floor_mono (by rw [hzv_eq]; nlinarith))
    · push Not at huM
      rw [min_eq_right huM.le]
      exact min_eq_right (Nat.floor_mono (by rw [hzv_eq]; nlinarith))
  have hmin_ge : -1 ≤ min u M := le_min hu (by linarith)
  have hlam_min_nonneg : 0 ≤ lam + min u M * Real.sqrt lam := by
    nlinarith [Real.sq_sqrt hlam_pos.le]
  have hb_le : (b : ℝ) ≤ lam + min u M * Real.sqrt lam := hb_eq ▸ Nat.floor_le hlam_min_nonneg
  have hb_gt : lam + min u M * Real.sqrt lam - 1 < (b : ℝ) := by
    rw [hb_eq]; linarith [Nat.lt_floor_add_one (lam + min u M * Real.sqrt lam)]
  have hab : a ≤ b := by
    have hreal : (a : ℝ) < (b : ℝ) + 1 := by nlinarith
    have hnat : a < b + 1 := by exact_mod_cast hreal
    omega
  set S_norm := ∑ k ∈ Finset.range (k₀ + 1), Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))
  set P_win := ∑ k ∈ Finset.Icc a b, Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))
  set R_win := (1 / Real.sqrt (2 * Real.pi)) *
    ∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)
  -- Chebyshev tail outside `[a, b]`
  have htail : |S_norm - P_win| ≤ (ε' / 8) * target := by
    have hb_le_k₀ : b ≤ k₀ := min_le_left _ _
    have hsub : Finset.Icc a b ⊆ Finset.range (k₀ + 1) := fun k hk ↦ by
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    have hdiff : S_norm - P_win = ∑ k ∈ Finset.range (k₀ + 1) \ Finset.Icc a b,
        Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) :=
      (eq_sub_of_add_eq (Finset.sum_sdiff hsub)).symm
    rw [abs_of_nonneg (hdiff ▸ Finset.sum_nonneg fun _ _ ↦ by positivity), hdiff]
    have hcheb : ∑ k ∈ Finset.range (k₀ + 1) \ Finset.Icc a b,
        Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) ≤ 1 / M ^ 2 := by
      refine poisson_chebyshev_subset_le hlam_pos (by linarith only [hM2]) fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hk
      by_cases hka : k < a
      · have hlt : (k : ℝ) < lam - M * Real.sqrt lam := by
          by_contra hge; push Not at hge; exact absurd (Nat.ceil_le.mpr hge) (by omega)
        rw [abs_of_neg (by nlinarith only [hlt, hM2, hsq_pos])]; linarith only [hlt]
      · push Not at hka
        have hkb : b < k := by omega
        have hb_fl : b = ⌊lam + M * Real.sqrt lam⌋₊ := by
          rcases min_cases k₀ ⌊lam + M * Real.sqrt lam⌋₊ with ⟨h1, _⟩ | ⟨h2, _⟩
          · omega
          · exact h2
        have hgt : lam + M * Real.sqrt lam < (k : ℝ) := by
          have h1 : lam + M * Real.sqrt lam < ((b + 1 : ℕ) : ℝ) := by
            rw [hb_fl]; push_cast; exact Nat.lt_floor_add_one _
          have h2 : ((b + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ k)
          linarith only [h1, h2]
        rw [abs_of_pos (by nlinarith only [hgt, hM2, hsq_pos])]; linarith only [hgt]
    calc ∑ k ∈ Finset.range (k₀ + 1) \ Finset.Icc a b,
            Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))
        ≤ 1 / M ^ 2 := hcheb
      _ ≤ 2 / M ^ 2 := by gcongr; norm_num
      _ ≤ (ε' / 8) * c₁ := hM_cheb
      _ ≤ (ε' / 8) * target := by gcongr
  -- Stirling approximation inside `[a, b]`
  have hwin_err : |P_win - R_win| ≤ (ε' / 16) * R_win := by
    have hδE_nn : 0 ≤ δE := by
      linarith only [hinv_lam_E, div_pos one_pos (by linarith only [hlam_pos] : (0 : ℝ) < 6 * lam)]
    refine poisson_window_stirling_err (by linarith only [hlam16]) hδE_half hδE_eps fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_lo : lam - M * Real.sqrt lam ≤ (k : ℝ) := ha_ge.trans (by exact_mod_cast hk.1)
    have hk_hi : (k : ℝ) ≤ lam + M * Real.sqrt lam :=
      (by exact_mod_cast hk.2 : (k : ℝ) ≤ (b : ℝ)).trans
        (hb_le.trans (by nlinarith only [min_le_right u M, hsq_pos]))
    have hk_abs : |(k : ℝ) - lam| ≤ M * Real.sqrt lam :=
      abs_le.mpr ⟨by linarith only [hk_lo], by linarith only [hk_hi]⟩
    have htk_abs : |stdGrid lam k| ≤ M := by
      dsimp only [stdGrid]; rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]; exact hk_abs
    refine ⟨hk_abs.trans hMsq_half, ?_⟩
    have hcu : |stdGrid lam k| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) htk_abs 3
    have hsum_t : |stdGrid lam k| / Real.sqrt lam + 4 * |stdGrid lam k| ^ 3 / Real.sqrt lam ≤
        (M + 4 * M ^ 3) / Real.sqrt lam := by rw [← add_div]; gcongr
    linarith only [hinv_lam_E, hsum_t, hM_err, hδE_nn]
  -- Riemann sum vs Gaussian integral
  have hR_err : |R_win - target| ≤ (ε' / 4) * target := by
    have hta_ge : -M ≤ stdGrid lam a := by
      dsimp only [stdGrid]; rw [le_div_iff₀ hsq_pos]; linarith only [ha_ge]
    have hta_le : stdGrid lam a ≤ -M + 1 / Real.sqrt lam := by
      dsimp only [stdGrid]; rw [div_le_iff₀ hsq_pos]
      have hmul : (-M + 1 / Real.sqrt lam) * Real.sqrt lam = -M * Real.sqrt lam + 1 := by
        field_simp [hsq_pos.ne']
      linarith only [ha_lt, hmul]
    have htb_le : stdGrid lam b ≤ min u M := by
      dsimp only [stdGrid]; rw [div_le_iff₀ hsq_pos]; linarith only [hb_le]
    have htb_ge : min u M - 1 / Real.sqrt lam ≤ stdGrid lam b := by
      dsimp only [stdGrid]; rw [le_div_iff₀ hsq_pos]
      have hmul : (min u M - 1 / Real.sqrt lam) * Real.sqrt lam = min u M * Real.sqrt lam - 1 := by
        field_simp [hsq_pos.ne']
      linarith only [hb_gt, hmul]
    have hriem := abs_riemann_gaussian_sub_le hlam_pos hab
    have hle1 : ∀ {x y : ℝ}, x ≤ y → ∫ s in x..y, stdGauss s ≤ y - x := fun {x y} hxy ↦ by
      simpa using intervalIntegral.integral_mono_on hxy integrable_stdGauss.intervalIntegrable
        intervalIntegrable_const (fun s _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s]))
    have hend_diff : |(∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) -
        (∫ x in (-M)..min u M, stdGauss x)| ≤ 2 / Real.sqrt lam := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (a := -M) (b := stdGrid lam a)
        (c := stdGrid lam b) integrable_stdGauss.intervalIntegrable
        integrable_stdGauss.intervalIntegrable
      have h2 := intervalIntegral.integral_add_adjacent_intervals (a := -M) (b := stdGrid lam b)
        (c := min u M) integrable_stdGauss.intervalIntegrable integrable_stdGauss.intervalIntegrable
      have hdiff_eq : (∫ x in (-M)..min u M, stdGauss x) -
          (∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) =
          (∫ x in (-M)..stdGrid lam a, stdGauss x) +
            (∫ x in stdGrid lam b..min u M, stdGauss x) := by linarith only [h1, h2]
      have hnn1 : 0 ≤ ∫ x in (-M)..stdGrid lam a, stdGauss x :=
        intervalIntegral.integral_nonneg hta_ge fun _ _ ↦ (Real.exp_pos _).le
      have hnn2 : 0 ≤ ∫ x in stdGrid lam b..min u M, stdGauss x :=
        intervalIntegral.integral_nonneg htb_le fun _ _ ↦ (Real.exp_pos _).le
      rw [abs_sub_comm, hdiff_eq, abs_of_nonneg (by linarith only [hnn1, hnn2])]
      have h2sq : (2 : ℝ) / Real.sqrt lam = 1 / Real.sqrt lam + 1 / Real.sqrt lam := by ring
      linarith only [hle1 hta_ge, hle1 htb_le, hta_le, htb_ge, h2sq]
    have htail_G : |G - ∫ x in (-M)..min u M, stdGauss x| ≤ 2 / M := by
      have h2M : (2 : ℝ) / M = 1 / M + 1 / M := by ring
      have hIoc_eq := intervalIntegral.integral_of_le (μ := volume) (f := stdGauss)
        (show -M ≤ min u M by linarith only [hM2, hmin_ge])
      have hG_split1 : G = (∫ x in Set.Iic (-M), stdGauss x) +
          (∫ x in Set.Ioc (-M) u, stdGauss x) := by
        dsimp only [G]
        rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          integrable_stdGauss.integrableOn integrable_stdGauss.integrableOn,
          Set.Iic_union_Ioc_eq_Iic (by linarith only [hM2, hu])]
      have hleft_le : ∫ x in Set.Iic (-M), stdGauss x ≤ 1 / M := by
        rw [integral_stdGauss_Iic_eq_Ioi, neg_neg]
        calc ∫ x in Set.Ioi M, stdGauss x ≤ (1 / M) * stdGauss M :=
              integral_stdGauss_Ioi_le (by linarith only [hM2])
          _ ≤ (1 / M) * 1 := by
              gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg M])
          _ = 1 / M := mul_one _
      have hleft_nn : 0 ≤ ∫ x in Set.Iic (-M), stdGauss x :=
        setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le
      rw [hIoc_eq, hG_split1]
      by_cases huM : u ≤ M
      · rw [min_eq_left huM, add_sub_cancel_right, abs_of_nonneg hleft_nn]
        linarith only [hleft_le, h2M, div_pos one_pos (by linarith only [hM2] : (0 : ℝ) < M)]
      · push Not at huM
        rw [min_eq_right huM.le]
        have hG_split2 : ∫ x in Set.Ioc (-M) u, stdGauss x =
            (∫ x in Set.Ioc (-M) M, stdGauss x) + (∫ x in Set.Ioc M u, stdGauss x) := by
          rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            integrable_stdGauss.integrableOn integrable_stdGauss.integrableOn,
            Set.Ioc_union_Ioc_eq_Ioc (by linarith only [hM2]) huM.le]
        rw [hG_split2]
        have hright_nn : 0 ≤ ∫ x in Set.Ioc M u, stdGauss x :=
          setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le
        have hright_le : ∫ x in Set.Ioc M u, stdGauss x ≤ 1 / M := by
          calc ∫ x in Set.Ioc M u, stdGauss x
              ≤ ∫ x in Set.Ioi M, stdGauss x :=
                setIntegral_mono_set integrable_stdGauss.integrableOn
                  (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
                  (Eventually.of_forall Set.Ioc_subset_Ioi_self)
            _ ≤ (1 / M) * stdGauss M := integral_stdGauss_Ioi_le (by linarith only [hM2])
            _ ≤ (1 / M) * 1 := by
                gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg M])
            _ = 1 / M := mul_one _
        have hcancel : (∫ x in Set.Iic (-M), stdGauss x) +
            ((∫ x in Set.Ioc (-M) M, stdGauss x) + (∫ x in Set.Ioc M u, stdGauss x)) -
            (∫ x in Set.Ioc (-M) M, stdGauss x) =
            (∫ x in Set.Iic (-M), stdGauss x) + (∫ x in Set.Ioc M u, stdGauss x) := by ring
        rw [hcancel, abs_of_nonneg (by linarith only [hleft_nn, hright_nn])]
        linarith only [hleft_le, hright_le, h2M]
    have htot_int : |(∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) - G| ≤
        5 / Real.sqrt lam + 2 / M := by
      have h1 := abs_sub
        (((∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) -
            ∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) +
          ((∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) - ∫ x in (-M)..min u M, stdGauss x))
        (G - ∫ x in (-M)..min u M, stdGauss x)
      have h2 := abs_add_le
        ((∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) -
          ∫ x in stdGrid lam a..stdGrid lam b, stdGauss x)
        ((∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) - ∫ x in (-M)..min u M, stdGauss x)
      have hrew : ((∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) -
          ∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) +
          ((∫ x in stdGrid lam a..stdGrid lam b, stdGauss x) - ∫ x in (-M)..min u M, stdGauss x) -
          (G - ∫ x in (-M)..min u M, stdGauss x) =
          (∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) - G := by ring
      rw [hrew] at h1
      have h5sq : (5 : ℝ) / Real.sqrt lam = 3 / Real.sqrt lam + 2 / Real.sqrt lam := by ring
      linarith only [h1, h2, hriem, hend_diff, htail_G, h5sq]
    have hR_eq : R_win - target = (1 / Real.sqrt (2 * Real.pi)) *
        ((∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) - G) := by
      dsimp only [R_win, target]; ring
    rw [hR_eq, abs_mul, abs_of_pos (by positivity)]
    have hM_bd : 1 / Real.sqrt (2 * Real.pi) * (2 / M) ≤ (ε' / 8) * c₁ := by
      rwa [show 1 / Real.sqrt (2 * Real.pi) * (2 / M) =
        (2 / Real.sqrt (2 * Real.pi)) * (1 / M) by ring]
    calc 1 / Real.sqrt (2 * Real.pi) *
            |(∑ k ∈ Finset.Icc a b, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) - G|
        ≤ 1 / Real.sqrt (2 * Real.pi) * (5 / Real.sqrt lam + 2 / M) := by gcongr
      _ = 1 / Real.sqrt (2 * Real.pi) * (5 / Real.sqrt lam) +
            1 / Real.sqrt (2 * Real.pi) * (2 / M) := by ring
      _ ≤ (ε' / 8) * c₁ + (ε' / 8) * c₁ := add_le_add hsq_bd hM_bd
      _ = (ε' / 4) * c₁ := by ring
      _ ≤ (ε' / 4) * target := by gcongr
  exact saddlepoint_combine hε'_pos hε'_half htarget_pos htail hwin_err hR_err

/-- Left-tail regime (`u < -1`) of Lemma 5.1. -/
private lemma poisson_saddlepoint_left_tail {lam zv ε' C δE η₀ : ℝ}
    (hlam16 : 16 ≤ lam) (hε'_pos : 0 < ε') (hε'_half : ε' ≤ 1 / 2)
    (hC1 : 1 ≤ C) (hC_exp : 2 * Real.exp (3 / 2 - C) ≤ ε' / 8)
    (hδE_half : δE ≤ 1 / 2) (hδE_eps : δE ≤ ε' / 32)
    (hη₀_1 : η₀ ≤ 1 / 4) (hη₀_lin : η₀ ≤ δE / 6) (hη₀_cube : 16 * η₀ ^ 3 ≤ δE / 6)
    (hη₀_tail : Real.exp (3 / 2) * η₀ ≤ ε' / 16)
    (hu : zv / Real.sqrt lam < -1) (hC_sqrt : 4 * (C + 2) ≤ Real.sqrt lam)
    (hinv_lam_E : 1 / (6 * lam) ≤ δE / 3)
    (hC_err : (C + 2 + 16 * (C + 2) ^ 3) / Real.sqrt lam ≤ δE / 6)
    (hz_bd : |zv| ≤ η₀ * lam ^ ((2 : ℝ) / 3)) :
    |(∑ k ∈ Finset.range (⌊lam + zv⌋₊ + 1), Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))) -
        (∫ t in Set.Iic (zv / Real.sqrt lam), stdGauss t) / Real.sqrt (2 * Real.pi)| ≤
      (7 / 8) * ε' *
        ((∫ t in Set.Iic (zv / Real.sqrt lam), stdGauss t) / Real.sqrt (2 * Real.pi)) := by
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq4 : 4 ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsq2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set u := zv / Real.sqrt lam
  set G := ∫ x in Set.Iic u, stdGauss x
  set target := G / Real.sqrt (2 * Real.pi)
  have htarget_pos : 0 < target := div_pos (integral_gaussian_Iic_pos u) hsq2pi
  have hu_neg : u < 0 := by linarith
  have hmu_ge1 : 1 < -u := by linarith
  have hmu_pos : 0 < -u := by linarith
  have hzv_eq : zv = u * Real.sqrt lam := by dsimp only [u]; field_simp [hsq_pos.ne']
  have hzv_neg : zv < 0 := by nlinarith
  have hlam_23_le : lam ^ ((2 : ℝ) / 3) ≤ lam := by
    calc lam ^ ((2 : ℝ) / 3) ≤ lam ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = lam := Real.rpow_one lam
  have hz_quarter : |zv| ≤ lam / 4 := by
    have hη_nonneg : 0 ≤ η₀ := by
      have : 0 ≤ η₀ * lam ^ ((2 : ℝ) / 3) := (abs_nonneg zv).trans hz_bd
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hlam_pos _)
    calc |zv| ≤ η₀ * lam ^ ((2 : ℝ) / 3) := hz_bd
      _ ≤ (1 / 4) * lam := by gcongr
      _ = lam / 4 := by ring
  set k₀ := ⌊lam + zv⌋₊
  have hk₀_le : (k₀ : ℝ) ≤ lam + zv := Nat.floor_le (by linarith [(abs_le.mp hz_quarter).1])
  have hk₀_gt : lam + zv - 1 < (k₀ : ℝ) := by linarith [Nat.lt_floor_add_one (lam + zv)]
  have hk₀_lt_lam : (k₀ : ℝ) < lam := by linarith
  set W := ⌈C * Real.sqrt lam / (-u)⌉₊
  have hW_ge : C * Real.sqrt lam / (-u) ≤ (W : ℝ) := Nat.le_ceil _
  have hW_lt : (W : ℝ) < C * Real.sqrt lam / (-u) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hW_le_q : (W : ℝ) ≤ lam / 4 - 2 := by
    have h1 : C * Real.sqrt lam / (-u) ≤ C * Real.sqrt lam :=
      div_le_self (by positivity) hmu_ge1.le
    have h2 : (C + 2) * Real.sqrt lam ≤ lam / 4 := by nlinarith [Real.sq_sqrt hlam_pos.le]
    nlinarith
  have hW_le_k₀ : W ≤ k₀ := by
    have : (W : ℝ) ≤ (k₀ : ℝ) := by linarith [(abs_le.mp hz_quarter).1]
    exact_mod_cast this
  set k₁ := k₀ - W
  have hk₁_le_k₀ : k₁ ≤ k₀ := Nat.sub_le k₀ W
  have hk₁_cast : (k₁ : ℝ) = (k₀ : ℝ) - (W : ℝ) := Nat.cast_sub hW_le_k₀
  have hk₁_ge_half : lam / 2 ≤ (k₁ : ℝ) := by linarith [(abs_le.mp hz_quarter).1]
  have hk₁_lt_lam : (k₁ : ℝ) < lam := by linarith
  -- Estimates on `u`, `stdGauss u`, and `|stdGrid lam k|`
  have hG_pos : 0 < G := integral_gaussian_Iic_pos u
  have hfu_nn : 0 ≤ stdGauss u := stdGauss_nonneg u
  have hu_div : (-u) / Real.sqrt lam ≤ η₀ := by
    have h1 : (-u) / Real.sqrt lam = |zv| / lam := by
      dsimp only [u]
      rw [abs_of_neg hzv_neg, neg_div, div_div, Real.mul_self_sqrt hlam_pos.le, neg_div]
    rw [h1, div_le_iff₀ hlam_pos]
    exact hz_bd.trans (mul_le_mul_of_nonneg_left hlam_23_le
      (nonneg_of_mul_nonneg_left ((abs_nonneg zv).trans hz_bd) (Real.rpow_pos_of_pos hlam_pos _)))
  have hstep_fu : (1 / Real.sqrt lam) * stdGauss u ≤ (ε' / 16) * G := by
    have hlo := integral_stdGauss_Ioi_ge (x := -u) hmu_ge1.le
    rw [← integral_stdGauss_Iic_eq_Ioi] at hlo
    have hfu_eq : stdGauss (-u) = stdGauss u := by dsimp only [stdGauss]; rw [neg_sq]
    rw [hfu_eq] at hlo
    have h1 : Real.exp (-(3 / 2 : ℝ)) * stdGauss u ≤ (-u) * G := by
      have hmul := mul_le_mul_of_nonneg_left hlo hmu_pos.le
      have hsimp : (-u) * (1 / (-u) * Real.exp (-(3 / 2 : ℝ)) * stdGauss u) =
          Real.exp (-(3 / 2 : ℝ)) * stdGauss u := by field_simp [hmu_pos.ne', hu_neg.ne]
      linarith only [hmul, hsimp]
    have hcan : Real.exp (3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hfu_le : stdGauss u ≤ (-u) * Real.exp (3 / 2) * G := by
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (3 / 2 : ℝ)).le
      rw [← mul_assoc, hcan, one_mul] at h2; linarith only [h2]
    calc (1 / Real.sqrt lam) * stdGauss u
        ≤ (1 / Real.sqrt lam) * ((-u) * Real.exp (3 / 2) * G) := by gcongr
      _ = (Real.exp (3 / 2) * ((-u) / Real.sqrt lam)) * G := by ring
      _ ≤ (Real.exp (3 / 2) * η₀) * G := by gcongr
      _ ≤ (ε' / 16) * G := by gcongr
  have hu_cube_div : (-u) ^ 3 / Real.sqrt lam ≤ η₀ ^ 3 := by
    have h1 : (-u) ^ 3 / Real.sqrt lam = |zv| ^ 3 / lam ^ 2 := by
      dsimp only [u]; rw [abs_of_neg hzv_neg, ← neg_div, div_pow, div_div]
      have hsq : Real.sqrt lam ^ 3 * Real.sqrt lam = lam ^ 2 := by
        rw [← pow_succ, show (3 + 1 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hlam_pos.le]
      rw [hsq]
    rw [h1, div_le_iff₀ (pow_pos hlam_pos 2)]
    have hcube := pow_le_pow_left₀ (abs_nonneg _) hz_bd 3
    have hrpow : (lam ^ ((2 : ℝ) / 3)) ^ 3 = lam ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; norm_num
    rwa [mul_pow, hrpow] at hcube
  have hδE_nn : 0 ≤ δE := by
    linarith only [hinv_lam_E, div_pos one_pos (by linarith only [hlam_pos] : (0 : ℝ) < 6 * lam)]
  have hcond_k : ∀ k ∈ Finset.Icc k₁ k₀, |(k : ℝ) - lam| ≤ lam / 2 ∧
      1 / (6 * lam) + |stdGrid lam k| / Real.sqrt lam +
        4 * |stdGrid lam k| ^ 3 / Real.sqrt lam ≤ δE := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_ge : lam / 2 ≤ (k : ℝ) := hk₁_ge_half.trans (by exact_mod_cast hk.1)
    have hk_le : (k : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk.2
    refine ⟨abs_le.mpr ⟨by linarith only [hk_ge], by linarith only [hk_le, hk₀_lt_lam, hlam_pos]⟩,
      ?_⟩
    have htk_le : |stdGrid lam k| ≤ (-u) + (C + 2) := by
      dsimp only [stdGrid]
      rw [abs_div, abs_of_pos hsq_pos, abs_of_neg (by linarith only [hk_le, hk₀_lt_lam]),
        div_le_iff₀ hsq_pos]
      have h1 : lam - (k : ℝ) ≤ lam - (k₁ : ℝ) := by
        linarith only [(by exact_mod_cast hk.1 : (k₁ : ℝ) ≤ (k : ℝ))]
      have h5 : (W : ℝ) ≤ C * Real.sqrt lam + 1 := by
        linarith only [hW_lt, div_le_self (by positivity : 0 ≤ C * Real.sqrt lam) hmu_ge1.le]
      nlinarith only [h1, hk₁_cast, hk₀_gt, hzv_eq, h5, hsq4]
    have hcube_t : 4 * |stdGrid lam k| ^ 3 ≤ 16 * (-u) ^ 3 + 16 * (C + 2) ^ 3 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) htk_le 3
      have h2 : ((-u) + (C + 2)) ^ 3 ≤ 4 * ((-u) ^ 3 + (C + 2) ^ 3) := by
        nlinarith only [sq_nonneg ((-u) - (C + 2)), hmu_pos, hC1]
      linarith only [h1, h2]
    have h1 : |stdGrid lam k| / Real.sqrt lam + 4 * |stdGrid lam k| ^ 3 / Real.sqrt lam ≤
        (-u) / Real.sqrt lam + 16 * ((-u) ^ 3 / Real.sqrt lam) +
          (C + 2 + 16 * (C + 2) ^ 3) / Real.sqrt lam := by
      calc |stdGrid lam k| / Real.sqrt lam + 4 * |stdGrid lam k| ^ 3 / Real.sqrt lam
          = (|stdGrid lam k| + 4 * |stdGrid lam k| ^ 3) / Real.sqrt lam := by ring
        _ ≤ ((-u) + 16 * (-u) ^ 3 + (C + 2 + 16 * (C + 2) ^ 3)) / Real.sqrt lam :=
            div_le_div_of_nonneg_right (by linarith only [htk_le, hcube_t]) hsq_pos.le
        _ = (-u) / Real.sqrt lam + 16 * ((-u) ^ 3 / Real.sqrt lam) +
              (C + 2 + 16 * (C + 2) ^ 3) / Real.sqrt lam := by ring
    linarith only [hinv_lam_E, h1, hu_div, hη₀_lin, hu_cube_div, hη₀_cube, hC_err, hδE_nn]
  set S_norm := ∑ k ∈ Finset.range (k₀ + 1), Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))
  set P_win := ∑ k ∈ Finset.Icc k₁ k₀, Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))
  set R_win := (1 / Real.sqrt (2 * Real.pi)) *
    ∑ k ∈ Finset.Icc k₁ k₀, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)
  have hwin_err : |P_win - R_win| ≤ (ε' / 16) * R_win :=
    poisson_window_stirling_err (by linarith only [hlam16]) hδE_half hδE_eps hcond_k
  have htk₁_le : stdGrid lam k₁ ≤ u - C / |u| := by
    rw [abs_of_neg hu_neg]; dsimp only [stdGrid]; rw [div_le_iff₀ hsq_pos]
    have hW_mul : C / (-u) * Real.sqrt lam = C * Real.sqrt lam / (-u) := by ring
    nlinarith only [hk₁_cast, hk₀_le, hzv_eq, hW_ge, hW_mul, hsq_pos]
  -- Geometric lower tail `k < k₁`
  have htail : |S_norm - P_win| ≤ (ε' / 8) * target := by
    have hsplit : S_norm - P_win =
        ∑ k ∈ Finset.range k₁, Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) := by
      have hEq : Finset.range (k₀ + 1) = Finset.range k₁ ∪ Finset.Icc k₁ k₀ := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range k₁) (Finset.Icc k₁ k₀) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
      dsimp only [S_norm, P_win]; rw [hEq, Finset.sum_union hdisj]; ring
    rw [abs_of_nonneg (hsplit ▸ Finset.sum_nonneg fun _ _ ↦ by positivity), hsplit,
      ← Finset.mul_sum]
    have hgeo := poisson_geometric_lower_tail hlam_pos hk₁_lt_lam
    have hratio_le : lam / (lam - (k₁ : ℝ)) ≤ Real.sqrt lam / (-u) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hk₁_lt_lam) hmu_pos]
      have hden : (-u) * Real.sqrt lam ≤ lam - (k₁ : ℝ) := by
        linarith only [hk₁_cast, hk₀_le, hzv_eq, hW_ge,
          show (0 : ℝ) ≤ C * Real.sqrt lam / (-u) by positivity]
      nlinarith only [hden, Real.sq_sqrt hlam_pos.le, hmu_pos, hsq_pos]
    obtain ⟨hk₁_half, hk₁_err⟩ := hcond_k k₁ (Finset.left_mem_Icc.mpr hk₁_le_k₀)
    obtain ⟨E₁, hE₁_le, hE₁_eq⟩ := poisson_term_gaussian_approx (by linarith only [hlam16]) hk₁_half
    have hE₁_exp : Real.exp E₁ ≤ 2 := by
      have h1 : E₁ ≤ 1 / 2 := (abs_le.mp (hE₁_le.trans (hk₁_err.trans hδE_half))).2
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
      exact (Real.exp_le_exp.mpr h1).trans (by nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)])
    have hftk₁_le : stdGauss (stdGrid lam k₁) ≤ stdGauss u * Real.exp (-C) := by
      dsimp only [stdGauss]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hneg : -(stdGrid lam k₁) ≥ (-u) + C / (-u) := by
        rw [abs_of_neg hu_neg] at htk₁_le; linarith only [htk₁_le]
      have hpos_rhs : 0 ≤ (-u) + C / (-u) := by positivity
      have hsq : (stdGrid lam k₁) ^ 2 ≥ ((-u) + C / (-u)) ^ 2 := by nlinarith only [hneg, hpos_rhs]
      have hexp : ((-u) + C / (-u)) ^ 2 = u ^ 2 + 2 * C + (C / (-u)) ^ 2 := by
        field_simp [hmu_pos.ne', hu_neg.ne]; ring
      nlinarith only [hsq, hexp, sq_nonneg (C / (-u))]
    have hterm_k₁ : Real.exp (-lam) * (lam ^ k₁ / (k₁.factorial : ℝ)) ≤
        (2 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam)) * (stdGauss u * Real.exp (-C)) := by
      rw [hE₁_eq, Real.sqrt_mul (by positivity)]
      have h0 : 0 ≤ 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam) * (stdGauss u * Real.exp (-C)) :=
        mul_nonneg (by positivity) (mul_nonneg hfu_nn (Real.exp_pos _).le)
      calc 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam) * stdGauss (stdGrid lam k₁) * Real.exp E₁
          ≤ 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam) * (stdGauss u * Real.exp (-C)) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hftk₁_le (by positivity)) hE₁_exp
              (Real.exp_pos _).le h0
        _ = 2 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam) * (stdGauss u * Real.exp (-C)) := by ring
    have hlo := integral_stdGauss_Ioi_ge (x := -u) hmu_ge1.le
    rw [← integral_stdGauss_Iic_eq_Ioi] at hlo
    have hfu_eq : stdGauss (-u) = stdGauss u := by dsimp only [stdGauss]; rw [neg_sq]
    rw [hfu_eq] at hlo
    have hlo_nn : 0 ≤ 1 / (-u) * Real.exp (-(3 / 2 : ℝ)) * stdGauss u :=
      mul_nonneg (by positivity) hfu_nn
    calc Real.exp (-lam) * ∑ k ∈ Finset.range k₁, lam ^ k / (k.factorial : ℝ)
        ≤ Real.exp (-lam) * ((lam / (lam - (k₁ : ℝ))) * (lam ^ k₁ / (k₁.factorial : ℝ))) := by
            gcongr
      _ = (lam / (lam - (k₁ : ℝ))) * (Real.exp (-lam) * (lam ^ k₁ / (k₁.factorial : ℝ))) := by ring
      _ ≤ (Real.sqrt lam / (-u)) *
            ((2 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam)) * (stdGauss u * Real.exp (-C))) := by
            gcongr
      _ = (2 * Real.exp (3 / 2 - C)) * (1 / Real.sqrt (2 * Real.pi)) *
            ((1 / (-u)) * Real.exp (-(3 / 2 : ℝ)) * stdGauss u) := by
            have hcan : Real.exp (3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            rw [show (3 : ℝ) / 2 - C = 3 / 2 + -C by ring, Real.exp_add]
            field_simp [hsq_pos.ne', hsq2pi.ne', hmu_pos.ne', hu_neg.ne]
            linear_combination -stdGauss u * hcan.symm
      _ ≤ (ε' / 8) * (1 / Real.sqrt (2 * Real.pi)) * G := by gcongr
      _ = (ε' / 8) * target := by dsimp only [target]; ring
  -- Riemann sum vs Gaussian integral
  have hR_err : |R_win - target| ≤ (ε' / 4) * target := by
    have ⟨hriem_lo, hriem_hi⟩ := riemann_gaussian_nonpos hlam_pos hk₁_le_k₀ hk₀_lt_lam.le
    have htk₀_le : stdGrid lam k₀ ≤ u := by
      dsimp only [stdGrid]; rw [div_le_iff₀ hsq_pos]; linarith only [hk₀_le, hzv_eq]
    have htk₀_ge : u - 1 / Real.sqrt lam ≤ stdGrid lam k₀ := by
      dsimp only [stdGrid]; rw [le_div_iff₀ hsq_pos]
      have hmul : (u - 1 / Real.sqrt lam) * Real.sqrt lam = u * Real.sqrt lam - 1 := by
        field_simp [hsq_pos.ne']
      linarith only [hk₀_gt, hzv_eq, hmul]
    have htk₁_le_tk₀ : stdGrid lam k₁ ≤ stdGrid lam k₀ := by dsimp only [stdGrid]; gcongr
    have hG_decomp : G = (∫ x in Set.Iic (stdGrid lam k₁), stdGauss x) +
        (∫ x in stdGrid lam k₁..stdGrid lam k₀, stdGauss x) +
        (∫ x in stdGrid lam k₀..u, stdGauss x) := by
      rw [intervalIntegral.integral_of_le htk₁_le_tk₀, intervalIntegral.integral_of_le htk₀_le]
      have h1 : (∫ x in Set.Iic (stdGrid lam k₁), stdGauss x) +
          (∫ x in Set.Ioc (stdGrid lam k₁) (stdGrid lam k₀), stdGauss x) =
          ∫ x in Set.Iic (stdGrid lam k₀), stdGauss x := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          integrable_stdGauss.integrableOn integrable_stdGauss.integrableOn,
          Set.Iic_union_Ioc_eq_Iic htk₁_le_tk₀]
      have h2 : (∫ x in Set.Iic (stdGrid lam k₀), stdGauss x) +
          (∫ x in Set.Ioc (stdGrid lam k₀) u, stdGauss x) = ∫ x in Set.Iic u, stdGauss x := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          integrable_stdGauss.integrableOn integrable_stdGauss.integrableOn,
          Set.Iic_union_Ioc_eq_Iic htk₀_le]
      dsimp only [G]; linarith only [h1, h2]
    have htail1 : ∫ x in Set.Iic (stdGrid lam k₁), stdGauss x ≤ (ε' / 16) * G := by
      have hsub := setIntegral_mono_set integrable_stdGauss.integrableOn
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall (Set.Iic_subset_Iic.mpr htk₁_le))
      have hsh := integral_stdGauss_Iic_shift_le (u := u) (C := C) hu.le (by linarith only [hC1])
      exact hsub.trans
        (hsh.trans (mul_le_mul_of_nonneg_right (by linarith only [hC_exp]) hG_pos.le))
    have htail1_nn : 0 ≤ ∫ x in Set.Iic (stdGrid lam k₁), stdGauss x :=
      setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le
    have htail2 : ∫ x in stdGrid lam k₀..u, stdGauss x ≤ (ε' / 16) * G := by
      have h1 := intervalIntegral.integral_mono_on htk₀_le
        integrable_stdGauss.intervalIntegrable (intervalIntegrable_const (c := stdGauss u))
        (fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith only [hx.2, hu_neg]))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h2 : (u - stdGrid lam k₀) * stdGauss u ≤ (1 / Real.sqrt lam) * stdGauss u :=
        mul_le_mul_of_nonneg_right (by linarith only [htk₀_ge]) hfu_nn
      exact h1.trans (h2.trans hstep_fu)
    have htail2_nn : 0 ≤ ∫ x in stdGrid lam k₀..u, stdGauss x :=
      intervalIntegral.integral_nonneg htk₀_le fun _ _ ↦ (Real.exp_pos _).le
    have hpt : (1 / Real.sqrt lam) * stdGauss (stdGrid lam k₀) ≤ (ε' / 16) * G := by
      have hft : stdGauss (stdGrid lam k₀) ≤ stdGauss u :=
        Real.exp_le_exp.mpr (by nlinarith only [htk₀_le, hu_neg])
      exact (mul_le_mul_of_nonneg_left hft (by positivity)).trans hstep_fu
    have hsum_diff : |(∑ k ∈ Finset.Icc k₁ k₀, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) -
        G| ≤ (ε' / 4) * G := by
      rw [abs_le]
      have h16 : (3 / 16 : ℝ) * (ε' * G) ≤ (1 / 4) * (ε' * G) := by
        nlinarith only [mul_pos hε'_pos hG_pos]
      have hε16 : (ε' / 16) * G = (1 / 16) * (ε' * G) := by ring
      have hε4 : (ε' / 4) * G = (1 / 4) * (ε' * G) := by ring
      constructor <;>
        linarith only [hriem_lo, hriem_hi, hG_decomp, htail1, htail1_nn, htail2, htail2_nn, hpt,
          h16, hε16, hε4]
    have hR_eq : R_win - target = (1 / Real.sqrt (2 * Real.pi)) *
        ((∑ k ∈ Finset.Icc k₁ k₀, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) - G) := by
      dsimp only [R_win, target]; ring
    rw [hR_eq, abs_mul, abs_of_pos (by positivity)]
    calc 1 / Real.sqrt (2 * Real.pi) *
            |(∑ k ∈ Finset.Icc k₁ k₀, (1 / Real.sqrt lam) * stdGauss (stdGrid lam k)) - G|
        ≤ 1 / Real.sqrt (2 * Real.pi) * ((ε' / 4) * G) := by gcongr
      _ = (ε' / 4) * target := by dsimp only [target]; ring
  exact saddlepoint_combine hε'_pos hε'_half htarget_pos htail hwin_err hR_err

/-- **Lemma 5.1**: if `z(λ) = o(λ^{2/3})` as `λ → ∞`, then
`∑_{k ≤ λ + z(λ)} λ^k / k! ~ (e^λ / √(2 π)) ∫_{-∞}^{z(λ)/√λ} e^{-t^2/2} dt`. -/
theorem poisson_saddlepoint_isEquivalent {z : ℝ → ℝ}
    (hz : z =o[Filter.atTop] fun lam : ℝ ↦ lam ^ ((2 : ℝ) / 3)) :
    (fun lam : ℝ ↦ ∑ k ∈ Finset.range (⌊lam + z lam⌋₊ + 1), lam ^ k / (k.factorial : ℝ))
      ~[Filter.atTop]
    fun lam : ℝ ↦
      (Real.exp lam / Real.sqrt (2 * Real.pi)) *
        ∫ t in Set.Iic (z lam / Real.sqrt lam), Real.exp (-(t ^ 2) / 2) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  rw [Metric.tendsto_atTop]; intro ε hε
  set ε' := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hsq2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set c₁ := (∫ t in Set.Iic (-1 : ℝ), stdGauss t) / Real.sqrt (2 * Real.pi)
  have hc₁_pos : 0 < c₁ := div_pos (integral_gaussian_Iic_pos (-1)) hsq2pi
  let M := max 2 (max (Real.sqrt (16 / (ε' * c₁)) + 1) (16 / (Real.sqrt (2 * Real.pi) * ε' * c₁)))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le two_pos hM2
  have hM_cheb : 2 / M ^ 2 ≤ (ε' / 8) * c₁ := by
    have hM_ge : Real.sqrt (16 / (ε' * c₁)) ≤ M := (by linarith :
      Real.sqrt (16 / (ε' * c₁)) ≤ Real.sqrt (16 / (ε' * c₁)) + 1).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hsq : 16 / (ε' * c₁) ≤ M ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 16 / (ε' * c₁))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_ge 2
    have h1 := (div_le_iff₀ (mul_pos hε'_pos hc₁_pos)).mp hsq
    rw [div_le_iff₀ (pow_pos hM_pos 2)]; linarith
  have hM_gauss : (2 / Real.sqrt (2 * Real.pi)) * (1 / M) ≤ (ε' / 8) * c₁ := by
    have h1 := (div_le_iff₀ (by positivity : 0 < Real.sqrt (2 * Real.pi) * ε' * c₁)).mp
      ((le_max_right _ _).trans (le_max_right _ _) : 16 / (Real.sqrt (2 * Real.pi) * ε' * c₁) ≤ M)
    rw [mul_one_div, div_div, div_le_iff₀ (mul_pos hsq2pi hM_pos)]; linarith
  let C := max 1 (3 / 2 - Real.log (ε' / 16))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_exp : 2 * Real.exp (3 / 2 - C) ≤ ε' / 8 := by
    have hle : 3 / 2 - C ≤ Real.log (ε' / 16) := by
      linarith [le_max_right 1 (3 / 2 - Real.log (ε' / 16))]
    have hexp : Real.exp (3 / 2 - C) ≤ ε' / 16 :=
      (Real.exp_le_exp.mpr hle).trans (le_of_eq (Real.exp_log (by positivity)))
    linarith
  set δE := min (ε' / 32) (1 / 4)
  have hδE_pos : 0 < δE := lt_min (by positivity) (by norm_num)
  have hδE_half : δE ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hδE_eps : δE ≤ ε' / 32 := min_le_left _ _
  let η₀ := min (min (1 / 4) (δE / 6))
    (min ((δE / 96) ^ ((1 : ℝ) / 3)) (ε' / (16 * Real.exp (3 / 2))))
  have hη₀_pos : 0 < η₀ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (by positivity))
  have hη₀_1 : η₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀_lin : η₀ ≤ δE / 6 := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀_cube : 16 * η₀ ^ 3 ≤ δE / 6 := by
    have hcube := pow_le_pow_left₀ hη₀_pos.le
      ((min_le_right _ _).trans (min_le_left _ _) : η₀ ≤ (δE / 96) ^ ((1 : ℝ) / 3)) 3
    have hrpow : ((δE / 96) ^ ((1 : ℝ) / 3)) ^ 3 = δE / 96 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hη₀_tail : Real.exp (3 / 2) * η₀ ≤ ε' / 16 := by
    have hle : η₀ ≤ ε' / (16 * Real.exp (3 / 2)) := (min_le_right _ _).trans (min_le_right _ _)
    calc Real.exp (3 / 2) * η₀ ≤ Real.exp (3 / 2) * (ε' / (16 * Real.exp (3 / 2))) := by gcongr
      _ = ε' / 16 := by field_simp [(Real.exp_pos _).ne']
  obtain ⟨Λ_o, hΛ_o⟩ := Filter.eventually_atTop.mp (hz.bound hη₀_pos)
  let B₁ := max (4 * M ^ 2) (max (16 * (C + 2) ^ 2) (max 16 Λ_o))
  let R₀ := max (1 / δE) (max ((M + 4 * M ^ 3) / (δE / 3))
    (max ((C + 2 + 16 * (C + 2) ^ 3) / (δE / 6))
      (max (6 / (Real.sqrt (2 * Real.pi) * (ε' / 8) * c₁)) 1)))
  refine ⟨max B₁ (R₀ ^ 2), fun lam hlam_ge ↦ ?_⟩
  have hB₁_le : B₁ ≤ lam := le_trans (le_max_left _ _) hlam_ge
  have hR₀_le : R₀ ≤ Real.sqrt lam := by
    have hnn : 0 ≤ R₀ := le_trans zero_le_one ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hlam_ge)
  have hlam16 : 16 ≤ lam := le_trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))) hB₁_le
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hM_sqrt : 2 * M ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * M)]
    exact Real.sqrt_le_sqrt (by nlinarith [le_trans (le_max_left _ _) hB₁_le])
  have hC_sqrt : 4 * (C + 2) ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * (C + 2))]
    exact Real.sqrt_le_sqrt
      (by nlinarith [le_trans ((le_max_left _ _).trans (le_max_right _ _)) hB₁_le])
  have hz_bd : |z lam| ≤ η₀ * lam ^ ((2 : ℝ) / 3) := by
    have h := hΛ_o lam (le_trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) hB₁_le)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlam_pos _)] at h
  have hinv_lam_E : 1 / (6 * lam) ≤ δE / 3 := by
    have h2 : 1 / δE ≤ lam := (le_trans (le_max_left _ _) hR₀_le).trans
      (by nlinarith [Real.sq_sqrt hlam_pos.le])
    have h3 : 1 ≤ lam * δE := (div_le_iff₀ hδE_pos).mp h2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hM_err : (M + 4 * M ^ 3) / Real.sqrt lam ≤ δE / 3 := by
    have h1 := (div_le_iff₀ (by positivity : 0 < δE / 3)).mp
      (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hR₀_le)
    rw [div_le_iff₀ hsq_pos]; linarith
  have hC_err : (C + 2 + 16 * (C + 2) ^ 3) / Real.sqrt lam ≤ δE / 6 := by
    have h1 := (div_le_iff₀ (by positivity : 0 < δE / 6)).mp
      (le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hR₀_le)
    rw [div_le_iff₀ hsq_pos]; linarith
  have hsq_bd : 1 / Real.sqrt (2 * Real.pi) * (5 / Real.sqrt lam) ≤ (ε' / 8) * c₁ := by
    have h2 := (div_le_iff₀ (by positivity : 0 < Real.sqrt (2 * Real.pi) * (ε' / 8) * c₁)).mp
      (le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))) hR₀_le)
    rw [show 1 / Real.sqrt (2 * Real.pi) * (5 / Real.sqrt lam) =
      5 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam) by ring,
      div_le_iff₀ (mul_pos hsq2pi hsq_pos)]
    nlinarith only [h2]
  have hrel : |(∑ k ∈ Finset.range (⌊lam + z lam⌋₊ + 1),
        Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))) -
        (∫ t in Set.Iic (z lam / Real.sqrt lam), stdGauss t) / Real.sqrt (2 * Real.pi)| ≤
      (7 / 8) * ε' *
        ((∫ t in Set.Iic (z lam / Real.sqrt lam), stdGauss t) / Real.sqrt (2 * Real.pi)) := by
    by_cases hu : -1 ≤ z lam / Real.sqrt lam
    · exact poisson_saddlepoint_central hlam16 hε'_pos hε'_half hM2 hδE_half hδE_eps hu
        hM_sqrt hinv_lam_E hM_err hM_cheb hM_gauss hsq_bd
    · push Not at hu
      exact poisson_saddlepoint_left_tail hlam16 hε'_pos hε'_half hC1 hC_exp hδE_half hδE_eps
        hη₀_1 hη₀_lin hη₀_cube hη₀_tail hu hC_sqrt hinv_lam_E hC_err hz_bd
  set G := ∫ t in Set.Iic (z lam / Real.sqrt lam), stdGauss t
  have hG_pos : 0 < G := integral_gaussian_Iic_pos _
  set target := G / Real.sqrt (2 * Real.pi)
  have htarget_pos : 0 < target := div_pos hG_pos hsq2pi
  rw [Real.dist_eq, Pi.div_apply]
  have hratio :
      (∑ k ∈ Finset.range (⌊lam + z lam⌋₊ + 1), lam ^ k / (k.factorial : ℝ)) /
          ((Real.exp lam / Real.sqrt (2 * Real.pi)) * G) - 1 =
        ((∑ k ∈ Finset.range (⌊lam + z lam⌋₊ + 1),
          Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))) - target) / target := by
    rw [← Finset.mul_sum, Real.exp_neg]; dsimp only [target]
    field_simp [hG_pos.ne', hsq2pi.ne', (Real.exp_pos lam).ne']
  change |(_ / ((Real.exp lam / Real.sqrt (2 * Real.pi)) * G)) - 1| < ε
  rw [hratio, abs_div, abs_of_pos htarget_pos, div_lt_iff₀ htarget_pos]
  have hlt : (7 / 8) * ε' * target < ε' * target := by nlinarith [mul_pos hε'_pos htarget_pos]
  exact lt_of_le_of_lt hrel (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hε'_le htarget_pos.le))

end Papers.arxiv_2603_19212
