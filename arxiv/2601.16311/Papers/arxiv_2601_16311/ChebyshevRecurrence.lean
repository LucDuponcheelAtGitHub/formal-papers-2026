module

/- Source paper attribution (adapted work):
Title: A Non-Autonomous Model for Parabolic Implosion
Authors: Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
Source: arXiv:2601.16311 (v1), https://arxiv.org/abs/2601.16311
Copyright: Copyright (c) 2026 Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Chebyshev II Sequences, Additive Recurrences, and Energy Bounds

This module establishes the Chebyshev-II (`S`-polynomial) representation, additive perturbation
recurrences (`addPertQ`, `addPertR`, `realPertQ`, `realPertR`), `[Viv20, Lemma 4]`, shifted-index
identities (`\label{lemma:skEpsilon}` and its off-by-one counterexample), and rotation-energy
growth bounds used for Section 5 and Section 7 of `arXiv:2601.16311v1`.

## Main declarations

* Chebyshev-II sequences (`chebU`, `chebUC`): evaluation, recurrence `chebU_add_two`,
  trigonometric formulas `chebU_two_mul_cos`, `chebU_two_mul_cos_eq_div`, and `θ = π / N` bounds
  (`two_div_le_sin_pi_div`, `sin_pi_div_pos`, `chebU_pi_div_N`, `chebUC_pi_div_N`,
  `chebU_pi_div_N_sub_one`, `chebUC_pi_div_N_sub_one`, `chebU_pi_div_N_add_one`,
  `chebUC_pi_div_N_add_one`, `chebU_pi_div_sub`, `abs_chebU_pi_div_le`, `norm_chebUC_pi_div_le`,
  `abs_chebU_pi_div_sub_prev_le`, `norm_chebUC_pi_div_sub_prev_le`).
* Additive recurrences (`addPertQ`, `addPertR`, `realPertQ`, `realPertR`) and the shifted
  identity `addPertR_eq_sub_shifted` / `realPertR_eq_sub_shifted`, together with the counterexample
  `exists_realPertR_succ_ne_sub_shifted` for the off-by-one shift in `\label{lemma:skEpsilon}`.
* Difference identity (`addPertQ_sub_chebUC_eq_sum`, `realPertQ_sub_chebU_eq_sum`,
  `sin_mul_realPertQ_sub_chebU`), deterministic `ℓ¹` perturbation bounds
  (`abs_realPertQ_sub_chebU_le_of_sum_le`, `abs_addPertQ_sub_chebUC_le_of_sum_le`), and
  vector-rotation energy growth bounds (`addPertEnergy`, `realPertEnergy`,
  `sqrt_addPertEnergy_succ_le`, `norm_addPertQ_le_exp_div_sin`, `norm_addPertQ_le_C_mul_N`,
  `abs_realPertQ_le_N_of_rpow_bound`).

## Source correspondence

* `arxiv_version-3.tex`:
  Section 7 additive recurrences (L1186–1243), `\label{lemma:skEpsilon}` (L1209–1218), and
  `[Viv20, Lemma 4]` (L1224–1243).

## Formalization Notes

* In `\label{lemma:skEpsilon}` (L1212), the compiled preprint prints `r_{k+1} = q_k - s_{k-1}`
  rather than `r_k = q_k - s_{k-1}` (`realPertR_eq_sub_shifted`);
  `exists_realPertR_succ_ne_sub_shifted` records the discrepancy at `k = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2601_16311

open Polynomial Filter

/-! ### Section 1: Chebyshev II API (`chebU` and `chebUC`) -/

/-- Rescaled Chebyshev polynomial of the second kind evaluated at `x : ℝ`, indexed so that
`chebU x 0 = 0`, `chebU x 1 = 1`, and `chebU x (k + 2) = x * chebU x (k + 1) - chebU x k`. -/
noncomputable def chebU (x : ℝ) (k : ℕ) : ℝ :=
  (Polynomial.Chebyshev.S ℝ ((k : ℤ) - 1)).eval x

/-- Rescaled Chebyshev polynomial of the second kind evaluated at `x : ℂ`, indexed so that
`chebUC x 0 = 0`, `chebUC x 1 = 1`, and `chebUC x (k + 2) = x * chebUC x (k + 1) - chebUC x k`. -/
noncomputable def chebUC (x : ℂ) (k : ℕ) : ℂ :=
  (Polynomial.Chebyshev.S ℂ ((k : ℤ) - 1)).eval x

theorem chebU_def (x : ℝ) (k : ℕ) :
    chebU x k = (Polynomial.Chebyshev.S ℝ ((k : ℤ) - 1)).eval x := rfl

theorem chebUC_def (x : ℂ) (k : ℕ) :
    chebUC x k = (Polynomial.Chebyshev.S ℂ ((k : ℤ) - 1)).eval x := rfl

@[simp, grind =]
theorem chebU_ofReal (x : ℝ) (k : ℕ) :
    (chebU x k : ℂ) = chebUC (x : ℂ) k := by
  simp [chebU_def, chebUC_def]

@[simp, grind =]
theorem chebUC_zero (x : ℂ) : chebUC x 0 = 0 := by simp [chebUC_def]

@[simp, grind =]
theorem chebUC_one (x : ℂ) : chebUC x 1 = 1 := by simp [chebUC_def]

@[simp, grind =]
theorem chebU_zero (x : ℝ) : chebU x 0 = 0 := by simp [chebU_def]

@[simp, grind =]
theorem chebU_one (x : ℝ) : chebU x 1 = 1 := by simp [chebU_def]

/-- Three-term recurrence for `chebUC`:
`chebUC x (k + 2) = x * chebUC x (k + 1) - chebUC x k`. -/
theorem chebUC_add_two (x : ℂ) (k : ℕ) :
    chebUC x (k + 2) = x * chebUC x (k + 1) - chebUC x k := by
  simp only [chebUC_def]
  have h1 : (((k + 2 : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) + 2 := by omega
  have h2 : (((k + 1 : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) + 1 := by omega
  rw [h1, h2, Polynomial.Chebyshev.S_add_two]
  simp

/-- Three-term recurrence for `chebU`:
`chebU x (k + 2) = x * chebU x (k + 1) - chebU x k`. -/
theorem chebU_add_two (x : ℝ) (k : ℕ) :
    chebU x (k + 2) = x * chebU x (k + 1) - chebU x k := by
  have h := chebUC_add_two (x : ℂ) k
  simp only [← chebU_ofReal] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Connection between `chebU` and `Polynomial.Chebyshev.U` for `k ≥ 1`. -/
theorem chebU_eq_U (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    chebU x k = (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval (x / 2) := by
  rw [chebU_def]
  have hS := congrArg (Polynomial.eval (x / 2))
    (Polynomial.Chebyshev.S_comp_two_mul_X ℝ ((k : ℤ) - 1))
  have hkint : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  simpa [hkint, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hS

/-- Trigonometric identity for `chebUC`:
`chebUC (2 * Complex.cos θ) k * Complex.sin θ = Complex.sin (k * θ)`. -/
theorem chebUC_two_mul_cos (θ : ℂ) (k : ℕ) :
    chebUC (2 * Complex.cos θ) k * Complex.sin θ = Complex.sin ((k : ℂ) * θ) := by
  rw [chebUC_def]
  have h := Polynomial.Chebyshev.S_two_mul_complex_cos θ ((k : ℤ) - 1)
  simp [h]

/-- Trigonometric identity for `chebU`:
`chebU (2 * Real.cos θ) k * Real.sin θ = Real.sin (k * θ)`. -/
theorem chebU_two_mul_cos (θ : ℝ) (k : ℕ) :
    chebU (2 * Real.cos θ) k * Real.sin θ = Real.sin ((k : ℝ) * θ) := by
  have h := chebUC_two_mul_cos (θ : ℂ) k
  rw [← Complex.ofReal_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← chebU_ofReal,
    ← Complex.ofReal_sin, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_sin] at h
  exact Complex.ofReal_injective h

/-- Quotient trigonometric formula for `chebU` when `Real.sin θ ≠ 0`. -/
theorem chebU_two_mul_cos_eq_div {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℕ) :
    chebU (2 * Real.cos θ) k = Real.sin ((k : ℝ) * θ) / Real.sin θ :=
  eq_div_of_mul_eq hsin (chebU_two_mul_cos θ k)

/-- Quotient trigonometric formula for `chebUC` when `Complex.sin θ ≠ 0`. -/
theorem chebUC_two_mul_cos_eq_div {θ : ℂ} (hsin : Complex.sin θ ≠ 0) (k : ℕ) :
    chebUC (2 * Complex.cos θ) k = Complex.sin ((k : ℂ) * θ) / Complex.sin θ :=
  eq_div_of_mul_eq hsin (chebUC_two_mul_cos θ k)

/-- Jordan lower bound `(2 : ℝ) / N ≤ Real.sin (π / N)` for `N ≥ 2`. -/
theorem two_div_le_sin_pi_div {N : ℕ} (hN : 2 ≤ N) :
    (2 : ℝ) / N ≤ Real.sin (Real.pi / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hle : Real.pi / N ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hN)
  have hJ := Real.mul_le_sin (div_nonneg Real.pi_pos.le hNpos.le) hle
  have hpi : (2 : ℝ) / Real.pi * (Real.pi / N) = (2 : ℝ) / N := by
    field_simp [Real.pi_pos.ne']
  simpa [hpi] using hJ

/-- Positivity of `Real.sin (π / N)` for `N ≥ 2`. -/
theorem sin_pi_div_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.sin (Real.pi / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact lt_of_lt_of_le (by positivity) (two_div_le_sin_pi_div hN)

/-- At `x = 2 * cos (π / N)` (`N ≥ 2`), `chebU x N = 0`. -/
theorem chebU_pi_div_N {N : ℕ} (hN : 2 ≤ N) :
    chebU (2 * Real.cos (Real.pi / N)) N = 0 := by
  have hsin : Real.sin (Real.pi / N) ≠ 0 := (sin_pi_div_pos hN).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebU_two_mul_cos_eq_div hsin N, mul_div_cancel₀ _ hN0, Real.sin_pi, zero_div]

/-- At `x = 2 * cos (π / N)` (`N ≥ 2`), `chebUC x N = 0`. -/
theorem chebUC_pi_div_N {N : ℕ} (hN : 2 ≤ N) :
    chebUC (2 * Real.cos (Real.pi / N) : ℂ) N = 0 := by
  have h := congrArg ((↑) : ℝ → ℂ) (chebU_pi_div_N hN)
  have hx : ((2 * Real.cos (Real.pi / N) : ℝ) : ℂ) = 2 * Real.cos (Real.pi / N) := by
    push_cast; rfl
  rwa [chebU_ofReal, hx, Complex.ofReal_zero] at h

/-- At `x = 2 * cos (π / N)` (`N ≥ 2`), `chebU x (N - 1) = 1`. -/
theorem chebU_pi_div_N_sub_one {N : ℕ} (hN : 2 ≤ N) :
    chebU (2 * Real.cos (Real.pi / N)) (N - 1) = 1 := by
  have hsin : Real.sin (Real.pi / N) ≠ 0 := (sin_pi_div_pos hN).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebU_two_mul_cos_eq_div hsin (N - 1)]
  have harg : ((N - 1 : ℕ) : ℝ) * (Real.pi / N) = Real.pi - Real.pi / N := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp [hN0]
  rw [harg, Real.sin_pi_sub, div_self hsin]

/-- At `x = 2 * cos (π / N)` (`N ≥ 2`), `chebUC x (N - 1) = 1`. -/
theorem chebUC_pi_div_N_sub_one {N : ℕ} (hN : 2 ≤ N) :
    chebUC (2 * Real.cos (Real.pi / N) : ℂ) (N - 1) = 1 := by
  have h := congrArg ((↑) : ℝ → ℂ) (chebU_pi_div_N_sub_one hN)
  have hx : ((2 * Real.cos (Real.pi / N) : ℝ) : ℂ) = 2 * Real.cos (Real.pi / N) := by
    push_cast; rfl
  rwa [chebU_ofReal, hx, Complex.ofReal_one] at h

/-- At `x = 2 * cos (π / N)` (`N ≥ 2`), `chebU x (N + 1) = -1`. -/
theorem chebU_pi_div_N_add_one {N : ℕ} (hN : 2 ≤ N) :
    chebU (2 * Real.cos (Real.pi / N)) (N + 1) = -1 := by
  have hsin : Real.sin (Real.pi / N) ≠ 0 := (sin_pi_div_pos hN).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebU_two_mul_cos_eq_div hsin (N + 1)]
  have harg : ((N + 1 : ℕ) : ℝ) * (Real.pi / N) = Real.pi / N + Real.pi := by
    push_cast; field_simp [hN0]; ring
  rw [harg, Real.sin_add_pi, neg_div, div_self hsin]

/-- At `x = 2 * cos (π / N)` (`N ≥ 2`), `chebUC x (N + 1) = -1`. -/
theorem chebUC_pi_div_N_add_one {N : ℕ} (hN : 2 ≤ N) :
    chebUC (2 * Real.cos (Real.pi / N) : ℂ) (N + 1) = -1 := by
  have h := congrArg ((↑) : ℝ → ℂ) (chebU_pi_div_N_add_one hN)
  have hx : ((2 * Real.cos (Real.pi / N) : ℝ) : ℂ) = 2 * Real.cos (Real.pi / N) := by
    push_cast; rfl
  rwa [chebU_ofReal, hx, Complex.ofReal_neg, Complex.ofReal_one] at h

/-- Reflection symmetry at `θ = π / N`: `chebU (2 * cos (π / N)) (N - j) = chebU ... j`
for `j ≤ N`. -/
theorem chebU_pi_div_sub {N j : ℕ} (hN : 2 ≤ N) (hj : j ≤ N) :
    chebU (2 * Real.cos (Real.pi / N)) (N - j) = chebU (2 * Real.cos (Real.pi / N)) j := by
  have hsin : Real.sin (Real.pi / N) ≠ 0 := (sin_pi_div_pos hN).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebU_two_mul_cos_eq_div hsin (N - j), chebU_two_mul_cos_eq_div hsin j]
  have harg : ((N - j : ℕ) : ℝ) * (Real.pi / N) = Real.pi - (j : ℝ) * (Real.pi / N) := by
    rw [Nat.cast_sub hj]; field_simp [hN0]
  rw [harg, Real.sin_pi_sub]

/-- Uniform linear and Jordan upper bounds for `chebU (2 * cos (π / N)) k`:
`|chebU (2 * cos (π / N)) k| ≤ N / 2` and `≤ k` for `N ≥ 2`. -/
theorem abs_chebU_pi_div_le {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    |chebU (2 * Real.cos (Real.pi / N)) k| ≤ (N : ℝ) / 2 ∧
      |chebU (2 * Real.cos (Real.pi / N)) k| ≤ k := by
  have hsin_pos := sin_pi_div_pos hN
  have hsin_ne := hsin_pos.ne'
  have hJ := two_div_le_sin_pi_div hN
  rw [chebU_two_mul_cos_eq_div hsin_ne k, abs_div, abs_of_pos hsin_pos]
  constructor
  · have h1 : |Real.sin ((k : ℝ) * (Real.pi / N))| ≤ 1 := Real.abs_sin_le_one _
    have h2 : (1 : ℝ) / Real.sin (Real.pi / N) ≤ (N : ℝ) / 2 := by
      simpa using one_div_le_one_div_of_le (by positivity) hJ
    calc
      |Real.sin ((k : ℝ) * (Real.pi / N))| / Real.sin (Real.pi / N)
        ≤ 1 / Real.sin (Real.pi / N) := div_le_div_of_nonneg_right h1 hsin_pos.le
      _ ≤ (N : ℝ) / 2 := h2
  · induction k with
    | zero => simp
    | succ k ih =>
      have htri : |Real.sin (((k + 1 : ℕ) : ℝ) * (Real.pi / N))| ≤
          |Real.sin ((k : ℝ) * (Real.pi / N))| + Real.sin (Real.pi / N) := by
        have harg : ((k + 1 : ℕ) : ℝ) * (Real.pi / N) =
            (k : ℝ) * (Real.pi / N) + Real.pi / N := by push_cast; ring
        rw [harg]
        simpa [abs_of_pos hsin_pos] using
          Real.abs_sin_add_le ((k : ℝ) * (Real.pi / N)) (Real.pi / N)
      calc
        |Real.sin (((k + 1 : ℕ) : ℝ) * (Real.pi / N))| / Real.sin (Real.pi / N)
          ≤ (|Real.sin ((k : ℝ) * (Real.pi / N))| + Real.sin (Real.pi / N)) /
              Real.sin (Real.pi / N) := div_le_div_of_nonneg_right htri hsin_pos.le
        _ = |Real.sin ((k : ℝ) * (Real.pi / N))| / Real.sin (Real.pi / N) + 1 := by
            rw [add_div, div_self hsin_ne]
        _ ≤ (k : ℝ) + 1 := add_le_add_left ih 1
        _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Uniform norm bound `‖chebUC (2 * cos (π / N)) k‖ ≤ N / 2` for `N ≥ 2`. -/
theorem norm_chebUC_pi_div_le {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ‖chebUC (2 * Real.cos (Real.pi / N) : ℂ) k‖ ≤ (N : ℝ) / 2 := by
  have hx : ((2 * Real.cos (Real.pi / N) : ℝ) : ℂ) = 2 * Real.cos (Real.pi / N) := by
    push_cast; rfl
  rw [← hx, ← chebU_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_chebU_pi_div_le hN k).1

/-- First-difference bound at `θ = π / N`: `|U_k - U_{k - 1}| ≤ 2` for `1 ≤ k` (`N ≥ 2`). -/
theorem abs_chebU_pi_div_sub_prev_le {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) :
    |chebU (2 * Real.cos (Real.pi / N)) k - chebU (2 * Real.cos (Real.pi / N)) (k - 1)| ≤ 2 := by
  set θ := Real.pi / N
  have hsin_pos := sin_pi_div_pos hN
  have hsin_ne := hsin_pos.ne'
  rw [chebU_two_mul_cos_eq_div hsin_ne k, chebU_two_mul_cos_eq_div hsin_ne (k - 1), ← sub_div]
  have hdiff : Real.sin ((k : ℝ) * θ) - Real.sin (((k - 1 : ℕ) : ℝ) * θ) =
      2 * Real.sin (θ / 2) * Real.cos (((k : ℝ) - 1 / 2) * θ) := by
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hksub]
    have h1 : (k : ℝ) * θ = ((k : ℝ) - 1 / 2) * θ + θ / 2 := by ring
    have h2 : ((k : ℝ) - 1) * θ = ((k : ℝ) - 1 / 2) * θ - θ / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  rw [hdiff, abs_div, abs_of_pos hsin_pos, abs_mul, abs_mul, abs_of_pos zero_lt_two]
  have hhalf_pos : 0 ≤ Real.sin (θ / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hle : θ ≤ Real.pi := div_le_self Real.pi_pos.le hN1
      have hhalf_le : θ / 2 ≤ Real.pi / 2 := div_le_div_of_nonneg_right hle (by positivity)
      linarith [Real.pi_pos]
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  have hcos_half : Real.cos (θ / 2) ≥ 1 / 2 := by
    have hle : θ / 2 ≤ Real.pi / 3 := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have : θ = Real.pi / N := rfl
      rw [this, div_div]
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) hle
    simpa [Real.cos_pi_div_three] using hcos
  rw [abs_of_nonneg hhalf_pos]
  calc
    2 * Real.sin (θ / 2) * |Real.cos (((k : ℝ) - 1 / 2) * θ)| / Real.sin θ
      ≤ 2 * Real.sin (θ / 2) * 1 / Real.sin θ := by
        gcongr; exact Real.abs_cos_le_one _
    _ = 2 * Real.sin (θ / 2) / (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := by
        rw [mul_one, hsin_eq]
    _ ≤ 2 := by
        have hsin_half_pos : 0 < Real.sin (θ / 2) := by
          by_contra hle
          have h0 : Real.sin (θ / 2) = 0 := le_antisymm (not_lt.mp hle) hhalf_pos
          rw [h0, mul_zero, zero_mul] at hsin_eq
          exact hsin_ne hsin_eq
        have hdiv : 2 * Real.sin (θ / 2) / (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) =
            1 / Real.cos (θ / 2) := by
          field_simp [hsin_half_pos.ne', (show (0 : ℝ) < Real.cos (θ / 2) by linarith).ne']
        rw [hdiv]
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- Complex first-difference bound at `θ = π / N`: `‖chebUC x k - chebUC x (k - 1)‖ ≤ 2`. -/
theorem norm_chebUC_pi_div_sub_prev_le {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) :
    ‖chebUC (2 * Real.cos (Real.pi / N) : ℂ) k -
      chebUC (2 * Real.cos (Real.pi / N) : ℂ) (k - 1)‖ ≤ 2 := by
  have hx : ((2 * Real.cos (Real.pi / N) : ℝ) : ℂ) = 2 * Real.cos (Real.pi / N) := by
    push_cast; rfl
  rw [← hx, ← chebU_ofReal, ← chebU_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_chebU_pi_div_sub_prev_le hN hk1

/-! ### Section 2: Additive Recurrences (`addPertQ`, `addPertR`, `realPertQ`, `realPertR`) -/

/-- Complex additive-perturbation sequence `q_k` with `q_0 = 0`, `q_1 = 1`, and
`q_{k + 2} = (x + d (k + 1)) * q_{k + 1} - q_k`. -/
def addPertQ (x : ℂ) (d : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | k + 2 => (x + d (k + 1)) * addPertQ x d (k + 1) - addPertQ x d k

/-- Complex additive-perturbation sequence `r_k` with `r_0 = 1`, `r_1 = 1`, and
`r_{k + 2} = (x + d (k + 1)) * r_{k + 1} - r_k`. -/
def addPertR (x : ℂ) (d : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | k + 2 => (x + d (k + 1)) * addPertR x d (k + 1) - addPertR x d k

/-- Real additive-perturbation sequence `q_k` with `q_0 = 0`, `q_1 = 1`, and
`q_{k + 2} = (x + d (k + 1)) * q_{k + 1} - q_k`. -/
def realPertQ (x : ℝ) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => (x + d (k + 1)) * realPertQ x d (k + 1) - realPertQ x d k

/-- Real additive-perturbation sequence `r_k` with `r_0 = 1`, `r_1 = 1`, and
`r_{k + 2} = (x + d (k + 1)) * r_{k + 1} - r_k`. -/
def realPertR (x : ℝ) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => (x + d (k + 1)) * realPertR x d (k + 1) - realPertR x d k

theorem addPertQ_def (x : ℂ) (d : ℕ → ℂ) :
    addPertQ x d 0 = 0 ∧ addPertQ x d 1 = 1 ∧
      ∀ k, addPertQ x d (k + 2) = (x + d (k + 1)) * addPertQ x d (k + 1) - addPertQ x d k :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

theorem addPertR_def (x : ℂ) (d : ℕ → ℂ) :
    addPertR x d 0 = 1 ∧ addPertR x d 1 = 1 ∧
      ∀ k, addPertR x d (k + 2) = (x + d (k + 1)) * addPertR x d (k + 1) - addPertR x d k :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

theorem realPertQ_def (x : ℝ) (d : ℕ → ℝ) :
    realPertQ x d 0 = 0 ∧ realPertQ x d 1 = 1 ∧
      ∀ k, realPertQ x d (k + 2) = (x + d (k + 1)) * realPertQ x d (k + 1) - realPertQ x d k :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

theorem realPertR_def (x : ℝ) (d : ℕ → ℝ) :
    realPertR x d 0 = 1 ∧ realPertR x d 1 = 1 ∧
      ∀ k, realPertR x d (k + 2) = (x + d (k + 1)) * realPertR x d (k + 1) - realPertR x d k :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem addPertQ_zero (x : ℂ) (d : ℕ → ℂ) : addPertQ x d 0 = 0 := rfl
@[simp, grind =] theorem addPertQ_one (x : ℂ) (d : ℕ → ℂ) : addPertQ x d 1 = 1 := rfl
@[simp, grind =] theorem addPertQ_add_two (x : ℂ) (d : ℕ → ℂ) (k : ℕ) :
    addPertQ x d (k + 2) = (x + d (k + 1)) * addPertQ x d (k + 1) - addPertQ x d k := rfl

@[simp, grind =] theorem addPertR_zero (x : ℂ) (d : ℕ → ℂ) : addPertR x d 0 = 1 := rfl
@[simp, grind =] theorem addPertR_one (x : ℂ) (d : ℕ → ℂ) : addPertR x d 1 = 1 := rfl
@[simp, grind =] theorem addPertR_add_two (x : ℂ) (d : ℕ → ℂ) (k : ℕ) :
    addPertR x d (k + 2) = (x + d (k + 1)) * addPertR x d (k + 1) - addPertR x d k := rfl

@[simp, grind =] theorem realPertQ_zero (x : ℝ) (d : ℕ → ℝ) : realPertQ x d 0 = 0 := rfl
@[simp, grind =] theorem realPertQ_one (x : ℝ) (d : ℕ → ℝ) : realPertQ x d 1 = 1 := rfl
@[simp, grind =] theorem realPertQ_add_two (x : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    realPertQ x d (k + 2) = (x + d (k + 1)) * realPertQ x d (k + 1) - realPertQ x d k := rfl

@[simp, grind =] theorem realPertR_zero (x : ℝ) (d : ℕ → ℝ) : realPertR x d 0 = 1 := rfl
@[simp, grind =] theorem realPertR_one (x : ℝ) (d : ℕ → ℝ) : realPertR x d 1 = 1 := rfl
@[simp, grind =] theorem realPertR_add_two (x : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    realPertR x d (k + 2) = (x + d (k + 1)) * realPertR x d (k + 1) - realPertR x d k := rfl

@[simp, grind =]
theorem realPertQ_ofReal (x : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    (realPertQ x d k : ℂ) = addPertQ (x : ℂ) (fun j ↦ (d j : ℂ)) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [realPertQ_add_two, addPertQ_add_two, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_add, ih0, ih1]

@[simp, grind =]
theorem realPertR_ofReal (x : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    (realPertR x d k : ℂ) = addPertR (x : ℂ) (fun j ↦ (d j : ℂ)) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [realPertR_add_two, addPertR_add_two, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_add, ih0, ih1]

@[simp, grind =]
theorem addPertQ_zero_pert (x : ℂ) (k : ℕ) :
    addPertQ x 0 k = chebUC x k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp [chebUC_add_two, ih0, ih1]

@[simp, grind =]
theorem realPertQ_zero_pert (x : ℝ) (k : ℕ) :
    realPertQ x 0 k = chebU x k := by
  have h := addPertQ_zero_pert (x : ℂ) k
  have h0 : (fun j : ℕ ↦ ((0 : ℕ → ℝ) j : ℂ)) = 0 := by ext; simp
  have hq : ((realPertQ x 0 k : ℝ) : ℂ) = addPertQ (x : ℂ) 0 k := by
    rw [realPertQ_ofReal, h0]
  rw [← hq, ← chebU_ofReal] at h
  exact Complex.ofReal_injective h

/-- Repaired `\label{lemma:skEpsilon}` (complex case):
`r_k = q_k - s_{k - 1}` for every `k ≥ 1`, where `s_k` uses shifted perturbations `d (j + 1)`. -/
theorem addPertR_eq_sub_shifted (x : ℂ) (d : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    addPertR x d k = addPertQ x d k - addPertQ x (fun j ↦ d (j + 1)) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    have h0 : addPertR x d (m + 1) =
        addPertQ x d (m + 1) - addPertQ x (fun j ↦ d (j + 1)) m := by
      simpa using ih0 (by omega)
    have h1 : addPertR x d (m + 1 + 1) =
        addPertQ x d (m + 1 + 1) - addPertQ x (fun j ↦ d (j + 1)) (m + 1) := by
      simpa using ih1 (by omega)
    have hrecR : addPertR x d (m + 2 + 1) =
        (x + d (m + 2)) * addPertR x d (m + 2) - addPertR x d (m + 1) := rfl
    have hrecQ : addPertQ x d (m + 2 + 1) =
        (x + d (m + 2)) * addPertQ x d (m + 2) - addPertQ x d (m + 1) := rfl
    have hrecS : addPertQ x (fun j ↦ d (j + 1)) (m + 2) =
        (x + d (m + 2)) * addPertQ x (fun j ↦ d (j + 1)) (m + 1) -
          addPertQ x (fun j ↦ d (j + 1)) m := rfl
    rw [show m + 1 + 1 + 1 = m + 2 + 1 by omega]
    rw [hrecR, show m + 2 + 1 - 1 = m + 2 by omega, hrecQ, hrecS]
    rw [show m + 1 + 1 = m + 2 by omega] at h1
    rw [h1, h0]; ring

/-- Repaired `\label{lemma:skEpsilon}` (real case):
`r_k = q_k - s_{k - 1}` for every `k ≥ 1`. -/
theorem realPertR_eq_sub_shifted (x : ℝ) (d : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    realPertR x d k = realPertQ x d k - realPertQ x (fun j ↦ d (j + 1)) (k - 1) := by
  have h := addPertR_eq_sub_shifted (x : ℂ) (fun j ↦ (d j : ℂ)) hk
  simp only [← realPertR_ofReal, ← realPertQ_ofReal] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Disproof of the literal compiled `\label{lemma:skEpsilon}` (`r_{k+1} = q_k - s_{k-1}`):
at `k = 1`, with `ε_j = 1` in `r_{j+1} = (2 - ε_j^2) r_j - r_{j-1}` (so `d_j = -(ε_j)^2` at
`x = 2`), `r_2 = 0 ≠ 1 = q_1 - s_0`. -/
theorem exists_realPertR_succ_ne_sub_shifted :
    ∃ (ε : ℕ → ℝ) (k : ℕ), 1 ≤ k ∧
      realPertR 2 (fun j ↦ -(ε j) ^ 2) (k + 1) ≠
        realPertQ 2 (fun j ↦ -(ε j) ^ 2) k -
          realPertQ 2 (fun j ↦ -(ε (j + 1)) ^ 2) (k - 1) := by
  refine ⟨fun _ ↦ 1, 1, le_refl 1, ?_⟩
  norm_num [realPertR, realPertQ]

/-! ### Section 3: Difference Identity, `[Viv20, Lemma 4]`, and Energy Bounds -/

private lemma addPertQ_add_two_sub_chebUC (x : ℂ) (d : ℕ → ℂ) (k : ℕ) :
    addPertQ x d (k + 2) - chebUC x (k + 2) =
      x * (addPertQ x d (k + 1) - chebUC x (k + 1)) - (addPertQ x d k - chebUC x k) +
        d (k + 1) * addPertQ x d (k + 1) := by
  rw [addPertQ_add_two, chebUC_add_two]; ring

/-- Difference identity between `addPertQ` and `chebUC`:
`q_n - U_n = ∑ j ∈ Finset.Icc 1 (n - 1), d j * q j * chebUC x (n - j)`. -/
theorem addPertQ_sub_chebUC_eq_sum (x : ℂ) (d : ℕ → ℂ) (n : ℕ) :
    addPertQ x d n - chebUC x n =
      ∑ j ∈ Finset.Icc 1 (n - 1), d j * addPertQ x d j * chebUC x (n - j) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [addPertQ_add_two_sub_chebUC, ih1, ih0]
    have hsplit1 : ∑ j ∈ Finset.Icc 1 (k + 1),
        d j * addPertQ x d j * chebUC x (k + 2 - j) =
        (∑ j ∈ Finset.Icc 1 k, d j * addPertQ x d j * chebUC x (k + 2 - j)) +
          d (k + 1) * addPertQ x d (k + 1) * chebUC x 1 := by
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext j; simp; omega]
      rw [Finset.sum_insert (by simp), add_comm]
      congr 1; simp [show k + 2 - (k + 1) = 1 by omega]
    have hsum0 : ∑ j ∈ Finset.Icc 1 (k - 1), d j * addPertQ x d j * chebUC x (k - j) =
        ∑ j ∈ Finset.Icc 1 k, d j * addPertQ x d j * chebUC x (k - j) := by
      cases k with
      | zero => simp
      | succ m =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext j; simp; omega]
        rw [Finset.sum_insert (by simp)]; simp
    rw [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
    rw [hsplit1, hsum0, chebUC_one, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hrec := chebUC_add_two x (k - j)
    rw [show k - j + 2 = k + 2 - j by omega, show k - j + 1 = k + 1 - j by omega] at hrec
    rw [hrec]; ring

/-- Real difference identity between `realPertQ` and `chebU`:
`q_n - U_n = ∑ j ∈ Finset.Icc 1 (n - 1), d j * q j * chebU x (n - j)`. -/
theorem realPertQ_sub_chebU_eq_sum (x : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    realPertQ x d n - chebU x n =
      ∑ j ∈ Finset.Icc 1 (n - 1), d j * realPertQ x d j * chebU x (n - j) := by
  have h := addPertQ_sub_chebUC_eq_sum (x : ℂ) (fun j ↦ (d j : ℂ)) n
  simp only [← realPertQ_ofReal, ← chebU_ofReal] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Trigonometric and imaginary-part forms of `Real.sin θ * (q_n - U_n)` (`[Viv20, Lemma 4]`):
both `∑ j ∈ Icc 1 (n - 1), d j * q j * sin ((n - j) * θ)` and
`-((∑ j ∈ Icc 1 (n - 1), (d j * q j : ℂ) * exp (I * j * θ)) * exp (-I * n * θ)).im`. -/
theorem sin_mul_realPertQ_sub_chebU (θ : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    Real.sin θ * (realPertQ (2 * Real.cos θ) d n - chebU (2 * Real.cos θ) n) =
      ∑ j ∈ Finset.Icc 1 (n - 1), d j * realPertQ (2 * Real.cos θ) d j *
        Real.sin (((n - j : ℕ) : ℝ) * θ) ∧
    Real.sin θ * (realPertQ (2 * Real.cos θ) d n - chebU (2 * Real.cos θ) n) =
      -((∑ j ∈ Finset.Icc 1 (n - 1),
          ((d j * realPertQ (2 * Real.cos θ) d j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (j : ℂ) * θ)) *
        Complex.exp (-Complex.I * (n : ℂ) * θ)).im := by
  have h1 : Real.sin θ * (realPertQ (2 * Real.cos θ) d n - chebU (2 * Real.cos θ) n) =
      ∑ j ∈ Finset.Icc 1 (n - 1), d j * realPertQ (2 * Real.cos θ) d j *
        Real.sin (((n - j : ℕ) : ℝ) * θ) := by
    rw [realPertQ_sub_chebU_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← chebU_two_mul_cos θ (n - j)]; ring
  refine ⟨h1, ?_⟩
  rw [h1, Finset.sum_mul, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := by have := (Finset.mem_Icc.mp hj).2; omega
  have hexp : Complex.exp (Complex.I * (j : ℂ) * θ) * Complex.exp (-Complex.I * (n : ℂ) * θ) =
      Complex.exp (((-((n - j : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; rw [Nat.cast_sub hj_le]; push_cast; ring
  rw [mul_assoc, mul_assoc ((d j * realPertQ (2 * Real.cos θ) d j : ℝ) : ℂ), hexp,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, neg_mul, Real.sin_neg]
  ring

/-- Deterministic perturbation bound (`[Viv20, Lemma 4]`, L1224):
if `0 < sin θ` and `∑ j ∈ Icc 1 (m - 1), |d j * q j| ≤ ε * sin θ`, then
`|q_n - U_n| ≤ ε` for all `n ≤ m`. -/
theorem abs_realPertQ_sub_chebU_le_of_sum_le {θ : ℝ} (hsin : 0 < Real.sin θ)
    (d : ℕ → ℝ) {ε : ℝ} {m : ℕ}
    (hsum : ∑ j ∈ Finset.Icc 1 (m - 1), |d j * realPertQ (2 * Real.cos θ) d j| ≤ ε * Real.sin θ)
    {n : ℕ} (hn : n ≤ m) :
    |realPertQ (2 * Real.cos θ) d n - chebU (2 * Real.cos θ) n| ≤ ε := by
  have h1 := (sin_mul_realPertQ_sub_chebU θ d n).1
  have hmul : Real.sin θ *
      |realPertQ (2 * Real.cos θ) d n - chebU (2 * Real.cos θ) n| ≤
      ∑ j ∈ Finset.Icc 1 (m - 1), |d j * realPertQ (2 * Real.cos θ) d j| := by
    rw [← abs_of_pos hsin, ← abs_mul, h1]
    calc
      |∑ j ∈ Finset.Icc 1 (n - 1),
          d j * realPertQ (2 * Real.cos θ) d j * Real.sin (((n - j : ℕ) : ℝ) * θ)|
        ≤ ∑ j ∈ Finset.Icc 1 (n - 1),
            |d j * realPertQ (2 * Real.cos θ) d j * Real.sin (((n - j : ℕ) : ℝ) * θ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 (n - 1), |d j * realPertQ (2 * Real.cos θ) d j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      _ ≤ ∑ j ∈ Finset.Icc 1 (m - 1), |d j * realPertQ (2 * Real.cos θ) d j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
            fun _ _ _ ↦ abs_nonneg _
  nlinarith [hmul.trans hsum]

/-- Complex deterministic perturbation bound (`[Viv20, Lemma 4]`):
if `0 < sin θ` and `∑ j ∈ Icc 1 (m - 1), ‖d j * q j‖ ≤ ε * sin θ`, then
`‖q_n - U_n‖ ≤ ε` for all `n ≤ m`. -/
theorem abs_addPertQ_sub_chebUC_le_of_sum_le {θ : ℝ} (hsin : 0 < Real.sin θ)
    (d : ℕ → ℂ) {ε : ℝ} {m : ℕ}
    (hsum : ∑ j ∈ Finset.Icc 1 (m - 1), ‖d j * addPertQ (2 * Real.cos θ) d j‖ ≤ ε * Real.sin θ)
    {n : ℕ} (hn : n ≤ m) :
    ‖addPertQ (2 * Real.cos θ) d n - chebUC (2 * Real.cos θ) n‖ ≤ ε := by
  have hdiff := addPertQ_sub_chebUC_eq_sum (2 * Real.cos θ : ℂ) d n
  have hmul : Real.sin θ * ‖addPertQ (2 * Real.cos θ) d n - chebUC (2 * Real.cos θ) n‖ ≤
      ∑ j ∈ Finset.Icc 1 (m - 1), ‖d j * addPertQ (2 * Real.cos θ) d j‖ := by
    rw [hdiff]
    calc
      Real.sin θ * ‖∑ j ∈ Finset.Icc 1 (n - 1),
          d j * addPertQ (2 * Real.cos θ) d j * chebUC (2 * Real.cos θ) (n - j)‖
        = ‖(Real.sin θ : ℂ) * ∑ j ∈ Finset.Icc 1 (n - 1),
            d j * addPertQ (2 * Real.cos θ) d j * chebUC (2 * Real.cos θ) (n - j)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsin.le]
      _ = ‖∑ j ∈ Finset.Icc 1 (n - 1),
            d j * addPertQ (2 * Real.cos θ) d j *
              ((Real.sin θ : ℂ) * chebUC (2 * Real.cos θ) (n - j))‖ := by
          rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ ≤ ∑ j ∈ Finset.Icc 1 (n - 1),
            ‖d j * addPertQ (2 * Real.cos θ) d j *
              ((Real.sin θ : ℂ) * chebUC (2 * Real.cos θ) (n - j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 (n - 1), ‖d j * addPertQ (2 * Real.cos θ) d j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsin_eq : (Real.sin θ : ℂ) * chebUC (2 * Real.cos θ) (n - j) =
              ((Real.sin (((n - j : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
            have h := chebUC_two_mul_cos (θ : ℂ) (n - j)
            rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_natCast,
              ← Complex.ofReal_mul, ← Complex.ofReal_sin] at h
            rw [mul_comm]; simpa using h
          rw [norm_mul, hsin_eq, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
      _ ≤ ∑ j ∈ Finset.Icc 1 (m - 1), ‖d j * addPertQ (2 * Real.cos θ) d j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
            fun _ _ _ ↦ norm_nonneg _
  nlinarith [hmul.trans hsum]

/-- Rotation energy `E_k = ‖q_k * sin θ‖^2 + ‖q_k * cos θ - q_{k - 1}‖^2` for `addPertQ`. -/
noncomputable def addPertEnergy (θ : ℝ) (d : ℕ → ℂ) (k : ℕ) : ℝ :=
  ‖addPertQ (2 * Real.cos θ) d k * Real.sin θ‖ ^ 2 +
    ‖addPertQ (2 * Real.cos θ) d k * Real.cos θ - addPertQ (2 * Real.cos θ) d (k - 1)‖ ^ 2

/-- Rotation energy `E_k = (q_k * sin θ)^2 + (q_k * cos θ - q_{k - 1})^2` for `realPertQ`. -/
noncomputable def realPertEnergy (θ : ℝ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  (realPertQ (2 * Real.cos θ) d k * Real.sin θ) ^ 2 +
    (realPertQ (2 * Real.cos θ) d k * Real.cos θ - realPertQ (2 * Real.cos θ) d (k - 1)) ^ 2

theorem addPertEnergy_def (θ : ℝ) (d : ℕ → ℂ) (k : ℕ) :
    addPertEnergy θ d k = ‖addPertQ (2 * Real.cos θ) d k * Real.sin θ‖ ^ 2 +
      ‖addPertQ (2 * Real.cos θ) d k * Real.cos θ - addPertQ (2 * Real.cos θ) d (k - 1)‖ ^ 2 :=
  rfl

theorem realPertEnergy_def (θ : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    realPertEnergy θ d k = (realPertQ (2 * Real.cos θ) d k * Real.sin θ) ^ 2 +
      (realPertQ (2 * Real.cos θ) d k * Real.cos θ - realPertQ (2 * Real.cos θ) d (k - 1)) ^ 2 :=
  rfl

/-- Relate real rotation energy `realPertEnergy` to complex rotation energy `addPertEnergy`. -/
theorem realPertEnergy_eq_addPertEnergy (θ : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    realPertEnergy θ d k = addPertEnergy θ (fun j ↦ (d j : ℂ)) k := by
  simp only [realPertEnergy_def, addPertEnergy_def]
  have hx : ((2 * Real.cos θ : ℝ) : ℂ) = 2 * (Real.cos θ : ℂ) := by push_cast; rfl
  simp only [← hx, ← realPertQ_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of the rotation energy `addPertEnergy`. -/
theorem addPertEnergy_nonneg (θ : ℝ) (d : ℕ → ℂ) (k : ℕ) : 0 ≤ addPertEnergy θ d k := by
  rw [addPertEnergy_def]; positivity

@[simp, grind =]
theorem addPertEnergy_one (θ : ℝ) (d : ℕ → ℂ) : addPertEnergy θ d 1 = 1 := by
  simp only [addPertEnergy_def, addPertQ_one, one_mul, Nat.sub_self, addPertQ_zero, sub_zero,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.sin_sq_add_cos_sq θ

@[simp, grind =]
theorem realPertEnergy_one (θ : ℝ) (d : ℕ → ℝ) : realPertEnergy θ d 1 = 1 := by
  rw [realPertEnergy_eq_addPertEnergy, addPertEnergy_one]

/-- One-step energy growth bound:
`√(addPertEnergy θ d (k + 1)) ≤ (1 + ‖d k‖ / sin θ) * √(addPertEnergy θ d k)` for `k ≥ 1`,
`0 < sin θ`. -/
theorem sqrt_addPertEnergy_succ_le {θ : ℝ} (hsin : 0 < Real.sin θ) (d : ℕ → ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (addPertEnergy θ d (k + 1)) ≤
      (1 + ‖d k‖ / Real.sin θ) * Real.sqrt (addPertEnergy θ d k) := by
  set qk := addPertQ (2 * Real.cos θ) d k
  set qk1 := addPertQ (2 * Real.cos θ) d (k - 1)
  set qnext := addPertQ (2 * Real.cos θ) d (k + 1)
  have hqnext : qnext = (2 * Real.cos θ + d k) * qk - qk1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact addPertQ_add_two (2 * Real.cos θ : ℂ) d m
  set s := (Real.sin θ : ℂ)
  set c := (Real.cos θ : ℂ)
  set u1 := qk * s
  set u2 := qk * c - qk1
  set v1 := qnext * s
  set v2 := qnext * c - qk
  have hc2 : c ^ 2 + s ^ 2 = 1 := by simp [c, s]
  have hrot1 : c * u1 + s * u2 = (2 * c * qk - qk1) * s := by simp only [u1, u2]; ring
  have hrot2 : -s * u1 + c * u2 = (2 * c * qk - qk1) * c - qk := by
    simp only [u1, u2]; linear_combination -qk * hc2
  have hv1 : v1 = (c * u1 + s * u2) + d k * qk * s := by
    dsimp [v1]; rw [hqnext, hrot1]; simp only [c]; ring
  have hv2 : v2 = (-s * u1 + c * u2) + d k * qk * c := by
    dsimp [v2]; rw [hqnext, hrot2]; simp only [c]; ring
  have hrot_norm : ‖c * u1 + s * u2‖ ^ 2 + ‖-s * u1 + c * u2‖ ^ 2 =
      ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns, hns, hns, hns]
    simp only [c, s, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, neg_zero,
      sub_zero, add_zero]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc
      (Real.cos θ * u1.re + Real.sin θ * u2.re) ^ 2 +
          (Real.cos θ * u1.im + Real.sin θ * u2.im) ^ 2 +
          ((-Real.sin θ * u1.re + Real.cos θ * u2.re) ^ 2 +
            (-Real.sin θ * u1.im + Real.cos θ * u2.im) ^ 2)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
            (u1.re ^ 2 + u1.im ^ 2 + u2.re ^ 2 + u2.im ^ 2) := by ring
      _ = u1.re ^ 2 + u1.im ^ 2 + (u2.re ^ 2 + u2.im ^ 2) := by rw [htrig, one_mul]; ring
  have herr_norm : ‖d k * qk * s‖ ^ 2 + ‖d k * qk * c‖ ^ 2 ≤
      (‖d k‖ / Real.sin θ) ^ 2 * (‖u1‖ ^ 2 + ‖u2‖ ^ 2) := by
    have hsq : ‖d k * qk * s‖ ^ 2 + ‖d k * qk * c‖ ^ 2 = ‖d k‖ ^ 2 * ‖qk‖ ^ 2 := by
      simp only [norm_mul, mul_pow, s, c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linear_combination ‖d k‖ ^ 2 * ‖qk‖ ^ 2 * Real.sin_sq_add_cos_sq θ
    have hu1_norm : ‖u1‖ = ‖qk‖ * Real.sin θ := by
      dsimp [u1, s]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsin.le]
    have hqk : ‖d k‖ * ‖qk‖ = (‖d k‖ / Real.sin θ) * ‖u1‖ := by
      rw [hu1_norm]; field_simp [hsin.ne']
    rw [hsq, ← mul_pow, hqk, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hE_next : addPertEnergy θ d (k + 1) = ‖v1‖ ^ 2 + ‖v2‖ ^ 2 := by
    simp only [addPertEnergy_def, Nat.add_sub_cancel, v1, v2, qnext, qk, s, c]
  have hE_curr : addPertEnergy θ d k = ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by
    simp only [addPertEnergy_def, u1, u2, qk, qk1, s, c]
  rw [hE_next, hE_curr, hv1, hv2]
  set a1 := c * u1 + s * u2
  set a2 := -s * u1 + c * u2
  set b1 := d k * qk * s
  set b2 := d k * qk * c
  have hA : Real.sqrt (‖a1‖ ^ 2 + ‖a2‖ ^ 2) = Real.sqrt (‖u1‖ ^ 2 + ‖u2‖ ^ 2) := by
    rw [hrot_norm]
  have hB : Real.sqrt (‖b1‖ ^ 2 + ‖b2‖ ^ 2) ≤
      (‖d k‖ / Real.sin θ) * Real.sqrt (‖u1‖ ^ 2 + ‖u2‖ ^ 2) := by
    calc
      Real.sqrt (‖b1‖ ^ 2 + ‖b2‖ ^ 2)
        ≤ Real.sqrt ((‖d k‖ / Real.sin θ) ^ 2 * (‖u1‖ ^ 2 + ‖u2‖ ^ 2)) :=
          Real.sqrt_le_sqrt herr_norm
      _ = (‖d k‖ / Real.sin θ) * Real.sqrt (‖u1‖ ^ 2 + ‖u2‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (norm_nonneg _) hsin.le)]
  have hMink : Real.sqrt (‖a1 + b1‖ ^ 2 + ‖a2 + b2‖ ^ 2) ≤
      Real.sqrt (‖a1‖ ^ 2 + ‖a2‖ ^ 2) + Real.sqrt (‖b1‖ ^ 2 + ‖b2‖ ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have htri1 : ‖a1 + b1‖ ^ 2 ≤ (‖a1‖ + ‖b1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a1 b1) 2
    have htri2 : ‖a2 + b2‖ ^ 2 ≤ (‖a2‖ + ‖b2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a2 b2) 2
    have hcs : ‖a1‖ * ‖b1‖ + ‖a2‖ * ‖b2‖ ≤
        Real.sqrt (‖a1‖ ^ 2 + ‖a2‖ ^ 2) * Real.sqrt (‖b1‖ ^ 2 + ‖b2‖ ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (‖a1‖ * ‖b2‖ - ‖a2‖ * ‖b1‖)]
    have ha_sq : Real.sqrt (‖a1‖ ^ 2 + ‖a2‖ ^ 2) ^ 2 = ‖a1‖ ^ 2 + ‖a2‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hb_sq : Real.sqrt (‖b1‖ ^ 2 + ‖b2‖ ^ 2) ^ 2 = ‖b1‖ ^ 2 + ‖b2‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [htri1, htri2, hcs, ha_sq, hb_sq]
  linarith [hMink, hA, hB]

/-- Exponential growth bound via rotation energy (`addPertQ`):
`‖addPertQ (2 * cos θ) d k‖ ≤ Real.exp (∑ j ∈ Icc 1 (k - 1), ‖d j‖ / sin θ) / sin θ`
for `0 < sin θ` and every `k : ℕ`. -/
theorem norm_addPertQ_le_exp_div_sin {θ : ℝ} (hsin : 0 < Real.sin θ) (d : ℕ → ℂ) (k : ℕ) :
    ‖addPertQ (2 * Real.cos θ) d k‖ ≤
      Real.exp (∑ j ∈ Finset.Icc 1 (k - 1), ‖d j‖ / Real.sin θ) / Real.sin θ := by
  cases k with
  | zero => simp only [addPertQ_zero, norm_zero]; positivity
  | succ m =>
    have hE : ∀ n : ℕ, 1 ≤ n →
        Real.sqrt (addPertEnergy θ d n) ≤
          Real.exp (∑ j ∈ Finset.Icc 1 (n - 1), ‖d j‖ / Real.sin θ) := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep := sqrt_addPertEnergy_succ_le hsin d (k := r + 1) (by omega)
        have h1e : 1 + ‖d (r + 1)‖ / Real.sin θ ≤ Real.exp (‖d (r + 1)‖ / Real.sin θ) := by
          linarith [Real.add_one_le_exp (‖d (r + 1)‖ / Real.sin θ)]
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext j; simp; omega
        have hsum_eq : ∑ j ∈ Finset.Icc 1 (r + 1 + 1 - 1), ‖d j‖ / Real.sin θ =
            ‖d (r + 1)‖ / Real.sin θ +
              ∑ j ∈ Finset.Icc 1 (r + 1 - 1), ‖d j‖ / Real.sin θ := by
          rw [show r + 1 + 1 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega, hIcc,
            Finset.sum_insert (by simp)]
        calc
          Real.sqrt (addPertEnergy θ d (r + 1 + 1))
            ≤ (1 + ‖d (r + 1)‖ / Real.sin θ) * Real.sqrt (addPertEnergy θ d (r + 1)) := hstep
          _ ≤ Real.exp (‖d (r + 1)‖ / Real.sin θ) *
                Real.exp (∑ j ∈ Finset.Icc 1 (r + 1 - 1), ‖d j‖ / Real.sin θ) :=
              mul_le_mul h1e (ih (by omega)) (Real.sqrt_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (∑ j ∈ Finset.Icc 1 (r + 1 + 1 - 1), ‖d j‖ / Real.sin θ) := by
              rw [← Real.exp_add, hsum_eq]
    have hsin_le : ‖addPertQ (2 * Real.cos θ) d (m + 1)‖ * Real.sin θ ≤
        Real.sqrt (addPertEnergy θ d (m + 1)) := by
      have hsq : (‖addPertQ (2 * Real.cos θ) d (m + 1)‖ * Real.sin θ) ^ 2 ≤
          addPertEnergy θ d (m + 1) := by
        rw [addPertEnergy_def]
        have hterm : ‖addPertQ (2 * Real.cos θ) d (m + 1) * Real.sin θ‖ =
            ‖addPertQ (2 * Real.cos θ) d (m + 1)‖ * Real.sin θ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsin.le]
        rw [hterm]; exact le_add_of_nonneg_right (sq_nonneg _)
      exact Real.le_sqrt_of_sq_le hsq
    exact (le_div_iff₀ hsin).mpr (hsin_le.trans (hE (m + 1) (by omega)))

/-- Linear-in-`N` uniform bound on `‖addPertQ (2 * cos (π / N)) d k‖` when
`‖d j‖ ≤ C / (N : ℝ) ^ (2 + δ)` (`δ ≥ 0`, `k ≤ N + 1`, `N ≥ 2`). -/
theorem norm_addPertQ_le_C_mul_N {N : ℕ} (hN : 2 ≤ N) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (d : ℕ → ℂ) (hd : ∀ j ∈ Finset.Icc 1 N, ‖d j‖ ≤ C / (N : ℝ) ^ (2 + δ))
    {k : ℕ} (hk : k ≤ N + 1) :
    ‖addPertQ (2 * Real.cos (Real.pi / N)) d k‖ ≤ (Real.exp (C / 2) / 2) * N := by
  have hsin_pos := sin_pi_div_pos hN
  have hJ := two_div_le_sin_pi_div hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hpow : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ (2 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsum : ∑ j ∈ Finset.Icc 1 (k - 1), ‖d j‖ / Real.sin (Real.pi / N) ≤ C / 2 := by
    have hsub : Finset.Icc 1 (k - 1) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega)
    calc
      ∑ j ∈ Finset.Icc 1 (k - 1), ‖d j‖ / Real.sin (Real.pi / N)
        ≤ ∑ j ∈ Finset.Icc 1 (k - 1), (C / (N : ℝ) ^ (2 + δ)) / ((2 : ℝ) / N) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact div_le_div₀ (by positivity) (hd j (hsub hj)) (by positivity) hJ
      _ ≤ ∑ j ∈ Finset.Icc 1 (k - 1), (C / (N : ℝ) ^ 2) / ((2 : ℝ) / N) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [← Real.rpow_two (N : ℝ)]
          exact div_le_div_of_nonneg_left hC (by positivity) hpow
      _ = ((Finset.Icc 1 (k - 1)).card : ℝ) * (C / (2 * N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 1; field_simp [hNpos.ne']
      _ ≤ (N : ℝ) * (C / (2 * N)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.Icc 1 (k - 1)).card ≤ N := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = C / 2 := by field_simp [hNpos.ne']
  have hinv_sin : 1 / Real.sin (Real.pi / N) ≤ (N : ℝ) / 2 := by
    simpa using one_div_le_one_div_of_le (by positivity) hJ
  calc
    ‖addPertQ (2 * Real.cos (Real.pi / N)) d k‖
      ≤ Real.exp (∑ j ∈ Finset.Icc 1 (k - 1), ‖d j‖ / Real.sin (Real.pi / N)) /
          Real.sin (Real.pi / N) := norm_addPertQ_le_exp_div_sin hsin_pos d k
    _ ≤ Real.exp (C / 2) * (1 / Real.sin (Real.pi / N)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hsum) hsin_pos.le
    _ ≤ Real.exp (C / 2) * ((N : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hinv_sin (Real.exp_nonneg _)
    _ = (Real.exp (C / 2) / 2) * N := by ring

/-- For `|d j| ≤ C / N^(2 + δ)` with `δ > 0`, `|realPertQ (2 * cos (π / N)) d k| ≤ N`
for all `k ≤ N + 1` and sufficiently large `N`. -/
theorem abs_realPertQ_le_N_of_rpow_bound {C δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (d : ℕ → ℝ),
      (∀ j ∈ Finset.Icc 1 N, |d j| ≤ C / (N : ℝ) ^ (2 + δ)) →
      ∀ k ≤ N + 1, |realPertQ (2 * Real.cos (Real.pi / N)) d k| ≤ N := by
  have hpow_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hC1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ max 0 C / (2 * (N : ℝ) ^ δ) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop 2, hpow_atTop.eventually_ge_atTop (max 0 C)] with N hN2 hNp
    refine ⟨hN2, ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hpow_pos : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos (by linarith) δ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  filter_upwards [hC1] with N ⟨hN2, hCN⟩ d hd k hk
  have hsin_pos := sin_pi_div_pos hN2
  have hJ := two_div_le_sin_pi_div hN2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  have hpow_split : (N : ℝ) ^ (2 + δ) = (N : ℝ) ^ (2 : ℕ) * (N : ℝ) ^ δ := by
    rw [Real.rpow_add hNpos, Real.rpow_two]
  have hsum : ∑ j ∈ Finset.Icc 1 (k - 1), ‖(d j : ℂ)‖ / Real.sin (Real.pi / N) ≤ 1 / 2 := by
    have hsub : Finset.Icc 1 (k - 1) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega)
    calc
      ∑ j ∈ Finset.Icc 1 (k - 1), ‖(d j : ℂ)‖ / Real.sin (Real.pi / N)
        ≤ ∑ j ∈ Finset.Icc 1 (k - 1), (C / (N : ℝ) ^ (2 + δ)) / ((2 : ℝ) / N) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact div_le_div₀ (le_trans (abs_nonneg _) (hd j (hsub hj)))
            (hd j (hsub hj)) (by positivity) hJ
      _ ≤ ∑ j ∈ Finset.Icc 1 (k - 1), (max 0 C / (N : ℝ) ^ (2 + δ)) / ((2 : ℝ) / N) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
      _ = ((Finset.Icc 1 (k - 1)).card : ℝ) * (max 0 C / (2 * (N : ℝ) * (N : ℝ) ^ δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hpow_split]; congr 1
          field_simp [hNpos.ne', hpow_pos.ne']
      _ ≤ (N : ℝ) * (max 0 C / (2 * (N : ℝ) * (N : ℝ) ^ δ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.Icc 1 (k - 1)).card ≤ N := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = max 0 C / (2 * (N : ℝ) ^ δ) := by field_simp [hNpos.ne', hpow_pos.ne']
      _ ≤ 1 / 2 := hCN
  have hinv_sin : 1 / Real.sin (Real.pi / N) ≤ (N : ℝ) / 2 := by
    simpa using one_div_le_one_div_of_le (by positivity) hJ
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hnorm_q : ‖addPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ (d j : ℂ)) k‖ ≤ N := by
    calc
      ‖addPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ (d j : ℂ)) k‖
        ≤ Real.exp (∑ j ∈ Finset.Icc 1 (k - 1), ‖(d j : ℂ)‖ / Real.sin (Real.pi / N)) /
            Real.sin (Real.pi / N) := norm_addPertQ_le_exp_div_sin hsin_pos _ k
      _ ≤ Real.exp (1 / 2 : ℝ) * (1 / Real.sin (Real.pi / N)) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hsum) hsin_pos.le
      _ ≤ 2 * ((N : ℝ) / 2) := mul_le_mul hexp_half hinv_sin (by positivity) (by positivity)
      _ = N := by ring
  have hq_cast : (realPertQ (2 * Real.cos (Real.pi / N)) d k : ℂ) =
      addPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ (d j : ℂ)) k := by
    have hx : ((2 * Real.cos (Real.pi / N) : ℝ) : ℂ) = 2 * Real.cos (Real.pi / N) := by
      push_cast; rfl
    rw [← hx, realPertQ_ofReal]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hq_cast]
  exact hnorm_q

end Papers.arxiv_2601_16311

end
