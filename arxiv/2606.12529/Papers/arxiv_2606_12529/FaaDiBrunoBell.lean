module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v1), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.Defs
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

/-!
# Leading WKB Quantization, Faà di Bruno Formula, and Exponential Bell Identities

Formalization of Section 4.4 and Appendix E.1 of `arXiv:2606.12529v1` under standard Lean axioms:

1. **Section 4.4 (`wkbNu`, `wkbLeadingOmega1`)**: nonvanishing `wkbNu ≠ 0`, exact evaluation
   `wkbNu = √π Γ(5/4) / Γ(7/4)`, and leading-order quantization identities
   `(-2 * wkbLeadingOmega1 N) ^ (3 / 4 : ℂ) * wkbNu = 2 π i (N + 1 / 2)` and
   `-((2 π i (N + 1 / 2) / wkbNu) ^ (4 / 3 : ℂ)) / 2 = wkbLeadingOmega1 N`.
2. **Appendix E.1 (`PowerSeries` Faà di Bruno & Bell recurrences)**: formal normalized derivative
   `seriesD`, Faà di Bruno formula `faa_di_bruno_coeff_subst` for `g.subst f`
   (`constantCoeff f = 0`), partial Bell recurrence with exact upper bound `n - k`, corrected
   complete Bell recurrence, exponential composition `exp_subst_eq_completeBellSeries`, and
   fractional power expansion `seriesD_seriesPow_four_thirds` via `PowerSeries.binomialSeries`.

## Source correspondence

- `article.tex` (`arXiv:2606.12529v1`): `\label{s1}`,
  `\label{EPowerExp}`.

## Formalization notes

- Appendix E.1 writes `f_i` instead of `f_{i+1}` (and truncates the LHS arguments at `n! f_n`
  instead of `(n+1)! f_{n+1}`) in the complete Bell recurrence.
-/

namespace Papers.arxiv_2606_12529

open Complex Polynomial Finset
open scoped Real

public section

/-! ### Section 4.4: Leading WKB period constant and quantization identity -/

/-- Exact value `Γ(3/2) = π^{1/2} / 2`. -/
theorem complex_gamma_three_halves :
    Complex.Gamma (3 / 2 : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) / 2 := by
  have hhalf : (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 := by norm_num
  rw [hhalf, Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num), Complex.Gamma_one_half_eq]
  ring

/-- Exact Gamma shift `Γ(1/4) = 4 Γ(5/4)`. -/
theorem complex_gamma_one_fourth :
    Complex.Gamma (1 / 4 : ℂ) = 4 * Complex.Gamma (5 / 4 : ℂ) := by
  have hq : (5 / 4 : ℂ) = (1 / 4 : ℂ) + 1 := by norm_num
  rw [hq, Complex.Gamma_add_one (1 / 4 : ℂ) (by norm_num)]
  ring

/-- Expression of the leading WKB period constant `wkbNu` in terms of `π^{1/2}`, `Γ(5/4)`, and
`Γ(7/4)`. -/
theorem wkbNu_eq_pi_gamma :
    wkbNu =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (5 / 4 : ℂ) / Complex.Gamma (7 / 4 : ℂ) := by
  rw [wkbNu_def, complex_gamma_one_fourth, complex_gamma_three_halves]
  ring

private noncomputable def wkbNuReal : ℝ :=
  Real.sqrt Real.pi * Real.Gamma (5 / 4 : ℝ) / Real.Gamma (7 / 4 : ℝ)

private theorem wkbNuReal_pos : 0 < wkbNuReal := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hg5 : 0 < Real.Gamma (5 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg7 : 0 < Real.Gamma (7 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  exact div_pos (mul_pos hpi hg5) hg7

private theorem wkbNu_eq_ofReal_wkbNuReal : wkbNu = (wkbNuReal : ℂ) := by
  rw [wkbNu_eq_pi_gamma, wkbNuReal]
  have hsqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_nonneg, ← Real.sqrt_eq_rpow]
  have hg5 : Complex.Gamma (5 / 4 : ℂ) = (Real.Gamma (5 / 4 : ℝ) : ℂ) := by
    simpa [show ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) by norm_num] using
      Complex.Gamma_ofReal (5 / 4 : ℝ)
  have hg7 : Complex.Gamma (7 / 4 : ℂ) = (Real.Gamma (7 / 4 : ℝ) : ℂ) := by
    simpa [show ((7 / 4 : ℝ) : ℂ) = (7 / 4 : ℂ) by norm_num] using
      Complex.Gamma_ofReal (7 / 4 : ℝ)
  push_cast [hsqrt, hg5, hg7]
  rfl

/-- Nonvanishing of the leading WKB period constant `wkbNu`. -/
theorem wkbNu_ne_zero : wkbNu ≠ 0 := by
  rw [wkbNu_eq_ofReal_wkbNuReal]
  exact Complex.ofReal_ne_zero.mpr wkbNuReal_pos.ne'

private noncomputable def wkbLeadingRadReal (N : ℕ) : ℝ :=
  (Real.sqrt Real.pi * Real.Gamma (7 / 4 : ℝ) / Real.Gamma (5 / 4 : ℝ)) * (2 * (N : ℝ) + 1)

private theorem wkbLeadingRadReal_pos (N : ℕ) : 0 < wkbLeadingRadReal N := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hg7 : 0 < Real.Gamma (7 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg5 : 0 < Real.Gamma (5 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hN : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  exact mul_pos (div_pos (mul_pos hpi hg7) hg5) hN

private theorem wkbLeadingRadReal_mul_wkbNuReal (N : ℕ) :
    wkbLeadingRadReal N * wkbNuReal = 2 * Real.pi * ((N : ℝ) + 1 / 2) := by
  rw [wkbLeadingRadReal, wkbNuReal]
  have hg5 : Real.Gamma (5 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg7 : Real.Gamma (7 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_nonneg
  calc
    Real.sqrt Real.pi * Real.Gamma (7 / 4) / Real.Gamma (5 / 4) * (2 * (N : ℝ) + 1) *
        (Real.sqrt Real.pi * Real.Gamma (5 / 4) / Real.Gamma (7 / 4))
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.Gamma (7 / 4) / Real.Gamma (7 / 4)) *
          (Real.Gamma (5 / 4) / Real.Gamma (5 / 4)) * (2 * (N : ℝ) + 1) := by ring
    _ = Real.pi * 1 * 1 * (2 * (N : ℝ) + 1) := by rw [hsq, div_self hg7, div_self hg5]
    _ = 2 * Real.pi * ((N : ℝ) + 1 / 2) := by ring

private theorem wkbLeadingRadReal_cast (N : ℕ) :
    (wkbLeadingRadReal N : ℂ) =
      ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (7 / 4 : ℂ) / Complex.Gamma (5 / 4 : ℂ)) *
        (2 * (N : ℂ) + 1) := by
  have hsqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_nonneg, ← Real.sqrt_eq_rpow]
  have hg5 : Complex.Gamma (5 / 4 : ℂ) = (Real.Gamma (5 / 4 : ℝ) : ℂ) := by
    simpa [show ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) by norm_num] using
      Complex.Gamma_ofReal (5 / 4 : ℝ)
  have hg7 : Complex.Gamma (7 / 4 : ℂ) = (Real.Gamma (7 / 4 : ℝ) : ℂ) := by
    simpa [show ((7 / 4 : ℝ) : ℂ) = (7 / 4 : ℂ) by norm_num] using
      Complex.Gamma_ofReal (7 / 4 : ℝ)
  rw [wkbLeadingRadReal, hsqrt, hg5, hg7]
  push_cast
  rfl

private theorem cpow_ofReal_mul_exp_I (r : ℝ) (hr : 0 < r) (θ : ℝ)
    (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) (w : ℂ) :
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ w =
      Complex.exp ((Real.log r : ℂ) * w + Complex.I * (θ : ℂ) * w) := by
  have hne : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log_ofReal_mul hr (Complex.exp_ne_zero _),
    Complex.log_exp]
  · ring_nf
  · simpa using hθ1
  · simpa using hθ2

/-- Exact leading-order quantization identity relating `wkbLeadingOmega1 N` and `wkbNu`:
`(-2 * wkbLeadingOmega1 N) ^ (3 / 4 : ℂ) * wkbNu = 2 π i (N + 1/2)`. -/
theorem leading_quantization_wkbLeadingOmega1 (N : ℕ) :
    (-2 * wkbLeadingOmega1 N) ^ (3 / 4 : ℂ) * wkbNu =
      2 * Real.pi * Complex.I * ((N : ℂ) + 1 / 2) := by
  have hRN : 0 < wkbLeadingRadReal N := wkbLeadingRadReal_pos N
  have hpow : 0 < wkbLeadingRadReal N ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hRN (4 / 3)
  have hbase : -2 * wkbLeadingOmega1 N =
      ((wkbLeadingRadReal N ^ (4 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
    rw [wkbLeadingOmega1_def]
    dsimp only
    rw [← wkbLeadingRadReal_cast N,
      show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hRN.le]
    have hexp : -Complex.exp (-Complex.I * (Real.pi : ℂ) / 3) =
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
      have hneg : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
        simpa [mul_comm] using Complex.exp_pi_mul_I.symm
      calc
        -Complex.exp (-Complex.I * (Real.pi : ℂ) / 3)
          = (-1 : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) / 3) := by ring
        _ = Complex.exp (Complex.I * (Real.pi : ℂ)) *
              Complex.exp (-Complex.I * (Real.pi : ℂ) / 3) := by rw [hneg]
        _ = Complex.exp (Complex.I * (Real.pi : ℂ) + -Complex.I * (Real.pi : ℂ) / 3) := by
              rw [← Complex.exp_add]
        _ = Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
              congr 1; push_cast; ring
    calc
      -2 * (Complex.exp (-Complex.I * (Real.pi : ℂ) / 3) / 2 *
          ((wkbLeadingRadReal N ^ (4 / 3 : ℝ) : ℝ) : ℂ))
        = ((wkbLeadingRadReal N ^ (4 / 3 : ℝ) : ℝ) : ℂ) *
            (-Complex.exp (-Complex.I * (Real.pi : ℂ) / 3)) := by ring
      _ = ((wkbLeadingRadReal N ^ (4 / 3 : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by rw [hexp]
  rw [hbase, cpow_ofReal_mul_exp_I _ hpow (2 * Real.pi / 3) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (3 / 4 : ℂ)]
  have hexp1 : Complex.exp ((Real.log (wkbLeadingRadReal N ^ (4 / 3 : ℝ)) : ℂ) * (3 / 4 : ℂ) +
      Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * (3 / 4 : ℂ)) =
      (wkbLeadingRadReal N : ℂ) * Complex.I := by
    rw [Complex.exp_add, Real.log_rpow hRN, Complex.ofReal_mul,
      show ((4 / 3 : ℝ) : ℂ) * (Real.log (wkbLeadingRadReal N) : ℂ) * (3 / 4 : ℂ) =
        (Real.log (wkbLeadingRadReal N) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_log hRN,
      show Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * (3 / 4 : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  rw [hexp1, wkbNu_eq_ofReal_wkbNuReal]
  have hmul : (wkbLeadingRadReal N : ℂ) * Complex.I * (wkbNuReal : ℂ) =
      ((wkbLeadingRadReal N * wkbNuReal : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, wkbLeadingRadReal_mul_wkbNuReal N]
  push_cast
  ring

/-- Inverse leading-order identity showing `wkbLeadingOmega1 N = -ℰ_0^{4/3} / 2` where
`ℰ_0 = 2 π i (N + 1 / 2) / wkbNu`. -/
theorem neg_half_cpow_leading_quantization (N : ℕ) :
    -((2 * Real.pi * Complex.I * ((N : ℂ) + 1 / 2) / wkbNu) ^ (4 / 3 : ℂ)) / 2 =
      wkbLeadingOmega1 N := by
  have hRN : 0 < wkbLeadingRadReal N := wkbLeadingRadReal_pos N
  have harg : 2 * Real.pi * Complex.I * ((N : ℂ) + 1 / 2) / wkbNu =
      (wkbLeadingRadReal N : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    rw [wkbNu_eq_ofReal_wkbNuReal]
    have hmul : (wkbLeadingRadReal N : ℂ) * (wkbNuReal : ℂ) =
        (2 * Real.pi * ((N : ℝ) + 1 / 2) : ℝ) := by
      rw [← Complex.ofReal_mul, wkbLeadingRadReal_mul_wkbNuReal N]
    have hexpi : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      simpa [mul_comm] using Complex.exp_pi_div_two_mul_I
    rw [hexpi]
    have hnuR : (wkbNuReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr wkbNuReal_pos.ne'
    apply (div_eq_iff hnuR).mpr
    calc
      2 * (Real.pi : ℂ) * Complex.I * ((N : ℂ) + 1 / 2)
        = ((2 * Real.pi * ((N : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = ((wkbLeadingRadReal N : ℂ) * (wkbNuReal : ℂ)) * Complex.I := by rw [hmul]
      _ = (wkbLeadingRadReal N : ℂ) * Complex.I * (wkbNuReal : ℂ) := by ring
  rw [harg, cpow_ofReal_mul_exp_I _ hRN (Real.pi / 2) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (4 / 3 : ℂ)]
  have hexp : Complex.exp ((Real.log (wkbLeadingRadReal N) : ℂ) * (4 / 3 : ℂ) +
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (4 / 3 : ℂ)) =
      ((wkbLeadingRadReal N ^ (4 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
    rw [Complex.exp_add, Real.rpow_def_of_pos hRN, Complex.ofReal_exp]
    congr 2
    · push_cast; ring
    · push_cast; ring
  rw [hexp, wkbLeadingOmega1_def]
  dsimp only
  rw [← wkbLeadingRadReal_cast N,
    show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hRN.le]
  have hexpneg : -Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (Real.pi : ℂ) / 3) := by
    have hneg : (-1 : ℂ) = Complex.exp (-Complex.I * (Real.pi : ℂ)) := by
      simpa [mul_comm] using Complex.exp_neg_pi_mul_I.symm
    calc
      -Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))
        = (-1 : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by ring
      _ = Complex.exp (-Complex.I * (Real.pi : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by rw [hneg]
      _ = Complex.exp (-Complex.I * (Real.pi : ℂ) +
            Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by rw [← Complex.exp_add]
      _ = Complex.exp (-Complex.I * (Real.pi : ℂ) / 3) := by
            congr 1; push_cast; ring
  linear_combination ((wkbLeadingRadReal N ^ (4 / 3 : ℝ) : ℝ) : ℂ) / 2 * hexpneg

/-! ### Appendix E.1: Faà di Bruno formula and Bell polynomial identities on `PowerSeries ℂ` -/

/-- Formal normalized derivative operator `D_l F = (1 / l!) (d^l F / dX^l)|_{X=0}` on
`PowerSeries ℂ`. -/
noncomputable def seriesD (l : ℕ) (F : PowerSeries ℂ) : ℂ :=
  ((l.factorial : ℂ)⁻¹) * PowerSeries.constantCoeff ((PowerSeries.derivative (R := ℂ))^[l] F)

theorem seriesD_def :
    seriesD = fun l F ↦ ((l.factorial : ℂ)⁻¹) *
      PowerSeries.constantCoeff ((PowerSeries.derivative (R := ℂ))^[l] F) := by
  rfl

@[simp]
theorem seriesD_eq_coeff (l : ℕ) (F : PowerSeries ℂ) :
    seriesD l F = PowerSeries.coeff l F := by
  rw [seriesD_def]
  dsimp only
  rw [PowerSeries.constantCoeff_iterate_derivative]
  have hl : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp

/-- Any formal series `f : PowerSeries ℂ` with `constantCoeff f = 0` is the exponential
generating series of `j ↦ j! * coeff j f`. -/
theorem eq_expGenSeries_of_constantCoeff_zero {f : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 0) :
    f = PowerSeries.expGenSeries (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j f) := by
  ext m
  cases m with
  | zero =>
    rw [PowerSeries.coeff_expGenSeries_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  | succ m =>
    rw [PowerSeries.coeff_expGenSeries_succ]
    simp only [map_inv₀, map_natCast]
    have hm : ((m + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    field_simp

/-- Constant term of `g.subst f` when `constantCoeff f = 0`. -/
theorem coeff_subst_zero_of_constantCoeff_zero {g f : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.coeff 0 (g.subst f) = PowerSeries.constantCoeff g := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (R := ℂ) (S := ℂ)
    (a := f) hf g
  rw [Algebra.algebraMap_self_apply] at h
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h

/-- Faà di Bruno formula on `PowerSeries ℂ`: for `constantCoeff f = 0` and
`n ≥ 1`, `[X^n] g(f(X)) = (1 / n!) ∑_{k=1}^n g_k k! B_{n,k}(f_1, 2! f_2, ..., n! f_n)`. -/
theorem faa_di_bruno_coeff_subst {g f : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 0) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (g.subst f) =
      (1 / (n.factorial : ℂ)) *
        ∑ k ∈ Finset.Icc 1 n,
          PowerSeries.coeff k g * (k.factorial : ℂ) *
            Combinatorics.incompleteBellPoly n k
              (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j f) := by
  let x : ℕ → ℂ := fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j f
  have hfx : f = PowerSeries.expGenSeries x := eq_expGenSeries_of_constantCoeff_zero hf
  conv_lhs =>
    rw [hfx, PowerSeries.coeff_subst_eq_sum_range _ (PowerSeries.constantCoeff_expGenSeries x) n]
  have hterm : ∀ k : ℕ,
      PowerSeries.coeff k g • PowerSeries.coeff n ((PowerSeries.expGenSeries x) ^ k) =
        (1 / (n.factorial : ℂ)) *
          (PowerSeries.coeff k g * (k.factorial : ℂ) * Combinatorics.incompleteBellPoly n k x) := by
    intro k
    have hpow := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k x
    rw [PowerSeries.coeff_smul, smul_eq_mul] at hpow
    simp only [map_inv₀, map_natCast] at hpow
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hcoeff : PowerSeries.coeff n ((PowerSeries.expGenSeries x) ^ k) =
        ((n.factorial : ℂ)⁻¹) * (k.factorial : ℂ) * Combinatorics.incompleteBellPoly n k x := by
      calc
        PowerSeries.coeff n ((PowerSeries.expGenSeries x) ^ k)
          = (k.factorial : ℂ) * (((k.factorial : ℂ)⁻¹) *
              PowerSeries.coeff n ((PowerSeries.expGenSeries x) ^ k)) := by
              field_simp
        _ = (k.factorial : ℂ) * (((n.factorial : ℂ)⁻¹) *
              Combinatorics.incompleteBellPoly n k x) := by rw [hpow]
        _ = ((n.factorial : ℂ)⁻¹) * (k.factorial : ℂ) *
              Combinatorics.incompleteBellPoly n k x := by ring
    rw [smul_eq_mul, hcoeff]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)),
    Combinatorics.incompleteBellPoly_succ_zero, mul_zero, zero_add]
  rw [show Finset.Ico 1 (m + 1 + 1) = Finset.Icc 1 (m + 1) by ext k; simp]

/-- Congruence of `[X^n] g(a)` under agreement of coefficients of `a` and `b` up to degree `n`. -/
theorem coeff_subst_congr_trunc {g a b : PowerSeries ℂ}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0)
    {n : ℕ} (hab : ∀ m, m ≤ n → PowerSeries.coeff m a = PowerSeries.coeff m b) :
    PowerSeries.coeff n (g.subst a) = PowerSeries.coeff n (g.subst b) := by
  cases n with
  | zero =>
    rw [coeff_subst_zero_of_constantCoeff_zero ha, coeff_subst_zero_of_constantCoeff_zero hb]
  | succ n =>
    rw [faa_di_bruno_coeff_subst ha (Nat.succ_pos n),
      faa_di_bruno_coeff_subst hb (Nat.succ_pos n)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Combinatorics.incompleteBellPoly_congr fun j _ hjn ↦ ?_
    rw [hab j hjn]

/-- Partial exponential Bell polynomial recurrence `\label{PartialBellRecRel}` with the exact
upper index `n - k` (valid for all `n, k : ℕ`). -/
theorem incompleteBellPoly_succ_succ_range (n k : ℕ) (x : ℕ → ℂ) :
    Combinatorics.incompleteBellPoly (n + 1) (k + 1) x =
      ∑ i ∈ Finset.range (n - k + 1),
        (n.choose i : ℂ) * x (i + 1) * Combinatorics.incompleteBellPoly (n - i) k x := by
  rw [Combinatorics.incompleteBellPoly_succ_succ]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hinot ↦ ?_
  rw [Finset.mem_range] at hi hinot
  rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega), mul_zero]

/-- Complete exponential Bell polynomial recurrence (`\label{app:CompOfseries}`, using the
corrected shift `f_{i+1}` in place of the source typo `f_i`). -/
theorem completeBellPoly_succ_factorial_coeff (f : ℕ → ℂ) (n : ℕ) :
    Combinatorics.completeBellPoly (n + 1) (fun m ↦ (m.factorial : ℂ) * f m) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * (((i + 1).factorial : ℂ) * f (i + 1)) *
          Combinatorics.completeBellPoly (n - i) (fun m ↦ (m.factorial : ℂ) * f m) :=
  Combinatorics.completeBellPoly_succ_eq_sum_choose n (fun m ↦ (m.factorial : ℂ) * f m)

/-- Formal exponential Bell composition `exp(f(X)) = ∑ (B_n(1! f_1, ..., n! f_n) / n!) X^n` when
`constantCoeff f = 0`. -/
theorem exp_subst_eq_completeBellSeries {f : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 0) :
    (PowerSeries.exp ℂ).subst f =
      PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * PowerSeries.coeff m f) := by
  conv_lhs => rw [eq_expGenSeries_of_constantCoeff_zero hf]
  exact PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries _

/-- Formal fractional power `E ^ r = (binomialSeries ℂ r).subst (E - 1)` for a formal power
series `E` with `constantCoeff E = 1`. -/
noncomputable def seriesPow (r : ℂ) (E : PowerSeries ℂ) : PowerSeries ℂ :=
  (PowerSeries.binomialSeries ℂ r).subst (E - 1)

theorem seriesPow_def :
    seriesPow = fun r E ↦ (PowerSeries.binomialSeries ℂ r).subst (E - 1) := by
  rfl

theorem seriesPow_apply (r : ℂ) (E : PowerSeries ℂ) :
    seriesPow r E = (PowerSeries.binomialSeries ℂ r).subst (E - 1) := by
  rfl

@[simp]
theorem constantCoeff_seriesPow (r : ℂ) {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    PowerSeries.constantCoeff (seriesPow r E) = 1 := by
  rw [seriesPow_apply]
  have hsub0 : PowerSeries.constantCoeff (E - 1) = 0 := by simp [hE]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_subst_zero_of_constantCoeff_zero hsub0]
  simp

@[simp]
theorem seriesPow_zero (E : PowerSeries ℂ) : seriesPow 0 E = 1 := by
  rw [seriesPow_apply, PowerSeries.binomialSeries_zero, PowerSeries.subst_one]

/-- Multiplicativity `E^{r + s} = E^r * E^s` for formal fractional powers when
`constantCoeff E = 1`. -/
theorem seriesPow_add (r s : ℂ) {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    seriesPow (r + s) E = seriesPow r E * seriesPow s E := by
  have hsub : PowerSeries.HasSubst (E - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hE])
  rw [seriesPow_apply, seriesPow_apply, seriesPow_apply,
    PowerSeries.binomialSeries_add, PowerSeries.subst_mul hsub]

/-- Natural-number consistency `seriesPow (d : ℂ) E = E ^ d` when `constantCoeff E = 1`. -/
theorem seriesPow_natCast (d : ℕ) {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    seriesPow (d : ℂ) E = E ^ d := by
  have hsub : PowerSeries.HasSubst (E - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hE])
  have hcoe : (1 + PowerSeries.X : PowerSeries ℂ) ^ d =
      (((1 + Polynomial.X : Polynomial ℂ) ^ d : Polynomial ℂ) : PowerSeries ℂ) := by
    push_cast; rfl
  rw [seriesPow_apply, PowerSeries.binomialSeries_nat, hcoe, PowerSeries.subst_coe hsub]
  simp

/-- Cube identity `(E^{4/3})^3 = E^4` for formal fractional powers when `constantCoeff E = 1`. -/
theorem seriesPow_four_thirds_cube {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    seriesPow (4 / 3 : ℂ) E ^ 3 = E ^ 4 := by
  have h3 : (4 / 3 : ℂ) + (4 / 3 : ℂ) + (4 / 3 : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
  calc
    seriesPow (4 / 3 : ℂ) E ^ 3
      = seriesPow (4 / 3 : ℂ) E * seriesPow (4 / 3 : ℂ) E * seriesPow (4 / 3 : ℂ) E := by ring
    _ = seriesPow ((4 / 3 : ℂ) + (4 / 3 : ℂ) + (4 / 3 : ℂ)) E := by
        rw [← seriesPow_add _ _ hE, ← seriesPow_add _ _ hE]
    _ = E ^ 4 := by rw [h3, seriesPow_natCast 4 hE]

/-- Explicit Bell polynomial expansion of `D_l(E^{4k/3})` using
`PowerSeries.binomialSeries` and `PowerSeries.subst`. -/
theorem seriesD_seriesPow_four_thirds {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) (k l : ℕ) :
    seriesD l (seriesPow (4 * (k : ℂ) / 3) E) =
      (1 / (l.factorial : ℂ)) *
        ∑ p ∈ Finset.range (l + 1),
          Ring.choose (4 * (k : ℂ) / 3) p * (p.factorial : ℂ) *
            Combinatorics.incompleteBellPoly l p
              (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j E) := by
  rw [seriesD_eq_coeff, seriesPow_apply]
  have hsub0 : PowerSeries.constantCoeff (E - 1) = 0 := by simp [hE]
  cases l with
  | zero =>
    rw [coeff_subst_zero_of_constantCoeff_zero hsub0]
    simp
  | succ l =>
    rw [faa_di_bruno_coeff_subst hsub0 (Nat.succ_pos l)]
    congr 1
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (l + 1)),
      Combinatorics.incompleteBellPoly_succ_zero, mul_zero, zero_add]
    rw [show Finset.Ico 1 (l + 1 + 1) = Finset.Icc 1 (l + 1) by ext; simp]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
    congr 1
    refine Combinatorics.incompleteBellPoly_congr fun j hj1 _ ↦ ?_
    rw [map_sub, show PowerSeries.coeff j (1 : PowerSeries ℂ) = 0 from by
      simp [show j ≠ 0 by omega], sub_zero]

end

end Papers.arxiv_2606_12529
