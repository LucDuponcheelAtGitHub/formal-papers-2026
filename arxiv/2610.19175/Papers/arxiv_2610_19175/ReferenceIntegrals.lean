/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Even and Odd Integer Values
of the Secondary Zeta Function", arXiv:2610.19175v1, https://arxiv.org/abs/2610.19175v1.
Copyright (c) 2026 Artur Kawalec, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Papers.arxiv_2610_19175.Defs
public import Papers.arxiv_2610_19175.IntegralFormulas
public import Papers.arxiv_2610_19175.ReferenceValues

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Integrated Reference Formulas for $Z(2)$ through $Z(7)$

This module combines the general even and odd integral representations of
`Papers.arxiv_2610_19175.IntegralFormulas` with the explicit operator and logarithmic
$\xi$-derivative expansions of `Papers.arxiv_2610_19175.ReferenceValues` to obtain all
integrated reference formulas for $Z(2)$ through $Z(7)$ in Sections 3, 5, and 6 of Artur
Kawalec, *Even and Odd Integer Values of the Secondary Zeta Function* (`arXiv:2610.19175v1`).
All `*_of_rh` conditional companions are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), while the unconditionalized headline theorems discharge
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.

## Main declarations

* `secondaryZetaReal_two_referenceintegral`, `secondaryZetaReal_two_ordinaryxi`:
  convergent derivative and ordinary-$\xi$ integral formulas for $Z(2)$.
* `secondaryZetaReal_three_remainder`, `secondaryZetaReal_three_xi`,
  `secondaryZetaReal_three_derivative`, `secondaryZetaReal_three_ordinaryxi`:
  remainder, direct-$\xi$, derivative, and ordinary-$\xi$ integral formulas for $Z(3)$.
* `secondaryZetaReal_four_referenceintegral`, `secondaryZetaReal_four_ordinaryxi`:
  convergent derivative and ordinary-$\xi$ integral formulas for $Z(4)$.
* `secondaryZetaReal_five_remainder`, `secondaryZetaReal_five_xi`,
  `secondaryZetaReal_five_derivative`, `secondaryZetaReal_five_ordinaryxi`:
  remainder, direct-$\xi$, derivative, and ordinary-$\xi$ integral formulas for $Z(5)$.
* `secondaryZetaReal_six_referenceintegral`, `secondaryZetaReal_six_ordinaryxi`:
  convergent derivative and ordinary-$\xi$ integral formulas for $Z(6)$.
* `secondaryZetaReal_seven_remainder`, `secondaryZetaReal_seven_xi`,
  `secondaryZetaReal_seven_derivative`, `secondaryZetaReal_seven_ordinaryxi`:
  remainder, direct-$\xi$, derivative, and ordinary-$\xi$ integral formulas for $Z(7)$.

## Source correspondence

* `even_odd_secondary_zeta_values_final.tex`:
  * `\label{eq:Z2evenintegral}`, `\label{eq:Z2referenceintegral}`:
    `secondaryZetaReal_two_referenceintegral`
  * `\label{eq:Z2ordinaryxi}`: `secondaryZetaReal_two_ordinaryxi`
  * `\label{eq:Z3remainder}`: `secondaryZetaReal_three_remainder`
  * `\label{eq:Z3xi}`: `secondaryZetaReal_three_xi`
  * `\label{eq:Z3quick}`, `\label{eq:Z3derivative}`: `secondaryZetaReal_three_derivative`
  * `\label{eq:Z3ordinaryxi}`: `secondaryZetaReal_three_ordinaryxi`
  * `\label{eq:Z4evenintegral}`, `\label{eq:Z4referenceintegral}`:
    `secondaryZetaReal_four_referenceintegral`
  * `\label{eq:Z4ordinaryxi}`: `secondaryZetaReal_four_ordinaryxi`
  * `\label{eq:Z5remainder}`: `secondaryZetaReal_five_remainder`
  * `\label{eq:Z5xi}`: `secondaryZetaReal_five_xi`
  * `\label{eq:Z5quick}`, `\label{eq:Z5derivative}`: `secondaryZetaReal_five_derivative`
  * `\label{eq:Z5ordinaryxi}`: `secondaryZetaReal_five_ordinaryxi`
  * `\label{eq:Z6evenintegral}`, `\label{eq:Z6referenceintegral}`:
    `secondaryZetaReal_six_referenceintegral`
  * `\label{eq:Z6ordinaryxi}`: `secondaryZetaReal_six_ordinaryxi`
  * `\label{eq:Z7remainder}`: `secondaryZetaReal_seven_remainder`
  * `\label{eq:Z7xi}`: `secondaryZetaReal_seven_xi`
  * `\label{eq:Z7quick}`, `\label{eq:Z7derivative}`: `secondaryZetaReal_seven_derivative`
  * `\label{eq:Z7ordinaryxi}`: `secondaryZetaReal_seven_ordinaryxi`

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Real Set

namespace Papers.arxiv_2610_19175

private lemma const_mul_setIntegral_Ioi_eq {c₁ c₂ : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Ioi (0 : ℝ), c₁ * f x = c₂ * g x) :
    c₁ * ∫ x in Ioi (0 : ℝ), f x = c₂ * ∫ x in Ioi (0 : ℝ), g x := by
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_Ioi (α := ℝ)) hfg

/-! ### 1. Reference integral formulas for $Z(2)$ -/

/-- Convergent derivative integral formula `\label{eq:Z2evenintegral}` /
`\label{eq:Z2referenceintegral}` for $Z(2)$ (explicit RH hypothesis form):
$Z(2) = \frac{1}{2}\int_0^\infty \left(\frac{L'(x)}{x^2} - \frac{L''(x)}{x}\right)\,\mathrm{d}x$. -/
theorem secondaryZetaReal_two_referenceintegral_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 2 =
      1 / 2 * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 1 centeredLogXi x / x ^ 2 - iteratedDeriv 2 centeredLogXi x / x) := by
  have h := secondaryZetaReal_two_mul_eq_integral_annihilatingOp_of_rh hRH (k := 1) le_rfl
  norm_num only at h
  rw [h]
  refine const_mul_setIntegral_Ioi_eq fun x hx ↦ ?_
  convert Z2_integrand_eq (mem_Ioi.mp hx).ne' using 1
  norm_num

/-- Convergent derivative integral formula `\label{eq:Z2evenintegral}` /
`\label{eq:Z2referenceintegral}` for $Z(2)$:
$Z(2) = \frac{1}{2}\int_0^\infty \left(\frac{L'(x)}{x^2} - \frac{L''(x)}{x}\right)\,\mathrm{d}x$
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_referenceintegral :
    secondaryZetaReal 2 =
      1 / 2 * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 1 centeredLogXi x / x ^ 2 - iteratedDeriv 2 centeredLogXi x / x) :=
  secondaryZetaReal_two_referenceintegral_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Ordinary-$\xi$ integral formula `\label{eq:Z2ordinaryxi}` for $Z(2)$ (explicit RH hypothesis
form). -/
theorem secondaryZetaReal_two_ordinaryxi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 2 =
      1 / 2 * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 2 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2)) := by
  rw [secondaryZetaReal_two_referenceintegral_of_rh hRH]
  exact const_mul_setIntegral_Ioi_eq fun x hx ↦ Z2_ordinaryxi_integrand_eq (mem_Ioi.mp hx).ne'

/-- Ordinary-$\xi$ integral formula `\label{eq:Z2ordinaryxi}` for $Z(2)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_ordinaryxi :
    secondaryZetaReal 2 =
      1 / 2 * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 2 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2)) :=
  secondaryZetaReal_two_ordinaryxi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-! ### 2. Reference integral formulas for $Z(3)$ -/

/-- Remainder integral formula `\label{eq:Z3remainder}` for $Z(3)$ (explicit RH hypothesis form):
$Z(3) = \frac{3}{\pi}\int_0^\infty \frac{Z(2) x^2 - L(x)}{x^4}\,\mathrm{d}x$. -/
theorem secondaryZetaReal_three_remainder_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 3 =
      3 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((secondaryZetaReal 2 * x ^ 2 - centeredLogXi x) / x ^ 4) := by
  have h := secondaryZetaReal_two_mul_add_one_eq_remainder_integral_of_rh hRH (k := 1) le_rfl
  norm_num only at h
  rw [h]
  refine const_mul_setIntegral_Ioi_eq fun x _ ↦ ?_
  convert Z3_remainder_integrand_eq x using 1
  norm_num

/-- Remainder integral formula `\label{eq:Z3remainder}` for $Z(3)$:
$Z(3) = \frac{3}{\pi}\int_0^\infty \frac{Z(2) x^2 - L(x)}{x^4}\,\mathrm{d}x$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_three_remainder :
    secondaryZetaReal 3 =
      3 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((secondaryZetaReal 2 * x ^ 2 - centeredLogXi x) / x ^ 4) :=
  secondaryZetaReal_three_remainder_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Direct $\xi$-function integral formula `\label{eq:Z3xi}` for $Z(3)$ (explicit RH hypothesis
form). -/
theorem secondaryZetaReal_three_xi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 3 =
      3 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((secondaryZetaReal 2 * x ^ 2 -
          Real.log ((riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re)) / x ^ 4) := by
  rw [secondaryZetaReal_three_remainder_of_rh hRH]
  exact const_mul_setIntegral_Ioi_eq fun x _ ↦ Z3_xi_integrand_eq x

/-- Direct $\xi$-function integral formula `\label{eq:Z3xi}` for $Z(3)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_three_xi :
    secondaryZetaReal 3 =
      3 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((secondaryZetaReal 2 * x ^ 2 -
          Real.log ((riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re)) / x ^ 4) :=
  secondaryZetaReal_three_xi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Expanded operator integral formula `\label{eq:Z3quick}` / `\label{eq:Z3derivative}`
for $Z(3)$ (explicit RH hypothesis form):
$Z(3) = \frac{1}{\pi}\int_0^\infty \left(\frac{L'(x)}{x^3} - \frac{L''(x)}{x^2}\right)
\,\mathrm{d}x$. -/
theorem secondaryZetaReal_three_derivative_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 3 =
      1 / Real.pi * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 1 centeredLogXi x / x ^ 3 - iteratedDeriv 2 centeredLogXi x / x ^ 2) := by
  have h :=
    secondaryZetaReal_two_mul_add_one_eq_integral_annihilatingOp_of_rh hRH (k := 1) le_rfl
  norm_num only at h
  rw [h]
  refine const_mul_setIntegral_Ioi_eq fun x hx ↦ ?_
  convert Z3_derivative_integrand_eq (mem_Ioi.mp hx).ne' using 1
  norm_num

/-- Expanded operator integral formula `\label{eq:Z3quick}` / `\label{eq:Z3derivative}`
for $Z(3)$:
$Z(3) = \frac{1}{\pi}\int_0^\infty \left(\frac{L'(x)}{x^3} - \frac{L''(x)}{x^2}\right)
\,\mathrm{d}x$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_three_derivative :
    secondaryZetaReal 3 =
      1 / Real.pi * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 1 centeredLogXi x / x ^ 3 - iteratedDeriv 2 centeredLogXi x / x ^ 2) :=
  secondaryZetaReal_three_derivative_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Ordinary-$\xi$ integral formula `\label{eq:Z3ordinaryxi}` for $Z(3)$ (explicit RH hypothesis
form). -/
theorem secondaryZetaReal_three_ordinaryxi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 3 =
      1 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 2 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 2 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2)) := by
  rw [secondaryZetaReal_three_derivative_of_rh hRH]
  exact const_mul_setIntegral_Ioi_eq fun x hx ↦ Z3_ordinaryxi_integrand_eq (mem_Ioi.mp hx).ne'

/-- Ordinary-$\xi$ integral formula `\label{eq:Z3ordinaryxi}` for $Z(3)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_three_ordinaryxi :
    secondaryZetaReal 3 =
      1 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 2 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 2 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2)) :=
  secondaryZetaReal_three_ordinaryxi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-! ### 3. Reference integral formulas for $Z(4)$ -/

/-- Convergent derivative integral formula `\label{eq:Z4evenintegral}` /
`\label{eq:Z4referenceintegral}` for $Z(4)$ (explicit RH hypothesis form):
$Z(4) = \frac{1}{4}\int_0^\infty \left(\frac{L'''(x)}{x^2} - \frac{3 L''(x)}{x^3}
+ \frac{3 L'(x)}{x^4}\right)\,\mathrm{d}x$. -/
theorem secondaryZetaReal_four_referenceintegral_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 4 =
      1 / 4 * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 3 centeredLogXi x / x ^ 2 -
          3 * iteratedDeriv 2 centeredLogXi x / x ^ 3 +
          3 * iteratedDeriv 1 centeredLogXi x / x ^ 4) := by
  have h := secondaryZetaReal_two_mul_eq_integral_annihilatingOp_of_rh hRH (k := 2) (by decide)
  norm_num only at h
  rw [h]
  refine const_mul_setIntegral_Ioi_eq fun x hx ↦ ?_
  convert Z4_integrand_eq (mem_Ioi.mp hx).ne' using 1
  norm_num

/-- Convergent derivative integral formula `\label{eq:Z4evenintegral}` /
`\label{eq:Z4referenceintegral}` for $Z(4)$:
$Z(4) = \frac{1}{4}\int_0^\infty \left(\frac{L'''(x)}{x^2} - \frac{3 L''(x)}{x^3}
+ \frac{3 L'(x)}{x^4}\right)\,\mathrm{d}x$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_four_referenceintegral :
    secondaryZetaReal 4 =
      1 / 4 * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 3 centeredLogXi x / x ^ 2 -
          3 * iteratedDeriv 2 centeredLogXi x / x ^ 3 +
          3 * iteratedDeriv 1 centeredLogXi x / x ^ 4) :=
  secondaryZetaReal_four_referenceintegral_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Ordinary-$\xi$ integral formula `\label{eq:Z4ordinaryxi}` for $Z(4)$ (explicit RH hypothesis
form). -/
theorem secondaryZetaReal_four_ordinaryxi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 4 =
      1 / 4 * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 2 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 2 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          2 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
            (x ^ 2 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
          3 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          3 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re)) := by
  rw [secondaryZetaReal_four_referenceintegral_of_rh hRH]
  exact const_mul_setIntegral_Ioi_eq fun x hx ↦ Z4_ordinaryxi_integrand_eq (mem_Ioi.mp hx).ne'

/-- Ordinary-$\xi$ integral formula `\label{eq:Z4ordinaryxi}` for $Z(4)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_four_ordinaryxi :
    secondaryZetaReal 4 =
      1 / 4 * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 2 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 2 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          2 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
            (x ^ 2 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
          3 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          3 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re)) :=
  secondaryZetaReal_four_ordinaryxi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-! ### 4. Reference integral formulas for $Z(5)$ -/

/-- Remainder integral formula `\label{eq:Z5remainder}` for $Z(5)$ (explicit RH hypothesis form):
$Z(5) = \frac{5}{\pi}\int_0^\infty \frac{L(x) - Z(2) x^2 + \tfrac{1}{2} Z(4) x^4}{x^6}
\,\mathrm{d}x$. -/
theorem secondaryZetaReal_five_remainder_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 5 =
      5 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((centeredLogXi x - secondaryZetaReal 2 * x ^ 2 + 1 / 2 * secondaryZetaReal 4 * x ^ 4) /
          x ^ 6) := by
  have h :=
    secondaryZetaReal_two_mul_add_one_eq_remainder_integral_of_rh hRH (k := 2) (by decide)
  norm_num only at h
  rw [h]
  refine const_mul_setIntegral_Ioi_eq fun x _ ↦ ?_
  convert Z5_remainder_integrand_eq x using 1
  norm_num

/-- Remainder integral formula `\label{eq:Z5remainder}` for $Z(5)$:
$Z(5) = \frac{5}{\pi}\int_0^\infty \frac{L(x) - Z(2) x^2 + \tfrac{1}{2} Z(4) x^4}{x^6}
\,\mathrm{d}x$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_five_remainder :
    secondaryZetaReal 5 =
      5 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((centeredLogXi x - secondaryZetaReal 2 * x ^ 2 + 1 / 2 * secondaryZetaReal 4 * x ^ 4) /
          x ^ 6) :=
  secondaryZetaReal_five_remainder_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Direct $\xi$-function integral formula `\label{eq:Z5xi}` for $Z(5)$ (explicit RH hypothesis
form). -/
theorem secondaryZetaReal_five_xi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 5 =
      5 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((Real.log ((riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re) -
            secondaryZetaReal 2 * x ^ 2 + 1 / 2 * secondaryZetaReal 4 * x ^ 4) / x ^ 6) := by
  rw [secondaryZetaReal_five_remainder_of_rh hRH]
  exact const_mul_setIntegral_Ioi_eq fun x _ ↦ Z5_xi_integrand_eq x

/-- Direct $\xi$-function integral formula `\label{eq:Z5xi}` for $Z(5)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_five_xi :
    secondaryZetaReal 5 =
      5 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((Real.log ((riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re) -
            secondaryZetaReal 2 * x ^ 2 + 1 / 2 * secondaryZetaReal 4 * x ^ 4) / x ^ 6) :=
  secondaryZetaReal_five_xi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Expanded operator integral formula `\label{eq:Z5quick}` / `\label{eq:Z5derivative}`
for $Z(5)$ (explicit RH hypothesis form):
$Z(5) = \frac{1}{3\pi}\int_0^\infty \left(\frac{L'''(x)}{x^3} - \frac{3 L''(x)}{x^4}
+ \frac{3 L'(x)}{x^5}\right)\,\mathrm{d}x$. -/
theorem secondaryZetaReal_five_derivative_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 5 =
      1 / (3 * Real.pi) * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 3 centeredLogXi x / x ^ 3 -
          3 * iteratedDeriv 2 centeredLogXi x / x ^ 4 +
          3 * iteratedDeriv 1 centeredLogXi x / x ^ 5) := by
  have h :=
    secondaryZetaReal_two_mul_add_one_eq_integral_annihilatingOp_of_rh hRH (k := 2) (by decide)
  norm_num only at h
  rw [h]
  refine const_mul_setIntegral_Ioi_eq fun x hx ↦ ?_
  convert Z5_derivative_integrand_eq (mem_Ioi.mp hx).ne' using 1
  norm_num

/-- Expanded operator integral formula `\label{eq:Z5quick}` / `\label{eq:Z5derivative}`
for $Z(5)$:
$Z(5) = \frac{1}{3\pi}\int_0^\infty \left(\frac{L'''(x)}{x^3} - \frac{3 L''(x)}{x^4}
+ \frac{3 L'(x)}{x^5}\right)\,\mathrm{d}x$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_five_derivative :
    secondaryZetaReal 5 =
      1 / (3 * Real.pi) * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 3 centeredLogXi x / x ^ 3 -
          3 * iteratedDeriv 2 centeredLogXi x / x ^ 4 +
          3 * iteratedDeriv 1 centeredLogXi x / x ^ 5) :=
  secondaryZetaReal_five_derivative_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Ordinary-$\xi$ integral formula `\label{eq:Z5ordinaryxi}` for $Z(5)$ (explicit RH hypothesis
form). -/
theorem secondaryZetaReal_five_ordinaryxi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 5 =
      1 / (3 * Real.pi) * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          2 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
          3 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          3 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 5 * (riemannXi ((x : ℂ) + 1 / 2)).re)) := by
  rw [secondaryZetaReal_five_derivative_of_rh hRH]
  exact const_mul_setIntegral_Ioi_eq fun x hx ↦ Z5_ordinaryxi_integrand_eq (mem_Ioi.mp hx).ne'

/-- Ordinary-$\xi$ integral formula `\label{eq:Z5ordinaryxi}` for $Z(5)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_five_ordinaryxi :
    secondaryZetaReal 5 =
      1 / (3 * Real.pi) * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          2 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
          3 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          3 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 5 * (riemannXi ((x : ℂ) + 1 / 2)).re)) :=
  secondaryZetaReal_five_ordinaryxi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-! ### 5. Reference integral formulas for $Z(6)$ -/

/-- Convergent derivative integral formula `\label{eq:Z6evenintegral}` /
`\label{eq:Z6referenceintegral}` for $Z(6)$ (explicit RH hypothesis form):
$Z(6) = -\frac{1}{16}\int_0^\infty \left(\frac{L^{(4)}(x)}{x^3} - \frac{6 L'''(x)}{x^4}
+ \frac{15 L''(x)}{x^5} - \frac{15 L'(x)}{x^6}\right)\,\mathrm{d}x$. -/
theorem secondaryZetaReal_six_referenceintegral_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 6 =
      -(1 / 16) * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 4 centeredLogXi x / x ^ 3 -
          6 * iteratedDeriv 3 centeredLogXi x / x ^ 4 +
          15 * iteratedDeriv 2 centeredLogXi x / x ^ 5 -
          15 * iteratedDeriv 1 centeredLogXi x / x ^ 6) := by
  have h := secondaryZetaReal_two_mul_eq_integral_annihilatingOp_of_rh hRH (k := 3) (by decide)
  norm_num only at h
  rw [h]
  refine const_mul_setIntegral_Ioi_eq fun x hx ↦ ?_
  convert Z6_integrand_eq (mem_Ioi.mp hx).ne' using 1
  norm_num

/-- Convergent derivative integral formula `\label{eq:Z6evenintegral}` /
`\label{eq:Z6referenceintegral}` for $Z(6)$:
$Z(6) = -\frac{1}{16}\int_0^\infty \left(\frac{L^{(4)}(x)}{x^3} - \frac{6 L'''(x)}{x^4}
+ \frac{15 L''(x)}{x^5} - \frac{15 L'(x)}{x^6}\right)\,\mathrm{d}x$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_six_referenceintegral :
    secondaryZetaReal 6 =
      -(1 / 16) * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 4 centeredLogXi x / x ^ 3 -
          6 * iteratedDeriv 3 centeredLogXi x / x ^ 4 +
          15 * iteratedDeriv 2 centeredLogXi x / x ^ 5 -
          15 * iteratedDeriv 1 centeredLogXi x / x ^ 6) :=
  secondaryZetaReal_six_referenceintegral_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Ordinary-$\xi$ integral formula `\label{eq:Z6ordinaryxi}` for $Z(6)$ (explicit RH hypothesis
form). -/
theorem secondaryZetaReal_six_ordinaryxi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 6 =
      -(1 / 16) * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 4 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          4 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          3 * ((iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
          6 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4 /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4) -
          6 * (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          18 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) +
          15 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 5 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          15 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 5 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          15 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 6 * (riemannXi ((x : ℂ) + 1 / 2)).re)) := by
  rw [secondaryZetaReal_six_referenceintegral_of_rh hRH]
  exact const_mul_setIntegral_Ioi_eq fun x hx ↦ Z6_ordinaryxi_integrand_eq (mem_Ioi.mp hx).ne'

/-- Ordinary-$\xi$ integral formula `\label{eq:Z6ordinaryxi}` for $Z(6)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_six_ordinaryxi :
    secondaryZetaReal 6 =
      -(1 / 16) * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 4 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          4 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          3 * ((iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
          6 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4 /
            (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4) -
          6 * (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          18 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) +
          15 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 5 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          15 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 5 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          15 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 6 * (riemannXi ((x : ℂ) + 1 / 2)).re)) :=
  secondaryZetaReal_six_ordinaryxi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-! ### 6. Reference integral formulas for $Z(7)$ -/

/-- Remainder integral formula `\label{eq:Z7remainder}` for $Z(7)$ (explicit RH hypothesis form):
$Z(7) = \frac{7}{\pi}\int_0^\infty \frac{Z(2) x^2 - \tfrac{1}{2} Z(4) x^4
+ \tfrac{1}{3} Z(6) x^6 - L(x)}{x^8}\,\mathrm{d}x$. -/
theorem secondaryZetaReal_seven_remainder_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 7 =
      7 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((secondaryZetaReal 2 * x ^ 2 - 1 / 2 * secondaryZetaReal 4 * x ^ 4 +
            1 / 3 * secondaryZetaReal 6 * x ^ 6 - centeredLogXi x) / x ^ 8) := by
  have h :=
    secondaryZetaReal_two_mul_add_one_eq_remainder_integral_of_rh hRH (k := 3) (by decide)
  norm_num only at h
  rw [h]
  refine const_mul_setIntegral_Ioi_eq fun x _ ↦ ?_
  convert Z7_remainder_integrand_eq x using 1
  norm_num

/-- Remainder integral formula `\label{eq:Z7remainder}` for $Z(7)$:
$Z(7) = \frac{7}{\pi}\int_0^\infty \frac{Z(2) x^2 - \tfrac{1}{2} Z(4) x^4
+ \tfrac{1}{3} Z(6) x^6 - L(x)}{x^8}\,\mathrm{d}x$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_seven_remainder :
    secondaryZetaReal 7 =
      7 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((secondaryZetaReal 2 * x ^ 2 - 1 / 2 * secondaryZetaReal 4 * x ^ 4 +
            1 / 3 * secondaryZetaReal 6 * x ^ 6 - centeredLogXi x) / x ^ 8) :=
  secondaryZetaReal_seven_remainder_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Direct $\xi$-function integral formula `\label{eq:Z7xi}` for $Z(7)$ (explicit RH hypothesis
form). -/
theorem secondaryZetaReal_seven_xi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 7 =
      7 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((secondaryZetaReal 2 * x ^ 2 - 1 / 2 * secondaryZetaReal 4 * x ^ 4 +
            1 / 3 * secondaryZetaReal 6 * x ^ 6 -
            Real.log ((riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re)) / x ^ 8) := by
  rw [secondaryZetaReal_seven_remainder_of_rh hRH]
  exact const_mul_setIntegral_Ioi_eq fun x _ ↦ Z7_xi_integrand_eq x

/-- Direct $\xi$-function integral formula `\label{eq:Z7xi}` for $Z(7)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_seven_xi :
    secondaryZetaReal 7 =
      7 / Real.pi * ∫ x in Ioi (0 : ℝ),
        ((secondaryZetaReal 2 * x ^ 2 - 1 / 2 * secondaryZetaReal 4 * x ^ 4 +
            1 / 3 * secondaryZetaReal 6 * x ^ 6 -
            Real.log ((riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re)) / x ^ 8) :=
  secondaryZetaReal_seven_xi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Expanded operator integral formula `\label{eq:Z7quick}` / `\label{eq:Z7derivative}`
for $Z(7)$ (explicit RH hypothesis form):
$Z(7) = -\frac{1}{15\pi}\int_0^\infty \left(\frac{L^{(4)}(x)}{x^4} - \frac{6 L'''(x)}{x^5}
+ \frac{15 L''(x)}{x^6} - \frac{15 L'(x)}{x^7}\right)\,\mathrm{d}x$. -/
theorem secondaryZetaReal_seven_derivative_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 7 =
      -(1 / (15 * Real.pi)) * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 4 centeredLogXi x / x ^ 4 -
          6 * iteratedDeriv 3 centeredLogXi x / x ^ 5 +
          15 * iteratedDeriv 2 centeredLogXi x / x ^ 6 -
          15 * iteratedDeriv 1 centeredLogXi x / x ^ 7) := by
  have h :=
    secondaryZetaReal_two_mul_add_one_eq_integral_annihilatingOp_of_rh hRH (k := 3) (by decide)
  norm_num only at h
  rw [h]
  refine const_mul_setIntegral_Ioi_eq fun x hx ↦ ?_
  convert Z7_derivative_integrand_eq (mem_Ioi.mp hx).ne' using 1
  norm_num

/-- Expanded operator integral formula `\label{eq:Z7quick}` / `\label{eq:Z7derivative}`
for $Z(7)$:
$Z(7) = -\frac{1}{15\pi}\int_0^\infty \left(\frac{L^{(4)}(x)}{x^4} - \frac{6 L'''(x)}{x^5}
+ \frac{15 L''(x)}{x^6} - \frac{15 L'(x)}{x^7}\right)\,\mathrm{d}x$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_seven_derivative :
    secondaryZetaReal 7 =
      -(1 / (15 * Real.pi)) * ∫ x in Ioi (0 : ℝ),
        (iteratedDeriv 4 centeredLogXi x / x ^ 4 -
          6 * iteratedDeriv 3 centeredLogXi x / x ^ 5 +
          15 * iteratedDeriv 2 centeredLogXi x / x ^ 6 -
          15 * iteratedDeriv 1 centeredLogXi x / x ^ 7) :=
  secondaryZetaReal_seven_derivative_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Ordinary-$\xi$ integral formula `\label{eq:Z7ordinaryxi}` for $Z(7)$ (explicit RH hypothesis
form). -/
theorem secondaryZetaReal_seven_ordinaryxi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 7 =
      -(1 / (15 * Real.pi)) * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 4 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          4 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          3 * ((iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
          6 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4 /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4) -
          6 * (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 5 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          18 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 5 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
            (x ^ 5 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) +
          15 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 6 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          15 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 6 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          15 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 7 * (riemannXi ((x : ℂ) + 1 / 2)).re)) := by
  rw [secondaryZetaReal_seven_derivative_of_rh hRH]
  exact const_mul_setIntegral_Ioi_eq fun x hx ↦ Z7_ordinaryxi_integrand_eq (mem_Ioi.mp hx).ne'

/-- Ordinary-$\xi$ integral formula `\label{eq:Z7ordinaryxi}` for $Z(7)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_seven_ordinaryxi :
    secondaryZetaReal 7 =
      -(1 / (15 * Real.pi)) * ∫ x in Ioi (0 : ℝ),
        ((iteratedDeriv 4 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          4 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          3 * ((iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
          12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
          6 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4 /
            (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4) -
          6 * (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 5 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
          18 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 5 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
            (x ^ 5 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) +
          15 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 6 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
          15 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
            (x ^ 6 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
          15 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
            (x ^ 7 * (riemannXi ((x : ℂ) + 1 / 2)).re)) :=
  secondaryZetaReal_seven_ordinaryxi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

end Papers.arxiv_2610_19175
