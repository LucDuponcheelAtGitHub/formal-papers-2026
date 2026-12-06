module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar, "Sustainable and Optimal
   Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model
   with Bang-Bang and Singular Control", arXiv:2601.20563, https://arxiv.org/abs/2601.20563.
   Original paper copyright (c) 2026 Dinesh Kumar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20563.OptimalControl

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Source Discrepancy Verification and Counterexamples (`arXiv:2601.20563`)

This module records compiling formal counterexamples on genuine parameter and state configurations
satisfying all standing assumptions of Dinesh Kumar, *Sustainable and Optimal Harvesting in a
Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model with Bang-Bang and
Singular Control* (`arXiv:2601.20563`), documenting the algebraic sign and simplification
discrepancy in the singular control formula reported in Section 4 (`HBS.tex`, lines 579, 583–585)
and Section 6 (`HBS.tex`, lines 650–668, Table 3).

## Main declarations

- `paperSingularControlNum`, `paperSingularControl`: the expressions written in `HBS.tex`
  (lines 579, 585, and 650).
- `counterexample_paperSingularControl_not_singular`: on the baseline parameter set
  `(c, m, q, R, P, C) = (1, 1, 0.7, 0.2, 5, 1)` at state `(x₁, x₂) = (1, 1)` with singular
  costates `(p₁, p₂)` satisfying `Φ = 0` and `Φ₁ = 0`, substituting `paperSingularControl` yields
  `Φ'' = 254 / 25 ≠ 0`, whereas `singularControl` uniquely solves `Φ'' = 0`
  (`E^{sing} = -127 / 28`).
- `singularControl_hasDerivAt_priceCostRatio`, `singularControl_hasDerivAt_mortality`,
  `singularControl_hasDerivAt_reserve`: exact partial derivatives of `singularControl` with
  respect to `P / C`, `c`, and `R`, showing all three are strictly negative for
  `P, C, c, m, q, x₁, x₂ > 0` and `R < 1` (contrasting with line 652 and Table 3, lines 660–664).

## Source correspondence

- Section 4.2 (`HBS.tex`, lines 579, 583–585) and Section 6 (`HBS.tex`, lines 650–668, Table 3).
- See `README.md#formalization-notes` for a full discussion of the singular-control formula
  discrepancy verified here.
-/

@[expose] public section

namespace Papers.arxiv_2601_20563

/-- Numerator expression written in `HBS.tex` (Section 4.2, line 579). -/
noncomputable def paperSingularControlNum (P q C c m R x₁ x₂ : ℝ) : ℝ :=
  P * q * c * (c + m) * x₁ +
    2 * C * m ^ 2 * R * (1 - R) * (1 + x₂ / x₁) * (x₂ / x₁) -
    2 * C * m ^ 2 * (1 - R) ^ 2 * (1 + x₂ / x₁)

/-- Singular control formula written in `HBS.tex` (Section 4.2, line 585; Section 6, line 650). -/
noncomputable def paperSingularControl (P C c m q R x₁ x₂ : ℝ) : ℝ :=
  (P * c * (c + m) / (2 * C * m * (1 - R))) * (x₁ ^ 2 / x₂) +
    (m * R / q) * (1 + x₂ / x₁) -
    (m * (1 - R) / q) * (1 + x₁ / x₂)

/-- Unfolding definition of `paperSingularControl`. -/
theorem paperSingularControl_def (P C c m q R x₁ x₂ : ℝ) :
    paperSingularControl P C c m q R x₁ x₂ =
      (P * c * (c + m) / (2 * C * m * (1 - R))) * (x₁ ^ 2 / x₂) +
        (m * R / q) * (1 + x₂ / x₁) -
        (m * (1 - R) / q) * (1 + x₁ / x₂) := rfl

/-- **Counterexample to the singular control formula in Section 4.2 / Section 6**: on the paper's
baseline parameter set `(c, m, q, R, P, C) = (1, 1, 7/10, 1/5, 5, 1)` at positive state
`x = (1, 1)` with singular costate `p = (25/7, 170/7)` satisfying `Φ(x, p) = 0` and
`Φ₁(x, p) = 0`, `paperSingularControl` evaluates to `127 / 28` and produces
`Φ'' = 254 / 25 ≠ 0`, whereas `singularControl` evaluates to `-127 / 28` and solves `Φ'' = 0`. -/
theorem counterexample_paperSingularControl_not_singular :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![25 / 7, 170 / 7]
    switchingFunction 5 (7 / 10) 1 x p = 0 ∧
    switchingFirstDeriv 5 (7 / 10) 1 1 (1 / 5) x p = 0 ∧
    paperSingularControl 5 1 1 1 (7 / 10) (1 / 5) 1 1 = 127 / 28 ∧
    switchingSecondDeriv 5 (7 / 10) 1 1 (1 / 5) x p
      (paperSingularControl 5 1 1 1 (7 / 10) (1 / 5) 1 1) = 254 / 25 ∧
    singularControl 5 1 1 1 (7 / 10) (1 / 5) 1 1 = -127 / 28 ∧
    switchingSecondDeriv 5 (7 / 10) 1 1 (1 / 5) x p
      (singularControl 5 1 1 1 (7 / 10) (1 / 5) 1 1) = 0 := by
  intro x p
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 1 := rfl
  have hp0 : p 0 = 25 / 7 := rfl
  have hp1 : p 1 = 170 / 7 := rfl
  have hPhi : switchingFunction 5 (7 / 10) 1 x p = 0 := by
    rw [switchingFunction_def, hx0, hp0]
    norm_num
  have hPhi1 : switchingFirstDeriv 5 (7 / 10) 1 1 (1 / 5) x p = 0 := by
    rw [switchingFirstDeriv_eq, hx0, hx1, hp0, hp1]
    norm_num
  have hpaper : paperSingularControl 5 1 1 1 (7 / 10) (1 / 5) 1 1 = 127 / 28 := by
    rw [paperSingularControl_def]
    norm_num
  have htrue : singularControl 5 1 1 1 (7 / 10) (1 / 5) 1 1 = -127 / 28 := by
    rw [singularControl_def]
    norm_num
  have hsec_true : switchingSecondDeriv 5 (7 / 10) 1 1 (1 / 5) x p
      (singularControl 5 1 1 1 (7 / 10) (1 / 5) 1 1) = 0 := by
    rw [singularControl_iff_secondDeriv_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hx0]; exact one_ne_zero)
      (by rw [hx1]; exact one_ne_zero) hPhi hPhi1, hx0, hx1]
  have hsec_paper : switchingSecondDeriv 5 (7 / 10) 1 1 (1 / 5) x p
      (paperSingularControl 5 1 1 1 (7 / 10) (1 / 5) 1 1) = 254 / 25 := by
    rw [switchingSecondDeriv_def,
      singularControlCoeff_on_singular_arc (by rw [hx0]; exact one_ne_zero) hPhi hPhi1,
      singularControlNum_on_singular_arc (by rw [hx0]; exact one_ne_zero) (by norm_num)
        (by norm_num) (by norm_num) hPhi hPhi1, hpaper, hx0, hx1]
    norm_num
  exact ⟨hPhi, hPhi1, hpaper, hsec_paper, htrue, hsec_true⟩

/-- Exact partial derivative of `singularControl` with respect to the price-to-cost ratio
`ρ = P / C`: `∂E^{sing}/∂ρ = -(c (c + m) / (2 m (1 - R))) * (x₁² / x₂) < 0` for `c, m, x₁, x₂ > 0`
and `R < 1` (contrasting with Table 3, line 660). -/
theorem singularControl_hasDerivAt_priceCostRatio {c m q R x₁ x₂ : ℝ} (ρ : ℝ) :
    HasDerivAt (fun r ↦ (m * (1 - R) / q) * (1 + x₂ / x₁) - (m * R / q) * (1 + x₁ / x₂) -
        (r * c * (c + m) / (2 * m * (1 - R))) * (x₁ ^ 2 / x₂))
      (-(c * (c + m) / (2 * m * (1 - R))) * (x₁ ^ 2 / x₂)) ρ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r * c * (c + m) / (2 * m * (1 - R))) * (x₁ ^ 2 / x₂))
      ((1 * c * (c + m) / (2 * m * (1 - R))) * (x₁ ^ 2 / x₂)) ρ :=
    (((hasDerivAt_id ρ).mul_const c).mul_const (c + m) |>.div_const _).mul_const _
  convert (hasDerivAt_const ρ ((m * (1 - R) / q) * (1 + x₂ / x₁) -
    (m * R / q) * (1 + x₁ / x₂))).sub h1 using 1
  ring

/-- Exact partial derivative of `singularControl` with respect to natural mortality `c`:
`∂E^{sing}/∂c = -(P (2 c + m) / (2 C m (1 - R))) * (x₁² / x₂) < 0` for `P, C, c, m, x₁, x₂ > 0`
and `R < 1` (contrasting with Table 3, line 661). -/
theorem singularControl_hasDerivAt_mortality {P C m q R x₁ x₂ : ℝ} (c : ℝ) :
    HasDerivAt (fun u ↦ singularControl P C u m q R x₁ x₂)
      (-(P * (2 * c + m) / (2 * C * m * (1 - R))) * (x₁ ^ 2 / x₂)) c := by
  have hu : HasDerivAt (fun u : ℝ ↦ u * (u + m)) (1 * (c + m) + c * 1) c :=
    (hasDerivAt_id c).mul ((hasDerivAt_id c).add_const m)
  have hnum : HasDerivAt (fun u : ℝ ↦ P * u * (u + m))
      (P * (1 * (c + m) + c * 1)) c := by
    convert hu.const_mul P using 1
    ext u; ring
  have hterm := (hnum.div_const (2 * C * m * (1 - R))).mul_const (x₁ ^ 2 / x₂)
  convert (hasDerivAt_const c ((m * (1 - R) / q) * (1 + x₂ / x₁) -
    (m * R / q) * (1 + x₁ / x₂))).sub hterm using 1
  · ext u; simp only [Pi.sub_apply, singularControl_def]
  · ring

/-- Exact partial derivative of `singularControl` with respect to the reserve fraction `R`:
`∂E^{sing}/∂R = -(m / q) (1 + x₂ / x₁) - (m / q) (1 + x₁ / x₂) -
(P c (c + m) / (2 C m (1 - R)²)) (x₁² / x₂) < 0`
for `P, C, c, m, q, x₁, x₂ > 0` and `R < 1` (contrasting with line 652 and Table 3, line 664). -/
theorem singularControl_hasDerivAt_reserve {P C c m q x₁ x₂ R : ℝ}
    (hC : C ≠ 0) (hm : m ≠ 0) (h1R : 1 - R ≠ 0) :
    HasDerivAt (fun r ↦ singularControl P C c m q r x₁ x₂)
      (-(m / q) * (1 + x₂ / x₁) - (m / q) * (1 + x₁ / x₂) -
        (P * c * (c + m) / (2 * C * m * (1 - R) ^ 2)) * (x₁ ^ 2 / x₂)) R := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (m * (1 - r) / q) * (1 + x₂ / x₁))
      ((m * (0 - 1) / q) * (1 + x₂ / x₁)) R :=
    ((((hasDerivAt_const R 1).sub (hasDerivAt_id R)).const_mul m).div_const q).mul_const _
  have h2 : HasDerivAt (fun r : ℝ ↦ (m * r / q) * (1 + x₁ / x₂))
      ((m * 1 / q) * (1 + x₁ / x₂)) R :=
    (((hasDerivAt_id R).const_mul m).div_const q).mul_const _
  have hden : HasDerivAt (fun r : ℝ ↦ 2 * C * m * (1 - r))
      (2 * C * m * (0 - 1)) R :=
    ((hasDerivAt_const R 1).sub (hasDerivAt_id R)).const_mul (2 * C * m)
  have hden_ne : 2 * C * m * (1 - R) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hC) hm) h1R
  have h3 : HasDerivAt (fun r : ℝ ↦
      (P * c * (c + m) / (2 * C * m * (1 - r))) * (x₁ ^ 2 / x₂))
      (((0 * (2 * C * m * (1 - R)) - P * c * (c + m) * (2 * C * m * (0 - 1))) /
        (2 * C * m * (1 - R)) ^ 2) * (x₁ ^ 2 / x₂)) R :=
    ((hasDerivAt_const R (P * c * (c + m))).div hden hden_ne).mul_const _
  convert (h1.sub h2).sub h3 using 1
  · ext r; simp only [Pi.sub_apply, singularControl_def]
  · field_simp [hC, hm, h1R]
    ring

end Papers.arxiv_2601_20563
