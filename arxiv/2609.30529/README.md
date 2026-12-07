# Formalization of `arXiv:2609.30529v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jorge Pedraza Arpasi, *The importance of the change-of-variables
integration technique in deriving the PDFs of important probability distributions*
(`arXiv:2609.30529v1`), constructed under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib` and `TauCeti` probability and special-function types.

## Formalization Notes

Statement and figure discrepancies observed in Jorge Pedraza Arpasi, *The importance of the
change-of-variables integration technique in deriving the PDFs of important probability
distributions* (`change.tex`, `arXiv:2609.30529v1`). All items
below are local discrepancies whose amended statements are proved in `Papers.arxiv_2609_30529`
under standard Lean axioms, leaving every downstream result intact.

### 1. Oriented One-Dimensional Substitution for Decreasing Maps (`change.tex:77, 84-88`)

- **Source statement (`change.tex:84-88`)**: For a decreasing substitution (`T'(u) < 0`), the
  displayed identity writes
  `∫_a^b g(x) dx = -∫_{T⁻¹(a)}^{T⁻¹(b)} g(T(u)) T'(u) du = ∫_{T⁻¹(b)}^{T⁻¹(a)} g(T(u)) T'(u) du`.
- **Formalization note**: Since `T⁻¹(b) < T⁻¹(a)` and `|T'(u)| = -T'(u)`, changing variables on
  `J = [T⁻¹(b), T⁻¹(a)]` introduces a minus sign before swapping the limits, so the true identity
  has the opposite sign:
  `∫_a^b g(x) dx = -∫_{T⁻¹(b)}^{T⁻¹(a)} g(T(u)) T'(u) du = ∫_{T⁻¹(a)}^{T⁻¹(b)} g(T(u)) T'(u) du`.
  For `g = 1`, `[a, b] = [0, 1]`, and `T(u) = 1 - u`, the literal expression in `change.tex:86-87`
  evaluates to `-1` instead of `1`.
  - Counterexample: `Papers.arxiv_2609_30529.unidim_neg_orientation_counterexample`
  - Amended theorems: `Papers.arxiv_2609_30529.changeOfVariables_unidim_neg`,
    `Papers.arxiv_2609_30529.changeOfVariables_unidim_neg_eq_neg`
- **Source remark (`change.tex:77`)**: The prose states that bijectivity of `T` implies
  `T'(u) ≠ 0` for all `u ∈ J`. For the smooth bijection `T(u) = u³` on `ℝ`, `T'(0) = 0`
  (`Papers.arxiv_2609_30529.unidim_bijective_deriv_zero_counterexample`); differentiability and
  monotonicity suffice for the change-of-variables formula.

### 2. Polar Coordinate Ray Angles (`change.tex:136-139`, Figure 1 `polar.pdf`)

- **Source statement (`change.tex:136-139`, `fig:polar`)**: The text states that the horizontal line
  `θ = π/2` transforms to `(r√2/2)(1, 1)` (the line `y = x`) and `θ = 3π/2` transforms to
  `(r√2/2)(-1, 1)` (the line `y = -x`), matching the labels `θ = π/2` and `θ = 3π/2` on the
  `45°` and `135°` rays in `polar.pdf`.
- **Formalization note**: Under `T(r, θ) = (r cos θ, r sin θ)`, `θ = π/2` maps to `(0, r)` and
  `θ = 3π/2` maps to `(0, -r)`, whereas `(r√2/2)(1, 1)` and `(r√2/2)(-1, 1)` correspond to
  `θ = π/4` and `θ = 3π/4`.
  - Counterexamples: `Papers.arxiv_2609_30529.polarMap_ray_pi_div_two_counterexample`,
    `Papers.arxiv_2609_30529.polarMap_ray_three_pi_div_two_counterexample`
  - Repaired ray identities: `Papers.arxiv_2609_30529.polarMap_ray_quarter_pi`,
    `Papers.arxiv_2609_30529.polarMap_ray_three_quarter_pi`

### 3. Trapezoidal Boundary Ray Label in Figure 2 (`beta.pdf`, `change.tex:247-253`)

- **Source figure (`fig:beta`, `beta.pdf`)**: For the rectangle `[1, 2] × [1/4, 3/4]` under
  `T(u, v) = (u v, u (1 - v))`, the upper boundary ray of the trapezoidal image is labeled
  `y = 4x / 3` in `beta.pdf`.
- **Formalization note**: At `v = 1/4`, `T(u, 1/4) = (u/4, 3u/4)`, which lies on `y = 3x` rather
  than `y = 4x / 3` (while `v = 3/4` lies on `y = x/3`).
  - Counterexample: `Papers.arxiv_2609_30529.trapezoidMap_bottom_ray_counterexample`
  - Repaired ray and general rectangle image: `Papers.arxiv_2609_30529.trapezoidMap_bottom_ray`,
    `Papers.arxiv_2609_30529.trapezoidMap_image_Icc`

### 4. Exponent Factorization and Stirling Normalization in Section 5 (`change.tex:553, 559`)

- **Exponent factorization (`change.tex:553`)**: The intermediate expression
  `((t²/ν + 1)^{ν/t²})^{(t²/2)(-1 + 1/ν)}` expands to `(t²/ν + 1)^{-(ν - 1)/2}` rather than
  `(t²/ν + 1)^{-(ν + 1)/2}`. Replacing `-1 + 1/ν` with `-1 - 1/ν` restores the equality and yields
  the same limit `exp (-t² / 2)`.
  - Counterexample: `Papers.arxiv_2609_30529.exponent_decomp_counterexample`
  - Amended identities: `Papers.arxiv_2609_30529.exponent_decomp_repair`,
    `Papers.arxiv_2609_30529.studentKernel_decomp_repair`
- **Stirling approximation (`change.tex:559`)**: The text writes `Γ(x) = (x / e)^x √(2π x)` as an
  equality with `√(2π x)`. Literal equality fails at `x = 1` (`Γ(1) = 1 > √(2π)/e`), and the
  correct large-`x` asymptotic is `Γ(x) ~ (x / e)^x √(2π / x)` (equivalently
  `Γ(x + 1) ~ (x / e)^x √(2π x)`); with `√(2π x)` in the denominator for `Γ(x)`, the ratio
  tends to `0` rather than `1`. In the subsequent ratio `Γ((ν+1)/2) / Γ(ν/2)`, the missing factor
  of `((ν + 1)/2)^{-1} / (ν/2)^{-1} = ν / (ν + 1) → 1` cancels asymptotically, so the limiting
  constant `1 / √(2π)` remains valid.
  - Counterexamples: `Papers.arxiv_2609_30529.stirling_exact_equality_counterexample`,
    `Papers.arxiv_2609_30529.stirling_wrong_sqrt_factor_counterexample`
  - Repaired asymptotics and limit: `Papers.arxiv_2609_30529.gamma_stirling_asymptotic_tendsto`,
    `Papers.arxiv_2609_30529.gamma_add_one_stirling_asymptotic_tendsto`,
    `Papers.arxiv_2609_30529.studentConst_tendsto_inv_sqrt_two_pi_via_stirling`

### 5. Minor Typographical Notes in `change.tex`

The following notational slips appear in intermediate display equations where adjacent lines in
`change.tex` already record the intended expressions:
- `change.tex:120, 141`: `T(θ, r)` vs. `T(r, θ)` argument order, and `T(1, θ)` written for `r = 2`.
- `change.tex:313`: extra closing parenthesis in `Φ(-√u))`.
- `change.tex:346`: inner upper limit written `r` instead of `√u` (corrected on `change.tex:347`).
- `change.tex:361`: `f_X(x) f_Y(y) f_Y(y)` for `f_X(x) f_Y(y) f_Z(z)`.
- `change.tex:403`: duplicated `(√u)'` factor.
- `change.tex:496`: support written `0 ≤ x ≤ ∞` instead of `0 < y < ∞`.
- `change.tex:509`: `1/(2π)` instead of `1/√(2π)` (corrected on `change.tex:511`).
- `change.tex:564`: intermediate exponent `(ν + 1)/ν` for `ν/2` (which combines with the trailing
  `((ν + 1)/ν)^{1/2}` to give `(ν + 1)/2` on `change.tex:565`).

## Source & Attribution

- **Title**: *The importance of the change-of-variables integration technique in deriving the PDFs of important probability distributions*
- **Author(s)**: Jorge P. Arpasi
- **Copyright**: Copyright © 2026 Jorge P. Arpasi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30529 (`arXiv:2609.30529v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical derivation, coordinate transformation, example, special-function
identity, probability density formula, table entry, and asymptotic limit in
`change.tex` (and geometric illustrations in `polar.pdf`,
`beta.pdf`, and `student.pdf`) is formalized in `Papers.arxiv_2609_30529` under standard Lean
axioms. Minor statement and figure discrepancies identified during formalization are documented with
counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2609_30529/ChangeOfVariables.lean`: General `n`-dimensional, `1`-, `2`-, and
  `3`-dimensional change-of-variables theorems (`eq:change`, `change1`, `eq:change2`, `eq:change3`),
  Example 1 (`∫₀¹ (x(1-x))⁻¹/² dx = π`), the polar coordinate transformation and disk integral
  (`eq:polar`, `fig:polar`), and the planar probability density change-of-variables theorem
  (`eq:independent`).
- `Papers/arxiv_2609_30529/GammaBeta.lean`: Gamma integral representation and integration-by-parts
  recurrence (`eq:gamma`, `eq:gamma1`), factorial values `Γ(n+1) = n!`, Beta integral (`eq:beta`),
  the trapezoidal transformation (`eq:trapezoid`, `fig:beta`) and its proof of
  `B(a, b) = Γ(a)Γ(b)/Γ(a+b)` (`eq:beta_gamma`), `Γ(1/2) = √π`, and half-integer recurrences.
- `Papers/arxiv_2609_30529/ChiSquared.lean`: Derivations of the chi-squared PDFs for `n = 1`
  (`eq:chi1`), `n = 2` via polar coordinates (`eq:chi2`), and `n = 3` via spherical coordinates
  (`eq:spherical`, `eq:chi3`), plus the Gamma-scaling derivation for arbitrary degrees of freedom
  (`eq:chipdf`, `eq:chipdf1`) and all simplified formulas in Table 1 (`tab:chi`, `n = 1..6`).
- `Papers/arxiv_2609_30529/StudentT.lean`: The almost-parabolic transformation (`eq:student`,
  `fig:student`), derivation of the joint density of `(X / √(Y/n), Y)` and marginalization via
  `t = (v/2)(u²/n + 1)` to `TauCeti.Probability.studentTPDFReal`, special cases `ν = 1, 2, 3`, and
  the Stirling-based proof that Student's `t` PDF converges pointwise to the standard Gaussian PDF
  as `ν → ∞` (`eq:tz1`, `eq:tz2`).

## Source Correspondence

| Source Reference (`change.tex`) | Lean Declaration(s) (`Papers.arxiv_2609_30529.*`) |
|:--- |:--- |
| §2 (`eq:change`, lines 55–70) | `changeOfVariables_euclidean`, `changeOfVariables_pi`, `det_transpose_eq_det`, `det_jacobian_transpose_eq_det` |
| §2.1 (`change1`, lines 72–90) | `changeOfVariables_unidim_abs`, `changeOfVariables_unidim_pos`, `changeOfVariables_unidim_neg`, `changeOfVariables_unidim_neg_eq_neg` |
| Example 1 (lines 91–98) | `example1_integral_Ioo`, `example1_intervalIntegral` |
| §2.2 & Example 2 (`eq:change2`, `eq:polar`, `fig:polar`, lines 100–160) | `changeOfVariables_planar`, `polarMap`, `det_fderiv_polarMap`, `polarMap_circle`, `polarMap_ray_quarter_pi`, `polarMap_ray_three_quarter_pi`, `integral_disk_polar` |
| §2.3 (`eq:change3`, lines 162–179) | `changeOfVariables_spatial` |
| §3 Gamma recurrence & factorials (`eq:gamma`, `eq:gamma1`, lines 181–213) | `gammaIntegral`, `gammaIntegral_eq_Real_Gamma`, `gammaIntegral_add_one_by_parts`, `gamma_one_eq_one`, `gamma_succ_eq_factorial`, `gamma_two_eq_one`..`gamma_five_eq_twentyFour` |
| §3 Beta-Gamma via trapezoid (`eq:beta`, `eq:trapezoid`, `fig:beta`, `eq:beta_gamma`, lines 216–273) | `betaIntegralReal`, `betaIntegralReal_eq_beta`, `trapezoidMap`, `trapezoidInv`, `trapezoidMap_bijOn`, `det_fderiv_trapezoidMap`, `trapezoidMap_image_Icc`, `gamma_mul_gamma_eq_gamma_add_mul_beta_via_trapezoid`, `betaIntegralReal_eq_gamma_mul_div_gamma` |
| §3 Half-integer Gamma evaluations (lines 275–291) | `beta_half_half_eq_gamma_half_sq`, `beta_half_half_eq_pi`, `gamma_one_half_eq_sqrt_pi_via_beta`, `gamma_three_halves_eq`, `gamma_half_add_one` |
| §4 Chi-squared `n = 1` (`eq:chi1`, lines 307–321) | `chiSquared_n1_cdf`, `chiSquared_n1_cdf_of_neg`, `chiSquared_n1_hasDerivAt_cdf`, `chiSquared_n1_formula_eq_chiSquaredPDFReal`, `hasPDF_sq_gaussian` |
| §4 Chi-squared `n = 2` (`eq:chi2`, lines 323–355) | `chiSquared_n2_cdf_disk`, `chiSquared_n2_cdf_polar`, `chiSquared_n2_hasDerivAt_cdf`, `chiSquared_n2_formula_eq_chiSquaredPDFReal`, `hasPDF_sum_sq_two_gaussian` |
| §4 Chi-squared `n = 3` (`eq:spherical`, `eq:chi3`, lines 357–404) | `sphericalMap`, `det_fderiv_sphericalMap`, `sphericalMap_injOn`, `sphericalMap_image_ball`, `integral_ball_spherical`, `chiSquared_n3_cdf_ball`, `chiSquared_n3_cdf_spherical`, `chiSquared_n3_hasDerivAt_cdf`, `chiSquared_n3_formula_eq_chiSquaredPDFReal`, `hasPDF_sum_sq_three_gaussian` |
| §4.1 Gamma scaling & Table 1 (`eq:chipdf`, `eq:chipdf1`, `tab:chi`, lines 410–453) | `gamma_scaled_integral`, `integral_gammaPDFReal_eq_one`, `chiSquaredPDFReal_eq_gammaPDFReal_half`, `hasPDF_sum_sq_gaussian`, `chiSquaredPDFReal_one`..`chiSquaredPDFReal_six` |
| §5 Joint density transformation (`eq:independent`, lines 458–469) | `hasLaw_map_of_diffeo_prod`, `hasPDF_map_of_diffeo_prod`, `pdf_map_of_diffeo_prod`, `hasLaw_map_of_diffeo_indep`, `hasPDF_map_of_diffeo_indep`, `pdf_map_of_diffeo_indep` |
| §5 Student's `t` PDF (`eq:student`, `fig:student`, lines 472–533) | `almostParabolicMap`, `almostParabolicInv`, `almostParabolicMap_bijOn`, `det_fderiv_almostParabolicMap`, `almostParabolicMap_image_Icc`, `studentJointPDFReal`, `studentJointPDFReal_eq_transformed`, `hasPDF_studentPair_via_diffeo`, `integral_studentJointPDFReal_eq_studentTPDFReal`, `hasLaw_studentRatio_via_changeOfVariables`, `hasPDF_studentRatio_via_changeOfVariables` |
| §5 Special cases `ν = 1, 2, 3` (lines 536–542) | `studentTPDFReal_one_eq_cauchy`, `studentTPDFReal_one_eq_cauchyPDFReal`, `studentTPDFReal_two_eq`, `studentTPDFReal_three_eq` |
| §5 Gaussian limit as `ν → ∞` (`eq:tz1`, `eq:tz2`, lines 544–586) | `studentKernel_tendsto_exp`, `gamma_stirling_asymptotic_tendsto`, `studentConst_tendsto_inv_sqrt_two_pi_via_stirling`, `tendsto_studentTPDFReal_atTop_via_stirling`, `tendsto_studentTPDFReal_atTop_explicit` |
