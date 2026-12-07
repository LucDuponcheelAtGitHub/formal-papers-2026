# An Integral Representation of the Generalized Fibonacci Numbers (`arXiv:2609.25106v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Introductory Integrand Discrepancy in Section 1

- **Source location**: `Chakraborty.tex` (`arXiv:2609.25106v1`),
  Section 1, line 50.
- **Note**: Immediately after recalling Dilcher's integral representation for even
  Fibonacci numbers (line 48),
  $$F_{2n} = \frac{n}{2^n} \int_{-1}^1 (3 + x\sqrt{5})^{n-1}\,dx \qquad (n \in \mathbb{N}),$$
  the text attributes the formula
  $$F_n = \frac{n}{2^n} \int_{-1}^1 (3 + x\sqrt{5})^{n-1}\,dx \qquad (n \in \mathbb{N})$$
  to Stewart (2023), repeating the integrand $(3 + x\sqrt{5})^{n-1}$ in place of Stewart's integrand
  $(1 + x\sqrt{5})^{n-1}$. Because the integral with $(3 + x\sqrt{5})^{n-1}$ evaluates to $F_{2n}$
  for every $n \ge 1$, the printed display for $F_n$ fails whenever $F_{2n} \ne F_n$ (for example,
  at $n = 2$ it evaluates to $F_4 = 3 \ne 1 = F_2$).
- **Lean counterexample**: `Papers.arxiv_2609_25106.dilcher_integral_two_ne_fib_two` in
  `Papers/arxiv_2609_25106/ClassicalIdentities.lean` proves that for $n = 2 \ge 1$,
  $$\frac{2}{2^2} \int_{-1}^1 (3 + x\sqrt{5})^{2-1}\,dx \ne F_2.$$
- **Amended formalization**: `Papers.arxiv_2609_25106.fib_eq_stewart_integral` in
  `Papers/arxiv_2609_25106/ClassicalIdentities.lean` proves Stewart's identity with the intended
  integrand $(1 + x\sqrt{5})^{n-1}$ for all $n \ge 1$:
  $$F_n = \frac{n}{2^n} \int_{-1}^1 (1 + x\sqrt{5})^{n-1}\,dx,$$
  alongside Dilcher's even-index identity `Papers.arxiv_2609_25106.fib_even_eq_dilcher_integral`.
  All subsequent definitions, contour-integral representations, and theorems in Sections 1–3 of
  `Chakraborty.tex` are unaffected.

## Source & Attribution

- **Title**: *An Integral Representation of the Generalized Fibonacci Numbers*
- **Author(s)**: Bikash Chakraborty, Kalyan Barman, Soumon Roy, Ritam Sinha
- **Copyright**: Copyright © 2026 Bikash Chakraborty, Kalyan Barman, Soumon Roy, Ritam Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25106 (`arXiv:2609.25106`, staged source `arXiv:2609.25106v1`); DOI: https://doi.org/10.1080/00150517.2025.2540644; *The Fibonacci Quarterly*, **64** (2026), no. 3, 501–509 (`Chakraborty.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every definition, table, theorem, and note in Sections 1–3 of
`Chakraborty.tex` (`arXiv:2609.25106v1`), with zero `sorry`s and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All contour integrals are formalized directly on
complex circles `C(0, R)` via Mathlib's `circleIntegral` and Cauchy's integral and residue theorems.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_25106.lean` | Umbrella module re-exporting the entire formalization |
| `Papers/arxiv_2609_25106/GeneralizedFibonacci.lean` | Recursive definition of $F_n^{(k)}$, Table 1 values ($2 \le k \le 6$), specialization $F_n^{(2)} = F_n$, and formal power series generating function |
| `Papers/arxiv_2609_25106/CharacteristicPolynomial.lean` | Characteristic polynomial $f_k(z) = z^k - \sum_{j=0}^{k-1} z^j$, Miles–Miller root localization and simplicity (Theorem 2.1), and root product factorizations |
| `Papers/arxiv_2609_25106/ContourRepresentation.lean` | Contour integral representations (2.1)–(2.2), radius invariance, initial conditions and recurrence (Theorems 2.2–2.4), Binet-type formula (Theorem 2.5), and two-term recurrence (Theorem 2.6) |
| `Papers/arxiv_2609_25106/ClassicalIdentities.lean` | Dilcher and Stewart real integrals, Cauchy derivative integral, classical $k = 2$ contour integral (1.1), summation identities (Theorems 3.1–3.3), and binomial sum identity (Note 3.1) |

## Source Correspondence

| Source Location (`Chakraborty.tex`, `arXiv:2609.25106v1`) | Lean Declarations (`namespace Papers.arxiv_2609_25106`) |
|:--- |:--- |
| Section 1, Dilcher & Stewart real integrals (lines 47–51) | `fib_even_eq_dilcher_integral`, `fib_eq_stewart_integral`, `dilcher_integral_two_ne_fib_two` (`ClassicalIdentities`) |
| Section 1, Cauchy derivative integral (lines 56–64) | `fib_mul_factorial_eq_iteratedDeriv` (`ClassicalIdentities`) |
| Section 1, Equation (1.1) & items (i)–(iii) (lines 65–76) | `fibIntegral`, `fibIntegral_eq_fib`, `fibIntegral_zero`, `fibIntegral_one`, `fibIntegral_rec` (`ClassicalIdentities`) |
| Section 2, Recurrence definition of $F_n^{(k)}$ (lines 78–83) | `generalizedFib`, `generalizedFib_of_lt`, `generalizedFib_pred`, `generalizedFib_rec`, `generalizedFib_two_eq_fib` (`GeneralizedFibonacci`) |
| Section 2, Table 1 ($2 \le k \le 6$, lines 84–106) | `initialValues_fibonacci`, `initialValues_tribonacci`, `initialValues_tetranacci`, `initialValues_pentanacci`, `initialValues_hexanacci` (`GeneralizedFibonacci`) |
| Section 2, Theorem 2.1 (lines 110–118) | `dominantRoot`, `one_lt_dominantRoot`, `dominantRoot_lt_two`, `isRoot_charPoly_dominantRoot`, `eq_dominantRoot_of_isRoot`, `norm_lt_one_of_isRoot_ne`, `eval_derivative_charPoly_ne_zero`, `separable_charPoly`, `nodup_roots_charPoly`, `card_roots_charPoly` (`CharacteristicPolynomial`) |
| Section 2, Generating function (lines 119–124) | `denom_mul_powerSeries_generalizedFib` (`GeneralizedFibonacci`) |
| Section 2, Equations (2.1) & (2.2) (lines 126–134) | `generalizedFibIntegral`, `generalizedFibIntegral_congr_radius`, `generalizedFibIntegral_eq_simplified` (`ContourRepresentation`) |
| Section 2, Theorem 2.2 (lines 135–154) | `generalizedFibIntegral_eq_zero_of_le` (`ContourRepresentation`) |
| Section 2, Theorem 2.3 (lines 155–175) | `generalizedFibIntegral_pred_eq_one` (`ContourRepresentation`) |
| Section 2, Theorem 2.4 (lines 176–198) | `generalizedFibIntegral_rec`, `generalizedFibIntegral_eq_generalizedFib` (`ContourRepresentation`) |
| Section 2, Theorem 2.5 & $k = 2$ Binet form (lines 200–218) | `generalizedFib_eq_binet_sum`, `fib_eq_binet_of_roots` (`ContourRepresentation`) |
| Section 2, Theorem 2.6 (lines 220–242) | `generalizedFibIntegral_two_term`, `generalizedFib_add_eq_two_mul` (`ContourRepresentation`), `generalizedFib_two_term` (`GeneralizedFibonacci`) |
| Section 3, Theorem 3.1 (lines 248–262) | `sum_fibIntegral_Icc_eq_sub_one`, `sum_fib_Icc_eq_sub_one` (`ClassicalIdentities`) |
| Section 3, Theorem 3.2 (lines 263–277) | `sum_fibIntegral_odd_eq`, `sum_fib_odd_eq` (`ClassicalIdentities`) |
| Section 3, Theorem 3.3 (lines 279–281) | `sum_fibIntegral_even_eq_sub_one`, `sum_fib_even_eq_sub_one` (`ClassicalIdentities`) |
| Section 3, Note 3.1 (lines 282–284) | `fib_add_two_eq_sum_choose`, `hasSum_choose_fib_add_two`, `tsum_choose_eq_fib_add_two` (`ClassicalIdentities`) |
