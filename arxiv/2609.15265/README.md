# Growth beyond exponent $3/2$ for convexity and iterated sum sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michalis Kokkinos and Oliver Roche-Newton, *"Growth beyond exponent $3/2$ for convexity and iterated sum sets"* (`arXiv:2609.15265v1`, compiled source `main.tex`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Growth beyond exponent $3/2$ for convexity and iterated sum sets*
- **Author(s)**: Michalis Kokkinos, Oliver Roche-Newton
- **Copyright**: Copyright © 2026 Michalis Kokkinos, Oliver Roche-Newton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15265 (`arXiv:2609.15265v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled theorems, lemmas, corollaries, and intermediate calculations from `main.tex` are formalized inside `namespace Papers.arxiv_2609_15265` with zero `sorry`s.

Building on canonical convex-sumset foundations in `PaperLib.Combinatorics.Additive.ConvexSumset.{InverseDeriv,CurveIncidence,HigherSqueezing,InverseSqueezing}`, the formalization proves:

- the pure-sum exponent $3/2 + 1/162$ convexity theorem for arbitrary order-connected real intervals,
- the inverse-derivative formulas up to order 4 and polynomial numerator non-vanishing for degrees $m \ge 3$,
- the quadratic inverse-branch and general quadratic polynomial bounds (including $X^2$),
- the main polynomial growth theorem $\max\{|16A|, |16f(A)|\} \gg_m |A|^{3/2 + 1/162}$ for all $\deg f = m \ge 2$, and
- the Section 3 extensions to positive $r$-th roots $X^{1/r}$ ($r \ge 2$) and negative integer powers $x^{-r}$ ($r \ge 1$).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_15265.lean` | Root export module importing all paper modules |
| `Papers/arxiv_2609_15265/PolyInverseDeriv.lean` | Equations `\eqref{d1}`–`\eqref{d4}` and degree `m ≥ 3` numerator polynomials and derivative-zero bounds |
| `Papers/arxiv_2609_15265/PolyConvexPartition.lean` | Convexity interval partition of `ℝ` for degree `m ≥ 3` polynomials |
| `Papers/arxiv_2609_15265/SpecialFunctions.lean` | Iterated-sumset helpers and quadratic inverse branches `f_±` and explicit shift-difference inverse derivatives |
| `Papers/arxiv_2609_15265/NegativePowers.lean` | Negative-power numerator polynomials and derivative-zero bounds |
| `Papers/arxiv_2609_15265/CoreSumset.lean` | Core pure-sum convexity theorem (`roche_newton_pure_sum_bound`), open-interval form, and `Real.exp` witnesses (`Set.univ` and `Set.Ici 0`) |
| `Papers/arxiv_2609_15265/PolynomialGrowth.lean` | Degree `m ≥ 3` theorem, quadratic inverse-branch lemma, quadratic and square corollaries, main theorem |
| `Papers/arxiv_2609_15265/FurtherExamples.lean` | Section 3 `r`-th root corollary (`X^{1/r}`, `r ≥ 2`) and negative integer power theorem (`x^{-r}`, `r ≥ 1`), with `Real.sqrt` and `x⁻¹` witnesses |

## Formalized Source Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2609_15265` |
|:--- |:--- |
| Theorem `\label{thm:mainpoly}` (lines 118–123) | `poly_sumset_growth` (+ witnesses `poly_sumset_growth_deg_two_witness`, `poly_sumset_growth_deg_three_witness`) |
| Theorem `\label{core}` (lines 135–148) | `roche_newton_pure_sum_bound`, `roche_newton_pure_sum_bound_of_isOpen` (+ witnesses `roche_newton_pure_sum_bound_exp_witness`, `roche_newton_pure_sum_bound_Ici_witness`) |
| Equations `\eqref{d1}`–`\eqref{d4}` (lines 157–164) | `shiftDiff_invFunOn_deriv_one`, `shiftDiff_invFunOn_deriv_two`, `shiftDiff_invFunOn_deriv_three`, `shiftDiff_invFunOn_deriv_four` |
| Theorem `\label{generalpoly}` (lines 168–199) | `poly_deg_ge_three_sumset_growth`, `poly_deg_ge_three_sumset_growth_of_coeff_ne_zero`, `exists_poly_strictConvex_or_strictConcave_partition` |
| Lemma `\label{inversequad}` (lines 218–242) | `quad_inverse_branches_sumset_growth`, `iteratedDeriv_{one,two,three,four}_quadShiftInv` |
| Corollary `\label{cor:quadpoly}` / `\label{quadraticpoly}` (lines 244–256) | `quad_poly_sumset_growth`, `sq_sumset_growth` |
| Section 3 Corollary (`X^{1/r}`, lines 264–277) | `rpow_inv_sumset_growth` (+ witness `rpow_inv_sumset_growth_sqrt_witness`) |
| Section 3 Theorem (`x^{-r}`, lines 279–305) | `zpow_neg_sumset_growth` (+ witness `zpow_neg_sumset_growth_inv_witness`) |
