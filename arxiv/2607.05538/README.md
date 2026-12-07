# Riccati Reductions for Modified Bessel Ratios: Bernstein Positivity, Exact Certificates, and Transfer Obstructions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Riccati Reductions for Modified Bessel Ratios: Bernstein Positivity, Exact Certificates, and Transfer Obstructions*
- **Author(s)**: Domingos S. P. Salazar
- **Copyright**: Copyright © 2026 Domingos S. P. Salazar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05538 (`arXiv:2607.05538v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Domingos S. P. Salazar, *Riccati Reductions for Modified Bessel Ratios: Bernstein Positivity, Exact Certificates, and Transfer Obstructions* (`arXiv:2607.05538`, source file `paper_v008.tex`).

Every mathematical definition, lemma, proposition, theorem, and counterexample in Sections 2–6 and Appendix A is formalized and proved in Lean 4 inside `namespace Papers.arxiv_2607_05538` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), `sorry`-free, with zero custom axioms, zero megatheorems, and zero open-conjecture hypotheses:

1. **Zero partial-fraction expansion and Bernstein positivity** (Section 3): partial-fraction expansion of $G_\nu(s) = W_\nu(\sqrt{s}) = \sqrt{s}\,I_\nu(\sqrt{s})/I_{\nu+1}(\sqrt{s})$ over the squared positive zeros $j_{\nu+1,n}^2$ of $J_{\nu+1}$, proof that $x \mapsto W_\nu(x^\tau)$ is a Bernstein function on $(0, \infty)$ for all $\nu > -1$ and $0 < \tau \le 1/2$, and sharpness proof that the Bernstein property fails for every $\tau > 1/2$.
2. **Exact rational certificates and log-concavity obstructions** (Section 4 & Appendix A): geometric tail enclosure for positive series, exact 21-term rational bounds certifying $I_1(10)/I_0(10) < 9487/10000$ and $g_0''(10) \ge 9831/10^8 > 0$ for $g_\nu(u) = \log(\sqrt{u}\,I_\nu(u))$, and refutations of Baricz–Ponnusamy–Vuorinen (BPV) Question 1 (including open-set persistence for $\nu > 0$), its Riccati differential inequality, and the quadratic lower bound for $I_{\nu+1}/I_\nu$.
3. **Monotonicity classification of $K_\nu'/K_\nu^2$ and BPV Question 7** (Section 5): endpoint asymptotic sign analysis showing non-monotonicity and an interior local maximum of $K_\nu'/K_\nu^2$ for $|\nu| < 1$, explicit unimodality at $\nu = 1/2$ with unique critical point and strict global maximum at $(\sqrt{2} - 1)/2$, complete classification $K_\nu'/K_\nu^2$ strictly decreasing on $(0, \infty) \iff |\nu| \ge 1$, and half-order refutation of BPV Question 7 on $((1 + \sqrt{2})/2, 2)$.
4. **Second-coefficient transfer obstruction** (Section 6): asymptotic second-derivative formula $(f/g)''(0) = 2(1 - t)(p^2 - q(1 + t))$ for $f(x) = g(tx)$, and construction of entire power series $g(x) = 1 + x/4 + x^2 + \sum_{n \ge 3} x^n/n!$ and $f(x) = g(x/2)$ with positive coefficients and strictly completely monotone geometric coefficient ratios $a_n/b_n = 2^{-n}$ whose quotient fails complete monotonicity on $(0, \varepsilon)$ for every $\varepsilon > 0$, refuting Baricz's Problem 4.3(c).

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2607_05538.lean` | Umbrella | Publicly re-exports all formalization modules |
| `Papers/arxiv_2607_05538/Preliminaries.lean` | Section 2 | Completely monotone / Bernstein classes, Hausdorff differences, one-point obstructions, Bessel ratios, and Riccati normal forms |
| `Papers/arxiv_2607_05538/BernsteinPositivity.lean` | Section 3 | Zero partial-fraction expansion of $W_\nu(\sqrt{s})$, power-Bernstein theorem for $W_\nu(x^\tau)$, and exponent sharpness |
| `Papers/arxiv_2607_05538/ExactCertificates.lean` | Appendix A | Geometric tail enclosure and exact rational certificates at $u = 10$ |
| `Papers/arxiv_2607_05538/LogConcavityObstruction.lean` | Section 4 | Rational certificate at $(0, 10)$, positivity of $g_0''(10)$, and refutations of BPV Question 1 and its Riccati/quadratic forms |
| `Papers/arxiv_2607_05538/BesselKQuotient.lean` | Section 5 | Endpoint signs for $\lvert\nu\rvert < 1$, half-order unimodality, full classification of $K_\nu'/K_\nu^2$, and refutation of BPV Question 7 |
| `Papers/arxiv_2607_05538/TransferObstruction.lean` | Section 6 | Second-coefficient obstruction for $g(tx)/g(x)$ and entire power-series counterexample to Baricz's transfer problem |

## Main Formalized Results

- **Section 2 (`Preliminaries.lean`)**:
  - Definition 2.1: `backDiff`, `isCompletelyMonotoneSeq_iff_backDiff`, `IsStrictlyCompletelyMonotoneSeq`, `isStrictlyCompletelyMonotoneSeq_pow`, `isStrictlyCompletelyMonotoneSeq_witness_half_pow`, `IsBernsteinOnIoi`
  - Proposition 2.2: `isBernsteinFunction_comp`, `isCompletelyMonotoneOnIoi_deriv_comp`, `isBernsteinFunction_rpow_iff`, `isBernsteinOnIoi_rpow_iff`, `isBernsteinFunction_witness_sqrt`
  - Lemma 2.3: `antitoneOn_Ioi_of_isCompletelyMonotoneOnIoi`, `convexOn_Ioi_of_isCompletelyMonotoneOnIoi`, `not_isCompletelyMonotoneOnIoi_of_deriv_pos`, `not_isCompletelyMonotoneOnIoi_of_deriv2_neg`, `not_completelyMonotoneOn_Ioo_of_deriv2_neg`, `quadObstruction_ge_and_pos`, `quadObstruction_gt_of_pos`, `quadObstruction_ratCast_gt_of_pos`, `not_quadObstruction_gt_at_zero_coeffs`
  - Lemma 2.4: `deriv2_besselSqrtLog_eq_riccati`, `deriv2_besselSqrtLog_eq_shiftRatio`, `deriv2_besselSqrtLog_neg_tfae`
  - Lemma 2.5: `deriv_besselKQuotient`, `deriv_besselKQuotient_pos_iff`, `deriv_besselKQuotient_neg_iff`
- **Section 3 (`BernsteinPositivity.lean`)**:
  - Proposition 3.1: `besselG_eq_tsum`, `deriv_besselG_eq_tsum`, `isBernsteinFunction_besselG`, `isBernsteinOnIoi_sqrt_mul_besselI_div`, `isBernsteinFunction_witness_besselG_zero`
  - Theorem 3.2: `isBernsteinFunction_besselW_rpow`, `isBernsteinOnIoi_mul_besselI_div_rpow`, `isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow`
  - Proposition 3.3: `not_isBernsteinFunction_besselW_rpow_of_half_lt`, `not_isBernsteinOnIoi_mul_besselI_div_rpow_of_half_lt`, `isBernsteinFunction_besselW_rpow_iff`, `isBernsteinFunction_besselW_rpow_iff_mem_Icc`, `isBernsteinOnIoi_mul_besselI_div_rpow_iff`, `isBernsteinOnIoi_witness_sqrt_zero`
- **Section 4 & Appendix A (`ExactCertificates.lean`, `LogConcavityObstruction.lean`)**:
  - Lemma A.1 (`ExactCertificates.lean`): `summable_of_ratio_le`, `sum_lt_tsum_and_tsum_le_add_geometric_tail`
  - Proposition A.2 (`ExactCertificates.lean`): `certLowerI0_lt_besselI_zero_ten`, `besselI_one_ten_le_certUpperI1`, `certLowerI0_certUpperI1_margin`, `besselI_one_ten_div_besselI_zero_ten_lt`, `riccati_quad_eval_9487_div_10000`, `certificate_arithmetic_package`
  - Lemma 4.1 (`LogConcavityObstruction.lean`, using Proposition A.2): `besselILogDeriv_zero_ten_eq_shiftRatio`, `besselIShiftRatio_zero_ten_eq_div`, `besselILogDeriv_zero_ten_eq_div`, `besselIShiftRatio_zero_ten_lt`, `besselILogDeriv_zero_ten_lt`, `rational_certificate_at_ten`
  - Theorem 4.2: `lt_deriv2_besselSqrtLog_zero_ten`, `riccati_positive_at_zero_ten`
  - Counterexample 4.3: `not_forall_nonneg_strictConcaveOn_besselSqrtLog`, `exists_isOpen_pos_deriv2_besselSqrtLog`, `exists_Ico_not_concaveOn_besselSqrtLog`
  - Counterexample 4.4: `not_riccati_ineq_zero_ten`, `not_forall_riccati_ineq`, `not_forall_riccati_ineq_besselI`
  - Counterexample 4.5: `quadratic_ratio_bound_zero_ten_le`, `not_forall_quadratic_ratio_bound`, `not_forall_quadratic_ratio_bound_besselI`
- **Section 5 (`BesselKQuotient.lean`)**:
  - Proposition 5.1: `not_monotoneOn_and_not_antitoneOn_besselKQuotient_of_abs_lt_one`, `exists_isLocalMax_besselKQuotient_of_abs_lt_one`, `not_monotoneOn_and_not_antitoneOn_besselKQuotient_witness_zero`, `exists_isLocalMax_besselKQuotient_witness_zero`
  - Proposition 5.2: `halfOrderCritPoint`, `deriv_besselKQuotient_one_half_pos`, `deriv_besselKQuotient_one_half_neg`, `isMaxOn_besselKQuotient_one_half`
  - Theorem 5.3: `strictAntiOn_besselKQuotient_iff`, `antitoneOn_besselKQuotient_iff`, `strictAntiOn_deriv_besselK_div_sq_iff`, `strictAntiOn_besselKQuotient_witness_one`, `strictAntiOn_deriv_besselK_div_sq_witness_one`
  - Counterexample 5.5: `question7Root`, `strictMonoOn_sq_mul_deriv_besselK_one_half_Ioo`, `not_forall_strictAntiOn_sq_mul_deriv_besselK_Ioo_two`
- **Section 6 (`TransferObstruction.lean`)**:
  - Proposition 6.1: `div_comp_mul_sub_quad_isBigO`, `deriv2_div_comp_mul_zero`, `not_completelyMonotoneOn_div_comp_mul`
  - Counterexample 6.2: `isStrictlyCompletelyMonotoneSeq_transferRatio`, `representsHausdorffMoment_transferRatio`, `deriv2_transferNumer_div_transferDenom_zero`, `not_completelyMonotoneOn_transferQuotient_witness_one`, `not_baricz_coefficient_ratio_transfer`, `not_baricz_coefficient_ratio_transfer_entire`

## Formalization Notes

### 1. Strict inequality boundary condition in Lemma 2.3(ii)

- **Source location**: `paper_v008.tex` (`arXiv:2607.05538`), Section 2, Lemma 2.3(ii) (lines 269–271).
- **Source statement**:
  > Let $A \in \mathbb{R}$, $B, C \ge 0$, and $h(r) = A - B r - C r^2$. Then $h$ is nonincreasing on $[0, \infty)$; hence if $0 < r < \rho$ and $h(\rho) > 0$, then $h(r) > h(\rho) > 0$.
- **Discrepancy**:
  Under the stated hypotheses $B, C \ge 0$, $0 < r < \rho$, and $h(\rho) > 0$, nonincreasingness of $h$ on $[0, \infty)$ yields the nonstrict inequality $h(r) \ge h(\rho) > 0$, whereas strict inequality $h(r) > h(\rho)$ fails when $B = C = 0$ because $h(r) = A$ is constant. Strict inequality $h(r) > h(\rho) > 0$ holds if and only if at least one of $B$ or $C$ is strictly positive ($B > 0 \lor C > 0$). In the paper's application to Theorem 4.2, $(B, C) = (1/10, 1)$ satisfies $B > 0$ and $C > 0$, so the strict inequality holds there.
- **Lean counterexample and repaired statements** (`Papers/arxiv_2607_05538/Preliminaries.lean`):
  - **Counterexample at $B = C = 0$**: `Papers.arxiv_2607_05538.not_quadObstruction_gt_at_zero_coeffs` exhibits $A = 1$, $B = 0$, $C = 0$, $r = 1/2$, $\rho = 1$, where all stated hypotheses $B, C \ge 0$, $0 < r < \rho$, and $h(\rho) = 1 > 0$ hold while $h(\rho) < h(r)$ fails.
  - **Sharp nonstrict statement under $B, C \ge 0$**: `Papers.arxiv_2607_05538.quadObstruction_ge_and_pos` proves `quadObstruction A B C ρ ≤ quadObstruction A B C r ∧ 0 < quadObstruction A B C r`.
  - **Sharp strict repair under $B > 0 \lor C > 0$**: `Papers.arxiv_2607_05538.quadObstruction_gt_of_pos` (and its rational specialization `Papers.arxiv_2607_05538.quadObstruction_ratCast_gt_of_pos`) proves `quadObstruction A B C ρ < quadObstruction A B C r ∧ 0 < quadObstruction A B C ρ`.

### 2. Open-half-line and closed-half-line Bernstein representations

- Definition 2.1(ii) states the Bernstein condition on $(0, \infty)$, while `TauCeti.IsBernsteinFunction` includes continuity and nonnegativity up to $0$ on $[0, \infty)$. Both formulations are formalized in parallel: `besselW ν` extends $z I_\nu(z)/I_{\nu+1}(z)$ smoothly across $z = 0$ with $W_\nu(0) = 2(\nu + 1) > 0$ for `TauCeti.IsBernsteinFunction`, while `IsBernsteinOnIoi` states the open-half-line condition directly on the raw quotient $x \mapsto x^\tau I_\nu(x^\tau)/I_{\nu+1}(x^\tau)$ without boundary extension.

### 3. Non-deductive orientation values in Remark A.3

- Remark A.3 records four decimal approximations for visual orientation and explicitly notes that they are not used in any proof; all proofs rely exclusively on the exact rational bounds in Proposition A.2.
