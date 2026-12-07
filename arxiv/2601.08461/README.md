# Formalization of `arXiv:2601.08461v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chao Wang's preprint proving the Ramanujan Machine polynomial continued fraction identity for $-\pi / 4$ via exact recurrence solving, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Rigorous Proof of a Ramanujan Machine Identity for $-π/4$ via Exact Recurrence Solving*
- **Author(s)**: Chao Wang
- **Copyright**: Copyright © 2026 Chao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.08461 (`arXiv:2601.08461v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This formalization pins `arXiv:2601.08461v2` (`amsart_minus_pi4.tex`, `2026-04-08`, superseding the author's `v1` preprint); all numbered definitions, theorems, and remarks are formalized unconditionally under standard Lean axioms.

One minor prose terminology slip occurs inside the proof of Theorem 4.1 (`amsart_minus_pi4.tex:271`, `arXiv:2601.08461v2`):

- **Minimal vs. dominant solution terminology (`amsart_minus_pi4.tex:271`)**: At the end of Step 2 of Theorem 4.1, the text writes that *"Since $|q_n|$ grows super-exponentially while $|p_n/q_n|\to|L|<\infty$, the numerator sequence $\{p_n\}$ is a minimal solution of the recurrence relative to the dominant solution $\{q_n\}$."* Under the standard Poincaré–Pincherle definition (Gautschi 1967; Lorentzen–Waadeland 1992), a solution $\{y_n\}$ is minimal relative to $\{q_n\}$ when $y_n / q_n \to 0$. Here $p_n / q_n \to -\pi / 4 \neq 0$, so `Papers.arxiv_2601_08461.not_tendsto_nums_div_dens_zero` proves that `p_n / q_n` does not tend to `0`, and `Papers.arxiv_2601_08461.tendsto_ramanujanPiGCF_nums_div_pow_atTop` shows that $|p_n|$ grows super-exponentially at the same rate as $|q_n|$. Instead, `Papers.arxiv_2601_08461.ramanujanPi_pincherleSol_minimal` (via `PaperLib.Algebra.ContinuedFractions.Pincherle`) constructs the true minimal solution `pincherleSol a₀ b₀ (-Real.pi / 4)` corresponding to $-(p_n - (-\pi/4) q_n)$, which satisfies the recurrence with quotient tending to `0`. Theorem 4.1 and Theorem 1.1 do not depend on this remark and hold unconditionally.

## Mathematical Overview

The target generalized continued fraction $\mathcal{K} = \mathrm{K}_{n=1}^{\infty}(a_n / b_n)$ (`Papers.arxiv_2601_08461.ramanujanPiGCF`) has leading term $b_0 = 0$, linear partial denominators $b_n = -(3n - 2)$ for $n \ge 1$, and piecewise quadratic partial numerators
$$a_1 = 1, \qquad a_2 = 1, \qquad a_n = -(n - 1)(2n - 5) \quad (n \ge 3).$$
The formalization follows all four sections of `amsart_minus_pi4.tex` verbatim:

1. **Exact denominator recurrence (Theorem 3.1, )**: Using the paper's signed double-factorial conventions $(-1)!! = 1$ and $(-3)!! = -1$ (`oddDoubleFactorialZ`, extending `Int.doubleFactorial` from `PaperLib.Data.Nat.DoubleFactorial`), `ramanujanPiDenSeq_closed_form` proves by strong induction that $q_n = (-1)^n (2n - 3)!! (n^2 + n - 1)$ for all $n \ge 0$, whence $q_n \neq 0$ for all $n \ge 0$ (`ramanujanPiGCF_dens_ne_zero_all`).
2. **Discrete Wronskian and telescoping (Theorem 4.1 Step 1 & Remark 4.2, )**: `discreteWronskian_eq_prod` and `ramanujanPiGCF_wronskian_signed` derive $p_n q_{n-1} - p_{n-1} q_n = -(n - 1)! (2n - 5)!!$, yielding $p_n / q_n - p_{n-1} / q_{n-1} = D_n := \frac{(n - 1)!}{(2n - 3)!! (n^2 + n - 1)(n^2 - n - 1)}$ uniformly for all $n \ge 1$ (`ramanujanPiGCF_convs_sub_eq_telescopingTerm`).
3. **Absolute convergence via ratio test (Theorem 4.1 Step 2)**: `tendsto_telescopingTerm_ratio` proves $D_n / D_{n-1} \to 1/2 < 1$, establishing absolute summability (`summable_norm_telescopingTerm`) and $\lim_{n \to \infty} p_n / q_n = \sum_{n=1}^{\infty} D_n$ (`tendsto_ramanujanPiGCF_convs_tsum_one`), alongside super-exponential denominator growth (`tendsto_ramanujanPiGCF_dens_div_pow_atTop`).
4. **Abel summation and Euler Beta integral (Theorem 4.1 Step 3 & Theorem 1.1, )**: Partial-fraction decomposition and summation by parts reduce the series to $L = -\frac{1}{2} - \frac{1}{2}\mathcal{I}$ (`tsum_telescopingTerm_eq_abel_beta`), where $\mathcal{I} = \sum_{m=0}^{\infty} \frac{2^m B(m+1,m+1)}{(m+1)(m+2)}$ (`eulerBetaSeries`) is evaluated via its double integral, inner $\arctan$ integral, substitution $y = \sqrt{x/(2-x)}$, and integration by parts to $\mathcal{I} = \frac{\pi}{2} - 1$ (`eulerBetaSeries_eq`). Combining these yields `tendsto_ramanujanPiGCF_convs` and `tendsto_ramanujanPiGCF_convs'` ($f_n \to -\pi / 4$).

## Module Map

- [`Papers/arxiv_2601_08461.lean`](Papers/arxiv_2601_08461/): root umbrella module re-exporting all submodules.
- [`Papers/arxiv_2601_08461/Defs.lean`](Papers/arxiv_2601_08461/Defs.lean): definitions of `ramanujanPiNum`, `ramanujanPiDen`, `ramanujanPiGCF`, `oddDoubleFactorialZ` (extending `Int.doubleFactorial`), `discreteWronskian`, `telescopingTerm`, `shiftedQuadSeq`, `abelWeight`, `eulerBetaTerm`, and `eulerBetaSeries` (backed by Mathlib's `Complex.betaIntegral`).
- [`Papers/arxiv_2601_08461/RecurrenceSolution.lean`](Papers/arxiv_2601_08461/RecurrenceSolution.lean): Sections 1–3 and Section 4 (Steps 1–2): closed form for $q_n$ (`ramanujanPiDenSeq_closed_form`, `ramanujanPiGCF_dens_closed_form_all`), Wronskian telescoping, Remark 4.2, ratio test, absolute summability, and super-exponential denominator growth.
- [`Papers/arxiv_2601_08461/AbelSummation.lean`](Papers/arxiv_2601_08461/AbelSummation.lean): Section 4 (Step 3, part 1): partial-fraction reduction, summation by parts, boundary decay $u_N / s_N \to 0$, and reduction to $-\frac{1}{2} - \frac{1}{2}\mathcal{I}$.
- [`Papers/arxiv_2601_08461/BetaIntegralLimit.lean`](Papers/arxiv_2601_08461/BetaIntegralLimit.lean): Section 4 (Step 3, part 2): double-integral representation of $\mathcal{I}$, inner $\arctan$ integral, substitution $y = \sqrt{x/(2-x)}$, integration by parts, and $\mathcal{I} = \frac{\pi}{2} - 1$.
- [`Papers/arxiv_2601_08461/LimitValue.lean`](Papers/arxiv_2601_08461/LimitValue.lean): Theorem 4.1 and Theorem 1.1 convergence to $-\pi / 4$ for both `GenContFract.convs` and `GenContFract.convs'`, explicit initial partial quotients, and Pincherle minimal-solution clarification (`PaperLib.Algebra.ContinuedFractions.Pincherle`).
