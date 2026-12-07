# Anomalous Partial Quotients in the Continued Fraction of $\sqrt{\zeta(3) - S_N}$ (`arXiv:2607.04077v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Victor Feldman's paper *Anomalous Partial Quotients in the Continued Fraction of $\sqrt{\zeta(3) - S_N}$* (`arXiv:2607.04077v1`, 2026-07-05), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems.

## Formalization Notes

The notes below record a proof-step modular arithmetic note encountered while formalizing David Victor Feldman, *"Anomalous Partial Quotients in the Continued Fraction of $\sqrt{\zeta(3) - S_N}$"*, `arXiv:2607.04077v1` (`q2.tex`), together with machine-checked counterexamples on the paper's Pell sequences and the corresponding amended statements proved in Lean 4. All theorem, proposition, and lemma statements in `arXiv:2607.04077v1` hold as stated.

---

### 1. Section 3, Step 5 and Remark 3.1 (`arXiv:2607.04077v1`, `q2.tex` lines 363–367 and 375–376): Divisibility of $M_k = P_{2k+1}$ Modulo $29$ and Pisano Periods of $P_n$ vs. $M_k$

- **Compiled source statement**: At the end of the proof of Theorem 1.1 (`q2.tex`, lines 363–367), to justify $r_k = (10 M_k) \bmod 261 \neq 0$, the proof writes:
  > *"We need $(10 M_k) \bmod 261 \neq 0$, i.e. $261 \nmid 10 M_k$, i.e. $9 \nmid M_k$ and $29 \nmid M_k$. From the Pell sequence modulo $9$ (period dividing $12$) and modulo $29$ (period dividing $28$), one verifies that $P_{2k+1} \not\equiv 0$ modulo $9$ or $29$ for any $k$; this is a finite check."*

  Similarly, Remark 3.1 (`\label{rem:rk-orbit}`, lines 375–376) refers to *"the period of the Pell sequence modulo $261$. The latter period is $60$."*
- **Note**:
  1. Since $261 = 9 \times 29$ and $\gcd(10, 261) = 1$, non-divisibility $261 \nmid 10 M_k$ is equivalent to the disjunction "$9 \nmid M_k$ **or** $29 \nmid M_k$" rather than the conjunction "$9 \nmid M_k$ and $29 \nmid M_k$". While $9 \nmid M_k$ holds for every $k \in \mathbb{N}$ (and alone suffices for $r_k \neq 0$), the odd-index Pell numbers $M_k = P_{2k+1}$ are in fact divisible by $29$ whenever $k \equiv 2 \pmod 5$ — including $k = 2$ ($M_2 = P_5 = 29$) and $k = 7 \ge 3$ ($M_7 = P_{15} = 195025 = 29 \times 6725$, within Theorem 1.1's domain $k \ge 3$), as well as the exceptional divisor indices $k \equiv 57, 62 \pmod{60}$ used in Case 2 of Step 5 where $r_k = 29 \neq 0$.
  2. For the full Pell sequence $P_n$ (as opposed to the odd-index subsequence $M_k = P_{2k+1}$), the minimal Pisano periods modulo $9$, $29$, and $261$ are $24$ (not dividing $12$, since $P_{13} \equiv 8 \not\equiv 1 = P_1 \pmod 9$), $20$ (not dividing $28$, since $P_{28} \equiv 2 \not\equiv 0 = P_0 \pmod{29}$), and $120$ (rather than $60$, since $P_{61} \equiv 233 \not\equiv 1 = P_1 \pmod{261}$), whereas the odd-index subsequence $M_k = P_{2k+1}$ has periods $12$, $10$, and $60$ modulo $9$, $29$, and $261$ respectively.
- **Counterexamples**:
  - `Papers.arxiv_2607_04077.twentyNine_dvd_pellM_seven` (`3 ≤ 7 ∧ 29 ∣ pellM 7`) and `Papers.arxiv_2607_04077.twentyNine_dvd_pellM_two` in [`PellArithmetic.lean`](Papers/arxiv_2607_04077/PellArithmetic.lean).
  - `Papers.arxiv_2607_04077.pellP_not_periodic_twelve_mod_nine`, `Papers.arxiv_2607_04077.pellP_not_periodic_twentyEight_mod_twentyNine`, and `Papers.arxiv_2607_04077.pellP_not_periodic_sixty_mod_twoSixtyOne` in [`PellArithmetic.lean`](Papers/arxiv_2607_04077/PellArithmetic.lean).
- **Amended statements**:
  - `Papers.arxiv_2607_04077.nine_not_dvd_pellM` (`∀ k, ¬ (9 ∣ pellM k)`), `Papers.arxiv_2607_04077.pellMod_ne_zero` (`∀ k, pellMod k ≠ 0`), and `Papers.arxiv_2607_04077.twentyNine_dvd_pellM_iff` (`29 ∣ pellM k ↔ k % 5 = 2`) in [`PellArithmetic.lean`](Papers/arxiv_2607_04077/PellArithmetic.lean).
  - `Papers.arxiv_2607_04077.pellP_periodic_twentyFour_mod_nine`, `Papers.arxiv_2607_04077.pellP_periodic_twenty_mod_twentyNine`, `Papers.arxiv_2607_04077.pellP_periodic_oneTwenty_mod_twoSixtyOne`, `Papers.arxiv_2607_04077.pellM_periodic_mod_nine`, `Papers.arxiv_2607_04077.pellM_periodic_mod_twentyNine`, `Papers.arxiv_2607_04077.pellM_periodic_mod_twoSixtyOne`, `Papers.arxiv_2607_04077.pellMod_periodic`, and `Papers.arxiv_2607_04077.pellMod_minimal_period` in [`PellArithmetic.lean`](Papers/arxiv_2607_04077/PellArithmetic.lean).

## Source & Attribution

- **Title**: *Anomalous Partial Quotients in the Continued Fraction of $\sqrt{\zeta(3) - S_N}$*
- **Author(s)**: David Victor Feldman
- **Copyright**: Copyright © 2026 David Victor Feldman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04077 (`arXiv:2607.04077v1`, submitted 2026-07-05; `q2.tex`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Let $S_N = \sum_{j=1}^N j^{-3}$ (`zeta3PartialSum`) and $R_N = \mathrm{Re}\,\zeta(3) - S_N$ (`zeta3Tail`, linked directly to Mathlib's `riemannZeta 3`). At the odd-index companion Pell indices $N_k = (Q_{2k+1} - 1) / 2$ (`pellIndex`), where $M_k = P_{2k+1}$ (`pellM`) satisfies $Q_{2k+1}^2 - 2 M_k^2 = -1$ and $2 N_k^2 + 2 N_k + 1 = M_k^2$, the simple continued fraction `GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))` exhibits an anomalous cubic third partial quotient.

Every theorem, lemma, proposition, and concrete partial-quotient formula in `arXiv:2607.04077v1` is proved under standard Lean axioms:

1. **Main Continued-Fraction Theorem (`sqrt_zeta3Tail_pellIndex_continuedFraction`)**:
   For every $k \ge 3$, the simple continued fraction of $\sqrt{\zeta(3) - S_{N_k}}$ has head $0$ and initial partial denominators
   $$M_k - 1,\quad 1,\quad 6 M_k^3 + 12 M_k - 2,\quad 1,\quad \Bigl\lfloor \frac{10 M_k - 261}{261} \Bigr\rfloor,\quad \Bigl\lfloor \frac{261}{r_k} \Bigr\rfloor + \epsilon_k,$$
   where $r_k = (10 M_k) \bmod 261$ (`pellMod`) has minimal period $60$, satisfies $8 \le r_k \le 253$, and $\epsilon_k = -1$ (`pellEps`) when $r_k \mid 261$ (occurring precisely at $r_k = 29$, i.e. $k \equiv 57, 62 \pmod{60}$) and $\epsilon_k = 0$ otherwise. Threshold sharpness at $k = 1, 2$ (`not_partDen_two_formula_at_one`, `sqrt_zeta3Tail_pellIndex_two_partDen_three`, `not_main_cf_formula_at_two`) and concrete intended-domain evaluations at $k = 3, 4, 57$ (`sqrt_zeta3Tail_pellIndex_three_witness`, `sqrt_zeta3Tail_pellIndex_four_witness`, `sqrt_zeta3Tail_pellIndex_fiftySeven_partDen_five`) are also established.
2. **Euler–Maclaurin Enclosure and Pell-Index Laurent Inversion (`zeta3Tail_enclosure`, `inv_sqrt_zeta3Tail_pellIndex_approx`)**:
   Exact telescoping representation $R_N = \varphi(N + 1) - \sum_{m=0}^\infty D(m + N + 1)$ using the order-$j^{-18}$ antidifference $\varphi(j)$, rational defect $D(j) = -\mathrm{Num}(j) / (420 j^{18}(j + 1)^{18})$, two-sided rational enclosures of $R_N$, rational $\sqrt{2}$-cancellation of $R_{N_k}$ in $M_k$ to $O(M_k^{-16})$, and degree-$11$ Laurent expansion of $1 / \sqrt{R_{N_k}}$ in $M_k$ to $O(M_k^{-13})$ for all $k \ge 1$.
3. **Gosper's Bihomographic State Machine and Quasi-Polynomial Prefix of $g(N) = \sqrt{R_N / 2}$ (`GosperTensor`, `gosperState`, `halfTailSqrt_continuedFraction_prefix`, `halfTailSqrt_pellIndex_partDens`)**:
   Formalization of Gosper's $2 \times 2 \times 2$ bihomographic tensor, ingestion rules, the quotient ring $\mathcal{R} = \mathbb{Z}[M, Q, Y] / (Q^2 - 2 M^2 + 1, Y^2 - 2 Y - 1)$ with Pell-index specialization `gosperEvalHom`, the exact closed-form Gosper identity for $1 / \sqrt{R_{N_k}}$ in terms of the continued-fraction tail $x_r$ of $g(N_k)$ and $Y = 1 + \sqrt{2}$, and proof that the leading substitution $x_r = 2 Q_{2k+1}$ yields $\sqrt{M_k^2 + 1 / (8 Q_{2k+1}^2)} > M_k$ outside $(M_k - 1, M_k)$. In addition, using a sharpened degree-$7$ Laurent enclosure (`two_mul_invSqrtTwoTail_bounds_deg7`), the explicit initial partial-quotient formulas `\eqref{eq:gcf}` ($g(N) = [0;\, 2N + 1,\, 4N + 2,\, \lfloor (12N + 6) / 19 \rfloor,\, \ldots]$ for all $N \ge 2$) and `\eqref{eq:gcf-pell}` ($\mathrm{PQ}_1(g(N_k)) = Q_{2k+1}$, $\mathrm{PQ}_2(g(N_k)) = 2 Q_{2k+1}$ for all $k \ge 1$, including $k = 1$) of Conjecture 4.1 / Open Problem 1 are proved unconditionally under standard Lean axioms. The open infinite-depth quasi-polynomiality question for all depths $m \ge 0$ of $g(N)$ is recorded as the `Prop` definition `HalfTailQuasiPolynomialConjecture` (never assumed as an axiom), with its initial depths $m = 0, 1, 2$ (periods $1, 1, 19$) proved unconditionally.
4. **Rationalization of $1 / \sqrt{R_N}$ (`ratSeriesApprox`, `pellRatApprox`, `pellRatApprox_mem_Ioo`)**:
   Factorization $1 / \sqrt{R_N} = \sqrt{2}\,f(1 / N)$, Pell convergent gap identities $(Q_{2k+1} / (M_k \sqrt{2}))^2 = 1 - 1 / (2 M_k^2)$, and both derivations localizing $z_{Q/M}(N_k) \in (M_k - 1, M_k)$ and $\lfloor z_{Q/M}(N_k) \rfloor = M_k - 1$ (both from the leading Laurent bounds + $Q_{2k+1}^2 = 2 M_k^2 - 1$ without degree-$18$ expansion, and via `pellRemainder`).

## Section-to-Module Mapping

| Paper Section / Result (`q2.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §1.1 Pell numbers, indices $N_k$, and modular orbit (`\eqref{eq:pell}`, `\eqref{eq:pell-Nk}`, §6 Open Problem 2) | [`PellArithmetic.lean`](Papers/arxiv_2607_04077/PellArithmetic.lean) | `pellP`, `pellQ`, `pellM`, `pellIndex`, `pellQ_sq_sub_two_mul_pellP_sq`, `two_mul_pellIndex_sq_add`, `pellMod`, `pellEps`, `pellMod_periodic`, `pellMod_minimal_period`, `nine_not_dvd_pellM`, `pellMod_ne_zero`, `pellMod_dvd_twoSixtyOne_iff_modEq`, `pellMod_orbit_mul_le`, `pqFiveFormula_mem_Icc`, `card_filter_pqFiveFormula_eq_one` |
| §2 Euler–Maclaurin antidifference, defect, telescoping enclosure, and general-$N$ series (`\eqref{eq:phidef}`–`\eqref{eq:enclosure}`, `\eqref{eq:fdef}`) | [`EulerMaclaurin.lean`](Papers/arxiv_2607_04077/EulerMaclaurin.lean) | `zeta3PartialSum`, `zeta3Tail`, `hasSum_zeta3Tail`, `emAntidiff`, `emDefect`, `emDefectNum`, `emDefect_eq_neg_div`, `zeta3Tail_eq_emAntidiff_sub_tsum`, `zeta3Tail_enclosure_tight`, `zeta3Tail_enclosure`, `halfTailSqrt`, `invSqrtTwoTail`, `two_mul_invSqrtTwoTail_bounds`, `invSqrtTwoTail_series_approx`, `pellTailApprox`, `pellInvSqrtApprox` |
| §1.2 & §2–3 Pell-index inversion, CF chain Steps 0–5, Main Theorem, growth rates, witnesses, and sharpness (`\label{thm:main}`, `\eqref{eq:eps}`) | [`ContinuedFractionChain.lean`](Papers/arxiv_2607_04077/ContinuedFractionChain.lean) | `zeta3Tail_pellIndex_approx`, `inv_sqrt_zeta3Tail_pellIndex_approx`, `exists_const_inv_sqrt_zeta3Tail_pellIndex_approx`, `pellRemainder`, `pellRemainder_approx`, `sqrt_zeta3Tail_pellIndex_continuedFraction`, `tendsto_partDen_zero_div_pellM`, `tendsto_partDen_two_div_pellM_cube`, `tendsto_partDen_four_div_pellM`, `sqrt_zeta3Tail_pellIndex_three_witness`, `sqrt_zeta3Tail_pellIndex_fiftySeven_partDen_five`, `not_partDen_two_formula_at_one`, `not_main_cf_formula_at_two` |
| §4–5 & §6 Open Problem 1: Gosper bihomographic state, CF prefix of $g(N)$, ring $\mathcal{R}$, and rationalization | [`GosperRationalization.lean`](Papers/arxiv_2607_04077/GosperRationalization.lean) | `GosperTensor`, `GosperTensor.ingestX_eval`, `GosperTensor.ingestY_eval`, `gosperInit_eval_halfTailSqrt`, `two_mul_invSqrtTwoTail_bounds_deg7`, `halfTailSqrt_continuedFraction_prefix`, `halfTailSqrt_pellIndex_partDens`, `HalfTailQuasiPolynomialConjecture`, `pellSilverRatio`, `GosperRing`, `gosperEvalHom`, `gosperState`, `inv_sqrt_zeta3Tail_pellIndex_eq_gosperState`, `gosperLeadingRatio_sq`, `not_gosperLeadingRatio_mem_Ioo_sub_one`, `ratSeriesApprox`, `pellRatApprox`, `pellRatApprox_bounds_from_leading`, `pellRatApprox_mem_Ioo`, `pellRatApprox_cf_h` |
| Root umbrella module | [`../arxiv-2607.04077.lean`](Papers/arxiv_2607_04077/) | Re-exports all four modules above |
