# The Bombieri--van der Poorten Formula for Partial Quotients of Higher Degree Algebraic Irrationals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karsten Müller's paper on the Bombieri--van der Poorten formula for regular continued-fraction partial quotients of algebraic irrationals $\alpha = \sqrt[m]{k}$.

## Source & Attribution

- **Title**: *The Bombieri--van der Poorten Formula for Partial Quotients of Higher Degree Algebraic Irrationals*
- **Author(s)**: Karsten Müller
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.00571 (`arXiv:2603.00571v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All declarations live in `namespace Papers.arxiv_2603_00571` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using Mathlib's regular continued fraction definitions (`GenContFract.of`, `Real.convergent`).

1. **Section 1 — Algebraic Decomposition ([`Basic.lean`](Papers/arxiv_2603_00571/Basic.lean))**:
   Defines the real $m$-th root $\alpha = \sqrt[m]{k}$, integer continuants $p_n, q_n, p_{n-1}, q_{n-1}$, complete quotients $\theta_n$, partial quotients $b_n$, fractional remainders $\delta_n$, algebraic distance $d_n = \lvert p_n^m - k q_n^m \rvert$, leading approximation term $H_n = \frac{m p_n^{m-1}}{d_n q_n}$, algebraic linearization error $V_n^{(m)}$, and remainder $R_n = V_n^{(m)} - \frac{q_{n-1}}{q_n}$, establishing Equations (1)–(8) and $\theta_n = H_n + R_n$.
2. **Section 2 — Global Stability in the Cubic Case ([`CubicStability.lean`](Papers/arxiv_2603_00571/CubicStability.lean))**:
   Proves Lemma 2.1 ($\lvert V_n \rvert = \frac{2 x_n + \alpha}{q_n^2(x_n^2 + x_n \alpha + \alpha^2)}$ and $\mathrm{sgn}(V_n) = \mathrm{sgn}(x_n - \alpha)$), Theorem 2.1 ($\lvert R_n \rvert < 1$ and $-1 < R_n < 0$ for all convergents of $\alpha = \sqrt[3]{k}$ with $q_n \ge 2$), Theorem 2.2 ($H_n - 2 < b_{n+1} \le H_n$ when $x_n > \alpha$ and $q_n \ge 2$), and the sign-repaired Bombieri--van der Poorten floor formulas with exact fractional-part thresholds in Theorem 2.3 and Subsection 2.1.
3. **Sections 3 & 4 — General Degree $m \ge 2$ ([`GeneralDegree.lean`](Papers/arxiv_2603_00571/GeneralDegree.lean))**:
   Proves an exact algebraic factorization of $V_n^{(m)}$ cancelling $\lvert x_n - \alpha \rvert$, derives an explicit quadratic decay constant $K(m, \alpha) = m^2 (\alpha + 1)^{m-2} / \alpha^{m-1}$ with $\lvert V_n^{(m)} \rvert \le K(m, \alpha)/q_n^2$ for all $n \ge 0$, proves eventual stability $-1 < R_n < 0$ (hence $\lvert R_n \rvert < 1$) and the full window bounds $b_{n+1} \le H_n$ and $b_{n+1} + 2 > H_n$ of Theorem 3.1 for all sufficiently large $n$ (both convergents from above and from below), and proves Equation (13) ($b_{n+1} = \lfloor H_n + R_n \rfloor$ when $\lvert R_n \rvert < 1$) and the sign-repaired conditional floor formula of Theorem 4.1.
4. **Section 5 — Higher-Degree Counterexample & Sign/Sharpness Witnesses ([`Counterexamples.lean`](Papers/arxiv_2603_00571/Counterexamples.lean))**:
   Verifies $\alpha = \sqrt[10]{50}$ at $n = 1$ ($p_1/q_1 = 3/2$, $q_1 = 2$, $d_1 = 7849$, $H_1 = 98415/7849$, $b_2 = 11$, $R_1 = \theta_1 - H_1 < -1$, $\lvert R_1 \rvert > 1$), proves concrete disproof witnesses on $\alpha = \sqrt[3]{3}$, $\alpha = \sqrt[3]{262}$, $\alpha = \sqrt[3]{2}$, and $\alpha = \sqrt[3]{17}$ for the sign and threshold adjustments below, and proves sharpness witnesses for $\varepsilon_n = 0$ on $\alpha = \sqrt[3]{2}$.

## Formalization Notes

All source citations refer to the compiled LaTeX file `Bombieri_Van_der_Poorren_formula.tex` (`arXiv:2603.00571v1`).

1. **Alternating sign in Equations (1)–(2)** (`Bombieri_Van_der_Poorren_formula.tex:34–47`, `arXiv:2603.00571v1`):
   Equations (1) and (2) write $\theta_n + \frac{q_{n-1}}{q_n} = \frac{1}{q_n (q_n \alpha - p_n)} = \frac{1}{q_n^2 \lvert x_n - \alpha \rvert}$, omitting the alternating factor $(-1)^n$ (equivalently, absolute value bars around $q_n \alpha - p_n$) before Equation (4) restores $\lvert q_n \alpha - p_n \rvert$.
   - *Counterexample*: `Papers.arxiv_2603_00571.counterexample_eq_one_two_sign` ($\alpha = \sqrt[3]{3}$, $n = 1$, where $q_1 \alpha - p_1 = 2\alpha - 3 < 0$).
   - *Sharp repair*: Since $p_{n-1} q_n - p_n q_{n-1} = (-1)^n$, the exact identity is $\theta_n + \frac{q_{n-1}}{q_n} = \frac{(-1)^n}{q_n(q_n\alpha - p_n)} = \frac{1}{q_n^2 \lvert x_n - \alpha \rvert}$, proved in `Papers.arxiv_2603_00571.completeQuot_add_prevCfDen_div_cfDen_signed` and `Papers.arxiv_2603_00571.completeQuot_add_prevCfDen_div_cfDen`.

2. **Sign and threshold adjustments in Theorem 2.3, Subsection 2.1, and Theorem 4.1** (`Bombieri_Van_der_Poorren_formula.tex:255–345` and `440–451`, `arXiv:2603.00571v1`):
   With $V_n = \frac{q_n}{d_n}(2 x_n^2 - x_n \alpha - \alpha^2)$ and $A_n = H_n - \frac{q_{n-1}}{q_n}$, the complete quotient decomposes as $\theta_n = A_n - V_n = A_n + V_n^{(3)}$:
   - In Theorem 2.3 (lines 255–337), for convergents from above ($x_n > \alpha$, $q_n \ge 2$), the proof writes $-1 < A_n - \theta_n \le 0$ instead of $0 < A_n - \theta_n < 1$, stating $b_{n+1} = \lfloor A_n \rfloor + \varepsilon_n$ with $\varepsilon_n \in \{0, 1\}$ and claiming $\varepsilon_n = 0$ whenever $\{A_n\} \neq 0$.
   - In Subsection 2.1 (lines 339–345), for convergents from below ($x_n < \alpha$, $q_n \ge 2$), the source states $H_n \le b_{n+1} < H_n + 2$ and $\varepsilon_n \in \{-1, 0\}$.
   - In Theorem 4.1 (lines 440–451), for $\lvert V_n^{(m)} \rvert < 1$, the source states $b_{n+1} = \lfloor A_n \rfloor + \varepsilon_n$ with $\varepsilon_n \in \{0, 1\}$ without restricting the sign of $V_n^{(m)}$.
   - *Counterexamples*:
     - `Papers.arxiv_2603_00571.counterexample_cubic_three_above` ($\alpha = \sqrt[3]{3}$, $n = 1$, $x_1 = 3/2 > \alpha$, $q_1 = 2$, $\lfloor A_1 \rfloor = 4$, $b_2 = 3 = \lfloor A_1 \rfloor - 1 \notin \{4, 5\}$, $\lvert V_1 \rvert = \lvert V_1^{(3)} \rvert < 1$).
     - `Papers.arxiv_2603_00571.counterexample_cubic_262_above_nonzero_fract` ($\alpha = \sqrt[3]{262}$, $n = 1$, $x_1 = 13/2 > \alpha$, $q_1 = 2$, $\{A_1\} = 1/101 \ne 0$, yet $b_2 = 1 \ne 2 = \lfloor A_1 \rfloor$).
     - `Papers.arxiv_2603_00571.counterexample_cubic_two_below` ($\alpha = \sqrt[3]{2}$, $n = 2$, $x_2 = 5/4 < \alpha$, $q_2 = 4$, $H_2 = 25/4$, $b_3 = 5 < H_2$).
     - `Papers.arxiv_2603_00571.counterexample_cubic_seventeen_below` ($\alpha = \sqrt[3]{17}$, $n = 2$, $x_2 = 5/2 < \alpha$, $q_2 = 2$, $H_2 = 75/22$, $\lfloor A_2 \rfloor = 2$, $b_3 = 3 = \lfloor A_2 \rfloor + 1 \notin \{1, 2\}$).
   - *Sharp repairs*:
     - For $x_n > \alpha$ and $q_n \ge 2$ ($0 < V_n < 1$): $\varepsilon_n \in \{-1, 0\}$ and $\varepsilon_n = 0 \iff V_n \le \mathrm{fract}(A_n)$ (`Papers.arxiv_2603_00571.partialQuot_three_floor_of_gt`, `Papers.arxiv_2603_00571.partialQuot_three_floor_of_gt_eq_zero`, `Papers.arxiv_2603_00571.partialQuot_three_floor_of_gt_eq_zero_iff`).
     - For $x_n < \alpha$ and $q_n \ge 2$ ($-1 < V_n < 0$, $-1 < R_n < 0$): $H_n - 2 < b_{n+1} \le H_n$, $\varepsilon_n \in \{0, 1\}$, and $\varepsilon_n = 0 \iff \mathrm{fract}(A_n) - V_n < 1$ (`Papers.arxiv_2603_00571.partialQuot_three_bounds_of_lt`, `Papers.arxiv_2603_00571.partialQuot_three_floor_of_lt`, `Papers.arxiv_2603_00571.partialQuot_three_floor_of_lt_eq_zero_iff`).
     - For general degree $m \ge 2$ with $\lvert V_n^{(m)} \rvert < 1$: $\varepsilon_n \in \{-1, 0, 1\}$ unconditionally, $\varepsilon_n \in \{0, 1\}$ when $0 \le V_n^{(m)} < 1$, and $\varepsilon_n \in \{-1, 0\}$ when $-1 < V_n^{(m)} \le 0$ (`Papers.arxiv_2603_00571.partialQuot_floor_of_abs_algCorrTerm_lt_one`, `Papers.arxiv_2603_00571.partialQuot_floor_of_algCorrTerm_nonneg_lt_one`, `Papers.arxiv_2603_00571.partialQuot_floor_of_algCorrTerm_nonpos_gt_neg_one`).

3. **Index typo in Equation (17)** (`Bombieri_Van_der_Poorren_formula.tex:470–476`, `arXiv:2603.00571v1`):
   Lines 470 and 475 write $\theta_2 \approx 11.2689$ and $R_1 = \theta_2 - H_1 \approx -1.2696$, whereas the complete quotient at $n = 1$ (whose floor is $b_2 = 11$) is $\theta_1 \approx 11.2689$ (while $\theta_2 < 5$).
   - *Verification*: `Papers.arxiv_2603_00571.counterexample_ten_fifty_eq_seventeen_index` and `Papers.arxiv_2603_00571.counterexample_ten_fifty` verify $\theta_2 < 5 < \theta_1$, $R_1 = \theta_1 - H_1 \ne \theta_2 - H_1$, and $R_1 < -1$.

## Module Structure

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2603_00571/Basic.lean) | Section 1, Eqs. (1)–(8) | `realNthRoot`, `cfNum`, `cfDen`, `completeQuot`, `partialQuot`, `algDist`, `leadingTerm`, `algCorrTerm`, `remainderTerm`, `completeQuot_eq_leadingTerm_add_remainderTerm` |
| [`CubicStability.lean`](Papers/arxiv_2603_00571/CubicStability.lean) | Section 2, Lemma 2.1, Thms. 2.1–2.3, Subsec. 2.1 | `cubicCorrTerm`, `abs_cubicCorrTerm_eq`, `abs_remainderTerm_three_lt_one`, `partialQuot_three_bounds_of_gt`, `partialQuot_three_floor_of_gt`, `partialQuot_three_floor_of_gt_eq_zero_iff`, `partialQuot_three_floor_of_lt`, `partialQuot_three_floor_of_lt_eq_zero_iff` |
| [`GeneralDegree.lean`](Papers/arxiv_2603_00571/GeneralDegree.lean) | Sections 3–4, Thm. 3.1, Eq. (13), Thm. 4.1 | `abs_algCorrTerm_eq`, `abs_algCorrTerm_le`, `eventually_abs_remainderTerm_lt_one`, `eventually_partialQuot_bounds`, `partialQuot_eq_floor_of_abs_remainderTerm_lt_one`, `partialQuot_floor_of_abs_algCorrTerm_lt_one` |
| [`Counterexamples.lean`](Papers/arxiv_2603_00571/Counterexamples.lean) | Section 5 & sign/sharpness witnesses | `irrational_realNthRoot_ten_fifty`, `counterexample_ten_fifty`, `counterexample_ten_fifty_eq_seventeen_index`, `counterexample_eq_one_two_sign`, `counterexample_cubic_three_above`, `counterexample_cubic_262_above_nonzero_fract`, `counterexample_cubic_two_below`, `counterexample_cubic_seventeen_below`, `witness_cubic_two_zero_offset` |
