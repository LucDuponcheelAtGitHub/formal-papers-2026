# Formalization of Aghajani–Kinnunen (`arXiv:2601.21594v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor typographical discrepancies and edge-case conventions observed while formalizing the compiled source `pams.tex` (`arXiv:2601.21594v1`, 2026-01-29).

1. **Conjugate exponent formula in Remark 2.2 (`pams.tex`, line 352)**:
   - *Source text*: `"Then $g^{p-1}\in L^q$, $q=\frac{q}{q-1}$, and by replacing $g$ with $g^{p-1}$ in Lemma 2.1, we obtain ..."`
   - *Discrepancy*: The Hölder conjugate exponent is $q = \frac{p}{p-1}$ rather than $q = \frac{q}{q-1}$.
   - *Formalization*: Formalized with `conjExpReal p = p / (p - 1)` in `Papers.arxiv_2601_21594.Defs` and `Papers.arxiv_2601_21594.TwoFunctionBounds` (`reverse_minkowski_of_one_lt`).

2. **Parameter range in Remark 2.4 (`pams.tex`, lines 514 and 550, Eq. (2.6))**:
   - *Source text*: Eq. (2.6) states
     $$\bigl|\overline{J}_p(f,g) - \underline{J}_p(f,g)\bigr| \le p 2^{p-1} \biggl|\frac{\|f g^{\frac{1}{p-1}}\|_{p-1}}{\|g^q\|_{p-1}} - \frac{\|f g^{p-1}\|_1}{\|g\|_p^p}\biggr|, \quad p \in (1, \infty),$$
     and line 550 concludes the proof of Eq. (2.6) with `"we obtain (2.6) for $p\in[2,\infty)$. The case $p\in(0,1)$ follows similarly."`
   - *Discrepancy*: The complementary case for $p \in (1, \infty)$ is $p \in (1, 2]$ rather than $p \in (0, 1)$. For $p \in (0, 1)$, the auxiliary function $H(t) = (1+t)^p - t^p$ on $(0, \infty)$ has derivative $H'(t) = p(1+t)^{p-1} - p t^{p-1}$ satisfying $\lim_{t \to 0^+} H'(t) = -\infty$, so $H$ is not globally Lipschitz on $[0, \infty)$ with constant $p 2^{p-1}$ (for instance, at $p = 1/2$, $f = \varepsilon \mathbf{1}_{(0,1)}$, and $g = \mathbf{1}_{(0,2)}$ with $0 < \varepsilon \le 1$, we have $\|f\|_{1/2} = \varepsilon \le 4 = \|g\|_{1/2}$, $T_1 = \varepsilon/2$, and $T_2 = 0$ since $(f g^{-2})^{-1/2} = +\infty$ on $(1,2)$, so $|\overline{J}_{1/2}(f,g) - \underline{J}_{1/2}(f,g)|$ scales like $\sqrt{\varepsilon/2}$ as $\varepsilon \to 0^+$ while the right-hand side of Eq. (2.6) is $\frac{\varepsilon}{4\sqrt{2}} = O(\varepsilon)$).
   - *Formalization*: Formalized for all $p \in (1, \infty)$ (both $p \in [2, \infty)$ and $p \in (1, 2]$) in `Papers.arxiv_2601_21594.TwoFunctionApplications` (`abs_upperJ_sub_lowerJ_le_error`).

3. **Subdomain notation in Example 2.5 (`pams.tex`, line 570)**:
   - *Source text*: `"when $\|\psi_2\|_{L^p(\Omega_2)}>0$ is sufficiently small"`
   - *Discrepancy*: Line 560 introduces the disjoint measurable sets as $A$ and $B$ (with $\psi_1, \psi_2 \in L^p(B)$), so $\Omega_2$ denotes $B$.
   - *Formalization*: Formalized uniformly over all nonnegative $\psi_2$ with $\psi_2 \mathbf{1}_B \in L^p(\mu)$ and $0 < \|\psi_2 \mathbf{1}_B\|_p < \delta$ on disjoint measurable sets `A` and `B` in `Papers.arxiv_2601_21594.EqualityAndComparison` (`example_lt_mooneyBound_eventually_small` for $2 < p$ and `example_mooneyBound_lt_eventually_small` for $1 < p < 2$).

4. **Extended-valued vs. real-valued norms in Lemma 2.1 and Remark 2.2 for $p \in (0, 1)$**:
   - *Convention*: For $p \in (0, 1)$, the conjugate exponent $q = p/(p-1)$ is negative and the paper works in $[0, \infty]$ where the reverse inequalities $\|fg\|_1 \ge \|g\|_q (\|f + g^{1/(p-1)}\|_p - \|g^{1/(p-1)}\|_p)$ and $\|f + g\|_p \le \|g\|_p + \|f g^{p-1}\|_1 / \|g\|_p^{p-1}$ hold trivially whenever the integral of $fg$ or $fg^{p-1}$ is infinite. In `Papers.arxiv_2601_21594.TwoFunctionBounds`, `norm_sub_norm_le_eLpNorm_mul_of_lt_one` and `reverse_minkowski_eLpNorm_of_lt_one` formalize these inequalities directly in extended-valued `eLpNorm` / `lintegral` (`ℝ≥0∞`) form with no `Integrable` hypotheses on $g^q$, $fg$, or $fg^{p-1}$. Because `MeasureTheory.lpNorm` is real-valued in Mathlib (returning `0` for non-integrable functions), the companion real-valued statements `norm_sub_norm_le_norm_mul_of_lt_one` and `reverse_minkowski_of_lt_one` add explicit `Integrable` hypotheses to record the finite-integral regime.

5. **Non-degeneracy hypothesis $p \ne 2$ in Remark 2.4's equality criterion**:
   - *Convention*: Remark 2.4 characterizes equality $\overline{J}_p(f,g) = \underline{J}_p(f,g)$ via equality in Hölder's inequality Eq. (2.7), concluding that when $\|f^{p-1}g\|_1 \ne 0$ and $\|g\|_p \ne 0$, equality holds if and only if $\alpha f = \beta g$ a.e. on $\{g \ne 0\}$ for some $\alpha, \beta > 0$. At $p = 2$, Eq. (2.7) degenerates to an identity and $\overline{J}_2(f,g) = \underline{J}_2(f,g)$ holds identically for all $f, g$. The formalization `upperJ_eq_lowerJ_iff_disjoint_or_proportional` in `Papers.arxiv_2601_21594.EqualityAndComparison` therefore includes the explicit hypothesis $p \ne 2$.

6. **Positive $L^p$ integral of $\psi_1$ on $B$ in Example 2.5**:
   - *Convention*: In Example 2.5, $f = \alpha \phi \chi_A + \psi_1 \chi_B$ and $g = \beta \phi \chi_A + \psi_2 \chi_B$ with $\psi_1, \psi_2 \in L^p(B)$, $\psi_1, \psi_2 \ge 0$. When $\psi_2 \equiv 0$, if $\psi_1 = 0$ a.e. on $B$, then $\beta f = \alpha g$ a.e. everywhere and equality also holds in the Ivanisvili–Mooney bound Eq. (1.4). To guarantee strict improvement over Eq. (1.4) for $p \ne 2$ (both at $\psi_2 = 0$ and uniformly on a small $L^p(B)$ ball), `example_eq_and_lt_mooneyBound_of_zero`, `example_lt_mooneyBound_eventually_small`, `example_eq_and_mooneyBound_lt_of_zero`, and `example_mooneyBound_lt_eventually_small` in `Papers.arxiv_2601_21594.EqualityAndComparison` explicitly assume that $\int_B \psi_1^p > 0$.

## Source & Attribution

- **Title**: *New inequalities related to sums of $L^p$ functions in connection with Carbery's problems*
- **Author(s)**: Asadollah Aghajani, Juha Kinnunen
- **Copyright**: Copyright © 2026 Asadollah Aghajani, Juha Kinnunen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.21594 (`arXiv:2601.21594v1`); arXiv math.FA (2026-01-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This package formalizes Asadollah Aghajani and Juha Kinnunen, *"New inequalities related to sums of $L^p$ functions in connection with Carbery's problems"*, `arXiv:2601.21594v1` (`pams.tex`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` `MeasureTheory.lpNorm` and `MeasureTheory.MemLp` carriers inside `namespace Papers.arxiv_2601_21594`.

## Module Overview & Source Correspondence

| Module | Source Reference (`pams.tex`) | Formalized Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2601_21594.Defs` | Section 1 (definitions of $\overline{J}_p$, $\underline{J}_p$, and Eq. (1.4)) | `conjExpReal`, `upperJRatio`, `lowerJRatio`, `upperJ`, `lowerJ`, `mooneyGamma`, `mooneyBound`, and congruence, nonnegativity, disjoint-support, and difference identities |
| `Papers.arxiv_2601_21594.ReverseLp` | Sections 2–3 background (reverse Hölder/Minkowski, Clarkson, Hanner) | Reverse Hölder and reverse Minkowski inequalities for $0 < p < 1$, Clarkson/Hanner unit-sphere bounds, and auxiliary $L^p$ integrability lemmas |
| `Papers.arxiv_2601_21594.ElementaryInequalities` | Section 1 (Eq. (1.8) and $C'_p$), Example 2.5, Lemma 3.1 (Eqs. (3.1)–(3.4)) | `cpConst`, `cpPrimeConst`, `phiRatio`, `rpow_sum_le_sum_rpow_add_cpConst`, `rpow_sum_ge_sum_rpow_add_cpPrimeConst`, `rpow_add_ge_mooney`, `rpow_add_le_mooney`, `lt_mooneyScalarRHS_of_two_lt`, `mooneyScalarRHS_lt_of_lt_two` |
| `Papers.arxiv_2601_21594.SequenceBounds` | Theorem 1.2 (Eqs. (1.7)–(1.9) and infinite-series criteria), Section 3 | `lpNorm_sum_rpow_le`, `lpNorm_sum_rpow_ge`, `lpNorm_sum_le_of_sum_rpow_le`, `memLp_tsum_of_summable_rpow_of_bdd_pairProdSum`, `summable_rpow_and_bdd_pairProdSum_of_memLp_tsum` |
| `Papers.arxiv_2601_21594.TwoFunctionBounds` | Lemma 2.1, Remark 2.2 | `norm_mul_le_norm_sub_norm_of_one_lt`, `norm_sub_norm_le_norm_mul_of_lt_one`, `norm_sub_norm_le_eLpNorm_mul_of_lt_one`, `reverse_minkowski_of_one_lt`, `reverse_minkowski_of_lt_one`, `reverse_minkowski_eLpNorm_of_lt_one`, `continuousOn_integral_add_mul_rpow`, `hasDerivAt_integral_add_mul_rpow` |
| `Papers.arxiv_2601_21594.MainTwoFunctionTheorem` | Theorem 1.1 (Eq. (1.5)), Section 2 | `lpNorm_add_rpow_div_le_upperJ_of_two_le`, `lowerJ_le_lpNorm_add_rpow_div_of_two_le`, `main_ineq_of_two_le`, `upperJ_le_lpNorm_add_rpow_div_of_le_two`, `lpNorm_add_rpow_div_le_lowerJ_of_le_two`, `main_ineq_of_le_two`, `main_ineq_eq_of_proportional_right`, `main_ineq_eq_of_disjoint` |
| `Papers.arxiv_2601_21594.TwoFunctionApplications` | Remark 2.3 (Eqs. (2.2)–(2.5)), Remark 2.4 (Eqs. (2.6)–(2.8)) | `upperJRatio_le_lpNorm_div`, `lpNorm_add_rpow_le_convex_comb_of_two_le`, `mooneyLower_le_lowerJ_of_two_le`, `lowerJ_le_mooneyLower_of_le_two`, `lpNorm_sub_rpow_le_of_two_le`, `lpNorm_sub_rpow_ge_of_le_two`, `integral_mul_rpow_sub_one_le_holder`, `lowerJRatio_le_upperJRatio_of_two_le`, `upperJRatio_le_lowerJRatio_of_le_two`, `abs_upperJ_sub_lowerJ_le_error` |
| `Papers.arxiv_2601_21594.EqualityAndComparison` | Remark 2.4 equality criterion, Example 2.5 | `upperJ_eq_lowerJ_iff_disjoint_or_proportional`, `example_eq_and_lt_mooneyBound_of_zero`, `example_lt_mooneyBound_eventually_small`, `example_eq_and_mooneyBound_lt_of_zero`, `example_mooneyBound_lt_eventually_small` |

See `## Formalization Notes` for minor typographical discrepancies and edge-case conventions in `pams.tex` (`arXiv:2601.21594v1`).
