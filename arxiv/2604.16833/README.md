# Sharp Estimates of Hankel Determinants for Certain Classes of Convex Univalent Functions (`arXiv:2604.16833v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, zero-`sorry`, zero-megatheorem Lean 4 formalization of:

> Vasudevarao Allu and Shobhit Kumar, *Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions*, `arXiv:2604.16833v1` (2026), <https://arxiv.org/abs/2604.16833>.

Every definition, geometric admissibility criterion, auxiliary lemma, Hankel determinant bound, Bernstein polynomial enclosure, and holomorphic extremal function in Sections 1–3 of the paper is formalized over genuine holomorphic functions `f : ℂ → ℂ` on the open unit disc `Metric.ball (0 : ℂ) 1` using Mathlib and shared univalent-function carriers (`Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.IsSchwarzMap`, `Complex.IsSubordinate`, `Complex.IsStarlikeUnivalent`, `Complex.IsConvexAnalytic`, `Complex.IsMaMindaFunction`, `Complex.IsMaMindaConvex`, `Complex.taylorCoeffZero`, and `Complex.taylorHankelDet`).

## Mathematical Overview

For real parameter $t \in \mathbb{R}$ (with rational specialization $t = m / n$, $m, n \in \mathbb{N}$), consider the quadratic holomorphic kernel
$$\varphi_t(z) = 1 + z + t z^2 \qquad (z \in \mathbb{D} = B(0, 1))$$
and the associated Ma–Minda subclass $\mathcal{C}(\varphi_t)$ of normalized analytic functions $f(z) = z + \sum_{n=2}^\infty a_n z^n$ on $\mathbb{D}$ satisfying the subordination
$$1 + \frac{z f''(z)}{f'(z)} \prec \varphi_t(z).$$

1. **Quadratic Ma–Minda Admissibility (Sections 1–2):**
   - $\varphi_t$ is univalent on $\mathbb{D}$ if and only if $|t| \le 1 / 2$ (for $t \ge 0$, if and only if $t \le 1 / 2$; for $t = m / n$ with $n > 0$, if and only if $2 m \le n$).
   - The shifted normalized polynomial $g_t(z) = \varphi_t(z) - 1 = z + t z^2$ belongs to the starlike univalent class $\mathcal{S}^*$ if and only if $|t| \le 1 / 2$, in which case $\varphi_t(\mathbb{D})$ is star-convex with respect to $\varphi_t(0) = 1$.
   - For $t \ge 0$, $\operatorname{Re} \varphi_t(z) > 0$ for all $z \in \mathbb{D}$ if and only if $t \le (2 + \sqrt{2}) / 4$.
   - Combining all Ma–Minda conditions ($\varphi_t(0) = 1$, $\varphi_t'(0) > 0$, symmetry $\varphi_t(\bar{z}) = \overline{\varphi_t(z)}$, univalence, starlikeness with respect to $1$, and $\operatorname{Re} \varphi_t > 0$ on $\mathbb{D}$), $\varphi_t$ is a Ma–Minda function if and only if $t \in [0, 1 / 2]$, ensuring $\mathcal{C}(\varphi_t) \subset \mathcal{C} \subset \mathcal{S}$.

2. **Sharp Second Hankel Determinant Bound $|H_2(2)|$ (Section 3, First Main Theorem):**
   For every $t \in [0, 1 / 2]$ and every $f \in \mathcal{C}(\varphi_t)$, the second Hankel determinant $H_2(2)(f) = a_2 a_4 - a_3^2$ satisfies the sharp piecewise estimate
   $$|H_2(2)(f)| \le \begin{cases}
     \dfrac{1}{36}, & 0 \le t \le \dfrac{1}{4}, \\[6pt]
     \dfrac{1}{144}\left(4 + \dfrac{(4 t - 1)^2}{8 + 20 t - 16 t^2}\right), & \dfrac{1}{4} \le t \le \dfrac{1}{2},
   \end{cases}$$
   with equality attained on $\mathbb{D}$ by the holomorphic solutions of $1 + z f''(z) / f'(z) = \varphi_t(w(z))$ for $w(z) = z^2$ ($0 \le t \le 1 / 4$) and $w_x(z) = z(x - z) / (1 - x z)$ with $x = \sqrt{(4 t - 1) / (4 + 10 t - 8 t^2)}$ ($1 / 4 \le t \le 1 / 2$).

3. **Sharp Third Hankel Determinant Bound $|H_3(1)|$ (Section 3, Second Main Theorem):**
   For every $t \in [0, 1 / 2]$ and every $f \in \mathcal{C}(\varphi_t)$, the third Hankel determinant $H_3(1)(f) = 2 a_2 a_3 a_4 - a_3^3 - a_4^2 + a_3 a_5 - a_2^2 a_5$ satisfies the sharp uniform estimate
   $$|H_3(1)(f)| \le \frac{1}{144},$$
   proved via the Prokhorov–Szynal Schwarz coefficient representation, reduction of $8640 |H_3(1)|$ to the four-variable polynomial majorants $H \le H_1 \le \max(G_1, G_2)$, endpoint $t$-convexity of $G_1$ on $[0, 1 / 2]$, bivariate Bernstein subdivision enclosures plus direct $Q_{11} = [0, 1 / 4]^2$ quadratic bounds for $G_0$ and $G_{1/2}$, and trivariate Bernstein subdivision enclosures for $G_2$. Equality is attained on $\mathbb{D}$ for every $t \in [0, 1 / 2]$ by the holomorphic solution of $1 + z f''(z) / f'(z) = \varphi_t(z^3)$.

## Module Structure

- `Papers/arxiv_2604_16833.lean`: Root umbrella module re-exporting all six submodules.
- `Papers/arxiv_2604_16833/QuadraticMaMinda.lean`: Sections 1 and 2 — definitions of `quadMaMinda`, `quadMaMindaRat`, `quadShift`, and `quadBoundaryPoly`, and necessary and sufficient conditions for univalence, starlikeness with respect to $1$, positive real part, and Ma–Minda admissibility on `Metric.ball (0 : ℂ) 1`.
- `Papers/arxiv_2604_16833/SchwarzSubordination.lean`: Section 3 preliminaries — Taylor expansions of $H_2(2)$ and $H_3(1)$, rotational invariance of $\mathcal{C}(\Phi)$ and Hankel norms, WLOG reduction to a Schwarz witness with real $c_1 \ge 0$, the Choi–Kim–Sugawa quadratic disc lemma (both literal-formula counterexamples and the sharp repaired theorem), the Prokhorov–Szynal fourth Schwarz coefficient parameterization, the holomorphic integral construction `subordConvexFun`, and fifth-order ODE Taylor coefficient formulas.
- `Papers/arxiv_2604_16833/SecondHankel.lean`: Section 3 first main theorem — algebraic reduction of $144 H_2(2)$, sharp piecewise upper bound `secondHankelBound t`, holomorphic extremal realizations `extremalH2Low`, `extremalH2High`, and `extremalH2`, and bundled `IsGreatest` and `sSup` sharpness theorems.
- `Papers/arxiv_2604_16833/BernsteinBivariate.lean`: General bivariate Bernstein enclosure principle over `bernstein`, majorant hierarchy $H \le H_1 \le \max(G_1, G_2)$, $t$-convexity of $G_1$, all eighteen bivariate Bernstein subdivision bounds for $G_0$ and $G_{1/2}$, direct $Q_{11}$ quadratic bounds, and $G_1(p, x, t) \le 60$.
- `Papers/arxiv_2604_16833/BernsteinTrivariate.lean`: General trivariate Bernstein enclosure principle over `bernstein`, whole-cube bound $G_2 \le 1217 / 20$, four-subregion bound $G_2 \le 39295 / 768 < 60$, and master bound $H(p_1, x, y, t) \le 60$.
- `Papers/arxiv_2604_16833/ThirdHankel.lean`: Section 3 second main theorem — algebraic reduction of $8640 H_3(1)$, sharp upper bound `‖taylorHankelDet f 3 1‖ ≤ 1 / 144`, cubic-subordination holomorphic extremal `extremalH3`, and bundled `IsGreatest` and `sSup` sharpness theorems.

## Paper-to-Lean Correspondence

| Paper Reference (`GEN_CON_H.tex`) | Mathematical Content | Lean Declarations (`Papers.arxiv_2604_16833`) |
| --- | --- | --- |
| Preamble (`GEN_CON_H.tex:L107-112`, `Lemma 1`, `Theorem 1`, `Corollary 2`) | LaTeX theorem-environment macros `\blem`, `\bthm`, `\bcor` instantiated in Sections 2–3 | `exists_prokhorovSzynal_schwarz_coeff_repr`, `norm_taylorHankelDet_two_two_le`, `norm_taylorHankelDet_three_one_le`, `isConvexAnalytic_of_isMaMindaConvex_quadMaMinda` |
| Sec. 1 (`ll. 172–246`) | Classes $\mathcal{A}, \mathcal{S}, \mathcal{S}^*, \mathcal{C}$, Ma–Minda $\mathcal{C}(\varphi)$, $\varphi_t(z) = 1 + z + t z^2$, $\varphi_{m,n}(z)$ | `Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.IsStarlikeUnivalent`, `Complex.IsConvexAnalytic`, `Complex.IsMaMindaFunction`, `Complex.IsMaMindaConvex`, `quadMaMinda`, `quadMaMindaRat` |
| Sec. 2.1 (`ll. 247–339`) | Univalence of $\varphi_t$ on $\mathbb{D}$ iff $|t| \le 1 / 2$ (and $2 m \le n$ for $n > 0$) | `quadMaMinda_sub_quadMaMinda`, `injOn_quadMaMinda_ball_iff`, `injOn_quadMaMinda_ball_iff_of_nonneg`, `injOn_quadMaMindaRat_ball_iff` |
| Sec. 2.2 (`ll. 340–426`) | Starlikeness of $\varphi_t$ w.r.t. $1$ iff $|t| \le 1 / 2$ | `quadShift`, `starConvex_one_image_quadMaMinda_iff`, `re_logDeriv_quadShift_pos_iff`, `isStarlikeUnivalent_quadShift_iff_abs_le`, `starConvex_one_image_quadMaMinda_of_abs_le`, `injOn_and_starConvex_quadMaMinda_iff_of_nonneg`, `isStarlikeUnivalent_quadShift_rat_iff` |
| Sec. 2.3 (`ll. 427–551`) | $\operatorname{Re} \varphi_t(z) > 0$ on $\mathbb{D}$ iff $t \le (2 + \sqrt{2}) / 4$; Ma–Minda admissibility iff $t \in [0, 1 / 2]$ | `quadBoundaryPoly`, `quadBoundaryPoly_nonneg_on_Icc_iff`, `re_quadMaMinda_pos_on_ball_iff`, `re_quadMaMindaRat_pos_on_ball_iff`, `isMaMindaFunction_quadMaMinda_iff`, `isMaMindaFunction_quadMaMindaRat_iff`, `isConvexAnalytic_of_isMaMindaConvex_quadMaMinda`, `isSchlicht_of_isMaMindaConvex_quadMaMinda`, `convex_image_of_isMaMindaConvex_quadMaMinda` |
| Sec. 3, Eqs. `(3.1)`–`(3.4)`, `(3.13)` | Hankel determinant $H_q(n)$, expansions of $H_2(2)$ and $H_3(1)$, Carathéodory class $\mathcal{P}$, rotational invariance | `Complex.taylorHankelDet`, `taylorHankelDet_two_two`, `taylorHankelDet_three_one_factored`, `Complex.IsNormalizedCaratheodory`, `isMaMindaConvex_conj_unit`, `norm_taylorHankelDet_conj_unit_two_two`, `norm_taylorHankelDet_conj_unit_three_one`, `exists_rotated_schwarz_nonneg_deriv` |
| Sec. 3, Lemma 3.1 (`\label{lemma2}`, `GEN_CON_H.tex:L586-619`) | Choi–Kim–Sugawa quadratic disc maximization (literal counterexamples + repaired sharp theorem) | `choiKimSugawaRLiteral`, `choiKimSugawaYLiteral`, `choiKimSugawaYLiteral_counterexample_first`, `choiKimSugawaRLiteral_counterexample_second`, `not_forall_isGreatest_choiKimSugawaYLiteral`, `choiKimSugawaYLiteral_eq_of_mul_nonneg`, `isGreatest_quad_disc_choiKimSugawaY`, `sSup_quad_disc_choiKimSugawaY` |
| Sec. 3, Lemma 3.2 (`\label{lemma3}`, `GEN_CON_H.tex:L623-642`) | Prokhorov–Szynal representation of $c_2, c_3, c_4$ for Schwarz maps with $c_1 \ge 0$ | `exists_prokhorovSzynal_schwarz_coeff_repr` |
| Sec. 3, Eqs. `(3.7)`–`(3.8)`, `(3.14)` | Subordination ODE integral solution and Taylor formulas for $a_2, a_3, a_4, a_5$ | `subordLogKernel`, `subordConvexFun`, `one_add_mul_deriv_div_subordConvexFun`, `isMaMindaConvex_subordConvexFun`, `taylorCoeffZero_of_quadMaMinda_subord` |
| Sec. 3, Theorem 3.1 (`GEN_CON_H.tex:L643-658`) & Eqs. `(3.9)`–`(3.12)` (`ll. 643–952`) | Sharp piecewise bound on $|H_2(2)|$ over $\mathcal{C}(\varphi_t)$ and holomorphic extremals $f_1, f_2$ | `secondHankelBound`, `taylorHankelDet_two_two_of_quadMaMinda_subord`, `taylorHankelDet_two_two_prokhorov_repr`, `norm_prokhorov_two_two_le_secondHankelAuxF1`, `norm_taylorHankelDet_two_two_le`, `norm_taylorHankelDet_two_two_rat_le`, `extremalH2Low`, `deriv_extremalH2Low`, `extremalH2High`, `extremalH2`, `isGreatest_norm_taylorHankelDet_two_two`, `sSup_norm_taylorHankelDet_two_two`, `isGreatest_norm_taylorHankelDet_two_two_rat` |
| Sec. 3, Eqs. `(3.15)`–`(3.16)` & Majorants (`ll. 990–1129`) | Expansion of $8640 H_3(1)$, blocks $A_1, B_1, C_1, D_1$, majorants $H \le H_1 \le \max(G_1, G_2)$, $t$-convexity of $G_1$ | `taylorHankelDet_three_one_of_quadMaMinda_subord`, `hankelThreeBlockA`, `hankelThreeBlockB`, `hankelThreeBlockC`, `hankelThreeBlockD`, `taylorHankelDet_three_one_prokhorov_repr`, `norm_prokhorov_three_one_le_majorant`, `hankelThreeMajorant_le_quadMajorant`, `hankelThreeQuadMajorant_le_max`, `secondDeriv_hankelThreeEdgeOne_nonneg`, `hankelThreeEdgeOne_le_max_endpoints` |
| Sec. 3, Bivariate Bernstein & $Q_{11}$ Bounds (`ll. 1130–1691`) | Bivariate Bernstein enclosures for $G_0, G_{1/2}$, direct $Q_{11}$ quadratic bounds, $G_1 \le 60$ | `bivariate_bernstein_le_of_forall_le`, `hankelThreeEdgeOneZero_bounds_summary`, `hankelThreeEdgeOneHalf_bounds_summary`, `hankelThreeEdgeOneZero_le_q11_quad`, `hankelThreeEdgeOneHalf_le_q11_quad`, `hankelThreeEdgeOneZero_le_sixty`, `hankelThreeEdgeOneHalf_le_sixty`, `hankelThreeEdgeOne_le_sixty`, `hankelThreeEdgeOne_zero_zero` |
| Sec. 3, Trivariate Bernstein Bounds (`ll. 1692–2200`) | Trivariate Bernstein enclosures $G_2 \le 1217 / 20$, refined $G_2 \le 39295 / 768 < 60$, master $H \le 60$ | `trivariate_bernstein_le_of_forall_le`, `hankelThreeCubePoly`, `hankelThreeEdgeZero_le_whole`, `hankelThreeCubePoly_subregion_bounds`, `hankelThreeEdgeZero_le_refined`, `hankelThreeMajorant_le_sixty` |
| Sec. 3, Theorem 3.2 (`GEN_CON_H.tex:L953-962`) & Sharpness (`ll. 953–962`, `2197–2266`) | Sharp bound $|H_3(1)| \le 1 / 144$ over $\mathcal{C}(\varphi_t)$ and cubic holomorphic extremal $f_3$ | `norm_taylorHankelDet_three_one_le`, `norm_taylorHankelDet_three_one_rat_le`, `extremalH3`, `isMaMindaConvex_extremalH3`, `deriv_extremalH3`, `taylorHankelDet_extremalH3`, `isGreatest_norm_taylorHankelDet_three_one`, `sSup_norm_taylorHankelDet_three_one`, `isGreatest_norm_taylorHankelDet_three_one_rat` |

## Formalization Notes

### Transcription Discrepancies in the Auxiliary Quadratic Disc Lemma

In Section 3 (`GEN_CON_H.tex:586-619`), the paper restates Lemma 2 of J. H. Choi, Y. C. Kim, and T. Sugawa (*A general approach to the Fekete–Szegö problem*, J. Math. Soc. Japan **59** (2007), 707–727) for $\max_{|z| \le 1} |A + B z + C z^2|$ ($A, B, C \in \mathbb{R}$). In case `(ii)` ($A C < 0$), two algebraic transcription slips appear relative to Choi–Kim–Sugawa:

1. In both interior range conditions (`GEN_CON_H.tex:604-605`), the factor $-4 A C (C^{-2} - 1)$ is printed as $-4 A C (C^2 - 1)$. At $(A, B, C) = (1, 0, -1 / 2)$, the printed formula `choiKimSugawaYLiteral` evaluates to $0$, whereas $|A + B z + C z^2| + 1 - |z|^2 = 2$ at $z = 0 \in \overline{\mathbb{D}}$ (`choiKimSugawaYLiteral_counterexample_first` and `not_forall_isGreatest_choiKimSugawaYLiteral`).
2. In the first branch of $R(A, B, C)$ (`GEN_CON_H.tex:613`), $|A| + |B| - |C|$ is printed as $|A| + |B| + |C|$. At $(A, B, C) = (2, 4, -1 / 4)$, the printed expression `choiKimSugawaRLiteral` gives $25 / 4$, whereas the true maximum on $\overline{\mathbb{D}}$ is $23 / 4$ (`choiKimSugawaRLiteral_counterexample_second`).

For $A C \ge 0$, the printed expression agrees identically with Choi–Kim–Sugawa (`choiKimSugawaYLiteral_eq_of_mul_nonneg`). Moreover, `\label{lemma2}` is not used in the proofs of either main Hankel determinant theorem in `GEN_CON_H.tex`, so no main theorem or downstream estimate in the paper is affected. Both the compiled shared-carrier counterexamples and the sharp repaired maximization theorems (`isGreatest_quad_disc_choiKimSugawaY` and `sSup_quad_disc_choiKimSugawaY`) are included in `SchwarzSubordination.lean`.

### Intermediate Monomial Bound in the Direct Subsquare Estimate

In the direct quadratic estimate for $G_0(p, x)$ on the subsquare $Q_{11} = [0, 1 / 4] \times [0, 1 / 4]$ (`GEN_CON_H.tex:1616`), one intermediate monomial upper bound is printed as $36 p^5 x^2 \le \frac{9}{16} p^2$ rather than $36 p^5 x^2 \le 36 (1 / 4)^3 (1 / 4)^2 p^2 = \frac{9}{256} p^2$. Using the exact bound $\frac{9}{256} p^2$, the combined coefficient of $p^2$ is $-\frac{98837}{1024} \le -96$, so the paper's displayed quadratic inequality $G_0(p, x) \le 60 - 96 p^2 - 47 x^2 + 42 p x \le 60 - 75 p^2 - 26 x^2 \le 60$ (`GEN_CON_H.tex:1627-1636`) holds verbatim (`hankelThreeEdgeOneZero_le_q11_quad`).

### Nonvanishing Derivative Guard and Starlikeness Convention

In Lean 4, division by zero defaults to `0`, so `Complex.IsMaMindaConvex` records the standard domain guard `∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0` alongside subordination of $1 + z f''(z) / f'(z)$ (holomorphy of $1 + z f''(z) / f'(z)$ on $\mathbb{D}$ classically forces $f'$ to have no zeros on $\mathbb{D}$). In Section 2, starlikeness of $\varphi_t$ on $\mathbb{D}$ with respect to $\varphi_t(0) = 1$ follows the standard univalent-function definition $g_t(z) = \varphi_t(z) - 1 \in \mathcal{S}^*$ (`isStarlikeUnivalent_quadShift_iff_abs_le`), and we also record the geometric `StarConvex ℝ 1` image property (`starConvex_one_image_quadMaMinda_of_abs_le` and `injOn_and_starConvex_quadMaMinda_iff_of_nonneg`).

## Source & Attribution

- **Title:** *Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions*
- **Authors:** Vasudevarao Allu and Shobhit Kumar
- **Source Identifier:** `arXiv:2604.16833v1` (`arXiv:2604.16833v1`), <https://arxiv.org/abs/2604.16833>
- **Copyright:** Copyright © 2026 Vasudevarao Allu and Shobhit Kumar
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — summary at <https://creativecommons.org/licenses/by/4.0/> and full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties:** In accordance with Section 5 of CC BY 4.0, the original work is provided "as-is" and "as-available", without representations or warranties of any kind, whether express, implied, statutory, or other.
- **Modifications / Adaptation Notice:** This directory is an AI-generated adaptation that translates and formalizes the mathematical definitions, lemmas, theorems, Bernstein enclosures, and extremal constructions of `arXiv:2604.16833v1` into Lean 4 (`Papers/arxiv_2604_16833.lean` and `Papers/arxiv_2604_16833/*.lean`), licensed under Apache-2.0.
- **Non-Endorsement:** Nothing in this formalization constitutes or implies endorsement, sponsorship, or review by Vasudevarao Allu or Shobhit Kumar.
