# Formalization of `arXiv:2601.02929v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Abdulamin Ismailov, *"With what probability does an inscribed triangle contain a given point?"* (`arXiv:2601.02929v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No mathematical discrepancies or errata were encountered when formalizing the paper. Every step of Ismailov's proof of Theorem 1.1 is formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In the statement of Theorem 1.1, triangle containment is expressed using the closed convex hull `convexHull ℝ {A, B, C}`, which agrees with the paper's open-interior phrasing up to a measure-zero set of degenerate sidelines (proved in `ae_nondegenerate_sidelines`).

Source paper: Abdulamin Ismailov, *"With what probability does an inscribed triangle contain a given point?"* (`arXiv:2601.02929v1`, `uncia.tex`).

## Source & Attribution

- **Title**: *With what probability does an inscribed triangle contain a given point?*
- **Author(s)**: Abdulamin Ismailov
- **Copyright**: Copyright © 2026 Abdulamin Ismailov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02929 (`arXiv:2601.02929v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Given a circle of center $O$ and radius $R > 0$ in the Euclidean plane and a point $X$ with $\mathrm{dist}(X, O) \le R$, let $r = \mathrm{dist}(X, O) / R \in [0, 1]$. Choosing three points $A, B, C$ independently and uniformly on the circle, Theorem 1.1 (Equation (3)) establishes that the probability that $X$ lies in the triangle $ABC$ is
$$
P(r) = \frac{1}{4} - \frac{3}{2\pi^2} \mathrm{Li}_2(r^2),
$$
where $\mathrm{Li}_2(z) = \sum_{n=1}^{\infty} z^n / n^2$ is the dilogarithm function.

The formalization faithfully follows Ismailov's proof:
1. Pointwise geometric identities linking the triangle containment indicator $[X \in ABC]$, the oriented half-plane sign $\mathcal{R}(X, \overrightarrow{AB})$, and the orientation sign $\widehat{ABC}$ (Section 1.2 and Section 2.1).
2. Measure-theoretic calculus of conditions over the normalized uniform probability measure on the unit circle, deriving the linear equation $P(r) = -\frac{1}{2} + \frac{3}{2} \int_C \left(\int_A \mathcal{R}(A, \overrightarrow{XC})\,d\mu\right)^2 d\mu + 3 P(r)$ and its solution $P(r) = \frac{1}{4} - \frac{3}{4} \int_C \left(\int_A \mathcal{R}(A, \overrightarrow{XC})\,d\mu\right)^2 d\mu$ (Section 2.1).
3. Evaluation of the inner arc-difference integral via inscribed angles to obtain $P(r) = \frac{1}{4} - \frac{3}{2\pi^3} I(r)$ with $I(r) = \int_0^{2\pi} \arg(1 - r e^{i\theta})^2 \, d\theta$, differentiation under the integral sign for $r \in (0, 1)$, evaluation of the resulting unit-circle contour integral via Cauchy's integral formula, and integration to $I(r) = \pi \mathrm{Li}_2(r^2)$ for all $r \in [0, 1]$ (Section 2.2).
4. Scaling and translation invariance to arbitrary circles of center $O$ and radius $R > 0$ in both $\mathbb{C}$ and `EuclideanSpace ℝ (Fin 2)`, together with endpoint values $P(0) = 1/4$ and $P(1) = 0$, dilogarithm series and ray-integral identities, and the introductory center-containment characterization (non-obtuse inscribed triangles and barycentric $1/4$ area ratio).

Expository remarks in the introduction mentioning two related geometric probability problems from the literature (Karamata 1962 / Bortolotto–Victor 2025 on random chord intersections, and a Stack Exchange problem on three tangent circles) and the plot in Figure 3 are background discussion rather than claims proved in this paper.

## Module Structure

- `Papers/arxiv_2601_02929.lean`: Top-level export module (`Papers.arxiv_2601_02929`).
- `Papers/arxiv_2601_02929/Notation.lean`: Section 1.2 definitions (`inTriangle`, `rightSign`, `clockwiseSign`) and Section 2.1 pointwise relations (`relation_one`, `relation_two`, `relation_three`).
- `Papers/arxiv_2601_02929/CalculusOfConditions.lean`: Uniform circle probability measure (`circleUniformMeasure`), a.e. non-degeneracy, rotation invariance (`triangleProb_eq_norm`), and Section 2.1 integral identities (`triangleProb_eq_two_mul_clockwise`, `triangleProb_eq_three_mul_clockwise_rightSign`, `clockwise_rightSign_eq_full_integral`, `integral_rightSign_eq_zero`, `integral_rightSign_mul_eq`, `triangleProb_linear_eq`, `triangleProb_eq_quarter_sub_integral_sq`).
- `Papers/arxiv_2601_02929/ContourIntegral.lean`: Section 2.2 arc-difference integral (`inner_rightSign_integral_eq`), radial derivative (`hasDerivAt_argSqIntegral`), Cauchy contour evaluation (`contour_integral_eq`, `hasDerivAt_argSqIntegral_eq`), and dilogarithm closed form (`argSqIntegral_eq_pi_mul_polylog`, `argSqIntegral_eq_pi_mul_tauCeti_polylog_re`, `argSqIntegral_eq_neg_pi_mul_integral`).
- `Papers/arxiv_2601_02929/MainResults.lean`: Headline Theorem 1.1 in $\mathbb{C}$ (`main_theorem`, `main_theorem_tauCeti`) and `EuclideanSpace ℝ (Fin 2)` (`main_theorem_euclidean`), Equation (19) (`triangleProb_eq_exact_integral`), endpoint values (`triangleProb_zero`, `triangleProb_one`, `main_theorem_center`, `main_theorem_boundary`), dilogarithm identities (`dilogarithm_hasSum`, `dilogarithm_eq_ray_integral`, `dilogarithm_zero`, `dilogarithm_one`), and the introductory center-containment characterization (`origin_mem_convexHull_iff_nonobtuse`, `barycentric_nonobtuse_measure_ratio`).

## Statement Correspondence

| Paper Reference (`uncia.tex`) | Lean Declaration (`Papers.arxiv_2601_02929`) |
| --- | --- |
| Fig. 1 (`uncia.tex:54-91`) | `origin_mem_convexHull_iff_nonobtuse` |
| Fig. 2 (`uncia.tex:92-126`) | `barycentric_nonobtuse_measure_ratio` |
| Eq. (2) (`uncia.tex:127`) | `triangleProb_zero`, `triangleProb_one`, `main_theorem_center`, `main_theorem_boundary` |
| Theorem 1.1, Eq. (3) (`uncia.tex:131-136`) | `main_theorem`, `main_theorem_tauCeti`, `main_theorem_euclidean`, `triangleProb_eq_polylog` |
| Eq. (4), Eq. (5) (`uncia.tex:139-142`) | `dilogarithm_hasSum`, `dilogarithm_eq_ray_integral` |
| $\mathrm{Li}_2(0) = 0$, $\mathrm{Li}_2(1) = \pi^2/6$ (`uncia.tex:168`) | `dilogarithm_zero`, `dilogarithm_one` |
| Section 1.2, Eqs. (7)–(9) (`uncia.tex:211-213`) | `inTriangle`, `rightSign`, `clockwiseSign` |
| Eq. (10), Fig. 5 (`uncia.tex:230`) | `relation_one` |
| Eq. (11) (`uncia.tex:265`) | `triangleProb_eq_three_mul_clockwise_rightSign` |
| Eq. (12), Eq. (13) (`uncia.tex:268-270`) | `relation_two`, `clockwise_rightSign_eq_full_integral` |
| Eq. (14) (`uncia.tex:273-276`) | `integral_rightSign_eq_zero` |
| Eq. (15), Fig. 6 (`uncia.tex:281-319`) | `relation_three`, `relation_three_of_intersect`, `relation_three_of_not_intersect` |
| Eq. (16) (`uncia.tex:323`) | `integral_rightSign_mul_eq` |
| Eq. (17), Eq. (18) (`uncia.tex:327-335`) | `triangleProb_linear_eq`, `triangleProb_eq_quarter_sub_integral_sq` |
| Section 2.2 arc difference, Fig. 7 (`uncia.tex:340-366`) | `inner_rightSign_integral_eq`, `angle_circleMap_sub_eq_abs_arg` |
| Eq. (19) (`uncia.tex:368`) | `triangleProb_eq_exact_integral` |
| Eq. (20) (`uncia.tex:373-375`) | `hasDerivAt_arg_one_sub_mul_exp`, `hasDerivAt_argSqIntegral` |
| Contour integral & residue (`uncia.tex:378-384`) | `contour_integral_eq`, `hasDerivAt_argSqIntegral_eq` |
| $I(r) = \pi \mathrm{Li}_2(r^2)$ (`uncia.tex:387`) | `argSqIntegral_eq_pi_mul_polylog`, `argSqIntegral_eq_neg_pi_mul_integral` |
