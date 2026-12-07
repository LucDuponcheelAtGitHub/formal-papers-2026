# Sets whose differences avoid a bracket quadratic (`arXiv:2608.30078v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Khalid Younis, *Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078v1`).

## Source & Attribution

- **Title**: *Sets whose differences avoid a bracket quadratic*
- **Author(s)**: Khalid Younis
- **Copyright**: Copyright © 2026 Khalid Younis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30078 (`arXiv:2608.30078v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For real numbers $\beta$ such that $\beta$ and $\beta^2$ are irrational and non-Liouville, any finite set $A \subseteq \{1, \dots, N\}$ avoiding differences $a - a' = n\lfloor \beta n \rfloor$ ($a \neq a'$, $n \in \mathbb{N}$) satisfies $|A| \le 2 N^{1 - c}$ for a constant $c = c(\beta) > 0$. More generally, for $\ell \in \mathbb{Z}$, an integer-valued rational polynomial $Q \in \mathbb{Q}[n]$ with $\deg Q \ge 1$ and $Q(0) = 0$, and a polynomial $R \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$ with $\deg R \ge 1$ and $R(0) = 0$ such that either $R^2 \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$ or ($R^2 \in \mathbb{Q}[n]$ and $R$ is not a constant multiple of $Q$), any set $A \subseteq \{1, \dots, N\}$ avoiding $a - a' = Q(n)\lfloor R(n) + \ell \rfloor$ satisfies $|A| \le 2 N^{1 - c}$ for a constant $c = c(Q, R, \ell) > 0$.

The formalization establishes:
1. **Total quantitative nilmanifold equidistribution** (`PaperLib.Dynamics.NilfactorGowers.TotalEquidistribution`): derives total $\delta$-equidistribution along arithmetic progressions in both second-kind Malcev coordinates (`QuotientGroup.coord_malcev_total_dichotomy`) and filtered Malcev nilmanifolds (`QuotientGroup.green_tao_total_equidistribution`), together with multidimensional Euclidean torus corollaries (`QuotientGroup.weyl_torus_total_dichotomy`), proved from single-scale Green–Tao equidistribution (`QuotientGroup.green_tao_nilmanifold_equidistribution`) and progression smoothness pullbacks (`AddCircle.smoothnessNorm_progression_pullback`).
2. **van der Corput cosine-polynomial framework** (`Papers.arxiv-2608.30078.VanDerCorput`): proves that the quantitative van der Corput property implies intersectivity ($|A| \le 2 a_0 N$), establishes the greedy lower bound $|A| \ge N / (2|S| + 1) \gg N^{1/2}$, and constructs the exponential-sum bridge from $\Re \sum_{1 \le n \le X} e(-\theta h(n)) \ge -X^{1 - c'}$ to $|A| \le 2 N^{1 - c}$.
3. **Heisenberg nilmanifold descent and major/minor arc estimates for bracket quadratics** (`Papers.arxiv-2608.30078.{HeisenbergNilmanifolds,APPartition,QuadraticEquid,QuadraticMajorArcs,FresnelPositivity}`): formalizes the three-step descent $G_1/\Gamma_1 \to G_2/\Gamma_2 \to G_3/\Gamma_3$ on `TauCeti.HeisenbergGroup ℝ`, major and minor arc estimates for both $\beta^2 \notin \mathbb{Q}$ and $\beta^2 \in \mathbb{Q}$, generalized Fresnel integral positivity for all degrees $d \ge 2$, and **Theorem 1.1**.
4. **General bracket polynomials** (`Papers.arxiv-2608.30078.{BinomialPoly,BracketPolyEquid,BracketPolyDichotomy,BracketPolyMajorArcs,BracketPolyCollinear,BracketPolyMain}`): formalizes binomial-basis coefficient transfers, Lemma 7.1, all three major/minor arc regimes (Lemmas 7.2, 7.3, and 7.4), positivity at major arcs, **Theorem 1.2** in both cases, and unconditional non-vacuity witnesses (`witness_sqrt_two_add_one_mainthm1`, `witness_polythm_case1`, `witness_polythm_case2`).

## Module Structure

### Reusable PaperLib Module
- `PaperLib/Dynamics/NilfactorGowers/TotalEquidistribution.lean` — Theorem 2.1 (`QuotientGroup.green_tao_total_equidistribution`, `QuotientGroup.coord_malcev_total_dichotomy`, `QuotientGroup.weyl_torus_total_dichotomy`, and negative-exponent sharpness `QuotientGroup.not_hasTotalOrbitDichotomy_neg_exponent`).

### Paper Modules (`namespace Papers.arxiv_2608_30078`)
- `Papers/arxiv-2608.30078.lean` — Root export module re-exporting all 13 paper modules.
- `Papers/arxiv-2608.30078/Defs.lean` — Additive character `e`, `IsNonLiouville` ($\leftrightarrow \neg\mathrm{Liouville}$), irrationality exponent lower bounds via `TauCeti.irrationalityExponent`, polynomial predicates (`NonLiouvillePoly`, `NotRatPoly`, `IsRatPoly`, `IsIntValuedPoly`, `HasIntClearingDen`), and modular orthogonality sums.
- `Papers/arxiv-2608.30078/BinomialPoly.lean` — Binomial-basis expansion `binomCoeff`, change-of-basis identities, downward product induction, irrationality exponent transfer, Lemma 7.1 (`exists_irrational_sq_binomCoeff_gt_deg`), and quadratic irrational factorization when $R^2 \in \mathbb{Q}[n]$.
- `Papers/arxiv-2608.30078/VanDerCorput.lean` — Cosine polynomials, `IsVanDerCorputSeq`, `IsIntersectiveSeq`, van der Corput $\implies$ intersective, greedy lower bound, and exponential-sum-to-avoidance bridge.
- `Papers/arxiv-2608.30078/FresnelPositivity.lean` — Generalized Fresnel integral positivity $\int_0^T \cos(2\pi w^d)\,dw \ge 1/200$ for all $d \ge 2$ and $T \ge 1/100$.
- `Papers/arxiv-2608.30078/APPartition.lean` — Arithmetic progression partitioning, Riemann sum integral approximation, and piecewise floor integration.
- `Papers/arxiv-2608.30078/HeisenbergNilmanifolds.lean` — Coordinate Malcev bridge for $G_1/\Gamma_1 = \mathrm{Heis}_3(\mathbb{R})/\mathrm{Heis}_3(\mathbb{Z})$, subnilmanifolds $G_2/\Gamma_2$ and $G_3/\Gamma_3$, observables $F_i, \Psi_i$, left-Malcev Lipschitz bounds, and cube Haar integrals.
- `Papers/arxiv-2608.30078/QuadraticEquid.lean` — Lemmas 3.1, 3.2, 4.1, 4.2, and 5.1 for $n\lfloor \beta n \rfloor$.
- `Papers/arxiv-2608.30078/QuadraticMajorArcs.lean` — Lemmas 5.2, 5.3, Lemma 1.3, and Theorem 1.1 (`card_avoids_bracket_quad_le`).
- `Papers/arxiv-2608.30078/BracketPolyEquid.lean` — Polynomial sequences $\widetilde{g_1}, \widetilde{g_2}, \widetilde{g_3}$, $G_1/\Gamma_1$ equidistribution/approximation, and $G_2/\Gamma_2$ total equidistribution cancellation.
- `Papers/arxiv-2608.30078/BracketPolyDichotomy.lean` — $G_2/\Gamma_2$ major-arc dichotomies across all three regimes ($R^2 \notin \mathbb{Q}[n]$, $R^2 \in \mathbb{Q}[n]$ non-collinear, $R^2 \in \mathbb{Q}[n]$ collinear) and $G_3/\Gamma_3$ total equidistribution.
- `Papers/arxiv-2608.30078/BracketPolyMajorArcs.lean` — Lemmas 7.2 and 7.3.
- `Papers/arxiv-2608.30078/BracketPolyCollinear.lean` — Lemma 7.4 (collinear $R^2 \in \mathbb{Q}[n]$ major/minor arc estimate).
- `Papers/arxiv-2608.30078/BracketPolyMain.lean` — Major-arc positivity for bracket polynomials, Theorem 1.2 in both cases (`card_avoids_bracket_poly_le` and `card_avoids_bracket_poly_sq_rat_le`), and non-vacuity witnesses.

## Source Correspondence

| Source Label (`main.tex`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| **Theorem 1.1** (`mainthm1`, line 70) | `Papers.arxiv_2608_30078.card_avoids_bracket_quad_le` | `QuadraticMajorArcs.lean` |
| Lower bound remark (line 79) | `Papers.arxiv_2608_30078.exists_avoidsDiffSet_card_ge` | `VanDerCorput.lean` |
| **Theorem 1.2**, Case 1 (`polythm`, line 85) | `Papers.arxiv_2608_30078.card_avoids_bracket_poly_le` | `BracketPolyMain.lean` |
| **Theorem 1.2**, Case 2 (`polythm`, line 88) | `Papers.arxiv_2608_30078.card_avoids_bracket_poly_sq_rat_le` | `BracketPolyMain.lean` |
| van der Corput $\implies$ intersective (line 95) | `Papers.arxiv_2608_30078.isIntersectiveSeq_of_isVanDerCorputSeq` | `VanDerCorput.lean` |
| **Lemma 1.3** (`nonnegative`, line 111) | `Papers.arxiv_2608_30078.re_expSum_quad_ge_neg_pow` | `QuadraticMajorArcs.lean` |
| **Theorem 2.1** (`GTequid`, line 168) | `QuotientGroup.green_tao_total_equidistribution` | `PaperLib.Dynamics.NilfactorGowers.TotalEquidistribution` |
| **Lemma 3.1** (`equidG1`, line 240) | `Papers.arxiv_2608_30078.expSum_quad_le_of_equidG1` | `QuadraticEquid.lean` |
| **Lemma 3.2** (`delta1equid`, line 271) | `Papers.arxiv_2608_30078.exists_approx_of_not_equidG1` | `QuadraticEquid.lean` |
| **Lemma 4.1** (`totalequidg2`, line 332) | `Papers.arxiv_2608_30078.expSum_quad_le_of_totalequidG2` | `QuadraticEquid.lean` |
| **Lemma 4.2** (`delta2equid`, line 437) | `Papers.arxiv_2608_30078.eq_zero_and_small_t_of_not_totalequidG2` | `QuadraticEquid.lean` |
| **Lemma 5.1** (`equidg3`, line 504) | `Papers.arxiv_2608_30078.totalequidG3_of_small_q` | `QuadraticEquid.lean` |
| **Lemma 5.2** (`majorarcest`, line 519) | `Papers.arxiv_2608_30078.major_arc_asymp_quad`, `major_minor_arc_quad` | `QuadraticMajorArcs.lean` |
| **Lemma 5.3** (`majorarcrootestimate`, line 618) | `Papers.arxiv_2608_30078.major_arc_asymp_quad_sq_rat`, `major_minor_arc_quad_sq_rat` | `QuadraticMajorArcs.lean` |
| **Lemma 7.1** (`squarecoeff`, line 774) | `Papers.arxiv_2608_30078.exists_irrational_sq_binomCoeff_gt_deg` | `BinomialPoly.lean` |
| **Lemma 7.2** (`majorbracketlemma`, line 794) | `Papers.arxiv_2608_30078.major_arc_asymp_bracket`, `major_minor_arc_bracket` | `BracketPolyMajorArcs.lean` |
| **Lemma 7.3** (`majorbracketlemmaii`, line 855) | `Papers.arxiv_2608_30078.major_minor_arc_bracket_sq_rat_noncollinear` | `BracketPolyMajorArcs.lean` |
| **Lemma 7.4** (Major/minor arcs III, line 873) | `Papers.arxiv_2608_30078.major_arc_asymp_bracket_collinear`, `major_minor_arc_bracket_collinear` | `BracketPolyCollinear.lean` |
| Non-vacuity witness (**Theorem 1.1**, line 74) | `Papers.arxiv_2608_30078.witness_sqrt_two_add_one_mainthm1` | `BracketPolyMain.lean` |
| Non-vacuity witnesses (**Theorem 1.2**) | `Papers.arxiv_2608_30078.witness_polythm_case1`, `witness_polythm_case2` | `BracketPolyMain.lean` |

## Formalization Notes

Formalization of Khalid Younis, *Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078v1`).

- **Typographical clarifications in Lemma 7.2 (`main.tex`, lines 840 and 846)**: In the proof of Lemma 7.2 (`majorbracketlemma`), line 840 writes $|P(n)-Q(n)R(n)-P(n_{j,k})-Q(n_{j,k})R(n_{j,k})|$ with a minus sign in place of $+$ before $Q(n_{j,k})R(n_{j,k})$, and line 846 writes $(P(j)-Q(j))m)$ in place of $P(j)-Q(j)m$; the formalization uses the corrected algebraic expressions in `major_arc_asymp_bracket`.
