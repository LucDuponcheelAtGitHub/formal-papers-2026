# On the Approximation of Permutons (`arXiv:2605.02298v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Balázs Maga, *"On the approximation of permutons"* (`arXiv:2605.02298v1`).

## Formalization Notes

The notes below record compiled mathematical discrepancies observed during the Lean 4 formalization of Balázs Maga, *"On the approximation of permutons"* (`arXiv:2605.02298v1`, `approximation_paper__1_.tex`), together with verified Lean counterexamples and amended statements.

### 1. Figure 2 Caption (Section 1.1)

In Section 1.1 (`approximation_paper__1_.tex`), Figure 2 considers the mixture permuton $\mu$ from Figure 1 — placing mass $1/2$ uniformly along the lower-left diagonal segment $((0, 0), (1/2, 1/2))$ and mass $1/2$ uniformly on the upper-right square $[1/2, 1]^2$ (`fig1Permuton`) — and compares it with $\widehat{\pi}$ for $\pi = 12348765 \in \mathrm{Sym}(8)$ (`fig2Pi`) and $\pi' = 12345768 \in \mathrm{Sym}(8)$ (`fig2PiPrime`).

#### 1.1 Rectangular Distance of $\widehat{\pi}$ for $\pi = 12348765$

- **Compiled caption (`approximation_paper__1_.tex`, Figure 2)**: *"The rectangle witnessing $d_\square(\mu, \widehat{\pi}) = 1/8$ is shown with green boundary."* (In the TikZ drawing, the green rectangle is $[1/2, 3/4]^2$.)
- **Note**: While the TikZ green square $[1/2, 3/4]^2$ indeed has discrepancy $|\mu([1/2, 3/4]^2) - \widehat{\pi}([1/2, 3/4]^2)| = |1/8 - 0| = 1/8$, the extended closed rectangle $R = [1/16, 3/4]^2$ satisfies
  $$
  \mu(R) = \frac{1}{2} - \frac{1}{16} + 2 \left(\frac{1}{4}\right)^2 = \frac{9}{16}, \qquad
  \widehat{\pi}(R) = 3 \cdot \frac{1}{8} + \frac{1}{4} \cdot \frac{1}{8} = \frac{13}{32},
  $$
  so $|\mu(R) - \widehat{\pi}(R)| = \left|\frac{9}{16} - \frac{13}{32}\right| = \frac{5}{32} > \frac{1}{8}$, whence $d_\square(\mu, \widehat{\pi}) > \frac{1}{8}$.
- **Verified Lean counterexample and exact evaluation (`Papers/arxiv-2605.02298/Examples.lean`)**:
  - `Papers.arxiv_2605_02298.fig2_tikzGreenRect_discrepancy_eq`: discrepancy equals `1 / 8` on `[1/2, 3/4]^2`.
  - `Papers.arxiv_2605_02298.fig2_greenRect_discrepancy_eq`: discrepancy equals `5 / 32` on `[1/16, 3/4]^2`.
  - `Papers.arxiv_2605_02298.fig2_pi_rectDist_gt`: proves `1 / 8 < rectDist fig1Permuton.toMeasure (empiricalPermuton fig2Pi).toMeasure`.

#### 1.2 Exact Value of $d_\square(\mu, \widehat{\pi'})$ and $D_8(\mu)$ for $\pi' = 12345768$

- **Compiled caption (`approximation_paper__1_.tex`, Figure 2)**: *"The best approximation is given by $\pi' = 12345768$, showing $D_8(\mu) = 3/32$."*
- **Note**: On the closed square $[5/8, 7/8]^2$, $\mu$ has mass $2 \cdot (1/4)^2 = 1/8$ while $\widehat{\pi'}$ covers two base squares and therefore has mass $2/8 = 1/4$, yielding discrepancy $|1/8 - 1/4| = 1/8 > 3/32$. Moreover, $d_\square(\mu, \widehat{\pi'}) = 1/8$, and an exhaustive analysis of $\mathrm{Sym}(8)$ on $[1/2, 1]^2$ shows that every $\sigma \in \mathrm{Sym}(8)$ satisfies $d_\square(\mu, \widehat{\sigma}) \ge 1/8$. Thus $\pi' = 12345768$ is indeed an optimal `8`-permutation approximation to $\mu$, with exact error $D_8(\mu) = 1/8 \neq 3/32$.
- **Verified Lean counterexample and amended theorem (`Papers/arxiv-2605.02298/Examples.lean`)**:
  - `Papers.arxiv_2605_02298.fig2_piPrime_rectDist_ge`: witnesses `1 / 8 ≤ rectDist fig1Permuton.toMeasure (empiricalPermuton fig2PiPrime).toMeasure` on `[5/8, 7/8]^2`.
  - `Papers.arxiv_2605_02298.fig2_piPrime_rectDist_eq`: proves `rectDist fig1Permuton.toMeasure (empiricalPermuton fig2PiPrime).toMeasure = 1 / 8`.
  - `Papers.arxiv_2605_02298.permApproxError_eight_fig1Permuton_eq`: proves `permApproxError 8 fig1Permuton = 1 / 8`.
  - `Papers.arxiv_2605_02298.permApproxError_eight_fig1Permuton_ne`: proves `permApproxError 8 fig1Permuton ≠ 3 / 32`.

## Source & Attribution

- **Title**: *On the approximation of permutons*
- **Author(s)**: Balázs Maga
- **Copyright**: Copyright © 2026 Balázs Maga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.02298 (`arXiv:2605.02298v1`); arXiv `math.CO` (2026-05-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Open Problem & Scope Notes

- **Question 1.6 (Section 1.1)**: Asks for the almost sure decay rate of $D_n(\mu^p)$ for the biased Brownian separable permuton; explicitly open in the preprint and not asserted here.
- **Remark 1.7**: Mentions that Lemma 1.4 and Theorem 1.5 also apply to recursive separable permutons and permutons from random automorphisms of infinite rooted $d$-ary trees, with proofs explicitly omitted by the author in the preprint and outside the scope formalized here.
- **Figure 2 caption (Section 1.1)**: Two numerical discrepancies in the caption ($d_\square(\mu, \widehat{\pi}) = 1/8$ and $D_8(\mu) = 3/32$) are documented with compiling counterexamples and proved repairs ($d_\square(\mu, \widehat{\pi}) > 1/8$ via $[1/16, 3/4]^2$ having discrepancy $5/32$, and $D_8(\mu) = 1/8 \neq 3/32$) in `## Formalization Notes`.

## Module Map & Source Correspondence

| Source Reference (`arXiv:2605.02298v1`) | Lean Module (`Papers/arxiv-2605.02298/`) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (Hoppen et al. 2013 uniqueness) | `PatternMoments.lean` | `eq_of_forall_sampledPermLaw_eq` |
| Sec. 1 (weak ↔ pattern convergence) | `PatternConvergence.lean` | `tendsto_sampledPermLaw_of_tendsto_permuton`, `tendsto_permuton_iff_forall_sampledPermLaw_tendsto` |
| Sec. 1, Fig. 1 ($t(132, 15342) = 5/10$, $t(132, \mu) = 5/24$) | `Examples.lean` | `fig1Permuton`, `patternDensity_132_15342`, `sampledPermLaw_fig1Permuton_132` |
| Sec. 1.1, Fig. 2 ($\pi = 12348765$, $\pi' = 12345768$) | `Fig2GridBounds.lean`, `Examples.lean` | `fig2Pi`, `fig2PiPrime`, `fig2_tikzGreenRect_discrepancy_eq`, `fig2_greenRect_discrepancy_eq`, `fig2_pi_rectDist_gt`, `fig2_piPrime_rectDist_eq`, `permApproxError_eight_fig1Permuton_eq`, `permApproxError_eight_fig1Permuton_ne` |
| Sec. 1.1–1.2, Sec. 2 ($d_\square$, $d_\square^*$, $D_n$, $D_n'$, Fig. 3, Lem. 2.1, Thms. 2.2–2.5) | `Defs.lean` | `rectDist`, `starDist`, `exists_rect_eq_rectDist`, `rectDist_eq_zero_iff`, `permApproxError`, `PermFamily`, `relaxedPermApproxError`, `fig3InducedPerm_eq`, `starDist_le_rectDist`, `rectDist_le_four_mul_starDist`, `halton_starDist_le`, `schmidt_starDist_ge`, `aistleitner_starDist_le`, `chen_starDist_gt` |
| Sec. 1.2 ($d_\square$ metrization, $\mathrm{Perm}(\pi)$ convergence, $D_n' = 0$ characterization) | `RelaxedApprox.lean` | `tendsto_permuton_iff_rectDist_tendsto_zero`, `tendsto_permFamily_iff_empiricalPermuton`, `forall_relaxedPermApproxError_eq_zero_iff` |
| Sec. 3, Lem. 3.1, Lem. 3.2, Thm. 1.1(1)–(2) | `UniversalApprox.lean` | `step_permuton_permutation_point_measure_equivalence`, `ds_permutation_regularization`, `halton_empiricalPermuton_rectDist_le`, `universal_approximability_upper`, `isBigO_permApproxError_universal`, `universal_approximability_absCont_lower`, `isBigO_absCont_permApproxError` |
| Sec. 1.1 & Sec. 3, Thm. 1.1(3) (monotone curves) | `MonotoneCurveApprox.lean`, `RegularityObstructions.lean` | `IsCoordMonotoneCurve`, `HasFiniteMonotoneCurveCover`, `monotoneCurveCover_permApproxError_le`, `isBigO_monotoneCurveCover_permApproxError`, `monotoneCurveCover_permApproxError_pos`, `hasFiniteMonotoneCurveCover_id`, `monotoneCurveCover_permApproxError_theta`, `universal_approximability` |
| Sec. 4 & Sec. 1.1–1.2, Claim 4.1, Thm. 1.2 | `SuperlinearBijection.lean` | `claim_stab`, `only_bijections_are_relaxed_well_approximable`, `only_bijections_are_well_approximable` |
| Sec. 5, Fig. 4, Lem. 5.1 ($\dim_H F_{k_0,r} = 1$) | `FractalGrid.lean` | `gridMeshProd`, `fractalGridSet`, `figure4Seq`, `figure4_nonempty_and_dimH_eq_one`, `dimH_fractalGridSet_eq_one`, `dimH_iUnion_fractalGridSet_eq_one` |
| Sec. 5, uniform inflation, Claim 5.2 | `InflationLimit.lean` | `permInflation`, `iteratedInflation`, `iteratedInflationLimitFun`, `isAEMeasurePreservingBijection_iteratedInflationLimitFun`, `tendsto_empiricalPermuton_iteratedInflation`, `claim_controlled_growth_holder` |
| Sec. 5, Claim 5.3, Thm. 1.3(3), Rmk. 5.4 | `InflationApprox.lean` | `rectDist_empiricalPermuton_permInflation_le`, `claim_fast_growth_well_approximable`, `regular_not_approximable_part3`, `exists_bijection_permApproxError_lt_seq` |
| Sec. 6, Thm. 6.1, binary-tree coupling | `BrownianTreeCoupling.lean` | `maazoun_self_similarity`, `nodeMeasure`, `treeMeasure`, `treeSquare`, `limitTreePermuton`, `hasLaw_limitTreePermuton`, `ae_limitTreePermuton_subsquares` |
| Sec. 6, Claims 6.2–6.3, Sec. 1.1 Lem. 1.4 | `BrownianLipschitz.lean` | `IsRGoodRay`, `claim_good_implies_lip`, `claim_good_implies_lip_bijection`, `claim_exists_good_ray`, `ae_exists_lipschitzAt_brownianSeparable` |
| Sec. 1.1 & Sec. 5, Thm. 1.3(1)–(2), Thm. 1.5 | `RegularityObstructions.lean` | `regular_not_approximable_part1`, `regular_not_approximable_holder`, `regular_not_approximable_lipschitz`, `regular_not_approximable`, `brownian_separable_permApproxError_omega` |

## Shared Reusable Modules (`PaperLib`)

Supporting paper-independent definitions and theorems are factored into reusable modules under `PaperLib`:
- `PaperLib.NumberTheory.Discrepancy.MeasureDiscrepancy` (measure-theoretic closed-box star and rectangular discrepancies, $2^d$ inclusion–exclusion with atoms, Halton/Hammersley 2D bounds under standard Lean axioms)
- `PaperLib.NumberTheory.Discrepancy.AistleitnerBound` (Aistleitner–Bilyk–Nikolov 2018 non-uniform star-discrepancy bound and sharpness proofs under standard Lean axioms)
- `PaperLib.NumberTheory.Discrepancy.SchmidtLowerBound` (Schmidt 1972 2D $L_\infty$ discrepancy lower bound under standard Lean axioms)
- `PaperLib.NumberTheory.Discrepancy.ChenLowerBound` (Chen 1985 2D absolutely continuous discrepancy lower bound under standard Lean axioms)
- `PaperLib.Probability.Permuton.BrownianSeparable` & `PaperLib.Probability.Permuton.Maazoun` (biased Brownian separable permuton laws, Maazoun rescaling operator, interior subsquare localization, and Maazoun 2020 Theorems 1.4 & 1.6 proved under standard Lean axioms)
