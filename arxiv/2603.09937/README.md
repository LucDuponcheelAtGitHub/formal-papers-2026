# Anchor-Based Function Extrapolation with Proven Bounds and Projection Guarantees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms of:

- **Title:** *Anchor-Based Function Extrapolation with Proven Bounds and Projection Guarantees*
- **Authors:** Guy Hay and Nir Sharon
- **Paper:** [arXiv:2603.09937v1](https://arxiv.org/abs/2603.09937) (`arXiv:2603.09937v1`)
- **Umbrella module:** `Papers.arxiv_2603_09937` (`Papers/arxiv_2603_09937.lean`, namespace `Papers.arxiv_2603_09937`)

## Formalization Notes

Paper: Guy Hay and Nir Sharon, *Anchor-Based Function Extrapolation with Proven Bounds and Projection Guarantees*, [`arXiv:2603.09937v1`](https://arxiv.org/abs/2603.09937v1) (`arXiv_main.tex`).

During formalization of `arXiv:2603.09937v1`, two minor statement discrepancies were identified in Section 3, in both cases where the paper's own proof or introductory summary already indicates the intended form. Both items are documented below with their exact compiled TeX locations, mathematical explanations, machine-checked counterexamples on genuine Lebesgue $L^2$ function spaces satisfying all standing assumptions, and sharp amended theorems.

---

### 1. Strict vs. Weak Inequality $\hat{M}_\Xi < 1 / d$ in the Inner-Domain Bound

1. **Compiled source location (`arXiv:2603.09937v1`)**:
   `arXiv_main.tex`, Section 3.3, Theorem 3.12 (`\label{theorem:inner_kappa_calculation}`, lines 612–622, condition `\eqref{eqn:cond_new_kappa}` at line 615) and its proof at lines 660–665.

2. **Description of discrepancy**:
   Condition `\eqref{eqn:cond_new_kappa}` in the theorem statement assumes the weak inequality
   $$\hat{M}_\Xi = \max_{k=1,\dots,d} \|\hat{\phi}_k\|_\Xi^2 \le \frac{1}{d}$$
   for a $d$-element family $\{\hat{\phi}_k\}_{k=1}^d$ orthonormal on $A = \Omega \cup \Xi$, and concludes
   $$\mathcal{E}_\Xi \le \sqrt{\kappa_r}\,\mathcal{E}_\Omega, \qquad \kappa_r = \frac{d \hat{M}_\Xi}{1 - d \hat{M}_\Xi}.$$
   As noted in the paper's proof at line 662 (*"in the nontrivial case $1 - d \hat{M}_\Xi > 0$ we may divide both sides"*), dividing the rearranged inequality $(1 - d \hat{M}_\Xi) E_\Xi \le d \hat{M}_\Xi E_\Omega$ by $1 - d \hat{M}_\Xi$ requires the strict inequality $\hat{M}_\Xi < 1 / d$. At the boundary $\hat{M}_\Xi = 1 / d$, $1 - d \hat{M}_\Xi = 0$: on disjoint compact intervals $\Omega = [0, 1]$ and $\Xi = [2, 3]$ ($A = \Omega \cup \Xi$, $d = 2$), rotating a smooth mode supported asymmetrically between $\Omega$ and $\Xi$ with an orthogonal zero-mean linear wave by $45^\circ$ produces smooth ($C^\infty(\mathbb{R})$) bases $\{\hat{\phi}_1^\varepsilon, \hat{\phi}_2^\varepsilon\}$ ($\varepsilon \in (0, 1)$) that are orthonormal on $A$, induce strictly positive-definite inner-product norms on both $\Omega$ and $\Xi$, and satisfy $\|\hat{\phi}_1^\varepsilon\|_\Xi^2 = \|\hat{\phi}_2^\varepsilon\|_\Xi^2 = 1 / 2 = 1 / d$, while achieving arbitrarily large extrapolation ratios $\mathcal{E}_\Xi(f, 0) / \mathcal{E}_\Omega(f, 0) = \sqrt{(1 - \varepsilon) / \varepsilon} \to \infty$ as $\varepsilon \downarrow 0$ (and $\mathcal{E}_\Omega(f, 0) = 0$ with $\mathcal{E}_\Xi(f, 0) = 1$ at $\varepsilon = 0$).

3. **Machine-checked counterexamples (`Papers/arxiv_2603_09937/Errata.lean`)**:
   - `Papers.arxiv_2603_09937.erratum_inner_kappa_unbounded_at_boundary`: proves that for every $C \in \mathbb{R}$, there exists $\varepsilon \in (0, 1)$ such that the $C^\infty(\mathbb{R})$ basis `erratumInnerBasis ε` ($d = 2$) is orthonormal on $[0, 1] \cup [2, 3]$, induces strictly positive-definite $L^2$ norms on both $\Omega = [0, 1]$ and $\Xi = [2, 3]$, and satisfies $\hat{M}_\Xi = 1 / 2 \le 1 / 2$, yet admits $f, g \in \mathrm{span}(\hat{\phi})$ with $\mathcal{E}_\Omega(f, g) > 0$ and $\mathcal{E}_\Xi(f, g) > C\,\mathcal{E}_\Omega(f, g)$.
   - `Papers.arxiv_2603_09937.erratum_inner_kappa_zero_denom_counterexample`: proves at $\varepsilon = 0$ (`erratumInnerBasisZero`) that there exist $f, g \in \mathrm{span}(\hat{\phi})$ with $\mathcal{E}_\Omega(f, g) = 0$ and $\mathcal{E}_\Xi(f, g) = 1$, so no finite constant $C \in \mathbb{R}$ satisfies $\mathcal{E}_\Xi(f, g) \le C\,\mathcal{E}_\Omega(f, g)$.

4. **Amended statements (`Papers/arxiv_2603_09937/ExtrapolationBounds.lean`)**:
   - `Papers.arxiv_2603_09937.one_sub_mul_domainSqError_le_of_isDomainOrthonormal_union`: proves the unconditional division-free inequality $(1 - d \hat{M}_\Xi) E_\Xi(f, g) \le d \hat{M}_\Xi E_\Omega(f, g)$ without any upper bound on $\hat{M}_\Xi$.
   - `Papers.arxiv_2603_09937.domainRootError_le_sqrt_innerKappa_mul`: proves $\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa_r}\,\mathcal{E}_\Omega(f, g)$ under the strict hypothesis $\hat{M}_\Xi < 1 / d$.

---

### 2. Squared-Error vs. Root-Error Quantile Factor in Display `\eqref{eq:prob_bound_root_sphere}`

1. **Compiled source location (`arXiv:2603.09937v1`)**:
   `arXiv_main.tex`, Section 3.5, Proposition 3.19 (`\label{prop:prob_spec_bound}`, lines 900–925, display `\eqref{eq:prob_bound_root_sphere}` at lines 907–915), compared with Section 1 (lines 129–131) and lines 922–924.

2. **Description of discrepancy**:
   Definition 3.17 (`\label{def:prob_spectral_kappa_sphere}`, line 842) and Definition 3.18 (`\label{def:prob_anchor_function_sphere}`, lines 863–873) define $\kappa_{\mathrm{spec}}^{\mathrm{prob}} := s^\top G s = E_\Xi(f, g) / E_\Omega(f, g)$ and its $\rho$-quantile $\kappa_{\mathrm{spec}}^\rho := \inf\{t \in \mathbb{R} : \mathbb{P}(\kappa_{\mathrm{spec}}^{\mathrm{prob}} \le t) \ge \rho\}$. In Proposition 3.19, however, display `\eqref{eq:prob_bound_root_sphere}` writes
   $$\mathbb{P}\!\left(E_\Xi(f, g) \le \sqrt{\kappa_{\mathrm{spec}}^\rho}\,E_\Omega(f, g)\right) \ge \rho,$$
   pairing the squared errors $E_\Xi, E_\Omega$ (Definition 2.3, line 192) with the square-rooted factor $\sqrt{\kappa_{\mathrm{spec}}^\rho}$ intended for the root errors $\mathcal{E}_\Xi, \mathcal{E}_\Omega$. As confirmed both by the introduction display $\mathbb{P}(\|f - g\|_\Xi^2 \le \kappa_\rho \|f - g\|_\Omega^2) \ge \rho$ (lines 129–131) and by the proof step $E_\Xi(f, g) = \kappa_{\mathrm{spec}}^{\mathrm{prob}} E_\Omega(f, g)$ (lines 922–924), when $\kappa_{\mathrm{spec}}^\rho > 1$ one has $\sqrt{\kappa_{\mathrm{spec}}^\rho} < \kappa_{\mathrm{spec}}^\rho$, so the literal hybrid inequality for squared errors can have probability strictly below $\rho$. Concretely, for the orthonormal Legendre basis $\tilde{\phi}_0(x) = 1/\sqrt{2}$, $\tilde{\phi}_1(x) = \sqrt{3/2}\,x$ on $\Omega = [-1, 1]$ and $\Xi = [-5, -1] \cup [1, 5]$ ($d = 2$), the $\Xi$-Gram matrix is $\mathrm{diag}(4, 124)$; at $\rho = 3 / 4$, $\sqrt{\kappa_{\mathrm{spec}}^{3/4}} \le \sqrt{124} < 12$, so $4 s_0^2 + 124 s_1^2 \le \sqrt{\kappa_{\mathrm{spec}}^{3/4}}$ implies $s_1^2 < 8 / 120 < 1 / 2$, an event of uniform $S^1$ probability at most $1 / 2 < 3 / 4 = \rho$.

3. **Machine-checked counterexample (`Papers/arxiv_2603_09937/Errata.lean`)**:
   - `Papers.arxiv_2603_09937.erratum_prob_spec_bound_counterexample`: constructs the degree-$\le 1$ Legendre polynomial setup on $\Omega = [-1, 1]$ and $\Xi = [-5, -1] \cup [1, 5]$ ($d = 2$, strictly positive-definite norms on both $\Omega$ and $\Xi$) at $\rho = 3 / 4 \in (0, 1)$, proving that the literal event $\{s \in S^1 : E_\Xi(f, g(s)) \le \sqrt{\kappa_{\mathrm{spec}}^{3/4}}\,E_\Omega(f, g(s))\}$ has spherical probability strictly less than $\rho = 3 / 4$.

4. **Amended statements (`Papers/arxiv_2603_09937/ProbabilisticBounds.lean`)**:
   - `Papers.arxiv_2603_09937.prob_domainSqError_le_probSpectralKappaQuantile_mul`: proves $\mathbb{P}(E_\Xi(f, g(s)) \le \kappa_{\mathrm{spec}}^\rho E_\Omega(f, g(s))) \ge \rho$ for squared domain errors.
   - `Papers.arxiv_2603_09937.prob_domainRootError_le_sqrt_probSpectralKappaQuantile_mul`: proves $\mathbb{P}(\mathcal{E}_\Xi(f, g(s)) \le \sqrt{\kappa_{\mathrm{spec}}^\rho}\,\mathcal{E}_\Omega(f, g(s))) \ge \rho$ for root domain errors.

## Source & Attribution

- **Title**: *Anchor-Based Function Extrapolation with Proven Bounds and Projection Guarantees*
- **Author(s)**: Guy Hay, Nir Sharon
- **Source**: [https://arxiv.org/abs/2603.09937](https://arxiv.org/abs/2603.09937) (arXiv record: [`arXiv:2603.09937v1`](https://arxiv.org/abs/2603.09937v1), 2026-03-10)
- **Copyright**: Copyright © 2026 Guy Hay, Nir Sharon (retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2603_09937.lean` and `Papers/arxiv_2603_09937/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal mathematical definitions, lemmas, propositions, and theorems were translated into Lean 4 declarations with machine-checked proofs, and statement discrepancies encountered during formalization are documented in `## Formalization Notes`. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

- **Theoretical coverage**: All mathematical definitions, lemmas, propositions, theorems, corollaries, and quantitative remarks in Sections 2–3 and Appendices A–B of `arXiv:2603.09937v1` are formalized without `sorry`.
- **Section 4 applications**: Empirical Monte Carlo simulations, discrete grid regressions, and NOAA WMM–2025 observational tables in Section 4 are computational experiments rather than formal theorems; all analytical constructions introduced in Section 4 (the affine-reparameterized Legendre polynomial basis on $\Omega = [-1, c]$ and $\Xi = [c, 1]$, explicit $\Xi$-Gram and condition-number comparisons, $L^\infty$-to-$L^2$ range-midpoint anchor certification on finite-measure domains and on $S^2$, $S^2$ spherical harmonic mode counts and orthonormality via `PaperLib.Analysis.MvPolynomial.SphericalHarmonic` and `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality`, and two-dimensional Dirichlet Poisson sine eigenmodes on $[0, 1]^2$) are formalized in `Papers/arxiv_2603_09937/Examples.lean`, together with joint intended-domain non-vacuity witnesses (`legendre_extrapolation_joint_nonvacuity` and `sphericalHarmonic_midpoint_anchor_nonvacuity`).

## Module Organization

### Prerequisite `PaperLib` Modules

- `PaperLib.Analysis.Normed.BestApproximation` — Metric projection sets (`metricProjSet`), proximinality, and Chebyshev sets (`IsChebyshev`, `chebyshevProj`) in normed spaces.
- `PaperLib.Analysis.Matrix.OperatorNormSchur` and `PaperLib.Analysis.Matrix.RayleighBound` — Symmetric matrix $\ell^2$-operator norm bounds via row $\ell^1$ norms and extremal Rayleigh-quotient inequalities.
- `PaperLib.Probability.Concentration.UniformSphere` — Sub-Gaussian Lipschitz concentration on `uniformSphereMeasure E` and explicit $(1 - \delta)$-quantile upper bounds for Euclidean unit-sphere Rayleigh quotients.
- `PaperLib.Analysis.Approximation.LegendreProjection` — $L^2([-1, 1])$ orthogonality and norm identities for Legendre polynomials.
- `PaperLib.Analysis.MvPolynomial.SphericalHarmonic` and `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality` — $L^2(S^2)$ spherical harmonic subspaces, orthogonality, and real orthonormal bases.

### Paper Modules (`Papers.arxiv_2603_09937`)

- `Papers/arxiv_2603_09937/FeasibleSet.lean` — Sections 2.1 and 3.1: noisy sample model (`noisySample`, `IsNoisySampleModel`), normed and $L^2(D, \mu)$ domain error functionals (`sqError`, `rootError`, `domainInner`, `domainSqNorm`, `domainNorm`, `domainSqError`, `domainRootError`) with `Lp ℝ 2` bridges, union subadditivity (`domainSqError_union_le`), and `AEDisjoint` union additivity (`domainSqError_union_of_aeDisjoint`), certified anchor families and tolerance monotonicity (`IsAnchor`, `IsAnchorFamily`, `anchorFeasibleSet_mono`, `minimalFeasibleSet_mono`), single-anchor and minimal multi-anchor feasible sets (`anchorFeasibleSet`, `minimalFeasibleSet`), target containment, the $2 \min_i \delta_i$ diameter bound (Lemma 3.3), and single-anchor tightness.
- `Papers/arxiv_2603_09937/ProjectionGuarantee.lean` — Section 3.2 and Appendix A.1: planar closed-disk distance-reduction bounds and exact attainment characterizations (`diskImprovement`, `diskImprovement_min_lt_max`, Lemma 3.4 & Appendix A.1), closed-form radial Chebyshev projection (`anchorBallProj`, `isChebyshev_anchorFeasibleSet`) and single-ball non-worsening, strict improvement, and quantitative improvement sandwich (Theorem 3.5), and Hilbert-space multi-anchor convex projection guarantees (`isChebyshev_minimalFeasibleSet`, `minimalFeasibleSet_projection_guarantee`, Theorem 3.6).
- `Papers/arxiv_2603_09937/ExtrapolationBounds.lean` — Sections 3.3 and 3.6: domain orthogonality, orthonormality, and basis normalization (`IsDomainOrthogonal`, `IsDomainOrthonormal`, `normalizeBasis`), classical condition number $\kappa$ and worst-case bounds (Definition 3.7 & Theorem 3.8), $\Xi$-Gram matrix $\tilde{G}$ and tight spectral condition number $\kappa_{\mathrm{spec}} = \lambda_{\max}(\tilde{G})$ (Definition 3.9 & Theorem 3.10), universal dominance $\kappa_{\mathrm{spec}} \le \kappa$ (Theorem 3.11), inner-domain condition ratio $\kappa_r$ without disjointness restrictions (Theorem 3.12), subset-anchor certification (`spectralCertifiedRadius`, `innerCertifiedRadius`, `domainRootError_le_spectralCertifiedRadius`, `domainRootError_le_innerCertifiedRadius`, Algorithm 1), and asymptotic singleton collapse $\mathcal{S} = \{f\}$ under exact certification (Theorem 3.23).
- `Papers/arxiv_2603_09937/ProbabilisticBounds.lean` — Sections 3.4, 3.5, and Appendix B: rank-one spherical quadratic-form $\mathrm{Beta}(1/2, (d-1)/2)$ law (Lemma 3.14), dominant-eigenvalue spectral sandwich (Corollary 3.15), spherical isotropy covariance and trace expectation identities (Remark 3.16), probabilistic spectral condition number $\kappa_{\mathrm{spec}}^{\mathrm{prob}}$ and $\rho$-quantile $\kappa_{\mathrm{spec}}^\rho$ (Definitions 3.17–3.18), high-confidence squared and root extrapolation bounds (Proposition 3.19), rank-one $O(\lambda_{\max}/d)$ vs. generic sphere-concentration quantile upper bounds (Remark 3.20 & Appendix B), and low-rank $\mathrm{Beta}(r/2, (d-r)/2)$ projected-energy and truncation bounds (Proposition 3.21).
- `Papers/arxiv_2603_09937/Examples.lean` — Section 4 analytical realizations (`reparamLegendre`, `spectralKappa_lt_classicalKappa_reparamLegendre_zero_two`, `innerKappa_legendre_cutoff_four_fifths`, `domainRootError_midpoint_le_of_mem_Icc`, `sphere_midpoint_anchor_certificate`, `finrank_sphericalHarmonicSubmodule_fin_three`, `sum_finrank_sphericalHarmonicSubmodule_fin_three`, `quadraticRealSphericalHarmonics_orthonormal`, `sphericalHarmonic_midpoint_anchor_certificate`, `degreeThreeSphericalHarmonic_midpoint_anchor_certificate`, `dirichletSineMode`, `neg_laplacian_sum_dirichletSineMode`) and master joint non-vacuity witnesses (`legendre_extrapolation_joint_nonvacuity`, `sphericalHarmonic_midpoint_anchor_nonvacuity`).
- `Papers/arxiv_2603_09937/Errata.lean` — Standing-assumption-compliant counterexamples on $L^2(\mathbb{R})$ documenting the two statement discrepancies in `arXiv:2603.09937v1`.
- `Papers/arxiv_2603_09937.lean` — Umbrella module exporting all six paper modules.

## Paper-to-Lean Correspondence

| Paper Result (`arXiv:2603.09937v1`) | Main Lean Declarations |
|:--- |:--- |
| Section 2.1, Definitions 2.2–2.5 & Remark 2.6 (Noisy samples, domain errors, anchors) | `noisySample`, `IsNoisySampleModel`, `sqError`, `rootError`, `domainInner`, `domainSqNorm`, `domainNorm`, `domainSqError`, `domainRootError`, `domainSqError_union_le`, `domainSqError_union_of_aeDisjoint`, `IsAnchor`, `IsAnchorFamily`, `anchorFeasibleSet_mono`, `minimalFeasibleSet_mono` |
| Section 3.1, Definitions 3.1–3.2 & Lemma 3.3 (Feasible sets & $2 \min_i \delta_i$ bound) | `anchorFeasibleSet`, `minimalFeasibleSet`, `target_mem_minimalFeasibleSet`, `norm_sub_le_two_mul_inf_of_mem_minimalFeasibleSet`, `exists_norm_sub_eq_two_mul_radius` |
| Section 3.2 & Appendix A.1, Lemma 3.4 (Planar disk distance reduction) | `diskImprovement`, `diskMinX`, `diskMinY`, `diskImprovement_bounds`, `diskImprovement_min_lt_max`, `diskImprovement_eq_upper_iff`, `diskImprovement_eq_lower_iff`, `exists_isMinOn_and_isMaxOn_diskImprovement` |
| Section 3.2, Theorem 3.5 (Single-anchor ball projection guarantee) | `anchorBallProj`, `isChebyshev_anchorFeasibleSet`, `norm_sub_le_of_mem_metricProjSet_anchorFeasibleSet`, `anchorFeasibleSet_projection_improvement`, `chebyshevProj_anchorFeasibleSet_guarantee` |
| Section 3.2, Theorem 3.6 (Multi-anchor convex feasible projection guarantee) | `norm_sub_sq_add_le_of_mem_metricProjSet_convex`, `isChebyshev_minimalFeasibleSet`, `minimalFeasibleSet_projection_guarantee`, `chebyshevProj_minimalFeasibleSet_guarantee` |
| Section 3.3, Definition 3.7 & Theorem 3.8 (Classical $\kappa$ & worst-case bounds) | `maxDomainNormSq`, `minDomainNormSq`, `classicalKappa`, `domainSqError_le_sum_div_mul_of_isDomainOrthogonal`, `domainRootError_le_sqrt_classicalKappa_mul`, `domainRootError_le_sqrt_classicalKappa_div_mul` |
| Section 3.3, Definition 3.9 & Theorem 3.10 (Spectral $\kappa_{\mathrm{spec}}$ & tightness) | `gramMatrix`, `posSemidef_gramMatrix`, `spectralKappa`, `spectralKappa_eq_opNorm`, `domainRootError_le_sqrt_spectralKappa_mul`, `exists_mem_span_domainRootError_eq_sqrt_spectralKappa_mul` |
| Section 3.3, Theorem 3.11 ($\kappa_{\mathrm{spec}} \le \kappa$) | `normalizeBasis`, `isDomainOrthonormal_normalizeBasis`, `spectralKappa_normalizeBasis_le_classicalKappa` |
| Section 3.3, Theorem 3.12 & Algorithm 1 (Inner-domain $\kappa_r$ & anchor certification) | `innerKappa`, `one_sub_mul_domainSqError_le_of_isDomainOrthonormal_union`, `domainRootError_le_sqrt_innerKappa_mul`, `spectralCertifiedRadius`, `innerCertifiedRadius`, `domainRootError_le_spectralCertifiedRadius`, `domainRootError_le_innerCertifiedRadius`, `erratum_inner_kappa_unbounded_at_boundary` |
| Section 3.4, Lemma 3.14, Corollary 3.15 & Remark 3.16 (Sphere Beta law & isotropy) | `rankOneMatrix`, `map_rankOneMatrix_div_eq_betaMeasure`, `map_rankOneMatrix_scaled_eq_map_betaMeasure`, `eigenCoord`, `dominant_eigenvalue_quadratic_sandwich`, `covMatrix_uniformSphere`, `integral_rayleigh_eq_trace_div`, `integral_scaled_rayleigh_eq_mul_trace_div`, `integral_betaMeasure_half_dim` |
| Section 3.5 & Appendix B, Definitions 3.17–3.18, Proposition 3.19 & Remark 3.20 | `probSpectralKappa`, `map_probSpectralKappa_rankOneMatrix`, `probSpectralKappaQuantile`, `probSpectralKappaQuantile_eq_sInf`, `probSpectralKappaQuantile_rankOneMatrix`, `probSpectralKappaQuantile_rankOneMatrix_le_div_dim`, `domainSqError_eq_probSpectralKappa_mul`, `prob_domainSqError_le_probSpectralKappaQuantile_mul`, `prob_domainRootError_le_sqrt_probSpectralKappaQuantile_mul`, `probSpectralKappaQuantile_le_trace_add_concentration`, `erratum_prob_spec_bound_counterexample` |
| Section 3.5, Proposition 3.21 (Low-rank $\mathrm{Beta}(r/2, (d-r)/2)$ model) | `leadingEigenspace`, `norm_starProjection_leadingEigenspace_sq`, `map_norm_starProjection_leadingEigenspace_sq`, `probSpectralKappa_low_rank_sandwich` |
| Section 3.6, Theorem 3.23 | `idealFeasibleSet`, `idealNestedFeasibleSet`, `domainRootError_le_of_mem_idealNestedFeasibleSet`, `domainRootError_eq_zero_of_mem_idealFeasibleSet`, `idealFeasibleSet_eq_singleton`, `idealAllAnchorsFeasibleSet_eq_singleton` |
| Section 4 (Reparameterized Legendre basis, $S^2$ spherical harmonics & range anchors, 2D Poisson modes) | `reparamLegendre`, `isDomainOrthonormal_reparamLegendre`, `spectralKappa_lt_classicalKappa_reparamLegendre_zero_two`, `innerKappa_legendre_cutoff_four_fifths`, `domainRootError_midpoint_le_of_mem_Icc`, `sphere_midpoint_anchor_certificate`, `finrank_sphericalHarmonicSubmodule_fin_three`, `sum_finrank_sphericalHarmonicSubmodule_fin_three`, `quadraticRealSphericalHarmonics_orthonormal`, `sphericalHarmonic_midpoint_anchor_certificate`, `degreeThreeSphericalHarmonic_midpoint_anchor_certificate`, `dirichletSineMode`, `neg_laplacian_sum_dirichletSineMode`, `legendre_extrapolation_joint_nonvacuity`, `sphericalHarmonic_midpoint_anchor_nonvacuity` |

## Building

```bash
lake build
```

All declarations are proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
