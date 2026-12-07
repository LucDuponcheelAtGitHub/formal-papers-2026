# Formalization of `arXiv:2609.22459`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Georgios Leventidis and Evangelos Melas, *"A Differential-Geometric Framework
for Risk-Optimal Asset Reallocation"* (`arXiv:2609.22459v1`, manuscript dated December 2025,
submitted 2026-09-18, updated 2026-09-22; single compiled source `paper.tex`, up to
`\end{document}` at line 742).

## Coverage

All formalizable mathematical definitions, propositions, lemmas, and theorems in
`paper.tex` are formalized across nine leaf modules exported by
`Papers/arxiv-2609.22459.lean`:

1. **`Papers/arxiv-2609.22459/SimplexManifold.lean`** (§3.1, §5, §6.6):
   - Open probability simplex `openSimplexWeights n` ($\Delta^{n-1} \subset \mathbb{R}^n$),
     convexity, centroid `centroid n`, global chart `simplexChartOpens n`, affine embedding
     `simplexEmbed n`, projection `simplexProject n`, constant Jacobian `simplexJacobian n`,
     budget-neutral tangent-space characterization $T_w\Delta^{n-1} = \{v : \mathbf{1}^\top v = 0\}$,
     smooth `softmax` parametrization into $\Delta^{n-1}$, and `openMatrixRiemannianMetric` on
     `TauCeti.WithMetric`.
2. **`Papers/arxiv-2609.22459/MarkowitzAndFlow.lean`** (§3.2, §3.5):
   - Markowitz objective `markowitzObj`, Merton constants `mertonA`/`mertonB`, global
     minimum-variance portfolio `markowitzGMV`, two-fund closed form `markowitzTarget`, global
     optimality (`markowitzObj_le_markowitzTarget`), $\lambda \to \infty$ convergence to GMV,
     direct path `directPath`, orthogonal budget projector `budgetProj`, myopic projected
     gradient-ascent flow `gradFlowPath` on $[0, \infty)$, budget conservation, ODE uniqueness,
     exponential convergence to $B$, $L^1([0, \infty))$ speed integrability, and finite-time
     simplex-exit counterexample (`exists_pos_gradFlowPath_not_mem_openSimplex`).
3. **`Papers/arxiv-2609.22459/HerfindahlAndCrowding.lean`** (§4.3, §6.6):
   - Strict convexity of the Herfindahl concentration index `herfindahl`, chord defect formula,
     unique global minimum $1/n$ at `centroid n`, bilinear co-holding `coholdingPair`, midpoint
     spike and non-convexity (`not_convexOn_coholdingPair`), `excessChordCrowding` closed form,
     coordinate-monotone vanishing, and centroid corridor monotonicity.
4. **`Papers/arxiv-2609.22459/RiskMetrics.lean`** (§3.3, §4.3, §5, §8):
   - Fisher–Rao matrix `fisherDiagMatrix`, `marketFisherMatrix`, natural scale `naturalFisherScale`,
     co-holding sum, instability field `instabilityPhi`, `endoRiskMatrix`, `transactionCostMatrix`,
     induced chart matrix `inducedChartMatrix`, positive-definiteness and $C^\infty$ smoothness,
     five `Bundle.ContMDiffRiemannianMetric` instances (`simplexMarketOnlyMetric`,
     `simplexPureFisherMetric`, `simplexMarketFisherMetric`, `simplexEndoMetric`,
     `simplexTransactionCostMetric`), and conformal rescaling (`simplexEndoMetric_eq_rescale`).
5. **`Papers/arxiv-2609.22459/LengthAndGeodesics.lean`** (§3.4):
   - Transition risk `transitionRisk`, transition energy `transitionEnergy`, ambient integral
     formulas, monotone reparametrization invariance, Cauchy–Schwarz inequality and constant-speed
     equality, coordinate Christoffel symbols `coordChristoffelSymbol`, and equivalence between
     `TauCeti.Manifold.IsGeodesicCurveOn` and the coordinate geodesic ODE
     $\ddot{u}^k + \Gamma^k_{ij}(u)\dot{u}^i\dot{u}^j = 0$.
6. **`Papers/arxiv-2609.22459/Flatness.lean`** (§4.1 Proposition 1, §8):
   - Explicit Euclidean square-root isometry `constMatrixOpenIsometry` for constant SPD metrics,
     vanishing Christoffel symbols and Riemann/Ricci/scalar/sectional/Gaussian curvatures, affine
     geodesic characterization, quadratic energy gap, and full Proposition 1 (`prop_flat_*`),
     including $\kappa = 0$ specializations for market–Fisher, endogenous, and quadratic
     transaction-cost ($\Sigma + \Lambda$) metrics.
7. **`Papers/arxiv-2609.22459/Domination.lean`** (§3.5, §4.2 Proposition 2, §5):
   - `IsMinimizingRiskGeodesic`, `IsUnparametrizedGeodesicOn`, normal-ball local existence
     (`exists_isMinimizingRiskGeodesic_nhds`), Proposition 2 weak domination over arbitrary $C^1$
     reallocation curves (`prop_dom_weak`), `directPath` (`prop_dom_directPath`), and the
     $[0, \infty)$ myopic gradient flow (`prop_dom_gradFlow`), strict domination
     (`prop_dom_strict_energy`, `prop_dom_strict_constSpeed`, `prop_dom_strict_regular`),
     reparametrization counterexample (`exists_not_isGeodesicCurveOn_transitionRisk_eq_dist`), and
     softmax-parametrized discretized transition energy bounds.
8. **`Papers/arxiv-2609.22459/CurvatureAndSign.lean`** (§3.6 Eq. (12), §6.2):
   - Coordinate Riemann tensor `coordRiemannTensor`, lowered tensor `coordRiemannLowered`,
     `paperCurvatureFormula` ($R_{1212}/\det g$), jet bridges to
     `CovariantDerivative.leviCivitaConnection` and `TauCeti.Manifold.gaussianCurvature`, proof
     of `paperCurvatureFormula_eq_neg_gaussianCurvature`, Fisher spherical-octant map
     `fisherSphereMap` ($4\kappa$-sphere), and exact constant Gaussian curvature $1 / (4\kappa)$
     on the 3-asset pure Fisher–Rao manifold (`gaussianCurvature_simplexPureFisher_dim3`).
9. **`Papers/arxiv-2609.22459/CentroidAndDetour.lean`** (§4.3, §6.2 Figure 2):
   - Closed-form 3-asset centroid curvatures for market-only, market-plus-Fisher, and endogenous
     metrics (`gaussianCurvature_simplexMarketFisher_centroid_dim3`,
     `gaussianCurvature_simplexEndo_smul_one_centroid_dim3`), strict centroid warpage hierarchy
     (`gaussianCurvature_simplexMarketFisher_lt_simplexEndo_centroid`,
     `centroid_warpage_hierarchy_benchmark_dim3`), and an explicit $C^\infty$ three-asset detour
     through an uncorrelated third asset strictly outperforming straight-line rebalancing
     (`transitionRisk_detourLift_lt_directLift`, `dist_lt_transitionRisk_directLift`).

Section 6 empirical simulations (six-asset synthetic two-factor Monte Carlo, Dirichlet sampling,
and OLS regression tables) are computational experiments outside the deductive theorem statements;
see `## Formalization Notes` for three formally verified source discrepancies.

## Formalization Notes

Discrepancies observed between the compiled TeX source (`paper.tex`,
submitted 2026-09-18) and the formalized Lean 4 statements, together with verified compiling
counterexamples.

### 1. Eq. (12) Gaussian Curvature Sign Convention (§3.6, lines 331–336; §6.2, lines 514, 519–525)

- **Source statement (`paper.tex`, Eq. (12) & §6.2)**:
  Equation (12) defines the coordinate `(1, 3)` Riemann tensor as
  $$R^{\ell}_{\ i j k} = \partial_i\Gamma^{\ell}_{jk} - \partial_j\Gamma^{\ell}_{ik}
    + \Gamma^{\ell}_{im}\Gamma^{m}_{jk} - \Gamma^{\ell}_{jm}\Gamma^{m}_{ik}$$
  and pairs it with $K = R_{1212} / \det g$. Section 6.2 then reports strictly negative curvature
  values for the 3-asset concentration and endogenous metrics at the centroid
  ($K \approx -4.3 \times 10^2$ and $K \approx -8.0 \times 10^2$, Figure 2 caption and lines
  520–525), and the abstract/discussion refer to $K < 0$ when concentration is priced (lines 80,
  669).
- **Note**:
  Under either metric index-lowering convention ($R_{ijkl} = g_{\ell m} R^m_{\ ijk}$ or
  $R_{\ell ijk} = g_{\ell m} R^m_{\ ijk}$), this choice of sign in $R^{\ell}_{\ i j k}$ makes
  $R_{1212}$ equal $-R_{1221}$, so `paperCurvatureFormula g u = R_{0101} / det g` evaluates to the
  **exact negative** of the intrinsic Gaussian curvature $K = \tfrac{1}{2}\mathrm{Scal}_g =
  R_{0110} / \det g$:
  `Papers.arxiv_2609_22459.paperCurvatureFormula_eq_neg_gaussianCurvature` in
  `Papers/arxiv-2609.22459/CurvatureAndSign.lean`.
- **Verified counterexamples**:
  1. For the 3-asset pure Fisher–Rao metric ($\Sigma = 0$, $\kappa > 0$), which maps to the positive
     octant of the sphere of radius $2\sqrt{\kappa}$ (`norm_sq_fisherSphereMap`), the true intrinsic
     Gaussian curvature is everywhere constant and strictly positive:
     `K = 1 / (4 * kappa) > 0` (`gaussianCurvature_simplexPureFisher_dim3`,
     `gaussianCurvature_simplexPureFisher_dim3_pos`), whereas Eq. (12) evaluates to `-(1 / (4 * kappa)) < 0`
     (`paperCurvatureFormula_simplexPureFisher_dim3`, `paperCurvatureFormula_simplexPureFisher_dim3_neg`).
  2. At the 3-asset uniform centroid $u = (1/3, 1/3)$, both the market-plus-Fisher metric and the
     endogenous metric have strictly positive intrinsic Gaussian curvature
     (`gaussianCurvature_simplexMarketFisher_centroid_dim3_pos`,
     `gaussianCurvature_simplexEndo_smul_one_centroid_dim3`) and satisfy
     `paperCurvatureFormula < 0` (`paperCurvatureFormula_simplexMarketFisher_centroid_dim3_neg`,
     `centroid_warpage_hierarchy_benchmark_dim3`), preserving the magnitude hierarchy
     $0 = |K_{\mathrm{market}}| < |K_{\mathrm{MF}}| < |K_{\mathrm{endo}}|$ while reversing the sign.

### 2. Boundary Exit and Infinite-Horizon Convergence of Myopic Gradient Flow `p₁` (§3.5, lines 296–298, 307–319; §4.2, lines 373–377)

- **Source statement (`paper.tex`, §3.5 & Proposition 2)**:
  Section 3.5 describes $p_0, p_1, p_2$ as three rebalancing trajectories in $\Delta^{n-1}$ joining
  $A$ to $B$, stating that $\dot w = P(\mu - 2\lambda \Sigma w)$ conserves $\sum_i w_i = 1$ and has
  $B$ as its unique stationary point on the budget hyperplane.
- **Note**:
  1. The projected gradient-ascent flow $p_1$ is a linear autonomous ODE on $[0, \infty)$ converging
     to $B$ asymptotically as $t \to \infty$ (`tendsto_gradFlowPath_atTop`), rather than reaching
     $B$ at finite time $t = 1$ unless $A = B$.
  2. Even when both endpoints $A$ and $B$ lie strictly inside the open probability simplex
     $\Delta^{n-1}$, $p_1(t)$ can leave $\Delta^{n-1}$ at finite time $t > 0$ because $P$ projects
     only onto the budget hyperplane and does not enforce positivity $w_i > 0$.
- **Counterexample & scoped repair**:
  - `Papers.arxiv_2609_22459.exists_pos_gradFlowPath_not_mem_openSimplex` in
    `Papers/arxiv-2609.22459/MarkowitzAndFlow.lean` constructs an explicit $3$-asset positive-definite
    covariance $\Sigma$, return vector $\mu$, $\lambda > 0$, and interior portfolios
    $A, B \in \Delta^2$ for which $(p_1(t))_0 < 0$ at some $t > 0$.
  - In `Papers/arxiv-2609.22459/Domination.lean`, $\mathcal{R}[p_1]$ is therefore formalized via the
    improper $[0, \infty)$ arc-length integral `gradFlowTransitionRisk`, and `prop_dom_gradFlow`
    explicitly assumes `∀ t ≥ 0, gradFlowPath Sigma μ lbd A t ∈ openSimplexWeights n`.

### 3. Reparametrization Condition for Strict Inequality in Proposition 2 (§4.2, lines 379–380, 385–387)

- **Source statement (`paper.tex`, Proposition 2)**:
  Proposition 2 states: *"The improvement is strictly positive whenever the competing path is not
  itself a geodesic of $G$."*
- **Note**:
  Because transition risk $\mathcal{R}[\gamma]$ (`Eq. (7)`) is invariant under monotone
  reparametrizations (`transitionRisk_comp_of_monotoneOn`), whereas the geodesic ODE
  $\ddot u^k + \Gamma^k_{ij}(u)\dot u^i\dot u^j = 0$ (`IsGeodesicCurveOn`) requires constant speed,
  any non-affine smooth monotone reparametrization of a minimizing geodesic achieves the exact
  minimum length $\mathcal{R}[\gamma^\star] = \mathrm{dist}(A, B)$ without satisfying the geodesic
  ODE.
- **Counterexample & scoped repair**:
  - `Papers.arxiv_2609_22459.exists_not_isGeodesicCurveOn_transitionRisk_eq_dist` in
    `Papers/arxiv-2609.22459/Domination.lean` verifies that for distinct endpoints $A \neq B$ in
    $\Delta^{n-1}$ under the market-only metric, the quadratic reparametrization
    $t \mapsto (1 - t^2) A + t^2 B$ on $[0, 1]$ attains `transitionRisk = dist` while failing
    `IsGeodesicCurveOn`.
  - Proposition 2's strict inequality is proved in full under each of three exact conditions:
    1. Transition energy (`prop_dom_strict_energy`: $E[p_2] < E[\gamma]$ whenever $\gamma$ is not an
       affine geodesic `IsGeodesicCurveOn`),
    2. Constant-speed $C^2$ competitors (`prop_dom_strict_constSpeed`: $\mathcal{R}[p_2] <
       \mathcal{R}[\gamma]$ when $\gamma$ has constant speed and is not `IsGeodesicCurveOn`), and
    3. Regular $C^2$ competitors (`prop_dom_strict_regular`: $\mathcal{R}[p_2] < \mathcal{R}[\gamma]$
       whenever $\gamma$ has nonvanishing velocity and is not a monotone $C^1$-reparametrized
       geodesic `IsUnparametrizedGeodesicOn`).

## Source & Attribution

- **Title**: *A Differential-Geometric Framework for Risk-Optimal Asset Reallocation*
- **Author(s)**: Georgios Leventidis, Evangelos Melas
- **Copyright**: Copyright © 2026 Georgios Leventidis, Evangelos Melas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22459v1 (`arXiv:2609.22459v1`, submitted 2026-09-18, updated 2026-09-22); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
