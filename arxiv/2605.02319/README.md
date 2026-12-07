# Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of Seung-Hyun Nam, Hyun-Young Park, and Si-Hyeon Lee, *Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives* (`arXiv:2605.02319v2`, compiled source `2611_main_single.tex`).

## Source & Attribution

- **Title**: *Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives*
- **Author(s)**: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee
- **Copyright**: Copyright © 2026 Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.02319 (`arXiv:2605.02319v2`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, propositions, theorems, lemmas, corollaries, formal mathematical remarks (Remarks 1, 4, and 6), and statistical-decision applications in `2611_main_single.tex` (`arXiv:2605.02319v2`) are formalized without `sorry` under standard Lean axioms across `Papers/arxiv-2605.02319.lean` and its 11 submodules (Remarks 2, 3, 5, and 7 are qualitative literature/algorithmic remarks).

## Formalization Notes

None.

## Module Map

- [`Papers/arxiv-2605.02319.lean`](Papers/arxiv_2605_02319/): umbrella entrypoint re-exporting all submodules under `Papers.arxiv_2605_02319`.
- [`Papers/arxiv-2605.02319/PolyhedralCone.lean`](Papers/arxiv_2605_02319/PolyhedralCone.lean): Minkowski–Weyl / Carathéodory decomposition (`polyhedralCone_caratheodory`), extreme-ray generation up to positive scaling, and rank-one active-constraint kernel characterization (`isExtremalRayGen_ofMatrix_iff_ker_activeSubmatrix`) for polyhedral cones `PointedCone.comap` (Section II-B).
- [`Papers/arxiv-2605.02319/Defs.lean`](Papers/arxiv_2605_02319/Defs.lean): finite discrete channels (`FiniteChannel`, `IsEpsLDP`, `epsLDPChannels`), Blackwell order (`BlackwellDom`, `BlackwellEquiv`), maximal $\varepsilon$-LDP channels (`maxLDPChannels`), functional utility properties (`SatisfiesDPI`, `SatisfiesDSQCVX`, `SatisfiesDSA`, `SatisfiesCCV`, `IsGInvariantMap`), finite statistical decision scenarios (`DecisionScenario`, `DecisionRule`), Bayesian/minimax optimal risks and PUTs, equalizer rule, and $G$-invariance (`IsGInvariant`, `IsGInvariantPrior`, `gInvLDPChannels`).
- [`Papers/arxiv-2605.02319/FunctionalRisks.lean`](Papers/arxiv_2605_02319/FunctionalRisks.lean): implications among functional properties (`satisfiesCCV_of_dpi_of_dsa`, `satisfiesDSQCVX_of_dsa`), counterexample showing DPI + DS-QCVX do not imply CCV (`exists_dpi_dsqcvx_not_ccv`), structural properties of optimal Bayesian and minimax risks (Proposition 3 / Appendix A-A), $\ell_1$-Lipschitz bounds, and bridges to `ProbabilityTheory.bayesRisk` and `ProbabilityTheory.minimaxRisk`.
- [`Papers/arxiv-2605.02319/MaximalLDP.lean`](Papers/arxiv_2605_02319/MaximalLDP.lean): geometric $\varepsilon$-LDP cone (`ldpCone`), extreme-ray dominance and characterization (`exists_maxLDPChannels_blackwellDom`, `mem_maxLDPChannels_iff_isExtremalRayGen`), subset characterization of extreme rays (`isExtremalRayGen_ldpCone_iff`), maximal $\varepsilon$-LDP polytope `MaxLDPPolytope` and extremal channels `extremalLDPChannel`, bijection `extremalLDPEquiv : MaxLDPPolytope X ε ≃ MaxLDPQuotient X ε` (Theorem 5), and binary randomized response optimality (Corollary 6).
- [`Papers/arxiv-2605.02319/GeneralConeDP.lean`](Papers/arxiv_2605_02319/GeneralConeDP.lean): unified geometric characterization (`prop_max_LDP_geo`, Proposition 8) and extension to general finite polyhedral cones (`coneChannels`), nonnegative-cone augmentation (`maxChannels_cone_nonnegAug`), and metric differential privacy (`metricDPChannels`, Remark 4, plus bridges to `InformationTheory.IsApproxMetricPrivate`), with a nontrivial metric-DP extreme-ray witness.
- [`Papers/arxiv-2605.02319/PUTReductions.lean`](Papers/arxiv_2605_02319/PUTReductions.lean): domain reductions of optimal PUT to maximal and $G$-invariant maximal LDP channels (Theorem 4 / Appendix A-B) and polytope attainment for Bayesian and minimax decision risks.
- [`Papers/arxiv-2605.02319/GroupInvariantPUT.lean`](Papers/arxiv_2605_02319/GroupInvariantPUT.lean): $G$-invariant maximal $\varepsilon$-LDP polytope `GInvMaxLDPPolytope`, bijection with $\max^G(\mathcal{Q}_{\mathcal{X}, \varepsilon}) / {\sim}$ (Definition 14, Theorem 11), exact closed-form single-orbit staircase channels under transitive group actions (`exists_orbitStaircaseChannel_eq_sInf`, Corollary 12 / Appendix A-C), and optimality of the $k$-subset selection mechanism under symmetric-group invariance (`perm_sInf_epsLDPChannels_eq_subsetSelection`, Remark 6).
- [`Papers/arxiv-2605.02319/HypothesisTesting.lean`](Papers/arxiv_2605_02319/HypothesisTesting.lean): $m$-ary smoothed point-mass hypothesis testing under zero-one loss and uniform prior (Section IV-A), exact Bayesian risk of subset selection channels, optimality of $k = 1$, and equality of Bayesian and minimax PUTs via the equalizer rule.
- [`Papers/arxiv-2605.02319/CardioidModel.lean`](Papers/arxiv_2605_02319/CardioidModel.lean): discrete cardioid statistical model on $\mathbb{Z}_m$ with $\theta \in [0, 2\pi)$, cosine loss, circular $\mathbb{Z}_m$-invariance, phasor sums, and Bayes decision rule `cardioidBayesRule` (Section IV-B).
- [`Papers/arxiv-2605.02319/CardioidPhasor.lean`](Papers/arxiv_2605_02319/CardioidPhasor.lean): trigonometric bounds showing contiguous-$k$-arc subsets maximize $\Vert\sum_{x \in y} e^{i 2\pi x / m}\Vert$ and vanishing identities $\sum_{y \in \mathcal{O}} \cos(\hat{\theta}_y - \theta) = 0$ and $\sum_{y \in \mathcal{O}} \cos^2(\hat{\theta}_y - \theta) = |\mathcal{O}|/2$ when $|\mathcal{O}| \ge 3$.
- [`Papers/arxiv-2605.02319/ParametricEstimation.lean`](Papers/arxiv_2605_02319/ParametricEstimation.lean): optimal Bayesian risk and contiguous-$k$-arc Bayesian PUT for discrete cardioid parametric estimation, frequentist risk constancy in both the $\Vert Z_y\Vert = 0$ and $\Vert Z_y\Vert > 0$ regimes, equalizer rule $R_{\mathrm{M}}^*(Q) = R_{\mathrm{B}}^*(Q; \lambda)$, and closed-form minimax PUT (Section IV-B).

Supporting foundation modules:
- [`PaperLib/InformationTheory/DifferentialPrivacy/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/Defs.lean): discrete Markov kernels (`IsDiscreteMarkovKernel`) and pure $\varepsilon$-LDP (`IsPureDP`).
- [`PaperLib/InformationTheory/DifferentialPrivacy/MetricPrivacy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/MetricPrivacy.lean): metric differential privacy (`IsApproxMetricPrivate`).
- [`PaperLib/Probability/Decision/BlackwellComparison.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/BlackwellComparison.lean): Blackwell sufficiency (`IsBlackwellSufficient`, `IsBlackwellEquivalent`), Bayesian risk (`bayesRisk`), and minimax risk (`minimaxRisk`).
- `TauCeti.Geometry.Convex.Cone.{Face.Finite, Face.Generation, MinkowskiWeyl}`: finite polyhedral cones, extreme-ray generation, and Minkowski–Weyl decomposition.
- `TauCeti.Probability.Distributions.Uniform.Finite`: uniform measures on finite sets (`Measure.uniformOfFinset`).

## Theorem Correspondence

| Paper Reference (`2611_main_single.tex`) | Lean Declaration(s) | Module |
|---|---|---|
| Section II-B, Defs. 1–2 (`def:ext_ray`) | `PointedCone.comap`, `PointedCone.IsFaceOf`, `ray_smul_eq_ray` | `PolyhedralCone.lean` |
| Section II-B, Prop. 1 (`prop:carath_cone`) | `polyhedralCone_caratheodory` | `PolyhedralCone.lean` |
| Section II-B, Def. 3 & Prop. 2 (`prop:ex_ray_rank`) | `isExtremalRayGen_ofMatrix_iff_ker_activeSubmatrix` | `PolyhedralCone.lean` |
| Section II-C, Def. 4 ($\varepsilon$-LDP) | `FiniteChannel.IsEpsLDP`, `epsLDPChannels` | `Defs.lean` |
| Section II-C, Defs. 5–6 (`def:g_invariant_problem`, `def:invariant_ch`) | `DecisionScenario.IsGInvariant`, `IsGInvariantPrior`, `FiniteChannel.IsGInvariant`, `gInvLDPChannels` | `Defs.lean` |
| Section III-A, Defs. 7–8 (Blackwell order, maximal LDP) | `BlackwellDom`, `BlackwellEquiv`, `maxLDPChannels` | `Defs.lean` |
| Section III-A, Defs. 9–10 (`def:struct`, `def:invariant_utility`) | `SatisfiesDPI`, `SatisfiesDSQCVX`, `SatisfiesDSA`, `SatisfiesCCV`, `IsGInvariantMap` | `Defs.lean` |
| Section III-A, Remark 1 (DPI/DSA/CCV/DS-QCVX) | `satisfiesCCV_of_dpi_of_dsa`, `satisfiesDSQCVX_of_dsa`, `exists_dpi_dsqcvx_not_ccv` | `FunctionalRisks.lean` |
| Section III-A, Prop. 3 (`prop:BM_structure`) / App. A-A | `DecisionScenario.bm_structure`, `DecisionScenario.ofReal_optBayesRisk_eq_bayesRisk`, `DecisionScenario.ofReal_optMinimaxRisk_eq_minimaxRisk` | `FunctionalRisks.lean` |
| Section III-A, Thm. 4 (`thm:opt_PUT_red`) / App. A-B | `sInf_epsLDPChannels_eq_sInf_maxLDPChannels`, `sInf_epsLDPChannels_eq_sInf_gInvMaxLDPChannels`, `DecisionScenario.exists_maxLDPPolytope_eq_putBayes`, `DecisionScenario.exists_maxLDPPolytope_eq_putMinimax` | `PUTReductions.lean` |
| Section III-B, Def. 11 & Thm. 5 (`thm:extremal_LDP_is_max`) | `MaxLDPPolytope`, `extremalLDPChannel`, `extremalLDPChannel_mem_maxLDPChannels`, `blackwellEquiv_extremalLDPChannel_iff`, `extremalLDPEquiv` | `MaximalLDP.lean` |
| Section III-B, Cor. 6 (Binary RR optimality) | `binaryRRChannel_matrix_fin_two`, `mem_maxLDPChannels_iff_blackwellEquiv_binaryRR` | `MaximalLDP.lean` |
| Section III-B, Def. 12 & Lem. 7 (`lem:LDP_cone`) | `ldpCone`, `isEpsLDP_iff_rows_mem_ldpCone`, `ldpCone_eq_ofMatrix_full`, `ldpCone_eq_ofMatrix_diff` | `MaximalLDP.lean` |
| Section III-B, Prop. 8 (`prop:max_LDP_geo`) | `exists_maxLDPChannels_blackwellDom`, `mem_maxLDPChannels_iff_isExtremalRayGen`, `mem_maxLDPChannels_iff_of_isEpsLDP`, `prop_max_LDP_geo` | `MaximalLDP.lean`, `GeneralConeDP.lean` |
| Section III-B, Lem. 9 (`lem:equiv_ch`, channel equivalences) | `blackwellEquiv_relabel`, `blackwellEquiv_zeroPad`, `FiniteChannel.rowSplit`, `blackwellEquiv_rowSplit`, `blackwellEquiv_of_rowGather` | `MaximalLDP.lean` |
| Section III-B, Remark 4 (`rmk:general_const`, cone/metric DP) | `coneChannels`, `exists_maxChannels_cone_blackwellDom`, `mem_maxChannels_cone_iff_isExtremalRayGen`, `maxChannels_cone_nonnegAug`, `metricDPChannels`, `exists_maxMetricDPChannels_blackwellDom`, `mem_maxMetricDPChannels_iff_isExtremalRayGen` | `GeneralConeDP.lean` |
| Section III-B, Lem. 10 (`lem:ext_ray_LDP`) | `isExtremalRayGen_ldpCone_iff` | `MaximalLDP.lean` |
| Section III-C, Defs. 13–14 & Thm. 11 (`thm:G_inv_poly`) | `IsGInvariantWeight`, `GInvMaxLDPPolytope`, `gInvExtremalLDPEquiv`, `sInf_epsLDPChannels_eq_iInf_gInvMaxLDPPolytope` | `GroupInvariantPUT.lean` |
| Section III-C, Cor. 12 (`cor:PUT_transitive`) / App. A-C | `exists_orbitStaircaseChannel_eq_sInf`, `sInf_epsLDPChannels_eq_inf_orbitStaircaseChannel` | `GroupInvariantPUT.lean` |
| Section III-C, Remark 6 (`rmk:SS`, subset selection) | `subsetSelectionChannel_mem_epsLDPChannels`, `perm_sInf_epsLDPChannels_eq_subsetSelection` | `GroupInvariantPUT.lean` |
| Section IV-A (`sec:priv_HT`, Hypothesis Testing) | `hypothesisTestingScenario`, `optBayesRisk_subsetSelectionChannel`, `hypothesisTestingScenario_putBayes`, `hypothesisTestingScenario_risk_subsetUniformRule_const`, `optMinimaxRisk_subsetSelectionChannel`, `hypothesisTestingScenario_putMinimax_eq_putBayes`, `hypothesisTestingScenario_putMinimax` | `HypothesisTesting.lean` |
| Section IV-B (`sec:priv_PE`, Cardioid Parametric Estimation) | `cardioidPEScenario`, `norm_phasorSum_contiguousZModSubset`, `orbitPhasorNorm_le`, `optBayesRisk_orbitStaircaseChannel`, `cardioidPEScenario_exists_optimalBayes`, `cardioidPEScenario_putBayes`, `cardioidPEScenario_risk_cardioidBayesRule_const`, `optMinimaxRisk_orbitStaircaseChannel`, `cardioidPEScenario_putMinimax_eq_putBayes`, `cardioidPEScenario_putMinimax`, `cardioidPEScenario_exists_optimalMinimax` | `CardioidModel.lean`, `CardioidPhasor.lean`, `ParametricEstimation.lean` |
