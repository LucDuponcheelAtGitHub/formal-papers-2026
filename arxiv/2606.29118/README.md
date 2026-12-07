# Formalization of `arXiv:2606.29118v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brian Keith-Norambuena, *"An Information-Geometric Justification for
Composite Coherence in Event-Based Narrative Extraction"* (`arXiv:2606.29118v1`).

## Source & Attribution

- **Title**: *An Information-Geometric Justification for Composite Coherence in Event-Based Narrative Extraction*
- **Author(s)**: Brian Keith-Norambuena
- **Copyright**: Copyright © 2026 Brian Keith-Norambuena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29118 (`arXiv:2606.29118v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every mathematical definition, lemma, proposition, theorem, corollary,
  formal remark, ablation table construction, and geometric counterexample in Sections 2–6 of
  `coherence_metric_paper_arxiv.tex` (`arXiv:2606.29118v1`) is
  formalized without `sorry`, including a full proof of Chentsov's uniqueness theorem on finite
  open probability simplices, the product-of-spheres Riemannian isometry, and the bottleneck-gap
  profile analysis.
- **Empirical / non-theorem sections**: Section 7 (Experiments 1–7 on corpora) and Supplementary
  Materials Sections S1–S9 report empirical evaluations on real-world corpora and heuristic
  commentary (e.g., the non-rigorous rate-distortion analogy of Section S6) and contain no
  additional mathematical theorems beyond those formalized from Sections 2–6.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2606_29118` and are exported
through [`Papers/arxiv_2606_29118.lean`](Papers/arxiv_2606_29118/):

- [`Combinators.lean`](Papers/arxiv_2606_29118/Combinators.lean): Candidate combinators (`coherenceAM`, `coherenceHM`,
  `coherenceGM`, `coherenceQuad`, `coherenceMin`, `coherenceMax`), the power-mean spectrum
  `powerMean`, continuity at $\alpha = 0$ and limits at $\pm\infty$, strict monotonicity,
  log-additivity uniqueness (`prop:log-additive`), compensability ordering chain (`eq:pm-chain`),
  position of `coherenceQuad` (`lem:quad-position`), and Figure 2 balanced/imbalanced evaluations.
- [`AxiomsAndScaleInvariance.lean`](Papers/arxiv_2606_29118/AxiomsAndScaleInvariance.lean): Uniform power-rescaling
  invariance (`prop:scale-inv`), coherence graphs, storylines, and maximin extraction invariance
  with a 4-vertex DAG counterexample (`cor:maximin-scale-inv`), conditional axiomatic
  characterization under axioms A1–A4 (`thm:axioms`), and all four Table 1 axiom ablations
  (`tab:axiom-ablation`).
- [`BottleneckGap.lean`](Papers/arxiv_2606_29118/BottleneckGap.lean): Smoothness of `powerMean` and `bottleneckGap`,
  even/odd hyperbolic decomposition, exact maximization condition for the even component at
  $\alpha = 0$, first and second derivatives at $0$, local-maximum uniqueness and Taylor
  displacement bounds (`prop:gap-profile`), and a concrete two-point probability witness on
  $[1/10, 1]^2$.
- [`InformationTheoryConnections.lean`](Papers/arxiv_2606_29118/InformationTheoryConnections.lean): Canonical channel
  primitives on `Metric.sphere (0 : E) 1` and `InformationTheory.ProbSimplex ι` (`angularDist`,
  `angularSim`, `topicSim`, `compositeCoherence`), data processing information hierarchy
  (`prop:dpi`), scale complementarity (`def:complementarity`), random-hyperplane SimHash collision
  probability (`prop:simhash`), base-2 Jensen–Shannon divergence as uniform-mixture mutual
  information (`prop:jsd-mi`), and topic cost distinguishability (`cor:topic-cost`).
- [`MetricAndHellinger.lean`](Papers/arxiv_2606_29118/MetricAndHellinger.lean): Bounded dissimilarity metrics for AM and
  Min (`prop:bounded-metrics` parts 1–2), abstract, sphere-simplex, and open-simplex
  triangle-inequality violations for $1 - C_{\mathrm{GM}}$ (`prop:bounded-metrics` part 3,
  `fig:triangle-violation`), and the unhalved Hellinger chord identities, finite-distance sandwich,
  $O(t^3)$/$O(t^4)$ diagonal tightness, topic-cost sandwich, and pointwise Fisher–Rao bound
  (`prop:hellinger`).
- [`ProductManifold.lean`](Papers/arxiv_2606_29118/ProductManifold.lean): Normalized $\ell^2$-product metric `prodMetric`,
  document pseudometric `docProdMetric`, $C_{\mathrm{Quad}} = 1 - d_\times^2$, separate channel
  monotonicity, and open-simplex non-functionality of $C_{\mathrm{GM}}$ in $d_\times$
  (`thm:metric-gm`), exact product cost decomposition (`thm:geodesic`), Fisher–Rao substitution
  and $O(\epsilon^3)$ infinitesimal Taylor expansion (`rem:fisher-connection`, `rem:infinitesimal`),
  Chentsov's uniqueness theorem and local Fisher–Rao compatibility (`thm:chentsov`,
  `cor:canonical-topic`), product-of-spheres local Riemannian isometry and nonnegative sectional
  curvature (`prop:spheres`), and soft full-support membership vs. hard one-hot vertex collapse
  (`prop:soft-membership`).

## Supporting Library Modules (`PaperLib`)

Reusable, paper-independent theory proved under standard Lean axioms:

- `PaperLib.Geometry.Sphere.HyperplaneSeparation`: random-hyperplane separation probability on
  real inner product spaces under orthogonally invariant laws (specialized to standard Gaussian and
  uniform spherical measures).
- `PaperLib.InformationTheory.KullbackLeibler.FiniteJensenShannon`: finite Jensen–Shannon
  divergence and base-2 Jensen–Shannon distance metric structure (including the Endres–Schindelin
  / Österreicher–Vajda triangle inequality).
- `PaperLib.InformationTheory.KullbackLeibler.JensenShannonBounds`: Topsøe's Hellinger /
  Bhattacharyya sandwich and pointwise arc-length bounds for finite JSD.
- `PaperLib.InformationTheory.KullbackLeibler.JensenShannonExpansion`: second-order and cubic
  Fisher–Rao Taylor expansions, mixed Hessian recovery, infinitesimal metric speeds, and
  finite-distance non-functionality on $\Delta_3^\circ$.
- `PaperLib.InformationTheory.FisherInformation.FisherRao.Basic`: smooth manifold structure on
  `OpenProbSimplex`, Fisher–Rao inner product, parametric Fisher information matrix, and
  coordinate metric matrix.
- `PaperLib.InformationTheory.FisherInformation.FisherRao.Geodesics`: square-root sphere
  embedding, radius-2 local Riemannian isometry, constant sectional curvature $1/4$ (Fisher–Rao)
  and $2\ln 2$ (base-2 JSD), and manifold-curve metric speed compatibility.
- `PaperLib.InformationTheory.FisherInformation.FisherRao.Chentsov`: congruent Markov embeddings
  and full proof of Chentsov's uniqueness theorem for both statistical metric families and smooth
  Riemannian bundle metrics, with sharpness witnesses.

## Paper Result Index (`arXiv:2606.29118v1`)

| Source result | Module | Primary Lean declaration(s) |
| :--- | :--- | :--- |
| Proposition (`thm:geodesic`, `eq:exact-decomp`) | `ProductManifold.lean` | `coherenceCostFun`, `strictMonoOn_coherenceCostFun`, `strictConvexOn_coherenceCostFun`, `compositeCoherence_pos_iff`, `neg_log_compositeCoherence_eq` |
| Remark (`rem:fisher-connection`, `eq:fisher-substitution`) | `ProductManifold.lean` | `fisherApproxJSDist`, `fisherSubstCost`, `neg_log_compositeCoherence_le_fisherSubstCost`, `isBigO_neg_log_compositeCoherence_sub_fisherSubstCost` |
| Remark (`rem:infinitesimal`, `eq:geodesic-approx`) | `ProductManifold.lean` | `isBigO_coherenceCostFun_sub_quadratic`, `isBigO_neg_log_compositeCoherence_taylor_prod`, `isBigO_neg_log_compositeCoherence_taylor_prodMetric` |
| Theorem (`thm:chentsov`) | `ProductManifold.lean` | `chentsov_uniqueness_paper`, `chentsov_uniqueness_riemannian_paper` |
| Corollary (`cor:canonical-topic`) | `ProductManifold.lean` | `local_fisher_rao_compatibility`, `not_function_of_bhattacharyyaAngle_finiteJSDistBase2`, `not_function_of_fisherRaoDist_finiteJSDistBase2` |
| Proposition (`prop:spheres`) | `ProductManifold.lean` | `prodSphereSimplexFRMetric`, `prodSphericalEmbed`, `prodSphereSimplexFRMetric_pullback_eq`, `isLocalRiemannianIsometry_prodSphericalEmbed`, `nonneg_sectionalCurvature_prodSphereSimplexFRMetric` |
| Proposition (`prop:log-additive`) | `Combinators.lean` | `neg_log_coherenceGM`, `sum_neg_log_coherenceGM_path`, `not_log_additive_powerMean`, `not_log_additive_coherenceMax`, `not_log_additive_coherenceMin` |
| Theorem (`thm:metric-gm`, `eq:product-metric`) | `ProductManifold.lean` | `prodMetric`, `isRealMetric_prodMetric`, `prodMetric_mem_Icc`, `docProdMetric`, `compositeCoherence_antitone_dists`, `compositeCoherence_not_function_of_prodMetric` |
| Proposition (`prop:scale-inv`) | `AxiomsAndScaleInvariance.lean` | `isRankingInvariant_coherenceGM`, `isRankingInvariant_coherenceMin`, `isRankingInvariant_coherenceMax`, `not_isRankingInvariant_powerMean`, `powerMean_rankingInvariant_iff` |
| Corollary (`cor:maximin-scale-inv`) | `AxiomsAndScaleInvariance.lean` | `maximin_scale_invariant_GM_Min_Max`, `exists_coherenceGraph_not_maximin_scale_invariant` |
| Theorem (`thm:axioms`) & Table 1 (`tab:axiom-ablation`) | `AxiomsAndScaleInvariance.lean` | `coherenceGM_satisfies_axioms`, `axiomatic_characterization_GM`, `axiom_ablation_A1`–`axiom_ablation_A4` |
| Proposition (`prop:gap-profile`) | `BottleneckGap.lean` | `gapEven_add_gapOdd`, `gapEven_eq`, `gapOdd_eq`, `gapEven_isMax_zero_iff`, `deriv_bottleneckGap_zero`, `deriv2_bottleneckGap_zero`, `bottleneckGap_localMax_spec`, `bottleneckGap_witness_nonvacuity` |
| Ordering chain (`eq:pm-chain`) & Lemma (`lem:quad-position`) | `Combinators.lean` | `coherenceMin_le_coherenceHM`, `coherenceHM_le_coherenceGM`, `coherenceGM_le_coherenceAM`, `coherenceAM_le_coherenceMax`, `coherenceAM_le_coherenceQuad`, `coherenceQuad_le_coherenceMax_iff`, `not_exists_powerMean_eq_coherenceQuad` |
| Proposition (`prop:bounded-metrics`) & Fig. 3 (`fig:triangle-violation`) | `MetricAndHellinger.lean` | `isRealMetric_sphereSimplexDissimAM`, `isRealMetric_sphereSimplexDissimMin`, `threePoint_dissimGM_triangle_violation`, `exists_sphereSimplex_dissimGM_triangle_violation`, `exists_openProbSimplex_dissimGM_triangle_violation` |
| Proposition (`prop:hellinger`) | `MetricAndHellinger.lean` | `unhalvedHellinger_sq`, `unhalvedHellinger_eq_two_mul_sin`, `hellinger_sandwich`, `hellinger_topicCost_sandwich`, `isBigO_finiteJSDistBase2_sub_unhalvedHellinger_pow_three`, `finiteJSDistBase2_le_bhattacharyyaAngle_div_sqrt_two_log_two` |
| Proposition (`prop:dpi`) & Remark (`def:complementarity`) | `InformationTheoryConnections.lean` | `information_hierarchy_dpi`, `ExhibitsScaleComplementarity`, `coherenceGM_compositeInformative`, `compositeCoherence_not_function_of_channel`, `exists_exhibitsScaleComplementarity_coherenceGM` |
| Proposition (`prop:simhash`) | `InformationTheoryConnections.lean` | `simhash_collision_prob`, `simhash_collision_prob_stdGaussian`, `simhash_collision_prob_uniformSphere` |
| Proposition (`prop:jsd-mi`) & Corollary (`cor:topic-cost`) | `InformationTheoryConnections.lean` | `mixtureJointMeasure`, `finiteJSDBase2_eq_mutualInfoBase2`, `neg_log_topicSim_eq_topicCostOfMI`, `strictMonoOn_topicCostOfMI`, `tendsto_topicCostOfMI_atTop` |
| Remark (`prop:soft-membership`) | `ProductManifold.lean` | `fisherRaoRiemannianMetric_pos_def`, `topicSim_openProbSimplex_mem_Ioc`, `exists_openProbSimplex_topicSim_eq`, `tendsto_simplex_boundary_inv_weight_atTop`, `topicSim_single`, `finiteJSDistBase2_single` |

## Formalization Notes

None. See [Formalization Notes](#formalization-notes).

All compiled mathematical statements in Sections 2–6 of
`coherence_metric_paper_arxiv.tex` (`arXiv:2606.29118v1`,
Brian Keith-Norambuena, *"An Information-Geometric Justification for Composite Coherence in
Event-Based Narrative Extraction"*) formalized as stated without requiring mathematical
corrections.
