# Lean 4 Formalization of *The Condition-Number Principle for Prototype Clustering*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies encountered while formalizing Romano Li and Jianfei Cao,
*The Condition-Number Principle for Prototype Clustering* (`arXiv:2604.07744v1`), between the
main-text statements and their proofs in the compiled appendix. Both items below are repairable
omissions of hypotheses that the appendix proofs themselves supply; explicit counterexamples to the
unguarded main-text statements and full proofs of the amended statements are verified under
standard Lean axioms.

### 1. Proposition 5.4(i): $k$-Means Displacement Control Requires Small-Displacement Locality

- **Source location**: `\label{prop:eta_control}` / `\label{eq:eta-kmeans}`
  (`05-stability.tex:106-114`, `arXiv:2604.07744v1`); appendix proof at `B.tex:283-390` (with
  shrinking invoked at `B.tex:304`).
- **Issue**: Proposition 5.4(i) in `05-stability.tex:110-114` assumes $g(r) = r^2$, Assumption 5.3
  (`\label{ass:local-qg}`, local quadratic growth on a neighborhood $\mathcal{U}$ of $\theta^*$),
  and $\hat{\theta} \in \mathcal{U}$, and concludes $\eta \lesssim D_{\mathrm{eff}} \sqrt{\delta +
  \delta_{\mathrm{approx}}}$ without requiring $\eta < \gamma / 2$ or shrinking $\mathcal{U}$.
  In `B.tex:304`, the proof shrinks $\mathcal{U}$ so that $\hat{\theta} \in \mathcal{U}$ forces
  $\eta < \gamma / 2$ before applying Lemma B.2. Without
  either constraining $\eta < \gamma / 2$ or shrinking $\mathcal{U}$, the inequality fails even
  when Assumption 5.3 holds globally with $c_{\mathrm{qg}} = 1$ and $\mathcal{U} = \mathbb{R}^k$.
- **Counterexample (`Papers.arxiv_2604_07744.counterexample_prop_eta_control_kmeans`)**: Take
  $n = 15$ points in $\mathbb{R}$ given by $x = (0, 4, \dots, 4, 6, \dots, 6)$ (one point at $0$,
  seven at $4$, seven at $6$), $k = 2$, benchmark prototypes $\theta^* = (0, 5)$, and benchmark
  partition $\mathcal{C}^*$ assigning $0$ to cluster $0$ and the $14$ points at $\{4, 6\}$ to
  cluster $1$. Then:
  - $D_{\mathrm{eff}} = 1$, $\Delta_0 = 5$, $\gamma = \Delta_0 - 2 D_{\mathrm{eff}} = 3 > 0$, and
    $c_b = 1 / 15 > 0$;
  - every benchmark prototype equals its cluster empirical mean, so
    `HasLocalQuadraticGrowth x cStar θStar 1 Set.univ` holds globally with $c_{\mathrm{qg}} = 1$
    and $\mathcal{U} = \mathrm{Set.univ}$;
  - $\mathsf{OPT}_{15} = 14 = \mathcal{L}_{15}(\mathcal{C}^*, \theta^*)$ (so $\delta_{\mathrm{approx}} = 0$);
  - the competing partition $\hat{\mathcal{C}}$ placing $\{0, 4, \dots, 4\}$ in cluster $0$ and
    $\{6, \dots, 6\}$ in cluster $1$ with centroids $\hat{\theta} = (7/2, 6) \in \mathcal{U}$
    also achieves $\mathcal{L}_{15}(\hat{\mathcal{C}}, \hat{\theta}) = 14 = \mathsf{OPT}_{15}$
    (so $\delta = 0$), yet $\eta = d_{\mathrm{match}}(\hat{\theta}, \theta^*) = 7 / 2 > 0$.
- **Formalization**:
  - `Papers.arxiv_2604_07744.kmeans_disp_control` adds the explicit locality guard
    $\eta < \gamma / 2$ and proves
    $\eta \le (D_{\mathrm{eff}} / \sqrt{c_{\mathrm{qg}} c_b}) \sqrt{\delta + \delta_{\mathrm{approx}}}$.
  - `Papers.arxiv_2604_07744.hasLocalQuadraticGrowth_shrink` and
    `Papers.arxiv_2604_07744.kmeans_disp_control_shrink` formalize the appendix shrinking step
    (`B.tex:304`): shrinking any neighborhood $\mathcal{U}$ satisfying Assumption 5.3 produces a
    sub-neighborhood $\mathcal{U}' \subseteq \mathcal{U}$ on which $\eta < \gamma / 2$ and the
    displacement bound both hold automatically.

### 2. Proposition 5.4(ii): $k$-Medoids Exact Recovery Requires Permutation Uniqueness

- **Source location**: `\label{prop:eta_control}` / `\label{eq:eta-medoids-gap}`
  (`05-stability.tex:116-123`, `arXiv:2604.07744v1`); appendix proof at `B.tex:407-450` (with
  uniqueness invoked at `B.tex:448`).
- **Issue**: Proposition 5.4(ii) in `05-stability.tex:116-123` assumes $g(r) = r$, a finite
  feasible prototype set $\Theta$, and $(\delta + \delta_{\mathrm{approx}}) \mathsf{OPT}_n <
  \Delta_{\min}$, and concludes $\eta = 0$. The appendix proof (`B.tex:423-427`) defines the
  profiled objective $V(\theta) := \min_{\mathcal{C}} \mathcal{L}_n(\mathcal{C}, \theta)$ and
  $\Delta_{\min}:= \min \{ |V(\theta) - V(\theta^*)|: \theta \in \Theta^k,\; V(\theta) \ne
  V(\theta^*) \}$, deduces $V(\hat{\theta}) = V(\theta^*)$, and then invokes (`B.tex:448`) the
  additional hypothesis that the $V(\theta^*)$ level set on $\Theta^k$ is unique up to prototype
  permutation. Without that uniqueness hypothesis, distinct non-equivalent prototype tuples can
  tie at the exact minimum objective value, giving $\Delta_{\min} > 0$ and $\eta > 0$.
- **Counterexample (`Papers.arxiv_2604_07744.counterexample_prop_eta_control_kmedoids`)**: Take
  $n = 4$ points in $\mathbb{R}$ given by $x = (0, 1, 10, 11)$, $\Theta = \{0, 1, 10, 11\}$,
  $k = 2$, $\theta^* = (0, 10)$, and $\mathcal{C}^* = (0, 0, 1, 1)$. Then:
  - $D_{\mathrm{eff}} = 1$, $\Delta_0 = 10$, and $\gamma = 8 > 0$;
  - $\mathsf{OPT}_4 = 2 = \mathcal{L}_4(\mathcal{C}^*, \theta^*)$ (so $\delta_{\mathrm{approx}} = 0$);
  - all feasible prototype pairs in $\Theta^2$ yield $V(\theta) \in \{2, 19, 20, 22\}$, so
    $\Delta_{\min} = 17 > 0$ and $(\delta + \delta_{\mathrm{approx}})\mathsf{OPT}_4 = 0 < 17$ for
    $\delta = 0$;
  - yet the optimal tuple $\hat{\theta} = (1, 11) \in \Theta^2$ attains
    $\mathcal{L}_4(\mathcal{C}^*, \hat{\theta}) = 2 = \mathsf{OPT}_4$ with prototype displacement
    $\eta = d_{\mathrm{match}}(\hat{\theta}, \theta^*) = 1 > 0$.
- **Formalization**:
  - `Papers.arxiv_2604_07744.kmedoids_profiledObj_eq_of_lt_discreteGapMin` proves
    unconditionally (without uniqueness) that $(\delta + \delta_{\mathrm{approx}})\mathsf{OPT}_n <
    \Delta_{\min}$ implies $V(\hat{\theta}) = V(\theta^*)$.
  - `Papers.arxiv_2604_07744.kmedoids_disp_eq_zero` adds the permutation-uniqueness hypothesis on
    the $V(\theta^*)$ level set (`B.tex:448`) and proves $\eta = 0$ together with
    $\exists \pi \in \Pi_k,\; \hat{\theta} = \theta^* \circ \pi$.
  - `Papers.arxiv_2604_07744.discreteGapMin_pos_of_unique_minimizer` shows $\Delta_{\min} > 0$
    whenever $\Theta$ is finite, $V(\theta^*)$ is attained uniquely up to permutation, and
    $\Theta^k$ contains a non-permutation tuple.

## Source & Attribution

- **Title**: *The Condition-Number Principle for Prototype Clustering*
- **Author(s)**: Romano Li, Jianfei Cao
- **Copyright**: Copyright © 2026 Romano Li, Jianfei Cao (original paper copyright (c) 2026 the author(s))
- **Source**: https://arxiv.org/abs/2604.07744 (`arXiv:2604.07744v1`); arXiv `stat.ML` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems,
corollaries, analytical examples, tightness constructions, diagnostic quantities, and extensions
of `arXiv:2604.07744v1` strictly inside `namespace Papers.arxiv_2604_07744`. Every theorem and
counterexample is proved with zero `sorry`s under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), reusing canonical clustering, metric, and variational carriers
from `PaperLib` and `Mathlib`:

- `ProbabilityTheory.clusterFiber`, `ProbabilityTheory.indexedGenCVTEnergy`, and
  `ProbabilityTheory.IsGenVoronoiAssignment` from
  `PaperLib.Statistics.Clustering.GeneralizedVoronoi`;
- `ProbabilityTheory.clusterWCSS`, `ProbabilityTheory.clusterWCSS_eq_centroid_add`,
  `ProbabilityTheory.classificationErrorRate`, and `ProbabilityTheory.IsClusterPartition` from
  `PaperLib.Statistics.Clustering.KMeans`;
- `Optimization.huber` (`PaperLib.Optimization.FirstOrder.SilverStepsize`) and
  `VariationalAnalysis.huberLoss` from
  `PaperLib.Optimization.VariationalAnalysis.InfimalConvolution`;
- `Metric.hausdorffDist` (`Mathlib.Topology.MetricSpace.HausdorffDistance`) and
  `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).

### Notes on Figures and Repairs

- **Figures**: All four compiled TikZ/PGFPlots figures (`fig_increment_geometry.tex`,
  `fig_kappa_margin_ratio.tex`, `fig_phase_transition.tex`, `fig_core_belt.tex`) are covered via
  their underlying mathematical definitions and theorems (loss-increment geometry in `Defs.lean`,
  Huber condition-number interpolation and exact phase-boundary comparison/intersection at
  `(6, 1/4)` in `LossExamples.lean`, and core–belt decomposition in `RefinedStability.lean`).
  In `fig_kappa_margin_ratio.tex`, the plotted formula for $\tau / D_{\mathrm{eff}} = 2$ agrees
  with the true Huber condition number in the quadratic regime $\gamma / D_{\mathrm{eff}} \le 2$;
  `LossExamples.lean` formalizes the exact piecewise formula across all four regimes
  (`condNumber_huber_quadratic`, `condNumber_huber_linear`, `condNumber_huber_mixed`,
  `condNumber_huber_mixed_linear_margin`).
- **Repaired Main-Text Omissions (Proposition 5.4)**: Proposition 5.4(i) and (ii) in
  `05-stability.tex:106-123` omit two hypotheses supplied in the appendix proofs (`B.tex:304`,
  `B.tex:448`): small-displacement locality ($\eta < \gamma / 2$, or neighborhood shrinking) for
  $k$-means, and permutation uniqueness of the $V(\theta^*)$ level set for $k$-medoids. Explicit
  counterexamples (`counterexample_prop_eta_control_kmeans`,
  `counterexample_prop_eta_control_kmedoids`) and the amended theorems (`kmeans_disp_control`,
  `kmeans_disp_control_shrink`, `kmedoids_disp_eq_zero`) are formalized in
  `DisplacementControl.lean` and documented in `## Formalization Notes`.

## Module Map

| Module | Source Coverage (`arXiv:2604.07744v1`) | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2604_07744.lean` | Umbrella export | Public re-export of all 8 modules |
| `Papers/arxiv_2604_07744/Defs.lean` | Sec 2, Sec 3.1, Lem B.1 | `IsAdmissibleLoss`, `uniformIncrement`, `clusteringObj`, `optObj`, `effRadius`, `protoSep`, `geomMargin`, `balanceCoeff`, `hammingDist`, `hammingDist_triangle`, `protoDisp`, `condNumber`, `condNumber_scale_invariant` |
| `Papers/arxiv_2604_07744/MainStability.lean` | Sec 3.2–3.3, Sec 6 | `pointwise_cost_misclassification`, `aggregate_excess_loss`, `global_stability`, `condNumber_stability`, `empMargin`, `guardedCondNumber`, `optGapProxy`, `stabilityCert`, `downstream_functional_stability`, `balanceCoeff_stability` |
| `Papers/arxiv_2604_07744/LossExamples.lean` | Sec 4.1–4.3 | `uniformIncrement_eq_apply_of_convexOn`, `condNumber_sq`, `condNumber_id`, `huber_eq_mul_variational`, `isAdmissibleLoss_huber`, `uniformIncrement_huber`, `condNumber_huber`, `condNumber_huber_mixed_linear_margin`, `phase_boundaries_intersect_iff`, `kmeans_threshold_lt_kmedian_of_lt_quarter` |
| `Papers/arxiv_2604_07744/TwoClusterThresholds.lean` | Sec 4.3, App A.1 (`Lem A.1`, `Lem A.2`, `Thm 4.1`) | `partitionOptObj`, `medianObj`, `merge_penalty_1d_linear`, `kmeansMixCoeff_ge_balance_mul`, `two_cluster_exact_recovery_kmeans`, `two_cluster_exact_recovery_kmedian_1d` |
| `Papers/arxiv_2604_07744/TwoClusterTightness.lean` | App A.2 | `tightnessPoints`, `tightness_kmeans_split_lt_correct`, `tightness_kmeans_cb_form`, `tightness_kmedoids_split_lt_correct`, `tightness_kmedoids_cb_form`, `tightness_scaling_lt` |
| `Papers/arxiv_2604_07744/RefinedStability.lean` | Sec 5.1–5.2, Sec 5.4, App B.2 (`Lem 5.1`, `Prop 5.2`, `Lem B.2`, `Thm 5.5`) | `clusterCore`, `clusterBelt`, `core_enhanced_margin`, `localCondNumber`, `core_local_stability`, `zero_error_core_of_lt_inv_card`, `hammingDist_le_belt_add_core`, `small_disp_voronoi_optimal`, `hamming_tube` |
| `Papers/arxiv_2604_07744/DisplacementControl.lean` | Sec 5.3 (`Ass 5.3`, `Prop 5.4`), App B.4 | `HasLocalQuadraticGrowth`, `hasLocalQuadraticGrowth_shrink`, `hasLocalQuadraticGrowth_of_empirical_means`, `kmeans_disp_control`, `kmeans_disp_control_shrink`, `counterexample_prop_eta_control_kmeans`, `profiledObj`, `discreteGapMin`, `kmedoids_disp_eq_zero`, `counterexample_prop_eta_control_kmedoids` |
| `Papers/arxiv_2604_07744/Extensions.lean` | Sec 7 (`Def 7.1`, `Rem 7.1`, `Cor 7.2`, `Prop 7.3`), App C | `heteroClusteringObj`, `lowerEnvelopeIncrement`, `upperEnvelopeScale`, `heteroCondNumber_weighted`, `heterogeneous_stability`, `treeError`, `hierarchical_stability`, `hausdorffDrift`, `trackingCondNumber`, `tracking_stability` |
