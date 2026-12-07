# Stability of Partitions Induced by Nearest-Center Assignment Under Perturbations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **MD Nahidul Hasan Sabit and Faija Anjum**, *"Stability of Partitions Induced by Nearest-Center Assignment Under Perturbations"* (`arXiv:2604.15578`, 2026).

## Formalization Notes

**Paper**: MD Nahidul Hasan Sabit and Faija Anjum, *"Stability of Partitions Induced by Nearest-Center Assignment Under Perturbations"*, `arXiv:2604.15578` (2026).

None.

## Source & Attribution

- **Title**: *Stability of Partitions Induced by Nearest-Center Assignment Under Perturbations*
- **Author(s)**: MD Nahidul Hasan Sabit, Faija Anjum
- **Copyright**: Copyright © 2026 MD Nahidul Hasan Sabit, Faija Anjum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15578 (`arXiv:2604.15578v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, counterexample construction, and quantitative remark in `arXiv:2604.15578` (Sections 3–8, the mathematical threshold and switching statements of Section 9, and Appendices A.1–A.2; synthetic Monte Carlo simulation notes in Section 9.1 and Appendix A.3 are prose illustrations without mathematical claims) is formalized inside `namespace Papers.arxiv_2604_15578` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved conditional hypotheses.

Canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` are used throughout:
- Finite index partitions $\Pi_n$: `Finpartition (Finset.univ : Finset (Fin n))`
- Labeled Euclidean point configurations $(\mathbb{R}^d)^n$ with perturbation sup-norm $\|X - X'\| = \max_i \|x_i - x_i'\|$: `Fin n → EuclideanSpace ℝ (Fin d)`
- Nearest-center assignment with fixed centers: both arbitrary deterministic tie-breaking rules via `ProbabilityTheory.IsInGenVoronoiCell` (`IsNearestCenterRule`) and canonical smallest-index tie-breaking via `ProbabilityTheory.genVoronoiAssign` (`nearestCenterAssign`)
- Stability radius $r(X, A) \in [0, \infty]$ and discrete-time instability time $\tau_\eta \in \mathbb{N} \cup \{\infty\}$: `ENNReal` and `ℕ∞`
- Random perturbations, isotropic Gaussian noise $\mathcal{N}(0, \sigma^2 I_d)$, independence, and chi-distributed Euclidean norms: `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`, and `TauCeti.Probability.chiMeasure`

## Module Map

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_15578/Defs.lean` | Section 3, Appendix A.2 | `IndexPartition`, `partitionIndicator`, `disagreeingPairs`, `partitionDist` metric properties (`[0, 1]` bounds, symmetry, triangle inequality, identity of indiscernibles for $n \ge 2$), `PointConfig`, `ClusteringRule`, `stabilityRadius`, `partitionOfAssign`, and combinatorial switching bounds (`partitionDist_partitionOfAssign_le_min`). |
| `Papers/arxiv_2604_15578/DeterministicStability.lean` | Sections 4, 5, 9.5, Appendices A.1–A.2 | `IsNearestCenterRule`, `nearestCenterAssign` (`measurable_nearestCenterAssign`), `pointMargin`, `minMargin`, boundary-margin criterion (`nearestCenterAssign_eq_of_norm_sub_lt_half_margin`), global no-switch condition (`nearestCenterPartition_eq_of_lt_half_minMargin`), boundary localization (`pointMargin_le_two_mul_of_assign_ne`), stability-radius lower bound (`half_minMargin_le_stabilityRadius`) and finiteness, partition-distance switching bound (`partitionDist_nearestCenterPartition_le_min`), and two-cluster specialization (`twoCenterPartition_eq_of_lt_half_minMargin`). |
| `Papers/arxiv_2604_15578/Instability.lean` | Sections 1, 6, 9.4, 10 | Planar center setup $c_1 = (-1, 0), c_2 = (1, 0)$, single-point anchored instability (`exists_single_switch_instability_nearestCenter`), $m$-point anchored instability (`exists_many_switch_instability_nearestCenter`), positive arbitrarily-small-margin instability (`exists_small_margin_instability_nearestCenter`), exact stability-radius attainment (`stabilityRadius_singleSwitchConfig`), and simultaneous center reassignment preserving the partition (`exists_assign_switch_all_with_partition_eq`). |
| `Papers/arxiv_2604_15578/DiscreteTime.lean` | Sections 7, 9.7 | `stepPerturbation`, `instabilityTime`, cumulative perturbation bound (`norm_sub_le_sum_stepPerturbation`), persistence under cumulative control (`partition_eq_initial_of_sum_lt_stabilityRadius`), instability-time lower bound (`lt_instabilityTime_of_sum_lt_stabilityRadius`), and stepwise stability (`partition_eq_of_stepwise_lt_stabilityRadius`). |
| `Papers/arxiv_2604_15578/ProbabilisticStability.lean` | Sections 8, 9.6 | `perturbedConfig`, `switchedCount`, Bochner integrability, pointwise tail switching bound (`prob_nearestCenterAssign_ne_le`), expected switched count (`integral_switchedCount_le`), expected partition distance (`integral_partitionDist_perturbedConfig_le`), bounded-noise probability-one invariance (`prob_nearestCenterPartition_eq_one_of_ae_norm_le`), isotropic Gaussian switching & joint stability (`gaussian_indep_switching_and_joint_stability`), chi norm law (`hasLaw_norm_of_hasLaw_isotropicGaussian`), and exponential decay in $\gamma_i^2 / \sigma^2$ (`prob_nearestCenterAssign_ne_le_gaussian_exp`). |
| `Papers/arxiv_2604_15578.lean` | Umbrella | Re-exports all five modules. |
