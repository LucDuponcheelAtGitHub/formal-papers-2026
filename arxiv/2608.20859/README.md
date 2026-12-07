# Counterexamples to Whole-Sequence Convergence of Variable-Smoothing Full-Splitting Methods (`arXiv:2608.20859`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Min Tao, *Counterexamples to Whole-Sequence Convergence of Variable-Smoothing Full-Splitting Methods*, `arXiv:2608.20859v3` (`FGCounter20260827f.tex`).

## Formalization Notes

**Source**: Min Tao, *Counterexamples to Whole-Sequence Convergence of Variable-Smoothing Full-Splitting Methods*, `arXiv:2608.20859v3` (`FGCounter20260827f.tex`).

None.

## Source & Attribution

- **Title**: *Counterexamples to Whole-Sequence Convergence of Variable-Smoothing Full-Splitting Methods*
- **Author(s)**: Min Tao
- **Copyright**: Copyright © 2026 Min Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20859 (`arXiv:2608.20859v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, assumptions, lemmas, propositions, theorems, and corollaries in Sections 2–5 and Appendices A–F of `FGCounter20260827f.tex` (including the $C^{1,1}$ Glaeser–Whitney almost-minimal extension theorem and its practical extension criterion) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`s.

Sections 1 (Introduction), 6 (Conclusion), and Statements and Declarations contain expository commentary and bibliography without mathematical theorems to formalize. All declarations for this paper reside inside `namespace Papers.arxiv_2608_20859`, while the reusable Hilbert-space Glaeser–Whitney $C^{1,1}$ extension theory resides in `PaperLib.Analysis.Convex.GlaeserWhitney` (`namespace Convex`).

## Module & Result Correspondence

### Reusable Library Foundation

- [`PaperLib/Analysis/Convex/GlaeserWhitney.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Convex/GlaeserWhitney.lean) (`namespace Convex`):
  - **Theorem 3.1**: `glaeserWhitney_extension_almostMinimal`, `glaeserWhitneyConvexExtensionWith_spec`, `glaeserWhitneyExtensionWith_spec`, `glaeserWhitneyGamma1_univ_eq_gradLipConst`, `cWConstant`, `cWConstant_lt_32`.
  - **Corollary 3.2**: `practical_whitney_extension`, `practical_whitney_extension_pos`, `practical_whitney_extension_euclidean`.
  - Supporting witness and sharpness results: `glaeserWhitney_positive_witness`, `glaeserWhitney_sharpness_no_c11_extension`.

### Paper Modules (`namespace Papers.arxiv_2608_20859`)

- [`Papers/arxiv_2608_20859.lean`](Papers/arxiv_2608_20859/): top-level umbrella importing all seven paper modules.
- [`MoreauEstimates.lean`](Papers/arxiv_2608_20859/MoreauEstimates.lean) (Section 2 & Appendix A):
  - **Assumption 2.1**: `StandingAssumption`.
  - **Remark 2.2** (domain redundancy): `StandingAssumption.S_inter_dom_g_eq_self`.
  - **Definition 2.3**: `IsLimitingLiftedStationary` and normal-cone equivalences.
  - **Smoothed potential** (Equation (2.2)): `smoothedPotential`, `smoothedPotentialReal`, dual Moreau identity, and quadratic descent on $\mathcal{S}$.
  - **Lemma 2.4** (and Appendix A): `uniform_moreau_estimates`, `StandingAssumption.uniform_moreau_estimates`.
- [`Algorithm.lean`](Papers/arxiv_2608_20859/Algorithm.lean) (Sections 2 & 5):
  - **Remark 2.2** (globally Lipschitz $g$): `subdifferential_coe_subset_closedBall_of_lipschitz`, `nonempty_and_infDist_subdifferential_of_convexOn_lipschitz`.
  - **Algorithm 2.5 (S-FSPS)**: `IsSFSPSSchedule`, `sfspsDelta`, `not_summable_one_div_sfspsDelta`, `IsSFSPSOrbit`.
  - **Reduced composite scheme** (Section 5): `IsReducedSFSPSOrbit`, `IsCompositeLiftedStationary`, `IsCompositeStationary`, `IsSFSPSOrbit.toReduced_of_const_one`, `IsReducedSFSPSOrbit.unique`, `isLimitingLiftedStationary_const_one_iff`.
- [`Subsequential.lean`](Papers/arxiv_2608_20859/Subsequential.lean) (Section 2 & Appendix B):
  - **Theorem 2.6** (parts (i)–(vii), and Appendix B): `sfsps_potential_descent`, `sfsps_tripleSeq_isBounded`, `sfspsClusterSet_nonempty`, `sfsps_theta_eventually_nonneg`, `sfsps_theta_converges`, `sfsps_liminf_delta_step_eq_zero`, `sfsps_clusterPt_objective_eq`, `sfsps_subseq_clusterPt_limitingLiftedStationary`, and combined `sfsps_subsequential_convergence` without requiring $A(\mathcal{S}) \subseteq \mathrm{int}(\mathrm{dom}\,g)$.
- [`SpiralEstimates.lean`](Papers/arxiv_2608_20859/SpiralEstimates.lean) (Section 4.1 & Appendices C–F):
  - Spiral and jet construction: `gammaSeq`, `deltaSeq`, `alphaSeq`, `dSeq`, `rSeq`, `betaSeq`, `phiSeq`, `spiralPt`, `jetGrad`, `jetVal`, `HasValidK0`, `exists_K0_valid`.
  - **Lemma C.1**: `chord_lower_bound`.
  - **Lemma D.1**: `elementary_spiral_estimates`.
  - **Propositions E.1–E.2**: `local_half_turn`, `local_quadratic`.
  - **Lemma F.1**: `different_turn_separation`.
  - Divergence, cluster set, and global Whitney compatibility: `not_summable_norm_spiralPt_succ_sub`, `tendsto_sum_norm_spiralPt_succ_sub_atTop`, `clusterPts_spiralPt_eq_unitCircle`, `jet_whitney_bounds`.
- [`BasicCounterexample.lean`](Papers/arxiv_2608_20859/BasicCounterexample.lean) (Section 4.1):
  - **Theorem 4.1**: `exists_basic_counterexample_instance`, `main_counterexample` (rank-one $A$, $z^k \neq 0$, cluster set $\{1\} \times \mathbb{S}^1$ of limiting lifted stationary points, $\sum \|x^{k+1}-x^k\| = +\infty$).
  - **Remark 4.2** (square-summable smoothing): `gammaSeq_sq_summable`.
- [`FullDimCounterexample.lean`](Papers/arxiv_2608_20859/FullDimCounterexample.lean) (Sections 3 & 4.2):
  - **Corollary 3.2** (subtype-map form): `practical_whitney_criterion`.
  - **Theorem 4.3**: `fullDim_sfspsOrbit_induction`, `exists_full_dimensional_counterexample_instance`, `full_dimensional_counterexample` (nonempty interior $\mathcal{S} = [1,2] \times \overline{\mathbb{B}}$, full row rank $A$, nonconstant $f \circ K$, $g \circ A$, and $g \circ A + h$).
- [`CompositeOptimization.lean`](Papers/arxiv_2608_20859/CompositeOptimization.lean) (Section 5):
  - **Theorem 5.1**: `reduced_potential_descent`, `reduced_summable_delta_step_sq`, `reduced_liminf_delta_step_eq_zero`, `reduced_subseq_clusterPt_stationary`, `reduced_sfsps_subsequential_convergence`.
  - **Corollary 5.2**: `composite_counterexample_consequences`, `composite_whole_sequence_counterexample`.

## Verification

```bash
lake build PaperLib.Analysis.Convex.GlaeserWhitney
lake exe runLinter --no-build PaperLib.Analysis.Convex.GlaeserWhitney
lake exe module-system Papers.arxiv_2608_20859 PaperLib.Analysis.Convex.GlaeserWhitney
lake exe axioms --module Papers.arxiv_2608_20859
lake exe axioms --module PaperLib.Analysis.Convex.GlaeserWhitney
```
