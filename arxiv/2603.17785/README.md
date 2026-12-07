# A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Leonardo Del Grande, Christoph Brune, and Marcello Carioni**, *A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural Networks* (`arXiv:2603.17785`).

## Formalization Notes

### 1. Omitted Orthogonal Projection onto `L^{J^k}` in Theorem `cor:exactreconstruction`

- **Source location**: `main.tex` (`arXiv:2603.17785`), Theorem 3.10
  (`cor:exactreconstruction`, *Sparsity of minimizers*), lines 1117 and 1122.
- **Note**: Theorem `cor:exactreconstruction` summarizes the sparse Dirac representations
  implied by Lemmas `unique_c.p.` (lines 990–1004) and `unique_c.p.soft` (lines 1094–1106), together
  with Lemma `lemma:support`. In Lemmas `unique_c.p.` and `unique_c.p.soft`, an extremal point on a
  stratum $R_\pi^{J^k} \cap \mathbb{S}^{d-1}$ is expressed via the projected gated vector
  $\tilde z_0 = P_{L^{J^k}} z_0$ (resp. $\tilde z_{\lambda,\zeta} = P_{L^{J^k}} z_{\lambda,\zeta}$),
  where $P_{L^{J^k}}$ is the orthogonal projection onto
  $L^{J^k} = \bigcap_{i \notin J^k} H_i$. In Theorem `cor:exactreconstruction`, lines 1117 and 1122
  instead write the unprojected formulas
  $w_0^i = \mathrm{sign}(\eta_0(w_0)) \frac{z_0}{|z_0|}$ and
  $w_{\lambda,\zeta}^i = \mathrm{sign}(\eta_{\lambda,\zeta}(w_{\lambda,\zeta}^i)) \frac{z_{\lambda,\zeta}}{\|z_{\lambda,\zeta}\|}$
  directly in terms of $z_0 = \sum_{i \in J^k} p_0^i \pi_i x^i$ and
  $z_{\lambda,\zeta} = \sum_{i \in J^k} p_{\lambda,\zeta}^i \pi_i x^i$ without applying $P_{L^{J^k}}$
  (and with a minor subscript typo $w_0$ for $w_0^i$ inside $\eta_0(w_0)$ on line 1117). When an
  extremal atom lies on a boundary stratum ($J^k \subsetneq I$) and the data vectors $\{x^i\}$ are
  not mutually orthogonal, the unprojected sum $z_0$ need not lie in $L^{J^k}$, so no choice of
  $(J^k, \pi)$ produces the atom direction via $z_0 / \|z_0\|$.
- **Lean counterexample**: `Papers.arxiv_2603_17785.cor_exactreconstruction_unprojected_counterexample`
  in `Papers/arxiv_2603_17785/Uniqueness.lean` constructs a 2D ReLU network ($d = 2$, $n = 2$) with
  linearly independent inputs $x^0 = (1, 0)$ and $x^1 = (1, 1)$, unit boundary atoms
  $w^0 = (0, 1) \in H_0 \cap \mathbb{S}^1$ and
  $w^1 = (1/\sqrt{2}, -1/\sqrt{2}) \in H_1 \cap \mathbb{S}^1$, measure
  $\mu_0 = \delta_{w^0} - \delta_{w^1}$, noiseless data $y_0 = K\mu_0 = (-1/\sqrt{2}, 1)$, and
  dual vector $p_0 = (-\sqrt{2}, 1)$. The theorem proves under standard Lean axioms that:
  1. $\eta_0 = K_* p_0$ is a valid hard dual certificate satisfying the localization condition
     `(LC)` and linear independence of $\{K\delta_{w^0}, K\delta_{w^1}\}$;
  2. $\mu_0$ and $p_0$ are the unique solutions to the hard problems $\mathscr{P}_0(y_0)$ and
     $\mathscr{D}_0(y_0)$, and for every $\lambda > 0$ they are also the unique solutions to the
     regularized problems $\mathscr{P}_\lambda(y_0 + \lambda p_0)$ and
     $\mathscr{D}_\lambda(y_0 + \lambda p_0)$;
  3. for every $i \in \{0, 1\}$, $J \subseteq \{0, 1\}$, $\pi \in \{0, 1\}^2$, and $c \in \mathbb{R}$,
     $w^i \neq c \sum_{j \in J} p_0^j \pi_j x^j$, so $\mu_0$ admits no finite Dirac representation
     supported on unprojected normalized gated vectors.
- **Formalization**: `Papers.arxiv_2603_17785.hard_minimizer_sparse_repr` and
  `Papers.arxiv_2603_17785.soft_minimizer_sparse_repr` in
  `Papers/arxiv_2603_17785/ReLUDualRegions.lean` state and prove Theorem `cor:exactreconstruction`
  using the projected gated vector $\tilde z = P_{L^{J^k}} z$ (`projGatedVector`), matching Lemmas
  `unique_c.p.` and `unique_c.p.soft` and the proof given in `main.tex` (lines 1126–1128).

## Source & Attribution

- **Title**: *A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural Networks*
- **Author(s)**: Leonardo Del Grande, Christoph Brune, Marcello Carioni
- **Copyright**: Copyright © 2026 Leonardo Del Grande, Christoph Brune, Marcello Carioni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17785 (`arXiv:2603.17785v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Formalized scope**: All mathematical definitions, lemmas, propositions, theorems, corollaries, and quantitative remarks in **Sections 2, 3, and 4** of `arXiv:2603.17785` (Section 5 consists solely of numerical experiments).
- **Axiomatic foundation**: Proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conditional assumptions.
- **Canonical carriers**: Built directly on `MeasureTheory.RadonSignedMeasure` (`signedRieszMarkovEquiv`), `MeasureTheory.Measure.support`, `TauCeti.subdifferential`, `GameTheory.hilbertProjection`, `EuclideanSpace ℝ (Fin d)`, `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, `Real.relu`, `Real.sign`, `Submodule.starProjection`, `Matrix.hadamard`, `Matrix.permanent`, and `ContDiffAt.implicitFunction`.
- **Statement discrepancies**: One minor statement discrepancy in Theorem `cor:exactreconstruction` (omission of the orthogonal projection $P_{L^{J^k}}$ onto $L^{J^k}$ in the summary formula, as compared with Lemmas `unique_c.p.` and `unique_c.p.soft`) is documented with a compiling Lean counterexample and proved in repaired projected form; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2.1 (Measure space & subdifferentials) | `Papers/arxiv_2603_17785/MeasureSupport.lean` | `radonSupport`, `eq_sum_dirac_of_radonSupport_subset`, `norm_sum_dirac_of_injOn`, `exists_weakStarTendsto_subseq_of_norm_le`, `tvSubdiff`, `tvSubdiff_eq_tauCeti_subdifferential`, `radonSupport_subset_of_mem_tvSubdiff` |
| Section 2.1 (Primal TV problems & stability) | `Papers/arxiv_2603_17785/MeasureOptimization.lean` | `softObjective`, `IsSoftMinimizer`, `IsHardMinimizer`, `exists_isSoftMinimizer`, `exists_isHardMinimizer`, `hofmann_subseq_converges`, `hofmann_tendsto_of_unique` (`prop:hofmann`) |
| Section 2.1.1 (Duality & dual certificates) | `Papers/arxiv_2603_17785/DualCertificates.lean` | `dualFeasibleSet`, `IsDualSoftMaximizer`, `IsDualHardMaximizer`, `IsMinimalNormDualSolution` (`def:min_norm_dc`), `IsHardDualCertificate` (`oc_hard`), `IsSoftDualCertificate` (`oc_soft`), `isSoftMinimizer_and_dual_iff_oc`, `isHardMinimizer_and_dual_iff_oc`, `tendsto_dualSoftMaximizer_minimalNorm`, `radonSupport_subset_of_isHardDualCertificate`, `radonSupport_subset_of_isSoftDualCertificate` (`lemma:support`) |
| Sections 3.0–3.2 (ReLU operator, dual regions & sparsity) | `Papers/arxiv_2603_17785/ReLUDualRegions.lean` | `reluNetOp`, `reluNetPreAdjoint`, `isWeakStarToStrongContinuous_reluNetOp`, `isPreAdjoint_reluNetOp` (`lem:predual`), `tendsto_reluNetPreAdjoint_dualSoftMaximizer` (`prop:convdual`), `dualRegion` (`def:dualregion`), `stratumSubspace`, `dualStratum` (`def:hig_cod_reg`), `gatedVector`, `projGatedVector`, `reluNetPreAdjoint_eq_sum_on_dualRegion` (`lem:dualinregion`), `unique_critical_point_hard` (`unique_c.p.`), `unique_critical_point_soft` (`unique_c.p.soft`), `hard_minimizer_sparse_repr`, `soft_minimizer_sparse_repr` (`cor:exactreconstruction`) |
| Section 3.2 (Hyperplane arrangement atom bounds) | `Papers/arxiv_2603_17785/HyperplaneBounds.lean` | `coverCount`, `card_nonemptyDualRegions_le_coverCount`, `crudeBound`, `crudeBound_le_two_mul_pow` (`rem:betterbound`), `card_extremeSet_le_crudeBound_hard`, `card_extremeSet_le_crudeBound_soft` (`lem:crudebound`), `card_extremeSet_le_three_pow` (`eq:roughbound`) |
| Section 3.3 (Linear independence & uniqueness) | `Papers/arxiv_2603_17785/Uniqueness.lean` | `evalMatrix`, `evalMatrix_eq_hadamard` (`Hadamard`), `matrixTransversal`, `IsOneTransversal` (`Transversal`), `permanent_eq_abs_det_iff_same_sign` (`permanent`), `linearIndependent_reluNetOp_dirac` (`lem:lin_ind_meas`), `SatisfiesLC`, `uniqueness_hard_minimizer` (`thm:uniqueness_hard_sol`), `uniqueness_soft_minimizer` (`thm:uniqueness_soft`), `cor_exactreconstruction_unprojected_counterexample` |
| Section 4.1 (Sphere calculus & IFT engine) | `Papers/arxiv_2603_17785/SphereCalculus.lean` | `tangentSubspace`, `reluNetPreAdjointDeriv`, `stackedEvalMap`, `surjective_stackedEvalMap_iff_finrank_range` (`eq:fullrank`), `gnomonicChart`, `interiorImplicitMap`, `hasFDerivAt_interiorImplicitMap_snd`, `isInvertible_fderiv_interiorImplicitMap_inr`, `interior_ift_uniqueness_and_lipschitz` |
| Section 4.0 (Noisy sparse stability) | `Papers/arxiv_2603_17785/SparseStability.lean` | `noiseRegime`, `extendedSupport`, `local_support_of_noiseRegime` (`le:local_support`), `compatibleStrata` (`eq:higher_reg`), `SatisfiesND`, `satisfiesND_of_interior` (`rem:ND_not_needed`), `sparse_stability_unique_locations` (`unique_loc`) |
| Section 4.1 (Interior recovery & witnesses) | `Papers/arxiv_2603_17785/InteriorRecovery.lean` | `interior_recovery`, `interior_recovery_of_finrank` (`thm:int_rec`), `interior_recovery_nonvacuity_witness`, `boundary_sparse_stability_nonvacuity_witness` |
| Umbrella entrypoint | `Papers/arxiv_2603_17785.lean` | Public re-export of all nine modules |
