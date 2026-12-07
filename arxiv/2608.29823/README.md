# Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices (`arXiv:2608.29823v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices"* (`arXiv:2608.29823v1`), proving every compiled definition, lemma, theorem, corollary, and supporting mathematical remark in `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices*
- **Author(s)**: Thanh Nguyen-Cung, Binh T. Nguyen
- **Copyright**: Copyright © 2026 Thanh Nguyen-Cung, Binh T. Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29823 (`arXiv:2608.29823v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Overview**: Complete formalization of all compiled results from Sections 1–6 of `main.tex`, including the Section 1 non-normal $J$-selfadjoint example, all Section 2 definitions and elementary Kreiss/inertia properties, the Section 3 finite-rank selfadjoint Hankel coefficient estimate, the Section 4 time-index, pointwise, uniform, local-cyclic, time-inertia, and definite-endpoint estimates, the Section 5 nilpotent-shift sharpness constructions and non-sublinear-inertia corollary, and the Section 6 radial geometric decay and nonsingular Hermitian metric extensions.
- **Generalizations & Extended Arithmetic**:
  - Extended non-negative real values (`ℝ≥0∞`) represent $\mathcal{M}(A), \mathcal{K}(A), \mathcal{K}_\gamma(A) \in [0, \infty]$ cleanly without totalizing $+\infty$, paired with finite real-valued corollaries whenever $\mathcal{K}(A) < \infty$ or $\rho(A) < \gamma$.
  - Scaled geometric decay bounds (`geometric_decay_ennreal`, `geometric_decay`, `metric_geometric_decay_ennreal`, `metric_geometric_decay`) hold for every $\gamma$ with $\rho(A) < \gamma$ (automatically implying $0 < \gamma$), without needing the paper's additional $\gamma < 1$ assumption.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2608_29823` | Top-level umbrella exporting all six modules |
| `Papers.arxiv_2608_29823.Defs` | Core definitions (`Ell2`, Hankel predicates/counts, `IsFundamentalSymmetry`, `negInertia`, `posInertia`, `IsJSelfadjoint`, `maxPowerGrowth`, `discreteKreiss`, `scaledDiscreteKreiss`, `minpolyDeg`, `effectiveDim`, `localCyclicDim`) and the $2 \times 2$ non-normal example |
| `Papers.arxiv_2608_29823.Hankel` | Boundary Fourier formula (`hankel_fourier_coeff`) and symbol norm bound (`hankel_opNorm_le`) |
| `Papers.arxiv_2608_29823.HankelEffective` | Boundary trace identity (`hankel_trace_eq`), spectral inertia characterizations (`negEigenCount_eq_card_neg_eigenvalues`, `posEigenCount_eq_card_pos_eigenvalues`), finite-rank selfadjoint Hankel coefficient estimate (`hankel_effective_coeff_bound`), and rank-1 non-vacuity witness (`hankel_effective_nonvacuity_witness`) |
| `Papers.arxiv_2608_29823.Kreiss` | Elementary Kreiss bounds and unboundedness example, time-index estimate, orbit Hankel pullback, local cyclic bound, main pointwise and uniform inertia-sensitive bounds, time-inertia bound, one-sided and block-diagonal bounds, definite-endpoint identity, and non-vacuity witness (`kreiss_bounds_nonvacuity_witness`) |
| `Papers.arxiv_2608_29823.Sharpness` | Scaled nilpotent shift sharpness (`sharpness`) with zero padding, exclusion of sublinear inertia bounds (`no_sublinear_inertia`), and full-degree sharpness (`sharpness_full_degree`, `exists_seq_sublinear_inertia_full_degree`) |
| `Papers.arxiv_2608_29823.Consequences` | Finiteness of $\mathcal{K}_\gamma(A)$, geometric decay (`geometric_decay_ennreal`, `geometric_decay`), weighted CFC operators and norms, and nonsingular Hermitian metric bounds (`metric_uniform_bound`, `metric_geometric_decay_ennreal`, `metric_geometric_decay`) |

## Source Correspondence

| Source Label (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_29823.*`) |
| :--- | :--- |
| Section 1 (lines 118–123) | `exists_jSelfadjoint_not_starNormal` |
|  | `Ell2`, `stdBasis`, `IsHankelOperator`, `hankelSeq`, `summable_norm_sq_hankelSeq`, `summable_hankelSeq_mul_pow`, `isSelfAdjoint_iff_hankelSeq_real`, `hankelGenFun`, `hankelRank`, `negEigenCount`, `posEigenCount`, `negEigenCount_eq_card_neg_eigenvalues`, `posEigenCount_eq_card_pos_eigenvalues` |
|  | `IsFundamentalSymmetry`, `isFundamentalSymmetry_iff_hermitian_mul_inv`, `negInertia`, `posInertia`, `IsJSelfadjoint`, `isJSelfadjoint_neg`, `isJSelfadjoint_iff_exists_hermitian`, `negInertia_neg`, `finrank_le_negInertia_of_isFundamentalSymmetry`, `finrank_le_posInertia_of_isFundamentalSymmetry` |
|  & lines 203–207 | `maxPowerGrowth`, `discreteKreiss`, `discreteKreiss_ge_one`, `discreteKreiss_le_maxPowerGrowth`, `tendsto_sub_one_mul_resolvent_atTop`, `exists_spectrum_subset_closedBall_discreteKreiss_eq_top` |
|  & line 220 | `minpolyDeg`, `effectiveDim`, `scaledDiscreteKreiss`, `localCyclicDim_le_minpolyDeg`, `scaledDiscreteKreiss_ne_top_of_spectralRadius_lt` |
|  | `hankel_fourier_coeff` |
|  | `circleMaxNorm`, `hankel_opNorm_le` |
|  | `hankel_trace_eq` |
|  | `hankel_effective_coeff_bound`, `hankel_effective_nonvacuity_witness` |
|  | `time_index_bound`, `time_index_bound_of_lt_top` |
|  (`\eqref{eq:pointwise-main}`, `\eqref{eq:uniform-main}`) | `kreiss_pointwise_bound`, `kreiss_uniform_bound`, `kreiss_bounds_nonvacuity_witness` |
|  | `localCyclicDim`, `local_cyclic_pointwise_bound` |
|  | `time_inertia_pointwise_bound`, `time_inertia_uniform_bound` |
|  | `effectiveDim_le_card`, `effectiveDim_eq_min_posInertia`, `kreiss_one_sided_neg_bound`, `kreiss_one_sided_pos_bound`, `kreiss_block_diag_symm_bound`, `definite_endpoint_eq_one` |
|  | `sharpness`, `reversalSymmetry`, `sharpnessCoreMatrix`, `paddedMatrix`, `paddedSymmetry`, `tendsto_sharpnessCoreMatrix_ratio`, `tendsto_paddedMatrix_ratio` |
|  | `no_sublinear_inertia` |
|  | `sharpness_full_degree`, `exists_seq_sublinear_inertia_full_degree`, `distinctContractionDiag`, `fullDegreeMatrix`, `fullDegreeSymmetry`, `tendsto_fullDegreeMatrix_ratio` |
|  | `geometric_decay_ennreal`, `geometric_decay` |
|  | `weightedAbs`, `weightedSign`, `weightedSqrt`, `weightedVecNorm`, `weightedOpNorm`, `weightedOpNorm_eq_sSup_ratio`, `weightedMaxPowerGrowth`, `weightedDiscreteKreiss`, `weightedScaledDiscreteKreiss`, `weightedAbs_posDef`, `weightedSqrt_posDef`, `isFundamentalSymmetry_weightedSign`, `commute_weightedSqrt_weightedSign`, `weightedSqrt_mul_weightedSign_mul_weightedSqrt`, `negInertia_weightedSign`, `posInertia_weightedSign` |
|  | `metric_uniform_bound`, `metric_geometric_decay_ennreal`, `metric_geometric_decay` |

## Formalization Notes

None.
