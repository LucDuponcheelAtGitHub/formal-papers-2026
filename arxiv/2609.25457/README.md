# Density of Large Holes Among Power-Free Lattice Points (`arXiv:2609.25457v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (no formalization notes found).

Source paper: Francesco Cellarosi, *Density of large holes among power-free lattice points*, `arXiv:2609.25457v2` (`power_free_lattice_holes_v56.tex`).

## Source & Attribution

- **Title**: *Density of large holes among power-free lattice points*
- **Author(s)**: Francesco Cellarosi
- **Copyright**: Copyright © 2026 Francesco Cellarosi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25457 (`arXiv:2609.25457v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, and appendices compiled in `power_free_lattice_holes_v56.tex` (`arXiv:2609.25457v2`), including the three main theorems (`thm:main`, `thm:one-dimensional`, `thm:dimension`), all four corollaries (`cor:fixed-norms`, `cor:sharp-interval-count`, `cor:dimension-iid`, `cor:dimension-box-example`), Appendix A (sign classification and monotonicity of $\Upsilon_{d,r,q}$ and $\Lambda_{d,r,q}$), Appendix B (identities, asymptotic incompatibilities, and explicit arithmetic counterexamples to Jiang's preprint), and Appendix C / Figure 1 (the kernel-verified 300-point arithmetic patch and 58-point connected component certificate).

## Reusable Library Modules

Two general, paper-independent library modules were added under `PaperLib/`:

- `PaperLib.Analysis.SpecialFunctions.SincLog`: Euler's cotangent and $-\log(\mathrm{sinc}(x))$ series, together with positivity, strict antitonicity, and strict convexity of $s \mapsto s\log(\pi / (s\sin(\pi / s)))$ on $(1, \infty)$, used in the sign classification of $\Upsilon_{d,r,q}$ and $\Lambda_{d,r,q}$.
- `PaperLib.Probability.GeneratingFunction.Darroch`: Darroch's theorem on the mode of a Poisson–binomial distribution and its generating-function consequences used in the sharp allocation expansion.

## Module Map (`Papers/arxiv_2609_25457/`)

All paper declarations live inside `namespace Papers.arxiv_2609_25457` and are exported via `Papers/arxiv_2609_25457.lean`.

| Module | Sections / Labels | Key Declarations |
|:--- |:--- |:--- |
| `Basic.lean` | Sec. 1.1 (`def:rfree`, `eq:density-convention`) | `nonRFreeSet`, `rFreeSet`, `HasLatDensity`, `latDensity` |
| `LatticeWindow.lean` | Sec. 1.1 (`def:representatives`, `eq:window`) | `lqNorm`, `windowFinset`, `windowCount`, `latticeGraph`, `inducedLatticeGraph` |
| `Cores.lean` | Sec. 1.1 (`def:representatives`, `def:deep`, `rk:core(H)=HcapC`, `eq:density-hierarchy`) | `coreSet`, `deepSet`, `repSet`, `deepRepSet`, `coreSet_eq_inter_deepSet` |
| `Constants.lean` | Sec. 1.1 & App. B (`def:K^0`–`eq:volumes`, `eq:a-constant`–`eq:Lambda-constant`, `eq:at-least-gap-density`–`eq:jiang-run-density-definition`) | `zetaReal`, `unitBallVol`, `Phi`, `Psi`, `aConst`, `UpsilonConst`, `LambdaConst`, `upsilonHat`, `lambdaHat`, `gapAtLeastDensity`, `gapExactDensity`, `runDensity` |
| `PrimeEstimates.lean` | Sec. 2 (`lem:primes`) & Sec. 3 (`eq:elementary-power-tail`) | `exists_primeCounting_le_const_mul_div_log`, `exists_mertensSecondSum_le_log_log_add`, `theta_le_two_mul`, `exists_abs_primeCounting_sub_logIntegral_le`, `tsum_prime_gt_rpow_inv_le` |
| `CoveringModel.lean` | Sec. 2 (`def:model`, `prop:patterns` Euler-product side) | `ModelSpace`, `modelProb`, `randomNonRFree`, `patternEvent`, `patternAvoid_prob_eq_tprod` |
| `PatternDensity.lean` | Sec. 2 (`prop:patterns`) | `crtPrimeSetEquiv`, `hasLatDensity_patternSet_and_eq_modelProb`, `hasLatDensity_rFreeSet`, `hasLatDensity_nonRFreeSet` |
| `RepresentativeDensity.lean` | Sec. 2 (`prop:representative-density`) | `hasLatDensity_repSet`, `hasLatDensity_deepRepSet`, `hasLatDensity_deepSet`, `repDensity_eq_modelProb`, `deepRepDensity_eq_modelProb`, `deepDensity_eq_modelProb` |
| `Capacity.lean` | Sec. 1.1 (`eq:volumes`) & Sec. 3.1 (`lem:capacity`) | `lattice_sandwich`, `exists_abs_windowCount_sub_le`, `exists_abs_cosetWindow_card_sub_le` |
| `Survivors.lean` | Sec. 3.2 (`eq:Kdef`, `eq:sharp-truncated-count`, `lem:stability`) | `uncoveredFinset`, `uncoveredCount`, `minUncoveredCount`, `abs_Phi_add_sub_Phi_le`, `exists_abs_Psi_add_sub_Psi_le` |
| `SurvivorsSharp.lean` | Sec. 3.2 (`prop:survivors-sharp`) | `exists_survivors_sharp` |
| `SurvivorsInterval.lean` | Sec. 3.2 (`cor:sharp-interval-count`) | `exists_sharp_interval_count`, `exists_sharp_interval_count_Ico` |
| `Allocation.lean` | Sec. 4.1 (`eq:allocation-Z`, `prop:allocation`, `rk:prop_allocation_is_uniform_in_d`) | `totalAllocWeight`, `exists_neg_log_totalAllocWeight_ge`, `exists_neg_log_firstKPrimesAbove_le` |
| `AllocationKernel.lean` | Sec. 4.2 (`eq:allocation-prime-kernel`–`eq:allocation-kernel-moments`) | `KernelSpec`, tilted kernel moments and Darroch comparison |
| `AllocationPrimeSums.lean` | Sec. 4.2 (`eq:allocation-F-all`) | `exists_prime_sum_allocKernelH_asymp`, `exists_prime_sum_allocKernelG_asymp` |
| `AllocationSharpSaddle.lean` | Sec. 4.2 (saddle-point local limit step) | `allocSaddle`, `existsUnique_allocMean_eq`, `neg_log_totalAllocWeight_saddle_bounds` |
| `AllocationSharp.lean` | Sec. 4.2 (`prop:allocation-sharp`, `eq:allocation-sharp-expansion`) | `exists_neg_log_totalAllocWeight_sharp_expansion`, `exists_neg_log_totalAllocWeight_psi` |
| `PatternCovering.lean` | Sec. 4.3 (`prop:pattern-lower`) | `patternUncoveredFinset`, `exists_pattern_lower`, `exists_pattern_prob_ge_exp` |
| `CentreUpperBase.lean` | Sec. 5.1 (`rem:centre-upper-variable-dimension`, `eq:centre-upper-K`) | `deepDensity_le_totalAllocWeight`, `exists_neg_log_deepDensity_ge` |
| `Shell.lean` | Sec. 5.2 (`lem:shell`, `lem:shell-cost`) | `shellFinset`, `exists_shell`, `exists_shell_cost_bound` |
| `DensityBounds.lean` | Sec. 5.1 & 5.3 (`prop:centre-upper`, `prop:representative-lower`) | `exists_centre_upper`, `exists_representative_lower` |
| `MainTheorem.lean` | Sec. 1.2 & 5.4 (`thm:main`, `cor:fixed-norms`, `rem:three-statistics`) | `hasLatDensity_three_statistics`, `exists_main_cell`, `exists_main_radius`, `exists_main_radius_div`, `exists_cor_fixed_norms`, `exists_log_deepDensity_div_repDensity_bound` |
| `OneDimensional.lean` | Sec. 1.2 & 6 (`prop:endpoints`, `thm:one-dimensional`, `eq:exact-gap-intro`) | `exists_exact_gap_upper`, `repDensity_one_dim_eq_gapAtLeastDensity`, `exists_one_dimensional_psi`, `exists_one_dimensional_theorem`, `exists_one_dimensional_theorem_div` |
| `GrowingDimensionAux.lean` | Sec. 7.1 (uniform analytic estimates) | `c8Const_pos`, `windowCount_bounds`, `abs_uncoveredCount_sub_euler_le`, `intermediate_primes_cover_bound` |
| `GrowingDimension.lean` | Sec. 7.1 (`thm:dimension`, `eq:uniform-asymptotic`) | `exists_dimension_uniform_asymptotic`, `exists_dimension_uniform_asymptotic_nat`, `dimension_uniform_asymptotic_along_seq` |
| `GrowingDimensionCorollaries.lean` | Sec. 7.2 (`cor:dimension-iid`, `cor:dimension-box-example`) | `iidNonRFreeProb`, `deepDensityIID`, `cor_dimension_iid_uniform`, `cor_dimension_iid_seq`, `cor_dimension_box_expansion`, `cor_dimension_box_iid` |
| `ConstantSigns.lean` | Sec. 1.2 (`eq:visible-diamond-constant-values`–`eq:visible-box-constant-values`) & App. A (`prop:Upsilon-signs`, `prop:Lambda-signs`, `eq:gap-constants-positive`) | `strictAntiOn_UpsilonConst`, `strictAntiOn_LambdaConst`, `existsUnique_UpsilonConst_eq_zero`, `existsUnique_LambdaConst_eq_zero`, `gap_constants_pos` |
| `JiangComments.lean` | App. B (`app:jiang`, Subsections A, B, C) | `gapExactDensity_eq_second_diff_runDensity`, `not_both_runAsymptotic_and_adjacentRatio`, `jiang_product_bound_counterexample`, `not_jiang_product_bound`, `counterexample_crt_least_pos`, `exists_coveringSystem_large_modulus_small_rep` |
| `FigurePatch.lean` | Fig. 1 (`fig:markings`) & App. C (`app:checks`) | `patchAB_crt`, `patch_nonRFree_eq`, `patch_rFree_gcd_counts`, `patchComponentH_ncard`, `coreSet_patchComponentH`, `repSet_ssubset_deepRepSet_sqrt_two`, `deepRepSet_ssubset_deepSet_sqrt_two` |
