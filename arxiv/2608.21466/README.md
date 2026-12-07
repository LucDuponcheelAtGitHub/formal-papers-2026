# Spectral partitioning for $k$-block averaging kernels of finite Markov chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`Papers.arxiv_2608_21466`) of the theoretical results in Sections 2–6 of
*Spectral partitioning for $k$-block averaging kernels of finite Markov chains* (`arXiv:2608.21466v1`).

## Source & Attribution

- **Title**: *Spectral partitioning for $k$-block averaging kernels of finite Markov chains*
- **Author(s)**: Michael C. H. Choi, Youjia Wang
- **Copyright**: Copyright © 2026 Michael C. H. Choi, Youjia Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21466 (`arXiv:2608.21466v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All formalizable definitions, identities, lemmas, propositions, theorems, and corollaries in Sections 2–6 (`sec:preliminaries` through `sec:multi-horizon`) are formalized inside `namespace Papers.arxiv_2608_21466`, using canonical Markov-chain, Gibbs-kernel, f-divergence, projection-angle, and geometric-measure carriers.
- **Omitted empirical material**: Section 7 (`sec:numerical-experiments`) presents numerical experiments and plots on a 40-state weighted graph, a 256-state Curie–Weiss Ising chain, and a 4,096-state Bayesian variable-selection benchmark, containing no mathematical theorems, propositions, lemmas, or corollaries, and is outside the scope of this formalization.
- **Concrete witnesses**: [`Witnesses.lean`](Papers/arxiv_2608_21466/Witnesses.lean) constructs an explicit primitive reversible lazy 4-cycle Markov chain witnessing signed-vs-squared spectrum reversal, non-commutation $G_{\mathcal O} P^2 \ne (G_{\mathcal O} P)^2$, cut-ranking reversal between $F$ and $H$, and joint non-vacuous instantiation of all main theorems.

## Section-to-Module Mapping

| Paper section / label | Key mathematical content | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (`sec:preliminaries`) | Weighted $\ell^2(\pi)$, Gibbs kernels $G_{\mathcal O}$, $Q_{\mathcal O}$, normalized cuts, $F(\mathcal O)$, eigenvalues on $\ell^2_0(\pi)$ | [`Basic.lean`](Papers/arxiv_2608_21466/Basic.lean) | `centeredSubspace`, `gibbsKernelOfPart`, `centeredGibbs`, `ncut`, `frobeniusObj`, `frobeniusObj_eq_trace`, `frobeniusObj_eq_ncut`, `signedEigVal`, `sqEigVal`, `IsEigenbasisFor` |
| Section 2.4 (`subsec:spectralrelax`, `eq:Ky-Fan`, `eq:relaxation-lower-bound`) | Rank-one trace expansion, Ky Fan variational principle, spectral lower bound $L_{k-1} \le F(\mathcal O)$ | [`SpectralRelaxation.lean`](Papers/arxiv_2608_21466/SpectralRelaxation.lean) | `sumBottomEigVals_eq_sInf`, `relaxedLowerBound`, `relaxedLowerBound_le_frobeniusObj`, `relaxedLowerBound_le_sInf_frobeniusObj` |
| Sections 2.3 & 6.1 (`eq:F-chi-square-information`, `eq:F-lag-chi-square-information`) | Pearson $\chi^2$-divergence and mutual-information representations $F(P^t, \mathcal O) = I_{\chi^2}(Z; X_t)$ | [`ChiSquareInfo.lean`](Papers/arxiv_2608_21466/ChiSquareInfo.lean) | `frobeniusObjAt`, `frobeniusObjAt_eq_sum_chiSqDiv`, `frobeniusObjAt_eq_fMutualInfo`, `frobeniusObj_eq_zero_iff_indepFun`, `ncut_sq_eq_sub_fMutualInfo` |
| Section 3 (`sec:two-block`, `lem:threshold-property`, `alg:two-block-sweep`, `thm:two-block-guarantee`, `cor:two-valued`) | Two-block rank-one identity, weighted two-means rounding, threshold minimizer, two-block sweep chain/gap/relative bounds, two-valued exactness, Cheeger contrast | [`TwoBlockSweep.lean`](Papers/arxiv_2608_21466/TwoBlockSweep.lean) | `gibbsKernelOfPart_twoBlockPart`, `twoBlockRoundingErr_eq_weighted_two_means`, `exists_threshold_minimizer_twoBlockRoundingErr`, `twoBlockSweep_chain`, `twoBlockSweep_gap`, `twoBlockSweep_relative`, `twoBlockSweep_of_card_image_eq_two`, `cheegerConductance_eq_max_mul_one_sub_twoBlockObj` |
| Section 4 (`sec:k-block`, `prop:kmeans-identity`, `alg:multiway-sweep`, `thm:k-sandwich`, `cor:k-algorithm`) | Spectral rounding error $\delta(\mathcal O)$ four-way identity (weighted $k$-means, Frobenius distance, $\sin\Theta$, principal angles), spectral sandwich, multiway sweep guarantees | [`MultiwaySweep.lean`](Papers/arxiv_2608_21466/MultiwaySweep.lean) | `kmeans_identity_four_way`, `mass_balance`, `kSandwich`, `multiwaySweepSelect`, `kAlgorithm_data_bound`, `kAlgorithm_rho_bound`, `kAlgorithm_exact_minimizer_bound`, `kAlgorithm_a_posteriori`, `kAlgorithm_exact_subspace` |
| Section 5 (`sec:additive-mixture`, `prop:additive-mixture-identity`, `alg:additive-mixture-sweep`, `thm:H-sandwich`, `cor:H-algorithm`) | Additive mixture $A_{\mathcal O} = (P + G_{\mathcal O})/2$, cut/trace identities, $P$-spectral rounding, sandwich and algorithmic bounds, PSD equivalence | [`AdditiveMixture.lean`](Papers/arxiv_2608_21466/AdditiveMixture.lean) | `additiveMixture`, `additiveMixtureObj_eq_reduction`, `trace_centeredGibbs_mul_eq_ncut`, `hSandwich`, `hAlgorithm_data_bound`, `hAlgorithm_rho_bound`, `additiveSubspace_eq_spectralSubspace_of_nonneg_of_lt` |
| Section 6 (`sec:multi-horizon`, `prop:multi-horizon-identities`, `alg:multi-horizon-sweep`, `thm:multi-horizon-sandwich`, `cor:multi-horizon-algorithm`, Section 6.5) | Lagged, finite-horizon $F_w^T$, and discounted $F_\gamma^\infty$ objectives, trace/cut identities, lagged monotonicity, spectral filters, mode persistence/amplification, sandwich & algorithmic guarantees, geometric random horizon | [`MultiHorizon.lean`](Papers/arxiv_2608_21466/MultiHorizon.lean) | `finiteHorizonObj_eq_trace`, `discountedHorizonObj_eq_trace_inv`, `frobeniusObjAt_antitone`, `strictMonoOn_finiteFilterEigenval`, `strictMonoOn_discountedFilterEigenval`, `singleMode_discounted_cost`, `finiteHorizon_sandwich`, `discountedHorizon_sandwich`, `discountedHorizonObj_eq_expectation_geometricMeasure` |
| Concrete witnesses (Sections 5.4 & 6.1) | Lazy 4-cycle spectrum reversal, non-commutation, $F$ vs $H$ ranking reversal, joint main-theorem instantiation | [`Witnesses.lean`](Papers/arxiv_2608_21466/Witnesses.lean) | `lazyCycle4`, `isPrimitive_lazyCycle4`, `signedEigVal_vs_sqEigVal_reversal`, `gibbs_mul_sq_ne_sq_mul_lazyCycle4`, `frobeniusObj_vs_additiveMixtureObj_reversal`, `witness_main_theorems_on_lazyCycle4` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_21466'
```
