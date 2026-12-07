# Quantitative Decomposition and Approximation for Quasi-Local Operators (`arXiv:2609.23004`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiawen Zhang and Jingming Zhu, *Quantitative decomposition and approximation for quasi-local operators* ([arXiv:2609.23004](https://arxiv.org/abs/2609.23004)), covering all compiled definitions, lemmas, propositions, theorems, and corollaries under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Quantitative decomposition and approximation for quasi-local operators*
- **Author(s)**: Jiawen Zhang, Jingming Zhu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.23004 (`arXiv:2609.23004v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2609_23004.lean`](Papers/arxiv_2609_23004/): Umbrella module re-exporting all submodules.
- [`Basic.lean`](Papers/arxiv_2609_23004/Basic.lean): Metric geometry (`ballGrowth`, `HasBoundedGeometry`, `SetSeparatedGt`, `rNeighbourhood`, `rBoundary`, `relBoundary`, `relInv`, `IsPartialTranslationWithin`, `IsPartialTranslation`) and Hilbert space $\ell^2(X; \mathcal{H}_0)$ (`Ell2 := lp (fun _ : X ↦ H₀) 2`, `deltaTensor`, `coordEval`, `matrixEntry`, `indicatorProj`, `vecRestrict`).
- [`Operators.lean`](Papers/arxiv_2609_23004/Operators.lean): Orthogonal projections (`subspaceProj`, `rankOneProj`), rank/local-rank/compactness (`HasRankLE`, `HasRank`, `HasLocalRankAtMostOne`, `IsLocallyCompact`), propagation and quasi-locality (`HasPropagationLE`, `HasFinitePropagation`, `IsQuasiLocalAt`, `IsQuasiLocal`), Lemma 2.5 (`isQuasiLocalAt_comp`, `isQuasiLocalAt_comp_of_norm_le`, `isQuasiLocalAt_comp_contraction`), and the Roe and quasi-local algebras (`roeAlgebra`, `quasiLocalAlgebra`, `roeAlgebra_subset_quasiLocalAlgebra`).
- [`BlockDiag.lean`](Papers/arxiv_2609_23004/BlockDiag.lean): Coarse disjoint unions (`IsCoarseDisjointUnion`), uniformly bounded geometry (`HasUniformlyBoundedGeometry`), block inclusions/restrictions (`blockInclude`, `blockRestrict`), SOT-sum block-diagonal operators (`blockDiagOp`), and block-rank predicates (`HasBlockRankAtMost`, `HasBlockRank`).
- [`Splitting.lean`](Papers/arxiv_2609_23004/Splitting.lean): Matrix compression $\mathfrak{m}(A) = W^* \chi_A W$ (`basisIsometry`, `compressOp`, `compressSqrt`), Equation (2.1), Lemma 2.1, Proposition 2.2, Lemma 2.3, and Theorem 2.4 (`exists_quantitative_decomposition_subspace`, `exists_quantitative_decomposition_subspace_le`).
- [`NewtonPoly.lean`](Papers/arxiv_2609_23004/NewtonPoly.lean): Spectral gap isolation (`exists_spectral_gap_interval`), Newton divided differences (`newtonDivDiff`, `newtonInterpPoly`, `exists_step_poly_coeffs`), localized Gram operator (`localizedGram`), and finite-rank spectral projections via Newton interpolation (`exists_spectral_poly_projection`).
- [`Decomposition.lean`](Papers/arxiv_2609_23004/Decomposition.lean): Rank-one basis decomposition along $(\ker T)^\perp$ (`eq_sum_comp_rankOneProj_of_orthonormalBasis_ker_orthogonal`), Theorem 2.6 (`exists_quantitative_decomposition_general`, `exists_quantitative_decomposition_general_le`), and Theorem B (`exists_quantitative_decomposition_blockDiag`).
- [`Expansion.lean`](Papers/arxiv_2609_23004/Expansion.lean): Coordinate probability weight (`muPt`, `muSet`), quantitative boundary expansion (Lemmas 4.1–4.3), symmetric partial translation covers (`SymmetricPartialTranslationCover`, `exists_symmetricPartialTranslationCover`, Equation (4.1)), and Zorn's-lemma expansion domains (Lemma 4.4, `exists_expansion_domain`).
- [`MarkovKernel.lean`](Papers/arxiv_2609_23004/MarkovKernel.lean): Reversible finite-support Markov kernels (`ReversibleMarkovKernel`), edge weights, Cheeger constant (`HasCheegerLowerBound`, `cheegerConst`), and symmetrized Markov operator (`symMarkovOp`, `stationaryVec`, `stationaryProj`).
- [`Cheeger.lean`](Papers/arxiv_2609_23004/Cheeger.lean): Discrete Lawler–Sokal Cheeger inequality (`dirichlet_ge_cheeger_sq`, `spectral_gap_cheeger`), lazy Markov operator (`lazyMarkovOp`), contraction on $(\mathbb{C} v_\nu)^\perp$ (`norm_lazyMarkovOp_comp_sub_stationaryProj_le`, `norm_lazyMarkovOp_pow_sub_stationaryProj_le`), and power propagation bounds (`hasPropagationLE_lazyMarkovOp_pow`).
- [`MarkovApprox.lean`](Papers/arxiv_2609_23004/MarkovApprox.lean): Parameter functions (`approxStepL`, `rankOneL`, `approxStepK`, `rankOneH`), normalized Markov kernel $\Pi_Y$ (`activeIdx`, `sigmaY`, `PiY`, `nuY`, `markovKernelY`), Lemmas 4.5–4.6, Equations (4.3)–(4.6), full-support reduction, and Theorem 3.1 (`exists_finiteProp_approx_rankOne_complex_thm`, `exists_finiteProp_approx_rankOneProj_complex`).
- [`RankOneRigidity.lean`](Papers/arxiv_2609_23004/RankOneRigidity.lean): Uniformisation (`uniformiseVec`, `uniformiseEmbed`), Corollary 3.2 (`exists_finiteProp_approx_rankOneProj`), Theorem 3.3 (`exists_finiteProp_approx_rankOne`, `exists_L_h_rankOne_approx`), Theorem C (`exists_finiteProp_approx_blockRankOne`, `exists_finiteProp_approx_blockRankOne_atMost`), Theorem A (`mem_roeAlgebra_iff_mem_quasiLocalAlgebra_of_hasBlockRankAtMost`), Lemma 2.5 boundary counterexample (`lemma25_zero_operators_counterexample`), and non-vacuity witnesses (`nonvacuity_boundedGeometry_rankOneProj`, `nonvacuity_coarseDisjointUnion_blockRankOne`).

## Paper-to-Lean Correspondence

| Source Reference | Source Location | Lean Declaration (`Papers.arxiv_2609_23004.*`) |
| --- | --- | --- |
| Bounded geometry, $N_X(R)$, $T_{x,y}$, $\chi_A$ | `Quantitative_decomposition.tex:158–165` | `ballGrowth`, `HasBoundedGeometry`, `matrixEntry`, `indicatorProj` |
| Finite propagation, local compactness, quasi-local | `Quantitative_decomposition.tex:163–166` | `HasPropagationLE`, `HasFinitePropagation`, `IsLocallyCompact`, `IsQuasiLocalAt`, `IsQuasiLocal` |
| Roe & quasi-local algebras $C^*(X;\mathcal{H}_0)$, $C^*_q(X;\mathcal{H}_0)$ | `Quantitative_decomposition.tex:167` | `roeAlgebra`, `quasiLocalAlgebra`, `roeAlgebra_subset_quasiLocalAlgebra` |
| Coarse disjoint union, uniformly bounded geometry, block-rank | `Quantitative_decomposition.tex:172–176` | `IsCoarseDisjointUnion`, `HasUniformlyBoundedGeometry`, `blockDiagOp`, `HasBlockRankAtMost`, `HasBlockRank` |
| **Theorem A** (`thm:Thm A in LZZ26`) | `Quantitative_decomposition.tex:180–182, 588–604` | `mem_roeAlgebra_iff_mem_quasiLocalAlgebra_of_hasBlockRankAtMost` |
| **Theorem B** (`thm:quantitative decomposition intro`) | `Quantitative_decomposition.tex:189–191, 474–480` | `exists_quantitative_decomposition_blockDiag` |
| **Theorem C** (`thm:quantitative version of rank one intro`) | `Quantitative_decomposition.tex:199–201, 571–583` | `exists_finiteProp_approx_blockRankOne`, `exists_finiteProp_approx_blockRankOne_atMost` |
| Neighbourhoods, boundaries, inverse relation, partial translation | `Quantitative_decomposition.tex:210–212` | `rNeighbourhood`, `rBoundary`, `relBoundary`, `relInv`, `IsPartialTranslationWithin`, `IsPartialTranslation` |
| Equation (2.1) (`EQ:u and m`) | `Quantitative_decomposition.tex:232–234` | `norm_indicatorProj_basisIsometry_sq`, `norm_indicatorProj_basisIsometry_eq_norm_compressSqrt` |
| **Lemma 2.1** (`lem:norm of APB`) | `Quantitative_decomposition.tex:238–243` | `norm_indicatorProj_comp_subspaceProj_comp_indicatorProj` |
| **Proposition 2.2** (`prop:splitting`) | `Quantitative_decomposition.tex:248–278` | `subspace_orthogonal_splitting` |
| **Lemma 2.3** (`lem:large portion of norm`) | `Quantitative_decomposition.tex:281–297` | `isQuasiLocalAt_rankOneProj_of_indicatorProj`, `isQuasiLocalAt_rankOneProj_of_indicatorProj_of_pos` |
| **Theorem 2.4** (`thm:quantitative decomposition`) | `Quantitative_decomposition.tex:301–366` | `exists_quantitative_decomposition_subspace`, `exists_quantitative_decomposition_subspace_le` |
| **Lemma 2.5** (`lem:composition of quasi-lcoal`) | `Quantitative_decomposition.tex:372–383` | `isQuasiLocalAt_comp`, `isQuasiLocalAt_comp_of_norm_le`, `isQuasiLocalAt_comp_contraction`, `lemma25_zero_operators_counterexample` |
| **Theorem 2.6** (`thm:quantitative decomposition general case`) | `Quantitative_decomposition.tex:385–469` | `exists_quantitative_decomposition_general`, `exists_quantitative_decomposition_general_le`, `exists_spectral_poly_projection` |
| **Theorem 3.1** (`thm:quantitative version of rank one complex case`) | `Quantitative_decomposition.tex:491–497, 859–879` | `exists_finiteProp_approx_rankOne_complex_thm`, `exists_finiteProp_approx_rankOneProj_complex` |
| **Corollary 3.2** (`cor:quantitative version of rank one`) | `Quantitative_decomposition.tex:502–530` | `exists_finiteProp_approx_rankOneProj`, `exists_finiteProp_approx_rankOneProj_vec` |
| **Theorem 3.3** (`thm:quantitative version of rank one general case`) | `Quantitative_decomposition.tex:535–566` | `exists_finiteProp_approx_rankOne`, `exists_finiteProp_approx_rankOne_le`, `exists_L_h_rankOne_approx` |
| **Lemma 4.1** (`lem:app MAE 1`) | `Quantitative_decomposition.tex:628–638` | `muSet_rBoundary_gt_half` |
| **Lemma 4.2** (`lem:app MAE 2`) | `Quantitative_decomposition.tex:642–650` | `muSet_rBoundary_gt_div_28` |
| **Lemma 4.3** (`lem:app MAE 3 domain`) | `Quantitative_decomposition.tex:654–672` | `muSet_relBoundary_gt_half` |
| Equation (4.1) (`EQ:app decomposition`) | `Quantitative_decomposition.tex:675–681` | `SymmetricPartialTranslationCover`, `exists_symmetricPartialTranslationCover` |
| **Lemma 4.4** (`lem:app domain of expansion`) | `Quantitative_decomposition.tex:683–729` | `exists_expansion_domain` |
| **Lemma 4.5** (`lem:app sigma geq 1`) | `Quantitative_decomposition.tex:739–749` | `sigmaY_bounds` |
| Equation (4.3) (`EQ:app reversible`) | `Quantitative_decomposition.tex:760–762` | `PiY_reversible` |
| **Lemma 4.6** (`lem:app lower bound for kappa`) | `Quantitative_decomposition.tex:774–798` | `hasCheegerLowerBound_markovKernelY`, `cheegerConst_markovKernelY_ge` |
| Equations (4.4)–(4.6) (`EQ:spectral gap control`–`EQ: app for proj`) | `Quantitative_decomposition.tex:807–833` | `ReversibleMarkovKernel.norm_lazyMarkovOp_pow_sub_stationaryProj_le`, `weightedEmbed_comp_stationaryProj_comp_adjoint`, `norm_markovApprox_sub_rankOneProj_indicator_le` |
| Non-vacuity witnesses | — | `nonvacuity_boundedGeometry_rankOneProj`, `nonvacuity_coarseDisjointUnion_blockRankOne` |

## Formalization Notes

- **Lemma 2.5** (`lem:composition of quasi-lcoal`, `Quantitative_decomposition.tex:372–383`, `arXiv:2609.23004`): The paper defines $(\varepsilon, R)$-quasi-locality (`Quantitative_decomposition.tex:165`) using the strict inequality $\|\chi_A T \chi_B\| < \varepsilon$ with $\varepsilon, R > 0$, and states in Lemma 2.5 that if $T$ is $(\varepsilon_1, R_1)$-quasi-local and $S$ is $(\varepsilon_2, R_2)$-quasi-local ($\varepsilon_i, R_i > 0$), then $TS$ is $(\|T\|\varepsilon_2 + \|S\|\varepsilon_1, R_1 + R_2)$-quasi-local. When both $T = 0$ and $S = 0$, the bound $\|T\|\varepsilon_2 + \|S\|\varepsilon_1$ evaluates to $0$, so strict inequality $\|\chi_A (TS) \chi_B\| = 0 < 0$ fails (`Papers.arxiv_2609_23004.lemma25_zero_operators_counterexample`), even though $TS = 0$ is $(\varepsilon, R_1 + R_2)$-quasi-local for every $\varepsilon > 0$. The sharp condition $T \ne 0 \lor S \ne 0$ (or norm upper bounds $C_1, C_2$ with $C_1 > 0 \lor C_2 > 0$, as used in the contraction specialization where $C_1 = C_2 = 1$) is formalized in `Papers.arxiv_2609_23004.isQuasiLocalAt_comp`, `Papers.arxiv_2609_23004.isQuasiLocalAt_comp_of_norm_le`, and `Papers.arxiv_2609_23004.isQuasiLocalAt_comp_contraction`. Every application of Lemma 2.5 in the paper satisfies $C_1 > 0$ (either unit-norm projections/unitaries or contractions bounded by $1$), so all downstream theorems hold without change.
