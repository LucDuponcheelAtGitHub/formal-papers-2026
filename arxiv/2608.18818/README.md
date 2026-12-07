# Lonely Runners over Function Fields: Quantized Phase--Riesz Product

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Lonely Runners over Function Fields: Quantized Phase--Riesz product** by
Xiyu Hu (`arXiv:2608.18818v2`, compiled source
`Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`).

## Source & Attribution

- **Title**: *Lonely Runners over Function Fields: Quantized Phase--Riesz product*
- **Author(s)**: Xiyu Hu
- **Copyright**: Copyright © 2026 Xiyu Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18818 (`arXiv:2608.18818`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and proofs in the compiled paper are
formalized inside `namespace Papers.arxiv_2608_18818` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms. In
particular, the cited external inputs (Wolff's $q$-ary hypercontractive inequality and the
Chow--Rimanić small-degree theorem and greedy kernel ordering) are proved directly from `Mathlib`,
`TauCeti`, and `PaperLib` (`PaperLib.NumberTheory.FunctionField.LaurentInf`).

The original unrestricted projective-threshold conjecture (`UnrestrictedProjectiveThreshold`) is
defined as a `Prop` and refuted (`not_unrestrictedProjectiveThreshold`), while the corrected
large-field projective-threshold conjecture (`AsymptoticProjectiveThreshold`) is stated as a `Prop`
(with the $k = 1$ base case proved in `asymptoticProjectiveThreshold_one`) and the open exact-value
problem for $C_3(2)$ is recorded via its proved enclosure `9 ≤ minCoveringSize 3 2 ≤ 13`
(`minCoveringSize_three_two_bounds`).

## Module Map

| Module | Contents & Source Sections |
|:--- |:--- |
| `Papers/arxiv_2608_18818.lean` | Umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2608_18818/Covering.lean` | Sections 1.2, 2, 7.4: torus $\mathbb{T}_q$, `polyDist`, `loneliness`, `projectiveThreshold`, `coveringMinCard`, `minCoveringSize`, `circulantBlock`, `circulantKernel`, covering equivalence (`loneliness_ge_iff_biUnion_circulantKernel_ne_univ`), basic bounds (`minCoveringSize_bounds`), covering multiplicity, and exact Fourier support & quantization (`setOf_coveringMultFourierReal_ne_zero`, `zpow_neg_le_coveringMultFourierReal_of_pos`) |
| `Papers/arxiv_2608_18818/Counterexample.lean` | Sections 1.2, 1.3, 3, 8.3: `UnrestrictedProjectiveThreshold`, explicit 13-runner monic family `counterexampleFamily` over $\mathbb{F}_2$, covering certificate and multiplicity histogram (`card_coveringMultNat_counterexampleFamily_eq`), `loneliness_counterexampleFamily`, `minCoveringSize_three_two_bounds`, and `not_unrestrictedProjectiveThreshold` |
| `Papers/arxiv_2608_18818/Hypercontractivity/PhaseFourierBasis.lean` | Sections 4, 4.2: $q$-ary phase characters, Fourier inversion & Parseval, uniform $L^p$ norms, and Hamming-level orthogonal projections on $F^d$ |
| `Papers/arxiv_2608_18818/Hypercontractivity.lean` | Section 4.2: Wolff's $q$-ary hypercontractive inequality (`uniformLpNorm_le_of_mem_hammingLevelSubspace`) and the $[0, 1]$-valued level-$s$ Fourier inequality (`sum_norm_sq_phaseFourier_le`) |
| `Papers/arxiv_2608_18818/PhaseRiesz.lean` | Sections 1.3, 4.1–4.3: positive phase product (`positivePhaseProduct_nonneg_and_expect`), phase excess (`phaseFourier_phaseExcess_of_ne_zero`), all-level Fourier energy (`all_level_energy`), negative Riesz product, and rank--excess theorem (`exists_abs_const_rank_excess_lower_bound`) |
| `Papers/arxiv_2608_18818/Compression.lean` | Sections 5, 8.1: rational approximation (`exists_poly_polyDist_sub_ratDiv_le`), $T$-compatible modular compression (`exists_compressed_monic_family`), Chow--Rimanić small-degree theorem (`loneliness_ge_of_small_degree`), covering rank lower bound (`exists_card_threshold_rank_ge_of_covering`), and `AsymptoticProjectiveThreshold` |
| `Papers/arxiv_2608_18818/FixedDim.lean` | Sections 1.3, 5.3: fixed-$k$ power-saving covering bound $C_k(q) \ge q^k + c_k q^{2/3}$ (`exists_const_minCoveringSize_ge_pow_add_rpow`) |
| `Papers/arxiv_2608_18818/Variational.lean` | Sections 1.3, 6.1, 6.4: quantized envelope `vartheta`, `aTilde`, `bTilde`, `cTilde`, `c2Tilde`, integer-multiplicity support inequality (`mul_vartheta_div_le_card_filter_pos`), subspace union bounds (`subspace_union_ncard_ge`, `subspace_sunflower_union_ncard_ge`), and rigorous variational lower bound `c2Tilde_gt` ($\widetilde{c}_2 > 0.5278$) |
| `Papers/arxiv_2608_18818/SecondCase/Sunflowers.lean` | Section 6.2: codimension-four kernel sunflowers (`IsCodimFourSunflower`, `maxCodimFourSunflower`, `initialCoveringBound`, `three_le_of_covering_of_maxCodimFourSunflower_le`) |
| `Papers/arxiv_2608_18818/SecondCase/Ordering.lean` | Section 6.2: Chow--Rimanić greedy kernel ordering (`exists_chow_rimanic_ordering`) |
| `Papers/arxiv_2608_18818/SecondCase/LargeSunflowers.lean` | Section 6.3: large-sunflower covering bound $r \ge q + 1 \implies |\mathcal{F}| \ge q^2 + q$ (`card_ge_sq_add_of_q_add_one_le_sunflower`) |
| `Papers/arxiv_2608_18818/SecondCase/BlockSums.lean` | Section 6.3: finite-$q$ overlap and discrete Riemann block-sum covering bounds (`excess_ge_block_sum_of_two_le_sunflower_lt`) |
| `Papers/arxiv_2608_18818/SecondCase.lean` | Sections 1.3, 6.3: uniform neighborhood lower bound (`excess_ge_cTilde_sub_eps_of_ratio_near`), asymptotic covering loss (`asymptotic_excess_ge_cTilde`), and main $k = 2$ variational bound (`c2Tilde_gt_05278_and_liminf`) |
| `Papers/arxiv_2608_18818/Syzygies.lean` | Sections 1.3, 7: relation spaces (`relationSpace`), triple kernel intersections (`card_inf_circulantKernel`), two-syzygy classification (`two_syzygy_classification_natDegree`), and packet-free halfway theorem (`IsPacketFreeSequence`, `packet_free_halfway`, `primePow_packet_free_halfway`) |
