# On the Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hamdi Joudeh and Vincent Y. F. Tan, *"On the Tightness of Omura's Strong
Converse Exponent and Critical Rates Above Capacity"* (`arXiv:2610.05791v1`), formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2610_05791`.

## Source & Attribution

- **Title**: *On the Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity*
- **Author(s)**: Hamdi Joudeh, Vincent Y. F. Tan
- **Copyright**: Copyright © 2026 Hamdi Joudeh, Vincent Y. F. Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05791 (`arXiv:2610.05791v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and example
analyses from Sections I–IV of `arXiv:2610.05791v1` are formalized and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Figures 1 and 2
(`Fig_strong_converse_exponents_tikz.tex` and `Fig_BSC_quarter_tikz.tex`) are schematic/graphical
TikZ plots illustrating Theorem 1 and the unique-mode modulo-additive (binary symmetric channel)
special case formalized in `MainResult.lean` and `ModuloAdditive.lean`.

## Module Map

- `Papers/arxiv_2610_05791/Defs.lean`:
  Core definitions and basic API for discrete memoryless channels
  (`InformationTheory.DiscreteChannel X Y`), natural-base capacity `channelCapacityNat`, optimal
  $n$-block average error probability `optimalBlockError`, operational strong converse exponent
  `strongConverseExponent` (Eq. (1)), conditional absolute continuity `IsCondAbsCont`
  and conditional Kullback–Leibler divergence `condKLDivReal` / `condKLDiv`, Omura's strong
  converse exponent `omuraExponent` / `omuraExponentReal` (Section I), Dueck and Körner's
  strong converse exponent `dueckKornerExponent` (Section I; Eq. (5)), Gallager's function
  `gallagerE0` (Sections I and II-A) and Arimoto's exponent `arimotoExponent` (Section I),
  column maxima `colMax` and `sumColMax`, order-$\infty$ Rényi capacity `renyiCapacityInf`
  (Eq. (9)), the endpoint line `endpointLine`, the optimal output distribution
  `optimalOutputPMF` ($Q^\star$), maximum-likelihood output sets `mlOutputs` ($\mathcal{Y}_x$,
  Section II-B), ML maps `IsMLMap`, the endpoint-line minimizer set `mlMinimizerSet`
  ($\mathcal{M}$), the critical and threshold rates `lowerCriticalRate` ($R_\star$) and
  `upperThresholdRate` ($R^\star$) (Eq. (15)), the equal-mass ML condition
  `IsEqualMassMLMap` / `HasEqualMassMLMap` (Eq. (17)), `moduloAdditiveChannel`,
  and `binaryErasureChannel`.
- `Papers/arxiv_2610_05791/Criterion.lean`:
  Section I basic properties of $K_{\mathrm{DK}}(R)$ and $K_{\mathrm{O}}(R)$ (finiteness,
  nonnegativity, monotonicity, $1$-Lipschitz property, and $K_{\mathrm{DK}}(R) \le K_{\mathrm{O}}(R)$);
  Section II Lemma 1 (`dueckKornerExponent_eq_iInf_omuraExponent`, Eq. (3)) and Proposition 1
  (`dueckKornerExponent_eq_omuraExponent_iff`, Eq. (4), and
  `forall_dueckKornerExponent_eq_omuraExponent_iff_lipschitz`); Section II-B ML-map minimizer pair
  construction (`mlMapInputPMF`, `mlMapChannel`, `mlMapPair_mem_mlMinimizerSet`,
  `mlMinimizerSet_nonempty`), Eq. (11) (`condKLDivReal_sub_channelMutualInfoNat`),
  Lemma 2 (`neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat`,
  `condKLDivReal_sub_channelMutualInfoNat_eq_neg_renyiCapacityInf_iff`, `endpoint_bound`,
  `endpoint_bound_eq_iff_mem_mlMinimizerSet`, Eq. (10)), Eq. (14)
  (`channelMutualInfoNat_eq_condKLDivReal_add_renyiCapacityInf_of_mem_mlMinimizerSet`), and the
  endpoint-line lower bounds `endpointLine_le_dueckKornerExponent` and
  `coe_endpointLine_le_omuraExponent`.
- `Papers/arxiv_2610_05791/EndpointInterval.lean`:
  Section II-A pointwise dual identity (`max_zero_eq_sSup_Icc`, `dueckKornerObjReal_eq_sSup_dual`)
  and $\rho = -1$ inner minimization (`sInf_gallagerE0_neg_one`,
  `sInf_condKLDivReal_sub_channelMutualInfoNat`, `endpointLine_le_arimotoExponent`,
  Eqs. (7) and (9)); joint-table representation (`jointTable`,
  `jointTableMutualInfo`, `jointTableCondKLDiv`), convexity of $D(V \Vert W \mid P) - I(P, V)$ in
  $P \times V$ (`jointTableCondKLDiv_sub_jointTableMutualInfo_convex_comb_le`), compactness of
  feasible joint tables and attainment of the minima in $K_{\mathrm{DK}}(R)$ and
  $K_{\mathrm{O}}(R)$ (`exists_dueckKornerObjReal_eq_dueckKornerExponent`,
  `exists_mem_omuraFeasibleSet_condKLDivReal_eq_omuraExponent`), Csiszár's segment
  intermediate-value and convexity lemma (`exists_convex_comb_pair_of_isCondAbsCont`,
  proof of Theorem 1(c)), and Section II-B Lemma 3 (
  `convex_mlJointTableSet`, `isCompact_mlJointTableSet`,
  `exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_lowerCriticalRate`,
  `exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_upperThresholdRate`,
  `interval_rate_bounds`, `image_channelMutualInfoNat_mlMinimizerSet`,
  `mem_Icc_lowerCriticalRate_upperThresholdRate_iff`,
  `exists_mem_mlMinimizerSet_channelMutualInfoNat_le_iff`).
- `Papers/arxiv_2610_05791/DualDomain.lean`:
  Section I positivity threshold (`exists_channelMutualInfoNat_eq_channelCapacityNat`,
  `dueckKornerExponent_pos_iff`, `omuraExponent_pos_iff`), and Section II-A
  joint convexity of $D(V \Vert W \mid P) + \rho I(P, V)$ in $P \times V$ for
  every $\rho \in [-1, 0]$ (`convexOn_jointTableCondKLDiv_add_mul_jointTableMutualInfo`), Sion
  minimax swap (`dueckKornerExponent_eq_sSup_sInf_dual`, Eq. (6)), general-$\rho$
  inner minimization (`sInf_condKLDivReal_add_mul_channelMutualInfoNat`, Eq. (7)),
  Arimoto duality $K_{\mathrm{DK}}(R) = K_{\mathrm{A}}(R)$ (`dueckKornerExponent_eq_arimotoExponent`,
  `exists_mem_Icc_arimoto_eq_dueckKornerExponent`, Eq. (8)), and convexity
  of $K_{\mathrm{DK}}$ on $\mathbb{R}$ and $[0, \infty)$ (`convexOn_dueckKornerExponent`,
  `convexOn_Ici_dueckKornerExponent`, Sections II-A and III-A).
- `Papers/arxiv_2610_05791/ModuloAdditive.lean`:
  Section IV-A analysis of modulo-additive channels
  $W(y \mid x) = N(y - x)$ on finite abelian groups (`renyiCapacityInf_moduloAdditiveChannel`,
  `optimalOutputPMF_moduloAdditiveChannel`, `mem_mlMinimizerSet_moduloAdditiveChannel_iff`,
  `isEqualMassMLMap_sub_mode`, `hasEqualMassMLMap_moduloAdditiveChannel`,
  `lowerCriticalRate_moduloAdditiveChannel`, `upperThresholdRate_moduloAdditiveChannel`,
  `upperThresholdRate_sub_lowerCriticalRate_moduloAdditiveChannel`,
  `lowerCriticalRate_lt_upperThresholdRate_moduloAdditiveChannel_iff`,
  `lowerCriticalRate_eq_upperThresholdRate_of_noiseModeCount_eq_one`).
- `Papers/arxiv_2610_05791/BinaryErasure.lean`:
  Section IV-B analysis of the binary erasure channel
  (`renyiCapacityInf_binaryErasureChannel`, `not_hasEqualMassMLMap_binaryErasureChannel`,
  `mem_mlMinimizerSet_binaryErasureChannel_iff`, `channelMutualInfoNat_becMLPair_bounds`,
  `lowerCriticalRate_binaryErasureChannel`, `upperThresholdRate_binaryErasureChannel`,
  `lowerCriticalRate_lt_upperThresholdRate_binaryErasureChannel`,
  `upperThresholdRate_binaryErasureChannel_lt_log_two`,
  `omuraExponent_binaryErasureChannel_log_two`,
  `omuraExponentReal_binaryErasureChannel_log_two`,
  `omura_dueckKorner_gap_binaryErasureChannel_log_two`,
  `omura_dueckKorner_gap_binaryErasureChannel_log_two_pos`).
- `Papers/arxiv_2610_05791/MainResult.lean`:
  Section III Theorem 1 (`dueckKornerExponent_eq_endpointLine_iff`,
  `omuraExponent_eq_endpointLine_iff`, `omuraExponent_eq_dueckKornerExponent_iff`,
  `dueckKornerExponent_eq_endpointLine_and_lt_omuraExponent_of_gt`), inf-convolution attainment
  and minimizer characterizations (`exists_mem_Icc_omuraExponent_add_sub_eq_dueckKornerExponent`,
  `omuraExponent_add_sub_eq_endpointLine_of_mem_Icc`,
  `omuraExponent_upperThresholdRate_add_sub_lt_omuraExponent_of_gt`), Section III-A critical and
  cutoff rate properties (`arimotoExponent_eq_neg_one_iff`,
  `dueckKornerExponent_sub_eq_of_lowerCriticalRate_le`,
  `slope_dueckKornerExponent_lt_one_of_lt_lowerCriticalRate`,
  `differentiableWithinAt_Ioi_dueckKornerExponent`,
  `derivWithin_Ioi_dueckKornerExponent_lt_one_iff`,
  `derivWithin_Ioi_dueckKornerExponent_eq_one_iff`, `endpointLine_eq_zero_iff`), Section III-B
  Corollary 1 (Eq. (17),
  `upperThresholdRate_eq_log_card_iff_hasEqualMassMLMap`,
  `forall_Icc_omuraExponent_eq_dueckKornerExponent_iff_hasEqualMassMLMap`) and Remark 1
  (`upperThresholdRate_lt_log_card_of_entropy_optimalOutputPMF_lt`,
  `upperThresholdRate_lt_log_card_of_card_lt`, `upperThresholdRate_lt_log_two_of_colMax_ne`), and
  Section IV-A/B consequences of Theorem 1 and Corollary 1
  (`omuraExponent_moduloAdditiveChannel_eq_dueckKornerExponent`,
  `dueckKornerExponent_moduloAdditiveChannel_of_lowerCriticalRate_le`,
  `omuraExponent_moduloAdditiveChannel_of_mem_Icc`,
  `dueckKornerExponent_moduloAdditiveChannel_log_card`,
  `omuraExponent_moduloAdditiveChannel_log_card`,
  `omuraExponent_binaryErasureChannel_eq_dueckKornerExponent_iff`,
  `dueckKornerExponent_binaryErasureChannel_of_lowerCriticalRate_le`,
  `omuraExponent_binaryErasureChannel_of_mem_Icc`,
  `dueckKornerExponent_binaryErasureChannel_log_two`,
  `omuraExponentReal_sub_dueckKornerExponent_binaryErasureChannel_log_two`).
- `Papers/arxiv_2610_05791.lean`:
  Top-level umbrella module re-exporting all seven submodules.
