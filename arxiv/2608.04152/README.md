# Zero-error expectation equals amortized query complexity (`arXiv:2608.04152`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Daiki Suruga, *Zero-error expectation equals amortized query complexity* (`arXiv:2608.04152`).

## Source & Attribution

- **Title**: *Zero-error expectation equals amortized query complexity*
- **Author(s)**: Daiki Suruga
- **Copyright**: Copyright © 2026 Daiki Suruga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04152 (`arXiv:2608.04152v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Upstream Bridges

The formalization builds directly on the canonical decision-tree and query-complexity carriers in `Cslib` and `CslibFrontier`:
- `Cslib.DecisionTree ι β` and `Cslib.RandomizedDecisionTree ι β` (`Convexity.StdSimplex ℝ (DecisionTree ι β)`),
- `Cslib.DecisionTree.complexity`, `Cslib.QueryComplexity.randomizedComplexity`, and `Cslib.QueryComplexity.zeroErrorComplexity` (bridged 1-to-1 for total functions via `detRelComplexity_eq_complexity`, `randWorstComplexity_eq_randomizedComplexity`, and `expRandComplexity_zero_eq_zeroErrorComplexity`),
- `Cslib.Probability.exists_isMinimaxValue` (for zero-error expected Yao minimax) and `Sion.exists_isSaddlePointOn` in `Mathlib.Topology.Sion` (for one-sided OR-composition minimax).

## Module Structure

- `Papers/arxiv_2608_04152.lean` — root export module.
- `Papers/arxiv_2608_04152/TreeSimplex.lean` — finitely supported real simplex combinators (`simplexBind`, `simplexMix`, `simplexProd`, `iidSimplex`, `uniformFinset`), block-product domains (`powDomain`, `powRel`, `prodDist`), and deterministic decision-tree operations (`prune`, `truncate`, `seqProd`, `blockCost`, `embedCoord`, `embedCoordAbort`).
- `Papers/arxiv_2608_04152/Defs.lean` — distributional, randomized, abort-based, expected, and worst-case query complexity measures, exact bridges to `Cslib`, compactness facts (`Fact_conti_expe`), and the abort reduction (`Lem_abort`).
- `Papers/arxiv_2608_04152/Continuity.lean` — continuity of expected distributional query complexity with aborts at positive and zero error (`Lem_conti_CD`, `Lem_conti_0_CD`).
- `Papers/arxiv_2608_04152/LowerBounds.lean` — coordinate-embedding lower bounds (`Prop_Lower-bound`), zero-error expected Yao minimax theorem (`Lem_Yao_exp`), and randomized expected lower bound (`Prop_Lower-bound_R`).
- `Papers/arxiv_2608_04152/UpperBounds.lean` — finite-sum Chebyshev inequality, parallel-repetition and truncation upper bounds (`Lem_algo_CD`, `Lem_algo_CR`), and Theorem 1 (`Thm_asymptotics`).
- `Papers/arxiv_2608_04152/ORMinimax.lean` — one-sided OR-composition definitions (`def:zero-input-query-complexity`), Sion minimax identity (`lem:one-sided-minimax`), and exact coordinate-embedding lower bound (`prop:or-embedding-lower-bound`).
- `Papers/arxiv_2608_04152/ORComposition.lean` — random subsampling expected-cost upper bound (`prop:or-expected-upper-bound`), left continuity (`lem:or-continuity`), worst-case upper bound (`prop:or-worst-case-upper-bound`), and Theorem 2 (`thm:or-composition`).
- `Papers/arxiv_2608_04152/Separations.lean` — distributional separation (`Fact_f_dist`, Corollary), general-codomain quadratic bound `R_ε(f) ≤ D(f) ≤ R̄_0(f)²` (`Fact_rand_sep`, `Cor_rand_square`), small-error derandomization (Appendix `Fact2`), majority-ones relation separation (`Fact_f_rand`, `Cor_sep_relation`), and non-degenerate witnesses (`witness_thm_asymptotics`, `witness_thm_or_composition`).

## Statement Correspondence

| Paper Reference | Source Location | Lean Declaration (`Papers.arxiv_2608_04152.*`) |
|---|---|---|
| Theorem 1 (`Thm1`, `Thm_asymptotics`) | `Introduction.tex:93`, `Asymptotics.tex:4` | `thm_asymptotics`, `expDistComplexity_asymptotics`, `tendsto_expRandComplexity_pow_div`, `distWorstComplexity_asymptotics`, `randWorstComplexity_asymptotics` |
| Fact (`Fact_f_dist`, Appendix `Fact1`) | `Introduction.tex:180`, `Appendices.tex:3` | `fact_f_dist` |
| Corollary (distributional separation) | `Introduction.tex:190` | `cor_dist_separation` |
| Fact (`Fact_rand_sep`) | `Introduction.tex:200` | `fact_rand_sep`, `fact_rand_sep_cslib` |
| Corollary (`Cor_rand_square`) | `Introduction.tex:209` | `cor_rand_square` |
| Fact (`Fact_f_rand`, `Fact_appendix_cont`) | `Introduction.tex:219`, `Appendices.tex:19` | `fact_f_rand` |
| Corollary (`Cor_sep_relation`) | `Introduction.tex:228` | `cor_sep_relation` |
| Fact (`Fact_conti_expe`) | `Preliminaries_revised.tex:193` | `exists_max_distExpectedCost`, `exists_max_costStdDev` |
| Lemma (`Lem_abort`) | `Preliminaries_revised.tex:197` | `expDistComplexity_sub_le_expDistAbortComplexity` |
| Lemma (`Lem_conti_CD`) | `Proof_continuity_fixed.tex:5` | `tendsto_expDistAbortComplexity_pos` |
| Lemma (`Lem_conti_0_CD`) | `Proof_continuity_fixed.tex:35` | `expDistAbortComplexity_le_add_sqrt`, `tendsto_expDistAbortComplexity_zero` |
| Proposition (`Prop_Lower-bound`) | `Proof_direct-sum.tex:5` | `expDistComplexity_sub_le_liminf` |
| Lemma (`Lem_Yao_exp`) | `Proof_direct-sum.tex:109` | `expRandComplexity_zero_eq_iSup_expDistComplexity` |
| Proposition (`Prop_Lower-bound_R`) | `Proof_direct-sum.tex:158` | `one_sub_mul_expRandComplexity_le_liminf` |
| Lemma (`Lem_algo_CD`) | `Proof_upper-bounds.tex:4` | `exists_dist_upper_worst`, `distWorstComplexity_pow_le`, `exists_dist_upper_expected`, `expDistComplexity_pow_le` |
| Lemma (`Lem_algo_CR`) | `Proof_upper-bounds.tex:42` | `exists_rand_upper_worst`, `randWorstComplexity_pow_le`, `exists_rand_upper_expected`, `expRandComplexity_pow_le` |
| Definition (`def:zero-input-query-complexity`) | `OR_composition.tex:31` | `zeroInputComplexity`, `zeroInputComplexity_eq_sInf_dist` |
| Theorem 2 (`thm:or-composition`) | `OR_composition.tex:65` | `thm_or_composition`, `tendsto_expOneSidedComplexity_orComp_div`, `tendsto_worstOneSidedComplexity_orComp_div` |
| Lemma (`lem:one-sided-minimax`) | `OR_composition.tex:96` | `exists_oneSided_saddlePoint`, `zeroInputComplexity_eq_sup_inf` |
| Proposition (`prop:or-embedding-lower-bound`) | `OR_composition.tex:145` | `mul_zeroInputComplexity_le_expOneSided`, `mul_zeroInputComplexity_le_worstOneSided` |
| Proposition (`prop:or-expected-upper-bound`) | `OR_composition.tex:235` | `limsup_expOneSidedComplexity_orComp_div_le` |
| Lemma (`lem:or-continuity`) | `OR_composition.tex:336` | `tendsto_zeroInputComplexity_nhdsLT` |
| Proposition (`prop:or-worst-case-upper-bound`) | `OR_composition.tex:371` | `limsup_worstOneSidedComplexity_orComp_div_le` |
| Appendix `Fact2` (`ε < 1 / |X|`) | `Appendices.tex:32` | `randWorstComplexity_eq_detRelComplexity_of_lt_inv_card` |
