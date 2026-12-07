# Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine Splitting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hoang Ta**, *Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine Splitting*, `arXiv:2609.33704v1` (2026).

## Formalization Notes

- **Paper**: Hoang Ta, *Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine Splitting*, `arXiv:2609.33704v1` (2026).

None.

## Source & Attribution

- **Title**: *Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine Splitting*
- **Author(s)**: Hoang Ta
- **Copyright**: Copyright © 2026 Hoang Ta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33704 (`arXiv:2609.33704v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, facts, lemmas, propositions, corollaries, and theorems of `arXiv:2609.33704v1` (Sections 2–4 and Appendices A–B) are formalized inside `namespace Papers.arxiv_2609_33704` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

Graphs and Erdős--Rényi random graph laws are stated on the shared canonical carriers `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Finite`) and `SimpleGraph.binomialRandom` (`TauCeti.Combinatorics.SimpleGraph.Measurable` and `PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration`), finite-field affine hash designs use `ZMod p` (`Mathlib.Algebra.Field.ZMod`), and probabilistic moments and asymptotics use `MeasureTheory.Measure`, `ProbabilityTheory.variance`, `ProbabilityTheory.covariance`, `Filter.Tendsto`, and `Asymptotics.IsBigO` / `Asymptotics.IsLittleO`. Both the non-adaptive query model (Algorithms 1–2, via the `G`-independent query batch `queryBatch` / `generalQueryBatch` and outcome-driven decoders `decoderOutputFromOutcomes` / `generalDecoderOutputFromOutcomes`) and the unit-cost word-RAM decoding model (`decoderOpsFromOutcomes` / `generalDecoderOpsFromOutcomes`) are formalized explicitly.

## Module Map

- `Papers/arxiv_2609_33704.lean` — Root umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2609_33704/Hierarchy.lean` — Section 2.1–2.3: edge-detecting queries (`edgeQuery`, `edgeQueryFinset`), power-of-two block hierarchy (`baseBlockExp`, `numBlocks`, `numLevels`, `hierarchy_range`), vertex padding (`paddedExp`, `paddedSize`), level graphs and defective-pair invariants (`IsDefectiveBlock`, `IsDefectivePair`, `IsDefectiveSym2`, `levelGraph`, `internalEdgeCount`, `defectivePairCount`, `maxCrossingDegree`), Fact 1 (`defectivePairCount_le`), Definition 2 (`IsTypicalGraph`), and the cumulative defective-pair bound (`sum_defectivePairCount_le_of_isTypicalGraph`).
- `Papers/arxiv_2609_33704/TypicalGraph.lean` — Section 2.3 and Appendix A: tolerance schedule `typicalEps` and Lemma 1 (`prob_not_isTypicalGraph_le`, `tendsto_prob_not_isTypicalGraph_zero`, `tendsto_prob_isTypicalGraph_one`) via multiplicative Chernoff, Penrose binomial tail, Markov cutoff, and Bernstein concentration inequalities.
- `Papers/arxiv_2609_33704/AffineDesign.lean` — Section 3.1: Bertrand prime selection `designPrime` (`C1Const = 2000`), uniform prime-field affine families `AffineFamily` and `affineFamilyMeasure`, unique collision grid points `collisionPoint` / `collisionPointSym2`, Proposition 1 (`one_point_iIndepFun`, `one_point_hasLaw`), Proposition 2 (`two_point_hasLaw`), Proposition 3 (`collision_composition_endpoints`, `collision_composition_iIndepFun`, `collision_composition_bernoulli`, `collision_composition_map_eq`), and Proposition 4 (`collision_first_coord_hasLaw`, `collision_first_coord_indep_disjoint`, `collision_first_coord_indep_shared`, `prob_collision_first_coord_eq_le`).
- `Papers/arxiv_2609_33704/Decoder.lean` — Section 3.2 and Section 4.3 deterministic guarantees: multi-stage product trace `DesignTrace` and `designTraceMeasure`, query budget `queryCount` (`queryCount_le`, `card_queryIndex`), non-adaptive query batch `queryBatch`, deterministic binary splitting refinement `candidateSet` and `decoderOutput`, outcome-driven `decoderOutputFromOutcomes` and `decoderOpsFromOutcomes` (`decoderOutput_eq_fromOutcomes`, `decoderOps_eq_fromOutcomes`), deterministic edge preservation (`edgeFinset_subset_decoderOutput`), candidate workload `stageCandidateCount` and `totalWorkload`, and word-RAM operation count `decoderOps` (`decoderOps_le`).
- `Papers/arxiv_2609_33704/OneStage.lean` — Section 4.1 (part 1) and Appendix B.1: single-stage retention event and indicator (`stageQueryOutcome`, `retentionEvent`, `retentionInd`, `retentionProb`, `condCollisionPosProb`), Lemma 2 (`retentionProb_le_one_div_24`), Definition 3 (`separationEvent`), and Proposition 5 (`prob_compl_separationEvent_le`).
- `Papers/arxiv_2609_33704/StageCovariance.lean` — Section 4.1 (part 2) and Appendix B.2: Proposition 6 (`prob_retention_inter_separation_le`), Lemma 3 (`covariance_retentionInd_le`), and Corollary 1 (`stage_nondefective_mean_le`, `stage_nondefective_variance_le`).
- `Papers/arxiv_2609_33704/GlobalWorkload.lean` — Section 4.2: stagewise conditional expectation and successive averaging (`stageCondExp`, `expectation_stageCondExp_eq`), one-step candidate recursion (`stageCandidateCount_succ_le`, `stageCandidateCount_succ_le_centered`), Lemma 4 (`sum_expectation_stageCandidateCount_le`), Lemma 5 (`sum_expectation_stageCandidateCount_sq_le`), Lemma 6 (`expectation_stageError_mul_eq_zero`, `sum_stageError_mean_and_sq`), and Theorem 2 (`prob_totalWorkload_gt_le`, `tendsto_sup_prob_totalWorkload_gt_zero`).
- `Papers/arxiv_2609_33704/FalsePositives.lean` — Section 4.3 (part 1) and Section 2.1 general-`n` padding: Lemma 7 (`prob_nonEdge_mem_decoderOutput_le`, `prob_decoderOutput_sdiff_nonempty_le`, `prob_decoderOutput_ne_edgeFinset_le`) and general-`n` padding, non-adaptive query batch `generalQueryBatch` (`card_generalQueryIndex`), outcome-driven decoder factorizations (`generalDecoderOutput_eq_fromOutcomes`, `generalDecoderOps_eq_fromOutcomes`), and Erdős--Rényi pullback coupling (`paddedKbar`, `generalQueryCount_le`, `edgeQueryFinset_generalAffineGridVertices_eq`, `generalDecoderOutput_eq_edgeFinset_of_comap`, `generalDecoderOps_le_of_comap`, `measurePreserving_comap_prod_generalDesignMeasure`).
- `Papers/arxiv_2609_33704/MainTheorem.lean` — Section 4.3 (part 2): explicit finite-`m` joint failure bounds (`prob_joint_not_exactRecovery_pow_two_le`, `prob_joint_decoderOps_pow_two_gt_le`), power-of-two main theorem (`thm_main_pow_two`), Theorem 1 for general `n` (`thm_main`, `thm_main_exists_const`), and non-vacuity witness in the slowly growing logarithmic sparsity regime `kbar n = log₂ n` (`logarithmic_regime_recovery_witness`).
- `PaperLib/Probability/Combinatorics/BinomialRandomGraph/EdgeConcentration.lean` — Reusable Erdős--Rényi edge-indicator independence, subgraph/cut binomial laws, Bernstein/Penrose/Chernoff concentration bounds, measure-preserving vertex-embedding restriction, and zero-edge graph padding.
