# Codegree Thresholds for $\lambda$-Choosability of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chunqiu Fang and Rongxing Xu, *"Codegree Thresholds for $\lambda$-Choosability of Graphs"*, `arXiv:2608.16740` (v1).

## Source & Attribution

- **Title**: *Codegree Thresholds for $\lambda$-Choosability of Graphs*
- **Author(s)**: Chunqiu Fang, Rongxing Xu
- **Copyright**: Copyright © 2026 Chunqiu Fang, Rongxing Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16740 (`arXiv:2608.16740v1`, v1); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, theorems, corollaries, and proofs in the compiled source `20260818.tex` (`arXiv:2608.16740` v1) are formalized inside `namespace Papers.arxiv_2608_16740`.
- Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero extra axioms, and zero unproved conjecture hypotheses.
- Statements use canonical Mathlib (`SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.cliqueFinset`, `Nat.Partition`, `Real.log`, `Real.rpow`) and PaperLib (`SimpleGraph.Coloring.RespectsList`, `SimpleGraph.HasListColoring`, `SimpleGraph.IsListColorable`, `SimpleGraph.IsChoosable`, `SimpleGraph.listChromaticNumber`, `SimpleGraph.commonNeighborsOf`, `SimpleGraph.commonNeighborsFinset`, `SimpleGraph.averageDegree`, and `PaperLib.Probability.Concentration.MultiplicativeChernoff`) carriers.

## Module Map

- `Papers.arxiv_2608_16740.Defs` ([`Defs.lean`](Papers/arxiv_2608_16740/Defs.lean)): partitions $\lambda$ (`LambdaPartition`), list-coloring and choosability bridges over `SimpleGraph.Coloring.RespectsList` / `SimpleGraph.HasListColoring` / `SimpleGraph.IsChoosable` / `SimpleGraph.listChromaticNumber`, $\lambda$-assignments and $\lambda$-choosability (`IsLambdaAssignment`, `IsLambdaChoosable`), $q$-partition choice number (`partitionChoiceNumber`), minimum $t$-codegree (`minCodegree`, over `SimpleGraph.commonNeighborsOf` / `commonNeighborsFinset`), and codegree threshold (`codegreeThreshold`).
- `Papers.arxiv_2608_16740.ArrayInequalities` ([`ArrayInequalities.lean`](Papers/arxiv_2608_16740/ArrayInequalities.lean)): threshold constant $\rho_q$ (`rho`), binomial Chernoff tails, binomial ratio and sum bounds, and array inequalities (Lemmas 3.4, 3.6, 4.4, 4.5, 4.6).
- `Papers.arxiv_2608_16740.LowerBounds` ([`LowerBounds.lean`](Papers/arxiv_2608_16740/LowerBounds.lean)): complete $(q + 1)$-partite probabilistic lower bounds and Proposition 1.2 (`prop_lower_threshold`).
- `Papers.arxiv_2608_16740.BlockingStates` ([`BlockingStates.lean`](Papers/arxiv_2608_16740/BlockingStates.lean)): Section 3 constants, blocking states (`BlockingState`), blocking events (`BlockingEvent`), surrounded vertices (`IsSurroundedAt`), and the recursive hitting argument (Lemma 3.3).
- `Papers.arxiv_2608_16740.LocalBlocking` ([`LocalBlocking.lean`](Papers/arxiv_2608_16740/LocalBlocking.lean)): deferred-exposure probability space and local blocking preparation (Section 3.2 preparation for Lemma 3.5).
- `Papers.arxiv_2608_16740.Existence` ([`Existence.lean`](Papers/arxiv_2608_16740/Existence.lean)): local blocking lemma (`measureReal_compl_blockingEvent_le`, Lemma 3.5), final exposure construction, finiteness `f(λ) < ∞` (`codegreeThreshold_lt_top`), and general asymptotic upper bound `f(λ) ≤ 2^((2q + ε) |λ|)` (`thm_existence`, Theorem 1.1).
- `Papers.arxiv_2608_16740.WeightedGraphs` ([`WeightedGraphs.lean`](Papers/arxiv_2608_16740/WeightedGraphs.lean)): auxiliary weighted $(q + 1)$-clique graph `(cliqueAuxGraph G q, cliqueEdgeWeight G q)` and non-increasing weighted-degree vertex orderings.
- `Papers.arxiv_2608_16740.WeightedContainers` ([`WeightedContainers.lean`](Papers/arxiv_2608_16740/WeightedContainers.lean)): online weighted container algorithm (`buildContainer`, Lemma 4.1), prefix dense set bound (Lemma 4.2), and initial-segment selection (Lemma 4.3).
- `Papers.arxiv_2608_16740.RejectionSets` ([`RejectionSets.lean`](Papers/arxiv_2608_16740/RejectionSets.lean)): fingerprint tuples, clique-excess accounting, rejection sets (`rejectionSet`), deterministic coloring rejection (`exists_valid_not_isRejectedAt_of_hasListColoring`), and prefix tuple counting.
- `Papers.arxiv_2608_16740.EqualParts` ([`EqualParts.lean`](Papers/arxiv_2608_16740/EqualParts.lean)): uniform random equal-part list assignment and asymptotic upper bound `f({k ⋆ q}) ≤ ρ_q^(-(1 + ε) k)` (`thm_equal_upper_enat`, Theorem 1.3).
- `Papers.arxiv_2608_16740.PartitionChoice` ([`PartitionChoice.lean`](Papers/arxiv_2608_16740/PartitionChoice.lean)): $p$-codegree insufficiency (`p_codegree_insufficient_for_lambda_choosability`), two-sided general bounds (`two_rpow_logb_sub_le_and_le_two_rpow`), finite-threshold form of Theorem 1.3 (`thm_equal_upper`), Corollary 1.4 (`cor_equal_threshold`, `tendsto_log_codegreeThresholdNat_equalParts_div`), Corollary 1.5 (`partitionChoiceNumber_ge_log_minCodegree`, `partitionChoiceNumber_asymptotically_sharp`, `cor_partition_choice`), $q = 1$ / average-degree recovery of the Saxton–Thomason bound (`listChromaticNumber_ge_logb_two_minDegree`, `listChromaticNumber_induce_le`, `exists_induce_minDegree_ge_half_average_degree`, `listChromaticNumber_ge_logb_two_average_degree`), and concrete non-vacuity checks (`nonvacuity_completeEquipartite_two_three`).
- `## Formalization Notes`: formalization notes on source statements.

## Verification

Build and check all modules from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_16740'
```
